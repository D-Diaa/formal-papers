/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast
import PaperLib.Combinatorics.Enumerative.BinomialStirling.RobbinsStirling
import PaperLib.Combinatorics.SimpleGraph.GlobalImproperColoring
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation

/-!
# Balanced Proper Colorings and Multinomial Poissonization for Sparse Random Graphs

This module establishes combinatorial counting identities, multinomial Poissonization inequalities,
and Paley–Zygmund second-moment lower bounds on the proper `q₀`-colorability probability of the
binomial random graph `G(Fin n', q)` (`n' = q₀ * k₀`) under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.balancedColoringsOn`: the finset of balanced `q₀`-colorings
  `Fin N → Fin q₀` whose color classes all have cardinality `k₀`.

## Main results

- `PaperLib.SimpleGraph.balancedColoringsOn_def`,
  `PaperLib.SimpleGraph.mem_balancedColoringsOn_iff`,
  `PaperLib.SimpleGraph.card_balancedColoringsOn_mul_factorial_pow`: definitional and membership
  characterizations of `balancedColoringsOn` together with the multinomial counting identity
  `#(balancedColoringsOn N q₀ k₀) * (k₀!) ^ q₀ = N!`.
- `PaperLib.SimpleGraph.multinomial_poissonization_le`: general multinomial-to-truncated-Poisson
  dominance inequality over fiber-size weights `w : ℕ → ℝ`.
- `PaperLib.SimpleGraph.poissonized_quadratic_mgf_le`: truncated Poisson quadratic-exponential
  MGF bound `∑_{s ≤ k₀} e^{-λ} (λ^s / s!) exp(b * s.choose 2) ≤ exp(2 * exp 4 * b * λ^2 + ε)`.
- `PaperLib.SimpleGraph.balanced_second_moment_colorable_lower_poissonized`,
  `PaperLib.SimpleGraph.balanced_second_moment_colorable_lower`: Paley–Zygmund second-moment
  lower bounds on `(G(Fin n', q)).real {H | H.Colorable q₀}` in terms of the Poissonized
  quadratic MGF and its closed-form exponential specialization.

## References

- D. W. Matula, *Expose-and-merge exploration and the chromatic number of a random graph*,
  Combinatorica **7** (1987), 275–284 (and *Graph Theory and Combinatorics* (1987), 279–289).
- T. Łuczak, *The chromatic number of random graphs*, Combinatorica **11**(1) (1991), 45–54,
  DOI `10.1007/BF01375472`.
- D. Achlioptas and E. Friedgut, *A sharp threshold for k-colorability*, Random Structures &
  Algorithms **14**(1) (1999), 63–70,
  DOI `10.1002/(SICI)1098-2418(1999010)14:1<63::AID-RSA3>3.0.CO;2-7`.
- S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, Wiley-Interscience (2000),
  DOI `10.1002/9781118032718`.
- B. Bollobás, *Random Graphs*, 2nd ed., Cambridge University Press (2001),
  DOI `10.1017/CBO9780511814068`.
-/

open MeasureTheory ProbabilityTheory Real unitInterval
open scoped Finset ProbabilityTheory SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Analytic, Factorial, and Cauchy–Schwarz Helpers -/

section Helpers

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1x_pos : 0 < 1 - x := by linarith
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hprod1 : Real.exp x * (1 - x) ≤ 1 := by
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left hneg (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hprod2 : 1 ≤ (1 + 2 * x) * (1 - x) := by
    have hnn : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx0 (by linarith)
    have hid : (1 + 2 * x) * (1 - x) = 1 + x * (1 - 2 * x) := by ring
    linarith
  exact le_of_mul_le_mul_right (hprod1.trans hprod2) h1x_pos

private lemma sum_range_half_pow_eq (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma sum_Icc_half_pow_le (a b : ℕ) :
    (∑ s ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ s) ≤ 2 * (1 / 2 : ℝ) ^ a := by
  let emb : ℕ ↪ ℕ := ⟨fun j ↦ a + j, add_right_injective a⟩
  have hsub : Finset.Icc a b ⊆ (Finset.range (b + 1 - a)).map emb := by
    intro s hs
    obtain ⟨hsa, hsb⟩ := Finset.mem_Icc.mp hs
    exact Finset.mem_map.mpr ⟨s - a, Finset.mem_range.mpr (by omega), by dsimp [emb]; omega⟩
  calc (∑ s ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ s)
      ≤ ∑ s ∈ (Finset.range (b + 1 - a)).map emb, (1 / 2 : ℝ) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ j ∈ Finset.range (b + 1 - a), (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [emb]; rw [pow_add]
    _ = (1 / 2 : ℝ) ^ a * ∑ j ∈ Finset.range (b + 1 - a), (1 / 2 : ℝ) ^ j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ a * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_range_half_pow_eq]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b + 1 - a) := by positivity
        linarith
    _ = 2 * (1 / 2 : ℝ) ^ a := mul_comm _ _

private lemma factorial_le_exp_mul_self_mul {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  have hrob := Combinatorics.BinomialStirling.factorial_le_exp_mul_sqrt_mul_div_exp_pow hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), sq]
    exact le_mul_of_one_le_left (by positivity) hk1
  have hmul : Real.exp 1 * Real.sqrt (k : ℝ) ≤ Real.exp 1 * (k : ℝ) :=
    mul_le_mul_of_nonneg_left hsqrt (Real.exp_pos 1).le
  exact hrob.trans (mul_le_mul_of_nonneg_right hmul (by positivity))

private lemma finset_cauchy_schwarz {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ x ∈ s, a x * b x) ^ 2 ≤ (∑ x ∈ s, a x ^ 2) * (∑ x ∈ s, b x ^ 2) := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (a x * b y - a y * b x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : (∑ x ∈ s, ∑ y ∈ s, (a x * b y - a y * b x) ^ 2) =
      2 * ((∑ x ∈ s, a x ^ 2) * (∑ y ∈ s, b y ^ 2) - (∑ x ∈ s, a x * b x) ^ 2) := by
    have hpt : ∀ x y, (a x * b y - a y * b x) ^ 2 =
        a x ^ 2 * b y ^ 2 + a y ^ 2 * b x ^ 2 - 2 * ((a x * b x) * (a y * b y)) :=
      fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ x ∈ s, ∑ y ∈ s, a x ^ 2 * b y ^ 2) =
        (∑ x ∈ s, a x ^ 2) * ∑ y ∈ s, b y ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have h2 : (∑ x ∈ s, ∑ y ∈ s, a y ^ 2 * b x ^ 2) =
        (∑ x ∈ s, a x ^ 2) * ∑ y ∈ s, b y ^ 2 := by
      rw [Finset.sum_comm]
      exact h1
    have h3 : (∑ x ∈ s, ∑ y ∈ s, 2 * ((a x * b x) * (a y * b y))) =
        2 * (∑ x ∈ s, a x * b x) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [sq, ← Finset.sum_mul]
    rw [h1, h2, h3]
    ring
  linarith

end Helpers

/-! ### 2. Balanced Colorings and Multinomial Poissonization -/

section BalancedColorings

private noncomputable def fiberLastEquiv (N m : ℕ) (S₀ : Finset (Fin N)) :
    {g : Fin N → Fin (m + 1) // Finset.univ.filter (fun x ↦ g x = Fin.last m) = S₀} ≃
      (Fin (N - #S₀) → Fin m) := by
  let S₀c : Finset (Fin N) := Finset.univ \ S₀
  have hcard : Fintype.card S₀c = N - #S₀ := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ,
      Fintype.card_fin]
  let ec : Fin (N - #S₀) ≃ S₀c := (Fintype.equivFinOfCardEq hcard).symm
  refine
    { toFun := fun ⟨g, hg⟩ idx ↦
        let x : Fin N := (ec idx).1
        have hx_not : x ∉ S₀ := (Finset.mem_sdiff.mp (ec idx).2).2
        have hne : g x ≠ Fin.last m := fun h ↦
          hx_not (hg ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        ⟨(g x).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (g x).isLt) fun hv ↦ hne (Fin.ext hv)⟩
      invFun := fun h ↦
        ⟨fun x ↦
          if hx : x ∈ S₀ then Fin.last m
          else (h (ec.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)).castSucc,
        by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx : x ∈ S₀
          · simp [hx]
          · simp only [hx, ↓reduceDIte, iff_false]
            exact Fin.castSucc_ne_last _⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| funext fun x ↦ by
        dsimp only
        by_cases hx : x ∈ S₀
        · simp only [hx, ↓reduceDIte]
          exact ((Finset.mem_filter.mp (hg.symm ▸ hx)).2).symm
        · simp only [hx, ↓reduceDIte, ec.apply_symm_apply]
          rfl
      right_inv := fun h ↦ funext fun idx ↦ by
        ext
        dsimp only
        have hx_not : (ec idx).1 ∉ S₀ := (Finset.mem_sdiff.mp (ec idx).2).2
        simp only [hx_not, ↓reduceDIte, Fin.val_castSucc]
        have heq : (⟨(ec idx).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not⟩⟩ : S₀c) =
            ec idx := Subtype.ext rfl
        rw [heq, ec.symm_apply_apply] }

private lemma fiberLastEquiv_card_fiber {N m : ℕ} {S₀ : Finset (Fin N)}
    (g : {g : Fin N → Fin (m + 1) // Finset.univ.filter (fun x ↦ g x = Fin.last m) = S₀})
    (j : Fin m) :
    #(Finset.univ.filter (fun idx : Fin (N - #S₀) ↦ fiberLastEquiv N m S₀ g idx = j)) =
      #(Finset.univ.filter (fun x : Fin N ↦ g.1 x = j.castSucc)) := by
  let S₀c : Finset (Fin N) := Finset.univ \ S₀
  have hcard : Fintype.card S₀c = N - #S₀ := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ,
      Fintype.card_fin]
  let ec : Fin (N - #S₀) ≃ S₀c := (Fintype.equivFinOfCardEq hcard).symm
  refine Finset.card_bij (fun idx _ ↦ (ec idx).1)
    (fun idx hidx ↦ ?_)
    (fun i₁ _ i₂ _ h ↦ ec.injective (Subtype.ext h))
    (fun x hx ↦ ?_)
  · have hj := (Finset.mem_filter.mp hidx).2
    have hval : (g.1 (ec idx).1).val = j.val := congrArg Fin.val hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hval⟩
  · have hgx : g.1 x = j.castSucc := (Finset.mem_filter.mp hx).2
    have hx_not : x ∉ S₀ := fun hxS ↦ by
      have hx_mem : x ∈ Finset.univ.filter (fun y ↦ g.1 y = Fin.last m) := by rwa [g.2]
      have hlast : g.1 x = Fin.last m := (Finset.mem_filter.mp hx_mem).2
      exact Fin.castSucc_ne_last j (hgx.symm.trans hlast)
    let x_sub : S₀c := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩⟩
    refine ⟨ec.symm x_sub, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext
      change (g.1 (ec (ec.symm x_sub)).1).val = j.val
      rw [ec.apply_symm_apply]
      exact congrArg Fin.val hgx
    · exact congrArg Subtype.val (ec.apply_symm_apply x_sub)

/-- The finset of balanced `q₀`-colorings `Fin N → Fin q₀` whose color classes each have
cardinality `k₀`. -/
public def balancedColoringsOn (N q₀ k₀ : ℕ) : Finset (Fin N → Fin q₀) :=
  Finset.univ.filter fun c ↦ ∀ j : Fin q₀, #(Finset.univ.filter (fun v ↦ c v = j)) = k₀

/-- Definitional unfolding of `PaperLib.SimpleGraph.balancedColoringsOn`. -/
public theorem balancedColoringsOn_def (N q₀ k₀ : ℕ) :
    balancedColoringsOn N q₀ k₀ =
      Finset.univ.filter fun c ↦ ∀ j : Fin q₀, #(Finset.univ.filter (fun v ↦ c v = j)) = k₀ := by
  rw [balancedColoringsOn]

/-- Membership characterization for `PaperLib.SimpleGraph.balancedColoringsOn`. -/
public theorem mem_balancedColoringsOn_iff {N q₀ k₀ : ℕ} {c : Fin N → Fin q₀} :
    c ∈ balancedColoringsOn N q₀ k₀ ↔
      ∀ j : Fin q₀, #(Finset.univ.filter (fun v ↦ c v = j)) = k₀ := by
  simp [balancedColoringsOn]

/-- Exact multinomial counting identity for balanced `q₀`-colorings: when `N = q₀ * k₀`,
`#(balancedColoringsOn N q₀ k₀) * (k₀!) ^ q₀ = N!`. -/
public theorem card_balancedColoringsOn_mul_factorial_pow (q₀ k₀ N : ℕ) (hN : N = q₀ * k₀) :
    #(balancedColoringsOn N q₀ k₀) * (k₀.factorial) ^ q₀ = N.factorial := by
  induction q₀ generalizing N with
  | zero =>
    rw [Nat.zero_mul] at hN
    subst hN
    simp only [pow_zero, mul_one, Nat.factorial_zero]
    have huniv : balancedColoringsOn 0 0 k₀ = Finset.univ := by
      ext c; simp [balancedColoringsOn]
    rw [huniv, Finset.card_univ, Fintype.card_pi, Fintype.prod_empty]
  | succ m ih =>
    let lastSet := (Finset.univ : Finset (Fin N)).powersetCard k₀
    have hmaps : ∀ c ∈ balancedColoringsOn N (m + 1) k₀,
        Finset.univ.filter (fun v ↦ c v = Fin.last m) ∈ lastSet := fun c hc ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hc).2 (Fin.last m)⟩
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    have hfib : ∀ S₀ ∈ lastSet,
        #((balancedColoringsOn N (m + 1) k₀).filter
          (fun c ↦ Finset.univ.filter (fun v ↦ c v = Fin.last m) = S₀)) =
          #(balancedColoringsOn (N - k₀) m k₀) := by
      intro S₀ hS₀
      have hS₀_card : #S₀ = k₀ := (Finset.mem_powersetCard.mp hS₀).2
      let eqv := fiberLastEquiv N m S₀
      have hN_sub : N - #S₀ = N - k₀ := by rw [hS₀_card]
      refine Finset.card_bij
        (fun c hc ↦ eqv ⟨c, (Finset.mem_filter.mp hc).2⟩ ∘ Fin.cast hN_sub.symm)
        (fun c hc ↦ ?_)
        (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_)
        (fun h hh ↦ ?_)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
        dsimp only [Function.comp_apply]
        have hcast : #(Finset.univ.filter
            (fun idx : Fin (N - k₀) ↦ eqv ⟨c, (Finset.mem_filter.mp hc).2⟩
              (Fin.cast hN_sub.symm idx) = j)) =
            #(Finset.univ.filter
              (fun idx : Fin (N - #S₀) ↦ eqv ⟨c, (Finset.mem_filter.mp hc).2⟩ idx = j)) :=
          Finset.card_bij (fun idx _ ↦ Fin.cast hN_sub.symm idx)
            (fun idx hidx ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩)
            (fun _ _ _ _ h ↦ (Fin.castOrderIso hN_sub.symm).injective h)
            (fun idx hidx ↦ ⟨Fin.cast hN_sub idx,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa using (Finset.mem_filter.mp hidx).2⟩, by simp⟩)
        rw [hcast, fiberLastEquiv_card_fiber]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 j.castSucc
      · have hfn : eqv ⟨c₁, (Finset.mem_filter.mp hc₁).2⟩ =
            eqv ⟨c₂, (Finset.mem_filter.mp hc₂).2⟩ := by
          funext idx
          have := congrFun heq (Fin.cast hN_sub idx)
          simpa using this
        exact congrArg Subtype.val (eqv.injective hfn)
      · let h' : Fin (N - #S₀) → Fin m := h ∘ Fin.cast hN_sub
        let g := eqv.symm h'
        refine ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩,
          g.2⟩, ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · rw [g.2, hS₀_card]
          · rw [← fiberLastEquiv_card_fiber g j₀, eqv.apply_symm_apply]
            have hcast : #(Finset.univ.filter (fun idx : Fin (N - #S₀) ↦ h' idx = j₀)) =
                #(Finset.univ.filter (fun idx : Fin (N - k₀) ↦ h idx = j₀)) :=
              Finset.card_bij (fun idx _ ↦ Fin.cast hN_sub idx)
                (fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hidx).2⟩)
                (fun _ _ _ _ h ↦ (Fin.castOrderIso hN_sub).injective h)
                (fun idx hidx ↦ ⟨Fin.cast hN_sub.symm idx,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa [h'] using (Finset.mem_filter.mp hidx).2⟩, by simp⟩)
            rw [hcast]
            exact (Finset.mem_filter.mp hh).2 j₀
        · funext idx
          have heq_g : eqv ⟨g.1, g.2⟩ = h' := eqv.apply_symm_apply h'
          change eqv ⟨g.1, g.2⟩ (Fin.cast hN_sub.symm idx) = h idx
          rw [heq_g]
          simp [h']
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hpart
    have hN_ge : k₀ ≤ N := by rw [hN, Nat.succ_mul]; omega
    have hih := ih (N - k₀) (by rw [hN, Nat.succ_mul]; omega)
    calc #(balancedColoringsOn N (m + 1) k₀) * k₀.factorial ^ (m + 1)
        = N.choose k₀ * k₀.factorial *
            (#(balancedColoringsOn (N - k₀) m k₀) * k₀.factorial ^ m) := by
          rw [hpart, pow_succ]; ring
      _ = N.choose k₀ * k₀.factorial * (N - k₀).factorial := by rw [hih]
      _ = N.factorial := Nat.choose_mul_factorial_mul_factorial hN_ge

/-- Multinomial Poissonization dominance: for any nonnegative fiber-size weight `w : ℕ → ℝ` and
`lam ≥ 0`, `(lam ^ K / K!) * ∑_{g : Fin K → Fin m} ∏_j w(#(g⁻¹(j)))` is bounded above by the
`m`-th power of the truncated series `∑_{s ≤ K} w s * lam ^ s / s!`. -/
public theorem multinomial_poissonization_le (m K : ℕ) {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam ^ K / (K.factorial : ℝ)) *
      (∑ g : Fin K → Fin m, ∏ j : Fin m, w #(Finset.univ.filter (fun u ↦ g u = j))) ≤
      (∑ s ∈ Finset.range (K + 1), w s * lam ^ s / (s.factorial : ℝ)) ^ m := by
  induction m generalizing K with
  | zero =>
    simp only [pow_zero]
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · simp
    · have hemp : IsEmpty (Fin K → Fin 0) :=
        ⟨fun f ↦ Fin.elim0 (f ⟨0, hK_pos⟩)⟩
      simp
  | succ m ih =>
    let R := ∑ s ∈ Finset.range (K + 1), w s * lam ^ s / (s.factorial : ℝ)
    have hmaps_s : ∀ g ∈ (Finset.univ : Finset (Fin K → Fin (m + 1))),
        #(Finset.univ.filter (fun u ↦ g u = Fin.last m)) ∈ Finset.range (K + 1) :=
      fun g _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin K)))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_s, Finset.mul_sum, pow_succ']
    have hs_bound : ∀ s ∈ Finset.range (K + 1),
        (lam ^ K / (K.factorial : ℝ)) *
          (∑ g ∈ Finset.univ.filter
            (fun g : Fin K → Fin (m + 1) ↦ #(Finset.univ.filter (fun u ↦ g u = Fin.last m)) = s),
            ∏ j : Fin (m + 1), w #(Finset.univ.filter (fun u ↦ g u = j))) ≤
          (w s * lam ^ s / (s.factorial : ℝ)) * R ^ m := by
      intro s hs_mem
      have hsK : s ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem)
      let P_s := (Finset.univ : Finset (Fin K)).powersetCard s
      have hmaps_S : ∀ g ∈ Finset.univ.filter
          (fun g : Fin K → Fin (m + 1) ↦ #(Finset.univ.filter (fun u ↦ g u = Fin.last m)) = s),
          Finset.univ.filter (fun u ↦ g u = Fin.last m) ∈ P_s :=
        fun g hg ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_S]
      have hfib_eq : ∀ S₀ ∈ P_s,
          (∑ g ∈ (Finset.univ.filter
              (fun g : Fin K → Fin (m + 1) ↦
                #(Finset.univ.filter (fun u ↦ g u = Fin.last m)) = s)).filter
              (fun g ↦ Finset.univ.filter (fun u ↦ g u = Fin.last m) = S₀),
            ∏ j : Fin (m + 1), w #(Finset.univ.filter (fun u ↦ g u = j))) =
          w s * ∑ h : Fin (K - s) → Fin m,
            ∏ j : Fin m, w #(Finset.univ.filter (fun idx ↦ h idx = j)) := by
        intro S₀ hS₀
        have hS₀_c : #S₀ = s := (Finset.mem_powersetCard.mp hS₀).2
        have hfilt_eq : (Finset.univ.filter
            (fun g : Fin K → Fin (m + 1) ↦
              #(Finset.univ.filter (fun u ↦ g u = Fin.last m)) = s)).filter
            (fun g ↦ Finset.univ.filter (fun u ↦ g u = Fin.last m) = S₀) =
            Finset.univ.filter
              (fun g : Fin K → Fin (m + 1) ↦
                Finset.univ.filter (fun u ↦ g u = Fin.last m) = S₀) := by
          ext g; simp +contextual [hS₀_c]
        rw [hfilt_eq, Finset.mul_sum]
        have hKs : K - #S₀ = K - s := by rw [hS₀_c]
        let eqv := fiberLastEquiv K m S₀
        refine Finset.sum_bij (fun g hg ↦ eqv ⟨g, (Finset.mem_filter.mp hg).2⟩ ∘
            Fin.cast hKs.symm)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun g₁ hg₁ g₂ hg₂ heq ↦ ?_)
          (fun h _ ↦ ?_)
          (fun g hg ↦ ?_)
        · have hfn : eqv ⟨g₁, (Finset.mem_filter.mp hg₁).2⟩ =
              eqv ⟨g₂, (Finset.mem_filter.mp hg₂).2⟩ := by
            funext idx
            simpa using congrFun heq (Fin.cast hKs idx)
          exact congrArg Subtype.val (eqv.injective hfn)
        · let g := eqv.symm (h ∘ Fin.cast hKs)
          refine ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩, ?_⟩
          funext idx
          have heq_g : eqv ⟨g.1, g.2⟩ = h ∘ Fin.cast hKs := eqv.apply_symm_apply _
          change eqv ⟨g.1, g.2⟩ (Fin.cast hKs.symm idx) = h idx
          rw [heq_g]; simp
        · have hw_last : w #(Finset.univ.filter (fun u ↦ g u = Fin.last m)) = w s := by
            rw [(Finset.mem_filter.mp hg).2, hS₀_c]
          rw [Fin.prod_univ_castSucc, hw_last, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [← fiberLastEquiv_card_fiber ⟨g, (Finset.mem_filter.mp hg).2⟩ j]
          congr 1
          symm
          exact Finset.card_bij (fun idx _ ↦ Fin.cast hKs.symm idx)
            (fun idx hidx ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩)
            (fun _ _ _ _ h ↦ (Fin.castOrderIso hKs.symm).injective h)
            (fun idx hidx ↦ ⟨Fin.cast hKs idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using (Finset.mem_filter.mp hidx).2⟩, by simp⟩)
      rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hch_id : (lam ^ K / (K.factorial : ℝ)) * (K.choose s : ℝ) =
          (lam ^ s / (s.factorial : ℝ)) * (lam ^ (K - s) / ((K - s).factorial : ℝ)) := by
        have hfac : (K.choose s : ℝ) * (s.factorial : ℝ) * ((K - s).factorial : ℝ) =
            (K.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsK
        have hpow_K : lam ^ K = lam ^ s * lam ^ (K - s) := by
          rw [← pow_add, Nat.add_sub_of_le hsK]
        have hs_ne : (s.factorial : ℝ) ≠ 0 := by positivity
        have hKs_ne : ((K - s).factorial : ℝ) ≠ 0 := by positivity
        have hK_ne : (K.factorial : ℝ) ≠ 0 := by positivity
        have hch_ne : (K.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsK).ne'
        rw [hpow_K, ← hfac]
        field_simp [hs_ne, hKs_ne, hK_ne, hch_ne]
      have hsub_R : (∑ r ∈ Finset.range (K - s + 1), w r * lam ^ r / (r.factorial : ℝ)) ≤ R := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) fun r _ _ ↦ ?_
        have := hw r; positivity
      have hih_s := (ih (K - s)).trans (pow_le_pow_left₀
        (Finset.sum_nonneg fun r _ ↦ by have := hw r; positivity) hsub_R m)
      calc (lam ^ K / (K.factorial : ℝ)) *
            ((K.choose s : ℝ) *
              (w s * ∑ h : Fin (K - s) → Fin m,
                ∏ j : Fin m, w #(Finset.univ.filter (fun idx ↦ h idx = j))))
          = (w s * lam ^ s / (s.factorial : ℝ)) *
              ((lam ^ (K - s) / ((K - s).factorial : ℝ)) *
                ∑ h : Fin (K - s) → Fin m,
                  ∏ j : Fin m, w #(Finset.univ.filter (fun idx ↦ h idx = j))) := by
            calc (lam ^ K / (K.factorial : ℝ)) *
                  ((K.choose s : ℝ) *
                    (w s * ∑ h : Fin (K - s) → Fin m,
                      ∏ j : Fin m, w #(Finset.univ.filter (fun idx ↦ h idx = j))))
                = ((lam ^ K / (K.factorial : ℝ)) * (K.choose s : ℝ)) * w s *
                    ∑ h : Fin (K - s) → Fin m,
                      ∏ j : Fin m, w #(Finset.univ.filter (fun idx ↦ h idx = j)) := by ring
              _ = _ := by rw [hch_id]; ring
        _ ≤ (w s * lam ^ s / (s.factorial : ℝ)) * R ^ m :=
            mul_le_mul_of_nonneg_left hih_s (by have := hw s; positivity)
    exact (Finset.sum_le_sum hs_bound).trans_eq (Finset.sum_mul _ _ _).symm

end BalancedColorings

/-! ### 3. Poissonized Quadratic MGF and Second-Moment Colorability Bounds -/

section SecondMoment

private lemma poissonized_low_sum_le {k₀ : ℕ} {b lam : ℝ} (hb : 0 ≤ b) (hlam : 0 ≤ lam)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.range (k₀ + 1))
    (hA_small : ∀ s ∈ A, b * (s.choose 2 : ℝ) ≤ 1 / 2) :
    (∑ s ∈ A, Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) *
      Real.exp (b * (s.choose 2 : ℝ))) ≤ Real.exp (b * lam ^ 2) := by
  have hterm : ∀ s ∈ A,
      Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) * Real.exp (b * (s.choose 2 : ℝ)) ≤
      Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) +
        b * Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ) * (2 * (s.choose 2 : ℝ))) := by
    intro s hs
    have hexp := exp_le_one_add_two_mul (by positivity) (hA_small s hs)
    have hm := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) by positivity)
    linarith
  have h1 : (∑ s ∈ A, Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ))) ≤ 1 := by
    calc (∑ s ∈ A, Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)))
        ≤ ∑ s ∈ Finset.range (k₀ + 1), Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ ↦ by positivity
      _ = Real.exp (-lam) * ∑ s ∈ Finset.range (k₀ + 1), lam ^ s / (s.factorial : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-lam) * Real.exp lam :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hlam _) (by positivity)
      _ = 1 := by rw [← Real.exp_add]; simp
  have h2 : (∑ s ∈ A, b * Real.exp (-lam) *
      (lam ^ s / (s.factorial : ℝ) * (2 * (s.choose 2 : ℝ)))) ≤ b * lam ^ 2 := by
    have hsub2 : (∑ s ∈ A, lam ^ s / (s.factorial : ℝ) * (2 * (s.choose 2 : ℝ))) ≤
        lam ^ 2 * Real.exp lam := by
      calc (∑ s ∈ A, lam ^ s / (s.factorial : ℝ) * (2 * (s.choose 2 : ℝ)))
          ≤ ∑ s ∈ Finset.range (k₀ + 1), lam ^ s / (s.factorial : ℝ) * (2 * (s.choose 2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ ↦ by positivity
        _ = ∑ s ∈ (Finset.range (k₀ + 1)).filter (fun s ↦ 2 ≤ s),
              lam ^ s / (s.factorial : ℝ) * (2 * (s.choose 2 : ℝ)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            split_ifs with hs2
            · rfl
            · have : s ≤ 1 := by omega
              interval_cases s <;> simp
        _ = ∑ s ∈ (Finset.range (k₀ + 1)).filter (fun s ↦ 2 ≤ s),
              lam ^ 2 * (lam ^ (s - 2) / ((s - 2).factorial : ℝ)) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hs2 : 2 ≤ s := (Finset.mem_filter.mp hs).2
            obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
            have h2ch : 2 * ((j + 2).choose 2 : ℝ) = ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
              have hnat : 2 * (j + 2).choose 2 = (j + 2) * (j + 1) := by
                rw [Nat.choose_two_right,
                  Nat.mul_div_cancel' (Nat.even_mul_pred_self (j + 2)).two_dvd]
                rfl
              exact_mod_cast hnat
            have hfac : ((j + 2).factorial : ℝ) =
                ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
            have hsub_j : j + 2 - 2 = j := by omega
            rw [hsub_j, h2ch, hfac, pow_add]
            have hj2_ne : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hjf_ne : (j.factorial : ℝ) ≠ 0 := by positivity
            field_simp [hj2_ne, hj1_ne, hjf_ne]
        _ ≤ lam ^ 2 * ∑ j ∈ Finset.range k₀, lam ^ j / (j.factorial : ℝ) := by
            rw [Finset.mul_sum]
            let emb : ℕ ↪ ℕ := ⟨fun j ↦ j + 2, add_left_injective 2⟩
            have hsub_e : (Finset.range (k₀ + 1)).filter (fun s ↦ 2 ≤ s) ⊆
                (Finset.range k₀).map emb := by
              intro s hs
              obtain ⟨hs_r, hs2⟩ := Finset.mem_filter.mp hs
              have hlt : s < k₀ + 1 := Finset.mem_range.mp hs_r
              exact Finset.mem_map.mpr ⟨s - 2, Finset.mem_range.mpr (by omega),
                by dsimp [emb]; omega⟩
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ ↦ by positivity).trans_eq
              ?_
            rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun j _ ↦ by dsimp [emb]; simp
        _ ≤ lam ^ 2 * Real.exp lam :=
            mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hlam _) (sq_nonneg lam)
    calc (∑ s ∈ A, b * Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ) * (2 * (s.choose 2 : ℝ))))
        = b * Real.exp (-lam) *
            ∑ s ∈ A, (lam ^ s / (s.factorial : ℝ) * (2 * (s.choose 2 : ℝ))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ b * Real.exp (-lam) * (lam ^ 2 * Real.exp lam) :=
          mul_le_mul_of_nonneg_left hsub2 (by positivity)
      _ = b * lam ^ 2 * (Real.exp (-lam) * Real.exp lam) := by ring
      _ = b * lam ^ 2 := by rw [← Real.exp_add]; simp
  calc (∑ s ∈ A, Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) *
        Real.exp (b * (s.choose 2 : ℝ)))
      ≤ (∑ s ∈ A, Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ))) +
          ∑ s ∈ A, b * Real.exp (-lam) *
            (lam ^ s / (s.factorial : ℝ) * (2 * (s.choose 2 : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hterm
    _ ≤ 1 + b * lam ^ 2 := add_le_add h1 h2
    _ ≤ Real.exp (b * lam ^ 2) := Real.add_one_le_exp (b * lam ^ 2) |> fun h ↦ by linarith

/-- Truncated Poisson quadratic-exponential MGF bound: under the tail-threshold condition
`b * (2 * log (2 / ε) + 1) ^ 2 ≤ 1` and overlap condition
`e * lam * (b / 2) * exp (b * k₀ / 2) ≤ 1 / 2`, the truncated Poisson quadratic MGF satisfies
`∑_{s ≤ k₀} e^{-lam} (lam ^ s / s!) exp (b * s.choose 2) ≤ exp (2 * exp 4 * b * lam ^ 2 + ε)`. -/
public theorem poissonized_quadratic_mgf_le (k₀ : ℕ) {b lam ε : ℝ} (hb_pos : 0 < b)
    (hlam : 0 ≤ lam) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hb_tail : b * (2 * Real.log (2 / ε) + 1) ^ 2 ≤ 1)
    (h_overlap : Real.exp 1 * lam * (b / 2) * Real.exp (b * (k₀ : ℝ) / 2) ≤ 1 / 2) :
    (∑ s ∈ Finset.range (k₀ + 1),
      Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) * Real.exp (b * (s.choose 2 : ℝ))) ≤
      Real.exp (2 * Real.exp 4 * b * lam ^ 2 + ε) := by
  let M : ℝ := 2 * Real.exp 2
  have hM : 2 * Real.exp 2 ≤ M := le_rfl
  let term : ℕ → ℝ := fun s ↦
    Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) * Real.exp (b * (s.choose 2 : ℝ))
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8_le_M : (8 : ℝ) ≤ M := by
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ zero_le_two h2_le_exp1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have h1_le_M2 : 1 ≤ M ^ 2 / 2 := by nlinarith
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2div_ge2 : 2 ≤ 2 / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
  have hlog_ge : 1 / 2 ≤ Real.log (2 / ε) :=
    hlog2_ge.trans (Real.log_le_log zero_lt_two h2div_ge2)
  let s₀ : ℕ := ⌈2 * Real.log (2 / ε)⌉₊
  have hs₀1 : 1 ≤ s₀ := by
    have : (0 : ℝ) < 2 * Real.log (2 / ε) := by linarith
    exact Nat.ceil_pos.mpr this
  have hs₀_lo : 2 * Real.log (2 / ε) ≤ (s₀ : ℝ) := Nat.le_ceil _
  have hs₀_hi : (s₀ : ℝ) < 2 * Real.log (2 / ε) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hbs₀_sq : b * (s₀ : ℝ) ^ 2 ≤ 1 := by
    have hsq : (s₀ : ℝ) ^ 2 ≤ (2 * Real.log (2 / ε) + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg s₀) hs₀_hi.le 2
    exact (mul_le_mul_of_nonneg_left hsq hb_pos.le).trans hb_tail
  have hs₀_tail : 2 * (1 / 2 : ℝ) ^ s₀ ≤ ε := by
    have hhalf_e : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      have h2e : Real.exp (1 / 2) ≤ 2 :=
        (Real.exp_le_exp.mpr hlog2_ge).trans_eq (Real.exp_log zero_lt_two)
      rw [one_div, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h2e
    calc 2 * (1 / 2 : ℝ) ^ s₀
        ≤ 2 * (Real.exp (-1 / 2)) ^ s₀ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hhalf_e s₀) zero_le_two
      _ = 2 * Real.exp (-(s₀ : ℝ) / 2) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ 2 * Real.exp (-Real.log (2 / ε)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
          linarith
      _ = 2 * (2 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε := by field_simp [hε_pos.ne']
  have hterm_tail : ∀ s : ℕ, 1 ≤ s → s ≤ k₀ → M * lam < (s : ℝ) →
      term s ≤ (1 / 2 : ℝ) ^ s := by
    intro s hs1 hs_k hgtM
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hexp_lam : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hfac_lo := Combinatorics.BinomialStirling.div_exp_pow_le_factorial s
    have hstep1 : term s ≤
        ((Real.exp 1 * lam / (s : ℝ)) * Real.exp (b * ((s : ℝ) - 1) / 2)) ^ s := by
      dsimp [term]
      have hdiv_le : lam ^ s / (s.factorial : ℝ) ≤ (Real.exp 1 * lam / (s : ℝ)) ^ s := by
        have h1 : lam ^ s / (s.factorial : ℝ) ≤ lam ^ s / ((s : ℝ) / Real.exp 1) ^ s :=
          div_le_div_of_nonneg_left (pow_nonneg hlam s) (by positivity) hfac_lo
        refine h1.trans_eq ?_
        rw [div_pow, div_pow]
        field_simp [hs_pos.ne', (Real.exp_pos 1).ne']
        rw [mul_pow, mul_comm]
      have hexp_s : Real.exp (b * (s.choose 2 : ℝ)) =
          (Real.exp (b * ((s : ℝ) - 1) / 2)) ^ s := by
        rw [← Real.exp_nat_mul, Nat.cast_choose_two]
        congr 1; ring
      rw [hexp_s, mul_pow]
      calc Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) *
            Real.exp (b * ((s : ℝ) - 1) / 2) ^ s
          ≤ (1 * (Real.exp 1 * lam / (s : ℝ)) ^ s) *
              Real.exp (b * ((s : ℝ) - 1) / 2) ^ s :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hexp_lam hdiv_le (by positivity) zero_le_one) (by positivity)
        _ = (Real.exp 1 * lam / (s : ℝ)) ^ s * Real.exp (b * ((s : ℝ) - 1) / 2) ^ s := by
            rw [one_mul]
    refine hstep1.trans (pow_le_pow_left₀ (by positivity) ?_ s)
    by_cases hbs : b * (s : ℝ) / 2 ≤ 1
    · have hexp_b : Real.exp (b * ((s : ℝ) - 1) / 2) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by linarith)
      have h2exp2 : 2 * (Real.exp 2 * lam) ≤ (s : ℝ) := by
        calc 2 * (Real.exp 2 * lam) = (2 * Real.exp 2) * lam := by ring
          _ ≤ M * lam := mul_le_mul_of_nonneg_right hM hlam
          _ ≤ (s : ℝ) := hgtM.le
      have hrat : (Real.exp 1 * lam / (s : ℝ)) * Real.exp 1 ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
        have he2 : Real.exp 1 * lam * Real.exp 1 = Real.exp 2 * lam := by
          calc Real.exp 1 * lam * Real.exp 1 = (Real.exp 1 * Real.exp 1) * lam := by ring
            _ = Real.exp (1 + 1) * lam := by rw [Real.exp_add]
            _ = Real.exp 2 * lam := by norm_num
        linarith
      calc (Real.exp 1 * lam / (s : ℝ)) * Real.exp (b * ((s : ℝ) - 1) / 2)
          ≤ (Real.exp 1 * lam / (s : ℝ)) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left hexp_b (by positivity)
        _ ≤ 1 / 2 := hrat
    · push Not at hbs
      have hinv_le : (s : ℝ)⁻¹ ≤ b / 2 := by
        rw [inv_le_iff_one_le_mul₀ hs_pos]
        linarith
      have hs_le_k : (s : ℝ) - 1 ≤ (k₀ : ℝ) := by
        have : (s : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hs_k
        linarith
      have hexp_k : Real.exp (b * ((s : ℝ) - 1) / 2) ≤ Real.exp (b * (k₀ : ℝ) / 2) :=
        Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hs_le_k hb_pos.le])
      have hpre : Real.exp 1 * lam / (s : ℝ) ≤ Real.exp 1 * lam * (b / 2) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
      calc (Real.exp 1 * lam / (s : ℝ)) * Real.exp (b * ((s : ℝ) - 1) / 2)
          ≤ (Real.exp 1 * lam * (b / 2)) * Real.exp (b * (k₀ : ℝ) / 2) :=
            mul_le_mul hpre hexp_k (by positivity) (by positivity)
        _ ≤ 1 / 2 := h_overlap
  have h2ch_le_sq : ∀ m : ℕ, 2 * (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := fun m ↦ by
    have hc : 2 * m.choose 2 ≤ m * m := by
      have h1 : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
      exact h1.trans_le (Nat.mul_le_mul_left m (Nat.sub_le m 1))
    rw [sq]; exact_mod_cast hc
  have hs_ge_s₀_of_b : ∀ s : ℕ, 1 / 2 < b * (s.choose 2 : ℝ) → s₀ ≤ s := by
    intro s hbs
    have hbs_sq : 1 < b * (s : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (h2ch_le_sq s) hb_pos.le
      linarith
    have hsq_lt : (s₀ : ℝ) ^ 2 < (s : ℝ) ^ 2 := by
      by_contra! hle
      have : b * (s : ℝ) ^ 2 ≤ b * (s₀ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hle hb_pos.le
      linarith
    have hlt_s : (s₀ : ℝ) < (s : ℝ) := by
      by_contra! hle
      have : (s : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hle 2
      linarith
    exact_mod_cast hlt_s.le
  have hhead_tail : (∑ s ∈ Finset.range (k₀ + 1), term s) ≤
      Real.exp (M ^ 2 / 2 * b * lam ^ 2) + ε := by
    by_cases hlam_case : b * (M * lam) ^ 2 / 2 ≤ 1 / 2
    · let A := (Finset.range (k₀ + 1)).filter (fun s ↦ b * (s.choose 2 : ℝ) ≤ 1 / 2)
      let B := (Finset.range (k₀ + 1)).filter (fun s ↦ ¬ (b * (s.choose 2 : ℝ) ≤ 1 / 2))
      have hsplit : (∑ s ∈ Finset.range (k₀ + 1), term s) =
          (∑ s ∈ A, term s) + ∑ s ∈ B, term s :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have hA_le : (∑ s ∈ A, term s) ≤ Real.exp (M ^ 2 / 2 * b * lam ^ 2) := by
        have hlow := poissonized_low_sum_le hb_pos.le hlam A (Finset.filter_subset _ _)
          fun s hs ↦ (Finset.mem_filter.mp hs).2
        have hbl_le : b * lam ^ 2 ≤ M ^ 2 / 2 * b * lam ^ 2 := by
          have : b * lam ^ 2 = 1 * (b * lam ^ 2) := (one_mul _).symm
          have hmul := mul_le_mul_of_nonneg_right h1_le_M2 (show 0 ≤ b * lam ^ 2 by positivity)
          linarith
        exact hlow.trans (Real.exp_le_exp.mpr hbl_le)
      refine add_le_add hA_le ?_
      have hB_sub : B ⊆ Finset.Icc s₀ k₀ := by
        intro s hs
        obtain ⟨hs_r, hs_not⟩ := Finset.mem_filter.mp hs
        push Not at hs_not
        exact Finset.mem_Icc.mpr ⟨hs_ge_s₀_of_b s hs_not,
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_r)⟩
      have hB_le : ∀ s ∈ B, term s ≤ (1 / 2 : ℝ) ^ s := by
        intro s hs
        obtain ⟨hs_r, hs_not⟩ := Finset.mem_filter.mp hs
        push Not at hs_not
        have hs_k : s ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_r)
        have hs1 : 1 ≤ s := hs₀1.trans (hs_ge_s₀_of_b s hs_not)
        have hgtM : M * lam < (s : ℝ) := by
          by_contra! hleM
          have hch_le : (s.choose 2 : ℝ) ≤ (M * lam) ^ 2 / 2 := by
            have hc := h2ch_le_sq s
            have hsq : (s : ℝ) ^ 2 ≤ (M * lam) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg s) hleM 2
            linarith
          have : b * (s.choose 2 : ℝ) ≤ b * ((M * lam) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hch_le hb_pos.le
          linarith
        exact hterm_tail s hs1 hs_k hgtM
      calc (∑ s ∈ B, term s)
          ≤ ∑ s ∈ B, (1 / 2 : ℝ) ^ s := Finset.sum_le_sum hB_le
        _ ≤ ∑ s ∈ Finset.Icc s₀ k₀, (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ ↦ by positivity
        _ ≤ 2 * (1 / 2 : ℝ) ^ s₀ := sum_Icc_half_pow_le s₀ k₀
        _ ≤ ε := hs₀_tail
    · push Not at hlam_case
      let A := (Finset.range (k₀ + 1)).filter (fun s : ℕ ↦ (s : ℝ) ≤ M * lam)
      let B := (Finset.range (k₀ + 1)).filter (fun s : ℕ ↦ ¬ ((s : ℝ) ≤ M * lam))
      have hsplit : (∑ s ∈ Finset.range (k₀ + 1), term s) =
          (∑ s ∈ A, term s) + ∑ s ∈ B, term s :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have hA_bound : (∑ s ∈ A, term s) ≤ Real.exp (M ^ 2 / 2 * b * lam ^ 2) := by
        have hpt : ∀ s ∈ A, term s ≤
            Real.exp (M ^ 2 / 2 * b * lam ^ 2) *
              (Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ))) := by
          intro s hs
          have hs_le : (s : ℝ) ≤ M * lam := (Finset.mem_filter.mp hs).2
          have hch_le : b * (s.choose 2 : ℝ) ≤ M ^ 2 / 2 * b * lam ^ 2 := by
            have hc := h2ch_le_sq s
            have hsq : (s : ℝ) ^ 2 ≤ (M * lam) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 2
            have hm := mul_le_mul_of_nonneg_left (hc.trans hsq) hb_pos.le
            linarith
          dsimp [term]
          rw [mul_comm (Real.exp (M ^ 2 / 2 * b * lam ^ 2))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hch_le) (by positivity)
        calc (∑ s ∈ A, term s)
            ≤ Real.exp (M ^ 2 / 2 * b * lam ^ 2) *
                ∑ s ∈ A, Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) :=
              (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
          _ ≤ Real.exp (M ^ 2 / 2 * b * lam ^ 2) *
                ∑ s ∈ Finset.range (k₀ + 1), Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ by positivity) (by positivity)
          _ ≤ Real.exp (M ^ 2 / 2 * b * lam ^ 2) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← Finset.mul_sum]
              calc Real.exp (-lam) * ∑ s ∈ Finset.range (k₀ + 1), lam ^ s / (s.factorial : ℝ)
                  ≤ Real.exp (-lam) * Real.exp lam :=
                    mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hlam _) (by positivity)
                _ = 1 := by rw [← Real.exp_add]; simp
          _ = Real.exp (M ^ 2 / 2 * b * lam ^ 2) := mul_one _
      refine add_le_add hA_bound ?_
      have hs₀_lt_M : (s₀ : ℝ) < M * lam := by
        have hsq : (s₀ : ℝ) ^ 2 < (M * lam) ^ 2 := by
          have h1 : 1 < b * (M * lam) ^ 2 := by linarith
          by_contra! hle
          have : b * (M * lam) ^ 2 ≤ b * (s₀ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hle hb_pos.le
          linarith
        by_contra! hle
        have : (M * lam) ^ 2 ≤ (s₀ : ℝ) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) hlam) hle 2
        linarith
      have hB_sub : B ⊆ Finset.Icc s₀ k₀ := by
        intro s hs
        obtain ⟨hs_r, hs_not⟩ := Finset.mem_filter.mp hs
        push Not at hs_not
        have hs₀_le : s₀ ≤ s := by exact_mod_cast (hs₀_lt_M.trans hs_not).le
        exact Finset.mem_Icc.mpr ⟨hs₀_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_r)⟩
      have hB_le : ∀ s ∈ B, term s ≤ (1 / 2 : ℝ) ^ s := by
        intro s hs
        obtain ⟨hs_r, hs_not⟩ := Finset.mem_filter.mp hs
        push Not at hs_not
        have hs1 : 1 ≤ s := by
          have hs₀_le : s₀ ≤ s := by exact_mod_cast (hs₀_lt_M.trans hs_not).le
          exact hs₀1.trans hs₀_le
        exact hterm_tail s hs1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_r)) hs_not
      calc (∑ s ∈ B, term s)
          ≤ ∑ s ∈ B, (1 / 2 : ℝ) ^ s := Finset.sum_le_sum hB_le
        _ ≤ ∑ s ∈ Finset.Icc s₀ k₀, (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ ↦ by positivity
        _ ≤ 2 * (1 / 2 : ℝ) ^ s₀ := sum_Icc_half_pow_le s₀ k₀
        _ ≤ ε := hs₀_tail
  have hM_sq : M ^ 2 / 2 = 2 * Real.exp 4 := by
    dsimp [M]
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring
  refine hhead_tail.trans ?_
  have hexp_ge1 : 1 ≤ Real.exp (M ^ 2 / 2 * b * lam ^ 2) :=
    Real.one_le_exp (by positivity)
  calc Real.exp (M ^ 2 / 2 * b * lam ^ 2) + ε
      ≤ Real.exp (M ^ 2 / 2 * b * lam ^ 2) +
          Real.exp (M ^ 2 / 2 * b * lam ^ 2) * ε := by
        linarith [le_mul_of_one_le_left hε_pos.le hexp_ge1]
    _ = Real.exp (M ^ 2 / 2 * b * lam ^ 2) * (1 + ε) := by ring
    _ ≤ Real.exp (M ^ 2 / 2 * b * lam ^ 2) * Real.exp ε :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ε]) (by positivity)
    _ = Real.exp (M ^ 2 / 2 * b * lam ^ 2 + ε) := (Real.exp_add _ _).symm
    _ = Real.exp (2 * Real.exp 4 * b * lam ^ 2 + ε) := by rw [hM_sq]

private lemma ncard_monoEdgeGraph_top_eq_sum_choose {V α : Type*} [Fintype V]
    [Fintype α] [DecidableEq α] (c : V → α) :
    ((⊤ : _root_.SimpleGraph V).monoEdgeGraph c).edgeSet.ncard =
      ∑ a : α, (#(Finset.univ.filter (fun v ↦ c v = a))).choose 2 := by
  classical
  rw [_root_.SimpleGraph.edgeSet_monoEdgeGraph,
    _root_.SimpleGraph.ncard_monoEdgeSet_eq_sum_induce_edgeSet]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have htop : (⊤ : _root_.SimpleGraph V).induce {v : V | c v = a} = ⊤ := by
    ext u v; simp [Subtype.ext_iff]
  rw [htop, ← _root_.SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    _root_.SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  congr 1
  exact Fintype.card_of_subtype (Finset.univ.filter fun v ↦ c v = a) (by simp)

/-- **Poissonized balanced second-moment colorability lower bound**: for `q₀, k₀ ≥ 1`,
`n' = q₀ * k₀`, and `1 - q = exp (-b)`, letting `lam := k₀ / q₀` and
`S := ∑_{s ≤ k₀} e^{-lam} (lam ^ s / s!) exp (b * s.choose 2)`, the proper `q₀`-colorability
probability of `G(Fin n', q)` is at least `((e * k₀) ^ (2 * q₀) * S ^ (q₀ ^ 2))⁻¹`. -/
public theorem balanced_second_moment_colorable_lower_poissonized {q₀ k₀ n' : ℕ}
    (hq₀1 : 1 ≤ q₀) (hk₀1 : 1 ≤ k₀) (hn' : n' = q₀ * k₀) (q : unitInterval) {b : ℝ}
    (h1q_exp : 1 - (q : ℝ) = Real.exp (-b)) :
    let lam : ℝ := (k₀ : ℝ) / (q₀ : ℝ)
    let S : ℝ := ∑ s ∈ Finset.range (k₀ + 1),
      Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) * Real.exp (b * (s.choose 2 : ℝ))
    ((Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * S ^ (q₀ ^ 2))⁻¹ ≤
      (G(Fin n', q)).real {H : _root_.SimpleGraph (Fin n') | H.Colorable q₀} := by
  classical
  dsimp only
  have hq₀_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀1
  have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀1
  let Bal := balancedColoringsOn n' q₀ k₀
  have hBal_ge : (q₀ : ℝ) ^ n' / (Real.exp 1 * (k₀ : ℝ)) ^ q₀ ≤ (#Bal : ℝ) := by
    have hfac_id : (#Bal : ℝ) * ((k₀.factorial : ℝ) ^ q₀) = (n'.factorial : ℝ) := by
      exact_mod_cast card_balancedColoringsOn_mul_factorial_pow q₀ k₀ n' hn'
    have hn'_lo := Combinatorics.BinomialStirling.div_exp_pow_le_factorial n'
    have hk₀_hi := factorial_le_exp_mul_self_mul hk₀1
    rw [div_le_iff₀ (by positivity)]
    have hpow_k : ((k₀.factorial : ℝ)) ^ q₀ ≤
        (Real.exp 1 * (k₀ : ℝ)) ^ q₀ * (((k₀ : ℝ) / Real.exp 1) ^ k₀) ^ q₀ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk₀_hi q₀
    have hpow_eq : (q₀ : ℝ) ^ n' * (((k₀ : ℝ) / Real.exp 1) ^ k₀) ^ q₀ =
        ((n' : ℝ) / Real.exp 1) ^ n' := by
      rw [← pow_mul, mul_comm k₀ q₀, ← hn', ← mul_pow, mul_div_assoc', ← Nat.cast_mul, ← hn']
    have h1 := mul_le_mul_of_nonneg_left hpow_k (Nat.cast_nonneg #Bal)
    rw [hfac_id] at h1
    have h2 := hn'_lo.trans h1
    rw [← hpow_eq] at h2
    have hden_pos : 0 < (((k₀ : ℝ) / Real.exp 1) ^ k₀) ^ q₀ := by positivity
    have h3 : (q₀ : ℝ) ^ n' * (((k₀ : ℝ) / Real.exp 1) ^ k₀) ^ q₀ ≤
        ((#Bal : ℝ) * (Real.exp 1 * (k₀ : ℝ)) ^ q₀) * (((k₀ : ℝ) / Real.exp 1) ^ k₀) ^ q₀ := by
      linarith
    exact le_of_mul_le_mul_right h3 hden_pos
  have hBal_pos : 0 < (#Bal : ℝ) := lt_of_lt_of_le (by positivity) hBal_ge
  let monoG : (Fin n' → Fin q₀) → _root_.SimpleGraph (Fin n') :=
    fun c ↦ (⊤ : _root_.SimpleGraph (Fin n')).monoEdgeGraph c
  have hnc_bal : ∀ c ∈ Bal, (monoG c).edgeSet.ncard = q₀ * k₀.choose 2 := by
    intro c hc
    rw [ncard_monoEdgeGraph_top_eq_sum_choose]
    have hfib := (Finset.mem_filter.mp hc).2
    have hcongr : (∑ a : Fin q₀, (#(Finset.univ.filter (fun v ↦ c v = a))).choose 2) =
        ∑ _a : Fin q₀, k₀.choose 2 :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hfib a]
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let pH : _root_.SimpleGraph (Fin n') → ℝ := fun H ↦ (G(Fin n', q)).real {H}
  have hpH_nn : ∀ H, 0 ≤ pH H := fun _ ↦ measureReal_nonneg
  have hpH_sum : ∀ E : Set (_root_.SimpleGraph (Fin n')),
      (G(Fin n', q)).real E = ∑ H ∈ Finset.univ.filter (· ∈ E), pH H := by
    intro E
    let FE := Finset.univ.filter (· ∈ E)
    have hE_eq : E = ⋃ H ∈ FE, ({H} : Set (_root_.SimpleGraph (Fin n'))) := by
      ext H; simp [FE]
    have hdisj : (FE : Set (_root_.SimpleGraph (Fin n'))).PairwiseDisjoint
        (fun H ↦ ({H} : Set (_root_.SimpleGraph (Fin n')))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    conv_lhs => rw [hE_eq]
    rw [measureReal_def, measure_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  let indProper : (Fin n' → Fin q₀) → _root_.SimpleGraph (Fin n') → ℝ :=
    fun c H ↦ if Disjoint (monoG c).edgeSet H.edgeSet then 1 else 0
  let W : _root_.SimpleGraph (Fin n') → ℝ := fun H ↦ ∑ c ∈ Bal, indProper c H
  have hW_nn : ∀ H, 0 ≤ W H := fun H ↦ Finset.sum_nonneg fun c _ ↦ by
    dsimp [indProper]; split_ifs <;> norm_num
  have hcol_of_W : ∀ H, 0 < W H → H.Colorable q₀ := by
    intro H hpos
    obtain ⟨c, _, hc_pos⟩ : ∃ c ∈ Bal, 0 < indProper c H := by
      by_contra! hall
      have : W H ≤ 0 := Finset.sum_nonpos hall
      linarith
    have hdisj : Disjoint (monoG c).edgeSet H.edgeSet := by
      dsimp [indProper] at hc_pos
      split_ifs at hc_pos with hd
      · exact hd
      · linarith
    refine ⟨_root_.SimpleGraph.Coloring.mk c fun {u v} hadj heq ↦ ?_⟩
    have hmem1 : s(u, v) ∈ (monoG c).edgeSet := by
      simp only [monoG, _root_.SimpleGraph.mem_edgeSet, _root_.SimpleGraph.monoEdgeGraph_adj,
        _root_.SimpleGraph.top_adj]
      exact ⟨H.ne_of_adj hadj, heq⟩
    exact Set.disjoint_left.mp hdisj hmem1 hadj
  have hdisj_prob : ∀ K : _root_.SimpleGraph (Fin n'),
      (∑ H : _root_.SimpleGraph (Fin n'),
        pH H * (if Disjoint K.edgeSet H.edgeSet then (1 : ℝ) else 0)) =
      (1 - (q : ℝ)) ^ K.edgeSet.ncard := by
    intro K
    have hsum_f : (∑ H : _root_.SimpleGraph (Fin n'),
        pH H * (if Disjoint K.edgeSet H.edgeSet then (1 : ℝ) else 0)) =
        ∑ H ∈ Finset.univ.filter
          (· ∈ {G : _root_.SimpleGraph (Fin n') | Disjoint K.edgeSet G.edgeSet}), pH H := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun H _ ↦ by
        simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
    rw [hsum_f, ← hpH_sum]
    have h := _root_.SimpleGraph.binomialRandom_real_le_inter_disjoint q
      (H₁ := (⊥ : _root_.SimpleGraph (Fin n'))) (H₂ := K)
      (Set.toFinite _) (Set.toFinite _) (by simp)
    simpa using h
  let p₀ : ℝ := (1 - (q : ℝ)) ^ (q₀ * k₀.choose 2)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; rw [h1q_exp]; positivity
  let M₁ : ℝ := ∑ H : _root_.SimpleGraph (Fin n'), pH H * W H
  have hM₁_eq : M₁ = (#Bal : ℝ) * p₀ := by
    dsimp [M₁, W]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ c ∈ Bal,
        (∑ H : _root_.SimpleGraph (Fin n'), pH H * indProper c H) = p₀ := by
      intro c hc
      rw [hdisj_prob (monoG c), hnc_bal c hc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  let M₂ : ℝ := ∑ H : _root_.SimpleGraph (Fin n'), pH H * W H ^ 2
  let S_pos := (Finset.univ : Finset (_root_.SimpleGraph (Fin n'))).filter (fun H ↦ 0 < W H)
  have hCS : M₁ ^ 2 ≤ (G(Fin n', q)).real {H | H.Colorable q₀} * M₂ := by
    have hM₁_S : M₁ = ∑ H ∈ S_pos, Real.sqrt (pH H) * (Real.sqrt (pH H) * W H) := by
      dsimp [M₁]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun H ↦ 0 < W H)]
      have hzero : (∑ H ∈ Finset.univ.filter (fun H ↦ ¬ 0 < W H), pH H * W H) = 0 :=
        Finset.sum_eq_zero fun H hH ↦ by
          have hw0 : W H = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hH).2) (hW_nn H)
          rw [hw0, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hpH_nn H)]
    rw [hM₁_S]
    have hcs := finset_cauchy_schwarz S_pos (fun H ↦ Real.sqrt (pH H))
      (fun H ↦ Real.sqrt (pH H) * W H)
    have h1 : (∑ H ∈ S_pos, Real.sqrt (pH H) ^ 2) ≤
        (G(Fin n', q)).real {H | H.Colorable q₀} := by
      have hsq : (∑ H ∈ S_pos, Real.sqrt (pH H) ^ 2) = ∑ H ∈ S_pos, pH H :=
        Finset.sum_congr rfl fun H _ ↦ Real.sq_sqrt (hpH_nn H)
      rw [hsq, hpH_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun H _ _ ↦ hpH_nn H
      intro H hH
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ H, hcol_of_W H (Finset.mem_filter.mp hH).2⟩
    have h2 : (∑ H ∈ S_pos, (Real.sqrt (pH H) * W H) ^ 2) ≤ M₂ := by
      have hsq : (∑ H ∈ S_pos, (Real.sqrt (pH H) * W H) ^ 2) = ∑ H ∈ S_pos, pH H * W H ^ 2 :=
        Finset.sum_congr rfl fun H _ ↦ by rw [mul_pow, Real.sq_sqrt (hpH_nn H)]
      rw [hsq]
      exact Finset.sum_le_univ_sum_of_nonneg fun H ↦ mul_nonneg (hpH_nn H) (sq_nonneg _)
    exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      measureReal_nonneg)
  let w : ℕ → ℝ := fun s ↦ Real.exp (b * (s.choose 2 : ℝ))
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ (Real.exp_pos _).le
  have hM₂_pair : M₂ = ∑ c₁ ∈ Bal, ∑ c₂ ∈ Bal,
      (1 - (q : ℝ)) ^ ((monoG c₁ ⊔ monoG c₂).edgeSet.ncard) := by
    have hW2 : ∀ H, pH H * W H ^ 2 =
        ∑ c₁ ∈ Bal, ∑ c₂ ∈ Bal,
          pH H * (if Disjoint (monoG c₁ ⊔ monoG c₂).edgeSet H.edgeSet then 1 else 0) := by
      intro H
      dsimp [W]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      rw [_root_.SimpleGraph.edgeSet_sup, Set.disjoint_union_left]
      dsimp [indProper]
      by_cases h1 : Disjoint (monoG c₁).edgeSet H.edgeSet <;>
        by_cases h2 : Disjoint (monoG c₂).edgeSet H.edgeSet <;> simp [h1, h2]
    dsimp [M₂]
    simp_rw [hW2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    exact hdisj_prob (monoG c₁ ⊔ monoG c₂)
  have hrow_factor : ∀ c₁ ∈ Bal,
      (∑ c₂ ∈ Bal, (1 - (q : ℝ)) ^ ((monoG c₁ ⊔ monoG c₂).edgeSet.ncard)) ≤
      p₀ ^ 2 * (∑ g : Fin k₀ → Fin q₀, ∏ j : Fin q₀,
        w #(Finset.univ.filter (fun r ↦ g r = j))) ^ q₀ := by
    intro c₁ hc₁
    have hpair_val : ∀ c₂ : Fin n' → Fin q₀,
        c₂ ∈ Bal →
        (1 - (q : ℝ)) ^ ((monoG c₁ ⊔ monoG c₂).edgeSet.ncard) =
        p₀ ^ 2 * ∏ i : Fin q₀, ∏ j : Fin q₀,
          w #(Finset.univ.filter (fun v ↦ c₁ v = i ∧ c₂ v = j)) := by
      intro c₂ hc₂
      have hinter_eq : (monoG c₁).edgeSet ∩ (monoG c₂).edgeSet =
          ((⊤ : _root_.SimpleGraph (Fin n')).monoEdgeGraph (fun v ↦ (c₁ v, c₂ v))).edgeSet := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        simp only [monoG, Set.mem_inter_iff, _root_.SimpleGraph.mem_edgeSet,
          _root_.SimpleGraph.monoEdgeGraph_adj, _root_.SimpleGraph.top_adj, Prod.mk.injEq]
        tauto
      have hun_inter := Set.ncard_union_add_ncard_inter (monoG c₁).edgeSet (monoG c₂).edgeSet
        (Set.toFinite _) (Set.toFinite _)
      rw [← _root_.SimpleGraph.edgeSet_sup, hnc_bal c₁ hc₁, hnc_bal c₂ hc₂, hinter_eq,
        ncard_monoEdgeGraph_top_eq_sum_choose] at hun_inter
      have hle_sum : (∑ p : Fin q₀ × Fin q₀,
          (#(Finset.univ.filter (fun v ↦ (c₁ v, c₂ v) = p))).choose 2) ≤
          2 * (q₀ * k₀.choose 2) := by omega
      have hnc_sup : (monoG c₁ ⊔ monoG c₂).edgeSet.ncard =
          2 * (q₀ * k₀.choose 2) - ∑ p : Fin q₀ × Fin q₀,
            (#(Finset.univ.filter (fun v ↦ (c₁ v, c₂ v) = p))).choose 2 := by omega
      rw [hnc_sup]
      have hp₀_exp : p₀ ^ 2 = Real.exp (-b * (2 * (q₀ * k₀.choose 2) : ℕ)) := by
        dsimp [p₀]
        rw [h1q_exp, ← pow_mul, mul_comm (q₀ * k₀.choose 2) 2, ← Real.exp_nat_mul]
        congr 1; ring
      rw [h1q_exp, ← Real.exp_nat_mul, Nat.cast_sub hle_sum, hp₀_exp, Fintype.sum_prod_type]
      simp_rw [w, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      have hfilt_prod : ∀ x y : Fin q₀,
          Finset.univ.filter (fun v ↦ (c₁ v, c₂ v) = (x, y)) =
            Finset.univ.filter (fun v ↦ c₁ v = x ∧ c₂ v = y) :=
        fun _ _ ↦ Finset.filter_congr fun _ _ ↦ Prod.ext_iff
      have hsum_eq :
          ((∑ x : Fin q₀, ∑ y : Fin q₀,
            (#(Finset.univ.filter (fun v ↦ (c₁ v, c₂ v) = (x, y)))).choose 2 : ℕ) : ℝ) * (-b) =
          -(∑ i : Fin q₀, ∑ j : Fin q₀,
            b * ((#(Finset.univ.filter (fun v ↦ c₁ v = i ∧ c₂ v = j))).choose 2 : ℝ)) := by
        push_cast
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hfilt_prod i j]; ring
      rw [sub_mul, hsum_eq]
      ring
    have hdrop_Bal : (∑ c₂ ∈ Bal, (1 - (q : ℝ)) ^ ((monoG c₁ ⊔ monoG c₂).edgeSet.ncard)) ≤
        p₀ ^ 2 * ∑ c₂ : Fin n' → Fin q₀, ∏ i : Fin q₀, ∏ j : Fin q₀,
          w #(Finset.univ.filter (fun v ↦ c₁ v = i ∧ c₂ v = j)) := by
      rw [Finset.sum_congr rfl fun c₂ hc₂ ↦ hpair_val c₂ hc₂, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg p₀)
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hw_nn _
    refine hdrop_Bal.trans_eq ?_
    congr 1
    have hc₁_fib := (Finset.mem_filter.mp hc₁).2
    let ei : ∀ i : Fin q₀, Fin k₀ ≃ {v : Fin n' // c₁ v = i} := fun i ↦
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_of_subtype (Finset.univ.filter (fun v ↦ c₁ v = i)) (by simp)]
        exact hc₁_fib i)).symm
    let toFin : Fin q₀ × Fin k₀ → Fin n' := fun p ↦ (ei p.1 p.2).1
    have hbij : Function.Bijective toFin := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun p₁ p₂ heq ↦ ?_, by simp [hn']⟩
      have hi : p₁.1 = p₂.1 := by
        have h1 : c₁ (toFin p₁) = p₁.1 := (ei p₁.1 p₁.2).2
        have h2 : c₁ (toFin p₂) = p₂.1 := (ei p₂.1 p₂.2).2
        exact h1.symm.trans ((congrArg c₁ heq).trans h2)
      cases p₁; cases p₂
      dsimp at hi; subst hi
      exact Prod.ext rfl ((ei _).injective (Subtype.ext heq))
    let eqvV : Fin q₀ × Fin k₀ ≃ Fin n' := Equiv.ofBijective toFin hbij
    let eqvFn : (Fin n' → Fin q₀) ≃ (Fin q₀ → Fin k₀ → Fin q₀) :=
      { toFun := fun c₂ i r ↦ c₂ (eqvV (i, r))
        invFun := fun G v ↦ G (eqvV.symm v).1 (eqvV.symm v).2
        left_inv := fun c₂ ↦ funext fun v ↦ by simp
        right_inv := fun G ↦ funext fun i ↦ funext fun r ↦ by simp }
    have hcard_eq : ∀ (c₂ : Fin n' → Fin q₀) (i j : Fin q₀),
        #(Finset.univ.filter (fun v ↦ c₁ v = i ∧ c₂ v = j)) =
          #(Finset.univ.filter (fun r : Fin k₀ ↦ eqvFn c₂ i r = j)) := by
      intro c₂ i j
      symm
      refine Finset.card_bij (fun r _ ↦ (ei i r).1)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ei i r).2,
          (Finset.mem_filter.mp hr).2⟩)
        (fun r₁ _ r₂ _ h ↦ (ei i).injective (Subtype.ext h))
        (fun v hv ↦ ?_)
      obtain ⟨_, hv1, hv2⟩ := Finset.mem_filter.mp hv
      let r := (ei i).symm ⟨v, hv1⟩
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change c₂ (ei i r).1 = j
        rw [(ei i).apply_symm_apply]; exact hv2
      · rw [(ei i).apply_symm_apply]
    simp_rw [hcard_eq]
    rw [← eqvFn.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [← Fintype.prod_sum (fun (_ : Fin q₀) (g : Fin k₀ → Fin q₀) ↦
      ∏ j : Fin q₀, w #(Finset.univ.filter (fun r ↦ g r = j))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨lam, hlam_def⟩ : ∃ x : ℝ, x = (k₀ : ℝ) / (q₀ : ℝ) := ⟨_, rfl⟩
  have hlam_nn : 0 ≤ lam := by rw [hlam_def]; positivity
  let S₁ := ∑ s ∈ Finset.range (k₀ + 1),
    Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) * w s
  have hrow_poiss : (∑ g : Fin k₀ → Fin q₀,
      ∏ j : Fin q₀, w #(Finset.univ.filter (fun r ↦ g r = j))) ≤
      (q₀ : ℝ) ^ k₀ * (Real.exp 1 * (k₀ : ℝ)) * S₁ ^ q₀ := by
    have hmp := multinomial_poissonization_le q₀ k₀ hw_nn hlam_nn
    have hfac_hi := factorial_le_exp_mul_self_mul hk₀1
    have hS₁_pow : (∑ s ∈ Finset.range (k₀ + 1), w s * lam ^ s / (s.factorial : ℝ)) ^ q₀ =
        Real.exp (k₀ : ℝ) * S₁ ^ q₀ := by
      have hS₁_rew : S₁ = Real.exp (-lam) *
          ∑ s ∈ Finset.range (k₀ + 1), w s * lam ^ s / (s.factorial : ℝ) := by
        dsimp [S₁]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      have hexp_k : Real.exp (k₀ : ℝ) * Real.exp (-lam) ^ q₀ = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, hlam_def, mul_neg,
          mul_div_cancel₀ _ hq₀_pos.ne', add_neg_cancel, Real.exp_zero]
      rw [hS₁_rew, mul_pow, ← mul_assoc, hexp_k, one_mul]
    rw [hS₁_pow] at hmp
    have hcoef_ge : (1 / ((q₀ : ℝ) ^ k₀ * (Real.exp 1 * (k₀ : ℝ)))) * Real.exp (k₀ : ℝ) ≤
        lam ^ k₀ / (k₀.factorial : ℝ) := by
      have hexp_pow : Real.exp (k₀ : ℝ) = (Real.exp 1) ^ k₀ := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hlam_def, div_pow, hexp_pow]
      have h1 : (k₀ : ℝ) ^ k₀ / (Real.exp 1 * (k₀ : ℝ) * ((k₀ : ℝ) / Real.exp 1) ^ k₀) ≤
          (k₀ : ℝ) ^ k₀ / (k₀.factorial : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg hk₀_pos.le k₀) (by positivity) hfac_hi
      have h2 : (1 / ((q₀ : ℝ) ^ k₀ * (Real.exp 1 * (k₀ : ℝ)))) * (Real.exp 1) ^ k₀ =
          ((k₀ : ℝ) ^ k₀ / (Real.exp 1 * (k₀ : ℝ) * ((k₀ : ℝ) / Real.exp 1) ^ k₀)) /
            (q₀ : ℝ) ^ k₀ := by
        rw [div_pow]
        field_simp [hq₀_pos.ne', hk₀_pos.ne', (Real.exp_pos 1).ne']
      rw [h2]
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (by
        rw [div_div, mul_comm ((k₀.factorial : ℝ)), ← div_div])
    have hsum_nn : 0 ≤ ∑ g : Fin k₀ → Fin q₀,
        ∏ j : Fin q₀, w #(Finset.univ.filter (fun r ↦ g r = j)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hw_nn _
    have hm1 := (mul_le_mul_of_nonneg_right hcoef_ge hsum_nn).trans hmp
    have hc_pos : 0 < (q₀ : ℝ) ^ k₀ * (Real.exp 1 * (k₀ : ℝ)) := by positivity
    have hm2 := mul_le_mul_of_nonneg_left hm1 hc_pos.le
    have hcan1 : (q₀ : ℝ) ^ k₀ * (Real.exp 1 * (k₀ : ℝ)) *
        (1 / ((q₀ : ℝ) ^ k₀ * (Real.exp 1 * (k₀ : ℝ))) * Real.exp (k₀ : ℝ) *
          ∑ g : Fin k₀ → Fin q₀, ∏ j : Fin q₀, w #(Finset.univ.filter (fun r ↦ g r = j))) =
        Real.exp (k₀ : ℝ) *
          ∑ g : Fin k₀ → Fin q₀, ∏ j : Fin q₀, w #(Finset.univ.filter (fun r ↦ g r = j)) := by
      field_simp [hc_pos.ne']
    rw [hcan1] at hm2
    exact le_of_mul_le_mul_left (hm2.trans_eq (by ring)) (Real.exp_pos _)
  have hS₁_pos : 0 < S₁ := by
    have h0_mem : 0 ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (Nat.succ_pos k₀)
    have h0_le : Real.exp (-lam) * (lam ^ 0 / ((0 : ℕ).factorial : ℝ)) * w 0 ≤ S₁ :=
      Finset.single_le_sum (f := fun s : ℕ ↦
        Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) * w s)
        (fun s _ ↦ by dsimp [w]; positivity) h0_mem
    have h0_pos : 0 < Real.exp (-lam) * (lam ^ 0 / ((0 : ℕ).factorial : ℝ)) * w 0 := by
      dsimp [w]; positivity
    exact h0_pos.trans_le h0_le
  have hM₂_bound : M₂ ≤
      (#Bal : ℝ) * p₀ ^ 2 * (q₀ : ℝ) ^ n' * (Real.exp 1 * (k₀ : ℝ)) ^ q₀ * S₁ ^ (q₀ ^ 2) := by
    have hpow_row : (∑ g : Fin k₀ → Fin q₀,
        ∏ j : Fin q₀, w #(Finset.univ.filter (fun r ↦ g r = j))) ^ q₀ ≤
        (q₀ : ℝ) ^ n' * (Real.exp 1 * (k₀ : ℝ)) ^ q₀ * S₁ ^ (q₀ ^ 2) := by
      calc (∑ g : Fin k₀ → Fin q₀,
            ∏ j : Fin q₀, w #(Finset.univ.filter (fun r ↦ g r = j))) ^ q₀
          ≤ ((q₀ : ℝ) ^ k₀ * (Real.exp 1 * (k₀ : ℝ)) * S₁ ^ q₀) ^ q₀ :=
            pow_le_pow_left₀
              (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hw_nn _) hrow_poiss q₀
        _ = (q₀ : ℝ) ^ n' * (Real.exp 1 * (k₀ : ℝ)) ^ q₀ * S₁ ^ (q₀ ^ 2) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k₀ q₀, ← hn', sq]
    rw [hM₂_pair]
    calc (∑ c₁ ∈ Bal, ∑ c₂ ∈ Bal, (1 - (q : ℝ)) ^ ((monoG c₁ ⊔ monoG c₂).edgeSet.ncard))
        ≤ ∑ _c₁ ∈ Bal,
            p₀ ^ 2 * ((q₀ : ℝ) ^ n' * (Real.exp 1 * (k₀ : ℝ)) ^ q₀ * S₁ ^ (q₀ ^ 2)) :=
          Finset.sum_le_sum fun c₁ hc₁ ↦
            (hrow_factor c₁ hc₁).trans (mul_le_mul_of_nonneg_left hpow_row (sq_nonneg p₀))
      _ = (#Bal : ℝ) * p₀ ^ 2 * (q₀ : ℝ) ^ n' * (Real.exp 1 * (k₀ : ℝ)) ^ q₀ * S₁ ^ (q₀ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hM₂_le_M₁ : M₂ ≤ M₁ ^ 2 * ((Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * S₁ ^ (q₀ ^ 2)) := by
    have hqn_le : (q₀ : ℝ) ^ n' ≤ (#Bal : ℝ) * (Real.exp 1 * (k₀ : ℝ)) ^ q₀ :=
      (div_le_iff₀ (by positivity)).mp hBal_ge
    have hBal_p0_nn : 0 ≤ (#Bal : ℝ) * p₀ ^ 2 := mul_nonneg hBal_pos.le (sq_nonneg p₀)
    have hek_pow_nn : 0 ≤ (Real.exp 1 * (k₀ : ℝ)) ^ q₀ := by positivity
    calc M₂
        ≤ (#Bal : ℝ) * p₀ ^ 2 * ((#Bal : ℝ) * (Real.exp 1 * (k₀ : ℝ)) ^ q₀) *
            (Real.exp 1 * (k₀ : ℝ)) ^ q₀ * S₁ ^ (q₀ ^ 2) :=
          hM₂_bound.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqn_le hBal_p0_nn) hek_pow_nn) (by positivity))
      _ = M₁ ^ 2 * ((Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * S₁ ^ (q₀ ^ 2)) := by
          rw [hM₁_eq, mul_comm 2 q₀, pow_mul]; ring
  have hM₁_sq_pos : 0 < M₁ ^ 2 := by rw [hM₁_eq]; exact pow_pos (mul_pos hBal_pos hp₀_pos) 2
  have hcomb : M₁ ^ 2 ≤
      ((G(Fin n', q)).real {H | H.Colorable q₀} *
        ((Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * S₁ ^ (q₀ ^ 2))) * M₁ ^ 2 := by
    calc M₁ ^ 2 ≤ (G(Fin n', q)).real {H | H.Colorable q₀} * M₂ := hCS
      _ ≤ (G(Fin n', q)).real {H | H.Colorable q₀} *
            (M₁ ^ 2 * ((Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * S₁ ^ (q₀ ^ 2))) :=
          mul_le_mul_of_nonneg_left hM₂_le_M₁ measureReal_nonneg
      _ = _ := by ring
  have h1_le : 1 ≤ (G(Fin n', q)).real {H | H.Colorable q₀} *
      ((Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * S₁ ^ (q₀ ^ 2)) :=
    le_of_mul_le_mul_right (by rwa [one_mul]) hM₁_sq_pos
  have hden_pos : 0 < (Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * S₁ ^ (q₀ ^ 2) := by positivity
  dsimp only [S₁, w] at hden_pos h1_le
  rw [hlam_def] at hden_pos h1_le
  exact (inv_le_iff_one_le_mul₀ hden_pos).mpr h1_le

/-- **Balanced proper-coloring second-moment lower bound**: for `q₀, k₀ ≥ 1` and `n' = q₀ * k₀`,
under `1 - q = exp (-b)`, `b > 0`, `b * (4 * log q₀ + 3) ^ 2 ≤ 1`, and
`e * (b * k₀ / 2) * exp (b * k₀ / 2) ≤ q₀ / 2`, `G(Fin n', q)` is properly `q₀`-colorable with
probability at least `((e * k₀) ^ (2 * q₀) * exp (2 * exp 4 * b * k₀ ^ 2 + 1))⁻¹`. -/
public theorem balanced_second_moment_colorable_lower {q₀ k₀ n' : ℕ}
    (hq₀1 : 1 ≤ q₀) (hk₀1 : 1 ≤ k₀) (hn' : n' = q₀ * k₀) (q : unitInterval) {b : ℝ}
    (h1q_exp : 1 - (q : ℝ) = Real.exp (-b)) (hb_pos : 0 < b)
    (hb_tail : b * (4 * Real.log (q₀ : ℝ) + 3) ^ 2 ≤ 1)
    (hb_overlap : Real.exp 1 * (b * (k₀ : ℝ) / 2) * Real.exp (b * (k₀ : ℝ) / 2) ≤ (q₀ : ℝ) / 2) :
    ((Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * Real.exp (2 * Real.exp 4 * b * (k₀ : ℝ) ^ 2 + 1))⁻¹ ≤
      (G(Fin n', q)).real {H : _root_.SimpleGraph (Fin n') | H.Colorable q₀} := by
  have hq₀_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀1
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀1
  have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀1
  let lam : ℝ := (k₀ : ℝ) / (q₀ : ℝ)
  let ε : ℝ := 1 / (q₀ : ℝ) ^ 2
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 := by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hq₀_ge1
  have h2_div_ε : 2 / ε = 2 * (q₀ : ℝ) ^ 2 := by
    dsimp [ε]; field_simp [hq₀_pos.ne']
  have hb_tail' : b * (2 * Real.log (2 / ε) + 1) ^ 2 ≤ 1 := by
    have hlog2_le1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have hlog_eq : Real.log (2 / ε) = Real.log 2 + 2 * Real.log (q₀ : ℝ) := by
      rw [h2_div_ε, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have hlog_nn : 0 ≤ Real.log (2 / ε) :=
      Real.log_nonneg (by rw [h2_div_ε]; nlinarith [one_le_pow₀ (n := 2) hq₀_ge1])
    have hlin : 2 * Real.log (2 / ε) + 1 ≤ 4 * Real.log (q₀ : ℝ) + 3 := by
      rw [hlog_eq]; linarith
    have hsq : (2 * Real.log (2 / ε) + 1) ^ 2 ≤ (4 * Real.log (q₀ : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlin 2
    exact (mul_le_mul_of_nonneg_left hsq hb_pos.le).trans hb_tail
  have h_overlap' : Real.exp 1 * lam * (b / 2) * Real.exp (b * (k₀ : ℝ) / 2) ≤ 1 / 2 := by
    have hrew : Real.exp 1 * lam * (b / 2) * Real.exp (b * (k₀ : ℝ) / 2) =
        (Real.exp 1 * (b * (k₀ : ℝ) / 2) * Real.exp (b * (k₀ : ℝ) / 2)) / (q₀ : ℝ) := by
      dsimp [lam]; ring
    rw [hrew, div_le_iff₀ hq₀_pos]
    linarith
  have hS := poissonized_quadratic_mgf_le k₀ hb_pos hlam_nn hε_pos hε_le hb_tail' h_overlap'
  let S : ℝ := ∑ s ∈ Finset.range (k₀ + 1),
    Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) * Real.exp (b * (s.choose 2 : ℝ))
  have hS_pos : 0 < S := by
    have h0_mem : 0 ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (Nat.succ_pos k₀)
    have h0_le : Real.exp (-lam) * (lam ^ 0 / ((0 : ℕ).factorial : ℝ)) *
        Real.exp (b * ((0 : ℕ).choose 2 : ℝ)) ≤ S :=
      Finset.single_le_sum (f := fun s : ℕ ↦
        Real.exp (-lam) * (lam ^ s / (s.factorial : ℝ)) * Real.exp (b * (s.choose 2 : ℝ)))
        (fun s _ ↦ by positivity) h0_mem
    have h0_pos : 0 < Real.exp (-lam) * (lam ^ 0 / ((0 : ℕ).factorial : ℝ)) *
        Real.exp (b * ((0 : ℕ).choose 2 : ℝ)) := by positivity
    exact h0_pos.trans_le h0_le
  have hS_pow : S ^ (q₀ ^ 2) ≤ Real.exp (2 * Real.exp 4 * b * (k₀ : ℝ) ^ 2 + 1) := by
    calc S ^ (q₀ ^ 2)
        ≤ (Real.exp (2 * Real.exp 4 * b * lam ^ 2 + ε)) ^ (q₀ ^ 2) :=
          pow_le_pow_left₀ hS_pos.le hS (q₀ ^ 2)
      _ = Real.exp (2 * Real.exp 4 * b * (k₀ : ℝ) ^ 2 + 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp [lam, ε]
          push_cast
          field_simp [hq₀_pos.ne']
  have hden_le : (Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * S ^ (q₀ ^ 2) ≤
      (Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * Real.exp (2 * Real.exp 4 * b * (k₀ : ℝ) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left hS_pow (by positivity)
  have hinv_le : ((Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) *
      Real.exp (2 * Real.exp 4 * b * (k₀ : ℝ) ^ 2 + 1))⁻¹ ≤
      ((Real.exp 1 * (k₀ : ℝ)) ^ (2 * q₀) * S ^ (q₀ ^ 2))⁻¹ :=
    inv_anti₀ (by positivity) hden_le
  exact hinv_le.trans (balanced_second_moment_colorable_lower_poissonized hq₀1 hk₀1 hn' q h1q_exp)

end SecondMoment

end PaperLib.SimpleGraph
