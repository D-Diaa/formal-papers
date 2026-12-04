/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Diophantine.Markoff.ModularGraph

import Mathlib.FieldTheory.Finite.Basic
import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.Diophantine.Markoff.ChenDivisibility

/-!
# Strong Approximation and Giant Components Modulo Primes

This module declares, in `namespace PaperLib.NumberTheory.Diophantine`, the canonical external
strong-approximation pillar governing the modular Markoff solution graphs `genMarkoffGraph` over
prime-order finite fields `ZMod p`, together with its `@[megatheorem_corollary]` consequences
(including Bourgain–Gamburd–Sarnak's power-saving and `(log p) ^ (1 / 3)` bounds deduced from
Konyagin–Shparlinski–Vyugin, and Chen's eventual connectedness of `genMarkoffGraph (3 : ZMod p) 0`
obtained by combining BGS with `chen_dvd_card_connectedComponent_markoff` from
`PaperLib.NumberTheory.Diophantine.Markoff.ChenDivisibility`), as well as unconditional base-case
and hypothesis-sharpness theorems under standard Lean axioms.

## Main results

- **Canonical megatheorem**:
  - `konyaginShparlinskiVyugin_markoff_mod_prime`: subexponential giant-component bound
    `exp ((log p) ^ (1 / 2 + δ))` uniformly across all non-Cayley shifts `B : ZMod p`
    (`9 * B ≠ 4`), together with the improved minimum-component-size bound `c * (log p) ^ (7 / 9)`
    at `B = 0`.
- **Proved `@[megatheorem_corollary]` consequences**:
  - `bourgainGamburdSarnak_markoff_mod_prime` and
    `bourgainGamburdSarnak_markoff_mod_prime_large`: strict and weak (`AllComponentsLarge`)
    Bourgain–Gamburd–Sarnak `p ^ ε` and `(log p) ^ (1 / 3)` bounds, deduced from
    `konyaginShparlinskiVyugin_markoff_mod_prime`.
  - `hasGiantComponent_genMarkoffGraph_exp`: transfer of the subexponential KSV giant
    component bound to general `genMarkoffGraph A B` with `A ≠ 0` and `A ^ 2 * B ≠ 4`.
  - `hasGiantComponent_genMarkoffGraph_pow` and
    `hasGiantComponent_genMarkoffGraph_general_pow`: uniform power-saving `p ^ ε` giant
    component bounds across all non-Cayley parameters, deduced from KSV at `δ = 1 / 4`.
  - `allComponentsStrictLarge_genMarkoffGraph_zero_pow` and
    `allComponentsStrictLarge_genMarkoffGraph_zero_exp`: transfer of minimum-component
    bounds to `genMarkoffGraph A 0` for arbitrary `A ≠ 0`.
  - `eventually_baragarBgsConjectureAt` and
    `finite_setOf_prime_not_baragarBgsConjectureAt`: Chen's resolution of the
    Baragar–Bourgain–Gamburd–Sarnak conjecture for all sufficiently large primes (at most finitely
    many prime exceptions), combining `bourgainGamburdSarnak_markoff_mod_prime` with the
    unconditional divisibility theorem `chen_dvd_card_connectedComponent_markoff` (proved under
    standard Lean axioms in `PaperLib.NumberTheory.Diophantine.Markoff.ChenDivisibility`).
- **Unconditional base-case and hypothesis-sharpness theorems (standard Lean axioms)**:
  - `hasGiantComponent_genMarkoffGraph_three_zero_five` and
    `allComponentsStrictLarge_genMarkoffGraph_three_zero_five`: concrete `p = 5`, `B = 0`
    witnesses satisfying both KSV/BGS component bounds unconditionally.
  - `not_ksv_hasGiantComponent_without_nonCayley`: refutation of the uniform subexponential
    giant-component bound when the non-Cayley condition `(9 : ZMod p) * B ≠ 4` is dropped.
  - `not_ksv_allComponentsStrictLarge_of_nonCayley`: refutation of the uniform
    `c * (log p) ^ (7 / 9)` minimum-component bound across non-Cayley shifts (`B = 1`),
    showing that the restriction `B = 0` is sharp.

## Implementation notes

Small-prime base cases (`p ∈ {2, 3, 5}`) and foundational hypothesis-sharpness estimates (failure
of `p ∣ ConnectedComponent.card C` at `p = 3`, small components at `A = 0` and `B = 1`, and the
`9 * B = 4` Cayley cubic splitting) are proved unconditionally under standard Lean axioms in
`PaperLib.NumberTheory.Diophantine.Markoff.ModularGraph` and specialized here to the exact
KSV/BGS predicates.

## References

* J. Bourgain, A. Gamburd, and P. Sarnak (2016), *Markoff triples and strong approximation*,
  C. R. Math. Acad. Sci. Paris **354**, no. 2, 131–135, DOI: 10.1016/j.crma.2015.12.006.
* W. Y. Chen (2024), *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. (2) **199**, no. 1, 301–443, DOI: 10.4007/annals.2024.199.1.5.
* S. V. Konyagin, S. V. Makarychev, I. E. Shparlinski, and I. V. Vyugin (2020), *On the structure
  of graphs of Markoff triples*, Quart. J. Math. **71**, 637–648, DOI: 10.1093/qmathj/haz055.
* S. V. Konyagin, I. E. Shparlinski, and I. V. Vyugin (2022), *Polynomial Equations in Subgroups
  and Applications*, in *Analysis at Large*, Springer, 273–297,
  DOI: 10.1007/978-3-031-05331-3_12.
-/

public section

namespace PaperLib.NumberTheory.Diophantine

open PaperLib.SimpleGraph

/-! ### 1. Canonical Megatheorem Pillar -/

/-- **Konyagin–Shparlinski–Vyugin theorem on shifted modular Markoff graphs**: there exists an
absolute constant `c > 0` such that for every `δ > 0`, there exists `p₀` such that for every prime
`p ≥ p₀`:
1. for every non-Cayley shift `B : ZMod p` (`(9 : ZMod p) * B ≠ 4`),
   `genMarkoffGraph (3 : ZMod p) B` possesses a giant connected component whose complement has
   cardinality at most `exp ((log p) ^ (1 / 2 + δ))`; and
2. at `B = 0`, every connected component of `genMarkoffGraph (3 : ZMod p) 0` has cardinality
   strictly greater than `c * (log p) ^ (7 / 9)`.

References:
* S. V. Konyagin, S. V. Makarychev, I. E. Shparlinski, and I. V. Vyugin (2020), *On the structure
  of graphs of Markoff triples*, Quart. J. Math. **71**, 637–648, DOI: 10.1093/qmathj/haz055.
* S. V. Konyagin, I. E. Shparlinski, and I. V. Vyugin (2022), *Polynomial Equations in Subgroups
  and Applications*, in *Analysis at Large*, Springer, 273–297,
  DOI: 10.1007/978-3-031-05331-3_12, Theorems 1.1 and 1.2 and Remark 1.7. -/
megatheorem konyaginShparlinskiVyugin_markoff_mod_prime :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      (∀ B : ZMod p, (9 : ZMod p) * B ≠ 4 →
        HasGiantComponent (genMarkoffGraph (3 : ZMod p) B)
          (Real.exp ((Real.log p) ^ ((1 : ℝ) / 2 + δ)))) ∧
        AllComponentsStrictLarge (genMarkoffGraph (3 : ZMod p) (0 : ZMod p))
          (c * (Real.log p) ^ ((7 : ℝ) / 9))

/-! ### 2. Helper Inequalities (under standard Lean axioms) -/

private lemma zmod_three_ne_zero_of_ne {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    (3 : ZMod p) ≠ 0 :=
  fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)))

private lemma exp_log_rpow_three_quarters_le_rpow {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp2 : 2 ≤ p) (hlog : max 1 ((1 / ε) ^ (4 : ℕ)) ≤ Real.log (p : ℝ)) :
    Real.exp ((Real.log (p : ℝ)) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 4)) ≤ (p : ℝ) ^ ε := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hL_ge_one : (1 : ℝ) ≤ Real.log (p : ℝ) := (le_max_left _ _).trans hlog
  have hL_pos : 0 < Real.log (p : ℝ) := by linarith
  have hL_ge_pow : (1 / ε) ^ (4 : ℕ) ≤ Real.log (p : ℝ) := (le_max_right _ _).trans hlog
  set u : ℝ := (Real.log (p : ℝ)) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hL_pos _
  have hinv_le_u : 1 / ε ≤ u := by
    have hpow := Real.rpow_le_rpow (by positivity) hL_ge_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h1 : ((1 / ε) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 1 / ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have h1_le_eu : 1 ≤ ε * u := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le_u hε.le
    rwa [mul_one_div_cancel hε.ne'] at hmul
  have hu3 : u ^ (3 : ℕ) = (Real.log (p : ℝ)) ^ ((3 : ℝ) / 4) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
    norm_num
  have hu4 : u ^ (4 : ℕ) = Real.log (p : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
    norm_num
  have hexp_le : (Real.log (p : ℝ)) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 4) ≤ Real.log (p : ℝ) * ε := by
    rw [show (1 : ℝ) / 2 + (1 : ℝ) / 4 = (3 : ℝ) / 4 by norm_num, ← hu3, ← hu4]
    have hmul := mul_le_mul_of_nonneg_right h1_le_eu (pow_nonneg hu_pos.le 3)
    linarith [show (ε * u) * u ^ (3 : ℕ) = u ^ (4 : ℕ) * ε by ring, one_mul (u ^ (3 : ℕ))]
  rw [Real.rpow_def_of_pos hp_pos]
  exact Real.exp_le_exp.mpr hexp_le

/-! ### 3. Proved `@[megatheorem_corollary]` Consequences -/

/-- **Bourgain–Gamburd–Sarnak theorem on modular Markoff graphs**: for every `ε > 0`, there exists
`p₀` such that for every prime `p ≥ p₀`, the modular Markoff graph
`genMarkoffGraph (3 : ZMod p) (0 : ZMod p)` possesses a giant connected component whose complement
has cardinality at most `p ^ ε`, and every connected component has cardinality strictly greater
than `(log p) ^ (1 / 3)`. Deduced here from `konyaginShparlinskiVyugin_markoff_mod_prime`.

Reference:
* J. Bourgain, A. Gamburd, and P. Sarnak (2016), *Markoff triples and strong approximation*,
  C. R. Math. Acad. Sci. Paris **354**, no. 2, 131–135, DOI: 10.1016/j.crma.2015.12.006,
  Theorems 1 and 2. -/
@[megatheorem_corollary]
theorem bourgainGamburdSarnak_markoff_mod_prime :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      HasGiantComponent (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)) ((p : ℝ) ^ ε) ∧
        AllComponentsStrictLarge (genMarkoffGraph (3 : ZMod p) (0 : ZMod p))
          ((Real.log p) ^ ((1 : ℝ) / 3)) := by
  intro ε hε
  obtain ⟨c, hc, hksv⟩ := konyaginShparlinskiVyugin_markoff_mod_prime
  obtain ⟨p₀, hp₀⟩ := hksv ((1 : ℝ) / 4) (by norm_num)
  set L₁ : ℝ := max 1 ((1 / ε) ^ (4 : ℕ))
  set L₂ : ℝ := max 1 ((1 / c) ^ (3 : ℕ))
  refine ⟨max (max p₀ 5) (Nat.ceil (Real.exp (max L₁ L₂))), fun p _ hp ↦ ?_⟩
  have hp₀' : p₀ ≤ p := (le_max_left p₀ 5).trans ((le_max_left _ _).trans hp)
  have hp5 : 5 ≤ p := (le_max_right p₀ 5).trans ((le_max_left _ _).trans hp)
  have hexp : Real.exp (max L₁ L₂) ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp)
  have hlog : max L₁ L₂ ≤ Real.log (p : ℝ) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp)
  have hL₁ : L₁ ≤ Real.log (p : ℝ) := (le_max_left L₁ L₂).trans hlog
  have hL₂ : L₂ ≤ Real.log (p : ℝ) := (le_max_right L₁ L₂).trans hlog
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (p : ℝ) := (le_max_left _ _).trans hL₂
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hB : (9 : ZMod p) * (0 : ZMod p) ≠ 4 := by
    rw [mul_zero]
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h.symm)
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  have hgiant : HasGiantComponent (genMarkoffGraph (3 : ZMod p) 0) ((p : ℝ) ^ ε) :=
    ((hp₀ p hp₀').1 0 hB).mono (exp_log_rpow_three_quarters_le_rpow hε (by omega) hL₁)
  have hpow_le : (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) ≤ c * (Real.log (p : ℝ)) ^ ((7 : ℝ) / 9) := by
    have hinv_le : 1 / c ≤ (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) := by
      have h1 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL₂)
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    have h49 : (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) ≤ (Real.log (p : ℝ)) ^ ((4 : ℝ) / 9) :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge_one (by norm_num)
    have h1_le : 1 ≤ c * (Real.log (p : ℝ)) ^ ((4 : ℝ) / 9) := by
      have hm := mul_le_mul_of_nonneg_left (hinv_le.trans h49) hc.le
      rwa [mul_one_div_cancel hc.ne'] at hm
    have hmul := mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg hlog_pos.le ((1 : ℝ) / 3))
    rw [one_mul, mul_assoc, ← Real.rpow_add hlog_pos] at hmul
    rwa [show (4 : ℝ) / 9 + (1 : ℝ) / 3 = (7 : ℝ) / 9 by norm_num] at hmul
  exact ⟨hgiant, (hp₀ p hp₀').2.mono hpow_le⟩

/-- Weak (`AllComponentsLarge`) form of Bourgain–Gamburd–Sarnak modulo primes. -/
@[megatheorem_corollary]
theorem bourgainGamburdSarnak_markoff_mod_prime_large :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      HasGiantComponent (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)) ((p : ℝ) ^ ε) ∧
        AllComponentsLarge (genMarkoffGraph (3 : ZMod p) (0 : ZMod p))
          ((Real.log p) ^ ((1 : ℝ) / 3)) := by
  intro ε hε
  obtain ⟨p₀, hp₀⟩ := bourgainGamburdSarnak_markoff_mod_prime ε hε
  exact ⟨p₀, fun p _ hp ↦ ⟨(hp₀ p hp).1, (hp₀ p hp).2.allComponentsLarge⟩⟩

/-- Transfer of the subexponential Konyagin–Shparlinski–Vyugin giant-component bound via
`genMarkoffGraphIso` to all generalized Markoff graphs `genMarkoffGraph A B` over `ZMod p`
with `A ≠ 0` and non-Cayley discriminant `A ^ 2 * B ≠ 4`. -/
@[megatheorem_corollary]
theorem hasGiantComponent_genMarkoffGraph_exp :
    ∀ δ : ℝ, 0 < δ → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A B : ZMod p, A ≠ 0 → A ^ 2 * B ≠ 4 →
        HasGiantComponent (genMarkoffGraph A B)
          (Real.exp ((Real.log p) ^ ((1 : ℝ) / 2 + δ))) := by
  intro δ hδ
  obtain ⟨_, _, hksv⟩ := konyaginShparlinskiVyugin_markoff_mod_prime
  obtain ⟨p₀, hp₀⟩ := hksv δ hδ
  refine ⟨max p₀ 5, fun p _ hp A B hA hAB ↦ ?_⟩
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero_of_ne (by omega)
  have hnc : (9 : ZMod p) * ((A / 3) ^ 2 * B) ≠ 4 :=
    (nine_mul_div_three_sq_mul_ne_four_iff h3 A B).mpr hAB
  have hgiant := (hp₀ p ((le_max_left _ _).trans hp)).1 ((A / 3) ^ 2 * B) hnc
  exact hgiant.congr (genMarkoffGraphIso h3 hA B).symm

/-- Uniform power-saving giant-component bound across all non-Cayley shifts `B : ZMod p`
(`(9 : ZMod p) * B ≠ 4`), deduced from `konyaginShparlinskiVyugin_markoff_mod_prime` at
`δ = 1 / 4`. -/
@[megatheorem_corollary]
theorem hasGiantComponent_genMarkoffGraph_pow :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ B : ZMod p, (9 : ZMod p) * B ≠ 4 →
        HasGiantComponent (genMarkoffGraph (3 : ZMod p) B) ((p : ℝ) ^ ε) := by
  intro ε hε
  obtain ⟨_, _, hksv⟩ := konyaginShparlinskiVyugin_markoff_mod_prime
  obtain ⟨p₀, hp₀⟩ := hksv ((1 : ℝ) / 4) (by norm_num)
  set L₀ : ℝ := max 1 ((1 / ε) ^ (4 : ℕ))
  refine ⟨max (max p₀ 2) (Nat.ceil (Real.exp L₀)), fun p _ hp B hB ↦ ?_⟩
  have hp₀' : p₀ ≤ p := (le_max_left p₀ 2).trans ((le_max_left _ _).trans hp)
  have hp2 : 2 ≤ p := (le_max_right p₀ 2).trans ((le_max_left _ _).trans hp)
  have hexp : Real.exp L₀ ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp)
  have hlog : L₀ ≤ Real.log (p : ℝ) :=
    (Real.log_exp L₀).symm.trans_le (Real.log_le_log (Real.exp_pos L₀) hexp)
  exact ((hp₀ p hp₀').1 B hB).mono (exp_log_rpow_three_quarters_le_rpow hε hp2 hlog)

/-- General `A ≠ 0`, `A ^ 2 * B ≠ 4` uniform power-saving giant-component bound over `ZMod p`,
combining `hasGiantComponent_genMarkoffGraph_pow` with `genMarkoffGraphIso`. -/
@[megatheorem_corollary]
theorem hasGiantComponent_genMarkoffGraph_general_pow :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A B : ZMod p, A ≠ 0 → A ^ 2 * B ≠ 4 →
        HasGiantComponent (genMarkoffGraph A B) ((p : ℝ) ^ ε) := by
  intro ε hε
  obtain ⟨p₀, hp₀⟩ := hasGiantComponent_genMarkoffGraph_pow ε hε
  refine ⟨max p₀ 5, fun p _ hp A B hA hAB ↦ ?_⟩
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero_of_ne (by omega)
  have hnc : (9 : ZMod p) * ((A / 3) ^ 2 * B) ≠ 4 :=
    (nine_mul_div_three_sq_mul_ne_four_iff h3 A B).mpr hAB
  exact (hp₀ p ((le_max_left _ _).trans hp) _ hnc).congr (genMarkoffGraphIso h3 hA B).symm

/-- Transfer of the `(log p) ^ (1 / 3)` minimum-component-size bound at `B = 0` to arbitrary
`A ≠ 0` over `ZMod p`. -/
@[megatheorem_corollary]
theorem allComponentsStrictLarge_genMarkoffGraph_zero_pow :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : ZMod p, A ≠ 0 →
        AllComponentsStrictLarge (genMarkoffGraph A (0 : ZMod p))
          ((Real.log p) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨p₀, hp₀⟩ := bourgainGamburdSarnak_markoff_mod_prime 1 one_pos
  refine ⟨max p₀ 5, fun p _ hp A hA ↦ ?_⟩
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero_of_ne (by omega)
  have hlarge := (hp₀ p ((le_max_left _ _).trans hp)).2
  have h0 : (A / 3) ^ 2 * (0 : ZMod p) = 0 := mul_zero _
  exact (h0.symm ▸ hlarge).congr (genMarkoffGraphIso h3 hA 0).symm

/-- Transfer of the KSV `c * (log p) ^ (7 / 9)` minimum-component-size bound at `B = 0` to
arbitrary `A ≠ 0` over `ZMod p`. -/
@[megatheorem_corollary]
theorem allComponentsStrictLarge_genMarkoffGraph_zero_exp :
    ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : ZMod p, A ≠ 0 →
        AllComponentsStrictLarge (genMarkoffGraph A (0 : ZMod p))
          (c * (Real.log p) ^ ((7 : ℝ) / 9)) := by
  obtain ⟨c, hc, hksv⟩ := konyaginShparlinskiVyugin_markoff_mod_prime
  obtain ⟨p₀, hp₀⟩ := hksv 1 one_pos
  refine ⟨c, hc, max p₀ 5, fun p _ hp A hA ↦ ?_⟩
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero_of_ne (by omega)
  have hlarge := (hp₀ p ((le_max_left _ _).trans hp)).2
  have h0 : (A / 3) ^ 2 * (0 : ZMod p) = 0 := mul_zero _
  exact (h0.symm ▸ hlarge).congr (genMarkoffGraphIso h3 hA 0).symm

/-- **Chen's resolution of the Baragar–BGS conjecture for all sufficiently large primes.** There
exists a prime threshold `p₀` such that for every prime `p ≥ p₀`, the modular Markoff graph
`genMarkoffGraph (3 : ZMod p) (0 : ZMod p)` is connected (`BaragarBgsConjectureAt p`).

Reference:
* W. Y. Chen (2024), *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. (2) **199**, no. 1, 301–443, DOI: 10.4007/annals.2024.199.1.5. -/
@[megatheorem_corollary]
theorem eventually_baragarBgsConjectureAt :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p → BaragarBgsConjectureAt p := by
  obtain ⟨p₀, hp₀⟩ := bourgainGamburdSarnak_markoff_mod_prime ((1 : ℝ) / 2) (by norm_num)
  refine ⟨max p₀ 5, fun p hp hge ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp₀' : p₀ ≤ p := (le_max_left _ _).trans hge
  have hp5 : 5 ≤ p := (le_max_right _ _).trans hge
  obtain ⟨C, hC⟩ := (hp₀ p hp₀').1
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hrpow_lt : (p : ℝ) ^ ((1 : ℝ) / 2) < (p : ℝ) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hp_gt_one (by norm_num : (1 : ℝ) / 2 < 1)
    rwa [Real.rpow_one] at h
  have hcomp_lt : ConnectedComponent.complementCard C < p := by
    exact_mod_cast hC.trans_lt hrpow_lt
  exact connected_of_dvd_card_of_complementCard_lt C
    (chen_dvd_card_connectedComponent_markoff (by omega) (by omega)) hcomp_lt

/-- **Finiteness of exceptional primes for the Baragar–BGS conjecture.** At most finitely many
primes `p` can fail `BaragarBgsConjectureAt p`. -/
@[megatheorem_corollary]
theorem finite_setOf_prime_not_baragarBgsConjectureAt :
    {p : ℕ | p.Prime ∧ ¬ BaragarBgsConjectureAt p}.Finite := by
  obtain ⟨p₀, hp₀⟩ := eventually_baragarBgsConjectureAt
  refine (Set.finite_lt_nat p₀).subset fun p ⟨hp, hnot⟩ ↦ ?_
  by_contra hge
  exact hnot (hp₀ p hp (Nat.not_lt.mp hge))

/-! ### 4. Unconditional Base Cases and Hypothesis-Sharpness Witnesses -/

private lemma five_le_card_genMarkoffSetNonzero_zmod_five :
    5 ≤ Fintype.card (genMarkoffSetNonzero (3 : ZMod 5) (0 : ZMod 5)) := by
  let f : Fin 5 → genMarkoffSetNonzero (3 : ZMod 5) (0 : ZMod 5) := fun k ↦
    match k with
    | ⟨0, _⟩ => ⟨![1, 1, 1], by decide⟩
    | ⟨1, _⟩ => ⟨![1, 4, 4], by decide⟩
    | ⟨2, _⟩ => ⟨![4, 1, 4], by decide⟩
    | ⟨3, _⟩ => ⟨![4, 4, 1], by decide⟩
    | ⟨4, _⟩ => ⟨![2, 1, 1], by decide⟩
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)
  simpa using Fintype.card_le_of_injective f hf

/-- Unconditional base-case witness at `p = 5` and `B = 0`: `genMarkoffGraph (3 : ZMod 5) 0` is
connected and therefore satisfies the KSV subexponential giant-component bound for every `δ : ℝ`,
proved strictly under standard Lean axioms. -/
theorem hasGiantComponent_genMarkoffGraph_three_zero_five (δ : ℝ) :
    HasGiantComponent (genMarkoffGraph (3 : ZMod 5) (0 : ZMod 5))
      (Real.exp ((Real.log (5 : ℕ)) ^ ((1 : ℝ) / 2 + δ))) :=
  Connected.hasGiantComponent (baragarBgsConjectureAt_iff.mp baragarBgsConjectureAt_five)
    (Real.exp_pos _).le

/-- Unconditional base-case witness at `p = 5` and `B = 0`: every connected component of
`genMarkoffGraph (3 : ZMod 5) 0` has cardinality strictly greater than `(log 5) ^ (7 / 9)`
(the KSV minimum-component bound with constant `c = 1`), proved strictly under standard Lean
axioms. -/
theorem allComponentsStrictLarge_genMarkoffGraph_three_zero_five :
    AllComponentsStrictLarge (genMarkoffGraph (3 : ZMod 5) (0 : ZMod 5))
      ((Real.log (5 : ℕ)) ^ ((7 : ℝ) / 9)) := by
  rw [allComponentsStrictLarge_iff]
  intro C
  have hconn : (genMarkoffGraph (3 : ZMod 5) (0 : ZMod 5)).Connected :=
    baragarBgsConjectureAt_iff.mp baragarBgsConjectureAt_five
  have hcard : (5 : ℝ) ≤ (ConnectedComponent.card C : ℝ) := by
    rw [Connected.card_connectedComponent hconn C]
    exact_mod_cast five_le_card_genMarkoffSetNonzero_zmod_five
  have hlog_nonneg : 0 ≤ Real.log ((5 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have hlog_le : Real.log ((5 : ℕ) : ℝ) ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (5 : ℕ))
    norm_num at h ⊢
    exact h
  have hrpow_le : (Real.log ((5 : ℕ) : ℝ)) ^ ((7 : ℝ) / 9) ≤ 4 := by
    by_cases h1 : Real.log ((5 : ℕ) : ℝ) ≤ 1
    · calc (Real.log ((5 : ℕ) : ℝ)) ^ ((7 : ℝ) / 9)
          ≤ (1 : ℝ) ^ ((7 : ℝ) / 9) := Real.rpow_le_rpow hlog_nonneg h1 (by norm_num)
        _ = 1 := Real.one_rpow _
        _ ≤ 4 := by norm_num
    · have h1' : 1 ≤ Real.log ((5 : ℕ) : ℝ) := le_of_not_ge h1
      calc (Real.log ((5 : ℕ) : ℝ)) ^ ((7 : ℝ) / 9)
          ≤ (Real.log ((5 : ℕ) : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1' (by norm_num)
        _ = Real.log ((5 : ℕ) : ℝ) := Real.rpow_one _
        _ ≤ 4 := hlog_le
  linarith

/-- Sharpness of the non-Cayley hypothesis `(9 : ZMod p) * B ≠ 4` in
`konyaginShparlinskiVyugin_markoff_mod_prime`: dropping `(9 : ZMod p) * B ≠ 4` refutes the
uniform subexponential giant-component bound (since the Cayley cubic `9 * B = 4` splits into
components of complement size `≥ ((p - 3) / 2) * (p - 1)`), proved under standard Lean axioms. -/
theorem not_ksv_hasGiantComponent_without_nonCayley :
    ¬ ∀ δ : ℝ, 0 < δ → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ B : ZMod p, HasGiantComponent (genMarkoffGraph (3 : ZMod p) B)
        (Real.exp ((Real.log p) ^ ((1 : ℝ) / 2 + δ))) :=
  fun h ↦ not_forall_hasGiantComponent_exp (by norm_num : (1 : ℝ) / 4 < (1 : ℝ) / 2)
    (h ((1 : ℝ) / 4) (by norm_num))

/-- Sharpness of restricting `AllComponentsStrictLarge` to `B = 0` in
`konyaginShparlinskiVyugin_markoff_mod_prime`: even among non-Cayley shifts `B : ZMod p`
satisfying `(9 : ZMod p) * B ≠ 4`, no uniform bound `c * (log p) ^ (7 / 9)` holds for all
connected components (witnessed at `B = 1`, where `9 * 1 ≠ 4` in `ZMod p` for every prime `p ≥ 7`
while `basisZeroGenMarkoffOne 3` lies in a component of cardinality at most `6`), proved under
standard Lean axioms. -/
theorem not_ksv_allComponentsStrictLarge_of_nonCayley :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ B : ZMod p, (9 : ZMod p) * B ≠ 4 →
        AllComponentsStrictLarge (genMarkoffGraph (3 : ZMod p) B)
          (c * (Real.log p) ^ ((7 : ℝ) / 9)) := by
  rintro ⟨c, hc, p₀, hp₀⟩
  set M : ℝ := max 1 (7 / c)
  have hM_ge_one : (1 : ℝ) ≤ M := le_max_left _ _
  have hM_ge : 7 / c ≤ M := le_max_right _ _
  set L : ℝ := M ^ (2 : ℕ)
  have hL_ge_one : (1 : ℝ) ≤ L := one_le_pow₀ hM_ge_one
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (max p₀ 7) (Nat.ceil (Real.exp L)))
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp₀' : p₀ ≤ p := (le_max_left p₀ 7).trans ((le_max_left _ _).trans hp_ge)
  have hp7 : 7 ≤ p := (le_max_right p₀ 7).trans ((le_max_left _ _).trans hp_ge)
  have hexp : Real.exp L ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp_ge)
  have hlog : L ≤ Real.log (p : ℝ) :=
    (Real.log_exp L).symm.trans_le (Real.log_le_log (Real.exp_pos L) hexp)
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (p : ℝ) := hL_ge_one.trans hlog
  have hB : (9 : ZMod p) * (1 : ZMod p) ≠ 4 := by
    intro h
    have h5 : ((5 : ℕ) : ZMod p) = 0 := by
      have hsub : (9 : ZMod p) - 4 = 0 := sub_eq_zero.mpr (by simpa using h)
      norm_num at hsub ⊢
      exact hsub
    have hdvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h5
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  have hlarge : AllComponentsLarge (genMarkoffGraph (3 : ZMod p) 1)
      (c * (Real.log (p : ℝ)) ^ ((7 : ℝ) / 9)) :=
    (hp₀ p hp₀' 1 hB).allComponentsLarge
  have hgt6 : (6 : ℝ) < c * (Real.log (p : ℝ)) ^ ((7 : ℝ) / 9) := by
    have hM_le_sqrt : M ≤ (Real.log (p : ℝ)) ^ ((1 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlog (by norm_num : (0 : ℝ) ≤ 1 / 2)
      dsimp only [L] at h1
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at h1
    have hsqrt_le : (Real.log (p : ℝ)) ^ ((1 : ℝ) / 2) ≤ (Real.log (p : ℝ)) ^ ((7 : ℝ) / 9) :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge_one (by norm_num)
    have h7_le : 7 ≤ c * (Real.log (p : ℝ)) ^ ((7 : ℝ) / 9) := by
      have hm := mul_le_mul_of_nonneg_left (hM_ge.trans (hM_le_sqrt.trans hsqrt_le)) hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at hm
    linarith
  exact not_allComponentsLarge_genMarkoffGraph_one hgt6 hlarge

end PaperLib.NumberTheory.Diophantine
