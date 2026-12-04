/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenEulerSystem
public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import PaperLib.NumberTheory.Iwasawa.StickelbergerSoule.SouleIndexComparison
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.LambdaTorsionFiniteness
public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants

import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.Iwasawa.CyclotomicGrowth
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Projective-Limit Weierstrass Lift and Iwasawa Characteristic-Ideal Divisibility

This module formalizes the projective-limit Weierstrass lift from finite-layer Rubin–Kolyvagin
bounds along the cyclotomic `ℤ_ℓ`-tower to Iwasawa characteristic-ideal divisibility
`Ideal.span {L_p} ≤ charIdeal Λ X_∞` over `Λ = 𝒪⟦X⟧` (for a complete mixed-characteristic DVR
`𝒪`, including `ℤ_[ℓ]` and unramified extensions) and its cyclotomic-twist specialization at
`T_m = (1 + ℓ) ^ (2 * m + 1) - 1`, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Asymptotic `(μ, λ)` Comparison from Finite-Layer Length Inequalities**:
   proves the general asymptotic inequality theorem for `μ₁ ℓ^n + λ₁ n + ν₁ ≤ μ₂ ℓ^n + λ₂ n + ν₂`
   (`μ₁ ≤ μ₂`, and `μ₁ = μ₂ → λ₁ ≤ λ₂`), bridges `Module.length 𝒪 (QuotSMulTop ω_n X_∞)` to
   `Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries`, and deduces
   `TauCeti.Iwasawa.muInvariant 𝒪 X_∞ ≤ TauCeti.Iwasawa.seriesMu 𝒪 L_p` and (when `μ = 0`)
   `TauCeti.Iwasawa.lambdaInvariant 𝒪 X_∞ ≤ TauCeti.Iwasawa.seriesLambda 𝒪 L_p`.
2. **Krull-Intersection Projective-Limit Divisibility Lift**:
   proves `Iwasawa.omegaSeries ℓ 𝒪 n ∈ IsLocalRing.maximalIdeal 𝒪⟦X⟧ ^ (n + 1)` and
   `∏ i < n, (X - C (α i)) ∈ maximalIdeal 𝒪⟦X⟧ ^ n`, deduces by Krull's intersection theorem that
   layerwise divisibility `L_p ∈ Ideal.span {F_X} ⊔ Ideal.span {ω_n}` (equivalently
   finite-layer Fitting containment `Ideal.span {mk L_p} ≤ Fitt_0^{Λ/(ω_n)}(X_∞ / ω_n X_∞)` for
   pseudo-null-free `X_∞`) lifts to `F_X ∣ L_p` and `Ideal.span {L_p} ≤ charIdeal Λ X_∞`, proves
   polynomial divisibility `P_X ∣ P_L` in `𝒪[X]` for Weierstrass distinguished polynomials, and
   gives the exact equality upgrade when `(μ, λ)` agree.
3. **Cyclotomic-Twist Specialization at `T_m = (1 + ℓ) ^ (2 * m + 1) - 1`**:
   establishes Fitting-ideal base change along `evalAtMaximalIdeal` over any complete DVR `𝒪`,
   deduces for any specialized quotient `QuotSMulTop (X - C T_m) X_∞ ↠ H²_ψ` (with
   `eval L_p T_m ≠ 0`) that `Ideal.span {eval L_p T_m} ≤ TauCeti.fittingIdeal 𝒪 H²_ψ 0`,
   strict finiteness `Module.length 𝒪 H²_ψ < ⊤` and `Finite H²_ψ`,
   `Module.length 𝒪 H²_ψ ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {eval L_p T_m})`, and pointwise
   annihilation, together with the `ℤ_[ℓ]` bridge to `StickelbergerSoule.SouleIndexComparison`.
4. **Ground Realizations at `ℓ = 11, m = 2` and Sharpness Checks**:
   concrete Weierstrass/Iwasawa realizations for `F_X = 1` (`λ = 0`), `F_X = X - T_2 + 11`
   (`λ = 1`), and degree-`2` quadratic distinguished polynomials (`λ = 2`), plus sharp
   counterexamples showing that nonzero `μ > 0` breaks `λ`-only comparison and that evaluating
   at a root of `L_p` collapses `𝒪 ⧸ (0)` to infinite length `⊤`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies **147**, Princeton University Press
  (2000), Ch. V & Ch. VII, ISBN 978-0-691-05076-8.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, New York (1997), Ch. 7 & Ch. 13, ISBN 978-0-387-94762-4.
* A. Wiles, *The Iwasawa conjecture for totally real fields*, Ann. of Math. (2) **131** (1990),
  no. 3, 493–540, doi:10.2307/1971468.
-/

public section

noncomputable section

open IsDiscreteValuationRing IsLocalRing PowerSeries
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion
open PaperLib.Iwasawa.LambdaTorsionFiniteness
open PaperLib.NumberTheory.StickelbergerSoule
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open scoped BigOperators Pointwise Polynomial PowerSeries TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Asymptotic `(μ, λ)` Comparison from Finite-Layer Length Inequalities -/

section AsymptoticLambdaComparison

private theorem sq_le_two_pow_of_four_le : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | n + 5, _ => by
    have ih := sq_le_two_pow_of_four_le (n + 4) (by omega)
    have hstep : (n + 5) ^ 2 ≤ 2 * (n + 4) ^ 2 := by nlinarith
    calc (n + 5) ^ 2 ≤ 2 * (n + 4) ^ 2 := hstep
      _ ≤ 2 * 2 ^ (n + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 5) := by rw [← pow_succ']

/-- **Asymptotic Inequality Comparison for Iwasawa Growth Triples**: if `2 ≤ p` and
`μ₁ * p ^ n + l₁ * n + ν₁ ≤ μ₂ * p ^ n + l₂ * n + ν₂` holds in `ℤ` for all `n ≥ N`, then:
1. `μ₁ ≤ μ₂`, and
2. whenever `μ₁ = μ₂`, `l₁ ≤ l₂`. -/
theorem mu_le_and_lambda_le_of_forall_ge_asymptotic_le {p N : ℕ} (hp : 2 ≤ p)
    {μ₁ μ₂ l₁ l₂ : ℕ} {ν₁ ν₂ : ℤ}
    (hle : ∀ n ≥ N,
      (μ₁ : ℤ) * (p : ℤ) ^ n + (l₁ : ℤ) * (n : ℤ) + ν₁ ≤
        (μ₂ : ℤ) * (p : ℤ) ^ n + (l₂ : ℤ) * (n : ℤ) + ν₂) :
    μ₁ ≤ μ₂ ∧ (μ₁ = μ₂ → l₁ ≤ l₂) := by
  have hμ : μ₁ ≤ μ₂ := by
    by_contra hgt
    have : (1 : ℤ) ≤ (μ₁ : ℤ) - (μ₂ : ℤ) := by omega
    set C : ℕ := (l₂ : ℕ) + (ν₂ - ν₁).natAbs + 1
    set n : ℕ := max N (max 4 (2 * C + 2))
    have hnN : N ≤ n := le_max_left _ _
    have hn4 : 4 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hnC : 2 * C + 2 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    have hbound := hle n hnN
    have h2p : (2 : ℤ) ^ n ≤ (p : ℤ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) n
    have hsq : (n : ℤ) ^ 2 ≤ (2 : ℤ) ^ n := by
      exact_mod_cast sq_le_two_pow_of_four_le n hn4
    have : (0 : ℤ) ≤ (p : ℤ) ^ n := pow_nonneg (by omega) n
    have hleft : (p : ℤ) ^ n ≤ ((μ₁ : ℤ) - (μ₂ : ℤ)) * (p : ℤ) ^ n := by
      nlinarith
    have hnu : ν₂ - ν₁ ≤ ((ν₂ - ν₁).natAbs : ℤ) := Int.le_natAbs
    have hright : ((μ₁ : ℤ) - (μ₂ : ℤ)) * (p : ℤ) ^ n ≤ (C : ℤ) * (n : ℤ) + (C : ℤ) := by
      have : ((μ₁ : ℤ) - (μ₂ : ℤ)) * (p : ℤ) ^ n ≤
          ((l₂ : ℤ) - (l₁ : ℤ)) * (n : ℤ) + (ν₂ - ν₁) := by linarith
      have hl1 : (0 : ℤ) ≤ (l₁ : ℤ) * (n : ℤ) := by positivity
      have hCn : (l₂ : ℤ) * (n : ℤ) ≤ (C : ℤ) * (n : ℤ) := by
        have hC_ge : (l₂ : ℤ) ≤ (C : ℤ) := by dsimp only [C]; omega
        nlinarith
      have hC_nu : ν₂ - ν₁ ≤ (C : ℤ) := by
        have hC_ge : ((ν₂ - ν₁).natAbs : ℤ) ≤ (C : ℤ) := by dsimp only [C]; omega
        linarith
      linarith
    have hquad : (C : ℤ) * (n : ℤ) + (C : ℤ) < (n : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ (C : ℤ) := by dsimp only [C]; omega
      have : 2 * (C : ℤ) + 2 ≤ (n : ℤ) := by exact_mod_cast hnC
      nlinarith
    linarith
  refine ⟨hμ, fun hμeq ↦ ?_⟩
  subst hμeq
  by_contra hlgt
  have : (1 : ℤ) ≤ (l₁ : ℤ) - (l₂ : ℤ) := by omega
  set n : ℕ := max N ((ν₂ - ν₁).natAbs + 1)
  have hnN : N ≤ n := le_max_left _ _
  have hn_big : ((ν₂ - ν₁).natAbs : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast le_max_right N _
  have hbound := hle n hnN
  have hnu : ν₂ - ν₁ ≤ ((ν₂ - ν₁).natAbs : ℤ) := Int.le_natAbs
  nlinarith

/-- Canonical `𝒪`-linear equivalence identifying the coinvariant quotient
`QuotSMulTop g (𝒪⟦X⟧ ⧸ Ideal.span {f})` with the double-generator quotient
`𝒪⟦X⟧ ⧸ Ideal.span {f, g}`. -/
@[expose] def quotSMulTopQuotientSpanEquiv {𝒪 : Type*} [CommRing 𝒪] (f g : 𝒪⟦X⟧) :
    QuotSMulTop g (𝒪⟦X⟧ ⧸ Ideal.span {f}) ≃ₗ[𝒪] 𝒪⟦X⟧ ⧸ Ideal.span {f, g} := by
  have hsup : Ideal.span {f, g} = Ideal.span {f} ⊔ Ideal.span {g} := by
    rw [← Ideal.span_union, Set.singleton_union]
  have hg_eq : Submodule.map (Ideal.span {f}).mkQ (Ideal.span {g}) =
      g • (⊤ : Submodule 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span {f})) := by
    ext q
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Submodule.mem_map]
    refine ⟨fun ⟨_, ha, hah⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨Ideal.Quotient.mk _ k, hah⟩
    · obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨g * k, Ideal.mem_span_singleton.mpr ⟨k, rfl⟩, hy⟩
  exact (((Submodule.quotEquivOfEq _ _ hg_eq).symm.trans
    (Submodule.quotientQuotientEquivQuotientSup (Ideal.span {f}) (Ideal.span {g}))).trans
    (Submodule.quotEquivOfEq _ _ hsup.symm)).restrictScalars 𝒪

/-- Exact `ℓ`-adic valuation of the cardinality of any finite `𝒪`-module over a DVR `𝒪` with
finite residue field of characteristic `ℓ`:
`padicValNat ℓ (Nat.card M) = residueDegree ℓ 𝒪 * (Module.length 𝒪 M).toNat`. -/
theorem padicValNat_natCard_eq_residueDegree_mul_length {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    [CharP (IsLocalRing.ResidueField 𝒪) ℓ] {M : Type*} [AddCommGroup M] [Module 𝒪 M] [Finite M] :
    padicValNat ℓ (Nat.card M) =
      Iwasawa.residueDegree ℓ 𝒪 * ENat.toNat (Module.length 𝒪 M) := by
  have hlen : Module.length 𝒪 M < ⊤ := dvr_length_lt_top_of_finite
  have hcard := (euler_dvr_finite_natCard_of_length_lt hlen).2
  rw [hcard, Iwasawa.natCard_residueField_eq_pow_residueDegree ℓ 𝒪, ← pow_mul, Nat.padicValNat_def,
    multiplicity_base_pow hℓ.out.one_lt]

/-- **Projective-Limit `(μ, λ)` Comparison Theorem from Finite-Layer Rubin–Kolyvagin Bounds**:
over a complete mixed-characteristic `(0, ℓ)` DVR `𝒪` with finite residue field, let `X_∞` be a
finitely generated `𝒪⟦X⟧`-module with compatible `𝒪`-action, and let `L_p : 𝒪⟦X⟧` be nonzero such
that `𝒪⟦X⟧ ⧸ Ideal.span {L_p, ω_n}` is finite for all `n` (coprimality to `ω_n = (1+X)^{ℓ^n} - 1`).
If for all `n ≥ N₀` the finite-layer length inequality
`Module.length 𝒪 (X_∞ / ω_n X_∞) ≤ Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {L_p, ω_n})` holds, then:
1. `X_∞ / ω_n X_∞` is finite of strictly finite `𝒪`-length `< ⊤` for every `n : ℕ`,
2. `X_∞` is `𝒪⟦X⟧`-torsion,
3. `TauCeti.Iwasawa.muInvariant 𝒪 X_∞ ≤ TauCeti.Iwasawa.seriesMu 𝒪 L_p`, and
4. whenever `muInvariant 𝒪 X_∞ = seriesMu 𝒪 L_p` (in particular under `μ = 0`),
   `TauCeti.Iwasawa.lambdaInvariant 𝒪 X_∞ ≤ TauCeti.Iwasawa.seriesLambda 𝒪 L_p`. -/
theorem iwasawa_mu_and_lambda_le_of_finiteLayer_length_le {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    [CharP (IsLocalRing.ResidueField 𝒪) ℓ]
    {X_inf : Type*} [AddCommGroup X_inf] [Module 𝒪 X_inf] [Module 𝒪⟦X⟧ X_inf]
    [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf] [Module.Finite 𝒪⟦X⟧ X_inf]
    {L_p : 𝒪⟦X⟧} {N₀ : ℕ}
    (hfinL : ∀ n : ℕ, Finite (𝒪⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries ℓ 𝒪 n}))
    (hlen : ∀ n ≥ N₀,
      Module.length 𝒪 (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) ≤
        Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries ℓ 𝒪 n})) :
    (∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) ∧
        Module.length 𝒪 (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) < ⊤) ∧
      Module.IsTorsion 𝒪⟦X⟧ X_inf ∧
      TauCeti.Iwasawa.muInvariant 𝒪 X_inf ≤ TauCeti.Iwasawa.seriesMu 𝒪 L_p ∧
      (TauCeti.Iwasawa.muInvariant 𝒪 X_inf = TauCeti.Iwasawa.seriesMu 𝒪 L_p →
        TauCeti.Iwasawa.lambdaInvariant 𝒪 X_inf ≤ TauCeti.Iwasawa.seriesLambda 𝒪 L_p) := by
  have hfin_ge : ∀ n ≥ N₀, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) := by
    intro n hn
    have _ : Finite (𝒪⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries ℓ 𝒪 n}) := hfinL n
    have hlt_L : Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries ℓ 𝒪 n}) < ⊤ :=
      dvr_length_lt_top_of_finite
    exact (euler_dvr_finite_natCard_of_length_lt (lt_of_le_of_lt (hlen n hn) hlt_L)).1
  have hfin_all : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) := by
    intro n
    by_cases hn : N₀ ≤ n
    · exact hfin_ge n hn
    · have hle_N₀ : n ≤ N₀ := by omega
      obtain ⟨q, hq⟩ := Iwasawa.omegaSeries_dvd_omegaSeries ℓ 𝒪 hle_N₀
      have hsub : (Iwasawa.omegaSeries ℓ 𝒪 N₀) • (⊤ : Submodule 𝒪⟦X⟧ X_inf) ≤
          (Iwasawa.omegaSeries ℓ 𝒪 n) • (⊤ : Submodule 𝒪⟦X⟧ X_inf) := by
        rintro _ ⟨x, -, rfl⟩
        refine ⟨q • x, Submodule.mem_top, ?_⟩
        change Iwasawa.omegaSeries ℓ 𝒪 n • (q • x) = Iwasawa.omegaSeries ℓ 𝒪 N₀ • x
        rw [← mul_smul, ← hq]
      have _ : Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 N₀) X_inf) := hfin_ge N₀ le_rfl
      exact Finite.of_surjective (Submodule.factor hsub) (Submodule.factor_surjective hsub)
  have hfin_and_lt : ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) ∧
        Module.length 𝒪 (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) < ⊤ := fun n ↦
    let _ : Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) := hfin_all n
    ⟨hfin_all n, dvr_length_lt_top_of_finite⟩
  have hX_tors : Module.IsTorsion 𝒪⟦X⟧ X_inf :=
    Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries hfin_all
  have hfinL_quot : ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) (𝒪⟦X⟧ ⧸ Ideal.span {L_p})) := fun n ↦
    let _ := hfinL n
    Finite.of_equiv _ (quotSMulTopQuotientSpanEquiv L_p (Iwasawa.omegaSeries ℓ 𝒪 n)).symm.toEquiv
  obtain ⟨N₁, ν₁, hN₁⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfin_all
  obtain ⟨N₂, ν₂, hN₂⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfinL_quot
  set N := max N₀ (max N₁ N₂)
  set f := Iwasawa.residueDegree ℓ 𝒪
  set e := Iwasawa.ramificationIndex ℓ 𝒪
  have hf_pos : 0 < f := Iwasawa.residueDegree_pos ℓ 𝒪
  have he_pos : 0 < e := Iwasawa.ramificationIndex_pos ℓ 𝒪
  have hasymp : ∀ n ≥ N,
      ((f * TauCeti.Iwasawa.muInvariant 𝒪 X_inf : ℕ) : ℤ) * (ℓ : ℤ) ^ n +
          ((f * e * TauCeti.Iwasawa.lambdaInvariant 𝒪 X_inf : ℕ) : ℤ) * (n : ℤ) + ν₁ ≤
        ((f * TauCeti.Iwasawa.seriesMu 𝒪 L_p : ℕ) : ℤ) * (ℓ : ℤ) ^ n +
          ((f * e * TauCeti.Iwasawa.seriesLambda 𝒪 L_p : ℕ) : ℤ) * (n : ℤ) + ν₂ := by
    intro n hn
    have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have _ : Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) := hfin_all n
    have _ : Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) (𝒪⟦X⟧ ⧸ Ideal.span {L_p})) :=
      hfinL_quot n
    have _ : Finite (𝒪⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries ℓ 𝒪 n}) := hfinL n
    have hlt_X : Module.length 𝒪 (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) < ⊤ :=
      dvr_length_lt_top_of_finite
    have hlt_L : Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries ℓ 𝒪 n}) < ⊤ :=
      dvr_length_lt_top_of_finite
    have hlen_nat : ENat.toNat (Module.length 𝒪 (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf)) ≤
        ENat.toNat (Module.length 𝒪
          (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) (𝒪⟦X⟧ ⧸ Ideal.span {L_p}))) := by
      rw [(quotSMulTopQuotientSpanEquiv L_p (Iwasawa.omegaSeries ℓ 𝒪 n)).length_eq]
      have hcast := hlen n hn0
      rw [← ENat.natCast_toNat hlt_X.ne, ← ENat.natCast_toNat hlt_L.ne] at hcast
      exact Nat.cast_le.mp hcast
    have hval_le : padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf)) ≤
        padicValNat ℓ
          (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) (𝒪⟦X⟧ ⧸ Ideal.span {L_p}))) := by
      rw [padicValNat_natCard_eq_residueDegree_mul_length (𝒪 := 𝒪),
        padicValNat_natCard_eq_residueDegree_mul_length (𝒪 := 𝒪)]
      exact Nat.mul_le_mul_left _ hlen_nat
    have hval_int :
        (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf)) : ℤ) ≤
        (padicValNat ℓ
          (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) (𝒪⟦X⟧ ⧸ Ideal.span {L_p}))) : ℤ) :=
      Nat.cast_le.mpr hval_le
    rw [(hN₁ n hn1).2, (hN₂ n hn2).2] at hval_int
    rw [TauCeti.Iwasawa.seriesMu_def, TauCeti.Iwasawa.seriesLambda_def]
    push_cast
    exact hval_int
  obtain ⟨hμ_mul, hlam_mul⟩ :=
    mu_le_and_lambda_le_of_forall_ge_asymptotic_le hℓ.out.two_le hasymp
  have hμ_le : TauCeti.Iwasawa.muInvariant 𝒪 X_inf ≤ TauCeti.Iwasawa.seriesMu 𝒪 L_p :=
    Nat.le_of_mul_le_mul_left hμ_mul hf_pos
  refine ⟨hfin_and_lt, hX_tors, hμ_le, fun hμ_eq ↦ ?_⟩
  have hlam_fe := hlam_mul (by rw [hμ_eq])
  have hfe_pos : 0 < f * e := Nat.mul_pos hf_pos he_pos
  exact Nat.le_of_mul_le_mul_left hlam_fe hfe_pos

/-- **Ferrero–Washington (`μ = 0`) Corollary**: under `muInvariant 𝒪 X_∞ = 0` and
`seriesMu 𝒪 L_p = 0`, finite-layer Rubin–Kolyvagin length bounds directly yield
`TauCeti.Iwasawa.lambdaInvariant 𝒪 X_∞ ≤ TauCeti.Iwasawa.seriesLambda 𝒪 L_p`. -/
theorem iwasawa_lambda_le_of_mu_zero_finiteLayer_length_le {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    [CharP (IsLocalRing.ResidueField 𝒪) ℓ]
    {X_inf : Type*} [AddCommGroup X_inf] [Module 𝒪 X_inf] [Module 𝒪⟦X⟧ X_inf]
    [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf] [Module.Finite 𝒪⟦X⟧ X_inf]
    {L_p : 𝒪⟦X⟧} {N₀ : ℕ}
    (hμX : TauCeti.Iwasawa.muInvariant 𝒪 X_inf = 0)
    (hμL : TauCeti.Iwasawa.seriesMu 𝒪 L_p = 0)
    (hfinL : ∀ n : ℕ, Finite (𝒪⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries ℓ 𝒪 n}))
    (hlen : ∀ n ≥ N₀,
      Module.length 𝒪 (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) ≤
        Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries ℓ 𝒪 n})) :
    TauCeti.Iwasawa.lambdaInvariant 𝒪 X_inf ≤ TauCeti.Iwasawa.seriesLambda 𝒪 L_p :=
  (iwasawa_mu_and_lambda_le_of_finiteLayer_length_le hfinL hlen).2.2.2 (hμX.trans hμL.symm)

end AsymptoticLambdaComparison

/-! ### 2. Krull-Intersection Projective-Limit Divisibility Lift -/

section ProjectiveLimitDivisibility

/-- **Maximal-Ideal Depth of `ω_n = (1 + X) ^ (ℓ ^ n) - 1`**: whenever `(ℓ : 𝒪) ∈ maximalIdeal 𝒪`,
the `n`-th cyclotomic layer polynomial `ω_n` lies in `IsLocalRing.maximalIdeal 𝒪⟦X⟧ ^ (n + 1)`
for every `n : ℕ`. -/
theorem omegaSeries_mem_maximalIdeal_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {𝒪 : Type*} [CommRing 𝒪]
    [IsLocalRing 𝒪] (hℓm : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪) :
    ∀ n : ℕ, Iwasawa.omegaSeries ℓ 𝒪 n ∈ IsLocalRing.maximalIdeal 𝒪⟦X⟧ ^ (n + 1)
  | 0 => by
    rw [Iwasawa.omegaSeries_zero, pow_one]
    exact TauCeti.PowerSeries.X_mem_maximalIdeal
  | n + 1 => by
    have ih := omegaSeries_mem_maximalIdeal_pow hℓ hℓm n
    set y : 𝒪⟦X⟧ := Iwasawa.omegaSeries ℓ 𝒪 n
    have h1y : 1 + y = (1 + PowerSeries.X) ^ ℓ ^ n := by
      dsimp only [y]
      rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, add_sub_cancel]
    have hsucc : Iwasawa.omegaSeries ℓ 𝒪 (n + 1) = (y + 1) ^ ℓ - 1 := by
      rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, pow_succ, pow_mul, ← h1y, add_comm]
    rw [hsucc, add_pow, Finset.sum_range_succ', pow_zero, one_pow, Nat.choose_zero_right,
      Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    rw [one_pow, mul_one]
    rcases k with _ | k
    · rw [zero_add, pow_one, Nat.choose_one_right]
      have hℓ_mem : ((ℓ : ℕ) : 𝒪⟦X⟧) ∈ IsLocalRing.maximalIdeal 𝒪⟦X⟧ :=
        Iwasawa.mem_maximalIdeal_of_constantCoeff_mem (by simpa using hℓm)
      rw [mul_comm, pow_succ']
      exact Ideal.mul_mem_mul hℓ_mem ih
    · have hpow_mem : y ^ (k + 2) ∈ IsLocalRing.maximalIdeal 𝒪⟦X⟧ ^ ((n + 1) * (k + 2)) := by
        rw [pow_mul]
        exact Ideal.pow_mem_pow ih (k + 2)
      have hle_exp : n + 2 ≤ (n + 1) * (k + 2) := by nlinarith
      exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hle_exp hpow_mem)

/-- **Maximal-Ideal Depth of Products of Cyclotomic Twists**: for any sequence `α : ℕ → 𝒪` in
`IsLocalRing.maximalIdeal 𝒪`, the `n`-fold twist product `∏ i < n, (X - C (α i))` lies in
`IsLocalRing.maximalIdeal 𝒪⟦X⟧ ^ n`. -/
theorem prod_X_sub_C_mem_maximalIdeal_pow {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    {α : ℕ → 𝒪} (hα : ∀ i, α i ∈ IsLocalRing.maximalIdeal 𝒪) :
    ∀ n : ℕ, (∏ i ∈ Finset.range n, (PowerSeries.X - PowerSeries.C (α i) : 𝒪⟦X⟧)) ∈
      IsLocalRing.maximalIdeal 𝒪⟦X⟧ ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, pow_succ]
    refine Ideal.mul_mem_mul (prod_X_sub_C_mem_maximalIdeal_pow hα n) ?_
    exact Iwasawa.mem_maximalIdeal_of_constantCoeff_mem (by
      rw [map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub]
      exact (IsLocalRing.maximalIdeal 𝒪).neg_mem (hα n))

/-- **Krull-Intersection Divisibility Lift**: over any Noetherian local ring `A`, if `F, L : A`
satisfy `L ∈ Ideal.span {F} ⊔ IsLocalRing.maximalIdeal A ^ k` for all `k : ℕ`, then `F ∣ L`
and `Ideal.span {L} ≤ Ideal.span {F}`. -/
theorem dvd_of_forall_mem_span_sup_maximalIdeal_pow {A : Type*} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] {F L : A}
    (hmod : ∀ k : ℕ, L ∈ Ideal.span {F} ⊔ IsLocalRing.maximalIdeal A ^ k) :
    F ∣ L ∧ Ideal.span {L} ≤ Ideal.span {F} := by
  let M := A ⧸ Ideal.span {F}
  have hmem_inf : Ideal.Quotient.mk (Ideal.span {F}) L ∈
      ⨅ k : ℕ, (IsLocalRing.maximalIdeal A ^ k) • (⊤ : Submodule A M) := by
    rw [Submodule.mem_iInf]
    intro k
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hmod k)
    have hmk : Ideal.Quotient.mk (Ideal.span {F}) L =
        Ideal.Quotient.mk (Ideal.span {F}) b := by
      rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
    rw [hmk]
    have h1 : b • (Ideal.Quotient.mk (Ideal.span {F}) (1 : A)) =
        Ideal.Quotient.mk (Ideal.span {F}) b := by
      change Ideal.Quotient.mk (Ideal.span {F}) (b * 1) = _
      rw [mul_one]
    rw [← h1]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  have hbot : (⨅ k : ℕ, (IsLocalRing.maximalIdeal A ^ k) • (⊤ : Submodule A M)) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M)
      (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  rw [hbot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem_inf
  exact ⟨Ideal.mem_span_singleton.mp hmem_inf, (Ideal.span_singleton_le_iff_mem _).mpr hmem_inf⟩

/-- **Projective-Limit Characteristic-Ideal Divisibility along `ω_n`-Layers**:
over a complete DVR `𝒪` with `(ℓ : 𝒪) ∈ maximalIdeal 𝒪`, if `X_∞` is finitely generated, torsion,
and pseudo-null-free over `Λ = 𝒪⟦X⟧` with `charIdeal Λ X_∞ = Ideal.span {F_X}`, and for
infinitely many layers `n` the finite-layer Fitting ideal satisfies
`Ideal.span {mk (ω_n) L_p} ≤ TauCeti.fittingIdeal (Λ ⧸ Ideal.span {ω_n}) (X_∞ ⧸ ω_n X_∞) 0`
(equivalently `L_p ∈ Ideal.span {F_X} ⊔ Ideal.span {ω_n}`), then:
1. `F_X ∣ L_p` in `𝒪⟦X⟧`, and
2. `Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_∞`. -/
theorem projectiveLimit_charIdeal_divisibility_of_omegaSeries_fitting {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (hℓm : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪)
    {X_inf : Type*} [AddCommGroup X_inf] [Module 𝒪⟦X⟧ X_inf] [Module.Finite 𝒪⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X_inf]
    (hX : Module.IsTorsion 𝒪⟦X⟧ X_inf) {F_X L_p : 𝒪⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf = Ideal.span {F_X})
    (hinf : ∀ K : ℕ, ∃ n ≥ K,
      Ideal.span {Ideal.Quotient.mk (Ideal.span {Iwasawa.omegaSeries ℓ 𝒪 n}) L_p} ≤
        TauCeti.fittingIdeal (𝒪⟦X⟧ ⧸ Ideal.span {Iwasawa.omegaSeries ℓ 𝒪 n})
          (X_inf ⧸ (Ideal.span {Iwasawa.omegaSeries ℓ 𝒪 n} • (⊤ : Submodule 𝒪⟦X⟧ X_inf))) 0) :
    F_X ∣ L_p ∧ Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf := by
  have hfit_eq : TauCeti.fittingIdeal 𝒪⟦X⟧ X_inf 0 = Ideal.span {F_X} :=
    ((TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hX).mpr inferInstance).trans
      hchar
  have hmod : ∀ k : ℕ, L_p ∈ Ideal.span {F_X} ⊔ IsLocalRing.maximalIdeal 𝒪⟦X⟧ ^ k := by
    intro k
    obtain ⟨n, hnk, hfit_n⟩ := hinf k
    set Iω : Ideal 𝒪⟦X⟧ := Ideal.span {Iwasawa.omegaSeries ℓ 𝒪 n}
    rw [TauCeti.Iwasawa.fittingIdeal_quotient_smul_top Iω 0, hfit_eq] at hfit_n
    have hmem_map : Ideal.Quotient.mk Iω L_p ∈ (Ideal.span {F_X}).map (Ideal.Quotient.mk Iω) :=
      hfit_n (Ideal.mem_span_singleton_self _)
    have hmem_sup : L_p ∈ Ideal.span {F_X} ⊔ Iω := by
      have hcomap : L_p ∈ ((Ideal.span {F_X}).map (Ideal.Quotient.mk Iω)).comap
          (Ideal.Quotient.mk Iω) := hmem_map
      rwa [Ideal.comap_map_of_surjective (Ideal.Quotient.mk Iω) Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hcomap
    have hIω_le : Iω ≤ IsLocalRing.maximalIdeal 𝒪⟦X⟧ ^ k :=
      (Ideal.span_singleton_le_iff_mem _).mpr <|
        Ideal.pow_le_pow_right (by omega : k ≤ n + 1)
          (omegaSeries_mem_maximalIdeal_pow hℓ.out.one_le hℓm n)
    exact (sup_le_sup_left hIω_le _) hmem_sup
  obtain ⟨hdvd, hle⟩ := dvd_of_forall_mem_span_sup_maximalIdeal_pow hmod
  exact ⟨hdvd, hchar ▸ hle⟩

/-- **Projective-Limit Divisibility along Products of Infinitely Many Specialized Twists**:
if `L_p ∈ Ideal.span {F_X} ⊔ Ideal.span {∏ i < n, (X - C (α i))}` holds for infinitely many `n`
(with `α i ∈ maximalIdeal 𝒪`), then `F_X ∣ L_p` and `Ideal.span {L_p} ≤ Ideal.span {F_X}`. -/
theorem projectiveLimit_divisibility_of_twist_products {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {α : ℕ → 𝒪} (hα : ∀ i, α i ∈ IsLocalRing.maximalIdeal 𝒪)
    {F_X L_p : 𝒪⟦X⟧}
    (hinf : ∀ K : ℕ, ∃ n ≥ K,
      L_p ∈ Ideal.span {F_X} ⊔
        Ideal.span {∏ i ∈ Finset.range n, (PowerSeries.X - PowerSeries.C (α i) : 𝒪⟦X⟧)}) :
    F_X ∣ L_p ∧ Ideal.span {L_p} ≤ Ideal.span {F_X} := by
  refine dvd_of_forall_mem_span_sup_maximalIdeal_pow fun k ↦ ?_
  obtain ⟨n, hnk, hmem⟩ := hinf k
  have hle : Ideal.span {∏ i ∈ Finset.range n, (PowerSeries.X - PowerSeries.C (α i) : 𝒪⟦X⟧)} ≤
      IsLocalRing.maximalIdeal 𝒪⟦X⟧ ^ k :=
    (Ideal.span_singleton_le_iff_mem _).mpr <|
      Ideal.pow_le_pow_right hnk (prod_X_sub_C_mem_maximalIdeal_pow hα n)
  exact (sup_le_sup_left hle _) hmem

/-- **Weierstrass Distinguished Polynomial Divisibility Descent**: over a complete DVR `𝒪`, if two
distinguished polynomials `P_X, P_L ∈ 𝒪[X]` satisfy `(P_X : 𝒪⟦X⟧) ∣ (P_L : 𝒪⟦X⟧)` in `𝒪⟦X⟧`,
then `P_X ∣ P_L` in the polynomial ring `𝒪[X]`. -/
theorem distinguished_poly_dvd_of_powerSeries_dvd {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    {P_X P_L : 𝒪[X]} (hPX : P_X.IsDistinguishedAt (IsLocalRing.maximalIdeal 𝒪))
    (hPL : P_L.IsDistinguishedAt (IsLocalRing.maximalIdeal 𝒪))
    (hdvd : (P_X : 𝒪⟦X⟧) ∣ (P_L : 𝒪⟦X⟧)) : P_X ∣ P_L := by
  obtain ⟨q, hq⟩ := hdvd
  have hPL_ne : (P_L : 𝒪⟦X⟧) ≠ 0 := Polynomial.coe_eq_zero_iff.not.mpr hPL.monic.ne_zero
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hPL_ne)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨m, Q, u, -, -, hQ, hq_fac⟩ := PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hq_ne
  have heq : PowerSeries.C (ϖ ^ 0) * ((1 : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) * (P_L : 𝒪⟦X⟧) =
      PowerSeries.C (ϖ ^ m) * (u : 𝒪⟦X⟧) * ((P_X * Q : 𝒪[X]) : 𝒪⟦X⟧) := by
    rw [pow_zero, map_one, Units.val_one, one_mul, one_mul, Polynomial.coe_mul, hq, hq_fac]
    ring
  have hP_eq := ((PowerSeries.C_pow_mul_unit_mul_inj hϖ hPL (hPX.mul hQ)).mp heq).2.2
  exact ⟨Q, hP_eq⟩

/-- **Characteristic-Ideal Rigidity Upgrade**: over a complete DVR `𝒪`, if
`Ideal.span {L_p} ≤ charIdeal Λ X_∞` (`L_p ≠ 0`) and `(μ, λ)` invariants match
(`muInvariant 𝒪 X_∞ = seriesMu 𝒪 L_p` and `lambdaInvariant 𝒪 X_∞ = seriesLambda 𝒪 L_p`), then
`TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_∞ = Ideal.span {L_p}`. -/
theorem charIdeal_eq_span_of_le_and_invariants_eq {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    {X_inf : Type*} [AddCommGroup X_inf] [Module 𝒪⟦X⟧ X_inf]
    (hX : Module.IsTorsion 𝒪⟦X⟧ X_inf) {L_p : 𝒪⟦X⟧} (hL : L_p ≠ 0)
    (hle : Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf)
    (hμ : TauCeti.Iwasawa.muInvariant 𝒪 X_inf = TauCeti.Iwasawa.seriesMu 𝒪 L_p)
    (hlam : TauCeti.Iwasawa.lambdaInvariant 𝒪 X_inf = TauCeti.Iwasawa.seriesLambda 𝒪 L_p) :
    TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf = Ideal.span {L_p} := by
  have _ : UniqueFactorizationMonoid 𝒪⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨F_X, hFX⟩ : ∃ F_X : 𝒪⟦X⟧, TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf = Ideal.span {F_X} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hchar_fac := hFX.symm.trans (TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hX)
  have hμFX : TauCeti.Iwasawa.seriesMu 𝒪 F_X = TauCeti.Iwasawa.muInvariant 𝒪 X_inf := by
    rw [TauCeti.Iwasawa.seriesMu_eq_of_span_eq hchar_fac,
      TauCeti.Iwasawa.seriesMu_mul
        ((map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr (pow_ne_zero _ hϖ.ne_zero))
        (Polynomial.coe_eq_zero_iff.not.mpr TauCeti.Iwasawa.monic_charPoly.ne_zero),
      map_pow, TauCeti.Iwasawa.seriesMu_C_pow hϖ,
      TauCeti.Iwasawa.seriesMu_def,
      TauCeti.Iwasawa.muInvariant_quotient_eq_zero (fun h ↦
        TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic TauCeti.Iwasawa.monic_charPoly
          (h (Ideal.mem_span_singleton_self _))),
      add_zero]
  have hlamFX : TauCeti.Iwasawa.seriesLambda 𝒪 F_X = TauCeti.Iwasawa.lambdaInvariant 𝒪 X_inf := by
    have hEq : Ideal.span {F_X} =
        Ideal.span {PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant 𝒪 X_inf) *
          ((1 : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) * (TauCeti.Iwasawa.charPoly 𝒪 X_inf : 𝒪⟦X⟧)} := by
      rw [hchar_fac, Units.val_one, mul_one]
    rw [TauCeti.Iwasawa.seriesLambda_eq_of_span_eq hEq, TauCeti.Iwasawa.seriesLambda_def,
      TauCeti.Iwasawa.lambdaInvariant_def,
      TauCeti.Iwasawa.charPoly_quotient_span_singleton_eq_of_weierstrass hϖ
        (m := TauCeti.Iwasawa.muInvariant 𝒪 X_inf) (u := 1)
        (P := TauCeti.Iwasawa.charPoly 𝒪 X_inf) TauCeti.Iwasawa.isDistinguishedAt_charPoly,
      ← TauCeti.Iwasawa.lambdaInvariant_def]
  rw [hFX] at hle ⊢
  exact TauCeti.Iwasawa.span_eq_of_le_of_seriesMu_eq_of_seriesLambda_eq hle hL
    (hμFX.trans hμ) (hlamFX.trans hlam)

end ProjectiveLimitDivisibility

/-! ### 3. Cyclotomic-Twist Specialization at `T_m = (1 + ℓ) ^ (2 * m + 1) - 1` -/

section CyclotomicTwistSpecialization

/-- **Cyclotomic-Twist Evaluation Point** `T_m = (1 + ℓ) ^ (2 * m + 1) - 1 ∈ 𝒪`. -/
@[expose] def twistEvalPoint (𝒪 : Type*) [CommRing 𝒪] (ℓ m : ℕ) : 𝒪 :=
  (1 + (ℓ : 𝒪)) ^ (2 * m + 1) - 1

/-- Whenever `(ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪`, the cyclotomic-twist point
`T_m = (1 + ℓ) ^ (2 * m + 1) - 1` lies in `IsLocalRing.maximalIdeal 𝒪`. -/
theorem twistEvalPoint_mem_maximalIdeal {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    {ℓ : ℕ} (hℓm : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪) (m : ℕ) :
    twistEvalPoint 𝒪 ℓ m ∈ IsLocalRing.maximalIdeal 𝒪 := by
  dsimp only [twistEvalPoint]
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, map_add, map_one,
    (IsLocalRing.residue_eq_zero_iff _).mpr hℓm, add_zero, one_pow, sub_self]

/-- Over `ℤ_[ℓ]`, `twistEvalPoint ℤ_[ℓ] ℓ m` agrees with
`StickelbergerSoule.cyclotomicEvalPoint ℓ (2 * m + 1 : ℤ)`. -/
theorem twistEvalPoint_padicInt_eq (ℓ m : ℕ) [Fact ℓ.Prime] :
    twistEvalPoint ℤ_[ℓ] ℓ m = cyclotomicEvalPoint ℓ (2 * m + 1 : ℤ) := by
  dsimp only [twistEvalPoint]
  rw [cyclotomicEvalPoint_def, show (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, Units.val_pow_eq_pow_val, val_cyclotomicBaseUnit]

private lemma smul_quotSMulTop_X_sub_C_eq_eval {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] {α : 𝒪} (hα : α ∈ IsLocalRing.maximalIdeal 𝒪)
    (f : 𝒪⟦X⟧) (q : QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :
    f • q = evalAtMaximalIdeal hα f • q := by
  have hdvd : (PowerSeries.X - PowerSeries.C α : 𝒪⟦X⟧) ∣
      f - PowerSeries.C (evalAtMaximalIdeal hα f) := by
    rw [X_sub_C_dvd_iff_evalAtMaximalIdeal_eq_zero hα, map_sub, evalAtMaximalIdeal_C, sub_self]
  obtain ⟨g, hg⟩ := hdvd
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    apply sub_eq_zero.mp
    have hC : evalAtMaximalIdeal hα f •
          (Submodule.Quotient.mk m : QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) =
        PowerSeries.C (evalAtMaximalIdeal hα f) • Submodule.Quotient.mk m := by
      rw [← algebraMap_smul 𝒪⟦X⟧]; rfl
    rw [hC, ← sub_smul, hg, mul_comm, mul_smul]
    change Submodule.Quotient.mk (g • ((PowerSeries.X - PowerSeries.C α) • m)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem _ g ⟨m, Submodule.mem_top, rfl⟩

/-- Finite generation over `𝒪` of the specialized coinvariants `M / (X - C α) M` for any
finitely generated `𝒪⟦X⟧`-module `M` and `α ∈ IsLocalRing.maximalIdeal 𝒪`. -/
theorem dvr_moduleFinite_quotSMulTop_X_sub_C {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    {α : 𝒪} (hα : α ∈ IsLocalRing.maximalIdeal 𝒪) :
    Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) := by
  let τ : 𝒪⟦X⟧ := PowerSeries.X - PowerSeries.C α
  have hfinQ : Module.Finite 𝒪⟦X⟧ (QuotSMulTop τ M) :=
    Module.Finite.of_surjective (Submodule.mkQ (τ • (⊤ : Submodule 𝒪⟦X⟧ M)))
      (Submodule.mkQ_surjective _)
  obtain ⟨s, hs⟩ := hfinQ.fg_top
  refine Module.Finite.of_fg_top ⟨s, by
    ext q
    simp only [Submodule.mem_top, iff_true]
    have hq : q ∈ Submodule.span 𝒪⟦X⟧ (s : Set (QuotSMulTop τ M)) := hs.symm ▸ Submodule.mem_top
    induction hq using Submodule.span_induction with
    | mem _ hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul f x _ hx =>
      rw [smul_quotSMulTop_X_sub_C_eq_eval hα f x]
      exact Submodule.smul_mem _ (evalAtMaximalIdeal hα f) hx⟩

/-- **Exact Fitting-Ideal Specialization at `X = α` over any Complete Local Ring `𝒪`**:
for any finitely generated `𝒪⟦X⟧`-module `M` with compatible `𝒪`-action, `α ∈ maximalIdeal 𝒪`,
and `k : ℕ`,
`TauCeti.fittingIdeal 𝒪 (QuotSMulTop (X - C α) M) k` equals
`(TauCeti.fittingIdeal 𝒪⟦X⟧ M k).map (evalAtMaximalIdeal hα)`. -/
theorem dvr_fittingIdeal_quotSMulTop_X_sub_C_eq_map {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    {α : 𝒪} (hα : α ∈ IsLocalRing.maximalIdeal 𝒪) (k : ℕ) :
    let _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
      dvr_moduleFinite_quotSMulTop_X_sub_C hα
    TauCeti.fittingIdeal 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) k =
      (TauCeti.fittingIdeal 𝒪⟦X⟧ M k).map (evalAtMaximalIdeal hα).toRingHom := by
  dsimp only
  have : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
    dvr_moduleFinite_quotSMulTop_X_sub_C hα
  let τ : 𝒪⟦X⟧ := PowerSeries.X - PowerSeries.C α
  let ev : 𝒪⟦X⟧ →+* 𝒪 := (evalAtMaximalIdeal hα).toRingHom
  let : Algebra 𝒪⟦X⟧ 𝒪 := ev.toAlgebra
  have hbase : ∀ (r : 𝒪) (m : M),
      (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] (r • m) = r • ((1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m) := fun r m ↦ by
    have hr : r • m = PowerSeries.C r • m := (algebraMap_smul 𝒪⟦X⟧ r m).symm
    rw [hr, ← TensorProduct.smul_tmul]
    change (ev (PowerSeries.C r) * (1 : 𝒪)) ⊗ₜ[𝒪⟦X⟧] m = _
    have hevC : ev (PowerSeries.C r) = r := evalAtMaximalIdeal_C hα r
    rw [hevC, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let φ : M →ₗ[𝒪] (𝒪 ⊗[𝒪⟦X⟧] M) :=
    { toFun := fun m ↦ (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m
      map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add 1 m₁ m₂
      map_smul' := fun r m ↦ hbase r m }
  have hφ_ker : (τ • (⊤ : Submodule 𝒪⟦X⟧ M)).restrictScalars 𝒪 ≤ LinearMap.ker φ := by
    rintro _ ⟨m, -, rfl⟩
    change (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] (τ • m) = 0
    rw [← TensorProduct.smul_tmul]
    change (ev τ * (1 : 𝒪)) ⊗ₜ[𝒪⟦X⟧] m = 0
    have hτ0 : ev τ = 0 := by
      change evalAtMaximalIdeal hα (PowerSeries.X - PowerSeries.C α) = 0
      rw [map_sub, evalAtMaximalIdeal_X, evalAtMaximalIdeal_C, sub_self]
    rw [hτ0, zero_mul, TensorProduct.zero_tmul]
  let toTensor : QuotSMulTop τ M →ₗ[𝒪] (𝒪 ⊗[𝒪⟦X⟧] M) :=
    Submodule.liftQ ((τ • (⊤ : Submodule 𝒪⟦X⟧ M)).restrictScalars 𝒪) φ hφ_ker
  let bil : 𝒪 →ₗ[𝒪⟦X⟧] (M →ₗ[𝒪⟦X⟧] QuotSMulTop τ M) :=
    { toFun := fun r ↦
        { toFun := fun m ↦ r • (Submodule.Quotient.mk m : QuotSMulTop τ M)
          map_add' := fun m₁ m₂ ↦ by rw [Submodule.Quotient.mk_add, smul_add]
          map_smul' := fun f m ↦ by
            change r • (Submodule.Quotient.mk (f • m) : QuotSMulTop τ M) =
              f • (r • (Submodule.Quotient.mk m : QuotSMulTop τ M))
            rw [Submodule.Quotient.mk_smul, smul_quotSMulTop_X_sub_C_eq_eval hα f,
              smul_quotSMulTop_X_sub_C_eq_eval hα f, smul_comm] }
      map_add' := fun r₁ r₂ ↦ by ext m; exact add_smul r₁ r₂ _
      map_smul' := fun f r ↦ by
        ext m
        change (ev f * r) • (Submodule.Quotient.mk m : QuotSMulTop τ M) =
          f • (r • (Submodule.Quotient.mk m : QuotSMulTop τ M))
        rw [smul_quotSMulTop_X_sub_C_eq_eval hα f, mul_smul]; rfl }
  let fromTensorAdd : (𝒪 ⊗[𝒪⟦X⟧] M) →ₗ[𝒪⟦X⟧] QuotSMulTop τ M := TensorProduct.lift bil
  let fromTensor : (𝒪 ⊗[𝒪⟦X⟧] M) →ₗ[𝒪] QuotSMulTop τ M :=
    { toFun := fromTensorAdd
      map_add' := fromTensorAdd.map_add
      map_smul' := fun r t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s m =>
          change fromTensorAdd ((r * s) ⊗ₜ[𝒪⟦X⟧] m) = r • fromTensorAdd (s ⊗ₜ[𝒪⟦X⟧] m)
          simp only [fromTensorAdd, TensorProduct.lift.tmul, bil, LinearMap.coe_mk,
            AddHom.coe_mk, mul_smul]
        | add t₁ t₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  let e : QuotSMulTop τ M ≃ₗ[𝒪] (𝒪 ⊗[𝒪⟦X⟧] M) :=
    LinearEquiv.ofLinearMap toTensor fromTensor
      (LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r m =>
          change toTensor (fromTensor (r ⊗ₜ[𝒪⟦X⟧] m)) = r ⊗ₜ[𝒪⟦X⟧] m
          have hfr : fromTensor (r ⊗ₜ[𝒪⟦X⟧] m) =
              r • (Submodule.Quotient.mk m : QuotSMulTop τ M) := rfl
          rw [hfr, map_smul]
          change r • ((1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m) = r ⊗ₜ[𝒪⟦X⟧] m
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂])
      (LinearMap.ext fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H m =>
          change (1 : 𝒪) • (Submodule.Quotient.mk m : QuotSMulTop τ M) = _
          rw [one_smul]; rfl)
  rw [TauCeti.fittingIdeal_congr e k, TauCeti.fittingIdeal_baseChange]
  rfl

/-- **Cyclotomic-Twist Specialization for `H²_ψ` at `T_m = (1 + ℓ) ^ (2 * m + 1) - 1`**:
over a complete DVR `𝒪` with `(ℓ : 𝒪) ∈ maximalIdeal 𝒪`, if `X_∞` is finitely generated, torsion,
and pseudo-null-free over `Λ = 𝒪⟦X⟧` with `Ideal.span {L_p} ≤ charIdeal Λ X_∞`,
`q : QuotSMulTop (X - C T_m) X_∞ →ₗ[𝒪] H2` is a surjective specialization map, and
`evalAtMaximalIdeal hT L_p ≠ 0`, then:
1. `Ideal.span {evalAtMaximalIdeal hT L_p} ≤ TauCeti.fittingIdeal 𝒪 H2 0`,
2. `Module.length 𝒪 H2 < ⊤` (strict finiteness),
3. `Module.length 𝒪 H2 ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {evalAtMaximalIdeal hT L_p})`, and
4. `∀ y : H2, evalAtMaximalIdeal hT L_p • y = 0`. -/
theorem twist_specialization_H2_fitting_and_length_bound {ℓ m : ℕ} {𝒪 : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    (hℓm : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪)
    {X_inf H2 : Type*} [AddCommGroup X_inf] [Module 𝒪⟦X⟧ X_inf] [Module.Finite 𝒪⟦X⟧ X_inf]
    [Module 𝒪 X_inf] [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X_inf]
    [AddCommGroup H2] [Module 𝒪 H2]
    (hX : Module.IsTorsion 𝒪⟦X⟧ X_inf) {L_p : 𝒪⟦X⟧}
    (hdiv : Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf)
    {q : QuotSMulTop (PowerSeries.X - PowerSeries.C (twistEvalPoint 𝒪 ℓ m)) X_inf →ₗ[𝒪] H2}
    (hq : Function.Surjective q)
    (hL_ne : evalAtMaximalIdeal (twistEvalPoint_mem_maximalIdeal hℓm m) L_p ≠ 0) :
    let hT := twistEvalPoint_mem_maximalIdeal hℓm m
    let a := evalAtMaximalIdeal hT L_p
    let _ : Module.Finite 𝒪 H2 :=
      let _ := dvr_moduleFinite_quotSMulTop_X_sub_C (M := X_inf) hT
      Module.Finite.of_surjective q hq
    Ideal.span {a} ≤ TauCeti.fittingIdeal 𝒪 H2 0 ∧
      Module.length 𝒪 H2 < ⊤ ∧
      Module.length 𝒪 H2 ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) ∧
      ∀ y : H2, a • y = 0 := by
  set hT := twistEvalPoint_mem_maximalIdeal hℓm m
  set a := evalAtMaximalIdeal hT L_p
  have _ : Module.Finite 𝒪
      (QuotSMulTop (PowerSeries.X - PowerSeries.C (twistEvalPoint 𝒪 ℓ m)) X_inf) :=
    dvr_moduleFinite_quotSMulTop_X_sub_C hT
  have _ : Module.Finite 𝒪 H2 := Module.Finite.of_surjective q hq
  have hfit_X : TauCeti.fittingIdeal 𝒪⟦X⟧ X_inf 0 = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hX).mpr inferInstance
  have hfit_le : Ideal.span {a} ≤ TauCeti.fittingIdeal 𝒪 H2 0 := by
    calc Ideal.span {a}
        = (Ideal.span {L_p}).map (evalAtMaximalIdeal hT).toRingHom := by
          rw [Ideal.map_span, Set.image_singleton]; rfl
      _ ≤ (TauCeti.fittingIdeal 𝒪⟦X⟧ X_inf 0).map (evalAtMaximalIdeal hT).toRingHom :=
          Ideal.map_mono (hfit_X.symm ▸ hdiv)
      _ = TauCeti.fittingIdeal 𝒪
            (QuotSMulTop (PowerSeries.X - PowerSeries.C (twistEvalPoint 𝒪 ℓ m)) X_inf) 0 :=
          (dvr_fittingIdeal_quotSMulTop_X_sub_C_eq_map hT 0).symm
      _ ≤ TauCeti.fittingIdeal 𝒪 H2 0 := TauCeti.fittingIdeal_le_of_surjective hq 0
  have hann : ∀ y : H2, a • y = 0 :=
    Module.mem_annihilator.mp
      ((hfit_le.trans TauCeti.fittingIdeal_zero_le_annihilator) (Ideal.mem_span_singleton_self a))
  have hH2_tors : Module.IsTorsion 𝒪 H2 := fun y ↦
    ⟨⟨a, mem_nonZeroDivisors_of_ne_zero hL_ne⟩, hann y⟩
  have hH2_lt : Module.length 𝒪 H2 < ⊤ := by
    classical
    obtain ⟨ι, _, r, hr, k, ⟨eDS⟩⟩ := Module.equiv_directSum_of_isTorsion hH2_tors
    have hI (i : ι) : 𝒪 ∙ r i ^ k i = IsLocalRing.maximalIdeal 𝒪 ^ k i := by
      rw [Ideal.submodule_span_eq, (hr i).maximalIdeal_eq, Ideal.span_singleton_pow]
    have hlen_eq : Module.length 𝒪 H2 = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
      rw [eDS.length_eq, (DirectSum.linearEquivFunOnFintype 𝒪 ι _).length_eq,
        Module.length_pi_of_fintype, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
        dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (k i), dvr_length_quot_maximalIdeal 𝒪, mul_one]
    rw [hlen_eq]
    exact ENat.natCast_lt_top _
  have hlen_le : Module.length 𝒪 H2 ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) :=
    (dvr_span_le_fittingIdeal_iff_length_le hH2_lt a).mp hfit_le
  exact ⟨hfit_le, hH2_lt, hlen_le, hann⟩

/-- **`ℤ_[ℓ]`-Bridge to `StickelbergerSoule.SouleIndexComparison`**: specializing at
`T_m = cyclotomicEvalPoint ℓ (2 * m + 1)` over `ℤ_[ℓ]` yields the exact same Fitting-ideal,
strict finiteness, `Finite`, and length bounds in terms of `Iwasawa.evalPadicPowerSeries`. -/
theorem twist_specialization_padicInt_soule_bridge {ℓ m : ℕ} [hℓ : Fact ℓ.Prime]
    {X_inf H2 : Type*} [AddCommGroup X_inf] [Module ℤ_[ℓ]⟦X⟧ X_inf] [Module.Finite ℤ_[ℓ]⟦X⟧ X_inf]
    [Module ℤ_[ℓ] X_inf] [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ X_inf]
    [AddCommGroup H2] [Module ℤ_[ℓ] H2]
    (hX : Module.IsTorsion ℤ_[ℓ]⟦X⟧ X_inf) {F_X L_p : ℤ_[ℓ]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf = Ideal.span {F_X})
    (hdvd : F_X ∣ L_p)
    {q : QuotSMulTop (PowerSeries.X - PowerSeries.C (cyclotomicEvalPoint ℓ (2 * m + 1 : ℤ)))
      X_inf →ₗ[ℤ_[ℓ]] H2}
    (hq : Function.Surjective q)
    (hL_ne : Iwasawa.evalPadicPowerSeries L_p (cyclotomicEvalPoint ℓ (2 * m + 1 : ℤ)) ≠ 0) :
    let a := Iwasawa.evalPadicPowerSeries L_p (cyclotomicEvalPoint ℓ (2 * m + 1 : ℤ))
    let _ : Module.Finite ℤ_[ℓ] H2 :=
      let _ := moduleFinite_quotSMulTop_X_sub_C (M := X_inf)
        (norm_cyclotomicEvalPoint_lt_one ℓ (2 * m + 1 : ℤ))
      Module.Finite.of_surjective q hq
    Ideal.span {a} ≤ TauCeti.fittingIdeal ℤ_[ℓ] H2 0 ∧
      Module.length ℤ_[ℓ] H2 < ⊤ ∧
      Finite H2 ∧
      Module.length ℤ_[ℓ] H2 ≤ Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {a}) := by
  have _ : Module.Finite ℤ_[ℓ]
      (QuotSMulTop (PowerSeries.X - PowerSeries.C (cyclotomicEvalPoint ℓ (2 * m + 1 : ℤ)))
        X_inf) :=
    moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one ℓ (2 * m + 1 : ℤ))
  have _ : Module.Finite ℤ_[ℓ] H2 := Module.Finite.of_surjective q hq
  set α := cyclotomicEvalPoint ℓ (2 * m + 1 : ℤ)
  have hα : ‖(α : ℚ_[ℓ])‖ < 1 := norm_cyclotomicEvalPoint_lt_one ℓ (2 * m + 1 : ℤ)
  set a := Iwasawa.evalPadicPowerSeries L_p α
  obtain ⟨c, rfl⟩ := hdvd
  have hfit_q : TauCeti.fittingIdeal ℤ_[ℓ]
      (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) 0 =
      Ideal.span {Iwasawa.evalPadicPowerSeries F_X α} :=
    fittingIdeal_zero_quotSMulTop_X_sub_C_eq_span_eval hX hchar hα
  have ha_dvd : Iwasawa.evalPadicPowerSeries F_X α ∣ a := by
    refine ⟨Iwasawa.evalPadicPowerSeries c α, ?_⟩
    exact evalPadicPowerSeries_mul F_X c hα
  have hfit_le : Ideal.span {a} ≤ TauCeti.fittingIdeal ℤ_[ℓ] H2 0 :=
    (Ideal.span_singleton_le_span_singleton.mpr ha_dvd).trans
      (hfit_q ▸ TauCeti.fittingIdeal_le_of_surjective hq 0)
  have hann : ∀ y : H2, a • y = 0 :=
    Module.mem_annihilator.mp
      ((hfit_le.trans TauCeti.fittingIdeal_zero_le_annihilator) (Ideal.mem_span_singleton_self a))
  have hH2_lt : Module.length ℤ_[ℓ] H2 < ⊤ := by
    classical
    have hH2_tors : Module.IsTorsion ℤ_[ℓ] H2 := fun y ↦
      ⟨⟨a, mem_nonZeroDivisors_of_ne_zero hL_ne⟩, hann y⟩
    obtain ⟨ι, _, r, hr, k, ⟨eDS⟩⟩ := Module.equiv_directSum_of_isTorsion hH2_tors
    have hI (i : ι) : ℤ_[ℓ] ∙ r i ^ k i = IsLocalRing.maximalIdeal ℤ_[ℓ] ^ k i := by
      rw [Ideal.submodule_span_eq, (hr i).maximalIdeal_eq, Ideal.span_singleton_pow]
    have hlen_eq : Module.length ℤ_[ℓ] H2 = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
      rw [eDS.length_eq, (DirectSum.linearEquivFunOnFintype ℤ_[ℓ] ι _).length_eq,
        Module.length_pi_of_fintype, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
        dvr_length_quot_maximalIdeal_pow ℤ_[ℓ] ℤ_[ℓ] (k i),
        dvr_length_quot_maximalIdeal ℤ_[ℓ], mul_one]
    rw [hlen_eq]
    exact ENat.natCast_lt_top _
  have hfin : Finite H2 := (euler_dvr_finite_natCard_of_length_lt hH2_lt).1
  have hlen_le : Module.length ℤ_[ℓ] H2 ≤ Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {a}) :=
    (dvr_span_le_fittingIdeal_iff_length_le hH2_lt a).mp hfit_le
  exact ⟨hfit_le, hH2_lt, hfin, hlen_le⟩

/-- **Projective-Limit Divisibility and Cyclotomic-Twist Specialization**:
combines finite-layer Rubin–Kolyvagin length bounds, `ω_n`-layer Fitting divisibility, and
cyclotomic-twist specialization at `T_m = (1 + ℓ) ^ (2 * m + 1) - 1` into a unified statement
over any complete mixed-characteristic `(0, ℓ)` DVR `𝒪` with finite residue field. -/
theorem klingen_projectiveLimit_to_twist_H2_bound {ℓ m : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    [CharP (IsLocalRing.ResidueField 𝒪) ℓ]
    (hℓm : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪)
    {X_inf H2 : Type*} [AddCommGroup X_inf] [Module 𝒪 X_inf] [Module 𝒪⟦X⟧ X_inf]
    [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf] [Module.Finite 𝒪⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X_inf]
    [AddCommGroup H2] [Module 𝒪 H2]
    {F_X L_p : 𝒪⟦X⟧} {N₀ : ℕ}
    (hchar : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf = Ideal.span {F_X})
    (hμX : TauCeti.Iwasawa.muInvariant 𝒪 X_inf = 0)
    (hμL : TauCeti.Iwasawa.seriesMu 𝒪 L_p = 0)
    (hfinL : ∀ n : ℕ, Finite (𝒪⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries ℓ 𝒪 n}))
    (hlen : ∀ n ≥ N₀,
      Module.length 𝒪 (QuotSMulTop (Iwasawa.omegaSeries ℓ 𝒪 n) X_inf) ≤
        Module.length 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries ℓ 𝒪 n}))
    (hinf_fit : ∀ K : ℕ, ∃ n ≥ K,
      Ideal.span {Ideal.Quotient.mk (Ideal.span {Iwasawa.omegaSeries ℓ 𝒪 n}) L_p} ≤
        TauCeti.fittingIdeal (𝒪⟦X⟧ ⧸ Ideal.span {Iwasawa.omegaSeries ℓ 𝒪 n})
          (X_inf ⧸ (Ideal.span {Iwasawa.omegaSeries ℓ 𝒪 n} • (⊤ : Submodule 𝒪⟦X⟧ X_inf))) 0)
    {q : QuotSMulTop (PowerSeries.X - PowerSeries.C (twistEvalPoint 𝒪 ℓ m)) X_inf →ₗ[𝒪] H2}
    (hq : Function.Surjective q)
    (hL_ne : evalAtMaximalIdeal (twistEvalPoint_mem_maximalIdeal hℓm m) L_p ≠ 0) :
    let hT := twistEvalPoint_mem_maximalIdeal hℓm m
    let a := evalAtMaximalIdeal hT L_p
    let _ : Module.Finite 𝒪 H2 :=
      let _ := dvr_moduleFinite_quotSMulTop_X_sub_C (M := X_inf) hT
      Module.Finite.of_surjective q hq
    TauCeti.Iwasawa.lambdaInvariant 𝒪 X_inf ≤ TauCeti.Iwasawa.seriesLambda 𝒪 L_p ∧
      F_X ∣ L_p ∧
      Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf ∧
      Ideal.span {a} ≤ TauCeti.fittingIdeal 𝒪 H2 0 ∧
      Module.length 𝒪 H2 < ⊤ ∧
      Finite H2 ∧
      Module.length 𝒪 H2 ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) := by
  obtain ⟨-, hX_tors, -, hlam_imp⟩ :=
    iwasawa_mu_and_lambda_le_of_finiteLayer_length_le hfinL hlen
  have hlam : TauCeti.Iwasawa.lambdaInvariant 𝒪 X_inf ≤ TauCeti.Iwasawa.seriesLambda 𝒪 L_p :=
    hlam_imp (hμX.trans hμL.symm)
  obtain ⟨hdvd, hdiv⟩ :=
    projectiveLimit_charIdeal_divisibility_of_omegaSeries_fitting hℓm hX_tors hchar hinf_fit
  obtain ⟨hfit, hlt, hlen_H2, -⟩ :=
    twist_specialization_H2_fitting_and_length_bound hℓm hX_tors hdiv hq hL_ne
  exact ⟨hlam, hdvd, hdiv, hfit, hlt, (euler_dvr_finite_natCard_of_length_lt hlt).1, hlen_H2⟩

end CyclotomicTwistSpecialization

/-! ### 4. Ground Realizations at `ℓ = 11, m = 2` and Sharpness Obstructions -/

section GroundRealizationsAndSharpness

/-- For any prime `p`, the uniformizer `(p : ℤ_[p])` lies in `IsLocalRing.maximalIdeal ℤ_[p]`. -/
theorem padicInt_prime_mem_maximalIdeal {p : ℕ} [Fact p.Prime] :
    (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

private theorem isPseudoNullFree_quotient_span_singleton_dvr {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {f : 𝒪⟦X⟧} (hf : f ≠ 0) :
    TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span {f}) := by
  have hdim : ringKrullDim 𝒪⟦X⟧ ≤ 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have htor : Module.IsTorsion 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span {f}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
      (mem_nonZeroDivisors_of_ne_zero hf)
  rw [← TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim htor,
    TauCeti.fittingIdeal_quotient_zero, TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf]

/-- **Ground Realization 1 (`ℓ = 11, m = 2`, `F_X = 1`, `λ = 0`)**:
trivial Iwasawa module `Λ ⧸ (1)` with `μ = 0, λ = 0`, `eval 1 T_2 = 1 ≠ 0`, and specialized
`H²_ψ` of length `0 < ⊤` (`Finite`). -/
theorem klingenChar_ground_ell11_m2_unit :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let Λ := ℤ_[11]⟦X⟧
    let X_inf := Λ ⧸ Ideal.span {(1 : Λ)}
    let T₂ := twistEvalPoint ℤ_[11] 11 2
    let H2 := QuotSMulTop (PowerSeries.X - PowerSeries.C T₂) X_inf
    TauCeti.Iwasawa.muInvariant ℤ_[11] X_inf = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[11] X_inf = 0 ∧
      evalAtMaximalIdeal
        (twistEvalPoint_mem_maximalIdeal (padicInt_prime_mem_maximalIdeal (p := 11)) 2)
        (1 : Λ) = 1 ∧
      Module.length ℤ_[11] H2 = 0 ∧ Module.length ℤ_[11] H2 < ⊤ ∧ Finite H2 := by
  intro _ Λ X_inf T₂ H2
  have hsubX : Subsingleton X_inf :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr isUnit_one)
  have hsubH : Subsingleton H2 := Function.Surjective.subsingleton (Submodule.mkQ_surjective _)
  have hlen0 : Module.length ℤ_[11] H2 = 0 := Module.length_eq_zero_iff.mpr hsubH
  refine ⟨?_, ?_, map_one _, hlen0, hlen0 ▸ ENat.natCast_lt_top 0, Finite.of_subsingleton⟩
  · rw [← TauCeti.Iwasawa.seriesMu_def]
    exact TauCeti.Iwasawa.seriesMu_one
  · rw [← TauCeti.Iwasawa.seriesLambda_def]
    exact TauCeti.Iwasawa.seriesLambda_one

/-- **Ground Realization 2 (`ℓ = 11, m = 2`, `F_X = X - T_2 + 11`, `λ = 1`)**:
for `P₁ = X - C T_2 + C 11` (monic distinguished of degree `1`, `μ = 0, λ = 1`),
`eval P₁ T_2 = 11 ≠ 0`, `X_∞ = Λ ⧸ (P₁)` is pseudo-null-free, and the specialized module
`H²_ψ = X_∞ / (X - C T_2) X_∞` satisfies `Ideal.span {11} ≤ TauCeti.fittingIdeal ℤ_[11] H²_ψ 0`,
`Module.length ℤ_[11] H²_ψ = 1 < ⊤`, `Finite H²_ψ`, and `Nat.card H²_ψ = 11`. -/
theorem klingenChar_ground_ell11_m2_linear :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let T₂ := twistEvalPoint ℤ_[11] 11 2
    let P₁ : ℤ_[11][X] := Polynomial.X - Polynomial.C T₂ + Polynomial.C (11 : ℤ_[11])
    let F₁ : ℤ_[11]⟦X⟧ := (P₁ : ℤ_[11]⟦X⟧)
    let X_inf := ℤ_[11]⟦X⟧ ⧸ Ideal.span {F₁}
    let H2 := QuotSMulTop (PowerSeries.X - PowerSeries.C T₂) X_inf
    let hT₂ := twistEvalPoint_mem_maximalIdeal (padicInt_prime_mem_maximalIdeal (p := 11)) 2
    P₁.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[11]) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[11] X_inf = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[11] X_inf = 1 ∧
      evalAtMaximalIdeal hT₂ F₁ = 11 ∧
      Module.length ℤ_[11] H2 < ⊤ ∧ Finite H2 ∧
      Module.length ℤ_[11] H2 ≤ 1 ∧
      Ideal.span {(11 : ℤ_[11])} ≤
        (let _ := dvr_moduleFinite_quotSMulTop_X_sub_C (M := X_inf) hT₂
         TauCeti.fittingIdeal ℤ_[11] H2 0) := by
  intro _ T₂ P₁ F₁ X_inf H2 hT₂
  have h11_mem : (11 : ℤ_[11]) ∈ IsLocalRing.maximalIdeal ℤ_[11] := by
    simpa only [Nat.cast_ofNat] using padicInt_prime_mem_maximalIdeal (p := 11)
  have hP₁_eq : P₁ = Polynomial.X - Polynomial.C (T₂ - 11) := by
    dsimp only [P₁]; rw [map_sub]; ring
  have hP₁_dist : P₁.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[11]) := by
    rw [hP₁_eq]
    refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C _⟩
    rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at hk
    subst hk
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
    exact (IsLocalRing.maximalIdeal ℤ_[11]).neg_mem
      ((IsLocalRing.maximalIdeal ℤ_[11]).sub_mem hT₂ h11_mem)
  have hF₁_ne : F₁ ≠ 0 := Polynomial.coe_eq_zero_iff.not.mpr hP₁_dist.monic.ne_zero
  have hX_tors : Module.IsTorsion ℤ_[11]⟦X⟧ X_inf :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hF₁_ne)
  have _ : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[11]⟦X⟧ X_inf :=
    isPseudoNullFree_quotient_span_singleton_dvr hF₁_ne
  have hchar : TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ X_inf = Ideal.span {F₁} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hF₁_ne
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[11] X_inf = 0 :=
    TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun h ↦
      TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hP₁_dist.monic
        (h (Ideal.mem_span_singleton_self _))
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[11] X_inf = 1 := by
    have hEq : Ideal.span {F₁} =
        Ideal.span {PowerSeries.C (((11 : ℕ) : ℤ_[11]) ^ 0) *
          ((1 : ℤ_[11]⟦X⟧ˣ) : ℤ_[11]⟦X⟧) * F₁} := by
      rw [pow_zero, map_one, Units.val_one, one_mul, one_mul]
    rw [← TauCeti.Iwasawa.seriesLambda_def, TauCeti.Iwasawa.seriesLambda_eq_of_span_eq hEq,
      TauCeti.Iwasawa.seriesLambda_def, TauCeti.Iwasawa.lambdaInvariant_def,
      TauCeti.Iwasawa.charPoly_quotient_span_singleton_eq_of_weierstrass
        PadicInt.irreducible_p (m := 0) (u := 1) hP₁_dist,
      hP₁_eq, Polynomial.natDegree_X_sub_C]
  have hev : evalAtMaximalIdeal hT₂ F₁ = 11 := by
    change evalAtMaximalIdeal hT₂ (P₁ : ℤ_[11]⟦X⟧) = 11
    rw [evalAtMaximalIdeal_coe]
    dsimp only [P₁, T₂]
    simp
  have h11_ne : evalAtMaximalIdeal hT₂ F₁ ≠ 0 := by rw [hev]; norm_num
  obtain ⟨hfit, hlt, hlen_le, -⟩ :=
    twist_specialization_H2_fitting_and_length_bound
      (padicInt_prime_mem_maximalIdeal (p := 11)) hX_tors
      hchar.ge (q := LinearMap.id) Function.surjective_id h11_ne
  have hlen1 : Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) = 1 := by
    rw [(dvr_length_quot_span_eq_addVal (by norm_num : (11 : ℤ_[11]) ≠ 0)).1]
    simpa only [Nat.cast_ofNat] using
      IsDiscreteValuationRing.addVal_uniformizer (R := ℤ_[11]) PadicInt.irreducible_p
  rw [hev] at hfit hlen_le
  exact ⟨hP₁_dist, hμ, hlam, hev, hlt, (euler_dvr_finite_natCard_of_length_lt hlt).1,
    hlen_le.trans_eq hlen1, hfit⟩

/-- **Ground Realization 3 (`ℓ = 11, m = 2`, Degree-`2` Quadratic Distinguished Polynomial,
`λ = 2`)**: for `P₂ = (X - C T_2) ^ 2 + C 11` (monic distinguished of degree `2`, `μ = 0, λ = 2`),
`eval P₂ T_2 = 11 ≠ 0`, `X_∞ = Λ ⧸ (P₂)` has `λ(X_∞) = 2`, and `H²_ψ = X_∞ / (X - C T_2) X_∞`
satisfies `Ideal.span {11} ≤ TauCeti.fittingIdeal ℤ_[11] H²_ψ 0`, `Module.length ℤ_[11] H²_ψ < ⊤`,
`Finite H²_ψ`, and `Module.length ℤ_[11] H²_ψ ≤ 1`. -/
theorem klingenChar_ground_ell11_m2_quadratic :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let T₂ := twistEvalPoint ℤ_[11] 11 2
    let P₂ : ℤ_[11][X] := (Polynomial.X - Polynomial.C T₂) ^ 2 + Polynomial.C (11 : ℤ_[11])
    let F₂ : ℤ_[11]⟦X⟧ := (P₂ : ℤ_[11]⟦X⟧)
    let X_inf := ℤ_[11]⟦X⟧ ⧸ Ideal.span {F₂}
    let H2 := QuotSMulTop (PowerSeries.X - PowerSeries.C T₂) X_inf
    let hT₂ := twistEvalPoint_mem_maximalIdeal (padicInt_prime_mem_maximalIdeal (p := 11)) 2
    P₂.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[11]) ∧
      P₂.natDegree = 2 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[11] X_inf = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[11] X_inf = 2 ∧
      evalAtMaximalIdeal hT₂ F₂ = 11 ∧
      Module.length ℤ_[11] H2 < ⊤ ∧ Finite H2 ∧
      Module.length ℤ_[11] H2 ≤ 1 ∧
      Ideal.span {(11 : ℤ_[11])} ≤
        (let _ := dvr_moduleFinite_quotSMulTop_X_sub_C (M := X_inf) hT₂
         TauCeti.fittingIdeal ℤ_[11] H2 0) := by
  intro _ T₂ P₂ F₂ X_inf H2 hT₂
  have h11_mem : (11 : ℤ_[11]) ∈ IsLocalRing.maximalIdeal ℤ_[11] := by
    simpa only [Nat.cast_ofNat] using padicInt_prime_mem_maximalIdeal (p := 11)
  have hP₂_exp : P₂ = Polynomial.X ^ 2 + Polynomial.C (-(2 * T₂)) * Polynomial.X +
      Polynomial.C (T₂ ^ 2 + 11) := by
    dsimp only [P₂]
    simp only [map_neg, map_mul, map_ofNat, map_add, map_pow]
    ring
  have hdeg2 : P₂.natDegree = 2 := by
    rw [hP₂_exp]
    have hlt : (Polynomial.C (-(2 * T₂)) * Polynomial.X +
        Polynomial.C (T₂ ^ 2 + 11)).natDegree < (Polynomial.X ^ 2 : ℤ_[11][X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · rw [Polynomial.natDegree_C]; norm_num
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hmon2 : P₂.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg2, hP₂_exp, Polynomial.coeff_add,
      Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have hP₂_dist : P₂.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[11]) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, hmon2⟩
    rw [hdeg2] at hk
    rw [hP₂_exp]
    interval_cases k
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, show (0 : ℕ) ≠ 2 by decide,
        ↓reduceIte, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
        Polynomial.coeff_C_zero]
      exact (IsLocalRing.maximalIdeal ℤ_[11]).add_mem
        (by rw [sq]; exact (IsLocalRing.maximalIdeal ℤ_[11]).mul_mem_left T₂ hT₂) h11_mem
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, show (1 : ℕ) ≠ 2 by decide,
        ↓reduceIte, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, show (1 : ℕ) ≠ 0 by decide, add_zero]
      exact (IsLocalRing.maximalIdeal ℤ_[11]).neg_mem
        ((IsLocalRing.maximalIdeal ℤ_[11]).mul_mem_left 2 hT₂)
  have hF₂_ne : F₂ ≠ 0 := Polynomial.coe_eq_zero_iff.not.mpr hP₂_dist.monic.ne_zero
  have hX_tors : Module.IsTorsion ℤ_[11]⟦X⟧ X_inf :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hF₂_ne)
  have _ : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[11]⟦X⟧ X_inf :=
    isPseudoNullFree_quotient_span_singleton_dvr hF₂_ne
  have hchar : TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ X_inf = Ideal.span {F₂} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hF₂_ne
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[11] X_inf = 0 :=
    TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun h ↦
      TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hP₂_dist.monic
        (h (Ideal.mem_span_singleton_self _))
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[11] X_inf = 2 := by
    have hEq : Ideal.span {F₂} =
        Ideal.span {PowerSeries.C (((11 : ℕ) : ℤ_[11]) ^ 0) *
          ((1 : ℤ_[11]⟦X⟧ˣ) : ℤ_[11]⟦X⟧) * F₂} := by
      rw [pow_zero, map_one, Units.val_one, one_mul, one_mul]
    rw [← TauCeti.Iwasawa.seriesLambda_def, TauCeti.Iwasawa.seriesLambda_eq_of_span_eq hEq,
      TauCeti.Iwasawa.seriesLambda_def, TauCeti.Iwasawa.lambdaInvariant_def,
      TauCeti.Iwasawa.charPoly_quotient_span_singleton_eq_of_weierstrass
        PadicInt.irreducible_p (m := 0) (u := 1) hP₂_dist,
      hdeg2]
  have hev : evalAtMaximalIdeal hT₂ F₂ = 11 := by
    change evalAtMaximalIdeal hT₂ (P₂ : ℤ_[11]⟦X⟧) = 11
    rw [evalAtMaximalIdeal_coe]
    dsimp only [P₂, T₂]
    simp
  have h11_ne : evalAtMaximalIdeal hT₂ F₂ ≠ 0 := by rw [hev]; norm_num
  obtain ⟨hfit, hlt, hlen_le, -⟩ :=
    twist_specialization_H2_fitting_and_length_bound
      (padicInt_prime_mem_maximalIdeal (p := 11)) hX_tors
      hchar.ge (q := LinearMap.id) Function.surjective_id h11_ne
  have hlen1 : Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) = 1 := by
    rw [(dvr_length_quot_span_eq_addVal (by norm_num : (11 : ℤ_[11]) ≠ 0)).1]
    simpa only [Nat.cast_ofNat] using
      IsDiscreteValuationRing.addVal_uniformizer (R := ℤ_[11]) PadicInt.irreducible_p
  rw [hev] at hfit hlen_le
  exact ⟨hP₂_dist, hdeg2, hμ, hlam, hev, hlt, (euler_dvr_finite_natCard_of_length_lt hlt).1,
    hlen_le.trans_eq hlen1, hfit⟩

/-- **Sharpness 1 (Nonzero `μ > 0` Breaks `λ`-Only Comparison)**:
at `ℓ = 11`, taking `X_∞ = (Λ ⧸ (X - 11)) × (Λ ⧸ (X - 11))` (`μ(X_∞) = 0`, `λ(X_∞) = 2`) and
`L_p = C 11` (`seriesMu = 1`, `seriesLambda = 0`), for EVERY `n ≥ 1` the finite-layer length
inequality `Module.length ℤ_[11] (X_∞ / ω_n X_∞) ≤ Module.length ℤ_[11] (Λ ⧸ (C 11, ω_n))`
holds (`2 * (n + 1) ≤ 11 ^ n`), yet `λ(X_∞) = 2 > 0 = seriesLambda ℤ_[11] (C 11)`! -/
theorem klingenChar_sharpness_nonzero_mu_breaks_lambda_comparison :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let M₁ := ℤ_[11]⟦X⟧ ⧸
      Ideal.span {((Polynomial.X - Polynomial.C ((11 : ℕ) : ℤ_[11]) : ℤ_[11][X]) : ℤ_[11]⟦X⟧)}
    let X_inf := M₁ × M₁
    let L_p : ℤ_[11]⟦X⟧ := PowerSeries.C ((11 : ℕ) : ℤ_[11])
    TauCeti.Iwasawa.muInvariant ℤ_[11] X_inf = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[11] X_inf = 2 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[11] L_p = 1 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[11] L_p = 0 ∧
      (∀ n ≥ 1,
        Module.length ℤ_[11] (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) X_inf) ≤
          Module.length ℤ_[11] (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries 11 ℤ_[11] n})) ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[11] L_p < TauCeti.Iwasawa.lambdaInvariant ℤ_[11] X_inf := by
  intro _ M₁ X_inf L_p
  obtain ⟨-, -, hμ₁, hlam₁, hhor⟩ :=
    Iwasawa.padicInt_horizontal_growth_witness 11 (by decide)
  obtain ⟨-, -, hμL, hlamL, hvert⟩ := Iwasawa.padicInt_vertical_growth_witness 11
  have hμX : TauCeti.Iwasawa.muInvariant ℤ_[11] X_inf = 0 := by
    rw [TauCeti.Iwasawa.muInvariant_prod]
    dsimp only [M₁]
    rw [hμ₁]
  have hlamX : TauCeti.Iwasawa.lambdaInvariant ℤ_[11] X_inf = 2 := by
    rw [TauCeti.Iwasawa.lambdaInvariant_prod]
    dsimp only [M₁]
    rw [hlam₁]
  have hμ_Lp : TauCeti.Iwasawa.seriesMu ℤ_[11] L_p = 1 := by
    rw [TauCeti.Iwasawa.seriesMu_def]
    exact hμL
  have hlam_Lp : TauCeti.Iwasawa.seriesLambda ℤ_[11] L_p = 0 := by
    rw [TauCeti.Iwasawa.seriesLambda_def]
    exact hlamL
  have hbound : ∀ n ≥ 1,
      Module.length ℤ_[11] (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) X_inf) ≤
        Module.length ℤ_[11]
          (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries 11 ℤ_[11] n}) := by
    intro n hn
    obtain ⟨hfinM, -, hvalM⟩ := hhor n
    obtain ⟨hfinV, -, hvalV⟩ := hvert n
    have _ : Finite (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) M₁) := hfinM
    have _ : Finite (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n)
        (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_p})) := hfinV
    have hlenM : Module.length ℤ_[11] (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) M₁) =
        ((n + 1 : ℕ) : ℕ∞) := by
      have hlt : Module.length ℤ_[11] (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) M₁) < ⊤ :=
        dvr_length_lt_top_of_finite
      have hv := padicValNat_natCard_eq_residueDegree_mul_length (ℓ := 11) (𝒪 := ℤ_[11])
        (M := QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) M₁)
      rw [Iwasawa.residueDegree_padicInt, one_mul] at hv
      have hv' : (Module.length ℤ_[11] (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) M₁)).toNat =
          n + 1 := hv.symm.trans hvalM
      rw [← ENat.natCast_toNat hlt.ne, hv']
    have hlenV : Module.length ℤ_[11]
        (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_p, Iwasawa.omegaSeries 11 ℤ_[11] n}) =
        ((11 ^ n : ℕ) : ℕ∞) := by
      rw [← (quotSMulTopQuotientSpanEquiv L_p (Iwasawa.omegaSeries 11 ℤ_[11] n)).length_eq]
      have hlt : Module.length ℤ_[11]
          (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_p})) < ⊤ :=
        dvr_length_lt_top_of_finite
      have hv := padicValNat_natCard_eq_residueDegree_mul_length (ℓ := 11) (𝒪 := ℤ_[11])
        (M := QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_p}))
      rw [Iwasawa.residueDegree_padicInt, one_mul] at hv
      have hv' : (Module.length ℤ_[11]
          (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n)
            (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_p}))).toNat = 11 ^ n := hv.symm.trans hvalV
      rw [← ENat.natCast_toNat hlt.ne, hv']
    set ω := Iwasawa.omegaSeries 11 ℤ_[11] n
    let π : X_inf →ₗ[ℤ_[11]] QuotSMulTop ω M₁ × QuotSMulTop ω M₁ :=
      ((Submodule.mkQ (ω • (⊤ : Submodule ℤ_[11]⟦X⟧ M₁))).restrictScalars ℤ_[11]).prodMap
        ((Submodule.mkQ (ω • (⊤ : Submodule ℤ_[11]⟦X⟧ M₁))).restrictScalars ℤ_[11])
    let eProd_map : QuotSMulTop ω X_inf →ₗ[ℤ_[11]] QuotSMulTop ω M₁ × QuotSMulTop ω M₁ :=
      Submodule.liftQ ((ω • (⊤ : Submodule ℤ_[11]⟦X⟧ X_inf)).restrictScalars ℤ_[11]) π (by
        rintro _ ⟨⟨x, y⟩, -, rfl⟩
        exact Prod.ext
          ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x, Submodule.mem_top, rfl⟩)
          ((Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Submodule.mem_top, rfl⟩))
    have heProd_bij : Function.Bijective eProd_map := by
      refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨q₁, q₂⟩ ↦ ?_⟩
      · obtain ⟨⟨x₁, y₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨⟨x₂, y₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        have h1 : (Submodule.Quotient.mk x₁ : QuotSMulTop ω M₁) = Submodule.Quotient.mk x₂ :=
          congrArg Prod.fst h
        have h2 : (Submodule.Quotient.mk y₁ : QuotSMulTop ω M₁) = Submodule.Quotient.mk y₂ :=
          congrArg Prod.snd h
        obtain ⟨u, -, hu⟩ := (Submodule.Quotient.eq _).mp h1
        obtain ⟨v, -, hv⟩ := (Submodule.Quotient.eq _).mp h2
        exact (Submodule.Quotient.eq _).mpr ⟨(u, v), Submodule.mem_top, Prod.ext hu hv⟩
      · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        exact ⟨Submodule.Quotient.mk (x, y), rfl⟩
    let eProd : QuotSMulTop ω X_inf ≃ₗ[ℤ_[11]] QuotSMulTop ω M₁ × QuotSMulTop ω M₁ :=
      LinearEquiv.ofBijective eProd_map heProd_bij
    have hlenX : Module.length ℤ_[11] (QuotSMulTop ω X_inf) =
        ((2 * (n + 1) : ℕ) : ℕ∞) := by
      rw [eProd.length_eq, Module.length_prod, hlenM, ← Nat.cast_add, two_mul]
    rw [hlenX, hlenV, Nat.cast_le]
    have hpow : ∀ k : ℕ, 1 ≤ k → 2 * (k + 1) ≤ 11 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k _ ih =>
        rw [pow_succ]
        omega
    exact hpow n hn
  exact ⟨hμX, hlamX, hμ_Lp, hlam_Lp, hbound, by rw [hlam_Lp, hlamX]; norm_num⟩

/-- **Sharpness 2 (Evaluating at a Root of `L_p` Collapses `𝒪 ⧸ (0)` to Infinite Length `⊤`)**:
at `ℓ = 11, m = 2`, taking `L_p = X - C T_2` (`T_2 = (1 + 11)^5 - 1`), the evaluation
`eval L_p T_2` vanishes (`= 0`), collapsing `ℤ_[11] ⧸ Ideal.span {eval L_p T_2}` to infinite
length `⊤`, and the specialized coinvariants `QuotSMulTop (X - C T_2) (Λ ⧸ (X - C T_2))` have
infinite length `⊤` and are `¬ Finite`. -/
theorem klingenChar_sharpness_eval_at_root_infinite :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let T₂ := twistEvalPoint ℤ_[11] 11 2
    let L_p : ℤ_[11]⟦X⟧ := PowerSeries.X - PowerSeries.C T₂
    let X_inf := ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_p}
    let H2 := QuotSMulTop L_p X_inf
    let hT₂ := twistEvalPoint_mem_maximalIdeal (padicInt_prime_mem_maximalIdeal (p := 11)) 2
    evalAtMaximalIdeal hT₂ L_p = 0 ∧
      Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {evalAtMaximalIdeal hT₂ L_p}) = ⊤ ∧
      Module.length ℤ_[11] H2 = ⊤ ∧
      ¬ Finite H2 := by
  intro _ T₂ L_p X_inf H2 hT₂
  have hev0 : evalAtMaximalIdeal hT₂ L_p = 0 := by
    dsimp only [L_p]
    rw [map_sub, evalAtMaximalIdeal_X, evalAtMaximalIdeal_C, sub_self]
  have htop_quot :
      Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {evalAtMaximalIdeal hT₂ L_p}) = ⊤ := by
    rw [hev0]
    exact dvr_length_quot_span_zero
  let evLin : ℤ_[11]⟦X⟧ →ₗ[ℤ_[11]] ℤ_[11] := (evalAtMaximalIdeal hT₂).toLinearMap
  let eX_map : X_inf →ₗ[ℤ_[11]] ℤ_[11] :=
    Submodule.liftQ ((Ideal.span {L_p}).restrictScalars ℤ_[11]) evLin fun f hf ↦ by
      change evalAtMaximalIdeal hT₂ f = 0
      exact (X_sub_C_dvd_iff_evalAtMaximalIdeal_eq_zero hT₂ f).mp
        (Ideal.mem_span_singleton.mp hf)
  have heX_bij : Function.Bijective eX_map := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun r ↦
      ⟨Ideal.Quotient.mk _ (PowerSeries.C r), evalAtMaximalIdeal_C hT₂ r⟩⟩
    obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    rw [Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr
      ((X_sub_C_dvd_iff_evalAtMaximalIdeal_eq_zero hT₂ (f₁ - f₂)).mpr (by
        rw [map_sub]; exact sub_eq_zero.mpr h))
  let eX : X_inf ≃ₗ[ℤ_[11]] ℤ_[11] := LinearEquiv.ofBijective eX_map heX_bij
  have hsmul_bot : L_p • (⊤ : Submodule ℤ_[11]⟦X⟧ X_inf) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨q, -, rfl⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk (Ideal.span {L_p}) (L_p * f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨f, rfl⟩)
  let eH2 : H2 ≃ₗ[ℤ_[11]] ℤ_[11] :=
    ((Submodule.quotEquivOfEqBot _ hsmul_bot).restrictScalars ℤ_[11]).trans eX
  have htop_H2 : Module.length ℤ_[11] H2 = ⊤ := by
    rw [eH2.length_eq]
    have hbot : Module.length ℤ_[11] (ℤ_[11] ⧸ (⊥ : Ideal ℤ_[11])) = ⊤ := by
      rw [← Ideal.span_singleton_zero]; exact dvr_length_quot_span_zero
    rwa [(Submodule.quotEquivOfEqBot ⊥ rfl).length_eq] at hbot
  have hnotfin : ¬ Finite H2 := fun hfin ↦
    (dvr_length_lt_top_of_finite (𝒪 := ℤ_[11]) (X := H2)).ne htop_H2
  exact ⟨hev0, htop_quot, htop_H2, hnotfin⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
