/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Abstract Iwasawa Main Conjecture Framework over $\Lambda = \mathcal{O}\llbracket T \rrbracket$

Textbook Iwasawa-theoretic Main Conjecture framework over $\Lambda = \mathcal{O}\llbracket T
\rrbracket$ ($\mathcal{O}$ a complete DVR): (1) Weierstrass preparation, $(\mu, \lambda)$-
invariants, UFD structure, prime spectrum trichotomy, and height-$1$ DVR localizations;
(2) pseudo-null modules, pseudo-isomorphisms, characteristic ideals, localization recovery,
pseudo-isomorphism invariance, and exact short-exact-sequence multiplicativity; (3) character-wise
analytic class-number index-equality upgrades, $\mathbb{Z}_{5}\llbracket T \rrbracket$ ground
realization, and strict-divisibility sharpness.
-/

open IsLocalRing IsDiscreteValuationRing
open scoped Polynomial PowerSeries BigOperators Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

/-! ### Section 1: Weierstrass Preparation, $(\mu, \lambda)$-Invariants, and UFD Structure -/

section WeierstrassDefs

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- Uniformizer-independent Weierstrass $\mu$-invariant of $f \in \mathcal{O}\llbracket X
\rrbracket$ (with $\mu(0) = \top$). -/
@[expose]
noncomputable def mainConjBaseMu (f : 𝒪⟦X⟧) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ k : ℕ, PowerSeries.coeff k f ∉ maximalIdeal 𝒪 ^ (n + 1)), (n : ℕ∞)

/-- Uniformizer-independent Weierstrass $\lambda$-invariant of $f \in \mathcal{O}\llbracket X
\rrbracket$ (with $\lambda(0) = \top$). -/
@[expose]
noncomputable def mainConjBaseLambda (f : 𝒪⟦X⟧) : ℕ∞ :=
  ⨅ (k : ℕ)
    (_ : ∃ m : ℕ, (∀ j : ℕ, PowerSeries.coeff j f ∈ maximalIdeal 𝒪 ^ m) ∧
      PowerSeries.coeff k f ∉ maximalIdeal 𝒪 ^ (m + 1)), (k : ℕ∞)

@[simp]
theorem mainConjBase_mu_zero : mainConjBaseMu (0 : 𝒪⟦X⟧) = ⊤ := by
  simp only [mainConjBaseMu, map_zero, Submodule.zero_mem, not_true_eq_false, exists_false,
    iInf_false, iInf_top]

@[simp]
theorem mainConjBase_lambda_zero : mainConjBaseLambda (0 : 𝒪⟦X⟧) = ⊤ := by
  simp only [mainConjBaseLambda, map_zero, Submodule.zero_mem, not_true_eq_false, and_false,
    exists_false, iInf_false, iInf_top]

private lemma mainConjBase_mem_maxPow_iff_dvd {ϖ : 𝒪} (hϖ : Irreducible ϖ) (a : 𝒪) (n : ℕ) :
    a ∈ maximalIdeal 𝒪 ^ n ↔ ϖ ^ n ∣ a := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

private lemma mainConjBase_map_residue_eq_zero_iff (g : 𝒪⟦X⟧) :
    g.map (residue 𝒪) = 0 ↔ ∀ j : ℕ, PowerSeries.coeff j g ∈ maximalIdeal 𝒪 := by
  refine ⟨fun h j => ?_, fun h => ?_⟩
  · have hj : PowerSeries.coeff j (g.map (residue 𝒪)) = 0 := by rw [h, map_zero]
    rwa [PowerSeries.coeff_map, ← RingHom.mem_ker, IsLocalRing.ker_residue] at hj
  · ext j; rw [PowerSeries.coeff_map, map_zero, ← RingHom.mem_ker, IsLocalRing.ker_residue]
    exact h j

private lemma mainConjBase_C_dvd_of_map_residue_eq_zero {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    {g : 𝒪⟦X⟧} (hg : g.map (residue 𝒪) = 0) : PowerSeries.C ϖ ∣ g := by
  have hdvd : ∀ n, ϖ ∣ PowerSeries.coeff n g := fun n =>
    (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton).mp
      ((mainConjBase_map_residue_eq_zero_iff g).mp hg n)
  refine ⟨PowerSeries.mk fun n => Classical.choose (hdvd n), ?_⟩
  ext n; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]; exact Classical.choose_spec (hdvd n)

private lemma mainConjBase_exists_prim_factor {ϖ : 𝒪} (hϖ : Irreducible ϖ) {f : 𝒪⟦X⟧}
    (hf : f ≠ 0) :
    ∃ (μ : ℕ) (g : 𝒪⟦X⟧), f = PowerSeries.C ϖ ^ μ * g ∧
      g.map (residue 𝒪) ≠ 0 ∧ mainConjBaseMu f = μ := by
  have hne : ∃ n : ℕ, ∃ k : ℕ, PowerSeries.coeff k f ∉ maximalIdeal 𝒪 ^ (n + 1) := by
    by_contra hall; push Not at hall; apply hf; ext k; rw [map_zero]
    have hbot : (⨅ n : ℕ, (maximalIdeal 𝒪 ^ n : Ideal 𝒪)) = ⊥ := by
      simpa using Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := 𝒪) (M := 𝒪)
        (maximalIdeal 𝒪) (maximalIdeal.isMaximal 𝒪).ne_top
    have hmem : PowerSeries.coeff k f ∈ ⨅ n : ℕ, maximalIdeal 𝒪 ^ n := by
      rw [Submodule.mem_iInf]
      intro n; cases n with | zero => simp | succ m => exact hall m k
    exact Ideal.mem_bot.mp (hbot ▸ hmem)
  classical
  let μ : ℕ := Nat.find hne
  have hμ_spec : ∃ k : ℕ, PowerSeries.coeff k f ∉ maximalIdeal 𝒪 ^ (μ + 1) := Nat.find_spec hne
  have hdvd : ∀ j : ℕ, ϖ ^ μ ∣ PowerSeries.coeff j f := fun j =>
    (mainConjBase_mem_maxPow_iff_dvd hϖ _ μ).mp (by
      cases hμ0 : μ with
      | zero => simp
      | succ m => by_contra hnot; exact Nat.find_min hne (by omega : m < μ) ⟨j, hnot⟩)
  let g : 𝒪⟦X⟧ := PowerSeries.mk fun j => Classical.choose (hdvd j)
  have hfg : f = PowerSeries.C ϖ ^ μ * g := by
    ext j; rw [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact Classical.choose_spec (hdvd j)
  have hg_ne : g.map (residue 𝒪) ≠ 0 := fun hzero => by
    obtain ⟨k, hk⟩ := hμ_spec
    have hϖg : ϖ ∣ PowerSeries.coeff k g := (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton).mp
      ((mainConjBase_map_residue_eq_zero_iff g).mp hzero k)
    apply hk
    rw [mainConjBase_mem_maxPow_iff_dvd hϖ, hfg, ← map_pow, PowerSeries.coeff_C_mul, pow_succ]
    exact mul_dvd_mul_left (ϖ ^ μ) hϖg
  exact ⟨μ, g, hfg, hg_ne, le_antisymm (iInf_le_of_le μ (iInf_le_of_le hμ_spec le_rfl))
    (le_iInf fun n => le_iInf fun hn => Nat.cast_le.mpr (Nat.find_min' hne hn))⟩

private lemma mainConjBase_lambda_eq_order_of_prim {ϖ : 𝒪} (hϖ : Irreducible ϖ) {f g : 𝒪⟦X⟧}
    {μ : ℕ} (hfg : f = PowerSeries.C ϖ ^ μ * g) (hg : g.map (residue 𝒪) ≠ 0) :
    mainConjBaseLambda f = (g.map (residue 𝒪)).order := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
    (ne_of_lt (PowerSeries.order_finite_iff_ne_zero.mpr hg))
  rw [← hd]; have hd_spec := PowerSeries.order_eq_nat.mp hd.symm
  have hle_m : ∀ m : ℕ, (∀ j : ℕ, PowerSeries.coeff j f ∈ maximalIdeal 𝒪 ^ m) ↔ m ≤ μ :=
    fun m => ⟨fun hm => by
      by_contra hlt; push Not at hlt; apply hg; rw [mainConjBase_map_residue_eq_zero_iff]; intro j
      have hj := (mainConjBase_mem_maxPow_iff_dvd hϖ _ m).mp (hm j)
      rw [hfg, ← map_pow, PowerSeries.coeff_C_mul] at hj
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
      exact (mul_dvd_mul_iff_left (pow_ne_zero μ hϖ.ne_zero)).mp
        (pow_succ ϖ μ ▸ dvd_trans (pow_dvd_pow ϖ hlt) hj),
    fun hm j => by
      rw [mainConjBase_mem_maxPow_iff_dvd hϖ, hfg, ← map_pow, PowerSeries.coeff_C_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow ϖ hm) _⟩
  have hnotmem : ∀ k : ℕ, PowerSeries.coeff k f ∉ maximalIdeal 𝒪 ^ (μ + 1) ↔
      PowerSeries.coeff k (g.map (residue 𝒪)) ≠ 0 := fun k => by
    rw [PowerSeries.coeff_map, ne_eq, ← RingHom.mem_ker, IsLocalRing.ker_residue,
      mainConjBase_mem_maxPow_iff_dvd hϖ, hfg, ← map_pow, PowerSeries.coeff_C_mul, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero μ hϖ.ne_zero), hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hmem_iff : ∀ k : ℕ,
      (∃ m : ℕ, (∀ j : ℕ, PowerSeries.coeff j f ∈ maximalIdeal 𝒪 ^ m) ∧
        PowerSeries.coeff k f ∉ maximalIdeal 𝒪 ^ (m + 1)) ↔
      PowerSeries.coeff k (g.map (residue 𝒪)) ≠ 0 := fun k =>
    ⟨fun ⟨m, hm, hnot⟩ => by
      have hle : m ≤ μ := (hle_m m).mp hm
      have hmeq : m = μ := by
        by_contra hne
        exact hnot (Ideal.pow_le_pow_right (by omega : m + 1 ≤ μ) ((hle_m μ).mpr le_rfl k))
      subst hmeq; exact (hnotmem k).mp hnot,
    fun h => ⟨μ, (hle_m μ).mpr le_rfl, (hnotmem k).mpr h⟩⟩
  refine le_antisymm (iInf_le_of_le d (iInf_le_of_le ((hmem_iff d).mpr hd_spec.1) le_rfl))
    (le_iInf fun k => le_iInf fun hk => ?_)
  by_contra hlt; push Not at hlt; exact ((hmem_iff k).mp hk) (hd_spec.2 k (Nat.cast_lt.mp hlt))

private lemma mainConjBase_isDistinguished_of_dvd_monic {P Q : 𝒪[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) (hQmon : Q.Monic) (hQP : Q ∣ P) :
    Q.IsDistinguishedAt (maximalIdeal 𝒪) := by
  obtain ⟨R, hR⟩ := hQP
  have _ : Field (𝒪 ⧸ maximalIdeal 𝒪) := Ideal.Quotient.field (maximalIdeal 𝒪)
  refine ⟨⟨fun {n} hn => ?_⟩, hQmon⟩
  obtain ⟨k, _, u, hu⟩ := (dvd_prime_pow (Polynomial.prime_X (R := 𝒪 ⧸ maximalIdeal 𝒪))
    P.natDegree).mp ⟨R.map (Ideal.Quotient.mk (maximalIdeal 𝒪)), by
      rw [← Polynomial.map_mul, ← hR, hP.map_eq_X_pow]⟩
  have hu_mon : (u : (𝒪 ⧸ maximalIdeal 𝒪)[X]).Monic := by
    have hlc : (Q.map (Ideal.Quotient.mk (maximalIdeal 𝒪)) *
        (u : (𝒪 ⧸ maximalIdeal 𝒪)[X])).leadingCoeff = 1 :=
      hu ▸ (Polynomial.monic_X_pow k).leadingCoeff
    rwa [Polynomial.leadingCoeff_mul, (hQmon.map _).leadingCoeff, one_mul] at hlc
  have hQmap_eq : Q.map (Ideal.Quotient.mk (maximalIdeal 𝒪)) = Polynomial.X ^ k := by
    simpa [Polynomial.eq_one_of_monic_natDegree_zero hu_mon
      (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit)] using hu
  have hk : k = Q.natDegree := by
    rw [← hQmon.natDegree_map (Ideal.Quotient.mk (maximalIdeal 𝒪)), hQmap_eq,
      Polynomial.natDegree_X_pow]
  have hcoeff : (Q.map (Ideal.Quotient.mk (maximalIdeal 𝒪))).coeff n = 0 := by
    rw [hQmap_eq, hk, Polynomial.coeff_X_pow, ite_eq_right_iff]; intro hEq; omega
  rwa [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hcoeff

private lemma mainConjBase_prime_C_uniformizer {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    Prime (PowerSeries.C ϖ : 𝒪⟦X⟧) := by
  have hker : RingHom.ker (PowerSeries.map (residue 𝒪)) = Ideal.span {PowerSeries.C ϖ} := by
    ext f; rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    refine ⟨mainConjBase_C_dvd_of_map_residue_eq_zero hϖ, fun ⟨g, hg⟩ => ?_⟩
    rw [hg, mainConjBase_map_residue_eq_zero_iff]; intro n; rw [PowerSeries.coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (by rw [hϖ.maximalIdeal_eq]; exact Ideal.subset_span rfl)
  rw [← Ideal.span_singleton_prime (map_ne_zero_of_mem_nonZeroDivisors _
    PowerSeries.C_injective (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)), ← hker]
  exact RingHom.ker_isPrime (PowerSeries.map (residue 𝒪))

/-- The maximal ideal of $\Lambda = \mathcal{O}\llbracket T \rrbracket$ is generated by
$\{C(\varpi), X\}$ for any uniformizer $\varpi$ of $\mathcal{O}$. -/
theorem mainConjBase_maximalIdeal_eq_span {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    maximalIdeal 𝒪⟦X⟧ = Ideal.span ({PowerSeries.C ϖ, PowerSeries.X} : Set 𝒪⟦X⟧) := by
  ext f
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hϖ.maximalIdeal_eq,
    Ideal.mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun hf => ?_⟩
  · obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff
      (f - PowerSeries.C (PowerSeries.constantCoeff f)) = 0 by simp)
    have hX : f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
        Ideal.span ({PowerSeries.C ϖ, PowerSeries.X} : Set 𝒪⟦X⟧) :=
      hq ▸ Ideal.mul_mem_right q _ (Ideal.subset_span (Or.inr rfl))
    have hC : PowerSeries.C (PowerSeries.constantCoeff f) ∈
        Ideal.span ({PowerSeries.C ϖ, PowerSeries.X} : Set 𝒪⟦X⟧) := by
      rw [ha, map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
    simpa using Ideal.add_mem _ hX hC
  · have hmap := Ideal.mem_map_of_mem PowerSeries.constantCoeff hf; rw [Ideal.map_span] at hmap
    refine Ideal.mem_span_singleton.mp ((Ideal.span_le.mpr ?_) hmap)
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp

private lemma mainConjBase_X_mem_prime_of_distinguished_and_C_mem {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    {P : 𝒪[X]} (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) {p : Ideal 𝒪⟦X⟧} [p.IsPrime]
    (hPmem : (P : 𝒪⟦X⟧) ∈ p) (hCmem : PowerSeries.C ϖ ∈ p) :
    PowerSeries.X ∈ p := by
  have hdiff : ((P : 𝒪⟦X⟧) - PowerSeries.X ^ P.natDegree).map (residue 𝒪) = 0 := by
    rw [mainConjBase_map_residue_eq_zero_iff]; intro n
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_X_pow]
    by_cases hn : n = P.natDegree
    · subst hn; simp [hP.monic.coeff_natDegree]
    · rw [ite_eq_right_iff.mpr (fun h => (hn h).elim), sub_zero]
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact hP.mem hlt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; exact Ideal.zero_mem _
  obtain ⟨w, hw⟩ := mainConjBase_C_dvd_of_map_residue_eq_zero hϖ hdiff
  exact ‹p.IsPrime›.mem_of_pow_mem P.natDegree (by
    rw [show (PowerSeries.X : 𝒪⟦X⟧) ^ P.natDegree = (P : 𝒪⟦X⟧) - PowerSeries.C ϖ * w by
      rw [← hw]; ring]
    exact p.sub_mem hPmem (p.mul_mem_right w hCmem))

end WeierstrassDefs

section WeierstrassAndUFD

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

/-- **$p$-adic Weierstrass Preparation over $\Lambda = \mathcal{O}\llbracket T \rrbracket$**:
every nonzero $f \in \mathcal{O}\llbracket X \rrbracket$ factors as
$f = C(\varpi)^{\mu} \cdot P(X) \cdot u(X)$ with $P$ distinguished, $u$ a unit,
$\mu(f) = \mu$, and $\lambda(f) = \deg(P)$. -/
theorem mainConjBase_weierstrass_factorization {ϖ : 𝒪} (hϖ : Irreducible ϖ) {f : 𝒪⟦X⟧}
    (hf : f ≠ 0) :
    ∃ (μ : ℕ) (P : 𝒪[X]) (u : 𝒪⟦X⟧),
      P.IsDistinguishedAt (maximalIdeal 𝒪) ∧ IsUnit u ∧
      f = PowerSeries.C ϖ ^ μ * (P : 𝒪⟦X⟧) * u ∧
      mainConjBaseMu f = μ ∧ mainConjBaseLambda f = P.natDegree := by
  obtain ⟨μ, g, hfg, hg_ne, hmu⟩ := mainConjBase_exists_prim_factor hϖ hf
  let P : 𝒪[X] := PowerSeries.weierstrassDistinguished g hg_ne
  let u : 𝒪⟦X⟧ := PowerSeries.weierstrassUnit g hg_ne
  have hP := PowerSeries.isDistinguishedAt_weierstrassDistinguished hg_ne
  have hu := PowerSeries.isUnit_weierstrassUnit hg_ne
  have hgu := PowerSeries.eq_weierstrassDistinguished_mul_weierstrassUnit hg_ne
  refine ⟨μ, P, u, hP, hu, by rw [hfg, hgu, mul_assoc], hmu, ?_⟩
  rw [mainConjBase_lambda_eq_order_of_prim hϖ hfg hg_ne]
  exact (hP.coe_natDegree_eq_order_map g u
    (IsLocalRing.notMem_maximalIdeal.mpr (PowerSeries.isUnit_constantCoeff u hu)) hgu).symm

/-- Uniqueness of the Weierstrass factorization $f = C(\varpi)^{\mu} \cdot P(X) \cdot u(X)$. -/
theorem mainConjBase_weierstrass_unique {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    {μ₁ μ₂ : ℕ} {P₁ P₂ : 𝒪[X]} {u₁ u₂ : 𝒪⟦X⟧}
    (hP₁ : P₁.IsDistinguishedAt (maximalIdeal 𝒪)) (hP₂ : P₂.IsDistinguishedAt (maximalIdeal 𝒪))
    (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂)
    (heq : PowerSeries.C ϖ ^ μ₁ * (P₁ : 𝒪⟦X⟧) * u₁ =
      PowerSeries.C ϖ ^ μ₂ * (P₂ : 𝒪⟦X⟧) * u₂) :
    μ₁ = μ₂ ∧ P₁ = P₂ ∧ u₁ = u₂ := by
  have hprim : ∀ (P : 𝒪[X]) (u : 𝒪⟦X⟧), P.IsDistinguishedAt (maximalIdeal 𝒪) → IsUnit u →
      ((P : 𝒪⟦X⟧) * u).map (residue 𝒪) ≠ 0 := fun P u hP hu =>
    hP.map_ne_zero_of_eq_mul ((P : 𝒪⟦X⟧) * u) u
      (IsLocalRing.notMem_maximalIdeal.mpr (PowerSeries.isUnit_constantCoeff u hu)) rfl
  have h1 := hprim P₁ u₁ hP₁ hu₁; have h2 := hprim P₂ u₂ hP₂ hu₂
  have hres : residue 𝒪 ϖ = 0 := by
    rw [← RingHom.mem_ker, IsLocalRing.ker_residue, hϖ.maximalIdeal_eq]; exact Ideal.subset_span rfl
  have hCne : (PowerSeries.C ϖ : 𝒪⟦X⟧) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ PowerSeries.C_injective
      (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
  have hle_imp : ∀ {a b : ℕ} {A B : 𝒪⟦X⟧}, A.map (residue 𝒪) ≠ 0 →
      PowerSeries.C ϖ ^ a * A = PowerSeries.C ϖ ^ b * B → ¬(a < b) := fun hA hab hlt => by
    have hmul : _ = PowerSeries.C ϖ ^ (_ - _) * _ := mul_left_cancel₀ (pow_ne_zero _ hCne)
      (by rw [hab, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)])
    apply hA; rw [hmul, map_mul, map_pow, PowerSeries.map_C, hres, map_zero,
      zero_pow (Nat.sub_ne_zero_of_lt hlt), zero_mul]
  have hμ : μ₁ = μ₂ := le_antisymm (not_lt.mp (hle_imp h2 (by simpa [mul_assoc] using heq.symm)))
    (not_lt.mp (hle_imp h1 (by simpa [mul_assoc] using heq)))
  subst hμ
  have hgu : (P₁ : 𝒪⟦X⟧) * u₁ = (P₂ : 𝒪⟦X⟧) * u₂ :=
    mul_left_cancel₀ (pow_ne_zero μ₁ hCne) (by simpa [mul_assoc] using heq)
  have hf1 : ((P₁ : 𝒪⟦X⟧) * u₁).IsWeierstrassFactorization P₁ u₁ := ⟨hP₁, hu₁, rfl⟩
  have hf2 : ((P₁ : 𝒪⟦X⟧) * u₁).IsWeierstrassFactorization P₂ u₂ := ⟨hP₂, hu₂, hgu⟩
  obtain ⟨hP1, hu1⟩ := hf1.unique h1; obtain ⟨hP2, hu2⟩ := hf2.unique h1
  exact ⟨rfl, hP1.trans hP2.symm, hu1.trans hu2.symm⟩

/-- Exact additivity of the Weierstrass invariants $\mu$ and $\lambda$ under multiplication. -/
theorem mainConjBase_mu_lambda_mul (f g : 𝒪⟦X⟧) :
    mainConjBaseMu (f * g) = mainConjBaseMu f + mainConjBaseMu g ∧
    mainConjBaseLambda (f * g) = mainConjBaseLambda f + mainConjBaseLambda g := by
  by_cases hf : f = 0; · subst hf; simp
  by_cases hg : g = 0; · subst hg; simp
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨μ₁, P₁, u₁, hP₁, hu₁, hf_eq, hmu₁, hlam₁⟩ := mainConjBase_weierstrass_factorization hϖ hf
  obtain ⟨μ₂, P₂, u₂, hP₂, hu₂, hg_eq, hmu₂, hlam₂⟩ := mainConjBase_weierstrass_factorization hϖ hg
  obtain ⟨μ₃, P₃, u₃, hP₃, hu₃, hfg_eq, hmu₃, hlam₃⟩ :=
    mainConjBase_weierstrass_factorization hϖ (mul_ne_zero hf hg)
  have hcomb : PowerSeries.C ϖ ^ μ₃ * (P₃ : 𝒪⟦X⟧) * u₃ =
      PowerSeries.C ϖ ^ (μ₁ + μ₂) * ((P₁ * P₂ : 𝒪[X]) : 𝒪⟦X⟧) * (u₁ * u₂) := by
    rw [← hfg_eq, hf_eq, hg_eq, pow_add, Polynomial.coe_mul]; ring
  obtain ⟨hμ, hP, _⟩ := mainConjBase_weierstrass_unique hϖ hP₃ (hP₁.mul hP₂) hu₃ (hu₁.mul hu₂) hcomb
  exact ⟨by rw [hmu₃, hmu₁, hmu₂, hμ, Nat.cast_add],
    by rw [hlam₃, hlam₁, hlam₂, hP, Polynomial.natDegree_mul hP₁.monic.ne_zero hP₂.monic.ne_zero,
      Nat.cast_add]⟩

/-- A power series $f \in \mathcal{O}\llbracket X \rrbracket$ is a unit iff
$\mu(f) = \lambda(f) = 0$. -/
theorem mainConjBase_isUnit_iff_mu_lambda_zero (f : 𝒪⟦X⟧) :
    IsUnit f ↔ mainConjBaseMu f = 0 ∧ mainConjBaseLambda f = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  refine ⟨fun hu => ?_, fun ⟨hmu, hlam⟩ => ?_⟩
  · obtain ⟨μ, P, u, hP, hu', hf_eq, hmu, hlam⟩ :=
      mainConjBase_weierstrass_factorization hϖ hu.ne_zero
    have h1 : (1 : 𝒪[X]).IsDistinguishedAt (maximalIdeal 𝒪) :=
      ⟨⟨fun {n} hn => by rw [Polynomial.natDegree_one] at hn; omega⟩, Polynomial.monic_one⟩
    have heq : PowerSeries.C ϖ ^ μ * (P : 𝒪⟦X⟧) * u =
        PowerSeries.C ϖ ^ 0 * ((1 : 𝒪[X]) : 𝒪⟦X⟧) * f := by simp [← hf_eq]
    obtain ⟨hμ0, hP1, _⟩ := mainConjBase_weierstrass_unique hϖ hP h1 hu' hu heq
    rw [hmu, hlam, hμ0, hP1, Polynomial.natDegree_one]; exact ⟨rfl, rfl⟩
  · have hf : f ≠ 0 := fun h0 => ENat.top_ne_zero (by rwa [h0, mainConjBase_mu_zero] at hmu)
    obtain ⟨μ, P, u, hP, hu, hf_eq, hmu', hlam'⟩ := mainConjBase_weierstrass_factorization hϖ hf
    have hP1 := Polynomial.eq_one_of_monic_natDegree_zero hP.monic
      (Nat.cast_eq_zero.mp (hlam'.symm.trans hlam))
    rw [hf_eq, Nat.cast_eq_zero.mp (hmu'.symm.trans hmu), hP1, pow_zero, Polynomial.coe_one,
      one_mul, one_mul]
    exact hu

/-- Divisibility implies $\mu(f) \le \mu(g)$ and $\lambda(f) \le \lambda(g)$. -/
theorem mainConjBase_dvd_mu_lambda_le {f g : 𝒪⟦X⟧} (hdvd : f ∣ g) :
    mainConjBaseMu f ≤ mainConjBaseMu g ∧ mainConjBaseLambda f ≤ mainConjBaseLambda g := by
  obtain ⟨h, rfl⟩ := hdvd
  obtain ⟨hmu, hlam⟩ := mainConjBase_mu_lambda_mul f h
  exact ⟨hmu ▸ le_self_add, hlam ▸ le_self_add⟩

/-- Two nonzero elements $f \mid g$ with equal $(\mu, \lambda)$-invariants are associates. -/
theorem mainConjBase_associated_of_dvd_of_mu_lambda_eq {f g : 𝒪⟦X⟧} (hg : g ≠ 0) (hdvd : f ∣ g)
    (hmu : mainConjBaseMu f = mainConjBaseMu g)
    (hlam : mainConjBaseLambda f = mainConjBaseLambda g) :
    Associated f g := by
  obtain ⟨h, rfl⟩ := hdvd
  obtain ⟨hmu_mul, hlam_mul⟩ := mainConjBase_mu_lambda_mul f h
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨μf, Pf, _, _, _, _, hμf, hlamf⟩ :=
    mainConjBase_weierstrass_factorization hϖ (left_ne_zero_of_mul hg)
  have hμh : mainConjBaseMu h = 0 := by rw [hmu_mul, hμf] at hmu; simpa using hmu.symm
  have hlamh : mainConjBaseLambda h = 0 := by rw [hlam_mul, hlamf] at hlam; simpa using hlam.symm
  exact ⟨((mainConjBase_isUnit_iff_mu_lambda_zero h).mpr ⟨hμh, hlamh⟩).unit, rfl⟩

private lemma mainConjBase_prime_of_distinguished_irreducible {P : 𝒪[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) (hPirr : Irreducible P) :
    Prime (P : 𝒪⟦X⟧) := by
  have _ : (Ideal.span {P} : Ideal 𝒪[X]).IsPrime :=
    (Ideal.span_singleton_prime hPirr.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr)
  have _ : IsDomain (𝒪[X] ⧸ Ideal.span {P}) := Ideal.Quotient.isDomain _
  have _ : IsDomain (𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧)}) :=
    hP.algEquivQuotient.toRingEquiv.symm.isDomain
  have hPne : (P : 𝒪⟦X⟧) ≠ 0 := fun h0 => hPirr.ne_zero (by
    ext n; simpa using congrArg (PowerSeries.coeff n) h0)
  exact (Ideal.span_singleton_prime hPne).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)

private lemma mainConjBase_distinguished_prime_factors (P : 𝒪[X])
    (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) :
    ∃ s : Multiset 𝒪⟦X⟧, (∀ q ∈ s, Prime q) ∧ Associated s.prod (P : 𝒪⟦X⟧) := by
  let fs : Multiset 𝒪[X] := UniqueFactorizationMonoid.factors P
  have hfs_prod : Associated fs.prod P := UniqueFactorizationMonoid.factors_prod hP.monic.ne_zero
  have hlc_unit : ∀ q ∈ fs, IsUnit q.leadingCoeff := fun q hq => by
    obtain ⟨u, hu⟩ := hfs_prod; obtain ⟨r, hr⟩ := dvd_trans (Multiset.dvd_prod hq) ⟨u, hu.symm⟩
    exact isUnit_iff_exists_inv.mpr ⟨r.leadingCoeff, by
      rw [← Polynomial.leadingCoeff_mul, ← hr, hP.monic.leadingCoeff]⟩
  let normF : {q : 𝒪[X] // q ∈ fs} → 𝒪[X] := fun q =>
    Polynomial.C (((hlc_unit q.1 q.2).unit⁻¹ : 𝒪ˣ) : 𝒪) * q.1
  have hnorm_assoc : ∀ q : {q : 𝒪[X] // q ∈ fs}, Associated (normF q) q.1 := fun q =>
    ⟨Units.map Polynomial.C.toMonoidHom (hlc_unit q.1 q.2).unit, by
      change Polynomial.C _ * q.1 * Polynomial.C _ = q.1
      rw [mul_comm, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]⟩
  have hnorm_mon : ∀ q : {q : 𝒪[X] // q ∈ fs}, (normF q).Monic := fun q => by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact Units.inv_mul (hlc_unit q.1 q.2).unit
  refine ⟨fs.attach.map (fun q => (normF q : 𝒪⟦X⟧)), fun x hx => ?_, ?_⟩
  · obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hx
    exact mainConjBase_prime_of_distinguished_irreducible
      (mainConjBase_isDistinguished_of_dvd_monic hP (hnorm_mon q)
        ((hnorm_assoc q).dvd.trans ((Multiset.dvd_prod q.2).trans hfs_prod.dvd)))
      (((hnorm_assoc q).irreducible_iff).mpr
        (UniqueFactorizationMonoid.irreducible_of_factor q.1 q.2))
  · have hstep : ∀ s : Multiset {q : 𝒪[X] // q ∈ fs},
        Associated (s.map normF).prod (s.map Subtype.val).prod := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]; exact (hnorm_assoc a).mul_mul ih
    have hprod_poly := (Multiset.attach_map_val fs ▸ hstep fs.attach).trans hfs_prod
    rw [show (fun q : {q : 𝒪[X] // q ∈ fs} => (normF q : 𝒪⟦X⟧)) =
        (Polynomial.coeToPowerSeries.ringHom (R := 𝒪)) ∘ normF from rfl,
      ← Multiset.map_map, ← map_multiset_prod (Polynomial.coeToPowerSeries.ringHom (R := 𝒪))]
    exact hprod_poly.map (Polynomial.coeToPowerSeries.ringHom (R := 𝒪))

/-- **Unique Factorization Domain Property of $\Lambda = \mathcal{O}\llbracket T \rrbracket$**. -/
theorem mainConjBase_uniqueFactorizationMonoid : UniqueFactorizationMonoid 𝒪⟦X⟧ := by
  apply UniqueFactorizationMonoid.of_exists_prime_factors
  intro f hf
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨μ, P, u, hP, hu, hf_eq, _, _⟩ := mainConjBase_weierstrass_factorization hϖ hf
  obtain ⟨sP, hsP, hassP⟩ := mainConjBase_distinguished_prime_factors P hP
  refine ⟨Multiset.replicate μ (PowerSeries.C ϖ) + sP, fun q hq => ?_, ?_⟩
  · rcases Multiset.mem_add.mp hq with hq1 | hq2
    · exact (Multiset.mem_replicate.mp hq1).2 ▸ mainConjBase_prime_C_uniformizer hϖ
    · exact hsP q hq2
  · rw [Multiset.prod_add, Multiset.prod_replicate, hf_eq]
    exact (Associated.mul_left _ hassP).trans ⟨hu.unit, rfl⟩

private lemma mainConjBase_quot_prime_isMaximal_of_ne_bot {π : 𝒪⟦X⟧} (hπ : Prime π)
    {p : Ideal 𝒪⟦X⟧} [p.IsPrime] (hle : Ideal.span {π} < p) :
    p = maximalIdeal 𝒪⟦X⟧ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨μ, P, u, hP, hu, hπ_eq, _, _⟩ := mainConjBase_weierstrass_factorization hϖ hπ.ne_zero
  have hcase : Associated π (PowerSeries.C ϖ) ∨
      ∃ Q : 𝒪[X], Q.IsDistinguishedAt (maximalIdeal 𝒪) ∧ Associated π (Q : 𝒪⟦X⟧) := by
    by_cases hμ0 : μ = 0
    · exact Or.inr ⟨P, hP, ⟨hu.unit⁻¹, by
        rw [hπ_eq, hμ0, pow_zero, one_mul, mul_assoc, hu.mul_val_inv, mul_one]⟩⟩
    · left
      obtain ⟨c, hc⟩ : PowerSeries.C ϖ ∣ π :=
        hπ_eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ hμ0) _) _
      rcases hπ.irreducible.isUnit_or_isUnit hc with h1 | h2
      · exact ((mainConjBase_prime_C_uniformizer hϖ).not_isUnit h1).elim
      · exact ⟨h2.unit⁻¹, by rw [hc, mul_assoc, h2.mul_val_inv, mul_one]⟩
  have hC_and_X : PowerSeries.C ϖ ∈ p ∧ PowerSeries.X ∈ p := by
    rcases hcase with hass | ⟨Q, hQ, hass⟩
    · obtain ⟨z, hzp, hznot⟩ := IsConcreteLE.exists_of_lt hle
      have hspanC : Ideal.span {π} = Ideal.span {PowerSeries.C ϖ} :=
        Ideal.span_singleton_eq_span_singleton.mpr hass
      have hCmem : PowerSeries.C ϖ ∈ p := hle.le (hspanC ▸ Ideal.subset_span rfl)
      have hz_res : z.map (residue 𝒪) ≠ 0 := fun h0 => hznot (by
        rw [hspanC, Ideal.mem_span_singleton]
        exact mainConjBase_C_dvd_of_map_residue_eq_zero hϖ h0)
      let Pz := PowerSeries.weierstrassDistinguished z hz_res
      have huz := PowerSeries.isUnit_weierstrassUnit hz_res
      have hPz_mem : (Pz : 𝒪⟦X⟧) ∈ p := by
        have hmul : (Pz : 𝒪⟦X⟧) = z * ((huz.unit⁻¹ : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) := by
          have hzeq := PowerSeries.eq_weierstrassDistinguished_mul_weierstrassUnit hz_res
          calc (Pz : 𝒪⟦X⟧) = (Pz : 𝒪⟦X⟧) * (z.weierstrassUnit hz_res * ↑huz.unit⁻¹) := by
                rw [huz.mul_val_inv, mul_one]
            _ = z * ↑huz.unit⁻¹ := by rw [← mul_assoc, ← hzeq]
        exact hmul ▸ p.mul_mem_right _ hzp
      exact ⟨hCmem, mainConjBase_X_mem_prime_of_distinguished_and_C_mem hϖ
        (PowerSeries.isDistinguishedAt_weierstrassDistinguished hz_res) hPz_mem hCmem⟩
    · have hspanQ : Ideal.span {π} = Ideal.span {(Q : 𝒪⟦X⟧)} :=
        Ideal.span_singleton_eq_span_singleton.mpr hass
      have hQmem : (Q : 𝒪⟦X⟧) ∈ p := hle.le (hspanQ ▸ Ideal.subset_span rfl)
      have hQprime_ps : Prime (Q : 𝒪⟦X⟧) := hass.prime hπ
      have _ : (Ideal.span {(Q : 𝒪⟦X⟧)} : Ideal 𝒪⟦X⟧).IsPrime :=
        (Ideal.span_singleton_prime hQprime_ps.ne_zero).mpr hQprime_ps
      have _ : IsDomain (𝒪⟦X⟧ ⧸ Ideal.span {(Q : 𝒪⟦X⟧)}) := Ideal.Quotient.isDomain _
      let e : AdjoinRoot Q ≃ₐ[𝒪] 𝒪⟦X⟧ ⧸ Ideal.span {(Q : 𝒪⟦X⟧)} := hQ.algEquivQuotient
      have _ : IsDomain (AdjoinRoot Q) := e.toRingEquiv.isDomain
      have _ : Module.Finite 𝒪 (AdjoinRoot Q) := hQ.monic.finite_adjoinRoot
      have _ : Algebra.IsIntegral 𝒪 (AdjoinRoot Q) := Algebra.IsIntegral.of_finite 𝒪 (AdjoinRoot Q)
      let pQ := p.map (Ideal.Quotient.mk (Ideal.span {(Q : 𝒪⟦X⟧)}))
      have _ : pQ.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker, ← hspanQ]; exact hle.le)
      let q : Ideal (AdjoinRoot Q) := pQ.comap e.toRingHom
      have _ : q.IsPrime := Ideal.IsPrime.comap e.toRingHom
      have hq_ne : q ≠ ⊥ := fun hbot => by
        obtain ⟨z, hzp, hznot⟩ := IsConcreteLE.exists_of_lt hle
        have hmem : e.symm (Ideal.Quotient.mk _ z) ∈ q := by
          change e (e.symm (Ideal.Quotient.mk _ z)) ∈ pQ
          rw [AlgEquiv.apply_symm_apply]; exact Ideal.mem_map_of_mem _ hzp
        rw [hbot, Ideal.mem_bot] at hmem
        exact hznot (hspanQ ▸ Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using congrArg e hmem))
      have _ : (q.under 𝒪).IsPrime := Ideal.IsPrime.under 𝒪 q
      have hϖ_mem : ϖ ∈ q.under 𝒪 := by
        rw [IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance
          (Ideal.IsIntegral.under_ne_bot (R := 𝒪) hq_ne)), hϖ.maximalIdeal_eq]
        exact Ideal.subset_span rfl
      have hCmem : PowerSeries.C ϖ ∈ p := by
        have h1 : Ideal.Quotient.mk (Ideal.span {(Q : 𝒪⟦X⟧)}) (PowerSeries.C ϖ) ∈ pQ := by
          have hmem_e : e (algebraMap 𝒪 (AdjoinRoot Q) ϖ) ∈ pQ := hϖ_mem
          rwa [AlgEquiv.commutes] at hmem_e
        obtain ⟨y, hyp, hy_eq⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
        have hsum := p.add_mem ((hspanQ ▸ hle.le) (Ideal.Quotient.eq.mp hy_eq.symm)) hyp
        rwa [sub_add_cancel] at hsum
      exact ⟨hCmem, mainConjBase_X_mem_prime_of_distinguished_and_C_mem hϖ hQ hQmem hCmem⟩
  apply le_antisymm (IsLocalRing.le_maximalIdeal ‹p.IsPrime›.ne_top)
  rw [mainConjBase_maximalIdeal_eq_span hϖ, Ideal.span_le]
  rintro y (rfl | rfl); exacts [hC_and_X.1, hC_and_X.2]

/-- **Prime Spectrum Trichotomy of $\Lambda = \mathcal{O}\llbracket T \rrbracket$**: every prime
ideal is either $\bot$, a principal prime $(\pi)$, or $\mathfrak{m}_{\Lambda}$. -/
theorem mainConjBase_spec_trichotomy (p : Ideal 𝒪⟦X⟧) [p.IsPrime] :
    p = ⊥ ∨ (∃ π : 𝒪⟦X⟧, Prime π ∧ p = Ideal.span {π}) ∨ p = maximalIdeal 𝒪⟦X⟧ := by
  by_cases hp0 : p = ⊥; · exact Or.inl hp0
  obtain ⟨f, hfp, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  have _ : UniqueFactorizationMonoid 𝒪⟦X⟧ := mainConjBase_uniqueFactorizationMonoid
  obtain ⟨s, hs_prime, u, hu⟩ :=
    UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance f hf0
  have hprod_mem : s.prod ∈ p := by
    have : s.prod = f * ((u⁻¹ : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    exact this ▸ p.mul_mem_right _ hfp
  obtain ⟨π, hπs, hπp⟩ : ∃ π ∈ s, π ∈ p := by
    clear hf0 hu u hfp
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.prod_zero] at hprod_mem
      exact (‹p.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem p hprod_mem isUnit_one)).elim
    | cons a t ih =>
      rcases ‹p.IsPrime›.mem_or_mem (Multiset.prod_cons a t ▸ hprod_mem) with ha | ht
      · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
      · obtain ⟨π, hπt, hπm⟩ := ih (fun q hq => hs_prime q (Multiset.mem_cons_of_mem hq)) ht
        exact ⟨π, Multiset.mem_cons_of_mem hπt, hπm⟩
  rcases eq_or_lt_of_le ((Ideal.span_singleton_le_iff_mem p).mpr hπp) with heq | hlt
  · exact Or.inr (Or.inl ⟨π, hs_prime π hπs, heq.symm⟩)
  · exact Or.inr (Or.inr (mainConjBase_quot_prime_isMaximal_of_ne_bot (hs_prime π hπs) hlt))

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma mainConjBase_C_not_dvd_X {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    ¬(PowerSeries.C ϖ ∣ (PowerSeries.X : 𝒪⟦X⟧)) := by
  rintro ⟨w, hw⟩
  have hc1 := PowerSeries.coeff_one_X (R := 𝒪)
  rw [hw, PowerSeries.coeff_C_mul] at hc1
  exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, hc1⟩)

/-- Every principal prime ideal $(\pi)$ of $\Lambda$ has exact Krull height $1$. -/
theorem mainConjBase_height_span_prime {π : 𝒪⟦X⟧} (hπ : Prime π) :
    (Ideal.span {π} : Ideal 𝒪⟦X⟧).height = 1 := by
  have _ : (Ideal.span {π} : Ideal 𝒪⟦X⟧).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  refine le_antisymm ?_
    (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero))
  change (Ideal.span {π} : Ideal 𝒪⟦X⟧).height ≤ ↑(1 : ℕ)
  rw [Ideal.height_le_iff]
  intro q hq hlt
  rcases mainConjBase_spec_trichotomy q with rfl | ⟨π', hπ', rfl⟩ | rfl
  · rw [Ideal.height_bot]; exact ENat.natCast_lt_natCast.mpr (by omega)
  · have hmax := mainConjBase_quot_prime_isMaximal_of_ne_bot hπ' hlt
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
    obtain ⟨c, hc⟩ : π ∣ PowerSeries.C ϖ := Ideal.mem_span_singleton.mp
      (by rw [hmax, mainConjBase_maximalIdeal_eq_span hϖ]; exact Ideal.subset_span (Or.inl rfl))
    have hX : π ∣ (PowerSeries.X : 𝒪⟦X⟧) := Ideal.mem_span_singleton.mp
      (by rw [hmax, mainConjBase_maximalIdeal_eq_span hϖ]; exact Ideal.subset_span (Or.inr rfl))
    rcases (mainConjBase_prime_C_uniformizer hϖ).irreducible.isUnit_or_isUnit hc with h1 | h2
    · exact (hπ.not_isUnit h1).elim
    · exact (mainConjBase_C_not_dvd_X hϖ
        ((Associated.symm ⟨h2.unit, hc.symm⟩).dvd.trans hX)).elim
  · exact (not_lt_of_ge (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hlt).elim

/-- The maximal ideal $\mathfrak{m}_{\Lambda}$ of $\Lambda$ has exact Krull height $2$. -/
theorem mainConjBase_height_maximalIdeal :
    (maximalIdeal 𝒪⟦X⟧).height = 2 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hCprime := mainConjBase_prime_C_uniformizer hϖ
  have hCideal : (Ideal.span {PowerSeries.C ϖ} : Ideal 𝒪⟦X⟧).IsPrime :=
    (Ideal.span_singleton_prime hCprime.ne_zero).mpr hCprime
  have hlt : Ideal.span {PowerSeries.C ϖ} < maximalIdeal 𝒪⟦X⟧ :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hCideal.ne_top) fun heq =>
      mainConjBase_C_not_dvd_X hϖ (Ideal.mem_span_singleton.mp
        (by rw [heq, mainConjBase_maximalIdeal_eq_span hϖ]; exact Ideal.subset_span (Or.inr rfl)))
  refine le_antisymm ?_ (by
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rwa [mainConjBase_height_span_prime hCprime] at hstep)
  change (maximalIdeal 𝒪⟦X⟧).height ≤ ↑(2 : ℕ); rw [Ideal.height_le_iff]; intro q _ hqlt
  rcases mainConjBase_spec_trichotomy q with rfl | ⟨π, hπ, rfl⟩ | rfl
  · rw [Ideal.height_bot]; exact ENat.natCast_lt_natCast.mpr (by omega)
  · rw [mainConjBase_height_span_prime hπ]; exact ENat.natCast_lt_natCast.mpr (by omega)
  · exact (lt_irrefl _ hqlt).elim

/-- Every height-$1$ prime ideal $\mathfrak{p}$ of $\Lambda$ is generated by a prime element. -/
theorem mainConjBase_exists_prime_gen_of_height_one {p : Ideal 𝒪⟦X⟧} [p.IsPrime]
    (hp : p.height = 1) : ∃ π : 𝒪⟦X⟧, Prime π ∧ p = Ideal.span {π} := by
  rcases mainConjBase_spec_trichotomy p with rfl | h1 | rfl
  · rw [Ideal.height_bot] at hp; exact (zero_ne_one hp).elim
  · exact h1
  · rw [mainConjBase_height_maximalIdeal] at hp
    have : (2 : ℕ) = 1 := Nat.cast_injective hp; omega

/-- For every height-$1$ prime $\mathfrak{p}$ of $\Lambda$, $\Lambda_{\mathfrak{p}}$ is a DVR. -/
theorem mainConjBase_isDVR_atHeightOne (p : Ideal 𝒪⟦X⟧) [p.IsPrime] (hp : p.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  obtain ⟨π, hπ, rfl⟩ := mainConjBase_exists_prime_gen_of_height_one hp
  let P : Ideal 𝒪⟦X⟧ := Ideal.span {π}
  have hmax : maximalIdeal (Localization.AtPrime P) = Ideal.span {algebraMap 𝒪⟦X⟧ _ π} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have hne : maximalIdeal (Localization.AtPrime P) ≠ ⊥ := fun hbot =>
    hπ.ne_zero (IsLocalization.injective (Localization.AtPrime P)
      (Ideal.primeCompl_le_nonZeroDivisors P) (by
        have hm : algebraMap 𝒪⟦X⟧ (Localization.AtPrime P) π ∈
            (⊥ : Ideal (Localization.AtPrime P)) := by
          rw [← hbot, hmax]; exact Ideal.subset_span rfl
        simpa using Ideal.mem_bot.mp hm))
  exact ((IsDiscreteValuationRing.TFAE (Localization.AtPrime P)
    (IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hne)).out 1 5).mpr
    (show (maximalIdeal (Localization.AtPrime P)).IsPrincipal from ⟨algebraMap 𝒪⟦X⟧ _ π, hmax⟩)

end WeierstrassAndUFD

/-! ### Section 2: Pseudo-Null Modules, Pseudo-Isomorphisms, and Characteristic Ideals -/

section PseudoNullAndCharIdeal

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

private lemma mainConjBase_span_singleton_prod {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R) : ∏ i ∈ s, Ideal.span ({f i} : Set R) = Ideal.span ({∏ i ∈ s, f i} : Set R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Ideal.span_singleton_mul_span_singleton]

private lemma mainConjBase_quot_mul_exact {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (hb : b ≠ 0) :
    ∃ (i : (R ⧸ Ideal.span ({a} : Set R)) →ₗ[R] (R ⧸ Ideal.span ({a * b} : Set R)))
      (q : (R ⧸ Ideal.span ({a * b} : Set R)) →ₗ[R] (R ⧸ Ideal.span ({b} : Set R))),
      Function.Injective i ∧ Function.Surjective q ∧ Function.Exact i q := by
  have hle : Ideal.span ({a * b} : Set R) ≤ Ideal.span ({b} : Set R) :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left b a)
  let f : R →ₗ[R] (R ⧸ Ideal.span ({a * b} : Set R)) :=
    (Ideal.Quotient.mkₐ R (Ideal.span ({a * b} : Set R))).toLinearMap.comp (LinearMap.mulLeft R b)
  have hf_ker : LinearMap.ker f = Ideal.span ({a} : Set R) := by
    ext r; rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
    change Ideal.Quotient.mk (Ideal.span ({a * b} : Set R)) (b * r) = 0 ↔ a ∣ r
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_comm a b,
      mul_dvd_mul_iff_left hb]
  let i := Submodule.liftQ (Ideal.span ({a} : Set R)) f hf_ker.symm.le
  refine ⟨i, Submodule.factor hle, ?_, Submodule.factor_surjective hle, LinearMap.exact_iff.mpr ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hf_ker]; exact Submodule.mkQ_map_self _
  · ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    change Ideal.Quotient.mk (Ideal.span ({b} : Set R)) r = 0 ↔ ∃ y, i y = Ideal.Quotient.mk _ r
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ => ⟨Ideal.Quotient.mk _ c, by rw [hc]; rfl⟩, fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    simpa using dvd_sub (dvd_mul_right b c)
      (dvd_trans (dvd_mul_left b a) (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy)))

omit [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma mainConjBase_isTorsion_quot_span {f : 𝒪⟦X⟧} (hf : f ≠ 0) :
    Module.IsTorsion 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span ({f} : Set 𝒪⟦X⟧)) := fun {y} =>
  ⟨⟨f, mem_nonZeroDivisors_of_ne_zero hf⟩, by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk _ (f * a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact dvd_mul_right _ _⟩

/-- Over any discrete valuation ring $(R, \varpi)$, $\mathrm{length}_{R}(R / (\varpi^{k})) = k$. -/
theorem mainConjBase_dvr_length_quot_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) (k : ℕ) :
    Module.length R (R ⧸ Ideal.span ({ϖ ^ k} : Set R)) = k := by
  induction k with
  | zero =>
    rw [show Ideal.span ({ϖ ^ 0} : Set R) = ⊤ by simp]
    have _ : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.length_eq_zero
  | succ n ih =>
    obtain ⟨i, q, hi, hq, hex⟩ :=
      mainConjBase_quot_mul_exact (a := ϖ) (b := ϖ ^ n) (pow_ne_zero n hϖ.ne_zero)
    have _ : IsSimpleModule R (R ⧸ Ideal.span ({ϖ} : Set R)) :=
      isSimpleModule_iff_quot_maximal.mpr
        ⟨Ideal.span {ϖ}, hϖ.maximalIdeal_eq ▸ maximalIdeal.isMaximal R, ⟨LinearEquiv.refl R _⟩⟩
    rw [pow_succ', Module.length_eq_add_of_exact i q hi hq hex,
      Module.length_eq_one R (R ⧸ Ideal.span ({ϖ} : Set R)), ih, Nat.cast_succ, add_comm]

/-- A $\Lambda$-module $M$ is *pseudo-null* if
$\mathrm{height}(\mathrm{Ann}_{\Lambda}(M)) \ge 2$. -/
@[expose]
def mainConjBaseIsPseudoNull (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R⟦X⟧ M] : Prop :=
  (2 : ℕ∞) ≤ (Module.annihilator R⟦X⟧ M).height

/-- A $\Lambda$-linear map $f : M \to_{\Lambda} N$ is a *pseudo-isomorphism* if both
$\ker(f)$ and $\mathrm{coker}(f)$ are pseudo-null. -/
@[expose]
def mainConjBaseIsPseudoIso (R : Type*) [CommRing R] {M N : Type*} [AddCommGroup M]
    [Module R⟦X⟧ M] [AddCommGroup N] [Module R⟦X⟧ N] (f : M →ₗ[R⟦X⟧] N) : Prop :=
  mainConjBaseIsPseudoNull R (LinearMap.ker f) ∧
  mainConjBaseIsPseudoNull R (N ⧸ LinearMap.range f)

/-- Every subsingleton $\Lambda$-module is pseudo-null. -/
theorem mainConjBase_isPseudoNull_of_subsingleton {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R⟦X⟧ M] [Subsingleton M] :
    mainConjBaseIsPseudoNull R M := by
  rw [mainConjBaseIsPseudoNull, (Ideal.eq_top_iff_one _).mpr
    (Module.mem_annihilator.mpr fun _ => Subsingleton.elim _ _), Ideal.height_top]
  exact le_top

/-- An ideal $I \le \Lambda$ satisfies $\mathrm{height}(I) \ge 2$ iff
$\mathfrak{m}_{\Lambda}^{k} \le I$ for some $k \in \mathbb{N}$. -/
theorem mainConjBase_height_ge_two_iff (I : Ideal 𝒪⟦X⟧) :
    (2 : ℕ∞) ≤ I.height ↔ ∃ k : ℕ, maximalIdeal 𝒪⟦X⟧ ^ k ≤ I := by
  refine ⟨fun hge => ?_, fun ⟨k, hk⟩ => ?_⟩
  · by_cases htop : I = ⊤; · exact ⟨0, by rw [htop]; exact le_top⟩
    have hrad : maximalIdeal 𝒪⟦X⟧ ≤ I.radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun q ⟨hIq, hqprime⟩ => ?_
      have hqge : (2 : ℕ∞) ≤ q.height := hge.trans (Ideal.height_mono hIq)
      rcases mainConjBase_spec_trichotomy q with rfl | ⟨π, hπ, rfl⟩ | rfl
      · rw [Ideal.height_bot] at hqge; exact absurd hqge (by simp)
      · rw [mainConjBase_height_span_prime hπ] at hqge
        exact absurd (show (2 : ℕ) ≤ 1 from ENat.natCast_le_natCast.mp hqge) (by omega)
      · exact le_rfl
    exact Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  · by_cases hk0 : k = 0
    · subst hk0; rw [show I = ⊤ from eq_top_iff.mpr (by simpa using hk), Ideal.height_top]
      exact le_top
    · rw [Ideal.height_eq_inf_minimalPrimes]
      refine le_iInf fun q => le_iInf fun hq => ?_
      rw [le_antisymm (IsLocalRing.le_maximalIdeal hq.1.1.ne_top)
        (hq.1.1.le_of_pow_le (hk.trans hq.1.2)), mainConjBase_height_maximalIdeal]

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma mainConjBase_subsingleton_localized_iff {M : Type*} [AddCommGroup M]
    [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] (p : Ideal 𝒪⟦X⟧) [p.IsPrime] :
    Subsingleton (LocalizedModule p.primeCompl M) ↔ ¬(Module.annihilator 𝒪⟦X⟧ M ≤ p) := by
  refine ⟨fun _ hle => ?_, fun hnot => ?_⟩
  · obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪⟦X⟧) (M := M)
    have hkill : ∀ x ∈ s, ∃ r ∈ p.primeCompl, r • x = 0 := fun x _ => by
      obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.mp (Subsingleton.elim
        (LocalizedModule.mk x (1 : p.primeCompl)) (LocalizedModule.mk (0 : M) 1))
      exact ⟨c.1, c.2, by simpa [Submonoid.smul_def] using hc⟩
    classical
    let r' : 𝒪⟦X⟧ := ∏ x ∈ s.attach, Classical.choose (hkill x.1 x.2)
    have hr'_ann : r' ∈ Module.annihilator 𝒪⟦X⟧ M := Module.mem_annihilator.mpr fun m => by
      refine Submodule.span_induction (fun y hy => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [smul_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [smul_comm, ha, smul_zero]) (hs.symm ▸ Submodule.mem_top : m ∈ _)
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem
        (fun x : {x // x ∈ s} => Classical.choose (hkill x.1 x.2)) (Finset.mem_attach s ⟨y, hy⟩)
      change (∏ x ∈ s.attach, Classical.choose (hkill x.1 x.2)) • y = 0
      rw [ht, mul_comm, mul_smul, (Classical.choose_spec (hkill y hy)).2, smul_zero]
    exact (p.primeCompl.prod_mem fun x _ => (Classical.choose_spec (hkill x.1 x.2)).1) (hle hr'_ann)
  · obtain ⟨r, hr_ann, hr_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    refine ⟨fun x y => ?_⟩
    induction x using LocalizedModule.induction_on with | h m₁ s₁ =>
    induction y using LocalizedModule.induction_on with | h m₂ s₂ =>
    rw [LocalizedModule.mk_eq]; refine ⟨⟨r, hr_not⟩, ?_⟩
    change r • (s₂.1 • m₁) = r • (s₁.1 • m₂)
    rw [Module.mem_annihilator.mp hr_ann (s₂.1 • m₁), Module.mem_annihilator.mp hr_ann (s₁.1 • m₂)]

/-- **Localization Characterization of Pseudo-Null Modules**: a finitely generated $\Lambda$-module
$M$ is pseudo-null iff $M_{\mathfrak{p}} = 0$ at every height-$1$ prime $\mathfrak{p}$. -/
theorem mainConjBase_isPseudoNull_iff_localized_subsingleton {M : Type*} [AddCommGroup M]
    [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] :
    mainConjBaseIsPseudoNull 𝒪 M ↔
      ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
        Subsingleton (LocalizedModule p.primeCompl M) := by
  refine ⟨fun hpn p _ hp1 => (mainConjBase_subsingleton_localized_iff p).mpr fun hle => ?_,
    fun hall => ?_⟩
  · have hge : (2 : ℕ∞) ≤ (1 : ℕ∞) := by
      rw [← hp1]; exact hpn.trans (Ideal.height_mono hle)
    exact absurd (show (2 : ℕ) ≤ 1 from ENat.natCast_le_natCast.mp hge) (by omega)
  · rw [mainConjBaseIsPseudoNull, Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf fun q => le_iInf fun hq => ?_
    have _ : q.IsPrime := hq.1.1
    rcases mainConjBase_spec_trichotomy q with rfl | ⟨π, hπ, rfl⟩ | rfl
    · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
      have hC := mainConjBase_prime_C_uniformizer hϖ
      have _ : (Ideal.span {PowerSeries.C ϖ} : Ideal 𝒪⟦X⟧).IsPrime :=
        (Ideal.span_singleton_prime hC.ne_zero).mpr hC
      exact ((mainConjBase_subsingleton_localized_iff _).mp
        (hall (Ideal.span {PowerSeries.C ϖ}) (mainConjBase_height_span_prime hC))
        (hq.1.2.trans bot_le)).elim
    · exact ((mainConjBase_subsingleton_localized_iff _).mp
        (hall (Ideal.span {π}) (mainConjBase_height_span_prime hπ)) hq.1.2).elim
    · rw [mainConjBase_height_maximalIdeal]

/-- A $\Lambda$-linear map between finitely generated modules is a pseudo-isomorphism iff its
localization is bijective at every height-$1$ prime $\mathfrak{p}$ of $\Lambda$. -/
theorem mainConjBase_isPseudoIso_iff_localized_bijective {M N : Type*} [AddCommGroup M]
    [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] [AddCommGroup N] [Module 𝒪⟦X⟧ N]
    [Module.Finite 𝒪⟦X⟧ N] (f : M →ₗ[𝒪⟦X⟧] N) :
    mainConjBaseIsPseudoIso 𝒪 f ↔
      ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
        Function.Bijective (LocalizedModule.map p.primeCompl f) := by
  have _ : Module.Finite 𝒪⟦X⟧ (LinearMap.ker f) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have _ : Module.Finite 𝒪⟦X⟧ (N ⧸ LinearMap.range f) := Module.Finite.quotient _ _
  rw [mainConjBaseIsPseudoIso, mainConjBase_isPseudoNull_iff_localized_subsingleton,
    mainConjBase_isPseudoNull_iff_localized_subsingleton]
  have hker : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime],
      Subsingleton (LocalizedModule p.primeCompl (LinearMap.ker f)) ↔
      Function.Injective (LocalizedModule.map p.primeCompl f) := fun p _ => by
    have hex := LocalizedModule.map_exact p.primeCompl (LinearMap.ker f).subtype f
      (LinearMap.exact_iff.mpr (by ext x; simp))
    refine ⟨fun _ => LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => by
        obtain ⟨y, rfl⟩ := (hex x).mp (LinearMap.mem_ker.mp hx)
        rw [Subsingleton.elim y 0, map_zero]; exact Submodule.zero_mem _), fun hinj => ⟨fun a b =>
      LocalizedModule.map_injective p.primeCompl (LinearMap.ker f).subtype Subtype.val_injective
        (sub_eq_zero.mp (by
          rw [← map_sub]; exact hinj (((hex _).mpr ⟨a - b, rfl⟩).trans (map_zero _).symm)))⟩⟩
  have hcok : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime],
      Subsingleton (LocalizedModule p.primeCompl (N ⧸ LinearMap.range f)) ↔
      Function.Surjective (LocalizedModule.map p.primeCompl f) := fun p _ => by
    have hex := LocalizedModule.map_exact p.primeCompl f (LinearMap.range f).mkQ
      (LinearMap.exact_iff.mpr (by ext x; simp))
    refine ⟨fun _ y => (hex y).mp (Subsingleton.elim _ _), fun hsurj => ⟨fun a b => by
      obtain ⟨y₁, rfl⟩ := LocalizedModule.map_surjective p.primeCompl (LinearMap.range f).mkQ
        (Submodule.mkQ_surjective _) a
      obtain ⟨y₂, rfl⟩ := LocalizedModule.map_surjective p.primeCompl (LinearMap.range f).mkQ
        (Submodule.mkQ_surjective _) b
      exact sub_eq_zero.mp (by rw [← map_sub]; exact (hex (y₁ - y₂)).mpr (hsurj (y₁ - y₂)))⟩⟩
  exact ⟨fun ⟨h1, h2⟩ p _ hp1 => ⟨(hker p).mp (h1 p hp1), (hcok p).mp (h2 p hp1)⟩,
    fun hall => ⟨fun p _ hp1 => (hker p).mpr (hall p hp1).1,
      fun p _ hp1 => (hcok p).mpr (hall p hp1).2⟩⟩

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Every finitely generated torsion $\Lambda$-module admits a nonzero annihilator in $\Lambda$. -/
theorem mainConjBase_exists_nonzero_annihilator {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hT : Module.IsTorsion 𝒪⟦X⟧ M) :
    ∃ r : 𝒪⟦X⟧, r ≠ 0 ∧ r ∈ Module.annihilator 𝒪⟦X⟧ M := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪⟦X⟧) (M := M)
  have hkill : ∀ x : M, ∃ r : nonZeroDivisors 𝒪⟦X⟧, r.1 • x = 0 := fun x => @hT x
  classical
  refine ⟨∏ x ∈ s, (Classical.choose (hkill x)).1,
    Finset.prod_ne_zero_iff.mpr fun x _ => nonZeroDivisors.ne_zero (Classical.choose (hkill x)).2,
    Module.mem_annihilator.mpr fun m => ?_⟩
  refine Submodule.span_induction (fun y hy => ?_) (by simp)
    (fun a b _ _ ha hb => by rw [smul_add, ha, hb, add_zero])
    (fun c a _ ha => by rw [smul_comm, ha, smul_zero]) (hs.symm ▸ Submodule.mem_top : m ∈ _)
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun x => (Classical.choose (hkill x)).1) hy
  rw [ht, mul_comm, mul_smul, Classical.choose_spec (hkill y), smul_zero]

/-- Local length exponent $\mathrm{length}_{\Lambda_{\mathfrak{p}}}(M_{\mathfrak{p}})$. -/
@[expose]
noncomputable def mainConjBaseLocalExp {R : Type*} [CommRing R] (p : Ideal R⟦X⟧) [p.IsPrime]
    (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] : ℕ :=
  (Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl M)).toNat

/-- Local factor $\mathfrak{p}^{\mathrm{length}_{\Lambda_{\mathfrak{p}}}(M_{\mathfrak{p}})}$
(for height-$1$ primes $\mathfrak{p}$, and $1$ otherwise) in the characteristic ideal product. -/
@[expose]
noncomputable def mainConjBaseCharFactor (R : Type*) [CommRing R] (p : Ideal R⟦X⟧)
    (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] : Ideal R⟦X⟧ :=
  @dite _ (p.IsPrime ∧ p.height = 1) (Classical.propDecidable _)
    (fun h => have _ : p.IsPrime := h.1; p ^ mainConjBaseLocalExp p M) (fun _ => 1)

/-- Canonical characteristic ideal $\mathrm{char}_{\Lambda}(M) = \prod_{\mathrm{ht}(\mathfrak{p})
= 1} \mathfrak{p}^{\mathrm{length}_{\Lambda_{\mathfrak{p}}}(M_{\mathfrak{p}})}$. -/
@[expose]
noncomputable def mainConjBaseCharIdeal (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R⟦X⟧ M] : Ideal R⟦X⟧ :=
  ∏ᶠ p : Ideal R⟦X⟧, mainConjBaseCharFactor R p M

/-- Evaluation of `mainConjBaseCharFactor` at a height-$1$ prime ideal. -/
theorem mainConjBase_charFactor_of_height_one {R : Type*} [CommRing R] {p : Ideal R⟦X⟧}
    [p.IsPrime] (hp : p.height = 1) (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] :
    mainConjBaseCharFactor R p M = p ^ mainConjBaseLocalExp p M := by
  unfold mainConjBaseCharFactor
  cases Classical.propDecidable (p.IsPrime ∧ p.height = 1) with
  | isTrue _ => rfl
  | isFalse h => exact (h ⟨inferInstance, hp⟩).elim

/-- Evaluation of `mainConjBaseCharFactor` away from height-$1$ primes. -/
theorem mainConjBase_charFactor_of_not_height_one {R : Type*} [CommRing R] {p : Ideal R⟦X⟧}
    (hp : ¬(p.IsPrime ∧ p.height = 1)) (M : Type*) [AddCommGroup M] [Module R⟦X⟧ M] :
    mainConjBaseCharFactor R p M = 1 := by
  unfold mainConjBaseCharFactor
  cases Classical.propDecidable (p.IsPrime ∧ p.height = 1) with
  | isTrue h => exact (hp h).elim
  | isFalse _ => rfl

/-- Every finitely generated torsion $\Lambda$-module has finite length at every height-$1$ prime
$\mathfrak{p}$ and finite characteristic-factor support. -/
theorem mainConjBase_localExp_finite_and_support {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hT : Module.IsTorsion 𝒪⟦X⟧ M) :
    (∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
      Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl M) ≠ ⊤) ∧
    (Function.mulSupport fun p : Ideal 𝒪⟦X⟧ => mainConjBaseCharFactor 𝒪 p M).Finite := by
  obtain ⟨r, hr0, hr_ann⟩ := mainConjBase_exists_nonzero_annihilator hT
  have hfin_len : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
      Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl M) ≠ ⊤ := by
    intro p _ hp1
    have _ : IsDiscreteValuationRing (Localization.AtPrime p) :=
      mainConjBase_isDVR_atHeightOne p hp1
    obtain ⟨ϖp, hϖp⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime p)
    have hrp0 : algebraMap 𝒪⟦X⟧ (Localization.AtPrime p) r ≠ 0 := fun h0 => hr0
      (IsLocalization.injective (Localization.AtPrime p) (Ideal.primeCompl_le_nonZeroDivisors p)
        (by simpa using h0))
    obtain ⟨k, u, hru⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hrp0 hϖp
    have hϖk_kill : ∀ x : LocalizedModule p.primeCompl M, ϖp ^ k • x = 0 := fun x => by
      have hrx : (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p) r) • x = 0 := by
        induction x using LocalizedModule.induction_on with | h m _ =>
        rw [algebraMap_smul, LocalizedModule.smul'_mk, Module.mem_annihilator.mp hr_ann m,
          LocalizedModule.zero_mk]
      rw [show ϖp ^ k • x = ((u⁻¹ : (Localization.AtPrime p)ˣ) : Localization.AtPrime p) •
          ((algebraMap 𝒪⟦X⟧ (Localization.AtPrime p) r) • x) by
        rw [hru, ← mul_smul, ← mul_assoc, Units.inv_mul, one_mul], hrx, smul_zero]
    classical
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪⟦X⟧) (M := M)
    let Q := Localization.AtPrime p ⧸ Ideal.span ({ϖp ^ k} : Set (Localization.AtPrime p))
    let qx : s → (Q →ₗ[Localization.AtPrime p] LocalizedModule p.primeCompl M) := fun x =>
      Submodule.liftQ (Ideal.span ({ϖp ^ k} : Set (Localization.AtPrime p)))
        (LinearMap.toSpanSingleton (Localization.AtPrime p) _
          (LocalizedModule.mk x.1 (1 : p.primeCompl)))
        (by rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker,
          LinearMap.toSpanSingleton_apply]; exact hϖk_kill _)
    let φ : (s → Q) →ₗ[Localization.AtPrime p] LocalizedModule p.primeCompl M :=
      { toFun := fun f => ∑ x ∈ s.attach, qx x (f x)
        map_add' := fun f g => by simp [Finset.sum_add_distrib]
        map_smul' := fun c f => by simp [Finset.smul_sum] }
    have hφ_surj : Function.Surjective φ := fun z => by
      induction z using LocalizedModule.induction_on with
      | h m t =>
        obtain ⟨c, hc⟩ := Submodule.mem_span_finset.mp (hs.symm ▸ Submodule.mem_top : m ∈ _)
        refine ⟨fun x => Ideal.Quotient.mk _ (Localization.mk (c x.1) t), ?_⟩
        have hsum_mk : ∀ A : Finset M, (∑ x ∈ A, LocalizedModule.mk (c x • x) t) =
            LocalizedModule.mk (∑ x ∈ A, c x • x) t := fun A => by
          induction A using Finset.induction_on with
          | empty => simp
          | insert a B ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, LocalizedModule.mk_add_mk,
              LocalizedModule.mk_eq]
            exact ⟨1, by simp [smul_add, mul_smul]⟩
        change ∑ x ∈ s.attach, Localization.mk (c x.1) t • LocalizedModule.mk x.1 1 = _
        simp_rw [LocalizedModule.mk_smul_mk, mul_one]
        rw [Finset.sum_attach s (fun x => LocalizedModule.mk (c x • x) t), hsum_mk s, hc.2]
    have hdom_len : Module.length (Localization.AtPrime p) (s → Q) ≠ ⊤ := by
      rw [Module.length_pi_of_fintype]
      simp only [Q, mainConjBase_dvr_length_quot_pow hϖp k, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, ← Nat.cast_mul]
      exact ENat.natCast_ne_top _
    exact ne_top_of_le_ne_top hdom_len (Module.length_le_of_surjective φ hφ_surj)
  refine ⟨hfin_len,
    ((Module.annihilator 𝒪⟦X⟧ M).finite_minimalPrimes_of_isNoetherianRing).subset ?_⟩
  intro p hp; simp only [Function.mem_mulSupport] at hp
  by_cases hcond : p.IsPrime ∧ p.height = 1
  · have _ : p.IsPrime := hcond.1
    rw [mainConjBase_charFactor_of_height_one hcond.2] at hp
    have hnot_sub : ¬Subsingleton (LocalizedModule p.primeCompl M) := fun _ =>
      hp (by rw [show mainConjBaseLocalExp p M = 0 by simp [mainConjBaseLocalExp,
        Module.length_eq_zero], pow_zero])
    refine ⟨⟨hcond.1, not_not.mp ((mainConjBase_subsingleton_localized_iff p).not.mp hnot_sub)⟩,
      fun q ⟨hq, hqann⟩ hqp => ?_⟩
    rcases eq_or_lt_of_le hqp with rfl | hlt
    · exact le_rfl
    · rcases mainConjBase_spec_trichotomy q with rfl | ⟨π, hπ, rfl⟩ | rfl
      · exact (hr0 (Ideal.mem_bot.mp (hqann hr_ann))).elim
      · have h21 : (2 : ℕ∞) = (1 : ℕ∞) := by
          rw [← mainConjBase_height_maximalIdeal (𝒪 := 𝒪),
            ← mainConjBase_quot_prime_isMaximal_of_ne_bot hπ hlt, hcond.2]
        have : (2 : ℕ) = 1 := Nat.cast_injective h21; omega
      · exact (not_lt_of_ge (IsLocalRing.le_maximalIdeal hcond.1.ne_top) hlt).elim
  · rw [mainConjBase_charFactor_of_not_height_one hcond] at hp; exact (hp rfl).elim

/-- The characteristic ideal $\mathrm{char}_{\Lambda}(M)$ of any finitely generated torsion
$\Lambda$-module is a nonzero principal ideal $(f_{M})$. -/
theorem mainConjBase_charIdeal_isPrincipal {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hT : Module.IsTorsion 𝒪⟦X⟧ M) :
    ∃ f : 𝒪⟦X⟧, f ≠ 0 ∧ mainConjBaseCharIdeal 𝒪 M = Ideal.span {f} := by
  have hfin := (mainConjBase_localExp_finite_and_support hT).2
  rw [mainConjBaseCharIdeal, finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset)
    (fun p hp => hfin.mem_toFinset.mpr hp)]
  have hgen : ∀ p ∈ hfin.toFinset, ∃ g : 𝒪⟦X⟧, g ≠ 0 ∧
      mainConjBaseCharFactor 𝒪 p M = Ideal.span {g} := fun p _ => by
    by_cases hc : p.IsPrime ∧ p.height = 1
    · have _ : p.IsPrime := hc.1; rw [mainConjBase_charFactor_of_height_one hc.2]
      obtain ⟨π, hπ, rfl⟩ := mainConjBase_exists_prime_gen_of_height_one hc.2
      exact ⟨π ^ _, pow_ne_zero _ hπ.ne_zero, Ideal.span_singleton_pow π _⟩
    · rw [mainConjBase_charFactor_of_not_height_one hc]; exact ⟨1, one_ne_zero, by simp⟩
  classical
  refine ⟨∏ p ∈ hfin.toFinset.attach, Classical.choose (hgen p.1 p.2),
    Finset.prod_ne_zero_iff.mpr fun p _ => (Classical.choose_spec (hgen p.1 p.2)).1, ?_⟩
  rw [← Finset.prod_attach hfin.toFinset, ← mainConjBase_span_singleton_prod]
  exact Finset.prod_congr rfl fun p _ => (Classical.choose_spec (hgen p.1 p.2)).2

/-- A finitely generated torsion $\Lambda$-module has $\mathrm{char}_{\Lambda}(M) = \top$ iff
$M$ is pseudo-null. -/
theorem mainConjBase_charIdeal_eq_top_iff_pseudoNull {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hT : Module.IsTorsion 𝒪⟦X⟧ M) :
    mainConjBaseCharIdeal 𝒪 M = ⊤ ↔ mainConjBaseIsPseudoNull 𝒪 M := by
  rw [mainConjBase_isPseudoNull_iff_localized_subsingleton]
  obtain ⟨hlen, hfin⟩ := mainConjBase_localExp_finite_and_support hT
  refine ⟨fun htop p hp hp1 => ?_, fun hall => ?_⟩
  · have hle : mainConjBaseCharIdeal 𝒪 M ≤ p ^ mainConjBaseLocalExp p M := by
      rw [mainConjBaseCharIdeal, finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset)
        (fun q hq => hfin.mem_toFinset.mpr hq)]
      by_cases hmem : p ∈ hfin.toFinset
      · have hdvd := Finset.dvd_prod_of_mem (fun q => mainConjBaseCharFactor 𝒪 q M) hmem
        rw [mainConjBase_charFactor_of_height_one hp1] at hdvd; exact Ideal.le_of_dvd hdvd
      · have h1 := Function.notMem_mulSupport.mp (fun h => hmem (hfin.mem_toFinset.mpr h))
        rw [mainConjBase_charFactor_of_height_one hp1] at h1
        rw [h1, Ideal.one_eq_top]; exact le_top
    have h0 : mainConjBaseLocalExp p M = 0 := by
      by_contra hne
      exact hp.ne_top (eq_top_iff.mpr ((eq_top_iff.mpr (htop ▸ hle)) ▸ Ideal.pow_le_self hne))
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hlen p hp1)
    have hn0 : n = 0 := by simpa [mainConjBaseLocalExp, ← hn] using h0
    exact Module.length_eq_zero_iff.mp (by rw [← hn, hn0]; rfl)
  · have h1 : ∀ p : Ideal 𝒪⟦X⟧, mainConjBaseCharFactor 𝒪 p M = 1 := fun p => by
      by_cases hc : p.IsPrime ∧ p.height = 1
      · have _ : p.IsPrime := hc.1
        have _ : Subsingleton (LocalizedModule p.primeCompl M) := hall p hc.2
        rw [mainConjBase_charFactor_of_height_one hc.2]
        simp [mainConjBaseLocalExp, Module.length_eq_zero]
      · exact mainConjBase_charFactor_of_not_height_one hc M
    rw [mainConjBaseCharIdeal]; simp_rw [h1]; rw [finprod_one, Ideal.one_eq_top]

/-- Localization of $\mathrm{char}_{\Lambda}(M)$ at a height-$1$ prime $\mathfrak{p}$ recovers
$\mathfrak{p}_{\mathfrak{p}}^{\mathrm{length}_{\Lambda_{\mathfrak{p}}}(M_{\mathfrak{p}})}$. -/
theorem mainConjBase_charIdeal_map_atHeightOne {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hT : Module.IsTorsion 𝒪⟦X⟧ M) (p : Ideal 𝒪⟦X⟧) [p.IsPrime]
    (hp : p.height = 1) :
    (mainConjBaseCharIdeal 𝒪 M).map (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p)) =
      maximalIdeal (Localization.AtPrime p) ^
        (Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl M)).toNat := by
  have hfin := (mainConjBase_localExp_finite_and_support hT).2
  let f := algebraMap 𝒪⟦X⟧ (Localization.AtPrime p)
  have hmap_prod : ∀ (s : Finset (Ideal 𝒪⟦X⟧)) (F : Ideal 𝒪⟦X⟧ → Ideal 𝒪⟦X⟧),
      (∏ q ∈ s, F q).map f = ∏ q ∈ s, (F q).map f := fun s F => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top, Ideal.map_top]
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ih]
  have hne_top : ∀ q : Ideal 𝒪⟦X⟧, q ≠ p → (mainConjBaseCharFactor 𝒪 q M).map f = 1 :=
    fun q hqp => by
    by_cases hc : q.IsPrime ∧ q.height = 1
    · have _ : q.IsPrime := hc.1
      rw [mainConjBase_charFactor_of_height_one hc.2, Ideal.map_pow, Ideal.one_eq_top]
      have hnot : ¬(q ≤ p) := fun hle => (eq_or_lt_of_le hle).elim hqp fun hlt => by
        obtain ⟨π, hπ, rfl⟩ := mainConjBase_exists_prime_gen_of_height_one hc.2
        have h21 : (2 : ℕ∞) = 1 := by
          rw [← mainConjBase_height_maximalIdeal (𝒪 := 𝒪),
            ← mainConjBase_quot_prime_isMaximal_of_ne_bot hπ hlt, hp]
        have : (2 : ℕ) = 1 := Nat.cast_injective h21; omega
      obtain ⟨x, hxq, hxp⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
      rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f hxq)
        (IsLocalization.map_units (Localization.AtPrime p) (⟨x, hxp⟩ : p.primeCompl)),
        Ideal.top_pow]
    · rw [mainConjBase_charFactor_of_not_height_one hc, Ideal.one_eq_top, Ideal.map_top,
        Ideal.one_eq_top]
  rw [mainConjBaseCharIdeal, finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset)
    (fun q hq => hfin.mem_toFinset.mpr hq), hmap_prod]
  by_cases hmem : p ∈ hfin.toFinset
  · rw [Finset.prod_eq_single p (fun q _ hqp => hne_top q hqp) (fun h => (h hmem).elim),
      mainConjBase_charFactor_of_height_one hp, Ideal.map_pow,
      Localization.AtPrime.map_eq_maximalIdeal, mainConjBaseLocalExp]
  · have h1 := Function.notMem_mulSupport.mp (fun h => hmem (hfin.mem_toFinset.mpr h))
    rw [mainConjBase_charFactor_of_height_one hp, Ideal.one_eq_top] at h1
    have h0 : mainConjBaseLocalExp p M = 0 := by
      by_contra hne; exact ‹p.IsPrime›.ne_top (eq_top_iff.mpr (h1 ▸ Ideal.pow_le_self hne))
    rw [Finset.prod_eq_one (fun q hq => hne_top q (fun h => hmem (h ▸ hq))), Ideal.one_eq_top,
      ← mainConjBaseLocalExp, h0, pow_zero, Ideal.one_eq_top]

/-- $\mathrm{char}_{\Lambda}(M) \le \mathfrak{p}$ iff $M_{\mathfrak{p}}$ is nontrivial. -/
theorem mainConjBase_charIdeal_le_prime_iff_nontrivial {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hT : Module.IsTorsion 𝒪⟦X⟧ M) (p : Ideal 𝒪⟦X⟧) [p.IsPrime]
    (hp : p.height = 1) :
    mainConjBaseCharIdeal 𝒪 M ≤ p ↔ ¬Subsingleton (LocalizedModule p.primeCompl M) := by
  have hlen := (mainConjBase_localExp_finite_and_support hT).1 p hp
  have hcomap : (maximalIdeal (Localization.AtPrime p)).comap
      (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p)) = p := by
    ext x; rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p x]
    exact not_not
  have hiff : mainConjBaseCharIdeal 𝒪 M ≤ p ↔
      (mainConjBaseCharIdeal 𝒪 M).map (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p)) ≤
        maximalIdeal (Localization.AtPrime p) := by
    rw [Ideal.map_le_iff_le_comap, hcomap]
  rw [hiff, mainConjBase_charIdeal_map_atHeightOne hT p hp]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlen
  rw [← hn, ENat.toNat_natCast]
  refine ⟨fun hle _ => ?_, fun hns => Ideal.pow_le_self fun h0 =>
    hns (Module.length_eq_zero_iff.mp (hn.symm.trans (by rw [h0]; exact Nat.cast_zero (R := ℕ∞))))⟩
  have hn0 : n = 0 := Nat.cast_injective (R := ℕ∞) (hn.trans Module.length_eq_zero)
  rw [hn0, pow_zero, Ideal.one_eq_top] at hle
  exact (maximalIdeal.isMaximal _).ne_top (eq_top_iff.mpr hle)

/-- **Invariance under Pseudo-Isomorphism**: if $f : M \to_{\Lambda} N$ is a pseudo-isomorphism
between finitely generated $\Lambda$-modules, then $\mathrm{char}(M) = \mathrm{char}(N)$. -/
theorem mainConjBase_charIdeal_of_pseudoIso {M N : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module.Finite 𝒪⟦X⟧ N]
    (f : M →ₗ[𝒪⟦X⟧] N) (hf : mainConjBaseIsPseudoIso 𝒪 f) :
    mainConjBaseCharIdeal 𝒪 M = mainConjBaseCharIdeal 𝒪 N := by
  have hbij := (mainConjBase_isPseudoIso_iff_localized_bijective f).mp hf
  unfold mainConjBaseCharIdeal; congr 1; ext p
  by_cases hc : p.IsPrime ∧ p.height = 1
  · have _ : p.IsPrime := hc.1
    rw [mainConjBase_charFactor_of_height_one hc.2, mainConjBase_charFactor_of_height_one hc.2,
      mainConjBaseLocalExp, mainConjBaseLocalExp,
      (LinearEquiv.ofBijective (LocalizedModule.map p.primeCompl f) (hbij p hc.2)).length_eq]
  · rw [mainConjBase_charFactor_of_not_height_one hc, mainConjBase_charFactor_of_not_height_one hc]

/-- **Multiplicativity of Characteristic Ideals in Short Exact Sequences**:
$\mathrm{char}_{\Lambda}(M) = \mathrm{char}_{\Lambda}(M') \cdot \mathrm{char}_{\Lambda}(M'')$. -/
theorem mainConjBase_charIdeal_mul_of_exact {M' M M'' : Type*} [AddCommGroup M'] [Module 𝒪⟦X⟧ M']
    [Module.Finite 𝒪⟦X⟧ M'] [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [AddCommGroup M''] [Module 𝒪⟦X⟧ M''] [Module.Finite 𝒪⟦X⟧ M'']
    (hT' : Module.IsTorsion 𝒪⟦X⟧ M') (hT'' : Module.IsTorsion 𝒪⟦X⟧ M'')
    (i : M' →ₗ[𝒪⟦X⟧] M) (q : M →ₗ[𝒪⟦X⟧] M'')
    (hi : Function.Injective i) (hq : Function.Surjective q) (hex : Function.Exact i q) :
    mainConjBaseCharIdeal 𝒪 M =
      mainConjBaseCharIdeal 𝒪 M' * mainConjBaseCharIdeal 𝒪 M'' := by
  obtain ⟨hlen', hfin'⟩ := mainConjBase_localExp_finite_and_support hT'
  obtain ⟨hlen'', hfin''⟩ := mainConjBase_localExp_finite_and_support hT''
  unfold mainConjBaseCharIdeal; rw [← finprod_mul_distrib hfin' hfin'']; congr 1; ext p
  by_cases hc : p.IsPrime ∧ p.height = 1
  · have _ : p.IsPrime := hc.1
    rw [mainConjBase_charFactor_of_height_one hc.2, mainConjBase_charFactor_of_height_one hc.2,
      mainConjBase_charFactor_of_height_one hc.2, ← pow_add, mainConjBaseLocalExp,
      mainConjBaseLocalExp, mainConjBaseLocalExp, Module.length_eq_add_of_exact
        (LocalizedModule.map p.primeCompl i) (LocalizedModule.map p.primeCompl q)
        (LocalizedModule.map_injective p.primeCompl i hi)
        (LocalizedModule.map_surjective p.primeCompl q hq)
        (LocalizedModule.map_exact p.primeCompl i q hex),
      ENat.toNat_add (hlen' p hc.2) (hlen'' p hc.2)]
  · rw [mainConjBase_charFactor_of_not_height_one hc, mainConjBase_charFactor_of_not_height_one hc,
      mainConjBase_charFactor_of_not_height_one hc, mul_one]

/-- Characteristic ideal multiplicativity for a submodule and its quotient. -/
theorem mainConjBase_charIdeal_sub_quot {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hT : Module.IsTorsion 𝒪⟦X⟧ M) (N : Submodule 𝒪⟦X⟧ M) :
    mainConjBaseCharIdeal 𝒪 M =
      mainConjBaseCharIdeal 𝒪 N * mainConjBaseCharIdeal 𝒪 (M ⧸ N) := by
  have _ : Module.Finite 𝒪⟦X⟧ N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
  have _ : Module.Finite 𝒪⟦X⟧ (M ⧸ N) := Module.Finite.quotient _ _
  refine mainConjBase_charIdeal_mul_of_exact (fun {x} => ?_) (fun {y} => ?_) N.subtype N.mkQ
    Subtype.val_injective (Submodule.mkQ_surjective N) (LinearMap.exact_iff.mpr (by ext x; simp))
  · obtain ⟨r, hr⟩ := @hT x.1; exact ⟨r, Subtype.ext hr⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
    obtain ⟨r, hr⟩ := @hT x; exact ⟨r, by rw [← Submodule.Quotient.mk_smul, hr]; rfl⟩

/-- **Characteristic Ideal of a Cyclic Quotient**: $\mathrm{char}_{\Lambda}(\Lambda / (f)) = (f)$
for every nonzero $f \in \Lambda$. -/
theorem mainConjBase_charIdeal_quot_span_singleton {f : 𝒪⟦X⟧} (hf : f ≠ 0) :
    mainConjBaseCharIdeal 𝒪 (𝒪⟦X⟧ ⧸ Ideal.span ({f} : Set 𝒪⟦X⟧)) =
      Ideal.span ({f} : Set 𝒪⟦X⟧) := by
  have _ : UniqueFactorizationMonoid 𝒪⟦X⟧ := mainConjBase_uniqueFactorizationMonoid
  obtain ⟨s, hs_prime, hass⟩ :=
    UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance f hf
  rw [Ideal.span_singleton_eq_span_singleton.mpr hass.symm]
  clear hf hass f
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, Ideal.span_singleton_one]
    have _ : Subsingleton (𝒪⟦X⟧ ⧸ (⊤ : Ideal 𝒪⟦X⟧)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact (mainConjBase_charIdeal_eq_top_iff_pseudoNull (fun {_} =>
      ⟨1, Subsingleton.elim _ _⟩)).mpr (mainConjBase_isPseudoNull_of_subsingleton _)
  | cons π t ih =>
    have hπ : Prime π := hs_prime π (Multiset.mem_cons_self π t)
    have ht_prime : ∀ q ∈ t, Prime q := fun q hq => hs_prime q (Multiset.mem_cons_of_mem hq)
    have ht0 : t.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => (ht_prime 0 h0).ne_zero rfl
    obtain ⟨imap, qmap, hi_inj, hq_surj, hex⟩ := mainConjBase_quot_mul_exact (a := π) ht0
    rw [Multiset.prod_cons, mainConjBase_charIdeal_mul_of_exact
      (mainConjBase_isTorsion_quot_span hπ.ne_zero) (mainConjBase_isTorsion_quot_span ht0)
      imap qmap hi_inj hq_surj hex, ih ht_prime, ← Ideal.span_singleton_mul_span_singleton]
    congr 1
    let P : Ideal 𝒪⟦X⟧ := Ideal.span ({π} : Set 𝒪⟦X⟧)
    have _ : P.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    have hht : P.height = 1 := mainConjBase_height_span_prime hπ
    have hval : ∀ p : Ideal 𝒪⟦X⟧, mainConjBaseCharFactor 𝒪 p (𝒪⟦X⟧ ⧸ P) =
        @ite _ (p = P) (Classical.propDecidable _) P 1 := fun p => by
      by_cases heq : p = P
      · subst heq
        rw [mainConjBase_charFactor_of_height_one hht, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
        have _ : Nontrivial (LocalizedModule P.primeCompl (𝒪⟦X⟧ ⧸ P)) :=
          not_subsingleton_iff_nontrivial.mp fun hsub =>
            (mainConjBase_subsingleton_localized_iff P).mp hsub fun r hr => by
              have h0 : r • (1 : 𝒪⟦X⟧ ⧸ P) = 0 := Module.mem_annihilator.mp hr 1
              rw [Algebra.smul_def, mul_one] at h0
              exact Ideal.Quotient.eq_zero_iff_mem.mp h0
        have _ : IsSimpleOrder (Submodule (Localization.AtPrime P)
            (LocalizedModule P.primeCompl (𝒪⟦X⟧ ⧸ P))) :=
          { eq_bot_or_eq_top := fun N => or_iff_not_imp_left.mpr fun hne => by
              obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
              induction x using LocalizedModule.induction_on with | h q s =>
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
              have ha : a ∉ P := fun haP => hx0 (by
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr haP, LocalizedModule.zero_mk])
              rw [eq_top_iff]; intro y _
              induction y using LocalizedModule.induction_on with | h q' t =>
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q'
              have heq_y : LocalizedModule.mk (Ideal.Quotient.mk P b) t =
                  Localization.mk (b * s.1) (t * ⟨a, ha⟩) •
                    LocalizedModule.mk (Ideal.Quotient.mk P a) s := by
                rw [LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]; refine ⟨1, ?_⟩
                change Ideal.Quotient.mk P (1 * (t.1 * a * s.1 * b)) =
                  Ideal.Quotient.mk P (1 * (t.1 * (b * s.1 * a)))
                exact congrArg (Ideal.Quotient.mk P) (by ring)
              exact heq_y ▸ N.smul_mem _ hxN }
        have _ : IsSimpleModule (Localization.AtPrime P)
            (LocalizedModule P.primeCompl (𝒪⟦X⟧ ⧸ P)) := ⟨⟩
        have hlen1 : mainConjBaseLocalExp P (𝒪⟦X⟧ ⧸ P) = 1 := by
          rw [mainConjBaseLocalExp, Module.length_eq_one]; rfl
        rw [hlen1, pow_one]
      · rw [show (@ite _ (p = P) (Classical.propDecidable _) P 1) = 1 from
          ite_eq_right_iff.mpr fun h => (heq h).elim]
        by_cases hc : p.IsPrime ∧ p.height = 1
        · have _ : p.IsPrime := hc.1
          rw [mainConjBase_charFactor_of_height_one hc.2]
          have hnot : ¬(P ≤ p) := fun hle => by
            rcases eq_or_lt_of_le hle with h | hlt
            · exact heq h.symm
            · have h21 : (2 : ℕ∞) = (1 : ℕ∞) := by
                rw [← mainConjBase_height_maximalIdeal (𝒪 := 𝒪),
                  ← mainConjBase_quot_prime_isMaximal_of_ne_bot hπ hlt, hc.2]
              have : (2 : ℕ) = 1 := Nat.cast_injective h21; omega
          have _ : Subsingleton (LocalizedModule p.primeCompl (𝒪⟦X⟧ ⧸ P)) :=
            (mainConjBase_subsingleton_localized_iff p).mpr fun hann =>
              hnot ((Ideal.span_singleton_le_iff_mem p).mpr (hann (Module.mem_annihilator.mpr
                fun y => by
                  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
                  change Ideal.Quotient.mk _ (π * a) = 0
                  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
                  exact dvd_mul_right _ _)))
          simp [mainConjBaseLocalExp, Module.length_eq_zero]
        · exact mainConjBase_charFactor_of_not_height_one hc _
    unfold mainConjBaseCharIdeal
    rw [finprod_eq_single (f := fun p => mainConjBaseCharFactor 𝒪 p (𝒪⟦X⟧ ⧸ P)) P (fun p hp => by
      rw [hval p]; exact ite_eq_right_iff.mpr fun h => (hp h).elim),
      hval P, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]

/-- Multiplicativity of characteristic ideals on binary products. -/
theorem mainConjBase_charIdeal_prod {M N : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module.Finite 𝒪⟦X⟧ N]
    (hTM : Module.IsTorsion 𝒪⟦X⟧ M) (hTN : Module.IsTorsion 𝒪⟦X⟧ N) :
    mainConjBaseCharIdeal 𝒪 (M × N) =
      mainConjBaseCharIdeal 𝒪 M * mainConjBaseCharIdeal 𝒪 N :=
  mainConjBase_charIdeal_mul_of_exact hTM hTN (LinearMap.inl 𝒪⟦X⟧ M N) (LinearMap.snd 𝒪⟦X⟧ M N)
    (fun _ _ h => congrArg Prod.fst h) Prod.snd_surjective
    (LinearMap.exact_iff.mpr (by ext ⟨a, b⟩; simp [eq_comm]))

end PseudoNullAndCharIdeal

/-! ### Section 3: Abstract Iwasawa Main Conjecture Divisibility & Index-Equality Upgrade -/

section MainConjUpgrade

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

/-- Ideal divisibility of characteristic ideals equals reverse containment:
$\mathrm{char}_{\Lambda}(M) \mid (f) \iff (f) \le \mathrm{char}_{\Lambda}(M)$. -/
theorem mainConjBase_charIdeal_dvd_iff_le {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hT : Module.IsTorsion 𝒪⟦X⟧ M) (f : 𝒪⟦X⟧) :
    mainConjBaseCharIdeal 𝒪 M ∣ Ideal.span ({f} : Set 𝒪⟦X⟧) ↔
      Ideal.span ({f} : Set 𝒪⟦X⟧) ≤ mainConjBaseCharIdeal 𝒪 M := by
  obtain ⟨g, _, hg⟩ := mainConjBase_charIdeal_isPrincipal hT
  rw [hg]
  refine ⟨Ideal.le_of_dvd, fun hle => ?_⟩
  obtain ⟨h, hh⟩ := Ideal.span_singleton_le_span_singleton.mp hle
  exact ⟨Ideal.span ({h} : Set 𝒪⟦X⟧), by rw [hh, Ideal.span_singleton_mul_span_singleton]⟩

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- **Principal-Ideal Product Rigidity**: for any finite family of nonzero principal ideals
$I_{\chi} \mid J_{\chi}$ over $\Lambda$, if $\prod_{\chi} J_{\chi} \mid \prod_{\chi} I_{\chi}$,
then $I_{\chi} = J_{\chi}$ for every $\chi$. -/
theorem mainConjBase_prod_upgrade_principal {ι : Type*} (s : Finset ι)
    (I J : ι → Ideal 𝒪⟦X⟧)
    (hI : ∀ χ ∈ s, ∃ g : 𝒪⟦X⟧, g ≠ 0 ∧ I χ = Ideal.span {g})
    (hJ : ∀ χ ∈ s, ∃ f : 𝒪⟦X⟧, f ≠ 0 ∧ J χ = Ideal.span {f})
    (hdvd : ∀ χ ∈ s, I χ ∣ J χ)
    (hrev : (∏ χ ∈ s, J χ) ∣ (∏ χ ∈ s, I χ)) :
    ∀ χ ∈ s, I χ = J χ := by
  classical
  have hquot : ∀ χ ∈ s, ∃ h : 𝒪⟦X⟧, J χ = I χ * Ideal.span {h} := fun χ hχ => by
    obtain ⟨g, _, hg⟩ := hI χ hχ; obtain ⟨f, _, hf⟩ := hJ χ hχ
    obtain ⟨h, hh⟩ := Ideal.span_singleton_le_span_singleton.mp
      (hg ▸ hf ▸ Ideal.le_of_dvd (hdvd χ hχ))
    exact ⟨h, by rw [hf, hg, hh, Ideal.span_singleton_mul_span_singleton]⟩
  let g : {χ // χ ∈ s} → 𝒪⟦X⟧ := fun χ => Classical.choose (hI χ.1 χ.2)
  let h : {χ // χ ∈ s} → 𝒪⟦X⟧ := fun χ => Classical.choose (hquot χ.1 χ.2)
  have hprodI : ∏ χ ∈ s, I χ = Ideal.span {∏ χ ∈ s.attach, g χ} := by
    rw [← Finset.prod_attach s I, ← mainConjBase_span_singleton_prod]
    exact Finset.prod_congr rfl fun χ _ => (Classical.choose_spec (hI χ.1 χ.2)).2
  have hprodJ : ∏ χ ∈ s, J χ =
      Ideal.span {∏ χ ∈ s.attach, g χ} * Ideal.span {∏ χ ∈ s.attach, h χ} := by
    rw [← Finset.prod_attach s J,
      Finset.prod_congr rfl fun χ _ => Classical.choose_spec (hquot χ.1 χ.2),
      Finset.prod_mul_distrib, Finset.prod_attach s I, hprodI, mainConjBase_span_singleton_prod]
  rw [hprodI, hprodJ, Ideal.span_singleton_mul_span_singleton] at hrev
  obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.mp (Ideal.le_of_dvd hrev)
  have hunit_prod : IsUnit (∏ χ ∈ s.attach, h χ) := isUnit_iff_exists_inv.mpr ⟨c,
    mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun (χ : {χ // χ ∈ s}) _ =>
      (Classical.choose_spec (hI χ.1 χ.2)).1) (by rw [mul_one, ← mul_assoc, ← hc])⟩
  intro χ hχ
  rw [Classical.choose_spec (hquot χ hχ), Ideal.span_singleton_eq_top.mpr (isUnit_of_dvd_unit
    (Finset.dvd_prod_of_mem h (Finset.mem_attach s ⟨χ, hχ⟩)) hunit_prod), Ideal.mul_top]

/-- **Analytic Class-Number Index-Equality Upgrade (Product Equality Form)**. -/
theorem mainConjBase_imc_upgrade_of_prod_eq {ι : Type*} (s : Finset ι)
    (X : ι → Type*) [∀ χ, AddCommGroup (X χ)] [∀ χ, Module 𝒪⟦X⟧ (X χ)]
    [∀ χ, Module.Finite 𝒪⟦X⟧ (X χ)] (hT : ∀ χ ∈ s, Module.IsTorsion 𝒪⟦X⟧ (X χ))
    (f : ι → 𝒪⟦X⟧) (hf : ∀ χ ∈ s, f χ ≠ 0)
    (hdvd : ∀ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ) ∣ Ideal.span ({f χ} : Set 𝒪⟦X⟧))
    (hprod : ∏ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ) =
      ∏ χ ∈ s, Ideal.span ({f χ} : Set 𝒪⟦X⟧)) :
    ∀ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ) = Ideal.span ({f χ} : Set 𝒪⟦X⟧) :=
  mainConjBase_prod_upgrade_principal s (fun χ => mainConjBaseCharIdeal 𝒪 (X χ))
    (fun χ => Ideal.span {f χ}) (fun χ hχ => mainConjBase_charIdeal_isPrincipal (hT χ hχ))
    (fun χ hχ => ⟨f χ, hf χ hχ, rfl⟩) hdvd (hprod ▸ dvd_rfl)

/-- **Analytic Class-Number Index-Equality Upgrade (Reverse Product Divisibility Form)**. -/
theorem mainConjBase_imc_upgrade_of_prod_dvd {ι : Type*} (s : Finset ι)
    (X : ι → Type*) [∀ χ, AddCommGroup (X χ)] [∀ χ, Module 𝒪⟦X⟧ (X χ)]
    [∀ χ, Module.Finite 𝒪⟦X⟧ (X χ)] (hT : ∀ χ ∈ s, Module.IsTorsion 𝒪⟦X⟧ (X χ))
    (f : ι → 𝒪⟦X⟧) (hf : ∀ χ ∈ s, f χ ≠ 0)
    (hdvd : ∀ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ) ∣ Ideal.span ({f χ} : Set 𝒪⟦X⟧))
    (hrev : (∏ χ ∈ s, Ideal.span ({f χ} : Set 𝒪⟦X⟧)) ∣
      (∏ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ))) :
    ∀ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ) = Ideal.span ({f χ} : Set 𝒪⟦X⟧) :=
  mainConjBase_prod_upgrade_principal s (fun χ => mainConjBaseCharIdeal 𝒪 (X χ))
    (fun χ => Ideal.span {f χ}) (fun χ hχ => mainConjBase_charIdeal_isPrincipal (hT χ hχ))
    (fun χ hχ => ⟨f χ, hf χ hχ, rfl⟩) hdvd hrev

/-- **Analytic Class-Number $(\mu, \lambda)$-Sum Upgrade**. -/
theorem mainConjBase_imc_upgrade_of_mu_lambda_sum_eq {ι : Type*} (s : Finset ι)
    (X : ι → Type*) [∀ χ, AddCommGroup (X χ)] [∀ χ, Module 𝒪⟦X⟧ (X χ)]
    (g f : ι → 𝒪⟦X⟧) (hf : ∀ χ ∈ s, f χ ≠ 0)
    (hchar : ∀ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ) = Ideal.span {g χ})
    (hdvd : ∀ χ ∈ s, g χ ∣ f χ)
    (hmu : ∑ χ ∈ s, mainConjBaseMu (g χ) = ∑ χ ∈ s, mainConjBaseMu (f χ))
    (hlam : ∑ χ ∈ s, mainConjBaseLambda (g χ) = ∑ χ ∈ s, mainConjBaseLambda (f χ)) :
    ∀ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ) = Ideal.span ({f χ} : Set 𝒪⟦X⟧) := by
  have hfin_f : ∀ χ ∈ s, mainConjBaseMu (f χ) ≠ ⊤ ∧ mainConjBaseLambda (f χ) ≠ ⊤ := fun χ hχ => by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
    obtain ⟨μ, P, _, _, _, _, hm, hl⟩ := mainConjBase_weierstrass_factorization hϖ (hf χ hχ)
    exact ⟨hm ▸ ENat.natCast_ne_top μ, hl ▸ ENat.natCast_ne_top P.natDegree⟩
  have hsum_eq : ∀ (a b : ι → ℕ∞), (∀ χ ∈ s, b χ ≠ ⊤) → (∀ χ ∈ s, a χ ≤ b χ) →
      (∑ χ ∈ s, a χ = ∑ χ ∈ s, b χ) → ∀ χ ∈ s, a χ = b χ := fun a b hb hle hsum => by
    have hna : ∀ χ ∈ s, a χ ≠ ⊤ := fun χ hχ => ne_top_of_le_ne_top (hb χ hχ) (hle χ hχ)
    have hcast : ∀ (c : ι → ℕ∞), (∀ χ ∈ s, c χ ≠ ⊤) →
        ((∑ χ ∈ s, (c χ).toNat : ℕ) : ℕ∞) = ∑ χ ∈ s, c χ := fun c hc => by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun χ hχ => ENat.natCast_toNat (hc χ hχ)
    have hneq := (Finset.sum_eq_sum_iff_of_le fun χ hχ =>
      ENat.toNat_le_toNat (hle χ hχ) (hb χ hχ)).mp
      (Nat.cast_injective (R := ℕ∞) ((hcast a hna).trans (hsum.trans (hcast b hb).symm)))
    exact fun χ hχ => by
      rw [← ENat.natCast_toNat (hna χ hχ), ← ENat.natCast_toNat (hb χ hχ), hneq χ hχ]
  have hmu_eq := hsum_eq _ _ (fun χ hχ => (hfin_f χ hχ).1)
    (fun χ hχ => (mainConjBase_dvd_mu_lambda_le (hdvd χ hχ)).1) hmu
  have hlam_eq := hsum_eq _ _ (fun χ hχ => (hfin_f χ hχ).2)
    (fun χ hχ => (mainConjBase_dvd_mu_lambda_le (hdvd χ hχ)).2) hlam
  intro χ hχ; rw [hchar χ hχ]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (mainConjBase_associated_of_dvd_of_mu_lambda_eq (hf χ hχ) (hdvd χ hχ)
      (hmu_eq χ hχ) (hlam_eq χ hχ))

/-- **Analytic Class-Number Height-$1$-Valuation-Sum Upgrade**. -/
theorem mainConjBase_imc_upgrade_of_heightOne_sum_eq {ι : Type*} (s : Finset ι)
    (X : ι → Type*) [∀ χ, AddCommGroup (X χ)] [∀ χ, Module 𝒪⟦X⟧ (X χ)]
    [∀ χ, Module.Finite 𝒪⟦X⟧ (X χ)] (hT : ∀ χ ∈ s, Module.IsTorsion 𝒪⟦X⟧ (X χ))
    (f : ι → 𝒪⟦X⟧) (hf : ∀ χ ∈ s, f χ ≠ 0)
    (hdvd : ∀ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ) ∣ Ideal.span ({f χ} : Set 𝒪⟦X⟧))
    (hsum : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
      ∑ χ ∈ s, mainConjBaseLocalExp p (X χ) =
      ∑ χ ∈ s, mainConjBaseLocalExp p (𝒪⟦X⟧ ⧸ Ideal.span ({f χ} : Set 𝒪⟦X⟧))) :
    ∀ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ) = Ideal.span ({f χ} : Set 𝒪⟦X⟧) := by
  have hprod : ∏ χ ∈ s, mainConjBaseCharIdeal 𝒪 (X χ) =
      ∏ χ ∈ s, Ideal.span ({f χ} : Set 𝒪⟦X⟧) := by
    rw [Finset.prod_congr rfl fun χ hχ =>
      (mainConjBase_charIdeal_quot_span_singleton (hf χ hχ)).symm]
    unfold mainConjBaseCharIdeal
    have hsup1 := fun χ hχ => (mainConjBase_localExp_finite_and_support (hT χ hχ)).2
    have hsup2 := fun χ hχ => (mainConjBase_localExp_finite_and_support
      (mainConjBase_isTorsion_quot_span (hf χ hχ))).2
    rw [← finprod_prod_comm s _ hsup1, ← finprod_prod_comm s _ hsup2]
    congr 1; funext p
    by_cases hc : p.IsPrime ∧ p.height = 1
    · have _ : p.IsPrime := hc.1
      rw [Finset.prod_congr rfl fun _ _ => mainConjBase_charFactor_of_height_one hc.2 _,
        Finset.prod_congr rfl fun _ _ => mainConjBase_charFactor_of_height_one hc.2 _,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum p hc.2]
    · rw [Finset.prod_congr rfl fun _ _ => mainConjBase_charFactor_of_not_height_one hc _,
        Finset.prod_congr rfl fun _ _ => mainConjBase_charFactor_of_not_height_one hc _]
  exact mainConjBase_imc_upgrade_of_prod_eq s X hT f hf hdvd hprod

end MainConjUpgrade

/-! ### Section 4: Ground Realization over $\mathbb{Z}_{5}\llbracket T \rrbracket$ and Sharpness -/

section GroundAndSharpness

/-- Concrete zero-hypothesis ground realization over $\Lambda = \mathbb{Z}_{5}\llbracket T
\rrbracket$: verifies $\mathrm{height}(\mathfrak{m}_{\Lambda}) = 2$, cyclic characteristic ideals,
and exact product multiplicativity. -/
theorem mainConjBase_ground_padic5 :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (maximalIdeal (ℤ_[5]⟦X⟧)).height = 2 ∧
    mainConjBaseCharIdeal ℤ_[5] (ℤ_[5]⟦X⟧ ⧸ Ideal.span ({PowerSeries.C (5 : ℤ_[5])} :
      Set (ℤ_[5]⟦X⟧))) = Ideal.span {PowerSeries.C (5 : ℤ_[5])} ∧
    mainConjBaseCharIdeal ℤ_[5] ((ℤ_[5]⟦X⟧ ⧸ Ideal.span ({PowerSeries.C (5 : ℤ_[5])} :
      Set (ℤ_[5]⟦X⟧))) × (ℤ_[5]⟦X⟧ ⧸ Ideal.span ({PowerSeries.X} : Set (ℤ_[5]⟦X⟧)))) =
      Ideal.span {PowerSeries.C (5 : ℤ_[5]) * PowerSeries.X} := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5ne : (PowerSeries.C (5 : ℤ_[5]) : ℤ_[5]⟦X⟧) ≠ 0 := fun h0 =>
    (PadicInt.prime_p (p := 5)).ne_zero (by simpa using congrArg PowerSeries.constantCoeff h0)
  refine ⟨mainConjBase_height_maximalIdeal,
    mainConjBase_charIdeal_quot_span_singleton h5ne, ?_⟩
  rw [mainConjBase_charIdeal_prod (mainConjBase_isTorsion_quot_span h5ne)
      (mainConjBase_isTorsion_quot_span (PowerSeries.X_ne_zero (R := ℤ_[5]))),
    mainConjBase_charIdeal_quot_span_singleton h5ne,
    mainConjBase_charIdeal_quot_span_singleton (PowerSeries.X_ne_zero (R := ℤ_[5])),
    Ideal.span_singleton_mul_span_singleton]

/-- **Sharpness Counterexample**: omitting the product-equality hypothesis in the Main Conjecture
upgrade allows strict divisibility $\mathrm{char}_{\Lambda}(X) \mid (f)$ with
$\mathrm{char}_{\Lambda}(X) \neq (f)$ in $\mathbb{Z}_{5}\llbracket T \rrbracket$. -/
theorem mainConjBase_sharpness_strict_divisibility :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    mainConjBaseCharIdeal ℤ_[5] (ℤ_[5]⟦X⟧ ⧸ Ideal.span ({PowerSeries.X} : Set (ℤ_[5]⟦X⟧))) ∣
      Ideal.span ({PowerSeries.C (5 : ℤ_[5]) * PowerSeries.X} : Set (ℤ_[5]⟦X⟧)) ∧
    mainConjBaseCharIdeal ℤ_[5] (ℤ_[5]⟦X⟧ ⧸ Ideal.span ({PowerSeries.X} : Set (ℤ_[5]⟦X⟧))) ≠
      Ideal.span ({PowerSeries.C (5 : ℤ_[5]) * PowerSeries.X} : Set (ℤ_[5]⟦X⟧)) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  rw [mainConjBase_charIdeal_quot_span_singleton (PowerSeries.X_ne_zero (R := ℤ_[5]))]
  refine ⟨⟨Ideal.span {PowerSeries.C (5 : ℤ_[5])}, by
      rw [Ideal.span_singleton_mul_span_singleton, mul_comm]⟩, fun heq => ?_⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (heq ▸ Ideal.subset_span rfl)
  have h1 : (1 : ℤ_[5]⟦X⟧) = PowerSeries.C (5 : ℤ_[5]) * w :=
    mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ_[5]))
      (by rw [mul_one]; exact hw.trans (by ring))
  exact (PadicInt.prime_p (p := 5)).not_isUnit (by
    simpa using isUnit_iff_exists_inv.mpr ⟨PowerSeries.constantCoeff w, by
      simpa using (congrArg PowerSeries.constantCoeff h1).symm⟩)

end GroundAndSharpness

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
