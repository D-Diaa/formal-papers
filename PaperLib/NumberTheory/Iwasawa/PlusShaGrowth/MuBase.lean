/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.Involution.Invariants
public import PaperLib.NumberTheory.Iwasawa.Nakayama
public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.RingTheory.Iwasawa.StructureTheorem
public import TauCeti.RingTheory.QuotSMulTop

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Structural Equivalences and Exact Inheritance for Vanishing $\mu$-Invariants

Over a complete discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$ and finite residue
field $k = \mathcal{O} / (\varpi)$, this module establishes the structural dictionary and exact
closure properties of the vanishing Iwasawa condition $\mu_{\mathcal{O}}(M) = 0$ on finitely
generated $\mathcal{O}\llbracket X \rrbracket$-modules $M$:

1. **Characteristic generator, vertical prime, and elementary-divisor equivalences**:
   defining `charGenerator O ϖ M = C (ϖ ^ μ(M)) * charPoly O M`, we prove that for a finitely
   generated torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$, $\mu_{\mathcal{O}}(M) = 0$ is
   equivalent to non-membership of `charGenerator O ϖ M` in $(\varpi)$, non-divisibility by `C ϖ`,
   non-containment of `charIdeal O⟦X⟧ M` in $(\varpi)$, `charIdeal O⟦X⟧ M = (charPoly O M)`,
   absence of the vertical prime from `Module.support O⟦X⟧ M`, triviality of the localization
   $M_{(\varpi)}$, and absence of vertical blocks in any elementary or height-one structure-theorem
   pseudo-isomorphism.
2. **Mod-$\varpi$ finiteness, $\mathcal{O}$-module finiteness, and torsion-free splitting**:
   we assemble the six-way `List.TFAE` equivalence linking $\mu_{\mathcal{O}}(M) = 0$ to finiteness
   of `QuotSMulTop (C ϖ : O⟦X⟧) M` ($M / \varpi M$) and finite generation `Module.Finite O M` via
   topological Nakayama, and deduce finiteness of $T_{\mathcal{O}}(M)$ together with an explicit
   $\mathcal{O}$-linear splitting $M \simeq_{\mathcal{O}} T_{\mathcal{O}}(M) \times
   \mathcal{O}^\lambda$.
3. **Closure and inheritance of $\mu_{\mathcal{O}}(\cdot) = 0$**:
   invariance across pseudo-isomorphisms and contragredient twists (`Iwasawa.Contragredient`),
   monotonicity along $\mathcal{O}\llbracket X \rrbracket$-linear injections, and exact equivalence
   across short exact sequences of torsion modules, finite products, and finite direct sums,
   illustrated on a mixed horizontal-plus-pseudo-null $\mathbb{Z}_p\llbracket X \rrbracket$
   module.

## Main declarations

* `charGenerator`, `charIdeal_eq_span_charGenerator`,
  `muInvariant_eq_zero_iff_verticalPrime_notMem_support`,
  `muInvariant_eq_zero_iff_subsingleton_localizedModule_verticalPrime`,
  `muInvariant_eq_zero_iff_charGenerator_notMem_span_C`,
  `muInvariant_eq_zero_iff_not_C_dvd_charGenerator`,
  `muInvariant_eq_zero_iff_not_charIdeal_le_span_C`,
  `muInvariant_eq_zero_iff_charIdeal_eq_span_charPoly`.
* `tfae_muInvariant_eq_zero_of_isTorsion`, `muInvariant_eq_zero_iff_finite_quotSMulTop_C`,
  `muInvariant_eq_zero_iff_module_finite`, `finite_torsion_base_of_muInvariant_eq_zero`,
  `exists_linearEquiv_torsion_prod_fin_of_muInvariant_eq_zero`.
* `muInvariant_eq_zero_iff_of_isPseudoIsomorphism`, `muInvariant_eq_zero_iff_of_linearEquiv`,
  `muInvariant_eq_zero_iff_of_exact`, `isTorsion_and_muInvariant_eq_zero_of_exact`,
  `muInvariant_le_of_injective`, `muInvariant_eq_zero_of_injective`,
  `muInvariant_prod_eq_zero_iff`, `muInvariant_pi_eq_zero_iff`, `muInvariant_directSum`,
  `muInvariant_contragredient_eq_zero_iff`, `padicInt_linear_and_pseudoNull_mu_zero`.

## References

* B. Ferrero and L. C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian number
  fields*, Ann. of Math. (2) **109** (1979), 377–395.
* A. Wiles, *The Iwasawa conjecture for totally real fields*, Ann. of Math. (2) **131** (1990),
  493–540.
* R. Greenberg, *Iwasawa theory for elliptic curves*, Arithmetic Theory of Elliptic Curves,
  Lecture Notes in Mathematics, vol. 1716, Springer, 1999, §§3–4.
* L. C. Washington, *Introduction to Cyclotomic Fields*, second edition, Graduate Texts in
  Mathematics, vol. 83, Springer, 1997, Chapter 13.
-/

public section

open IsLocalRing Polynomial PowerSeries
open scoped DirectSum Pointwise Polynomial PowerSeries TensorProduct

namespace PaperLib.Iwasawa.PlusShaGrowth.MuBase

/-! ### 1. Characteristic Generator, Vertical Prime Criteria, and Elementary Divisors -/

section CharGeneratorAndVerticalPrime

/-- The canonical characteristic power series $\varpi^{\mu_{\mathcal{O}}(M)} F_M(X) \in
\mathcal{O}\llbracket X \rrbracket$ attached to an $\mathcal{O}\llbracket X \rrbracket$-module $M$
and an element $\varpi \in \mathcal{O}$ over a discrete valuation ring $\mathcal{O}$. -/
@[expose]
noncomputable def charGenerator (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] : O⟦X⟧ :=
  PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) * (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)

/-- Definitional expansion of `charGenerator`. -/
theorem charGenerator_def (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    charGenerator O ϖ M =
      PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) *
        (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) :=
  (rfl)

/-- On a trivial $\mathcal{O}\llbracket X \rrbracket$-module, `charGenerator O ϖ M` evaluates to
`1`. -/
@[scoped simp]
theorem charGenerator_of_subsingleton (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M]
    [Subsingleton M] : charGenerator O ϖ M = 1 := by
  have hμ : TauCeti.Iwasawa.muInvariant O M = 0 := by
    rw [TauCeti.Iwasawa.muInvariant_def, TauCeti.Iwasawa.charDivisor_of_subsingleton,
      Finsupp.coe_zero, Pi.zero_apply]
  rw [charGenerator_def, hμ, pow_zero, map_one, one_mul, TauCeti.Iwasawa.charPoly_of_subsingleton,
    Polynomial.coe_one]

/-- When $\mu_{\mathcal{O}}(M) = 0$, the characteristic generator `charGenerator O ϖ M` coincides
with the coerced characteristic polynomial `(charPoly O M : O⟦X⟧)`. -/
theorem charGenerator_eq_coe_charPoly_of_muInvariant_eq_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    charGenerator O ϖ M = (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) := by
  rw [charGenerator_def, hμ, pow_zero, map_one, one_mul]

/-- The $\mu$-invariant of an $\mathcal{O}\llbracket X \rrbracket$-module agrees with that of its
torsion submodule. -/
theorem muInvariant_torsion (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.muInvariant O (Submodule.torsion O⟦X⟧ M) = TauCeti.Iwasawa.muInvariant O M := by
  rw [TauCeti.Iwasawa.muInvariant_eq_charDivisor (Submodule.torsion_isTorsion (R := O⟦X⟧) (M := M)),
    TauCeti.Iwasawa.muInvariant_def]

/-- `charGenerator O ϖ` of `Submodule.torsion O⟦X⟧ M` agrees with `charGenerator O ϖ M`. -/
@[scoped simp]
theorem charGenerator_torsion (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    charGenerator O ϖ (Submodule.torsion O⟦X⟧ M) = charGenerator O ϖ M := by
  rw [charGenerator_def, charGenerator_def, muInvariant_torsion, TauCeti.Iwasawa.charPoly_torsion]

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Over a discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$, `charGenerator O ϖ M`
lies outside `Ideal.span {C ϖ}` if and only if $\mu_{\mathcal{O}}(M) = 0$. -/
theorem muInvariant_eq_zero_iff_charGenerator_notMem_span_C {ϖ : O} (hϖ : Irreducible ϖ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      charGenerator O ϖ M ∉ Ideal.span {(PowerSeries.C ϖ : O⟦X⟧)} := by
  refine ⟨fun hμ hmem ↦ ?_, fun hnotmem ↦ ?_⟩
  · rw [charGenerator_eq_coe_charPoly_of_muInvariant_eq_zero ϖ hμ,
      ← TauCeti.Iwasawa.verticalPrime_asIdeal_eq_span hϖ] at hmem
    exact TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic TauCeti.Iwasawa.monic_charPoly hmem
  · by_contra hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    apply hnotmem
    rw [charGenerator_def, hk, pow_succ', _root_.map_mul PowerSeries.C, mul_assoc,
      Ideal.mem_span_singleton]
    exact dvd_mul_right (PowerSeries.C ϖ) _

/-- Equivalently, $\mu_{\mathcal{O}}(M) = 0$ if and only if `C ϖ` does not divide
`charGenerator O ϖ M` in $\mathcal{O}\llbracket X \rrbracket$. -/
theorem muInvariant_eq_zero_iff_not_C_dvd_charGenerator {ϖ : O} (hϖ : Irreducible ϖ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔ ¬ (PowerSeries.C ϖ : O⟦X⟧) ∣ charGenerator O ϖ M := by
  rw [muInvariant_eq_zero_iff_charGenerator_notMem_span_C hϖ, Ideal.mem_span_singleton]

/-- **Support criterion for $\mu_{\mathcal{O}}(M) = 0$.** For a finitely generated torsion
$\mathcal{O}\llbracket X \rrbracket$-module $M$, $\mu_{\mathcal{O}}(M) = 0$ if and only if the
vertical prime $(\varpi)$ does not belong to `Module.support O⟦X⟧ M`. -/
theorem muInvariant_eq_zero_iff_verticalPrime_notMem_support {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      TauCeti.Iwasawa.verticalPrime O ∉ Module.support O⟦X⟧ M := by
  simp [TauCeti.Iwasawa.muInvariant_eq_charDivisor hM, ← Finsupp.notMem_support_iff,
    TauCeti.Iwasawa.mem_support_charDivisor hM]

/-- **Localization criterion for $\mu_{\mathcal{O}}(M) = 0$.** For a finitely generated torsion
$\mathcal{O}\llbracket X \rrbracket$-module $M$, $\mu_{\mathcal{O}}(M) = 0$ if and only if the
localization of $M$ at the vertical prime $(\varpi)$ is trivial. -/
theorem muInvariant_eq_zero_iff_subsingleton_localizedModule_verticalPrime {M : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      Subsingleton (LocalizedModule (TauCeti.Iwasawa.verticalPrime O).asIdeal.primeCompl M) := by
  rw [muInvariant_eq_zero_iff_verticalPrime_notMem_support hM, Module.notMem_support_iff]

/-- **Elementary-divisor criterion for $\mu_{\mathcal{O}}(M) = 0$.** In any pseudo-isomorphism
$f \colon M \to \mathcal{O}\llbracket X \rrbracket^r \times \prod_{i : \mathrm{Fin}\,a}
\mathcal{O}\llbracket X \rrbracket / (\varpi^{m_i}) \times \prod_{j : \mathrm{Fin}\,b}
\mathcal{O}\llbracket X \rrbracket / (F_j^{n_j})$ with $m_i \neq 0$ and $F_j$ monic,
$\mu_{\mathcal{O}}(M) = 0$ if and only if `IsEmpty (Fin a)` (i.e., there are no vertical blocks). -/
theorem muInvariant_eq_zero_iff_isEmpty_vertical_of_isPseudoIsomorphism_elementary {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] {r a b : ℕ}
    {m : Fin a → ℕ} {F : Fin b → O[X]} {n : Fin b → ℕ} (hm : ∀ i, m i ≠ 0)
    (hF : ∀ j, (F j).Monic)
    {f : M →ₗ[O⟦X⟧] TauCeti.Iwasawa.Elementary O ϖ r m F n}
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔ IsEmpty (Fin a) := by
  rw [hf.muInvariant_eq_sum hϖ hF, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ hm i (h i (Finset.mem_univ i))⟩, fun h i _ ↦ h.elim i⟩

/-- Variant of `muInvariant_eq_zero_iff_isEmpty_vertical_of_isPseudoIsomorphism_elementary` stated
directly as `a = 0`. -/
theorem muInvariant_eq_zero_iff_vertical_count_eq_zero_of_isPseudoIsomorphism_elementary {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] {r a b : ℕ}
    {m : Fin a → ℕ} {F : Fin b → O[X]} {n : Fin b → ℕ} (hm : ∀ i, m i ≠ 0)
    (hF : ∀ j, (F j).Monic)
    {f : M →ₗ[O⟦X⟧] TauCeti.Iwasawa.Elementary O ϖ r m F n}
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔ a = 0 := by
  rw [muInvariant_eq_zero_iff_isEmpty_vertical_of_isPseudoIsomorphism_elementary hϖ hm hF hf]
  exact ⟨fun h ↦ Nat.eq_zero_of_not_pos fun ha ↦ h.false ⟨0, ha⟩, fun ha ↦ ha ▸ inferInstance⟩

/-- **Height-one structure-theorem prime criterion for $\mu_{\mathcal{O}}(M) = 0$.** Given a
pseudo-isomorphism $f \colon M \to \prod_{i \in \iota} \mathcal{O}\llbracket X \rrbracket /
\mathfrak{p}_i^{n_i}$ onto a finite product of height-one prime-power quotients with $n_i \neq 0$,
$\mu_{\mathcal{O}}(M) = 0$ if and only if no prime $\mathfrak{p}_i$ equals $(\varpi)$. -/
theorem muInvariant_eq_zero_iff_forall_prime_ne_vertical_of_structureTheorem {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    {ι : Type*} [Finite ι] {𝔭 : ι → PrimeSpectrum O⟦X⟧} {n : ι → ℕ}
    (h𝔭n : ∀ i, (𝔭 i).asIdeal.height = 1 ∧ n i ≠ 0)
    {f : M →ₗ[O⟦X⟧] ∀ i, O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i}
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      ∀ i, (𝔭 i).asIdeal ≠ Ideal.span {(PowerSeries.C ϖ : O⟦X⟧)} := by
  let _ := Fintype.ofFinite ι
  have hfactor : ∀ i, TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) = 0 ↔
      (𝔭 i).asIdeal ≠ Ideal.span {(PowerSeries.C ϖ : O⟦X⟧)} := by
    intro i
    by_cases hv : (𝔭 i).asIdeal = Ideal.span {(PowerSeries.C ϖ : O⟦X⟧)}
    · refine ⟨fun h0 ↦ absurd h0 ?_, fun hne ↦ absurd hv hne⟩
      have hquot : (𝔭 i).asIdeal ^ n i = Ideal.span {PowerSeries.C (ϖ ^ n i)} := by
        rw [hv, Ideal.span_singleton_pow, map_pow]
      rw [(Submodule.quotEquivOfEq _ _ hquot).muInvariant_eq,
        TauCeti.Iwasawa.muInvariant_quotient_span_C_pow hϖ]
      exact (h𝔭n i).2
    · refine ⟨fun _ ↦ hv, fun _ ↦ TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun hle ↦ hv ?_⟩
      rw [← TauCeti.Iwasawa.verticalPrime_asIdeal_eq_span hϖ]
      have hle_prime : (𝔭 i).asIdeal ≤ (TauCeti.Iwasawa.verticalPrime O).asIdeal :=
        (TauCeti.Iwasawa.verticalPrime O).isPrime.le_of_pow_le hle
      have : (TauCeti.Iwasawa.verticalPrime O).asIdeal.FiniteHeight :=
        ⟨.inr (by simp [TauCeti.Iwasawa.height_verticalPrime])⟩
      exact Ideal.eq_of_le_of_height_le _ hle_prime
        (by rw [(h𝔭n i).1, TauCeti.Iwasawa.height_verticalPrime])
  rw [hf.muInvariant_eq, TauCeti.Iwasawa.muInvariant_pi, Finset.sum_eq_zero_iff]
  exact ⟨fun h i ↦ (hfactor i).mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ (hfactor i).mpr (h i)⟩

section CompleteDVR

variable [IsAdicComplete (maximalIdeal O) O]

/-- Over a complete discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$, the
characteristic ideal of a torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$ is generated by
`charGenerator O ϖ M`. -/
theorem charIdeal_eq_span_charGenerator {ϖ : O} (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {charGenerator O ϖ M} := by
  rw [charGenerator_def]
  exact TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM

/-- For a torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$ over a complete discrete valuation
ring $\mathcal{O}$ with uniformizer $\varpi$, $\mu_{\mathcal{O}}(M) = 0$ if and only if
`charIdeal O⟦X⟧ M` is not contained in `Ideal.span {C ϖ}`. -/
theorem muInvariant_eq_zero_iff_not_charIdeal_le_span_C {ϖ : O} (hϖ : Irreducible ϖ) {M : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      ¬ TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≤ Ideal.span {(PowerSeries.C ϖ : O⟦X⟧)} := by
  rw [charIdeal_eq_span_charGenerator hϖ hM, Ideal.span_singleton_le_iff_mem,
    muInvariant_eq_zero_iff_charGenerator_notMem_span_C hϖ]

/-- For a torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$ over a complete discrete valuation
ring $\mathcal{O}$, $\mu_{\mathcal{O}}(M) = 0$ if and only if its characteristic ideal is generated
by its characteristic polynomial `charPoly O M` alone. -/
theorem muInvariant_eq_zero_iff_charIdeal_eq_span_charPoly {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {(TauCeti.Iwasawa.charPoly O M : O⟦X⟧)} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨fun hμ ↦ ?_, fun hspan ↦ ?_⟩
  · rw [charIdeal_eq_span_charGenerator hϖ hM,
      charGenerator_eq_coe_charPoly_of_muInvariant_eq_zero ϖ hμ]
  · rw [muInvariant_eq_zero_iff_not_charIdeal_le_span_C hϖ hM, hspan,
      Ideal.span_singleton_le_iff_mem, ← TauCeti.Iwasawa.verticalPrime_asIdeal_eq_span hϖ]
    exact TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic TauCeti.Iwasawa.monic_charPoly

end CompleteDVR

end CharGeneratorAndVerticalPrime

/-! ### 2. Mod-$\varpi$ Finiteness, $\mathcal{O}$-Module Finiteness, and Torsion-Free Splitting -/

section NakayamaAndModuleSplitting

/-- Canonical $R$-linear projection $(M / a M) \to (M / b M) / a (M / b M)$ between iterated scalar
coinvariant quotients. -/
@[expose]
noncomputable def quotSMulTopIteratedProj {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (a b : R) :
    QuotSMulTop a M →ₗ[R] QuotSMulTop a (QuotSMulTop b M) :=
  QuotSMulTop.map a (Submodule.mkQ (b • (⊤ : Submodule R M)))

/-- The iterated scalar coinvariant projection `quotSMulTopIteratedProj a b` is surjective. -/
theorem quotSMulTopIteratedProj_surjective {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (a b : R) :
    Function.Surjective (quotSMulTopIteratedProj (M := M) a b) :=
  QuotSMulTop.map_surjective a (Submodule.mkQ_surjective _)

/-- The kernel of `quotSMulTopIteratedProj a b` on $M / a M$ is $b (M / a M)$. -/
theorem ker_quotSMulTopIteratedProj {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (a b : R) :
    LinearMap.ker (quotSMulTopIteratedProj (M := M) a b) =
      b • (⊤ : Submodule R (QuotSMulTop a M)) := by
  ext q
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change Submodule.Quotient.mk (Submodule.Quotient.mk m) = (0 : QuotSMulTop a (QuotSMulTop b M)) ↔
    (Submodule.Quotient.mk m : QuotSMulTop a M) ∈ b • (⊤ : Submodule R (QuotSMulTop a M))
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨q₁, _, hq₁⟩ ↦ ?_, fun ⟨q₂, _, hq₂⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      Submodule.mem_smul_pointwise_iff_exists] at hq₁
    obtain ⟨y, -, hy⟩ := hq₁
    refine ⟨Submodule.Quotient.mk (-y), trivial, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨-x, trivial, ?_⟩
    rw [smul_neg, smul_neg, ← eq_sub_iff_add_eq.mp hy]
    abel
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      Submodule.mem_smul_pointwise_iff_exists] at hq₂
    obtain ⟨x, -, hx⟩ := hq₂
    refine ⟨Submodule.Quotient.mk (-x), trivial, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨-y, trivial, ?_⟩
    rw [smul_neg, smul_neg, ← eq_sub_iff_add_eq.mp hx]
    abel

/-- Canonical $R$-linear isomorphism $(M / a M) / b (M / a M) \simeq_R (M / b M) / a (M / b M)$
commuting iterated scalar coinvariant quotients. -/
@[expose]
noncomputable def quotSMulTopCommEquiv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (a b : R) :
    QuotSMulTop b (QuotSMulTop a M) ≃ₗ[R] QuotSMulTop a (QuotSMulTop b M) :=
  (Submodule.quotEquivOfEq _ _ (ker_quotSMulTopIteratedProj (M := M) a b).symm) ≪≫ₗ
    (quotSMulTopIteratedProj (M := M) a b).quotKerEquivOfSurjective
      (quotSMulTopIteratedProj_surjective a b)

/-- Right-exactness of `QuotSMulTop.map x` on right-exact $R$-linear sequences
$A \to B \to C \to 0$. -/
theorem quotSMulTop_map_exact {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (x : R) {f : A →ₗ[R] B}
    {g : B →ₗ[R] C} (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (QuotSMulTop.map x f) (QuotSMulTop.map x g) := by
  let eA := Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x (⊤ : Submodule R A))
  let eB := Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x (⊤ : Submodule R B))
  let eC := Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x (⊤ : Submodule R C))
  have hex := Ideal.mapQSMulTop_exact (Ideal.span {x}) hfg hg
  have hcf := QuotSMulTop.map_comp_quotEquivOfEq x f
  have hcg := QuotSMulTop.map_comp_quotEquivOfEq x g
  intro qb
  obtain ⟨b₀, rfl⟩ := eB.surjective qb
  have h1 : QuotSMulTop.map x g (eB b₀) = eC ((Ideal.span {x}).mapQSMulTop g b₀) :=
    congr($hcg b₀)
  rw [h1, LinearEquiv.map_eq_zero_iff]
  refine ⟨fun hb₀ ↦ ?_, fun ⟨qa, hqa⟩ ↦ ?_⟩
  · obtain ⟨a₀, ha₀⟩ := (hex b₀).mp hb₀
    refine ⟨eA a₀, ?_⟩
    have h2 : QuotSMulTop.map x f (eA a₀) = eB ((Ideal.span {x}).mapQSMulTop f a₀) :=
      congr($hcf a₀)
    rw [h2, ha₀]
  · obtain ⟨a₀, rfl⟩ := eA.surjective qa
    have h2 : QuotSMulTop.map x f (eA a₀) = eB ((Ideal.span {x}).mapQSMulTop f a₀) :=
      congr($hcf a₀)
    rw [h2] at hqa
    exact (hex b₀).mpr ⟨a₀, eB.injective hqa⟩

private lemma finite_of_module_finite_of_isTorsion_dvr {O T : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] [AddCommGroup T] [Module O T]
    [Module.Finite O T] (htors : Module.IsTorsion O T) : Finite T := by
  obtain ⟨s, hs⟩ := ‹Module.Finite O T›
  have hall : ∀ x ∈ s, ∃ r : O, r ≠ 0 ∧ r • x ∈ (⊥ : Submodule O T) := by
    intro x _
    obtain ⟨⟨r, hr⟩, hrx⟩ := @htors x
    exact ⟨r, nonZeroDivisors.ne_zero hr, (Submodule.mem_bot O).mpr hrx⟩
  obtain ⟨c, hc0, hc⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem
    (⊥ : Submodule O T) s (v := id) hall
  have hann : ∀ t : T, c • t = 0 := by
    intro t
    have ht : t ∈ Submodule.span O (s : Set T) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy ↦ (Submodule.mem_bot O).mp (hc y hy)) (smul_zero c)
      (fun y z _ _ hy hz ↦ by rw [smul_add, hy, hz, add_zero])
      (fun a y _ hy ↦ by rw [smul_comm, hy, smul_zero]) ht
  have hbot : c • (⊤ : Submodule O T) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨t, -, rfl⟩
    exact (Submodule.mem_bot O).mpr (hann t)
  have : Module.Finite (O ⧸ Ideal.span {c}) (QuotSMulTop c T) :=
    Module.Finite.of_restrictScalars_finite O _ _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
  have hcard : Nat.card (O ⧸ Ideal.span {u * ϖ ^ m}) ≠ 0 := by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
      ← hϖ.maximalIdeal_eq, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
    exact pow_ne_zero m Nat.card_pos.ne'
  have : Finite (O ⧸ Ideal.span {u * ϖ ^ m}) := Nat.finite_of_card_ne_zero hcard
  have : Finite (QuotSMulTop (u * ϖ ^ m) T) :=
    Module.finite_of_finite (O ⧸ Ideal.span {u * ϖ ^ m})
  exact Finite.of_equiv _ (Submodule.quotEquivOfEqBot _ hbot).toEquiv

private lemma free_quotient_torsion_of_pid {O M : Type*} [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] [AddCommGroup M] [Module O M] [Module.Finite O M] :
    Module.Free O (M ⧸ Submodule.torsion O M) := by
  let Q := M ⧸ Submodule.torsion O M
  obtain ⟨s_fin, hs_fin⟩ := (inferInstance : Module.Finite O Q)
  refine Module.free_of_finite_type_torsion_free (s := fun x : s_fin ↦ (x : Q)) ?_
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hs_fin]

private noncomputable def splitFiniteFreeQuotientEquiv {O M : Type*} [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] [AddCommGroup M] [Module O M] [Module.Finite O M] :
    M ≃ₗ[O] Submodule.torsion O M × (Fin (Module.finrank O (M ⧸ Submodule.torsion O M)) → O) := by
  let T := Submodule.torsion O M
  let Q := M ⧸ T
  have : Module.Free O Q := free_quotient_torsion_of_pid
  let b : Module.Basis (Fin (Module.finrank O Q)) O Q := Module.finBasis O Q
  let liftGen : Fin (Module.finrank O Q) → M :=
    fun i ↦ Classical.choose (Submodule.mkQ_surjective T (b i))
  have hlift : ∀ i, T.mkQ (liftGen i) = b i :=
    fun i ↦ Classical.choose_spec (Submodule.mkQ_surjective T (b i))
  let sec : Q →ₗ[O] M := b.constr O liftGen
  have hsec : ∀ q : Q, T.mkQ (sec q) = q := by
    have hc : T.mkQ ∘ₗ sec = LinearMap.id := b.ext fun i ↦ by
      rw [LinearMap.comp_apply, b.constr_basis, hlift, LinearMap.id_apply]
    exact fun q ↦ congr($hc q)
  have hmemT : ∀ m : M, m - sec (T.mkQ m) ∈ T := fun m ↦
    (Submodule.Quotient.mk_eq_zero T).mp (by
      change T.mkQ (m - sec (T.mkQ m)) = 0
      rw [map_sub, hsec, sub_self])
  refine
    { toFun := fun m ↦ (⟨m - sec (T.mkQ m), hmemT m⟩, b.equivFun (T.mkQ m))
      invFun := fun p ↦ p.1.1 + sec (b.equivFun.symm p.2)
      map_add' := fun m₁ m₂ ↦ Prod.ext
        (Subtype.ext (by
          change (m₁ + m₂) - sec (T.mkQ (m₁ + m₂)) =
            (m₁ - sec (T.mkQ m₁)) + (m₂ - sec (T.mkQ m₂))
          rw [map_add, map_add]
          abel))
        (by
          change b.equivFun (T.mkQ (m₁ + m₂)) = b.equivFun (T.mkQ m₁) + b.equivFun (T.mkQ m₂)
          rw [map_add, map_add])
      map_smul' := fun r m ↦ Prod.ext
        (Subtype.ext (by
          change r • m - sec (T.mkQ (r • m)) = r • (m - sec (T.mkQ m))
          rw [map_smul, map_smul, smul_sub]))
        (by
          change b.equivFun (T.mkQ (r • m)) = r • b.equivFun (T.mkQ m)
          rw [map_smul, map_smul])
      left_inv := fun m ↦ by
        change (m - sec (T.mkQ m)) + sec (b.equivFun.symm (b.equivFun (T.mkQ m))) = m
        rw [b.equivFun.symm_apply_apply, sub_add_cancel]
      right_inv := fun p ↦ by
        have hmk0 : T.mkQ p.1.1 = 0 := (Submodule.Quotient.mk_eq_zero T).mpr p.1.2
        have hmk : T.mkQ (p.1.1 + sec (b.equivFun.symm p.2)) = b.equivFun.symm p.2 := by
          rw [map_add, hmk0, zero_add, hsec]
        exact Prod.ext
          (Subtype.ext (by
            change (p.1.1 + sec (b.equivFun.symm p.2)) -
              sec (T.mkQ (p.1.1 + sec (b.equivFun.symm p.2))) = p.1.1
            rw [hmk, add_sub_cancel_right]))
          (by
            change b.equivFun (T.mkQ (p.1.1 + sec (b.equivFun.symm p.2))) = p.2
            rw [hmk, b.equivFun.apply_symm_apply]) }

section CompleteFiniteResidue

variable {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
  [Module.Finite O⟦X⟧ M]

/-- **Six-way equivalence for $\mu_{\mathcal{O}}(M) = 0$ on torsion Iwasawa modules.** Over a
complete discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$ and finite residue field,
the following six conditions on a finitely generated torsion
$\mathcal{O}\llbracket X \rrbracket$-module $M$ are equivalent:
1. $\mu_{\mathcal{O}}(M) = 0$;
2. `charGenerator O ϖ M` does not lie in `Ideal.span {C ϖ}`;
3. `charIdeal O⟦X⟧ M` is not contained in `Ideal.span {C ϖ}`;
4. `charIdeal O⟦X⟧ M = Ideal.span {(charPoly O M : O⟦X⟧)}`;
5. `QuotSMulTop (C ϖ : O⟦X⟧) M` ($M / \varpi M$) is finite;
6. $M$ is finitely generated as an $\mathcal{O}$-module (`Module.Finite O M`). -/
theorem tfae_muInvariant_eq_zero_of_isTorsion {ϖ : O} (hϖ : Irreducible ϖ)
    (hM : Module.IsTorsion O⟦X⟧ M) :
    List.TFAE
      [TauCeti.Iwasawa.muInvariant O M = 0,
       charGenerator O ϖ M ∉ Ideal.span {(PowerSeries.C ϖ : O⟦X⟧)},
       ¬ TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≤ Ideal.span {(PowerSeries.C ϖ : O⟦X⟧)},
       TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {(TauCeti.Iwasawa.charPoly O M : O⟦X⟧)},
       Finite (QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M),
       Module.Finite O M] := by
  tfae_have 1 ↔ 2 := muInvariant_eq_zero_iff_charGenerator_notMem_span_C hϖ
  tfae_have 1 ↔ 3 := muInvariant_eq_zero_iff_not_charIdeal_le_span_C hϖ hM
  tfae_have 1 ↔ 4 := muInvariant_eq_zero_iff_charIdeal_eq_span_charPoly hM
  tfae_have 5 ↔ 1 := by
    rw [Iwasawa.finite_quotSMulTop_C_iff_isTorsion_and_muInvariant_eq_zero (M := M) hϖ]
    exact ⟨fun h ↦ h.2, fun hμ ↦ ⟨hM, hμ⟩⟩
  tfae_have 6 ↔ 5 := Iwasawa.module_finite_iff_finite_quotSMulTop_C (M := M) hϖ
  tfae_finish

/-- For a finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$,
$\mu_{\mathcal{O}}(M) = 0$ if and only if $M / \varpi M$ is finite. -/
theorem muInvariant_eq_zero_iff_finite_quotSMulTop_C {ϖ : O} (hϖ : Irreducible ϖ)
    (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔ Finite (QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M) :=
  (tfae_muInvariant_eq_zero_of_isTorsion (M := M) hϖ hM).out 1 5

/-- For a finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$,
$\mu_{\mathcal{O}}(M) = 0$ if and only if $M$ is finitely generated as an $\mathcal{O}$-module. -/
theorem muInvariant_eq_zero_iff_module_finite (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔ Module.Finite O M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact (tfae_muInvariant_eq_zero_of_isTorsion (M := M) hϖ hM).out 1 6

/-- When a finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$ satisfies
$\mu_{\mathcal{O}}(M) = 0$, its $\mathcal{O}$-torsion submodule `Submodule.torsion O M` is
finite. -/
theorem finite_torsion_base_of_muInvariant_eq_zero (hM : Module.IsTorsion O⟦X⟧ M)
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    Finite (Submodule.torsion O M) := by
  have : Module.Finite O M := (muInvariant_eq_zero_iff_module_finite (M := M) hM).mp hμ
  exact finite_of_module_finite_of_isTorsion_dvr Submodule.torsion_isTorsion

/-- **$\mathcal{O}$-module structure theorem for $\mu = 0$ torsion Iwasawa modules.** Over a
complete discrete valuation ring $\mathcal{O}$ with finite residue field, if $M$ is a finitely
generated torsion $\mathcal{O}\llbracket X \rrbracket$-module with $\mu_{\mathcal{O}}(M) = 0$, then
`Submodule.torsion O M` is finite and there exists an $\mathcal{O}$-linear isomorphism
$M \simeq_{\mathcal{O}} T_{\mathcal{O}}(M) \times \mathcal{O}^{\lambda_{\mathcal{O}}(M)}$. -/
theorem exists_linearEquiv_torsion_prod_fin_of_muInvariant_eq_zero (hM : Module.IsTorsion O⟦X⟧ M)
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    Finite (Submodule.torsion O M) ∧
      Nonempty (M ≃ₗ[O]
        Submodule.torsion O M × (Fin (TauCeti.Iwasawa.lambdaInvariant O M) → O)) := by
  have : Module.Finite O M := (muInvariant_eq_zero_iff_module_finite (M := M) hM).mp hμ
  have hfinT : Finite (Submodule.torsion O M) :=
    finite_torsion_base_of_muInvariant_eq_zero hM hμ
  let eSplit := splitFiniteFreeQuotientEquiv (O := O) (M := M)
  let K := FractionRing O
  have hsubT : Subsingleton (K ⊗[O] Submodule.torsion O M) := by
    rw [← TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct K]
    exact Submodule.torsion_isTorsion
  let _ : Unique (K ⊗[O] Submodule.torsion O M) := uniqueOfSubsingleton 0
  let d := Module.finrank O (M ⧸ Submodule.torsion O M)
  let eK : K ⊗[O] M ≃ₗ[K] K ⊗[O] (Fin d → O) :=
    eSplit.baseChange O K M _ ≪≫ₗ
      TensorProduct.prodRight O K K (Submodule.torsion O M) (Fin d → O) ≪≫ₗ
      LinearEquiv.uniqueProd
  have hd_eq : d = TauCeti.Iwasawa.lambdaInvariant O M := by
    have h1 : Module.finrank K (K ⊗[O] M) = TauCeti.Iwasawa.lambdaInvariant O M :=
      Iwasawa.finrank_tensorProduct_fractionRing_eq_lambdaInvariant hM hμ
    have h2 : Module.finrank K (K ⊗[O] M) = d := by
      rw [eK.finrank_eq, Module.finrank_baseChange, Module.finrank_fin_fun]
    exact h2.symm.trans h1
  refine ⟨hfinT, ⟨eSplit.trans (LinearEquiv.refl O (Submodule.torsion O M) |>.prodCongr ?_)⟩⟩
  exact LinearEquiv.piCongrLeft O (fun _ ↦ O) (finCongr hd_eq)

end CompleteFiniteResidue

section PadicSpecialization

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]

/-- Over $\mathbb{Z}_p\llbracket X \rrbracket$, a finitely generated torsion module $M$ satisfies
$\mu_{\mathbb{Z}_p}(M) = 0$ if and only if $M / p M$ is finite. -/
theorem muInvariant_padicInt_eq_zero_iff_finite_quotSMulTop_p (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ↔
      Finite (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) M) :=
  muInvariant_eq_zero_iff_finite_quotSMulTop_C PadicInt.irreducible_p hM

/-- Over $\mathbb{Z}_p\llbracket X \rrbracket$, a finitely generated torsion module $M$ satisfies
$\mu_{\mathbb{Z}_p}(M) = 0$ if and only if $M$ is finitely generated over $\mathbb{Z}_p$. -/
theorem muInvariant_padicInt_eq_zero_iff_module_finite (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ↔ Module.Finite ℤ_[p] M :=
  muInvariant_eq_zero_iff_module_finite hM

end PadicSpecialization

end NakayamaAndModuleSplitting

/-! ### 3. Inheritance of $\mu_{\mathcal{O}}(\cdot) = 0$ Across Exact Operations and Twists -/

section Inheritance

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Pseudo-isomorphism invariance of $\mu_{\mathcal{O}}(\cdot) = 0$.** -/
theorem muInvariant_eq_zero_iff_of_isPseudoIsomorphism {M N : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N] {f : M →ₗ[O⟦X⟧] N}
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔ TauCeti.Iwasawa.muInvariant O N = 0 := by
  rw [hf.muInvariant_eq]

/-- **Linear-equivalence invariance of $\mu_{\mathcal{O}}(\cdot) = 0$.** -/
theorem muInvariant_eq_zero_iff_of_linearEquiv {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [AddCommGroup N] [Module O⟦X⟧ N] (e : M ≃ₗ[O⟦X⟧] N) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔ TauCeti.Iwasawa.muInvariant O N = 0 := by
  rw [e.muInvariant_eq]

/-- Every pseudo-null $\mathcal{O}\llbracket X \rrbracket$-module has vanishing $\mu$-invariant. -/
theorem muInvariant_eq_zero_of_isPseudoNull {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant O M = 0 := by
  have hT : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (Submodule.torsion O⟦X⟧ M) :=
    hM.of_injective (Submodule.torsion O⟦X⟧ M).subtype (Submodule.torsion O⟦X⟧ M).injective_subtype
  rw [TauCeti.Iwasawa.muInvariant_def, hT.charDivisor_eq_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- Over a discrete valuation ring $\mathcal{O}$ with finite residue field, every finite
$\mathcal{O}\llbracket X \rrbracket$-module has vanishing $\mu$-invariant. -/
theorem muInvariant_eq_zero_of_finite [Finite (ResidueField O)] {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Finite M] : TauCeti.Iwasawa.muInvariant O M = 0 := by
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  exact muInvariant_eq_zero_of_isPseudoNull
    ((TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mpr inferInstance)

/-- **Short exact sequence equivalence for $\mu_{\mathcal{O}}(\cdot) = 0$.** In a short exact
sequence $0 \to M \to N \to P \to 0$ of finitely generated torsion
$\mathcal{O}\llbracket X \rrbracket$-modules, $\mu_{\mathcal{O}}(N) = 0$ if and only if
$\mu_{\mathcal{O}}(M) = 0$ and $\mu_{\mathcal{O}}(P) = 0$. -/
theorem muInvariant_eq_zero_iff_of_exact {M N P : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N] [AddCommGroup P] [Module O⟦X⟧ P]
    (hN : Module.IsTorsion O⟦X⟧ N) {f : M →ₗ[O⟦X⟧] N} {g : N →ₗ[O⟦X⟧] P}
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    TauCeti.Iwasawa.muInvariant O N = 0 ↔
      TauCeti.Iwasawa.muInvariant O M = 0 ∧ TauCeti.Iwasawa.muInvariant O P = 0 := by
  rw [TauCeti.Iwasawa.muInvariant_eq_add_of_exact hN hfg hf hg, Nat.add_eq_zero_iff]

/-- **Extension closure for $\mu = 0$ torsion modules.** If $0 \to M \to N \to P \to 0$ is exact
with $M$ and $P$ finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$-modules satisfying
$\mu_{\mathcal{O}}(M) = 0$ and $\mu_{\mathcal{O}}(P) = 0$, then $N$ is finitely generated torsion
with $\mu_{\mathcal{O}}(N) = 0$. -/
theorem isTorsion_and_muInvariant_eq_zero_of_exact {M N P : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N] [AddCommGroup P] [Module O⟦X⟧ P]
    [Module.Finite O⟦X⟧ P] {f : M →ₗ[O⟦X⟧] N} {g : N →ₗ[O⟦X⟧] P}
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hM : Module.IsTorsion O⟦X⟧ M) (hP : Module.IsTorsion O⟦X⟧ P)
    (hμM : TauCeti.Iwasawa.muInvariant O M = 0) (hμP : TauCeti.Iwasawa.muInvariant O P = 0) :
    Module.Finite O⟦X⟧ N ∧ Module.IsTorsion O⟦X⟧ N ∧ TauCeti.Iwasawa.muInvariant O N = 0 := by
  have hfinN : Module.Finite O⟦X⟧ N := Module.Finite.of_exact hfg hg
  have htorsN : Module.IsTorsion O⟦X⟧ N := by
    intro y
    obtain ⟨a, ha⟩ := @hP (g y)
    have hmem : a • y ∈ LinearMap.range f := by
      rw [← hfg.linearMap_ker_eq, LinearMap.mem_ker, Submonoid.smul_def, map_smul,
        ← Submonoid.smul_def, ha]
    obtain ⟨x, hx⟩ := hmem
    obtain ⟨b, hb⟩ := @hM x
    refine ⟨b * a, ?_⟩
    rw [mul_smul, ← hx, Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hb, map_zero]
  exact ⟨hfinN, htorsN, (muInvariant_eq_zero_iff_of_exact htorsN hfg hf hg).mpr ⟨hμM, hμP⟩⟩

/-- **Monotonicity of $\mu_{\mathcal{O}}$ along $\mathcal{O}\llbracket X \rrbracket$-linear
injections.** If $f \colon M \to N$ is injective and $N$ is finitely generated over
$\mathcal{O}\llbracket X \rrbracket$ (not necessarily torsion), then
$\mu_{\mathcal{O}}(M) \le \mu_{\mathcal{O}}(N)$. -/
theorem muInvariant_le_of_injective {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N] {f : M →ₗ[O⟦X⟧] N}
    (hf : Function.Injective f) :
    TauCeti.Iwasawa.muInvariant O M ≤ TauCeti.Iwasawa.muInvariant O N := by
  let TN := Submodule.torsion O⟦X⟧ N
  have : Module.Finite O⟦X⟧ TN := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian TN)
  let fT : Submodule.torsion O⟦X⟧ M →ₗ[O⟦X⟧] TN := f.restrict f.le_comap_torsion
  have hfT_inj : Function.Injective fT := fun x y hxy ↦ Subtype.ext (hf congr(($hxy : N)))
  have hadd := TauCeti.Iwasawa.muInvariant_eq_add_of_exact
    (Submodule.torsion_isTorsion (R := O⟦X⟧) (M := N))
    (LinearMap.exact_map_mkQ_range fT) hfT_inj (LinearMap.range fT).mkQ_surjective
  rw [← muInvariant_torsion O M, ← muInvariant_torsion O N, hadd]
  exact Nat.le_add_right _ _

/-- If $f \colon M \to N$ is an injective $\mathcal{O}\llbracket X \rrbracket$-linear map into a
finitely generated module $N$ with $\mu_{\mathcal{O}}(N) = 0$, then $\mu_{\mathcal{O}}(M) = 0$. -/
theorem muInvariant_eq_zero_of_injective {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N] {f : M →ₗ[O⟦X⟧] N}
    (hf : Function.Injective f) (hμ : TauCeti.Iwasawa.muInvariant O N = 0) :
    TauCeti.Iwasawa.muInvariant O M = 0 :=
  Nat.eq_zero_of_le_zero ((muInvariant_le_of_injective hf).trans_eq hμ)

/-- Every $\mathcal{O}\llbracket X \rrbracket$-submodule $S \le M$ of a finitely generated module
$M$ with $\mu_{\mathcal{O}}(M) = 0$ satisfies $\mu_{\mathcal{O}}(S) = 0$. -/
theorem muInvariant_submodule_eq_zero {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (S : Submodule O⟦X⟧ M) (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    TauCeti.Iwasawa.muInvariant O S = 0 :=
  muInvariant_eq_zero_of_injective S.injective_subtype hμ

/-- **Surjective quotient inheritance for torsion modules.** If $g \colon N \to P$ is surjective and
$N$ is finitely generated torsion with $\mu_{\mathcal{O}}(N) = 0$, then
$\mu_{\mathcal{O}}(P) = 0$. -/
theorem muInvariant_quotient_eq_zero_of_surjective {N P : Type*} [AddCommGroup N] [Module O⟦X⟧ N]
    [Module.Finite O⟦X⟧ N] [AddCommGroup P] [Module O⟦X⟧ P] (hN : Module.IsTorsion O⟦X⟧ N)
    {g : N →ₗ[O⟦X⟧] P} (hg : Function.Surjective g) (hμ : TauCeti.Iwasawa.muInvariant O N = 0) :
    TauCeti.Iwasawa.muInvariant O P = 0 :=
  ((muInvariant_eq_zero_iff_of_exact hN (LinearMap.exact_subtype_ker_map g)
    (LinearMap.ker g).injective_subtype hg).mp hμ).2

/-- For any submodule $S \le N$ of a finitely generated torsion
$\mathcal{O}\llbracket X \rrbracket$-module $N$ with $\mu_{\mathcal{O}}(N) = 0$, the quotient
$N / S$ satisfies $\mu_{\mathcal{O}}(N / S) = 0$. -/
theorem muInvariant_quotient_submodule_eq_zero {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N]
    [Module.Finite O⟦X⟧ N] (hN : Module.IsTorsion O⟦X⟧ N) (S : Submodule O⟦X⟧ N)
    (hμ : TauCeti.Iwasawa.muInvariant O N = 0) :
    TauCeti.Iwasawa.muInvariant O (N ⧸ S) = 0 :=
  muInvariant_quotient_eq_zero_of_surjective hN S.mkQ_surjective hμ

/-- **Binary product equivalence for $\mu_{\mathcal{O}}(\cdot) = 0$.** -/
theorem muInvariant_prod_eq_zero_iff {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N] :
    TauCeti.Iwasawa.muInvariant O (M × N) = 0 ↔
      TauCeti.Iwasawa.muInvariant O M = 0 ∧ TauCeti.Iwasawa.muInvariant O N = 0 := by
  rw [TauCeti.Iwasawa.muInvariant_prod, Nat.add_eq_zero_iff]

/-- **Finite product equivalence for $\mu_{\mathcal{O}}(\cdot) = 0$.** -/
theorem muInvariant_pi_eq_zero_iff {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module O⟦X⟧ (M i)] [∀ i, Module.Finite O⟦X⟧ (M i)] :
    TauCeti.Iwasawa.muInvariant O (∀ i, M i) = 0 ↔
      ∀ i, TauCeti.Iwasawa.muInvariant O (M i) = 0 := by
  let _ := Fintype.ofFinite ι
  rw [TauCeti.Iwasawa.muInvariant_pi, Finset.sum_eq_zero_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- **Finite direct-sum additivity for $\mu_{\mathcal{O}}$.** -/
theorem muInvariant_directSum {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module O⟦X⟧ (M i)] [∀ i, Module.Finite O⟦X⟧ (M i)] :
    TauCeti.Iwasawa.muInvariant O (⨁ i, M i) = ∑ i, TauCeti.Iwasawa.muInvariant O (M i) := by
  classical
  rw [(DirectSum.linearEquivFunOnFintype O⟦X⟧ ι M).muInvariant_eq, TauCeti.Iwasawa.muInvariant_pi]

/-- A finite direct sum $\bigoplus_{i \in \iota} M_i$ of finitely generated
$\mathcal{O}\llbracket X \rrbracket$-modules has $\mu_{\mathcal{O}} = 0$ if and only if each
summand $M_i$ has $\mu_{\mathcal{O}}(M_i) = 0$. -/
theorem muInvariant_directSum_eq_zero_iff {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module O⟦X⟧ (M i)] [∀ i, Module.Finite O⟦X⟧ (M i)] :
    TauCeti.Iwasawa.muInvariant O (⨁ i, M i) = 0 ↔
      ∀ i, TauCeti.Iwasawa.muInvariant O (M i) = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  rw [(DirectSum.linearEquivFunOnFintype O⟦X⟧ ι M).muInvariant_eq, muInvariant_pi_eq_zero_iff]

/-- **Contragredient invariance of $\mu_{\mathcal{O}}(\cdot) = 0$.** -/
theorem muInvariant_contragredient_eq_zero_iff (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.muInvariant O (Iwasawa.Contragredient O M) = 0 ↔
      TauCeti.Iwasawa.muInvariant O M = 0 := by
  rw [Iwasawa.muInvariant_contragredient]

/-- Contragredient twisting preserves the joint torsion-and-$\mu = 0$ condition on
$\mathcal{O}\llbracket X \rrbracket$-modules. -/
theorem isTorsion_and_muInvariant_contragredient_eq_zero_iff (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] :
    (Module.IsTorsion O⟦X⟧ (Iwasawa.Contragredient O M) ∧
      TauCeti.Iwasawa.muInvariant O (Iwasawa.Contragredient O M) = 0) ↔
      (Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0) := by
  rw [Iwasawa.isTorsion_contragredient_iff, muInvariant_contragredient_eq_zero_iff]

/-- **Concrete mixed $\mathbb{Z}_p\llbracket X \rrbracket$ witness for $\mu = 0$ and
$\mathcal{O}$-splitting.** For every prime $p$, the mixed torsion module
$M_0 = (\mathbb{Z}_p\llbracket X \rrbracket / (X - p)) \times
(\mathbb{Z}_p\llbracket X \rrbracket / (p, X))$ has $\mu_{\mathbb{Z}_p}(M_0) = 0$,
`charGenerator ℤ_[p] p M₀ ∉ Ideal.span {C p}`, finite $\mathbb{Z}_p$-torsion submodule, and an
explicit splitting $M_0 \simeq_{\mathbb{Z}_p} T_{\mathbb{Z}_p}(M_0) \times \mathbb{Z}_p$. -/
theorem padicInt_linear_and_pseudoNull_mu_zero (p : ℕ) [Fact p.Prime] :
    let L := ℤ_[p]⟦X⟧ ⧸
      Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}
    let Q := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧), (PowerSeries.X : ℤ_[p]⟦X⟧)}
    TauCeti.Iwasawa.muInvariant ℤ_[p] (L × Q) = 0 ∧
      charGenerator ℤ_[p] (p : ℤ_[p]) (L × Q) ∉
        Ideal.span {(PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)} ∧
      Module.Finite ℤ_[p] (L × Q) ∧
      Finite (Submodule.torsion ℤ_[p] (L × Q)) ∧
      Nonempty ((L × Q) ≃ₗ[ℤ_[p]] Submodule.torsion ℤ_[p] (L × Q) × (Fin 1 → ℤ_[p])) := by
  intro L Q
  obtain ⟨_, _, _, htorsL, hμL, hlamL, _⟩ := Iwasawa.padicInt_quotient_X_sub_p_mu_zero_witness p
  have hspanQ : Ideal.span {(p : ℤ_[p]⟦X⟧), (PowerSeries.X : ℤ_[p]⟦X⟧)} =
      Ideal.span {PowerSeries.C (p : ℤ_[p]), (PowerSeries.X : ℤ_[p]⟦X⟧)} := by
    simp [map_natCast]
  have hpnQ : TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ Q := by
    rw [TauCeti.Iwasawa.isPseudoNull_quotient_iff, hspanQ]
    intro 𝔮 h𝔮
    exact PadicInt.one_lt_height_of_C_p_mem_of_X_mem
      (h𝔮 (Ideal.subset_span (by simp))) (h𝔮 (Ideal.subset_span (by simp)))
  have hμQ : TauCeti.Iwasawa.muInvariant ℤ_[p] Q = 0 := muInvariant_eq_zero_of_isPseudoNull hpnQ
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[p] (L × Q) = 0 :=
    muInvariant_prod_eq_zero_iff.mpr ⟨hμL, hμQ⟩
  have hgen : charGenerator ℤ_[p] (p : ℤ_[p]) (L × Q) ∉
      Ideal.span {(PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)} :=
    (muInvariant_eq_zero_iff_charGenerator_notMem_span_C (PadicInt.irreducible_p (p := p))).mp hμ
  have htorsQ : Module.IsTorsion ℤ_[p]⟦X⟧ Q := hpnQ.isTorsion
  have htors : Module.IsTorsion ℤ_[p]⟦X⟧ (L × Q) := fun pq ↦ by
    obtain ⟨a, ha⟩ := @htorsL pq.1
    obtain ⟨b, hb⟩ := @htorsQ pq.2
    exact ⟨b * a, Prod.ext
      (by
        change (b * a) • pq.1 = 0
        rw [mul_smul, ha, smul_zero])
      (by
        change (b * a) • pq.2 = 0
        rw [mul_comm, mul_smul, hb, smul_zero])⟩
  have hfinO : Module.Finite ℤ_[p] (L × Q) :=
    (muInvariant_padicInt_eq_zero_iff_module_finite htors).mp hμ
  obtain ⟨hfinT, ⟨eSplit⟩⟩ := exists_linearEquiv_torsion_prod_fin_of_muInvariant_eq_zero htors hμ
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (L × Q) = 1 := by
    rw [TauCeti.Iwasawa.lambdaInvariant_prod, hlamL, hpnQ.lambdaInvariant_eq_zero, add_zero]
  refine ⟨hμ, hgen, hfinO, hfinT, ?_⟩
  exact ⟨eSplit.trans (LinearEquiv.refl ℤ_[p] _ |>.prodCongr
    (LinearEquiv.piCongrLeft ℤ_[p] (fun _ ↦ ℤ_[p]) (finCongr hlam)))⟩

end Inheritance

end PaperLib.Iwasawa.PlusShaGrowth.MuBase
