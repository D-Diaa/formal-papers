/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length

import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic.Ring

/-!
# Klingen–Eisenstein Congruences, Boundary Constant Terms, and Hida–Wiles Duality

This module formalizes the algebraic theory of integral $q$-expansion reduction, Klingen boundary
constant-term exact sequences, Urban's constant-term divisibility bound for Klingen–Eisenstein
congruence ideals, perfect integral $q$-expansion Hida–Wiles duality, congruence module
isomorphisms, and explicit genus-two modular realizations over arbitrary commutative rings
(including $\mathbb{Z}$ and $\mathbb{Z}_p$), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `SiegelFourierIndex`, `SiegelFourierIndex.quadDisc`, `SiegelFourierIndex.klingenEmbed`,
  `SiegelFourierIndex.stdPosDefIndex`, `SiegelFourierIndex.diagPosDefIndex`: genus-two
  half-integral dual lattice indices $(n, r, m) \in \mathbb{Z}^3$, binary discriminant
  $4nm - r^2$, Klingen boundary ray embedding $n \mapsto (n, 0, 0)$, and normalizing
  positive-definite indices $(1, 1, 1)$ and $(1, 0, 1)$.
* `fourierEval`, `klingenPhiOne`, `siegelPhiZero`, `cuspSubmodule`: $\mathcal{O}$-linear Fourier
  coefficient evaluation, algebraic Klingen constant-term operator $\Phi_1$, Siegel genus-zero
  constant term $\Phi_0$, and cusp submodule $S = M \cap \ker \Phi_1$.
* `fourierReduce`, `coeffModSubmodule`: post-composition Fourier reduction modulo an ideal
  $I \trianglelefteq \mathcal{O}$ and coefficientwise congruence submodule.
* `KlingenBoundaryCarrier`, `KlingenBoundaryCarrier.cuspMod`,
  `KlingenBoundaryCarrier.constTermFactor`, `KlingenBoundaryCarrier.cuspAnnihilator`,
  `KlingenBoundaryCarrier.congruenceIdeal`: Hecke-equivariant Klingen boundary data, cuspidal
  Hecke annihilator $\mathrm{ann}_{\mathbb{T}}(S)$, and cuspidal congruence ideal
  $\eta_{\mathrm{Kl}} = \lambda_{\mathrm{Kl}}(\mathrm{ann}_{\mathbb{T}}(S))$.
* `KlingenBoundaryCarrier.hidaWilesDualMap`, `KlingenBoundaryCarrier.hidaWilesPairing`:
  Hida–Wiles integral $q$-expansion duality map and $\mathcal{O}$-bilinear pairing
  $\langle t, F \rangle = a_{T_0}(t \cdot F)$ on $\mathbb{T}_{\mathrm{cusp}} \times S$.
* `KlingenHeckeAlg`, `modelQExp`, `modelKlingenCarrier`, `modelCuspForm`, `intKlingenCarrier`,
  `padicIntKlingenCarrier`: explicit rank-two fusion Hecke algebra
  $\mathcal{O}[\tau]/(\tau^2 - \eta_0 \tau)$ and concrete genus-two integral $q$-expansion
  realizations over $\mathcal{O}$, $\mathbb{Z}$, and $\mathbb{Z}_p$.

## Main results

* `ext_qExpansion_of_mem`, `klingenConstantTermQuotEquiv`: Faltings–Chai integral $q$-expansion
  multiplicity-one principle and boundary quotient isomorphism
  $M / S \simeq_{\mathcal{O}} \Phi_1(M)$.
* `fourierReduce_eq_iff_forall_sub_mem`, `smul_top_eq_ker_fourierReduce_of_fg`,
  `fourierReduce_klingenPhiOne`, `quotientMk_siegelPhiZero`: exactness of Fourier reduction modulo
  $I$ (including equality with $I \cdot (\Lambda \to \mathcal{O})$ for finitely generated ideals)
  and compatibility with $\Phi_1$ and $\Phi_0$.
* `KlingenBoundaryCarrier.constTermFactor_mem_of_cusp_congruence`,
  `KlingenBoundaryCarrier.exists_cusp_congruence_of_mem_congruenceIdeal`,
  `KlingenBoundaryCarrier.congruenceIdeal_le_span_constTermFactor`,
  `KlingenBoundaryCarrier.length_quotient_span_le_congruenceIdeal`,
  `KlingenBoundaryCarrier.nontrivial_quotient_congruenceIdeal_of_not_isUnit`: Urban's
  constant-term divisibility bound, cuspidal realization of every element of $\eta_{\mathrm{Kl}}$,
  ideal inclusion $\eta_{\mathrm{Kl}} \le (\eta_0)$, and module-length lower bound
  $\mathrm{length}_{\mathcal{O}}(\mathcal{O}/(\eta_0)) \le
  \mathrm{length}_{\mathcal{O}}(\mathcal{O}/\eta_{\mathrm{Kl}})$.
* `KlingenBoundaryCarrier.hidaWilesPairing_mul_eq_smul`,
  `KlingenBoundaryCarrier.ker_sup_annihilator_sup_ideal_ne_top_iff`,
  `KlingenBoundaryCarrier.exists_normalized_mod_maximal_cusp_eigenform_iff`,
  `KlingenBoundaryCarrier.exists_nontrivial_mod_prime_pow_cusp_eigenform_iff`,
  `KlingenBoundaryCarrier.congruenceModuleQuotEquiv`,
  `KlingenBoundaryCarrier.congruenceHeckeQuotEquiv`: Hecke self-adjointness, Hida–Wiles congruence
  criteria modulo maximal ideals and prime powers $(\varpi^r)$, and explicit congruence module
  isomorphisms.
* `congruenceIdeal_modelKlingenCarrier`, `congruenceIdeal_intKlingenCarrier`,
  `congruenceIdeal_padicIntKlingenCarrier`, `congruenceIdeal_eq_top_of_isUnit`: exact equality
  $\eta_{\mathrm{Kl}} = (\eta_0)$ on the rank-two modular realization and sharpness collapse when
  $\eta_0 \in \mathcal{O}^\times$.

## References

* H. Klingen, *Zum Darstellungssatz für Siegelsche Modulformen* (1967), Mathematische Zeitschrift
  102, 30–43, doi:10.1007/BF01110992, MR0219476, Zbl 0149.29901.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties* (1990), Ergebnisse der
  Mathematik und ihrer Grenzgebiete (3), Vol. 22, Springer-Verlag, Berlin, Chapter V,
  doi:10.1007/978-3-662-02632-8, ISBN 978-3-662-02632-8, MR1083353, Zbl 0744.14031.
* E. Urban, *Selmer groups and the Eisenstein-Klingen ideal* (2001), Duke Mathematical Journal
  106(3), 485–525, doi:10.1215/S0012-7094-01-10633-9, MR1813235, Zbl 1036.11026.
* E. Urban, *Groupes de Selmer et fonctions $L$ $p$-adiques pour les représentations modulaires
  adjointes* (2006), Astérisque 302, 151–226, MR2234275, Zbl 1121.11044.

## Tags

Siegel modular forms, Klingen Eisenstein series, congruence ideal, q-expansion principle,
Hida-Wiles duality, GSp(4)
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenEisensteinCongruence

open scoped Pointwise

/-! ### 1. Integral `q`-Expansion Principle, Reduction Modulo `I`, and Boundary Exactness -/

/-- Genus-two half-integral dual lattice index `(n, r, m) ∈ ℤ³` representing the symmetric matrix
`((n, r/2), (r/2, m))`. -/
@[ext]
structure SiegelFourierIndex where
  /-- Upper-left diagonal Fourier entry `n`. -/
  n : ℤ
  /-- Off-diagonal doubled Fourier entry `r`. -/
  r : ℤ
  /-- Lower-right diagonal Fourier entry `m`. -/
  m : ℤ
  deriving DecidableEq

/-- Binary quadratic discriminant `4 n m - r²` of a genus-two half-integral index `(n, r, m)`. -/
@[expose]
def SiegelFourierIndex.quadDisc (T : SiegelFourierIndex) : ℤ :=
  4 * T.n * T.m - T.r ^ 2

/-- Klingen boundary ray embedding `n ↦ (n, 0, 0)` into the genus-two Fourier index lattice. -/
@[expose]
def SiegelFourierIndex.klingenEmbed (n : ℕ) : SiegelFourierIndex :=
  ⟨(n : ℤ), 0, 0⟩

/-- Standard positive-definite Fourier index `T₀ = (1, 1, 1)` of discriminant `3`. -/
@[expose]
def SiegelFourierIndex.stdPosDefIndex : SiegelFourierIndex :=
  ⟨1, 1, 1⟩

/-- Diagonal positive-definite Fourier index `T₀ = (1, 0, 1)` of discriminant `4`. -/
@[expose]
def SiegelFourierIndex.diagPosDefIndex : SiegelFourierIndex :=
  ⟨1, 0, 1⟩

/-- Every Klingen boundary index `(n, 0, 0)` is degenerate (`quadDisc = 0`), whereas `(1, 1, 1)` and
`(1, 0, 1)` have positive discriminants `3` and `4` and are disjoint from the Klingen ray. -/
theorem SiegelFourierIndex.quadDisc_klingenEmbed_and_posDef (n : ℕ) :
    (SiegelFourierIndex.klingenEmbed n).quadDisc = 0 ∧
      SiegelFourierIndex.stdPosDefIndex.quadDisc = 3 ∧
      SiegelFourierIndex.diagPosDefIndex.quadDisc = 4 ∧
      SiegelFourierIndex.klingenEmbed n ≠ SiegelFourierIndex.stdPosDefIndex := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp [SiegelFourierIndex.quadDisc, SiegelFourierIndex.klingenEmbed]
  · intro h
    have hm : (0 : ℤ) = 1 := congrArg SiegelFourierIndex.m h
    omega

section QExpansionAndReduction

variable {𝒪 Λ : Type*} [CommRing 𝒪]

/-- `𝒪`-linear evaluation of an integral `q`-expansion `F : Λ → 𝒪` at a Fourier index `T : Λ`. -/
@[expose]
def fourierEval (T : Λ) : (Λ → 𝒪) →ₗ[𝒪] 𝒪 where
  toFun F := F T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem fourierEval_apply (T : Λ) (F : Λ → 𝒪) :
    fourierEval (𝒪 := 𝒪) T F = F T := rfl

/-- Algebraic Klingen constant-term operator `Φ₁ : (Λ → 𝒪) →ₗ[𝒪] (ℕ → 𝒪)` restricting a
`q`-expansion along a distinguished boundary ray `ι₁ : ℕ → Λ`. -/
@[expose]
def klingenPhiOne (ι₁ : ℕ → Λ) : (Λ → 𝒪) →ₗ[𝒪] (ℕ → 𝒪) where
  toFun F n := F (ι₁ n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem klingenPhiOne_apply (ι₁ : ℕ → Λ) (F : Λ → 𝒪) (n : ℕ) :
    klingenPhiOne (𝒪 := 𝒪) ι₁ F n = F (ι₁ n) := rfl

/-- Genus-zero Siegel constant-term functional `Φ₀ : (Λ → 𝒪) →ₗ[𝒪] 𝒪` evaluating at the zero cusp
`0_Λ = ι₁(0)`, factoring through `klingenPhiOne`. -/
@[expose]
def siegelPhiZero (ι₁ : ℕ → Λ) : (Λ → 𝒪) →ₗ[𝒪] 𝒪 :=
  (fourierEval 0).comp (klingenPhiOne ι₁)

@[simp]
theorem siegelPhiZero_apply (ι₁ : ℕ → Λ) (F : Λ → 𝒪) :
    siegelPhiZero (𝒪 := 𝒪) ι₁ F = F (ι₁ 0) := rfl

/-- Cusp submodule `S = M ⊓ ker Φ₁` inside an `𝒪`-submodule `M ≤ (Λ → 𝒪)` of integral
`q`-expansions. -/
@[expose]
def cuspSubmodule (ι₁ : ℕ → Λ) (M : Submodule 𝒪 (Λ → 𝒪)) : Submodule 𝒪 (Λ → 𝒪) :=
  M ⊓ LinearMap.ker (klingenPhiOne ι₁)

theorem mem_cuspSubmodule_iff (ι₁ : ℕ → Λ) (M : Submodule 𝒪 (Λ → 𝒪)) (F : Λ → 𝒪) :
    F ∈ cuspSubmodule ι₁ M ↔ F ∈ M ∧ ∀ n : ℕ, F (ι₁ n) = 0 := by
  simp [cuspSubmodule, LinearMap.mem_ker, funext_iff]

/-- Faltings–Chai integral `q`-expansion multiplicity-one principle and Klingen constant-term
difference criterion on `M ≤ (Λ → 𝒪)`. -/
theorem ext_qExpansion_of_mem {M : Submodule 𝒪 (Λ → 𝒪)} (F G : M) :
    ((∀ T : Λ, (F : Λ → 𝒪) T = (G : Λ → 𝒪) T) ↔ F = G) ∧
      (∀ ι₁ : ℕ → Λ,
        (F : Λ → 𝒪) - (G : Λ → 𝒪) ∈ cuspSubmodule ι₁ M ↔
          klingenPhiOne ι₁ (F : Λ → 𝒪) = klingenPhiOne ι₁ (G : Λ → 𝒪)) := by
  refine ⟨⟨fun h ↦ Subtype.ext (funext h), fun h T ↦ by rw [h]⟩, fun ι₁ ↦ ?_⟩
  rw [mem_cuspSubmodule_iff]
  refine ⟨fun h ↦ funext fun n ↦ sub_eq_zero.mp (h.2 n), fun h ↦ ⟨M.sub_mem F.2 G.2, fun n ↦ ?_⟩⟩
  have hn := congrFun h n
  simp only [klingenPhiOne_apply] at hn
  exact sub_eq_zero.mpr hn

/-- Canonical `𝒪`-linear isomorphism `M ⧸ ker(Φ₁|_M) ≃ₗ[𝒪] range(Φ₁|_M)` expressing the exact
boundary constant-term sequence `0 → S → M → Φ₁(M) → 0`. -/
noncomputable def klingenConstantTermQuotEquiv (ι₁ : ℕ → Λ) (M : Submodule 𝒪 (Λ → 𝒪)) :
    (M ⧸ LinearMap.ker ((klingenPhiOne ι₁).domRestrict M)) ≃ₗ[𝒪]
      LinearMap.range ((klingenPhiOne ι₁).domRestrict M) :=
  ((klingenPhiOne ι₁).domRestrict M).quotKerEquivRange

/-- Post-composition base-change Fourier reduction map `red_I : (Λ → 𝒪) →ₗ[𝒪] (Λ → 𝒪 ⧸ I)` modulo an
ideal `I ◁ 𝒪`. -/
@[expose]
def fourierReduce (I : Ideal 𝒪) : (Λ → 𝒪) →ₗ[𝒪] (Λ → 𝒪 ⧸ I) where
  toFun F T := Ideal.Quotient.mk I (F T)
  map_add' F G := funext fun T ↦ map_add (Ideal.Quotient.mk I) (F T) (G T)
  map_smul' c F := funext fun T ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
    rfl

@[simp]
theorem fourierReduce_apply (I : Ideal 𝒪) (F : Λ → 𝒪) (T : Λ) :
    fourierReduce (Λ := Λ) I F T = Ideal.Quotient.mk I (F T) := rfl

/-- Submodule of `q`-expansions in `Λ → 𝒪` whose Fourier coefficients all lie in `I ◁ 𝒪`. -/
@[expose]
def coeffModSubmodule (Λ : Type*) (I : Ideal 𝒪) : Submodule 𝒪 (Λ → 𝒪) :=
  LinearMap.ker (fourierReduce (Λ := Λ) I)

/-- Exactness of Fourier reduction modulo `I`: `red_I(F) = red_I(G)` if and only if every Fourier
coefficient of `F - G` belongs to `I` (equivalently `F - G ∈ coeffModSubmodule Λ I`). -/
theorem fourierReduce_eq_iff_forall_sub_mem (I : Ideal 𝒪) (F G : Λ → 𝒪) :
    (fourierReduce I F = fourierReduce I G ↔ ∀ T : Λ, F T - G T ∈ I) ∧
      (fourierReduce I F = fourierReduce I G ↔ F - G ∈ coeffModSubmodule Λ I) := by
  refine ⟨?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub, funext_iff]
    exact ⟨fun h T ↦ Ideal.Quotient.eq_zero_iff_mem.mp (h T),
      fun h T ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (h T)⟩
  · rw [coeffModSubmodule, LinearMap.mem_ker, map_sub, sub_eq_zero]

private lemma mem_span_finset_smul_top (s : Finset 𝒪) :
    ∀ F : Λ → 𝒪, (∀ T : Λ, F T ∈ Ideal.span (s : Set 𝒪)) →
      F ∈ Ideal.span (s : Set 𝒪) • (⊤ : Submodule 𝒪 (Λ → 𝒪)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro F hF
    have hzero : F = 0 := by
      ext T
      simpa using hF T
    rw [hzero]
    exact zero_mem _
  | insert a s _ ih =>
    intro F hF
    have hsplit : ∀ T : Λ, ∃ q r : 𝒪, r ∈ Ideal.span (s : Set 𝒪) ∧ a * q + r = F T := by
      intro T
      have hT := hF T
      rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union, Submodule.mem_sup] at hT
      obtain ⟨u, hu, r, hr, hur⟩ := hT
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hu
      exact ⟨q, r, hr, by rw [mul_comm]; exact hur⟩
    choose q r hr hqr using hsplit
    have hF_eq : F = a • q + r := by
      ext T
      exact (hqr T).symm
    rw [hF_eq]
    have ha_mem : a ∈ Ideal.span (↑(insert a s) : Set 𝒪) :=
      Ideal.subset_span (Finset.mem_insert_self a s)
    have hs_le : Ideal.span (s : Set 𝒪) ≤ Ideal.span (↑(insert a s) : Set 𝒪) :=
      Ideal.span_mono (Finset.subset_insert a s)
    have hq_mem : a • q ∈ Ideal.span (↑(insert a s) : Set 𝒪) • (⊤ : Submodule 𝒪 (Λ → 𝒪)) :=
      Submodule.smul_mem_smul ha_mem Submodule.mem_top
    have hr_mem : r ∈ Ideal.span (↑(insert a s) : Set 𝒪) • (⊤ : Submodule 𝒪 (Λ → 𝒪)) :=
      Submodule.smul_mono_left hs_le (ih r hr)
    exact add_mem hq_mem hr_mem

/-- For every finitely generated ideal `I ◁ 𝒪` (in particular any principal ideal or any ideal over
a Noetherian ring), the submodule `I • ⊤ ≤ (Λ → 𝒪)` coincides with `ker(red_I)`. -/
theorem smul_top_eq_ker_fourierReduce_of_fg {I : Ideal 𝒪} (hI : I.FG) :
    I • (⊤ : Submodule 𝒪 (Λ → 𝒪)) = LinearMap.ker (fourierReduce (Λ := Λ) I) := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr F _
    rw [LinearMap.mem_ker]
    ext T
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right (F T) hr)]
  · obtain ⟨s, hs⟩ := hI
    intro F hF
    rw [LinearMap.mem_ker, funext_iff] at hF
    rw [← hs]
    exact mem_span_finset_smul_top s F fun T ↦ by
      rw [hs]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hF T)

/-- Compatibility of mod-`I` Fourier reduction with the Klingen boundary constant-term map `Φ₁`. -/
theorem fourierReduce_klingenPhiOne (ι₁ : ℕ → Λ) (I : Ideal 𝒪) (F : Λ → 𝒪) :
    fourierReduce I (klingenPhiOne ι₁ F) = klingenPhiOne ι₁ (fourierReduce I F) :=
  rfl

/-- Compatibility of mod-`I` Fourier reduction with the genus-zero Siegel constant term `Φ₀`. -/
theorem quotientMk_siegelPhiZero (ι₁ : ℕ → Λ) (I : Ideal 𝒪) (F : Λ → 𝒪) :
    Ideal.Quotient.mk I (siegelPhiZero ι₁ F) = siegelPhiZero ι₁ (fourierReduce I F) :=
  rfl

end QExpansionAndReduction

/-! ### 2. Hecke-Equivariant Klingen Splitting and Urban's Constant-Term Congruence Ideal Bound -/

/-- Hecke-equivariant Klingen boundary carrier attaching an integral `q`-expansion morphism, a
`𝕋`-linear Klingen constant-term map `φ₁ : M →ₗ[𝕋] N₁`, a leading elliptic coefficient functional
`a₁ : N₁ →ₗ[𝒪] 𝒪`, a Klingen–Eisenstein class `E_Kl ∈ M`, and a character `λ_Kl : 𝕋 →ₐ[𝒪] 𝒪`. -/
structure KlingenBoundaryCarrier (𝒪 𝕋 Λ M N₁ : Type*)
    [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋]
    [AddCommGroup M] [Module 𝒪 M] [Module 𝕋 M] [IsScalarTower 𝒪 𝕋 M]
    [AddCommGroup N₁] [Module 𝒪 N₁] [Module 𝕋 N₁] [IsScalarTower 𝒪 𝕋 N₁] where
  /-- Integral `q`-expansion morphism `M →ₗ[𝒪] (Λ → 𝒪)`. -/
  qExp : M →ₗ[𝒪] (Λ → 𝒪)
  /-- Hecke-equivariant Klingen boundary constant-term map `φ₁ : M →ₗ[𝕋] N₁`. -/
  phiOne : M →ₗ[𝕋] N₁
  /-- Leading elliptic Fourier coefficient functional `a₁ : N₁ →ₗ[𝒪] 𝒪`. -/
  ellipticLeadCoeff : N₁ →ₗ[𝒪] 𝒪
  /-- Distinguished Klingen–Eisenstein class `E_Kl ∈ M`. -/
  eisensteinClass : M
  /-- Klingen–Eisenstein Hecke algebra character `λ_Kl : 𝕋 →ₐ[𝒪] 𝒪`. -/
  klingenChar : 𝕋 →ₐ[𝒪] 𝒪

section KlingenCongruenceIdeal

variable {𝒪 𝕋 Λ M N₁ : Type*}
  [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋]
  [AddCommGroup M] [Module 𝒪 M] [Module 𝕋 M] [IsScalarTower 𝒪 𝕋 M]
  [AddCommGroup N₁] [Module 𝒪 N₁] [Module 𝕋 N₁] [IsScalarTower 𝒪 𝕋 N₁]

/-- Hecke-stable cusp submodule `S = ker(φ₁) ≤ M`. -/
@[expose]
def KlingenBoundaryCarrier.cuspMod (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) : Submodule 𝕋 M :=
  LinearMap.ker B.phiOne

/-- Composite `𝒪`-linear functional `a₁ ∘ φ₁ : M →ₗ[𝒪] 𝒪` extracting the leading elliptic Fourier
coefficient of the Klingen constant term. -/
@[expose]
def KlingenBoundaryCarrier.leadConstTermEval (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) :
    M →ₗ[𝒪] 𝒪 :=
  B.ellipticLeadCoeff.comp (B.phiOne.restrictScalars 𝒪)

/-- Constant-term leading factor `η₀ = a₁(φ₁(E_Kl)) ∈ 𝒪` of the Klingen–Eisenstein class. -/
@[expose]
def KlingenBoundaryCarrier.constTermFactor (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) : 𝒪 :=
  B.leadConstTermEval B.eisensteinClass

/-- Cuspidal Hecke annihilator ideal `ann_𝕋(S) ◁ 𝕋`. -/
@[expose]
def KlingenBoundaryCarrier.cuspAnnihilator (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) : Ideal 𝕋 :=
  B.cuspMod.annihilator

/-- Faithful cuspidal Hecke algebra quotient `𝕋_cusp = 𝕋 ⧸ ann_𝕋(S)`. -/
abbrev KlingenBoundaryCarrier.CuspidalHeckeAlgebra (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) :
    Type _ :=
  𝕋 ⧸ B.cuspAnnihilator

/-- Cuspidal Klingen–Eisenstein congruence ideal `η_Kl = λ_Kl(ann_𝕋(S)) ◁ 𝒪`. -/
@[expose]
def KlingenBoundaryCarrier.congruenceIdeal (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) : Ideal 𝒪 :=
  Ideal.map B.klingenChar.toRingHom B.cuspAnnihilator

@[simp]
theorem KlingenBoundaryCarrier.leadConstTermEval_eq_zero_of_mem_cuspMod
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) {F : M} (hF : F ∈ B.cuspMod) :
    B.leadConstTermEval F = 0 := by
  have h0 : B.phiOne F = 0 := hF
  simp [KlingenBoundaryCarrier.leadConstTermEval, h0]

/-- Every `𝒪`-algebra character `χ : 𝕋 →ₐ[𝒪] 𝒪` is surjective, so membership in `Ideal.map χ J` is
realized directly by a single operator in `J`. -/
theorem mem_map_algHom_iff {J : Ideal 𝕋} (χ : 𝕋 →ₐ[𝒪] 𝒪) (c : 𝒪) :
    c ∈ Ideal.map χ.toRingHom J ↔ ∃ t ∈ J, χ t = c := by
  have hsurj : Function.Surjective χ.toRingHom := fun r ↦ ⟨algebraMap 𝒪 𝕋 r, χ.commutes r⟩
  exact Ideal.mem_map_iff_of_surjective χ.toRingHom hsurj

/-- Membership in `B.congruenceIdeal` holds if and only if `c = λ_Kl(t)` for some Hecke operator
`t ∈ ann_𝕋(S)`. -/
theorem KlingenBoundaryCarrier.mem_congruenceIdeal_iff
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (c : 𝒪) :
    c ∈ B.congruenceIdeal ↔ ∃ t ∈ B.cuspAnnihilator, B.klingenChar t = c :=
  mem_map_algHom_iff B.klingenChar c

/-- Urban's constant-term congruence divisibility bound: if `a₁(φ₁(G)) = a_{T_bdry}(G)` at a
boundary Fourier index `T_bdry ∈ Λ`, then for any ideal `𝔞 ◁ 𝒪` and any cusp form `F ∈ S` with
`E_Kl ≡ F (mod 𝔞)` coefficientwise, the constant-term factor `η₀` lies in `𝔞`. -/
theorem KlingenBoundaryCarrier.constTermFactor_mem_of_cusp_congruence
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T_bdry : Λ)
    (hbdry : ∀ G : M, B.leadConstTermEval G = B.qExp G T_bdry)
    {𝔞 : Ideal 𝒪} {F : M} (hF : F ∈ B.cuspMod)
    (hcong : fourierReduce 𝔞 (B.qExp B.eisensteinClass) = fourierReduce 𝔞 (B.qExp F)) :
    B.constTermFactor ∈ 𝔞 := by
  have hdiff := (fourierReduce_eq_iff_forall_sub_mem 𝔞
    (B.qExp B.eisensteinClass) (B.qExp F)).1.mp hcong T_bdry
  have hval : B.constTermFactor = B.qExp B.eisensteinClass T_bdry - B.qExp F T_bdry := by
    calc
      B.constTermFactor = B.leadConstTermEval (B.eisensteinClass - F) := by
        rw [map_sub, B.leadConstTermEval_eq_zero_of_mem_cuspMod hF, sub_zero]
        rfl
      _ = B.qExp (B.eisensteinClass - F) T_bdry := hbdry (B.eisensteinClass - F)
      _ = B.qExp B.eisensteinClass T_bdry - B.qExp F T_bdry := by rw [map_sub]; rfl
  rwa [hval]

/-- Realization of every element of the congruence ideal `η_Kl` in a Hecke-stable lattice
`M₀ = S + 𝒪 · E` where `𝕋` acts on `E` via `λ_Kl` modulo `S`: for every `c ∈ η_Kl`, there exist
`t ∈ ann_𝕋(S)` and a cusp form `F ∈ S` such that `c • E - F = t • E`. -/
theorem KlingenBoundaryCarrier.exists_cusp_congruence_of_mem_congruenceIdeal
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) {E : M}
    (hstab : ∀ t : 𝕋, t • E - B.klingenChar t • E ∈ B.cuspMod)
    {c : 𝒪} (hc : c ∈ B.congruenceIdeal) :
    ∃ t ∈ B.cuspAnnihilator, ∃ F ∈ B.cuspMod,
      B.klingenChar t = c ∧ c • E - F = t • E := by
  obtain ⟨t, ht, rfl⟩ := (B.mem_congruenceIdeal_iff c).mp hc
  refine ⟨t, ht, B.klingenChar t • E - t • E, ?_, rfl, by abel⟩
  have hneg := B.cuspMod.neg_mem (hstab t)
  convert hneg using 1
  abel

/-- Urban's congruence ideal inclusion `η_Kl ≤ Ideal.span {η₀}`: if `E_Kl` is a `𝕋`-eigenclass for
`λ_Kl`, normalized at a Fourier index `T₀ ∈ Λ` (`a_{T₀}(E_Kl) = 1`), and decomposes modulo `S` as
`E_Kl - η₀ • e₁ ∈ S` for an integral boundary lift `e₁ ∈ M`, then `η_Kl ≤ Ideal.span {η₀}`. -/
theorem KlingenBoundaryCarrier.congruenceIdeal_le_span_constTermFactor
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T₀ : Λ) (e₁ : M)
    (heigen : ∀ t : 𝕋, t • B.eisensteinClass = B.klingenChar t • B.eisensteinClass)
    (hnorm : B.qExp B.eisensteinClass T₀ = 1)
    (hsplit : B.eisensteinClass - B.constTermFactor • e₁ ∈ B.cuspMod) :
    B.congruenceIdeal ≤ Ideal.span {B.constTermFactor} := by
  intro c hc
  obtain ⟨t, ht, rfl⟩ := (B.mem_congruenceIdeal_iff c).mp hc
  have hkill : t • (B.eisensteinClass - B.constTermFactor • e₁) = 0 :=
    Submodule.mem_annihilator.mp ht _ hsplit
  have htE : t • B.eisensteinClass = B.constTermFactor • (t • e₁) := by
    rw [smul_sub, sub_eq_zero] at hkill
    rw [hkill, smul_comm]
  have heval : B.klingenChar t = B.constTermFactor * B.qExp (t • e₁) T₀ := by
    calc
      B.klingenChar t = B.klingenChar t * B.qExp B.eisensteinClass T₀ := by rw [hnorm, mul_one]
      _ = B.qExp (B.klingenChar t • B.eisensteinClass) T₀ := by rw [map_smul]; rfl
      _ = B.qExp (t • B.eisensteinClass) T₀ := by rw [heigen t]
      _ = B.qExp (B.constTermFactor • (t • e₁)) T₀ := by rw [htE]
      _ = B.constTermFactor * B.qExp (t • e₁) T₀ := by rw [map_smul]; rfl
  rw [Ideal.mem_span_singleton]
  exact ⟨B.qExp (t • e₁) T₀, heval⟩

/-- Module-length lower bound: whenever `η_Kl ≤ Ideal.span {η₀}`, the canonical surjection
`𝒪 ⧸ η_Kl →ₗ[𝒪] 𝒪 ⧸ Ideal.span {η₀}` implies
`Module.length 𝒪 (𝒪 ⧸ Ideal.span {η₀}) ≤ Module.length 𝒪 (𝒪 ⧸ η_Kl)`. -/
theorem KlingenBoundaryCarrier.length_quotient_span_le_congruenceIdeal
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁)
    (hle : B.congruenceIdeal ≤ Ideal.span {B.constTermFactor}) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {B.constTermFactor}) ≤
      Module.length 𝒪 (𝒪 ⧸ B.congruenceIdeal) := by
  refine Module.length_le_of_surjective (Submodule.factor hle) ?_
  intro y
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk r, rfl⟩

/-- Non-unit constant-term criterion: if `η_Kl ≤ Ideal.span {η₀}` and `η₀` is not a unit in `𝒪`,
then `η_Kl ≠ ⊤`, `𝒪 ⧸ η_Kl` is nontrivial, and `0 < Module.length 𝒪 (𝒪 ⧸ η_Kl)`. -/
theorem KlingenBoundaryCarrier.nontrivial_quotient_congruenceIdeal_of_not_isUnit
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁)
    (hle : B.congruenceIdeal ≤ Ideal.span {B.constTermFactor})
    (hnu : ¬ IsUnit B.constTermFactor) :
    B.congruenceIdeal ≠ ⊤ ∧ Nontrivial (𝒪 ⧸ B.congruenceIdeal) ∧
      0 < Module.length 𝒪 (𝒪 ⧸ B.congruenceIdeal) := by
  have hspan_ne : Ideal.span {B.constTermFactor} ≠ ⊤ := fun htop ↦
    hnu (Ideal.span_singleton_eq_top.mp htop)
  have hne : B.congruenceIdeal ≠ ⊤ := fun htop ↦ hspan_ne (top_unique (htop ▸ hle))
  have hnt : Nontrivial (𝒪 ⧸ B.congruenceIdeal) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact ⟨hne, hnt, @Module.length_pos 𝒪 (𝒪 ⧸ B.congruenceIdeal) _ _ _ hnt⟩

end KlingenCongruenceIdeal

/-! ### 3. Hida–Wiles Integral `q`-Expansion Duality and Congruence Module Isomorphisms -/

section HidaWilesDuality

variable {𝒪 𝕋 Λ M N₁ : Type*}
  [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋]
  [AddCommGroup M] [Module 𝒪 M] [Module 𝕋 M] [IsScalarTower 𝒪 𝕋 M]
  [AddCommGroup N₁] [Module 𝒪 N₁] [Module 𝕋 N₁] [IsScalarTower 𝒪 𝕋 N₁]

/-- Faithful quotient Hecke action of `𝕋_cusp = 𝕋 ⧸ ann_𝕋(S)` on a cusp form `F ∈ S`. -/
@[expose]
def KlingenBoundaryCarrier.cuspQuotSmul (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁)
    (x : B.CuspidalHeckeAlgebra) (F : B.cuspMod) : B.cuspMod :=
  Quotient.liftOn' x (fun t ↦ t • F) fun t₁ t₂ h ↦ by
    apply Subtype.ext
    have heq : Ideal.Quotient.mk B.cuspAnnihilator t₁ = Ideal.Quotient.mk B.cuspAnnihilator t₂ :=
      Quotient.sound' h
    have hmem : t₁ - t₂ ∈ B.cuspAnnihilator := Ideal.Quotient.eq.mp heq
    have hkill : (t₁ - t₂) • (F : M) = 0 := Submodule.mem_annihilator.mp hmem (F : M) F.2
    simpa [sub_smul, sub_eq_zero] using hkill

/-- Faithfulness of the cusp submodule `S` over `𝕋_cusp = 𝕋 ⧸ ann_𝕋(S)`: if `x ∈ 𝕋_cusp`
annihilates every `F ∈ S`, then `x = 0`. -/
theorem KlingenBoundaryCarrier.eq_zero_of_forall_cuspQuotSmul_eq_zero
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) {x : B.CuspidalHeckeAlgebra}
    (hx : ∀ F : B.cuspMod, B.cuspQuotSmul x F = 0) : x = 0 := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, KlingenBoundaryCarrier.cuspAnnihilator,
    Submodule.mem_annihilator]
  intro m hm
  exact congrArg Subtype.val (hx ⟨m, hm⟩)

/-- Algebraic Hida–Wiles `q`-expansion duality pairing `⟨-, -⟩ : 𝕋_cusp →ₗ[𝒪] S →ₗ[𝒪] 𝒪`
defined by `⟨[t], F⟩ = a_{T₀}(t • F)`. -/
@[expose]
def KlingenBoundaryCarrier.hidaWilesPairing (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T₀ : Λ) :
    B.CuspidalHeckeAlgebra →ₗ[𝒪] B.cuspMod →ₗ[𝒪] 𝒪 where
  toFun x :=
    { toFun := fun F ↦ Quotient.liftOn' x (fun t ↦ B.qExp (t • (F : M)) T₀) fun t₁ t₂ h ↦ by
        have heq : Ideal.Quotient.mk B.cuspAnnihilator t₁ =
            Ideal.Quotient.mk B.cuspAnnihilator t₂ := Quotient.sound' h
        have hmem : t₁ - t₂ ∈ B.cuspAnnihilator := Ideal.Quotient.eq.mp heq
        have hkill : (t₁ - t₂) • (F : M) = 0 := Submodule.mem_annihilator.mp hmem (F : M) F.2
        have hval : B.qExp ((t₁ - t₂) • (F : M)) T₀ = 0 := by rw [hkill, map_zero]; rfl
        rw [sub_smul, map_sub, Pi.sub_apply, sub_eq_zero] at hval
        exact hval
      map_add' := fun F G ↦ by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
        change B.qExp (t • ((F : M) + (G : M))) T₀ =
          B.qExp (t • (F : M)) T₀ + B.qExp (t • (G : M)) T₀
        rw [smul_add, map_add]
        rfl
      map_smul' := fun r F ↦ by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [RingHom.id_apply, smul_eq_mul]
        change B.qExp (t • (r • (F : M))) T₀ = r * B.qExp (t • (F : M)) T₀
        rw [smul_comm, map_smul]
        rfl }
  map_add' x₁ x₂ := LinearMap.ext fun F ↦ by
    obtain ⟨t₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨t₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    rw [← map_add]
    change B.qExp ((t₁ + t₂) • (F : M)) T₀ =
      B.qExp (t₁ • (F : M)) T₀ + B.qExp (t₂ • (F : M)) T₀
    rw [add_smul, map_add]
    rfl
  map_smul' r x := LinearMap.ext fun F ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
    change B.qExp ((r • t) • (F : M)) T₀ = r * B.qExp (t • (F : M)) T₀
    rw [smul_assoc, map_smul]
    rfl

/-- Hida–Wiles `q`-expansion duality morphism `S →ₗ[𝒪] Dual 𝒪 𝕋_cusp` sending a cusp form `F ∈ S`
to the linear form `[t] ↦ a_{T₀}(t • F)` at a normalizing Fourier index `T₀ ∈ Λ`. -/
@[expose]
def KlingenBoundaryCarrier.hidaWilesDualMap (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T₀ : Λ) :
    B.cuspMod →ₗ[𝒪] Module.Dual 𝒪 B.CuspidalHeckeAlgebra :=
  (B.hidaWilesPairing T₀).flip

@[simp]
theorem KlingenBoundaryCarrier.hidaWilesPairing_mk_apply
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T₀ : Λ) (t : 𝕋) (F : B.cuspMod) :
    B.hidaWilesPairing T₀ (Ideal.Quotient.mk B.cuspAnnihilator t) F = B.qExp (t • (F : M)) T₀ :=
  rfl

/-- Hecke self-adjointness of the Hida–Wiles `q`-expansion pairing:
`⟨[t₁] * [t₂], F⟩ = ⟨[t₁], t₂ • F⟩ = ⟨[t₂], t₁ • F⟩`. -/
theorem KlingenBoundaryCarrier.hidaWilesPairing_mul_eq_smul
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T₀ : Λ) (t₁ t₂ : 𝕋) (F : B.cuspMod) :
    B.hidaWilesPairing T₀
        (Ideal.Quotient.mk B.cuspAnnihilator t₁ * Ideal.Quotient.mk B.cuspAnnihilator t₂) F =
      B.hidaWilesPairing T₀ (Ideal.Quotient.mk B.cuspAnnihilator t₁) (t₂ • F) ∧
    B.hidaWilesPairing T₀ (Ideal.Quotient.mk B.cuspAnnihilator t₁) (t₂ • F) =
      B.hidaWilesPairing T₀ (Ideal.Quotient.mk B.cuspAnnihilator t₂) (t₁ • F) := by
  refine ⟨?_, ?_⟩
  · rw [← map_mul, hidaWilesPairing_mk_apply, hidaWilesPairing_mk_apply]
    change B.qExp ((t₁ * t₂) • (F : M)) T₀ = B.qExp (t₁ • (t₂ • (F : M))) T₀
    rw [mul_smul]
  · rw [hidaWilesPairing_mk_apply, hidaWilesPairing_mk_apply]
    change B.qExp (t₁ • (t₂ • (F : M))) T₀ = B.qExp (t₂ • (t₁ • (F : M))) T₀
    rw [← mul_smul, ← mul_smul, mul_comm]

/-- Exact ideal bridge between `𝕋` and `𝒪`: for any `𝒪`-algebra character `χ : 𝕋 →ₐ[𝒪] 𝒪` and any
ideal `I ◁ 𝒪`, `ker χ ⊔ ann_𝕋(S) ⊔ I · 𝕋 ≠ ⊤` holds if and only if `χ(ann_𝕋(S)) ⊔ I ≠ ⊤`. -/
theorem KlingenBoundaryCarrier.ker_sup_annihilator_sup_ideal_ne_top_iff
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (χ : 𝕋 →ₐ[𝒪] 𝒪) (I : Ideal 𝒪) :
    RingHom.ker χ.toRingHom ⊔ B.cuspAnnihilator ⊔ Ideal.map (algebraMap 𝒪 𝕋) I ≠ ⊤ ↔
      Ideal.map χ.toRingHom B.cuspAnnihilator ⊔ I ≠ ⊤ := by
  have hcomap : Ideal.comap χ.toRingHom (Ideal.map χ.toRingHom B.cuspAnnihilator ⊔ I) =
      RingHom.ker χ.toRingHom ⊔ B.cuspAnnihilator ⊔ Ideal.map (algebraMap 𝒪 𝕋) I := by
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_comap, Submodule.mem_sup] at hx
      obtain ⟨u, hu, v, hv, huv⟩ := hx
      obtain ⟨a, ha, rfl⟩ := (mem_map_algHom_iff χ u).mp hu
      have hb : algebraMap 𝒪 𝕋 v ∈ Ideal.map (algebraMap 𝒪 𝕋) I := Ideal.mem_map_of_mem _ hv
      have hk : x - a - algebraMap 𝒪 𝕋 v ∈ RingHom.ker χ.toRingHom := by
        rw [RingHom.mem_ker]
        change χ (x - a - algebraMap 𝒪 𝕋 v) = 0
        rw [map_sub, map_sub, χ.commutes v]
        change χ.toRingHom x - χ a - v = 0
        rw [← huv]
        ring
      have hx_eq : x = (x - a - algebraMap 𝒪 𝕋 v) + a + algebraMap 𝒪 𝕋 v := by abel
      rw [hx_eq]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup hk ha) hb
    · rw [sup_le_iff, sup_le_iff]
      refine ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
      · rw [Ideal.mem_comap]
        have h0 : χ.toRingHom x = 0 := hx
        rw [h0]
        exact zero_mem _
      · rw [Ideal.mem_comap]
        exact Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hx)
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, Ideal.mem_comap]
        change χ (algebraMap 𝒪 𝕋 r) ∈ _
        rw [χ.commutes r]
        exact Submodule.mem_sup_right hr
  rw [ne_eq, ne_eq, Ideal.eq_top_iff_one, Ideal.eq_top_iff_one, ← hcomap, Ideal.mem_comap, map_one]

private lemma pairing_mem_of_mem_ideal_smul_top
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T₀ : Λ) {I : Ideal 𝒪} {G : B.cuspMod}
    (hG : G ∈ I • (⊤ : Submodule 𝒪 B.cuspMod)) (x : B.CuspidalHeckeAlgebra) :
    B.hidaWilesPairing T₀ x G ∈ I := by
  have hsub : I • (⊤ : Submodule 𝒪 B.cuspMod) ≤
      LinearMap.ker ((Submodule.mkQ I).comp (B.hidaWilesPairing T₀ x)) := by
    rw [Submodule.smul_le]
    intro r hr H _
    rw [LinearMap.mem_ker, LinearMap.comp_apply, (B.hidaWilesPairing T₀ x).map_smul,
      smul_eq_mul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero I).mpr (I.mul_mem_right _ hr)]
  have hker := hsub hG
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hker
  exact hker

private lemma mem_span_smul_top_of_pairing_divisible
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T₀ : Λ)
    (hbij : Function.Bijective (B.hidaWilesDualMap T₀))
    {c : 𝒪} (hc_reg : ∀ x y : 𝒪, c * x = c * y → x = y)
    {G : B.cuspMod}
    (hdiv : ∀ x : B.CuspidalHeckeAlgebra, B.hidaWilesPairing T₀ x G ∈ Ideal.span {c}) :
    G ∈ Ideal.span {c} • (⊤ : Submodule 𝒪 B.cuspMod) := by
  have hex : ∀ x : B.CuspidalHeckeAlgebra, ∃ y : 𝒪, B.hidaWilesDualMap T₀ G x = c * y :=
    fun x ↦ Ideal.mem_span_singleton.mp (hdiv x)
  choose ψ₀ hψ₀ using hex
  let ψ : Module.Dual 𝒪 B.CuspidalHeckeAlgebra :=
    { toFun := ψ₀
      map_add' := fun x y ↦ hc_reg _ _ <| by
        rw [mul_add, ← hψ₀ x, ← hψ₀ y, ← (B.hidaWilesDualMap T₀ G).map_add, hψ₀ (x + y)]
      map_smul' := fun r x ↦ hc_reg _ _ <| by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← mul_assoc, mul_comm c r, mul_assoc, ← hψ₀ x, ← hψ₀ (r • x)]
        have hlin := (B.hidaWilesDualMap T₀ G).map_smul r x
        simp only [smul_eq_mul] at hlin
        exact hlin }
  obtain ⟨H, hH⟩ := hbij.2 ψ
  have hG_eq : G = c • H := hbij.1 <| LinearMap.ext fun x ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hψ₀ x, hH]
    rfl
  rw [hG_eq]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self c) Submodule.mem_top

private def descendCharScaledModIdeal
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (χ : 𝕋 →ₐ[𝒪] 𝒪) {I : Ideal 𝒪} (w : 𝒪)
    (hkill : ∀ a ∈ B.cuspAnnihilator, χ a * w ∈ I) :
    B.CuspidalHeckeAlgebra →ₗ[𝒪] (𝒪 ⧸ I) where
  toFun x := Quotient.liftOn' x (fun t ↦ Ideal.Quotient.mk I (χ t * w)) fun t₁ t₂ h ↦ by
    have heq : Ideal.Quotient.mk B.cuspAnnihilator t₁ =
        Ideal.Quotient.mk B.cuspAnnihilator t₂ := Quotient.sound' h
    have hmem : t₁ - t₂ ∈ B.cuspAnnihilator := Ideal.Quotient.eq.mp heq
    have hsub : χ (t₁ - t₂) * w ∈ I := hkill (t₁ - t₂) hmem
    rw [Ideal.Quotient.eq]
    convert hsub using 1
    rw [map_sub]
    ring
  map_add' x₁ x₂ := by
    obtain ⟨t₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨t₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    rw [← map_add]
    change Ideal.Quotient.mk I (χ (t₁ + t₂) * w) =
      Ideal.Quotient.mk I (χ t₁ * w) + Ideal.Quotient.mk I (χ t₂ * w)
    rw [map_add, add_mul, map_add]
  map_smul' r x := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [RingHom.id_apply]
    change Ideal.Quotient.mk I (χ (r • t) * w) = r • Ideal.Quotient.mk I (χ t * w)
    rw [Algebra.smul_def, map_mul χ, χ.commutes r, mul_assoc]
    rfl

/-- Hida–Wiles normalized mod-`𝔪` cusp eigenform criterion: under perfect `q`-expansion duality
(`hidaWilesDualMap` bijective and `𝕋_cusp` projective over `𝒪`), for any `𝒪`-algebra character
`χ : 𝕋 →ₐ[𝒪] 𝒪` and any maximal principal ideal `𝔪 = Ideal.span {ϖ} ◁ 𝒪` generated by a
non-zero-divisor `ϖ`, a normalized cusp form `F ∈ S` (`a_{T₀}(F) ≡ 1 (mod 𝔪)`) satisfying
`t • F ≡ χ(t) • F (mod 𝔪 · S)` for all `t ∈ 𝕋` exists if and only if
`ker χ ⊔ ann_𝕋(S) ⊔ 𝔪 · 𝕋 ≠ ⊤`. -/
theorem KlingenBoundaryCarrier.exists_normalized_mod_maximal_cusp_eigenform_iff
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T₀ : Λ)
    [Module.Projective 𝒪 B.CuspidalHeckeAlgebra]
    (hbij : Function.Bijective (B.hidaWilesDualMap T₀))
    (χ : 𝕋 →ₐ[𝒪] 𝒪) {ϖ : 𝒪} (hϖ_reg : ∀ x y : 𝒪, ϖ * x = ϖ * y → x = y)
    [hmax : (Ideal.span {ϖ} : Ideal 𝒪).IsMaximal] :
    (∃ F : B.cuspMod,
      Ideal.Quotient.mk (Ideal.span {ϖ}) (B.qExp (F : M) T₀) = 1 ∧
        ∀ t : 𝕋, t • F - χ t • F ∈ Ideal.span {ϖ} • (⊤ : Submodule 𝒪 B.cuspMod)) ↔
      RingHom.ker χ.toRingHom ⊔ B.cuspAnnihilator ⊔
        Ideal.map (algebraMap 𝒪 𝕋) (Ideal.span {ϖ}) ≠ ⊤ := by
  set 𝔪 : Ideal 𝒪 := Ideal.span {ϖ}
  rw [B.ker_sup_annihilator_sup_ideal_ne_top_iff χ 𝔪]
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hnorm, heig⟩ htop
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
    obtain ⟨u, hu, v, hv, huv⟩ := htop
    obtain ⟨a, ha, rfl⟩ := (mem_map_algHom_iff χ u).mp hu
    have hpair := pairing_mem_of_mem_ideal_smul_top B T₀ (heig a)
      (Ideal.Quotient.mk B.cuspAnnihilator 1)
    rw [map_sub, (B.hidaWilesPairing T₀ _).map_smul, hidaWilesPairing_mk_apply,
      hidaWilesPairing_mk_apply, one_smul, one_smul, smul_eq_mul] at hpair
    have haF : ((a • F : B.cuspMod) : M) = 0 := Submodule.mem_annihilator.mp ha (F : M) F.2
    rw [haF, map_zero, Pi.zero_apply, zero_sub] at hpair
    have hmem_mul : χ a * B.qExp (F : M) T₀ ∈ 𝔪 := by
      simpa using 𝔪.neg_mem hpair
    have hmk0 : Ideal.Quotient.mk 𝔪 (χ a * B.qExp (F : M) T₀) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem_mul
    rw [map_mul, hnorm, mul_one] at hmk0
    have hχa : χ a ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    exact hmax.ne_top ((Ideal.eq_top_iff_one _).mpr (huv ▸ add_mem hχa hv))
  · intro hne
    have hle : Ideal.map χ.toRingHom B.cuspAnnihilator ≤ 𝔪 := by
      have heq := hmax.eq_of_le hne le_sup_right
      exact le_sup_left.trans heq.symm.le
    let g := descendCharScaledModIdeal B χ (I := 𝔪) 1 fun a ha ↦ by
      rw [mul_one]
      exact hle (Ideal.mem_map_of_mem _ ha)
    obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Submodule.mkQ 𝔪) g
      (Submodule.mkQ_surjective 𝔪)
    have hφ_mk : ∀ t : 𝕋,
        Ideal.Quotient.mk 𝔪 (φ (Ideal.Quotient.mk B.cuspAnnihilator t)) =
          Ideal.Quotient.mk 𝔪 (χ t) := fun t ↦ by
      have ht := congrArg (fun f ↦ f (Ideal.Quotient.mk B.cuspAnnihilator t)) hφ
      change Ideal.Quotient.mk 𝔪 (φ (Ideal.Quotient.mk B.cuspAnnihilator t)) =
        Ideal.Quotient.mk 𝔪 (χ t * 1) at ht
      rwa [mul_one] at ht
    obtain ⟨F, hF⟩ := hbij.2 φ
    refine ⟨F, ?_, fun t ↦ ?_⟩
    · have hF1 : B.qExp (F : M) T₀ = φ (Ideal.Quotient.mk B.cuspAnnihilator 1) := by
        rw [← hF]
        change B.qExp (F : M) T₀ = B.qExp ((1 : 𝕋) • (F : M)) T₀
        rw [one_smul]
      rw [hF1, hφ_mk 1, map_one, map_one]
    · refine mem_span_smul_top_of_pairing_divisible B T₀ hbij hϖ_reg fun x ↦ ?_
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [map_sub, (B.hidaWilesPairing T₀ _).map_smul, hidaWilesPairing_mk_apply,
        hidaWilesPairing_mk_apply, smul_eq_mul]
      have hst : B.qExp (s • ((t • F : B.cuspMod) : M)) T₀ =
          φ (Ideal.Quotient.mk B.cuspAnnihilator (s * t)) := by
        rw [← hF]
        change B.qExp (s • (t • (F : M))) T₀ = B.qExp ((s * t) • (F : M)) T₀
        rw [mul_smul]
      have hs : B.qExp (s • (F : M)) T₀ = φ (Ideal.Quotient.mk B.cuspAnnihilator s) := by
        rw [← hF]
        rfl
      rw [hst, hs, ← Ideal.Quotient.eq_zero_iff_mem]
      calc
        Ideal.Quotient.mk 𝔪
            (φ (Ideal.Quotient.mk B.cuspAnnihilator (s * t)) -
              χ t * φ (Ideal.Quotient.mk B.cuspAnnihilator s))
          = Ideal.Quotient.mk 𝔪 (φ (Ideal.Quotient.mk B.cuspAnnihilator (s * t))) -
              Ideal.Quotient.mk 𝔪 (χ t) *
                Ideal.Quotient.mk 𝔪 (φ (Ideal.Quotient.mk B.cuspAnnihilator s)) := by
            rw [(Ideal.Quotient.mk 𝔪).map_sub, (Ideal.Quotient.mk 𝔪).map_mul]
        _ = Ideal.Quotient.mk 𝔪 (χ (s * t) - χ t * χ s) := by
            rw [hφ_mk (s * t), hφ_mk s, ← (Ideal.Quotient.mk 𝔪).map_mul,
              ← (Ideal.Quotient.mk 𝔪).map_sub]
        _ = 0 := by rw [map_mul χ, mul_comm, sub_self, map_zero]

private lemma sup_span_pow_ne_top_iff_le_span
    {ϖ : 𝒪} [hmax : (Ideal.span {ϖ} : Ideal 𝒪).IsMaximal] {r : ℕ} (hr : 1 ≤ r) (J : Ideal 𝒪) :
    J ⊔ Ideal.span {ϖ ^ r} ≠ ⊤ ↔ J ≤ Ideal.span {ϖ} := by
  refine ⟨fun hne ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hnot
    have hsup_top : J ⊔ Ideal.span {ϖ} = ⊤ := by
      by_contra hsup_ne
      exact hnot (le_sup_left.trans (hmax.eq_of_le hsup_ne le_sup_right).symm.le)
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hsup_top
    obtain ⟨u, hu, v, hv, huv⟩ := hsup_top
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv
    have hind : ∀ k : ℕ, (1 : 𝒪) ∈ J ⊔ Ideal.span {ϖ ^ k} := fun k ↦ by
      induction k with
      | zero =>
        rw [pow_zero, Ideal.span_singleton_one]
        exact Submodule.mem_sup_right trivial
      | succ k ih =>
        rw [Submodule.mem_sup] at ih
        obtain ⟨u', hu', y, hy, hu'y⟩ := ih
        obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
        have h1_eq : (1 : 𝒪) = (u' + (ϖ ^ k * z) * u) + ϖ ^ (k + 1) * (z * w) := by
          calc
            (1 : 𝒪) = u' + (ϖ ^ k * z) * 1 := by rw [mul_one, hu'y]
            _ = u' + (ϖ ^ k * z) * (u + ϖ * w) := by rw [huv]
            _ = (u' + (ϖ ^ k * z) * u) + ϖ ^ (k + 1) * (z * w) := by rw [pow_succ]; ring
        rw [h1_eq]
        exact Submodule.add_mem_sup (add_mem hu' (J.mul_mem_left _ hu))
          (Ideal.mem_span_singleton.mpr ⟨z * w, rfl⟩)
    exact hne ((Ideal.eq_top_iff_one _).mpr (hind r))
  · have hpow_le : Ideal.span {ϖ ^ r} ≤ Ideal.span {ϖ} := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨ϖ ^ (r - 1), by rw [← pow_succ', Nat.sub_add_cancel hr]⟩
    exact fun htop ↦ hmax.ne_top (top_unique (htop ▸ sup_le hle hpow_le))

/-- Prime-power Hida–Wiles congruence criterion: over any commutative domain `𝒪` with maximal
principal ideal `(ϖ)` and `r ≥ 1`, for any `𝒪`-algebra character `χ : 𝕋 →ₐ[𝒪] 𝒪` under perfect
`q`-expansion duality (`hidaWilesDualMap` bijective and `𝕋_cusp` projective over `𝒪`), a nontrivial
mod-`(ϖ^r)` cusp eigenform `F ∈ S \ (ϖ^r) · S` satisfying `t • F ≡ χ(t) • F (mod (ϖ^r) · S)` for all
`t ∈ 𝕋` exists if and only if `ker χ ⊔ ann_𝕋(S) ⊔ (ϖ^r) · 𝕋 ≠ ⊤`. -/
theorem KlingenBoundaryCarrier.exists_nontrivial_mod_prime_pow_cusp_eigenform_iff
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T₀ : Λ) [IsDomain 𝒪]
    [Module.Projective 𝒪 B.CuspidalHeckeAlgebra]
    (hbij : Function.Bijective (B.hidaWilesDualMap T₀))
    (χ : 𝕋 →ₐ[𝒪] 𝒪) {ϖ : 𝒪} (hϖ_ne : ϖ ≠ 0)
    [hmax : (Ideal.span {ϖ} : Ideal 𝒪).IsMaximal] {r : ℕ} (hr : 1 ≤ r) :
    (∃ F : B.cuspMod,
      F ∉ Ideal.span {ϖ ^ r} • (⊤ : Submodule 𝒪 B.cuspMod) ∧
        ∀ t : 𝕋, t • F - χ t • F ∈ Ideal.span {ϖ ^ r} • (⊤ : Submodule 𝒪 B.cuspMod)) ↔
      RingHom.ker χ.toRingHom ⊔ B.cuspAnnihilator ⊔
        Ideal.map (algebraMap 𝒪 𝕋) (Ideal.span {ϖ ^ r}) ≠ ⊤ := by
  set I_r : Ideal 𝒪 := Ideal.span {ϖ ^ r}
  have hpow_reg : ∀ x y : 𝒪, ϖ ^ r * x = ϖ ^ r * y → x = y :=
    fun _ _ h ↦ mul_left_cancel₀ (pow_ne_zero r hϖ_ne) h
  rw [B.ker_sup_annihilator_sup_ideal_ne_top_iff χ I_r, sup_span_pow_ne_top_iff_le_span hr]
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF_not, heig⟩
    by_contra hnot
    have htop : Ideal.map χ.toRingHom B.cuspAnnihilator ⊔ I_r = ⊤ :=
      not_ne_iff.mp (mt (sup_span_pow_ne_top_iff_le_span hr _).mp hnot)
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
    obtain ⟨u, hu, v, hv, huv⟩ := htop
    obtain ⟨a, ha, rfl⟩ := (mem_map_algHom_iff χ u).mp hu
    apply hF_not
    refine mem_span_smul_top_of_pairing_divisible B T₀ hbij hpow_reg fun x ↦ ?_
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hpair := pairing_mem_of_mem_ideal_smul_top B T₀ (heig a)
      (Ideal.Quotient.mk B.cuspAnnihilator s)
    rw [map_sub, (B.hidaWilesPairing T₀ _).map_smul, hidaWilesPairing_mk_apply,
      hidaWilesPairing_mk_apply, smul_eq_mul] at hpair
    have ha0 : a • (F : M) = 0 := Submodule.mem_annihilator.mp ha (F : M) F.2
    have haF : s • ((a • F : B.cuspMod) : M) = 0 := by
      change s • (a • (F : M)) = 0
      rw [ha0, smul_zero]
    rw [haF, map_zero, Pi.zero_apply, zero_sub] at hpair
    have hχa : χ a * B.qExp (s • (F : M)) T₀ ∈ I_r := by simpa using I_r.neg_mem hpair
    have hvF : v * B.qExp (s • (F : M)) T₀ ∈ I_r := I_r.mul_mem_right _ hv
    have hsum := add_mem hχa hvF
    rw [← add_mul, huv, one_mul] at hsum
    exact hsum
  · intro hle
    let g := descendCharScaledModIdeal B χ (I := I_r) (ϖ ^ (r - 1)) fun a ha ↦ by
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.mem_map_of_mem _ ha))
      change χ a = ϖ * q at hq
      rw [hq, Ideal.mem_span_singleton]
      refine ⟨q, ?_⟩
      have hexp : ϖ * ϖ ^ (r - 1) = ϖ ^ r := by rw [← pow_succ', Nat.sub_add_cancel hr]
      calc
        (ϖ * q) * ϖ ^ (r - 1) = (ϖ * ϖ ^ (r - 1)) * q := by ring
        _ = ϖ ^ r * q := by rw [hexp]
    obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Submodule.mkQ I_r) g
      (Submodule.mkQ_surjective I_r)
    have hφ_mk : ∀ t : 𝕋,
        Ideal.Quotient.mk I_r (φ (Ideal.Quotient.mk B.cuspAnnihilator t)) =
          Ideal.Quotient.mk I_r (χ t * ϖ ^ (r - 1)) := fun t ↦
      congrArg (fun f ↦ f (Ideal.Quotient.mk B.cuspAnnihilator t)) hφ
    obtain ⟨F, hF⟩ := hbij.2 φ
    refine ⟨F, ?_, fun t ↦ ?_⟩
    · intro hF_in
      have h1_mem := pairing_mem_of_mem_ideal_smul_top B T₀ hF_in
        (Ideal.Quotient.mk B.cuspAnnihilator 1)
      have hF1 : B.hidaWilesPairing T₀ (Ideal.Quotient.mk B.cuspAnnihilator 1) F =
          φ (Ideal.Quotient.mk B.cuspAnnihilator 1) := by rw [← hF]; rfl
      rw [hF1, ← Ideal.Quotient.eq_zero_iff_mem, hφ_mk 1, map_one, one_mul,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1_mem
      obtain ⟨d, hd⟩ := h1_mem
      have hcancel : ϖ ^ (r - 1) * 1 = ϖ ^ (r - 1) * (ϖ * d) := by
        calc
          ϖ ^ (r - 1) * 1 = ϖ ^ (r - 1) := mul_one _
          _ = ϖ ^ r * d := hd
          _ = (ϖ ^ (r - 1) * ϖ) * d := by rw [← pow_succ, Nat.sub_add_cancel hr]
          _ = ϖ ^ (r - 1) * (ϖ * d) := mul_assoc _ _ _
      have hunit : (1 : 𝒪) ∈ Ideal.span {ϖ} :=
        Ideal.mem_span_singleton.mpr ⟨d, mul_left_cancel₀ (pow_ne_zero (r - 1) hϖ_ne) hcancel⟩
      exact hmax.ne_top ((Ideal.eq_top_iff_one _).mpr hunit)
    · refine mem_span_smul_top_of_pairing_divisible B T₀ hbij hpow_reg fun x ↦ ?_
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [map_sub, (B.hidaWilesPairing T₀ _).map_smul, hidaWilesPairing_mk_apply,
        hidaWilesPairing_mk_apply, smul_eq_mul]
      have hst : B.qExp (s • ((t • F : B.cuspMod) : M)) T₀ =
          φ (Ideal.Quotient.mk B.cuspAnnihilator (s * t)) := by
        rw [← hF]
        change B.qExp (s • (t • (F : M))) T₀ = B.qExp ((s * t) • (F : M)) T₀
        rw [mul_smul]
      have hs : B.qExp (s • (F : M)) T₀ = φ (Ideal.Quotient.mk B.cuspAnnihilator s) := by
        rw [← hF]; rfl
      rw [hst, hs, ← Ideal.Quotient.eq_zero_iff_mem]
      calc
        Ideal.Quotient.mk I_r
            (φ (Ideal.Quotient.mk B.cuspAnnihilator (s * t)) -
              χ t * φ (Ideal.Quotient.mk B.cuspAnnihilator s))
          = Ideal.Quotient.mk I_r (φ (Ideal.Quotient.mk B.cuspAnnihilator (s * t))) -
              Ideal.Quotient.mk I_r (χ t) *
                Ideal.Quotient.mk I_r (φ (Ideal.Quotient.mk B.cuspAnnihilator s)) := by
            rw [(Ideal.Quotient.mk I_r).map_sub, (Ideal.Quotient.mk I_r).map_mul]
        _ = Ideal.Quotient.mk I_r (χ (s * t) * ϖ ^ (r - 1) - χ t * (χ s * ϖ ^ (r - 1))) := by
            rw [hφ_mk (s * t), hφ_mk s, ← (Ideal.Quotient.mk I_r).map_mul,
              ← (Ideal.Quotient.mk I_r).map_sub]
        _ = 0 := by
            have hcomm : χ (s * t) * ϖ ^ (r - 1) - χ t * (χ s * ϖ ^ (r - 1)) = 0 := by
              rw [map_mul χ]; ring
            rw [hcomm, map_zero]

/-- Canonical `𝒪`-linear isomorphism `(𝕋 ⧸ (ker λ_Kl ⊔ ann_𝕋(S))) ≃ₗ[𝒪] (𝒪 ⧸ η_Kl)` identifying
the cuspidal Hecke congruence quotient with `𝒪 ⧸ η_Kl`. -/
noncomputable def KlingenBoundaryCarrier.congruenceHeckeQuotEquiv
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) :
    (𝕋 ⧸ (RingHom.ker B.klingenChar.toRingHom ⊔ B.cuspAnnihilator).restrictScalars 𝒪) ≃ₗ[𝒪]
      (𝒪 ⧸ B.congruenceIdeal) := by
  let f : 𝕋 →ₗ[𝒪] (𝒪 ⧸ B.congruenceIdeal) :=
    (Submodule.mkQ B.congruenceIdeal).comp B.klingenChar.toLinearMap
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨algebraMap 𝒪 𝕋 r, by simp [f, B.klingenChar.commutes r]⟩
  have hker : LinearMap.ker f =
      (RingHom.ker B.klingenChar.toRingHom ⊔ B.cuspAnnihilator).restrictScalars 𝒪 := by
    ext x
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨a, ha, ha_eq⟩ := (B.mem_congruenceIdeal_iff (B.klingenChar x)).mp hx
      have hk : x - a ∈ RingHom.ker B.klingenChar.toRingHom := by
        rw [RingHom.mem_ker]
        change B.klingenChar (x - a) = 0
        rw [map_sub, ha_eq, sub_self]
      have hx_eq : x = (x - a) + a := by abel
      rw [hx_eq]
      exact Submodule.add_mem_sup hk ha
    · rw [Submodule.mem_sup] at hx
      obtain ⟨k, hk, a, ha, rfl⟩ := hx
      have hk0 : B.klingenChar k = 0 := hk
      rw [map_add, hk0, zero_add]
      exact Ideal.mem_map_of_mem _ ha
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

/-- Congruence module isomorphism: when `M` admits an integral boundary lift `e₀ ∈ M` with
`a₁(φ₁(e₀)) = 1`, `ker(a₁ ∘ φ₁) = S` (e.g. `N₁ = 𝒪` with `a₁ = id`), and `E_Kl' ∈ M` satisfies
`a₁(φ₁(E_Kl')) = c`, the congruence module `M ⧸ (S ⊔ 𝒪 · E_Kl')` is canonically `𝒪`-linearly
isomorphic to `𝒪 ⧸ Ideal.span {c}`. -/
noncomputable def KlingenBoundaryCarrier.congruenceModuleQuotEquiv
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (e₀ E_Kl' : M) {c : 𝒪}
    (he₀ : B.leadConstTermEval e₀ = 1)
    (hker_cusp : LinearMap.ker B.leadConstTermEval = B.cuspMod.restrictScalars 𝒪)
    (hE : B.leadConstTermEval E_Kl' = c) :
    (M ⧸ (B.cuspMod.restrictScalars 𝒪 ⊔ Submodule.span 𝒪 {E_Kl'})) ≃ₗ[𝒪]
      (𝒪 ⧸ Ideal.span {c}) := by
  let f : M →ₗ[𝒪] (𝒪 ⧸ Ideal.span {c}) :=
    (Submodule.mkQ (Ideal.span {c})).comp B.leadConstTermEval
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨r • e₀, ?_⟩
    simp only [f, LinearMap.comp_apply, map_smul, he₀, Submodule.mkQ_apply,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hker : LinearMap.ker f = B.cuspMod.restrictScalars 𝒪 ⊔ Submodule.span 𝒪 {E_Kl'} := by
    ext x
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hr⟩
      have hcusp : x - r • E_Kl' ∈ B.cuspMod.restrictScalars 𝒪 := by
        rw [← hker_cusp, LinearMap.mem_ker, map_sub, map_smul, hE, smul_eq_mul, mul_comm, ← hr,
          sub_self]
      have hx_eq : x = (x - r • E_Kl') + r • E_Kl' := by abel
      rw [hx_eq]
      exact Submodule.add_mem_sup hcusp (Submodule.smul_mem _ r (Submodule.subset_span rfl))
    · intro hx
      rw [Submodule.mem_sup] at hx
      obtain ⟨s, hs, z, hz, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hs0 : B.leadConstTermEval s = 0 := by
        rw [← LinearMap.mem_ker, hker_cusp]
        exact hs
      refine ⟨r, ?_⟩
      rw [map_add, hs0, zero_add, map_smul, hE, smul_eq_mul, mul_comm]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

/-- Whenever `a₁(φ₁(E_Kl')) = c` is a non-zero-divisor in `𝒪`, the cusp submodule `S` and the
Eisenstein line `𝒪 · E_Kl'` intersect trivially (`S ⊓ 𝒪 · E_Kl' = ⊥`), making `S ⊕ 𝒪 · E_Kl'` an
internal direct sum inside `M`. -/
theorem KlingenBoundaryCarrier.disjoint_cuspMod_span_of_nonZeroDivisor
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (E_Kl' : M) {c : 𝒪}
    (hE : B.leadConstTermEval E_Kl' = c) (hc_reg : ∀ x y : 𝒪, c * x = c * y → x = y) :
    Disjoint (B.cuspMod.restrictScalars 𝒪) (Submodule.span 𝒪 {E_Kl'}) := by
  rw [Submodule.disjoint_def]
  intro x hx_cusp hx_span
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
  have h0 : B.leadConstTermEval (r • E_Kl') = 0 :=
    B.leadConstTermEval_eq_zero_of_mem_cuspMod hx_cusp
  rw [map_smul, hE, smul_eq_mul, mul_comm] at h0
  have hr0 : r = 0 := hc_reg r 0 (by rw [h0, mul_zero])
  rw [hr0, zero_smul]

end HidaWilesDuality

/-! ### 4. Concrete Rank-Two Modular Realization over `𝒪`, `ℤ`, and `ℤ_p`, and Unit Sharpness -/

/-- Explicit rank-two fusion Hecke `𝒪`-algebra `𝒪[τ] / (τ² - η₀ τ)` governing the Klingen–Eisenstein
and cuspidal eigenclasses at constant-term parameter `η₀ ∈ 𝒪`. -/
@[ext]
structure KlingenHeckeAlg (𝒪 : Type*) (η₀ : 𝒪) where
  /-- Scalar component `a₀` in `a₀ + a₁ τ`. -/
  constCoeff : 𝒪
  /-- Hecke generator component `a₁` in `a₀ + a₁ τ`. -/
  heckeCoeff : 𝒪

section ConcreteRealization

variable {𝒪 : Type*} [CommRing 𝒪]

instance instCommRingKlingenHeckeAlg (η₀ : 𝒪) : CommRing (KlingenHeckeAlg 𝒪 η₀) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  neg x := ⟨-x.constCoeff, -x.heckeCoeff⟩
  add x y := ⟨x.constCoeff + y.constCoeff, x.heckeCoeff + y.heckeCoeff⟩
  sub x y := ⟨x.constCoeff - y.constCoeff, x.heckeCoeff - y.heckeCoeff⟩
  mul x y := ⟨x.constCoeff * y.constCoeff,
    x.constCoeff * y.heckeCoeff + x.heckeCoeff * y.constCoeff + η₀ * x.heckeCoeff * y.heckeCoeff⟩
  nsmul n x := ⟨n • x.constCoeff, n • x.heckeCoeff⟩
  zsmul n x := ⟨n • x.constCoeff, n • x.heckeCoeff⟩
  npow n x := Nat.rec ⟨1, 0⟩ (fun _ acc ↦
    ⟨acc.constCoeff * x.constCoeff,
      acc.constCoeff * x.heckeCoeff + acc.heckeCoeff * x.constCoeff +
        η₀ * acc.heckeCoeff * x.heckeCoeff⟩) n
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · change (a.constCoeff * b.constCoeff) * c.heckeCoeff +
          (a.constCoeff * b.heckeCoeff + a.heckeCoeff * b.constCoeff +
            η₀ * a.heckeCoeff * b.heckeCoeff) * c.constCoeff +
          η₀ * (a.constCoeff * b.heckeCoeff + a.heckeCoeff * b.constCoeff +
            η₀ * a.heckeCoeff * b.heckeCoeff) * c.heckeCoeff =
        a.constCoeff * (b.constCoeff * c.heckeCoeff + b.heckeCoeff * c.constCoeff +
          η₀ * b.heckeCoeff * c.heckeCoeff) +
          a.heckeCoeff * (b.constCoeff * c.constCoeff) +
          η₀ * a.heckeCoeff * (b.constCoeff * c.heckeCoeff + b.heckeCoeff * c.constCoeff +
            η₀ * b.heckeCoeff * c.heckeCoeff)
      ring
  one_mul a := by
    ext; · exact one_mul _
    · change 1 * a.heckeCoeff + 0 * a.constCoeff + η₀ * 0 * a.heckeCoeff = a.heckeCoeff; ring
  mul_one a := by
    ext; · exact mul_one _
    · change a.constCoeff * 0 + a.heckeCoeff * 1 + η₀ * a.heckeCoeff * 0 = a.heckeCoeff; ring
  zero_mul a := by
    ext; · exact zero_mul _
    · change 0 * a.heckeCoeff + 0 * a.constCoeff + η₀ * 0 * a.heckeCoeff = 0; ring
  mul_zero a := by
    ext; · exact mul_zero _
    · change a.constCoeff * 0 + a.heckeCoeff * 0 + η₀ * a.heckeCoeff * 0 = 0; ring
  left_distrib a b c := by
    ext; · exact mul_add _ _ _
    · change a.constCoeff * (b.heckeCoeff + c.heckeCoeff) +
          a.heckeCoeff * (b.constCoeff + c.constCoeff) +
          η₀ * a.heckeCoeff * (b.heckeCoeff + c.heckeCoeff) =
        (a.constCoeff * b.heckeCoeff + a.heckeCoeff * b.constCoeff +
            η₀ * a.heckeCoeff * b.heckeCoeff) +
          (a.constCoeff * c.heckeCoeff + a.heckeCoeff * c.constCoeff +
            η₀ * a.heckeCoeff * c.heckeCoeff); ring
  right_distrib a b c := by
    ext; · exact add_mul _ _ _
    · change (a.constCoeff + b.constCoeff) * c.heckeCoeff +
          (a.heckeCoeff + b.heckeCoeff) * c.constCoeff +
          η₀ * (a.heckeCoeff + b.heckeCoeff) * c.heckeCoeff =
        (a.constCoeff * c.heckeCoeff + a.heckeCoeff * c.constCoeff +
            η₀ * a.heckeCoeff * c.heckeCoeff) +
          (b.constCoeff * c.heckeCoeff + b.heckeCoeff * c.constCoeff +
            η₀ * b.heckeCoeff * c.heckeCoeff); ring
  mul_comm a b := by
    ext; · exact mul_comm _ _
    · change a.constCoeff * b.heckeCoeff + a.heckeCoeff * b.constCoeff +
          η₀ * a.heckeCoeff * b.heckeCoeff =
        b.constCoeff * a.heckeCoeff + b.heckeCoeff * a.constCoeff +
          η₀ * b.heckeCoeff * a.heckeCoeff; ring
  npow_zero _ := rfl
  npow_succ _ _ := rfl

instance instModuleBaseKlingenHeckeAlg (η₀ : 𝒪) : Module 𝒪 (KlingenHeckeAlg 𝒪 η₀) where
  smul r x := ⟨r * x.constCoeff, r * x.heckeCoeff⟩
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

instance instAlgebraKlingenHeckeAlg (η₀ : 𝒪) : Algebra 𝒪 (KlingenHeckeAlg 𝒪 η₀) where
  algebraMap :=
    { toFun := fun r ↦ ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun r s ↦ by
        ext; · rfl
        · change (0 : 𝒪) = r * 0 + 0 * s + η₀ * 0 * 0; ring
      map_zero' := rfl
      map_add' := fun _ _ ↦ by
        ext
        · rfl
        · change (0 : 𝒪) = 0 + 0; ring }
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    ext; · rfl
    · change r * x.heckeCoeff = r * x.heckeCoeff + 0 * x.constCoeff + η₀ * 0 * x.heckeCoeff; ring

instance instModuleHeckeProd (η₀ : 𝒪) : Module (KlingenHeckeAlg 𝒪 η₀) (𝒪 × 𝒪) where
  smul t v := ((t.constCoeff + t.heckeCoeff * η₀) * v.1,
    t.constCoeff * v.2 + t.heckeCoeff * v.1)
  one_smul v := by
    ext
    · change (1 + 0 * η₀) * v.1 = v.1; ring
    · change 1 * v.2 + 0 * v.1 = v.2; ring
  mul_smul s t v := by
    ext
    · change (s.constCoeff * t.constCoeff +
          (s.constCoeff * t.heckeCoeff + s.heckeCoeff * t.constCoeff +
            η₀ * s.heckeCoeff * t.heckeCoeff) * η₀) * v.1 =
        (s.constCoeff + s.heckeCoeff * η₀) *
          ((t.constCoeff + t.heckeCoeff * η₀) * v.1); ring
    · change (s.constCoeff * t.constCoeff) * v.2 +
          (s.constCoeff * t.heckeCoeff + s.heckeCoeff * t.constCoeff +
            η₀ * s.heckeCoeff * t.heckeCoeff) * v.1 =
        s.constCoeff * (t.constCoeff * v.2 + t.heckeCoeff * v.1) +
          s.heckeCoeff * ((t.constCoeff + t.heckeCoeff * η₀) * v.1); ring
  smul_zero t := by
    ext
    · change (t.constCoeff + t.heckeCoeff * η₀) * 0 = 0; ring
    · change t.constCoeff * 0 + t.heckeCoeff * 0 = 0; ring
  smul_add t u v := by
    ext
    · change (t.constCoeff + t.heckeCoeff * η₀) * (u.1 + v.1) =
        (t.constCoeff + t.heckeCoeff * η₀) * u.1 +
          (t.constCoeff + t.heckeCoeff * η₀) * v.1; ring
    · change t.constCoeff * (u.2 + v.2) + t.heckeCoeff * (u.1 + v.1) =
        (t.constCoeff * u.2 + t.heckeCoeff * u.1) +
          (t.constCoeff * v.2 + t.heckeCoeff * v.1); ring
  add_smul s t v := by
    ext
    · change ((s.constCoeff + t.constCoeff) + (s.heckeCoeff + t.heckeCoeff) * η₀) * v.1 =
        (s.constCoeff + s.heckeCoeff * η₀) * v.1 +
          (t.constCoeff + t.heckeCoeff * η₀) * v.1; ring
    · change (s.constCoeff + t.constCoeff) * v.2 + (s.heckeCoeff + t.heckeCoeff) * v.1 =
        (s.constCoeff * v.2 + s.heckeCoeff * v.1) +
          (t.constCoeff * v.2 + t.heckeCoeff * v.1); ring
  zero_smul v := by
    ext
    · change (0 + 0 * η₀) * v.1 = 0; ring
    · change 0 * v.2 + 0 * v.1 = 0; ring

instance instScalarTowerHeckeProd (η₀ : 𝒪) :
    IsScalarTower 𝒪 (KlingenHeckeAlg 𝒪 η₀) (𝒪 × 𝒪) where
  smul_assoc r t v := by
    ext
    · change ((r * t.constCoeff) + (r * t.heckeCoeff) * η₀) * v.1 =
        r * ((t.constCoeff + t.heckeCoeff * η₀) * v.1); ring
    · change (r * t.constCoeff) * v.2 + (r * t.heckeCoeff) * v.1 =
        r * (t.constCoeff * v.2 + t.heckeCoeff * v.1); ring

/-- Explicit genus-two integral `q`-expansion embedding of the rank-two free `𝒪`-module `𝒪 × 𝒪`,
supported on `(1, 0, 0)` (Klingen boundary) and `(1, 1, 1)` (cuspidal tail). -/
@[expose]
def modelQExp : (𝒪 × 𝒪) →ₗ[𝒪] (SiegelFourierIndex → 𝒪) where
  toFun v T :=
    if T = SiegelFourierIndex.klingenEmbed 1 then v.1
    else if T = SiegelFourierIndex.stdPosDefIndex then v.2
    else 0
  map_add' u v := funext fun T ↦ by
    change (if T = SiegelFourierIndex.klingenEmbed 1 then u.1 + v.1
        else if T = SiegelFourierIndex.stdPosDefIndex then u.2 + v.2 else 0) =
      (if T = SiegelFourierIndex.klingenEmbed 1 then u.1
        else if T = SiegelFourierIndex.stdPosDefIndex then u.2 else 0) +
      (if T = SiegelFourierIndex.klingenEmbed 1 then v.1
        else if T = SiegelFourierIndex.stdPosDefIndex then v.2 else 0)
    split_ifs <;> simp
  map_smul' r v := funext fun T ↦ by
    change (if T = SiegelFourierIndex.klingenEmbed 1 then r * v.1
        else if T = SiegelFourierIndex.stdPosDefIndex then r * v.2 else 0) =
      r * (if T = SiegelFourierIndex.klingenEmbed 1 then v.1
        else if T = SiegelFourierIndex.stdPosDefIndex then v.2 else 0)
    split_ifs <;> simp

end ConcreteRealization

/-- Explicit rank-two free `𝒪`-module Klingen–Eisenstein boundary carrier over any commutative ring
`𝒪` at constant-term factor `η₀ ∈ 𝒪`, with `E_Kl = (η₀, 1)` supported on `(1, 0, 0)` and
`(1, 1, 1)` and Hecke-equivariant boundary map `φ₁(x, y) = (η₀ x, x)`. -/
@[expose]
def modelKlingenCarrier (𝒪 : Type*) [CommRing 𝒪] (η₀ : 𝒪) :
    KlingenBoundaryCarrier 𝒪 (KlingenHeckeAlg 𝒪 η₀) SiegelFourierIndex (𝒪 × 𝒪) (𝒪 × 𝒪) where
  qExp := modelQExp
  phiOne :=
    { toFun := fun v ↦ (η₀ * v.1, v.1)
      map_add' := fun u v ↦ by
        ext
        · exact mul_add η₀ u.1 v.1
        · rfl
      map_smul' := fun t v ↦ by
        ext
        · change η₀ * ((t.constCoeff + t.heckeCoeff * η₀) * v.1) =
            (t.constCoeff + t.heckeCoeff * η₀) * (η₀ * v.1); ring
        · change (t.constCoeff + t.heckeCoeff * η₀) * v.1 =
            t.constCoeff * v.1 + t.heckeCoeff * (η₀ * v.1); ring }
  ellipticLeadCoeff := LinearMap.snd 𝒪 𝒪 𝒪
  eisensteinClass := (η₀, 1)
  klingenChar :=
    { toFun := fun t ↦ t.constCoeff + t.heckeCoeff * η₀
      map_one' := by change 1 + 0 * η₀ = 1; ring
      map_mul' := fun s t ↦ by
        change s.constCoeff * t.constCoeff +
            (s.constCoeff * t.heckeCoeff + s.heckeCoeff * t.constCoeff +
              η₀ * s.heckeCoeff * t.heckeCoeff) * η₀ =
          (s.constCoeff + s.heckeCoeff * η₀) * (t.constCoeff + t.heckeCoeff * η₀); ring
      map_zero' := by change 0 + 0 * η₀ = 0; ring
      map_add' := fun s t ↦ by
        change (s.constCoeff + t.constCoeff) + (s.heckeCoeff + t.heckeCoeff) * η₀ =
          (s.constCoeff + s.heckeCoeff * η₀) + (t.constCoeff + t.heckeCoeff * η₀); ring
      commutes' := fun r ↦ by change r + 0 * η₀ = r; ring }

/-- Distinguished cusp eigenform `F_cusp = (0, 1) ∈ S` supported strictly on `(1, 1, 1)`. -/
@[expose]
def modelCuspForm (𝒪 : Type*) [CommRing 𝒪] (η₀ : 𝒪) :
    (modelKlingenCarrier 𝒪 η₀).cuspMod :=
  ⟨(0, 1), by change (η₀ * (0 : 𝒪), (0 : 𝒪)) = (0, 0); rw [mul_zero]⟩

/-- Exact equality `η_Kl = Ideal.span {η₀}`, `q`-expansion injectivity, perfect Hida–Wiles duality,
and congruence `E_Kl ≡ F_cusp (mod Ideal.span {η₀})` on `modelKlingenCarrier 𝒪 η₀`. -/
theorem congruenceIdeal_modelKlingenCarrier (𝒪 : Type*) [CommRing 𝒪] (η₀ : 𝒪) :
    Function.Injective (modelKlingenCarrier 𝒪 η₀).qExp ∧
      (modelKlingenCarrier 𝒪 η₀).constTermFactor = η₀ ∧
      (modelKlingenCarrier 𝒪 η₀).congruenceIdeal = Ideal.span {η₀} ∧
      fourierReduce (Ideal.span {η₀})
          ((modelKlingenCarrier 𝒪 η₀).qExp (modelKlingenCarrier 𝒪 η₀).eisensteinClass) =
        fourierReduce (Ideal.span {η₀})
          ((modelKlingenCarrier 𝒪 η₀).qExp (modelCuspForm 𝒪 η₀ : 𝒪 × 𝒪)) ∧
      Function.Bijective ((modelKlingenCarrier 𝒪 η₀).hidaWilesDualMap
        SiegelFourierIndex.stdPosDefIndex) := by
  have hdisj : SiegelFourierIndex.stdPosDefIndex ≠ SiegelFourierIndex.klingenEmbed 1 :=
    (SiegelFourierIndex.quadDisc_klingenEmbed_and_posDef 1).2.2.2.symm
  have hcusp_fst : ∀ v : 𝒪 × 𝒪, v ∈ (modelKlingenCarrier 𝒪 η₀).cuspMod → v.1 = 0 :=
    fun _ hv ↦ congrArg Prod.snd hv
  have hann : ∀ t : KlingenHeckeAlg 𝒪 η₀,
      t ∈ (modelKlingenCarrier 𝒪 η₀).cuspAnnihilator ↔ t.constCoeff = 0 := by
    intro t
    rw [KlingenBoundaryCarrier.cuspAnnihilator, Submodule.mem_annihilator]
    refine ⟨fun h ↦ ?_, fun ht0 v hv ↦ ?_⟩
    · have h1 := h (0, 1) (modelCuspForm 𝒪 η₀).2
      have h2 : t.constCoeff * 1 + t.heckeCoeff * 0 = 0 := congrArg Prod.snd h1
      simpa using h2
    · have hv0 : v.1 = 0 := hcusp_fst v hv
      ext
      · change (t.constCoeff + t.heckeCoeff * η₀) * v.1 = 0; rw [hv0, mul_zero]
      · change t.constCoeff * v.2 + t.heckeCoeff * v.1 = 0
        rw [ht0, hv0, zero_mul, mul_zero, add_zero]
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro u v huv
    have h1 := congrFun huv (SiegelFourierIndex.klingenEmbed 1)
    have h2 := congrFun huv SiegelFourierIndex.stdPosDefIndex
    simp only [modelKlingenCarrier, modelQExp, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
      hdisj] at h1 h2
    exact Prod.ext h1 h2
  · ext c
    rw [(modelKlingenCarrier 𝒪 η₀).mem_congruenceIdeal_iff c, Ideal.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      rw [hann t] at ht
      refine ⟨t.heckeCoeff, ?_⟩
      change t.constCoeff + t.heckeCoeff * η₀ = η₀ * t.heckeCoeff
      rw [ht]; ring
    · rintro ⟨q, rfl⟩
      refine ⟨⟨0, q⟩, (hann ⟨0, q⟩).mpr rfl, ?_⟩
      change 0 + q * η₀ = η₀ * q; ring
  · rw [(fourierReduce_eq_iff_forall_sub_mem (Ideal.span {η₀}) _ _).1]
    intro T
    simp only [modelKlingenCarrier, modelCuspForm, modelQExp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hT1 hT2
    · rw [sub_zero]; exact Ideal.mem_span_singleton_self η₀
    · rw [sub_self]; exact zero_mem _
    · rw [sub_self]; exact zero_mem _
  · refine ⟨?_, ?_⟩
    · intro F G hFG
      have h1 := congrArg (fun f ↦ f (Ideal.Quotient.mk _ 1)) hFG
      have hF1 : (modelKlingenCarrier 𝒪 η₀).hidaWilesDualMap SiegelFourierIndex.stdPosDefIndex F
          (Ideal.Quotient.mk _ 1) = (F : 𝒪 × 𝒪).2 := by
        change (modelKlingenCarrier 𝒪 η₀).qExp ((1 : KlingenHeckeAlg 𝒪 η₀) •
          (F : 𝒪 × 𝒪)) SiegelFourierIndex.stdPosDefIndex = _
        rw [one_smul]
        simp [modelKlingenCarrier, modelQExp, hdisj]
      have hG1 : (modelKlingenCarrier 𝒪 η₀).hidaWilesDualMap SiegelFourierIndex.stdPosDefIndex G
          (Ideal.Quotient.mk _ 1) = (G : 𝒪 × 𝒪).2 := by
        change (modelKlingenCarrier 𝒪 η₀).qExp ((1 : KlingenHeckeAlg 𝒪 η₀) •
          (G : 𝒪 × 𝒪)) SiegelFourierIndex.stdPosDefIndex = _
        rw [one_smul]
        simp [modelKlingenCarrier, modelQExp, hdisj]
      rw [hF1, hG1] at h1
      have hF0 : (F : 𝒪 × 𝒪).1 = 0 := hcusp_fst F F.2
      have hG0 : (G : 𝒪 × 𝒪).1 = 0 := hcusp_fst G G.2
      exact Subtype.ext (Prod.ext (hF0.trans hG0.symm) h1)
    · intro ψ
      refine ⟨⟨(0, ψ (Ideal.Quotient.mk _ 1)), (modelCuspForm 𝒪 η₀).2⟩, ?_⟩
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ht_eq : Ideal.Quotient.mk (modelKlingenCarrier 𝒪 η₀).cuspAnnihilator t =
          t.constCoeff • Ideal.Quotient.mk (modelKlingenCarrier 𝒪 η₀).cuspAnnihilator 1 := by
        have hdiff : t - t.constCoeff • (1 : KlingenHeckeAlg 𝒪 η₀) ∈
            (modelKlingenCarrier 𝒪 η₀).cuspAnnihilator := by
          rw [hann]; change t.constCoeff - t.constCoeff * 1 = 0; ring
        have hmk_smul : Ideal.Quotient.mk (modelKlingenCarrier 𝒪 η₀).cuspAnnihilator
            (t.constCoeff • (1 : KlingenHeckeAlg 𝒪 η₀)) =
            t.constCoeff • Ideal.Quotient.mk (modelKlingenCarrier 𝒪 η₀).cuspAnnihilator 1 :=
          (Ideal.Quotient.mkₐ 𝒪
            (modelKlingenCarrier 𝒪 η₀).cuspAnnihilator).toLinearMap.map_smul _ _
        rw [← hmk_smul, Ideal.Quotient.eq.mpr hdiff]
      rw [ht_eq, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      congr 1
      change (modelKlingenCarrier 𝒪 η₀).qExp ((1 : KlingenHeckeAlg 𝒪 η₀) • _)
        SiegelFourierIndex.stdPosDefIndex = _
      rw [one_smul]
      simp [modelKlingenCarrier, modelQExp, hdisj]

/-- Specialization of `modelKlingenCarrier` to `𝒪 = ℤ` at constant-term integer `m ∈ ℤ`. -/
@[expose]
def intKlingenCarrier (m : ℤ) :
    KlingenBoundaryCarrier ℤ (KlingenHeckeAlg ℤ m) SiegelFourierIndex (ℤ × ℤ) (ℤ × ℤ) :=
  modelKlingenCarrier ℤ m

/-- Exact congruence ideal `(m)` and nontrivial congruence quotient over `ℤ` for non-unit `m`. -/
theorem congruenceIdeal_intKlingenCarrier {m : ℤ} (hm : ¬ IsUnit m) :
    (intKlingenCarrier m).congruenceIdeal = Ideal.span {m} ∧
      Nontrivial (ℤ ⧸ (intKlingenCarrier m).congruenceIdeal) ∧
      0 < Module.length ℤ (ℤ ⧸ (intKlingenCarrier m).congruenceIdeal) := by
  have heq : (intKlingenCarrier m).congruenceIdeal =
      Ideal.span {(intKlingenCarrier m).constTermFactor} :=
    (congruenceIdeal_modelKlingenCarrier ℤ m).2.2.1
  have hnt := (intKlingenCarrier m).nontrivial_quotient_congruenceIdeal_of_not_isUnit heq.le hm
  exact ⟨heq, hnt.2.1, hnt.2.2⟩

/-- Specialization of `modelKlingenCarrier` to `𝒪 = ℤ_[p]` at prime-power factor `p^r`. -/
@[expose]
noncomputable def padicIntKlingenCarrier (p : ℕ) [Fact p.Prime] (r : ℕ) :
    KlingenBoundaryCarrier ℤ_[p] (KlingenHeckeAlg ℤ_[p] ((p : ℤ_[p]) ^ r)) SiegelFourierIndex
      (ℤ_[p] × ℤ_[p]) (ℤ_[p] × ℤ_[p]) :=
  modelKlingenCarrier ℤ_[p] ((p : ℤ_[p]) ^ r)

/-- Exact congruence ideal `(p^r)` and positive congruence-quotient length over `ℤ_[p]` for
`r ≥ 1`. -/
theorem congruenceIdeal_padicIntKlingenCarrier (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    (padicIntKlingenCarrier p r).congruenceIdeal = Ideal.span {(p : ℤ_[p]) ^ r} ∧
      Nontrivial (ℤ_[p] ⧸ (padicIntKlingenCarrier p r).congruenceIdeal) ∧
      0 < Module.length ℤ_[p] (ℤ_[p] ⧸ (padicIntKlingenCarrier p r).congruenceIdeal) := by
  have heq : (padicIntKlingenCarrier p r).congruenceIdeal =
      Ideal.span {(padicIntKlingenCarrier p r).constTermFactor} :=
    (congruenceIdeal_modelKlingenCarrier ℤ_[p] ((p : ℤ_[p]) ^ r)).2.2.1
  have hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self (p : ℤ_[p])
  have hp_nu : ¬ IsUnit (p : ℤ_[p]) := (IsLocalRing.mem_maximalIdeal _).mp hp_mem
  have hpow_nu : ¬ IsUnit (padicIntKlingenCarrier p r).constTermFactor := by
    change ¬ IsUnit ((p : ℤ_[p]) ^ r)
    rw [isUnit_pow_iff (by omega : r ≠ 0)]
    exact hp_nu
  have hnt := (padicIntKlingenCarrier p r).nontrivial_quotient_congruenceIdeal_of_not_isUnit
    heq.le hpow_nu
  exact ⟨heq, hnt.2.1, hnt.2.2⟩

/-- Sharpness of the non-unit divisibility hypothesis: when `η₀ ∈ 𝒪ˣ` is a unit, the congruence
ideal `η_Kl` equals `⊤`, the quotient `𝒪 ⧸ η_Kl` collapses to a subsingleton of length `0`, and no
proper ideal `I ≠ ⊤` admits a normalized cusp form `F ∈ S` congruent in Hecke eigenvalues to
`λ_Kl` modulo `I`. -/
theorem congruenceIdeal_eq_top_of_isUnit {𝒪 : Type*} [CommRing 𝒪] {η₀ : 𝒪} (hu : IsUnit η₀) :
    (modelKlingenCarrier 𝒪 η₀).congruenceIdeal = ⊤ ∧
      Subsingleton (𝒪 ⧸ (modelKlingenCarrier 𝒪 η₀).congruenceIdeal) ∧
      Module.length 𝒪 (𝒪 ⧸ (modelKlingenCarrier 𝒪 η₀).congruenceIdeal) = 0 ∧
      ∀ {I : Ideal 𝒪}, I ≠ ⊤ →
        ¬ ∃ F : (modelKlingenCarrier 𝒪 η₀).cuspMod,
          Ideal.Quotient.mk I ((modelKlingenCarrier 𝒪 η₀).qExp
              (F : 𝒪 × 𝒪) SiegelFourierIndex.stdPosDefIndex) = 1 ∧
            ∀ t : KlingenHeckeAlg 𝒪 η₀,
              t • F - (modelKlingenCarrier 𝒪 η₀).klingenChar t • F ∈
                I • (⊤ : Submodule 𝒪 (modelKlingenCarrier 𝒪 η₀).cuspMod) := by
  have htop : (modelKlingenCarrier 𝒪 η₀).congruenceIdeal = ⊤ := by
    rw [(congruenceIdeal_modelKlingenCarrier 𝒪 η₀).2.2.1]
    exact Ideal.span_singleton_eq_top.mpr hu
  have hsub : Subsingleton (𝒪 ⧸ (modelKlingenCarrier 𝒪 η₀).congruenceIdeal) := by
    rw [htop]
    infer_instance
  refine ⟨htop, hsub, @Module.length_eq_zero 𝒪 _ _ _ _ hsub, ?_⟩
  rintro I hI ⟨F, hnorm, heig⟩
  obtain ⟨u₀, rfl⟩ := hu
  let t₀ : KlingenHeckeAlg 𝒪 ↑u₀ := ⟨0, ↑u₀⁻¹⟩
  have ht₀_ann : t₀ ∈ (modelKlingenCarrier 𝒪 ↑u₀).cuspAnnihilator := by
    rw [KlingenBoundaryCarrier.cuspAnnihilator, Submodule.mem_annihilator]
    intro v hv
    have hv0 : v.1 = 0 := congrArg Prod.snd hv
    ext
    · change (0 + ↑u₀⁻¹ * ↑u₀) * v.1 = 0
      rw [hv0, mul_zero]
    · change 0 * v.2 + ↑u₀⁻¹ * v.1 = 0
      rw [hv0, zero_mul, mul_zero, add_zero]
  have hpair := pairing_mem_of_mem_ideal_smul_top (modelKlingenCarrier 𝒪 ↑u₀)
    SiegelFourierIndex.stdPosDefIndex (heig t₀) (Ideal.Quotient.mk _ 1)
  rw [map_sub, ((modelKlingenCarrier 𝒪 ↑u₀).hidaWilesPairing _ _).map_smul,
    KlingenBoundaryCarrier.hidaWilesPairing_mk_apply,
    KlingenBoundaryCarrier.hidaWilesPairing_mk_apply, one_smul, one_smul, smul_eq_mul] at hpair
  have ht₀F : ((t₀ • F : (modelKlingenCarrier 𝒪 ↑u₀).cuspMod) : 𝒪 × 𝒪) = 0 :=
    Submodule.mem_annihilator.mp ht₀_ann (F : 𝒪 × 𝒪) F.2
  have hchar : (modelKlingenCarrier 𝒪 ↑u₀).klingenChar t₀ = 1 := by
    change 0 + (↑u₀⁻¹ : 𝒪) * ↑u₀ = 1
    rw [zero_add, Units.inv_mul]
  rw [ht₀F, map_zero, Pi.zero_apply, hchar, one_mul, zero_sub] at hpair
  have hmem : (modelKlingenCarrier 𝒪 ↑u₀).qExp (F : 𝒪 × 𝒪)
      SiegelFourierIndex.stdPosDefIndex ∈ I := by
    simpa using I.neg_mem hpair
  have h01 : (0 : 𝒪 ⧸ I) = 1 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem.mpr hmem, hnorm]
  exact hI (Ideal.Quotient.subsingleton_iff.mp (subsingleton_of_zero_eq_one h01))

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenEisensteinCongruence
