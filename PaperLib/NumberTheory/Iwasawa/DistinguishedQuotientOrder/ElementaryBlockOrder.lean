/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.RingTheory.Iwasawa.VerticalBlock

import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Exact Orders of Elementary Iwasawa Modules and Mayer–Vietoris Decomposition

Over a complete discrete valuation ring $\mathcal{O}$ with maximal ideal $\mathfrak{m} = (\varpi)$
and Iwasawa algebra $\Lambda = \mathcal{O}\llbracket X \rrbracket$, this module formalizes:
1. `ElementaryIwasawaSpec`, `Carrier`, interoperability with `TauCeti.Iwasawa.Elementary`, general
   distinguished quotient invariants (`isTorsion_quotient_span_of_isDistinguishedAt`,
   `charPoly_quotient_span_of_isDistinguishedAt`), and additive `totalMu` / `totalLambda` laws.
2. `QuotSMulTop` product equivalences (`quotSMulTopProdEquiv`, `quotSMulTopPiEquiv`), unconditional
   $\nu_{p, N_0, n}$ orders, and coinvariant $\omega_{p, n}$ valuation formulas.
3. Multiplicative cardinality laws and bidirectional non-pseudo-isomorphism sharpness comparing
   $\Lambda / (P^m)$ with $(\Lambda / (P))^m$ for $m \ge 2$.
4. Ideal intersection $(\varpi^\mu) \cap (P) = (\varpi^\mu P)$, the Mayer–Vietoris
   pseudo-isomorphism $0 \to \Lambda / (\varpi^\mu P) \to \Lambda / (\varpi^\mu) \times
   \Lambda / (P) \to \Lambda / (\varpi^\mu, P) \to 0$, eventual $\omega_{p, n}$-annihilation,
   snake cancellation ($\Delta\nu = 0$), finite-kernel shift $\Delta\nu = \mu\lambda$, and
   Eisenstein witnesses.

*
  (`\label{sec:iw-elementary-block-order}`).
-/

public section

open IsLocalRing Iwasawa Polynomial PowerSeries
open scoped Pointwise Polynomial PowerSeries

namespace PaperLib.Iwasawa.ElementaryBlockOrder
private lemma smul_mk_ideal {R : Type*} [CommRing R] (I : Ideal R) (r x : R) :
    r • Ideal.Quotient.mk I x = Ideal.Quotient.mk I (r * x) := rfl

private lemma natCard_torsionBy_eq_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {g : R} (h : Submodule.torsionBy R M g = ⊥) :
    Nat.card (Submodule.torsionBy R M g) = 1 := by
  have := Submodule.subsingleton_iff_eq_bot.mpr h
  exact Nat.card_unique

private noncomputable def quotSMulTopQuotEquiv {R : Type*} [CommRing R] (I : Ideal R) (c : R) :
    QuotSMulTop c (R ⧸ I) ≃ₗ[R] R ⧸ (I ⊔ Ideal.span {c}) :=
  Submodule.quotEquivOfEq _ _
      ((Submodule.ideal_span_singleton_smul c (⊤ : Submodule R (R ⧸ I))).symm.trans
        (Ideal.smul_top_eq_map (Ideal.span {c}))) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv R ((Ideal.span {c}).map (algebraMap R (R ⧸ I))) ≪≫ₗ
    (DoubleQuot.quotQuotEquivQuotSupₐ R I (Ideal.span {c})).toLinearEquiv

private lemma isDistinguishedAt_X_sub_p (p : ℕ) [Fact p.Prime] :
    (Polynomial.X - Polynomial.C (p : ℤ_[p])).IsDistinguishedAt (maximalIdeal ℤ_[p]) := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C _⟩
  rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at hk
  subst hk
  simp [PadicInt.maximalIdeal_eq_span_p]

/-! ### 1. Explicit Elementary Iwasawa Specifications and Carrier Modules -/

/-- Explicit combinatorial specification of a torsion elementary Iwasawa module over $\mathcal{O}$.
-/
structure ElementaryIwasawaSpec (O : Type*) [CommRing O] [IsLocalRing O] where
  /-- Irreducible element $\varpi$ generating the vertical blocks $(\varpi^{\mu_i})$. -/
  uniformizer : O
  /-- Irreducibility of `uniformizer`. -/
  irreducible_uniformizer : Irreducible uniformizer
  /-- Number of vertical cyclic blocks. -/
  vertCount : ℕ
  /-- Exponents $\mu_i \in \mathbb{N}$ of the vertical cyclic blocks. -/
  vertExp : Fin vertCount → ℕ
  /-- Number of horizontal cyclic blocks. -/
  horCount : ℕ
  /-- Base polynomials $P_j \in \mathcal{O}[X]$ of the horizontal cyclic blocks. -/
  horPoly : Fin horCount → O[X]
  /-- Exponents $m_j \in \mathbb{N}$ of the horizontal cyclic blocks. -/
  horExp : Fin horCount → ℕ
  /-- Every horizontal base polynomial $P_j$ is distinguished at `maximalIdeal O`. -/
  isDistinguishedAt_horPoly : ∀ j, (horPoly j).IsDistinguishedAt (maximalIdeal O)

namespace ElementaryIwasawaSpec
section BasicSpec
variable {O : Type*} [CommRing O] [IsLocalRing O]
/-- The $i$-th vertical cyclic block $\mathcal{O}\llbracket X \rrbracket / (\varpi^{\mu_i})$. -/
abbrev VertBlock (E : ElementaryIwasawaSpec O) (i : Fin E.vertCount) : Type _ :=
  O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (E.uniformizer ^ E.vertExp i)}

/-- The $j$-th horizontal cyclic block $\mathcal{O}\llbracket X \rrbracket / (P_j^{m_j})$. -/
abbrev HorBlock (E : ElementaryIwasawaSpec O) (j : Fin E.horCount) : Type _ :=
  O⟦X⟧ ⧸ Ideal.span {((E.horPoly j ^ E.horExp j : O[X]) : O⟦X⟧)}

/-- Concrete $\mathcal{O}\llbracket X \rrbracket$-module realization of $E$. -/
abbrev Carrier (E : ElementaryIwasawaSpec O) : Type _ :=
  (∀ i : Fin E.vertCount, E.VertBlock i) × (∀ j : Fin E.horCount, E.HorBlock j)

/-- Combinatorial total $\mu$-invariant $\sum_i \mu_i$ of $E$. -/
@[expose] def totalMu (E : ElementaryIwasawaSpec O) : ℕ := ∑ i : Fin E.vertCount, E.vertExp i

/-- Combinatorial total $\lambda$-invariant $\sum_j m_j \deg P_j$ of $E$. -/
@[expose] def totalLambda (E : ElementaryIwasawaSpec O) : ℕ :=
  ∑ j : Fin E.horCount, E.horExp j * (E.horPoly j).natDegree

/-- Combinatorial total characteristic polynomial $\prod_j P_j^{m_j} \in \mathcal{O}[X]$ of $E$. -/
@[expose] noncomputable def totalCharPoly (E : ElementaryIwasawaSpec O) : O[X] :=
  ∏ j : Fin E.horCount, E.horPoly j ^ E.horExp j

/-- Canonical $\Lambda$-linear equivalence with the rank-$0$ `TauCeti.Iwasawa.Elementary` module. -/
@[expose] noncomputable def equivTauCetiElementary (E : ElementaryIwasawaSpec O) :
    E.Carrier ≃ₗ[O⟦X⟧]
      TauCeti.Iwasawa.Elementary O E.uniformizer 0 E.vertExp E.horPoly E.horExp :=
  LinearEquiv.uniqueProd.symm

/-- Every `E.Carrier` is finitely generated over $\mathcal{O}\llbracket X \rrbracket$. -/
theorem finite_carrier (E : ElementaryIwasawaSpec O) : Module.Finite O⟦X⟧ E.Carrier := inferInstance
end BasicSpec
end ElementaryIwasawaSpec

section DistinguishedInvariants
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
/-- For distinguished $G \in \mathcal{O}[X]$, $\Lambda / (G)$ is $\Lambda$-torsion. -/
theorem isTorsion_quotient_span_of_isDistinguishedAt {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) :
    Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)}) :=
  Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
    (mem_nonZeroDivisors_of_ne_zero (Polynomial.coe_eq_zero_iff.not.mpr hG.monic.ne_zero))

/-- For distinguished $G \in \mathcal{O}[X]$, $\mu_{\mathcal{O}}(\Lambda / (G)) = 0$. -/
theorem muInvariant_quotient_span_of_isDistinguishedAt {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) :
    TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)}) = 0 :=
  TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun h ↦
    TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hG.monic
      (h (Ideal.mem_span_singleton_self _))

section CompleteDVR
variable [IsAdicComplete (maximalIdeal O) O]
/-- **Characteristic polynomial of any distinguished cyclic quotient.** -/
theorem charPoly_quotient_span_of_isDistinguishedAt {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) :
    TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)}) = G := by
  let _ : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hG0 : (G : O⟦X⟧) ≠ 0 := Polynomial.coe_eq_zero_iff.not.mpr hG.monic.ne_zero
  have hchar := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ
    (isTorsion_quotient_span_of_isDistinguishedAt hG)
  rw [TauCeti.Iwasawa.charIdeal_quotient_span_singleton hG0,
    muInvariant_quotient_span_of_isDistinguishedAt hG, pow_zero, map_one, one_mul] at hchar
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hchar.symm
  exact (PowerSeries.IsWeierstrassFactorization.elim
    ⟨TauCeti.Iwasawa.isDistinguishedAt_charPoly, u.isUnit, hu.symm⟩
    ⟨hG, isUnit_one, (mul_one _).symm⟩).1

/-- **$\lambda$-invariant of any distinguished cyclic quotient.** -/
theorem lambdaInvariant_quotient_span_of_isDistinguishedAt {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) :
    TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)}) = G.natDegree := by
  rw [TauCeti.Iwasawa.lambdaInvariant_def, charPoly_quotient_span_of_isDistinguishedAt hG]
end CompleteDVR
end DistinguishedInvariants

namespace ElementaryIwasawaSpec
section CarrierInvariants
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
private lemma isTorsion_pi {R ι : Type*} [CommRing R] [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, Module.IsTorsion R (M i)) : Module.IsTorsion R (∀ i, M i) := by
  classical
  let _ := Fintype.ofFinite ι
  intro x
  choose c hc using fun i ↦ @h i (x i)
  refine ⟨∏ i : ι, c i, funext fun i ↦ ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
  rw [Pi.smul_apply, Pi.zero_apply, hq, mul_comm, mul_smul, hc i, smul_zero]

/-- `E.Carrier` is a torsion $\mathcal{O}\llbracket X \rrbracket$-module. -/
theorem isTorsion_carrier (E : ElementaryIwasawaSpec O) : Module.IsTorsion O⟦X⟧ E.Carrier := by
  refine (isTorsion_pi fun i ↦ ?_).prod (isTorsion_pi fun j ↦
    isTorsion_quotient_span_of_isDistinguishedAt ((E.isDistinguishedAt_horPoly j).pow _))
  have hne : PowerSeries.C (E.uniformizer ^ E.vertExp i) ≠ (0 : O⟦X⟧) := by
    rw [map_pow]
    exact pow_ne_zero _ (PowerSeries.prime_C_iff.mpr E.irreducible_uniformizer.prime).ne_zero
  exact Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
    (mem_nonZeroDivisors_of_ne_zero hne)

/-- **Intrinsic $\mu$-invariant of `E.Carrier`.** -/
theorem muInvariant_carrier (E : ElementaryIwasawaSpec O) :
    TauCeti.Iwasawa.muInvariant O E.Carrier = E.totalMu := by
  rw [E.equivTauCetiElementary.muInvariant_eq,
    TauCeti.Iwasawa.muInvariant_elementary E.irreducible_uniformizer 0 E.vertExp
      (fun j ↦ (E.isDistinguishedAt_horPoly j).monic) E.horExp, totalMu]

section CompleteDVR
variable [IsAdicComplete (maximalIdeal O) O]
/-- **Intrinsic characteristic polynomial of `E.Carrier`.** -/
theorem charPoly_carrier (E : ElementaryIwasawaSpec O) :
    TauCeti.Iwasawa.charPoly O E.Carrier = E.totalCharPoly := by
  rw [TauCeti.Iwasawa.charPoly_prod, TauCeti.Iwasawa.charPoly_pi, TauCeti.Iwasawa.charPoly_pi]
  simp only [TauCeti.Iwasawa.charPoly_quotient_span_C_pow E.irreducible_uniformizer,
    charPoly_quotient_span_of_isDistinguishedAt ((E.isDistinguishedAt_horPoly _).pow _),
    Finset.prod_const_one, one_mul, totalCharPoly]

/-- **Intrinsic $\lambda$-invariant of `E.Carrier`.** -/
theorem lambdaInvariant_carrier (E : ElementaryIwasawaSpec O) :
    TauCeti.Iwasawa.lambdaInvariant O E.Carrier = E.totalLambda := by
  rw [TauCeti.Iwasawa.lambdaInvariant_def, E.charPoly_carrier, totalCharPoly, totalLambda,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦
      (E.isDistinguishedAt_horPoly j).monic.pow (E.horExp j)]
  exact Finset.sum_congr rfl fun j _ ↦
    (E.isDistinguishedAt_horPoly j).monic.natDegree_pow (E.horExp j)

/-- **Characteristic ideal of `E.Carrier`.** -/
theorem charIdeal_carrier (E : ElementaryIwasawaSpec O) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ E.Carrier =
      Ideal.span {PowerSeries.C (E.uniformizer ^ E.totalMu) * (E.totalCharPoly : O⟦X⟧)} := by
  rw [TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly E.irreducible_uniformizer
      E.isTorsion_carrier, E.muInvariant_carrier, E.charPoly_carrier]
end CompleteDVR
end CarrierInvariants
end ElementaryIwasawaSpec

/-- **Structure-theorem bridge to `ElementaryIwasawaSpec`.** -/
theorem exists_isPseudoIsomorphism_elementarySpec {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {ϖ : O} (hϖ : Irreducible ϖ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    ∃ E : ElementaryIwasawaSpec O, E.uniformizer = ϖ ∧ (∀ i, E.vertExp i ≠ 0) ∧
      (∀ j, Irreducible (E.horPoly j) ∧ E.horExp j ≠ 0) ∧
      ∃ f : M →ₗ[O⟦X⟧] E.Carrier, TauCeti.Iwasawa.IsPseudoIsomorphism f := by
  obtain ⟨r, a, b, m, F, k, hm, hFk, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := M) hϖ
  have hcoker_tors := hf.isPseudoNull_coker.isTorsion
  have hE_tors : Module.IsTorsion O⟦X⟧ (TauCeti.Iwasawa.Elementary O ϖ r m F k) := fun y ↦ by
    obtain ⟨c₁, hc₁⟩ := @hcoker_tors (Submodule.Quotient.mk y)
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc₁
    obtain ⟨x, hx⟩ := hc₁
    obtain ⟨c₂, hc₂⟩ := @hM x
    refine ⟨c₂ * c₁, ?_⟩
    rw [mul_smul, Submonoid.smul_def c₁, ← hx, Submonoid.smul_def, ← map_smul,
      ← Submonoid.smul_def, hc₂, map_zero]
  have hr0 : r = 0 := by
    by_contra hr
    have hfst : Function.Surjective
        (LinearMap.fst O⟦X⟧ (Fin r → O⟦X⟧)
          ((∀ i, O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) ×
            (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)}))) := Prod.fst_surjective
    have h1_tors : Module.IsTorsion O⟦X⟧ O⟦X⟧ :=
      (hE_tors.of_surjective hfst).of_surjective
        (LinearMap.proj_surjective ⟨0, Nat.pos_of_ne_zero hr⟩)
    obtain ⟨⟨s, hs⟩, hs1⟩ := @h1_tors 1
    exact nonZeroDivisors.ne_zero hs (by simpa [Submonoid.smul_def] using hs1)
  subst hr0
  let E : ElementaryIwasawaSpec O := ⟨ϖ, hϖ, a, m, b, F, k, fun j ↦ (hFk j).1⟩
  exact ⟨E, rfl, hm, fun j ↦ ⟨(hFk j).2.1, (hFk j).2.2⟩,
    E.equivTauCetiElementary.symm.toLinearMap ∘ₗ f,
    (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective
      E.equivTauCetiElementary.symm.bijective).comp hf⟩

/-! ### 2. Product Commutation and Exact Levelwise Quotient Orders on Elementary Modules -/

section QuotSMulTopProducts
variable {R : Type*} [CommRing R] (g : R)
section BinaryProd
variable (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
/-- Canonical $R$-linear equivalence $(M \times N) / g(M \times N) \simeq_R (M / gM) \times
(N / gN)$. -/
@[expose] noncomputable def quotSMulTopProdEquiv :
    QuotSMulTop g (M × N) ≃ₗ[R] QuotSMulTop g M × QuotSMulTop g N :=
  QuotSMulTop.equivQuotTensor g (M × N) ≪≫ₗ
    TensorProduct.prodRight R R (R ⧸ Ideal.span {g}) M N ≪≫ₗ
    (QuotSMulTop.equivQuotTensor g M).symm.prodCongr (QuotSMulTop.equivQuotTensor g N).symm

/-- Multiplicativity of `Nat.card` of `QuotSMulTop g` on binary products. -/
theorem natCard_quotSMulTop_prod :
    Nat.card (QuotSMulTop g (M × N)) =
      Nat.card (QuotSMulTop g M) * Nat.card (QuotSMulTop g N) := by
  rw [Nat.card_congr (quotSMulTopProdEquiv g M N).toEquiv, Nat.card_prod]

/-- Finiteness of `QuotSMulTop g (M × N)` holds iff both factors are finite. -/
theorem finite_quotSMulTop_prod_iff :
    Finite (QuotSMulTop g (M × N)) ↔ Finite (QuotSMulTop g M) ∧ Finite (QuotSMulTop g N) := by
  rw [(quotSMulTopProdEquiv g M N).toEquiv.finite_iff]
  exact ⟨fun _ ↦ ⟨Finite.of_surjective (Prod.fst : QuotSMulTop g M × QuotSMulTop g N → _)
      Prod.fst_surjective,
    Finite.of_surjective (Prod.snd : QuotSMulTop g M × QuotSMulTop g N → _)
      Prod.snd_surjective⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Triviality of $g$-torsion on a binary product holds iff both factors have trivial $g$-torsion.
-/
theorem torsionBy_prod_eq_bot_iff :
    Submodule.torsionBy R (M × N) g = ⊥ ↔
      Submodule.torsionBy R M g = ⊥ ∧ Submodule.torsionBy R N g = ⊥ := by
  simp only [Submodule.eq_bot_iff, Submodule.mem_torsionBy_iff, Prod.forall, Prod.smul_mk,
    Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x 0 ⟨hx, smul_zero g⟩).1,
      fun y hy ↦ (h 0 y ⟨smul_zero g, hy⟩).2⟩,
    fun ⟨h₁, h₂⟩ x y ⟨hx, hy⟩ ↦ ⟨h₁ x hx, h₂ y hy⟩⟩
end BinaryProd

/-- `quotSMulTopProdEquiv` maps `[(x, y)]` to `([x], [y])`. -/
@[scoped simp]
theorem quotSMulTopProdEquiv_mk {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (x : M) (y : N) :
    quotSMulTopProdEquiv g M N (Submodule.Quotient.mk (x, y)) =
      (Submodule.Quotient.mk x, Submodule.Quotient.mk y) := by
  simp [quotSMulTopProdEquiv, QuotSMulTop.equivQuotTensor, LinearEquiv.symm_apply_eq]

/-- Canonical $R$-linear equivalence $(\prod_i M_i) / g(\prod_i M_i) \simeq_R
\prod_i (M_i / g M_i)$ over a finite index type. -/
@[expose] noncomputable def quotSMulTopPiEquiv {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    QuotSMulTop g (∀ i, M i) ≃ₗ[R] ∀ i, QuotSMulTop g (M i) := by
  classical
  exact QuotSMulTop.equivQuotTensor g (∀ i, M i) ≪≫ₗ
    TensorProduct.piRight R R (R ⧸ Ideal.span {g}) M ≪≫ₗ
    LinearEquiv.piCongrRight fun i ↦ (QuotSMulTop.equivQuotTensor g (M i)).symm

/-- `quotSMulTopPiEquiv` evaluates coordinatewise on quotient classes. -/
@[scoped simp]
theorem quotSMulTopPiEquiv_mk {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (x : ∀ i, M i) (i : ι) :
    quotSMulTopPiEquiv g M (Submodule.Quotient.mk x) i = Submodule.Quotient.mk (x i) := by
  classical
  simp [quotSMulTopPiEquiv, QuotSMulTop.equivQuotTensor, LinearEquiv.symm_apply_eq]

/-- Multiplicativity of `Nat.card` of `QuotSMulTop g` on finite products. -/
theorem natCard_quotSMulTop_pi {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Nat.card (QuotSMulTop g (∀ i, M i)) = ∏ i, Nat.card (QuotSMulTop g (M i)) := by
  rw [Nat.card_congr (quotSMulTopPiEquiv g M).toEquiv, Nat.card_pi]

/-- Finiteness of `QuotSMulTop g (∀ i, M i)` over a finite index type holds coordinatewise. -/
theorem finite_quotSMulTop_pi_iff {ι : Type*} [Finite ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Finite (QuotSMulTop g (∀ i, M i)) ↔ ∀ i, Finite (QuotSMulTop g (M i)) := by
  let _ := Fintype.ofFinite ι
  rw [(quotSMulTopPiEquiv g M).toEquiv.finite_iff]
  exact ⟨fun _ i ↦ Finite.of_surjective (fun f : ∀ j, QuotSMulTop g (M j) ↦ f i)
      (Function.surjective_eval i), fun _ ↦ Pi.finite⟩

/-- Triviality of $g$-torsion on a product holds coordinatewise. -/
theorem torsionBy_pi_eq_bot_iff {ι : Type*} (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Submodule.torsionBy R (∀ i, M i) g = ⊥ ↔ ∀ i, Submodule.torsionBy R (M i) g = ⊥ := by
  classical
  simp only [Submodule.eq_bot_iff, Submodule.mem_torsionBy_iff]
  refine ⟨fun h i x hx ↦ ?_, fun h x hx ↦ funext fun i ↦ h i (x i) (congrFun hx i)⟩
  have hsingle : g • Pi.single i x = (0 : ∀ j, M j) := funext fun k ↦ by
    rcases eq_or_ne k i with rfl | hk
    · simp [hx]
    · simp [Pi.single_eq_of_ne hk]
  simpa using congrFun (h (Pi.single i x) hsingle) i
end QuotSMulTopProducts

/-- Decomposition of `QuotSMulTop g E.Carrier` into vertical and horizontal block quotients. -/
@[expose]
noncomputable def ElementaryIwasawaSpec.quotSMulTopCarrierEquiv {O : Type*} [CommRing O]
    [IsLocalRing O] (g : O⟦X⟧) (E : ElementaryIwasawaSpec O) :
    QuotSMulTop g E.Carrier ≃ₗ[O⟦X⟧]
      (∀ i, QuotSMulTop g (E.VertBlock i)) × (∀ j, QuotSMulTop g (E.HorBlock j)) :=
  quotSMulTopProdEquiv g (∀ i, E.VertBlock i) (∀ j, E.HorBlock j) ≪≫ₗ
    (quotSMulTopPiEquiv g E.VertBlock).prodCongr (quotSMulTopPiEquiv g E.HorBlock)

private lemma natCast_mem_maximalIdeal_local (p : ℕ) (O : Type*) [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) p] : (p : O) ∈ maximalIdeal O := by
  rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]

section DVRThresholds
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
private lemma torsionBy_vert_of_isDistinguishedAt {ϖ : O} (hϖ : Irreducible ϖ) {P : O[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (m : ℕ) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m)}) (P : O⟦X⟧) = ⊥ := by
  refine PowerSeries.torsionBy_quotient_span_C_pow_eq_bot hϖ.prime (fun h0 ↦ ?_) m
  have hc := congrArg (PowerSeries.coeff P.natDegree) h0
  rw [PowerSeries.coeff_map, map_zero, Polynomial.coeff_coe, hP.monic.coeff_natDegree,
    map_one] at hc
  exact one_ne_zero hc

/-- Explicit level threshold $N_0(E) = \lambda_{\mathrm{tot}}(E) e + 1$. -/
@[expose]
noncomputable def ElementaryIwasawaSpec.nuThreshold (p : ℕ) (E : ElementaryIwasawaSpec O) : ℕ :=
  E.totalLambda * ramificationIndex p O + 1

private lemma horBlock_deg_mul_lt {p : ℕ} (E : ElementaryIwasawaSpec O) {N₀ : ℕ}
    (hN₀ : E.totalLambda * ramificationIndex p O < N₀) (j : Fin E.horCount) :
    (E.horPoly j ^ E.horExp j).natDegree * ramificationIndex p O < N₀ := by
  rw [(E.isDistinguishedAt_horPoly j).monic.natDegree_pow]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Finset.single_le_sum (f := fun j ↦ E.horExp j * (E.horPoly j).natDegree)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))) hN₀

/-- Explicit integer $\nu$-invariant $\nu_E \in \mathbb{Z}$ of `E` at `N₀ = E.nuThreshold p`. -/
@[expose]
noncomputable def ElementaryIwasawaSpec.elementaryNuInvariant (p : ℕ) [CharP (ResidueField O) p]
    (E : ElementaryIwasawaSpec O) : ℤ :=
  (padicValNat p (Nat.card (QuotSMulTop (omegaSeries p O (E.nuThreshold p)) E.Carrier)) : ℤ) -
    (residueDegree p O : ℤ) * (E.totalMu : ℤ) * (p : ℤ) ^ E.nuThreshold p -
    (residueDegree p O : ℤ) * (ramificationIndex p O : ℤ) * (E.totalLambda : ℤ) *
      (E.nuThreshold p : ℤ)

private lemma finite_quotSMulTop_omegaSeries_vert {p : ℕ} [Fact p.Prime]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) p]
    {ϖ : O} (hϖ : Irreducible ϖ) (μ n : ℕ) :
    Finite (QuotSMulTop (omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ μ)})) :=
  Nat.finite_of_card_ne_zero <| by
    rw [omegaSeries_eq_one_add_X_pow_sub_one,
      TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow_one_add_X_pow_sub_one
        hϖ Fact.out (natCast_mem_maximalIdeal_local p O) μ n]
    exact pow_ne_zero _ Nat.card_pos.ne'

/-- Finiteness of `QuotSMulTop (omegaSeries p O n) E.Carrier` holds iff every horizontal block
quotient is finite. -/
theorem finite_quotSMulTop_omegaSeries_carrier_iff {p : ℕ} [Fact p.Prime]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) p]
    (E : ElementaryIwasawaSpec O) (n : ℕ) :
    Finite (QuotSMulTop (omegaSeries p O n) E.Carrier) ↔
      ∀ j : Fin E.horCount, Finite (QuotSMulTop (omegaSeries p O n) (E.HorBlock j)) := by
  rw [finite_quotSMulTop_prod_iff, finite_quotSMulTop_pi_iff, finite_quotSMulTop_pi_iff]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨fun i ↦ finite_quotSMulTop_omegaSeries_vert E.irreducible_uniformizer (E.vertExp i) n, h⟩⟩
end DVRThresholds

section GeneralCompleteDVR
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p]

/-- **Unconditional $\nu_{p, N_0, n}$-injectivity on elementary carriers.** -/
theorem torsionBy_nuSeries_carrier_eq_bot_of_gt (E : ElementaryIwasawaSpec O) {N₀ : ℕ}
    (hN₀ : E.totalLambda * ramificationIndex p O < N₀) (n : ℕ) :
    Submodule.torsionBy O⟦X⟧ E.Carrier (nuSeries p O N₀ n) = ⊥ := by
  rw [torsionBy_prod_eq_bot_iff, torsionBy_pi_eq_bot_iff, torsionBy_pi_eq_bot_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ torsionBy_nuSeries_quotient_span_eq_bot
    ((E.isDistinguishedAt_horPoly j).pow _) (horBlock_deg_mul_lt E hN₀ j) n⟩
  rw [nuSeries_def]
  exact torsionBy_vert_of_isDistinguishedAt E.irreducible_uniformizer
    (isDistinguishedAt_nuPoly p (natCast_mem_maximalIdeal_local p O) N₀ n) (E.vertExp i)

/-- **Unconditional relative elementary order formula ($N_0 > e \lambda_{\mathrm{tot}}$).** -/
theorem natCard_quotSMulTop_nuSeries_carrier_of_gt (E : ElementaryIwasawaSpec O) {N₀ n : ℕ}
    (hN₀ : E.totalLambda * ramificationIndex p O < N₀) (hn : N₀ ≤ n) :
    Nat.card (QuotSMulTop (nuSeries p O N₀ n) E.Carrier) =
      Nat.card (ResidueField O) ^
        (E.totalMu * (p ^ n - p ^ N₀) + ramificationIndex p O * E.totalLambda * (n - N₀)) := by
  have hν_dist := isDistinguishedAt_nuPoly p (natCast_mem_maximalIdeal_local p O) N₀ n
  have hV : ∀ i : Fin E.vertCount,
      Nat.card (QuotSMulTop (nuSeries p O N₀ n) (E.VertBlock i)) =
        Nat.card (ResidueField O) ^ (E.vertExp i * (p ^ n - p ^ N₀)) := fun i ↦ by
    rw [nuSeries_def, TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow
      E.irreducible_uniformizer hν_dist.isWeierstrassFactorizationAt (E.vertExp i),
      natDegree_nuPoly p O hn]
  have hH : ∀ j : Fin E.horCount,
      Nat.card (QuotSMulTop (nuSeries p O N₀ n) (E.HorBlock j)) =
        Nat.card (ResidueField O) ^
          (ramificationIndex p O * (E.horExp j * (E.horPoly j).natDegree) * (n - N₀)) := fun j ↦ by
    rw [natCard_quotSMulTop_nuSeries_quotient_span ((E.isDistinguishedAt_horPoly j).pow _)
      (horBlock_deg_mul_lt E hN₀ j) n, (E.isDistinguishedAt_horPoly j).monic.natDegree_pow]
  rw [Nat.card_congr (E.quotSMulTopCarrierEquiv (nuSeries p O N₀ n)).toEquiv, Nat.card_prod,
    Nat.card_pi, Nat.card_pi]
  simp only [hV, hH]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add, ← Finset.sum_mul,
    ← ElementaryIwasawaSpec.totalMu, ← Finset.sum_mul, ← Finset.mul_sum,
    ← ElementaryIwasawaSpec.totalLambda]

section FiniteResidueOrders
variable [Finite (ResidueField O)]
/-- **Existential unconditional relative elementary order theorem.** -/
theorem exists_natCard_quotSMulTop_nuSeries_carrier (E : ElementaryIwasawaSpec O) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Finite (QuotSMulTop (nuSeries p O N₀ n) E.Carrier) ∧
      Nat.card (QuotSMulTop (nuSeries p O N₀ n) E.Carrier) =
        Nat.card (ResidueField O) ^
          (E.totalMu * (p ^ n - p ^ N₀) + ramificationIndex p O * E.totalLambda * (n - N₀)) := by
  refine ⟨E.nuThreshold p, fun n hn ↦ ?_⟩
  have hcard := natCard_quotSMulTop_nuSeries_carrier_of_gt E (Nat.lt_succ_self _) hn
  exact ⟨Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ Nat.card_pos.ne'), hcard⟩

/-- **Exact coinvariant $\omega_{p, n}$ injectivity and cardinality on elementary carriers.** -/
theorem natCard_quotSMulTop_omegaSeries_carrier_of_gt (E : ElementaryIwasawaSpec O) {N₀ n : ℕ}
    (hN₀ : E.totalLambda * ramificationIndex p O < N₀)
    (hfin₀ : Finite (QuotSMulTop (omegaSeries p O N₀) E.Carrier)) (hn : N₀ ≤ n) :
    Submodule.torsionBy O⟦X⟧ E.Carrier (omegaSeries p O n) = ⊥ ∧
      Finite (QuotSMulTop (omegaSeries p O n) E.Carrier) ∧
      Nat.card (QuotSMulTop (omegaSeries p O n) E.Carrier) =
        (∏ j : Fin E.horCount, Nat.card (QuotSMulTop (omegaSeries p O N₀) (E.HorBlock j))) *
          Nat.card (ResidueField O) ^
            (E.totalMu * p ^ n + ramificationIndex p O * E.totalLambda * (n - N₀)) := by
  have hH₀ := (finite_quotSMulTop_omegaSeries_carrier_iff E N₀).mp hfin₀
  have ht : Submodule.torsionBy O⟦X⟧ E.Carrier (omegaSeries p O n) = ⊥ := by
    rw [torsionBy_prod_eq_bot_iff, torsionBy_pi_eq_bot_iff, torsionBy_pi_eq_bot_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ torsionBy_omegaSeries_quotient_span_eq_bot
      ((E.isDistinguishedAt_horPoly j).pow _) (horBlock_deg_mul_lt E hN₀ j) (hH₀ j) hn⟩
    rw [omegaSeries_def]
    exact torsionBy_vert_of_isDistinguishedAt E.irreducible_uniformizer
      (isDistinguishedAt_omegaPoly p (natCast_mem_maximalIdeal_local p O) n) (E.vertExp i)
  refine ⟨ht, (finite_quotSMulTop_omegaSeries_carrier_iff E n).mpr fun j ↦
    finite_quotSMulTop_omegaSeries_quotient_span ((E.isDistinguishedAt_horPoly j).pow _)
      (horBlock_deg_mul_lt E hN₀ j) (hH₀ j) hn, ?_⟩
  have hV_card : ∀ i : Fin E.vertCount,
      Nat.card (QuotSMulTop (omegaSeries p O n) (E.VertBlock i)) =
        Nat.card (ResidueField O) ^ (E.vertExp i * p ^ n) := fun i ↦ by
    rw [omegaSeries_eq_one_add_X_pow_sub_one]
    exact TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow_one_add_X_pow_sub_one
      E.irreducible_uniformizer Fact.out (natCast_mem_maximalIdeal_local p O) (E.vertExp i) n
  have hH_card : ∀ j : Fin E.horCount,
      Nat.card (QuotSMulTop (omegaSeries p O n) (E.HorBlock j)) =
        Nat.card (QuotSMulTop (omegaSeries p O N₀) (E.HorBlock j)) *
          Nat.card (ResidueField O) ^
            (ramificationIndex p O * (E.horExp j * (E.horPoly j).natDegree) * (n - N₀)) :=
    fun j ↦ by
      rw [natCard_quotSMulTop_omegaSeries_quotient_span ((E.isDistinguishedAt_horPoly j).pow _)
          (horBlock_deg_mul_lt E hN₀ j) (hH₀ j) hn,
        (E.isDistinguishedAt_horPoly j).monic.natDegree_pow]
  rw [Nat.card_congr (E.quotSMulTopCarrierEquiv (omegaSeries p O n)).toEquiv, Nat.card_prod,
    Nat.card_pi, Nat.card_pi]
  simp only [hV_card, hH_card, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul,
    ← ElementaryIwasawaSpec.totalMu, ← Finset.sum_mul, ← Finset.mul_sum,
    ← ElementaryIwasawaSpec.totalLambda, mul_left_comm (Nat.card (ResidueField O) ^ _), ← pow_add]

/-- **Exact $p$-adic valuation formula on `E.Carrier` over $\mathcal{O}$.** -/
theorem padicValNat_natCard_quotSMulTop_omegaSeries_carrier (E : ElementaryIwasawaSpec O)
    (hfin₀ : Finite (QuotSMulTop (omegaSeries p O (E.nuThreshold p)) E.Carrier)) {n : ℕ}
    (hn : E.nuThreshold p ≤ n) :
    0 < Nat.card (QuotSMulTop (omegaSeries p O n) E.Carrier) ∧
      (padicValNat p (Nat.card (QuotSMulTop (omegaSeries p O n) E.Carrier)) : ℤ) =
        (residueDegree p O : ℤ) * (E.totalMu : ℤ) * (p : ℤ) ^ n +
          (residueDegree p O : ℤ) * (ramificationIndex p O : ℤ) * (E.totalLambda : ℤ) * (n : ℤ) +
          E.elementaryNuInvariant p := by
  rw [ElementaryIwasawaSpec.elementaryNuInvariant]
  set N₀ := E.nuThreshold p
  have hlt : E.totalLambda * ramificationIndex p O < N₀ := Nat.lt_succ_self _
  obtain ⟨_, hfin_n, h_n⟩ := natCard_quotSMulTop_omegaSeries_carrier_of_gt E hlt hfin₀ hn
  have h_0 := (natCard_quotSMulTop_omegaSeries_carrier_of_gt E hlt hfin₀ le_rfl).2.2
  have hpos_0 : 0 < Nat.card (QuotSMulTop (omegaSeries p O N₀) E.Carrier) := Nat.card_pos
  refine ⟨Nat.card_pos, ?_⟩
  have hp_le : p ^ N₀ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
  have hexp : E.totalMu * p ^ n + ramificationIndex p O * E.totalLambda * (n - N₀) =
      (E.totalMu * p ^ N₀ + ramificationIndex p O * E.totalLambda * (N₀ - N₀)) +
        (E.totalMu * (p ^ n - p ^ N₀) + ramificationIndex p O * E.totalLambda * (n - N₀)) := by
    rw [Nat.sub_self, mul_zero, add_zero]
    conv_lhs => rw [(Nat.add_sub_of_le hp_le).symm]
    ring
  have hratio : Nat.card (QuotSMulTop (omegaSeries p O n) E.Carrier) =
      p ^ (residueDegree p O *
          (E.totalMu * (p ^ n - p ^ N₀) + ramificationIndex p O * E.totalLambda * (n - N₀))) *
        Nat.card (QuotSMulTop (omegaSeries p O N₀) E.Carrier) := by
    rw [h_n, h_0, hexp, pow_add, natCard_residueField_eq_pow_residueDegree p O, ← pow_mul]
    ring
  rw [hratio, Nat.padicValNat_def,
    multiplicity_base_pow_mul (Fact.out : p.Prime).one_lt hpos_0.ne', ← Nat.padicValNat_def]
  push_cast [hp_le, hn]
  ring
end FiniteResidueOrders
end GeneralCompleteDVR

/-- **Existential $p$-adic valuation formula on `E.Carrier` over $\mathbb{Z}_p$.** -/
theorem exists_padicValNat_natCard_quotSMulTop_omegaSeries_carrier_padicInt (p : ℕ) [Fact p.Prime]
    (E : ElementaryIwasawaSpec ℤ_[p])
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) E.Carrier)) :
    ∃ (N₀ : ℕ) (ν_E : ℤ), ∀ n ≥ N₀,
      0 < Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) E.Carrier) ∧
      (padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) E.Carrier)) : ℤ) =
        (E.totalMu : ℤ) * (p : ℤ) ^ n + (E.totalLambda : ℤ) * (n : ℤ) + ν_E := by
  refine ⟨E.nuThreshold p, E.elementaryNuInvariant p, fun n hn ↦ ?_⟩
  simpa only [residueDegree_padicInt p, ramificationIndex_padicInt p, Nat.cast_one, one_mul] using
    padicValNat_natCard_quotSMulTop_omegaSeries_carrier (p := p) E (hfin _) hn

/-! ### 3. Power-of-Distinguished Block Law $\Lambda / (P^m)$ vs.\ $(\Lambda / (P))^m$ -/

section MonicFiltration
variable {O : Type*} [CommRing O]
/-- Horizontal power quotient $\mathcal{O}\llbracket X \rrbracket / (P^m)$. -/
abbrev HorPowBlock (P : O[X]) (m : ℕ) : Type _ := O⟦X⟧ ⧸ Ideal.span {((P ^ m : O[X]) : O⟦X⟧)}

/-- Simple horizontal quotient $\mathcal{O}\llbracket X \rrbracket / (P)$. -/
abbrev HorSimpleBlock (P : O[X]) : Type _ := O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)}

/-- Multiplication by $P$ as a $\Lambda$-linear map $\Lambda / (P^m) \to \Lambda / (P^{m + 1})$. -/
@[expose]
noncomputable def powSuccIncl (P : O[X]) (m : ℕ) : HorPowBlock P m →ₗ[O⟦X⟧] HorPowBlock P (m + 1) :=
  Submodule.mapQ _ _ (LinearMap.lsmul O⟦X⟧ O⟦X⟧ (P : O⟦X⟧)) (Ideal.span_le.mpr fun x hx ↦ by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine Submodule.mem_comap.mpr (Ideal.mem_span_singleton.mpr ⟨1, ?_⟩)
    rw [LinearMap.lsmul_apply, smul_eq_mul, pow_succ', Polynomial.coe_mul, mul_one])

/-- Canonical reduction $\Lambda / (P^{m + 1}) \to \Lambda / (P)$. -/
@[expose] noncomputable def powSuccProj (P : O[X]) (m : ℕ) :
    HorPowBlock P (m + 1) →ₗ[O⟦X⟧] HorSimpleBlock P :=
  Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr
    ⟨((P ^ m : O[X]) : O⟦X⟧), by rw [pow_succ', Polynomial.coe_mul]⟩)

/-- Action of `powSuccIncl` on quotient classes. -/
@[scoped simp]
theorem powSuccIncl_mk (P : O[X]) (m : ℕ) (x : O⟦X⟧) :
    powSuccIncl P m (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ ((P : O⟦X⟧) * x) := rfl

/-- Action of `powSuccProj` on quotient classes. -/
@[scoped simp]
theorem powSuccProj_mk (P : O[X]) (m : ℕ) (x : O⟦X⟧) :
    powSuccProj P m (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

/-- Canonical reduction `powSuccProj P m` is surjective. -/
theorem powSuccProj_surjective (P : O[X]) (m : ℕ) : Function.Surjective (powSuccProj P m) :=
  fun y ↦ let ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y
    ⟨Ideal.Quotient.mk _ x, hx⟩

/-- Exactness at the middle term of
$0 \to \Lambda / (P^m) \to \Lambda / (P^{m + 1}) \to \Lambda / (P) \to 0$. -/
theorem exact_powSuccIncl_powSuccProj (P : O[X]) (m : ℕ) :
    Function.Exact (powSuccIncl P m) (powSuccProj P m) := fun y ↦ by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [powSuccProj_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨Ideal.Quotient.mk _ q, hq ▸ rfl⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [powSuccIncl_mk, Ideal.Quotient.eq] at hz
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hz
  refine ⟨q - ((P ^ m : O[X]) : O⟦X⟧) * r, ?_⟩
  rw [pow_succ', Polynomial.coe_mul] at hr
  linear_combination -hr

section DomainFiltration
variable [IsDomain O] {P : O[X]}
/-- Over an integral domain $\mathcal{O}$, if $P$ is monic, then `powSuccIncl` is injective. -/
theorem powSuccIncl_injective (hP : P.Monic) (m : ℕ) : Function.Injective (powSuccIncl P m) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [LinearMap.mem_ker, powSuccIncl_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hy
  obtain ⟨q, hq⟩ := hy
  have hP0 : (P : O⟦X⟧) ≠ 0 := Polynomial.coe_eq_zero_iff.not.mpr hP.ne_zero
  have hmul : (P : O⟦X⟧) * x = (P : O⟦X⟧) * (((P ^ m : O[X]) : O⟦X⟧) * q) := by
    rw [← mul_assoc, ← Polynomial.coe_mul, ← pow_succ', hq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr ⟨q, mul_left_cancel₀ hP0 hmul⟩)

/-- **Inductive $g$-injectivity on $\Lambda / (P^m)$.** -/
theorem torsionBy_quotient_span_pow_eq_bot (hP : P.Monic) {g : O⟦X⟧}
    (hg : Submodule.torsionBy O⟦X⟧ (HorSimpleBlock P) g = ⊥) (m : ℕ) :
    Submodule.torsionBy O⟦X⟧ (HorPowBlock P m) g = ⊥ := by
  induction m with
  | zero =>
    have : Subsingleton (HorPowBlock P 0) := by
      rw [HorPowBlock, pow_zero, Polynomial.coe_one, Ideal.span_singleton_one]
      infer_instance
    exact Submodule.subsingleton_iff_eq_bot.mp inferInstance
  | succ m ih =>
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_torsionBy_iff] at hy
    have hproj : powSuccProj P m y ∈ Submodule.torsionBy O⟦X⟧ _ g := by
      rw [Submodule.mem_torsionBy_iff, ← map_smul, hy, map_zero]
    rw [hg, Submodule.mem_bot] at hproj
    obtain ⟨z, rfl⟩ := (exact_powSuccIncl_powSuccProj P m y).mp hproj
    have hgz : z ∈ Submodule.torsionBy O⟦X⟧ _ g :=
      (Submodule.mem_torsionBy_iff _ _).mpr
        ((powSuccIncl_injective hP m) (by rw [map_smul, hy, map_zero]))
    rw [ih, Submodule.mem_bot] at hgz
    rw [hgz, map_zero]

/-- **Power-of-distinguished block cardinality law.** -/
theorem natCard_quotSMulTop_quotient_span_pow (hP : P.Monic) {g : O⟦X⟧}
    (hg : Submodule.torsionBy O⟦X⟧ (HorSimpleBlock P) g = ⊥) (m : ℕ) :
    Nat.card (QuotSMulTop g (HorPowBlock P m)) = (Nat.card (QuotSMulTop g (HorSimpleBlock P))) ^ m ∧
    Nat.card (QuotSMulTop g (HorPowBlock P m)) =
      Nat.card (QuotSMulTop g (Fin m → HorSimpleBlock P)) := by
  suffices hpow : Nat.card (QuotSMulTop g (HorPowBlock P m)) =
      (Nat.card (QuotSMulTop g (HorSimpleBlock P))) ^ m by
    exact ⟨hpow, by rw [hpow, natCard_quotSMulTop_pi, Finset.prod_const, Finset.card_fin]⟩
  induction m with
  | zero =>
    have : Subsingleton (HorPowBlock P 0) := by
      rw [HorPowBlock, pow_zero, Polynomial.coe_one, Ideal.span_singleton_one]
      infer_instance
    have : Subsingleton (QuotSMulTop g (HorPowBlock P 0)) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦
        congrArg Submodule.Quotient.mk (Subsingleton.elim x y)⟩
    exact Nat.card_unique.trans (Nat.pow_zero _).symm
  | succ m ih =>
    have hsix := TauCeti.natCard_torsionBy_mul_natCard_quotSMulTop_of_exact g
      (exact_powSuccIncl_powSuccProj P m) (powSuccIncl_injective hP m) (powSuccProj_surjective P m)
    rw [natCard_torsionBy_eq_one (torsionBy_quotient_span_pow_eq_bot hP hg m),
      natCard_torsionBy_eq_one hg,
      natCard_torsionBy_eq_one (torsionBy_quotient_span_pow_eq_bot hP hg (m + 1)),
      one_mul, one_mul, one_mul, ih] at hsix
    rw [Nat.pow_succ]
    exact hsix
end DomainFiltration
end MonicFiltration

section DistinguishedPowerFiniteness
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] {P : O[X]}

/-- For distinguished $P \in \mathcal{O}[X]$ and $m \neq 0$, `O⟦X⟧ ⧸ (P^m, g)` is finite iff
`O⟦X⟧ ⧸ (P, g)` is finite. -/
theorem finite_quotSMulTop_quotient_span_pow_iff [Infinite O]
    (hP : P.IsDistinguishedAt (maximalIdeal O)) {m : ℕ} (hm : m ≠ 0) (g : O⟦X⟧) :
    Finite (QuotSMulTop g (HorPowBlock P m)) ↔ Finite (QuotSMulTop g (HorSimpleBlock P)) := by
  refine ⟨fun _ ↦ ?_, fun hfin_1 ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
    exact Finite.of_surjective _ (QuotSMulTop.map_surjective g (powSuccProj_surjective P k))
  · have H₁ := hP.isWeierstrassFactorizationAt
    have Hm := (hP.pow m).isWeierstrassFactorizationAt
    rw [Hm.finite_quotSMulTop_iff, ← Hm.torsionBy_eq_bot_iff]
    exact torsionBy_quotient_span_pow_eq_bot hP.monic
      ((H₁.torsionBy_eq_bot_iff g).mpr ((H₁.finite_quotSMulTop_iff g).mp hfin_1)) m

/-- **Exact $\omega_{p, n}$-cardinality law on $\Lambda / (P^m)$.** -/
theorem natCard_quotSMulTop_omegaSeries_quotient_span_pow {p : ℕ}
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (m n : ℕ)
    (hfin : Finite (QuotSMulTop (omegaSeries p O n) (HorSimpleBlock P))) :
    Finite (QuotSMulTop (omegaSeries p O n) (HorPowBlock P m)) ∧
      Nat.card (QuotSMulTop (omegaSeries p O n) (HorPowBlock P m)) =
        (Nat.card (QuotSMulTop (omegaSeries p O n) (HorSimpleBlock P))) ^ m := by
  have H₁ := hP.isWeierstrassFactorizationAt
  have ht1 := (H₁.torsionBy_eq_bot_iff _).mpr ((H₁.finite_quotSMulTop_iff _).mp hfin)
  have hcard := (natCard_quotSMulTop_quotient_span_pow hP.monic ht1 m).1
  exact ⟨Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ Nat.card_pos.ne'), hcard⟩
end DistinguishedPowerFiniteness

/-- **Sharpness (non-isomorphism of $\Lambda / (P^m)$ and $(\Lambda / (P))^m$).** -/
theorem not_nonempty_linearEquiv_quotient_span_pow_pi {O : Type*} [CommRing O] [IsDomain O]
    [IsLocalRing O] {P : O[X]} (hP : P.IsDistinguishedAt (maximalIdeal O))
    (hdeg : 0 < P.natDegree) {m : ℕ} (hm : 2 ≤ m) :
    ¬ Nonempty (HorPowBlock P m ≃ₗ[O⟦X⟧] (Fin m → HorSimpleBlock P)) := by
  rintro ⟨e⟩
  have hkill : ∀ y : Fin m → HorSimpleBlock P, (P : O⟦X⟧) • y = 0 := fun y ↦ funext fun i ↦ by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (y i)
    rw [Pi.smul_apply, ← hf, smul_mk_ideal, Pi.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨f, rfl⟩)
  have h1 : (P : O⟦X⟧) • Ideal.Quotient.mk (Ideal.span {((P ^ m : O[X]) : O⟦X⟧)}) 1 = 0 :=
    e.injective (by rw [map_smul, hkill, map_zero])
  rw [smul_mk_ideal, mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  obtain ⟨q, hq⟩ := h1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hP0 : (P : O⟦X⟧) ≠ 0 := Polynomial.coe_eq_zero_iff.not.mpr hP.monic.ne_zero
  have hmul : (P : O⟦X⟧) * 1 = (P : O⟦X⟧) * (((P ^ (k + 1) : O[X]) : O⟦X⟧) * q) := by
    rw [mul_one, ← mul_assoc, ← Polynomial.coe_mul, ← pow_succ']
    exact hq
  have hone : ((P ^ (k + 1) : O[X]) : O⟦X⟧) * q = 1 := (mul_left_cancel₀ hP0 hmul).symm
  have hunit : IsUnit (((P ^ (k + 1) : O[X]) : O⟦X⟧)) := ⟨⟨_, q, hone, mul_comm _ q ▸ hone⟩, rfl⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe] at hunit
  refine (mem_maximalIdeal _).mp ((hP.pow (k + 1)).1.mem ?_) hunit
  rw [hP.monic.natDegree_pow]
  exact Nat.mul_pos (Nat.succ_pos k) hdeg

section LocalizedSharpness
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {P : O[X]}
private lemma not_localized_equiv_pow_pi (hP : P.IsDistinguishedAt (maximalIdeal O))
    (hirr : Irreducible P) {m : ℕ} (hm : 2 ≤ m) (𝔭 : PrimeSpectrum O⟦X⟧)
    (h𝔭 : 𝔭.asIdeal = Ideal.span {(P : O⟦X⟧)})
    (e : LocalizedModule 𝔭.asIdeal.primeCompl (HorPowBlock P m) ≃ₗ[O⟦X⟧]
      LocalizedModule 𝔭.asIdeal.primeCompl (Fin m → HorSimpleBlock P)) : False := by
  have hP_prime : Prime (P : O⟦X⟧) := hP.prime_coe_iff.mpr hirr.prime
  have hP_kill : ∀ z : LocalizedModule 𝔭.asIdeal.primeCompl (Fin m → HorSimpleBlock P),
      (P : O⟦X⟧) • z = 0 := fun z ↦
    LocalizedModule.induction_on (fun y t ↦ by
      have hy : (P : O⟦X⟧) • y = 0 := funext fun i ↦ by
        obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (y i)
        rw [Pi.smul_apply, ← hg, smul_mk_ideal, Pi.zero_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩)
      rw [LocalizedModule.smul'_mk, hy, LocalizedModule.zero_mk]) z
  let x₀ : HorPowBlock P m := Ideal.Quotient.mk _ 1
  have hloc0 : LocalizedModule.mk ((P : O⟦X⟧) • x₀) (1 : 𝔭.asIdeal.primeCompl) = 0 :=
    e.injective (by rw [← LocalizedModule.smul'_mk, map_smul, hP_kill, map_zero])
  rw [← LocalizedModule.mkLinearMap_apply] at hloc0
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff 𝔭.asIdeal.primeCompl (LocalizedModule.mkLinearMap _ _)).mp hloc0
  have hsP : (s : O⟦X⟧) • ((P : O⟦X⟧) • x₀) = 0 := hs
  change (s : O⟦X⟧) • ((P : O⟦X⟧) • Ideal.Quotient.mk _ 1) = 0 at hsP
  rw [smul_mk_ideal, mul_one, smul_mk_ideal, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hsP
  obtain ⟨q, hq⟩ := hsP
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ', Polynomial.coe_mul] at hq
  have hmul : (P : O⟦X⟧) * (s : O⟦X⟧) =
      (P : O⟦X⟧) * (((P ^ (k + 1) : O[X]) : O⟦X⟧) * q) := by linear_combination hq
  have hs_eq : (s : O⟦X⟧) = ((P ^ (k + 1) : O[X]) : O⟦X⟧) * q :=
    mul_left_cancel₀ hP_prime.ne_zero hmul
  have hs_mem : (s : O⟦X⟧) ∈ Ideal.span {(P : O⟦X⟧)} := by
    refine Ideal.mem_span_singleton.mpr ⟨((P ^ k : O[X]) : O⟦X⟧) * q, ?_⟩
    rw [← mul_assoc, ← Polynomial.coe_mul, ← pow_succ', hs_eq]
  rw [← h𝔭] at hs_mem
  exact s.2 hs_mem

/-- **Sharpness (no forward pseudo-isomorphism $\Lambda / (P^m) \to (\Lambda / (P))^m$).** -/
theorem not_isPseudoIsomorphism_quotient_span_pow_to_pi
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (hirr : Irreducible P) {m : ℕ} (hm : 2 ≤ m)
    (f : HorPowBlock P m →ₗ[O⟦X⟧] (Fin m → HorSimpleBlock P)) :
    ¬ TauCeti.Iwasawa.IsPseudoIsomorphism f := fun hf ↦ by
  have hP_prime : Prime (P : O⟦X⟧) := hP.prime_coe_iff.mpr hirr.prime
  let 𝔭 : PrimeSpectrum O⟦X⟧ :=
    ⟨Ideal.span {(P : O⟦X⟧)}, (Ideal.span_singleton_prime hP_prime.ne_zero).mpr hP_prime⟩
  exact not_localized_equiv_pow_pi hP hirr hm 𝔭 rfl
    (LinearEquiv.ofBijective _ (hf.bijective_localizedModule_map 𝔭
      (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hP_prime.ne_zero) hP_prime.not_isUnit).le))

/-- **Sharpness (no reverse pseudo-isomorphism $(\Lambda / (P))^m \to \Lambda / (P^m)$).** -/
theorem not_isPseudoIsomorphism_pi_to_quotient_span_pow
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (hirr : Irreducible P) {m : ℕ} (hm : 2 ≤ m)
    (g : (Fin m → HorSimpleBlock P) →ₗ[O⟦X⟧] HorPowBlock P m) :
    ¬ TauCeti.Iwasawa.IsPseudoIsomorphism g := fun hg ↦ by
  have hP_prime : Prime (P : O⟦X⟧) := hP.prime_coe_iff.mpr hirr.prime
  have hI_prime : (Ideal.span {(P : O⟦X⟧)}).IsPrime :=
    (Ideal.span_singleton_prime hP_prime.ne_zero).mpr hP_prime
  let 𝔭 : PrimeSpectrum O⟦X⟧ := ⟨Ideal.span {(P : O⟦X⟧)}, hI_prime⟩
  let eL : LocalizedModule 𝔭.asIdeal.primeCompl (Fin m → HorSimpleBlock P) ≃ₗ[O⟦X⟧]
      LocalizedModule 𝔭.asIdeal.primeCompl (HorPowBlock P m) :=
    LinearEquiv.ofBijective _ (hg.bijective_localizedModule_map 𝔭
      (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hP_prime.ne_zero) hP_prime.not_isUnit).le)
  exact not_localized_equiv_pow_pi hP hirr hm 𝔭 rfl eL.symm
end LocalizedSharpness

/-- **Concrete sharpness witness over $\mathbb{Z}_p\llbracket X \rrbracket$.** -/
theorem padicInt_power_vs_product_same_orders_not_pseudoIsomorphic (p : ℕ) [Fact p.Prime]
    (hp : Odd p) :
    let P : ℤ_[p][X] := Polynomial.X - Polynomial.C (p : ℤ_[p])
    (∀ n : ℕ,
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (HorPowBlock P 2)) = p ^ (2 * n + 2) ∧
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (Fin 2 → HorSimpleBlock P)) =
        p ^ (2 * n + 2)) ∧
    (∀ f : HorPowBlock P 2 →ₗ[ℤ_[p]⟦X⟧] (Fin 2 → HorSimpleBlock P),
      ¬ TauCeti.Iwasawa.IsPseudoIsomorphism f) ∧
    (∀ g : (Fin 2 → HorSimpleBlock P) →ₗ[ℤ_[p]⟦X⟧] HorPowBlock P 2,
      ¬ TauCeti.Iwasawa.IsPseudoIsomorphism g) := by
  intro P
  have hP := isDistinguishedAt_X_sub_p p
  have hirr : Irreducible P := Polynomial.irreducible_X_sub_C (p : ℤ_[p])
  refine ⟨fun n ↦ ?_,
    not_isPseudoIsomorphism_quotient_span_pow_to_pi hP hirr (le_refl 2),
    not_isPseudoIsomorphism_pi_to_quotient_span_pow hP hirr (le_refl 2)⟩
  obtain ⟨hfin1, hcard1, _⟩ := (padicInt_horizontal_growth_witness p hp).2.2.2.2 n
  obtain ⟨_, hcard_sq⟩ := natCard_quotSMulTop_omegaSeries_quotient_span_pow hP 2 n hfin1
  have hexp : (p ^ (n + 1)) ^ 2 = p ^ (2 * n + 2) := by
    rw [← pow_mul]
    congr 1
    ring
  exact ⟨by rw [hcard_sq, hcard1, hexp],
    by rw [natCard_quotSMulTop_pi, Finset.prod_const, Finset.card_fin, hcard1, hexp]⟩

/-! ### 4. Mayer–Vietoris Pseudo-Isomorphism and Direct-Sum vs.\ Joint-Ideal Dichotomy -/

section IdealAndExactness
variable {O : Type*} [CommRing O]
/-- Joint quotient $\mathcal{O}\llbracket X \rrbracket / (\varpi^\mu, P)$. -/
abbrev JointBlock (ϖ : O) (μ : ℕ) (P : O[X]) : Type _ :=
  O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ μ), (P : O⟦X⟧)}

/-- Split product $\Lambda / (\varpi^\mu) \times \Lambda / (P)$. -/
abbrev SplitBlock (ϖ : O) (μ : ℕ) (P : O[X]) : Type _ :=
  (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ μ)}) × (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)})

/-- Diagonal reduction $\Lambda / (\varpi^\mu P) \to \Lambda / (\varpi^\mu) \times \Lambda / (P)$.
-/
@[expose] noncomputable def mayerVietorisInl (ϖ : O) (μ : ℕ) (P : O[X]) :
    (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ μ) * (P : O⟦X⟧)}) →ₗ[O⟦X⟧] SplitBlock ϖ μ P :=
  (Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr ⟨(P : O⟦X⟧), rfl⟩)).prod
    (Submodule.factor
      (Ideal.span_singleton_le_span_singleton.mpr ⟨PowerSeries.C (ϖ ^ μ), mul_comm _ _⟩))

/-- Signed difference $\Lambda / (\varpi^\mu) \times \Lambda / (P) \to \Lambda / (\varpi^\mu, P)$.
-/
@[expose] noncomputable def mayerVietorisSub (ϖ : O) (μ : ℕ) (P : O[X]) :
    SplitBlock ϖ μ P →ₗ[O⟦X⟧] JointBlock ϖ μ P :=
  Submodule.factor ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))) ∘ₗ
      LinearMap.fst O⟦X⟧ _ _ -
    Submodule.factor ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))) ∘ₗ
      LinearMap.snd O⟦X⟧ _ _

/-- Action of `mayerVietorisInl` on quotient classes. -/
@[scoped simp]
theorem mayerVietorisInl_mk (ϖ : O) (μ : ℕ) (P : O[X]) (x : O⟦X⟧) :
    mayerVietorisInl ϖ μ P (Ideal.Quotient.mk _ x) =
      (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) := rfl

/-- Action of `mayerVietorisSub` on pairs of quotient classes. -/
@[scoped simp]
theorem mayerVietorisSub_mk (ϖ : O) (μ : ℕ) (P : O[X]) (a b : O⟦X⟧) :
    mayerVietorisSub ϖ μ P (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ (a - b) :=
  (map_sub (Ideal.Quotient.mk (Ideal.span {PowerSeries.C (ϖ ^ μ), (P : O⟦X⟧)})) a b).symm

/-- `mayerVietorisSub` is surjective. -/
theorem mayerVietorisSub_surjective (ϖ : O) (μ : ℕ) (P : O[X]) :
    Function.Surjective (mayerVietorisSub ϖ μ P) := fun z ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨(Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ 0), by rw [mayerVietorisSub_mk, sub_zero]⟩

/-- Exactness at the middle term of the Mayer–Vietoris sequence. -/
theorem exact_mayerVietorisInl_mayerVietorisSub (ϖ : O) (μ : ℕ) (P : O[X]) :
    Function.Exact (mayerVietorisInl ϖ μ P) (mayerVietorisSub ϖ μ P) := by
  rintro ⟨qa, qb⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective qa
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective qb
  rw [mayerVietorisSub_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_insert, Submodule.mem_sup]
  refine ⟨fun ⟨v, hv, h, hh, hvh⟩ ↦ ⟨Ideal.Quotient.mk _ (a - v), ?_⟩, fun ⟨qx, hqx⟩ ↦ ?_⟩
  · rw [mayerVietorisInl_mk, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq]
    exact ⟨show a - v - a ∈ _ from (show a - v - a = -v by ring) ▸ neg_mem hv,
      show a - v - b ∈ _ from (show a - v - b = h by linear_combination -hvh) ▸ hh⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective qx
    rw [mayerVietorisInl_mk, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq] at hqx
    exact ⟨a - x, (show -(x - a) = a - x by ring) ▸ neg_mem hqx.1, x - b, hqx.2, by ring⟩

section DVRJointProperties
variable [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {P : O[X]}
/-- **Regularity of distinguished polynomials on vertical blocks.** -/
theorem isSMulRegular_quotient_span_C_pow_of_isDistinguishedAt (hϖ : Irreducible ϖ)
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ : ℕ) :
    IsSMulRegular (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ μ)}) (P : O⟦X⟧) :=
  (isSMulRegular_iff_torsionBy_eq_bot _ _).mpr (torsionBy_vert_of_isDistinguishedAt hϖ hP μ)

/-- **Vertical-horizontal ideal intersection identity $(\varpi^\mu) \cap (P) = (\varpi^\mu P)$.** -/
theorem span_C_pow_inf_span_coe_eq_span_mul (hϖ : Irreducible ϖ)
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ : ℕ) :
    Ideal.span {PowerSeries.C (ϖ ^ μ)} ⊓ Ideal.span {(P : O⟦X⟧)} =
      Ideal.span {PowerSeries.C (ϖ ^ μ) * (P : O⟦X⟧)} := by
  refine le_antisymm (fun x ⟨hxV, hxH⟩ ↦ ?_) (le_inf
    (Ideal.span_singleton_le_span_singleton.mpr ⟨(P : O⟦X⟧), rfl⟩)
    (Ideal.span_singleton_le_span_singleton.mpr ⟨PowerSeries.C (ϖ ^ μ), mul_comm _ _⟩))
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hxH
  have hg0 : Ideal.Quotient.mk (Ideal.span {PowerSeries.C (ϖ ^ μ)}) g = 0 :=
    isSMulRegular_quotient_span_C_pow_of_isDistinguishedAt hϖ hP μ <| by
      change Ideal.Quotient.mk _ ((P : O⟦X⟧) * g) = (P : O⟦X⟧) • (0 : O⟦X⟧ ⧸ _)
      rw [smul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hxV
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hg0)
  exact Ideal.mem_span_singleton.mpr ⟨h, by ring⟩

/-- **Injectivity of `mayerVietorisInl`.** -/
theorem mayerVietorisInl_injective (hϖ : Irreducible ϖ)
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ : ℕ) :
    Function.Injective (mayerVietorisInl ϖ μ P) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro qx hqx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective qx
  rw [LinearMap.mem_ker, mayerVietorisInl_mk, Prod.mk_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem] at hqx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((span_C_pow_inf_span_coe_eq_span_mul hϖ hP μ) ▸ hqx)

/-- **Pseudo-nullity of $\mathcal{O}\llbracket X \rrbracket / (\varpi^\mu, P)$.** -/
theorem isPseudoNull_quotient_span_C_pow_pair (hϖ : Irreducible ϖ)
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ : ℕ) :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (JointBlock ϖ μ P) := by
  rw [TauCeti.Iwasawa.isPseudoNull_quotient_iff]
  intro 𝔭 h𝔭
  have hC_mem : PowerSeries.C (ϖ ^ μ) ∈ 𝔭.asIdeal := h𝔭 (Ideal.subset_span (by simp))
  have hP_mem : (P : O⟦X⟧) ∈ 𝔭.asIdeal := h𝔭 (Ideal.subset_span (by simp))
  rcases Nat.eq_zero_or_pos μ with rfl | _
  · rw [pow_zero, map_one] at hC_mem
    exact False.elim (𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hC_mem isUnit_one))
  · rw [map_pow] at hC_mem
    have hC : Prime (PowerSeries.C ϖ) := PowerSeries.prime_C_iff.mpr hϖ.prime
    have : (Ideal.span {PowerSeries.C ϖ}).IsPrime :=
      (Ideal.span_singleton_prime hC.ne_zero).mpr hC
    have hht1 : (Ideal.span {PowerSeries.C ϖ}).height = 1 :=
      Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hC.ne_zero) hC.not_isUnit
    have hlt : Ideal.span {PowerSeries.C ϖ} < 𝔭.asIdeal :=
      lt_of_le_of_ne
        ((Ideal.span_singleton_le_iff_mem _).mpr (𝔭.isPrime.mem_of_pow_mem μ hC_mem)) fun h ↦
          TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hP.monic
            ((TauCeti.Iwasawa.verticalPrime_asIdeal_eq_span hϖ).symm ▸ h.symm ▸ hP_mem)
    have : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
    simpa only [hht1] using Ideal.height_strict_mono_of_isPrime hlt

/-- **Mayer–Vietoris pseudo-isomorphism theorem.** -/
theorem isPseudoIsomorphism_mayerVietorisInl (hϖ : Irreducible ϖ)
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ : ℕ) :
    TauCeti.Iwasawa.IsPseudoIsomorphism (mayerVietorisInl ϖ μ P) := by
  refine ⟨?_, ?_⟩
  · have : Subsingleton (LinearMap.ker (mayerVietorisInl ϖ μ P)) :=
      Submodule.subsingleton_iff_eq_bot.mpr
        (LinearMap.ker_eq_bot.mpr (mayerVietorisInl_injective hϖ hP μ))
    exact .of_subsingleton
  · let eCoker := Submodule.quotEquivOfEq _ _
        (LinearMap.exact_iff.mp (exact_mayerVietorisInl_mayerVietorisSub ϖ μ P)).symm ≪≫ₗ
      (mayerVietorisSub ϖ μ P).quotKerEquivOfSurjective (mayerVietorisSub_surjective ϖ μ P)
    exact (isPseudoNull_quotient_span_C_pow_pair hϖ hP μ).of_surjective eCoker.symm.toLinearMap
      eCoker.symm.surjective

section CompleteDVRJoint
variable [IsAdicComplete (maximalIdeal O) O]
/-- **Exact cardinality of $\mathcal{O}\llbracket X \rrbracket / (\varpi^\mu, P)$.** -/
theorem natCard_quotient_span_C_pow_pair (hϖ : Irreducible ϖ)
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ : ℕ) :
    Nat.card (JointBlock ϖ μ P) = Nat.card (ResidueField O) ^ (μ * P.natDegree) := by
  let e := Submodule.quotEquivOfEq _ _
      (Ideal.span_insert (PowerSeries.C (ϖ ^ μ)) {(P : O⟦X⟧)}) ≪≫ₗ
    (quotSMulTopQuotEquiv (Ideal.span {PowerSeries.C (ϖ ^ μ)}) (P : O⟦X⟧)).symm
  rw [Nat.card_congr e.toEquiv]
  exact TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow hϖ
    hP.isWeierstrassFactorizationAt μ

/-- Finiteness of $\Lambda / (\varpi^\mu, P)$ over a finite residue field. -/
theorem finite_quotient_span_C_pow_pair [Finite (ResidueField O)] (hϖ : Irreducible ϖ)
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ : ℕ) : Finite (JointBlock ϖ μ P) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_quotient_span_C_pow_pair hϖ hP μ]
    exact pow_ne_zero _ Nat.card_pos.ne'
end CompleteDVRJoint
end DVRJointProperties
end IdealAndExactness
private lemma mk_coe_mem_span_of_coeffs {O : Type*} [CommRing O] (I : Ideal O⟦X⟧) {π : O}
    {F : O[X]} (hF : ∀ i, F.coeff i ∈ Ideal.span {π}) :
    Ideal.Quotient.mk I (F : O⟦X⟧) ∈ Ideal.span {Ideal.Quotient.mk I (PowerSeries.C π)} := by
  rw [Polynomial.as_sum_range_C_mul_X_pow F, ← Polynomial.coeToPowerSeries.ringHom_apply,
    map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hF i)
  simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
    Polynomial.coe_X, hu]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)

private lemma one_add_pow_prime_sub_one_mem_span_pow {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) {π : R} (hp_mem : (p : R) ∈ Ideal.span {π}) {z : R} {d : ℕ}
    (hz : z ∈ Ideal.span {π ^ (d + 1)}) :
    (1 + z) ^ p - 1 ∈ Ideal.span {π ^ (d + 2)} := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hp_mem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hz
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, (Nat.sub_add_cancel hp.two_le).symm⟩
  have hsum := add_pow z (1 : R) (m + 2)
  rw [add_comm z 1, Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
  have hsub : (1 + z) ^ (m + 2) - 1 =
      (∑ i ∈ Finset.range (m + 1), z ^ (i + 2) * ((m + 2).choose (i + 2) : R)) +
        ((m + 2 : ℕ) : R) * z := by
    simp only [zero_add, pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one] at hsum
    linear_combination hsum
  rw [hsub]
  refine add_mem (Submodule.sum_mem _ fun i _ ↦ ?_) ?_
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show d + 2 ≤ (d + 1) * (i + 2) by nlinarith)
    rw [hc, mul_pow, ← pow_mul, hk, pow_add]
    exact Ideal.mem_span_singleton.mpr ⟨π ^ k * c ^ (i + 2) * ((m + 2).choose (i + 2) : R),
      by ring⟩
  · rw [hu, hc]
    refine Ideal.mem_span_singleton.mpr ⟨u * c, ?_⟩
    rw [pow_succ']
    ring

/-- **Eventual $\omega_{p, n}$-annihilation of $\Lambda / (\varpi^\mu, P)$.** -/
theorem omegaSeries_mem_span_C_pow_pair {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [CharP (ResidueField O) p] {ϖ : O}
    (hϖ : Irreducible ϖ) {P : O[X]} (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ : ℕ) {n : ℕ}
    (hn : P.natDegree * μ + μ ≤ n) :
    omegaSeries p O n ∈ Ideal.span {PowerSeries.C (ϖ ^ μ), (P : O⟦X⟧)} := by
  set I := Ideal.span {PowerSeries.C (ϖ ^ μ), (P : O⟦X⟧)}
  rcases Nat.eq_zero_or_pos μ with rfl | _
  · have h1 : (1 : O⟦X⟧) ∈ I := by
      simpa [I] using (Ideal.subset_span (by simp) : PowerSeries.C (ϖ ^ 0) ∈ I)
    exact (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one).symm ▸ Submodule.mem_top
  set mkI := Ideal.Quotient.mk I
  set πbar := mkI (PowerSeries.C ϖ)
  have hπ_pow : πbar ^ μ = 0 := by
    change (mkI (PowerSeries.C ϖ)) ^ μ = 0
    rw [← map_pow, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hP_sub : mkI (((P - Polynomial.X ^ P.natDegree : O[X]) : O⟦X⟧)) ∈ Ideal.span {πbar} := by
    refine mk_coe_mem_span_of_coeffs I fun i ↦ ?_
    rw [← hϖ.maximalIdeal_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases lt_trichotomy i P.natDegree with hlt | rfl | hgt
    · simp [hlt.ne, hP.1.mem hlt]
    · simp [hP.monic.coeff_natDegree]
    · simp [hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hx_pow_lam : mkI PowerSeries.X ^ P.natDegree ∈ Ideal.span {πbar} := by
    have hP0 : mkI (P : O⟦X⟧) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have heq : mkI PowerSeries.X ^ P.natDegree =
        -mkI (((P - Polynomial.X ^ P.natDegree : O[X]) : O⟦X⟧)) := by
      rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, map_sub, map_pow, hP0, zero_sub,
        neg_neg]
    exact heq ▸ neg_mem hP_sub
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx_pow_lam
  set r := P.natDegree * μ
  have hx_nil : mkI PowerSeries.X ^ r = 0 := by rw [pow_mul, hy, mul_pow, hπ_pow, zero_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (r.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le r))
  have hx_pr : mkI PowerSeries.X ^ p ^ r = 0 := by rw [hk, pow_add, hx_nil, zero_mul]
  have hQr_res : (omegaPoly p O r - Polynomial.X ^ p ^ r).map (IsLocalRing.residue O) = 0 := by
    rw [Polynomial.map_sub, map_omegaPoly, omegaPoly_def, Polynomial.map_pow, Polynomial.map_X,
      add_pow_char_pow, one_pow, add_sub_cancel_left, sub_self]
  have hω_r : mkI (omegaSeries p O r) ∈ Ideal.span {πbar ^ 1} := by
    rw [pow_one, show omegaSeries p O r = ((omegaPoly p O r - Polynomial.X ^ p ^ r : O[X]) : O⟦X⟧) +
      PowerSeries.X ^ p ^ r by
        rw [omegaSeries_def, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X,
          sub_add_cancel], map_add, map_pow, hx_pr, add_zero]
    refine mk_coe_mem_span_of_coeffs I fun i ↦ ?_
    rw [← hϖ.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, hQr_res,
      Polynomial.coeff_zero]
  have hp_πbar : (p : O⟦X⟧ ⧸ I) ∈ Ideal.span {πbar} := by
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp
      (hϖ.maximalIdeal_eq ▸ natCast_mem_maximalIdeal_local p O)
    rw [← map_natCast (mkI.comp PowerSeries.C) p]
    exact Ideal.mem_span_singleton.mpr ⟨mkI (PowerSeries.C u), by simp [πbar, hu, map_mul]⟩
  have hstep : ∀ d : ℕ, mkI (omegaSeries p O (r + d)) ∈ Ideal.span {πbar ^ (d + 1)} := fun d ↦ by
    induction d with
    | zero => simpa using hω_r
    | succ d ih =>
      have hrec : omegaSeries p O (r + d + 1) = (1 + omegaSeries p O (r + d)) ^ p - 1 := by
        rw [omegaSeries_eq_one_add_X_pow_sub_one, omegaSeries_eq_one_add_X_pow_sub_one,
          add_sub_cancel, ← pow_mul, ← pow_succ]
      rw [show r + (d + 1) = r + d + 1 by omega, hrec, map_sub, map_pow, map_add, map_one]
      exact one_add_pow_prime_sub_one_mem_span_pow Fact.out hp_πbar ih
  have h0_base : mkI (omegaSeries p O (r + (μ - 1))) = 0 := by
    have hm := hstep (μ - 1)
    rwa [show μ - 1 + 1 = μ by omega, hπ_pow, Ideal.span_singleton_zero, Ideal.mem_bot] at hm
  obtain ⟨q, hq⟩ := omegaSeries_dvd_omegaSeries p O (show r + (μ - 1) ≤ n by omega)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change mkI (omegaSeries p O n) = 0
  rw [hq, map_mul, h0_base, zero_mul]

/-- **Exact stabilized order of $\Lambda / (\varpi^\mu, P, \omega_{p, n})$ for
$n \ge \lambda\mu + \mu$.** -/
theorem natCard_quotSMulTop_omegaSeries_joint_of_ge {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [CharP (ResidueField O) p] {ϖ : O} (hϖ : Irreducible ϖ) {P : O[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ : ℕ) {n : ℕ} (hn : P.natDegree * μ + μ ≤ n) :
    Nat.card (QuotSMulTop (omegaSeries p O n) (JointBlock ϖ μ P)) =
      Nat.card (ResidueField O) ^ (μ * P.natDegree) := by
  have hmem := omegaSeries_mem_span_C_pow_pair (p := p) hϖ hP μ hn
  have hsmul_bot : (omegaSeries p O n • (⊤ : Submodule O⟦X⟧ (JointBlock ϖ μ P))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨qx, -, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective qx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right x _ hmem)
  rw [Nat.card_congr (Submodule.quotEquivOfEqBot _ hsmul_bot).toEquiv,
    natCard_quotient_span_C_pow_pair hϖ hP μ]

section FiniteResidueDichotomy
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] {ϖ : O} {P : O[X]}

/-- **Snake cancellation on the Mayer–Vietoris injection ($\Delta\nu = 0$).** -/
theorem natCard_quotSMulTop_quotient_span_C_pow_mul_eq_prod (hϖ : Irreducible ϖ)
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ : ℕ) {g : O⟦X⟧}
    (hg_res : g.map (IsLocalRing.residue O) ≠ 0)
    (hg_hor : Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)}) g = ⊥) :
    Nat.card (QuotSMulTop g (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ μ) * (P : O⟦X⟧)})) =
      Nat.card (QuotSMulTop g (SplitBlock ϖ μ P)) := by
  have : Finite (JointBlock ϖ μ P) := finite_quotient_span_C_pow_pair hϖ hP μ
  have ht_split := (torsionBy_prod_eq_bot_iff g _ _).mpr
    ⟨PowerSeries.torsionBy_quotient_span_C_pow_eq_bot hϖ.prime hg_res μ, hg_hor⟩
  have ht_prod : Submodule.torsionBy O⟦X⟧
      (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ μ) * (P : O⟦X⟧)}) g = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_torsionBy_iff] at hx
    have hfx : mayerVietorisInl ϖ μ P x ∈ Submodule.torsionBy O⟦X⟧ _ g := by
      rw [Submodule.mem_torsionBy_iff, ← map_smul, hx, map_zero]
    rw [ht_split, Submodule.mem_bot] at hfx
    exact (mayerVietorisInl_injective hϖ hP μ) (hfx.trans (map_zero _).symm)
  have heuler := TauCeti.natCard_quotSMulTop_mul_natCard_torsionBy_of_exact_of_finite_right g
    (exact_mayerVietorisInl_mayerVietorisSub ϖ μ P) (mayerVietorisInl_injective hϖ hP μ)
    (mayerVietorisSub_surjective ϖ μ P)
  rwa [natCard_torsionBy_eq_one ht_split, natCard_torsionBy_eq_one ht_prod,
    mul_one, mul_one] at heuler

/-- **Divisibility bound $\lvert \Lambda / (\varpi^\mu, P, \omega_{p, n}) \rvert \mid
q^{\mu \deg P}$.** -/
theorem natCard_quotSMulTop_omegaSeries_joint_dvd (p : ℕ) (hϖ : Irreducible ϖ)
    (hP : P.IsDistinguishedAt (maximalIdeal O)) (μ n : ℕ) :
    Nat.card (QuotSMulTop (omegaSeries p O n) (JointBlock ϖ μ P)) ∣
      Nat.card (ResidueField O) ^ (μ * P.natDegree) := by
  have : Finite (JointBlock ϖ μ P) := finite_quotient_span_C_pow_pair hϖ hP μ
  rw [← natCard_quotient_span_C_pow_pair hϖ hP μ]
  exact ⟨Nat.card ↥(omegaSeries p O n • (⊤ : Submodule O⟦X⟧ (JointBlock ϖ μ P))),
    (Submodule.card_eq_card_quotient_mul_card _).trans (mul_comm _ _)⟩

/-- **Exact $q^{\mu\lambda}$ coinvariant factor for finite-kernel extensions.** -/
theorem natCard_quotSMulTop_omegaSeries_kernel_ext_of_ge {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField O) p] (hϖ : Irreducible ϖ) (hP : P.IsDistinguishedAt (maximalIdeal O))
    (μ : ℕ) {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] {ι : JointBlock ϖ μ P →ₗ[O⟦X⟧] M}
    {π : M →ₗ[O⟦X⟧] SplitBlock ϖ μ P} (hexact : Function.Exact ι π) (hι : Function.Injective ι)
    (hπ : Function.Surjective π) {n : ℕ} (hn : P.natDegree * μ + μ ≤ n)
    (hfinH : Finite (QuotSMulTop (omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)}))) :
    Nat.card (QuotSMulTop (omegaSeries p O n) M) =
      Nat.card (ResidueField O) ^ (μ * P.natDegree) *
        Nat.card (QuotSMulTop (omegaSeries p O n) (SplitBlock ϖ μ P)) := by
  have : Finite (JointBlock ϖ μ P) := finite_quotient_span_C_pow_pair hϖ hP μ
  have H := hP.isWeierstrassFactorizationAt
  have ht_hor := (H.torsionBy_eq_bot_iff _).mpr ((H.finite_quotSMulTop_iff _).mp hfinH)
  have ht_vert : Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ μ)})
      (omegaSeries p O n) = ⊥ := by
    rw [omegaSeries_def]
    exact torsionBy_vert_of_isDistinguishedAt hϖ
      (isDistinguishedAt_omegaPoly p (natCast_mem_maximalIdeal_local p O) n) μ
  have ht_split := (torsionBy_prod_eq_bot_iff _ _ _).mpr ⟨ht_vert, ht_hor⟩
  have hmem := omegaSeries_mem_span_C_pow_pair (p := p) hϖ hP μ hn
  let φ : JointBlock ϖ μ P →ₗ[O⟦X⟧] Submodule.torsionBy O⟦X⟧ M (omegaSeries p O n) :=
    LinearMap.codRestrict _ ι fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Submodule.mem_torsionBy_iff, ← map_smul, smul_mk_ideal,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right x _ hmem), map_zero]
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ hι (congrArg Subtype.val hab), fun ⟨m, hm⟩ ↦ ?_⟩
    rw [Submodule.mem_torsionBy_iff] at hm
    have hπm : π m ∈ Submodule.torsionBy O⟦X⟧ _ (omegaSeries p O n) := by
      rw [Submodule.mem_torsionBy_iff, ← map_smul, hm, map_zero]
    rw [ht_split, Submodule.mem_bot] at hπm
    obtain ⟨q, rfl⟩ := (hexact m).mp hπm
    exact ⟨q, rfl⟩
  have hc_M : Nat.card (Submodule.torsionBy O⟦X⟧ M (omegaSeries p O n)) =
      Nat.card (ResidueField O) ^ (μ * P.natDegree) := by
    rw [← Nat.card_congr (LinearEquiv.ofBijective φ hφ_bij).toEquiv]
    exact natCard_quotient_span_C_pow_pair hϖ hP μ
  have heuler := TauCeti.natCard_quotSMulTop_mul_natCard_torsionBy_of_exact_of_finite_left
    (omegaSeries p O n) hexact hι hπ
  rwa [natCard_torsionBy_eq_one ht_split, mul_one, hc_M, mul_comm] at heuler
end FiniteResidueDichotomy

/-- **Uniform bound $v_p(\lvert \mathbb{Z}_p\llbracket X \rrbracket / (p^\mu, P, \omega_{p, n})
\rvert) \le \mu \deg P$ across all $n \in \mathbb{N}$.** -/
theorem padicValNat_natCard_quotSMulTop_omegaSeries_joint_le_padicInt (p : ℕ) [Fact p.Prime]
    {P : ℤ_[p][X]} (hP : P.IsDistinguishedAt (maximalIdeal ℤ_[p])) (μ n : ℕ) :
    padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n)
      (JointBlock (p : ℤ_[p]) μ P))) ≤ μ * P.natDegree := by
  have hdvd := natCard_quotSMulTop_omegaSeries_joint_dvd p PadicInt.irreducible_p hP μ n
  rw [PadicInt.card_residueField p] at hdvd
  obtain ⟨k, hk, hcard⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
  rw [hcard, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]
  exact hk

/-- **Exact $\Delta\nu = \mu\lambda$ shift for finite-kernel extensions over
$\mathbb{Z}_p\llbracket X \rrbracket$.** -/
theorem padicValNat_quotSMulTop_omegaSeries_kernel_ext_shift_padicInt (p : ℕ) [Fact p.Prime]
    {P : ℤ_[p][X]} (hP : P.IsDistinguishedAt (maximalIdeal ℤ_[p])) (μ : ℕ) {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] {ι : JointBlock (p : ℤ_[p]) μ P →ₗ[ℤ_[p]⟦X⟧] M}
    {π : M →ₗ[ℤ_[p]⟦X⟧] SplitBlock (p : ℤ_[p]) μ P} (hexact : Function.Exact ι π)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) {n : ℕ}
    (hn : P.natDegree * μ + μ ≤ n)
    (hfinH : Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) (HorSimpleBlock P))) :
    (padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M)) : ℤ) =
      (padicValNat p
        (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (SplitBlock (p : ℤ_[p]) μ P))) : ℤ) +
        (μ * P.natDegree : ℤ) := by
  have hcard := natCard_quotSMulTop_omegaSeries_kernel_ext_of_ge (p := p) PadicInt.irreducible_p
    hP μ hexact hι hπ hn hfinH
  rw [PadicInt.card_residueField p] at hcard
  have hfin_split := (finite_quotSMulTop_prod_iff _ _ _).mpr
    ⟨finite_quotSMulTop_omegaSeries_vert PadicInt.irreducible_p μ n, hfinH⟩
  have hpos_split :
      0 < Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (SplitBlock (p : ℤ_[p]) μ P)) :=
    Nat.card_pos
  rw [hcard, Nat.padicValNat_def,
    multiplicity_base_pow_mul (Fact.out : p.Prime).one_lt hpos_split.ne', ← Nat.padicValNat_def]
  push_cast
  ring

private lemma natCard_quotSMulTop_pair_via_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (a b c : R) (φ : (R ⧸ Ideal.span {b}) ≃+* S) :
    Nat.card (QuotSMulTop c (R ⧸ Ideal.span {a, b})) =
      Nat.card (S ⧸ (Ideal.span {φ (Ideal.Quotient.mk _ a)} ⊔
        Ideal.span {φ (Ideal.Quotient.mk _ c)})) := by
  have hsup : Ideal.span {a, b} ⊔ Ideal.span {c} =
      Ideal.span {b} ⊔ (Ideal.span {a} ⊔ Ideal.span {c}) := by
    rw [Ideal.span_insert, sup_left_comm, sup_assoc]
  have hmap : Ideal.span {φ (Ideal.Quotient.mk _ a)} ⊔ Ideal.span {φ (Ideal.Quotient.mk _ c)} =
      ((Ideal.span {a} ⊔ Ideal.span {c}).map (Ideal.Quotient.mk (Ideal.span {b}))).map
        (φ : (R ⧸ Ideal.span {b}) →+* S) := by
    rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Ideal.map_span,
      Ideal.map_span, Set.image_singleton, Set.image_singleton, Set.image_singleton,
      Set.image_singleton]
    rfl
  let eDQ := DoubleQuot.quotQuotEquivQuotSup (Ideal.span {b}) (Ideal.span {a} ⊔ Ideal.span {c})
  rw [Nat.card_congr (quotSMulTopQuotEquiv (Ideal.span {a, b}) c).toEquiv,
    Nat.card_congr (Ideal.quotEquivOfEq hsup).toEquiv, Nat.card_congr eDQ.symm.toEquiv,
    Nat.card_congr (Ideal.quotientEquiv _ _ φ hmap).toEquiv]

/-- **Closed-form Eisenstein comparison across direct product, principal product, joint ideal, and
finite-kernel extension over $\mathbb{Z}_p\llbracket X \rrbracket$.** -/
theorem padicInt_directSum_vs_jointIdeal_orders (p : ℕ) [Fact p.Prime] (hp : Odd p) (μ n : ℕ) :
    let P : ℤ_[p][X] := Polynomial.X - Polynomial.C (p : ℤ_[p])
    let M_prod := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ μ) * (P : ℤ_[p]⟦X⟧)}
    Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (SplitBlock (p : ℤ_[p]) μ P)) =
        p ^ (μ * p ^ n + n + 1) ∧
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M_prod) =
        p ^ (μ * p ^ n + n + 1) ∧
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (JointBlock (p : ℤ_[p]) μ P)) =
        p ^ min μ (n + 1) ∧
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n)
          (JointBlock (p : ℤ_[p]) μ P × SplitBlock (p : ℤ_[p]) μ P)) =
        p ^ (μ * p ^ n + n + 1 + min μ (n + 1)) := by
  intro P M_prod
  have hP := isDistinguishedAt_X_sub_p p
  have hcard_vert : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ μ)})) = p ^ (μ * p ^ n) := by
    rw [omegaSeries_eq_one_add_X_pow_sub_one,
      TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow_one_add_X_pow_sub_one
        PadicInt.irreducible_p Fact.out (natCast_mem_maximalIdeal_local p ℤ_[p]) μ n,
      PadicInt.card_residueField p]
  obtain ⟨hfin_hor, hcard_hor, _⟩ := (padicInt_horizontal_growth_witness p hp).2.2.2.2 n
  have hcard_split : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (SplitBlock (p : ℤ_[p]) μ P)) =
      p ^ (μ * p ^ n + n + 1) := by
    rw [natCard_quotSMulTop_prod, hcard_vert, hcard_hor, ← pow_add, add_assoc]
  have H := hP.isWeierstrassFactorizationAt
  have ht_hor := (H.torsionBy_eq_bot_iff _).mpr ((H.finite_quotSMulTop_iff _).mp hfin_hor)
  have hω_res : (omegaSeries p ℤ_[p] n).map (IsLocalRing.residue ℤ_[p]) ≠ 0 := fun h0 ↦ by
    have hω_dist := isDistinguishedAt_omegaPoly p (natCast_mem_maximalIdeal_local p ℤ_[p]) n
    have hc := congrArg (PowerSeries.coeff (omegaPoly p ℤ_[p] n).natDegree) h0
    rw [omegaSeries_def, PowerSeries.coeff_map, map_zero, Polynomial.coeff_coe,
      hω_dist.monic.coeff_natDegree, map_one] at hc
    exact one_ne_zero hc
  have hcard_prod : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) M_prod) =
      p ^ (μ * p ^ n + n + 1) :=
    (natCard_quotSMulTop_quotient_span_C_pow_mul_eq_prod PadicInt.irreducible_p hP μ
      hω_res ht_hor).trans hcard_split
  let φAlg : (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}) ≃ₐ[ℤ_[p]] ℤ_[p] :=
    H.algEquivQuotient.symm.trans (Polynomial.quotientSpanXSubCAlgEquiv (p : ℤ_[p]))
  set z : ℤ_[p] := φAlg.toRingEquiv (Ideal.Quotient.mk _ (omegaSeries p ℤ_[p] n))
  have hz_card : Nat.card (ℤ_[p] ⧸ Ideal.span {z}) = p ^ (n + 1) := by
    have h0 := natCard_quotSMulTop_pair_via_ringEquiv 0 (P : ℤ_[p]⟦X⟧) (omegaSeries p ℤ_[p] n)
      φAlg.toRingEquiv
    rw [Ideal.span_insert, Ideal.span_singleton_zero, bot_sup_eq] at h0
    simpa only [map_zero, Ideal.span_singleton_zero, bot_sup_eq, ← hcard_hor] using h0.symm
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    rw [hz0, Ideal.span_singleton_zero,
      Nat.card_congr (RingEquiv.quotientBot ℤ_[p]).toEquiv, Nat.card_eq_zero_of_infinite] at hz_card
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero hz_card.symm
  have hz_val : z.valuation = n + 1 := Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    ((PadicInt.natCard_quotient_span hz_ne).symm.trans hz_card)
  have hspan_sup : Ideal.span {(p : ℤ_[p]) ^ μ} ⊔ Ideal.span {z} =
      Ideal.span {(p : ℤ_[p]) ^ min μ (n + 1)} := by
    rw [PadicInt.span_singleton_eq_span_pow_valuation hz_ne, hz_val]
    rcases le_total μ (n + 1) with hle | hle
    · rw [min_eq_left hle, sup_eq_left]
      exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hle)
    · rw [min_eq_right hle, sup_eq_right]
      exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hle)
  have hcard_Q :
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) (JointBlock (p : ℤ_[p]) μ P)) =
        p ^ min μ (n + 1) := by
    rw [natCard_quotSMulTop_pair_via_ringEquiv _ _ _ φAlg.toRingEquiv,
      show φAlg.toRingEquiv (Ideal.Quotient.mk _ (PowerSeries.C ((p : ℤ_[p]) ^ μ))) =
        (p : ℤ_[p]) ^ μ from φAlg.commutes ((p : ℤ_[p]) ^ μ),
      hspan_sup, Nat.card_congr (PadicInt.quotientSpanPowEquivZMod (min μ (n + 1))).toEquiv,
      Nat.card_zmod]
  refine ⟨hcard_split, hcard_prod, hcard_Q, ?_⟩
  rw [natCard_quotSMulTop_prod, hcard_Q, hcard_split, ← pow_add, add_comm (min μ (n + 1))]
end PaperLib.Iwasawa.ElementaryBlockOrder
