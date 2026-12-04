/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
public import PaperLib.RingTheory.Iwasawa.FreeResolution
public import PaperLib.RingTheory.Iwasawa.MaximalPseudoNull

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Greenberg Pseudo-Null-Free Criterion, Projective Dimension, and the Iwasawa Adjoint

Formalizes the algebraic and homological foundation of Greenberg's criterion for the absence of
nontrivial finite $\Lambda$-submodules of finitely generated torsion modules over the Iwasawa
algebra $\Lambda = \mathcal{O}\llbracket X \rrbracket$ (and in particular
$\Lambda = \mathbb{Z}_\ell\llbracket X \rrbracket$), proved strictly from standard Lean axioms:

1. **Maximal Finite / Pseudo-Null Submodule $M_{\mathrm{fin}}$ and Quotient**:
   identifies `greenbergBaseMaxFinite O M` with the largest finite $\Lambda$-submodule when
   $\mathcal{O}$ is a discrete valuation ring with finite residue field, proves finiteness of
   $M_{\mathrm{fin}}$, and proves that $M / M_{\mathrm{fin}}$ is finitely generated, torsion,
   pseudo-null-free, and pseudo-isomorphic to $M$ with the same characteristic ideal.
2. **Projective Dimension $\le 1$ and Global Dimension $\le 2$**:
   proves in `ModuleCat O⟦X⟧` that every finitely generated $O\llbracket X \rrbracket$-module
   has `HasProjectiveDimensionLE _ 2`, and has `HasProjectiveDimensionLE _ 1` (equivalently
   `projectiveDimension ≤ 1`) if and only if it is pseudo-null-free.
3. **Iwasawa Adjoint $\alpha(M) = \mathrm{Ext}^1_\Lambda(M, \Lambda)$ and Biduality**:
   defines `greenbergBaseIwasawaAdjoint O M` as
   `Abelian.Ext (ModuleCat.of O⟦X⟧ M) (ModuleCat.of O⟦X⟧ O⟦X⟧) 1`, proves Rees vanishing
   $\mathrm{Ext}^1_\Lambda(N, \Lambda) = 0$ for pseudo-null modules, deduces
   $\alpha(M / M_{\mathrm{fin}}) \simeq_\Lambda \alpha(M)$,
   constructs the transposed square free presentation of $\alpha(M)$, proves that $\alpha(M)$ is
   finitely generated, torsion, and pseudo-null-free with
   $\mathrm{Fitt}_0^\Lambda(\alpha(M)) = \mathrm{char}_\Lambda(\alpha(M)) =
   \mathrm{char}_\Lambda(M)$, establishes the canonical biduality
   $\alpha(\alpha(M)) \simeq_\Lambda M / M_{\mathrm{fin}}$, and proves
   $\mathrm{Ext}^2_\Lambda(M, \Lambda) = 0 \iff \mathrm{IsPseudoNullFree}\ \Lambda\ M$.
4. **Greenberg $H^0$-Vanishing Criterion and Eight-Way TFAE**:
   proves that existence of a single $g \in \mathfrak{m}_\Lambda$ with $M[g] = 0$ is equivalent
   to pseudo-null-freeness, and unites all eight Greenberg–Jannsen characterizations in
   `greenbergBase_criterion_tfae` and `greenbergBase_padicInt_criterion_tfae`, illustrated by
   concrete separation witnesses over $\mathbb{Z}_\ell\llbracket X \rrbracket$.

## References

* R. Greenberg, *Iwasawa theory for $p$-adic representations*, Algebraic Number Theory, Adv. Stud.
  Pure Math. **17**, Academic Press, 1989, pp. 97–137.
* U. Jannsen, *Iwasawa modules up to isomorphism*, Algebraic Number Theory, Adv. Stud. Pure Math.
  **17**, Academic Press, 1989, pp. 171–207.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, 2008, Chapter V, §§1–5.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 13.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian IsLocalRing PowerSeries Submodule
open TauCeti.Iwasawa
open scoped PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

universe u

/-! ### 1. Maximal Finite / Pseudo-Null Submodule $M_{\mathrm{fin}}$ and Quotient -/

section MaximalFiniteSubmodule

/-- Maximal finite / pseudo-null submodule $M_{\mathrm{fin}} = M_{\mathrm{pn}}$ of an
$O\llbracket X \rrbracket$-module $M$. -/
@[expose]
def greenbergBaseMaxFinite (O : Type u) [CommRing O] (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] : Submodule O⟦X⟧ M :=
  TauCeti.Iwasawa.maxPseudoNull O⟦X⟧ M

/-- Maximal pseudo-null-free quotient $M / M_{\mathrm{fin}}$ of an
$O\llbracket X \rrbracket$-module $M$. -/
abbrev greenbergBaseMaxFiniteQuot (O : Type u) [CommRing O] (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] : Type _ :=
  M ⧸ greenbergBaseMaxFinite O M

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]

/-- Over a DVR $O$ with finite residue field, a submodule $N \le M$ of a finitely generated
$O\llbracket X \rrbracket$-module $M$ is finite if and only if it is pseudo-null, if and only if
$N \le M_{\mathrm{fin}}$. -/
theorem greenbergBase_finite_submodule_iff_le_maxFinite [Finite (ResidueField O)]
    [Module.Finite O⟦X⟧ M] (N : Submodule O⟦X⟧ M) :
    (Finite N ↔ TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N) ∧
      (Finite N ↔ N ≤ greenbergBaseMaxFinite O M) := by
  have hdim : ringKrullDim O⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  exact ⟨(TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).symm,
    TauCeti.Iwasawa.finite_submodule_iff_le_maxPseudoNull hdim⟩

/-- Over a DVR $O$ with finite residue field, $M_{\mathrm{fin}}$ is finite and pseudo-null for
every finitely generated $O\llbracket X \rrbracket$-module $M$. -/
theorem greenbergBase_maxFinite_finite_and_isPseudoNull [Finite (ResidueField O)]
    [Module.Finite O⟦X⟧ M] :
    Finite (greenbergBaseMaxFinite O M) ∧
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (greenbergBaseMaxFinite O M) := by
  have hdim : ringKrullDim O⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  exact ⟨TauCeti.Iwasawa.finite_maxPseudoNull hdim, TauCeti.Iwasawa.isPseudoNull_maxPseudoNull⟩

/-- **Maximal Pseudo-Null-Free Quotient Theorem**: for every finitely generated torsion
$O\llbracket X \rrbracket$-module $M$, the quotient $M / M_{\mathrm{fin}}$ is finitely generated,
torsion, pseudo-null-free, has no nontrivial finite submodules (when $O/\mathfrak{m}_O$ is finite),
sits in a pseudo-isomorphism $M \twoheadrightarrow M / M_{\mathrm{fin}}$, and satisfies
$\mathrm{char}_\Lambda(M / M_{\mathrm{fin}}) = \mathrm{char}_\Lambda(M)$. -/
theorem greenbergBase_maxFiniteQuot_properties [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    Module.Finite O⟦X⟧ (greenbergBaseMaxFiniteQuot O M) ∧
      Module.IsTorsion O⟦X⟧ (greenbergBaseMaxFiniteQuot O M) ∧
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (greenbergBaseMaxFiniteQuot O M) ∧
      TauCeti.Iwasawa.IsPseudoIsomorphism (greenbergBaseMaxFinite O M).mkQ ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (greenbergBaseMaxFiniteQuot O M) =
        TauCeti.Iwasawa.charIdeal O⟦X⟧ M := by
  have hfin : Module.Finite O⟦X⟧ (greenbergBaseMaxFiniteQuot O M) := inferInstance
  have htors : Module.IsTorsion O⟦X⟧ (greenbergBaseMaxFiniteQuot O M) := fun q ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨r, hr⟩ := @hM m
    exact ⟨r, by rw [← Submodule.Quotient.mk_smul, hr, Submodule.Quotient.mk_zero]⟩
  have hpnf : TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (greenbergBaseMaxFiniteQuot O M) :=
    TauCeti.Iwasawa.instIsPseudoNullFreeQuotientMaxPseudoNull
  have hpi : TauCeti.Iwasawa.IsPseudoIsomorphism (greenbergBaseMaxFinite O M).mkQ :=
    TauCeti.Iwasawa.isPseudoIsomorphism_mkQ_maxPseudoNull
  exact ⟨hfin, htors, hpnf, hpi, hpi.charIdeal_eq.symm⟩

/-- Over a DVR $O$ with finite residue field, an $O\llbracket X \rrbracket$-module $M$ is
pseudo-null-free if and only if $M_{\mathrm{fin}} = 0$, if and only if every finite
$O\llbracket X \rrbracket$-submodule of $M$ vanishes. -/
theorem greenbergBase_noFiniteSubmodule_iff [Finite (ResidueField O)] :
    (TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M ↔ greenbergBaseMaxFinite O M = ⊥) ∧
      (TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M ↔
        ∀ N : Submodule O⟦X⟧ M, Finite N → N = ⊥) := by
  have hdim : ringKrullDim O⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  exact ⟨TauCeti.Iwasawa.maxPseudoNull_eq_bot_iff.symm,
    TauCeti.Iwasawa.isPseudoNullFree_iff_forall_submodule_finite_eq_bot hdim⟩

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- The maximal finite / pseudo-null submodule of any pseudo-null-free module vanishes. -/
@[simp]
theorem greenbergBase_maxFinite_eq_bot_of_isPseudoNullFree
    [TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M] :
    greenbergBaseMaxFinite O M = ⊥ :=
  TauCeti.Iwasawa.maxPseudoNull_eq_bot_iff.mpr inferInstance

/-- Taking the maximal finite / pseudo-null submodule of `M / M_fin` yields `⊥`. -/
@[simp]
theorem greenbergBase_maxFinite_maxFiniteQuot [Module.Finite O⟦X⟧ M] :
    greenbergBaseMaxFinite O (greenbergBaseMaxFiniteQuot O M) = ⊥ := by
  have _ : TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (greenbergBaseMaxFiniteQuot O M) :=
    TauCeti.Iwasawa.instIsPseudoNullFreeQuotientMaxPseudoNull
  exact greenbergBase_maxFinite_eq_bot_of_isPseudoNullFree

end MaximalFiniteSubmodule

/-! ### 2. Projective Dimension $\le 1$ and Global Dimension $\le 2$ over $O\llbracket X \rrbracket$
-/

section ProjectiveDimension

private lemma greenbergBase_shortExact_of_exact {A : Type u} [CommRing A]
    {X₁ X₂ X₃ : Type u} [AddCommGroup X₁] [Module A X₁] [AddCommGroup X₂] [Module A X₂]
    [AddCommGroup X₃] [Module A X₃] {f : X₁ →ₗ[A] X₂} {g : X₂ →ₗ[A] X₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (ShortComplex.moduleCatMk f g hfg.linearMap_comp_eq_zero).ShortExact :=
  ModuleCat.shortComplex_shortExact _ hfg hf hg

private lemma greenbergBase_free_of_projective_regDimTwo {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A ≤ 2) {P : Type u} [AddCommGroup P]
    [Module A P] [Module.Finite A P] [Projective (ModuleCat.of A P)] :
    Module.Free A P := by
  have _ : Module.Projective A P := (IsProjective.iff_projective P).mpr inferInstance
  obtain ⟨t, π, hπ⟩ := Module.Finite.exists_fin' A P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have _ : Module.IsReflexive A P := Module.IsReflexive.of_split s π hs
  exact TauCeti.IsRegularLocalRing.free_of_isReflexive hdim P

private lemma greenbergBase_projective_of_free {A : Type u} [CommRing A]
    {F : Type u} [AddCommGroup F] [Module A F] [Module.Free A F] :
    Projective (ModuleCat.of A F) :=
  (IsProjective.iff_projective F).mp inferInstance

private def greenbergBase_quotientMapEquiv {A M N : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (p : Submodule A M)
    (q : Submodule A N) (hpq : p.map e.toLinearMap = q) : (M ⧸ p) ≃ₗ[A] (N ⧸ q) :=
  let toF : (M ⧸ p) →ₗ[A] (N ⧸ q) :=
    Submodule.mapQ p q e.toLinearMap (by rw [← Submodule.map_le_iff_le_comap, hpq])
  let invF : (N ⧸ q) →ₗ[A] (M ⧸ p) :=
    Submodule.mapQ q p e.symm.toLinearMap (by
      rw [← Submodule.map_le_iff_le_comap, ← hpq]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (LinearEquiv.symm_apply_apply e x).symm ▸ hx)
  LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun z ↦ by
      induction z using Submodule.Quotient.induction_on with
      | H y =>
        change Submodule.Quotient.mk (e (e.symm y)) = Submodule.Quotient.mk y
        rw [LinearEquiv.apply_symm_apply])
    (LinearMap.ext fun z ↦ by
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        change Submodule.Quotient.mk (e.symm (e x)) = Submodule.Quotient.mk x
        rw [LinearEquiv.symm_apply_apply])

/-- **Projective Dimension $\le 1$ Criterion over $\Lambda = O\llbracket X \rrbracket$**:
for every discrete valuation ring $O$ and every finitely generated $O\llbracket X \rrbracket$-module
$M$, `HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1` holds if and only if $M$ is
pseudo-null-free (equivalently `projectiveDimension (ModuleCat.of O⟦X⟧ M) ≤ 1`). -/
theorem greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M : Type u} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1 ↔
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M := by
  have hdim : ringKrullDim O⟦X⟧ ≤ 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  constructor
  · intro hpd
    obtain ⟨t, π, hπ⟩ := Module.Finite.exists_fin' O⟦X⟧ M
    have _ : Module.Finite O⟦X⟧ (LinearMap.ker π) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have hex : Function.Exact (LinearMap.ker π).subtype π := fun x ↦
      ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨_, hy⟩, hyx⟩ ↦ hyx ▸ hy⟩
    have hS : (ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker π).subtype) (ModuleCat.ofHom π)
        (ModuleCat.hom_ext hex.linearMap_comp_eq_zero)).ShortExact :=
      ModuleCat.shortComplex_shortExact _ hex (Submodule.subtype_injective _) hπ
    have _ : Projective (ModuleCat.of O⟦X⟧ (Fin t → O⟦X⟧)) :=
      greenbergBase_projective_of_free
    have hkerLT : HasProjectiveDimensionLT (ModuleCat.of O⟦X⟧ (LinearMap.ker π)) 1 :=
      hS.hasProjectiveDimensionLT_X₁ 1 inferInstance hpd
    have _ : Projective (ModuleCat.of O⟦X⟧ (LinearMap.ker π)) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr hkerLT
    have _ : Module.Free O⟦X⟧ (LinearMap.ker π) :=
      greenbergBase_free_of_projective_regDimTwo hdim
    let b := Module.Free.chooseBasis O⟦X⟧ (LinearMap.ker π)
    have _ : Finite (Module.Free.ChooseBasisIndex O⟦X⟧ (LinearMap.ker π)) :=
      Module.Finite.finite_basis b
    let eIdx := Finite.equivFin (Module.Free.ChooseBasisIndex O⟦X⟧ (LinearMap.ker π))
    let eFree :
        (Fin (Nat.card (Module.Free.ChooseBasisIndex O⟦X⟧ (LinearMap.ker π))) →
            O⟦X⟧) ≃ₗ[O⟦X⟧]
          LinearMap.ker π :=
      (LinearEquiv.funCongrLeft O⟦X⟧ O⟦X⟧ eIdx).trans
        ((Finsupp.linearEquivFunOnFinite O⟦X⟧ O⟦X⟧ _).symm.trans b.repr.symm)
    let Φ : (Fin _ → O⟦X⟧) →ₗ[O⟦X⟧] (Fin t → O⟦X⟧) :=
      (LinearMap.ker π).subtype.comp eFree.toLinearMap
    have hΦ_inj : Function.Injective Φ :=
      (Submodule.subtype_injective _).comp eFree.injective
    have hΦπ : Function.Exact Φ π := fun x ↦ by
      rw [hex x]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨eFree.symm k, by
        change (LinearMap.ker π).subtype (eFree (eFree.symm k)) = x
        rw [LinearEquiv.apply_symm_apply]; exact hk⟩,
        fun ⟨v, hv⟩ ↦ ⟨eFree v, hv⟩⟩
    exact (TauCeti.Iwasawa.isPseudoNullFree_iff_exists_short_free_resolution hdim).mpr
      ⟨_, t, Φ, π, hΦ_inj, hΦπ, hπ⟩
  · intro hpnf
    obtain ⟨s, t, Φ, π, hΦ, hΦπ, hπ⟩ :=
      (TauCeti.Iwasawa.isPseudoNullFree_iff_exists_short_free_resolution hdim).mp hpnf
    have hS : (ShortComplex.mk (ModuleCat.ofHom Φ) (ModuleCat.ofHom π)
        (ModuleCat.hom_ext hΦπ.linearMap_comp_eq_zero)).ShortExact :=
      ModuleCat.shortComplex_shortExact _ hΦπ hΦ hπ
    have _ : Projective (ModuleCat.of O⟦X⟧ (Fin s → O⟦X⟧)) :=
      greenbergBase_projective_of_free
    have _ : Projective (ModuleCat.of O⟦X⟧ (Fin t → O⟦X⟧)) :=
      greenbergBase_projective_of_free
    have hX2 : HasProjectiveDimensionLT (ModuleCat.of O⟦X⟧ (Fin t → O⟦X⟧)) 2 :=
      hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
    exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance hX2

/-- `projectiveDimension` form of `greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree`.
-/
theorem greenbergBase_projectiveDimension_le_one_iff_isPseudoNullFree
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M : Type u} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    projectiveDimension (ModuleCat.of O⟦X⟧ M) ≤ 1 ↔
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M := by
  have h1 : (1 : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) := rfl
  rw [h1, projectiveDimension_le_iff (ModuleCat.of O⟦X⟧ M) 1]
  exact greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree

/-- **Global Dimension $\le 2$ on Finitely Generated $\Lambda$-Modules**:
every finitely generated module over $\Lambda = O\llbracket X \rrbracket$ has projective dimension
at most $2$. -/
theorem greenbergBase_hasProjectiveDimensionLE_two
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M : Type u} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 2 := by
  obtain ⟨t, π, hπ⟩ := Module.Finite.exists_fin' O⟦X⟧ M
  have _ : Module.Finite O⟦X⟧ (LinearMap.ker π) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have _ : TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (LinearMap.ker π) := inferInstance
  have hker1 : HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ (LinearMap.ker π)) 1 :=
    greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.mpr inferInstance
  have hex : Function.Exact (LinearMap.ker π).subtype π := fun x ↦
    ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨_, hy⟩, hyx⟩ ↦ hyx ▸ hy⟩
  have hS : (ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker π).subtype) (ModuleCat.ofHom π)
      (ModuleCat.hom_ext hex.linearMap_comp_eq_zero)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hex (Submodule.subtype_injective _) hπ
  have _ : Projective (ModuleCat.of O⟦X⟧ (Fin t → O⟦X⟧)) :=
    greenbergBase_projective_of_free
  have hX2 : HasProjectiveDimensionLT (ModuleCat.of O⟦X⟧ (Fin t → O⟦X⟧)) 3 :=
    hasProjectiveDimensionLT_of_ge _ 1 3 (by norm_num)
  exact hS.hasProjectiveDimensionLT_X₃ 2 hker1 hX2

end ProjectiveDimension

/-! ### 3. The Iwasawa Adjoint $\alpha(M) = \mathrm{Ext}^1_\Lambda(M, \Lambda)$ and Biduality -/

section IwasawaAdjoint

/-- **The Iwasawa Adjoint** $\alpha(M) := \mathrm{Ext}^1_\Lambda(M, \Lambda)$ of an
$O\llbracket X \rrbracket$-module $M$, realized directly as `CategoryTheory.Abelian.Ext` in
`ModuleCat O⟦X⟧`. -/
abbrev greenbergBaseIwasawaAdjoint (O : Type u) [CommRing O] (M : Type u)
    [AddCommGroup M] [Module O⟦X⟧ M] : Type u :=
  Ext (ModuleCat.of O⟦X⟧ M) (ModuleCat.of O⟦X⟧ O⟦X⟧) 1

/-- Over any integral domain $A$, every torsion module $M$ satisfies
$\mathrm{Hom}_A(M, A) = 0$ and $\mathrm{Ext}^0_A(M, A) = 0$. -/
theorem greenbergBase_ext_zero_subsingleton_of_isTorsion {A : Type u} [CommRing A] [IsDomain A]
    {M : Type u} [AddCommGroup M] [Module A M] (hM : Module.IsTorsion A M) :
    Subsingleton (M →ₗ[A] A) ∧
      Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A A) 0) := by
  have hhom : Subsingleton (M →ₗ[A] A) := ⟨fun f g ↦ LinearMap.ext fun x ↦ by
    obtain ⟨r, hr⟩ := @hM x
    have hrA : (r : A) • x = 0 := hr
    have h0 : (r : A) * (f x - g x) = 0 := by
      rw [← smul_eq_mul, smul_sub, ← map_smul, ← map_smul, hrA, map_zero, map_zero, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (nonZeroDivisors.ne_zero r.2))⟩
  have hcat : Subsingleton (ModuleCat.of A M ⟶ ModuleCat.of A A) :=
    ⟨fun f g ↦ ModuleCat.hom_ext (hhom.elim f.hom g.hom)⟩
  exact ⟨hhom, Ext.homEquiv₀.subsingleton⟩

/-- **Rees Vanishing Lemma**: if $x, y \in \mathrm{Ann}_A(N)$ form a regular sequence of length $2$
on a commutative ring $A$, then $\mathrm{Ext}^1_A(N, A) = 0$. -/
theorem greenbergBase_ext_one_subsingleton_of_regularPair {A : Type u} [CommRing A]
    {N : Type u} [AddCommGroup N] [Module A N] {x y : A}
    (hx_ann : x ∈ Module.annihilator A N) (hy_ann : y ∈ Module.annihilator A N)
    (hx_reg : IsSMulRegular A x) (hy_reg : IsSMulRegular (A ⧸ Ideal.span {x}) y) :
    Subsingleton (Ext (ModuleCat.of A N) (ModuleCat.of A A) 1) := by
  let fx : A →ₗ[A] A := LinearMap.mulLeft A x
  let qx : A →ₗ[A] (A ⧸ Ideal.span {x}) := (Ideal.span {x}).mkQ
  have hfx_inj : Function.Injective fx := hx_reg
  have hqx_surj : Function.Surjective qx := Submodule.mkQ_surjective _
  have hex : Function.Exact fx qx := fun a ↦ by
    change Ideal.Quotient.mk (Ideal.span {x}) a = 0 ↔ ∃ b : A, x * b = a
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩
  have hS : (ShortComplex.mk (ModuleCat.ofHom fx) (ModuleCat.ofHom qx)
      (ModuleCat.hom_ext hex.linearMap_comp_eq_zero)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hex hfx_inj hqx_surj
  have hhomQ : Subsingleton (ModuleCat.of A N ⟶ ModuleCat.of A (A ⧸ Ideal.span {x})) := by
    refine ⟨fun f g ↦ ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)⟩
    apply hy_reg
    change y • f.hom n = y • g.hom n
    rw [← map_smul, ← map_smul, Module.mem_annihilator.mp hy_ann n, map_zero, map_zero]
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  suffices hzero : ∀ e : Ext (ModuleCat.of A N) (ModuleCat.of A A) 1, e = 0 by
    rw [hzero e₁, hzero e₂]
  intro e
  have hcomp : e.comp (Ext.mk₀ (ModuleCat.ofHom fx)) (add_zero 1) = 0 := by
    have hfx_eq : ModuleCat.ofHom fx = x • 𝟙 (ModuleCat.of A A) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change x * a = x • a
      simp [smul_eq_mul]
    rw [hfx_eq, ← Ext.smul_eq_comp_mk₀]
    have h0 := congrArg
      (fun φ : AddCommGrpCat.of (Ext (ModuleCat.of A N) (ModuleCat.of A A) 1) ⟶
          AddCommGrpCat.of (Ext (ModuleCat.of A N) (ModuleCat.of A A) 1) ↦ φ.hom e)
      (Ext.postcomp_smul_id_eq_zero_of_mem_annihilator (M := ModuleCat.of A A)
        (N := ModuleCat.of A N) hx_ann 1)
    have h1 : e.comp (Ext.mk₀ (x • 𝟙 (ModuleCat.of A A))) (add_zero 1) = 0 := h0
    rwa [← Ext.smul_eq_comp_mk₀] at h1
  obtain ⟨e₀, rfl⟩ :=
    Ext.covariant_sequence_exact₁ (ModuleCat.of A N) hS e hcomp (zero_add 1)
  have hsub0 : Subsingleton (Ext (ModuleCat.of A N) (ModuleCat.of A (A ⧸ Ideal.span {x})) 0) :=
    Ext.homEquiv₀.subsingleton
  have he₀ : e₀ = 0 := hsub0.elim e₀ 0
  simp only [he₀, Ext.zero_comp]

private lemma greenbergBase_isSMulRegular_X_pow_quot_C_pow {O : Type u} [CommRing O] [IsDomain O]
    {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) :
    IsSMulRegular (O⟦X⟧ ⧸ Ideal.span {(C (ϖ ^ k) : O⟦X⟧)}) ((X : O⟦X⟧) ^ k) := by
  suffices hX : IsSMulRegular (O⟦X⟧ ⧸ Ideal.span {(C (ϖ ^ k) : O⟦X⟧)}) (X : O⟦X⟧) by
    exact hX.pow k
  intro q₁ q₂ hq
  obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  have hmem : (X : O⟦X⟧) * (f₁ - f₂) ∈ Ideal.span {(C (ϖ ^ k) : O⟦X⟧)} := by
    rw [mul_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hq
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have hg0 : constantCoeff g = 0 := by
    have hc := congrArg (constantCoeff (R := O)) hg
    rw [map_mul, map_mul, constantCoeff_X, zero_mul, constantCoeff_C] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero k hϖ.ne_zero)
  obtain ⟨g', rfl⟩ := PowerSeries.X_dvd_iff.mpr hg0
  have hcancel : f₁ - f₂ = C (ϖ ^ k) * g' :=
    mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination hg)
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨g', hcancel⟩)

/-- **Vanishing of the Iwasawa Adjoint on Pseudo-Null Modules**:
for every pseudo-null (in particular, every finite) $O\llbracket X \rrbracket$-module $N$ over a
discrete valuation ring $O$, $\alpha(N) = \mathrm{Ext}^1_\Lambda(N, \Lambda) = 0$. -/
theorem greenbergBase_iwasawaAdjoint_subsingleton_of_isPseudoNull
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {N : Type u} [AddCommGroup N] [Module O⟦X⟧ N]
    (hN : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N) :
    Subsingleton (greenbergBaseIwasawaAdjoint O N) := by
  have _ : Module.Finite O⟦X⟧ N := hN.finite
  have hdim : ringKrullDim O⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hrad : maximalIdeal O⟦X⟧ ≤ (Module.annihilator O⟦X⟧ N).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP_le, hP_prime⟩ ↦ ?_
    have hht : 1 < P.height :=
      (TauCeti.Iwasawa.isPseudoNull_iff_annihilator.mp hN) ⟨P, hP_prime⟩ hP_le
    have hPmax : P = maximalIdeal O⟦X⟧ :=
      (Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim).mp hht
    exact hPmax.symm.le
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  have hϖ_mem : C ϖ ∈ maximalIdeal O⟦X⟧ := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap, constantCoeff_C]
    exact (mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hX_mem : (X : O⟦X⟧) ∈ maximalIdeal O⟦X⟧ := TauCeti.PowerSeries.X_mem_maximalIdeal
  have hϖk_ann : (C (ϖ ^ k) : O⟦X⟧) ∈ Module.annihilator O⟦X⟧ N := by
    rw [map_pow]
    exact hk (Ideal.pow_mem_pow hϖ_mem k)
  have hXk_ann : (X : O⟦X⟧) ^ k ∈ Module.annihilator O⟦X⟧ N :=
    hk (Ideal.pow_mem_pow hX_mem k)
  have hϖk_reg : IsSMulRegular O⟦X⟧ (C (ϖ ^ k) : O⟦X⟧) := by
    refine (isRegular_iff_ne_zero.mpr ?_).left.isSMulRegular
    rw [ne_eq, map_eq_zero_iff _ PowerSeries.C_injective]
    exact pow_ne_zero k hϖ.ne_zero
  exact greenbergBase_ext_one_subsingleton_of_regularPair hϖk_ann hXk_ann hϖk_reg
    (greenbergBase_isSMulRegular_X_pow_quot_C_pow hϖ k)

/-- **Invariance of the Iwasawa Adjoint Modulo $M_{\mathrm{fin}}$**:
for every finitely generated torsion $O\llbracket X \rrbracket$-module $M$, the canonical
quotient map $M \twoheadrightarrow M / M_{\mathrm{fin}}$ induces a $\Lambda$-linear isomorphism
$\alpha(M / M_{\mathrm{fin}}) \simeq_\Lambda \alpha(M)$. -/
theorem greenbergBase_iwasawaAdjoint_quotMaxFinite_equiv
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M : Type u} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    Nonempty (greenbergBaseIwasawaAdjoint O (greenbergBaseMaxFiniteQuot O M) ≃ₗ[O⟦X⟧]
      greenbergBaseIwasawaAdjoint O M) := by
  let N := greenbergBaseMaxFinite O M
  have hN_pn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N := TauCeti.Iwasawa.isPseudoNull_maxPseudoNull
  have hN_tors : Module.IsTorsion O⟦X⟧ N := hN_pn.isTorsion
  have hex : Function.Exact N.subtype N.mkQ := fun x ↦
    ⟨fun hx ↦ ⟨⟨x, (Submodule.Quotient.mk_eq_zero N).mp hx⟩, rfl⟩,
     fun ⟨y, hy⟩ ↦ hy ▸ (Submodule.Quotient.mk_eq_zero N).mpr y.2⟩
  have hS : (ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
      (ModuleCat.hom_ext hex.linearMap_comp_eq_zero)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hex (Submodule.subtype_injective N) N.mkQ_surjective
  have hsub0 : Subsingleton (Ext (ModuleCat.of O⟦X⟧ N) (ModuleCat.of O⟦X⟧ O⟦X⟧) 0) :=
    (greenbergBase_ext_zero_subsingleton_of_isTorsion hN_tors).2
  have hsub1 : Subsingleton (greenbergBaseIwasawaAdjoint O N) :=
    greenbergBase_iwasawaAdjoint_subsingleton_of_isPseudoNull hN_pn
  let mapQ : greenbergBaseIwasawaAdjoint O (greenbergBaseMaxFiniteQuot O M) →ₗ[O⟦X⟧]
      greenbergBaseIwasawaAdjoint O M :=
    { toFun := fun e ↦ (Ext.mk₀ (ModuleCat.ofHom N.mkQ)).comp e (zero_add 1)
      map_add' := fun e₁ e₂ ↦ Ext.comp_add _ e₁ e₂ (zero_add 1)
      map_smul' := fun r e ↦ by
        simp only [RingHom.id_apply]
        exact Ext.comp_smul _ e (zero_add 1) r }
  have hbij : Function.Bijective mapQ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro e he
      obtain ⟨e₀, rfl⟩ :=
        Ext.contravariant_sequence_exact₃ hS (ModuleCat.of O⟦X⟧ O⟦X⟧) e he (add_zero 1)
      have he₀ : e₀ = 0 := hsub0.elim e₀ 0
      simp only [he₀, Ext.comp_zero]
    · intro e
      have hf0 : (Ext.mk₀ (ModuleCat.ofHom N.subtype)).comp e (zero_add 1) = 0 := hsub1.elim _ 0
      exact Ext.contravariant_sequence_exact₂ hS (ModuleCat.of O⟦X⟧ O⟦X⟧) e hf0
  exact ⟨LinearEquiv.ofBijective mapQ hbij⟩

private lemma greenbergBase_dual_map_injective_of_square_resolution {A : Type u} [CommRing A]
    [IsDomain A] {M : Type u} [AddCommGroup M] [Module A M] (hM : Module.IsTorsion A M)
    {t : ℕ} {Φ : (Fin t → A) →ₗ[A] (Fin t → A)} {π : (Fin t → A) →ₗ[A] M}
    (hΦπ : Function.Exact Φ π) (hπ : Function.Surjective π) :
    Function.Injective Φ.dualMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro α hα
  have hker : LinearMap.range Φ ≤ LinearMap.ker α := by
    rintro _ ⟨v, rfl⟩
    exact congrFun (congrArg DFunLike.coe hα) v
  have hkerπ : LinearMap.ker π ≤ LinearMap.ker α := by
    intro v hv
    obtain ⟨u, rfl⟩ := (hΦπ v).mp hv
    exact hker ⟨u, rfl⟩
  let β : M →ₗ[A] A :=
    (Submodule.liftQ (LinearMap.ker π) α hkerπ).comp
      (LinearMap.quotKerEquivOfSurjective π hπ).symm.toLinearMap
  have hβ0 : β = 0 := (greenbergBase_ext_zero_subsingleton_of_isTorsion hM).1.elim β 0
  apply LinearMap.ext
  intro v
  have hv : β (π v) = α v := by
    change Submodule.liftQ (LinearMap.ker π) α hkerπ
      ((LinearMap.quotKerEquivOfSurjective π hπ).symm (π v)) = α v
    have hq : (LinearMap.quotKerEquivOfSurjective π hπ).symm (π v) = Submodule.Quotient.mk v :=
      (LinearMap.quotKerEquivOfSurjective π hπ).injective (by
        rw [LinearEquiv.apply_symm_apply]; rfl)
    rw [hq, Submodule.liftQ_apply]
  rw [← hv, hβ0, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **Transposed Square Resolution of $\mathrm{Ext}^1_A(M, A)$**:
given an exact square finite free resolution $0 \to A^t \xrightarrow{\Phi} A^t \xrightarrow{\pi}
M \to 0$ of a torsion module $M$ over an integral domain $A$, $\mathrm{Ext}^1_A(M, A)$ is
$A$-linearly isomorphic to $\mathrm{coker}(\Phi^* : (A^t)^* \to (A^t)^*)$ and sits in an injective
square finite free resolution with matrix $(\mathrm{toMatrix}\ \Phi)^T$. -/
theorem greenbergBase_ext_one_equiv_coker_dualMap {A : Type u} [CommRing A] [IsDomain A]
    {M : Type u} [AddCommGroup M] [Module A M] (hM : Module.IsTorsion A M)
    {t : ℕ} {Φ : (Fin t → A) →ₗ[A] (Fin t → A)} {π : (Fin t → A) →ₗ[A] M}
    (hΦ : Function.Injective Φ) (hΦπ : Function.Exact Φ π) (hπ : Function.Surjective π) :
    Nonempty (Ext (ModuleCat.of A M) (ModuleCat.of A A) 1 ≃ₗ[A]
        (Module.Dual A (Fin t → A) ⧸ LinearMap.range Φ.dualMap)) ∧
      Function.Injective Φ.dualMap := by
  have hS : (ShortComplex.mk (ModuleCat.ofHom Φ) (ModuleCat.ofHom π)
      (ModuleCat.hom_ext hΦπ.linearMap_comp_eq_zero)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hΦπ hΦ hπ
  have hdualInj : Function.Injective Φ.dualMap :=
    greenbergBase_dual_map_injective_of_square_resolution hM hΦπ hπ
  have _ : Projective (ModuleCat.of A (Fin t → A)) := greenbergBase_projective_of_free
  let toCat :
      Module.Dual A (Fin t → A) ≃ₗ[A] (ModuleCat.of A (Fin t → A) ⟶ ModuleCat.of A A) :=
    { toFun := ModuleCat.ofHom
      invFun := ModuleCat.Hom.hom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let δ : Module.Dual A (Fin t → A) →ₗ[A] Ext (ModuleCat.of A M) (ModuleCat.of A A) 1 :=
    { toFun := fun α ↦ hS.extClass.comp (Ext.mk₀ (toCat α)) (add_zero 1)
      map_add' := fun α₁ α₂ ↦ by
        rw [map_add, Ext.mk₀_add, Ext.comp_add]
      map_smul' := fun r α ↦ by
        simp only [RingHom.id_apply]
        rw [map_smul, Ext.mk₀_smul, Ext.comp_smul] }
  have hδ_surj : Function.Surjective δ := fun e ↦ by
    have h0 : (Ext.mk₀ (ModuleCat.ofHom π)).comp e (zero_add 1) = 0 :=
      (HasProjectiveDimensionLT.subsingleton (ModuleCat.of A (Fin t → A)) 1 1 le_rfl _).elim _ 0
    obtain ⟨e₀, rfl⟩ :=
      Ext.contravariant_sequence_exact₃ hS (ModuleCat.of A A) e h0 (add_zero 1)
    obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective e₀
    exact ⟨f.hom, rfl⟩
  have hδ_ker : LinearMap.ker δ = LinearMap.range Φ.dualMap := by
    ext α
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hα
      obtain ⟨e₀, he₀⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of A A)
        (Ext.mk₀ (toCat α)) (add_zero 1) hα
      obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective e₀
      refine ⟨f.hom, ?_⟩
      have hmk : Ext.mk₀ ((ModuleCat.ofHom Φ) ≫ f) = Ext.mk₀ (toCat α) := by
        simpa only [Ext.homEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] using he₀
      have hhom : (ModuleCat.ofHom Φ) ≫ f = toCat α := Ext.homEquiv₀.symm.injective hmk
      exact congrArg ModuleCat.Hom.hom hhom
    · rintro ⟨β, rfl⟩
      have hcomp : Ext.mk₀ (toCat (Φ.dualMap β)) =
          (Ext.mk₀ (ModuleCat.ofHom Φ)).comp (Ext.mk₀ (toCat β)) (zero_add 0) := by
        rw [Ext.mk₀_comp_mk₀]
        rfl
      change hS.extClass.comp (Ext.mk₀ (toCat (Φ.dualMap β))) (add_zero 1) = 0
      rw [hcomp]
      exact ShortComplex.ShortExact.extClass_comp_assoc hS _
  let eCoker : (Module.Dual A (Fin t → A) ⧸ LinearMap.range Φ.dualMap) ≃ₗ[A]
      Ext (ModuleCat.of A M) (ModuleCat.of A A) 1 :=
    (Submodule.quotEquivOfEq _ _ hδ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective δ hδ_surj)
  exact ⟨⟨eCoker.symm⟩, hdualInj⟩

private lemma greenbergBase_det_dualMap_eq {A : Type u} [CommRing A] {t : ℕ}
    (Φ : (Fin t → A) →ₗ[A] (Fin t → A)) :
    let eD : Module.Dual A (Fin t → A) ≃ₗ[A] (Fin t → A) :=
      (Pi.basisFun A (Fin t)).dualBasis.equivFun
    LinearMap.det (eD.toLinearMap.comp (Φ.dualMap.comp eD.symm.toLinearMap)) =
      LinearMap.det Φ := by
  intro eD
  let b := Pi.basisFun A (Fin t)
  have hmat : LinearMap.toMatrix b b (eD.toLinearMap.comp (Φ.dualMap.comp eD.symm.toLinearMap)) =
      (LinearMap.toMatrix b b Φ).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]
    have hsymm : eD.symm (b j) = b.dualBasis j := by
      apply eD.injective
      rw [LinearEquiv.apply_symm_apply]
      ext k
      change b j k = b.dualBasis.equivFun (b.dualBasis j) k
      rw [Module.Basis.equivFun_self]
      simp [b, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    change (b.repr (eD (Φ.dualMap (eD.symm (b j))))) i = (b.repr (Φ (b i))) j
    rw [hsymm]
    change (b.dualBasis.equivFun (Φ.dualMap (b.dualBasis j))) i = (b.repr (Φ (b i))) j
    rw [Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr, LinearMap.dualMap_apply,
      Module.Basis.dualBasis_apply]
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, hmat, Matrix.det_transpose]

/-- Finiteness of the Iwasawa adjoint $\alpha(M)$ for every finitely generated torsion
$O\llbracket X \rrbracket$-module $M$. -/
theorem greenbergBase_iwasawaAdjoint_finite
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M : Type u} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    Module.Finite O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) := by
  obtain ⟨_, htorsM', hpnfM', _, _⟩ := greenbergBase_maxFiniteQuot_properties hM
  obtain ⟨eQuot⟩ := greenbergBase_iwasawaAdjoint_quotMaxFinite_equiv (O := O) (M := M)
  have hdim : ringKrullDim O⟦X⟧ ≤ 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨t, Φ, π, hΦ, hΦπ, hπ⟩ :=
    TauCeti.Iwasawa.exists_square_free_resolution_of_isTorsion_of_isPseudoNullFree hdim htorsM'
  obtain ⟨⟨eExtM'⟩, _⟩ := greenbergBase_ext_one_equiv_coker_dualMap htorsM' hΦ hΦπ hπ
  have _ : Module.Finite O⟦X⟧ (Module.Dual O⟦X⟧ (Fin t → O⟦X⟧)) :=
    Module.Finite.equiv (Pi.basisFun O⟦X⟧ (Fin t)).dualBasis.equivFun.symm
  exact Module.Finite.equiv (eExtM'.symm.trans eQuot)

/-- **Structure and Reflexivity Theorem for the Iwasawa Adjoint $\alpha(M)$**:
for every discrete valuation ring $O$ and every finitely generated torsion
$O\llbracket X \rrbracket$-module $M$:
1. $\alpha(M)$ is finitely generated, torsion, and pseudo-null-free over $O\llbracket X \rrbracket$,
   with `HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ (α M)) 1`;
2. $\mathrm{Fitt}_0^\Lambda(\alpha(M)) = \mathrm{char}_\Lambda(\alpha(M)) =
   \mathrm{char}_\Lambda(M)$;
3. **Biduality**: $\alpha(\alpha(M)) \simeq_\Lambda M / M_{\mathrm{fin}}$. -/
theorem greenbergBase_iwasawaAdjoint_structure_and_biduality
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M : Type u} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    let _ : Module.Finite O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) :=
      greenbergBase_iwasawaAdjoint_finite hM
    Module.Finite O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) ∧
      Module.IsTorsion O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) ∧
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) ∧
      HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ (greenbergBaseIwasawaAdjoint O M)) 1 ∧
      TauCeti.fittingIdeal O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) 0 =
        TauCeti.Iwasawa.charIdeal O⟦X⟧ M ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) =
        TauCeti.Iwasawa.charIdeal O⟦X⟧ M ∧
      Nonempty (greenbergBaseIwasawaAdjoint O (greenbergBaseIwasawaAdjoint O M) ≃ₗ[O⟦X⟧]
        greenbergBaseMaxFiniteQuot O M) := by
  dsimp only
  let _ : Module.Finite O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) :=
    greenbergBase_iwasawaAdjoint_finite hM
  let M' := greenbergBaseMaxFiniteQuot O M
  obtain ⟨_, htorsM', hpnfM', _, hcharM'⟩ := greenbergBase_maxFiniteQuot_properties hM
  obtain ⟨eQuot⟩ := greenbergBase_iwasawaAdjoint_quotMaxFinite_equiv (O := O) (M := M)
  have hdim : ringKrullDim O⟦X⟧ ≤ 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have _ : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim
  obtain ⟨t, Φ, π, hΦ, hΦπ, hπ⟩ :=
    TauCeti.Iwasawa.exists_square_free_resolution_of_isTorsion_of_isPseudoNullFree hdim htorsM'
  obtain ⟨⟨eExtM'⟩, hdualInj⟩ :=
    greenbergBase_ext_one_equiv_coker_dualMap htorsM' hΦ hΦπ hπ
  let eD : Module.Dual O⟦X⟧ (Fin t → O⟦X⟧) ≃ₗ[O⟦X⟧] (Fin t → O⟦X⟧) :=
    (Pi.basisFun O⟦X⟧ (Fin t)).dualBasis.equivFun
  let Ψ : (Fin t → O⟦X⟧) →ₗ[O⟦X⟧] (Fin t → O⟦X⟧) :=
    eD.toLinearMap.comp (Φ.dualMap.comp eD.symm.toLinearMap)
  have hΨ_inj : Function.Injective Ψ := eD.injective.comp (hdualInj.comp eD.symm.injective)
  have hrange : Submodule.map eD.toLinearMap (LinearMap.range Φ.dualMap) = LinearMap.range Ψ := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, Ψ,
      LinearMap.comp_apply]
    exact ⟨fun ⟨_, ⟨α, rfl⟩, hv⟩ ↦
        ⟨eD α, by simpa only [LinearEquiv.symm_apply_apply] using hv⟩,
      fun ⟨w, hw⟩ ↦ ⟨Φ.dualMap (eD.symm w), ⟨eD.symm w, rfl⟩, hw⟩⟩
  let eCoker :
      (Module.Dual O⟦X⟧ (Fin t → O⟦X⟧) ⧸ LinearMap.range Φ.dualMap) ≃ₗ[O⟦X⟧]
        ((Fin t → O⟦X⟧) ⧸ LinearMap.range Ψ) :=
    greenbergBase_quotientMapEquiv eD (LinearMap.range Φ.dualMap) (LinearMap.range Ψ) hrange
  let eTotal :
      greenbergBaseIwasawaAdjoint O M ≃ₗ[O⟦X⟧]
        ((Fin t → O⟦X⟧) ⧸ LinearMap.range Ψ) :=
    eQuot.symm.trans (eExtM'.trans eCoker)
  let πΨ : (Fin t → O⟦X⟧) →ₗ[O⟦X⟧] greenbergBaseIwasawaAdjoint O M :=
    eTotal.symm.toLinearMap.comp (LinearMap.range Ψ).mkQ
  have hπΨ_surj : Function.Surjective πΨ :=
    eTotal.symm.surjective.comp (Submodule.mkQ_surjective _)
  have hΨπ : Function.Exact Ψ πΨ := fun v ↦ by
    change eTotal.symm (Submodule.Quotient.mk v) = 0 ↔ v ∈ Set.range Ψ
    rw [map_eq_zero_iff _ eTotal.symm.injective, Submodule.Quotient.mk_eq_zero]
    rfl
  obtain ⟨htorsA, hpnfA⟩ :=
    (TauCeti.Iwasawa.isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution hdim).mpr
      ⟨t, Ψ, πΨ, hΨ_inj, hΨπ, hπΨ_surj⟩
  have hpdA :
      HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ (greenbergBaseIwasawaAdjoint O M)) 1 :=
    greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.mpr hpnfA
  have hkerπ : LinearMap.ker π = LinearMap.range Φ := hΦπ.linearMap_ker_eq
  let eM'Coker : M' ≃ₗ[O⟦X⟧] ((Fin t → O⟦X⟧) ⧸ LinearMap.range Φ) :=
    (LinearMap.quotKerEquivOfSurjective π hπ).symm.trans (Submodule.quotEquivOfEq _ _ hkerπ)
  have hfitΦ : TauCeti.fittingIdeal O⟦X⟧ M' 0 = Ideal.span {LinearMap.det Φ} := by
    rw [TauCeti.fittingIdeal_congr eM'Coker 0, LinearMap.fittingIdeal_coker_zero_eq_span_det]
  have hfitΨ : TauCeti.fittingIdeal O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) 0 =
      Ideal.span {LinearMap.det Ψ} := by
    rw [TauCeti.fittingIdeal_congr eTotal 0, LinearMap.fittingIdeal_coker_zero_eq_span_det]
  have hdetEq : LinearMap.det Ψ = LinearMap.det Φ := greenbergBase_det_dualMap_eq Φ
  have hfitEqM' : TauCeti.fittingIdeal O⟦X⟧ M' 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M' :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim htorsM').mpr hpnfM'
  have hfitEqA : TauCeti.fittingIdeal O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) 0 =
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim htorsA).mpr hpnfA
  have hfitA_charM : TauCeti.fittingIdeal O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) 0 =
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M := by
    rw [hfitΨ, hdetEq, ← hfitΦ, hfitEqM', hcharM']
  have hcharA_charM : TauCeti.Iwasawa.charIdeal O⟦X⟧ (greenbergBaseIwasawaAdjoint O M) =
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M :=
    hfitEqA.symm.trans hfitA_charM
  -- Now prove biduality `α(α(M)) ≃ₗ[Λ] M'`.
  obtain ⟨⟨eDouble⟩, _⟩ :=
    greenbergBase_ext_one_equiv_coker_dualMap htorsA hΨ_inj hΨπ hπΨ_surj
  let eEval :
      (Fin t → O⟦X⟧) ≃ₗ[O⟦X⟧]
        Module.Dual O⟦X⟧ (Module.Dual O⟦X⟧ (Fin t → O⟦X⟧)) :=
    Module.evalEquiv O⟦X⟧ (Fin t → O⟦X⟧)
  let eB : (Fin t → O⟦X⟧) ≃ₗ[O⟦X⟧] Module.Dual O⟦X⟧ (Fin t → O⟦X⟧) :=
    eEval.trans eD.symm.dualMap
  have hintertwine : ∀ v : Fin t → O⟦X⟧, Ψ.dualMap (eB v) = eB (Φ v) := fun v ↦ by
    apply LinearMap.ext
    intro w
    change (eB v) (eD (Φ.dualMap (eD.symm w))) = (eB (Φ v)) w
    simp only [eB, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, eEval,
      Module.evalEquiv_apply, Module.Dual.eval_apply, LinearEquiv.symm_apply_apply,
      LinearMap.dualMap_apply]
  have hrangeB : Submodule.map eB.toLinearMap (LinearMap.range Φ) =
      LinearMap.range Ψ.dualMap := by
    ext α
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨eB v, hintertwine v⟩
    · rintro ⟨β, rfl⟩
      refine ⟨Φ (eB.symm β), ⟨eB.symm β, rfl⟩, ?_⟩
      rw [← hintertwine, LinearEquiv.apply_symm_apply]
  let eBQuot : ((Fin t → O⟦X⟧) ⧸ LinearMap.range Φ) ≃ₗ[O⟦X⟧]
      (Module.Dual O⟦X⟧ (Fin t → O⟦X⟧) ⧸ LinearMap.range Ψ.dualMap) :=
    greenbergBase_quotientMapEquiv eB (LinearMap.range Φ) (LinearMap.range Ψ.dualMap) hrangeB
  exact ⟨inferInstance, htorsA, hpnfA, hpdA, hfitA_charM, hcharA_charM,
    ⟨eDouble.trans (eBQuot.symm.trans eM'Coker.symm)⟩⟩

private lemma greenbergBase_ext_two_residue_nontrivial
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    Nontrivial (Ext (ModuleCat.of O⟦X⟧ (O⟦X⟧ ⧸ maximalIdeal O⟦X⟧))
      (ModuleCat.of O⟦X⟧ O⟦X⟧) 2) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let a : O⟦X⟧ := C ϖ
  let b : O⟦X⟧ := X
  have hmax : maximalIdeal O⟦X⟧ = Ideal.span {a, b} :=
    TauCeti.PowerSeries.maximalIdeal_eq_span_C_X hϖ
  have ha_ne : a ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ PowerSeries.C_injective]; exact hϖ.ne_zero
  have hb_ne : b ≠ 0 := PowerSeries.X_ne_zero
  have hprime_a : (Ideal.span {a}).IsPrime :=
    (Ideal.span_singleton_prime ha_ne).mpr (PowerSeries.prime_C_iff.mpr hϖ.prime)
  have hb_not_a : b ∉ Ideal.span {a} := fun hb ↦ by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hb
    have h1 := congrArg (PowerSeries.coeff (R := O) 1) hg
    rw [PowerSeries.coeff_one_X, PowerSeries.coeff_C_mul] at h1
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one (PowerSeries.coeff (R := O) 1 g) h1.symm)
  -- Step 1: Koszul resolution `0 → Λ --Φ--> Λ² --π--> 𝔪_Λ → 0`.
  have ha_mem : a ∈ maximalIdeal O⟦X⟧ := hmax ▸ Ideal.subset_span (by simp)
  have hb_mem : b ∈ maximalIdeal O⟦X⟧ := hmax ▸ Ideal.subset_span (by simp)
  let Φ : (Fin 1 → O⟦X⟧) →ₗ[O⟦X⟧] (Fin 2 → O⟦X⟧) :=
    { toFun := fun u ↦ Fin.cons (-b * u 0) (fun _ ↦ a * u 0)
      map_add' := fun u v ↦ funext fun i ↦ by
        fin_cases i
        · change -b * (u 0 + v 0) = -b * u 0 + -b * v 0; ring
        · change a * (u 0 + v 0) = a * u 0 + a * v 0; ring
      map_smul' := fun r u ↦ funext fun i ↦ by
        fin_cases i
        · change -b * (r * u 0) = r * (-b * u 0); ring
        · change a * (r * u 0) = r * (a * u 0); ring }
  let π₀ : (Fin 2 → O⟦X⟧) →ₗ[O⟦X⟧] O⟦X⟧ :=
    a • LinearMap.proj (0 : Fin 2) + b • LinearMap.proj (1 : Fin 2)
  let π : (Fin 2 → O⟦X⟧) →ₗ[O⟦X⟧] maximalIdeal O⟦X⟧ :=
    π₀.codRestrict (maximalIdeal O⟦X⟧) fun v ↦
      add_mem (Ideal.mul_mem_right _ _ ha_mem) (Ideal.mul_mem_right _ _ hb_mem)
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hu0 : -b * u 0 = 0 := congrFun hu 0
    refine funext fun i ↦ ?_
    fin_cases i
    exact (mul_eq_zero.mp hu0).resolve_left (neg_ne_zero.mpr hb_ne)
  have hΦπ : Function.Exact Φ π := fun v ↦ by
    rw [Set.mem_range, Subtype.ext_iff]
    change a * v 0 + b * v 1 = 0 ↔ ∃ u : Fin 1 → O⟦X⟧, Φ u = v
    refine ⟨fun hrel ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hbv1 : b * v 1 ∈ Ideal.span {a} :=
        Ideal.mem_span_singleton.mpr ⟨-v 0, by linear_combination hrel⟩
      obtain ⟨c, hc⟩ :=
        Ideal.mem_span_singleton.mp ((hprime_a.mem_or_mem hbv1).resolve_left hb_not_a)
      have hv0 : v 0 = -b * c := mul_left_cancel₀ ha_ne (by linear_combination hrel + b * hc.symm)
      refine ⟨fun _ ↦ c, funext fun i ↦ ?_⟩
      fin_cases i
      · exact hv0.symm
      · exact hc.symm
    · rw [← hu]
      change a * (-b * u 0) + b * (a * u 0) = 0
      ring
  have hπ_surj : Function.Surjective π := by
    rintro ⟨z, hz⟩
    rw [hmax, Ideal.mem_span_pair] at hz
    obtain ⟨u₀, u₁, rfl⟩ := hz
    refine ⟨Fin.cons u₀ (fun _ ↦ u₁), Subtype.ext ?_⟩
    change a * u₀ + b * u₁ = u₀ * a + u₁ * b
    ring
  have hS₁ : (ShortComplex.mk (ModuleCat.ofHom Φ) (ModuleCat.ofHom π)
      (ModuleCat.hom_ext hΦπ.linearMap_comp_eq_zero)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hΦπ hΦ_inj hπ_surj
  -- Step 2: `0 → 𝔪 → Λ → Λ/𝔪 → 0` yields `Ext¹(𝔪, Λ) ↪ Ext²(Λ/𝔪, Λ)`.
  have hex₂ :
      Function.Exact (maximalIdeal O⟦X⟧).subtype (maximalIdeal O⟦X⟧).mkQ := fun x ↦
    ⟨fun hx ↦ ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).mp hx⟩, rfl⟩,
     fun ⟨y, hy⟩ ↦ hy ▸ (Submodule.Quotient.mk_eq_zero _).mpr y.2⟩
  have hS₂ : (ShortComplex.mk (ModuleCat.ofHom (maximalIdeal O⟦X⟧).subtype)
      (ModuleCat.ofHom (maximalIdeal O⟦X⟧).mkQ)
      (ModuleCat.hom_ext hex₂.linearMap_comp_eq_zero)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hex₂ (Submodule.subtype_injective _)
      (Submodule.mkQ_surjective _)
  have _ : Projective (ModuleCat.of O⟦X⟧ (Fin 1 → O⟦X⟧)) :=
    greenbergBase_projective_of_free
  have _ : Projective (ModuleCat.of O⟦X⟧ (Fin 2 → O⟦X⟧)) :=
    greenbergBase_projective_of_free
  have _ : Projective (ModuleCat.of O⟦X⟧ O⟦X⟧) := greenbergBase_projective_of_free
  let proj0 : (Fin 1 → O⟦X⟧) →ₗ[O⟦X⟧] O⟦X⟧ := LinearMap.proj (0 : Fin 1)
  let e₁ :
      Ext (ModuleCat.of O⟦X⟧ (maximalIdeal O⟦X⟧)) (ModuleCat.of O⟦X⟧ O⟦X⟧) 1 :=
    hS₁.extClass.comp (Ext.mk₀ (ModuleCat.ofHom proj0)) (add_zero 1)
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    obtain ⟨e₀, he₀⟩ :=
      Ext.contravariant_sequence_exact₁ hS₁ (ModuleCat.of O⟦X⟧ O⟦X⟧)
        (Ext.mk₀ (ModuleCat.ofHom proj0)) (add_zero 1) h0
    obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective e₀
    have hmk : Ext.mk₀ ((ModuleCat.ofHom Φ) ≫ f) = Ext.mk₀ (ModuleCat.ofHom proj0) := by
      simpa only [Ext.homEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] using he₀
    have hhom : (ModuleCat.ofHom Φ) ≫ f = ModuleCat.ofHom proj0 :=
      Ext.homEquiv₀.symm.injective hmk
    have h1 :=
      congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom hhom)) (fun _ ↦ (1 : O⟦X⟧))
    have hval : f.hom (Φ (fun _ ↦ 1)) = 1 := h1
    have hsplit :
        Φ (fun _ ↦ 1) = (-b) • Pi.single (0 : Fin 2) 1 + a • Pi.single (1 : Fin 2) 1 := by
      funext i; fin_cases i <;> simp [Φ]
    rw [hsplit, map_add, map_smul, map_smul] at hval
    have hmem : (1 : O⟦X⟧) ∈ maximalIdeal O⟦X⟧ := by
      rw [← hval]
      exact add_mem (Ideal.mul_mem_right _ _ ((maximalIdeal O⟦X⟧).neg_mem hb_mem))
        (Ideal.mul_mem_right _ _ ha_mem)
    exact (maximalIdeal.isMaximal O⟦X⟧).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
  let e₂ :
      Ext (ModuleCat.of O⟦X⟧ (O⟦X⟧ ⧸ maximalIdeal O⟦X⟧))
        (ModuleCat.of O⟦X⟧ O⟦X⟧) 2 :=
    hS₂.extClass.comp e₁ (by norm_num)
  have he₂_ne : e₂ ≠ 0 := by
    intro h0
    obtain ⟨eΛ, heΛ⟩ :=
      Ext.contravariant_sequence_exact₁ hS₂ (ModuleCat.of O⟦X⟧ O⟦X⟧) e₁
        (by norm_num) h0
    have hΛ0 : eΛ = 0 :=
      (HasProjectiveDimensionLT.subsingleton (ModuleCat.of O⟦X⟧ O⟦X⟧) 1 1 le_rfl _).elim _ 0
    rw [hΛ0, Ext.comp_zero] at heΛ
    exact he₁_ne heΛ.symm
  exact ⟨e₂, 0, he₂_ne⟩

/-- **$\mathrm{Ext}^2$-Vanishing Criterion**: for every discrete valuation ring $O$ and every
finitely generated $O\llbracket X \rrbracket$-module $M$,
$\mathrm{Ext}^2_\Lambda(M, \Lambda) = 0$ if and only if $M$ is pseudo-null-free. -/
theorem greenbergBase_ext_two_subsingleton_iff_isPseudoNullFree
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M : Type u} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    Subsingleton (Ext (ModuleCat.of O⟦X⟧ M) (ModuleCat.of O⟦X⟧ O⟦X⟧) 2) ↔
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M := by
  classical
  constructor
  · intro hsub
    by_contra hnot
    have hne : greenbergBaseMaxFinite O M ≠ ⊥ :=
      mt TauCeti.Iwasawa.maxPseudoNull_eq_bot_iff.mp hnot
    let N := greenbergBaseMaxFinite O M
    have hN_pn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N :=
      TauCeti.Iwasawa.isPseudoNull_maxPseudoNull
    have _ : Module.Finite O⟦X⟧ N := hN_pn.finite
    have hdim : ringKrullDim O⟦X⟧ = 2 :=
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
    -- Since `N` is nonzero and pseudo-null, `𝔪^k • N = 0` for a minimal `k ≥ 1`.
    have hrad : maximalIdeal O⟦X⟧ ≤ (Module.annihilator O⟦X⟧ N).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun P ⟨hP_le, hP_prime⟩ ↦ ?_
      have hht : 1 < P.height :=
        (TauCeti.Iwasawa.isPseudoNull_iff_annihilator.mp hN_pn) ⟨P, hP_prime⟩ hP_le
      exact ((Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim).mp hht).symm.le
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
    have hex_kill : ∃ m : ℕ, (maximalIdeal O⟦X⟧) ^ m • N = ⊥ := by
      refine ⟨k, (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_⟩
      refine Submodule.smul_induction_on hz (fun r hr y hy ↦ ?_) (fun u v hu hv ↦ by
        rw [hu, hv, add_zero])
      exact congrArg Subtype.val (Module.mem_annihilator.mp (hk hr) ⟨y, hy⟩)
    let k₀ := Nat.find hex_kill
    have hk₀_spec : (maximalIdeal O⟦X⟧) ^ k₀ • N = ⊥ := Nat.find_spec hex_kill
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, pow_zero, Ideal.one_eq_top, top_smul] at hk₀_spec
      exact hne hk₀_spec
    have hprev_ne : (maximalIdeal O⟦X⟧) ^ (k₀ - 1) • N ≠ ⊥ :=
      Nat.find_min hex_kill (Nat.sub_lt hk₀_pos Nat.one_pos)
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hprev_ne
    have hx_ker : ∀ r : O⟦X⟧, r • x = 0 ↔ r ∈ maximalIdeal O⟦X⟧ := by
      intro r
      constructor
      · intro hr
        by_contra hnotm
        have hu : IsUnit r := (IsLocalRing.notMem_maximalIdeal).mp hnotm
        obtain ⟨u, rfl⟩ := hu
        have h0 : ((u⁻¹ : O⟦X⟧ˣ) : O⟦X⟧) • ((u : O⟦X⟧) • x) = 0 := by
          rw [hr, smul_zero]
        rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h0
        exact hx_ne h0
      · intro hr
        have hrx : r • x ∈ (maximalIdeal O⟦X⟧) ^ k₀ • N := by
          have hk1 : k₀ = 1 + (k₀ - 1) := (Nat.add_sub_of_le hk₀_pos).symm
          rw [hk1, pow_add, pow_one, mul_smul]
          exact Submodule.smul_mem_smul hr hx_mem
        exact (Submodule.mem_bot _).mp (hk₀_spec ▸ hrx)
    let φ : O⟦X⟧ →ₗ[O⟦X⟧] M := LinearMap.toSpanSingleton O⟦X⟧ M x
    have hker_le : maximalIdeal O⟦X⟧ ≤ LinearMap.ker φ := fun r hr ↦ by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact (hx_ker r).mpr hr
    let ι : (O⟦X⟧ ⧸ maximalIdeal O⟦X⟧) →ₗ[O⟦X⟧] M :=
      Submodule.liftQ (maximalIdeal O⟦X⟧) φ hker_le
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | H r =>
        exact (Submodule.Quotient.mk_eq_zero _).mpr ((hx_ker r).mp hq)
    let Q := M ⧸ LinearMap.range ι
    have _ : Module.Finite O⟦X⟧ Q := inferInstance
    have hex : Function.Exact ι (LinearMap.range ι).mkQ := fun m ↦ by
      change Submodule.Quotient.mk m = 0 ↔ m ∈ Set.range ι
      rw [Submodule.Quotient.mk_eq_zero]
      rfl
    have hS : (ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom (LinearMap.range ι).mkQ)
        (ModuleCat.hom_ext hex.linearMap_comp_eq_zero)).ShortExact :=
      ModuleCat.shortComplex_shortExact _ hex hι_inj (Submodule.mkQ_surjective _)
    have hQ2 : HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ Q) 2 :=
      greenbergBase_hasProjectiveDimensionLE_two
    have hsub3 : Subsingleton (Ext (ModuleCat.of O⟦X⟧ Q) (ModuleCat.of O⟦X⟧ O⟦X⟧) 3) :=
      HasProjectiveDimensionLT.subsingleton (ModuleCat.of O⟦X⟧ Q) 3 3 le_rfl _
    let ResExt :=
      Ext (ModuleCat.of O⟦X⟧ (O⟦X⟧ ⧸ maximalIdeal O⟦X⟧))
        (ModuleCat.of O⟦X⟧ O⟦X⟧) 2
    have hsubRes : Subsingleton ResExt := by
      refine ⟨fun e₁ e₂ ↦ ?_⟩
      suffices hz : ∀ e : ResExt, e = 0 by rw [hz e₁, hz e₂]
      intro e
      have h3 : hS.extClass.comp e (by norm_num : 1 + 2 = 3) = 0 := hsub3.elim _ 0
      obtain ⟨eM, heM⟩ :=
        Ext.contravariant_sequence_exact₁ hS (ModuleCat.of O⟦X⟧ O⟦X⟧) e
          (by norm_num : 1 + 2 = 3) h3
      have heM0 : eM = 0 := hsub.elim eM 0
      rw [heM0, Ext.comp_zero] at heM
      exact heM.symm
    have _ : Nontrivial ResExt := greenbergBase_ext_two_residue_nontrivial
    exact false_of_nontrivial_of_subsingleton ResExt
  · intro hpnf
    have _ : HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1 :=
      greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.mpr hpnf
    exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of O⟦X⟧ M) 2 2 le_rfl _

end IwasawaAdjoint

/-! ### 4. Greenberg $H^0$-Vanishing Criterion and Unified Eight-Way TFAE -/

section GreenbergCriterion

/-- **Greenberg $H^0$-Vanishing Criterion (Sufficiency)**:
if there exists $g \in \mathfrak{m}_\Lambda$ acting injectively on an
$O\llbracket X \rrbracket$-module $M$ (i.e. $M[g] = 0$), then $M$ is pseudo-null-free and contains
no nontrivial finite submodule. -/
theorem greenbergBase_isPseudoNullFree_of_torsionBy_eq_bot
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] {g : O⟦X⟧}
    (hg : g ∈ maximalIdeal O⟦X⟧) (h0 : Subsingleton (Submodule.torsionBy O⟦X⟧ M g)) :
    TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M := by
  have hdim : ringKrullDim O⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hreg : IsSMulRegular M g := by
    rw [isSMulRegular_iff_torsionBy_eq_bot]
    exact Submodule.subsingleton_iff_eq_bot.mp h0
  rw [TauCeti.Iwasawa.isPseudoNullFree_iff]
  intro N hN
  have _ : Module.Finite O⟦X⟧ N := hN.finite
  have hrad : maximalIdeal O⟦X⟧ ≤ (Module.annihilator O⟦X⟧ N).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP_le, hP_prime⟩ ↦ ?_
    have hht : 1 < P.height :=
      (TauCeti.Iwasawa.isPseudoNull_iff_annihilator.mp hN) ⟨P, hP_prime⟩ hP_le
    exact ((Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim).mp hht).symm.le
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  have hgk : g ^ k ∈ Module.annihilator O⟦X⟧ N := hk (Ideal.pow_mem_pow hg k)
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hgx : g ^ k • x = 0 := congrArg Subtype.val (Module.mem_annihilator.mp hgk ⟨x, hx⟩)
  exact (hreg.pow k) (by simpa only [smul_zero] using hgx)

private lemma greenbergBase_torsionBy_quotient_prime_pow_eq_bot {A : Type u} [CommRing A]
    [IsDomain A] {P : Ideal A} [hP : P.IsPrime] [hP_prin : P.IsPrincipal] {g : A} (hg : g ∉ P)
    (n : ℕ) : Submodule.torsionBy A (A ⧸ P ^ n) g = ⊥ := by
  obtain ⟨π, hπ⟩ : ∃ π : A, P = Ideal.span {π} :=
    ⟨Submodule.IsPrincipal.generator P, (Submodule.IsPrincipal.span_singleton_generator P).symm⟩
  have hπ_not_dvd : ¬ π ∣ g := fun h ↦ hg (hπ ▸ Ideal.mem_span_singleton.mpr h)
  by_cases hπ0 : π = 0
  · have hPbot : P = ⊥ := by rw [hπ, hπ0, Ideal.span_singleton_zero]
    have hg0 : g ≠ 0 := fun h ↦ hg (h ▸ P.zero_mem)
    cases n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, Submodule.eq_bot_iff]
      intro q _
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top
    | succ k =>
      have hpow : P ^ (k + 1) = ⊥ := by
        rw [hPbot, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero k)]
      rw [Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Submodule.mem_torsionBy_iff] at hq
      change Ideal.Quotient.mk (P ^ (k + 1)) (g * a) = 0 at hq
      rw [Ideal.Quotient.eq_zero_iff_mem, hpow, Submodule.mem_bot] at hq
      rw [Ideal.Quotient.eq_zero_iff_mem, hpow, Submodule.mem_bot]
      exact (mul_eq_zero.mp hq).resolve_left hg0
  · have hπ_prime : Prime π := (Ideal.span_singleton_prime hπ0).mp (hπ ▸ hP)
    have hstep : ∀ (k : ℕ) (a : A), g * a ∈ P ^ k → a ∈ P ^ k := by
      intro k
      induction k with
      | zero => intro a _; simp
      | succ k ih =>
        intro a ha
        rw [hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha ⊢
        have hπ_dvd_ga : π ∣ g * a := dvd_trans (dvd_pow_self π (Nat.succ_ne_zero k)) ha
        have hπ_dvd_a : π ∣ a := (hπ_prime.dvd_or_dvd hπ_dvd_ga).resolve_left hπ_not_dvd
        obtain ⟨a', rfl⟩ := hπ_dvd_a
        have hga' : π ^ k ∣ g * a' := by
          obtain ⟨c, hc⟩ := ha
          refine ⟨c, mul_left_cancel₀ hπ_prime.ne_zero ?_⟩
          calc
            π * (g * a') = g * (π * a') := by ring
            _ = π ^ (k + 1) * c := hc
            _ = π * (π ^ k * c) := by rw [pow_succ']; ring
        have ha' : a' ∈ P ^ k :=
          ih a' (by rw [hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact hga')
        rw [hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha'
        obtain ⟨c, rfl⟩ := ha'
        exact ⟨c, by rw [pow_succ']; ring⟩
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Submodule.mem_torsionBy_iff] at hq
    change Ideal.Quotient.mk (P ^ n) (g * a) = 0 at hq
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hstep n a (Ideal.Quotient.eq_zero_iff_mem.mp hq))

private lemma greenbergBase_exists_regular_maximalIdeal_of_isPseudoNullFree
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) [TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M] :
    ∃ g ∈ maximalIdeal O⟦X⟧, Subsingleton (Submodule.torsionBy O⟦X⟧ M g) := by
  classical
  have hdim : ringKrullDim O⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have _ : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim.le
  obtain ⟨ι, _, 𝔭, n, h𝔭n, ψ, hψ⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_pi_quotient_pow (A := O⟦X⟧) hM
  have hψ_inj : Function.Injective ψ := hψ.injective_of_isPseudoNullFree
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨(X : O⟦X⟧), TauCeti.PowerSeries.X_mem_maximalIdeal,
      Submodule.subsingleton_iff_eq_bot.mpr ?_⟩
    rw [Submodule.eq_bot_iff]
    intro x _
    apply hψ_inj
    rw [map_zero]
    exact funext fun i ↦ (hEmpty.false i).elim
  · obtain ⟨i₀⟩ := hNe
    have hnot_sub : ¬ (maximalIdeal O⟦X⟧ : Set O⟦X⟧) ⊆
        ⋃ i ∈ (Finset.univ : Finset ι), ((𝔭 i).asIdeal : Set O⟦X⟧) := by
      intro hsub
      obtain ⟨i, _, hi⟩ :=
        (Ideal.subset_union_prime (s := (Finset.univ : Finset ι)) (f := fun i ↦ (𝔭 i).asIdeal)
          i₀ i₀ (fun i _ _ _ ↦ (𝔭 i).isPrime)).mp hsub
      have hlt : 1 < (𝔭 i).asIdeal.height :=
        (Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim).mpr
          (le_antisymm (le_maximalIdeal (𝔭 i).isPrime.ne_top) hi)
      exact hlt.ne' (h𝔭n i).1
    rw [Set.not_subset] at hnot_sub
    obtain ⟨g, hg_mem, hg_not⟩ := hnot_sub
    have hg_not_i : ∀ i : ι, g ∉ (𝔭 i).asIdeal := fun i hgi ↦
      hg_not (Set.mem_biUnion (Finset.mem_univ i) hgi)
    refine ⟨g, hg_mem, Submodule.subsingleton_iff_eq_bot.mpr ?_⟩
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply hψ_inj
    rw [map_zero]
    funext i
    have _ : (𝔭 i).asIdeal.IsPrincipal :=
      UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (h𝔭n i).1
    have hbot_i : Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) g = ⊥ :=
      greenbergBase_torsionBy_quotient_prime_pow_eq_bot (hg_not_i i) (n i)
    have hgx : g • ψ x = 0 := by
      rw [← map_smul, (Submodule.mem_torsionBy_iff _ _).mp hx, map_zero]
    have hψxi :
        (ψ x) i ∈ Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) g :=
      (Submodule.mem_torsionBy_iff _ _).mpr (congrFun hgx i)
    exact (Submodule.mem_bot _).mp (hbot_i ▸ hψxi)

/-- **Greenberg–Jannsen Eight-Way Pseudo-Null-Free Criterion**:
for every discrete valuation ring $O$ with finite residue field and every finitely
generated torsion $O\llbracket X \rrbracket$-module $M$, the following eight conditions are
pairwise equivalent:
1. $M$ is pseudo-null-free (`IsPseudoNullFree O⟦X⟧ M`);
2. $M$ contains no nontrivial finite $O\llbracket X \rrbracket$-submodule;
3. $M_{\mathrm{fin}} = 0$;
4. ($H^0$ vanishing) $\exists g \in \mathfrak{m}_\Lambda$ with $M[g] = 0$;
5. $\mathrm{pd}_\Lambda(M) \le 1$ (`HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1`);
6. $\mathrm{Ext}^2_\Lambda(M, \Lambda) = 0$;
7. (Reflexivity of the Iwasawa adjoint) $M \simeq_\Lambda \alpha(\alpha(M))$;
8. $\mathrm{Fitt}_0^\Lambda(M) = \mathrm{char}_\Lambda(M)$. -/
theorem greenbergBase_criterion_tfae
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (ResidueField O)]
    {M : Type u} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    List.TFAE
      [TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M,
       ∀ N : Submodule O⟦X⟧ M, Finite N → N = ⊥,
       greenbergBaseMaxFinite O M = ⊥,
       ∃ g ∈ maximalIdeal O⟦X⟧, Subsingleton (Submodule.torsionBy O⟦X⟧ M g),
       HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1,
       Subsingleton (Ext (ModuleCat.of O⟦X⟧ M) (ModuleCat.of O⟦X⟧ O⟦X⟧) 2),
       Nonempty (M ≃ₗ[O⟦X⟧]
         greenbergBaseIwasawaAdjoint O (greenbergBaseIwasawaAdjoint O M)),
       TauCeti.fittingIdeal O⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M] := by
  have hdim : ringKrullDim O⟦X⟧ ≤ 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  tfae_have 1 ↔ 2 := (greenbergBase_noFiniteSubmodule_iff (O := O) (M := M)).2
  tfae_have 1 ↔ 3 := (greenbergBase_noFiniteSubmodule_iff (O := O) (M := M)).1
  tfae_have 1 ↔ 4 :=
    ⟨fun _ ↦ greenbergBase_exists_regular_maximalIdeal_of_isPseudoNullFree hM,
     fun ⟨_, hg, h0⟩ ↦ greenbergBase_isPseudoNullFree_of_torsionBy_eq_bot hg h0⟩
  tfae_have 1 ↔ 5 := greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.symm
  tfae_have 1 ↔ 6 := greenbergBase_ext_two_subsingleton_iff_isPseudoNullFree.symm
  tfae_have 1 ↔ 7 := by
    constructor
    · intro hpnf
      obtain ⟨_, _, _, _, _, _, ⟨ebid⟩⟩ :=
        greenbergBase_iwasawaAdjoint_structure_and_biduality hM
      have hbot : greenbergBaseMaxFinite O M = ⊥ :=
        TauCeti.Iwasawa.maxPseudoNull_eq_bot_iff.mpr hpnf
      exact ⟨(Submodule.quotEquivOfEqBot _ hbot).symm.trans ebid.symm⟩
    · rintro ⟨e⟩
      obtain ⟨_, htorsA, _, _, _, _, _⟩ :=
        greenbergBase_iwasawaAdjoint_structure_and_biduality hM
      obtain ⟨_, _, hpnfAA, _, _, _, _⟩ :=
        greenbergBase_iwasawaAdjoint_structure_and_biduality (M := greenbergBaseIwasawaAdjoint O M)
          htorsA
      exact e.isPseudoNullFree_iff.mpr hpnfAA
  tfae_have 1 ↔ 8 :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hM).symm
  tfae_finish

/-- **Specialization to $\Lambda = \mathbb{Z}_\ell\llbracket X \rrbracket$**:
unconditional eight-way Greenberg–Jannsen criterion for finitely generated torsion
$\mathbb{Z}_\ell\llbracket X \rrbracket$-modules. -/
theorem greenbergBase_padicInt_criterion_tfae (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {M : Type} [AddCommGroup M] [Module ℤ_[ℓ]⟦X⟧ M] [Module.Finite ℤ_[ℓ]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[ℓ]⟦X⟧ M) :
    List.TFAE
      [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ M,
       ∀ N : Submodule ℤ_[ℓ]⟦X⟧ M, Finite N → N = ⊥,
       greenbergBaseMaxFinite ℤ_[ℓ] M = ⊥,
       ∃ g ∈ maximalIdeal ℤ_[ℓ]⟦X⟧,
         Subsingleton (Submodule.torsionBy ℤ_[ℓ]⟦X⟧ M g),
       HasProjectiveDimensionLE (ModuleCat.of ℤ_[ℓ]⟦X⟧ M) 1,
       Subsingleton
         (Ext (ModuleCat.of ℤ_[ℓ]⟦X⟧ M) (ModuleCat.of ℤ_[ℓ]⟦X⟧ ℤ_[ℓ]⟦X⟧) 2),
       Nonempty (M ≃ₗ[ℤ_[ℓ]⟦X⟧]
         greenbergBaseIwasawaAdjoint ℤ_[ℓ] (greenbergBaseIwasawaAdjoint ℤ_[ℓ] M)),
       TauCeti.fittingIdeal ℤ_[ℓ]⟦X⟧ M 0 =
         TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ M] := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have _ : Finite (ResidueField ℤ_[ℓ]) :=
    Finite.of_equiv (ZMod ℓ) (PadicInt.residueField (p := ℓ)).symm.toEquiv
  exact greenbergBase_criterion_tfae hM

/-- **Concrete Positive & Negative Separation over $\mathbb{Z}_\ell\llbracket X \rrbracket$**:
on $M_+ = \Lambda / (X)$, all Greenberg conditions hold (including $\mathrm{pd}_\Lambda \le 1$,
$\mathrm{Ext}^2 = 0$, and adjoint reflexivity $M_+ \simeq \alpha(\alpha(M_+))$); on
$M_- = \Lambda / (X) \times \Lambda / (\ell, X)$, $M_{\mathrm{fin}} \neq 0$,
$\mathrm{pd}_\Lambda > 1$, $\mathrm{Ext}^2 \neq 0$, and $M_- \not\simeq \alpha(\alpha(M_-))$. -/
theorem greenbergBase_padicInt_separation_criterion (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    let Λ := ℤ_[ℓ]⟦X⟧
    let Mpos := Λ ⧸ Ideal.span {(X : Λ)}
    let Mneg := (Λ ⧸ Ideal.span {(X : Λ)}) × (Λ ⧸ Ideal.span {C (ℓ : ℤ_[ℓ]), X})
    (HasProjectiveDimensionLE (ModuleCat.of Λ Mpos) 1 ∧
      Subsingleton (Ext (ModuleCat.of Λ Mpos) (ModuleCat.of Λ Λ) 2) ∧
      Nonempty (Mpos ≃ₗ[Λ] greenbergBaseIwasawaAdjoint ℤ_[ℓ]
        (greenbergBaseIwasawaAdjoint ℤ_[ℓ] Mpos))) ∧
    (¬ HasProjectiveDimensionLE (ModuleCat.of Λ Mneg) 1 ∧
      Nontrivial (Ext (ModuleCat.of Λ Mneg) (ModuleCat.of Λ Λ) 2) ∧
      ¬ Nonempty (Mneg ≃ₗ[Λ] greenbergBaseIwasawaAdjoint ℤ_[ℓ]
        (greenbergBaseIwasawaAdjoint ℤ_[ℓ] Mneg))) := by
  dsimp only
  let Λ := ℤ_[ℓ]⟦X⟧
  let Mpos := Λ ⧸ Ideal.span {(X : Λ)}
  let Mneg := (Λ ⧸ Ideal.span {(X : Λ)}) × (Λ ⧸ Ideal.span {C (ℓ : ℤ_[ℓ]), X})
  have hpos_tors : Module.IsTorsion Λ Mpos :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero)
  have hpn_res : TauCeti.Iwasawa.IsPseudoNull Λ (Λ ⧸ Ideal.span {C (ℓ : ℤ_[ℓ]), X}) :=
    (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem (h𝔮 (Ideal.subset_span (by simp)))
        (h𝔮 (Ideal.subset_span (by simp)))
  have hneg_tors : Module.IsTorsion Λ Mneg := hpos_tors.prod hpn_res.isTorsion
  have hpos_pnf : TauCeti.Iwasawa.IsPseudoNullFree Λ Mpos :=
    TauCeti.Iwasawa.isPseudoNullFree_padicPowerSeries_quotient_X ℓ
  have hneg_not : ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ Mneg :=
    TauCeti.Iwasawa.not_isPseudoNullFree_padicPowerSeries_prod_witness ℓ
  have htfaePos := greenbergBase_padicInt_criterion_tfae ℓ hpos_tors
  have htfaeNeg := greenbergBase_padicInt_criterion_tfae ℓ hneg_tors
  refine ⟨⟨(htfaePos.out 1 5).mp hpos_pnf, (htfaePos.out 1 6).mp hpos_pnf,
      (htfaePos.out 1 7).mp hpos_pnf⟩,
    ⟨mt (htfaeNeg.out 1 5).mpr hneg_not,
      not_subsingleton_iff_nontrivial.mp (mt (htfaeNeg.out 1 6).mpr hneg_not),
      mt (htfaeNeg.out 1 7).mpr hneg_not⟩⟩

end GreenbergCriterion

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
