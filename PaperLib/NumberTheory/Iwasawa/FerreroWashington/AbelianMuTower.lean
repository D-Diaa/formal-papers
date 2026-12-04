/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
public import TauCeti.RingTheory.Iwasawa.MuInvariant
public import TauCeti.RingTheory.Iwasawa.StructureTheorem

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Abelian Kronecker–Weber Conductor Reduction, $\mu = 0$ Serre Closure, and Linear Tower Growth

This module develops the algebraic and Galois-arithmetic bridge in the Ferrero–Washington theorem
(Washington, *Introduction to Cyclotomic Fields*, GTM 83, Ch. 7, §§7.1 & 7.5, Theorem 7.15,
pp. 120–122 & 138–140; Ferrero–Washington, *Annals of Mathematics* 109 (1979), §1).

Over a discrete valuation ring $\mathcal{O}$, we define `HasZeroMuInvariant O M` for finitely
generated torsion $\mathcal{O}\llbracket X \rrbracket$-modules with $\mu_{\mathcal{O}}(M) = 0$,
prove Serre-subcategory closure across exact sequences, finite products/direct sums,
pseudo-isomorphisms, finite-kernel Kummer maps, and finite-cokernel restrictions, characterize
$\mu_{\mathcal{O}}(M) = 0$ by purely linear $p$-valuation growth $\ell n + c$, and construct the
Kronecker–Weber tame-wild conductor decomposition, canonical cyclotomic $\mathbb{Z}_p$-tower
`cyclotomicZpExtension p K`, and odd Stickelberger index `AbelianStickelbergerIndex K p`.

## Main declarations

* `PaperLib.FerreroWashington.AbelianTower.HasZeroMuInvariant`,
  `PaperLib.FerreroWashington.AbelianTower.hasZeroMuInvariant_iff_of_exact`,
  `PaperLib.FerreroWashington.AbelianTower.hasZeroMuInvariant_pi`,
  `PaperLib.FerreroWashington.AbelianTower.hasZeroMuInvariant_iff_of_isPseudoIsomorphism`.
* `PaperLib.FerreroWashington.AbelianTower.muInvariant_eq_zero_iff_exists_linear_padicValNat`,
  `muInvariant_eq_zero_iff_exists_linear_upper_bound_padicValNat`.
* `PaperLib.FerreroWashington.AbelianTower.kroneckerWeberConductor`,
  `PaperLib.FerreroWashington.AbelianTower.AbelianStickelbergerIndex`,
  `PaperLib.FerreroWashington.AbelianTower.cyclotomicZpExtension`,
  `PaperLib.FerreroWashington.AbelianTower.abelian_stickelberger_tower_linear_growth`.
-/

public section

open IsLocalRing PowerSeries
open scoped DirectSum Pointwise Polynomial PowerSeries

namespace PaperLib.FerreroWashington.AbelianTower

/-! ### 1. Serre-Subcategory Closure of $\mu_{\mathcal{O}}(M) = 0$ -/

section SerreClassClosure

/-- An $\mathcal{O}\llbracket X \rrbracket$-module $M$ over a discrete valuation ring $\mathcal{O}$
belongs to `HasZeroMuInvariant O M` if $M$ is finitely generated, torsion, and satisfies
$\mu_{\mathcal{O}}(M) = 0$. -/
@[expose]
def HasZeroMuInvariant (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] : Prop :=
  Module.Finite O⟦X⟧ M ∧ Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0

section BasicProjections

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]

/-- Finite generation over $\mathcal{O}\llbracket X \rrbracket$ from `HasZeroMuInvariant`. -/
theorem HasZeroMuInvariant.finite (h : HasZeroMuInvariant O M) : Module.Finite O⟦X⟧ M := h.1

/-- $\mathcal{O}\llbracket X \rrbracket$-torsion property from `HasZeroMuInvariant`. -/
theorem HasZeroMuInvariant.isTorsion (h : HasZeroMuInvariant O M) : Module.IsTorsion O⟦X⟧ M := h.2.1

/-- Vanishing $\mu_{\mathcal{O}}(M) = 0$ from `HasZeroMuInvariant`. -/
theorem HasZeroMuInvariant.muInvariant_eq_zero (h : HasZeroMuInvariant O M) :
    TauCeti.Iwasawa.muInvariant O M = 0 := h.2.2

/-- Every pseudo-null module over $\mathcal{O}\llbracket X \rrbracket$ has `HasZeroMuInvariant`. -/
theorem hasZeroMuInvariant_of_isPseudoNull (h : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ M) :
    HasZeroMuInvariant O M := by
  refine ⟨h.finite, h.isTorsion,
    TauCeti.Iwasawa.muInvariant_eq_zero_of_notMem_support fun hmem ↦ ?_⟩
  have hgt : 1 < (TauCeti.Iwasawa.verticalPrime O).asIdeal.height := h.one_lt_height hmem
  rw [TauCeti.Iwasawa.height_verticalPrime] at hgt
  exact lt_irrefl 1 hgt

/-- Every subsingleton module over $\mathcal{O}\llbracket X \rrbracket$ has `HasZeroMuInvariant`. -/
theorem hasZeroMuInvariant_of_subsingleton [Subsingleton M] : HasZeroMuInvariant O M :=
  hasZeroMuInvariant_of_isPseudoNull TauCeti.Iwasawa.IsPseudoNull.of_subsingleton

/-- Over a DVR with finite residue field, every finite module satisfies `HasZeroMuInvariant`. -/
theorem hasZeroMuInvariant_of_finite [Finite (ResidueField O)] [Finite M] :
    HasZeroMuInvariant O M :=
  hasZeroMuInvariant_of_isPseudoNull ((TauCeti.Iwasawa.isPseudoNull_iff_finite
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing).mpr ‹Finite M›)

end BasicProjections

/-- The zero module `PUnit` belongs to `HasZeroMuInvariant`. -/
@[simp]
theorem hasZeroMuInvariant_punit (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] : HasZeroMuInvariant O PUnit :=
  hasZeroMuInvariant_of_subsingleton

section ExactAndProducts

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma isTorsion_of_exact_domain {R M' M M'' : Type*} [CommRing R]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M''] {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}
    (hfg : Function.Exact f g) (hM' : Module.IsTorsion R M') (hM'' : Module.IsTorsion R M'') :
    Module.IsTorsion R M := fun x ↦ by
  obtain ⟨b, hb⟩ := @hM'' (g x)
  have hgx : g (b • x) = 0 := by rw [Submonoid.smul_def, map_smul, ← Submonoid.smul_def, hb]
  obtain ⟨y, hy⟩ := (hfg (b • x)).mp hgx
  obtain ⟨a, ha⟩ := @hM' y
  refine ⟨a * b, ?_⟩
  rw [mul_smul, ← hy, Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, ha, map_zero]

private lemma exact_ker_subtype_rangeRestrict {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := fun x ↦
  ⟨fun hx ↦ ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩, fun ⟨⟨_, hy⟩, hxy⟩ ↦ hxy ▸ Subtype.ext hy⟩

/-- **Serre-subcategory exact-sequence equivalence for `HasZeroMuInvariant`.** -/
theorem hasZeroMuInvariant_iff_of_exact {M' M M'' : Type*}
    [AddCommGroup M'] [Module O⟦X⟧ M'] [AddCommGroup M] [Module O⟦X⟧ M]
    [AddCommGroup M''] [Module O⟦X⟧ M''] {f : M' →ₗ[O⟦X⟧] M} {g : M →ₗ[O⟦X⟧] M''}
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    HasZeroMuInvariant O M ↔ HasZeroMuInvariant O M' ∧ HasZeroMuInvariant O M'' := by
  constructor
  · intro hM
    have : Module.Finite O⟦X⟧ M := hM.finite
    have hadd := TauCeti.Iwasawa.muInvariant_eq_add_of_exact (O := O) hM.isTorsion hfg hf hg
    rw [hM.muInvariant_eq_zero, eq_comm, Nat.add_eq_zero_iff] at hadd
    exact ⟨⟨.of_injective f hf, hM.isTorsion.of_injective hf, hadd.1⟩,
      ⟨.of_surjective g hg, hM.isTorsion.of_surjective hg, hadd.2⟩⟩
  · rintro ⟨hM', hM''⟩
    have : Module.Finite O⟦X⟧ M' := hM'.finite
    have : Module.Finite O⟦X⟧ M'' := hM''.finite
    have : Module.Finite O⟦X⟧ M := .of_exact hfg hg
    have htors := isTorsion_of_exact_domain hfg hM'.isTorsion hM''.isTorsion
    refine ⟨‹Module.Finite O⟦X⟧ M›, htors, ?_⟩
    rw [TauCeti.Iwasawa.muInvariant_eq_add_of_exact htors hfg hf hg,
      hM'.muInvariant_eq_zero, hM''.muInvariant_eq_zero, add_zero]

/-- Monomorphism closure of `HasZeroMuInvariant`. -/
theorem HasZeroMuInvariant.of_injective {M' M : Type*}
    [AddCommGroup M'] [Module O⟦X⟧ M'] [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : HasZeroMuInvariant O M) {f : M' →ₗ[O⟦X⟧] M} (hf : Function.Injective f) :
    HasZeroMuInvariant O M' :=
  ((hasZeroMuInvariant_iff_of_exact (LinearMap.exact_map_mkQ_range f) hf
    (LinearMap.range f).mkQ_surjective).mp hM).1

/-- Epimorphism closure of `HasZeroMuInvariant`. -/
theorem HasZeroMuInvariant.of_surjective {M M'' : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup M''] [Module O⟦X⟧ M'']
    (hM : HasZeroMuInvariant O M) {g : M →ₗ[O⟦X⟧] M''} (hg : Function.Surjective g) :
    HasZeroMuInvariant O M'' :=
  ((hasZeroMuInvariant_iff_of_exact (LinearMap.exact_subtype_ker_map g)
    (LinearMap.ker g).injective_subtype hg).mp hM).2

/-- Extension closure of `HasZeroMuInvariant` across a short exact sequence. -/
theorem HasZeroMuInvariant.of_exact {M' M M'' : Type*}
    [AddCommGroup M'] [Module O⟦X⟧ M'] [AddCommGroup M] [Module O⟦X⟧ M]
    [AddCommGroup M''] [Module O⟦X⟧ M''] {f : M' →ₗ[O⟦X⟧] M} {g : M →ₗ[O⟦X⟧] M''}
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hM' : HasZeroMuInvariant O M') (hM'' : HasZeroMuInvariant O M'') :
    HasZeroMuInvariant O M :=
  (hasZeroMuInvariant_iff_of_exact hfg hf hg).mpr ⟨hM', hM''⟩

/-- Submodule closure of `HasZeroMuInvariant`. -/
theorem HasZeroMuInvariant.submodule {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : HasZeroMuInvariant O M) (N : Submodule O⟦X⟧ M) : HasZeroMuInvariant O N :=
  hM.of_injective N.injective_subtype

/-- Quotient closure of `HasZeroMuInvariant`. -/
theorem HasZeroMuInvariant.quotient {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : HasZeroMuInvariant O M) (N : Submodule O⟦X⟧ M) : HasZeroMuInvariant O (M ⧸ N) :=
  hM.of_surjective N.mkQ_surjective

/-- Equivalence of `HasZeroMuInvariant O M` with those of $N$ and $M / N$. -/
theorem hasZeroMuInvariant_iff_submodule_and_quotient {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] (N : Submodule O⟦X⟧ M) :
    HasZeroMuInvariant O M ↔ HasZeroMuInvariant O N ∧ HasZeroMuInvariant O (M ⧸ N) :=
  hasZeroMuInvariant_iff_of_exact
    (fun x ↦ (Submodule.Quotient.mk_eq_zero N).trans
      ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩)
    N.injective_subtype N.mkQ_surjective

/-- Invariance of `HasZeroMuInvariant` across a linear equivalence. -/
theorem hasZeroMuInvariant_congr {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [AddCommGroup N] [Module O⟦X⟧ N] (e : M ≃ₗ[O⟦X⟧] N) :
    HasZeroMuInvariant O M ↔ HasZeroMuInvariant O N :=
  ⟨fun h ↦ h.of_surjective e.surjective, fun h ↦ h.of_surjective e.symm.surjective⟩

/-- Binary product closure of `HasZeroMuInvariant`. -/
@[simp]
theorem hasZeroMuInvariant_prod {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [AddCommGroup N] [Module O⟦X⟧ N] :
    HasZeroMuInvariant O (M × N) ↔ HasZeroMuInvariant O M ∧ HasZeroMuInvariant O N :=
  hasZeroMuInvariant_iff_of_exact .inl_snd LinearMap.inl_injective LinearMap.snd_surjective

/-- **Finite product closure of `HasZeroMuInvariant`.** -/
@[simp]
theorem hasZeroMuInvariant_pi {ι : Type*} [Finite ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module O⟦X⟧ (M i)] :
    HasZeroMuInvariant O (∀ i, M i) ↔ ∀ i, HasZeroMuInvariant O (M i) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun h i ↦ h.of_surjective (LinearMap.proj_surjective i), fun h ↦ ?_⟩
  have hfin (i : ι) : Module.Finite O⟦X⟧ (M i) := (h i).finite
  have htors : Module.IsTorsion O⟦X⟧ (∀ i, M i) := fun x ↦ by
    have hall : ∀ i : ι, ∃ r : O⟦X⟧, r ≠ 0 ∧ r • x i = 0 := fun i ↦ by
      have ht := (h i).isTorsion
      obtain ⟨⟨r, hr⟩, hrx⟩ := @ht (x i)
      exact ⟨r, nonZeroDivisors.ne_zero hr, hrx⟩
    choose r hr0 hrx using hall
    refine ⟨⟨∏ i, r i, mem_nonZeroDivisors_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr0 i)⟩, funext fun i ↦ ?_⟩
    change (∏ j, r j) • x i = 0
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul, hrx i, smul_zero]
  refine ⟨inferInstance, htors, ?_⟩
  rw [TauCeti.Iwasawa.muInvariant_pi]
  exact Finset.sum_eq_zero fun i _ ↦ (h i).muInvariant_eq_zero

/-- **Finite direct-sum closure of `HasZeroMuInvariant`.** -/
theorem hasZeroMuInvariant_directSum {ι : Type*} [Finite ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module O⟦X⟧ (M i)] :
    HasZeroMuInvariant O (⨁ i, M i) ↔ ∀ i, HasZeroMuInvariant O (M i) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  exact (hasZeroMuInvariant_congr (DirectSum.linearEquivFunOnFintype O⟦X⟧ ι M)).trans
    (hasZeroMuInvariant_pi M)

/-- **Pseudo-isomorphism invariance of `HasZeroMuInvariant`.** -/
theorem hasZeroMuInvariant_iff_of_isPseudoIsomorphism {M N : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    {f : M →ₗ[O⟦X⟧] N} (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) :
    HasZeroMuInvariant O M ↔ HasZeroMuInvariant O N := by
  have hker := hasZeroMuInvariant_of_isPseudoNull hf.isPseudoNull_ker
  have hcoker := hasZeroMuInvariant_of_isPseudoNull hf.isPseudoNull_coker
  have hM : HasZeroMuInvariant O M ↔ HasZeroMuInvariant O (LinearMap.range f) := by
    rw [hasZeroMuInvariant_iff_of_exact (exact_ker_subtype_rangeRestrict f)
      (LinearMap.ker f).injective_subtype f.surjective_rangeRestrict]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hker, h⟩⟩
  have hN : HasZeroMuInvariant O N ↔ HasZeroMuInvariant O (LinearMap.range f) := by
    rw [hasZeroMuInvariant_iff_submodule_and_quotient (LinearMap.range f)]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcoker⟩⟩
  exact hM.trans hN.symm

/-- **Pseudo-null kernel descent for `HasZeroMuInvariant` (Kummer reflection model).** -/
theorem hasZeroMuInvariant_of_isPseudoNull_ker {M N : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    {f : M →ₗ[O⟦X⟧] N} (hker : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (LinearMap.ker f))
    (hN : HasZeroMuInvariant O N) : HasZeroMuInvariant O M :=
  HasZeroMuInvariant.of_exact (exact_ker_subtype_rangeRestrict f)
    (LinearMap.ker f).injective_subtype f.surjective_rangeRestrict
    (hasZeroMuInvariant_of_isPseudoNull hker) (hN.submodule (LinearMap.range f))

/-- **Finite-kernel descent for `HasZeroMuInvariant`.** -/
theorem hasZeroMuInvariant_of_finite_ker [Finite (ResidueField O)] {M N : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    (f : M →ₗ[O⟦X⟧] N) [Finite (LinearMap.ker f)] (hN : HasZeroMuInvariant O N) :
    HasZeroMuInvariant O M :=
  hasZeroMuInvariant_of_isPseudoNull_ker ((TauCeti.Iwasawa.isPseudoNull_iff_finite
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing).mpr ‹Finite (LinearMap.ker f)›) hN

/-- **Pseudo-null cokernel ascent for `HasZeroMuInvariant` (subfield restriction model).** -/
theorem hasZeroMuInvariant_of_isPseudoNull_coker {M N : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    {f : M →ₗ[O⟦X⟧] N} (hcoker : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (N ⧸ LinearMap.range f))
    (hM : HasZeroMuInvariant O M) : HasZeroMuInvariant O N :=
  (hasZeroMuInvariant_iff_submodule_and_quotient (LinearMap.range f)).mpr
    ⟨hM.of_surjective f.surjective_rangeRestrict, hasZeroMuInvariant_of_isPseudoNull hcoker⟩

/-- **Finite-cokernel ascent for `HasZeroMuInvariant`.** -/
theorem hasZeroMuInvariant_of_finite_coker [Finite (ResidueField O)] {M N : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    (f : M →ₗ[O⟦X⟧] N) [Finite (N ⧸ LinearMap.range f)] (hM : HasZeroMuInvariant O M) :
    HasZeroMuInvariant O N :=
  hasZeroMuInvariant_of_isPseudoNull_coker ((TauCeti.Iwasawa.isPseudoNull_iff_finite
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing).mpr
    ‹Finite (N ⧸ LinearMap.range f)›) hM

/-- **Prime-to-$p$ transfer retraction descent for `HasZeroMuInvariant`.** -/
theorem hasZeroMuInvariant_of_comp_eq_smul_isUnit {M N : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    {f : M →ₗ[O⟦X⟧] N} {g : N →ₗ[O⟦X⟧] M} {u : O} (hu : IsUnit u)
    (hgf : ∀ x : M, g (f x) = C u • x) (hN : HasZeroMuInvariant O N) :
    HasZeroMuInvariant O M := by
  obtain ⟨u₀, rfl⟩ := hu
  refine hN.of_injective (f := f) fun x y hxy ↦ ?_
  have hinv := congrArg (C (↑u₀⁻¹ : O) • ·) ((hxy ▸ hgf x).symm.trans (hgf y))
  rwa [smul_smul, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul, one_smul] at hinv

end ExactAndProducts

end SerreClassClosure

/-! ### 2. Exact Linear $p$-Valuation Growth Criterion Without $p^n$ Term -/

section LinearValuationGrowth

private lemma sq_le_two_pow_add_four : ∀ m : ℕ, (m + 1) ^ 2 ≤ 2 ^ (m + 4)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | m + 3 => by
      have ih := sq_le_two_pow_add_four (m + 2)
      have hpow : 2 ^ (m + 3 + 4) = 2 * 2 ^ (m + 2 + 4) := by ring
      have hstep : (m + 3 + 1) ^ 2 = (m + 2 + 1) ^ 2 + (2 * m + 7) := by ring
      have hsq : (m + 2 + 1) ^ 2 = m * m + 6 * m + 9 := by ring
      omega

section MixedCharDVR

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
  [Finite (ResidueField O)] [CharP (ResidueField O) p]

omit [Finite (ResidueField O)] in
/-- Equivalence of `HasZeroMuInvariant O M` with $\mu_{\mathcal{O}}(M) = 0$ under finite
coinvariants. -/
theorem hasZeroMuInvariant_iff_muInvariant_eq_zero {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) :
    HasZeroMuInvariant O M ↔ TauCeti.Iwasawa.muInvariant O M = 0 :=
  ⟨HasZeroMuInvariant.muInvariant_eq_zero, fun hmu ↦
    ⟨‹Module.Finite O⟦X⟧ M›,
      Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries hfin, hmu⟩⟩

/-- **Slope-and-vanishing uniqueness from linear $p$-adic valuation growth.** -/
theorem linear_padicValNat_slope_eq_lambdaInvariant {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) {l N₀ : ℕ} {c : ℤ}
    (hlin : ∀ n ≥ N₀, (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) =
      (l : ℤ) * (n : ℤ) + c) :
    TauCeti.Iwasawa.muInvariant O M = 0 ∧
      l = Iwasawa.residueDegree p O * Iwasawa.ramificationIndex p O *
        TauCeti.Iwasawa.lambdaInvariant O M := by
  obtain ⟨N₁, ν, hIw⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfin
  have heq : ∀ n ≥ max N₀ N₁, (0 : ℤ) * (p : ℤ) ^ n + (l : ℤ) * (n : ℤ) + c =
      ((Iwasawa.residueDegree p O : ℤ) * (TauCeti.Iwasawa.muInvariant O M : ℤ)) * (p : ℤ) ^ n +
        ((Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
          (TauCeti.Iwasawa.lambdaInvariant O M : ℤ)) * (n : ℤ) + ν := fun n hn ↦ by
    rw [zero_mul, zero_add, ← hlin n ((le_max_left N₀ N₁).trans hn),
      (hIw n ((le_max_right N₀ N₁).trans hn)).2]
  obtain ⟨hμZ, hlZ, _⟩ :=
    Iwasawa.eq_of_forall_ge_pow_mul_add_mul_add_eq (Fact.out : p.Prime).two_le heq
  have hmul : Iwasawa.residueDegree p O * TauCeti.Iwasawa.muInvariant O M = 0 := by
    exact_mod_cast hμZ.symm
  exact ⟨(Nat.mul_eq_zero.mp hmul).resolve_left (Iwasawa.residueDegree_pos p O).ne',
    by exact_mod_cast hlZ⟩

/-- **Exact linear $p$-valuation growth criterion ($\mu_{\mathcal{O}}(M) = 0 \iff$ linear growth
without $p^n$ term).** -/
theorem muInvariant_eq_zero_iff_exists_linear_padicValNat {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      ∃ (l : ℕ) (c : ℤ) (N₀ : ℕ), ∀ n ≥ N₀,
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) =
          (l : ℤ) * (n : ℤ) + c := by
  refine ⟨fun hμ ↦ ?_, fun ⟨_, _, _, hlin⟩ ↦
    (linear_padicValNat_slope_eq_lambdaInvariant hfin hlin).1⟩
  obtain ⟨N, ν, hN⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfin
  refine ⟨Iwasawa.residueDegree p O * Iwasawa.ramificationIndex p O *
    TauCeti.Iwasawa.lambdaInvariant O M, ν, N, fun n hn ↦ ?_⟩
  have hval := (hN n hn).2
  rw [hμ, Nat.cast_zero, mul_zero, zero_mul, zero_add] at hval
  rw [hval]
  push_cast
  ring

/-- `HasZeroMuInvariant` version of the exact linear $p$-valuation growth criterion. -/
theorem hasZeroMuInvariant_iff_exists_linear_padicValNat {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) :
    HasZeroMuInvariant O M ↔
      ∃ (l : ℕ) (c : ℤ) (N₀ : ℕ), ∀ n ≥ N₀,
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) =
          (l : ℤ) * (n : ℤ) + c :=
  (hasZeroMuInvariant_iff_muInvariant_eq_zero hfin).trans
    (muInvariant_eq_zero_iff_exists_linear_padicValNat hfin)

/-- **$O(n)$ linear upper-bound criterion for $\mu_{\mathcal{O}}(M) = 0$.** -/
theorem muInvariant_eq_zero_iff_exists_linear_upper_bound_padicValNat {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      ∃ (A B N₀ : ℕ), ∀ n ≥ N₀,
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) ≤ A * n + B := by
  constructor
  · intro hμ
    obtain ⟨l, c, N₀, hlin⟩ := (muInvariant_eq_zero_iff_exists_linear_padicValNat hfin).mp hμ
    refine ⟨l, c.natAbs, N₀, fun n hn ↦ ?_⟩
    have hle : (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) ≤
        ((l * n + c.natAbs : ℕ) : ℤ) := by
      rw [hlin n hn]
      push_cast
      linarith [le_abs_self c]
    exact_mod_cast hle
  · rintro ⟨A, B, N₀, hbd⟩
    obtain ⟨N₁, ν, hIw⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfin
    by_contra hμ_ne
    have hμ_pos : 1 ≤ TauCeti.Iwasawa.muInvariant O M := Nat.one_le_iff_ne_zero.mpr hμ_ne
    have hf_pos : 1 ≤ Iwasawa.residueDegree p O := Iwasawa.residueDegree_pos p O
    let m : ℕ := max N₀ N₁ + 5 * A + B + ν.natAbs + 4
    let n : ℕ := m + 4
    have hn₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans (by omega)
    have hn₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans (by omega)
    have hpow : (m + 1) ^ 2 ≤ p ^ n :=
      (sq_le_two_pow_add_four m).trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n)
    have hlin_lt : A * n + B + ν.natAbs < p ^ n := by
      have hAm : A * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have hmul : A * (m + 4) = A * m + 4 * A := by ring
      have hsq_exp : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
      exact lt_of_lt_of_le (show A * (m + 4) + B + ν.natAbs < (m + 1) ^ 2 by omega) hpow
    have hvalZ := (hIw n hn₁).2
    have hubZ : (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) ≤
        (A : ℤ) * (n : ℤ) + (B : ℤ) := by exact_mod_cast hbd n hn₀
    have hcoef_ge : (1 : ℤ) ≤
        (Iwasawa.residueDegree p O : ℤ) * (TauCeti.Iwasawa.muInvariant O M : ℤ) := by
      exact_mod_cast Nat.mul_le_mul hf_pos hμ_pos
    have hpZ_le : ((p ^ n : ℕ) : ℤ) ≤
        (Iwasawa.residueDegree p O : ℤ) * (TauCeti.Iwasawa.muInvariant O M : ℤ) * (p : ℤ) ^ n := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hcoef_ge (by positivity : (0 : ℤ) ≤ p ^ n)
    have hlam_nonneg : (0 : ℤ) ≤ (Iwasawa.residueDegree p O : ℤ) *
        (Iwasawa.ramificationIndex p O : ℤ) *
        (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) := by positivity
    have hnu_ge : -((ν.natAbs : ℕ) : ℤ) ≤ ν := neg_le_of_abs_le (by simp)
    have hltZ : (A : ℤ) * (n : ℤ) + (B : ℤ) + ((ν.natAbs : ℕ) : ℤ) < ((p ^ n : ℕ) : ℤ) := by
      exact_mod_cast hlin_lt
    linarith

end MixedCharDVR

section PadicIntLinearGrowth

variable (p : ℕ) [Fact p.Prime]

/-- **Classical $\mathbb{Z}_p\llbracket X \rrbracket$ linear $p$-valuation growth criterion.** -/
theorem muInvariant_padicInt_eq_zero_iff_exists_linear_padicValNat {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) :
    TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ↔
      ∃ (l : ℕ) (c : ℤ) (N₀ : ℕ), ∀ n ≥ N₀,
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) : ℤ) =
          (l : ℤ) * (n : ℤ) + c :=
  muInvariant_eq_zero_iff_exists_linear_padicValNat (p := p) (O := ℤ_[p]) hfin

/-- `HasZeroMuInvariant ℤ_[p] M` characterization by purely linear $p$-adic valuation growth. -/
theorem hasZeroMuInvariant_padicInt_iff_exists_linear_padicValNat {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) :
    HasZeroMuInvariant ℤ_[p] M ↔
      ∃ (l : ℕ) (c : ℤ) (N₀ : ℕ), ∀ n ≥ N₀,
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) : ℤ) =
          (l : ℤ) * (n : ℤ) + c :=
  hasZeroMuInvariant_iff_exists_linear_padicValNat (p := p) (O := ℤ_[p]) hfin

/-- Over $\mathbb{Z}_p\llbracket X \rrbracket$, linear valuation growth forces $\mu = 0$ and
$\ell = \lambda$. -/
theorem padicInt_linear_slope_eq_lambdaInvariant {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) {l N₀ : ℕ} {c : ℤ}
    (hlin : ∀ n ≥ N₀, (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) :
      ℤ) = (l : ℤ) * (n : ℤ) + c) :
    TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧ l = TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M := by
  simpa only [Iwasawa.residueDegree_padicInt p, Iwasawa.ramificationIndex_padicInt p, one_mul]
    using linear_padicValNat_slope_eq_lambdaInvariant (p := p) (O := ℤ_[p]) hfin hlin

end PadicIntLinearGrowth

end LinearValuationGrowth

/-! ### 3. Kronecker–Weber Tame-Wild Conductor Decomposition and Cyclotomic $\mathbb{Z}_p$-Towers -/

section KroneckerWeberConductorTower

/-- The prime-to-$p$ *tame part* $d = m / p^{v_p(m)}$ of a natural number $m$ at $p$. -/
@[expose]
def tamePart (m p : ℕ) : ℕ := m / p ^ (m.factorization p)

/-- The $p$-primary *wild exponent* $k = v_p(m)$ of a natural number $m$ at $p$. -/
@[expose]
def wildExponent (m p : ℕ) : ℕ := m.factorization p

/-- Positivity of `tamePart m p` for nonzero $m$. -/
theorem tamePart_pos (m p : ℕ) [NeZero m] : 0 < tamePart m p := Nat.ordCompl_pos p (NeZero.ne m)

/-- Nonvanishing of `tamePart m p` for nonzero $m$. -/
theorem tamePart_ne_zero (m p : ℕ) [NeZero m] : tamePart m p ≠ 0 := (tamePart_pos m p).ne'

/-- Scoped `NeZero` instance for `tamePart m p`. -/
scoped instance instNeZeroTamePart (m p : ℕ) [NeZero m] : NeZero (tamePart m p) :=
  ⟨tamePart_ne_zero m p⟩

/-- Coprimality $\gcd(d, p) = 1$ of `tamePart m p` with any prime $p$ when $m \neq 0$. -/
@[simp]
theorem coprime_tamePart (m p : ℕ) [NeZero m] [hp : Fact p.Prime] :
    Nat.Coprime (tamePart m p) p := (Nat.coprime_ordCompl hp.out (NeZero.ne m)).symm

/-- Coprimality of `tamePart m p` with every power $p^n$. -/
theorem coprime_tamePart_pow (m p : ℕ) [NeZero m] [Fact p.Prime] (n : ℕ) :
    Nat.Coprime (tamePart m p) (p ^ n) := (coprime_tamePart m p).pow_right n

/-- Exact tame-wild factorization $d \cdot p^k = m$. -/
@[simp]
theorem tamePart_mul_pow_wildExponent (m p : ℕ) : tamePart m p * p ^ wildExponent m p = m := by
  change (m / p ^ m.factorization p) * p ^ m.factorization p = m
  rw [mul_comm]
  exact Nat.ordProj_mul_ordCompl_eq_self m p

/-- The tame part $d$ divides $m$. -/
theorem tamePart_dvd (m p : ℕ) : tamePart m p ∣ m := Nat.ordCompl_dvd m p

/-- The wild factor $p^k$ divides $m$. -/
theorem pow_wildExponent_dvd (m p : ℕ) : p ^ wildExponent m p ∣ m := Nat.ordProj_dvd m p

/-- If $\gcd(d, p) = 1$ and $p$ is prime, the tame part of $d \cdot p^k$ is $d$. -/
theorem tamePart_mul_prime_pow {d p : ℕ} [hp : Fact p.Prime] (hd : d ≠ 0)
    (hcop : Nat.Coprime d p) (k : ℕ) : tamePart (d * p ^ k) p = d := by
  have hp0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have hd_fac : d.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.out.coprime_iff_not_dvd.mp hcop.symm)
  rw [tamePart, Nat.factorization_mul hd hp0, Finsupp.add_apply, hd_fac, zero_add,
    hp.out.factorization_pow, Finsupp.single_eq_same, Nat.mul_div_cancel d (Nat.pos_of_ne_zero hp0)]

/-- If $\gcd(d, p) = 1$ and $p$ is prime, the wild exponent of $d \cdot p^k$ is $k$. -/
theorem wildExponent_mul_prime_pow {d p : ℕ} [hp : Fact p.Prime] (hd : d ≠ 0)
    (hcop : Nat.Coprime d p) (k : ℕ) : wildExponent (d * p ^ k) p = k := by
  have hp0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have hd_fac : d.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.out.coprime_iff_not_dvd.mp hcop.symm)
  rw [wildExponent, Nat.factorization_mul hd hp0, Finsupp.add_apply, hd_fac, zero_add,
    hp.out.factorization_pow, Finsupp.single_eq_same]

/-- Divisibility monotonicity of `tamePart`. -/
theorem tamePart_dvd_tamePart_of_dvd {a m : ℕ} [NeZero m] (p : ℕ) [hp : Fact p.Prime]
    (ham : a ∣ m) : tamePart a p ∣ tamePart m p := by
  have : NeZero a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne m) ham⟩
  exact Nat.dvd_ordCompl_of_dvd_not_dvd ((tamePart_dvd a p).trans ham)
    (hp.out.coprime_iff_not_dvd.mp (coprime_tamePart a p).symm)

/-- Chinese-remainder ring isomorphism $\mathbb{Z} / m \mathbb{Z} \simeq
(\mathbb{Z} / d \mathbb{Z}) \times (\mathbb{Z} / p^k \mathbb{Z})$. -/
@[expose]
def tameWildZModEquiv (m p : ℕ) [NeZero m] [Fact p.Prime] :
    ZMod m ≃+* ZMod (tamePart m p) × ZMod (p ^ wildExponent m p) :=
  (ZMod.ringEquivCongr (tamePart_mul_pow_wildExponent m p).symm).trans
    (ZMod.chineseRemainder (coprime_tamePart_pow m p (wildExponent m p)))

/-- Chinese-remainder unit-group isomorphism $(\mathbb{Z} / m \mathbb{Z})^\times \simeq
(\mathbb{Z} / d \mathbb{Z})^\times \times (\mathbb{Z} / p^k \mathbb{Z})^\times$. -/
@[expose]
def tameWildUnitsEquiv (m p : ℕ) [NeZero m] [Fact p.Prime] :
    (ZMod m)ˣ ≃* (ZMod (tamePart m p))ˣ × (ZMod (p ^ wildExponent m p))ˣ :=
  (Units.mapEquiv (tameWildZModEquiv m p).toMulEquiv).trans MulEquiv.prodUnits

private lemma fst_tameWildUnitsEquiv (m p : ℕ) [NeZero m] [Fact p.Prime] (u : (ZMod m)ˣ) :
    (tameWildUnitsEquiv m p u).1 = ZMod.unitsMap (tamePart_dvd m p) u := by
  have hhom : (RingHom.fst (ZMod (tamePart m p)) (ZMod (p ^ wildExponent m p))).comp
      (tameWildZModEquiv m p).toRingHom =
      ZMod.castHom (tamePart_dvd m p) (ZMod (tamePart m p)) := Subsingleton.elim _ _
  exact Units.ext (RingHom.congr_fun hhom u)

private lemma snd_tameWildUnitsEquiv (m p : ℕ) [NeZero m] [Fact p.Prime] (u : (ZMod m)ˣ) :
    (tameWildUnitsEquiv m p u).2 = ZMod.unitsMap (pow_wildExponent_dvd m p) u := by
  have hhom : (RingHom.snd (ZMod (tamePart m p)) (ZMod (p ^ wildExponent m p))).comp
      (tameWildZModEquiv m p).toRingHom =
      ZMod.castHom (pow_wildExponent_dvd m p) (ZMod (p ^ wildExponent m p)) :=
    Subsingleton.elim _ _
  exact Units.ext (RingHom.congr_fun hhom u)

/-- The *tame component* in `DirichletCharacter R d` of $\chi$ modulo $m = d \cdot p^k$. -/
@[expose]
noncomputable def tameDirichletComponent {R : Type*} [CommMonoidWithZero R]
    (m p : ℕ) [NeZero m] [Fact p.Prime] :
    DirichletCharacter R m →* DirichletCharacter R (tamePart m p) where
  toFun χ := MulChar.ofUnitHom
    (χ.toUnitHom.comp ((tameWildUnitsEquiv m p).symm.toMonoidHom.comp
      (MonoidHom.inl (ZMod (tamePart m p))ˣ (ZMod (p ^ wildExponent m p))ˣ)))
  map_one' := by
    ext
    simp
  map_mul' _ _ := by
    ext
    simp

/-- The *wild component* in `DirichletCharacter R (p ^ k)` of $\chi$ modulo $m = d \cdot p^k$. -/
@[expose]
noncomputable def wildDirichletComponent {R : Type*} [CommMonoidWithZero R]
    (m p : ℕ) [NeZero m] [Fact p.Prime] :
    DirichletCharacter R m →* DirichletCharacter R (p ^ wildExponent m p) where
  toFun χ := MulChar.ofUnitHom
    (χ.toUnitHom.comp ((tameWildUnitsEquiv m p).symm.toMonoidHom.comp
      (MonoidHom.inr (ZMod (tamePart m p))ˣ (ZMod (p ^ wildExponent m p))ˣ)))
  map_one' := by
    ext
    simp
  map_mul' _ _ := by
    ext
    simp

/-- **Exact tame-wild factorization of Dirichlet characters modulo $m = d \cdot p^k$.** -/
theorem eq_mul_tame_and_wild_dirichletComponent {R : Type*} [CommMonoidWithZero R]
    (m p : ℕ) [NeZero m] [Fact p.Prime] (χ : DirichletCharacter R m) :
    χ = DirichletCharacter.changeLevel (tamePart_dvd m p) (tameDirichletComponent m p χ) *
      DirichletCharacter.changeLevel (pow_wildExponent_dvd m p) (wildDirichletComponent m p χ) := by
  rw [← DirichletCharacter.toUnitHom_inj]
  ext u
  rw [MulChar.coe_toUnitHom, MulChar.coe_toUnitHom, MulChar.mul_apply]
  have hc1 := (MulChar.coe_toUnitHom
    (DirichletCharacter.changeLevel (tamePart_dvd m p) (tameDirichletComponent m p χ)) u).symm
  have hc2 := (MulChar.coe_toUnitHom (DirichletCharacter.changeLevel (pow_wildExponent_dvd m p)
    (wildDirichletComponent m p χ)) u).symm
  have htame : (tameDirichletComponent m p χ).toUnitHom (ZMod.unitsMap (tamePart_dvd m p) u) =
      χ.toUnitHom ((tameWildUnitsEquiv m p).symm ((tameWildUnitsEquiv m p u).1, 1)) := by
    rw [fst_tameWildUnitsEquiv]
    simp [tameDirichletComponent, MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq]
  have hwild : (wildDirichletComponent m p χ).toUnitHom (ZMod.unitsMap (pow_wildExponent_dvd m p)
      u) = χ.toUnitHom ((tameWildUnitsEquiv m p).symm (1, (tameWildUnitsEquiv m p u).2)) := by
    rw [snd_tameWildUnitsEquiv]
    simp [wildDirichletComponent, MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq]
  rw [hc1, hc2, DirichletCharacter.changeLevel_toUnitHom, DirichletCharacter.changeLevel_toUnitHom,
    MonoidHom.comp_apply, MonoidHom.comp_apply, htame, hwild, ← Units.val_mul, ← map_mul,
    ← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, MulEquiv.symm_apply_apply,
    MulChar.coe_toUnitHom]

/-- Conductor divisibility `(tameDirichletComponent m p χ).conductor ∣ tamePart m p`. -/
theorem tameDirichletComponent_conductor_dvd {R : Type*} [CommMonoidWithZero R]
    (m p : ℕ) [NeZero m] [Fact p.Prime] (χ : DirichletCharacter R m) :
    (tameDirichletComponent m p χ).conductor ∣ tamePart m p :=
  DirichletCharacter.conductor_dvd_level _

/-- **Tame conductor coprimality to $p$.** -/
theorem coprime_tameDirichletComponent_conductor {R : Type*} [CommMonoidWithZero R]
    (m p : ℕ) [NeZero m] [Fact p.Prime] (χ : DirichletCharacter R m) :
    Nat.Coprime (tameDirichletComponent m p χ).conductor p :=
  (coprime_tamePart m p).coprime_dvd_left (tameDirichletComponent_conductor_dvd m p χ)

/-- Direct conductor tame-part divisibility `tamePart χ.conductor p ∣ tamePart m p`. -/
theorem tamePart_conductor_dvd_tamePart {R : Type*} [CommMonoidWithZero R]
    (m p : ℕ) [NeZero m] [Fact p.Prime] (χ : DirichletCharacter R m) :
    tamePart χ.conductor p ∣ tamePart m p ∧ Nat.Coprime (tamePart χ.conductor p) p := by
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  exact ⟨tamePart_dvd_tamePart_of_dvd p χ.conductor_dvd_level, coprime_tamePart χ.conductor p⟩

section AbelianKroneckerWeber

/-- **Canonical Kronecker–Weber conductor** of a finite abelian extension $K / \mathbb{Q}$. -/
@[expose]
noncomputable def kroneckerWeberConductor (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] : ℕ :=
  @Nat.find _ (Classical.decPred _) (TauCeti.ClassFieldTheory.kroneckerWeber K)

/-- `kroneckerWeberConductor K` is the least nonzero cyclotomic level containing $K$. -/
theorem isLeast_kroneckerWeberConductor (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] :
    IsLeast {m : ℕ | m ≠ 0 ∧ Nonempty (K →ₐ[ℚ] CyclotomicField m ℚ)} (kroneckerWeberConductor K) :=
  ⟨@Nat.find_spec _ (Classical.decPred _) (TauCeti.ClassFieldTheory.kroneckerWeber K),
    fun m hm ↦ @Nat.find_min' _ (Classical.decPred _) (TauCeti.ClassFieldTheory.kroneckerWeber K)
      m hm⟩

private lemma kroneckerWeberConductor_eq_absNorm (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] :
    kroneckerWeberConductor K =
      Ideal.absNorm (TauCeti.ClassFieldTheory.abelianConductor ℚ K).finitePart :=
  (isLeast_kroneckerWeberConductor K).unique
    (TauCeti.ClassFieldTheory.isLeast_absNorm_abelianConductor_finitePart K)

/-- Nonvanishing of `kroneckerWeberConductor K`. -/
theorem kroneckerWeberConductor_ne_zero (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] : kroneckerWeberConductor K ≠ 0 :=
  (isLeast_kroneckerWeberConductor K).1.1

/-- Scoped `NeZero` instance for `kroneckerWeberConductor K`. -/
scoped instance instNeZeroKroneckerWeberConductor (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] : NeZero (kroneckerWeberConductor K) :=
  ⟨kroneckerWeberConductor_ne_zero K⟩

/-- Divisibility characterization of cyclotomic embeddings of $K$. -/
theorem nonempty_algHom_cyclotomicField_iff_kroneckerWeberConductor_dvd (K : Type) [Field K]
    [NumberField K] [IsAbelianGalois ℚ K] (m : ℕ) [NeZero m] :
    Nonempty (K →ₐ[ℚ] CyclotomicField m ℚ) ↔ kroneckerWeberConductor K ∣ m := by
  rw [kroneckerWeberConductor_eq_absNorm]
  exact TauCeti.ClassFieldTheory.nonempty_algHom_cyclotomicField_iff K m

/-- The *prime-to-$p$ tame conductor* $d_{K, p}$ of an abelian number field $K$. -/
@[expose]
noncomputable def abelianTameConductor (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (p : ℕ) : ℕ := tamePart (kroneckerWeberConductor K) p

/-- The *$p$-wild conductor exponent* $k_{K, p} = v_p(f_K)$ of an abelian number field $K$. -/
@[expose]
noncomputable def abelianWildExponent (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (p : ℕ) : ℕ := wildExponent (kroneckerWeberConductor K) p

/-- Scoped `NeZero` instance for `abelianTameConductor K p`. -/
scoped instance instNeZeroAbelianTameConductor (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (p : ℕ) : NeZero (abelianTameConductor K p) :=
  ⟨tamePart_ne_zero (kroneckerWeberConductor K) p⟩

/-- Coprimality $\gcd(d_{K, p}, p) = 1$ of `abelianTameConductor K p` with $p$. -/
@[simp]
theorem coprime_abelianTameConductor (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (p : ℕ) [Fact p.Prime] : Nat.Coprime (abelianTameConductor K p) p :=
  coprime_tamePart (kroneckerWeberConductor K) p

/-- **Kronecker–Weber tame-wild cyclotomic embedding theorem (Washington §7.1).** -/
theorem exists_kroneckerWeber_tame_wild_embedding (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (p : ℕ) [Fact p.Prime] :
    ∃ (m d k : ℕ) (hm : NeZero m), m = d * p ^ k ∧ Nat.Coprime d p ∧
      d = m / p ^ (m.factorization p) ∧ Nonempty (K →ₐ[ℚ] CyclotomicField m ℚ) ∧
      ∀ (χ : DirichletCharacter (AlgebraicClosure ℚ) m),
        (@tameDirichletComponent (AlgebraicClosure ℚ) _ m p hm _ χ).conductor ∣ d := by
  obtain ⟨m, hm0, hEmb⟩ := TauCeti.ClassFieldTheory.kroneckerWeber K
  have hm : NeZero m := ⟨hm0⟩
  exact ⟨m, tamePart m p, wildExponent m p, hm, (tamePart_mul_pow_wildExponent m p).symm,
    coprime_tamePart m p, rfl, hEmb, fun χ ↦ tameDirichletComponent_conductor_dvd m p χ⟩

/-- **First-kind Stickelberger modulus** $m_{K, p} = d_{K, p} p^{\mathrm{padicUnitsDepth}(p)}$. -/
@[expose]
noncomputable def abelianFirstKindModulus (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (p : ℕ) : ℕ :=
  abelianTameConductor K p * p ^ TauCeti.padicUnitsDepth p

/-- Scoped `NeZero` instance for `abelianFirstKindModulus K p`. -/
scoped instance instNeZeroAbelianFirstKindModulus (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (p : ℕ) [hp : Fact p.Prime] : NeZero (abelianFirstKindModulus K p) :=
  ⟨mul_ne_zero (NeZero.ne (abelianTameConductor K p))
    (pow_ne_zero (TauCeti.padicUnitsDepth p) hp.out.ne_zero)⟩

/-- The tame part of `abelianFirstKindModulus K p` equals `abelianTameConductor K p`. -/
@[simp]
theorem tamePart_abelianFirstKindModulus (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (p : ℕ) [Fact p.Prime] :
    tamePart (abelianFirstKindModulus K p) p = abelianTameConductor K p :=
  tamePart_mul_prime_pow (NeZero.ne (abelianTameConductor K p))
    (coprime_abelianTameConductor K p) (TauCeti.padicUnitsDepth p)

/-- The wild exponent of `abelianFirstKindModulus K p` equals `TauCeti.padicUnitsDepth p`. -/
@[simp]
theorem wildExponent_abelianFirstKindModulus (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (p : ℕ) [Fact p.Prime] :
    wildExponent (abelianFirstKindModulus K p) p = TauCeti.padicUnitsDepth p :=
  wildExponent_mul_prime_pow (NeZero.ne (abelianTameConductor K p))
    (coprime_abelianTameConductor K p) (TauCeti.padicUnitsDepth p)

/-- Common cyclotomic embedding of $K$ and `abelianFirstKindModulus K p`. -/
theorem nonempty_algHom_cyclotomicField_enlarged (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (p : ℕ) [hp : Fact p.Prime] :
    let r := max (abelianWildExponent K p) (TauCeti.padicUnitsDepth p)
    Nonempty (K →ₐ[ℚ] CyclotomicField (abelianTameConductor K p * p ^ r) ℚ) ∧
      abelianFirstKindModulus K p ∣ abelianTameConductor K p * p ^ r := by
  intro r
  have : NeZero (abelianTameConductor K p * p ^ r) :=
    ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero r hp.out.ne_zero)⟩
  have hdvdK : kroneckerWeberConductor K ∣ abelianTameConductor K p * p ^ r := by
    rw [← tamePart_mul_pow_wildExponent (kroneckerWeberConductor K) p]
    exact mul_dvd_mul_left (abelianTameConductor K p) (pow_dvd_pow p (le_max_left _ _))
  exact ⟨(nonempty_algHom_cyclotomicField_iff_kroneckerWeberConductor_dvd K _).mpr hdvdK,
    mul_dvd_mul_left (abelianTameConductor K p) (pow_dvd_pow p (le_max_right _ _))⟩

/-- **Canonical odd first-kind Stickelberger character index** (Washington §7.1 & Thm. 7.15). -/
abbrev AbelianStickelbergerIndex (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (p : ℕ) : Type :=
  {χ : DirichletCharacter (AlgebraicClosure ℚ) (abelianFirstKindModulus K p) // χ.Odd}

/-- Scoped `Fintype` instance on `AbelianStickelbergerIndex K p`. -/
noncomputable scoped instance instFintypeAbelianStickelbergerIndex (K : Type) [Field K]
    [NumberField K] [IsAbelianGalois ℚ K] (p : ℕ) :
    Fintype (AbelianStickelbergerIndex K p) := Fintype.ofFinite _

/-- Every $\theta \in \mathrm{AbelianStickelbergerIndex}\ K\ p$ is odd with tame conductor dividing
`abelianTameConductor K p` (coprime to $p$). -/
theorem abelianStickelbergerIndex_tameConductor_dvd (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (p : ℕ) [Fact p.Prime] (θ : AbelianStickelbergerIndex K p) :
    θ.1.Odd ∧
      (tameDirichletComponent (abelianFirstKindModulus K p) p θ.1).conductor ∣
        abelianTameConductor K p ∧
      Nat.Coprime (tameDirichletComponent (abelianFirstKindModulus K p) p θ.1).conductor p :=
  ⟨θ.2, (tameDirichletComponent_conductor_dvd (abelianFirstKindModulus K p) p θ.1).trans
    (dvd_of_eq (tamePart_abelianFirstKindModulus K p)),
    coprime_tameDirichletComponent_conductor _ p θ.1⟩

private def modFourOddIntChar : MulChar (ZMod 4) ℤ where
  toFun x := if x = 1 then 1 else if x = 3 then -1 else 0
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' x hx := by
    fin_cases x
    · rfl
    · exact absurd isUnit_one hx
    · rfl
    · exact absurd (show IsUnit (3 : ZMod 4) by decide) hx

private lemma exists_odd_dirichletCharacter_padicUnitsDepth (p : ℕ) [hp : Fact p.Prime] :
    ∃ ψ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ TauCeti.padicUnitsDepth p), ψ.Odd := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [TauCeti.padicUnitsDepth_two]
    refine ⟨modFourOddIntChar.ringHomComp (Int.castRingHom (AlgebraicClosure ℚ)), ?_⟩
    change (Int.castRingHom (AlgebraicClosure ℚ)) (modFourOddIntChar (-1 : ZMod 4)) = -1
    have hval : modFourOddIntChar (-1 : ZMod 4) = -1 := by decide
    rw [hval, map_neg, map_one]
  · rw [TauCeti.padicUnitsDepth_of_ne_two hp2, pow_one]
    have hp3 : 3 ≤ p := by
      have hp2_le := hp.out.two_le
      omega
    have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    have : NeZero (p - 1) := ⟨by omega⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) (p - 1)
    obtain ⟨ψ, hord⟩ := MulChar.exists_mulChar_orderOf_eq_card_units (ZMod p) (hcard_units ▸ hζ)
    refine ⟨ψ, ?_⟩
    rcases DirichletCharacter.even_or_odd ψ with hEven | hOdd
    · exfalso
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hg_ord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
      obtain ⟨m, hm⟩ : Even (p - 1) := Nat.Prime.even_sub_one hp.out hp2
      have hm_pos : 0 < m := by omega
      have hm_lt : m < p - 1 := by omega
      have hgm_sq : ((g ^ m : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, show m * 2 = p - 1 by omega,
          ← hg_ord, pow_orderOf_eq_one, Units.val_one]
      have hgm_ne_one : ((g ^ m : (ZMod p)ˣ) : ZMod p) ≠ 1 := fun h1 ↦ by
        have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one (Units.val_eq_one.mp h1)
        exact Nat.not_le_of_lt hm_lt (Nat.le_of_dvd hm_pos (hg_ord ▸ hdvd))
      have hgm_neg_one : (g ^ m : (ZMod p)ˣ) = -1 :=
        Units.ext ((sq_eq_one_iff.mp hgm_sq).resolve_left hgm_ne_one)
      have hψ_pow : ψ ^ m = 1 := by
        rw [← DirichletCharacter.toUnitHom_inj]
        ext u
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
        rw [MulChar.coe_toUnitHom, MulChar.coe_toUnitHom, MulChar.pow_apply_coe,
          MulChar.one_apply_coe, ← MulChar.coe_toUnitHom, ← Units.val_pow_eq_pow_val,
          Units.val_eq_one, map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm k (m : ℤ), zpow_mul,
          zpow_natCast, ← map_pow, hgm_neg_one, hEven.toUnitHom_eval_neg_one, one_zpow]
      have hdvd : orderOf ψ ∣ m := orderOf_dvd_of_pow_eq_one hψ_pow
      rw [hord, hcard_units] at hdvd
      exact Nat.not_le_of_lt hm_lt (Nat.le_of_dvd hm_pos hdvd)
    · exact hOdd

/-- **Unconditional nonemptiness of `AbelianStickelbergerIndex K p`.** -/
theorem nonempty_abelianStickelbergerIndex (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (p : ℕ) [Fact p.Prime] :
    Nonempty (AbelianStickelbergerIndex K p) := by
  obtain ⟨ψ, hψ⟩ := exists_odd_dirichletCharacter_padicUnitsDepth p
  have hdvd : p ^ TauCeti.padicUnitsDepth p ∣ abelianFirstKindModulus K p :=
    dvd_mul_left _ (abelianTameConductor K p)
  refine ⟨⟨DirichletCharacter.changeLevel hdvd ψ, ?_⟩⟩
  rw [DirichletCharacter.Odd] at hψ ⊢
  rw [show (-1 : ZMod (abelianFirstKindModulus K p)) = ((-1 : ℤ) : ZMod _) by simp,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdvd isCoprime_one_left.neg_left]
  simpa using hψ

end AbelianKroneckerWeber

section CyclotomicZpTowerOfNumberField

/-- The cyclotomic $\mathbb{Z}_p$-character $\psi_{p, K} : G_K \to \mathbb{Z}_p$ of $K$. -/
@[expose]
noncomputable def cyclotomicZpChar (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    Field.absoluteGaloisGroup K →ₜ* Multiplicative ℤ_[p] :=
  (ContinuousMonoidHom.snd (ZMod (p ^ TauCeti.padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
    (((TauCeti.padicIntUnitsEquivZModUnitsProd p) :
      ℤ_[p]ˣ →ₜ* (ZMod (p ^ TauCeti.padicUnitsDepth p))ˣ × Multiplicative ℤ_[p]).comp
      (TauCeti.continuousLocalCyclotomicCharacter p K))

/-- Pointwise evaluation of `cyclotomicZpChar p K`. -/
@[simp]
theorem cyclotomicZpChar_apply (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (σ : Field.absoluteGaloisGroup K) :
    cyclotomicZpChar p K σ =
      (TauCeti.padicIntUnitsEquivZModUnitsProd p (TauCeti.localCyclotomicCharacter p K σ)).2 := by
  simp [cyclotomicZpChar]

/-- Naturality of `cyclotomicZpChar` along any field homomorphism $f : K \to+* L$. -/
theorem cyclotomicZpChar_map (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (g : Field.absoluteGaloisGroup L) :
    cyclotomicZpChar p K (Field.absoluteGaloisGroup.map f g) = cyclotomicZpChar p L g := by
  simp only [cyclotomicZpChar_apply, TauCeti.localCyclotomicCharacter_map]

/-- Kernel of `cyclotomicZpChar p K` inside `Gal(AlgebraicClosure K / K)`. -/
@[expose]
noncomputable def cyclotomicZpKer (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    Subgroup Gal(AlgebraicClosure K/K) := (cyclotomicZpChar p K).ker

/-- **Canonical cyclotomic $\mathbb{Z}_p$-extension** of $K$ inside `AlgebraicClosure K`. -/
@[expose]
noncomputable def cyclotomicZpExtension (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField (cyclotomicZpKer p K)

/-- At $K = \mathbb{Q}$, `cyclotomicZpExtension p ℚ` equals `Iwasawa.ratCyclotomicZpExtension p`. -/
@[simp]
theorem cyclotomicZpExtension_rat (p : ℕ) [Fact p.Prime] :
    cyclotomicZpExtension p ℚ = Iwasawa.ratCyclotomicZpExtension p := by
  have hker : cyclotomicZpKer p ℚ = Iwasawa.ratCyclotomicZpKer p := by
    ext σ
    have h1 := cyclotomicZpChar_apply p ℚ σ
    have h2 := Iwasawa.ratCyclotomicZpChar_apply p σ
    change cyclotomicZpChar p ℚ σ = 1 ↔ σ ∈ Iwasawa.ratCyclotomicZpKer p
    rw [Iwasawa.mem_ratCyclotomicZpKer_iff, h1, h2]
  rw [cyclotomicZpExtension, hker, Iwasawa.ratCyclotomicZpExtension_def]

/-- Fixing subgroup of `cyclotomicZpExtension p K` over a characteristic-$0$ field. -/
@[simp]
theorem fixingSubgroup_cyclotomicZpExtension (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [CharZero K] : (cyclotomicZpExtension p K).fixingSubgroup = cyclotomicZpKer p K :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨cyclotomicZpKer p K, (cyclotomicZpChar p K).isClosed_ker⟩

private noncomputable def padicIntClosedLevelContinuousMulEquiv (p : ℕ) [hp : Fact p.Prime]
    (n : ℕ) : Multiplicative ℤ_[p] ≃ₜ* Iwasawa.padicIntClosedLevel p n := by
  have hp0 : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let f : Multiplicative ℤ_[p] →* Iwasawa.padicIntClosedLevel p n :=
    { toFun x := ⟨Multiplicative.ofAdd ((p : ℤ_[p]) ^ n * x.toAdd),
        (Iwasawa.mem_padicIntClosedLevel_iff p).mpr ⟨x.toAdd, rfl⟩⟩
      map_one' := Subtype.ext (Multiplicative.toAdd.injective (by simp))
      map_mul' x y := Subtype.ext (Multiplicative.toAdd.injective (by simp [mul_add])) }
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Multiplicative.toAdd.injective (mul_left_cancel₀ hp0
      (congrArg (fun z : Iwasawa.padicIntClosedLevel p n ↦ z.1.toAdd) hxy))
  have hf_surj : Function.Surjective f := fun ⟨_, hy⟩ ↦
    let ⟨x, hx⟩ := (Iwasawa.mem_padicIntClosedLevel_iff p).mp hy
    ⟨Multiplicative.ofAdd x, Subtype.ext (Multiplicative.toAdd.injective hx.symm)⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)) _
  let e := MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact ContinuousMulEquiv.mk e hf_cont
    (hf_cont.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv))

/-- For any number field $K$, the image of `cyclotomicZpChar p K` equals $p^{n_0} \mathbb{Z}_p$
for a unique $n_0 \in \mathbb{N}$. -/
theorem existsUnique_cyclotomicZpChar_range (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [NumberField K] :
    ∃! n₀ : ℕ, (cyclotomicZpChar p K).toMonoidHom.range =
      (Iwasawa.padicIntClosedLevel p n₀).toSubgroup := by
  let H : ClosedSubgroup (Multiplicative ℤ_[p]) :=
    ⟨(cyclotomicZpChar p K).toMonoidHom.range,
      (isCompact_range (cyclotomicZpChar p K).continuous).isClosed⟩
  rcases Iwasawa.closedSubgroup_padicInt_eq_bot_or_existsUnique p H with hbot | ⟨n₀, hn₀, huniq⟩
  · exfalso
    let _ : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) :=
      (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K).toRingHom.toAlgebra
    have _ : IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K) :=
      IsScalarTower.of_algebraMap_eq'
        (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K).comp_algebraMap.symm
    have _ : Algebra.IsIntegral ℚ (AlgebraicClosure K) := Algebra.IsIntegral.trans K
    have _ : Algebra.IsIntegral (AlgebraicClosure ℚ) (AlgebraicClosure K) :=
      Algebra.IsIntegral.tower_top ℚ
    let E : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K := AlgEquiv.ofBijective
      (IsScalarTower.toAlgHom ℚ _ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
    let ιK : K →ₐ[ℚ] AlgebraicClosure ℚ :=
      E.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))
    let F : IntermediateField ℚ (AlgebraicClosure ℚ) := ιK.fieldRange
    have _ : FiniteDimensional ℚ F :=
      Module.Finite.equiv (AlgEquiv.ofInjectiveField ιK).toLinearEquiv
    let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      IntermediateField.normalClosure ℚ F (AlgebraicClosure ℚ)
    have hFL : F ≤ L := IntermediateField.le_normalClosure F
    have hL_sub : L.fixingSubgroup ≤ (Iwasawa.ratCyclotomicZpChar p).toMonoidHom.ker := by
      intro τ hτ
      let g : Field.absoluteGaloisGroup K := AlgEquiv.ofRingEquiv
        (f := E.symm.toRingEquiv.trans
          ((τ : Gal(AlgebraicClosure ℚ/ℚ)).toRingEquiv.trans E.toRingEquiv))
        (fun k ↦ by
          have hfix_k : τ (E.symm (algebraMap K (AlgebraicClosure K) k)) =
              E.symm (algebraMap K (AlgebraicClosure K) k) := hτ ⟨_, hFL ⟨k, rfl⟩⟩
          change E (τ (E.symm (algebraMap K (AlgebraicClosure K) k))) =
            algebraMap K (AlgebraicClosure K) k
          rw [hfix_k, E.apply_symm_apply])
      have hmap : Field.absoluteGaloisGroup.mapOfAlgebra ℚ K g = τ :=
        AlgEquiv.ext fun x ↦ E.injective
          ((TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes ℚ K g x).trans
            (show E (τ (E.symm (E x))) = E (τ x) by rw [E.symm_apply_apply]))
      have hval : Iwasawa.ratCyclotomicZpChar p τ = cyclotomicZpChar p K g := by
        rw [← hmap, Iwasawa.ratCyclotomicZpChar_apply, cyclotomicZpChar_apply,
          TauCeti.localCyclotomicCharacter_mapOfAlgebra]
      have hg_mem : cyclotomicZpChar p K g ∈ H := ⟨g, rfl⟩
      rw [hbot, ClosedSubgroup.mem_bot] at hg_mem
      exact MonoidHom.mem_ker.mpr (hval.trans hg_mem)
    let rHom : Gal(AlgebraicClosure ℚ/ℚ) →* Gal(L/ℚ) := AlgEquiv.restrictNormalHom L
    let eQuot : Gal(AlgebraicClosure ℚ/ℚ) ⧸ L.fixingSubgroup ≃* Gal(L/ℚ) :=
      (QuotientGroup.quotientMulEquivOfEq (IntermediateField.restrictNormalHom_ker L).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective rHom
          (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ)))
    have _ : Finite (Gal(AlgebraicClosure ℚ/ℚ) ⧸ L.fixingSubgroup) :=
      Finite.of_equiv Gal(L/ℚ) eQuot.symm.toEquiv
    have hidxL : L.fixingSubgroup.index ≠ 0 := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_pos.ne'
    have hidx_ker : (Iwasawa.ratCyclotomicZpChar p).toMonoidHom.ker.index ≠ 0 :=
      right_ne_zero_of_mul ((Subgroup.relIndex_mul_index hL_sub).trans_ne hidxL)
    have hcard_q : Nat.card (Field.absoluteGaloisGroup ℚ ⧸
        (Iwasawa.ratCyclotomicZpChar p).toMonoidHom.ker) ≠ 0 := by rwa [← Subgroup.index_eq_card]
    have _ : Finite (Field.absoluteGaloisGroup ℚ ⧸
        (Iwasawa.ratCyclotomicZpChar p).toMonoidHom.ker) := Nat.finite_of_card_ne_zero hcard_q
    let qEq := QuotientGroup.quotientKerEquivOfSurjective
      (Iwasawa.ratCyclotomicZpChar p).toMonoidHom (Iwasawa.surjective_ratCyclotomicZpChar p)
    have _ : Finite ℤ_[p] := Finite.of_equiv _ (qEq.toEquiv.trans Multiplicative.toAdd)
    have _ : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
    exact not_finite ℤ_[p]
  · exact ⟨n₀, congrArg ClosedSubgroup.toSubgroup hn₀,
      fun m hm ↦ huniq m (ClosedSubgroup.toSubgroup_injective hm)⟩

/-- **Washington's cyclotomic $\mathbb{Z}_p$-tower theorem for arbitrary number fields.** -/
scoped instance instIsZpExtensionCyclotomic (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [NumberField K] : Iwasawa.IsZpExtension p K (cyclotomicZpExtension p K) := by
  have hHnorm : (cyclotomicZpKer p K).Normal := (cyclotomicZpChar p K).toMonoidHom.normal_ker
  have hfix : (cyclotomicZpExtension p K).fixingSubgroup = cyclotomicZpKer p K :=
    fixingSubgroup_cyclotomicZpExtension p K
  have hgal : IsGalois K (cyclotomicZpExtension p K) :=
    (InfiniteGalois.normal_iff_isGalois (cyclotomicZpExtension p K)).mp (hfix ▸ hHnorm)
  have _ : Normal K (cyclotomicZpExtension p K) := hgal.to_normal
  obtain ⟨n₀, hrange, _⟩ := existsUnique_cyclotomicZpChar_range p K
  let ψrange : Field.absoluteGaloisGroup K →* Iwasawa.padicIntClosedLevel p n₀ :=
    { toFun g := ⟨cyclotomicZpChar p K g, by
        change cyclotomicZpChar p K g ∈ (Iwasawa.padicIntClosedLevel p n₀).toSubgroup
        rw [← hrange]
        exact ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' x y := Subtype.ext (map_mul _ x y) }
  have hψrange_surj : Function.Surjective ψrange := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ (cyclotomicZpChar p K).toMonoidHom.range := by
      rw [hrange]
      exact hy
    obtain ⟨g, rfl⟩ := hy'
    exact ⟨g, rfl⟩
  have hker_eq : ψrange.ker = cyclotomicZpKer p K := by
    ext g
    simp [ψrange, cyclotomicZpKer, Subtype.ext_iff]
  have _ : ψrange.ker.Normal := hker_eq ▸ hHnorm
  let ψbar := QuotientGroup.quotientKerEquivOfSurjective ψrange hψrange_surj
  have hψbar_cont : Continuous ψbar :=
    (QuotientGroup.isQuotientMap_mk ψrange.ker).continuous_iff.mpr
      (Continuous.subtype_mk (cyclotomicZpChar p K).continuous _)
  let ψbarTop : Field.absoluteGaloisGroup K ⧸ ψrange.ker ≃ₜ* Iwasawa.padicIntClosedLevel p n₀ :=
    ContinuousMulEquiv.mk ψbar hψbar_cont
      (hψbar_cont.continuous_symm_of_equiv_compact_to_t2 (f := ψbar.toEquiv))
  let qEquiv : Field.absoluteGaloisGroup K ⧸ ψrange.ker ≃ₜ* Gal(↥(cyclotomicZpExtension p K)/K) :=
    TauCeti.absoluteGaloisGroupQuotientEquivOfEq (K := K) (M := cyclotomicZpExtension p K)
      (hfix.trans hker_eq.symm).symm
  exact { toIsGalois := hgal
          nonempty_galoisEquiv :=
            ⟨qEquiv.symm.trans (ψbarTop.trans (padicIntClosedLevelContinuousMulEquiv p n₀).symm)⟩ }

/-- Explicit theorem form of `instIsZpExtensionCyclotomic`. -/
theorem isZpExtension_cyclotomicZpExtension (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [NumberField K] : Iwasawa.IsZpExtension p K (cyclotomicZpExtension p K) :=
  instIsZpExtensionCyclotomic p K

end CyclotomicZpTowerOfNumberField

end KroneckerWeberConductorTower

/-! ### 4. Stickelberger Characteristic Product Reduction to Linear Tower Growth -/

section StickelbergerTowerReduction

/-- Cyclic Stickelberger quotient $\mathcal{O}\llbracket X \rrbracket / (f)$. -/
abbrev StickelbergerCyclicQuotient (O : Type*) [CommRing O] (f : O⟦X⟧) : Type _ :=
  O⟦X⟧ ⧸ Ideal.span {f}

/-- Direct-product Stickelberger characteristic module
$\prod_{i \in \iota} \mathcal{O}\llbracket X \rrbracket / (F_i)$. -/
abbrev StickelbergerProductModule (O : Type*) [CommRing O] {ι : Type*} (F : ι → O⟦X⟧) : Type _ :=
  ∀ i : ι, O⟦X⟧ ⧸ Ideal.span {F i}

section DVRStickelberger

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Analytic-to-algebraic cyclic Stickelberger $\mu = 0$ bridge.** -/
theorem hasZeroMuInvariant_quotient_span_singleton_iff (f : O⟦X⟧) :
    HasZeroMuInvariant O (StickelbergerCyclicQuotient O f) ↔
      f ∉ (TauCeti.Iwasawa.verticalPrime O).asIdeal := by
  constructor
  · intro hf hmem
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hspan_le : Ideal.span {f} ≤ Ideal.span {C ϖ} := by
      rwa [Ideal.span_singleton_le_iff_mem, ← TauCeti.Iwasawa.verticalPrime_asIdeal_eq_span hϖ]
    let π : (O⟦X⟧ ⧸ Ideal.span {f}) →ₗ[O⟦X⟧] (O⟦X⟧ ⧸ Ideal.span {C ϖ}) :=
      Submodule.mapQ (Ideal.span {f}) (Ideal.span {C ϖ}) LinearMap.id hspan_le
    have hπ_surj : Function.Surjective π := fun q ↦
      let ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ q
      ⟨Submodule.Quotient.mk r, hr⟩
    have hquot : HasZeroMuInvariant O (O⟦X⟧ ⧸ Ideal.span {C ϖ}) := hf.of_surjective hπ_surj
    have h1 := TauCeti.Iwasawa.muInvariant_quotient_span_C_pow hϖ 1
    rw [pow_one] at h1
    exact one_ne_zero (h1.symm.trans hquot.muInvariant_eq_zero)
  · intro hf
    have hf0 : f ≠ 0 := fun h0 ↦ hf (h0 ▸ (TauCeti.Iwasawa.verticalPrime O).asIdeal.zero_mem)
    have htors : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) :=
      Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
        (mem_nonZeroDivisors_of_ne_zero hf0)
    exact ⟨inferInstance, htors, TauCeti.Iwasawa.muInvariant_quotient_eq_zero
      fun hle ↦ hf (hle (Ideal.mem_span_singleton_self f))⟩

/-- Coefficient formulation of `hasZeroMuInvariant_quotient_span_singleton_iff`. -/
theorem hasZeroMuInvariant_quotient_span_singleton_iff_exists_coeff_notMem (f : O⟦X⟧) :
    HasZeroMuInvariant O (StickelbergerCyclicQuotient O f) ↔
      ∃ k : ℕ, coeff k f ∉ maximalIdeal O := by
  rw [hasZeroMuInvariant_quotient_span_singleton_iff, TauCeti.Iwasawa.mem_verticalPrime_iff,
    not_forall]

/-- **Stickelberger characteristic product $\mu = 0$ equivalence.** -/
theorem hasZeroMuInvariant_stickelbergerProductModule_iff {ι : Type*} [Finite ι] (F : ι → O⟦X⟧) :
    HasZeroMuInvariant O (StickelbergerProductModule O F) ↔
      ∀ i : ι, HasZeroMuInvariant O (StickelbergerCyclicQuotient O (F i)) :=
  hasZeroMuInvariant_pi _

/-- **Washington's Stickelberger–Kummer–Subfield $\mu = 0$ propagation (GTM 83, Thm. 7.15).** -/
theorem stickelberger_kummer_subfield_hasZeroMuInvariant [Finite (ResidueField O)]
    {ι : Type*} [Finite ι] {F : ι → O⟦X⟧}
    (hF : ∀ i : ι, HasZeroMuInvariant O (StickelbergerCyclicQuotient O (F i)))
    {M_sub M_minus M_plus M_cyc M_K : Type*}
    [AddCommGroup M_sub] [Module O⟦X⟧ M_sub] [AddCommGroup M_minus] [Module O⟦X⟧ M_minus]
    [AddCommGroup M_plus] [Module O⟦X⟧ M_plus] [AddCommGroup M_cyc] [Module O⟦X⟧ M_cyc]
    [AddCommGroup M_K] [Module O⟦X⟧ M_K]
    {j_sub : M_sub →ₗ[O⟦X⟧] StickelbergerProductModule O F} (hj_sub : Function.Injective j_sub)
    {p_iso : M_minus →ₗ[O⟦X⟧] M_sub} (hp_iso : TauCeti.Iwasawa.IsPseudoIsomorphism p_iso)
    (r_kum : M_plus →ₗ[O⟦X⟧] M_minus) [Finite (LinearMap.ker r_kum)]
    {i_plus : M_plus →ₗ[O⟦X⟧] M_cyc} {q_minus : M_cyc →ₗ[O⟦X⟧] M_minus}
    (hex : Function.Exact i_plus q_minus) (hi_plus : Function.Injective i_plus)
    (hq_minus : Function.Surjective q_minus)
    (res_K : M_cyc →ₗ[O⟦X⟧] M_K) [Finite (M_K ⧸ LinearMap.range res_K)] :
    HasZeroMuInvariant O (StickelbergerProductModule O F) ∧ HasZeroMuInvariant O M_minus ∧
      HasZeroMuInvariant O M_plus ∧ HasZeroMuInvariant O M_cyc ∧ HasZeroMuInvariant O M_K := by
  have hProd := (hasZeroMuInvariant_stickelbergerProductModule_iff F).mpr hF
  have hMinus := (hasZeroMuInvariant_iff_of_isPseudoIsomorphism hp_iso).mpr
    (hProd.of_injective hj_sub)
  have hPlus := hasZeroMuInvariant_of_finite_ker r_kum hMinus
  have hCyc := HasZeroMuInvariant.of_exact hex hi_plus hq_minus hPlus hMinus
  exact ⟨hProd, hMinus, hPlus, hCyc, hasZeroMuInvariant_of_finite_coker res_K hCyc⟩

end DVRStickelberger

/-- **Abelian Stickelberger Tower Linear Growth Theorem (Washington, GTM 83, Theorem 7.15).** -/
theorem abelian_stickelberger_tower_linear_growth
    (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] (p : ℕ) [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) p]
    {F : AbelianStickelbergerIndex K p → O⟦X⟧}
    (hF : ∀ θ : AbelianStickelbergerIndex K p, ∃ k : ℕ, coeff k (F θ) ∉ maximalIdeal O)
    {M_sub M_cyc M_K : Type*}
    [AddCommGroup M_sub] [Module O⟦X⟧ M_sub] [AddCommGroup M_cyc] [Module O⟦X⟧ M_cyc]
    [AddCommGroup M_K] [Module O⟦X⟧ M_K]
    {j_sub : M_sub →ₗ[O⟦X⟧] StickelbergerProductModule O F} (hj_sub : Function.Injective j_sub)
    {p_iso : M_cyc →ₗ[O⟦X⟧] M_sub} (hp_iso : TauCeti.Iwasawa.IsPseudoIsomorphism p_iso)
    (res_K : M_cyc →ₗ[O⟦X⟧] M_K) [Finite (M_K ⧸ LinearMap.range res_K)]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M_K)) :
    HasZeroMuInvariant O M_K ∧ TauCeti.Iwasawa.muInvariant O M_K = 0 ∧
      ∃ (N₀ : ℕ) (ν : ℤ), ∀ n ≥ N₀,
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M_K)) : ℤ) =
          (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
            (TauCeti.Iwasawa.lambdaInvariant O M_K : ℤ) * (n : ℤ) + ν := by
  have hCycF : ∀ θ, HasZeroMuInvariant O (StickelbergerCyclicQuotient O (F θ)) := fun θ ↦
    (hasZeroMuInvariant_quotient_span_singleton_iff_exists_coeff_notMem (F θ)).mpr (hF θ)
  have hProd := (hasZeroMuInvariant_stickelbergerProductModule_iff F).mpr hCycF
  have hMCyc := (hasZeroMuInvariant_iff_of_isPseudoIsomorphism hp_iso).mpr
    (hProd.of_injective hj_sub)
  have hMK : HasZeroMuInvariant O M_K := hasZeroMuInvariant_of_finite_coker res_K hMCyc
  have : Module.Finite O⟦X⟧ M_K := hMK.finite
  obtain ⟨N₀, ν, hN₀⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfin
  refine ⟨hMK, hMK.muInvariant_eq_zero, N₀, ν, fun n hn ↦ ?_⟩
  have hval := (hN₀ n hn).2
  rwa [hMK.muInvariant_eq_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add] at hval

end StickelbergerTowerReduction

/-! ### 5. Concrete Non-Vacuity Producers and Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

private lemma absNorm_ratModulus_finitePart (n : ℕ) [NeZero n] :
    Ideal.absNorm (TauCeti.GlobalNumberFields.ratModulus n (NeZero.ne n)).finitePart = n :=
  Nat.dvd_antisymm
    (TauCeti.GlobalNumberFields.dvd_ratModulus_iff.mp
      (TauCeti.GlobalNumberFields.Modulus.dvd_refl _))
    (TauCeti.GlobalNumberFields.ratModulus_dvd_ratModulus_iff.mp
      (TauCeti.GlobalNumberFields.dvd_ratModulus_absNorm _))

/-- **Concrete Abelian Field Producer 1 ($K = \mathbb{Q}$).** -/
@[simp]
theorem kroneckerWeberConductor_rat : kroneckerWeberConductor ℚ = 1 :=
  Nat.dvd_one.mp ((nonempty_algHom_cyclotomicField_iff_kroneckerWeberConductor_dvd ℚ 1).mp
    ⟨Algebra.ofId ℚ (CyclotomicField 1 ℚ)⟩)

/-- Explicit conductor invariants and $\mathbb{Z}_p$-tower witness for $K = \mathbb{Q}$. -/
private theorem rat_abelian_conductor_and_tower_witness (p : ℕ) [Fact p.Prime] :
    kroneckerWeberConductor ℚ = 1 ∧ abelianTameConductor ℚ p = 1 ∧
      abelianFirstKindModulus ℚ p = p ^ TauCeti.padicUnitsDepth p ∧
      Nonempty (AbelianStickelbergerIndex ℚ p) ∧
      Iwasawa.IsZpExtension p ℚ (cyclotomicZpExtension p ℚ) := by
  have htame : abelianTameConductor ℚ p = 1 := by
    rw [abelianTameConductor, kroneckerWeberConductor_rat]
    simpa using tamePart_mul_prime_pow one_ne_zero (Nat.coprime_one_left p) 0
  refine ⟨kroneckerWeberConductor_rat, htame, ?_,
    nonempty_abelianStickelbergerIndex ℚ p, isZpExtension_cyclotomicZpExtension p ℚ⟩
  rw [abelianFirstKindModulus, htame, one_mul]

/-- **Exact Kronecker–Weber conductor of `CyclotomicField n ℚ`** ($n > 2$, $n \bmod 4 \neq 2$). -/
theorem kroneckerWeberConductor_cyclotomicField (n : ℕ) [NeZero n] (h2 : 2 < n)
    (h4 : n % 4 ≠ 2) :
    let _ : IsAbelianGalois ℚ (CyclotomicField n ℚ) := by
      have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
        CyclotomicField.isCyclotomicExtension n ℚ
      exact IsCyclotomicExtension.isAbelianGalois {n} ℚ (CyclotomicField n ℚ)
    kroneckerWeberConductor (CyclotomicField n ℚ) = n := by
  intro _
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  rw [kroneckerWeberConductor_eq_absNorm,
    TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_ratModulus n (CyclotomicField n ℚ)
      h2 h4,
    absNorm_ratModulus_finitePart n]

/-- **Concrete Abelian Field Producer 2 ($K = \mathbb{Q}(i)$).** -/
private theorem gaussian_quadratic_conductor_and_tower_witness (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    let _ : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) := by
      have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
        CyclotomicField.isCyclotomicExtension 4 ℚ
      exact IsCyclotomicExtension.isAbelianGalois {4} ℚ (CyclotomicField 4 ℚ)
    kroneckerWeberConductor (CyclotomicField 4 ℚ) = 4 ∧
      abelianTameConductor (CyclotomicField 4 ℚ) p = 4 ∧
      abelianFirstKindModulus (CyclotomicField 4 ℚ) p = 4 * p ∧
      Nonempty (AbelianStickelbergerIndex (CyclotomicField 4 ℚ) p) ∧
      Iwasawa.IsZpExtension p (CyclotomicField 4 ℚ)
        (cyclotomicZpExtension p (CyclotomicField 4 ℚ)) := by
  intro _
  have hcond : kroneckerWeberConductor (CyclotomicField 4 ℚ) = 4 :=
    kroneckerWeberConductor_cyclotomicField 4 (by decide) (by decide)
  have hcop4 : Nat.Coprime 4 p := by
    have hcop2 : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hdvd ↦
      hp2 ((hp.out.dvd_iff_eq Nat.prime_two.ne_one).mp hdvd)
    simpa using hcop2.pow_left 2
  have htame : abelianTameConductor (CyclotomicField 4 ℚ) p = 4 := by
    rw [abelianTameConductor, hcond]
    simpa using tamePart_mul_prime_pow (by decide : 4 ≠ 0) hcop4 0
  have hmod : abelianFirstKindModulus (CyclotomicField 4 ℚ) p = 4 * p := by
    rw [abelianFirstKindModulus, htame, TauCeti.padicUnitsDepth_of_ne_two hp2, pow_one]
  exact ⟨hcond, htame, hmod, nonempty_abelianStickelbergerIndex (CyclotomicField 4 ℚ) p,
    isZpExtension_cyclotomicZpExtension p (CyclotomicField 4 ℚ)⟩

/-- Concrete tame-wild arithmetic producer on composite modulus $m = 12$. -/
private theorem tamePart_wildExponent_twelve_witness :
    tamePart 12 2 = 3 ∧ wildExponent 12 2 = 2 ∧ tamePart 12 3 = 4 ∧ wildExponent 12 3 = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h12_2 : (12 : ℕ) = 3 * 2 ^ 2 := by decide
  have h12_3 : (12 : ℕ) = 4 * 3 ^ 1 := by decide
  exact ⟨h12_2 ▸ tamePart_mul_prime_pow (by decide) (by decide) 2,
    h12_2 ▸ wildExponent_mul_prime_pow (by decide) (by decide) 2,
    h12_3 ▸ tamePart_mul_prime_pow (by decide) (by decide) 1,
    h12_3 ▸ wildExponent_mul_prime_pow (by decide) (by decide) 1⟩

/-- **Concrete Module Producer 1 ($\mathbb{Z}_p\llbracket X \rrbracket / (X - p)$).** -/
private theorem padicInt_eisenstein_hasZeroMuInvariant_linear_witness (p : ℕ) [Fact p.Prime]
    (hp : Odd p) :
    let M := StickelbergerCyclicQuotient ℤ_[p]
      ((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)
    Nontrivial M ∧ HasZeroMuInvariant ℤ_[p] M ∧ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 1 ∧
      ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M) ∧
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) = n + 1 := by
  intro M
  obtain ⟨hnontriv, htors, hmu, hlam, hgrowth⟩ := Iwasawa.padicInt_horizontal_growth_witness p hp
  exact ⟨hnontriv, ⟨inferInstance, htors, hmu⟩, hlam, fun n ↦ ⟨(hgrowth n).1, (hgrowth n).2.2⟩⟩

/-- **Concrete Module Producer 2 (Non-injective finite-kernel Kummer reflection witness).** -/
private theorem padicInt_finite_kernel_kummer_witness (p : ℕ) [Fact p.Prime] :
    let Fp := ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X}
    let M₁ := StickelbergerCyclicQuotient ℤ_[p]
      ((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)
    let π := LinearMap.snd ℤ_[p]⟦X⟧ Fp M₁
    Nontrivial Fp ∧ HasZeroMuInvariant ℤ_[p] Fp ∧ ¬ Function.Injective π ∧
      Finite (LinearMap.ker π) ∧ HasZeroMuInvariant ℤ_[p] (Fp × M₁) := by
  intro Fp M₁ π
  have hpn : TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ Fp :=
    (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem (h𝔮 (Ideal.subset_span (by simp)))
        (h𝔮 (Ideal.subset_span (by simp)))
  have hdim : ringKrullDim ℤ_[p]⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hFp_fin : Finite Fp := (TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mp hpn
  have hFp_nontriv : Nontrivial Fp := by
    change Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X})
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.eq_top_iff_one]
    intro h1
    have hsub : Ideal.span {C (p : ℤ_[p]), X} ≤ maximalIdeal ℤ_[p]⟦X⟧ := by
      rw [Ideal.span_le]
      rintro g (rfl | rfl)
      · rw [SetLike.mem_coe, TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff,
          Ideal.mem_comap, constantCoeff_C, PadicInt.maximalIdeal_eq_span_p]
        exact Ideal.mem_span_singleton_self _
      · exact TauCeti.PowerSeries.X_mem_maximalIdeal
    exact (maximalIdeal.isMaximal ℤ_[p]⟦X⟧).ne_top
      ((maximalIdeal ℤ_[p]⟦X⟧).eq_top_iff_one.mpr (hsub h1))
  have hnot_inj : ¬ Function.Injective π := fun hinj ↦
    let ⟨x, hx⟩ := exists_ne (0 : Fp)
    hx (Prod.mk.inj (@hinj (x, 0) (0, 0) rfl)).1
  have hker_equiv : Fp ≃ₗ[ℤ_[p]⟦X⟧] LinearMap.ker π :=
    { toFun x := ⟨(x, 0), rfl⟩
      invFun y := y.1.1
      left_inv _ := rfl
      right_inv := fun ⟨⟨_, m⟩, hm⟩ ↦ by
        change m = 0 at hm
        subst hm
        rfl
      map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' r _ := Subtype.ext (Prod.ext rfl (smul_zero r).symm) }
  have hker_fin : Finite (LinearMap.ker π) := Finite.of_equiv Fp hker_equiv.toEquiv
  obtain ⟨_, _, _, htors₁, hmu₁, _, _⟩ := Iwasawa.padicInt_quotient_X_sub_p_mu_zero_witness p
  have hM₁ : HasZeroMuInvariant ℤ_[p] M₁ := ⟨inferInstance, htors₁, hmu₁⟩
  exact ⟨hFp_nontriv, hasZeroMuInvariant_of_isPseudoNull hpn, hnot_inj, hker_fin,
    hasZeroMuInvariant_of_finite_ker π hM₁⟩

/-- **Sharpness Counterexample 1 ($\mathbb{Z}_p\llbracket X \rrbracket / (p)$).** -/
theorem padicInt_vertical_sharpness_counterexample (p : ℕ) [Fact p.Prime] :
    let M := StickelbergerCyclicQuotient ℤ_[p] (C (p : ℤ_[p]))
    Module.Finite ℤ_[p]⟦X⟧ M ∧ Module.IsTorsion ℤ_[p]⟦X⟧ M ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] M = 1 ∧ ¬ HasZeroMuInvariant ℤ_[p] M ∧
      (∀ n : ℕ, padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) =
        p ^ n) ∧
      ¬ ∃ (A B N₀ : ℕ), ∀ n ≥ N₀,
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) ≤ A * n + B := by
  intro M
  obtain ⟨_, htors, hmu, _, hgrowth⟩ := Iwasawa.padicInt_vertical_growth_witness p
  have hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M) :=
    fun n ↦ (hgrowth n).1
  have hnot_ub : ¬ ∃ (A B N₀ : ℕ), ∀ n ≥ N₀,
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) ≤ A * n + B := by
    rw [← muInvariant_eq_zero_iff_exists_linear_upper_bound_padicValNat hfin, hmu]
    exact one_ne_zero
  exact ⟨inferInstance, htors, hmu, fun h ↦ one_ne_zero (hmu.symm.trans h.muInvariant_eq_zero),
    fun n ↦ (hgrowth n).2.2, hnot_ub⟩

/-- **Sharpness Counterexample 2 (Free rank-one module $\mathbb{Z}_p\llbracket X \rrbracket$).** -/
theorem padicInt_free_non_torsion_sharpness (p : ℕ) [Fact p.Prime] :
    Module.Finite ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ ∧ TauCeti.Iwasawa.muInvariant ℤ_[p] ℤ_[p]⟦X⟧ = 0 ∧
      ¬ Module.IsTorsion ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ ∧ ¬ HasZeroMuInvariant ℤ_[p] ℤ_[p]⟦X⟧ := by
  obtain ⟨_, hnottors, hmu, _, _, _⟩ := Iwasawa.padicInt_powerSeries_non_torsion_witness p
  exact ⟨inferInstance, hmu, hnottors, fun h ↦ hnottors h.isTorsion⟩

end ConcreteWitnessesAndSharpness

end PaperLib.FerreroWashington.AbelianTower
