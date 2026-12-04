/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenTorsBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenLambdaBase

import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Ring

/-!
# Structure Theory and Fitting-Characteristic Comparison for Torsion $\Lambda$-Modules

Formalizes the Iwasawa structure theorem and Fitting-vs-characteristic ideal comparison for
finitely generated torsion modules over $\Lambda = \mathcal{O}\llbracket T \rrbracket$ over a
complete discrete valuation ring $(\mathcal{O}, \varpi)$, proved strictly from standard Lean axioms:

1. **Elementary Torsion $\Lambda$-Modules & Structure Theorem**:
   defines elementary torsion modules
   $E = \bigoplus_{i} \Lambda / (\varpi^{e_{i}}) \oplus \bigoplus_{j} \Lambda / (P_{j}^{f_{j}})$,
   computes their characteristic ideals and $(\mu, \lambda)$-invariants, and proves the full Iwasawa
   Structure Theorem ($M \sim E$ in both directions, with $M \hookrightarrow E$ injective when $M$
   is pseudo-null-free).
2. **Fitting Ideal vs. Characteristic Ideal**:
   proves height-$1$ localization equality
   $\mathrm{Fitt}_{0}^{\Lambda}(M)_{\mathfrak{p}} = \mathrm{char}_{\Lambda}(M)_{\mathfrak{p}}$,
   global containment $\mathrm{Fitt}_{0}^{\Lambda}(M) \le \mathrm{char}_{\Lambda}(M)$, and exact
   equality $\mathrm{Fitt}_{0}^{\Lambda}(M) = \mathrm{char}_{\Lambda}(M)$ for every
   pseudo-null-free finitely generated torsion $\Lambda$-module via a regular-parameter
   projective-resolution proof.
3. **Ground Realizations & Sharpness Suite**:
   zero-hypothesis realizations in $\mathbb{Z}_{11}\llbracket T \rrbracket$ and sharp obstructions
   demonstrating strict inclusion $\mathrm{Fitt}_{0} < \mathrm{char}$ in the presence of
   pseudo-null submodules.
-/

open IsLocalRing IsDiscreteValuationRing
open scoped Polynomial PowerSeries BigOperators DirectSum

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

/-! ### 1. Elementary Torsion $\Lambda$-Modules and the Iwasawa Structure Theorem -/

/-- Elementary torsion $\Lambda$-module
$\bigoplus_{i \in \iota_{1}} \mathcal{O}\llbracket T \rrbracket / (\varpi^{e_{i}}) \oplus
\bigoplus_{j \in \iota_{2}} \mathcal{O}\llbracket T \rrbracket / (P_{j}(T)^{f_{j}})$. -/
abbrev lamTorsElemMod {𝒪 : Type*} [CommRing 𝒪] {ι₁ ι₂ : Type*} (ϖ : 𝒪)
    (e : ι₁ → ℕ) (P : ι₂ → 𝒪[X]) (f : ι₂ → ℕ) : Type _ :=
  (∀ i : ι₁, 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C ϖ ^ e i}) ×
    (∀ j : ι₂, 𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j})

/-- The $i$-th $\varpi$-primary component of an elementary torsion module is annihilated by
$C(\varpi)^{e_{i}}$. -/
@[simp]
theorem lamTors_elemMod_C_pow_smul_fst {𝒪 : Type*} [CommRing 𝒪] {ι₁ ι₂ : Type*}
    (ϖ : 𝒪) (e : ι₁ → ℕ) (P : ι₂ → 𝒪[X]) (f : ι₂ → ℕ)
    (v : lamTorsElemMod ϖ e P f) (i : ι₁) :
    (PowerSeries.C ϖ ^ e i) • v.1 i = 0 := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (v.1 i)
  rw [← hr]; change Ideal.Quotient.mk _ (PowerSeries.C ϖ ^ e i * r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)

private lemma lamTors_localized_finite {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (S : Submonoid R) :
    Module.Finite (Localization S) (LocalizedModule S M) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine Module.finite_def.mpr (Submodule.fg_def.mpr
    ⟨(LocalizedModule.mkLinearMap S M) '' (s : Set M),
      s.finite_toSet.image _, eq_top_iff.mpr fun z _ ↦ ?_⟩)
  exact LocalizedModule.induction_on (fun m t ↦ by
    have hm : m ∈ Submodule.span R (s : Set M) := hs.symm ▸ Submodule.mem_top
    have hmk : LocalizedModule.mk m t =
        (Localization.mk (1 : R) t : Localization S) • LocalizedModule.mkLinearMap S M m := by
      rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk, one_smul, mul_one]
    rw [hmk]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span (Set.mem_image_of_mem _ hy))
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun r y _ hy ↦ by
        have hsm : LocalizedModule.mkLinearMap S M (r • y) =
            algebraMap R (Localization S) r • LocalizedModule.mkLinearMap S M y := by
          rw [algebraMap_smul, map_smul]
        rw [hsm]; exact Submodule.smul_mem _ _ hy) hm) z

private lemma lamTors_isTorsion_pi {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    (F : ι → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (hF : ∀ i, Module.IsTorsion R (F i)) : Module.IsTorsion R (∀ i, F i) := fun x ↦ by
  have _ := Fintype.ofFinite ι
  choose r hr using fun i ↦ @hF i (x i)
  refine ⟨∏ i, r i, funext fun i ↦ ?_⟩
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
  have hval : ((∏ j, r j : nonZeroDivisors R) : R) = (r i : R) * (t : R) := by
    simpa using congr_arg Subtype.val ht
  have hri : (r i : R) • x i = 0 := hr i
  change ((∏ j, r j : nonZeroDivisors R) : R) • x i = 0
  rw [hval, mul_comm, mul_smul, hri, smul_zero]

private lemma lamTors_localized'_span_singleton {R : Type*} [CommRing R] (S : Submonoid R) (f : R) :
    (Ideal.span {f}).localized' (Localization S) S (Algebra.linearMap R (Localization S)) =
      Ideal.span {algebraMap R (Localization S) f} := by
  rw [Submodule.localized'_span, Set.image_singleton]; rfl

private noncomputable def lamTors_localizedQuotSpanEquiv {R : Type*} [CommRing R] (S : Submonoid R)
    (f : R) :
    LocalizedModule S (R ⧸ Ideal.span {f}) ≃ₗ[Localization S]
      (Localization S ⧸ Ideal.span {algebraMap R (Localization S) f}) :=
  let L := Localization S
  let e0 := IsLocalizedModule.linearEquiv S
    (LocalizedModule.mkLinearMap S (R ⧸ Ideal.span {f}))
    ((Ideal.span {f}).toLocalizedQuotient' L S (Algebra.linearMap R L))
  let e1 : LocalizedModule S (R ⧸ Ideal.span {f}) ≃ₗ[L]
      L ⧸ (Ideal.span {f}).localized' L S (Algebra.linearMap R L) :=
    LinearEquiv.ofBijective (e0.toLinearMap.extendScalarsOfIsLocalization S L) e0.bijective
  e1.trans (Submodule.quotEquivOfEq _ _ (lamTors_localized'_span_singleton S f))

private lemma lamTors_isTorsion_quot_span {R : Type*} [CommRing R] [IsDomain R] {a : R}
    (ha : a ≠ 0) : Module.IsTorsion R (R ⧸ Ideal.span {a}) := fun x ↦
  ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (a * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)⟩

private lemma lamTors_localizedQuotSpanEquiv_mk {R : Type*} [CommRing R] (S : Submonoid R)
    (f r : R) :
    lamTors_localizedQuotSpanEquiv S f (LocalizedModule.mk (Ideal.Quotient.mk _ r) 1) =
      Ideal.Quotient.mk _ (algebraMap R (Localization S) r) := by
  let L := Localization S
  let e0 := IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S (R ⧸ Ideal.span {f}))
    ((Ideal.span {f}).toLocalizedQuotient' L S (Algebra.linearMap R L))
  have h1 : e0 (LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {f}) r) 1) =
      Submodule.Quotient.mk (Algebra.linearMap R L r) :=
    IsLocalizedModule.linearEquiv_apply S _ _ (Ideal.Quotient.mk (Ideal.span {f}) r)
  change Submodule.quotEquivOfEq _ _ (lamTors_localized'_span_singleton S f) (e0 _) = _
  rw [h1]; rfl

section StructureSection

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Every elementary torsion $\Lambda$-module with finite index sets and distinguished polynomials
is a torsion $\Lambda$-module. -/
theorem lamTors_elemMod_isTorsion {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (e : ι₁ → ℕ) (P : ι₂ → 𝒪[X])
    (hP : ∀ j, (P j).IsDistinguishedAt (maximalIdeal 𝒪)) (f : ι₂ → ℕ) :
    Module.IsTorsion 𝒪⟦X⟧ (lamTorsElemMod ϖ e P f) := fun v ↦ by
  have hCne : PowerSeries.C ϖ ≠ (0 : 𝒪⟦X⟧) := fun h0 ↦
    hϖ.ne_zero (by simpa using congr_arg PowerSeries.constantCoeff h0)
  have h1 := lamTors_isTorsion_pi (fun i ↦ 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C ϖ ^ e i})
    (fun i ↦ lamTors_isTorsion_quot_span (pow_ne_zero _ hCne))
  have h2 := lamTors_isTorsion_pi (fun j ↦ 𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j})
    (fun j ↦ lamTors_isTorsion_quot_span
      (pow_ne_zero _ fun h0 ↦ (hP j).monic.ne_zero (Polynomial.coe_eq_zero_iff.mp h0)))
  obtain ⟨a, ha⟩ := @h1 v.1
  obtain ⟨b, hb⟩ := @h2 v.2
  have ha' : a.1 • v.1 = 0 := ha
  have hb' : b.1 • v.2 = 0 := hb
  refine ⟨a * b, Prod.ext ?_ ?_⟩
  · change (a.1 * b.1) • v.1 = 0; rw [mul_comm, mul_smul, ha', smul_zero]
  · change (a.1 * b.1) • v.2 = 0; rw [mul_smul, hb', smul_zero]

/-- **Characteristic Ideal of Elementary Torsion $\Lambda$-Modules**:
for finite index sets $\iota_{1}, \iota_{2}$, uniformizer $\varpi$, and distinguished polynomials
$P_{j} \in \mathcal{O}[T]$,
$\mathrm{char}_{\Lambda}(E) = (C(\varpi^{\sum_{i} e_{i}}) \cdot \prod_{j} P_{j}^{f_{j}})$,
with exact $\mu$-invariant $\sum_{i} e_{i}$ and $\lambda$-invariant
$\sum_{j} f_{j} \deg P_{j}$. -/
theorem lamTors_elemMod_charIdeal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (e : ι₁ → ℕ) (P : ι₂ → 𝒪[X])
    (hP : ∀ j, (P j).IsDistinguishedAt (maximalIdeal 𝒪)) (f : ι₂ → ℕ) :
    let g : 𝒪⟦X⟧ := PowerSeries.C (ϖ ^ ∑ i, e i) * ∏ j, (P j : 𝒪⟦X⟧) ^ f j
    lamBaseCharIdeal (𝒪 := 𝒪) (lamTorsElemMod ϖ e P f) = Ideal.span {g} ∧
      weierPrepMuVal g = ∑ i, e i ∧
      weierPrepLambdaVal g = ∑ j, f j * (P j).natDegree := by
  intro g
  have hCne : ∀ i, PowerSeries.C ϖ ^ e i ≠ (0 : 𝒪⟦X⟧) := fun i ↦
    pow_ne_zero _ (weierPrep_prime_classification hϖ).1.ne_zero
  have hPne : ∀ j, (P j : 𝒪⟦X⟧) ^ f j ≠ 0 := fun j ↦
    pow_ne_zero _ fun h0 ↦ (hP j).monic.ne_zero (Polynomial.coe_eq_zero_iff.mp h0)
  have hchar : lamBaseCharIdeal (𝒪 := 𝒪) (lamTorsElemMod ϖ e P f) = Ideal.span {g} := by
    let F₁ : ι₁ → Type _ := fun i ↦ 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C ϖ ^ e i}
    let F₂ : ι₂ → Type _ := fun j ↦ 𝒪⟦X⟧ ⧸ Ideal.span {(P j : 𝒪⟦X⟧) ^ f j}
    have _ : ∀ i, Module.Finite 𝒪⟦X⟧ (F₁ i) := fun _ ↦ Module.Finite.quotient _ _
    have _ : ∀ j, Module.Finite 𝒪⟦X⟧ (F₂ j) := fun _ ↦ Module.Finite.quotient _ _
    have _ : Module.Finite 𝒪⟦X⟧ (∀ i : ι₁, F₁ i) := Module.Finite.pi
    have _ : Module.Finite 𝒪⟦X⟧ (∀ j : ι₂, F₂ j) := Module.Finite.pi
    have ht1 : ∀ i, Module.IsTorsion 𝒪⟦X⟧ (F₁ i) :=
      fun i ↦ lamTors_isTorsion_quot_span (hCne i)
    have ht2 : ∀ j, Module.IsTorsion 𝒪⟦X⟧ (F₂ j) :=
      fun j ↦ lamTors_isTorsion_quot_span (hPne j)
    have hT₁ := lamTors_isTorsion_pi F₁ ht1
    have hT₂ := lamTors_isTorsion_pi F₂ ht2
    change lamBaseCharIdeal (𝒪 := 𝒪) ((∀ i, F₁ i) × (∀ j, F₂ j)) = Ideal.span {g}
    rw [lamBase_charIdeal_prod hT₁ hT₂, lamBase_charIdeal_pi F₁ ht1,
      lamBase_charIdeal_pi F₂ ht2]
    have h1 : (∏ i, lamBaseCharIdeal (𝒪 := 𝒪) (F₁ i)) =
        Ideal.span {PowerSeries.C (ϖ ^ ∑ i, e i)} := by
      rw [Finset.prod_congr rfl fun i _ ↦ lamBase_charIdeal_quot_span_singleton (hCne i),
        Ideal.prod_span_singleton, Finset.prod_pow_eq_pow_sum, map_pow]
    have h2 : (∏ j, lamBaseCharIdeal (𝒪 := 𝒪) (F₂ j)) =
        Ideal.span {∏ j, (P j : 𝒪⟦X⟧) ^ f j} := by
      rw [Finset.prod_congr rfl fun j _ ↦ lamBase_charIdeal_quot_span_singleton (hPne j),
        Ideal.prod_span_singleton]
    rw [h1, h2, Ideal.span_singleton_mul_span_singleton]
  have hprod_inv : weierPrepMuVal (∏ j, (P j : 𝒪⟦X⟧) ^ f j) = 0 ∧
      weierPrepLambdaVal (∏ j, (P j : 𝒪⟦X⟧) ^ f j) = ∑ j, f j * (P j).natDegree := by
    have hprod_dist : (∏ j, P j ^ f j).IsDistinguishedAt (maximalIdeal 𝒪) ∧
        (∏ j, P j ^ f j).natDegree = ∑ j, f j * (P j).natDegree := by
      induction (Finset.univ : Finset ι₂) using Finset.cons_induction with
      | empty => simpa using (weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).1
      | cons a s has ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have hC := weierPrep_isDistinguished_constructors (𝒪 := 𝒪)
        have ha := hC.2.2.2.2.1 (P a) (f a) (hP a)
        have hm := hC.2.2.2.1 _ _ ha.1 ih.1
        exact ⟨hm.1, by rw [hm.2, ha.2, ih.2]⟩
    have hcoe : (∏ j, (P j : 𝒪⟦X⟧) ^ f j) =
        ((∏ j, P j ^ f j : 𝒪[X]) : 𝒪⟦X⟧) := by
      change _ = Polynomial.coeToPowerSeries.ringHom (∏ j, P j ^ f j)
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [hcoe]
    have hi := (weierPrep_invariants_basic hϖ).2.2.2 _ hprod_dist.1
    rw [hprod_dist.2] at hi; exact hi
  exact ⟨hchar,
    by rw [(weierPrep_invariants_mul _ _).1, ((weierPrep_invariants_basic hϖ).2.2.1 _).1,
        hprod_inv.1, add_zero],
    by rw [(weierPrep_invariants_mul _ _).2, ((weierPrep_invariants_basic hϖ).2.2.1 _).2,
        hprod_inv.2, zero_add]⟩

private lemma lamTors_local_piece {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M)
    (p : Ideal 𝒪⟦X⟧) [hp_prime : p.IsPrime] (hp_ht1 : p.height = 1) :
    ∃ (π : 𝒪⟦X⟧) (d : ℕ) (k : Fin d → ℕ)
      (Φ : (∀ i : Fin d, 𝒪⟦X⟧ ⧸ Ideal.span {π ^ k i}) →ₗ[𝒪⟦X⟧] M),
      Prime π ∧ p = Ideal.span {π} ∧ (∀ i, 1 ≤ k i) ∧
      Function.Bijective (LocalizedModule.map p.primeCompl Φ) ∧
      (∀ (q : Ideal 𝒪⟦X⟧) [q.IsPrime], q.height = 1 → q ≠ p →
        Subsingleton
          (LocalizedModule.AtPrime q (∀ i : Fin d, 𝒪⟦X⟧ ⧸ Ideal.span {π ^ k i}))) := by
  have hpr : ∃ π : 𝒪⟦X⟧, Prime π ∧ p = Ideal.span {π} := by
    rcases lamBase_spec_trichotomy p with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [h0] at hp_ht1; exact absurd hp_ht1 (by decide)
    · exact h1
    · rw [h2] at hp_ht1; exact absurd hp_ht1 (by decide)
  obtain ⟨π, hπ, hp_eq⟩ := hpr
  let R := Localization.AtPrime p
  have _ : IsDiscreteValuationRing R := lamBase_isDVR_atHeightOne p hp_ht1
  have _ : Module.Finite R (LocalizedModule.AtPrime p M) := lamTors_localized_finite p.primeCompl
  have hπ_irr : Irreducible (algebraMap 𝒪⟦X⟧ R π) := by
    rw [irreducible_iff_uniformizer, ← IsLocalization.AtPrime.map_eq_maximalIdeal p R]
    have hmap : p.map (algebraMap 𝒪⟦X⟧ R) =
        (Ideal.span {π}).map (algebraMap 𝒪⟦X⟧ R) := congr_arg _ hp_eq
    rw [hmap, Ideal.map_span, Set.image_singleton]
  have htors_p : Module.IsTorsion' (LocalizedModule.AtPrime p M)
      (Submonoid.powers (algebraMap 𝒪⟦X⟧ R π)) := fun z ↦
    LocalizedModule.induction_on (fun m t ↦ by
      obtain ⟨a, ha⟩ := @hM m
      have ha_ne : a.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.2
      have hfin := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit ha_ne
      obtain ⟨y, hy⟩ := pow_multiplicity_dvd π a.1
      have hny : ¬ (π ∣ y) := by
        rintro ⟨w, rfl⟩
        refine hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) ⟨w, ?_⟩
        calc a.1 = π ^ multiplicity π a.1 * (π * w) := hy
          _ = π ^ (multiplicity π a.1 + 1) * w := by rw [pow_succ]; ring
      have hym : y ∈ p.primeCompl := by
        change y ∉ p; rw [hp_eq, Ideal.mem_span_singleton]; exact hny
      refine ⟨⟨_, multiplicity π a.1, rfl⟩, ?_⟩
      change (algebraMap 𝒪⟦X⟧ R π ^ multiplicity π a.1) • LocalizedModule.mk m t = 0
      rw [← map_pow, algebraMap_smul, LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk 1,
        LocalizedModule.mk_eq]
      refine ⟨⟨y, hym⟩, ?_⟩
      change y • ((1 : 𝒪⟦X⟧) • ((π ^ multiplicity π a.1) • m)) = y • (t.1 • 0)
      rw [one_smul, smul_zero, smul_zero, smul_smul, mul_comm y, ← hy]
      exact ha) z
  obtain ⟨d₀, k₀, ⟨eqv₀⟩⟩ :=
    Module.torsion_by_prime_power_decomposition hπ_irr htors_p
  let good : Finset (Fin d₀) := Finset.univ.filter fun i ↦ 1 ≤ k₀ i
  let eFin : Fin good.card ≃ good := (Fintype.equivFinOfCardEq (Fintype.card_coe good)).symm
  let k : Fin good.card → ℕ := fun i ↦ k₀ (eFin i).1
  have hk_pos : ∀ i, 1 ≤ k i := fun i ↦ (Finset.mem_filter.mp (eFin i).2).2
  let Q := fun i : Fin good.card ↦ 𝒪⟦X⟧ ⧸ Ideal.span {π ^ k i}
  have hgen : ∀ i : Fin good.card, ∃ m : M, (π ^ k i) • m = 0 ∧
      ∃ u : Rˣ, LocalizedModule.mk m 1 =
        (u : R) • eqv₀.symm (DirectSum.lof R _ _ (eFin i).1 1) := fun i ↦ by
    let z := eqv₀.symm (DirectSum.lof R _ _ (eFin i).1 1)
    have hkill_z : (algebraMap 𝒪⟦X⟧ R (π ^ k i)) • z = 0 := by
      rw [map_pow]
      apply eqv₀.injective
      rw [map_smul, map_zero, LinearEquiv.apply_symm_apply, ← map_smul]
      have hq0 : (algebraMap 𝒪⟦X⟧ R π ^ k i) •
          (1 : R ⧸ Submodule.span R {algebraMap 𝒪⟦X⟧ R π ^ k₀ (eFin i).1}) = 0 := by
        change Ideal.Quotient.mk _ (algebraMap 𝒪⟦X⟧ R π ^ k₀ (eFin i).1 * 1) = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact Submodule.mem_span_singleton_self _
      rw [hq0, map_zero]
    obtain ⟨m₀, s₀, hm₀⟩ : ∃ m₀ s₀, LocalizedModule.mk m₀ s₀ = z :=
      LocalizedModule.induction_on (fun m₀ s₀ ↦ ⟨m₀, s₀, rfl⟩) z
    rw [← hm₀, algebraMap_smul, LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk 1,
      LocalizedModule.mk_eq] at hkill_z
    obtain ⟨t, ht⟩ := hkill_z
    have ht' : t.1 • ((π ^ k i) • m₀) = 0 := by
      change t.1 • ((1 : 𝒪⟦X⟧) • ((π ^ k i) • m₀)) = t.1 • (s₀.1 • 0) at ht
      simpa only [one_smul, smul_zero] using ht
    let m : M := t.1 • m₀
    have hmk : (π ^ k i) • m = 0 := by rw [smul_comm]; exact ht'
    have hut : IsUnit (algebraMap 𝒪⟦X⟧ R t.1) := IsLocalization.map_units R t
    have hus : IsUnit (algebraMap 𝒪⟦X⟧ R s₀.1) := IsLocalization.map_units R s₀
    refine ⟨m, hmk, hut.unit * hus.unit, ?_⟩
    change LocalizedModule.mk m 1 = ((hut.unit * hus.unit : Rˣ) : R) • z
    rw [Units.val_mul, mul_smul, hut.unit_spec, hus.unit_spec, ← hm₀]
    rw [algebraMap_smul (R := 𝒪⟦X⟧) (A := R) s₀.1, LocalizedModule.smul'_mk,
      algebraMap_smul (R := 𝒪⟦X⟧) (A := R) t.1, LocalizedModule.smul'_mk,
      LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    change (1 : 𝒪⟦X⟧) • (s₀.1 • (t.1 • m₀)) =
      (1 : 𝒪⟦X⟧) • ((1 : 𝒪⟦X⟧) • (t.1 • (s₀.1 • m₀)))
    rw [one_smul, one_smul, one_smul, smul_comm]
  choose mg hmg_kill hu hmg_eq using hgen
  let φi : ∀ i : Fin good.card, Q i →ₗ[𝒪⟦X⟧] M := fun i ↦
    Submodule.liftQ (Ideal.span {π ^ k i}) (LinearMap.toSpanSingleton 𝒪⟦X⟧ M (mg i))
      fun r hr ↦ by
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
        rw [mul_comm, mul_smul, hmg_kill i, smul_zero]
  let Φ : (∀ i : Fin good.card, Q i) →ₗ[𝒪⟦X⟧] M :=
    ∑ i : Fin good.card, (φi i).comp (LinearMap.proj i)
  have hΦ_bij : Function.Bijective (LocalizedModule.map p.primeCompl Φ) := by
    let πLoc := algebraMap 𝒪⟦X⟧ R π
    let fFactor : ∀ i : Fin good.card, LocalizedModule.AtPrime p (Q i) ≃ₗ[R]
          (R ⧸ Submodule.span R {πLoc ^ k₀ (eFin i).1}) := fun i ↦
      (lamTors_localizedQuotSpanEquiv p.primeCompl (π ^ k i)).trans
        (Submodule.quotEquivOfEq _ _ (by simp [πLoc, k, map_pow]; rfl))
    let eDom := fittBaseLocalizedPiEquiv p.primeCompl Q
    let eGood : (∀ i : Fin good.card, R ⧸ Submodule.span R {πLoc ^ k₀ (eFin i).1}) ≃ₗ[R]
        (⨁ j : Fin d₀, R ⧸ Submodule.span R {πLoc ^ k₀ j}) :=
      LinearEquiv.ofBijective
        (∑ i : Fin good.card,
          (DirectSum.lof R (Fin d₀)
            (fun j ↦ R ⧸ Submodule.span R {πLoc ^ k₀ j}) (eFin i).1).comp
            (((hu i : R) • LinearMap.id).comp (LinearMap.proj i)))
        ⟨fun x y hxy ↦ funext fun i ↦ by
          have hi := congr_arg (fun z ↦ z (eFin i).1) hxy
          have hsum_eq : ∀ z : ∀ a : Fin good.card,
              R ⧸ Submodule.span R {πLoc ^ k₀ (eFin a).1},
              (∑ a : Fin good.card,
                (DirectSum.lof R (Fin d₀) (fun j ↦ R ⧸ Submodule.span R {πLoc ^ k₀ j})
                  (eFin a).1 ((hu a : R) • z a))) (eFin i).1 = (hu i : R) • z i := fun z ↦ by
            rw [DirectSum.sum_apply, Finset.sum_eq_single i]
            · simp [DirectSum.lof_eq_of, DirectSum.smul_apply]
            · intro b _ hbi
              exact DirectSum.of_eq_of_ne _ _ _ fun h ↦
                hbi (eFin.injective (Subtype.ext h.symm))
            · intro h; exact absurd (Finset.mem_univ i) h
          simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            LinearMap.smul_apply, LinearMap.id_apply] at hi
          rw [hsum_eq x, hsum_eq y] at hi
          have := congr_arg (fun w ↦ (((hu i)⁻¹ : Rˣ) : R) • w) hi
          simpa [smul_smul, Units.inv_mul] using this,
        fun w ↦ ⟨fun i ↦ (((hu i)⁻¹ : Rˣ) : R) • w (eFin i).1, by
          ext j
          simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            LinearMap.smul_apply, LinearMap.id_apply, DirectSum.sum_apply,
            DirectSum.lof_eq_of, smul_smul, Units.mul_inv, one_smul]
          by_cases hj : j ∈ good
          · let i := eFin.symm ⟨j, hj⟩
            rw [Finset.sum_eq_single i]
            · have hi : (eFin i).1 = j := congr_arg Subtype.val (eFin.apply_symm_apply ⟨j, hj⟩)
              have hof : ∀ (j' : Fin d₀), j' = j →
                  (DirectSum.of (fun t ↦ R ⧸ Submodule.span R {πLoc ^ k₀ t}) j' (w j')) j =
                    w j := fun j' hj' ↦ by subst hj'; exact DirectSum.of_eq_same _ _
              exact hof (eFin i).1 hi
            · intro b _ hbi
              exact DirectSum.of_eq_of_ne _ _ _ fun h ↦ hbi <|
                eFin.injective (Subtype.ext (by simpa [i] using h.symm))
            · intro h; exact absurd (Finset.mem_univ i) h
          · rw [Finset.sum_eq_zero]
            · have hk0 : k₀ j = 0 := by
                simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
              have htop : Submodule.span R {πLoc ^ k₀ j} = ⊤ :=
                (Ideal.eq_top_iff_one _).mpr (by rw [hk0, pow_zero]; exact Ideal.subset_span rfl)
              have _ : Subsingleton (R ⧸ Submodule.span R {πLoc ^ k₀ j}) := by
                rw [htop]; infer_instance
              exact Subsingleton.elim _ _
            · intro b _
              exact DirectSum.of_eq_of_ne _ _ _ fun h ↦ hj (h ▸ (eFin b).2)⟩⟩
    let eTotal := (eDom.trans (LinearEquiv.piCongrRight fFactor)).trans (eGood.trans eqv₀.symm)
    suffices hEq : LocalizedModule.map p.primeCompl Φ = eTotal.toLinearMap by
      rw [hEq]; exact eTotal.bijective
    refine LinearMap.ext fun z ↦ LocalizedModule.induction_on (fun x s ↦ ?_) z
    have hmk : LocalizedModule.mk x s =
        (Localization.mk (1 : 𝒪⟦X⟧) s : R) • LocalizedModule.mk x 1 := by
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
    rw [hmk, map_smul, map_smul]; congr 1
    rw [LocalizedModule.map_mk]
    have hΦx : Φ x = ∑ i : Fin good.card, φi i (x i) := by simp [Φ]
    change LocalizedModule.mkLinearMap p.primeCompl M (Φ x) = _
    rw [hΦx, map_sum]
    have hterm : ∀ i : Fin good.card,
        LocalizedModule.mkLinearMap p.primeCompl M (φi i (x i)) =
          eqv₀.symm (DirectSum.lof R (Fin d₀) _ (eFin i).1
            ((hu i : R) • fFactor i (LocalizedModule.mk (x i) 1))) := fun i ↦ by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
      rw [← hr]
      have hf : fFactor i (LocalizedModule.mk (Ideal.Quotient.mk _ r) 1) =
          Ideal.Quotient.mk _ (algebraMap 𝒪⟦X⟧ R r) := by
        simp only [fFactor, LinearEquiv.trans_apply]
        rw [lamTors_localizedQuotSpanEquiv_mk]; rfl
      rw [hf]
      change LocalizedModule.mk (r • mg i) 1 = _
      rw [← LocalizedModule.smul'_mk, ← algebraMap_smul R, hmg_eq i,
        smul_comm (algebraMap 𝒪⟦X⟧ R r) (hu i : R), ← map_smul eqv₀.symm,
        ← map_smul eqv₀.symm, ← map_smul (DirectSum.lof R _ _ _),
        ← map_smul (DirectSum.lof R _ _ _)]
      congr 2
      change (hu i : R) • Ideal.Quotient.mk _ (algebraMap 𝒪⟦X⟧ R r * 1) = _
      rw [mul_one]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← map_sum eqv₀.symm]
    change eqv₀.symm _ =
      eqv₀.symm (eGood (LinearEquiv.piCongrRight fFactor (eDom (LocalizedModule.mk x 1))))
    congr 1
    change _ = (∑ i : Fin good.card,
      (DirectSum.lof R (Fin d₀) (fun j ↦ R ⧸ Submodule.span R {πLoc ^ k₀ j})
        (eFin i).1).comp (((hu i : R) • LinearMap.id).comp (LinearMap.proj i)))
      (LinearEquiv.piCongrRight fFactor
        (fittBaseLocalizedPiEquiv p.primeCompl Q (LocalizedModule.mk x 1)))
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.proj_apply, LinearEquiv.piCongrRight_apply, fittBase_localizedPiEquiv_mk]; rfl
  refine ⟨π, good.card, k, Φ, hπ, hp_eq, hk_pos, hΦ_bij, fun q _ hq_ht1 hqp ↦ ?_⟩
  have _ : p.FiniteHeight := p.finiteHeight_iff.mpr (Or.inr (by simp [hp_ht1]))
  have hπ_nq : π ∉ q := fun hπq ↦ hqp
    (p.eq_of_le_of_height_le (hp_eq ▸ (Ideal.span_singleton_le_iff_mem q).mpr hπq)
      (hp_ht1 ▸ hq_ht1.le)).symm
  let K := Finset.univ.sup k
  have hπK : π ^ K ∈ q.primeCompl := q.primeCompl.pow_mem hπ_nq K
  have hkill : ∀ z : ∀ i, Q i, (π ^ K) • z = 0 := fun z ↦ funext fun i ↦ by
    change (π ^ K) • z i = 0
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z i)
    rw [← hr]
    change Ideal.Quotient.mk _ (π ^ K * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) (Finset.mem_univ i))
    exact ⟨π ^ d * r, by dsimp only [K]; rw [hd, pow_add]; ring⟩
  exact ⟨fun x y ↦ LocalizedModule.induction_on₂ (fun a b sa sb ↦ by
    rw [LocalizedModule.mk_eq]
    refine ⟨⟨π ^ K, hπK⟩, ?_⟩
    change (π ^ K) • (sb.1 • a) = (π ^ K) • (sa.1 • b)
    rw [smul_comm _ sb.1, smul_comm _ sa.1, hkill, hkill, smul_zero, smul_zero]) x y⟩

/-- **Structure Theorem for Finitely Generated Torsion $\Lambda$-Modules**:
for every finitely generated torsion $\Lambda$-module $M$ and uniformizer $\varpi$ of $\mathcal{O}$,
there exist an elementary torsion module
$E = \bigoplus_{i=1}^{n_{1}} \Lambda / (\varpi^{e_{i}}) \oplus
\bigoplus_{j=1}^{n_{2}} \Lambda / (P_{j}^{f_{j}})$
(with each $P_{j}$ distinguished and irreducible of positive degree, $e_{i}, f_{j} \ge 1$) and
pseudo-isomorphisms $\varphi : E \to_{\Lambda} M$ and $\psi : M \to_{\Lambda} E$. Moreover, if
$M$ has no nonzero pseudo-null submodule, then $\psi : M \hookrightarrow E$ is injective. -/
theorem lamTors_structure_theorem {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    (hM : Module.IsTorsion 𝒪⟦X⟧ M) :
    ∃ (n₁ n₂ : ℕ) (e : Fin n₁ → ℕ) (P : Fin n₂ → 𝒪[X]) (f : Fin n₂ → ℕ),
      (∀ i, 1 ≤ e i) ∧
      (∀ j, (P j).IsDistinguishedAt (maximalIdeal 𝒪) ∧
        Irreducible (P j) ∧ 0 < (P j).natDegree) ∧
      (∀ j, 1 ≤ f j) ∧
      (∃ φ : lamTorsElemMod ϖ e P f →ₗ[𝒪⟦X⟧] M, lamBaseIsPseudoIso φ) ∧
      (∃ ψ : M →ₗ[𝒪⟦X⟧] lamTorsElemMod ϖ e P f, lamBaseIsPseudoIso ψ ∧
        ((∀ N : Submodule 𝒪⟦X⟧ M, lamBaseIsPseudoNull (𝒪 := 𝒪) N → N = ⊥) →
          Function.Injective ψ)) ∧
      lamBaseCharIdeal (𝒪 := 𝒪) M =
        Ideal.span {PowerSeries.C (ϖ ^ ∑ i, e i) * ∏ j, (P j : 𝒪⟦X⟧) ^ f j} := by
  let _ := Classical.decEq (Ideal 𝒪⟦X⟧)
  obtain ⟨hfin_exp, hsupp_fin⟩ := lamBase_localExp_finite_and_support (𝒪 := 𝒪) hM
  let S : Finset (Ideal 𝒪⟦X⟧) := hsupp_fin.toFinset
  have hS_spec : ∀ p ∈ S, p.IsPrime ∧ p.height = 1 := fun p hp ↦ by
    by_contra hnot
    exact (Function.mem_mulSupport.mp ((Set.Finite.mem_toFinset hsupp_fin).mp hp))
      (lamBase_charFactor_of_not_height_one hnot)
  have hlift_p : ∀ p ∈ S, ∃ (π : 𝒪⟦X⟧) (d : ℕ) (k : Fin d → ℕ)
      (Φ : (∀ i : Fin d, 𝒪⟦X⟧ ⧸ Ideal.span {π ^ k i}) →ₗ[𝒪⟦X⟧] M),
      Prime π ∧ p = Ideal.span {π} ∧ (∀ i, 1 ≤ k i) ∧
      (∀ hp : p.IsPrime, Function.Bijective (LocalizedModule.map p.primeCompl Φ)) ∧
      (∀ (q : Ideal 𝒪⟦X⟧) [q.IsPrime], q.height = 1 → q ≠ p →
        Subsingleton
          (LocalizedModule.AtPrime q (∀ i : Fin d, 𝒪⟦X⟧ ⧸ Ideal.span {π ^ k i}))) := by
    intro p hpS
    obtain ⟨hp_prime, hp_ht1⟩ := hS_spec p hpS
    obtain ⟨π, d, k, Φ, hπ, hp_eq, hk, hbij, hzero⟩ := lamTors_local_piece hM p hp_ht1
    exact ⟨π, d, k, Φ, hπ, hp_eq, hk, fun _ ↦ hbij, hzero⟩
  choose πS dS kS ΦS hπS _ hkS hbijS hzeroS using hlift_p
  let idx := Σ p : S, Fin (dS p.1 p.2)
  have hclass : ∀ x : idx,
      Associated (πS x.1.1 x.1.2) (PowerSeries.C ϖ) ∨
        ∃ P : 𝒪[X], P.IsDistinguishedAt (maximalIdeal 𝒪) ∧
          Irreducible P ∧ 0 < P.natDegree ∧
          Associated (πS x.1.1 x.1.2) (P : 𝒪⟦X⟧) := fun x ↦
    (weierPrep_prime_classification hϖ).2.2.1 _ (hπS x.1.1 x.1.2)
  let _ : DecidablePred (fun x : idx ↦ Associated (πS x.1.1 x.1.2) (PowerSeries.C ϖ)) :=
    fun _ ↦ Classical.propDecidable _
  let S₁ : Finset idx :=
    Finset.univ.filter fun x ↦ Associated (πS x.1.1 x.1.2) (PowerSeries.C ϖ)
  let S₂ : Finset idx :=
    Finset.univ.filter fun x ↦ ¬ Associated (πS x.1.1 x.1.2) (PowerSeries.C ϖ)
  let e1Equiv : Fin S₁.card ≃ S₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
  let e2Equiv : Fin S₂.card ≃ S₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm
  let eExp : Fin S₁.card → ℕ :=
    fun i ↦ kS (e1Equiv i).1.1.1 (e1Equiv i).1.1.2 (e1Equiv i).1.2
  have hPex : ∀ j : Fin S₂.card, ∃ P : 𝒪[X], P.IsDistinguishedAt (maximalIdeal 𝒪) ∧
      Irreducible P ∧ 0 < P.natDegree ∧
      Associated (πS (e2Equiv j).1.1.1 (e2Equiv j).1.1.2) (P : 𝒪⟦X⟧) := fun j ↦
    (hclass (e2Equiv j).1).resolve_left (Finset.mem_filter.mp (e2Equiv j).2).2
  choose Pfun hPdist hPirr hPpos hPass using hPex
  let fExp : Fin S₂.card → ℕ :=
    fun j ↦ kS (e2Equiv j).1.1.1 (e2Equiv j).1.1.2 (e2Equiv j).1.2
  let Qp : S → Type _ :=
    fun p ↦ ∀ i : Fin (dS p.1 p.2), 𝒪⟦X⟧ ⧸ Ideal.span {πS p.1 p.2 ^ kS p.1 p.2 i}
  let Big := ∀ p : S, Qp p
  let ΦBig : Big →ₗ[𝒪⟦X⟧] M := ∑ p : S, (ΦS p.1 p.2).comp (LinearMap.proj p)
  have hΦBig_pi : lamBaseIsPseudoIso (𝒪 := 𝒪) ΦBig := by
    rw [lamBase_isPseudoIso_iff_bijective_atHeightOne]
    intro q _ hq
    by_cases hqS : q ∈ S
    · let p₀ : S := ⟨q, hqS⟩
      let ePi := fittBaseLocalizedPiEquiv q.primeCompl Qp
      have hproj_bij : Function.Bijective (LocalizedModule.map q.primeCompl
          (LinearMap.proj (R := 𝒪⟦X⟧) p₀ : Big →ₗ[𝒪⟦X⟧] _)) := by
        have hcomp : LocalizedModule.map q.primeCompl
            (LinearMap.proj (R := 𝒪⟦X⟧) p₀ : Big →ₗ[𝒪⟦X⟧] _) =
            (LinearMap.proj p₀).comp ePi.toLinearMap := by
          refine LinearMap.ext fun z ↦ LocalizedModule.induction_on (fun a s ↦ ?_) z
          simp [ePi, LocalizedModule.map_mk]
        rw [hcomp]
        refine ⟨fun x y hxy ↦ ePi.injective (funext fun p ↦ ?_), fun z ↦ ?_⟩
        · by_cases hp : p = p₀
          · subst hp; exact hxy
          · have _ := hzeroS p.1 p.2 q hq (fun h ↦ hp (Subtype.ext h.symm))
            exact Subsingleton.elim _ _
        · refine ⟨ePi.symm (fun p ↦ if hp : p = p₀ then hp ▸ z else 0), ?_⟩
          simp [LinearEquiv.apply_symm_apply]
      have hEq : LocalizedModule.map q.primeCompl ΦBig =
          (LocalizedModule.map q.primeCompl (ΦS q hqS)).comp
            (LocalizedModule.map q.primeCompl (LinearMap.proj p₀)) := by
        refine LinearMap.ext fun z ↦ LocalizedModule.induction_on (fun a s ↦ ?_) z
        have hmk : LocalizedModule.mk a s =
            (Localization.mk (1 : 𝒪⟦X⟧) s : Localization.AtPrime q) •
              LocalizedModule.mk a 1 := by
          rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
        rw [hmk, map_smul, map_smul]; congr 1
        simp only [LinearMap.comp_apply, LocalizedModule.map_mk, ΦBig, LinearMap.sum_apply]
        change LocalizedModule.mkLinearMap q.primeCompl M _ = _
        rw [map_sum, Finset.sum_eq_single p₀]
        · rfl
        · intro p _ hp
          have _ := hzeroS p.1 p.2 q hq (fun h ↦ hp (Subtype.ext h.symm))
          have hm0 : LocalizedModule.mk (a p) 1 = (0 : LocalizedModule.AtPrime q _) :=
            Subsingleton.elim _ _
          have := congr_arg (LocalizedModule.map q.primeCompl (ΦS p.1 p.2)) hm0
          change LocalizedModule.mk (ΦS p.1 p.2 (a p)) 1 = 0
          simpa only [LocalizedModule.map_mk, map_zero] using this
        · intro h; exact absurd (Finset.mem_univ p₀) h
      rw [hEq]; exact (hbijS q hqS ‹_›).comp hproj_bij
    · have h0 : lamBaseLocalExp (𝒪 := 𝒪) q M = 0 := by
        by_contra hne
        exact hqS ((Set.Finite.mem_toFinset hsupp_fin).mpr (by
          rw [Function.mem_mulSupport, lamBase_charFactor_of_height_one q hq]
          intro h1
          have hpos : 1 ≤ (lamBaseLocalExp (𝒪 := 𝒪) q M).toNat := by
            have hle : (1 : ℕ∞) ≤ lamBaseLocalExp (𝒪 := 𝒪) q M :=
              Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
            have hcoe : ((lamBaseLocalExp (𝒪 := 𝒪) q M).toNat : ℕ∞) =
                lamBaseLocalExp (𝒪 := 𝒪) q M := ENat.natCast_toNat (hfin_exp q hq).ne
            rw [← hcoe] at hle; exact_mod_cast hle
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
          have htop : q ^ (m + 1) = ⊤ := hm ▸ (h1.trans Ideal.one_eq_top)
          rw [pow_succ] at htop
          exact ‹q.IsPrime›.ne_top (top_unique (htop ▸ Ideal.mul_le_right))))
      have _ : Subsingleton (LocalizedModule.AtPrime q M) := Module.length_eq_zero_iff.mp h0
      let ePi := fittBaseLocalizedPiEquiv q.primeCompl Qp
      have _ : ∀ p : S, Subsingleton (LocalizedModule.AtPrime q _) :=
        fun p ↦ hzeroS p.1 p.2 q hq (fun h ↦ hqS (h ▸ p.2))
      have _ : Subsingleton (LocalizedModule.AtPrime q Big) := Equiv.subsingleton ePi.toEquiv
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hass_pow : ∀ {a b : 𝒪⟦X⟧} (m : ℕ),
      Associated a b → Associated (a ^ m) (b ^ m) :=
    fun m ⟨u, hu⟩ ↦ ⟨u ^ m, by rw [← hu, mul_pow]; rfl⟩
  let _ : ∀ p : S, Decidable (Associated (πS p.1 p.2) (PowerSeries.C ϖ)) :=
    fun _ ↦ Classical.propDecidable _
  have hquotCast : ∀ {I J K : Ideal 𝒪⟦X⟧} (h1 : I = J) (h2 : J = K)
      (z : 𝒪⟦X⟧ ⧸ I),
      Submodule.quotEquivOfEq _ _ h2 (Submodule.quotEquivOfEq _ _ h1 z) =
        Submodule.quotEquivOfEq _ _ (h1.trans h2) z := fun h1 h2 z ↦ by
    subst h1; subst h2; obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective z; rw [← hr]; rfl
  have hqEq : ∀ {α : Type _} (I : α → Ideal 𝒪⟦X⟧) (f : ∀ a, 𝒪⟦X⟧ ⧸ I a)
      (a b : α), a = b → ∀ (h : I a = I b),
      Submodule.quotEquivOfEq _ _ h (f a) = f b := fun _ f _ _ hab _ ↦ by
    subst hab; obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f _); rw [← hr]; rfl
  let eElemBig : lamTorsElemMod ϖ eExp Pfun fExp ≃ₗ[𝒪⟦X⟧] Big :=
    { toFun := fun v p i ↦
        if h : Associated (πS p.1 p.2) (PowerSeries.C ϖ) then
          let j := e1Equiv.symm ⟨⟨p, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          Submodule.quotEquivOfEq _ _ (by
            have hj : (e1Equiv j).1 = ⟨p, i⟩ :=
              congr_arg Subtype.val (e1Equiv.apply_symm_apply _)
            have h1 : eExp j = kS p.1 p.2 i := by
              dsimp only [eExp]; generalize (e1Equiv j).1 = x at hj ⊢; subst hj; rfl
            exact Ideal.span_singleton_eq_span_singleton.mpr (h1 ▸ hass_pow _ h.symm)) (v.1 j)
        else
          let j := e2Equiv.symm ⟨⟨p, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          Submodule.quotEquivOfEq _ _ (by
            have hj : (e2Equiv j).1 = ⟨p, i⟩ :=
              congr_arg Subtype.val (e2Equiv.apply_symm_apply _)
            have h1 : fExp j = kS p.1 p.2 i := by
              dsimp only [fExp]; generalize (e2Equiv j).1 = x at hj ⊢; subst hj; rfl
            have h2 := hPass j; rw [hj] at h2
            exact Ideal.span_singleton_eq_span_singleton.mpr
              (h1 ▸ hass_pow _ h2.symm)) (v.2 j)
      map_add' := fun _ _ ↦ funext fun p ↦ funext fun i ↦ by
        rw [Pi.add_apply, Pi.add_apply]
        split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
      map_smul' := fun _ _ ↦ funext fun p ↦ funext fun i ↦ by
        rw [RingHom.id_apply, Pi.smul_apply, Pi.smul_apply]
        split_ifs <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul]
      invFun := fun a ↦
        (fun j ↦ Submodule.quotEquivOfEq _ _
          (Ideal.span_singleton_eq_span_singleton.mpr
            (hass_pow _ (Finset.mem_filter.mp (e1Equiv j).2).2))
          (a (e1Equiv j).1.1 (e1Equiv j).1.2),
         fun j ↦ Submodule.quotEquivOfEq _ _
          (Ideal.span_singleton_eq_span_singleton.mpr (hass_pow _ (hPass j)))
          (a (e2Equiv j).1.1 (e2Equiv j).1.2))
      left_inv := fun v ↦ Prod.ext
        (funext fun j ↦ by
          have hj := (Finset.mem_filter.mp (e1Equiv j).2).2
          dsimp only; rw [dite_eq_left_of_eq_true (eq_true hj), hquotCast]
          exact hqEq (fun k ↦ Ideal.span {PowerSeries.C ϖ ^ eExp k}) v.1 _ j
            (e1Equiv.symm_apply_apply j) _)
        (funext fun j ↦ by
          have hj := (Finset.mem_filter.mp (e2Equiv j).2).2
          dsimp only; rw [dite_eq_right_of_eq_false (eq_false hj), hquotCast]
          exact hqEq (fun k ↦ Ideal.span {(Pfun k : 𝒪⟦X⟧) ^ fExp k}) v.2 _ j
            (e2Equiv.symm_apply_apply j) _)
      right_inv := fun a ↦ funext fun p ↦ funext fun i ↦ by
        by_cases h : Associated (πS p.1 p.2) (PowerSeries.C ϖ)
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true h)]
          let j := e1Equiv.symm ⟨⟨p, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          have hj : (e1Equiv j).1 = ⟨p, i⟩ := congr_arg Subtype.val (e1Equiv.apply_symm_apply _)
          have hcast : ∀ (x : idx), x = ⟨p, i⟩ →
              ∀ (h1 : Ideal.span {πS x.1.1 x.1.2 ^ kS x.1.1 x.1.2 x.2} =
                Ideal.span {PowerSeries.C ϖ ^ eExp j})
                (h2 : Ideal.span {PowerSeries.C ϖ ^ eExp j} =
                Ideal.span {πS p.1 p.2 ^ kS p.1 p.2 i}),
              Submodule.quotEquivOfEq _ _ h2 (Submodule.quotEquivOfEq _ _ h1 (a x.1 x.2)) =
                a p i := fun x hx _ _ ↦ by
            subst hx; obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a p i); rw [← hr]; rfl
          exact hcast (e1Equiv j).1 hj _ _
        · dsimp only; rw [dite_eq_right_of_eq_false (eq_false h)]
          let j := e2Equiv.symm ⟨⟨p, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          have hj : (e2Equiv j).1 = ⟨p, i⟩ := congr_arg Subtype.val (e2Equiv.apply_symm_apply _)
          have hcast : ∀ (x : idx), x = ⟨p, i⟩ →
              ∀ (h1 : Ideal.span {πS x.1.1 x.1.2 ^ kS x.1.1 x.1.2 x.2} =
                Ideal.span {(Pfun j : 𝒪⟦X⟧) ^ fExp j})
                (h2 : Ideal.span {(Pfun j : 𝒪⟦X⟧) ^ fExp j} =
                Ideal.span {πS p.1 p.2 ^ kS p.1 p.2 i}),
              Submodule.quotEquivOfEq _ _ h2 (Submodule.quotEquivOfEq _ _ h1 (a x.1 x.2)) =
                a p i := fun x hx _ _ ↦ by
            subst hx; obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a p i); rw [← hr]; rfl
          exact hcast (e2Equiv j).1 hj _ _ }
  let φ : lamTorsElemMod ϖ eExp Pfun fExp →ₗ[𝒪⟦X⟧] M := ΦBig.comp eElemBig.toLinearMap
  have hφ_pi : lamBaseIsPseudoIso (𝒪 := 𝒪) φ :=
    lamBase_pseudoIso_comp
      ((lamBase_isPseudoIso_iff_bijective_atHeightOne _).mpr fun p _ _ ↦
        ⟨LocalizedModule.map_injective p.primeCompl _ eElemBig.injective,
         LocalizedModule.map_surjective p.primeCompl _ eElemBig.surjective⟩) hΦBig_pi
  have hE_tors := lamTors_elemMod_isTorsion hϖ eExp Pfun hPdist fExp
  obtain ⟨ψ, hψ_pi⟩ := lamBase_pseudoIso_symm hE_tors hM hφ_pi
  refine ⟨S₁.card, S₂.card, eExp, Pfun, fExp,
    fun _ ↦ hkS _ _ _, fun j ↦ ⟨hPdist j, hPirr j, hPpos j⟩, fun _ ↦ hkS _ _ _,
    ⟨φ, hφ_pi⟩,
    ⟨ψ, hψ_pi, fun hpnfree ↦ LinearMap.ker_eq_bot.mp (hpnfree (LinearMap.ker ψ) hψ_pi.1)⟩,
    (lamBase_charIdeal_of_pseudoIso hφ_pi).symm.trans
      (lamTors_elemMod_charIdeal hϖ eExp Pfun hPdist fExp).1⟩

/-! ### 2. Fitting Ideal vs. Characteristic Ideal over $\Lambda$ -/

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma lamTors_dvd_of_localized_span_le {g x : 𝒪⟦X⟧} (hg : g ≠ 0)
    (hloc : ∀ (π : 𝒪⟦X⟧) (hπ : Prime π),
      have _ : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
      algebraMap 𝒪⟦X⟧ (Localization.AtPrime (Ideal.span {π})) x ∈
        Ideal.span {algebraMap 𝒪⟦X⟧ (Localization.AtPrime (Ideal.span {π})) g}) :
    g ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero g
  rw [UniqueFactorizationMonoid.dvd_iff_multiplicity_le hg hx]
  intro π hπ
  have _ : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  let L := Localization.AtPrime (Ideal.span {π})
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hloc π hπ)
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {π}).primeCompl r
  dsimp only at hr
  have hEq : s.1 * x = g * a := by
    have h1 : algebraMap 𝒪⟦X⟧ L (s.1 * x) = algebraMap 𝒪⟦X⟧ L (g * a) := by
      rw [map_mul, hr, map_mul, mul_left_comm, mul_comm (algebraMap _ _ s.1),
        IsLocalization.mk'_spec]
    exact IsLocalization.injective L (Ideal.span {π}).primeCompl_le_nonZeroDivisors h1
  have hs_ne : s.1 ≠ 0 := fun h0 ↦ s.2 (h0 ▸ Ideal.zero_mem _)
  have hns : ¬ (π ∣ s.1) := fun hd ↦ s.2 (Ideal.mem_span_singleton.mpr hd)
  have hms : multiplicity π s.1 = 0 := multiplicity_eq_zero_of_not_dvd hns
  have hfin_sx : FiniteMultiplicity π (s.1 * x) :=
    FiniteMultiplicity.of_prime_left hπ (mul_ne_zero hs_ne hx)
  have hfin_ga : FiniteMultiplicity π (g * a) := hEq ▸ hfin_sx
  have hmul : multiplicity π s.1 + multiplicity π x = multiplicity π g + multiplicity π a := by
    rw [← multiplicity_mul hπ hfin_sx, hEq, multiplicity_mul hπ hfin_ga]
  omega

/-- **Height-$1$ Equality and Global Fitting-Ideal Containment**:
for every finitely generated torsion $\Lambda$-module $M$:
1. at every height-$1$ prime $\mathfrak{p}$ of $\Lambda$,
   $\mathrm{Fitt}_{0}^{\Lambda}(M)_{\mathfrak{p}} = \mathrm{char}_{\Lambda}(M)_{\mathfrak{p}}$,
2. globally, $\mathrm{Fitt}_{0}^{\Lambda}(M) \le \mathrm{char}_{\Lambda}(M)$. -/
theorem lamTors_fitt0_le_charIdeal {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M) :
    (∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
      (fittBaseFitt0 𝒪⟦X⟧ M).map (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p)) =
        (lamBaseCharIdeal (𝒪 := 𝒪) M).map
          (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p))) ∧
      fittBaseFitt0 𝒪⟦X⟧ M ≤ lamBaseCharIdeal (𝒪 := 𝒪) M := by
  let _ := Classical.decEq (Ideal 𝒪⟦X⟧)
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨n₁, n₂, e, P, f, _, hP, _, _, _, hchar⟩ := lamTors_structure_theorem hϖ hM
  let g : 𝒪⟦X⟧ := PowerSeries.C (ϖ ^ ∑ i, e i) * ∏ j, (P j : 𝒪⟦X⟧) ^ f j
  have hC_ne : PowerSeries.C (ϖ ^ ∑ i, e i) ≠ (0 : 𝒪⟦X⟧) := fun h0 ↦
    pow_ne_zero (∑ i, e i) hϖ.ne_zero (by
      have hc := congr_arg PowerSeries.constantCoeff h0; simpa using hc)
  have hg_ne : g ≠ 0 := mul_ne_zero hC_ne
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero _ fun h0 ↦ (hP j).1.monic.ne_zero (Polynomial.coe_eq_zero_iff.mp h0))
  obtain ⟨n, m, π, A, hπ, hker⟩ :=
    fittBase_exists_finPres_of_noetherian (R := 𝒪⟦X⟧) (M := M)
  have hloc : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
      (fittBaseFitt0 𝒪⟦X⟧ M).map (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p)) =
        (lamBaseCharIdeal (𝒪 := 𝒪) M).map
          (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p)) := by
    intro p _ hp
    let L := Localization.AtPrime p
    have _ : IsDiscreteValuationRing L := lamBase_isDVR_atHeightOne p hp
    have _ : Module.Finite L (LocalizedModule.AtPrime p M) := lamTors_localized_finite p.primeCompl
    obtain ⟨a, ha_ne, ha_ann⟩ := lamBase_exists_nonzero_annihilator (𝒪 := 𝒪) hM
    have htorsL : Module.IsTorsion L (LocalizedModule.AtPrime p M) := fun z ↦ by
      have ha_loc_ne : algebraMap 𝒪⟦X⟧ L a ≠ 0 := fun h0 ↦ ha_ne <|
        IsLocalization.injective L p.primeCompl_le_nonZeroDivisors (by simpa using h0)
      refine ⟨⟨algebraMap 𝒪⟦X⟧ L a, mem_nonZeroDivisors_of_ne_zero ha_loc_ne⟩, ?_⟩
      exact LocalizedModule.induction_on (fun x s ↦ by
        change algebraMap 𝒪⟦X⟧ L a • LocalizedModule.mk x s = 0
        rw [algebraMap_smul, LocalizedModule.smul'_mk, Module.mem_annihilator.mp ha_ann,
          LocalizedModule.zero_mk]) z
    rw [fittBase_fitt0_map_localization p.primeCompl π A hπ hker, fittBase_fitt0_dvr htorsL]
    obtain ⟨_, hsupp⟩ := lamBase_localExp_finite_and_support (𝒪 := 𝒪) hM
    let S : Finset (Ideal 𝒪⟦X⟧) := hsupp.toFinset
    have hmap_prod : ∀ T : Finset (Ideal 𝒪⟦X⟧),
        (∏ q ∈ T, lamBaseCharFactor (𝒪 := 𝒪) M q).map (algebraMap 𝒪⟦X⟧ L) =
          ∏ q ∈ T, (lamBaseCharFactor (𝒪 := 𝒪) M q).map (algebraMap 𝒪⟦X⟧ L) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp [Ideal.one_eq_top, Ideal.map_top]
      | cons q T hq ih => rw [Finset.prod_cons, Finset.prod_cons, Ideal.map_mul, ih]
    have hother : ∀ q ≠ p,
        (lamBaseCharFactor (𝒪 := 𝒪) M q).map (algebraMap 𝒪⟦X⟧ L) = 1 := by
      intro q hqne
      by_cases hc : q.IsPrime ∧ q.height = 1
      · have _ := hc.1
        have _ : q.FiniteHeight := q.finiteHeight_iff.mpr (Or.inr (by simp [hc.2]))
        rw [lamBase_charFactor_of_height_one q hc.2, Ideal.map_pow]
        have hnq : ¬ q ≤ p := fun hle ↦ hqne (q.eq_of_le_of_height_le hle (hp ▸ hc.2.ge))
        obtain ⟨u, huq, hup⟩ := IsConcreteLE.not_le_iff_exists.mp hnq
        have htop : q.map (algebraMap 𝒪⟦X⟧ L) = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ huq)
            (IsLocalization.map_units (M := p.primeCompl) L ⟨u, hup⟩)
        rw [htop, ← Ideal.one_eq_top, one_pow]
      · rw [lamBase_charFactor_of_not_height_one hc]; simp [Ideal.one_eq_top, Ideal.map_top]
    have hfinprod : lamBaseCharIdeal (𝒪 := 𝒪) M =
        ∏ q ∈ insert p S, lamBaseCharFactor (𝒪 := 𝒪) M q :=
      finprod_eq_prod_of_mulSupport_subset _ fun q hq ↦
        Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hsupp).mpr hq)
    rw [hfinprod, hmap_prod, Finset.prod_eq_single p (fun q _ hqp ↦ hother q hqp)
      (fun h ↦ absurd (Finset.mem_insert_self p S) h),
      lamBase_charFactor_of_height_one p hp, Ideal.map_pow,
      IsLocalization.AtPrime.map_eq_maximalIdeal p L]; rfl
  refine ⟨hloc, fun x hx ↦ ?_⟩
  rw [hchar, Ideal.mem_span_singleton]
  refine lamTors_dvd_of_localized_span_le hg_ne fun q hq ↦ ?_
  have _ : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have h1 := hloc (Ideal.span {q}) (lamBase_height_span_prime hq)
  have hx_mem : algebraMap 𝒪⟦X⟧ (Localization.AtPrime (Ideal.span {q})) x ∈
      (lamBaseCharIdeal (𝒪 := 𝒪) M).map
        (algebraMap 𝒪⟦X⟧ (Localization.AtPrime (Ideal.span {q}))) :=
    h1 ▸ Ideal.mem_map_of_mem _ hx
  rwa [hchar, Ideal.map_span, Set.image_singleton] at hx_mem

/-- **Exact Fitting = Characteristic Equality for Pseudo-Null-Free Torsion $\Lambda$-Modules**:
if $M$ is a finitely generated torsion $\Lambda$-module containing no nonzero pseudo-null
submodule, then $\mathrm{Fitt}_{0}^{\Lambda}(M) = \mathrm{char}_{\Lambda}(M)$. -/
theorem lamTors_fitt0_eq_charIdeal_of_pseudoNullFree {M : Type*} [AddCommGroup M]
    [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M)
    (hpnfree : ∀ N : Submodule 𝒪⟦X⟧ M, lamBaseIsPseudoNull (𝒪 := 𝒪) N → N = ⊥) :
    fittBaseFitt0 𝒪⟦X⟧ M = lamBaseCharIdeal (𝒪 := 𝒪) M := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  have hmaxϖ : maximalIdeal 𝒪 = Ideal.span {ϖ} := (irreducible_iff_uniformizer ϖ).mp hϖ
  obtain ⟨n₁, n₂, e, P, f, _, hP, _, _, ⟨ψ, _, hψ_inj_imp⟩, hchar⟩ :=
    lamTors_structure_theorem hϖ hM
  have hψ_inj : Function.Injective ψ := hψ_inj_imp hpnfree
  let lin : ℕ → 𝒪[X] := fun k ↦ Polynomial.X - Polynomial.C (ϖ ^ (k + 1))
  have hpow_max : ∀ k : ℕ, ϖ ^ (k + 1) ∈ maximalIdeal 𝒪 := fun k ↦
    hmaxϖ ▸ Ideal.mem_span_singleton.mpr (dvd_pow_self ϖ (by omega))
  have hlin_dist : ∀ k, (lin k).IsDistinguishedAt (maximalIdeal 𝒪) := fun k ↦
    ((weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.2.1 _ (hpow_max k)).1
  have hlin_deg : ∀ k, (lin k).natDegree = 1 := fun k ↦
    ((weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.2.1 _ (hpow_max k)).2
  have hlin_irr : ∀ k, Irreducible (lin k) := fun k ↦ by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; have := hlin_deg k; omega
    · have ha0 : a ≠ 0 := fun h0 ↦ (hlin_dist k).monic.ne_zero (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 ↦ (hlin_dist k).monic.ne_zero (by rw [hab, h0, mul_zero])
      have hd : a.natDegree + b.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hlin_deg k]
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, (hlin_dist k).monic.leadingCoeff]
      rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha | hb
      · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
        have hlc' : a.coeff 0 * b.leadingCoeff = 1 := by rwa [Polynomial.leadingCoeff, ha] at hlc
        exact (IsUnit.of_mul_eq_one _ hlc').map Polynomial.C
      · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have hlc' : b.coeff 0 * a.leadingCoeff = 1 := by
          rw [mul_comm, Polynomial.leadingCoeff, hb] at hlc; exact hlc
        exact (IsUnit.of_mul_eq_one _ hlc').map Polynomial.C
  have hlin_prime : ∀ k, Prime (lin k : 𝒪⟦X⟧) := fun k ↦
    (weierPrep_prime_classification hϖ).2.1 (lin k) (hlin_dist k) (hlin_irr k)
  have hlin_not_ass : ∀ a b : ℕ, a ≠ b →
      ¬ Associated (lin a : 𝒪⟦X⟧) (lin b : 𝒪⟦X⟧) := by
    intro a b hab ⟨u, hu⟩
    have hev := congr_arg (weierPrepEvalAt (hpow_max a)) hu
    rw [map_mul, weierPrep_evalAt_coe, weierPrep_evalAt_coe] at hev
    simp only [lin, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
      zero_mul] at hev
    have hpow : ϖ ^ (a + 1) = ϖ ^ (b + 1) := sub_eq_zero.mp hev.symm
    have hval := congr_arg (addVal 𝒪) hpow
    rw [AddValuation.map_pow, AddValuation.map_pow, addVal_uniformizer hϖ, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, mul_one] at hval
    have : a + 1 = b + 1 := by exact_mod_cast hval
    omega
  have hex_k : ∃ k : ℕ, ∀ j : Fin n₂,
      ¬ Associated (lin k : 𝒪⟦X⟧) (P j : 𝒪⟦X⟧) := by
    by_contra hall; push Not at hall
    choose j hj using hall
    obtain ⟨a, _, b, _, hab, hjeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (n₂ + 1))
        (t := (Finset.univ : Finset (Fin n₂))) (f := j) (by simp) (fun _ _ ↦ Finset.mem_univ _)
    exact hlin_not_ass a b hab ((hj a).trans (hjeq ▸ (hj b).symm))
  obtain ⟨k, hk_notP⟩ := hex_k
  let s : 𝒪⟦X⟧ := (lin k : 𝒪⟦X⟧)
  have hs_prime : Prime s := hlin_prime k
  have hs_nzd_C : ∀ _ : Fin n₁, ¬ (s ∣ PowerSeries.C ϖ) := fun _ hd ↦ by
    have hlam := (weierPrep_invariants_pow_and_dvd.2.1 _ _ hd).2
    have h0 : weierPrepLambdaVal (PowerSeries.C ϖ : 𝒪⟦X⟧) = 0 := by
      simpa [pow_one] using ((weierPrep_invariants_basic hϖ).2.2.1 1).2
    have h1 : weierPrepLambdaVal s = 1 := by
      simpa [s, hlin_deg k] using ((weierPrep_invariants_basic hϖ).2.2.2 (lin k) (hlin_dist k)).2
    rw [h0, h1] at hlam; exact absurd hlam (by decide)
  have hs_inj_M : ∀ x : M, s • x = 0 → x = 0 := fun x hx ↦ by
    apply hψ_inj
    have hE : s • ψ x = 0 := by rw [← map_smul, hx, map_zero]
    rw [map_zero]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((ψ x).1 i)
      have h1 : s • (ψ x).1 i = 0 := congr_fun (congr_arg Prod.fst hE) i
      change (ψ x).1 i = 0
      rw [← hr] at h1 ⊢
      change Ideal.Quotient.mk _ (s * r) = 0 at h1
      have hdvd : PowerSeries.C ϖ ^ e i ∣ s * r :=
        Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp h1)
      have hcop : ∀ (d : ℕ) (r : 𝒪⟦X⟧), PowerSeries.C ϖ ^ d ∣ s * r →
          PowerSeries.C ϖ ^ d ∣ r := fun d ↦ by
        induction d with
        | zero => intro _ _; exact one_dvd _
        | succ d ih =>
          intro r hsr
          have hC := (weierPrep_prime_classification hϖ).1
          have h1dvd : PowerSeries.C ϖ ∣ s * r :=
            (dvd_pow_self _ (Nat.succ_ne_zero d)).trans hsr
          rcases hC.dvd_or_dvd h1dvd with hCs | ⟨r', rfl⟩
          · obtain ⟨c, hc⟩ := hCs
            rcases hs_prime.irreducible.isUnit_or_isUnit hc with hu | hu
            · exact absurd hu hC.not_isUnit
            · refine False.elim (hs_nzd_C i ⟨(hu.unit⁻¹ : 𝒪⟦X⟧ˣ), ?_⟩)
              calc PowerSeries.C ϖ = PowerSeries.C ϖ * (c * (hu.unit⁻¹ : 𝒪⟦X⟧ˣ)) := by
                    rw [IsUnit.mul_val_inv hu, mul_one]
                _ = s * (hu.unit⁻¹ : 𝒪⟦X⟧ˣ) := by rw [← mul_assoc, ← hc]
          · rw [pow_succ'] at hsr
            rw [mul_left_comm] at hsr
            obtain ⟨q, hq⟩ := ih r' ((mul_dvd_mul_iff_left hC.ne_zero).mp hsr)
            exact ⟨q, by rw [pow_succ', mul_assoc, ← hq]⟩
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton.mpr (hcop (e i) r hdvd))
    · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((ψ x).2 j)
      have h1 : s • (ψ x).2 j = 0 := congr_fun (congr_arg Prod.snd hE) j
      change (ψ x).2 j = 0
      rw [← hr] at h1 ⊢
      change Ideal.Quotient.mk _ (s * r) = 0 at h1
      have hdvd : (P j : 𝒪⟦X⟧) ^ f j ∣ s * r :=
        Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp h1)
      have hPj := (weierPrep_prime_classification hϖ).2.1 (P j) (hP j).1 (hP j).2.1
      have hcop : ∀ (d : ℕ) (r : 𝒪⟦X⟧), (P j : 𝒪⟦X⟧) ^ d ∣ s * r →
          (P j : 𝒪⟦X⟧) ^ d ∣ r := fun d ↦ by
        induction d with
        | zero => intro _ _; exact one_dvd _
        | succ d ih =>
          intro r hsr
          have h1dvd : (P j : 𝒪⟦X⟧) ∣ s * r :=
            (dvd_pow_self _ (Nat.succ_ne_zero d)).trans hsr
          rcases hPj.dvd_or_dvd h1dvd with hPs | ⟨r', rfl⟩
          · obtain ⟨c, hc⟩ := hPs
            rcases hs_prime.irreducible.isUnit_or_isUnit hc with hu | hu
            · exact absurd hu hPj.not_isUnit
            · refine False.elim (hk_notP j ⟨hu.unit⁻¹, ?_⟩)
              change s * (hu.unit⁻¹ : 𝒪⟦X⟧ˣ) = (P j : 𝒪⟦X⟧)
              rw [hc, mul_assoc, IsUnit.mul_val_inv hu, mul_one]
          · rw [pow_succ'] at hsr
            rw [mul_left_comm] at hsr
            obtain ⟨q, hq⟩ := ih r' ((mul_dvd_mul_iff_left hPj.ne_zero).mp hsr)
            exact ⟨q, by rw [pow_succ', mul_assoc, ← hq]⟩
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton.mpr (hcop (f j) r hdvd))
  obtain ⟨n, _, π, _, hπ, _⟩ :=
    fittBase_exists_finPres_of_noetherian (R := 𝒪⟦X⟧) (M := M)
  let K : Submodule 𝒪⟦X⟧ (Fin n → 𝒪⟦X⟧) := LinearMap.ker π
  have hK_fg : K.FG := IsNoetherian.noetherian K
  let ev : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪 := weierPrepEvalAt (hpow_max k)
  have hker_ev : RingHom.ker ev.toRingHom = Ideal.span {s} := by
    have h1 := (weierPrep_evalAt_spec (hpow_max k)).2.2.2.2.1
    have hs_eq : PowerSeries.X - PowerSeries.C (ϖ ^ (k + 1)) = s := by simp [s, lin]
    exact h1.trans (congr_arg (fun x ↦ Ideal.span {x}) hs_eq)
  let evVec : (Fin n → 𝒪⟦X⟧) →ₗ[𝒪] (Fin n → 𝒪) :=
    { toFun := fun v i ↦ ev (v i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun r v ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [Algebra.smul_def, map_mul, AlgHom.commutes]; rfl }
  let Kbar : Submodule 𝒪 (Fin n → 𝒪) := Submodule.map evVec (K.restrictScalars 𝒪)
  obtain ⟨r, bK⟩ := Submodule.basisOfPid (Pi.basisFun 𝒪 (Fin n)) Kbar
  have hlift_b : ∀ j : Fin r, ∃ v, v ∈ K ∧ evVec v = (bK j).1 := fun j ↦ by
    obtain ⟨v, hvK, hveq⟩ := (bK j).2; exact ⟨v, hvK, hveq⟩
  choose vK hvK_mem hvK_ev using hlift_b
  let Ksub : Submodule 𝒪⟦X⟧ (Fin n → 𝒪⟦X⟧) := Submodule.span _ (Set.range vK)
  have hK_le : K ≤ Ksub := by
    have hle_sup : K ≤ Ksub ⊔ (Ideal.span {s}) • K := fun w hw ↦ by
      let y : Kbar := ⟨evVec w, ⟨w, hw, rfl⟩⟩
      let c : Fin r → 𝒪 := bK.equivFun y
      have hy : ∑ j, c j • (bK j).1 = evVec w := by
        have h := congr_arg Subtype.val (bK.sum_equivFun y)
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h
      let w₀ : Fin n → 𝒪⟦X⟧ := ∑ j, PowerSeries.C (c j) • vK j
      have hw₀_sub : w₀ ∈ Ksub := Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hw₀_K : w₀ ∈ K :=
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hvK_mem j)
      have hdiff_ker : ∀ i, s ∣ (w - w₀) i := fun i ↦ by
        rw [← Ideal.mem_span_singleton, ← hker_ev, RingHom.mem_ker]
        change evVec (w - w₀) i = 0
        rw [map_sub, Pi.sub_apply, sub_eq_zero]
        have hev₀ : evVec w₀ = ∑ j, c j • (bK j).1 := by
          simp only [w₀, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ funext fun a ↦ ?_
          simp only [evVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            map_mul, ← hvK_ev j]
          change weierPrepEvalAt (hpow_max k) (PowerSeries.C (c j)) * _ = _
          rw [weierPrep_evalAt_C]
        rw [hev₀, hy]
      choose q hq using hdiff_ker
      have hqK : q ∈ K := by
        rw [LinearMap.mem_ker]
        apply hs_inj_M
        rw [← map_smul]
        have hsq : s • q = w - w₀ := funext fun i ↦ (hq i).symm
        rw [hsq, map_sub, (LinearMap.mem_ker).mp hw, (LinearMap.mem_ker).mp hw₀_K, sub_self]
      have hdiff_mem : w - w₀ ∈ (Ideal.span {s}) • K := by
        rw [Submodule.ideal_span_singleton_smul]
        exact ⟨q, hqK, funext fun i ↦ (hq i).symm⟩
      have hre : w = w₀ + (w - w₀) := by abel
      rw [hre]; exact Submodule.add_mem_sup hw₀_sub hdiff_mem
    have hs_max : Ideal.span {s} ≤ Ring.jacobson 𝒪⟦X⟧ := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem]
      exact (IsLocalRing.mem_maximalIdeal s).mpr hs_prime.not_isUnit
    exact Submodule.le_of_le_smul_of_le_jacobson hK_fg hs_max hle_sup
  have hvK_li : LinearIndependent 𝒪⟦X⟧ vK := by
    let _ := Classical.decEq 𝒪⟦X⟧
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let S_nz : Finset (Fin r) := Finset.univ.filter fun j ↦ c j ≠ 0
    have hSnz_ne : S_nz.Nonempty := by
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let d : ℕ := (S_nz.image (fun j ↦ multiplicity s (c j))).min' (hSnz_ne.image _)
    obtain ⟨j₀, hj₀S, hj₀d⟩ : ∃ j₀ ∈ S_nz, multiplicity s (c j₀) = d := by
      have hm := Finset.min'_mem (S_nz.image (fun j ↦ multiplicity s (c j))) (hSnz_ne.image _)
      obtain ⟨j₀, hj₀, hEq⟩ := Finset.mem_image.mp hm
      exact ⟨j₀, hj₀, hEq⟩
    have hdvd_all : ∀ j : Fin r, s ^ d ∣ c j := fun j ↦ by
      by_cases hj : c j = 0
      · exact hj ▸ dvd_zero _
      · have hjS : j ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        have hle : d ≤ multiplicity s (c j) :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem (fun j ↦ multiplicity s (c j)) hjS)
        exact (pow_dvd_pow s hle).trans (pow_multiplicity_dvd s (c j))
    choose c' hc' using hdvd_all
    have hc'0 : ∑ j : Fin r, c' j • vK j = 0 := by
      have hmul : s ^ d • (∑ j : Fin r, c' j • vK j) = 0 := by
        rw [Finset.smul_sum]
        calc ∑ j : Fin r, s ^ d • (c' j • vK j) = ∑ j : Fin r, c j • vK j :=
              Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← hc' j]
          _ = 0 := hc
      exact funext fun i ↦ mul_left_cancel₀ (pow_ne_zero d hs_prime.ne_zero)
        (by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hmul i)
    have hev_rel : ∑ j : Fin r, ev (c' j) • (bK j).1 = 0 := by
      have h0 : evVec (∑ j : Fin r, c' j • vK j) = 0 := by rw [hc'0, map_zero]
      rw [← h0, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ funext fun a ↦ ?_
      rw [← hvK_ev j]
      simp only [evVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, map_mul]
    have hj₀_ev0 : ev (c' j₀) = 0 := by
      have hsum_sub : ∑ j : Fin r, ev (c' j) • bK j = 0 := Subtype.ext (by
        rw [Submodule.coe_sum]; simpa using hev_rel)
      exact (Fintype.linearIndependent_iff.mp bK.linearIndependent)
        (fun j ↦ ev (c' j)) hsum_sub j₀
    have hs_dvd_c' : s ∣ c' j₀ := by
      rw [← Ideal.mem_span_singleton, ← hker_ev, RingHom.mem_ker]; exact hj₀_ev0
    obtain ⟨w, hw⟩ := hs_dvd_c'
    have hfin := FiniteMultiplicity.of_prime_left hs_prime (Finset.mem_filter.mp hj₀S).2
    refine hfin.not_pow_dvd_of_multiplicity_lt (hj₀d ▸ Nat.lt_succ_self d) ⟨w, ?_⟩
    rw [hj₀d]
    calc c j₀ = s ^ d * (s * w) := by rw [hc' j₀, hw]
      _ = s ^ (d + 1) * w := by rw [pow_succ]; ring
  have hr_eq_n : r = n := by
    have hle : r ≤ n := by
      have hcard := bK.linearIndependent.fintype_card_le_finrank
      have hrank : Module.finrank 𝒪 Kbar ≤ n :=
        (Submodule.finrank_le Kbar).trans (by simp)
      simpa using hcard.trans hrank
    have hge : n ≤ r := by
      obtain ⟨a, ha_ne, ha_ann⟩ := lamBase_exists_nonzero_annihilator (𝒪 := 𝒪) hM
      let vK' : Fin r → K := fun j ↦ ⟨vK j, hvK_mem j⟩
      let bΛ : Module.Basis (Fin r) 𝒪⟦X⟧ K :=
        Module.Basis.mk
          (LinearIndependent.of_comp K.subtype
            (show LinearIndependent 𝒪⟦X⟧ (K.subtype ∘ vK') from hvK_li))
          (fun ⟨w, hw⟩ _ ↦ by
            have hmem : w ∈ Submodule.span 𝒪⟦X⟧ (Set.range vK) := hK_le hw
            rw [← Fintype.range_linearCombination] at hmem
            obtain ⟨u, hu⟩ := hmem
            have hEq : (⟨w, hw⟩ : K) = ∑ j : Fin r, u j • vK' j := Subtype.ext <| by
              rw [Submodule.coe_sum]
              exact hu.symm.trans (Fintype.linearCombination_apply 𝒪⟦X⟧ vK u)
            rw [hEq]
            exact Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      have haK : ∀ i : Fin n, a • (Pi.single i (1 : 𝒪⟦X⟧)) ∈ K := fun i ↦ by
        rw [LinearMap.mem_ker, map_smul, Module.mem_annihilator.mp ha_ann]
      let f_emb : Fin n → K := fun i ↦ ⟨a • Pi.single i 1, haK i⟩
      have hli_f : LinearIndependent 𝒪⟦X⟧ f_emb := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hi := congr_fun (congr_arg Subtype.val hc) i
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, f_emb, Submodule.coe_zero, Pi.zero_apply] at hi
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne (Ne.symm hji)])
          (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, mul_one] at hi
        exact mul_right_cancel₀ ha_ne (by simpa [mul_comm] using hi)
      have hcard := hli_f.fintype_card_le_finrank
      rw [Module.finrank_eq_card_basis bΛ] at hcard
      simpa using hcard
    exact le_antisymm hle hge
  subst hr_eq_n
  let A : Matrix (Fin r) (Fin r) 𝒪⟦X⟧ := Matrix.of fun i j ↦ vK j i
  have hkerA : LinearMap.range A.mulVecLin = LinearMap.ker π := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have hu : A.mulVecLin u = ∑ j : Fin r, u j • vK j := funext fun i ↦ by
        simp [A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hu]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hvK_mem j)
    · intro w hw
      have hw' : w ∈ Submodule.span 𝒪⟦X⟧ (Set.range vK) := hK_le hw
      rw [← Fintype.range_linearCombination] at hw'
      obtain ⟨u, hu⟩ := hw'
      refine ⟨u, funext fun i ↦ ?_⟩
      simpa [A, Matrix.mulVec, dotProduct, Fintype.linearCombination_apply,
        Finset.sum_apply, mul_comm] using congr_fun hu i
  have hfitt_princ : fittBaseFitt0 𝒪⟦X⟧ M = Ideal.span {A.det} := by
    rw [fittBase_fitt0_eq_minorIdeal π A hπ hkerA, fittBase_minorIdeal_square]
  let g : 𝒪⟦X⟧ := PowerSeries.C (ϖ ^ ∑ i, e i) * ∏ j, (P j : 𝒪⟦X⟧) ^ f j
  have hC_ne : PowerSeries.C (ϖ ^ ∑ i, e i) ≠ (0 : 𝒪⟦X⟧) := fun h0 ↦
    pow_ne_zero (∑ i, e i) hϖ.ne_zero (by
      have hc := congr_arg PowerSeries.constantCoeff h0; simpa using hc)
  have hg_ne : g ≠ 0 := mul_ne_zero hC_ne
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero _ fun h0 ↦ (hP j).1.monic.ne_zero (Polynomial.coe_eq_zero_iff.mp h0))
  have hloc := (lamTors_fitt0_le_charIdeal hM).1
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have hbot : fittBaseFitt0 𝒪⟦X⟧ M = ⊥ := by
      rw [hfitt_princ, h0, Ideal.span_singleton_zero]
    have hC := (weierPrep_prime_classification hϖ).1
    have _ : (Ideal.span {PowerSeries.C ϖ}).IsPrime :=
      (Ideal.span_singleton_prime hC.ne_zero).mpr hC
    let Lϖ := Localization.AtPrime (Ideal.span {PowerSeries.C ϖ})
    have h1 := hloc (Ideal.span {PowerSeries.C ϖ}) (lamBase_height_span_prime hC)
    rw [hbot, Ideal.map_bot, hchar, Ideal.map_span, Set.image_singleton] at h1
    have hg0 : algebraMap 𝒪⟦X⟧ Lϖ g = 0 := by
      have : algebraMap 𝒪⟦X⟧ Lϖ g ∈ (⊥ : Ideal _) := h1.symm ▸ Ideal.subset_span rfl
      simpa using this
    exact hg_ne (IsLocalization.injective Lϖ
      (Ideal.span {PowerSeries.C ϖ}).primeCompl_le_nonZeroDivisors (by simpa using hg0))
  refine le_antisymm (lamTors_fitt0_le_charIdeal hM).2 ?_
  rw [hchar, hfitt_princ, Ideal.span_singleton_le_span_singleton]
  refine lamTors_dvd_of_localized_span_le hdet_ne fun q hq ↦ ?_
  have _ : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have h1 := hloc (Ideal.span {q}) (lamBase_height_span_prime hq)
  rw [hfitt_princ, hchar, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton] at h1
  dsimp only; rw [h1]; exact Ideal.subset_span rfl

end StructureSection

/-! ### 3. Ground Realizations ($\mathbb{Z}_{11}\llbracket T \rrbracket$) and Sharpness Suite -/

/-- **Zero-Hypothesis Ground Realizations in $\mathbb{Z}_{11}\llbracket T \rrbracket$**:
explicit verification of characteristic ideals, Fitting ideals, and pseudo-nullity on concrete
$\mathbb{Z}_{11}\llbracket T \rrbracket$-modules. -/
theorem lamTors_ground_padic11 :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let M₁ := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11])}
    let M₂ := (ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11])}) ×
      (ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (11 : ℤ_[11])})
    let K := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X}
    (lamBaseCharIdeal (𝒪 := ℤ_[11]) M₁ = Ideal.span {PowerSeries.C (11 : ℤ_[11])} ∧
      fittBaseFitt0 ℤ_[11]⟦X⟧ M₁ = Ideal.span {PowerSeries.C (11 : ℤ_[11])} ∧
      ¬ lamBaseIsPseudoNull (𝒪 := ℤ_[11]) M₁) ∧
    (lamBaseCharIdeal (𝒪 := ℤ_[11]) M₂ =
      Ideal.span {PowerSeries.C (11 : ℤ_[11]) *
        (PowerSeries.X - PowerSeries.C (11 : ℤ_[11]))} ∧
      fittBaseFitt0 ℤ_[11]⟦X⟧ M₂ = lamBaseCharIdeal (𝒪 := ℤ_[11]) M₂) ∧
    (lamBaseIsPseudoNull (𝒪 := ℤ_[11]) K ∧ Finite K ∧
      lamBaseCharIdeal (𝒪 := ℤ_[11]) K = ⊤ ∧
      fittBaseFitt0 ℤ_[11]⟦X⟧ K =
        Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X}) := by
  intro _ M₁ M₂ K
  let C11 : ℤ_[11]⟦X⟧ := PowerSeries.C (11 : ℤ_[11])
  have h11 : Irreducible (11 : ℤ_[11]) := PadicInt.irreducible_p
  have hC11 : Prime C11 := (weierPrep_prime_classification h11).1
  have hX11_ne : PowerSeries.X - C11 ≠ (0 : ℤ_[11]⟦X⟧) := fun h0 ↦ by
    have := congr_arg PowerSeries.constantCoeff h0
    simp only [C11, map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub,
      map_zero, neg_eq_zero] at this
    exact h11.ne_zero this
  have hM1_char : lamBaseCharIdeal (𝒪 := ℤ_[11]) M₁ = Ideal.span {C11} :=
    lamBase_charIdeal_quot_span_singleton hC11.ne_zero
  have hM1_fitt : fittBaseFitt0 ℤ_[11]⟦X⟧ M₁ = Ideal.span {C11} :=
    fittBase_fitt0_quot_fg _ (IsNoetherian.noetherian _)
  have hM1_not_pn : ¬ lamBaseIsPseudoNull (𝒪 := ℤ_[11]) M₁ := fun hpn ↦ by
    have htop := lamBase_charIdeal_of_pseudoNull hpn
    rw [hM1_char] at htop; exact hC11.not_isUnit (Ideal.span_singleton_eq_top.mp htop)
  have htors1 : Module.IsTorsion ℤ_[11]⟦X⟧ M₁ := lamTors_isTorsion_quot_span hC11.ne_zero
  have htorsX : Module.IsTorsion ℤ_[11]⟦X⟧
      (ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.X - C11}) := lamTors_isTorsion_quot_span hX11_ne
  have hM2_char : lamBaseCharIdeal (𝒪 := ℤ_[11]) M₂ =
      Ideal.span {C11 * (PowerSeries.X - C11)} := by
    rw [lamBase_charIdeal_prod htors1 htorsX, hM1_char,
      lamBase_charIdeal_quot_span_singleton hX11_ne, Ideal.span_singleton_mul_span_singleton]
  have hM2_fitt : fittBaseFitt0 ℤ_[11]⟦X⟧ M₂ =
      lamBaseCharIdeal (𝒪 := ℤ_[11]) M₂ := by
    obtain ⟨n₁, m₁, π₁, A₁, hπ₁, hk₁⟩ :=
      fittBase_exists_finPres_of_noetherian (R := ℤ_[11]⟦X⟧) (M := M₁)
    obtain ⟨n₂, m₂, π₂, A₂, hπ₂, hk₂⟩ :=
      fittBase_exists_finPres_of_noetherian (R := ℤ_[11]⟦X⟧)
        (M := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.X - C11})
    rw [fittBase_fitt0_prod π₁ A₁ hπ₁ hk₁ π₂ A₂ hπ₂ hk₂, hM1_fitt,
      fittBase_fitt0_quot_fg _ (IsNoetherian.noetherian _),
      Ideal.span_singleton_mul_span_singleton, hM2_char]
  have hmax_eq : maximalIdeal ℤ_[11]⟦X⟧ = Ideal.span {C11, PowerSeries.X} :=
    (weierPrep_prime_classification h11).2.2.2
  have hK_pn : lamBaseIsPseudoNull (𝒪 := ℤ_[11]) K :=
    (lamBase_height_ge_two_iff (Module.annihilator ℤ_[11]⟦X⟧ K)).1.mpr ⟨1, fun r hr ↦ by
      rw [pow_one, hmax_eq] at hr; rw [Module.mem_annihilator]; intro q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mul_mem_right x _ hr)⟩
  have hK_fin : Finite K := by
    have _ : Finite (ResidueField ℤ_[11]) :=
      Finite.of_equiv (ZMod 11) PadicInt.residueField.symm.toEquiv
    exact ((lamBase_pseudoNull_tfae (𝒪 := ℤ_[11]) (M := K)).2.2.2.2 inferInstance).mp hK_pn
  exact ⟨⟨hM1_char, hM1_fitt, hM1_not_pn⟩, ⟨hM2_char, hM2_fitt⟩,
    ⟨hK_pn, hK_fin, lamBase_charIdeal_of_pseudoNull hK_pn,
      fittBase_fitt0_quot_fg _ (IsNoetherian.noetherian _)⟩⟩

/-- **Sharpness Suite (Pseudo-Null Obstruction to $\mathrm{Fitt}_{0} = \mathrm{char}$)**:
demonstrates in $\mathbb{Z}_{11}\llbracket T \rrbracket$ that:
1. the nonzero pseudo-null module $K = \Lambda / (11, T)$ has strict inclusion
   $\mathrm{Fitt}_{0}(K) < \mathrm{char}(K) = \top$,
2. the non-pseudo-null module $M = \Lambda/(T) \times \Lambda/(11, T)$ is pseudo-isomorphic to
   $\Lambda/(T)$ yet exhibits strict inclusion
   $\mathrm{Fitt}_{0}(M) = (T) \cdot (11, T) < (T) = \mathrm{char}(M)$,
3. removing the pseudo-null summand restores exact equality
   $\mathrm{Fitt}_{0}(\Lambda/(T)) = \mathrm{char}(\Lambda/(T)) = (T)$. -/
theorem lamTors_sharpness_suite :
    have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let K := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X}
    let N := ℤ_[11]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[11]⟦X⟧)}
    let M := N × K
    (fittBaseFitt0 ℤ_[11]⟦X⟧ K < lamBaseCharIdeal (𝒪 := ℤ_[11]) K) ∧
    (¬ lamBaseIsPseudoNull (𝒪 := ℤ_[11]) M ∧
      lamBaseIsPseudoIso (𝒪 := ℤ_[11]) (LinearMap.fst ℤ_[11]⟦X⟧ N K) ∧
      lamBaseCharIdeal (𝒪 := ℤ_[11]) M = Ideal.span {PowerSeries.X} ∧
      fittBaseFitt0 ℤ_[11]⟦X⟧ M < lamBaseCharIdeal (𝒪 := ℤ_[11]) M) ∧
    (fittBaseFitt0 ℤ_[11]⟦X⟧ N = lamBaseCharIdeal (𝒪 := ℤ_[11]) N) := by
  intro _ K N M
  have h11 : Irreducible (11 : ℤ_[11]) := PadicInt.irreducible_p
  have hmax_eq : maximalIdeal ℤ_[11]⟦X⟧ =
      Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X} :=
    (weierPrep_prime_classification h11).2.2.2
  have hK_pn : lamBaseIsPseudoNull (𝒪 := ℤ_[11]) K := lamTors_ground_padic11.2.2.1
  have hK_char : lamBaseCharIdeal (𝒪 := ℤ_[11]) K = ⊤ := lamTors_ground_padic11.2.2.2.2.1
  have hK_fitt : fittBaseFitt0 ℤ_[11]⟦X⟧ K = maximalIdeal ℤ_[11]⟦X⟧ := by
    rw [hmax_eq]; exact lamTors_ground_padic11.2.2.2.2.2
  have hK_lt : fittBaseFitt0 ℤ_[11]⟦X⟧ K < lamBaseCharIdeal (𝒪 := ℤ_[11]) K := by
    rw [hK_fitt, hK_char]
    exact lt_top_iff_ne_top.mpr (IsLocalRing.maximalIdeal.isMaximal ℤ_[11]⟦X⟧).ne_top
  have hN_char : lamBaseCharIdeal (𝒪 := ℤ_[11]) N = Ideal.span {PowerSeries.X} :=
    lamBase_charIdeal_quot_span_singleton PowerSeries.X_ne_zero
  have hN_fitt : fittBaseFitt0 ℤ_[11]⟦X⟧ N = Ideal.span {PowerSeries.X} :=
    fittBase_fitt0_quot_fg _ (IsNoetherian.noetherian _)
  have hfst_pi : lamBaseIsPseudoIso (𝒪 := ℤ_[11]) (LinearMap.fst ℤ_[11]⟦X⟧ N K) := by
    refine ⟨?_, ?_⟩
    · let eKer : LinearMap.ker (LinearMap.fst ℤ_[11]⟦X⟧ N K) ≃ₗ[ℤ_[11]⟦X⟧] K :=
        { toFun := fun x ↦ x.1.2, invFun := fun k ↦ ⟨(0, k), rfl⟩
          left_inv := fun ⟨⟨_, _⟩, hn⟩ ↦ Subtype.ext (Prod.ext hn.symm rfl)
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hann : Module.annihilator ℤ_[11]⟦X⟧
          (LinearMap.ker (LinearMap.fst ℤ_[11]⟦X⟧ N K)) =
            Module.annihilator ℤ_[11]⟦X⟧ K := by
        ext r; simp only [Module.mem_annihilator]
        exact ⟨fun h k ↦ by simpa [eKer] using congr_arg eKer (h (eKer.symm k)),
          fun h x ↦ eKer.injective (by rw [map_smul, map_zero]; exact h (eKer x))⟩
      have hK_pow := (lamBase_pseudoNull_tfae (𝒪 := ℤ_[11]) (M := K)).1.mp hK_pn
      exact (lamBase_pseudoNull_tfae (𝒪 := ℤ_[11])).1.mpr (hann ▸ hK_pow)
    · have _ : Subsingleton (N ⧸ LinearMap.range (LinearMap.fst ℤ_[11]⟦X⟧ N K)) := by
        rw [LinearMap.range_eq_top.mpr LinearMap.fst_surjective]; infer_instance
      exact lamBase_isPseudoNull_of_subsingleton _
  have hM_char : lamBaseCharIdeal (𝒪 := ℤ_[11]) M = Ideal.span {PowerSeries.X} :=
    (lamBase_charIdeal_of_pseudoIso hfst_pi).trans hN_char
  have hM_not_pn : ¬ lamBaseIsPseudoNull (𝒪 := ℤ_[11]) M := fun hpn ↦ by
    have htop := lamBase_charIdeal_of_pseudoNull hpn
    rw [hM_char] at htop; exact PowerSeries.prime_X.not_isUnit (Ideal.span_singleton_eq_top.mp htop)
  have hM_fitt : fittBaseFitt0 ℤ_[11]⟦X⟧ M =
      Ideal.span {PowerSeries.X} * maximalIdeal ℤ_[11]⟦X⟧ := by
    obtain ⟨_, _, π₁, A₁, hπ₁, hk₁⟩ :=
      fittBase_exists_finPres_of_noetherian (R := ℤ_[11]⟦X⟧) (M := N)
    obtain ⟨_, _, π₂, A₂, hπ₂, hk₂⟩ :=
      fittBase_exists_finPres_of_noetherian (R := ℤ_[11]⟦X⟧) (M := K)
    rw [fittBase_fitt0_prod π₁ A₁ hπ₁ hk₁ π₂ A₂ hπ₂ hk₂, hN_fitt, hK_fitt]
  have hM_lt : fittBaseFitt0 ℤ_[11]⟦X⟧ M < lamBaseCharIdeal (𝒪 := ℤ_[11]) M := by
    rw [hM_fitt, hM_char]
    refine lt_of_le_of_ne Ideal.mul_le_left fun heq ↦ ?_
    have hXmem : PowerSeries.X ∈ Ideal.span {PowerSeries.X} * maximalIdeal ℤ_[11]⟦X⟧ :=
      heq.symm ▸ Ideal.subset_span rfl
    rw [← smul_eq_mul, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hXmem
    obtain ⟨y, hy, hXy⟩ := hXmem
    have hy1 : y = 1 := mul_left_cancel₀ PowerSeries.X_ne_zero (by rw [mul_one]; exact hXy)
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[11]⟦X⟧).ne_top
      ((Ideal.eq_top_iff_one _).mpr (hy1 ▸ hy))
  exact ⟨hK_lt, ⟨hM_not_pn, hfst_pi, hM_char, hM_lt⟩, hN_fitt.trans hN_char.symm⟩

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
