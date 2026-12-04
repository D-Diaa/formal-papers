module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Relrank
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Tower
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Kummer.Capelli

/-!
# Cyclic Quotients and Capelli Irreducibility for Radical Extensions

This module develops unit-subgroup relative-index infrastructure, general degree upper bounds,
and the cyclic `p`-group / Capelli-norm irreducibility criterion used in Kneser's theorem.

## Main declarations

* `PaperLib.IntermediateField.finiteDimensional_adjoin_radical`: `K(G) / K` is finite-dimensional
  whenever `[G Kˣ : Kˣ]` is finite.
* `PaperLib.IntermediateField.finrank_adjoin_radical_le`: general degree upper bound
  `[K(G) : K] ≤ [G Kˣ : Kˣ]` whenever `[G Kˣ : Kˣ]` is finite.
* `PaperLib.IntermediateField.isCyclic_of_pow_prime_pow_of_card_quotient_eq_prime`: a finite
  abelian `p`-group `Q` with `|Q / Q^p| = p` is cyclic.
* `PaperLib.IntermediateField.irreducible_pow_sub_C_of_relIndex_eq_prime`: Kneser's
  cyclic-quotient irreducibility criterion for `X ^ (p ^ r) - b` over the `ordProj[p] n`-th
  power subfield.

## Source correspondence

* M. Kneser, *Lineare Abhängigkeit von Wurzeln*, Acta Arithmetica 26 (1975), 307–308.
-/

public section

open Polynomial Module
open scoped IntermediateField

namespace PaperLib

namespace IntermediateField

section UnitSubgroupHelpers

/-- Membership of `u : Eˣ` in `(Units.map (algebraMap F E)).range` is equivalent to
`(u : E) ∈ Set.range (algebraMap F E)`. -/
lemma mem_unitsRange_iff {F E : Type*} [Field F] [Field E] [Algebra F E] {u : Eˣ} :
    u ∈ (Units.map (algebraMap F E : F →* E)).range ↔ (u : E) ∈ Set.range (algebraMap F E) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact u.ne_zero hc.symm
    exact ⟨Units.mk0 c hc0, Units.ext hc⟩

/-- Monotonicity of `(Units.map (algebraMap F Kbar)).range` with respect to field inclusion. -/
lemma unitsRange_le_of_le {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {F₁ F₂ : IntermediateField K Kbar} (h : F₁ ≤ F₂) :
    (Units.map (algebraMap F₁ Kbar : F₁ →* Kbar)).range ≤
      (Units.map (algebraMap F₂ Kbar : F₂ →* Kbar)).range := by
  intro u hu
  rw [mem_unitsRange_iff] at hu ⊢
  obtain ⟨x, hx⟩ := hu
  exact ⟨⟨x.1, h x.2⟩, hx⟩

/-- Every coset in `(G ⊔ H) ⧸ H.subgroupOf (G ⊔ H)` is represented by an element of `G`. -/
lemma exists_rep_quotient_sup {E : Type*} [CommGroup E] (G H : Subgroup E)
    (q : (G ⊔ H : Subgroup E) ⧸ H.subgroupOf (G ⊔ H)) :
    ∃ g : E, ∃ hg : g ∈ G, QuotientGroup.mk ⟨g, le_sup_left (b := H) hg⟩ = q := by
  induction q using QuotientGroup.induction_on with | H x =>
  have hx : (x : E) ∈ G ⊔ H := x.2
  rw [Subgroup.mem_sup] at hx
  obtain ⟨g, hg, k, hk, hgk⟩ := hx
  refine ⟨g, hg, QuotientGroup.eq.2 ?_⟩
  change (g⁻¹ * (x : E)) ∈ H
  rw [← hgk, inv_mul_cancel_left]
  exact hk

/-- Surjective homomorphism `φ : G →* Q` from a subgroup `G : Subgroup E` with
`φ.ker = H.subgroupOf G` induces `Nat.card Q = H.relIndex G`. -/
lemma card_eq_relIndex_of_surjective {E Q : Type*} [CommGroup E] [Group Q]
    (G H : Subgroup E) (φ : G →* Q) (hsurj : Function.Surjective φ)
    (hker : φ.ker = H.subgroupOf G) : Nat.card Q = H.relIndex G := by
  have e := (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  exact (Nat.card_congr e.toEquiv).symm

private lemma card_quotient_ker_eq_of_surjective {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) (hsurj : Function.Surjective φ) : Nat.card (G ⧸ φ.ker) = Nat.card Q :=
  Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv

/-- In a commutative group, `[G ⊔ H : H] = [G : G ⊓ H]`. -/
lemma relIndex_sup_eq_relIndex_inf {E : Type*} [CommGroup E] (G H : Subgroup E) :
    H.relIndex (G ⊔ H) = (G ⊓ H).relIndex G := by
  have e₁ := QuotientGroup.quotientInfEquivProdNormalQuotient G H
  have hsub : H.subgroupOf G = (G ⊓ H).subgroupOf G := by
    ext x
    simp [Subgroup.mem_subgroupOf]
  have e₂ := QuotientGroup.quotientMulEquivOfEq hsub
  exact Nat.card_congr (e₁.symm.trans e₂).toEquiv

/-- Enlarging `H₁` to `H₂` preserves finiteness of `[G ⊔ H : H]`. -/
lemma isFiniteRelIndex_sup_of_le_right {E : Type*} [CommGroup E] (G H₁ H₂ : Subgroup E)
    (h : H₁ ≤ H₂) [H₁.IsFiniteRelIndex (G ⊔ H₁)] : H₂.IsFiniteRelIndex (G ⊔ H₂) := by
  have hle : (G ⊔ H₁ : Subgroup E) ≤ G ⊔ H₂ := sup_le_sup_left h G
  have hsub : H₁.subgroupOf (G ⊔ H₁) ≤ (H₂.subgroupOf (G ⊔ H₂)).comap (Subgroup.inclusion hle) :=
    fun _ hx ↦ h hx
  let φ : (G ⊔ H₁ : Subgroup E) ⧸ H₁.subgroupOf (G ⊔ H₁) →*
      (G ⊔ H₂ : Subgroup E) ⧸ H₂.subgroupOf (G ⊔ H₂) :=
    QuotientGroup.map _ _ (Subgroup.inclusion hle) hsub
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨g, hg, rfl⟩ := exists_rep_quotient_sup G H₂ q
    exact ⟨QuotientGroup.mk ⟨g, le_sup_left (b := H₁) hg⟩, rfl⟩
  have hfin1 : Finite ((G ⊔ H₁ : Subgroup E) ⧸ H₁.subgroupOf (G ⊔ H₁)) :=
    Nat.finite_of_card_ne_zero Subgroup.IsFiniteRelIndex.relIndex_ne_zero
  have hfin2 : Finite ((G ⊔ H₂ : Subgroup E) ⧸ H₂.subgroupOf (G ⊔ H₂)) :=
    Finite.of_surjective φ hsurj
  exact ⟨Nat.card_pos.ne'⟩

private lemma relIndex_quotientMap_injective {E : Type*} [CommGroup E] {H G₁ G₂ : Subgroup E}
    (h : G₁ ≤ G₂) : Function.Injective (QuotientGroup.map (H.subgroupOf G₁) (H.subgroupOf G₂)
      (Subgroup.inclusion h) (fun _ hx ↦ hx)) := by
  intro a b hab
  induction a using QuotientGroup.induction_on with | H xa =>
  induction b using QuotientGroup.induction_on with | H xb =>
  change (QuotientGroup.mk ⟨xa.1, h xa.2⟩ : G₂ ⧸ H.subgroupOf G₂) =
    QuotientGroup.mk ⟨xb.1, h xb.2⟩ at hab
  have hab' := QuotientGroup.eq.1 hab
  exact QuotientGroup.eq.2 hab'

/-- Passing to a subgroup `G₁ ≤ G₂` preserves finiteness of `[G : H]`. -/
lemma isFiniteRelIndex_of_le_left {E : Type*} [CommGroup E] {H G₁ G₂ : Subgroup E}
    (h : G₁ ≤ G₂) [H.IsFiniteRelIndex G₂] : H.IsFiniteRelIndex G₁ := by
  have hfin : Finite (G₂ ⧸ H.subgroupOf G₂) :=
    Nat.finite_of_card_ne_zero Subgroup.IsFiniteRelIndex.relIndex_ne_zero
  have hfin1 : Finite (G₁ ⧸ H.subgroupOf G₁) :=
    Finite.of_injective _ (relIndex_quotientMap_injective (H := H) h)
  exact ⟨Nat.card_pos.ne'⟩

/-- Passing to a subgroup `G₁ ≤ G₂` gives `[G₁ : H] ≤ [G₂ : H]` when `[G₂ : H]` is finite. -/
lemma relIndex_le_of_le_left {E : Type*} [CommGroup E] {H G₁ G₂ : Subgroup E}
    (h : G₁ ≤ G₂) [H.IsFiniteRelIndex G₂] : H.relIndex G₁ ≤ H.relIndex G₂ := by
  have hfin2 : Finite (G₂ ⧸ H.subgroupOf G₂) :=
    Nat.finite_of_card_ne_zero Subgroup.IsFiniteRelIndex.relIndex_ne_zero
  have hfin1 : Finite (G₁ ⧸ H.subgroupOf G₁) :=
    Finite.of_injective _ (relIndex_quotientMap_injective (H := H) h)
  let : Fintype (G₁ ⧸ H.subgroupOf G₁) := Fintype.ofFinite _
  let : Fintype (G₂ ⧸ H.subgroupOf G₂) := Fintype.ofFinite _
  change Nat.card (G₁ ⧸ H.subgroupOf G₁) ≤ Nat.card (G₂ ⧸ H.subgroupOf G₂)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ (relIndex_quotientMap_injective (H := H) h)

/-- If `H ≤ G₁ ≤ G₂` with `[G₂ : H]` finite and `[G₁ : H] = [G₂ : H]`, then `G₁ = G₂`. -/
lemma eq_of_le_of_relIndex_eq {E : Type*} [CommGroup E] {H G₁ G₂ : Subgroup E}
    (hHG₁ : H ≤ G₁) (hG₁G₂ : G₁ ≤ G₂) [H.IsFiniteRelIndex G₂]
    (hidx : H.relIndex G₁ = H.relIndex G₂) : G₁ = G₂ := by
  apply le_antisymm hG₁G₂
  let φ := QuotientGroup.map (H.subgroupOf G₁) (H.subgroupOf G₂)
    (Subgroup.inclusion hG₁G₂) (fun _ hx ↦ hx)
  have hinj : Function.Injective φ := relIndex_quotientMap_injective (H := H) hG₁G₂
  have hfin2 : Finite (G₂ ⧸ H.subgroupOf G₂) :=
    Nat.finite_of_card_ne_zero Subgroup.IsFiniteRelIndex.relIndex_ne_zero
  have hfin1 : Finite (G₁ ⧸ H.subgroupOf G₁) := Finite.of_injective φ hinj
  let : Fintype (G₁ ⧸ H.subgroupOf G₁) := Fintype.ofFinite _
  let : Fintype (G₂ ⧸ H.subgroupOf G₂) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (G₁ ⧸ H.subgroupOf G₁) = Fintype.card (G₂ ⧸ H.subgroupOf G₂) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hidx
  have hsurj : Function.Surjective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard_eq⟩ |>.2
  intro x hx
  obtain ⟨q, hq⟩ := hsurj (QuotientGroup.mk ⟨x, hx⟩)
  induction q using QuotientGroup.induction_on with | H y =>
  change (QuotientGroup.mk ⟨y.1, hG₁G₂ y.2⟩ : G₂ ⧸ H.subgroupOf G₂) =
    QuotientGroup.mk ⟨x, hx⟩ at hq
  have hyx := QuotientGroup.eq.1 hq
  change (y : E)⁻¹ * x ∈ H at hyx
  have hx_eq : x = (y : E) * ((y : E)⁻¹ * x) := by group
  rw [hx_eq]
  exact G₁.mul_mem y.2 (hHG₁ hyx)

/-- Adjoining `g` with `g ∉ H` and `g ^ p ∈ H` (`p` prime) produces a relative index of `p`. -/
lemma relIndex_prime_of_adjoin_zpowers {E : Type*} [CommGroup E] (H : Subgroup E)
    {g : E} {p : ℕ} (hp : p.Prime) (hgH : g ∉ H) (hgpH : g ^ p ∈ H) :
    H.relIndex (H ⊔ Subgroup.zpowers g) = p := by
  let Q := (H ⊔ Subgroup.zpowers g : Subgroup E) ⧸ H.subgroupOf (H ⊔ Subgroup.zpowers g)
  let q : Q := QuotientGroup.mk ⟨g, le_sup_right (a := H) (Subgroup.mem_zpowers g)⟩
  have hq1 : q ≠ 1 := by
    intro h
    exact hgH ((QuotientGroup.eq_one_iff
      (⟨g, le_sup_right (a := H) (Subgroup.mem_zpowers g)⟩ :
        ↥(H ⊔ Subgroup.zpowers g))).1 h)
  have hqp : q ^ p = 1 := by
    change (QuotientGroup.mk ⟨g ^ p,
      le_sup_right (a := H) ((Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers g) p)⟩ : Q) = 1
    exact (QuotientGroup.eq_one_iff
      (⟨g ^ p, le_sup_right (a := H) ((Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers g) p)⟩ :
        ↥(H ⊔ Subgroup.zpowers g))).2 hgpH
  have hord : orderOf q = p :=
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hqp)).resolve_left
      (fun h ↦ hq1 (orderOf_eq_one_iff.1 h))
  have htop : Subgroup.zpowers q = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro y
    induction y using QuotientGroup.induction_on with | H x =>
    have hx : (x : E) ∈ H ⊔ Subgroup.zpowers g := x.2
    rw [Subgroup.mem_sup] at hx
    obtain ⟨h, hh, z, hz, hhz⟩ := hx
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨t, QuotientGroup.eq.2 ?_⟩
    change (g ^ t)⁻¹ * (x : E) ∈ H
    have heq : (g ^ t)⁻¹ * (x : E) = h := by rw [← hhz, mul_comm h (g ^ t), inv_mul_cancel_left]
    rw [heq]
    exact hh
  have hcard : Nat.card Q = Nat.card (Subgroup.zpowers q) := by
    rw [htop]
    exact Nat.card_congr (Equiv.Set.univ Q).symm
  rw [← hord, ← Nat.card_zpowers, ← hcard]
  rfl

private lemma bot_unitsRange_eq {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] :
    (Units.map (algebraMap (⊥ : IntermediateField K Kbar) Kbar :
      (⊥ : IntermediateField K Kbar) →* Kbar)).range =
      (Units.map (algebraMap K Kbar : K →* Kbar)).range := by
  ext u
  simp only [mem_unitsRange_iff]
  constructor
  · rintro ⟨⟨_, c, rfl⟩, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨⟨algebraMap K Kbar c, IntermediateField.algebraMap_mem ⊥ c⟩, hc⟩

end UnitSubgroupHelpers

section UpperBound

private noncomputable def adjoinEquivExtendScalars {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] (F : IntermediateField K Kbar) (S : Set Kbar) :
    IntermediateField.adjoin F S ≃ₐ[F]
      IntermediateField.extendScalars (le_sup_left : F ≤ F ⊔ IntermediateField.adjoin K S) :=
  AlgEquiv.ofBijective
    { toFun := fun x ↦ ⟨x.1, by
        have hx : x.1 ∈ (IntermediateField.adjoin F S).restrictScalars K := x.2
        rw [IntermediateField.restrictScalars_adjoin_eq_sup] at hx
        exact hx⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
    ⟨fun _ _ hxy ↦ Subtype.ext
      (congrArg (fun z : IntermediateField.extendScalars
        (le_sup_left : F ≤ F ⊔ IntermediateField.adjoin K S) ↦ (z : Kbar)) hxy), fun y ↦ by
      have hy : (y : Kbar) ∈ IntermediateField.adjoin F S := by
        have hy' : (y : Kbar) ∈ (IntermediateField.adjoin F S).restrictScalars K := by
          rw [IntermediateField.restrictScalars_adjoin_eq_sup]
          exact y.2
        exact hy'
      exact ⟨⟨y.1, hy⟩, rfl⟩⟩

/-- Relative degree `[F(S) : F]` expressed as `Module.finrank F (IntermediateField.adjoin F S)`. -/
lemma relfinrank_sup_adjoin_eq_finrank {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] (F : IntermediateField K Kbar) (S : Set Kbar) :
    F.relfinrank (F ⊔ IntermediateField.adjoin K S) =
      Module.finrank F (IntermediateField.adjoin F S) := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le le_sup_left]
  exact (adjoinEquivExtendScalars F S).toLinearEquiv.finrank_eq.symm

private lemma relfinrank_adjoin_radical_le_aux {K Kbar : Type*} [Field K] [Field Kbar]
    [Algebra K Kbar] (r : ℕ) : ∀ (F : IntermediateField K Kbar) (G : Subgroup Kbarˣ),
      (Units.map (algebraMap F Kbar : F →* Kbar)).range.relIndex
        (G ⊔ (Units.map (algebraMap F Kbar : F →* Kbar)).range) = r →
      0 < r →
      0 < F.relfinrank (F ⊔ IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) ∧
        F.relfinrank (F ⊔ IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) ≤ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro F G hr hrpos
    set Funits := (Units.map (algebraMap F Kbar : F →* Kbar)).range
    by_cases hG : G ≤ Funits
    · have hadj : IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)) ≤ F := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨g, hg, rfl⟩
        obtain ⟨c, hc⟩ := hG hg
        have hc' : (g : Kbar) = (c : F) := by
          simpa using (congrArg (fun u : Kbarˣ ↦ (u : Kbar)) hc).symm
        rw [hc']
        exact c.1.2
      rw [sup_of_le_left hadj, IntermediateField.relfinrank_self]
      exact ⟨Nat.one_pos, hrpos⟩
    · obtain ⟨g, hgG, hgF⟩ := IsConcreteLE.not_le_iff_exists.1 hG
      let Q := (G ⊔ Funits : Subgroup Kbarˣ) ⧸ Funits.subgroupOf (G ⊔ Funits)
      have hcardQ : Nat.card Q = r := hr
      have hfinQ : Finite Q := Nat.finite_of_card_ne_zero (hcardQ ▸ hrpos.ne')
      let q : Q := QuotientGroup.mk ⟨g, le_sup_left (b := Funits) hgG⟩
      have hq1 : q ≠ 1 := by
        intro h
        exact hgF ((QuotientGroup.eq_one_iff
          (⟨g, le_sup_left (b := Funits) hgG⟩ : ↥(G ⊔ Funits))).1 h)
      set d : ℕ := orderOf q
      have hd1 : 1 < d := Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨(orderOf_pos q).ne',
        fun h ↦ hq1 (orderOf_eq_one_iff.1 h)⟩
      have hd_pos : 0 < d := by omega
      have hgd : g ^ d ∈ Funits := by
        have hqd : q ^ d = 1 := pow_orderOf_eq_one q
        change (QuotientGroup.mk ⟨g ^ d, le_sup_left (b := Funits) (G.pow_mem hgG d)⟩ : Q) = 1
          at hqd
        exact (QuotientGroup.eq_one_iff
          (⟨g ^ d, le_sup_left (b := Funits) (G.pow_mem hgG d)⟩ : ↥(G ⊔ Funits))).1 hqd
      obtain ⟨a, ha⟩ := hgd
      have hroot : Polynomial.aeval (g : Kbar) ((X : F[X]) ^ d - C (a : F)) = 0 := by
        rw [map_sub, map_pow, aeval_X, aeval_C]
        have ha' : algebraMap F Kbar (a : F) = (g : Kbar) ^ d := by
          simpa using congrArg (fun u : Kbarˣ ↦ (u : Kbar)) ha
        rw [ha', sub_self]
      have hmon : ((X : F[X]) ^ d - C (a : F)).Monic := monic_X_pow_sub_C (a : F) hd_pos.ne'
      have hint : IsIntegral F (g : Kbar) := ⟨_, hmon, hroot⟩
      have hfd_g : FiniteDimensional F F⟮(g : Kbar)⟯ :=
        IntermediateField.adjoin.finiteDimensional hint
      have hdeg_g : Module.finrank F F⟮(g : Kbar)⟯ ≤ d := by
        rw [IntermediateField.adjoin.finrank hint]
        calc (minpoly F (g : Kbar)).natDegree
            ≤ ((X : F[X]) ^ d - C (a : F)).natDegree :=
              Polynomial.natDegree_le_of_dvd (minpoly.dvd F (g : Kbar) hroot) hmon.ne_zero
          _ = d := natDegree_X_pow_sub_C (R := F) (n := d) (a : F)
      let F' : IntermediateField K Kbar := F ⊔ IntermediateField.adjoin K {(g : Kbar)}
      have hFF' : F ≤ F' := le_sup_left
      let F'units := (Units.map (algebraMap F' Kbar : F' →* Kbar)).range
      have hgF' : g ∈ F'units := by
        rw [mem_unitsRange_iff]
        exact ⟨⟨(g : Kbar),
          le_sup_right (a := F) (IntermediateField.mem_adjoin_simple_self K _)⟩, rfl⟩
      have hFF'units : Funits ≤ F'units := unitsRange_le_of_le hFF'
      have hle_sup : (G ⊔ Funits : Subgroup Kbarˣ) ≤ G ⊔ F'units := sup_le_sup_left hFF'units G
      have hsub : Funits.subgroupOf (G ⊔ Funits) ≤
          (F'units.subgroupOf (G ⊔ F'units)).comap (Subgroup.inclusion hle_sup) :=
        fun _ hx ↦ hFF'units hx
      let φ : Q →* (G ⊔ F'units : Subgroup Kbarˣ) ⧸ F'units.subgroupOf (G ⊔ F'units) :=
        QuotientGroup.map _ _ (Subgroup.inclusion hle_sup) hsub
      have hsurj : Function.Surjective φ := by
        intro y
        obtain ⟨g₁, hg₁, rfl⟩ := exists_rep_quotient_sup G F'units y
        exact ⟨QuotientGroup.mk ⟨g₁, le_sup_left (b := Funits) hg₁⟩, rfl⟩
      have hker : Subgroup.zpowers q ≤ φ.ker := by
        rw [Subgroup.zpowers_le]
        change (QuotientGroup.mk ⟨g, le_sup_right (a := G) hgF'⟩ :
          (G ⊔ F'units : Subgroup Kbarˣ) ⧸ F'units.subgroupOf (G ⊔ F'units)) = 1
        exact (QuotientGroup.eq_one_iff _).2 hgF'
      have hd_ker : d ∣ Nat.card φ.ker := by
        have h1 : Nat.card (Subgroup.zpowers q) = d := Nat.card_zpowers q
        rw [← h1]
        exact Subgroup.card_dvd_of_le hker
      have hcard_mul : Nat.card φ.ker * F'units.relIndex (G ⊔ F'units) = r := by
        have h := Subgroup.card_mul_index φ.ker
        rw [Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, hcardQ] at h
        exact h
      obtain ⟨m, hm⟩ := hd_ker
      have hm_pos : 0 < m := by
        rw [hm, mul_assoc] at hcard_mul
        exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hcard_mul; omega
      set r' := F'units.relIndex (G ⊔ F'units)
      have hr'_eq : m * r' = r / d := by
        refine Nat.eq_div_of_mul_eq_right hd_pos.ne' ?_
        rw [← hcard_mul, hm, mul_assoc, mul_comm d]
      have hr'_pos : 0 < r' := by
        by_contra h0
        simp only [not_lt, Nat.le_zero] at h0
        rw [h0, mul_zero] at hcard_mul
        omega
      have hr'_lt : r' < r := by
        have h1 : r' ≤ m * r' := Nat.le_mul_of_pos_left r' hm_pos
        rw [hr'_eq] at h1
        exact lt_of_le_of_lt h1 (Nat.div_lt_self hrpos hd1)
      obtain ⟨hpos_F'G, hfin_F'G⟩ := ih r' hr'_lt F' G rfl hr'_pos
      have hle_g : K⟮(g : Kbar)⟯ ≤ IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)) :=
        IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin K _ ⟨g, hgG, rfl⟩)
      have hF'G_eq : F' ⊔ IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)) =
          F ⊔ IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)) := by
        dsimp [F']
        rw [sup_assoc, sup_eq_right.2 hle_g]
      have hF'_le : F' ≤ F ⊔ IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)) := by
        rw [← hF'G_eq]
        exact le_sup_left
      have hrel_FF' : F.relfinrank F' = Module.finrank F F⟮(g : Kbar)⟯ :=
        relfinrank_sup_adjoin_eq_finrank F {(g : Kbar)}
      have hpos_FF' : 0 < F.relfinrank F' := by rw [hrel_FF']; exact Module.finrank_pos
      have hdeg_FF' : F.relfinrank F' ≤ d := hrel_FF' ▸ hdeg_g
      rw [hF'G_eq] at hpos_F'G hfin_F'G
      rw [← IntermediateField.relfinrank_mul_relfinrank hFF' hF'_le]
      refine ⟨Nat.mul_pos hpos_FF' hpos_F'G, ?_⟩
      calc F.relfinrank F' * F'.relfinrank (F ⊔ IntermediateField.adjoin K (Units.val '' ↑G))
          ≤ d * r' := Nat.mul_le_mul hdeg_FF' hfin_F'G
        _ ≤ d * (r / d) :=
            Nat.mul_le_mul_left d (by rw [← hr'_eq]; exact Nat.le_mul_of_pos_left r' hm_pos)
        _ ≤ r := Nat.mul_div_le r d

/-- General degree upper bound for radical extensions: `[K(G) : K] ≤ [G Kˣ : Kˣ]` whenever `Kˣ`
has finite relative index in `G Kˣ`. -/
theorem finrank_adjoin_radical_le {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ)
    [(Units.map (algebraMap K Kbar : K →* Kbar)).range.IsFiniteRelIndex
      (G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range)] :
    Module.finrank K (IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) ≤
      (Units.map (algebraMap K Kbar : K →* Kbar)).range.relIndex
        (G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range) := by
  let Bunits := (Units.map (algebraMap (⊥ : IntermediateField K Kbar) Kbar :
    (⊥ : IntermediateField K Kbar) →* Kbar)).range
  have hBK : Bunits = (Units.map (algebraMap K Kbar : K →* Kbar)).range := bot_unitsRange_eq
  have hrpos : 0 < Bunits.relIndex (G ⊔ Bunits) := by rw [hBK]; exact Subgroup.relIndex_pos
  obtain ⟨_, hle⟩ :=
    relfinrank_adjoin_radical_le_aux (Bunits.relIndex (G ⊔ Bunits)) ⊥ G rfl hrpos
  rw [bot_sup_eq, IntermediateField.relfinrank_bot_left] at hle
  rw [← hBK]
  exact hle

/-- For any field extension `Kbar / K` and subgroup `G ≤ Kbarˣ` such that `Kˣ` has finite relative
index in `G Kˣ`, the radical extension `K(G) / K` is finite-dimensional. -/
theorem finiteDimensional_adjoin_radical {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ)
    [(Units.map (algebraMap K Kbar : K →* Kbar)).range.IsFiniteRelIndex
      (G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range)] :
    FiniteDimensional K (IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) := by
  let Bunits := (Units.map (algebraMap (⊥ : IntermediateField K Kbar) Kbar :
    (⊥ : IntermediateField K Kbar) →* Kbar)).range
  have hBK : Bunits = (Units.map (algebraMap K Kbar : K →* Kbar)).range := bot_unitsRange_eq
  have hrpos : 0 < Bunits.relIndex (G ⊔ Bunits) := by rw [hBK]; exact Subgroup.relIndex_pos
  obtain ⟨hpos, _⟩ :=
    relfinrank_adjoin_radical_le_aux (Bunits.relIndex (G ⊔ Bunits)) ⊥ G rfl hrpos
  rw [bot_sup_eq, IntermediateField.relfinrank_bot_left] at hpos
  exact Module.finite_of_finrank_pos hpos

end UpperBound

section CyclicPGroup

/-- A finite abelian `p`-group `Q` whose `p`-th power quotient `Q / Q^p` has order `p` is cyclic. -/
lemma isCyclic_of_pow_prime_pow_of_card_quotient_eq_prime
    {Q : Type*} [CommGroup Q] [Finite Q] {p k : ℕ} (hp : p.Prime)
    (hpk : ∀ q : Q, q ^ (p ^ k) = 1)
    (hcard : Nat.card (Q ⧸ (powMonoidHom p : Q →* Q).range) = p) : IsCyclic Q := by
  classical
  let P : Subgroup Q := (powMonoidHom p : Q →* Q).range
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (orderOf : Q → ℕ)
  obtain ⟨r, _, hord⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one (hpk x₀))
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    rw [hr0', pow_zero] at hord
    have htriv : ∀ q : Q, q = 1 := fun q ↦
      orderOf_eq_one_iff.1 (le_antisymm (hord ▸ hx₀ q) (orderOf_pos q))
    have hsub : Subsingleton (Q ⧸ P) := ⟨fun a b ↦
      QuotientGroup.induction_on a fun x ↦ QuotientGroup.induction_on b fun y ↦
        congrArg QuotientGroup.mk ((htriv x).trans (htriv y).symm)⟩
    exact hp.ne_one (hcard.symm.trans (Nat.card_of_subsingleton (1 : Q ⧸ P)))
  have hexp : ∀ q : Q, q ^ (p ^ r) = 1 := by
    intro q
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one (hpk q))
    have hsr : s ≤ r := (Nat.pow_le_pow_iff_right hp.one_lt).1 (hs ▸ hord ▸ hx₀ q)
    exact orderOf_dvd_iff_pow_eq_one.1 (hs ▸ Nat.pow_dvd_pow p hsr)
  let C : Subgroup Q := Subgroup.zpowers x₀
  suffices hC : C = ⊤ from isCyclic_iff_exists_zpowers_eq_top.2 ⟨x₀, hC⟩
  by_contra hC
  have hy_ex : ∃ y : Q, y ∉ C := by
    by_contra hall
    push Not at hall
    exact hC (Subgroup.eq_top_iff' C |>.2 hall)
  obtain ⟨y, hyC⟩ := hy_ex
  let qC : Q ⧸ C := QuotientGroup.mk y
  have hqC1 : qC ≠ 1 := fun h ↦ hyC ((QuotientGroup.eq_one_iff y).1 h)
  have hqC_pow : qC ^ (p ^ r) = 1 := by
    change (QuotientGroup.mk (y ^ (p ^ r)) : Q ⧸ C) = 1
    rw [hexp y]
    rfl
  obtain ⟨s, hsr, hordC⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hqC_pow)
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs0' : s = 0 := by omega
    rw [hs0', pow_zero] at hordC
    exact hqC1 (orderOf_eq_one_iff.1 hordC)
  have hyps : y ^ (p ^ s) ∈ C := by
    rw [← QuotientGroup.eq_one_iff]
    change qC ^ (p ^ s) = 1
    rw [← hordC, pow_orderOf_eq_one]
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 hyps
  have hxt : x₀ ^ (t * (p ^ (r - s) : ℕ)) = 1 := by
    rw [zpow_mul, zpow_natCast, ht, ← pow_mul, ← pow_add, Nat.add_sub_of_le hsr, hexp y]
  have hdvd_t : (p ^ s : ℤ) ∣ t := by
    have h1 : ((p ^ r : ℕ) : ℤ) ∣ t * (p ^ (r - s) : ℕ) := by
      rw [← hord]
      exact orderOf_dvd_iff_zpow_eq_one.2 hxt
    have h2 : ((p ^ r : ℕ) : ℤ) = (p ^ s : ℤ) * (p ^ (r - s) : ℕ) := by
      exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hsr] : p ^ r = p ^ s * p ^ (r - s))
    rw [h2] at h1
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast pow_ne_zero (r - s) hp.ne_zero) h1
  obtain ⟨m, rfl⟩ := hdvd_t
  let y' : Q := y * x₀ ^ (-m)
  have hy'C : y' ∉ C := by
    intro h
    have hy' : y = y' * x₀ ^ m := by simp [y', mul_assoc]
    exact hyC (hy' ▸ C.mul_mem h (Subgroup.zpow_mem C (Subgroup.mem_zpowers x₀) m))
  have hy'ps : y' ^ (p ^ s) = 1 := by
    dsimp [y']
    rw [mul_pow, ← zpow_natCast (x₀ ^ (-m)), ← zpow_mul]
    have hexp_eq : -m * ((p ^ s : ℕ) : ℤ) = -((p : ℤ) ^ s * m) := by push_cast; ring
    rw [hexp_eq, zpow_neg, ht, mul_inv_cancel]
  let w : Q := y' ^ (p ^ (s - 1))
  have hwC : w ∉ C := by
    intro h
    have hqC_eq : (QuotientGroup.mk y' : Q ⧸ C) = qC := by
      refine QuotientGroup.eq.2 ?_
      change (y')⁻¹ * y ∈ C
      have heq : (y')⁻¹ * y = x₀ ^ m := by simp [y', mul_assoc]
      rw [heq]
      exact Subgroup.zpow_mem C (Subgroup.mem_zpowers x₀) m
    have hqw : (QuotientGroup.mk y' : Q ⧸ C) ^ (p ^ (s - 1)) = 1 := by
      change (QuotientGroup.mk (y' ^ (p ^ (s - 1))) : Q ⧸ C) = 1
      exact (QuotientGroup.eq_one_iff _).2 h
    rw [hqC_eq] at hqw
    have hdvd_s : p ^ s ∣ p ^ (s - 1) := by
      rw [← hordC]
      exact orderOf_dvd_iff_pow_eq_one.2 hqw
    have hle_s : s ≤ s - 1 :=
      (Nat.pow_le_pow_iff_right hp.one_lt).1 (Nat.le_of_dvd (pow_pos hp.pos _) hdvd_s)
    omega
  have hwp : w ^ p = 1 := by
    dsimp [w]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hs_pos, hy'ps]
  have hj_lt : ∀ j : ℕ, (∃ u : Q, u ^ (p ^ j) = w) → j < r := by
    rintro j ⟨u, hu⟩
    by_contra hjr
    have hrj : r ≤ j := by omega
    have hu1 : u ^ (p ^ j) = 1 := by
      rw [← Nat.add_sub_of_le hrj, pow_add, pow_mul, hexp u, one_pow]
    rw [hu] at hu1
    exact hwC (hu1 ▸ C.one_mem)
  let S : Finset ℕ := (Finset.range r).filter (fun j ↦ ∃ u : Q, u ^ (p ^ j) = w)
  have h0S : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hr_pos, ⟨w, by simp⟩⟩
  set j : ℕ := S.max' ⟨0, h0S⟩
  have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hjr : j < r := Finset.mem_range.1 (Finset.mem_filter.1 hj_mem).1
  obtain ⟨u₀, hu₀⟩ := (Finset.mem_filter.1 hj_mem).2
  have hu₀P : u₀ ∉ P := by
    rintro ⟨v, hv⟩
    change v ^ p = u₀ at hv
    have hv' : v ^ (p ^ (j + 1)) = w := by rw [pow_succ', pow_mul, hv, hu₀]
    have hj1_lt : j + 1 < r := hj_lt (j + 1) ⟨v, hv'⟩
    have hle := Finset.le_max' S (j + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj1_lt, ⟨v, hv'⟩⟩)
    omega
  have hx₀P : x₀ ∉ P := by
    rintro ⟨v, hv⟩
    change v ^ p = x₀ at hv
    have hv1 : v ^ (p ^ (r + 1)) = 1 := by rw [pow_succ', pow_mul, hv, hexp x₀]
    have hv2 : v ^ (p ^ r) ≠ 1 := by
      rw [← Nat.sub_add_cancel hr_pos, pow_succ', pow_mul, hv]
      intro h
      have hdvd : p ^ r ∣ p ^ (r - 1) := by rw [← hord]; exact orderOf_dvd_iff_pow_eq_one.2 h
      have hle : r ≤ r - 1 :=
        (Nat.pow_le_pow_iff_right hp.one_lt).1 (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)
      omega
    obtain ⟨t', _, ht'⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hv1)
    have ht'_gt : r < t' := by
      by_contra htr
      exact hv2 (orderOf_dvd_iff_pow_eq_one.1 (ht' ▸ Nat.pow_dvd_pow p (by omega)))
    have hlt_ord : orderOf x₀ < orderOf v := by
      rw [hord, ht']
      exact Nat.pow_lt_pow_right hp.one_lt ht'_gt
    have hle_ord := hx₀ v
    omega
  let qx₀ : Q ⧸ P := QuotientGroup.mk x₀
  have hqx₀1 : qx₀ ≠ 1 := fun h ↦ hx₀P ((QuotientGroup.eq_one_iff x₀).1 h)
  have hord_qx₀ : orderOf qx₀ = p := by
    have hdvd : orderOf qx₀ ∣ p := hcard ▸ orderOf_dvd_natCard (x := qx₀)
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h ↦ hqx₀1 (orderOf_eq_one_iff.1 h))
  have htop_qx₀ : Subgroup.zpowers qx₀ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord_qx₀, hcard]
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
    (htop_qx₀ ▸ Subgroup.mem_top (QuotientGroup.mk u₀ : Q ⧸ P))
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hi_mod : qx₀ ^ (i % p) = QuotientGroup.mk u₀ := by
    have hqxp : qx₀ ^ (p : ℤ) = 1 := by
      rw [zpow_natCast]
      change (QuotientGroup.mk (x₀ ^ p) : Q ⧸ P) = 1
      exact (QuotientGroup.eq_one_iff _).2 ⟨x₀, rfl⟩
    conv_rhs => rw [← hi, ← Int.emod_add_mul_ediv i p, zpow_add, zpow_mul, hqxp, one_zpow, mul_one]
  set k₀ : ℕ := (i % p).toNat
  have hk₀_eq : (k₀ : ℤ) = i % p := Int.toNat_of_nonneg (Int.emod_nonneg i hp_pos.ne')
  have hk₀_lt : k₀ < p := by
    have hlt : i % p < p := Int.emod_lt_of_pos i hp_pos
    omega
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    have hk0' : i % p = 0 := by omega
    rw [hk0', zpow_zero] at hi_mod
    exact hu₀P ((QuotientGroup.eq_one_iff u₀).1 hi_mod.symm)
  have hu₀_mul : ∃ a : Q, u₀ = x₀ ^ k₀ * a ^ p := by
    have hquot : QuotientGroup.mk (x₀ ^ k₀) = (QuotientGroup.mk u₀ : Q ⧸ P) := by
      change qx₀ ^ k₀ = QuotientGroup.mk u₀
      rw [← zpow_natCast, hk₀_eq, hi_mod]
    obtain ⟨a, ha⟩ := (QuotientGroup.eq.1 hquot : (x₀ ^ k₀)⁻¹ * u₀ ∈ P)
    refine ⟨a, ?_⟩
    change a ^ p = (x₀ ^ k₀)⁻¹ * u₀ at ha
    rw [ha, mul_inv_cancel_left]
  obtain ⟨a, ha⟩ := hu₀_mul
  have hpow_r1 : u₀ ^ (p ^ (r - 1)) = x₀ ^ (k₀ * p ^ (r - 1)) := by
    rw [ha, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hr_pos, hexp a, mul_one]
  by_cases hj_eq : j = r - 1
  · rw [hj_eq] at hu₀
    rw [hu₀] at hpow_r1
    exact hwC (hpow_r1 ▸ C.pow_mem (Subgroup.mem_zpowers x₀) _)
  · have hj1_le : j + 1 ≤ r - 1 := by omega
    have hpow_1 : u₀ ^ (p ^ (r - 1)) = 1 := by
      rw [← Nat.add_sub_of_le hj1_le, pow_add, pow_mul, pow_succ, pow_mul, hu₀, hwp, one_pow]
    rw [hpow_1] at hpow_r1
    have hdvd_k₀ : p ^ r ∣ k₀ * p ^ (r - 1) := by
      rw [← hord]
      exact orderOf_dvd_iff_pow_eq_one.2 hpow_r1.symm
    have hpr_eq : p ^ r = p * p ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr_pos]
    rw [hpr_eq, mul_comm p, mul_comm k₀] at hdvd_k₀
    have hdvd_p : p ∣ k₀ := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hdvd_k₀
    have hle_p : p ≤ k₀ := Nat.le_of_dvd hk₀_pos hdvd_p
    omega

/-- Kneser's cyclic-quotient irreducibility criterion: when `[(G₁^p Kˣ) : Kˣ]` has index `p`
in `G₁ Kˣ`, there exists `x ∈ G₁` generating `K(G₁^p)` over `K(G₁^{p^k})` whose `p^r`-th power
yields an irreducible polynomial `X^(p^r) - b` over `K(G₁^{p^k})`. -/
lemma irreducible_pow_sub_C_of_relIndex_eq_prime
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (G₁ : Subgroup Kbarˣ) {n p : ℕ} (hnK : (n : K) ≠ 0) (hp : p.Prime) (hpn : p ∣ n)
    (hpow : ∀ g ∈ G₁, g ^ n ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    [(Units.map (algebraMap K Kbar : K →* Kbar)).range.IsFiniteRelIndex
      (G₁ ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range)]
    (hidx : ((G₁.map (powMonoidHom p)) ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range).relIndex
      (G₁ ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range) = p)
    (hIH : Module.finrank K (IntermediateField.adjoin K
        (Units.val '' ((G₁.map (powMonoidHom (ordProj[p] n)) : Subgroup Kbarˣ) : Set Kbarˣ))) =
      (Units.map (algebraMap K Kbar : K →* Kbar)).range.relIndex
        (G₁.map (powMonoidHom (ordProj[p] n)) ⊔
          (Units.map (algebraMap K Kbar : K →* Kbar)).range))
    (h1 : ∀ q : ℕ, q.Prime → Odd q → ∀ ζ : Kbarˣ,
      IsPrimitiveRoot (ζ : Kbar) q →
      ζ ∈ G₁ ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range →
      ζ ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (h2 : ∀ ζ : Kbarˣ, IsPrimitiveRoot (ζ : Kbar) 4 →
      (1 + (ζ : Kbar) ∈ Units.val '' ((G₁ ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range :
          Subgroup Kbarˣ) : Set Kbarˣ) ∨
       1 - (ζ : Kbar) ∈ Units.val '' ((G₁ ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range :
          Subgroup Kbarˣ) : Set Kbarˣ)) →
      ζ ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range) :
    ∃ (x : G₁) (r : ℕ) (b : Kˣ),
      1 ≤ r ∧
      Units.map (algebraMap K Kbar : K →* Kbar) b = (x : Kbarˣ) ^ (p ^ r) ∧
      (x : Kbarˣ) ^ (p ^ (r - 1)) ∉ (Units.map (algebraMap K Kbar : K →* Kbar)).range ∧
      IntermediateField.adjoin K (Units.val '' ((G₁.map (powMonoidHom p) : Subgroup Kbarˣ) :
          Set Kbarˣ)) =
        IntermediateField.adjoin K (Units.val '' ((G₁.map (powMonoidHom (ordProj[p] n)) :
            Subgroup Kbarˣ) : Set Kbarˣ)) ⊔
          IntermediateField.adjoin K {((x : Kbarˣ) ^ p : Kbar)} ∧
      (∀ g ∈ G₁, g ∉ G₁.map (powMonoidHom p) ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range →
        ((x : Kbarˣ) : Kbar) ∈ (IntermediateField.adjoin K
          (Units.val '' ((G₁.map (powMonoidHom (ordProj[p] n)) : Subgroup Kbarˣ) :
            Set Kbarˣ)))⟮(g : Kbar)⟯) ∧
      Irreducible ((X : (IntermediateField.adjoin K
        (Units.val '' ((G₁.map (powMonoidHom (ordProj[p] n)) : Subgroup Kbarˣ) :
          Set Kbarˣ)))[X]) ^ (p ^ r) -
        C (algebraMap K _ (b : K))) := by
  classical
  let Kunits := (Units.map (algebraMap K Kbar : K →* Kbar)).range
  let G₁p := G₁.map (powMonoidHom p)
  let H₁ := G₁.map (powMonoidHom (ordProj[p] n))
  let E₁ := IntermediateField.adjoin K (Units.val '' (H₁ : Set Kbarˣ))
  have hn0 : n ≠ 0 := fun h ↦ hnK (by rw [h, Nat.cast_zero])
  set k := n.factorization p
  set m := ordCompl[p] n
  have hk_pos : 1 ≤ k := hp.factorization_pos_of_dvd hn0 hpn
  have hpk_mul_m : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  let Q := (G₁ ⊔ Kunits : Subgroup Kbarˣ) ⧸ Kunits.subgroupOf (G₁ ⊔ Kunits)
  have hfinQ : Finite Q := Nat.finite_of_card_ne_zero Subgroup.IsFiniteRelIndex.relIndex_ne_zero
  have hqn : ∀ q : Q, q ^ n = 1 := by
    intro q
    obtain ⟨g, hg, rfl⟩ := exists_rep_quotient_sup G₁ Kunits q
    change (QuotientGroup.mk ⟨g ^ n, le_sup_left (b := Kunits) (G₁.pow_mem hg n)⟩ : Q) = 1
    exact (QuotientGroup.eq_one_iff _).2 (hpow g hg)
  let Q_H : Subgroup Q := (powMonoidHom (α := Q) (p ^ k)).range
  let Q_P : Subgroup Q := (powMonoidHom (α := Q) m).range
  have hQ_H_exp : ∀ y ∈ Q_H, y ^ m = 1 := by
    rintro y ⟨q, rfl⟩
    simp only [powMonoidHom_apply, ← pow_mul, hpk_mul_m, hqn q]
  have hQ_P_exp : ∀ y ∈ Q_P, y ^ (p ^ k) = 1 := by
    rintro y ⟨q, rfl⟩
    simp only [powMonoidHom_apply, ← pow_mul, mul_comm m (p ^ k), hpk_mul_m, hqn q]
  have hcop_pkm : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.2 hpm).pow_left k
  have hbez_pkm : ((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) m + (m : ℤ) * Nat.gcdB (p ^ k) m = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop_pkm, Nat.cast_one]
  have hQ_sup : Q_H ⊔ Q_P = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro q
    have hq_eq : q = (q ^ (p ^ k)) ^ Nat.gcdA (p ^ k) m * (q ^ m) ^ Nat.gcdB (p ^ k) m := by
      rw [← zpow_natCast, ← zpow_natCast q, ← zpow_mul, ← zpow_mul, ← zpow_add, hbez_pkm, zpow_one]
    rw [hq_eq]
    exact Subgroup.mul_mem _
      (le_sup_left (a := Q_H) (b := Q_P) (Subgroup.zpow_mem Q_H ⟨q, rfl⟩ _))
      (le_sup_right (a := Q_H) (b := Q_P) (Subgroup.zpow_mem Q_P ⟨q, rfl⟩ _))
  have hQ_inf : Q_H ⊓ Q_P = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro q ⟨hqH, hqP⟩
    calc q = (q ^ (p ^ k)) ^ Nat.gcdA (p ^ k) m * (q ^ m) ^ Nat.gcdB (p ^ k) m := by
          rw [← zpow_natCast, ← zpow_natCast q, ← zpow_mul, ← zpow_mul, ← zpow_add,
            hbez_pkm, zpow_one]
      _ = 1 := by rw [hQ_P_exp q hqP, hQ_H_exp q hqH, one_zpow, one_zpow, mul_one]
  have hQ_H_map : Q_H.map (powMonoidHom (α := Q) p) = Q_H := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact Q_H.pow_mem hy p
    · intro y hy
      have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.2 hpm
      have hbez_pm : (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m = 1 := by
        rw [← Nat.gcd_eq_gcd_ab, hcop_pm, Nat.cast_one]
      refine ⟨y ^ Nat.gcdA p m, Q_H.zpow_mem hy _, ?_⟩
      change (y ^ Nat.gcdA p m) ^ p = y
      calc (y ^ Nat.gcdA p m) ^ p = (y ^ Nat.gcdA p m) ^ (p : ℤ) * (y ^ m) ^ Nat.gcdB p m := by
            rw [zpow_natCast, hQ_H_exp y hy, one_zpow, mul_one]
        _ = y := by
            rw [← zpow_natCast y, ← zpow_mul, ← zpow_mul, mul_comm (Nat.gcdA p m) (p : ℤ),
              ← zpow_add, hbez_pm, zpow_one]
  let P_Q : Subgroup Q := (powMonoidHom (α := Q) p).range
  have hcard_Q_P : Nat.card (Q ⧸ P_Q) = p := by
    let φp : (G₁ ⊔ Kunits : Subgroup Kbarˣ) →* Q ⧸ P_Q :=
      (QuotientGroup.mk' P_Q).comp (QuotientGroup.mk' (Kunits.subgroupOf (G₁ ⊔ Kunits)))
    have hsurj : Function.Surjective φp :=
      (QuotientGroup.mk'_surjective P_Q).comp (QuotientGroup.mk'_surjective _)
    have hker : φp.ker = (G₁p ⊔ Kunits).subgroupOf (G₁ ⊔ Kunits) := by
      ext x
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      change (QuotientGroup.mk (QuotientGroup.mk x : Q) : Q ⧸ P_Q) = 1 ↔
        (x : Kbarˣ) ∈ G₁p ⊔ Kunits
      rw [QuotientGroup.eq_one_iff]
      constructor
      · rintro ⟨q, hq⟩
        obtain ⟨g, hg, rfl⟩ := exists_rep_quotient_sup G₁ Kunits q
        let gg : ↥(G₁ ⊔ Kunits) := ⟨g, le_sup_left (b := Kunits) hg⟩
        have hq' : (QuotientGroup.mk (gg ^ p) : Q) = QuotientGroup.mk x := hq
        have hxy := QuotientGroup.eq.1 hq'
        change (g ^ p)⁻¹ * (x : Kbarˣ) ∈ Kunits at hxy
        have hx_eq : (x : Kbarˣ) = g ^ p * ((g ^ p)⁻¹ * (x : Kbarˣ)) := by group
        rw [hx_eq]
        exact Subgroup.mul_mem _
          (le_sup_left (a := G₁p) (b := Kunits) ⟨g, hg, rfl⟩)
          (le_sup_right (a := G₁p) (b := Kunits) hxy)
      · intro hx
        rw [Subgroup.mem_sup] at hx
        obtain ⟨_, ⟨g, hg, rfl⟩, u, hu, hgu⟩ := hx
        refine ⟨QuotientGroup.mk ⟨g, le_sup_left (b := Kunits) hg⟩, QuotientGroup.eq.2 ?_⟩
        change (g ^ p)⁻¹ * (x : Kbarˣ) ∈ Kunits
        rw [← hgu, powMonoidHom_apply, inv_mul_cancel_left]
        exact hu
    rw [card_eq_relIndex_of_surjective (G₁ ⊔ Kunits) (G₁p ⊔ Kunits) φp hsurj hker]
    exact hidx
  have hcard_QP : Nat.card (Q_P ⧸ (powMonoidHom (α := Q_P) p).range) = p := by
    let ψ : Q_P →* Q ⧸ P_Q := (QuotientGroup.mk' P_Q).comp Q_P.subtype
    have hsurj : Function.Surjective ψ := by
      intro z
      obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective P_Q z
      have hq : q ∈ Q_H ⊔ Q_P := hQ_sup ▸ Subgroup.mem_top q
      rw [Subgroup.mem_sup] at hq
      obtain ⟨h, hh, y, hy, rfl⟩ := hq
      rw [← hQ_H_map] at hh
      obtain ⟨h₀, _, rfl⟩ := hh
      refine ⟨⟨y, hy⟩, ?_⟩
      change (QuotientGroup.mk y : Q ⧸ P_Q) = QuotientGroup.mk (h₀ ^ p * y)
      refine QuotientGroup.eq.2 ?_
      change y⁻¹ * (h₀ ^ p * y) ∈ P_Q
      have heq : y⁻¹ * (h₀ ^ p * y) = h₀ ^ p := by rw [mul_comm (h₀ ^ p) y, inv_mul_cancel_left]
      rw [heq]
      exact ⟨h₀, rfl⟩
    have hker : ψ.ker = (powMonoidHom (α := Q_P) p).range := by
      ext y
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk (y : Q) : Q ⧸ P_Q) = 1 ↔ y ∈ (powMonoidHom (α := Q_P) p).range
      rw [QuotientGroup.eq_one_iff]
      simp only [MonoidHom.mem_range, powMonoidHom_apply]
      constructor
      · rintro ⟨q, hq⟩
        have hq' : q ∈ Q_H ⊔ Q_P := hQ_sup ▸ Subgroup.mem_top q
        rw [Subgroup.mem_sup] at hq'
        obtain ⟨h, hh, y₁, hy₁, rfl⟩ := hq'
        rw [map_mul] at hq
        have hp_eq : h ^ p = (y : Q) * y₁⁻¹ ^ p := by
          rw [← hq, powMonoidHom_apply, powMonoidHom_apply, inv_pow, mul_inv_cancel_right]
        have hhp : h ^ p ∈ Q_H ⊓ Q_P :=
          ⟨Q_H.pow_mem hh p, hp_eq ▸ Q_P.mul_mem y.2 (Q_P.pow_mem (Q_P.inv_mem hy₁) p)⟩
        rw [hQ_inf, Subgroup.mem_bot] at hhp
        refine ⟨⟨y₁, hy₁⟩, Subtype.ext ?_⟩
        calc y₁ ^ p = 1 * y₁ ^ p := (one_mul _).symm
          _ = h ^ p * y₁ ^ p := by rw [hhp]
          _ = (powMonoidHom p) h * (powMonoidHom p) y₁ := rfl
          _ = (y : Q) := hq
      · rintro ⟨y₁, rfl⟩
        exact ⟨y₁, rfl⟩
    rw [← hker, card_quotient_ker_eq_of_surjective ψ hsurj]
    exact hcard_Q_P
  have hcyc : IsCyclic Q_P :=
    isCyclic_of_pow_prime_pow_of_card_quotient_eq_prime hp (fun y ↦ Subtype.ext (hQ_P_exp y y.2))
      hcard_QP
  obtain ⟨x_Q, hx_Q⟩ := isCyclic_iff_exists_zpowers_eq_top.1 hcyc
  have hord_xQ_dvd : orderOf (x_Q : Q) ∣ p ^ k :=
    orderOf_dvd_of_pow_eq_one (hQ_P_exp x_Q x_Q.2)
  obtain ⟨r, _, hord_xQ⟩ := (Nat.dvd_prime_pow hp).1 hord_xQ_dvd
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    rw [hr0', pow_zero] at hord_xQ
    have hxQ1 : x_Q = 1 := Subtype.ext (orderOf_eq_one_iff.1 hord_xQ)
    have htriv : ∀ y : Q_P, y = 1 := by
      intro y
      obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hx_Q ▸ Subgroup.mem_top y)
      rw [hxQ1, one_zpow]
    have hsub : Subsingleton (Q_P ⧸ (powMonoidHom (α := Q_P) p).range) := ⟨fun a b ↦
      QuotientGroup.induction_on a fun y₁ ↦ QuotientGroup.induction_on b fun y₂ ↦
        congrArg QuotientGroup.mk ((htriv y₁).trans (htriv y₂).symm)⟩
    exact hp.ne_one (hcard_QP.symm.trans
      (Nat.card_of_subsingleton (1 : Q_P ⧸ (powMonoidHom (α := Q_P) p).range)))
  obtain ⟨x_val, hx_mem, hx⟩ := exists_rep_quotient_sup G₁ Kunits (x_Q : Q)
  let x : G₁ := ⟨x_val, hx_mem⟩
  let gx : ↥(G₁ ⊔ Kunits) := ⟨(x : Kbarˣ), le_sup_left (b := Kunits) x.2⟩
  have hxpr : (x : Kbarˣ) ^ (p ^ r) ∈ Kunits := by
    have hqpr : (QuotientGroup.mk (gx ^ (p ^ r)) : Q) = 1 := by
      change (QuotientGroup.mk gx : Q) ^ (p ^ r) = 1
      rw [hx, ← hord_xQ, pow_orderOf_eq_one]
    exact (QuotientGroup.eq_one_iff (gx ^ (p ^ r))).1 hqpr
  obtain ⟨b, hb⟩ := hxpr
  have hxr1 : (x : Kbarˣ) ^ (p ^ (r - 1)) ∉ Kunits := by
    intro h
    have hq1 : (QuotientGroup.mk gx : Q) ^ (p ^ (r - 1)) = 1 :=
      (QuotientGroup.eq_one_iff (gx ^ (p ^ (r - 1)))).2 h
    rw [hx] at hq1
    have hdvd : p ^ r ∣ p ^ (r - 1) := by
      rw [← hord_xQ]
      exact orderOf_dvd_iff_pow_eq_one.2 hq1
    have hle : r ≤ r - 1 :=
      (Nat.pow_le_pow_iff_right hp.one_lt).1 (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)
    omega
  have hH₁G₁ : H₁ ≤ G₁ := by
    rintro _ ⟨g, hg, rfl⟩
    exact G₁.pow_mem hg (ordProj[p] n)
  have hH₁_fin : Kunits.IsFiniteRelIndex (H₁ ⊔ Kunits) :=
    isFiniteRelIndex_of_le_left (sup_le_sup_right hH₁G₁ Kunits)
  have hfd_E₁ : FiniteDimensional K E₁ := finiteDimensional_adjoin_radical H₁
  have hcard_QH : Nat.card Q_H = Kunits.relIndex (H₁ ⊔ Kunits) := by
    have hle : (H₁ ⊔ Kunits : Subgroup Kbarˣ) ≤ G₁ ⊔ Kunits := sup_le_sup_right hH₁G₁ Kunits
    let φH : (H₁ ⊔ Kunits : Subgroup Kbarˣ) →* Q_H :=
      { toFun := fun z ↦ ⟨QuotientGroup.mk ⟨z.1, hle z.2⟩, by
          have hz : (z : Kbarˣ) ∈ H₁ ⊔ Kunits := z.2
          rw [Subgroup.mem_sup] at hz
          obtain ⟨_, ⟨g, hg, rfl⟩, u, hu, hgu⟩ := hz
          refine ⟨QuotientGroup.mk ⟨g, le_sup_left (b := Kunits) hg⟩, QuotientGroup.eq.2 ?_⟩
          change (g ^ ordProj[p] n)⁻¹ * (z : Kbarˣ) ∈ Kunits
          rw [← hgu, powMonoidHom_apply, inv_mul_cancel_left]
          exact hu⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl }
    have hsurjH : Function.Surjective φH := by
      intro z
      obtain ⟨q, hq⟩ := z
      obtain ⟨gQ, rfl⟩ := hq
      obtain ⟨g, hg, rfl⟩ := exists_rep_quotient_sup G₁ Kunits gQ
      exact ⟨⟨g ^ ordProj[p] n, le_sup_left (b := Kunits) ⟨g, hg, rfl⟩⟩, rfl⟩
    have hkerH : φH.ker = Kunits.subgroupOf (H₁ ⊔ Kunits) := by
      ext z
      simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, Subgroup.mem_subgroupOf]
      change (QuotientGroup.mk ⟨z.1, hle z.2⟩ : Q) = 1 ↔ (z : Kbarˣ) ∈ Kunits
      exact QuotientGroup.eq_one_iff (⟨z.1, hle z.2⟩ : ↥(G₁ ⊔ Kunits))
    exact card_eq_relIndex_of_surjective (H₁ ⊔ Kunits) Kunits φH hsurjH hkerH
  have hcop_E₁ : Nat.Coprime (Module.finrank K E₁) p := by
    rw [hIH, ← hcard_QH, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have hym : y ^ m = 1 := Subtype.ext (hQ_H_exp y y.2)
    have hpm' : p ∣ m := hy ▸ orderOf_dvd_of_pow_eq_one hym
    exact hpm hpm'
  have hdecomp : ∀ (g : Kbarˣ) (hg : g ∈ G₁), ∃ (g₁ : Kbarˣ) (_ : g₁ ∈ G₁) (t₀ : ℕ),
      (QuotientGroup.mk ⟨g, le_sup_left (b := Kunits) hg⟩ : Q) =
        QuotientGroup.mk ⟨g₁ ^ ordProj[p] n * (x : Kbarˣ) ^ t₀,
          le_sup_left (b := Kunits) (G₁.mul_mem (hH₁G₁ ⟨g₁, ‹g₁ ∈ G₁›, rfl⟩)
            (G₁.pow_mem x.2 t₀))⟩ := by
    intro g hg
    have hq_mem : (QuotientGroup.mk ⟨g, le_sup_left (b := Kunits) hg⟩ : Q) ∈ Q_H ⊔ Q_P :=
      hQ_sup ▸ Subgroup.mem_top _
    rw [Subgroup.mem_sup] at hq_mem
    obtain ⟨hQ, hhQ, yQ, hyQ, hqy⟩ := hq_mem
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 (hx_Q ▸ Subgroup.mem_top (⟨yQ, hyQ⟩ : Q_P))
    have hpr_pos : (0 : ℤ) < (p ^ r : ℕ) := by exact_mod_cast pow_pos hp.pos r
    have ht_mod : (x_Q : Q) ^ (t % (p ^ r : ℕ)) = yQ := by
      have hxpr_Q : (x_Q : Q) ^ ((p ^ r : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast, ← hord_xQ, pow_orderOf_eq_one]
      calc (x_Q : Q) ^ (t % (p ^ r : ℕ))
          = (x_Q : Q) ^ (t % (p ^ r : ℕ)) *
              ((x_Q : Q) ^ ((p ^ r : ℕ) : ℤ)) ^ (t / (p ^ r : ℕ)) := by
            rw [hxpr_Q, one_zpow, mul_one]
        _ = (x_Q : Q) ^ t := by rw [← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
        _ = yQ := Subtype.ext_iff.1 ht
    set t₀ : ℕ := (t % (p ^ r : ℕ)).toNat
    have ht₀_eq : (t₀ : ℤ) = t % (p ^ r : ℕ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg t hpr_pos.ne')
    have hyQ_nat : (x_Q : Q) ^ t₀ = yQ := by rw [← zpow_natCast, ht₀_eq, ht_mod]
    obtain ⟨g₀, rfl⟩ := hhQ
    obtain ⟨g₁, hg₁, rfl⟩ := exists_rep_quotient_sup G₁ Kunits g₀
    refine ⟨g₁, hg₁, t₀, ?_⟩
    rw [← hqy, ← hyQ_nat, ← hx]
    rfl
  have hF_eq : IntermediateField.adjoin K (Units.val '' (G₁p : Set Kbarˣ)) =
      E₁ ⊔ IntermediateField.adjoin K {((x : Kbarˣ) ^ p : Kbar)} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      obtain ⟨g₁, hg₁, t₀, hq1⟩ := hdecomp g hg
      have hqp := congrArg (· ^ p) hq1
      have hquot_gp : (QuotientGroup.mk ⟨g ^ p, le_sup_left (b := Kunits) (G₁.pow_mem hg p)⟩ : Q) =
          QuotientGroup.mk ⟨(g₁ ^ ordProj[p] n) ^ p * ((x : Kbarˣ) ^ p) ^ t₀,
            le_sup_left (b := Kunits) (G₁.mul_mem (G₁.pow_mem (hH₁G₁ ⟨g₁, hg₁, rfl⟩) p)
              (G₁.pow_mem (G₁.pow_mem x.2 p) t₀))⟩ := by
        calc (QuotientGroup.mk ⟨g ^ p, le_sup_left (b := Kunits) (G₁.pow_mem hg p)⟩ : Q)
            = (QuotientGroup.mk ⟨g, le_sup_left (b := Kunits) hg⟩ : Q) ^ p := rfl
          _ = (QuotientGroup.mk ⟨g₁ ^ ordProj[p] n * (x : Kbarˣ) ^ t₀,
                le_sup_left (b := Kunits) (G₁.mul_mem (hH₁G₁ ⟨g₁, hg₁, rfl⟩)
                  (G₁.pow_mem x.2 t₀))⟩ : Q) ^ p := hqp
          _ = QuotientGroup.mk ⟨(g₁ ^ ordProj[p] n) ^ p * ((x : Kbarˣ) ^ p) ^ t₀,
                le_sup_left (b := Kunits) (G₁.mul_mem (G₁.pow_mem (hH₁G₁ ⟨g₁, hg₁, rfl⟩) p)
                  (G₁.pow_mem (G₁.pow_mem x.2 p) t₀))⟩ := by
              refine congrArg QuotientGroup.mk (Subtype.ext ?_)
              change (g₁ ^ ordProj[p] n * (x : Kbarˣ) ^ t₀) ^ p =
                (g₁ ^ ordProj[p] n) ^ p * ((x : Kbarˣ) ^ p) ^ t₀
              rw [mul_pow, ← pow_mul (x : Kbarˣ) t₀ p, mul_comm t₀ p, pow_mul]
      have hc₂' := QuotientGroup.eq.1 hquot_gp.symm
      change ((g₁ ^ ordProj[p] n) ^ p * ((x : Kbarˣ) ^ p) ^ t₀)⁻¹ * g ^ p ∈ Kunits at hc₂'
      obtain ⟨c₂, hc₂⟩ := hc₂'
      let u₂ : Kbarˣ := Units.map (algebraMap K Kbar : K →* Kbar) c₂
      have hgp_eq : (g ^ p : Kbarˣ) =
          (g₁ ^ ordProj[p] n) ^ p * ((x : Kbarˣ) ^ p) ^ t₀ * u₂ := by
        dsimp [u₂]; rw [hc₂]; group
      have hgp_val : ((g ^ p : Kbarˣ) : Kbar) =
          ((g₁ ^ ordProj[p] n : Kbarˣ) : Kbar) ^ p *
            (((x : Kbarˣ) ^ p : Kbarˣ) : Kbar) ^ t₀ * (u₂ : Kbar) := by
        exact_mod_cast congrArg (fun u : Kbarˣ ↦ (u : Kbar)) hgp_eq
      have hu₂_val : (u₂ : Kbar) = algebraMap K Kbar (c₂ : K) := rfl
      change ((g ^ p : Kbarˣ) : Kbar) ∈ _
      rw [hgp_val, hu₂_val]
      let E_xp : IntermediateField K Kbar := IntermediateField.adjoin K {((x : Kbarˣ) ^ p : Kbar)}
      refine mul_mem (mul_mem
        (pow_mem (le_sup_left (a := E₁) (b := E_xp) (IntermediateField.subset_adjoin K _
          ⟨g₁ ^ ordProj[p] n, ⟨g₁, hg₁, rfl⟩, rfl⟩)) p)
        (pow_mem (le_sup_right (a := E₁) (b := E_xp)
          (IntermediateField.mem_adjoin_simple_self K _)) t₀))
        (le_sup_left (a := E₁) (b := E_xp) (IntermediateField.algebraMap_mem E₁ _))
    · refine sup_le (IntermediateField.adjoin_le_iff.2 ?_)
        (IntermediateField.adjoin_simple_le_iff.2
          (IntermediateField.subset_adjoin K _ ⟨(x : Kbarˣ) ^ p, ⟨x, x.2, rfl⟩, rfl⟩))
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have hpk_eq : ordProj[p] n = p ^ k := rfl
      rw [powMonoidHom_apply, hpk_eq, ← Nat.sub_add_cancel hk_pos, pow_add, pow_mul, pow_one]
      exact IntermediateField.subset_adjoin K _
        ⟨(g ^ (p ^ (k - 1))) ^ p, ⟨g ^ (p ^ (k - 1)), G₁.pow_mem hg _, rfl⟩, rfl⟩
  refine ⟨x, r, b, hr_pos, hb, hxr1, hF_eq, ?_, ?_⟩
  · intro g hg hg_not
    obtain ⟨g₁, hg₁, t₀, hquot_g⟩ := hdecomp g hg
    have hpt₀ : ¬ p ∣ t₀ := by
      rintro ⟨t₁, rfl⟩
      have hquot_g' : (QuotientGroup.mk ⟨g, le_sup_left (b := Kunits) hg⟩ : Q) =
          QuotientGroup.mk ⟨g₁ ^ ordProj[p] n * ((x : Kbarˣ) ^ p) ^ t₁,
            le_sup_left (b := Kunits) (G₁.mul_mem (hH₁G₁ ⟨g₁, hg₁, rfl⟩)
              (G₁.pow_mem (G₁.pow_mem x.2 p) t₁))⟩ := by
        refine hquot_g.trans (congrArg QuotientGroup.mk (Subtype.ext ?_))
        change g₁ ^ ordProj[p] n * (x : Kbarˣ) ^ (p * t₁) =
          g₁ ^ ordProj[p] n * ((x : Kbarˣ) ^ p) ^ t₁
        rw [pow_mul]
      have hc₂' := QuotientGroup.eq.1 hquot_g'.symm
      change (g₁ ^ ordProj[p] n * ((x : Kbarˣ) ^ p) ^ t₁)⁻¹ * g ∈ Kunits at hc₂'
      obtain ⟨c₂, hc₂⟩ := hc₂'
      let u₂ : Kbarˣ := Units.map (algebraMap K Kbar : K →* Kbar) c₂
      have hu₂ : u₂ ∈ Kunits := ⟨c₂, rfl⟩
      have hg_eq : g = g₁ ^ ordProj[p] n * ((x : Kbarˣ) ^ p) ^ t₁ * u₂ := by
        dsimp [u₂]; rw [hc₂]; group
      have hH₁_le_G₁p : H₁ ≤ G₁p := by
        rintro _ ⟨a, ha, rfl⟩
        have hpk_eq : ordProj[p] n = p ^ k := rfl
        rw [powMonoidHom_apply, hpk_eq, ← Nat.sub_add_cancel hk_pos, pow_add, pow_mul, pow_one]
        exact ⟨a ^ (p ^ (k - 1)), G₁.pow_mem ha _, rfl⟩
      apply hg_not
      rw [hg_eq]
      exact Subgroup.mul_mem _
        (le_sup_left (a := G₁p) (b := Kunits)
          (G₁p.mul_mem (hH₁_le_G₁p ⟨g₁, hg₁, rfl⟩) (G₁p.pow_mem ⟨x, x.2, rfl⟩ t₁)))
        (le_sup_right (a := G₁p) (b := Kunits) hu₂)
    have hcop_t₀ : Nat.Coprime t₀ (p ^ r) := (hp.coprime_iff_not_dvd.2 hpt₀).symm.pow_right r
    have hbez_t₀ : (t₀ : ℤ) * Nat.gcdA t₀ (p ^ r) + ((p ^ r : ℕ) : ℤ) * Nat.gcdB t₀ (p ^ r) = 1 :=
      by rw [← Nat.gcd_eq_gcd_ab, hcop_t₀, Nat.cast_one]
    let w : Kbarˣ := g * (g₁ ^ ordProj[p] n)⁻¹
    have hw_G₁ : w ∈ G₁ := G₁.mul_mem hg (G₁.inv_mem (hH₁G₁ ⟨g₁, hg₁, rfl⟩))
    let qx : Q := QuotientGroup.mk ⟨(x : Kbarˣ), le_sup_left (b := Kunits) x.2⟩
    have hquot_w : qx =
        (QuotientGroup.mk ⟨w, le_sup_left (b := Kunits) hw_G₁⟩ : Q) ^ Nat.gcdA t₀ (p ^ r) := by
      have hxt₀ : (QuotientGroup.mk ⟨w, le_sup_left (b := Kunits) hw_G₁⟩ : Q) = qx ^ t₀ := by
        change (QuotientGroup.mk ⟨w, le_sup_left (b := Kunits) hw_G₁⟩ : Q) =
          QuotientGroup.mk ⟨(x : Kbarˣ) ^ t₀, le_sup_left (b := Kunits) (G₁.pow_mem x.2 t₀)⟩
        refine QuotientGroup.eq.2 ?_
        have hquot_g' := QuotientGroup.eq.1 hquot_g
        change g⁻¹ * (g₁ ^ ordProj[p] n * (x : Kbarˣ) ^ t₀) ∈ Kunits at hquot_g'
        change (g * (g₁ ^ ordProj[p] n)⁻¹)⁻¹ * (x : Kbarˣ) ^ t₀ ∈ Kunits
        have heq : (g * (g₁ ^ ordProj[p] n)⁻¹)⁻¹ * (x : Kbarˣ) ^ t₀ =
            g⁻¹ * (g₁ ^ ordProj[p] n * (x : Kbarˣ) ^ t₀) := by
          rw [mul_inv_rev, inv_inv, mul_comm _ g⁻¹, mul_assoc]
        rw [heq]
        exact hquot_g'
      have hxpr_Q : qx ^ ((p ^ r : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast]
        change (QuotientGroup.mk ⟨(x : Kbarˣ), le_sup_left (b := Kunits) x.2⟩ : Q) ^ (p ^ r) = 1
        rw [hx, ← hord_xQ, pow_orderOf_eq_one]
      calc qx = qx ^ (1 : ℤ) := (zpow_one qx).symm
        _ = qx ^ ((t₀ : ℤ) * Nat.gcdA t₀ (p ^ r) + ((p ^ r : ℕ) : ℤ) * Nat.gcdB t₀ (p ^ r)) := by
            rw [hbez_t₀]
        _ = (qx ^ (t₀ : ℤ)) ^ Nat.gcdA t₀ (p ^ r) *
              (qx ^ ((p ^ r : ℕ) : ℤ)) ^ Nat.gcdB t₀ (p ^ r) := by
            rw [zpow_add, zpow_mul, zpow_mul]
        _ = (QuotientGroup.mk ⟨w, le_sup_left (b := Kunits) hw_G₁⟩ : Q) ^ Nat.gcdA t₀ (p ^ r) := by
            rw [hxpr_Q, one_zpow, mul_one, zpow_natCast, ← hxt₀]
    have hw_zpow_G₁ : w ^ (Nat.gcdA t₀ (p ^ r)) ∈ G₁ := G₁.zpow_mem hw_G₁ _
    have hquot_zpow : (QuotientGroup.mk ⟨w ^ (Nat.gcdA t₀ (p ^ r)),
        le_sup_left (b := Kunits) hw_zpow_G₁⟩ : Q) =
        QuotientGroup.mk ⟨(x : Kbarˣ), le_sup_left (b := Kunits) x.2⟩ := hquot_w.symm
    have hc₂' := QuotientGroup.eq.1 hquot_zpow
    change (w ^ (Nat.gcdA t₀ (p ^ r)))⁻¹ * (x : Kbarˣ) ∈ Kunits at hc₂'
    obtain ⟨c₂, hc₂⟩ := hc₂'
    let u₂ : Kbarˣ := Units.map (algebraMap K Kbar : K →* Kbar) c₂
    have hx_eq : (x : Kbarˣ) = (g * (g₁ ^ ordProj[p] n)⁻¹) ^ (Nat.gcdA t₀ (p ^ r)) * u₂ := by
      dsimp [w] at hc₂
      dsimp [u₂]
      rw [hc₂]
      group
    have hg_mem : (g : Kbar) ∈ E₁⟮(g : Kbar)⟯ := IntermediateField.mem_adjoin_simple_self E₁ _
    have hg₁_mem : ((g₁ ^ ordProj[p] n : Kbarˣ) : Kbar) ∈ E₁⟮(g : Kbar)⟯ :=
      IntermediateField.algebraMap_mem E₁⟮(g : Kbar)⟯
        ⟨_, IntermediateField.subset_adjoin K _ ⟨g₁ ^ ordProj[p] n, ⟨g₁, hg₁, rfl⟩, rfl⟩⟩
    have hu₂_mem : (u₂ : Kbar) ∈ E₁⟮(g : Kbar)⟯ :=
      IntermediateField.algebraMap_mem E₁⟮(g : Kbar)⟯ (algebraMap K E₁ (c₂ : K))
    have hx_val : ((x : Kbarˣ) : Kbar) =
        ((g : Kbar) * ((g₁ ^ ordProj[p] n : Kbarˣ) : Kbar)⁻¹) ^ (Nat.gcdA t₀ (p ^ r)) *
          (u₂ : Kbar) := by
      have h1' := congrArg (fun u : Kbarˣ ↦ (u : Kbar)) hx_eq
      simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val] using h1'
    rw [hx_val]
    exact mul_mem (zpow_mem (mul_mem hg_mem (inv_mem hg₁_mem)) _) hu₂_mem
  · rw [TauCeti.X_pow_sub_C_irreducible_iff_forall_prime (pow_ne_zero r hp.ne_zero)]
    refine ⟨?_, ?_⟩
    · intro q hq hqdvd c hcb
      have hqp : q = p :=
        (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hqdvd)).resolve_left hq.ne_one
      subst q
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_pow hp.ne_zero] at hcb
        exact (_root_.map_ne_zero (algebraMap K E₁)).2 b.ne_zero hcb.symm
      have hnorm : (Algebra.norm K c) ^ p = (b : K) ^ Module.finrank K E₁ := by
        rw [← map_pow, hcb, Algebra.norm_algebraMap]
      have hnc0 : Algebra.norm K c ≠ 0 := Algebra.norm_eq_zero_iff.not.2 hc0
      let nc : Kˣ := Units.mk0 (Algebra.norm K c) hnc0
      have hncp : nc ^ p = b ^ Module.finrank K E₁ := Units.ext (by simpa [nc] using hnorm)
      have hbez : (Module.finrank K E₁ : ℤ) * Nat.gcdA (Module.finrank K E₁) p +
          (p : ℤ) * Nat.gcdB (Module.finrank K E₁) p = 1 := by
        rw [← Nat.gcd_eq_gcd_ab, hcop_E₁, Nat.cast_one]
      let d₀ : Kˣ := nc ^ Nat.gcdA (Module.finrank K E₁) p * b ^ Nat.gcdB (Module.finrank K E₁) p
      have hd₀p : d₀ ^ p = b := by
        rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul,
          mul_comm (Nat.gcdA (Module.finrank K E₁) p) (p : ℤ), zpow_mul, zpow_natCast,
          hncp, ← zpow_natCast, ← zpow_mul,
          mul_comm (Nat.gcdB (Module.finrank K E₁) p) (p : ℤ), ← zpow_add, hbez, zpow_one]
      let ζ₀ : Kbarˣ :=
        (x : Kbarˣ) ^ (p ^ (r - 1)) * (Units.map (algebraMap K Kbar : K →* Kbar) d₀)⁻¹
      have hζ₀_mem : ζ₀ ∈ G₁ ⊔ Kunits :=
        Subgroup.mul_mem _ (le_sup_left (b := Kunits) (G₁.pow_mem x.2 _))
          (le_sup_right (a := G₁) (Kunits.inv_mem ⟨d₀, rfl⟩))
      have hζ₀p : ζ₀ ^ p = 1 := by
        dsimp [ζ₀]
        rw [mul_pow, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_pos, ← hb,
          inv_pow, ← map_pow, hd₀p, mul_inv_cancel]
      have hζ₀K : ζ₀ ∉ Kunits := by
        intro h
        have hx_eq : (x : Kbarˣ) ^ (p ^ (r - 1)) =
            ζ₀ * Units.map (algebraMap K Kbar : K →* Kbar) d₀ := by simp [ζ₀, mul_assoc]
        exact hxr1 (hx_eq ▸ Kunits.mul_mem h ⟨d₀, rfl⟩)
      by_cases hp2 : p = 2
      · rcases hp2 with rfl
        have hsq : (ζ₀ : Kbar) ^ 2 = 1 := by
          simpa using congrArg (fun u : Kbarˣ ↦ (u : Kbar)) hζ₀p
        rcases sq_eq_one_iff.1 hsq with h1' | hm1
        · exact hζ₀K (by convert Kunits.one_mem; exact Units.ext h1')
        · have hm1_mem : (-1 : Kbarˣ) ∈ Kunits := ⟨-1, Units.ext (by simp)⟩
          exact hζ₀K (by convert hm1_mem; exact Units.ext hm1)
      · have hζ₀1 : (ζ₀ : Kbar) ≠ 1 :=
          fun h ↦ hζ₀K (by convert Kunits.one_mem; exact Units.ext h)
        have hprim : IsPrimitiveRoot (ζ₀ : Kbar) p := by
          rw [IsPrimitiveRoot.iff_def]
          refine ⟨by simpa using congrArg (fun u : Kbarˣ ↦ (u : Kbar)) hζ₀p, fun l hl ↦ ?_⟩
          by_contra hdiv
          have hcop_lp : Nat.Coprime l p := (hp.coprime_iff_not_dvd.2 hdiv).symm
          have hbez_lp : (l : ℤ) * Nat.gcdA l p + (p : ℤ) * Nat.gcdB l p = 1 := by
            rw [← Nat.gcd_eq_gcd_ab, hcop_lp, Nat.cast_one]
          have hζl : ζ₀ ^ l = 1 := Units.ext (by simpa using hl)
          have hζ_one : ζ₀ = 1 := by
            calc ζ₀ = ζ₀ ^ ((l : ℤ) * Nat.gcdA l p + (p : ℤ) * Nat.gcdB l p) := by
                  rw [hbez_lp, zpow_one]
              _ = (ζ₀ ^ l) ^ Nat.gcdA l p * (ζ₀ ^ p) ^ Nat.gcdB l p := by
                  rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
              _ = 1 := by rw [hζl, hζ₀p, one_zpow, one_zpow, mul_one]
          exact hζ₀1 (congrArg (fun u : Kbarˣ ↦ (u : Kbar)) hζ_one)
        exact hζ₀K (h1 p hp (hp.odd_of_ne_two hp2) ζ₀ hprim hζ₀_mem)
    · intro h4 c hcb
      have hp2 : p = 2 :=
        ((hp.eq_one_or_self_of_dvd 2
          (Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 4) h4))).resolve_left
          (by decide)).symm
      rcases hp2 with rfl
      have h4' : 2 ^ 2 ∣ 2 ^ r := by simpa using h4
      have hr2 : 2 ≤ r :=
        (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 (Nat.le_of_dvd (pow_pos two_pos r) h4')
      have h2K : (2 : K) ≠ 0 := by
        obtain ⟨t, rfl⟩ := hpn
        rw [Nat.cast_mul, Nat.cast_two] at hnK
        exact left_ne_zero_of_mul hnK
      have h2Kbar : (2 : Kbar) ≠ 0 := by
        rw [← map_ofNat (algebraMap K Kbar) 2]
        exact (_root_.map_ne_zero (algebraMap K Kbar)).2 h2K
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_pow (by decide), mul_zero] at hcb
        exact (_root_.map_ne_zero (algebraMap K E₁)).2 b.ne_zero hcb.symm
      have hm_mod : Module.finrank K E₁ % 2 = 1 := by
        have hnot2 : ¬ 2 ∣ Module.finrank K E₁ := by
          intro h2m
          have hdvd : 2 ∣ Nat.gcd (Module.finrank K E₁) 2 := Nat.dvd_gcd h2m dvd_rfl
          rw [hcop_E₁] at hdvd
          omega
        omega
      let j := Module.finrank K E₁ / 2
      have hm_eq : Module.finrank K E₁ = 2 * j + 1 := by omega
      have hnorm : (b : K) ^ (2 * j + 1) = -4 * (2 ^ j * Algebra.norm K c) ^ 4 := by
        have h1' := congrArg (Algebra.norm K) hcb
        have hneg4 : (-4 : E₁) = algebraMap K E₁ (-4) := by rw [map_neg, map_ofNat]
        rw [Algebra.norm_algebraMap, hm_eq, map_mul, map_pow, hneg4,
          Algebra.norm_algebraMap, hm_eq] at h1'
        have hpow : (-4 : K) ^ (2 * j + 1) = -4 * (2 ^ j) ^ 4 := by
          rw [pow_succ', pow_mul, ← pow_mul _ j 4, mul_comm j 4, pow_mul]
          norm_num [mul_comm]
        rw [hpow] at h1'
        linear_combination -h1'
      set N : K := 2 ^ j * Algebra.norm K c
      have hN0 : N ≠ 0 := mul_ne_zero (pow_ne_zero j h2K) (Algebra.norm_eq_zero_iff.not.2 hc0)
      obtain ⟨dK, hdK0, hdK_eq⟩ : ∃ dK : K, dK ≠ 0 ∧ -4 * dK ^ 4 = (b : K) := by
        obtain ⟨q, hq⟩ | ⟨q, hq⟩ := Nat.even_or_odd j
        · refine ⟨N * ((b : K)⁻¹) ^ q, mul_ne_zero hN0 (pow_ne_zero q (inv_ne_zero b.ne_zero)), ?_⟩
          apply mul_right_cancel₀ (pow_ne_zero (4 * q) b.ne_zero)
          have hnorm' : (b : K) ^ (4 * q + 1) = -4 * N ^ 4 := by
            rw [hq, show 2 * (q + q) + 1 = 4 * q + 1 by ring] at hnorm
            exact hnorm
          calc (-4 * (N * ((b : K)⁻¹) ^ q) ^ 4) * (b : K) ^ (4 * q)
              = (-4 * N ^ 4) * (((b : K)⁻¹ * (b : K)) ^ (4 * q)) := by ring
            _ = (b : K) ^ (4 * q + 1) * 1 := by rw [← hnorm', inv_mul_cancel₀ b.ne_zero, one_pow]
            _ = (b : K) * (b : K) ^ (4 * q) := by ring
        · refine ⟨(b : K) ^ (q + 1) * (2 : K)⁻¹ * N⁻¹,
            mul_ne_zero (mul_ne_zero (pow_ne_zero _ b.ne_zero) (inv_ne_zero h2K))
              (inv_ne_zero hN0), ?_⟩
          apply mul_right_cancel₀ (pow_ne_zero (4 * q + 3) b.ne_zero)
          have hnorm' : (b : K) ^ (4 * q + 3) = -4 * N ^ 4 := by
            rw [hq, show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring] at hnorm
            exact hnorm
          calc (-4 * ((b : K) ^ (q + 1) * (2 : K)⁻¹ * N⁻¹) ^ 4) * (b : K) ^ (4 * q + 3)
              = (-4 * ((b : K) ^ (q + 1) * (2 : K)⁻¹ * N⁻¹) ^ 4) * (-4 * N ^ 4) := by
                  rw [← hnorm']
            _ = (2 * (2 : K)⁻¹) ^ 4 * (N * N⁻¹) ^ 4 * (b : K) ^ (4 * q + 4) := by ring
            _ = 1 ^ 4 * 1 ^ 4 * (b : K) ^ (4 * q + 4) := by
                  rw [mul_inv_cancel₀ h2K, mul_inv_cancel₀ hN0]
            _ = (b : K) * (b : K) ^ (4 * q + 3) := by ring
      let d₀ : Kˣ := Units.mk0 dK hdK0
      let y : Kbarˣ := (x : Kbarˣ) ^ (2 ^ (r - 2))
      have hy4 : y ^ 4 = Units.map (algebraMap K Kbar : K →* Kbar) b := by
        dsimp [y]
        rw [← pow_mul, show 2 ^ (r - 2) * 4 = 2 ^ r by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.sub_add_cancel hr2], hb]
      let z : Kbarˣ := y * (Units.map (algebraMap K Kbar : K →* Kbar) d₀)⁻¹
      have hz_mem : z ∈ G₁ ⊔ Kunits :=
        Subgroup.mul_mem _ (le_sup_left (b := Kunits) (G₁.pow_mem x.2 _))
          (le_sup_right (a := G₁) (Kunits.inv_mem ⟨d₀, rfl⟩))
      have hz4 : (z : Kbar) ^ 4 = -4 := by
        have hz4' : (z ^ 4 : Kbarˣ) =
            Units.map (algebraMap K Kbar : K →* Kbar) (b * (d₀ ^ 4)⁻¹) := by
          dsimp [z]
          rw [mul_pow, hy4, inv_pow, ← map_pow, ← map_inv, ← map_mul]
        have hbd : ((b * (d₀ ^ 4)⁻¹ : Kˣ) : K) = -4 := by
          apply mul_right_cancel₀ (pow_ne_zero 4 hdK0)
          calc ((b * (d₀ ^ 4)⁻¹ : Kˣ) : K) * dK ^ 4
              = (b : K) * ((dK ^ 4)⁻¹ * dK ^ 4) := by
                  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, d₀,
                    Units.val_mk0]
                  ring
            _ = (b : K) := by rw [inv_mul_cancel₀ (pow_ne_zero 4 hdK0), mul_one]
            _ = -4 * dK ^ 4 := hdK_eq.symm
        have h1' := congrArg (fun u : Kbarˣ ↦ (u : Kbar)) hz4'
        rw [Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass] at h1'
        rw [h1', hbd, map_neg, map_ofNat]
      have hfac : ((z : Kbar) ^ 2 - 2 * (z : Kbar) + 2) *
          ((z : Kbar) ^ 2 + 2 * (z : Kbar) + 2) = 0 := by linear_combination hz4
      have hprim_of_sq : ∀ ζv : Kbar, ζv ^ 2 = -1 →
          ∃ ζ : Kbarˣ, (ζ : Kbar) = ζv ∧ IsPrimitiveRoot (ζ : Kbar) 4 := by
        intro ζv hsq
        have hζv0 : ζv ≠ 0 := by
          rintro rfl
          rw [zero_pow two_ne_zero] at hsq
          exact one_ne_zero (neg_eq_zero.1 hsq.symm)
        have h4 : ζv ^ 4 = 1 := by
          calc ζv ^ 4 = (ζv ^ 2) ^ 2 := by ring
            _ = (-1) ^ 2 := by rw [hsq]
            _ = 1 := by ring
        refine ⟨Units.mk0 ζv hζv0, rfl, ?_⟩
        rw [IsPrimitiveRoot.iff_def]
        refine ⟨h4, fun l hl ↦ ?_⟩
        have hl4 : l % 4 < 4 := Nat.mod_lt l (by decide)
        have h4u : (Units.mk0 ζv hζv0) ^ 4 = 1 := Units.ext (by simpa using h4)
        have hlu : (Units.mk0 ζv hζv0) ^ l = 1 := Units.ext (by simpa using hl)
        have hpow_u : (Units.mk0 ζv hζv0) ^ (l % 4) = 1 := by
          conv_rhs => rw [← hlu, ← Nat.div_add_mod l 4, pow_add, pow_mul, h4u, one_pow, one_mul]
        have hpow_mod : ζv ^ (l % 4) = 1 := by
          simpa using congrArg (fun u : Kbarˣ ↦ (u : Kbar)) hpow_u
        interval_cases hm4 : l % 4
        · exact Nat.dvd_of_mod_eq_zero hm4
        · exfalso
          rw [pow_one] at hpow_mod
          rw [hpow_mod, one_pow] at hsq
          exact h2Kbar (by rw [← one_add_one_eq_two]; linear_combination hsq)
        · exfalso
          rw [hpow_mod] at hsq
          exact h2Kbar (by rw [← one_add_one_eq_two]; linear_combination hsq)
        · exfalso
          have h1' : ζv = -1 := by
            calc ζv = ζv * 1 := (mul_one _).symm
              _ = ζv * ζv ^ 4 := by rw [h4]
              _ = ζv ^ 3 * ζv ^ 2 := by ring
              _ = 1 * (-1) := by rw [hpow_mod, hsq]
              _ = -1 := by ring
          rw [h1'] at hpow_mod
          exact h2Kbar (by linear_combination -hpow_mod)
      have hsq_contra : ∀ (cK : K) (hcK : cK ≠ 0) (ζ : Kbarˣ), ζ ∈ Kunits →
          (z : Kbar) ^ 2 = algebraMap K Kbar cK * (ζ : Kbar) → False := by
        intro cK hcK ζ hζK hz2_eq
        have hy2_eq : (x : Kbarˣ) ^ (2 ^ (r - 1)) = y ^ 2 := by
          dsimp [y]
          rw [← pow_mul, ← pow_succ, show r - 2 + 1 = r - 1 by omega]
        let uc : Kbarˣ := Units.map (algebraMap K Kbar : K →* Kbar) (Units.mk0 cK hcK)
        have hz2_u : z ^ 2 = uc * ζ := Units.ext (by
          simp only [Units.val_pow_eq_pow_val, Units.val_mul, uc, Units.coe_map,
            MonoidHom.coe_ofClass, Units.val_mk0]
          exact hz2_eq)
        have hy2 : (x : Kbarˣ) ^ (2 ^ (r - 1)) ∈ Kunits := by
          rw [hy2_eq, show y = z * Units.map (algebraMap K Kbar : K →* Kbar) d₀ by
            dsimp [z]; group, mul_pow, hz2_u]
          exact Kunits.mul_mem (Kunits.mul_mem ⟨_, rfl⟩ hζK) (Kunits.pow_mem ⟨d₀, rfl⟩ 2)
        exact hxr1 hy2
      rcases mul_eq_zero.1 hfac with hplus | hminus
      · obtain ⟨ζ, hζ_val, hprim⟩ := hprim_of_sq ((z : Kbar) - 1) (by linear_combination hplus)
        have hmem_add : 1 + (ζ : Kbar) ∈
            Units.val '' ((G₁ ⊔ Kunits : Subgroup Kbarˣ) : Set Kbarˣ) :=
          ⟨z, hz_mem, by rw [hζ_val]; ring⟩
        exact hsq_contra 2 h2K ζ (h2 ζ hprim (Or.inl hmem_add))
          (by rw [map_ofNat, hζ_val]; linear_combination hplus)
      · obtain ⟨ζ, hζ_val, hprim⟩ := hprim_of_sq ((z : Kbar) + 1) (by linear_combination hminus)
        have hm1_mem : (-1 : Kbarˣ) ∈ Kunits := ⟨-1, Units.ext (by simp)⟩
        have hmul : (-1 : Kbarˣ) * z ∈ G₁ ⊔ Kunits :=
          Subgroup.mul_mem _ (le_sup_right (a := G₁) hm1_mem) hz_mem
        rw [neg_one_mul] at hmul
        have hmem_sub : 1 - (ζ : Kbar) ∈
            Units.val '' ((G₁ ⊔ Kunits : Subgroup Kbarˣ) : Set Kbarˣ) :=
          ⟨-z, hmul, by rw [Units.val_neg, hζ_val]; ring⟩
        exact hsq_contra (-2) (neg_ne_zero.2 h2K) ζ (h2 ζ hprim (Or.inr hmem_sub))
          (by rw [map_neg, map_ofNat, hζ_val]; linear_combination hminus)

end CyclicPGroup

end IntermediateField

end PaperLib
