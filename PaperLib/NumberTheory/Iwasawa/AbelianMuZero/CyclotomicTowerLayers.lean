/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational

/-!
# Cyclotomic $\mathbb{Z}_p$-Towers of Arbitrary Number Fields and Kronecker–Weber Embeddings

Following L. C. Washington (1997), *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, §7.3 and
§§13.1–13.2, and B. Ferrero and L. C. Washington (1979), *Ann. of Math.* (2) 109, 377–395 (§1),
this module constructs the cyclotomic $\mathbb{Z}_p$-extension $F_{\infty, p} / F$ of any algebraic
number field $F$ for every prime $p$ (including $p = 2$), establishes finite-layer degree formulas
and preservation of abelian Galois structure over $\mathbb{Q}$, proves the Kronecker–Weber tower
embedding with constant relative cyclotomic degree, and exhibits concrete intersection-index
witnesses $e_0 = 0$ and $e_0 = 1$ under standard Lean axioms.
-/

public section

open Iwasawa TauCeti

namespace PaperLib.Iwasawa.CyclotomicTower

/-! ### 1. Cyclotomic $\mathbb{Z}_p$-Extension of an Arbitrary Number Field -/

section PadicLevelEquiv
variable (p : ℕ) [hp : Fact p.Prime]
/-- Multiplication by $p^{e_0}$ as `Multiplicative ℤ_[p] ≃ₜ* padicIntClosedLevel p e₀`
(`\label{lem:ctl_padic_closed_level_equiv}`). -/
@[expose] noncomputable def padicIntClosedLevelEquiv (e₀ : ℕ) :
    Multiplicative ℤ_[p] ≃ₜ* padicIntClosedLevel p e₀ :=
  let toLevel : Multiplicative ℤ_[p] →* padicIntClosedLevel p e₀ :=
    { toFun x := ⟨Multiplicative.ofAdd ((p : ℤ_[p]) ^ e₀ * x.toAdd),
        (mem_padicIntClosedLevel_iff p).mpr ⟨x.toAdd, by simp⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' x y := by
        apply Subtype.ext
        change Multiplicative.ofAdd ((p : ℤ_[p]) ^ e₀ * (x.toAdd + y.toAdd)) =
          Multiplicative.ofAdd ((p : ℤ_[p]) ^ e₀ * x.toAdd + (p : ℤ_[p]) ^ e₀ * y.toAdd)
        rw [mul_add] }
  have hbij : Function.Bijective toLevel := by
    have hp0 : (p : ℤ_[p]) ^ e₀ ≠ 0 := pow_ne_zero e₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    refine ⟨fun x y hxy ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hval : (p : ℤ_[p]) ^ e₀ * x.toAdd = (p : ℤ_[p]) ^ e₀ * y.toAdd := by
        simpa [toLevel] using congrArg (fun z : padicIntClosedLevel p e₀ ↦ z.1.toAdd) hxy
      exact Multiplicative.toAdd.injective (mul_left_cancel₀ hp0 hval)
    · obtain ⟨z, hz⟩ := (mem_padicIntClosedLevel_iff p).mp hy
      exact ⟨Multiplicative.ofAdd z,
        Subtype.ext (Multiplicative.toAdd.injective (by simpa [toLevel] using hz.symm))⟩
  let e : Multiplicative ℤ_[p] ≃* padicIntClosedLevel p e₀ := MulEquiv.ofBijective toLevel hbij
  have hcont : Continuous e :=
    Continuous.subtype_mk (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)) _
  ContinuousMulEquiv.mk e hcont (hcont.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv))

/-- Evaluating `padicIntClosedLevelEquiv p e₀` multiplies additive coordinates by $p^{e_0}$
(`\label{lem:ctl_padic_closed_level_equiv}`). -/
@[simp]
theorem coe_toAdd_padicIntClosedLevelEquiv (e₀ : ℕ) (x : Multiplicative ℤ_[p]) :
    ((padicIntClosedLevelEquiv p e₀ x : Multiplicative ℤ_[p]).toAdd) =
      (p : ℤ_[p]) ^ e₀ * x.toAdd := rfl
end PadicLevelEquiv
section CyclotomicCharAndExt
variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
/-- Continuous cyclotomic $\mathbb{Z}_p$-character $\psi_{p, F} : \mathrm{Gal}(\overline{F}/F) \to
\mathbb{Z}_p$ (`\label{def:ctl_cyclotomic_zp_char_and_ext}`). -/
@[expose]
noncomputable def cyclotomicZpChar : Field.absoluteGaloisGroup F →ₜ* Multiplicative ℤ_[p] :=
  (ContinuousMonoidHom.snd (ZMod (p ^ padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
    (((padicIntUnitsEquivZModUnitsProd p) :
      ℤ_[p]ˣ →ₜ* (ZMod (p ^ padicUnitsDepth p))ˣ × Multiplicative ℤ_[p]).comp
      (continuousLocalCyclotomicCharacter p F))

/-- Pointwise evaluation of `cyclotomicZpChar` (`\label{def:ctl_cyclotomic_zp_char_and_ext}`). -/
@[simp]
theorem cyclotomicZpChar_apply (σ : Field.absoluteGaloisGroup F) :
    cyclotomicZpChar p F σ =
      (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p F σ)).2 := by
  simp [cyclotomicZpChar]

/-- Closed normal kernel of `cyclotomicZpChar p F` in `Gal(AlgebraicClosure F / F)`
(`\label{def:ctl_cyclotomic_zp_char_and_ext}`). -/
@[expose] noncomputable def cyclotomicZpKer : Subgroup Gal(AlgebraicClosure F/F) :=
  (cyclotomicZpChar p F).ker

/-- Membership in `cyclotomicZpKer p F` (`\label{def:ctl_cyclotomic_zp_char_and_ext}`). -/
@[simp]
theorem mem_cyclotomicZpKer_iff {σ : Gal(AlgebraicClosure F/F)} :
    σ ∈ cyclotomicZpKer p F ↔ cyclotomicZpChar p F σ = 1 := Iff.rfl

/-- The cyclotomic $\mathbb{Z}_p$-extension $F_{\infty, p} := \overline{F}^{\ker(\psi_{p, F})}$
(`\label{def:ctl_cyclotomic_zp_char_and_ext}`). -/
@[expose] noncomputable def cyclotomicZpExtension : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.fixedField (cyclotomicZpKer p F)

/-- Carrier type of $F_{\infty, p}$ over $F$ without algebra diamonds at $F = \mathbb{Q}$
(`\label{def:ctl_cyclotomic_zp_char_and_ext}`). -/
abbrev CyclotomicZpExt : Type _ := ↥(cyclotomicZpExtension p F)

/-- Membership in `cyclotomicZpExtension p F` (`\label{def:ctl_cyclotomic_zp_char_and_ext}`). -/
theorem mem_cyclotomicZpExtension_iff {x : AlgebraicClosure F} :
    x ∈ cyclotomicZpExtension p F ↔
      ∀ σ : Gal(AlgebraicClosure F/F), cyclotomicZpChar p F σ = 1 → σ x = x := by
  rw [cyclotomicZpExtension, IntermediateField.mem_fixedField_iff]
  simp only [mem_cyclotomicZpKer_iff]

/-- Fixing subgroup of `cyclotomicZpExtension` (`\label{def:ctl_cyclotomic_zp_char_and_ext}`). -/
@[simp]
theorem fixingSubgroup_cyclotomicZpExtension [CharZero F] :
    (cyclotomicZpExtension p F).fixingSubgroup = cyclotomicZpKer p F :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨cyclotomicZpKer p F, (cyclotomicZpChar p F).isClosed_ker⟩
end CyclotomicCharAndExt
section NumberFieldTower
variable (p : ℕ) [hp : Fact p.Prime] (F : Type*) [Field F] [NumberField F]
/-- Canonical $\mathbb{Q}$-embedding $F \hookrightarrow \overline{\mathbb{Q}}$
(`\label{prop:ctl_compositum_and_intersection}`). -/
@[expose] noncomputable def ratAlgClosureEmbedding : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift

/-- Compositum $\iota(F) \cdot \mathbb{Q}_{\infty, p}$ inside `AlgebraicClosure ℚ`
(`\label{prop:ctl_compositum_and_intersection}`). -/
@[expose] noncomputable def cyclotomicZpCompositum : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  (ratAlgClosureEmbedding F).fieldRange ⊔ ratCyclotomicZpExtension p

/-- Intersection intermediate field $I_{p, F} := \iota(F) \cap \mathbb{Q}_{\infty, p}$
(`\label{prop:ctl_compositum_and_intersection}`). -/
@[expose]
noncomputable def cyclotomicZpIntersection : IntermediateField ℚ (ratCyclotomicZpExtension p) :=
  (ratAlgClosureEmbedding F).fieldRange.comap (IntermediateField.val (ratCyclotomicZpExtension p))

private theorem mem_fieldRange_ratCyclotomic_indep
    (ι₁ ι₂ : F →ₐ[ℚ] AlgebraicClosure ℚ) (x : ratCyclotomicZpExtension p) :
    (x : AlgebraicClosure ℚ) ∈ ι₁.fieldRange ↔ (x : AlgebraicClosure ℚ) ∈ ι₂.fieldRange := by
  suffices ∀ (f g : F →ₐ[ℚ] AlgebraicClosure ℚ),
      (x : AlgebraicClosure ℚ) ∈ f.fieldRange → (x : AlgebraicClosure ℚ) ∈ g.fieldRange by
    exact ⟨this ι₁ ι₂, this ι₂ ι₁⟩
  intro f g hx
  let Ex := IntermediateField.adjoin ℚ ({x} : Set (ratCyclotomicZpExtension p))
  have _ : IsGalois ℚ Ex :=
    isGalois_intermediateField_of_isZpExtension p ℚ (ratCyclotomicZpExtension p) Ex
  let Kx := Ex.map (IntermediateField.val (ratCyclotomicZpExtension p))
  have _ : Normal ℚ Kx :=
    Normal.of_algEquiv (IntermediateField.equivMap Ex (ratCyclotomicZpExtension p).val)
  have hxKx : (x : AlgebraicClosure ℚ) ∈ Kx :=
    (Ex.map_mem_map (ratCyclotomicZpExtension p).val).mpr
      (IntermediateField.mem_adjoin_simple_self ℚ x)
  have hKx_le_f : Kx ≤ f.fieldRange := by
    rintro z ⟨y, hy, rfl⟩
    have hsub : Ex ≤ f.fieldRange.comap (ratCyclotomicZpExtension p).val := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact hx
    exact hsub hy
  let ef : F ≃ₐ[ℚ] ↥f.fieldRange := AlgEquiv.ofInjectiveField f
  let eg : F ≃ₐ[ℚ] ↥g.fieldRange := AlgEquiv.ofInjectiveField g
  let φ : ↥Kx →ₐ[ℚ] AlgebraicClosure ℚ :=
    (g.fieldRange.val.comp (ef.symm.trans eg).toAlgHom).comp (IntermediateField.inclusion hKx_le_f)
  have hKx_le_g : Kx ≤ g.fieldRange := by
    rw [← AlgHom.fieldRange_of_normal φ]
    rintro _ ⟨z, rfl⟩
    exact ((ef.symm.trans eg) (IntermediateField.inclusion hKx_le_f z)).2
  exact hKx_le_g hxKx

/-- Membership in `cyclotomicZpIntersection p F` is independent of $\iota$
(`\label{prop:ctl_compositum_and_intersection}`). -/
theorem mem_cyclotomicZpIntersection_iff_of_algHom
    (ι : F →ₐ[ℚ] AlgebraicClosure ℚ) (x : ratCyclotomicZpExtension p) :
    x ∈ cyclotomicZpIntersection p F ↔ (x : AlgebraicClosure ℚ) ∈ ι.fieldRange :=
  mem_fieldRange_ratCyclotomic_indep p F (ratAlgClosureEmbedding F) ι x

private noncomputable def ratAlgClosureEquiv : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure F :=
  have _ : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) :=
    Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F)
  have _ : IsAlgClosure ℚ (AlgebraicClosure F) :=
    { isAlgClosed := inferInstance, isAlgebraic := ‹_› }
  IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (AlgebraicClosure F)

private noncomputable def conjToRatGal (e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure F)
    (σ : Gal(AlgebraicClosure F/F)) : Gal(AlgebraicClosure ℚ/ℚ) :=
  e.trans ((σ.restrictScalars ℚ).trans e.symm)

private theorem apply_conjToRatGal (e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure F)
    (σ : Gal(AlgebraicClosure F/F)) (x : AlgebraicClosure ℚ) :
    e (conjToRatGal F e σ x) = σ (e x) := by simp [conjToRatGal]

private theorem localCyclotomicCharacter_conjToRatGal
    (e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure F) (σ : Gal(AlgebraicClosure F/F)) :
    localCyclotomicCharacter p F σ = localCyclotomicCharacter p ℚ (conjToRatGal F e σ) := by
  rw [localCyclotomicCharacter_apply p F σ, localCyclotomicCharacter_apply p ℚ (conjToRatGal F e σ)]
  exact cyclotomicCharacter_eq_of_injective p (f := e.toRingHom) e.injective
    (fun _ t _ ↦ by simpa using (apply_conjToRatGal F e σ t).symm)
    (fun hB i ↦ let ⟨ζ, hζ⟩ := hB i
      ⟨e.symm ζ, hζ.map_of_injective e.symm.injective⟩)

private theorem cyclotomicZpChar_eq_ratCyclotomicZpChar_conj
    (e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure F) (σ : Gal(AlgebraicClosure F/F)) :
    cyclotomicZpChar p F σ = ratCyclotomicZpChar p (conjToRatGal F e σ) := by
  rw [cyclotomicZpChar_apply p F σ, ratCyclotomicZpChar_apply p (conjToRatGal F e σ),
    localCyclotomicCharacter_conjToRatGal p F e σ]

private theorem mem_fixingSubgroup_adjoin_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} {σ : Gal(L/K)} :
    σ ∈ (IntermediateField.adjoin K S).fixingSubgroup ↔ ∀ s ∈ S, σ s = s := by
  refine ⟨fun hσ s hs ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ s
    (IntermediateField.subset_adjoin K S hs), fun hS ↦ ?_⟩
  let H : Subgroup Gal(L/K) :=
    { carrier := { τ : Gal(L/K) | ∀ s ∈ S, τ s = s }
      mul_mem' {a b} ha hb s hs := by
        change a (b s) = s
        rw [hb s hs, ha s hs]
      one_mem' _ _ := rfl
      inv_mem' {a} ha s hs := a.injective (by
        change a (a.symm s) = a s
        rw [a.apply_symm_apply, ha s hs]) }
  have hle : IntermediateField.adjoin K S ≤ IntermediateField.fixedField H := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    exact fun τ hτ ↦ hτ s hs
  exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup H _).mp hle hS

/-- Compositum formula `cyclotomicZpExtension p F = adjoin F (e '' ratCyclotomicZpExtension p)`
(`\label{prop:ctl_compositum_and_intersection}`). -/
theorem cyclotomicZpExtension_eq_adjoin_ratCyclotomic
    (e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure F) :
    cyclotomicZpExtension p F = IntermediateField.adjoin F
      ((e : AlgebraicClosure ℚ → AlgebraicClosure F) ''
        (ratCyclotomicZpExtension p : Set (AlgebraicClosure ℚ))) := by
  let S := (e : AlgebraicClosure ℚ → AlgebraicClosure F) ''
    (ratCyclotomicZpExtension p : Set (AlgebraicClosure ℚ))
  apply InfiniteGalois.IntermediateFieldEquivClosedSubgroup.injective
  apply ClosedSubgroup.toSubgroup_injective
  change (cyclotomicZpExtension p F).fixingSubgroup = (IntermediateField.adjoin F S).fixingSubgroup
  rw [fixingSubgroup_cyclotomicZpExtension]
  ext σ
  rw [mem_cyclotomicZpKer_iff, mem_fixingSubgroup_adjoin_iff]
  constructor
  · rintro hσ _ ⟨y, hy, rfl⟩
    have hrat : ratCyclotomicZpChar p (conjToRatGal F e σ : Field.absoluteGaloisGroup ℚ) = 1 := by
      rwa [← cyclotomicZpChar_eq_ratCyclotomicZpChar_conj p F e σ]
    have hfix : conjToRatGal F e σ ∈ (ratCyclotomicZpExtension p).fixingSubgroup := by
      rw [fixingSubgroup_ratCyclotomicZpExtension, mem_ratCyclotomicZpKer_iff]
      exact hrat
    rw [← apply_conjToRatGal F e σ y]
    exact congrArg e ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix y hy)
  · intro hS
    rw [cyclotomicZpChar_eq_ratCyclotomicZpChar_conj p F e σ, ← mem_ratCyclotomicZpKer_iff,
      ← fixingSubgroup_ratCyclotomicZpExtension, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    apply e.injective
    rw [apply_conjToRatGal F e σ y]
    exact hS (e y) ⟨y, hy, rfl⟩

/-- Finite-dimensionality of $I_{p, F}$ over $\mathbb{Q}$
(`\label{prop:ctl_compositum_and_intersection}`). -/
scoped instance instFiniteDimensionalCyclotomicZpIntersection :
    FiniteDimensional ℚ (cyclotomicZpIntersection p F) := by
  have _ : FiniteDimensional ℚ ↥(ratAlgClosureEmbedding F).fieldRange :=
    Module.Finite.equiv (AlgEquiv.ofInjectiveField (ratAlgClosureEmbedding F)).toLinearEquiv
  let inc : ↥(cyclotomicZpIntersection p F) →ₐ[ℚ] ↥(ratAlgClosureEmbedding F).fieldRange :=
    { toRingHom :=
        { toFun x := ⟨(x.1 : AlgebraicClosure ℚ), x.2⟩
          map_one' := Subtype.ext rfl
          map_mul' _ _ := Subtype.ext rfl
          map_zero' := Subtype.ext rfl
          map_add' _ _ := Subtype.ext rfl }
      commutes' _ := Subtype.ext rfl }
  refine FiniteDimensional.of_injective inc.toLinearMap fun a b hab ↦ ?_
  exact Subtype.ext (Subtype.ext (congrArg
    (fun z : ↥(ratAlgClosureEmbedding F).fieldRange ↦ (z : AlgebraicClosure ℚ)) hab))

/-- Existence and uniqueness of the layer index $e_0 \in \mathbb{N}$ of $I_{p, F}$
(`\label{prop:ctl_compositum_and_intersection}`). -/
theorem existsUnique_cyclotomicZpIntersection_eq_zpLayer :
    ∃! e₀ : ℕ, cyclotomicZpIntersection p F = zpLayer p ℚ (ratCyclotomicZpExtension p) e₀ := by
  have hne : cyclotomicZpIntersection p F ≠ ⊤ :=
    (finiteDimensional_iff_ne_top p ℚ (ratCyclotomicZpExtension p) _).mp inferInstance
  exact (eq_top_or_existsUnique_eq_zpLayer p ℚ (ratCyclotomicZpExtension p) _).resolve_left hne

/-- Unique layer index $e_0 = e_0(p, F) \in \mathbb{N}$ with $I_{p, F} = \mathbb{Q}_{e_0, p}$
(`\label{prop:ctl_compositum_and_intersection}`). -/
@[expose] noncomputable def cyclotomicIntersectionIndex : ℕ :=
  (existsUnique_cyclotomicZpIntersection_eq_zpLayer p F).choose

/-- Layer identity $I_{p, F} = \mathbb{Q}_{e_0, p}$
(`\label{prop:ctl_compositum_and_intersection}`). -/
theorem cyclotomicZpIntersection_eq_zpLayer :
    cyclotomicZpIntersection p F =
      zpLayer p ℚ (ratCyclotomicZpExtension p) (cyclotomicIntersectionIndex p F) :=
  (existsUnique_cyclotomicZpIntersection_eq_zpLayer p F).choose_spec.1

/-- Uniqueness characterization of `cyclotomicIntersectionIndex p F`
(`\label{prop:ctl_compositum_and_intersection}`). -/
theorem eq_cyclotomicIntersectionIndex_iff {k : ℕ} :
    cyclotomicIntersectionIndex p F = k ↔
      cyclotomicZpIntersection p F = zpLayer p ℚ (ratCyclotomicZpExtension p) k :=
  ⟨fun h ↦ h ▸ cyclotomicZpIntersection_eq_zpLayer p F,
    fun hk ↦ ((existsUnique_cyclotomicZpIntersection_eq_zpLayer p F).choose_spec.2 k hk).symm⟩

/-- Exact degree $[I_{p, F} : \mathbb{Q}] = p^{e_0}$
(`\label{prop:ctl_compositum_and_intersection}`). -/
@[simp]
theorem finrank_cyclotomicZpIntersection :
    Module.finrank ℚ (cyclotomicZpIntersection p F) = p ^ cyclotomicIntersectionIndex p F := by
  rw [cyclotomicZpIntersection_eq_zpLayer, finrank_zpLayer]

private noncomputable def canonicalRatCyclotomicEquiv :
    Gal(↥(ratCyclotomicZpExtension p)/ℚ) ≃ₜ* Multiplicative ℤ_[p] := by
  have _ : Normal ℚ (ratCyclotomicZpExtension p) := (instIsZpExtensionRatCyclotomic p).to_normal
  let Habs : Subgroup (Field.absoluteGaloisGroup ℚ) := (ratCyclotomicZpChar p).ker
  have _ : Habs.Normal := (ratCyclotomicZpChar p).toMonoidHom.normal_ker
  have hHabs : Habs = (ratCyclotomicZpExtension p).fixingSubgroup := by
    rw [fixingSubgroup_ratCyclotomicZpExtension]
    ext σ
    exact (mem_ratCyclotomicZpKer_iff p).symm
  let ψbar := QuotientGroup.quotientKerEquivOfSurjective (ratCyclotomicZpChar p).toMonoidHom
    (surjective_ratCyclotomicZpChar p)
  have hcont : Continuous ψbar :=
    (QuotientGroup.isQuotientMap_mk Habs).continuous_iff.mpr (ratCyclotomicZpChar p).continuous
  let ψbarTop := ContinuousMulEquiv.mk ψbar hcont
    (hcont.continuous_symm_of_equiv_compact_to_t2 (f := ψbar.toEquiv))
  exact (absoluteGaloisGroupQuotientEquivOfEq (K := ℚ)
    (M := ratCyclotomicZpExtension p) hHabs).symm.trans ψbarTop

private theorem canonicalRatCyclotomicEquiv_restrictNormalHom
    (τ : Field.absoluteGaloisGroup ℚ) :
    canonicalRatCyclotomicEquiv p
      (AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p) τ) = ratCyclotomicZpChar p τ := by
  have _ : Normal ℚ (ratCyclotomicZpExtension p) := (instIsZpExtensionRatCyclotomic p).to_normal
  let Habs : Subgroup (Field.absoluteGaloisGroup ℚ) := (ratCyclotomicZpChar p).ker
  have _ : Habs.Normal := (ratCyclotomicZpChar p).toMonoidHom.normal_ker
  have hHabs : Habs = (ratCyclotomicZpExtension p).fixingSubgroup := by
    rw [fixingSubgroup_ratCyclotomicZpExtension]
    ext σ
    exact (mem_ratCyclotomicZpKer_iff p).symm
  have hsymm := absoluteGaloisGroupQuotientEquivOfEq_symm_restrictNormalHom
    (K := ℚ) (M := ratCyclotomicZpExtension p) (H := Habs) hHabs τ
  dsimp only [canonicalRatCyclotomicEquiv, ContinuousMulEquiv.trans_apply]
  rw [hsymm]
  rfl

private theorem range_cyclotomicZpChar_eq_padicIntClosedLevel :
    (cyclotomicZpChar p F).toMonoidHom.range =
      (padicIntClosedLevel p (cyclotomicIntersectionIndex p F)).toSubgroup := by
  let e := ratAlgClosureEquiv F
  let ι : F →ₐ[ℚ] AlgebraicClosure ℚ :=
    e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ F (AlgebraicClosure F))
  let H : Subgroup Gal(AlgebraicClosure ℚ/ℚ) := ι.fieldRange.fixingSubgroup
  have hHclosed : IsClosed (H : Set Gal(AlgebraicClosure ℚ/ℚ)) :=
    InfiniteGalois.fixingSubgroup_isClosed ι.fieldRange
  have _ : Normal ℚ (ratCyclotomicZpExtension p) := (instIsZpExtensionRatCyclotomic p).to_normal
  let resHom : Gal(AlgebraicClosure ℚ/ℚ) →* Gal(↥(ratCyclotomicZpExtension p)/ℚ) :=
    AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p)
  have hmap_closed : IsClosed ((H.map resHom : Subgroup _) :
      Set Gal(↥(ratCyclotomicZpExtension p)/ℚ)) := by
    rw [Subgroup.coe_map]
    exact (hHclosed.isCompact.image
      (InfiniteGalois.restrictNormalHom_continuous (ratCyclotomicZpExtension p))).isClosed
  have hrest := InfiniteGalois.restrict_fixedField H (ratCyclotomicZpExtension p)
  rw [InfiniteGalois.fixedField_fixingSubgroup ι.fieldRange] at hrest
  have hcomap : IntermediateField.fixedField (H.map resHom) = cyclotomicZpIntersection p F := by
    ext x
    have hx := SetLike.ext_iff.mp hrest (x : AlgebraicClosure ℚ)
    rw [IntermediateField.mem_inf, IntermediateField.mem_lift x] at hx
    rw [mem_cyclotomicZpIntersection_iff_of_algHom p F ι x]
    exact ⟨fun h ↦ (hx.mpr h).1, fun h ↦ hx.mp ⟨h, x.2⟩⟩
  have hmap_eq : H.map resHom = (zpGaloisLevel p ℚ (ratCyclotomicZpExtension p)
      (cyclotomicIntersectionIndex p F)).toSubgroup := by
    have hfix := InfiniteGalois.fixingSubgroup_fixedField
      (⟨H.map resHom, hmap_closed⟩ : ClosedSubgroup Gal(↥(ratCyclotomicZpExtension p)/ℚ))
    change (IntermediateField.fixedField (H.map resHom)).fixingSubgroup = H.map resHom at hfix
    rw [hcomap, cyclotomicZpIntersection_eq_zpLayer, fixingSubgroup_zpLayer] at hfix
    exact hfix.symm
  have hconj_range : ∀ τ : Gal(AlgebraicClosure ℚ/ℚ),
      τ ∈ H ↔ ∃ σ : Gal(AlgebraicClosure F/F), conjToRatGal F e σ = τ := by
    intro τ
    constructor
    · intro hτ
      let σ : Gal(AlgebraicClosure F/F) :=
        { toEquiv := e.symm.toEquiv.trans (τ.toEquiv.trans e.toEquiv)
          map_mul' _ _ := by simp
          map_add' _ _ := by simp
          commutes' r := by
            have hfixr : τ (e.symm (algebraMap F (AlgebraicClosure F) r)) =
                e.symm (algebraMap F (AlgebraicClosure F) r) :=
              (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ _ ⟨r, rfl⟩
            change e (τ (e.symm (algebraMap F (AlgebraicClosure F) r))) =
              algebraMap F (AlgebraicClosure F) r
            rw [hfixr, e.apply_symm_apply] }
      refine ⟨σ, ?_⟩
      ext z
      change e.symm (e (τ (e.symm (e z)))) = τ z
      simp
    · rintro ⟨σ, rfl⟩
      rw [IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨r, rfl⟩
      change e.symm (σ (e (e.symm (algebraMap F (AlgebraicClosure F) r)))) =
        e.symm (algebraMap F (AlgebraicClosure F) r)
      rw [e.apply_symm_apply, σ.commutes]
  ext z
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨σ, rfl⟩
    let σ' : Gal(AlgebraicClosure F/F) := σ
    have hres_mem : resHom (conjToRatGal F e σ') ∈
        zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) (cyclotomicIntersectionIndex p F) := by
      change resHom (conjToRatGal F e σ') ∈
        (zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) _).toSubgroup
      rw [← hmap_eq]
      exact ⟨conjToRatGal F e σ', (hconj_range _).mpr ⟨σ', rfl⟩, rfl⟩
    rw [mem_zpGaloisLevel_iff_of_equiv p ℚ (ratCyclotomicZpExtension p)
      (canonicalRatCyclotomicEquiv p)] at hres_mem
    have hrestr := canonicalRatCyclotomicEquiv_restrictNormalHom p
      (conjToRatGal F e σ' : Field.absoluteGaloisGroup ℚ)
    change (canonicalRatCyclotomicEquiv p) (resHom (conjToRatGal F e σ')) = _ at hrestr
    rw [hrestr] at hres_mem
    change cyclotomicZpChar p F (σ' : Field.absoluteGaloisGroup F) ∈
      padicIntClosedLevel p (cyclotomicIntersectionIndex p F)
    rw [cyclotomicZpChar_eq_ratCyclotomicZpChar_conj p F e σ', mem_padicIntClosedLevel_iff]
    exact hres_mem
  · intro hz
    have hzp : (canonicalRatCyclotomicEquiv p).symm z ∈
        zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) (cyclotomicIntersectionIndex p F) := by
      rw [mem_zpGaloisLevel_iff_of_equiv p ℚ (ratCyclotomicZpExtension p)
        (canonicalRatCyclotomicEquiv p), ContinuousMulEquiv.apply_symm_apply]
      exact (mem_padicIntClosedLevel_iff p).mp hz
    have hmap_mem : (canonicalRatCyclotomicEquiv p).symm z ∈ H.map resHom := hmap_eq ▸ hzp
    obtain ⟨τ, hτH, hτres⟩ := hmap_mem
    obtain ⟨σ, rfl⟩ := (hconj_range τ).mp hτH
    refine ⟨(σ : Field.absoluteGaloisGroup F), ?_⟩
    change cyclotomicZpChar p F (σ : Field.absoluteGaloisGroup F) = z
    have hrestr := canonicalRatCyclotomicEquiv_restrictNormalHom p
      (conjToRatGal F e σ : Field.absoluteGaloisGroup ℚ)
    change (canonicalRatCyclotomicEquiv p) (resHom (conjToRatGal F e σ)) = _ at hrestr
    rw [cyclotomicZpChar_eq_ratCyclotomicZpChar_conj p F e σ, ← hrestr, hτres,
      ContinuousMulEquiv.apply_symm_apply]

private theorem exists_canonicalGaloisEquivZp :
    ∃ κF : Gal(CyclotomicZpExt p F/F) ≃ₜ* Multiplicative ℤ_[p],
      ∀ (σ : Gal(AlgebraicClosure F/F)) [Normal F (CyclotomicZpExt p F)],
        (p : ℤ_[p]) ^ cyclotomicIntersectionIndex p F *
          (κF (AlgEquiv.restrictNormalHom (CyclotomicZpExt p F) σ)).toAdd =
          (cyclotomicZpChar p F σ).toAdd := by
  have hHnorm : (cyclotomicZpKer p F).Normal := (cyclotomicZpChar p F).toMonoidHom.normal_ker
  have hfix := fixingSubgroup_cyclotomicZpExtension p F
  have hgal : IsGalois F (CyclotomicZpExt p F) :=
    (InfiniteGalois.normal_iff_isGalois (cyclotomicZpExtension p F)).mp (hfix ▸ hHnorm)
  have _ : Normal F (CyclotomicZpExt p F) := hgal.to_normal
  let e₀ := cyclotomicIntersectionIndex p F
  let toLevelHom : Field.absoluteGaloisGroup F →* ↥(padicIntClosedLevel p e₀) :=
    { toFun σ := ⟨cyclotomicZpChar p F σ, by
        change cyclotomicZpChar p F σ ∈ (padicIntClosedLevel p e₀).toSubgroup
        rw [← range_cyclotomicZpChar_eq_padicIntClosedLevel p F]
        exact ⟨σ, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' x y := Subtype.ext (map_mul _ x y) }
  have hsurj : Function.Surjective toLevelHom := fun ⟨z, hz⟩ ↦ by
    have hz' : z ∈ (cyclotomicZpChar p F).toMonoidHom.range := by
      rwa [range_cyclotomicZpChar_eq_padicIntClosedLevel p F]
    obtain ⟨σ, hσ⟩ := hz'
    exact ⟨σ, Subtype.ext hσ⟩
  let Habs : Subgroup (Field.absoluteGaloisGroup F) := toLevelHom.ker
  have hker_eq : Habs = (cyclotomicZpChar p F).ker := by
    ext σ
    simp [Habs, toLevelHom, Subtype.ext_iff]
  have _ : Habs.Normal := toLevelHom.normal_ker
  let ψbar := QuotientGroup.quotientKerEquivOfSurjective toLevelHom hsurj
  have hcont : Continuous ψbar := (QuotientGroup.isQuotientMap_mk Habs).continuous_iff.mpr
    (Continuous.subtype_mk (cyclotomicZpChar p F).continuous _)
  let ψbarTop := ContinuousMulEquiv.mk ψbar hcont
    (hcont.continuous_symm_of_equiv_compact_to_t2 (f := ψbar.toEquiv))
  let qEquiv := absoluteGaloisGroupQuotientEquivOfEq (K := F) (M := cyclotomicZpExtension p F)
    (hker_eq.trans hfix.symm)
  refine ⟨(qEquiv.symm.trans ψbarTop).trans (padicIntClosedLevelEquiv p e₀).symm, fun σ _ ↦ ?_⟩
  have hsymm := absoluteGaloisGroupQuotientEquivOfEq_symm_restrictNormalHom
    (K := F) (M := cyclotomicZpExtension p F) (H := Habs) (hker_eq.trans hfix.symm) σ
  have hpadic : ψbarTop (qEquiv.symm (AlgEquiv.restrictNormalHom (CyclotomicZpExt p F) σ)) =
      toLevelHom σ := by
    have hnorm_eq : (‹Normal F (CyclotomicZpExt p F)›) = hgal.to_normal := Subsingleton.elim _ _
    subst hnorm_eq
    rw [hsymm]
    rfl
  dsimp only [ContinuousMulEquiv.trans_apply]
  rw [hpadic, ← coe_toAdd_padicIntClosedLevelEquiv p e₀, ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- Existence of $\mathrm{Gal}(F_{\infty, p}/F) \simeq_{\mathrm{top}} \Gamma_{e_0}$
(`\label{thm:ctl_is_zp_extension_cyclotomic}`). -/
theorem nonempty_galoisEquivZpGaloisLevel :
    Nonempty (Gal(CyclotomicZpExt p F/F) ≃ₜ*
      ↥(zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) (cyclotomicIntersectionIndex p F))) := by
  obtain ⟨κF, _⟩ := exists_canonicalGaloisEquivZp p F
  obtain ⟨κ⟩ := (instIsZpExtensionRatCyclotomic p).nonempty_galoisEquiv
  let e₀ := cyclotomicIntersectionIndex p F
  let subEquiv : ↥(padicIntClosedLevel p e₀) ≃*
      ↥(zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) e₀) :=
    { toFun x := ⟨κ.symm x.1, by
        rw [mem_zpGaloisLevel_iff_of_equiv p ℚ (ratCyclotomicZpExtension p) κ, κ.apply_symm_apply]
        exact (mem_padicIntClosedLevel_iff p).mp x.2⟩
      invFun y := ⟨κ y.1, by
        rw [mem_padicIntClosedLevel_iff p]
        exact (mem_zpGaloisLevel_iff_of_equiv p ℚ (ratCyclotomicZpExtension p) κ).mp y.2⟩
      left_inv x := Subtype.ext (κ.apply_symm_apply x.1)
      right_inv y := Subtype.ext (κ.symm_apply_apply y.1)
      map_mul' x y := Subtype.ext (map_mul κ.symm x.1 y.1) }
  exact ⟨(κF.trans (padicIntClosedLevelEquiv p e₀)).trans (ContinuousMulEquiv.mk subEquiv
    (Continuous.subtype_mk (κ.symm.continuous.comp continuous_subtype_val) _)
    (Continuous.subtype_mk (κ.continuous.comp continuous_subtype_val) _))⟩

/-- Topological group isomorphism $\mathrm{Gal}(F_{\infty, p} / F) \simeq_{\mathrm{top}}
\Gamma_{e_0}(\mathbb{Q}_{\infty, p} / \mathbb{Q})$
(`\label{thm:ctl_is_zp_extension_cyclotomic}`). -/
@[expose] noncomputable def galoisRestrictToRatCyclotomicEquiv :
    Gal(CyclotomicZpExt p F/F) ≃ₜ*
      ↥(zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) (cyclotomicIntersectionIndex p F)) :=
  Classical.choice (nonempty_galoisEquivZpGaloisLevel p F)

/-- Every algebraic number field $F$ admits `CyclotomicZpExt p F` as its cyclotomic
$\mathbb{Z}_p$-extension (`\label{thm:ctl_is_zp_extension_cyclotomic}`). -/
scoped instance instIsZpExtensionCyclotomic : IsZpExtension p F (CyclotomicZpExt p F) where
  toIsGalois :=
    (InfiniteGalois.normal_iff_isGalois (cyclotomicZpExtension p F)).mp
      ((fixingSubgroup_cyclotomicZpExtension p F).symm ▸
        (cyclotomicZpChar p F).toMonoidHom.normal_ker)
  nonempty_galoisEquiv := let ⟨κF, _⟩ := exists_canonicalGaloisEquivZp p F
    ⟨κF⟩

private theorem exists_algClosureEquiv_extending_ratAlgClosureEmbedding :
    ∃ e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure F,
      ∀ x : F, e (ratAlgClosureEmbedding F x) = algebraMap F (AlgebraicClosure F) x := by
  let embF := ratAlgClosureEmbedding F
  let Ω : Type := AlgebraicClosure ℚ
  let _ : Algebra F Ω := embF.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ F Ω := IsScalarTower.of_algebraMap_eq' embF.comp_algebraMap.symm
  have _ : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ
  have _ : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := F) (A := Ω)
  have _ : IsAlgClosure F Ω := { isAlgClosed := inferInstance, isAlgebraic := ‹_› }
  let eF : AlgebraicClosure F ≃ₐ[F] Ω := IsAlgClosure.equiv F (AlgebraicClosure F) Ω
  let e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure F :=
    { toEquiv := eF.symm.toEquiv
      map_mul' := eF.symm.map_mul'
      map_add' := eF.symm.map_add'
      commutes' q := by
        apply eF.injective
        change eF (eF.symm (algebraMap ℚ Ω q)) = eF (algebraMap ℚ (AlgebraicClosure F) q)
        rw [eF.apply_symm_apply, IsScalarTower.algebraMap_apply ℚ F (AlgebraicClosure F) q]
        exact ((eF.commutes (algebraMap ℚ F q)).trans (embF.commutes q)).symm }
  refine ⟨e, fun x ↦ eF.injective ?_⟩
  change eF (eF.symm (embF x)) = eF (algebraMap F (AlgebraicClosure F) x)
  rw [eF.apply_symm_apply]
  exact (eF.commutes x).symm

/-- `CyclotomicZpExt p F` is $\mathbb{Q}$-isomorphic to `cyclotomicZpCompositum p F`
(`\label{thm:ctl_is_zp_extension_cyclotomic}`). -/
theorem nonempty_cyclotomicZpCompositumEquiv :
    Nonempty (CyclotomicZpExt p F ≃ₐ[ℚ] ↥(cyclotomicZpCompositum p F)) := by
  let embF := ratAlgClosureEmbedding F
  obtain ⟨e, he⟩ := exists_algClosureEquiv_extending_ratAlgClosureEmbedding F
  have hadj := cyclotomicZpExtension_eq_adjoin_ratCyclotomic p F e
  have himg : ∀ z : AlgebraicClosure ℚ,
      z ∈ cyclotomicZpCompositum p F ↔ e z ∈ cyclotomicZpExtension p F := by
    intro z
    rw [hadj]
    constructor
    · intro hz
      let target : IntermediateField ℚ (AlgebraicClosure ℚ) :=
        ((IntermediateField.adjoin F ((e : AlgebraicClosure ℚ → AlgebraicClosure F) ''
          (ratCyclotomicZpExtension p : Set (AlgebraicClosure ℚ)))).restrictScalars ℚ).comap
          e.toAlgHom
      have hsup : cyclotomicZpCompositum p F ≤ target := by
        refine sup_le ?_ (fun y hy ↦ IntermediateField.subset_adjoin F _ ⟨y, hy, rfl⟩)
        rintro _ ⟨x, rfl⟩
        change e (embF x) ∈ IntermediateField.adjoin F _
        rw [he x]
        exact (IntermediateField.adjoin F _).algebraMap_mem x
      exact hsup hz
    · intro hz
      have hleft : embF.fieldRange ≤ cyclotomicZpCompositum p F := le_sup_left
      have hright : ratCyclotomicZpExtension p ≤ cyclotomicZpCompositum p F := le_sup_right
      let mappedComp : IntermediateField F (AlgebraicClosure F) :=
        Subfield.toIntermediateField ((cyclotomicZpCompositum p F).map e.toAlgHom).toSubfield
          (fun x ↦ ⟨embF x, hleft ⟨x, rfl⟩, he x⟩)
      have hle : IntermediateField.adjoin F ((e : AlgebraicClosure ℚ → AlgebraicClosure F) ''
          (ratCyclotomicZpExtension p : Set (AlgebraicClosure ℚ))) ≤ mappedComp := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y, hright hy, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hle hz
      rwa [← e.injective hwz]
  refine ⟨AlgEquiv.ofBijective
    { toRingHom :=
        { toFun x := ⟨e.symm x.1, (himg (e.symm x.1)).mpr ((e.apply_symm_apply x.1).symm ▸ x.2)⟩
          map_one' := Subtype.ext (map_one e.symm)
          map_mul' a b := Subtype.ext (map_mul e.symm a.1 b.1)
          map_zero' := Subtype.ext (map_zero e.symm)
          map_add' a b := Subtype.ext (map_add e.symm a.1 b.1) }
      commutes' q := Subtype.ext (e.symm.commutes q) }
    ⟨fun a b hab ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val hab)),
      fun y ↦ ⟨⟨e y.1, (himg y.1).mp y.2⟩, Subtype.ext (e.symm_apply_apply y.1)⟩⟩⟩

/-- The $n$-th finite cyclic layer $F_n$ of $F_{\infty, p} / F$
(`\label{thm:ctl_cyclotomic_zp_layers}`). -/
@[expose] noncomputable def cyclotomicZpLayer (n : ℕ) : IntermediateField F (CyclotomicZpExt p F) :=
  zpLayer p F (CyclotomicZpExt p F) n

/-- Initial layer `cyclotomicZpLayer p F 0 = ⊥` (`\label{thm:ctl_cyclotomic_zp_layers}`). -/
@[simp]
theorem cyclotomicZpLayer_zero : cyclotomicZpLayer p F 0 = ⊥ :=
  zpLayer_zero p F (CyclotomicZpExt p F)

/-- Finite-dimensionality of $F_n / F$ (`\label{thm:ctl_cyclotomic_zp_layers}`). -/
scoped instance instFiniteDimensionalCyclotomicZpLayer (n : ℕ) :
    FiniteDimensional F ↥(cyclotomicZpLayer p F n) :=
  finiteDimensional_zpLayer p F (CyclotomicZpExt p F) n

/-- Every finite cyclotomic layer $F_n$ is a number field
(`\label{thm:ctl_cyclotomic_zp_layers}`). -/
scoped instance instNumberFieldCyclotomicZpLayer (n : ℕ) :
    NumberField ↥(cyclotomicZpLayer p F n) where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.trans F ↥(cyclotomicZpLayer p F n)

/-- Relative degree $[F_n : F] = p^n$ (`\label{thm:ctl_cyclotomic_zp_layers}`). -/
@[simp]
theorem finrank_cyclotomicZpLayer (n : ℕ) :
    Module.finrank F ↥(cyclotomicZpLayer p F n) = p ^ n :=
  finrank_zpLayer p F (CyclotomicZpExt p F) n

/-- Absolute degree $[F_n : \mathbb{Q}] = [F : \mathbb{Q}] \cdot p^n$
(`\label{thm:ctl_cyclotomic_zp_layers}`). -/
@[simp]
theorem finrank_rat_cyclotomicZpLayer [FiniteDimensional ℚ F] (n : ℕ) :
    Module.finrank ℚ ↥(cyclotomicZpLayer p F n) = Module.finrank ℚ F * p ^ n := by
  rw [← Module.finrank_mul_finrank ℚ F ↥(cyclotomicZpLayer p F n), finrank_cyclotomicZpLayer]

/-- When $F / \mathbb{Q}$ is abelian Galois, `CyclotomicZpExt p F` is abelian Galois over
$\mathbb{Q}$ (`\label{thm:ctl_cyclotomic_zp_layers}`). -/
scoped instance instIsAbelianGaloisCyclotomicZpExt [IsAbelianGalois ℚ F] :
    IsAbelianGalois ℚ (CyclotomicZpExt p F) := by
  have _ : IsAbelianGalois ℚ ↥(ratAlgClosureEmbedding F).fieldRange :=
    IsAbelianGalois.of_algHom (AlgEquiv.ofInjectiveField (ratAlgClosureEmbedding F)).symm.toAlgHom
  have _ : IsMulCommutative Gal(↥(ratCyclotomicZpExtension p)/ℚ) :=
    ⟨⟨mul_comm_galois_of_isZpExtension p ℚ (ratCyclotomicZpExtension p)⟩⟩
  have _ : IsAbelianGalois ℚ ↥(ratCyclotomicZpExtension p) := {}
  have _ : IsAbelianGalois ℚ ↥(cyclotomicZpCompositum p F) :=
    inferInstanceAs (IsAbelianGalois ℚ
      ↥((ratAlgClosureEmbedding F).fieldRange ⊔ ratCyclotomicZpExtension p))
  obtain ⟨eComp⟩ := nonempty_cyclotomicZpCompositumEquiv p F
  exact IsAbelianGalois.of_algHom eComp.toAlgHom

/-- When $F / \mathbb{Q}$ is abelian Galois, every layer $F_n$ is abelian Galois over $\mathbb{Q}$
(`\label{thm:ctl_cyclotomic_zp_layers}`). -/
scoped instance instIsAbelianGaloisCyclotomicZpLayer [IsAbelianGalois ℚ F] (n : ℕ) :
    IsAbelianGalois ℚ ↥(cyclotomicZpLayer p F n) :=
  IsAbelianGalois.of_algHom
    (IsScalarTower.toAlgHom ℚ ↥(cyclotomicZpLayer p F n) (CyclotomicZpExt p F))

/-- When $F / \mathbb{Q}$ is abelian Galois, every layer $F_n$ is Galois over $\mathbb{Q}$
(`\label{thm:ctl_cyclotomic_zp_layers}`). -/
scoped instance instIsGaloisRatCyclotomicZpLayer [IsAbelianGalois ℚ F] (n : ℕ) :
    IsGalois ℚ ↥(cyclotomicZpLayer p F n) :=
  (instIsAbelianGaloisCyclotomicZpLayer p F n).toIsGalois
end NumberFieldTower

/-! ### 2. Kronecker–Weber Tower Embedding and Intersection Witnesses -/
section KroneckerWeberTower
/-- Base wild cyclotomic modulus $q_p := p^{d_p}$ ($4$ for $p = 2$, $p$ for $p \neq 2$)
(`\label{lem:ctl_rat_layer_cyclotomic_embedding}`). -/
@[expose] def qModulus (p : ℕ) : ℕ := p ^ padicUnitsDepth p

/-- Expansion `qModulus p = p ^ padicUnitsDepth p`
(`\label{lem:ctl_rat_layer_cyclotomic_embedding}`). -/
theorem qModulus_eq_pow_padicUnitsDepth (p : ℕ) : qModulus p = p ^ padicUnitsDepth p := rfl

/-- At $p = 2$, `qModulus 2 = 4` (`\label{lem:ctl_rat_layer_cyclotomic_embedding}`). -/
@[simp]
theorem qModulus_two : qModulus 2 = 4 := by
  rw [qModulus, padicUnitsDepth_two]
  norm_num

/-- For $p \neq 2$, `qModulus p = p` (`\label{lem:ctl_rat_layer_cyclotomic_embedding}`). -/
theorem qModulus_of_ne_two {p : ℕ} (hp2 : p ≠ 2) : qModulus p = p := by
  rw [qModulus, padicUnitsDepth_of_ne_two hp2, pow_one]

/-- Divisibility `p ∣ qModulus p` (`\label{lem:ctl_rat_layer_cyclotomic_embedding}`). -/
theorem dvd_qModulus_prime (p : ℕ) : p ∣ qModulus p :=
  dvd_pow_self p (padicUnitsDepth_pos p).ne'

/-- Nonvanishing of `qModulus p` (`\label{lem:ctl_rat_layer_cyclotomic_embedding}`). -/
scoped instance instNeZeroQModulus (p : ℕ) [hp : Fact p.Prime] : NeZero (qModulus p) :=
  ⟨pow_ne_zero _ hp.out.ne_zero⟩

private theorem exists_pow_eq_of_mem_unitsPrincipal_depth_add (p : ℕ) [Fact p.Prime] :
    ∀ {k : ℕ} {u : ℤ_[p]ˣ}, u ∈ unitsPrincipal p (padicUnitsDepth p + k) →
      ∃ v ∈ unitsPrincipal p (padicUnitsDepth p), v ^ p ^ k = u
  | 0, u, hu => ⟨u, by simpa using hu, by simp⟩
  | k + 1, u, hu => by
      have hpos : 0 < padicUnitsDepth p + k := Nat.add_pos_left (padicUnitsDepth_pos p) k
      have htwo : p = 2 → 2 ≤ padicUnitsDepth p + k := fun h2 ↦
        (two_le_padicUnitsDepth h2).trans (Nat.le_add_right _ k)
      have hmem : u ∈ (unitsPrincipal p (padicUnitsDepth p + k)).map (powMonoidHom p) := by
        rw [map_powMonoidHom_unitsPrincipal hpos htwo]
        simpa [Nat.add_assoc] using hu
      obtain ⟨w, hw, rfl⟩ := hmem
      obtain ⟨v, hv, rfl⟩ := exists_pow_eq_of_mem_unitsPrincipal_depth_add p hw
      refine ⟨v, hv, ?_⟩
      rw [powMonoidHom_apply, ← pow_mul, ← pow_succ]

private theorem dvd_toAdd_snd_of_mem_unitsPrincipal_depth_add (p : ℕ) [Fact p.Prime] {k : ℕ}
    {u : ℤ_[p]ˣ} (hu : u ∈ unitsPrincipal p (padicUnitsDepth p + k)) :
    ∃ z : ℤ_[p], (padicIntUnitsEquivZModUnitsProd p u).2.toAdd = (p : ℤ_[p]) ^ k * z := by
  obtain ⟨v, _, rfl⟩ := exists_pow_eq_of_mem_unitsPrincipal_depth_add p hu
  refine ⟨(padicIntUnitsEquivZModUnitsProd p v).2.toAdd, ?_⟩
  have hsnd : ((padicIntUnitsEquivZModUnitsProd p v) ^ (p ^ k)).2 =
      (padicIntUnitsEquivZModUnitsProd p v).2 ^ (p ^ k) :=
    map_pow (MonoidHom.snd _ _) (padicIntUnitsEquivZModUnitsProd p v) (p ^ k)
  rw [map_pow, hsnd, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]

/-- Every rational $\mathbb{Z}_p$-layer $\mathbb{Q}_{k, p}$ embeds over $\mathbb{Q}$ into
`CyclotomicField (qModulus p * p ^ k) ℚ` (`\label{lem:ctl_rat_layer_cyclotomic_embedding}`). -/
theorem nonempty_ratZpLayer_to_cyclotomicField (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    Nonempty (↥(zpLayer p ℚ (ratCyclotomicZpExtension p) k) →ₐ[ℚ]
      CyclotomicField (qModulus p * p ^ k) ℚ) := by
  let N := qModulus p * p ^ k
  let m := padicUnitsDepth p + k
  have hNm : N = p ^ m := by
    dsimp only [N, m, qModulus]
    rw [pow_add]
  have _ : NeZero N := ⟨hNm ▸ pow_ne_zero m hp.out.ne_zero⟩
  have _ : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have _ : IsGalois ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  let embC : CyclotomicField N ℚ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let C : IntermediateField ℚ (AlgebraicClosure ℚ) := embC.fieldRange
  have _ : FiniteDimensional ℚ ↥C :=
    Module.Finite.equiv (AlgEquiv.ofInjectiveField embC).toLinearEquiv
  let Qk := (zpLayer p ℚ (ratCyclotomicZpExtension p) k).map (ratCyclotomicZpExtension p).val
  have hQk_le_C : Qk ≤ C := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup C]
    rintro _ ⟨x, hx, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    let ζC := IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)
    have hζC : IsPrimitiveRoot ζC N := IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)
    let ζ : AlgebraicClosure ℚ := embC ζC
    have hζ : IsPrimitiveRoot ζ (p ^ m) := hNm ▸ hζC.map_of_injective embC.injective
    have hσζ : σ ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ ζ ⟨ζC, rfl⟩
    let u : ℤ_[p]ˣ := localCyclotomicCharacter p ℚ σ
    have hspec : σ ζ = ζ ^ (PadicInt.toZModPow m (u : ℤ_[p])).val := by
      dsimp only [u]
      rw [localCyclotomicCharacter_apply p ℚ σ]
      exact cyclotomicCharacter.spec p σ.toRingEquiv ζ hζ.pow_eq_one
    have hpow : ζ ^ (PadicInt.toZModPow m (u : ℤ_[p])).val = ζ ^ 1 := by
      rw [pow_one, ← hspec, hσζ]
    have hrem := (hζ.isOfFinOrder (pow_ne_zero m hp.out.ne_zero)).pow_inj_mod.mp hpow
    rw [← hζ.eq_orderOf] at hrem
    have hu_mem : u ∈ unitsPrincipal p m := by
      rw [mem_unitsPrincipal_iff_toZModPow]
      have hcast := (ZMod.natCast_eq_natCast_iff _ 1 (p ^ m)).mpr hrem
      simpa [ZMod.natCast_zmod_val] using hcast
    have hdvd : ∃ z : ℤ_[p], (ratCyclotomicZpChar p σ).toAdd = (p : ℤ_[p]) ^ k * z := by
      rw [ratCyclotomicZpChar_apply p σ]
      exact dvd_toAdd_snd_of_mem_unitsPrincipal_depth_add p hu_mem
    have _ : Normal ℚ (ratCyclotomicZpExtension p) := (instIsZpExtensionRatCyclotomic p).to_normal
    have hres : AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p) σ ∈
        zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) k := by
      rw [mem_zpGaloisLevel_iff_of_equiv p ℚ (ratCyclotomicZpExtension p)
        (canonicalRatCyclotomicEquiv p)]
      have hcr := canonicalRatCyclotomicEquiv_restrictNormalHom p σ
      rwa [hcr]
    have hres_fix : AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p) σ ∈
        (zpLayer p ℚ (ratCyclotomicZpExtension p) k).fixingSubgroup := by
      rw [fixingSubgroup_zpLayer]
      exact hres
    have hfix_x := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hres_fix x hx
    have hcomm : ((AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p) σ) x :
        AlgebraicClosure ℚ) = σ x.1 :=
      AlgEquiv.restrictNormal_commutes σ (ratCyclotomicZpExtension p) x
    exact hcomm.symm.trans (congrArg Subtype.val hfix_x)
  let eC : CyclotomicField N ℚ ≃ₐ[ℚ] ↥C := AlgEquiv.ofInjectiveField embC
  let eQ := IntermediateField.equivMap (zpLayer p ℚ (ratCyclotomicZpExtension p) k)
    (ratCyclotomicZpExtension p).val
  exact ⟨(eC.symm.toAlgHom.comp (IntermediateField.inclusion hQk_le_C)).comp eQ.toAlgHom⟩

/-- Cyclotomic field transition embedding along $a \mid b$
(`\label{lem:ctl_rat_layer_cyclotomic_embedding}`). -/
theorem nonempty_cyclotomicField_dvd_algHom {a b : ℕ} [NeZero a] [NeZero b] (hab : a ∣ b) :
    Nonempty (CyclotomicField a ℚ →ₐ[ℚ] CyclotomicField b ℚ) := by
  have _ : IsCyclotomicExtension {a} ℚ (CyclotomicField a ℚ) :=
    CyclotomicField.isCyclotomicExtension a ℚ
  have _ : IsAbelianGalois ℚ (CyclotomicField a ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {a} ℚ (CyclotomicField a ℚ)
  have hdvd := (ClassFieldTheory.nonempty_algHom_cyclotomicField_iff (CyclotomicField a ℚ) a).mp
    ⟨AlgHom.id ℚ (CyclotomicField a ℚ)⟩
  exact (ClassFieldTheory.nonempty_algHom_cyclotomicField_iff (CyclotomicField a ℚ) b).mpr
    (hdvd.trans hab)

private noncomputable def algEquivFieldRange {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] (f : K →ₐ[ℚ] L) : K ≃ₐ[ℚ] ↥f.fieldRange :=
  AlgEquiv.ofBijective
    { toRingHom :=
        { toFun x := ⟨f x, ⟨x, rfl⟩⟩
          map_one' := Subtype.ext (map_one f)
          map_mul' a b := Subtype.ext (map_mul f a b)
          map_zero' := Subtype.ext (map_zero f)
          map_add' a b := Subtype.ext (map_add f a b) }
      commutes' _ := Subtype.ext (by simp) }
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩

private theorem map_cyclotomicZpLayer_eq_adjoin_ratZpLayer
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [NumberField F]
    (e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure F) (n : ℕ) :
    (cyclotomicZpLayer p F n).map (cyclotomicZpExtension p F).val = IntermediateField.adjoin F
      ((e : AlgebraicClosure ℚ → AlgebraicClosure F) ''
        ((zpLayer p ℚ (ratCyclotomicZpExtension p)
          (cyclotomicIntersectionIndex p F + n)).map (ratCyclotomicZpExtension p).val :
            Set (AlgebraicClosure ℚ))) := by
  let e₀ := cyclotomicIntersectionIndex p F
  let Ln := (cyclotomicZpLayer p F n).map (cyclotomicZpExtension p F).val
  let S : Set (AlgebraicClosure F) := (e : AlgebraicClosure ℚ → AlgebraicClosure F) ''
    ((zpLayer p ℚ (ratCyclotomicZpExtension p) (e₀ + n)).map (ratCyclotomicZpExtension p).val :
      Set (AlgebraicClosure ℚ))
  have _ : Normal F (CyclotomicZpExt p F) := (instIsZpExtensionCyclotomic p F).to_normal
  have _ : Normal ℚ (ratCyclotomicZpExtension p) := (instIsZpExtensionRatCyclotomic p).to_normal
  obtain ⟨κF, hκF⟩ := exists_canonicalGaloisEquivZp p F
  apply InfiniteGalois.IntermediateFieldEquivClosedSubgroup.injective
  apply ClosedSubgroup.toSubgroup_injective
  change Ln.fixingSubgroup = (IntermediateField.adjoin F S).fixingSubgroup
  ext σ
  have hLn_iff : σ ∈ Ln.fixingSubgroup ↔
      AlgEquiv.restrictNormalHom (CyclotomicZpExt p F) σ ∈
        zpGaloisLevel p F (CyclotomicZpExt p F) n := by
    have hfix_L := fixingSubgroup_zpLayer p F (CyclotomicZpExt p F) n
    simp only [Ln, cyclotomicZpLayer, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h
      change AlgEquiv.restrictNormalHom (CyclotomicZpExt p F) σ ∈
        (zpGaloisLevel p F (CyclotomicZpExt p F) n).toSubgroup
      rw [← hfix_L, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply Subtype.ext
      have hcomm : ((AlgEquiv.restrictNormalHom (CyclotomicZpExt p F) σ) x : AlgebraicClosure F) =
          σ x.1 := AlgEquiv.restrictNormal_commutes σ (CyclotomicZpExt p F) x
      exact hcomm.trans (h x.1 ⟨x, hx, rfl⟩)
    · rintro h _ ⟨x, hx, rfl⟩
      have h' : AlgEquiv.restrictNormalHom (CyclotomicZpExt p F) σ ∈
          (zpLayer p F (CyclotomicZpExt p F) n).fixingSubgroup := hfix_L ▸ h
      have hx' := congrArg Subtype.val ((IntermediateField.mem_fixingSubgroup_iff _ _).mp h' x hx)
      have hcomm : ((AlgEquiv.restrictNormalHom (CyclotomicZpExt p F) σ) x : AlgebraicClosure F) =
          σ x.1 := AlgEquiv.restrictNormal_commutes σ (CyclotomicZpExt p F) x
      exact hcomm.symm.trans hx'
  have hS_iff : (∀ s ∈ S, σ s = s) ↔
      AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p) (conjToRatGal F e σ) ∈
        zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) (e₀ + n) := by
    have hfix_Q := fixingSubgroup_zpLayer p ℚ (ratCyclotomicZpExtension p) (e₀ + n)
    constructor
    · intro hS
      change AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p) (conjToRatGal F e σ) ∈
        (zpGaloisLevel p ℚ (ratCyclotomicZpExtension p) (e₀ + n)).toSubgroup
      rw [← hfix_Q, IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      apply Subtype.ext
      have hcomm : ((AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p)
          (conjToRatGal F e σ)) y : AlgebraicClosure ℚ) = conjToRatGal F e σ y.1 :=
        AlgEquiv.restrictNormal_commutes (conjToRatGal F e σ) (ratCyclotomicZpExtension p) y
      rw [hcomm]
      apply e.injective
      rw [apply_conjToRatGal F e σ y.1]
      exact hS (e y.1) ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩
    · rintro hfix_rat _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have h' : AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p) (conjToRatGal F e σ) ∈
          (zpLayer p ℚ (ratCyclotomicZpExtension p) (e₀ + n)).fixingSubgroup := hfix_Q ▸ hfix_rat
      have hy' := congrArg Subtype.val ((IntermediateField.mem_fixingSubgroup_iff _ _).mp h' y hy)
      have hcomm : ((AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p)
          (conjToRatGal F e σ)) y : AlgebraicClosure ℚ) = conjToRatGal F e σ y.1 :=
        AlgEquiv.restrictNormal_commutes (conjToRatGal F e σ) (ratCyclotomicZpExtension p) y
      change σ (e y.1) = e y.1
      rw [← apply_conjToRatGal F e σ y.1]
      exact congrArg e (hcomm.symm.trans hy')
  rw [hLn_iff, mem_zpGaloisLevel_iff_of_equiv p F (CyclotomicZpExt p F) κF,
    mem_fixingSubgroup_adjoin_iff, hS_iff,
    mem_zpGaloisLevel_iff_of_equiv p ℚ (ratCyclotomicZpExtension p) (canonicalRatCyclotomicEquiv p)]
  have hcr := canonicalRatCyclotomicEquiv_restrictNormalHom p (conjToRatGal F e σ)
  change (canonicalRatCyclotomicEquiv p)
    (AlgEquiv.restrictNormalHom (ratCyclotomicZpExtension p) (conjToRatGal F e σ)) = _ at hcr
  rw [hcr, ← cyclotomicZpChar_eq_ratCyclotomicZpChar_conj p F e σ]
  have hκF_σ := hκF σ
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [← hκF_σ, hz, ← mul_assoc, ← pow_add]⟩, fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩⟩
  apply mul_left_cancel₀ (pow_ne_zero e₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  rw [hκF_σ, hz, pow_add, mul_assoc]

/-- Compositum realization of `cyclotomicZpLayer p F n` inside `CyclotomicField N ℚ`
(`\label{thm:ctl_kronecker_weber_tower}`). -/
theorem exists_layer_compositum_in_cyclotomicField
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    {f₀ : ℕ} [NeZero f₀] (ιF₀ : F →ₐ[ℚ] CyclotomicField f₀ ℚ) {N : ℕ} [NeZero N] (hfN : f₀ ∣ N)
    (n : ℕ) (hqN : qModulus p * p ^ (cyclotomicIntersectionIndex p F + n) ∣ N) :
    ∃ (ι : ↥(cyclotomicZpLayer p F n) →ₐ[ℚ] CyclotomicField N ℚ)
      (jF : CyclotomicField f₀ ℚ →ₐ[ℚ] CyclotomicField N ℚ)
      (jQ : ↥(zpLayer p ℚ (ratCyclotomicZpExtension p)
        (cyclotomicIntersectionIndex p F + n)) →ₐ[ℚ] CyclotomicField N ℚ),
      ι.fieldRange = (jF.comp ιF₀).fieldRange ⊔ jQ.fieldRange := by
  let e₀ := cyclotomicIntersectionIndex p F
  obtain ⟨jF⟩ := nonempty_cyclotomicField_dvd_algHom hfN
  obtain ⟨ιQ₀⟩ := nonempty_ratZpLayer_to_cyclotomicField p (e₀ + n)
  obtain ⟨jQ_cyc⟩ := nonempty_cyclotomicField_dvd_algHom hqN
  let jQ := jQ_cyc.comp ιQ₀
  have _ : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have _ : IsGalois ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  let embN : CyclotomicField N ℚ →ₐ[ℚ] AlgebraicClosure F := IsAlgClosed.lift
  let CN : IntermediateField ℚ (AlgebraicClosure F) := embN.fieldRange
  let eCN : CyclotomicField N ℚ ≃ₐ[ℚ] ↥CN := algEquivFieldRange embN
  obtain ⟨e, _⟩ := exists_algClosureEquiv_extending_ratAlgClosureEmbedding F
  let toF := IsScalarTower.toAlgHom ℚ F (AlgebraicClosure F)
  let MF : IntermediateField ℚ (AlgebraicClosure F) := toF.fieldRange
  have _ : Normal ℚ ↥MF := Normal.of_algEquiv (algEquivFieldRange toF)
  have hMF_eq : (embN.comp (jF.comp ιF₀)).fieldRange = MF := by
    let φF : ↥MF →ₐ[ℚ] AlgebraicClosure F :=
      (embN.comp (jF.comp ιF₀)).comp (algEquivFieldRange toF).symm.toAlgHom
    rw [← AlgHom.fieldRange_of_normal φF]
    ext z
    simp only [AlgHom.mem_fieldRange, φF, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨algEquivFieldRange toF x, by simpa using hx⟩,
      fun ⟨y, hy⟩ ↦ ⟨(algEquivFieldRange toF).symm y, hy⟩⟩
  let Qlayer := zpLayer p ℚ (ratCyclotomicZpExtension p) (e₀ + n)
  have _ : IsGalois ℚ ↥Qlayer :=
    isGalois_intermediateField_of_isZpExtension p ℚ (ratCyclotomicZpExtension p) Qlayer
  let valQ : ↥Qlayer →ₐ[ℚ] AlgebraicClosure F :=
    e.toAlgHom.comp ((ratCyclotomicZpExtension p).val.comp (IntermediateField.val Qlayer))
  let MQ : IntermediateField ℚ (AlgebraicClosure F) := valQ.fieldRange
  have _ : Normal ℚ ↥MQ := Normal.of_algEquiv (algEquivFieldRange valQ)
  have hMQ_eq : (embN.comp jQ).fieldRange = MQ := by
    let φQ : ↥MQ →ₐ[ℚ] AlgebraicClosure F :=
      (embN.comp jQ).comp (algEquivFieldRange valQ).symm.toAlgHom
    rw [← AlgHom.fieldRange_of_normal φQ]
    ext z
    simp only [AlgHom.mem_fieldRange, φQ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨algEquivFieldRange valQ x, by simpa using hx⟩,
      fun ⟨y, hy⟩ ↦ ⟨(algEquivFieldRange valQ).symm y, hy⟩⟩
  let Ln : IntermediateField F (AlgebraicClosure F) :=
    (cyclotomicZpLayer p F n).map (cyclotomicZpExtension p F).val
  have hLn_adjoin := map_cyclotomicZpLayer_eq_adjoin_ratZpLayer p F e n
  have hMQ_carrier : (MQ : Set (AlgebraicClosure F)) =
      (e : AlgebraicClosure ℚ → AlgebraicClosure F) ''
        ((Qlayer.map (ratCyclotomicZpExtension p).val : IntermediateField ℚ (AlgebraicClosure ℚ)) :
          Set (AlgebraicClosure ℚ)) := by
    ext z
    simp only [MQ, valQ, SetLike.mem_coe, AlgHom.mem_fieldRange, AlgHom.comp_apply, Set.mem_image]
    exact ⟨fun ⟨x, hxz⟩ ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩, hxz⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hyz⟩ ↦ ⟨⟨y, hy⟩, hyz⟩⟩
  have hLn_eq_sup : Ln.restrictScalars ℚ = MF ⊔ MQ := by
    apply le_antisymm
    · have hMF_le : MF ≤ MF ⊔ MQ := le_sup_left
      have hMQ_le : MQ ≤ MF ⊔ MQ := le_sup_right
      let supF : IntermediateField F (AlgebraicClosure F) :=
        Subfield.toIntermediateField (MF ⊔ MQ).toSubfield (fun x ↦ hMF_le ⟨x, rfl⟩)
      have hadj_le : Ln ≤ supF := by
        dsimp only [Ln]
        rw [hLn_adjoin, IntermediateField.adjoin_le_iff, ← hMQ_carrier]
        exact fun _ hz ↦ hMQ_le hz
      exact fun _ hz ↦ hadj_le hz
    · refine sup_le (fun _ ⟨x, hx⟩ ↦ hx ▸ Ln.algebraMap_mem x) (fun z hz ↦ ?_)
      change z ∈ (cyclotomicZpLayer p F n).map (cyclotomicZpExtension p F).val
      rw [hLn_adjoin]
      exact IntermediateField.subset_adjoin F _ (hMQ_carrier ▸ hz)
  have hLn_le_CN : Ln.restrictScalars ℚ ≤ CN := hLn_eq_sup ▸ sup_le
    (hMF_eq ▸ fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨(jF.comp ιF₀) x, rfl⟩)
    (hMQ_eq ▸ fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨jQ x, rfl⟩)
  let eL : ↥(cyclotomicZpLayer p F n) ≃ₐ[ℚ] ↥(Ln.restrictScalars ℚ) :=
    { toEquiv := (IntermediateField.equivMap (cyclotomicZpLayer p F n)
        (cyclotomicZpExtension p F).val).toEquiv
      map_mul' a b := Subtype.ext (map_mul _ a b)
      map_add' a b := Subtype.ext (map_add _ a b)
      commutes' q := Subtype.ext (map_ratCast _ q) }
  let ι := (eCN.symm.toAlgHom.comp (IntermediateField.inclusion hLn_le_CN)).comp eL.toAlgHom
  refine ⟨ι, jF, jQ, ?_⟩
  have hmap_inj : Function.Injective (IntermediateField.map embN) := by
    intro A B hAB
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hmem : embN x ∈ A.map embN := ⟨x, hx, rfl⟩
      rw [hAB] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      rwa [← embN.injective hyx]
    · have hmem : embN x ∈ B.map embN := ⟨x, hx, rfl⟩
      rw [← hAB] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      rwa [← embN.injective hyx]
  apply hmap_inj
  have hmap_range : ∀ {D : Type} [Field D] [Algebra ℚ D]
      (g : D →ₐ[ℚ] CyclotomicField N ℚ), g.fieldRange.map embN = (embN.comp g).fieldRange := by
    intro D _ _ g
    ext z
    simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply]
    exact ⟨fun ⟨_, ⟨x, hxw⟩, hwz⟩ ↦ ⟨x, hwz ▸ congrArg embN hxw⟩,
      fun ⟨x, hxz⟩ ↦ ⟨g x, ⟨x, rfl⟩, hxz⟩⟩
  rw [hmap_range ι]
  have hι_comp : embN.comp ι = (Ln.restrictScalars ℚ).val.comp eL.toAlgHom := by
    ext x
    exact congrArg Subtype.val
      (eCN.apply_symm_apply ⟨(eL x : AlgebraicClosure F), hLn_le_CN (eL x).2⟩)
  have hrange_eL : ((Ln.restrictScalars ℚ).val.comp eL.toAlgHom).fieldRange =
      Ln.restrictScalars ℚ := by
    ext z
    simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (eL x).2, fun hz ↦ ⟨eL.symm ⟨z, hz⟩, by simp⟩⟩
  rw [hι_comp, hrange_eL, hLn_eq_sup, ← hMF_eq, ← hMQ_eq, ← hmap_range (jF.comp ιF₀),
    ← hmap_range jQ]
  refine le_antisymm (sup_le (IntermediateField.map_mono embN le_sup_left)
    (IntermediateField.map_mono embN le_sup_right)) ?_
  rintro _ ⟨w, hw, rfl⟩
  let preSub := (((jF.comp ιF₀).fieldRange.map embN) ⊔ (jQ.fieldRange.map embN)).comap embN
  have hL1 : (jF.comp ιF₀).fieldRange.map embN ≤
      ((jF.comp ιF₀).fieldRange.map embN) ⊔ (jQ.fieldRange.map embN) := le_sup_left
  have hL2 : jQ.fieldRange.map embN ≤
      ((jF.comp ιF₀).fieldRange.map embN) ⊔ (jQ.fieldRange.map embN) := le_sup_right
  exact (sup_le (fun u hu ↦ hL1 ⟨u, hu, rfl⟩) (fun u hu ↦ hL2 ⟨u, hu, rfl⟩) : _ ≤ preSub) hw

private theorem totient_mul_prime_pow {m p : ℕ} (_hp : p.Prime) (hpm : p ∣ m) :
    ∀ n : ℕ, (m * p ^ n).totient = m.totient * p ^ n
  | 0 => by simp
  | n + 1 => by
      have hdvd : p ∣ m * p ^ n := hpm.trans (dvd_mul_right m (p ^ n))
      have hmul : m * p ^ (n + 1) = p * (m * p ^ n) := by
        rw [pow_succ]
        ring
      rw [hmul, Nat.totient_mul_of_dvd hdvd, totient_mul_prime_pow _hp hpm n]
      ring

/-- Kronecker–Weber embedding along the cyclotomic $\mathbb{Z}_p$-tower with constant relative
cyclotomic degree $1 \le d \le \varphi(m)$ (`\label{thm:ctl_kronecker_weber_tower}`). -/
theorem exists_cyclotomicField_tower_embedding
    (p : ℕ) [hp : Fact p.Prime] (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F] :
    ∃ (m : ℕ) (_ : NeZero m) (d : ℕ),
      p ∣ m ∧ (p = 2 → 4 ∣ m) ∧ 1 ≤ d ∧ d ≤ m.totient ∧
        ∀ n : ℕ, ∃ ι : ↥(cyclotomicZpLayer p F n) →ₐ[ℚ] CyclotomicField (m * p ^ n) ℚ,
          Module.finrank ↥ι.fieldRange (CyclotomicField (m * p ^ n) ℚ) = d := by
  obtain ⟨f₀, hf₀, ⟨ιF₀⟩⟩ := ClassFieldTheory.kroneckerWeber F
  let _ : NeZero f₀ := ⟨hf₀⟩
  let e₀ := cyclotomicIntersectionIndex p F
  let m := Nat.lcm f₀ (qModulus p * p ^ e₀)
  have hm0 : m ≠ 0 := Nat.lcm_ne_zero hf₀
    (mul_ne_zero (NeZero.ne (qModulus p)) (pow_ne_zero e₀ hp.out.ne_zero))
  let _ : NeZero m := ⟨hm0⟩
  have hpm : p ∣ m :=
    (dvd_qModulus_prime p).trans ((dvd_mul_right _ _).trans (Nat.dvd_lcm_right _ _))
  have h4m : p = 2 → 4 ∣ m := by
    rintro rfl
    have h4 : 4 ∣ qModulus 2 * 2 ^ e₀ := by
      rw [qModulus_two]
      exact dvd_mul_right 4 (2 ^ e₀)
    exact h4.trans (Nat.dvd_lcm_right _ _)
  have hex_ι : ∀ n : ℕ,
      Nonempty (↥(cyclotomicZpLayer p F n) →ₐ[ℚ] CyclotomicField (m * p ^ n) ℚ) := by
    intro n
    have _ : NeZero (m * p ^ n) := ⟨mul_ne_zero hm0 (pow_ne_zero n hp.out.ne_zero)⟩
    have hfN : f₀ ∣ m * p ^ n := (Nat.dvd_lcm_left _ _).trans (dvd_mul_right m (p ^ n))
    have hqN : qModulus p * p ^ (e₀ + n) ∣ m * p ^ n := by
      rw [pow_add, ← mul_assoc]
      exact Nat.mul_dvd_mul_right (Nat.dvd_lcm_right _ _) (p ^ n)
    obtain ⟨ι, _, _, _⟩ := exists_layer_compositum_in_cyclotomicField p F ιF₀ hfN n hqN
    exact ⟨ι⟩
  obtain ⟨ι₀⟩ := hex_ι 0
  have h0_eq : m * p ^ 0 = m := by simp
  let ι₀' : ↥(cyclotomicZpLayer p F 0) →ₐ[ℚ] CyclotomicField m ℚ := h0_eq ▸ ι₀
  let d := Module.finrank ↥ι₀'.fieldRange (CyclotomicField m ℚ)
  have _ : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hmul₀ : Module.finrank ℚ F * d = m.totient := by
    have htw := Module.finrank_mul_finrank ℚ ↥ι₀'.fieldRange (CyclotomicField m ℚ)
    have hrng : Module.finrank ℚ ↥ι₀'.fieldRange = Module.finrank ℚ F := by
      rw [← LinearEquiv.finrank_eq (algEquivFieldRange ι₀').toLinearEquiv,
        finrank_rat_cyclotomicZpLayer, pow_zero, mul_one]
    rw [hrng, IsCyclotomicExtension.finrank (CyclotomicField m ℚ)
      (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hm0))] at htw
    exact htw
  have hd_pos : 1 ≤ d := by
    have htot_pos : 0 < m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)
    by_contra hd0
    have hd_zero : d = 0 := by omega
    rw [hd_zero, mul_zero] at hmul₀
    omega
  have hd_le : d ≤ m.totient :=
    hmul₀ ▸ Nat.le_mul_of_pos_left d (Module.finrank_pos (R := ℚ) (M := F))
  refine ⟨m, ⟨hm0⟩, d, hpm, h4m, hd_pos, hd_le, fun n ↦ ?_⟩
  obtain ⟨ιn⟩ := hex_ι n
  refine ⟨ιn, ?_⟩
  let N := m * p ^ n
  have hN0 : N ≠ 0 := mul_ne_zero hm0 (pow_ne_zero n hp.out.ne_zero)
  have _ : NeZero N := ⟨hN0⟩
  have _ : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have htw_n := Module.finrank_mul_finrank ℚ ↥ιn.fieldRange (CyclotomicField N ℚ)
  have hrng_n : Module.finrank ℚ ↥ιn.fieldRange = Module.finrank ℚ F * p ^ n := by
    rw [← LinearEquiv.finrank_eq (algEquivFieldRange ιn).toLinearEquiv,
      finrank_rat_cyclotomicZpLayer]
  rw [hrng_n, IsCyclotomicExtension.finrank (CyclotomicField N ℚ)
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hN0)),
    totient_mul_prime_pow hp.out hpm n, ← hmul₀] at htw_n
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Module.finrank_pos (R := ℚ) (M := F)) (pow_pos hp.out.pos n))
  linear_combination htw_n
end KroneckerWeberTower
section IntersectionWitnesses
variable (p : ℕ) [Fact p.Prime]
/-- Every finite layer $\mathbb{Q}_{k, p}$ of `ratCyclotomicZpExtension p` is a number field
(`\label{prop:ctl_intersection_witnesses}`). -/
scoped instance instNumberFieldRatZpLayer (k : ℕ) :
    NumberField ↥(zpLayer p ℚ (ratCyclotomicZpExtension p) k) where
  to_charZero := inferInstance
  to_finiteDimensional := finiteDimensional_zpLayer p ℚ (ratCyclotomicZpExtension p) k

/-- For $F = \mathbb{Q}$, $I_{p, \mathbb{Q}} = \bot$ (`\label{prop:ctl_intersection_witnesses}`). -/
@[simp]
theorem cyclotomicZpIntersection_rat : cyclotomicZpIntersection p ℚ = ⊥ := by
  ext x
  rw [mem_cyclotomicZpIntersection_iff_of_algHom p ℚ (Algebra.ofId ℚ (AlgebraicClosure ℚ)) x,
    IntermediateField.mem_bot, AlgHom.mem_fieldRange]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, Subtype.ext hq⟩, fun ⟨q, hq⟩ ↦ ⟨q, congrArg Subtype.val hq⟩⟩

/-- For $F = \mathbb{Q}$, $e_0(p, \mathbb{Q}) = 0$ (`\label{prop:ctl_intersection_witnesses}`). -/
@[simp]
theorem cyclotomicIntersectionIndex_rat : cyclotomicIntersectionIndex p ℚ = 0 := by
  rw [eq_cyclotomicIntersectionIndex_iff, cyclotomicZpIntersection_rat, zpLayer_zero]

/-- For $F = \mathbb{Q}_{1, p}$, $I_{p, \mathbb{Q}_{1, p}} = \mathbb{Q}_{1, p}$
(`\label{prop:ctl_intersection_witnesses}`). -/
theorem cyclotomicZpIntersection_ratLayer_one :
    cyclotomicZpIntersection p ↥(zpLayer p ℚ (ratCyclotomicZpExtension p) 1) =
      zpLayer p ℚ (ratCyclotomicZpExtension p) 1 := by
  let L₁ := zpLayer p ℚ (ratCyclotomicZpExtension p) 1
  let ι : ↥L₁ →ₐ[ℚ] AlgebraicClosure ℚ :=
    (ratCyclotomicZpExtension p).val.comp (IntermediateField.val L₁)
  ext x
  rw [mem_cyclotomicZpIntersection_iff_of_algHom p ↥L₁ ι x, AlgHom.mem_fieldRange]
  exact ⟨fun ⟨y, hy⟩ ↦ (Subtype.ext hy : y.1 = x) ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- For $F = \mathbb{Q}_{1, p}$, $e_0(p, \mathbb{Q}_{1, p}) = 1$
(`\label{prop:ctl_intersection_witnesses}`). -/
@[simp]
theorem cyclotomicIntersectionIndex_ratLayer_one :
    cyclotomicIntersectionIndex p ↥(zpLayer p ℚ (ratCyclotomicZpExtension p) 1) = 1 := by
  rw [eq_cyclotomicIntersectionIndex_iff, cyclotomicZpIntersection_ratLayer_one]

/-- Degree $[I_{p, \mathbb{Q}_{1, p}} : \mathbb{Q}] = p$
(`\label{prop:ctl_intersection_witnesses}`). -/
theorem finrank_cyclotomicZpIntersection_ratLayer_one :
    Module.finrank ℚ ↥(cyclotomicZpIntersection p
      ↥(zpLayer p ℚ (ratCyclotomicZpExtension p) 1)) = p := by
  rw [finrank_cyclotomicZpIntersection, cyclotomicIntersectionIndex_ratLayer_one, pow_one]
end IntersectionWitnesses
end PaperLib.Iwasawa.CyclotomicTower
