/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.BarInvolution
public import PaperLib.Algebra.QuantumGroup.QuantumTorus.LatticeTorus
public import PaperLib.RingTheory.OreLocalization.LeftOreDomain

import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Goldie Skew Fraction Fields of Arbitrary-Rank Free Lattice Quantum Tori

This module extends `PaperLib.Algebra.QuantumGroup.QuantumTorus.LatticeTorus` and
`PaperLib.Algebra.QuantumGroup.QuantumTorus.BarInvolution` from finite-rank free lattices to
arbitrary `[Module.Free ℤ Λ]` lattices:

1. **Arbitrary-rank Ore domains and Goldie skew fraction fields**:
   Lifting `isDomain_of_free_finite` and `isLeftOreDomain_of_free_finite` to arbitrary
   `[Module.Free ℤ Λ]`, forming `FreeSkewFrac hω v`, and providing universal lifts
   (`ofFreeTorus`, `liftFreeSkewFracRingHom`, `liftFreeSkewFracAlgHom`,
   `liftFreeSkewFracAlgEquiv`, `congrFreeSkewFracAlgEquiv`).
2. **Bar-twist anti-involutions on skew fraction fields**:
   Extending `barTwistHom` and `barTwistEquiv` to `barTwistFreeSkewFracHom`,
   `barTwistFreeSkewFrac`, and `barTwistFreeSkewFracEquiv`.
3. **Infinite-rank noncommutative witness**:
   `stdInfForm` on `ℕ →₀ ℤ`, proving `IsAlternatingForm`, `IsDomain`, `IsLeftOreDomain`, and
   noncommutativity.
-/

public section

namespace QuantumTorus

namespace LatticeTorus

open MulOpposite
open scoped nonZeroDivisors

section ArbitraryFreeOre

variable {Λ R : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [CommRing R]

private noncomputable def finsetBasisEmb (S : Finset (Module.Free.ChooseBasisIndex ℤ Λ)) :
    (S → ℤ) →ₗ[ℤ] Λ where
  toFun c := ∑ i : S, c i • Module.Free.chooseBasis ℤ Λ i.1
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' k c := by simp [Finset.smul_sum, smul_smul]

private theorem finsetBasisEmb_injective (S : Finset (Module.Free.ChooseBasisIndex ℤ Λ)) :
    Function.Injective (finsetBasisEmb (Λ := Λ) S) := by
  rw [injective_iff_map_eq_zero]
  intro c hc; ext i
  let b := Module.Free.chooseBasis ℤ Λ
  let φ : Λ →ₗ[ℤ] ℤ := (Finsupp.lapply i.1).comp b.repr.toLinearMap
  have hc' : ∑ j : S, c j • b j.1 = 0 := hc
  have hr : φ (∑ j : S, c j • b j.1) = 0 := by rw [hc', map_zero]
  simp only [map_sum, map_smul, smul_eq_mul] at hr
  have hsingle : ∀ j : S, φ (b j.1) = if j = i then 1 else 0 := fun j ↦ by
    change (b.repr (b j.1)) i.1 = _
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs with hij hji hji
    · rfl
    · exact absurd (Subtype.ext hij) hji
    · exact absurd (congrArg Subtype.val hji) hij
    · rfl
  simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hr
  exact hr

private noncomputable def pullForm (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ)
    (S : Finset (Module.Free.ChooseBasisIndex ℤ Λ)) :
    (S → ℤ) →ₗ[ℤ] (S → ℤ) →ₗ[ℤ] ℤ :=
  (ω.compl₂ (finsetBasisEmb S)).comp (finsetBasisEmb S)

private theorem pullForm_apply (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ)
    (S : Finset (Module.Free.ChooseBasisIndex ℤ Λ)) (x y : S → ℤ) :
    ω (finsetBasisEmb S x) (finsetBasisEmb S y) = pullForm ω S x y := rfl

private theorem mem_range_mapAlgHom_finset {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} (v : Rˣ)
    (S : Finset (Module.Free.ChooseBasisIndex ℤ Λ)) (f : LatticeTorus ω v)
    (hf : ∀ a ∈ f.toFinsupp.support,
      ((Module.Free.chooseBasis ℤ Λ).repr a).support ⊆ S) :
    f ∈ Set.range (mapAlgHom (R := R) v (finsetBasisEmb S) (pullForm_apply ω S)) := by
  let b := Module.Free.chooseBasis ℤ Λ
  have hmon : ∀ a : Λ, (b.repr a).support ⊆ S →
      (monomial a : LatticeTorus ω v) ∈
        Set.range (mapAlgHom (R := R) v (finsetBasisEmb S) (pullForm_apply ω S)) := by
    intro a ha
    refine ⟨monomial (fun i : S ↦ b.repr a i.1), ?_⟩
    rw [mapAlgHom_monomial]
    congr 1
    change ∑ i : S, b.repr a i.1 • b i.1 = a
    rw [Finset.sum_coe_sort S (fun i ↦ b.repr a i • b i)]
    have hsum : ∑ i ∈ S, b.repr a i • b i = ∑ i ∈ (b.repr a).support, b.repr a i • b i := by
      refine (Finset.sum_subset ha fun i _ hi ↦ ?_).symm
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    rw [hsum]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr a
  rw [eq_sum_toFinsupp f, Finsupp.sum]
  exact Subalgebra.sum_mem
    (mapAlgHom (R := R) v (finsetBasisEmb S) (pullForm_apply ω S)).range fun a ha ↦
      Subalgebra.smul_mem _ (hmon a (hf a ha)) _

/-- Over any commutative domain `R`, `LatticeTorus ω v` on an arbitrary free `ℤ`-module `Λ`
is a domain (`IsDomain`). -/
theorem isDomain_of_free [IsDomain R] {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ}
    (hω : IsAlternatingForm ω) (v : Rˣ) :
    IsDomain (LatticeTorus ω v) := by
  classical
  have : Nontrivial (LatticeTorus ω v) := inferInstance
  have : NoZeroDivisors (LatticeTorus ω v) := ⟨fun {f g} hfg ↦ by
    let b := Module.Free.chooseBasis ℤ Λ
    let S := (f.toFinsupp.support ∪ g.toFinsupp.support).biUnion fun a ↦ (b.repr a).support
    have hSf : ∀ a ∈ f.toFinsupp.support, (b.repr a).support ⊆ S := fun a ha ↦
      Finset.subset_biUnion_of_mem (fun a ↦ (b.repr a).support) (Finset.mem_union_left _ ha)
    have hSg : ∀ a ∈ g.toFinsupp.support, (b.repr a).support ⊆ S := fun a ha ↦
      Finset.subset_biUnion_of_mem (fun a ↦ (b.repr a).support) (Finset.mem_union_right _ ha)
    obtain ⟨f₀, hf₀⟩ := mem_range_mapAlgHom_finset v S f hSf
    obtain ⟨g₀, hg₀⟩ := mem_range_mapAlgHom_finset v S g hSg
    let emb := mapAlgHom (R := R) v (finsetBasisEmb S) (pullForm_apply ω S)
    have hemb_inj : Function.Injective emb :=
      mapAlgHom_injective v (finsetBasisEmb S) (pullForm_apply ω S) (finsetBasisEmb_injective S)
    have _hd : IsDomain (LatticeTorus (pullForm ω S) v) :=
      isDomain_of_free_finite (hω.comp (finsetBasisEmb S)) v
    have hprod : emb (f₀ * g₀) = emb 0 := by rw [map_mul, hf₀, hg₀, hfg, map_zero]
    rcases eq_zero_or_eq_zero_of_mul_eq_zero (hemb_inj hprod) with rfl | rfl
    · left; rw [← hf₀, map_zero]
    · right; rw [← hg₀, map_zero]⟩
  exact NoZeroDivisors.to_isDomain (LatticeTorus ω v)

/-- Over any commutative Noetherian domain `R`, `LatticeTorus ω v` on an arbitrary free `ℤ`-module
`Λ` with an alternating form `ω` is a left Ore domain (`IsLeftOreDomain`). -/
theorem isLeftOreDomain_of_free [IsDomain R] [IsNoetherianRing R]
    {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} (hω : IsAlternatingForm ω) (v : Rˣ) :
    IsLeftOreDomain (LatticeTorus ω v) := by
  classical
  have : IsDomain (LatticeTorus ω v) := isDomain_of_free hω v
  refine isLeftOreDomain_iff_exists_mul_eq.mpr fun a b ha hb ↦ ?_
  let bℤ := Module.Free.chooseBasis ℤ Λ
  let S := (a.toFinsupp.support ∪ b.toFinsupp.support).biUnion fun x ↦ (bℤ.repr x).support
  have hSa : ∀ x ∈ a.toFinsupp.support, (bℤ.repr x).support ⊆ S := fun x hx ↦
    Finset.subset_biUnion_of_mem (fun x ↦ (bℤ.repr x).support) (Finset.mem_union_left _ hx)
  have hSb : ∀ x ∈ b.toFinsupp.support, (bℤ.repr x).support ⊆ S := fun x hx ↦
    Finset.subset_biUnion_of_mem (fun x ↦ (bℤ.repr x).support) (Finset.mem_union_right _ hx)
  obtain ⟨a₀, ha₀⟩ := mem_range_mapAlgHom_finset v S a hSa
  obtain ⟨b₀, hb₀⟩ := mem_range_mapAlgHom_finset v S b hSb
  let emb := mapAlgHom (R := R) v (finsetBasisEmb S) (pullForm_apply ω S)
  have hemb_inj : Function.Injective emb :=
    mapAlgHom_injective v (finsetBasisEmb S) (pullForm_apply ω S) (finsetBasisEmb_injective S)
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ ha (by rw [← ha₀, h0, map_zero])
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ hb (by rw [← hb₀, h0, map_zero])
  have horeS : IsLeftOreDomain (LatticeTorus (pullForm ω S) v) :=
    isLeftOreDomain_of_free_finite (hω.comp (finsetBasisEmb S)) v
  obtain ⟨r₀, s₀, hr₀, hs₀, heq⟩ := horeS.exists_mul_eq ha₀_ne hb₀_ne
  refine ⟨emb r₀, emb s₀, ?_, ?_, ?_⟩
  · exact fun h0 ↦ hr₀ (hemb_inj (h0.trans (map_zero emb).symm))
  · exact fun h0 ↦ hs₀ (hemb_inj (h0.trans (map_zero emb).symm))
  · rw [← ha₀, ← hb₀, ← map_mul, ← map_mul, heq]

/-- Canonical `OreLocalization.OreSet` structure on `(LatticeTorus ω v)⁰` for an arbitrary free
`ℤ`-module `Λ`, alternating form `ω`, and commutative Noetherian domain `R`. -/
@[instance_reducible]
noncomputable def oreSetOfFree [IsDomain R] [IsNoetherianRing R]
    {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} (hω : IsAlternatingForm ω) (v : Rˣ) :
    OreLocalization.OreSet (LatticeTorus ω v)⁰ :=
  (isLeftOreDomain_of_free hω v).oreSetNonZeroDivisors

/-- Definitional unfolding of `oreSetOfFree`. -/
theorem oreSetOfFree_def [IsDomain R] [IsNoetherianRing R]
    {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} (hω : IsAlternatingForm ω) (v : Rˣ) :
    oreSetOfFree hω v = (isLeftOreDomain_of_free hω v).oreSetNonZeroDivisors := by
  with_unfolding_all rfl

/-- Goldie skew fraction division ring `FreeSkewFrac hω v = Q(LatticeTorus ω v)` of a lattice
quantum torus on an arbitrary free `ℤ`-module `Λ` over a commutative Noetherian domain `R`. -/
abbrev FreeSkewFrac [IsDomain R] [IsNoetherianRing R]
    {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} (hω : IsAlternatingForm ω) (v : Rˣ) : Type _ :=
  @GoldieQuotient (LatticeTorus ω v) _ (oreSetOfFree hω v)

/-- `DivisionRing` instance on `FreeSkewFrac hω v`. -/
noncomputable instance instDivisionRingFreeSkewFrac [IsDomain R] [IsNoetherianRing R]
    {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} (hω : IsAlternatingForm ω) (v : Rˣ) :
    DivisionRing (FreeSkewFrac hω v) :=
  let _ := isDomain_of_free hω v; let _ := oreSetOfFree hω v; inferInstance

/-- `Algebra R` instance on `FreeSkewFrac hω v`. -/
noncomputable instance instAlgebraFreeSkewFrac [IsDomain R] [IsNoetherianRing R]
    {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} (hω : IsAlternatingForm ω) (v : Rˣ) :
    Algebra R (FreeSkewFrac hω v) :=
  let _ := oreSetOfFree hω v; inferInstance

section FreeTorusEmbed

variable [IsDomain R] [IsNoetherianRing R] {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ}
  (hω : IsAlternatingForm ω) (v : Rˣ)

/-- Canonical injective `R`-algebra embedding `LatticeTorus ω v →ₐ[R] FreeSkewFrac hω v`. -/
noncomputable def ofFreeTorus : LatticeTorus ω v →ₐ[R] FreeSkewFrac hω v :=
  let _ := oreSetOfFree hω v
  { toRingHom := OreLocalization.numeratorRingHom
    commutes' := fun _ ↦ rfl }

/-- Ring-homomorphism unfolding of `ofFreeTorus`. -/
theorem ofFreeTorus_def :
    (ofFreeTorus hω v).toRingHom =
      @OreLocalization.numeratorRingHom (LatticeTorus ω v) _ (LatticeTorus ω v)⁰
        (oreSetOfFree hω v) := by with_unfolding_all rfl

/-- Fraction representation of `ofFreeTorus hω v x`. -/
theorem ofFreeTorus_apply (x : LatticeTorus ω v) :
    ofFreeTorus hω v x =
      let _ := oreSetOfFree hω v
      (x /ₒ (1 : (LatticeTorus ω v)⁰) : FreeSkewFrac hω v) := by with_unfolding_all rfl

/-- `ofFreeTorus hω v` is injective. -/
theorem ofFreeTorus_injective : Function.Injective (ofFreeTorus hω v) := by
  let _ := isDomain_of_free hω v; let _ := oreSetOfFree hω v
  exact GoldieQuotient.numeratorRingHom_injective

/-- `ofFreeTorus hω v` is a left Ore localization at `(LatticeTorus ω v)⁰`. -/
theorem isLeftOreLocalization_ofFreeTorus :
    OreLocalization.IsLeftOreLocalization (LatticeTorus ω v)⁰ (ofFreeTorus hω v).toRingHom := by
  let _ := isDomain_of_free hω v; let _ := oreSetOfFree hω v
  exact GoldieQuotient.isLeftOreLocalization_numeratorRingHom

/-- Clearing an Ore denominator on the left via `ofFreeTorus`. -/
theorem ofFreeTorus_mul_oreDiv (a : LatticeTorus ω v) (s : (LatticeTorus ω v)⁰) :
    let _ := oreSetOfFree hω v
    ofFreeTorus hω v (s : LatticeTorus ω v) * (a /ₒ s : FreeSkewFrac hω v) =
      ofFreeTorus hω v a := by
  let _ := oreSetOfFree hω v
  exact GoldieQuotient.numeratorRingHom_mul_oreDiv a s

end FreeTorusEmbed

end ArbitraryFreeOre

section LiftFreeSkewFrac

variable {Λ₁ Λ₂ R : Type*} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [CommRing R] [IsDomain R] [IsNoetherianRing R]
  {ω₁ : Λ₁ →ₗ[ℤ] Λ₁ →ₗ[ℤ] ℤ} {ω₂ : Λ₂ →ₗ[ℤ] Λ₂ →ₗ[ℤ] ℤ}

omit [Module.Free ℤ Λ₁] in
/-- Monoid homomorphism mapping regular elements `(LatticeTorus ω₁ v)⁰` to units
`(FreeSkewFrac hω₂ v)ˣ` along any injective `R`-algebra homomorphism `f`. -/
noncomputable def freeSkewFracDenomUnit (hω₂ : IsAlternatingForm ω₂) (v : Rˣ)
    (f : LatticeTorus ω₁ v →ₐ[R] FreeSkewFrac hω₂ v) (hinj : Function.Injective f) :
    (LatticeTorus ω₁ v)⁰ →* (FreeSkewFrac hω₂ v)ˣ :=
  let _ : DivisionRing (FreeSkewFrac hω₂ v) := instDivisionRingFreeSkewFrac hω₂ v
  { toFun := fun s ↦ Units.mk0 (f s) fun h0 ↦
      nonZeroDivisors.coe_ne_zero s (hinj (h0.trans f.map_zero.symm))
    map_one' := Units.ext f.map_one
    map_mul' := fun s₁ s₂ ↦ Units.ext (f.map_mul s₁ s₂) }

omit [Module.Free ℤ Λ₁] in
/-- Specification equation for `freeSkewFracDenomUnit`. -/
theorem freeSkewFracDenomUnit_spec (hω₂ : IsAlternatingForm ω₂) (v : Rˣ)
    (f : LatticeTorus ω₁ v →ₐ[R] FreeSkewFrac hω₂ v) (hinj : Function.Injective f)
    (s : (LatticeTorus ω₁ v)⁰) :
    f.toRingHom s =
      ((freeSkewFracDenomUnit hω₂ v f hinj s : (FreeSkewFrac hω₂ v)ˣ) : FreeSkewFrac hω₂ v) := by
  with_unfolding_all rfl

/-- Universal ring homomorphism lift `FreeSkewFrac hω₁ v →+* B` from any ring homomorphism
`f : LatticeTorus ω₁ v →+* B` sending regular elements `(LatticeTorus ω₁ v)⁰` to units in `B`. -/
noncomputable def liftFreeSkewFracRingHom {B : Type*} [Semiring B]
    (hω₁ : IsAlternatingForm ω₁) (v : Rˣ) (f : LatticeTorus ω₁ v →+* B)
    (hf : ∀ s : (LatticeTorus ω₁ v)⁰, IsUnit (f s)) :
    FreeSkewFrac hω₁ v →+* B :=
  let _ := oreSetOfFree hω₁ v
  OreLocalization.universalHom f
    { toFun := fun s ↦ (hf s).unit
      map_one' := Units.ext (by simp)
      map_mul' := fun s₁ s₂ ↦ Units.ext (by simp) }
    fun _ ↦ rfl

/-- Unapplied definitional unfolding of `liftFreeSkewFracRingHom`. -/
theorem liftFreeSkewFracRingHom_def {B : Type*} [Semiring B]
    (hω₁ : IsAlternatingForm ω₁) (v : Rˣ) (f : LatticeTorus ω₁ v →+* B)
    (hf : ∀ s : (LatticeTorus ω₁ v)⁰, IsUnit (f s)) :
    liftFreeSkewFracRingHom hω₁ v f hf =
      let _ := oreSetOfFree hω₁ v
      OreLocalization.universalHom f
        { toFun := fun s ↦ (hf s).unit
          map_one' := Units.ext (by simp)
          map_mul' := fun s₁ s₂ ↦ Units.ext (by simp) }
        fun _ ↦ rfl := by
  with_unfolding_all rfl

/-- Evaluation of `liftFreeSkewFracRingHom` on a left Ore fraction `a /ₒ s`. -/
theorem liftFreeSkewFracRingHom_oreDiv {B : Type*} [Semiring B]
    (hω₁ : IsAlternatingForm ω₁) (v : Rˣ) (f : LatticeTorus ω₁ v →+* B)
    (hf : ∀ s : (LatticeTorus ω₁ v)⁰, IsUnit (f s))
    (a : LatticeTorus ω₁ v) (s : (LatticeTorus ω₁ v)⁰) :
    let _ := oreSetOfFree hω₁ v
    liftFreeSkewFracRingHom hω₁ v f hf (a /ₒ s : FreeSkewFrac hω₁ v) =
      (((hf s).unit⁻¹ : Bˣ) : B) * f a := by
  let _ := oreSetOfFree hω₁ v
  rw [liftFreeSkewFracRingHom_def]
  exact OreLocalization.universalHom_apply f _ (fun _ ↦ rfl)

/-- Commutativity of `liftFreeSkewFracRingHom` with `ofFreeTorus`. -/
@[simp, grind =] theorem liftFreeSkewFracRingHom_ofFreeTorus {B : Type*} [Semiring B]
    (hω₁ : IsAlternatingForm ω₁) (v : Rˣ) (f : LatticeTorus ω₁ v →+* B)
    (hf : ∀ s : (LatticeTorus ω₁ v)⁰, IsUnit (f s)) (a : LatticeTorus ω₁ v) :
    liftFreeSkewFracRingHom hω₁ v f hf (ofFreeTorus hω₁ v a) = f a := by
  let _ := oreSetOfFree hω₁ v
  rw [liftFreeSkewFracRingHom_def, ofFreeTorus_apply]
  exact OreLocalization.universalHom_commutes f _ (fun _ ↦ rfl)

/-- Two ring homomorphisms out of `FreeSkewFrac hω₁ v` agreeing on `ofFreeTorus hω₁ v` are
equal. -/
theorem freeSkewFrac_ringHom_ext {B : Type*} [Semiring B]
    (hω₁ : IsAlternatingForm ω₁) (v : Rˣ) {g₁ g₂ : FreeSkewFrac hω₁ v →+* B}
    (h : g₁.comp (ofFreeTorus hω₁ v).toRingHom = g₂.comp (ofFreeTorus hω₁ v).toRingHom) :
    g₁ = g₂ := by
  let _ := isDomain_of_free hω₁ v; let _ := oreSetOfFree hω₁ v
  apply RingHom.ext
  refine OreLocalization.ind fun a s ↦ ?_
  have hs_unit : IsUnit (g₁ (ofFreeTorus hω₁ v (s : LatticeTorus ω₁ v))) :=
    ((isLeftOreLocalization_ofFreeTorus hω₁ v).isUnit s).map g₁
  refine hs_unit.mul_left_cancel ?_
  have hcancel := ofFreeTorus_mul_oreDiv hω₁ v a s
  have h1 : g₁ (ofFreeTorus hω₁ v (s : LatticeTorus ω₁ v)) * g₁ (a /ₒ s) =
      g₁ (ofFreeTorus hω₁ v a) := by rw [← map_mul, hcancel]
  have h2 : g₂ (ofFreeTorus hω₁ v (s : LatticeTorus ω₁ v)) * g₂ (a /ₒ s) =
      g₂ (ofFreeTorus hω₁ v a) := by rw [← map_mul, hcancel]
  have hgs : g₁ (ofFreeTorus hω₁ v (s : LatticeTorus ω₁ v)) =
      g₂ (ofFreeTorus hω₁ v (s : LatticeTorus ω₁ v)) := RingHom.congr_fun h s
  have hga : g₁ (ofFreeTorus hω₁ v a) = g₂ (ofFreeTorus hω₁ v a) := RingHom.congr_fun h a
  rw [h1, hga, ← h2, hgs]

/-- Lift any injective `R`-algebra homomorphism `f : LatticeTorus ω₁ v →ₐ[R] FreeSkewFrac hω₂ v`
to an `R`-algebra homomorphism `FreeSkewFrac hω₁ v →ₐ[R] FreeSkewFrac hω₂ v`. -/
noncomputable def liftFreeSkewFracAlgHom (hω₁ : IsAlternatingForm ω₁)
    (hω₂ : IsAlternatingForm ω₂) (v : Rˣ)
    (f : LatticeTorus ω₁ v →ₐ[R] FreeSkewFrac hω₂ v) (hinj : Function.Injective f) :
    FreeSkewFrac hω₁ v →ₐ[R] FreeSkewFrac hω₂ v :=
  let _ := oreSetOfFree hω₁ v
  let _ : DivisionRing (FreeSkewFrac hω₂ v) := instDivisionRingFreeSkewFrac hω₂ v
  { toRingHom := OreLocalization.universalHom f.toRingHom
      (freeSkewFracDenomUnit hω₂ v f hinj) (freeSkewFracDenomUnit_spec hω₂ v f hinj)
    commutes' := fun r ↦ (OreLocalization.universalHom_commutes f.toRingHom
      (freeSkewFracDenomUnit hω₂ v f hinj) (freeSkewFracDenomUnit_spec hω₂ v f hinj)
      (r := algebraMap R (LatticeTorus ω₁ v) r)).trans (f.commutes r) }

/-- Ring-homomorphism unfolding of `liftFreeSkewFracAlgHom`. -/
theorem liftFreeSkewFracAlgHom_def (hω₁ : IsAlternatingForm ω₁)
    (hω₂ : IsAlternatingForm ω₂) (v : Rˣ)
    (f : LatticeTorus ω₁ v →ₐ[R] FreeSkewFrac hω₂ v) (hinj : Function.Injective f) :
    (liftFreeSkewFracAlgHom hω₁ hω₂ v f hinj).toRingHom =
      let _ := oreSetOfFree hω₁ v
      OreLocalization.universalHom f.toRingHom
        (freeSkewFracDenomUnit hω₂ v f hinj) (freeSkewFracDenomUnit_spec hω₂ v f hinj) := by
  with_unfolding_all rfl

/-- Commutativity of `liftFreeSkewFracAlgHom` with `ofFreeTorus`. -/
@[simp, grind =] theorem liftFreeSkewFracAlgHom_ofFreeTorus (hω₁ : IsAlternatingForm ω₁)
    (hω₂ : IsAlternatingForm ω₂) (v : Rˣ)
    (f : LatticeTorus ω₁ v →ₐ[R] FreeSkewFrac hω₂ v) (hinj : Function.Injective f)
    (a : LatticeTorus ω₁ v) :
    liftFreeSkewFracAlgHom hω₁ hω₂ v f hinj (ofFreeTorus hω₁ v a) = f a := by
  let _ := oreSetOfFree hω₁ v
  let _ : DivisionRing (FreeSkewFrac hω₂ v) := instDivisionRingFreeSkewFrac hω₂ v
  change (liftFreeSkewFracAlgHom hω₁ hω₂ v f hinj).toRingHom (ofFreeTorus hω₁ v a) = f.toRingHom a
  rw [liftFreeSkewFracAlgHom_def, ofFreeTorus_apply]
  exact OreLocalization.universalHom_commutes f.toRingHom
    (freeSkewFracDenomUnit hω₂ v f hinj) (freeSkewFracDenomUnit_spec hω₂ v f hinj)

/-- Two `R`-algebra homomorphisms out of `FreeSkewFrac hω₁ v` agreeing on `ofFreeTorus hω₁ v`
are equal. -/
theorem freeSkewFrac_algHom_ext {S : Type*} [Ring S] [Algebra R S]
    (hω₁ : IsAlternatingForm ω₁) (v : Rˣ) {g₁ g₂ : FreeSkewFrac hω₁ v →ₐ[R] S}
    (h : g₁.comp (ofFreeTorus hω₁ v) = g₂.comp (ofFreeTorus hω₁ v)) :
    g₁ = g₂ :=
  AlgHom.toRingHom_injective <| freeSkewFrac_ringHom_ext hω₁ v <| congrArg AlgHom.toRingHom h

/-- Lift a mutually inverse pair of injective `R`-algebra homomorphisms
`f : LatticeTorus ω₁ v →ₐ[R] FreeSkewFrac hω₂ v` and
`g : LatticeTorus ω₂ v →ₐ[R] FreeSkewFrac hω₁ v` to
`FreeSkewFrac hω₁ v ≃ₐ[R] FreeSkewFrac hω₂ v`. -/
noncomputable def liftFreeSkewFracAlgEquiv (hω₁ : IsAlternatingForm ω₁)
    (hω₂ : IsAlternatingForm ω₂) (v : Rˣ)
    (f : LatticeTorus ω₁ v →ₐ[R] FreeSkewFrac hω₂ v) (hf : Function.Injective f)
    (g : LatticeTorus ω₂ v →ₐ[R] FreeSkewFrac hω₁ v) (hg : Function.Injective g)
    (hgf : (liftFreeSkewFracAlgHom hω₂ hω₁ v g hg).comp f = ofFreeTorus hω₁ v)
    (hfg : (liftFreeSkewFracAlgHom hω₁ hω₂ v f hf).comp g = ofFreeTorus hω₂ v) :
    FreeSkewFrac hω₁ v ≃ₐ[R] FreeSkewFrac hω₂ v :=
  AlgEquiv.ofAlgHom
    (liftFreeSkewFracAlgHom hω₁ hω₂ v f hf)
    (liftFreeSkewFracAlgHom hω₂ hω₁ v g hg)
    (freeSkewFrac_algHom_ext hω₂ v <| AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, liftFreeSkewFracAlgHom_ofFreeTorus]
      exact DFunLike.congr_fun hfg x)
    (freeSkewFrac_algHom_ext hω₁ v <| AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, liftFreeSkewFracAlgHom_ofFreeTorus]
      exact DFunLike.congr_fun hgf x)

/-- Forward evaluation of `liftFreeSkewFracAlgEquiv` on `ofFreeTorus`. -/
@[simp, grind =] theorem liftFreeSkewFracAlgEquiv_ofFreeTorus (hω₁ : IsAlternatingForm ω₁)
    (hω₂ : IsAlternatingForm ω₂) (v : Rˣ)
    (f : LatticeTorus ω₁ v →ₐ[R] FreeSkewFrac hω₂ v) (hf : Function.Injective f)
    (g : LatticeTorus ω₂ v →ₐ[R] FreeSkewFrac hω₁ v) (hg : Function.Injective g)
    (hgf : (liftFreeSkewFracAlgHom hω₂ hω₁ v g hg).comp f = ofFreeTorus hω₁ v)
    (hfg : (liftFreeSkewFracAlgHom hω₁ hω₂ v f hf).comp g = ofFreeTorus hω₂ v)
    (a : LatticeTorus ω₁ v) :
    liftFreeSkewFracAlgEquiv hω₁ hω₂ v f hf g hg hgf hfg (ofFreeTorus hω₁ v a) = f a := by
  with_unfolding_all exact liftFreeSkewFracAlgHom_ofFreeTorus hω₁ hω₂ v f hf a

/-- Inverse evaluation of `liftFreeSkewFracAlgEquiv` on `ofFreeTorus`. -/
@[simp, grind =] theorem liftFreeSkewFracAlgEquiv_symm_ofFreeTorus (hω₁ : IsAlternatingForm ω₁)
    (hω₂ : IsAlternatingForm ω₂) (v : Rˣ)
    (f : LatticeTorus ω₁ v →ₐ[R] FreeSkewFrac hω₂ v) (hf : Function.Injective f)
    (g : LatticeTorus ω₂ v →ₐ[R] FreeSkewFrac hω₁ v) (hg : Function.Injective g)
    (hgf : (liftFreeSkewFracAlgHom hω₂ hω₁ v g hg).comp f = ofFreeTorus hω₁ v)
    (hfg : (liftFreeSkewFracAlgHom hω₁ hω₂ v f hf).comp g = ofFreeTorus hω₂ v)
    (b : LatticeTorus ω₂ v) :
    (liftFreeSkewFracAlgEquiv hω₁ hω₂ v f hf g hg hgf hfg).symm (ofFreeTorus hω₂ v b) = g b := by
  with_unfolding_all exact liftFreeSkewFracAlgHom_ofFreeTorus hω₂ hω₁ v g hg b

/-- Functorial `R`-algebra isomorphism `FreeSkewFrac hω₁ v ≃ₐ[R] FreeSkewFrac hω₂ v` induced by
`e : LatticeTorus ω₁ v ≃ₐ[R] LatticeTorus ω₂ v`. -/
noncomputable def congrFreeSkewFracAlgEquiv (hω₁ : IsAlternatingForm ω₁)
    (hω₂ : IsAlternatingForm ω₂) (v : Rˣ) (e : LatticeTorus ω₁ v ≃ₐ[R] LatticeTorus ω₂ v) :
    FreeSkewFrac hω₁ v ≃ₐ[R] FreeSkewFrac hω₂ v :=
  liftFreeSkewFracAlgEquiv hω₁ hω₂ v
    ((ofFreeTorus hω₂ v).comp e.toAlgHom)
    (fun _ _ h ↦ e.injective (ofFreeTorus_injective hω₂ v (by simpa using h)))
    ((ofFreeTorus hω₁ v).comp e.symm.toAlgHom)
    (fun _ _ h ↦ e.symm.injective (ofFreeTorus_injective hω₁ v (by simpa using h)))
    (AlgHom.ext fun x ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      exact (liftFreeSkewFracAlgHom_ofFreeTorus hω₂ hω₁ v _ _ (e x)).trans
        (congrArg (ofFreeTorus hω₁ v) (e.symm_apply_apply x)))
    (AlgHom.ext fun x ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      exact (liftFreeSkewFracAlgHom_ofFreeTorus hω₁ hω₂ v _ _ (e.symm x)).trans
        (congrArg (ofFreeTorus hω₂ v) (e.apply_symm_apply x)))

/-- Definitional unfolding of `congrFreeSkewFracAlgEquiv`. -/
theorem congrFreeSkewFracAlgEquiv_def (hω₁ : IsAlternatingForm ω₁)
    (hω₂ : IsAlternatingForm ω₂) (v : Rˣ) (e : LatticeTorus ω₁ v ≃ₐ[R] LatticeTorus ω₂ v) :
    congrFreeSkewFracAlgEquiv hω₁ hω₂ v e =
      liftFreeSkewFracAlgEquiv hω₁ hω₂ v
        ((ofFreeTorus hω₂ v).comp e.toAlgHom)
        (fun _ _ h ↦ e.injective (ofFreeTorus_injective hω₂ v (by simpa using h)))
        ((ofFreeTorus hω₁ v).comp e.symm.toAlgHom)
        (fun _ _ h ↦ e.symm.injective (ofFreeTorus_injective hω₁ v (by simpa using h)))
        (AlgHom.ext fun x ↦ by
          rw [AlgHom.comp_apply, AlgHom.comp_apply]
          exact (liftFreeSkewFracAlgHom_ofFreeTorus hω₂ hω₁ v _ _ (e x)).trans
            (congrArg (ofFreeTorus hω₁ v) (e.symm_apply_apply x)))
        (AlgHom.ext fun x ↦ by
          rw [AlgHom.comp_apply, AlgHom.comp_apply]
          exact (liftFreeSkewFracAlgHom_ofFreeTorus hω₁ hω₂ v _ _ (e.symm x)).trans
            (congrArg (ofFreeTorus hω₂ v) (e.apply_symm_apply x))) := by
  with_unfolding_all rfl

/-- Compatibility of `congrFreeSkewFracAlgEquiv` with the canonical numerator embedding
`ofFreeTorus`. -/
@[simp] theorem congrFreeSkewFracAlgEquiv_ofFreeTorus (hω₁ : IsAlternatingForm ω₁)
    (hω₂ : IsAlternatingForm ω₂) (v : Rˣ) (e : LatticeTorus ω₁ v ≃ₐ[R] LatticeTorus ω₂ v)
    (x : LatticeTorus ω₁ v) :
    congrFreeSkewFracAlgEquiv hω₁ hω₂ v e (ofFreeTorus hω₁ v x) =
      ofFreeTorus hω₂ v (e x) := by
  rw [congrFreeSkewFracAlgEquiv_def]
  exact liftFreeSkewFracAlgEquiv_ofFreeTorus hω₁ hω₂ v _ _ _ _ _ _ x

end LiftFreeSkewFrac

section BarTwistFreeSkewFrac

variable {Λ R : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [CommRing R] [IsDomain R]
  [IsNoetherianRing R] {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ}

section BarTwistFreeSkewFracOps

variable (hω : IsAlternatingForm ω) (v : Rˣ) (inv : R ≃+* R)
  (hinv_v : inv (v : R) = ((v⁻¹ : Rˣ) : R)) (μ : Λ →+ ℤ)

private noncomputable def barTwistToFreeSkewFracOp :
    LatticeTorus ω v →+* (FreeSkewFrac hω v)ᵐᵒᵖ where
  toFun x := op (ofFreeTorus hω v (barTwist hω v inv hinv_v μ x))
  map_one' := by simp
  map_mul' x y := by simp [← op_mul]
  map_zero' := by simp
  map_add' x y := by simp

private theorem barTwistToFreeSkewFracOp_isUnit (s : (LatticeTorus ω v)⁰) :
    IsUnit (barTwistToFreeSkewFracOp hω v inv hinv_v μ s) := by
  let _ : DivisionRing (FreeSkewFrac hω v) := instDivisionRingFreeSkewFrac hω v
  have hne : ofFreeTorus hω v (barTwist hω v inv hinv_v μ s) ≠ 0 := by
    intro h0
    have h1 : barTwist hω v inv hinv_v μ s = 0 :=
      ofFreeTorus_injective hω v (h0.trans (map_zero _).symm)
    exact nonZeroDivisors.coe_ne_zero s <| barTwist_injective hω v inv hinv_v μ <|
      h1.trans (barTwist_zero hω v inv hinv_v μ).symm
  exact (_root_.isUnit_op (m := ofFreeTorus hω v (barTwist hω v inv hinv_v μ s))).mpr
    (isUnit_iff_ne_zero.mpr hne)

/-- Extension of `barTwistHom` to the Goldie skew fraction division ring `FreeSkewFrac hω v`. -/
noncomputable def barTwistFreeSkewFracHom : FreeSkewFrac hω v →+* (FreeSkewFrac hω v)ᵐᵒᵖ :=
  liftFreeSkewFracRingHom hω v (barTwistToFreeSkewFracOp hω v inv hinv_v μ)
    (barTwistToFreeSkewFracOp_isUnit hω v inv hinv_v μ)

/-- Unapplied definitional unfolding of `barTwistFreeSkewFracHom`. -/
theorem barTwistFreeSkewFracHom_def :
    barTwistFreeSkewFracHom hω v inv hinv_v μ =
      liftFreeSkewFracRingHom hω v
        { toFun := fun x ↦ op (ofFreeTorus hω v (barTwist hω v inv hinv_v μ x))
          map_one' := by simp
          map_mul' := fun x y ↦ by simp [← op_mul]
          map_zero' := by simp
          map_add' := fun x y ↦ by simp }
        (fun s ↦ by
          let _ : DivisionRing (FreeSkewFrac hω v) := instDivisionRingFreeSkewFrac hω v
          have hne : ofFreeTorus hω v (barTwist hω v inv hinv_v μ s) ≠ 0 := by
            intro h0
            exact nonZeroDivisors.coe_ne_zero s <| barTwist_injective hω v inv hinv_v μ <|
              (ofFreeTorus_injective hω v (h0.trans (map_zero _).symm)).trans
                (barTwist_zero hω v inv hinv_v μ).symm
          exact (_root_.isUnit_op
            (m := ofFreeTorus hω v (barTwist hω v inv hinv_v μ s))).mpr
            (isUnit_iff_ne_zero.mpr hne)) := by
  with_unfolding_all rfl

/-- Underlying bar-twist anti-homomorphism `FreeSkewFrac hω v → FreeSkewFrac hω v`. -/
noncomputable def barTwistFreeSkewFrac (x : FreeSkewFrac hω v) : FreeSkewFrac hω v :=
  unop (barTwistFreeSkewFracHom hω v inv hinv_v μ x)

/-- Definitional unfolding of `barTwistFreeSkewFrac`. -/
theorem barTwistFreeSkewFrac_def :
    barTwistFreeSkewFrac hω v inv hinv_v μ =
      fun x ↦ unop (barTwistFreeSkewFracHom hω v inv hinv_v μ x) := by with_unfolding_all rfl

/-- Compatibility of `barTwistFreeSkewFracHom` with `ofFreeTorus`. -/
theorem barTwistFreeSkewFracHom_ofFreeTorus (x : LatticeTorus ω v) :
    barTwistFreeSkewFracHom hω v inv hinv_v μ (ofFreeTorus hω v x) =
      op (ofFreeTorus hω v (barTwist hω v inv hinv_v μ x)) := by
  rw [barTwistFreeSkewFracHom_def, liftFreeSkewFracRingHom_ofFreeTorus]; rfl

/-- Compatibility of `barTwistFreeSkewFrac` with `ofFreeTorus`. -/
@[simp, grind =] theorem barTwistFreeSkewFrac_ofFreeTorus (x : LatticeTorus ω v) :
    barTwistFreeSkewFrac hω v inv hinv_v μ (ofFreeTorus hω v x) =
      ofFreeTorus hω v (barTwist hω v inv hinv_v μ x) := by
  rw [barTwistFreeSkewFrac_def]; dsimp only
  rw [barTwistFreeSkewFracHom_ofFreeTorus, unop_op]

/-- `barTwistFreeSkewFrac` sends `0` to `0`. -/
@[simp, grind =] theorem barTwistFreeSkewFrac_zero :
    barTwistFreeSkewFrac hω v inv hinv_v μ 0 = 0 := by simp [barTwistFreeSkewFrac_def]

/-- `barTwistFreeSkewFrac` fixes `1`. -/
@[simp, grind =] theorem barTwistFreeSkewFrac_one :
    barTwistFreeSkewFrac hω v inv hinv_v μ 1 = 1 := by simp [barTwistFreeSkewFrac_def]

/-- `barTwistFreeSkewFrac` preserves addition. -/
@[simp, grind =] theorem barTwistFreeSkewFrac_add (x y : FreeSkewFrac hω v) :
    barTwistFreeSkewFrac hω v inv hinv_v μ (x + y) =
      barTwistFreeSkewFrac hω v inv hinv_v μ x +
        barTwistFreeSkewFrac hω v inv hinv_v μ y := by simp [barTwistFreeSkewFrac_def]

/-- `barTwistFreeSkewFrac` preserves negation. -/
@[simp, grind =] theorem barTwistFreeSkewFrac_neg (x : FreeSkewFrac hω v) :
    barTwistFreeSkewFrac hω v inv hinv_v μ (-x) =
      -barTwistFreeSkewFrac hω v inv hinv_v μ x := by simp [barTwistFreeSkewFrac_def]

/-- `barTwistFreeSkewFrac` preserves subtraction. -/
@[simp, grind =] theorem barTwistFreeSkewFrac_sub (x y : FreeSkewFrac hω v) :
    barTwistFreeSkewFrac hω v inv hinv_v μ (x - y) =
      barTwistFreeSkewFrac hω v inv hinv_v μ x -
        barTwistFreeSkewFrac hω v inv hinv_v μ y := by simp [barTwistFreeSkewFrac_def]

/-- `barTwistFreeSkewFrac` reverses multiplication. -/
@[simp, grind =] theorem barTwistFreeSkewFrac_mul (x y : FreeSkewFrac hω v) :
    barTwistFreeSkewFrac hω v inv hinv_v μ (x * y) =
      barTwistFreeSkewFrac hω v inv hinv_v μ y *
        barTwistFreeSkewFrac hω v inv hinv_v μ x := by
  simp [barTwistFreeSkewFrac_def, unop_mul]

/-- `barTwistFreeSkewFrac` commutes with division-ring inversion. -/
@[simp, grind =] theorem barTwistFreeSkewFrac_inv (x : FreeSkewFrac hω v) :
    barTwistFreeSkewFrac hω v inv hinv_v μ x⁻¹ =
      (barTwistFreeSkewFrac hω v inv hinv_v μ x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hbar : barTwistFreeSkewFrac hω v inv hinv_v μ x ≠ 0 := by
      intro h0
      have h1 : barTwistFreeSkewFrac hω v inv hinv_v μ (x⁻¹ * x) = 1 := by
        rw [inv_mul_cancel₀ hx, barTwistFreeSkewFrac_one]
      rw [barTwistFreeSkewFrac_mul, h0, zero_mul] at h1; exact zero_ne_one h1
    refine mul_left_cancel₀ hbar ?_
    rw [← barTwistFreeSkewFrac_mul, inv_mul_cancel₀ hx, mul_inv_cancel₀ hbar,
      barTwistFreeSkewFrac_one]

/-- When `inv` is an involution, `barTwistFreeSkewFrac` is an involution on
`FreeSkewFrac hω v`. -/
@[simp, grind =] theorem barTwistFreeSkewFrac_barTwistFreeSkewFrac
    (hinv_invol : ∀ r, inv (inv r) = r) (x : FreeSkewFrac hω v) :
    barTwistFreeSkewFrac hω v inv hinv_v μ (barTwistFreeSkewFrac hω v inv hinv_v μ x) = x := by
  let compHom : FreeSkewFrac hω v →+* FreeSkewFrac hω v :=
    { toFun := fun z ↦ barTwistFreeSkewFrac hω v inv hinv_v μ
        (barTwistFreeSkewFrac hω v inv hinv_v μ z)
      map_one' := by simp
      map_mul' := fun x₁ x₂ ↦ by simp
      map_zero' := by simp
      map_add' := fun x₁ x₂ ↦ by simp }
  have hcomp : compHom = RingHom.id (FreeSkewFrac hω v) := by
    refine freeSkewFrac_ringHom_ext hω v (RingHom.ext fun a ↦ ?_)
    simp [compHom, barTwist_barTwist, hinv_invol]
  exact RingHom.congr_fun hcomp x

/-- When `inv` is an involution, `barTwistFreeSkewFracHom` promotes to a ring equivalence
`FreeSkewFrac hω v ≃+* (FreeSkewFrac hω v)ᵐᵒᵖ`. -/
noncomputable def barTwistFreeSkewFracEquiv (hinv_invol : ∀ r, inv (inv r) = r) :
    FreeSkewFrac hω v ≃+* (FreeSkewFrac hω v)ᵐᵒᵖ where
  toFun x := barTwistFreeSkewFracHom hω v inv hinv_v μ x
  invFun y := barTwistFreeSkewFrac hω v inv hinv_v μ (unop y)
  left_inv x := by
    dsimp only
    have h1 : barTwistFreeSkewFrac hω v inv hinv_v μ
        (unop (barTwistFreeSkewFracHom hω v inv hinv_v μ x)) =
        barTwistFreeSkewFrac hω v inv hinv_v μ
          (barTwistFreeSkewFrac hω v inv hinv_v μ x) := by with_unfolding_all rfl
    rw [h1, barTwistFreeSkewFrac_barTwistFreeSkewFrac hω v inv hinv_v μ hinv_invol x]
  right_inv y := by
    change barTwistFreeSkewFracHom hω v inv hinv_v μ
        (barTwistFreeSkewFrac hω v inv hinv_v μ (unop y)) = y
    have hop : barTwistFreeSkewFracHom hω v inv hinv_v μ
        (barTwistFreeSkewFrac hω v inv hinv_v μ (unop y)) =
        op (barTwistFreeSkewFrac hω v inv hinv_v μ
          (barTwistFreeSkewFrac hω v inv hinv_v μ (unop y))) := by with_unfolding_all rfl
    rw [hop, barTwistFreeSkewFrac_barTwistFreeSkewFrac hω v inv hinv_v μ hinv_invol, op_unop]
  map_mul' x y := (barTwistFreeSkewFracHom hω v inv hinv_v μ).map_mul x y
  map_add' x y := (barTwistFreeSkewFracHom hω v inv hinv_v μ).map_add x y

/-- Forward evaluation of `barTwistFreeSkewFracEquiv`. -/
theorem barTwistFreeSkewFracEquiv_apply (hinv_invol : ∀ r, inv (inv r) = r)
    (x : FreeSkewFrac hω v) :
    barTwistFreeSkewFracEquiv hω v inv hinv_v μ hinv_invol x =
      barTwistFreeSkewFracHom hω v inv hinv_v μ x := by with_unfolding_all rfl

/-- Inverse evaluation of `barTwistFreeSkewFracEquiv`. -/
theorem barTwistFreeSkewFracEquiv_symm_apply (hinv_invol : ∀ r, inv (inv r) = r)
    (y : (FreeSkewFrac hω v)ᵐᵒᵖ) :
    (barTwistFreeSkewFracEquiv hω v inv hinv_v μ hinv_invol).symm y =
      barTwistFreeSkewFrac hω v inv hinv_v μ (unop y) := by with_unfolding_all rfl

/-- Underlying `RingHom` of `barTwistFreeSkewFracEquiv`. -/
theorem barTwistFreeSkewFracEquiv_toRingHom (hinv_invol : ∀ r, inv (inv r) = r) :
    (barTwistFreeSkewFracEquiv hω v inv hinv_v μ hinv_invol).toRingHom =
      barTwistFreeSkewFracHom hω v inv hinv_v μ := by with_unfolding_all rfl

end BarTwistFreeSkewFracOps

end BarTwistFreeSkewFrac

section InfiniteRankWitness

private def stdInfKernel (i j : ℕ) : ℤ :=
  if i < j then 1 else if j < i then -1 else 0

private theorem stdInfKernel_antisymm (i j : ℕ) :
    stdInfKernel i j + stdInfKernel j i = 0 := by
  dsimp only [stdInfKernel]; split_ifs <;> omega

/-- Standard alternating `ℤ`-bilinear form on the infinite-rank free lattice `ℕ →₀ ℤ` sending
basis pairs `(e_i, e_j)` to `1` if `i < j`, `-1` if `j < i`, and `0` if `i = j`. -/
noncomputable def stdInfForm : (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun i ↦ Finsupp.linearCombination ℤ fun j ↦ stdInfKernel i j

/-- Explicit bilinear sum evaluation of `stdInfForm`. -/
theorem stdInfForm_apply (x y : ℕ →₀ ℤ) :
    stdInfForm x y =
      x.sum fun i a ↦ y.sum fun j b ↦
        a * b * (if i < j then (1 : ℤ) else if j < i then -1 else 0) := by
  have h1 : stdInfForm x y =
      ∑ i ∈ x.support, x i * ∑ j ∈ y.support, y j * stdInfKernel i j := by
    with_unfolding_all
      simp only [stdInfForm, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [h1]
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [stdInfKernel]; ring

/-- Evaluation of `stdInfForm` on standard basis elements `Finsupp.single`. -/
@[simp, grind =] theorem stdInfForm_single (i j : ℕ) (a b : ℤ) :
    stdInfForm (Finsupp.single i a) (Finsupp.single j b) =
      a * b * (if i < j then (1 : ℤ) else if j < i then -1 else 0) := by
  rw [stdInfForm_apply, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- `stdInfForm` is an alternating `ℤ`-bilinear form on `ℕ →₀ ℤ`. -/
theorem isAlternatingForm_stdInfForm : IsAlternatingForm stdInfForm := by
  intro x
  have h2 : stdInfForm x x + stdInfForm x x = 0 := by
    rw [stdInfForm_apply]; simp only [Finsupp.sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hk := stdInfKernel_antisymm i j
    dsimp only [stdInfKernel] at hk
    calc x i * x j * (if i < j then (1 : ℤ) else if j < i then -1 else 0) +
          x j * x i * (if j < i then (1 : ℤ) else if i < j then -1 else 0)
        = x i * x j * ((if i < j then (1 : ℤ) else if j < i then -1 else 0) +
            (if j < i then (1 : ℤ) else if i < j then -1 else 0)) := by ring
      _ = 0 := by rw [hk, mul_zero]
  omega

private theorem isNoetherianRing_laurentPolynomial_int :
    IsNoetherianRing (LaurentPolynomial ℤ) := by
  rw [isNoetherianRing_iff, isNoetherian_iff]
  have : IsNoetherianRing (Polynomial ℤ) := Polynomial.isNoetherianRing
  exact (IsLocalization.orderEmbedding (Submonoid.powers (Polynomial.X : Polynomial ℤ))
    (LaurentPolynomial ℤ)).wellFoundedGT

/-- Infinite-rank domain witness: `LatticeTorus stdInfForm laurentTUnit` is a domain. -/
theorem isDomain_stdInfForm : IsDomain (LatticeTorus stdInfForm laurentTUnit) :=
  isDomain_of_free isAlternatingForm_stdInfForm laurentTUnit

/-- Infinite-rank Ore domain witness: `LatticeTorus stdInfForm laurentTUnit` is a left Ore
domain. -/
theorem isLeftOreDomain_stdInfForm : IsLeftOreDomain (LatticeTorus stdInfForm laurentTUnit) :=
  let _ : IsNoetherianRing (LaurentPolynomial ℤ) := isNoetherianRing_laurentPolynomial_int
  isLeftOreDomain_of_free isAlternatingForm_stdInfForm laurentTUnit

/-- Non-commutativity witness on the infinite-rank torus: `monomial e₀` and `monomial e₁` do not
commute in `LatticeTorus stdInfForm laurentTUnit`. -/
theorem stdInfForm_noncomm :
    (monomial (Finsupp.single 0 1) : LatticeTorus stdInfForm laurentTUnit) *
      monomial (Finsupp.single 1 1) ≠
      monomial (Finsupp.single 1 1) * monomial (Finsupp.single 0 1) := by
  intro h
  let e₀ : ℕ →₀ ℤ := Finsupp.single 0 1
  let e₁ : ℕ →₀ ℤ := Finsupp.single 1 1
  have hc := congrArg (coeff (e₀ + e₁)) h
  have h01 : stdInfForm e₀ e₁ = 1 := by simp [e₀, e₁]
  have h10 : stdInfForm e₁ e₀ = -1 := by simp [e₀, e₁]
  change coeff (e₀ + e₁) ((monomial e₀ : LatticeTorus stdInfForm laurentTUnit) * monomial e₁) =
    coeff (e₀ + e₁) ((monomial e₁ : LatticeTorus stdInfForm laurentTUnit) * monomial e₀) at hc
  rw [monomial_mul_monomial, monomial_mul_monomial, add_comm e₁ e₀, map_smul, map_smul,
    coeff_monomial_self, smul_eq_mul, smul_eq_mul, mul_one, mul_one, h01, h10] at hc
  rw [neg_neg, zpow_neg_one, zpow_one] at hc
  have hT : (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 := hc
  have heval := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff (-1)) hT
  simp at heval

end InfiniteRankWitness

end LatticeTorus

end QuantumTorus
