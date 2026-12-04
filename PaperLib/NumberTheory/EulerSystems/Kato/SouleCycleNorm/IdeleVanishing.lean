/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisCohomology.GlobalEulerCharacteristic
public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.KummerBridge
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.DegreeThree
public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.GaloisModule
public import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DiscreteGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.AllDegreeColimit

import PaperLib.NumberTheory.Iwasawa.TateChernBijection.HermiteMilnorLimit
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Galois.Quotient

/-!
# Open-Subgroup Layers and Idele / $S$-Idele Cohomology Vanishing

Establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
open-subgroup dictionary between `OpenSubgroup Q₀` and finite Galois number field layers `E / F`
unramified outside `q0RamifiedFinset p N hN W`, the finite-layer coefficient identifications for
`Q0IdeleClass` and `Q0SIdeles`, the injectivity and semilocal-vanishing lift for `sIdelesToIdeles`
in positive cohomological degrees, and the continuous cohomology vanishing
`H¹(W, Q0IdeleClass) = H³(W, Q0IdeleClass) = H¹(W, Q0SIdeles) = H³(W, Q0SIdeles) = 0` across all
open subgroups `W ≤ Q₀` (J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., 2008, Ch. VIII, §3).
-/

public section

noncomputable section

open PaperLib

open CategoryTheory CategoryTheory.Limits Function IntermediateField IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology ValuativeRel
open PaperLib.Iwasawa.TateChernBijection
open scoped AdeleGaloisAction AdicCompletionExtension NumberField TensorProduct Topology

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Open Subgroup Dictionary and Finite Galois Layers over `Q₀` -/

section OpenSubgroupDictionary

/-- Open normal plus-subgroup `Q₀⁺ ≤ Q₀` pulled back from `sRamifiedPlusSubgroup p N` along
`sepQuotEquivSRamified p N`. -/
@[expose] def q0PlusOpenSubgroup (p N : ℕ) [Fact p.Prime] :
    OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) where
  toSubgroup := (sRamifiedPlusSubgroup p N).comap (sepQuotEquivSRamified p N).toMonoidHom
  isOpen' := (isOpen_sRamifiedPlusSubgroup p N).preimage (sepQuotEquivSRamified p N).continuous

/-- Membership in `q0PlusOpenSubgroup p N` corresponds to `sRamifiedPlusSubgroup p N`. -/
@[simp]
theorem mem_q0PlusOpenSubgroup_iff (p N : ℕ) [Fact p.Prime]
    (q : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) :
    q ∈ q0PlusOpenSubgroup p N ↔ sepQuotEquivSRamified p N q ∈ sRamifiedPlusSubgroup p N :=
  Iff.rfl

/-- Normality of the open plus subgroup `q0PlusOpenSubgroup p N`. -/
instance normal_q0PlusOpenSubgroup (p N : ℕ) [Fact p.Prime] :
    (q0PlusOpenSubgroup p N).toSubgroup.Normal :=
  Subgroup.Normal.comap (normal_sRamifiedPlusSubgroup p N) (sepQuotEquivSRamified p N).toMonoidHom

/-- Subgroup index of `q0PlusOpenSubgroup p N` inside `Q₀`. -/
theorem index_q0PlusOpenSubgroup (p N : ℕ) [Fact p.Prime] :
    (q0PlusOpenSubgroup p N).toSubgroup.index = Nat.totient (p ^ padicUnitsDepth p) := by
  have h1 : (q0PlusOpenSubgroup p N).toSubgroup.index = (sRamifiedPlusSubgroup p N).index :=
    Subgroup.index_comap_of_surjective (sRamifiedPlusSubgroup p N)
      (sepQuotEquivSRamified p N).surjective
  rw [h1, index_sRamifiedPlusSubgroup, ZMod.card_units_eq_totient]

/-- Pullback of an open subgroup `W : OpenSubgroup Q₀` to `AbsoluteGaloisGroup ℚ`. -/
@[expose] def q0LiftOpenSubgroup (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ) where
  toSubgroup := W.toSubgroup.comap (QuotientGroup.mk' (sepSRamifiedKer p N))
  isOpen' := W.isOpen.preimage continuous_quot_mk

/-- Membership in `q0LiftOpenSubgroup p N W` is membership of the quotient class in `W`. -/
@[simp]
theorem mem_q0LiftOpenSubgroup_iff (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (g : TauCeti.AbsoluteGaloisGroup ℚ) :
    g ∈ q0LiftOpenSubgroup p N W ↔
      (QuotientGroup.mk g : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) ∈ W :=
  Iff.rfl

/-- Every lift `q0LiftOpenSubgroup p N W` contains `sepSRamifiedKer p N`. -/
theorem sepSRamifiedKer_le_q0LiftOpenSubgroup (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    sepSRamifiedKer p N ≤ (q0LiftOpenSubgroup p N W).toSubgroup := fun g hg ↦ by
  change (QuotientGroup.mk g : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) ∈ W
  rw [(QuotientGroup.eq_one_iff g).mpr hg]
  exact W.one_mem

/-- Fixed number field `F = fixedField W̃` attached to an open subgroup `W : OpenSubgroup Q₀`. -/
def q0FixedField (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  fixedField (q0LiftOpenSubgroup p N W).toSubgroup

/-- Definitional unfolding of `q0FixedField p N W` as `fixedField` of `q0LiftOpenSubgroup`. -/
theorem q0FixedField_eq (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    q0FixedField p N W = fixedField (q0LiftOpenSubgroup p N W).toSubgroup :=
  (rfl)

/-- Finite-extension number field instance on `q0FixedField p N W`. -/
instance instNumberFieldQ0FixedField (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    NumberField (q0FixedField p N W) := by
  rw [q0FixedField_eq]
  have _ : FiniteDimensional ℚ (fixedField (q0LiftOpenSubgroup p N W).toSubgroup) :=
    finiteDimensional_fixedField_toSubgroup (q0LiftOpenSubgroup p N W)
  exact NumberField.of_module_finite ℚ _

/-- Galois fixing subgroup of `q0FixedField p N W` equals `q0LiftOpenSubgroup p N W`. -/
theorem fixingSubgroup_q0FixedField (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    (q0FixedField p N W).fixingSubgroup = (q0LiftOpenSubgroup p N W).toSubgroup := by
  rw [q0FixedField_eq]
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨(q0LiftOpenSubgroup p N W).toSubgroup,
    (q0LiftOpenSubgroup p N W).isClosed⟩

/-- Every open subgroup `W ≤ q0PlusOpenSubgroup p N` cuts out a totally complex number field. -/
theorem isTotallyComplex_q0FixedField_of_le_plus (p N : ℕ) [Fact p.Prime]
    {W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)}
    (hW : W ≤ q0PlusOpenSubgroup p N) :
    IsTotallyComplex (q0FixedField p N W) := by
  refine isTotallyComplex_of_fixingSubgroup_le_plus p N (q0FixedField p N W) ?_
  intro g hg
  rw [fixingSubgroup_q0FixedField] at hg
  have hgW : (QuotientGroup.mk g : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) ∈
      q0PlusOpenSubgroup p N := hW hg
  rwa [mem_q0PlusOpenSubgroup_iff, sepQuotEquivSRamified_mk] at hgW

/-- Finite set `S_F` of height-one primes of `𝓞 F` lying above `ratModularRamifiedSet p N`. -/
def q0RamifiedFinset (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    Finset (HeightOneSpectrum (𝓞 (q0FixedField p N W))) :=
  have hfin : (ratModularRamifiedSet p N).Finite :=
    finite_sPrimesAboveSet ℚ (ℓ := 2 * N * p)
      (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hN.ne') hp.out.ne_zero)
  (HeightOneSpectrum.primesAbove_finite (𝓞 ℚ) (𝓞 (q0FixedField p N W)) hfin).toFinset

/-- Membership in `q0RamifiedFinset p N hN W` is lying above `ratModularRamifiedSet p N`. -/
@[simp]
theorem mem_q0RamifiedFinset_iff (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : HeightOneSpectrum (𝓞 (q0FixedField p N W))) :
    v ∈ q0RamifiedFinset p N hN W ↔
      v ∈ primesAbove (𝓞 ℚ) (𝓞 (q0FixedField p N W)) (ratModularRamifiedSet p N) := by
  unfold q0RamifiedFinset
  exact Set.Finite.mem_toFinset _

/-- Every prime of `q0FixedField p N W` dividing `p` belongs to `q0RamifiedFinset`. -/
theorem primesDividing_subset_q0RamifiedFinset (p N : ℕ) [Fact p.Prime] [NeZero p] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    GaloisCohomology.GlobalEuler.primesDividing (q0FixedField p N W) p ⊆
      q0RamifiedFinset p N hN W := by
  intro v hv
  rw [GaloisCohomology.GlobalEuler.mem_primesDividing_iff] at hv
  rw [mem_q0RamifiedFinset_iff, HeightOneSpectrum.mem_primesAbove_iff]
  refine sPrimesAboveSet_le_ratModularRamifiedSet p N ?_
  rw [mem_sPrimesAboveSet_iff]
  change (p : 𝓞 ℚ) ∈ Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 (q0FixedField p N W))) v.asIdeal
  rw [Ideal.mem_comap, map_natCast]
  exact hv

/-- Nonemptiness of `q0RamifiedFinset p N hN W` for every open subgroup `W ≤ Q₀`. -/
theorem nonempty_q0RamifiedFinset (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    (q0RamifiedFinset p N hN W).Nonempty := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  exact (GaloisCohomology.GlobalEuler.primesDividing_nonempty
    (q0FixedField p N W) p hp.out.two_le).mono (primesDividing_subset_q0RamifiedFinset p N hN W)

/-- Pullback of an open normal subgroup `U : OpenNormalSubgroup W.toSubgroup` to an open subgroup
of `AbsoluteGaloisGroup ℚ` normal inside `q0LiftOpenSubgroup p N W`. -/
@[expose] def q0LiftTopOpenSubgroup (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ) where
  toSubgroup := (Subgroup.map W.toSubgroup.subtype U.toSubgroup).comap
    (QuotientGroup.mk' (sepSRamifiedKer p N))
  isOpen' := (W.isOpen.isOpenMap_subtype_val _ U.isOpen).preimage continuous_quot_mk

/-- Normal layer `Ṽ ◁ W̃` in `AbsoluteGaloisGroup ℚ` corresponding to
`U : OpenNormalSubgroup W.toSubgroup`. -/
def q0NormalLayer (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    NormalLayer (TauCeti.AbsoluteGaloisGroup ℚ) where
  top := q0LiftTopOpenSubgroup p N W U
  ground := q0LiftOpenSubgroup p N W
  top_le_ground := fun g hg ↦ by
    rcases hg with ⟨w, _, hw⟩
    change (QuotientGroup.mk g : _) ∈ W.toSubgroup
    have hw' : (w : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) = QuotientGroup.mk g := hw
    rw [← hw']
    exact w.2
  normal := by
    constructor
    intro n hn g
    change ((n : q0LiftOpenSubgroup p N W) : TauCeti.AbsoluteGaloisGroup ℚ) ∈
      q0LiftTopOpenSubgroup p N W U at hn
    rcases hn with ⟨u, hu, hnu⟩
    let gw : W.toSubgroup := ⟨QuotientGroup.mk g.1, g.2⟩
    refine ⟨gw * u * gw⁻¹, U.isNormal'.conj_mem u hu gw, ?_⟩
    change ((gw * u * gw⁻¹ : W.toSubgroup) :
      TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) =
      QuotientGroup.mk ((g * n * g⁻¹ : q0LiftOpenSubgroup p N W) : TauCeti.AbsoluteGaloisGroup ℚ)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have hnu' : (u : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) =
        QuotientGroup.mk n.1 := hnu
    rw [hnu']

/-- Ground open subgroup of `q0NormalLayer p N W U`. -/
theorem q0NormalLayer_ground (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    (q0NormalLayer p N W U).ground = q0LiftOpenSubgroup p N W :=
  (rfl)

/-- Top open subgroup of `q0NormalLayer p N W U`. -/
theorem q0NormalLayer_top (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    (q0NormalLayer p N W U).top = q0LiftTopOpenSubgroup p N W U :=
  (rfl)

/-- Every element of `(q0NormalLayer p N W U).ground` projects into `W`. -/
theorem mem_q0NormalLayer_ground (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (g : (q0NormalLayer p N W U).ground) :
    (QuotientGroup.mk g.1 : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) ∈ W :=
  g.2

/-- Every top lift `q0LiftTopOpenSubgroup p N W U` contains `sepSRamifiedKer p N`. -/
theorem sepSRamifiedKer_le_q0LiftTop (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    sepSRamifiedKer p N ≤ (q0LiftTopOpenSubgroup p N W U).toSubgroup := fun g hg ↦ by
  refine ⟨1, U.one_mem, ?_⟩
  symm
  exact (QuotientGroup.eq_one_iff g).mpr hg

private def q0GroundToQuot (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    (q0NormalLayer p N W U).ground →* (W.toSubgroup ⧸ U.toSubgroup) :=
  (QuotientGroup.mk' U.toSubgroup).comp
    { toFun := fun g ↦ ⟨QuotientGroup.mk g.1, mem_q0NormalLayer_ground p N W U g⟩
      map_one' := Subtype.ext (QuotientGroup.mk_one _)
      map_mul' := fun a b ↦ Subtype.ext (QuotientGroup.mk_mul _ a.1 b.1) }

private theorem surjective_q0GroundToQuot (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    Surjective (q0GroundToQuot p N W U) := fun q ↦ by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective w.1
  have hgW : g ∈ (q0NormalLayer p N W U).ground := by
    rw [q0NormalLayer_ground, mem_q0LiftOpenSubgroup_iff, hg]
    exact w.2
  refine ⟨⟨g, hgW⟩, ?_⟩
  exact congrArg (QuotientGroup.mk' U.toSubgroup) (Subtype.ext hg)

private theorem ker_q0GroundToQuot (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    (q0GroundToQuot p N W U).ker = (q0NormalLayer p N W U).relativeTop := by
  ext g
  simp only [MonoidHom.mem_ker, q0GroundToQuot, MonoidHom.comp_apply, MonoidHom.coe_mk,
    OneHom.coe_mk, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  rw [Subgroup.mem_subgroupOf, q0NormalLayer_top]
  constructor
  · intro hgU
    exact ⟨⟨QuotientGroup.mk g.1, mem_q0NormalLayer_ground p N W U g⟩, hgU, rfl⟩
  · rintro ⟨w, hwU, hgw⟩
    have heq : (⟨QuotientGroup.mk g.1, mem_q0NormalLayer_ground p N W U g⟩ : W.toSubgroup) = w :=
      Subtype.ext hgw.symm
    rwa [heq]

/-- Canonical isomorphism `Lay.Gal ≃* (W.toSubgroup ⧸ U.toSubgroup)`. -/
def q0LayerGalEquivQuot (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    (q0NormalLayer p N W U).Gal ≃* (W.toSubgroup ⧸ U.toSubgroup) :=
  QuotientGroup.liftEquiv (q0NormalLayer p N W U).relativeTop
    (surjective_q0GroundToQuot p N W U) (ker_q0GroundToQuot p N W U).symm

/-- Evaluation of `q0LayerGalEquivQuot p N W U` on quotient classes. -/
@[simp]
theorem q0LayerGalEquivQuot_mk (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (g : (q0NormalLayer p N W U).ground) :
    q0LayerGalEquivQuot p N W U (QuotientGroup.mk g) =
      QuotientGroup.mk
        (⟨QuotientGroup.mk g.1, mem_q0NormalLayer_ground p N W U g⟩ : W.toSubgroup) :=
  (rfl)

/-- Top number field `E = fixedField Ṽ` of `q0NormalLayer p N W U`. -/
def q0TopField (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  fixedField (q0LiftTopOpenSubgroup p N W U).toSubgroup

/-- Definitional unfolding of `q0TopField p N W U` as `fixedField` of `q0LiftTopOpenSubgroup`. -/
theorem q0TopField_eq (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    q0TopField p N W U = fixedField (q0LiftTopOpenSubgroup p N W U).toSubgroup :=
  (rfl)

/-- Finite-extension number field instance on `q0TopField p N W U`. -/
instance instNumberFieldQ0TopField (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    NumberField (q0TopField p N W U) := by
  rw [q0TopField_eq]
  have _ : FiniteDimensional ℚ (fixedField (q0LiftTopOpenSubgroup p N W U).toSubgroup) :=
    finiteDimensional_fixedField_toSubgroup (q0LiftTopOpenSubgroup p N W U)
  exact NumberField.of_module_finite ℚ _

/-- Galois fixing subgroup of `q0TopField p N W U` equals `q0LiftTopOpenSubgroup p N W U`. -/
theorem fixingSubgroup_q0TopField (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    (q0TopField p N W U).fixingSubgroup = (q0LiftTopOpenSubgroup p N W U).toSubgroup := by
  rw [q0TopField_eq]
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨_, (q0LiftTopOpenSubgroup p N W U).isClosed⟩

/-- Inclusion `q0FixedField p N W ≤ q0TopField p N W U` of intermediate fields. -/
theorem q0FixedField_le_q0TopField (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    q0FixedField p N W ≤ q0TopField p N W U := by
  rw [q0FixedField_eq, q0TopField_eq]
  exact fixedField_le (OpenSubgroup.toSubgroup_le.mpr (q0NormalLayer p N W U).top_le_ground)

/-- Tower algebra instance from `q0FixedField p N W` to `q0TopField p N W U`. -/
instance instAlgebraQ0FixedTop (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    Algebra (q0FixedField p N W) (q0TopField p N W U) :=
  (IntermediateField.inclusion (q0FixedField_le_q0TopField p N W U)).toRingHom.toAlgebra

/-- Scalar tower compatibility `ℚ ⊆ q0FixedField ⊆ q0TopField`. -/
instance instIsScalarTowerQ0FixedTop (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    IsScalarTower (q0FixedField p N W) (q0TopField p N W U) (SeparableClosure ℚ) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Galois property of `q0TopField p N W U` over `q0FixedField p N W`. -/
instance instIsGaloisQ0FixedTop (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    IsGalois (q0FixedField p N W) (q0TopField p N W U) :=
  (q0NormalLayer p N W U).isGalois_of_fixedField
    (by rw [q0NormalLayer_ground, q0FixedField_eq])
    (by rw [q0NormalLayer_top, q0TopField_eq])

/-- Canonical isomorphism `(W.toSubgroup ⧸ U.toSubgroup) ≃* Gal(q0TopField / q0FixedField)`. -/
def q0QuotEquivGal (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    (W.toSubgroup ⧸ U.toSubgroup) ≃* Gal(q0TopField p N W U / q0FixedField p N W) :=
  (q0LayerGalEquivQuot p N W U).symm.trans
    ((q0NormalLayer p N W U).galEquivOfFixedField
      (by rw [q0NormalLayer_ground, q0FixedField_eq])
      (by rw [q0NormalLayer_top, q0TopField_eq]))

/-- Action of `q0QuotEquivGal p N W U` on elements of `q0TopField p N W U`. -/
theorem coe_q0QuotEquivGal_mk_apply (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (g : (q0NormalLayer p N W U).ground)
    (x : q0TopField p N W U) :
    ((q0QuotEquivGal p N W U (q0LayerGalEquivQuot p N W U (QuotientGroup.mk g)) x :
      q0TopField p N W U) : SeparableClosure ℚ) = g.1 x := by
  unfold q0QuotEquivGal
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact (q0NormalLayer p N W U).coe_galEquivOfFixedField_mk_apply _ _ g x

private theorem ringHom_ringOfIntegers_rat_eq {R : Type*} [Ring R] (f₁ f₂ : 𝓞 ℚ →+* R) :
    f₁ = f₂ := by
  ext x
  have hx : x = (RingOfIntegers.equiv ℤ).symm (RingOfIntegers.equiv ℤ x) :=
    ((RingOfIntegers.equiv ℤ).symm_apply_apply x).symm
  rw [hx]
  exact RingHom.congr_fun (Subsingleton.elim
    (f₁.comp (RingOfIntegers.equiv ℤ).symm.toRingHom)
    (f₂.comp (RingOfIntegers.equiv ℤ).symm.toRingHom)) _

/-- Every finite Galois layer `q0TopField p N W U / q0FixedField p N W` is unramified outside
`q0RamifiedFinset p N hN W`. -/
theorem ramifiedSupport_q0TopField_subset (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    NumberField.ramifiedSupport (q0FixedField p N W) (q0TopField p N W U) ⊆
      q0RamifiedFinset p N hN W := by
  let S₀ := ratModularRamifiedSet p N
  intro v hv
  by_contra hvS
  rw [mem_q0RamifiedFinset_iff, HeightOneSpectrum.mem_primesAbove_iff] at hvS
  let v₀ : HeightOneSpectrum (𝓞 ℚ) := v.under (𝓞 ℚ)
  let ι := IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) (AlgebraicClosure ℚ)
  let Ebar : IntermediateField ℚ (AlgebraicClosure ℚ) := (q0TopField p N W U).map ι
  let eE := IntermediateField.equivMap (q0TopField p N W U) ι
  have : FiniteDimensional ℚ Ebar := Module.Finite.equiv eE.toLinearEquiv
  have hkerE : sepSRamifiedKer p N ≤ (q0TopField p N W U).fixingSubgroup := by
    rw [fixingSubgroup_q0TopField]
    exact sepSRamifiedKer_le_q0LiftTop p N W U
  have hEbar_le : Ebar ≤ sRamifiedMaximalField ℚ S₀ :=
    (ker_le_fixingSubgroup_iff_map_le p N (q0TopField p N W U)).mp hkerE
  let Ecom : IntermediateField ℚ ↥(sRamifiedMaximalField ℚ S₀) :=
    Ebar.comap (sRamifiedMaximalField ℚ S₀).val
  let eEcom : Ebar ≃ₐ[ℚ] Ecom :=
    { toFun := fun z ↦ ⟨⟨z.1, hEbar_le z.2⟩, z.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have : FiniteDimensional ℚ Ecom := Module.Finite.equiv eEcom.toLinearEquiv
  obtain ⟨Mgen, hMgen, hEMgen⟩ := exists_mem_sRamifiedGenSet
    (le_rfl : sRamifiedMaximalField ℚ S₀ ≤ _) Ecom
  have : FiniteDimensional ℚ Mgen := hMgen.1
  let _ : NumberField Mgen := NumberField.of_module_finite ℚ Mgen
  let jEM : q0TopField p N W U →ₐ[ℚ] Mgen :=
    { toFun := fun x ↦ ⟨ι x.1, hEMgen ⟨⟨ι x.1, hEbar_le ⟨x.1, x.2, rfl⟩⟩, ⟨x.1, x.2, rfl⟩, rfl⟩⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ι a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b ↦ Subtype.ext (map_add ι a.1 b.1)
      commutes' := fun q ↦ Subtype.ext (ι.commutes q) }
  let _ : Algebra (q0TopField p N W U) Mgen := jEM.toRingHom.toAlgebra
  let _ : Algebra (q0FixedField p N W) Mgen :=
    (jEM.toRingHom.comp (algebraMap (q0FixedField p N W) (q0TopField p N W U))).toAlgebra
  have : IsScalarTower (q0FixedField p N W) (q0TopField p N W U) Mgen :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (𝓞 (q0FixedField p N W)) (𝓞 (q0TopField p N W U)) (𝓞 Mgen) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ RingOfIntegers.ext rfl
  have : IsScalarTower (𝓞 ℚ) (𝓞 (q0FixedField p N W)) (𝓞 (q0TopField p N W U)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ RingHom.congr_fun
      (ringHom_ringOfIntegers_rat_eq (algebraMap (𝓞 ℚ) (𝓞 (q0TopField p N W U)))
        ((algebraMap (𝓞 (q0FixedField p N W)) (𝓞 (q0TopField p N W U))).comp
          (algebraMap (𝓞 ℚ) (𝓞 (q0FixedField p N W))))) x
  have : IsScalarTower (𝓞 ℚ) (𝓞 (q0TopField p N W U)) (𝓞 Mgen) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ RingHom.congr_fun
      (ringHom_ringOfIntegers_rat_eq (algebraMap (𝓞 ℚ) (𝓞 Mgen))
        ((algebraMap (𝓞 (q0TopField p N W U)) (𝓞 Mgen)).comp
          (algebraMap (𝓞 ℚ) (𝓞 (q0TopField p N W U))))) x
  obtain ⟨⟨Q, hQp, hQl⟩, hQgt⟩ :=
    (TauCeti.NumberField.mem_ramifiedSupport_iff_exists (v := v)).mp hv
  have hQne : Q ≠ ⊥ := fun hb ↦ v.ne_bot <|
    (Ideal.LiesOver.over (p := v.asIdeal) (P := Q)).trans <| by
      rw [hb]
      exact Ideal.comap_bot_of_injective _
        (FaithfulSMul.algebraMap_injective (𝓞 (q0FixedField p N W)) (𝓞 (q0TopField p N W U)))
  obtain ⟨wM, hwM⟩ :=
    HeightOneSpectrum.under_surjective (𝓞 (q0TopField p N W U)) (𝓞 Mgen) ⟨Q, hQp, hQne⟩
  have : wM.asIdeal.LiesOver Q := ⟨congrArg HeightOneSpectrum.asIdeal hwM.symm⟩
  have : wM.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans wM.asIdeal Q v.asIdeal
  have : wM.asIdeal.LiesOver v₀.asIdeal := Ideal.LiesOver.trans wM.asIdeal v.asIdeal v₀.asIdeal
  have heM : wM.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := wM.asIdeal)).mpr
      (hMgen.2.2 v₀ hvS wM.asIdeal wM.isPrime inferInstance)
  rw [Ideal.ramificationIdx_tower (R := 𝓞 ℚ) v.asIdeal wM.asIdeal,
    Ideal.ramificationIdx_tower (R := 𝓞 (q0FixedField p N W)) Q wM.asIdeal] at heM
  have hbc : Q.ramificationIdx (𝓞 (q0FixedField p N W)) *
      wM.asIdeal.ramificationIdx (𝓞 (q0TopField p N W U)) = 1 :=
    Nat.eq_one_of_mul_eq_one_left heM
  exact hQgt.ne' (Nat.eq_one_of_mul_eq_one_right hbc)

end OpenSubgroupDictionary

/-! ### 2. Vanishing of `H¹` and `H³` on Idele Classes and `S`-Ideles -/

section IdeleClassAndSIdeleVanishing

/-- Compactness of the profinite quotient `G_ℚ / sepSRamifiedKer p N`. -/
instance instCompactSpaceQ0 (p N : ℕ) :
    CompactSpace (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) :=
  Quotient.compactSpace

/-- Total disconnectedness of the profinite quotient `G_ℚ / sepSRamifiedKer p N`. -/
instance instTotallyDisconnectedSpaceQ0 (p N : ℕ) :
    TotallyDisconnectedSpace (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) :=
  Homeomorph.totallyDisconnectedSpace (sepQuotEquivSRamified p N).toHomeomorph.symm

/-- Additive equivalence identifying `((q0NormalLayer p N W U).rep (globalFormation ℚ)).V` with
`U`-invariants of `(C_{ℚˢ})^{K₀}`. -/
def q0IdeleClassLayerCoeffEquiv (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    ((q0NormalLayer p N W U).rep (globalFormation ℚ)).V ≃+
      FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ)) where
  toFun y :=
    have hy_top : ∀ v ∈ (q0LiftTopOpenSubgroup p N W U).toSubgroup,
        (globalFormation ℚ).toRep.ρ v y.1 = y.1 := fun v hv ↦
      (globalFormation ℚ).mem_level.mp y.2 v (by rwa [q0NormalLayer_top])
    ⟨⟨(ideleClassCoeffEquivGlobalFormation ℚ).symm y.1,
      (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦ by
        apply (ideleClassCoeffEquivGlobalFormation ℚ).injective
        change ideleClassCoeffEquivGlobalFormation ℚ
            (k.1 • (ideleClassCoeffEquivGlobalFormation ℚ).symm y.1) =
          ideleClassCoeffEquivGlobalFormation ℚ
            ((ideleClassCoeffEquivGlobalFormation ℚ).symm y.1)
        rw [ideleClassCoeffEquivGlobalFormation_smul, AddEquiv.apply_symm_apply]
        exact hy_top k.1 (sepSRamifiedKer_le_q0LiftTop p N W U k.2)⟩,
    (FixedPoints.mem_addSubgroup _ _ _).mpr fun u ↦ Subtype.ext <| by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective u.1.1
      let z0 : FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ) :=
        ⟨(ideleClassCoeffEquivGlobalFormation ℚ).symm y.1,
          (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦ by
            apply (ideleClassCoeffEquivGlobalFormation ℚ).injective
            change ideleClassCoeffEquivGlobalFormation ℚ
                (k.1 • (ideleClassCoeffEquivGlobalFormation ℚ).symm y.1) =
              ideleClassCoeffEquivGlobalFormation ℚ
                ((ideleClassCoeffEquivGlobalFormation ℚ).symm y.1)
            rw [ideleClassCoeffEquivGlobalFormation_smul, AddEquiv.apply_symm_apply]
            exact hy_top k.1 (sepSRamifiedKer_le_q0LiftTop p N W U k.2)⟩
      change (u.1.1 • z0).1 = z0.1
      rw [← hg]
      change g • z0.1 = z0.1
      apply (ideleClassCoeffEquivGlobalFormation ℚ).injective
      rw [ideleClassCoeffEquivGlobalFormation_smul, AddEquiv.apply_symm_apply]
      exact hy_top g ⟨u.1, u.2, hg.symm⟩⟩
  invFun c := ⟨ideleClassCoeffEquivGlobalFormation ℚ c.1.1,
    (globalFormation ℚ).mem_level.mpr fun v hv ↦ by
      rw [q0NormalLayer_top] at hv
      rcases hv with ⟨w, hwU, hvw⟩
      have hfix : (w : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) • c.1 = c.1 :=
        (FixedPoints.mem_addSubgroup U.toSubgroup _ c.1).mp c.2 ⟨w, hwU⟩
      have hvw' : (w : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) =
          QuotientGroup.mk v := hvw
      rw [hvw'] at hfix
      rw [← ideleClassCoeffEquivGlobalFormation_smul]
      exact congrArg (ideleClassCoeffEquivGlobalFormation ℚ) (congrArg Subtype.val hfix)⟩
  left_inv y := Subtype.ext (AddEquiv.apply_symm_apply _ y.1)
  right_inv c := Subtype.ext (Subtype.ext (AddEquiv.symm_apply_apply _ c.1.1))
  map_add' a b := Subtype.ext (Subtype.ext (map_add _ a.1 b.1))

/-- Underlying idele-class coordinate of `q0IdeleClassLayerCoeffEquiv`. -/
theorem coe_q0IdeleClassLayerCoeffEquiv_apply (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (y : ((q0NormalLayer p N W U).rep (globalFormation ℚ)).V) :
    ((q0IdeleClassLayerCoeffEquiv p N W U y : FixedPoints.addSubgroup U.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ))).1 : IdeleClassCoeff ℚ) =
      (ideleClassCoeffEquivGlobalFormation ℚ).symm y.1 :=
  (rfl)

private theorem subsingleton_continuousCohomology_of_forall_quotient
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (n : ℕ)
    (h : ∀ U : OpenNormalSubgroup G,
      Subsingleton (groupCohomology (Rep.ofDistribMulAction ℤ (G ⧸ U.toSubgroup)
        (FixedPoints.addSubgroup U.toSubgroup M)) n)) :
    Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G M)) := by
  have _ (U : OpenNormalSubgroup G) : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨U, z, rfl⟩ := exists_continuousFiniteQuotientComparisonApp_eq x
  have _ := h U
  obtain ⟨eCont⟩ := nonempty_continuousCohomology_addEquiv_groupCohomology
    (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M) n
  rw [eCont.injective.subsingleton.elim z 0, map_zero]

private theorem subsingleton_groupCohomology_of_equiv
    {G H : Type} [Group G] [Group H] {M : Type} [AddCommGroup M] [DistribMulAction G M]
    {B : Rep ℤ H} (φ : H ≃* G) (ψ : B.V ≃+ M)
    (hψ : ∀ (h : H) (b : B.V), ψ (B.ρ h b) = φ h • ψ b) (n : ℕ)
    [Subsingleton (groupCohomology B n)] :
    Subsingleton (groupCohomology (Rep.ofDistribMulAction ℤ G M) n) := by
  let ψL : B.V ≃ₗ[ℤ] (Rep.ofDistribMulAction ℤ G M).V := AddEquiv.toIntLinearEquiv ψ
  exact (groupCohomology.mapIso φ ψL
    (fun h ↦ LinearMap.ext fun b ↦ hψ h b) n).toLinearEquiv.symm.injective.subsingleton

private theorem subsingleton_groupCohomology_of_mulEquiv
    {G H : Type} [Group G] [Group H] {A : Type} [CommGroup A] [MulDistribMulAction H A]
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (φ : H ≃* G) (ψ : Additive A ≃+ M)
    (hψ : ∀ (h : H) (a : A), ψ (Additive.ofMul (h • a)) = φ h • ψ (Additive.ofMul a)) (n : ℕ)
    [Subsingleton (groupCohomology (Rep.ofMulDistribMulAction H A) n)] :
    Subsingleton (groupCohomology (Rep.ofDistribMulAction ℤ G M) n) := by
  let ψL : (Rep.ofMulDistribMulAction H A).V ≃ₗ[ℤ] (Rep.ofDistribMulAction ℤ G M).V :=
    AddEquiv.toIntLinearEquiv ψ
  refine (groupCohomology.mapIso φ ψL (fun h ↦ LinearMap.ext fun b ↦ ?_)
    n).toLinearEquiv.symm.injective.subsingleton
  exact (congrArg ψ (Rep.ofMulDistribMulAction_ρ_apply_apply (G := A) h b)).trans
    (hψ h (Additive.toMul (α := A) b))

private theorem coe_quotientMk_smul_fixedPoints {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] (U : Subgroup G) [U.Normal] (g : G) (c : FixedPoints.addSubgroup U M) :
    ((QuotientGroup.mk g : G ⧸ U) • c : FixedPoints.addSubgroup U M).1 = g • c.1 :=
  (rfl)

/-- Galois equivariance of `q0IdeleClassLayerCoeffEquiv` along `q0LayerGalEquivQuot`. -/
theorem q0IdeleClassLayerCoeffEquiv_smul (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (q : (q0NormalLayer p N W U).Gal)
    (y : ((q0NormalLayer p N W U).rep (globalFormation ℚ)).V) :
    q0IdeleClassLayerCoeffEquiv p N W U
        (((q0NormalLayer p N W U).rep (globalFormation ℚ)).ρ q y) =
      q0LayerGalEquivQuot p N W U q • q0IdeleClassLayerCoeffEquiv p N W U y := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    apply Subtype.ext
    rw [q0LayerGalEquivQuot_mk]
    let w : W.toSubgroup := ⟨QuotientGroup.mk g.1, mem_q0NormalLayer_ground p N W U g⟩
    let c := q0IdeleClassLayerCoeffEquiv p N W U y
    have h1 := coe_quotientMk_smul_fixedPoints U.toSubgroup w c
    have h2 := coe_quotientMk_smul_fixedPoints (sepSRamifiedKer p N) g.1 c.1
    change ((q0IdeleClassLayerCoeffEquiv p N W U
        (((q0NormalLayer p N W U).rep (globalFormation ℚ)).ρ (QuotientGroup.mk g) y)).1).1 =
      (((QuotientGroup.mk w : W.toSubgroup ⧸ U.toSubgroup) • c).1).1
    rw [congrArg Subtype.val h1]
    change ((q0IdeleClassLayerCoeffEquiv p N W U
        (((q0NormalLayer p N W U).rep (globalFormation ℚ)).ρ (QuotientGroup.mk g) y)).1).1 =
      (((QuotientGroup.mk g.1 : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) • c.1).1)
    rw [h2, coe_q0IdeleClassLayerCoeffEquiv_apply, coe_q0IdeleClassLayerCoeffEquiv_apply,
      (q0NormalLayer p N W U).rep_ρ_mk_apply_coe (globalFormation ℚ) g y]
    apply (ideleClassCoeffEquivGlobalFormation ℚ).injective
    rw [ideleClassCoeffEquivGlobalFormation_smul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]

private theorem subsingleton_continuousCohomology_q0IdeleClass_of_layer (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) (n : ℕ)
    (hlay : ∀ U : OpenNormalSubgroup W.toSubgroup,
      Subsingleton ((q0NormalLayer p N W U).H (globalFormation ℚ) n)) :
    Subsingleton (continuousCohomology n
      (ofDiscreteModule ℤ W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ)))) := by
  have _ : CompactSpace W.toSubgroup := isCompact_iff_compactSpace.mp W.isClosed.isCompact
  refine subsingleton_continuousCohomology_of_forall_quotient W.toSubgroup _ n fun U ↦ ?_
  have _ := hlay U
  exact subsingleton_groupCohomology_of_equiv (q0LayerGalEquivQuot p N W U)
    (q0IdeleClassLayerCoeffEquiv p N W U) (q0IdeleClassLayerCoeffEquiv_smul p N W U) n

/-- Vanishing of `H¹(W, Q0IdeleClass)` for every open subgroup `W : OpenSubgroup Q₀`. -/
theorem subsingleton_h1_q0IdeleClass (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    Subsingleton (continuousCohomology 1
      (ofDiscreteModule ℤ W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ)))) :=
  subsingleton_continuousCohomology_q0IdeleClass_of_layer p N W 1 fun U ↦
    (globalClassFormation ℚ).subsingleton_h1 (q0NormalLayer p N W U)

/-- Vanishing of `H³(W, Q0IdeleClass)` for every open subgroup `W : OpenSubgroup Q₀`. -/
theorem subsingleton_h3_q0IdeleClass (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ)))) :=
  subsingleton_continuousCohomology_q0IdeleClass_of_layer p N W 3 fun U ↦
    (globalClassFormation ℚ).subsingleton_H3 (q0NormalLayer p N W U)

/-- Identification of `sIdeles` of `q0TopField` over `q0RamifiedFinset` and over `ℚ`. -/
theorem sIdeles_q0TopField_eq (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    GlobalNumberFields.sIdeles (K := q0FixedField p N W) (q0TopField p N W U)
        (q0RamifiedFinset p N hN W) =
      GlobalNumberFields.sIdeles (K := ℚ) (q0TopField p N W U) (ratModularRamifiedSet p N) := by
  have : IsScalarTower (𝓞 ℚ) (𝓞 (q0FixedField p N W)) (𝓞 (q0TopField p N W U)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ RingHom.congr_fun
      (ringHom_ringOfIntegers_rat_eq (algebraMap (𝓞 ℚ) (𝓞 (q0TopField p N W U)))
        ((algebraMap (𝓞 (q0FixedField p N W)) (𝓞 (q0TopField p N W U))).comp
          (algebraMap (𝓞 ℚ) (𝓞 (q0FixedField p N W))))) x
  ext b
  rw [GlobalNumberFields.mem_sIdeles_iff, GlobalNumberFields.mem_sIdeles_iff]
  refine forall_congr' fun w ↦ imp_congr_left ?_
  rw [Finset.mem_coe, mem_q0RamifiedFinset_iff, HeightOneSpectrum.mem_primesAbove_iff,
    HeightOneSpectrum.under_under]

/-- Additive equivalence identifying `Additive (sIdeles (q0TopField p N W U) S_F)` with
`U`-invariants of `q0SIdelesAddSubgroup p N`. -/
def q0SIdelesLayerCoeffEquiv (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    Additive (GlobalNumberFields.sIdeles (K := q0FixedField p N W) (q0TopField p N W U)
      (q0RamifiedFinset p N hN W)) ≃+
      FixedPoints.addSubgroup U.toSubgroup (q0SIdelesAddSubgroup p N) where
  toFun a :=
    let E := q0TopField p N W U
    have hkerE : sepSRamifiedKer p N ≤ E.fixingSubgroup := by
      rw [fixingSubgroup_q0TopField]
      exact sepSRamifiedKer_le_q0LiftTop p N W U
    have ha_rat : a.toMul.1 ∈ GlobalNumberFields.sIdeles (K := ℚ) E (ratModularRamifiedSet p N) :=
      (sIdeles_q0TopField_eq p N hN W U) ▸ a.toMul.2
    have hfixK : ideleCoeffOfIntermediateField ℚ E (.ofMul a.toMul.1) ∈
        FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ) :=
      (FixedPoints.mem_addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ) _).mpr fun k ↦
        smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup (hkerE k.2) a.toMul.1
    have hmemS : (⟨ideleCoeffOfIntermediateField ℚ E (.ofMul a.toMul.1), hfixK⟩ :
        FixedPoints.addSubgroup _ _) ∈ q0SIdelesAddSubgroup p N :=
      (ideleCoeffOfIntermediateField_mem_q0SIdeles_iff p N E hkerE a.toMul.1).mpr ha_rat
    ⟨⟨⟨_, hfixK⟩, hmemS⟩, (FixedPoints.mem_addSubgroup _ _ _).mpr fun u ↦ Subtype.ext <|
      Subtype.ext <| by
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective u.1.1
        have hgE : g ∈ E.fixingSubgroup := by
          rw [fixingSubgroup_q0TopField]
          exact ⟨u.1, u.2, hg.symm⟩
        let z0 : FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ) := ⟨_, hfixK⟩
        change (u.1.1 • z0).1 = z0.1
        rw [← hg, coe_quotientMk_smul_fixedPoints (sepSRamifiedKer p N) g z0]
        exact smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup hgE a.toMul.1⟩
  invFun c :=
    let E := q0TopField p N W U
    have hkerE : sepSRamifiedKer p N ≤ E.fixingSubgroup := by
      rw [fixingSubgroup_q0TopField]
      exact sepSRamifiedKer_le_q0LiftTop p N W U
    have hc_lvl : ideleCoeffEquivIdeleFormation ℚ c.1.1.1 ∈
        (ideleFormation ℚ).level (q0LiftTopOpenSubgroup p N W U) :=
      (ideleFormation ℚ).mem_level.mpr fun v hv ↦ by
        rcases hv with ⟨w, hwU, hvw⟩
        have hfix : (w : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) • c.1 = c.1 :=
          (FixedPoints.mem_addSubgroup U.toSubgroup _ c.1).mp c.2 ⟨w, hwU⟩
        have hvw' : (w : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) =
            QuotientGroup.mk v := hvw
        rw [hvw'] at hfix
        have h1 : (((QuotientGroup.mk v :
            TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) • c.1.1).1) = c.1.1.1 :=
          congrArg (fun z : q0SIdelesAddSubgroup p N ↦ z.1.1) hfix
        rw [coe_quotientMk_smul_fixedPoints (sepSRamifiedKer p N) v c.1.1] at h1
        rw [← ideleCoeffEquivIdeleFormation_smul]
        exact congrArg (ideleCoeffEquivIdeleFormation ℚ) h1
    let b := ((ideleLevelEquiv (q0TopField_eq p N W U).symm).symm ⟨_, hc_lvl⟩).toMul
    have hb_eq : ideleCoeffOfIntermediateField ℚ E (.ofMul b) = c.1.1.1 := by
      apply (ideleCoeffEquivIdeleFormation ℚ).injective
      have happ := (ideleLevelEquiv (q0TopField_eq p N W U).symm).apply_symm_apply ⟨_, hc_lvl⟩
      exact (ideleLevelEquiv_apply_coe (q0TopField_eq p N W U).symm (.ofMul b)).symm.trans
        (congrArg Subtype.val happ)
    have hb_rat : b ∈ GlobalNumberFields.sIdeles (K := ℚ) E (ratModularRamifiedSet p N) :=
      (ideleCoeffOfIntermediateField_mem_q0SIdeles_iff p N E hkerE b).mp <| by
        have hsub : (⟨ideleCoeffOfIntermediateField ℚ E (.ofMul b),
            (FixedPoints.mem_addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ) _).mpr fun k ↦
              smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup (hkerE k.2) b⟩ :
            FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ)) = c.1.1 :=
          Subtype.ext hb_eq
        exact hsub ▸ c.1.2
    Additive.ofMul ⟨b, (sIdeles_q0TopField_eq p N hN W U).symm ▸ hb_rat⟩
  left_inv a := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Additive.ofMul.injective
    apply ideleCoeffOfIntermediateField_injective (K := ℚ) (E := q0TopField p N W U)
    apply (ideleCoeffEquivIdeleFormation ℚ).injective
    exact (ideleLevelEquiv_apply_coe (q0TopField_eq p N W U).symm _).symm.trans
      (congrArg Subtype.val
        ((ideleLevelEquiv (q0TopField_eq p N W U).symm).apply_symm_apply _))
  right_inv c := Subtype.ext (Subtype.ext (Subtype.ext <| by
    apply (ideleCoeffEquivIdeleFormation ℚ).injective
    exact (ideleLevelEquiv_apply_coe (q0TopField_eq p N W U).symm _).symm.trans
      (congrArg Subtype.val
        ((ideleLevelEquiv (q0TopField_eq p N W U).symm).apply_symm_apply _))))
  map_add' a₁ a₂ := Subtype.ext (Subtype.ext (Subtype.ext <| by
    change ideleCoeffOfIntermediateField ℚ (q0TopField p N W U) (.ofMul (a₁.toMul.1 * a₂.toMul.1)) =
      ideleCoeffOfIntermediateField ℚ (q0TopField p N W U) (.ofMul a₁.toMul.1) +
        ideleCoeffOfIntermediateField ℚ (q0TopField p N W U) (.ofMul a₂.toMul.1)
    rw [ofMul_mul, map_add]))

/-- Underlying idele coordinate of `q0SIdelesLayerCoeffEquiv`. -/
theorem coe_q0SIdelesLayerCoeffEquiv_apply (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (a : Additive (GlobalNumberFields.sIdeles (K := q0FixedField p N W) (q0TopField p N W U)
      (q0RamifiedFinset p N hN W))) :
    (((q0SIdelesLayerCoeffEquiv p N hN W U a : FixedPoints.addSubgroup U.toSubgroup
      (q0SIdelesAddSubgroup p N)).1 : q0SIdelesAddSubgroup p N).1 :
      FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ)).1 =
      ideleCoeffOfIntermediateField ℚ (q0TopField p N W U) (.ofMul a.toMul.1) :=
  (rfl)

private theorem coe_layerGal_smul_q0SIdeles (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (g : (q0NormalLayer p N W U).ground)
    (c : FixedPoints.addSubgroup U.toSubgroup (q0SIdelesAddSubgroup p N)) :
    ((((q0LayerGalEquivQuot p N W U (QuotientGroup.mk g) • c).1).1).1) = g.1 • c.1.1.1 := by
  let w : W.toSubgroup := ⟨QuotientGroup.mk g.1, mem_q0NormalLayer_ground p N W U g⟩
  rw [q0LayerGalEquivQuot_mk]
  exact (congrArg (fun z : q0SIdelesAddSubgroup p N ↦ z.1.1)
    (coe_quotientMk_smul_fixedPoints U.toSubgroup w c)).trans
    (coe_quotientMk_smul_fixedPoints (sepSRamifiedKer p N) g.1 c.1.1)

private theorem ideleCoeffOfIntermediateField_smul_sIdeles
    {F E : IntermediateField ℚ (SeparableClosure ℚ)} [NumberField E] [Algebra F E]
    {S : Set (HeightOneSpectrum (𝓞 F))} (g : TauCeti.AbsoluteGaloisGroup ℚ) (τ : E ≃ₐ[F] E)
    (hcomm : ∀ x : E, ((τ x : E) : SeparableClosure ℚ) = g x)
    (a : GlobalNumberFields.sIdeles (K := F) E S) :
    ideleCoeffOfIntermediateField ℚ E (.ofMul (τ • a).1) =
      g • ideleCoeffOfIntermediateField ℚ E (.ofMul a.1) := by
  refine Eq.trans ?_ (smul_ideleCoeffOfIntermediateField g τ.toRingEquiv hcomm a.1).symm
  refine congrArg (fun u ↦ ideleCoeffOfIntermediateField ℚ E (.ofMul u)) ?_
  exact Units.ext ((congrArg Units.val (GlobalNumberFields.coe_smul_sIdeles τ a)).trans <|
    (GlobalNumberFields.coe_idele_smul τ a.1).trans
      (GlobalNumberFields.adeleGaloisAction_apply _ _ τ a.1))

private theorem q0SIdelesLayerCoeffEquiv_smul_mk (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (g : (q0NormalLayer p N W U).ground)
    (a : GlobalNumberFields.sIdeles (K := q0FixedField p N W) (q0TopField p N W U)
      (q0RamifiedFinset p N hN W)) :
    q0SIdelesLayerCoeffEquiv p N hN W U
        (Additive.ofMul (q0QuotEquivGal p N W U
          (q0LayerGalEquivQuot p N W U (QuotientGroup.mk g)) • a)) =
      q0LayerGalEquivQuot p N W U (QuotientGroup.mk g) •
        q0SIdelesLayerCoeffEquiv p N hN W U (Additive.ofMul a) :=
  Subtype.ext (Subtype.ext (Subtype.ext <|
    (coe_q0SIdelesLayerCoeffEquiv_apply p N hN W U _).trans
      ((ideleCoeffOfIntermediateField_smul_sIdeles g.1 _
        (coe_q0QuotEquivGal_mk_apply p N W U g) a).trans
        ((congrArg (fun v : IdeleCoeff ℚ ↦ g.1 • v)
          (coe_q0SIdelesLayerCoeffEquiv_apply p N hN W U (Additive.ofMul a)).symm).trans
            (coe_layerGal_smul_q0SIdeles p N W U g _).symm))))

/-- Galois equivariance of `q0SIdelesLayerCoeffEquiv` along `(q0QuotEquivGal p N W U).symm`. -/
theorem q0SIdelesLayerCoeffEquiv_smul (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (σ : Gal(q0TopField p N W U/q0FixedField p N W))
    (a : GlobalNumberFields.sIdeles (K := q0FixedField p N W) (q0TopField p N W U)
      (q0RamifiedFinset p N hN W)) :
    q0SIdelesLayerCoeffEquiv p N hN W U (Additive.ofMul (σ • a)) =
      (q0QuotEquivGal p N W U).symm σ •
        q0SIdelesLayerCoeffEquiv p N hN W U (Additive.ofMul a) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    ((q0LayerGalEquivQuot p N W U).symm ((q0QuotEquivGal p N W U).symm σ))
  have hq : (q0QuotEquivGal p N W U).symm σ =
      q0LayerGalEquivQuot p N W U (QuotientGroup.mk g) := by
    rw [hg, MulEquiv.apply_symm_apply]
  have hσ : σ = q0QuotEquivGal p N W U (q0LayerGalEquivQuot p N W U (QuotientGroup.mk g)) :=
    ((q0QuotEquivGal p N W U).apply_symm_apply σ).symm.trans (congrArg (q0QuotEquivGal p N W U) hq)
  exact (congrArg (fun τ ↦ q0SIdelesLayerCoeffEquiv p N hN W U (Additive.ofMul (τ • a))) hσ).trans
    ((q0SIdelesLayerCoeffEquiv_smul_mk p N hN W U g a).trans
      (congrArg (fun q ↦ q • q0SIdelesLayerCoeffEquiv p N hN W U (Additive.ofMul a)) hq.symm))

/-- Injectivity of `sIdelesToIdeles` on positive-degree group cohomology when `L / K` is
unramified outside `S`. -/
theorem sIdelesToIdeles_groupCohomology_injective {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : NumberField.ramifiedSupport K L ⊆ S)
    (n : ℕ) [NeZero n] :
    Function.Injective
      (groupCohomology.map (A := sIdelesRep (K := K) L S) (B := idelesRep K L)
        (MonoidHom.id (L ≃ₐ[K] L)) (sIdelesToIdeles (K := K) L S) n) := by
  let F := tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[K] L) (n : ℤ)
  let e := _root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := L ≃ₐ[K] L) n
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  let y : tateCohomology (sIdelesRep (K := K) L S) n := e.inv.app _ z
  have hy : (F.map (sIdelesToIdeles (K := K) L S)).hom y = 0 :=
    calc (F.map (sIdelesToIdeles (K := K) L S)).hom y
      _ = (e.inv.app _ ≫ F.map (sIdelesToIdeles (K := K) L S)).hom z :=
        (ModuleCat.comp_apply _ _ z).symm
      _ = ((groupCohomology.functor ℤ (L ≃ₐ[K] L) n).map
          (sIdelesToIdeles (K := K) L S) ≫ e.inv.app _).hom z := by rw [e.inv.naturality]
      _ = (e.inv.app _).hom
          (groupCohomology.map (A := sIdelesRep (K := K) L S) (B := idelesRep K L)
            (MonoidHom.id (L ≃ₐ[K] L)) (sIdelesToIdeles (K := K) L S) n z) := by
        rw [groupCohomology.functor_map]
        exact ModuleCat.comp_apply _ _ z
      _ = 0 := by
        rw [hz]
        exact map_zero _
  suffices hy0 : y = 0 from
    (e.app _).symm.toLinearEquiv.injective (hy0.trans (map_zero _).symm)
  have hy_comp {Y Z : Rep ℤ (L ≃ₐ[K] L)} (f : sIdelesRep (K := K) L S ⟶ Y) (g : Y ⟶ Z)
      (g' : idelesRep K L ⟶ Z) (hfg : f ≫ g = sIdelesToIdeles (K := K) L S ≫ g') :
      (F.map g).hom ((F.map f).hom y) = 0 := by
    have h1 := congrArg (fun φ ↦ (F.map φ).hom y) hfg
    simpa only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hy, map_zero] using h1
  have hiso {Y Z : Rep ℤ (L ≃ₐ[K] L)} (f : sIdelesRep (K := K) L S ⟶ Y) (eIso : Y ≅ Z)
      (he : (F.map (f ≫ eIso.hom)).hom y = 0) : (F.map f).hom y = 0 := by
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at he
    exact (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)).1 he
  have hfin' : (F.map (sIdelesToFiniteSIdeles L S)).hom y = 0 := by
    refine hiso _ (finiteSIdelesPiIso L S) <|
      (TateCohomology.linearEquivPi _ n).injective (funext fun i ↦ ?_)
    rw [TateCohomology.linearEquivPi_apply, map_zero, Pi.zero_apply]
    rcases i with v | v
    · refine hy_comp _ _ (idelesToSemilocalUnits L v.1) ?_
      ext (x : Additive (GlobalNumberFields.sIdeles (K := K) L S))
      have h : (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v.1).hom x =
          Additive.ofMul (finiteIdeleSemilocalHom L v.1
            (IdeleGroup.toFiniteIdele (𝓞 L) L x.toMul.1)) :=
        (congrArg (idelesToSemilocalUnits L v.1).hom
          (sIdelesToIdeles_hom_apply (K := K) L S x)).trans
            (idelesToSemilocalUnits_hom_apply L v.1 _)
      exact ((Rep.piProj_hom_apply _ _).trans <|
        (congrArg (fun z ↦ (finiteSIdelesPiIso L S).hom.hom z (Sum.inl v))
          (sIdelesToFiniteSIdeles_hom_apply L S x)).trans
            (finiteSIdelesPiIso_hom_apply_inl L S _ v)).trans h.symm
    · obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v.1
      have hv_not : w.under (𝓞 K) ∉ S := hw ▸ v.2
      have _ := TauCeti.NumberField.isUnramifiedAway_ramifiedSupport (w.under (𝓞 K))
        (fun h ↦ hv_not (hS h)) w.asIdeal
      have hz0 : IsZero (tateCohomology (semilocalIntegralUnitsRep L v.1) n) :=
        hw ▸ isZero_tateCohomology_semilocalIntegralUnitsRep_of_neZero (w.under (𝓞 K)) w n
      exact (ModuleCat.subsingleton_of_isZero hz0).elim _ _
  have hinf' : (F.map (idelesToInfiniteIdeles K L)).hom
      ((F.map (sIdelesToIdeles (K := K) L S)).hom y) = 0 := by
    rw [hy, map_zero]
  have hy0 := congrArg (fun φ ↦ (F.map φ).hom y) (sIdeles_hom_decomp L S)
  simpa only [CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply,
    Functor.map_add, ModuleCat.hom_add, LinearMap.add_apply, Functor.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, hinf', hfin', map_zero, add_zero] using hy0

/-- Every positive-degree idelic cohomology class of `L / K` with vanishing semilocal components
outside `S ⊇ ramifiedSupport K L` lifts to `sIdelesRep L S`. -/
theorem exists_sIdeles_groupCohomology_of_semilocal_eq_zero {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : NumberField.ramifiedSupport K L ⊆ S)
    (n : ℕ) [NeZero n] (x : groupCohomology (idelesRep K L) n)
    (hx : ∀ v ∉ S, groupCohomology.map (A := idelesRep K L) (B := semilocalUnitsRep L v)
      (MonoidHom.id (L ≃ₐ[K] L)) (idelesToSemilocalUnits L v) n x = 0) :
    ∃ z : groupCohomology (sIdelesRep (K := K) L S) n,
      groupCohomology.map (A := sIdelesRep (K := K) L S) (B := idelesRep K L)
        (MonoidHom.id (L ≃ₐ[K] L)) (sIdelesToIdeles (K := K) L S) n z = x := by
  classical
  let F := tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[K] L) (n : ℤ)
  let e := _root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := L ≃ₐ[K] L) n
  have hF {X Y Z : Rep ℤ (L ≃ₐ[K] L)} (f : X ⟶ Y) (g : Y ⟶ Z) (c : tateCohomology X n) :
      (F.map g).hom ((F.map f).hom c) = (F.map (f ≫ g)).hom c := by
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  let x' : tateCohomology (idelesRep K L) n := e.inv.app _ x
  have hx' : ∀ v ∉ S, (F.map (idelesToSemilocalUnits L v)).hom x' = 0 := fun v hv ↦
    calc (F.map (idelesToSemilocalUnits L v)).hom x'
      _ = (e.inv.app _ ≫ F.map (idelesToSemilocalUnits L v)).hom x :=
        (ModuleCat.comp_apply _ _ x).symm
      _ = ((groupCohomology.functor ℤ (L ≃ₐ[K] L) n).map
          (idelesToSemilocalUnits L v) ≫ e.inv.app _).hom x := by rw [e.inv.naturality]
      _ = (e.inv.app _).hom
          (groupCohomology.map (A := idelesRep K L) (B := semilocalUnitsRep L v)
            (MonoidHom.id (L ≃ₐ[K] L)) (idelesToSemilocalUnits L v) n x) := by
        rw [groupCohomology.functor_map]
        exact ModuleCat.comp_apply _ _ x
      _ = 0 := by
        rw [hx v hv]
        exact map_zero _
  let y : ∀ v, tateCohomology (semilocalUnitsRep L v) n :=
    fun v ↦ (F.map (idelesToSemilocalUnits L v)).hom x'
  let z_inf : ∀ w, tateCohomology (GlobalNumberFields.infiniteSemilocalUnitsRep L w) n :=
    fun w ↦ (F.map (idelesToInfiniteSemilocalUnits L w)).hom x'
  obtain ⟨a, ha⟩ : ∃ a : tateCohomology (finiteSIdelesRep L S) n, ∀ v : S,
      (F.map ((finiteSIdelesPiIso L S).hom ≫ Rep.piProj _ (Sum.inl v))).hom a = y v.1 :=
    ⟨(F.map (finiteSIdelesPiIso L S).inv).hom
      ((TateCohomology.linearEquivPi _ n).symm (Sum.rec (fun v ↦ y v.1) fun _ ↦ 0)), fun v ↦ by
        rw [hF, Iso.inv_hom_id_assoc, ← TateCohomology.linearEquivPi_apply,
          LinearEquiv.apply_symm_apply]⟩
  obtain ⟨b, hb⟩ : ∃ b : tateCohomology (GlobalNumberFields.infiniteIdelesRep K L) n, ∀ w,
      (F.map ((GlobalNumberFields.infiniteIdelesPiIso K L).hom ≫
        Rep.piProj _ w)).hom b = z_inf w :=
    ⟨(F.map (GlobalNumberFields.infiniteIdelesPiIso K L).inv).hom
      ((TateCohomology.linearEquivPi _ n).symm z_inf), fun w ↦ by
        rw [hF, Iso.inv_hom_id_assoc, ← TateCohomology.linearEquivPi_apply,
          LinearEquiv.apply_symm_apply]⟩
  let c : tateCohomology (sIdelesRep (K := K) L S) n :=
    (F.map (finiteSIdelesToSIdeles L S)).hom a + (F.map (infiniteIdelesToSIdeles L S)).hom b
  have hcf : (F.map (sIdelesToFiniteSIdeles L S)).hom c = a := by
    rw [map_add, hF, hF, finiteSIdelesToSIdeles_comp_sIdelesToFiniteSIdeles,
      infiniteIdelesToSIdeles_comp_sIdelesToFiniteSIdeles, F.map_id, F.map_zero,
      ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply, add_zero]
  have hci : (F.map (sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteIdeles K L)).hom c = b := by
    rw [map_add, hF, hF, finiteSIdelesToSIdeles_comp_idelesToInfiniteIdeles,
      infiniteIdelesToSIdeles_comp_idelesToInfiniteIdeles, F.map_zero, F.map_id,
      ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_id, LinearMap.id_apply, zero_add]
  have hc_eq : (F.map (sIdelesToIdeles (K := K) L S)).hom c = x' := by
    refine sub_eq_zero.mp (eq_zero_of_forall_map_semilocal_eq_zero L n (fun v ↦ ?_) (fun w ↦ ?_))
    · rw [map_sub, sub_eq_zero, hF]
      by_cases hv : v ∈ S
      · have hcomp : sIdelesToFiniteSIdeles L S ≫ (finiteSIdelesPiIso L S).hom ≫
            Rep.piProj _ (Sum.inl ⟨v, hv⟩) =
            sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v := by
          ext (u : Additive (GlobalNumberFields.sIdeles (K := K) L S))
          have h : (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v).hom u =
              Additive.ofMul (finiteIdeleSemilocalHom L v
                (IdeleGroup.toFiniteIdele (𝓞 L) L u.toMul.1)) :=
            (congrArg (idelesToSemilocalUnits L v).hom
              (sIdelesToIdeles_hom_apply (K := K) L S u)).trans
                (idelesToSemilocalUnits_hom_apply L v _)
          exact ((Rep.piProj_hom_apply _ _).trans <|
            (congrArg (fun q ↦ (finiteSIdelesPiIso L S).hom.hom q (Sum.inl ⟨v, hv⟩))
              (sIdelesToFiniteSIdeles_hom_apply L S u)).trans
                (finiteSIdelesPiIso_hom_apply_inl L S _ ⟨v, hv⟩)).trans h.symm
        exact (congrArg (fun φ ↦ (F.map φ).hom c) hcomp).symm.trans
          ((hF _ _ c).symm.trans ((congrArg _ hcf).trans (ha ⟨v, hv⟩)))
      · let v_out : {v' : HeightOneSpectrum (𝓞 K) // v' ∉ S} := ⟨v, hv⟩
        let f_inr : sIdelesRep (K := K) L S ⟶ semilocalIntegralUnitsRep L v :=
          sIdelesToFiniteSIdeles L S ≫ (finiteSIdelesPiIso L S).hom ≫
            Rep.piProj _ (Sum.inr v_out)
        have hcomp : f_inr ≫ semilocalIntegralUnitsIncl L v =
            sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v := by
          ext (u : Additive (GlobalNumberFields.sIdeles (K := K) L S))
          have h1 : f_inr.hom u =
              Additive.ofMul (⟨finiteIdeleSemilocalHom L v
                (IdeleGroup.toFiniteIdele (𝓞 L) L u.toMul.1),
                mem_finiteSIdeles_iff.1 (toFiniteIdele_mem_finiteSIdeles_iff.2 u.toMul.2) v hv⟩ :
                semilocalIntegralUnits L v) :=
            (Rep.piProj_hom_apply _ _).trans <|
              (congrArg (fun q ↦ (finiteSIdelesPiIso L S).hom.hom q (Sum.inr v_out))
                (sIdelesToFiniteSIdeles_hom_apply L S u)).trans
                  (finiteSIdelesPiIso_hom_apply_inr L S _ v_out)
          have h2 : (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v).hom u =
              Additive.ofMul (finiteIdeleSemilocalHom L v
                (IdeleGroup.toFiniteIdele (𝓞 L) L u.toMul.1)) :=
            (congrArg (idelesToSemilocalUnits L v).hom
              (sIdelesToIdeles_hom_apply (K := K) L S u)).trans
                (idelesToSemilocalUnits_hom_apply L v _)
          exact ((congrArg (semilocalIntegralUnitsIncl L v).hom h1).trans
            (semilocalIntegralUnitsIncl_apply v _)).trans h2.symm
        obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
        have hv_not : w.under (𝓞 K) ∉ S := hw ▸ hv
        have _ := TauCeti.NumberField.isUnramifiedAway_ramifiedSupport (w.under (𝓞 K))
          (fun h ↦ hv_not (hS h)) w.asIdeal
        have hz0 : IsZero (tateCohomology (semilocalIntegralUnitsRep L v) n) :=
          hw ▸ isZero_tateCohomology_semilocalIntegralUnitsRep_of_neZero (w.under (𝓞 K)) w n
        have hsub := ModuleCat.subsingleton_of_isZero hz0
        rw [← hcomp, ← hF, hsub.elim ((F.map f_inr).hom c) 0, map_zero, hx' v hv]
    · rw [map_sub, sub_eq_zero]
      have hcomp_inf : sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteSemilocalUnits L w =
          (sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteIdeles K L) ≫
            (GlobalNumberFields.infiniteIdelesPiIso K L).hom ≫ Rep.piProj _ w := by
        ext (u : Additive (GlobalNumberFields.sIdeles (K := K) L S))
        apply (Additive.toMul (α := (w.Completion ⊗[K] L)ˣ)).injective
        apply Units.ext
        have h1 : (Additive.toMul (α := (w.Completion ⊗[K] L)ˣ)
            ((sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteSemilocalUnits L w).hom u) :
              w.Completion ⊗[K] L) =
            GlobalNumberFields.infiniteAdeleSemilocalHom L w (u.toMul.1 : AdeleRing (𝓞 L) L).1 :=
          (congrArg (fun q ↦ (Additive.toMul (α := (w.Completion ⊗[K] L)ˣ)
              ((idelesToInfiniteSemilocalUnits L w).hom q) : w.Completion ⊗[K] L))
            (sIdelesToIdeles_hom_apply (K := K) L S u)).trans
              (coe_idelesToInfiniteSemilocalUnits_hom_apply L w _)
        have h2 : (Additive.toMul (α := (w.Completion ⊗[K] L)ˣ)
            (((sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteIdeles K L) ≫
              (GlobalNumberFields.infiniteIdelesPiIso K L).hom ≫ Rep.piProj _ w).hom u) :
              w.Completion ⊗[K] L) =
            GlobalNumberFields.infiniteAdeleSemilocalHom L w (u.toMul.1 : AdeleRing (𝓞 L) L).1 :=
          (congrArg (fun q ↦ ((Additive.toMul (α := (w.Completion ⊗[K] L)ˣ) q : _) :
              w.Completion ⊗[K] L)) (Rep.piProj_hom_apply _ _)).trans <|
            (GlobalNumberFields.coe_infiniteIdelesPiIso_hom_apply _ w).trans <|
              congrArg (GlobalNumberFields.infiniteAdeleSemilocalHom L w) <|
                congrArg (fun q ↦ ((Additive.toMul q : (InfiniteAdeleRing L)ˣ) :
                  InfiniteAdeleRing L)) <|
                  (congrArg (idelesToInfiniteIdeles K L).hom
                    (sIdelesToIdeles_hom_apply (K := K) L S u)).trans
                      (idelesToInfiniteIdeles_hom_apply L _)
        exact h1.trans h2.symm
      exact (hF _ _ c).trans ((congrArg (fun φ ↦ (F.map φ).hom c) hcomp_inf).trans
        ((hF _ _ c).symm.trans ((congrArg _ hci).trans (hb w))))
  refine ⟨e.hom.app _ c, (e.app _).symm.toLinearEquiv.injective ?_⟩
  change (e.inv.app _).hom
      (groupCohomology.map (A := sIdelesRep (K := K) L S) (B := idelesRep K L)
        (MonoidHom.id (L ≃ₐ[K] L)) (sIdelesToIdeles (K := K) L S) n (e.hom.app _ c)) = x'
  rw [← groupCohomology.functor_map]
  have hnat := ConcreteCategory.congr_hom (e.inv.naturality (sIdelesToIdeles (K := K) L S))
    (e.hom.app _ c)
  simp only [ConcreteCategory.comp_apply] at hnat
  refine hnat.trans ?_
  have hcancel : (e.inv.app _).hom (e.hom.app _ c) = c :=
    (e.app _).hom_inv_id_apply c
  rw [hcancel]
  exact hc_eq

private theorem isZero_tateCohomology_three_infiniteSemilocalUnitsRep {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (w : InfinitePlace K) :
    IsZero (tateCohomology (GlobalNumberFields.infiniteSemilocalUnitsRep L w) 3) := by
  classical
  obtain ⟨wL, rfl⟩ := InfinitePlace.comap_surjective (K := L) w
  have _ := NumberField.InfinitePlace.isGalois_completion (wL.comap (algebraMap K L)) wL
  let A := Rep.ofAlgebraAutOnUnits (wL.comap (algebraMap K L)).Completion wL.Completion
  have _ : Subsingleton ((NormalLayer.ofOpenNormal
      (fixingOpenNormalSubgroup (wL.comap (algebraMap K L)).Completion wL.Completion)).H
      (unitsFormation (wL.comap (algebraMap K L)).Completion) 3) :=
    (infiniteClassFormation (wL.comap (algebraMap K L))).subsingleton_H3 _
  have _ : Subsingleton (groupCohomology A 3) :=
    (layerCohomologyEquiv (IsSepClosed.lift :
      wL.Completion →ₐ[(wL.comap (algebraMap K L)).Completion] SeparableClosure _)
      3).symm.injective.subsingleton
  have hA : IsZero (groupCohomology A 3) := ModuleCat.isZero_of_subsingleton _
  exact hA.of_iso <| (wL.comap (algebraMap K L)).infiniteSemilocalUnitsTateCohomologyIsoPos wL 3 ≪≫
    (_root_.TateCohomology.isoGroupCohomology 3).app A

private theorem subsingleton_groupCohomology_three_idelesRep {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Subsingleton (groupCohomology (idelesRep K L) 3) := by
  have hz : IsZero (tateCohomology (idelesRep K L) 3) := by
    have h0 (x : tateCohomology (idelesRep K L) 3) : x = 0 := by
      refine eq_zero_of_forall_map_semilocal_eq_zero L 3 (fun v ↦ ?_) (fun w ↦ ?_)
      · obtain ⟨wL, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
        let vK := wL.under (𝓞 K)
        let A := Rep.ofAlgebraAutOnUnits (vK.adicCompletion K) (wL.adicCompletion L)
        have _ : Subsingleton ((NormalLayer.ofOpenNormal
            (fixingOpenNormalSubgroup (vK.adicCompletion K) (wL.adicCompletion L))).H
            (unitsFormation (vK.adicCompletion K)) 3) :=
          (localClassFormation (vK.adicCompletion K)).subsingleton_H3 _
        have _ : Subsingleton (groupCohomology A 3) :=
          (layerCohomologyEquiv (IsSepClosed.lift :
            wL.adicCompletion L →ₐ[vK.adicCompletion K] SeparableClosure _)
            3).symm.injective.subsingleton
        have hA : IsZero (groupCohomology A 3) := ModuleCat.isZero_of_subsingleton _
        exact (ModuleCat.subsingleton_of_isZero (hA.of_iso <|
          vK.semilocalUnitsTateCohomologyIsoPos wL 3 ≪≫
            (_root_.TateCohomology.isoGroupCohomology 3).app A)).elim _ 0
      · exact (ModuleCat.subsingleton_of_isZero
          (isZero_tateCohomology_three_infiniteSemilocalUnitsRep (K := K) (L := L) w)).elim _ 0
    have : Subsingleton (tateCohomology (idelesRep K L) 3) := ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  exact ModuleCat.subsingleton_of_isZero <| hz.of_iso
    (((_root_.TateCohomology.isoGroupCohomology 3).app (idelesRep K L)).symm)

/-- Vanishing of `H¹(W, Q0SIdeles)` for every open subgroup `W : OpenSubgroup Q₀`. -/
theorem subsingleton_h1_q0SIdeles (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    Subsingleton (continuousCohomology 1
      (ofDiscreteModule ℤ W.toSubgroup (q0SIdelesAddSubgroup p N))) := by
  have _ : CompactSpace W.toSubgroup := isCompact_iff_compactSpace.mp W.isClosed.isCompact
  refine subsingleton_continuousCohomology_of_forall_quotient W.toSubgroup _ 1 fun U ↦ ?_
  have _ : Subsingleton (groupCohomology (sIdelesRep (K := q0FixedField p N W)
      (q0TopField p N W U) (q0RamifiedFinset p N hN W)) 1) :=
    (sIdelesToIdeles_groupCohomology_injective
      (ramifiedSupport_q0TopField_subset p N hN W U) 1).subsingleton
  exact subsingleton_groupCohomology_of_mulEquiv
    (q0QuotEquivGal p N W U).symm
    (q0SIdelesLayerCoeffEquiv p N hN W U) (q0SIdelesLayerCoeffEquiv_smul p N hN W U) 1

/-- Vanishing of `H³(W, Q0SIdeles)` for every open subgroup `W : OpenSubgroup Q₀`. -/
theorem subsingleton_h3_q0SIdeles (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ W.toSubgroup (q0SIdelesAddSubgroup p N))) := by
  have _ : CompactSpace W.toSubgroup := isCompact_iff_compactSpace.mp W.isClosed.isCompact
  refine subsingleton_continuousCohomology_of_forall_quotient W.toSubgroup _ 3 fun U ↦ ?_
  have _ : Subsingleton (groupCohomology
      (idelesRep (q0FixedField p N W) (q0TopField p N W U)) 3) :=
    subsingleton_groupCohomology_three_idelesRep
  have _ : Subsingleton (groupCohomology (sIdelesRep (K := q0FixedField p N W)
      (q0TopField p N W U) (q0RamifiedFinset p N hN W)) 3) :=
    (sIdelesToIdeles_groupCohomology_injective
      (ramifiedSupport_q0TopField_subset p N hN W U) 3).subsingleton
  exact subsingleton_groupCohomology_of_mulEquiv
    (q0QuotEquivGal p N W U).symm
    (q0SIdelesLayerCoeffEquiv p N hN W U) (q0SIdelesLayerCoeffEquiv_smul p N hN W U) 3

end IdeleClassAndSIdeleVanishing

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
