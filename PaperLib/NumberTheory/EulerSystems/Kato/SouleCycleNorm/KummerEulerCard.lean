/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisCohomology.KummerSelmerCard
public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.PlusDimension

import PaperLib.NumberTheory.Iwasawa.TateChernBijection.HermiteMilnorLimit
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
import TauCeti.RepresentationTheory.Homological.ContCohomology.Finiteness
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Kummer Euler–Poincaré Cardinality and General Cohomological Finiteness

This file establishes degree-zero `S`-unit and root-of-unity identifications, unconditional
Hermite–Minkowski `H¹` finiteness, the exact Kummer Euler–Poincaré cardinality identity for
`p`-th roots of unity, and general cohomological finiteness in degrees `i ≤ 2` for finite
`p`-primary discrete modules over open subgroups `W` of the maximal `S`-ramified Galois quotient.

## Main definitions

* `q0SUnitsH0Equiv`: canonical additive equivalence `H⁰(W, Q0SUnits) ≃+ Additive U_{F, S_F}`.
* `q0RootsH0Equiv`: canonical additive equivalence `H⁰(W, Q0Roots) ≃+ Additive (rootsOfUnity p F)`.

## Main results

* `finite_h1_q0SUnits`: finiteness of `H¹(W, Q0SUnits)` via the finite `S`-class quotient.
* `finite_h1_q0Discrete`: Hermite–Minkowski finiteness of `H¹(W, M)` for any finite discrete
  `W`-module `M`.
* `finite_h2_and_natCard_kummer_euler_q0Roots`: finiteness of `H²(W, μ_p)` and the exact Kummer
  Euler–Poincaré cardinality identity
  `#H⁰(W, μ_p) * #H²(W, μ_p) * p ^ |V_∞(F)| = #H¹(W, μ_p) * (gcd p 2) ^ r₁(F)`.
* `finite_continuousCohomology_q0_le_two`: finiteness of `H^i(W, M)` in degrees `i ≤ 2` for every
  finite `p`-primary discrete `W`-module `M`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Grundlehren 323, Springer,
  Ch. VIII §3 and §7.
* J. S. Milne, *Arithmetic Duality Theorems*, Ch. I §4–§5.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum PaperLib PaperLib.Iwasawa.TateChernBijection
open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped NumberField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Degree-Zero `S`-Unit and Root-of-Unity Identifications -/

section DegreeZeroAndClassFiniteness

private theorem q0LiftTopOpenSubgroup_top_eq (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    (q0LiftTopOpenSubgroup p N W ⊤).toSubgroup = (q0LiftOpenSubgroup p N W).toSubgroup := by
  ext g
  change QuotientGroup.mk' (sepSRamifiedKer p N) g ∈
      Subgroup.map W.toSubgroup.subtype (⊤ : OpenNormalSubgroup W.toSubgroup).toSubgroup ↔
    g ∈ q0LiftOpenSubgroup p N W
  rw [QuotientGroup.mk'_apply, Subgroup.mem_map, mem_q0LiftOpenSubgroup_iff]
  exact ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ w.2, fun hg ↦ ⟨⟨QuotientGroup.mk g, hg⟩, trivial, rfl⟩⟩

private theorem q0TopField_top_eq (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    q0TopField p N W ⊤ = q0FixedField p N W := by
  rw [q0TopField_eq, q0FixedField_eq, q0LiftTopOpenSubgroup_top_eq]

private def fixedPointsTopEquivH0 {G M : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [DistribMulAction G M] :
    FixedPoints.addSubgroup (⊤ : OpenNormalSubgroup G).toSubgroup M ≃+ H0 G M where
  toFun m := ⟨m.1, (FixedPoints.mem_addSubgroup G M m.1).mpr fun g ↦
    (FixedPoints.mem_addSubgroup _ M m.1).mp m.2 ⟨g, trivial⟩⟩
  invFun m := ⟨m.1, (FixedPoints.mem_addSubgroup _ M m.1).mpr fun g ↦
    (FixedPoints.mem_addSubgroup G M m.1).mp m.2 g.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem q0SIdelesH0_apply_eq (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (a : GlobalNumberFields.sIdeles (K := q0FixedField p N W) (q0TopField p N W ⊤)
      (q0RamifiedFinset p N hN W)) :
    (((fixedPointsTopEquivH0 (q0SIdelesLayerCoeffEquiv p N hN W ⊤ (.ofMul a))).1 :
      q0SIdelesAddSubgroup p N).1 : FixedPoints.addSubgroup _ _).1 =
      ideleCoeffOfIntermediateField ℚ (q0TopField p N W ⊤) (.ofMul a.1) :=
  coe_q0SIdelesLayerCoeffEquiv_apply p N hN W ⊤ (.ofMul a)

private theorem coe_coe_q0SIdeleShortExact_proj (p N : ℕ) (x : q0SIdelesAddSubgroup p N) :
    ((q0SIdeleShortExact p N).proj x).1.1 = ideleClassMk ℚ x.1.1 := by
  have h := coe_q0ClassQuot_incl_q0SIdele_proj p N x
  rwa [q0ClassQuotShortExact_incl] at h

private def sIdeles_q0TopField_top_eq_of_eq
    {F E : IntermediateField ℚ (SeparableClosure ℚ)} [NumberField F] [NumberField E]
    (hEF : E = F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    [instO : Algebra (𝓞 F) (𝓞 E)] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (h_alg : ∀ x : 𝓞 F,
      (((@algebraMap (𝓞 F) (𝓞 E) _ _ instO x : 𝓞 E) : E) : SeparableClosure ℚ) =
        ((x : F) : SeparableClosure ℚ)) :
    (primesAbove (𝓞 F) (𝓞 E) (S : Set (HeightOneSpectrum (𝓞 F)))).unit E ≃*
      (S : Set (HeightOneSpectrum (𝓞 F))).unit F := by
  subst hEF
  have hidO : ∀ x : 𝓞 E, @algebraMap (𝓞 E) (𝓞 E) _ _ instO x = x := fun x ↦
    Subtype.ext (Subtype.ext (h_alg x))
  exact MulEquiv.subgroupCongr (by
    ext u
    simp only [Set.mem_unit_iff, HeightOneSpectrum.mem_primesAbove_iff]
    refine forall_congr' fun v ↦ imp_congr_left (not_congr (iff_of_eq
      (congrArg (· ∈ (S : Set (HeightOneSpectrum (𝓞 E)))) ?_)))
    refine HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
    change @algebraMap (𝓞 E) (𝓞 E) _ _ instO x ∈ v.asIdeal ↔ x ∈ v.asIdeal
    rw [hidO])

private def addEquivUnitOfInjective {A E : Type} [AddCommGroup A] [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E)))
    (toId : A →+ Additive (IdeleGroup (𝓞 E) E)) (htoId_inj : Injective toId)
    (hmem : ∀ x : A, ∃ u : Eˣ, u ∈ T.unit E ∧ IdeleGroup.unitEmbedding (𝓞 E) E u = (toId x).toMul)
    (hsurj : ∀ u : T.unit E, ∃ x : A, (toId x).toMul = IdeleGroup.unitEmbedding (𝓞 E) E u.1) :
    A ≃+ Additive (T.unit E) := by
  have hinj : Injective (IdeleGroup.unitEmbedding (𝓞 E) E) :=
    Units.map_injective (AdeleRing.algebraMap_injective (𝓞 E) E)
  let toUnit : A →+ Additive (T.unit E) :=
    { toFun := fun x ↦ Additive.ofMul ⟨(hmem x).choose, (hmem x).choose_spec.1⟩
      map_zero' := Additive.toMul.injective <| Subtype.ext <| hinj <| by
        change IdeleGroup.unitEmbedding (𝓞 E) E (hmem 0).choose =
          IdeleGroup.unitEmbedding (𝓞 E) E 1
        rw [(hmem 0).choose_spec.2, map_zero, map_one]
        rfl
      map_add' := fun x y ↦ Additive.toMul.injective <| Subtype.ext <| hinj <| by
        change IdeleGroup.unitEmbedding (𝓞 E) E (hmem (x + y)).choose =
          IdeleGroup.unitEmbedding (𝓞 E) E ((hmem x).choose * (hmem y).choose)
        rw [(hmem (x + y)).choose_spec.2, map_mul, (hmem x).choose_spec.2,
          (hmem y).choose_spec.2, map_add]
        rfl }
  refine AddEquiv.ofBijective toUnit ⟨fun x y hxy ↦ htoId_inj ?_, fun u ↦ ?_⟩
  · have heq : (hmem x).choose = (hmem y).choose :=
      congrArg Subtype.val (Additive.ofMul.injective hxy)
    apply Additive.toMul.injective
    rw [← (hmem x).choose_spec.2, ← (hmem y).choose_spec.2, heq]
  · obtain ⟨x, hx⟩ := hsurj u.toMul
    refine ⟨x, Additive.toMul.injective <| Subtype.ext <| hinj ?_⟩
    change IdeleGroup.unitEmbedding (𝓞 E) E (hmem x).choose =
      IdeleGroup.unitEmbedding (𝓞 E) E u.toMul.1
    rw [(hmem x).choose_spec.2, hx]

private theorem idele_mem_principalSubgroup_iff_ideleClassMk_eq_zero
    {E : IntermediateField ℚ (SeparableClosure ℚ)} [NumberField E]
    (b : IdeleGroup (𝓞 E) E) :
    ideleClassMk ℚ (ideleCoeffOfIntermediateField ℚ E (.ofMul b)) = 0 ↔
      b ∈ IdeleGroup.principalSubgroup (𝓞 E) E := by
  rw [ideleClassMk_eq_zero_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hu_fix : ∀ g ∈ E.fixingSubgroup, g • u = u := fun g hg ↦ principalIdele_injective <| by
      rw [map_smul, hu]
      exact smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup hg b
    have hu_mem : (u.toMul : SeparableClosure ℚ) ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E]
      intro ⟨g, hg⟩
      exact congrArg (fun z : UnitsCoeff ℚ ↦ (z.toMul : SeparableClosure ℚ)) (hu_fix g hg)
    have hu_ne : (⟨(u.toMul : SeparableClosure ℚ), hu_mem⟩ : E) ≠ 0 :=
      fun h0 ↦ u.toMul.ne_zero (congrArg Subtype.val h0)
    let a : Eˣ := Units.mk0 ⟨_, hu_mem⟩ hu_ne
    have ha_eq : u = .ofMul (Units.map (algebraMap E (SeparableClosure ℚ)).toMonoidHom a) :=
      Additive.toMul.injective (Units.ext rfl)
    rw [ha_eq, principalIdele_ofMul_map_algebraMap] at hu
    exact ⟨a, Additive.ofMul.injective (ideleCoeffOfIntermediateField_injective hu)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨.ofMul (Units.map (algebraMap E (SeparableClosure ℚ)).toMonoidHom a),
      principalIdele_ofMul_map_algebraMap a⟩

private def q0SUnitsH0EquivTop (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    H0 W.toSubgroup (q0SUnitsAddSubgroup p N) ≃+
      Additive ((primesAbove (𝓞 (q0FixedField p N W)) (𝓞 (q0TopField p N W ⊤))
        (q0RamifiedFinset p N hN W : Set (HeightOneSpectrum (𝓞 (q0FixedField p N W))))).unit
        (q0TopField p N W ⊤)) := by
  let F := q0FixedField p N W
  let E := q0TopField p N W ⊤
  let S_F := q0RamifiedFinset p N hN W
  let T_E := primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))
  let eId := (q0SIdelesLayerCoeffEquiv p N hN W ⊤).trans fixedPointsTopEquivH0
  let S := (q0SIdeleShortExact p N).restrict W.toSubgroup
  let inclH0 : H0 W.toSubgroup (q0SUnitsAddSubgroup p N) →+
      H0 W.toSubgroup (q0SIdelesAddSubgroup p N) :=
    explicitCoeff0 W.toSubgroup (q0SUnitsAddSubgroup p N) S.inclDistribMulActionHom
  have hinclH0_val : ∀ x, (inclH0 x).1 = (q0SIdeleShortExact p N).incl x.1 := fun x ↦ by
    rw [coe_explicitCoeff0, DiscreteShortExact.inclDistribMulActionHom_apply,
      DiscreteShortExact.restrict_incl]
  have hinclH0_inj : Function.Injective inclH0 := fun a b hab ↦
    Subtype.ext ((q0SIdeleShortExact p N).incl_injective
      ((hinclH0_val a).symm.trans ((congrArg Subtype.val hab).trans (hinclH0_val b))))
  let toId : H0 W.toSubgroup (q0SUnitsAddSubgroup p N) →+
      Additive (GlobalNumberFields.sIdeles (K := F) E S_F) :=
    eId.symm.toAddMonoidHom.comp inclH0
  have htoId_inj : Function.Injective toId := eId.symm.injective.comp hinclH0_inj
  have hmem_princ : ∀ x : H0 W.toSubgroup (q0SUnitsAddSubgroup p N),
      (toId x).toMul.1 ∈ IdeleGroup.principalSubgroup (𝓞 E) E := fun x ↦ by
    rw [← idele_mem_principalSubgroup_iff_ideleClassMk_eq_zero]
    have h1 := q0SIdelesH0_apply_eq p N hN W (toId x).toMul
    have h2 : eId (toId x) = inclH0 x := eId.apply_symm_apply (inclH0 x)
    have h3 : (eId (toId x)).1.1.1 = ideleCoeffOfIntermediateField ℚ E (.ofMul (toId x).toMul.1) :=
      h1
    rw [← h3, h2, hinclH0_val]
    have hex := ((q0SIdeleShortExact p N).exact ((q0SIdeleShortExact p N).incl x.1)).mpr ⟨x.1, rfl⟩
    have hproj := congrArg (fun z : q0IdeleImAddSubgroup p N ↦ z.1.1) hex
    rwa [coe_coe_q0SIdeleShortExact_proj] at hproj
  let toIdG : H0 W.toSubgroup (q0SUnitsAddSubgroup p N) →+ Additive (IdeleGroup (𝓞 E) E) :=
    (Subgroup.subtype _).toAdditive.comp toId
  have htoIdG_inj : Injective toIdG := fun x y h ↦
    htoId_inj (Additive.toMul.injective (Subtype.ext (Additive.ofMul.injective h)))
  refine addEquivUnitOfInjective T_E toIdG htoIdG_inj (fun x ↦ ?_) (fun u ↦ ?_)
  · refine (NumberField.IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit (T := T_E)
      (fun v hv ↦ (GlobalNumberFields.mem_sIdeles_iff (K := F) (L := E)
        (S := (S_F : Set (HeightOneSpectrum (𝓞 F))))).mp (toId x).toMul.2 v
          (fun h ↦ hv ((HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 E)
            (S_F : Set (HeightOneSpectrum (𝓞 F))) v).mpr h)))).mp (hmem_princ x)
  · let a_id : GlobalNumberFields.sIdeles (K := F) E S_F :=
      ⟨IdeleGroup.unitEmbedding (𝓞 E) E u.1,
        (GlobalNumberFields.unitEmbedding_mem_sIdeles_iff _ u.1).mpr u.2⟩
    let s : H0 W.toSubgroup (q0SIdelesAddSubgroup p N) := eId (.ofMul a_id)
    have hs_proj0 : (q0SIdeleShortExact p N).proj s.1 = 0 := Subtype.ext <| Subtype.ext <| by
      rw [coe_coe_q0SIdeleShortExact_proj,
        show s.1.1.1 = ideleCoeffOfIntermediateField ℚ E (.ofMul a_id.1) from
          q0SIdelesH0_apply_eq p N hN W a_id,
        ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
        idele_mem_principalSubgroup_iff_ideleClassMk_eq_zero]
      exact ⟨u.1, rfl⟩
    obtain ⟨v, hv⟩ := ((q0SIdeleShortExact p N).exact s.1).mp hs_proj0
    have hv_fix : v ∈ H0 W.toSubgroup (q0SUnitsAddSubgroup p N) :=
      (FixedPoints.mem_addSubgroup W.toSubgroup _ v).mpr fun w ↦
        (q0SIdeleShortExact p N).incl_injective <| by
          change (q0SIdeleShortExact p N).incl (w.1 • v) = (q0SIdeleShortExact p N).incl v
          rw [(q0SIdeleShortExact p N).incl_equivariant, hv]
          exact (FixedPoints.mem_addSubgroup W.toSubgroup _ s.1).mp s.2 w
    refine ⟨⟨v, hv_fix⟩, ?_⟩
    have hto : toId ⟨v, hv_fix⟩ = .ofMul a_id := by
      apply eId.injective
      change eId (eId.symm (inclH0 ⟨v, hv_fix⟩)) = s
      rw [eId.apply_symm_apply]
      exact Subtype.ext ((hinclH0_val ⟨v, hv_fix⟩).trans hv)
    exact congrArg (fun z : Additive (GlobalNumberFields.sIdeles (K := F) E S_F) ↦ z.toMul.1) hto

/-- Canonical additive equivalence `H⁰(W, Q0SUnits) ≃+ Additive U_{F, S_F}`. -/
def q0SUnitsH0Equiv (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    H0 W.toSubgroup (q0SUnitsAddSubgroup p N) ≃+
      Additive ((q0RamifiedFinset p N hN W :
        Set (HeightOneSpectrum (𝓞 (q0FixedField p N W)))).unit (q0FixedField p N W)) :=
  (q0SUnitsH0EquivTop p N hN W).trans
    (sIdeles_q0TopField_top_eq_of_eq (q0TopField_top_eq p N W)
      (q0RamifiedFinset p N hN W) fun _ ↦ rfl).toAdditive

private def kerInclH0Equiv {G R U : Type} [Group G]
    [AddCommGroup R] [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction G R]
    [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U] [DistribMulAction G U]
    {M : Type} [CommGroup M] (S : DiscreteShortExact G R U U) (p : ℕ)
    (hproj : ∀ u : U, S.proj u = p • u) (eU : H0 G U ≃+ Additive M) :
    H0 G R ≃+ Additive (powMonoidHom p : M →* M).ker := by
  let f : H0 G R →+ H0 G U := explicitCoeff0 G R S.inclDistribMulActionHom
  have hf_val : ∀ r, (f r).1 = S.incl r.1 := fun r ↦ by
    rw [coe_explicitCoeff0, DiscreteShortExact.inclDistribMulActionHom_apply]
  let toKer : H0 G R →+ Additive (powMonoidHom p : M →* M).ker :=
    { toFun := fun r ↦ Additive.ofMul ⟨(eU (f r)).toMul, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]
        apply Additive.ofMul.injective
        rw [ofMul_pow, ofMul_toMul, ← map_nsmul, ofMul_one, ← map_zero eU]
        congr 1
        apply Subtype.ext
        change p • (f r).1 = 0
        rw [hf_val, ← hproj]
        exact (S.exact _).mpr ⟨r.1, rfl⟩⟩
      map_zero' := Additive.toMul.injective (Subtype.ext (by simp))
      map_add' := fun a b ↦ Additive.toMul.injective (Subtype.ext (by simp)) }
  refine AddEquiv.ofBijective toKer ⟨fun a b hab ↦ ?_, fun u ↦ ?_⟩
  · apply Subtype.ext
    apply S.incl_injective
    have h1 : f a = f b := eU.injective (Additive.toMul.injective
      (congrArg Subtype.val (Additive.ofMul.injective hab)))
    exact (hf_val a).symm.trans ((congrArg Subtype.val h1).trans (hf_val b))
  · let y := eU.symm (.ofMul u.toMul.1)
    have hpy : S.proj y.1 = 0 := by
      rw [hproj]
      have h1 : p • y = 0 := eU.injective <| by
        rw [map_nsmul, map_zero, eU.apply_symm_apply, ← ofMul_pow]
        exact congrArg Additive.ofMul (MonoidHom.mem_ker.mp u.toMul.2)
      exact congrArg Subtype.val h1
    obtain ⟨r, hr⟩ := (S.exact y.1).mp hpy
    have hr_fix : r ∈ H0 G R :=
      (FixedPoints.mem_addSubgroup G R r).mpr fun w ↦ S.incl_injective <| by
        rw [S.incl_equivariant, hr]
        exact (FixedPoints.mem_addSubgroup G U y.1).mp y.2 w
    refine ⟨⟨r, hr_fix⟩, Additive.toMul.injective (Subtype.ext ?_)⟩
    have hfr : f ⟨r, hr_fix⟩ = y := Subtype.ext ((hf_val ⟨r, hr_fix⟩).trans hr)
    change (eU (f ⟨r, hr_fix⟩)).toMul = u.toMul.1
    rw [hfr, eU.apply_symm_apply, toMul_ofMul]

/-- Canonical additive equivalence `H⁰(W, Q0Roots) ≃+ Additive (rootsOfUnity p F)`. -/
def q0RootsH0Equiv (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    H0 W.toSubgroup (q0RootsAddSubgroup p N) ≃+
      Additive (rootsOfUnity p (q0FixedField p N W)) := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  refine (kerInclH0Equiv ((q0KummerShortExact p N).restrict W.toSubgroup) p (fun u ↦ by
    rw [DiscreteShortExact.restrict_proj, q0KummerShortExact_proj]
    rfl) (q0SUnitsH0Equiv p N hN W)).trans ?_
  exact (GaloisCohomology.KummerSelmer.kerPowSUnitsMulEquivRootsOfUnity
    (q0FixedField p N W) (q0RamifiedFinset p N hN W) p).toAdditive

private theorem exists_idele_of_h0_q0IdeleIm (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (c : H0 W.toSubgroup (q0IdeleImAddSubgroup p N)) :
    ∃ b : IdeleGroup (𝓞 (q0FixedField p N W)) (q0FixedField p N W),
      ideleClassMk ℚ (ideleCoeffOfIntermediateField ℚ (q0FixedField p N W) (.ofMul b)) =
        c.1.1.1 := by
  have hfix : ∀ g ∈ (q0LiftOpenSubgroup p N W).toSubgroup, g • c.1.1.1 = c.1.1.1 := fun g hg ↦ by
    have hw := (FixedPoints.mem_addSubgroup W.toSubgroup _ c.1).mp c.2 ⟨QuotientGroup.mk g, hg⟩
    exact congrArg (fun z : q0IdeleImAddSubgroup p N ↦ z.1.1) hw
  obtain ⟨x, hx_fix, hx_mk⟩ := exists_ideleClassMk_eq_of_isClosed
    (q0LiftOpenSubgroup p N W).toSubgroup (q0LiftOpenSubgroup p N W).isClosed hfix
  have hx_range : x ∈ (ideleCoeffOfIntermediateField ℚ (q0FixedField p N W)).range :=
    (mem_range_ideleCoeffOfIntermediateField_iff (E := q0FixedField p N W)).mpr fun g hg ↦
      hx_fix g (by rwa [← fixingSubgroup_q0FixedField p N W])
  obtain ⟨b, hb⟩ := hx_range
  exact ⟨b.toMul, by rw [ofMul_toMul, hb, hx_mk]⟩

private theorem sIdeles_mem_of_q0FixedField_sIdeles (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    {b : IdeleGroup (𝓞 (q0FixedField p N W)) (q0FixedField p N W)}
    (hb : ∀ (v : HeightOneSpectrum (𝓞 (q0FixedField p N W))),
      v ∉ (q0RamifiedFinset p N hN W : Set (HeightOneSpectrum (𝓞 (q0FixedField p N W)))) →
      Valued.v (v.ideleFiniteCoord b : v.adicCompletion (q0FixedField p N W)) = 1) :
    ∃ s : H0 W.toSubgroup (q0SIdelesAddSubgroup p N),
      s.1.1.1 = ideleCoeffOfIntermediateField ℚ (q0FixedField p N W) (.ofMul b) := by
  let F := q0FixedField p N W
  have hkerF : sepSRamifiedKer p N ≤ F.fixingSubgroup := by
    rw [fixingSubgroup_q0FixedField]
    exact sepSRamifiedKer_le_q0LiftOpenSubgroup p N W
  have hb_s : b ∈ GlobalNumberFields.sIdeles (K := ℚ) F (ratModularRamifiedSet p N) := by
    rw [GlobalNumberFields.mem_sIdeles_iff]
    intro v hv
    refine hb v ?_
    rwa [Finset.mem_coe, mem_q0RamifiedFinset_iff, HeightOneSpectrum.mem_primesAbove_iff]
  have hx_fixK : ideleCoeffOfIntermediateField ℚ F (.ofMul b) ∈
      FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ) :=
    (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦
      smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup (hkerF k.2) b
  have hx_mem : (⟨ideleCoeffOfIntermediateField ℚ F (.ofMul b), hx_fixK⟩ :
      FixedPoints.addSubgroup _ _) ∈ q0SIdelesAddSubgroup p N :=
    (ideleCoeffOfIntermediateField_mem_q0SIdeles_iff p N F hkerF b).mpr hb_s
  have hx_fixW : (⟨⟨_, hx_fixK⟩, hx_mem⟩ : q0SIdelesAddSubgroup p N) ∈
      H0 W.toSubgroup (q0SIdelesAddSubgroup p N) :=
    (FixedPoints.mem_addSubgroup W.toSubgroup _ _).mpr fun w ↦ Subtype.ext <| Subtype.ext <| by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective w.1
      have hgF : g ∈ F.fixingSubgroup := by
        rw [fixingSubgroup_q0FixedField]
        change g ∈ q0LiftOpenSubgroup p N W
        rw [mem_q0LiftOpenSubgroup_iff, hg]
        exact w.2
      change (w.1 • (⟨ideleCoeffOfIntermediateField ℚ F (.ofMul b), hx_fixK⟩ :
        FixedPoints.addSubgroup _ _)).1 = _
      rw [← hg]
      exact smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup hgF b
  exact ⟨⟨⟨⟨_, hx_fixK⟩, hx_mem⟩, hx_fixW⟩, rfl⟩

private theorem surjective_delta0_h0 {G A B C : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    (S : DiscreteShortExact G A B C)
    [Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ G B))] :
    Surjective ((S.delta 0).hom.toAddMonoidHom.comp
      (explicitH0IsoContinuousCohomology G C).hom.hom.toAddMonoidHom) := fun u ↦ by
  let eH0 := explicitH0IsoContinuousCohomology G C
  obtain ⟨c0, hc0⟩ := (S.longExact_exact₁ 0 u).mp (Subsingleton.elim _ 0)
  refine ⟨eH0.inv.hom c0, ?_⟩
  have h1 : eH0.hom.hom (eH0.inv.hom c0) = c0 := by
    have hid := congrArg (fun φ ↦ φ.hom c0) eH0.inv_hom_id
    exact hid
  change (S.delta 0).hom (eH0.hom.hom (eH0.inv.hom c0)) = u
  rw [h1]
  exact hc0

private theorem delta0_h0_comp_proj_eq_zero {G A B C : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    (S : DiscreteShortExact G A B C) (s : H0 G B) :
    ((S.delta 0).hom.toAddMonoidHom.comp
      (explicitH0IsoContinuousCohomology G C).hom.hom.toAddMonoidHom)
      (explicitCoeff0 G B S.projDistribMulActionHom s) = 0 := by
  have hcomm := explicitH0Iso_coeffMap G B C S.projDistribMulActionHom s
  have hmap_eq : ofDiscreteModuleMap S.projDistribMulActionHom.toAddMonoidHom.toIntLinearMap
      (fun g m ↦ map_smul S.projDistribMulActionHom g m) =
      ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant := by
    ext m
    exact S.projDistribMulActionHom_apply m
  rw [hmap_eq] at hcomm
  change (S.delta 0).hom ((explicitH0IsoContinuousCohomology G C).hom.hom
    (explicitCoeff0 G B S.projDistribMulActionHom s)) = 0
  rw [← hcomm]
  exact (S.longExact_exact₃ 0).apply_apply_eq_zero _

private theorem finite_of_surjective_factor {A B C : Type} [Finite C] (φ : A → B)
    (hφ : Surjective φ) (ψ : A → C) (h : ∀ a₁ a₂, ψ a₁ = ψ a₂ → φ a₁ = φ a₂) : Finite B := by
  refine Finite.of_injective (fun b : B ↦ ψ (hφ b).choose) fun b₁ b₂ hb ↦ ?_
  rw [← (hφ b₁).choose_spec, ← (hφ b₂).choose_spec]
  exact h _ _ hb

private theorem finite_h1_of_shortExact_factor {G A B C Cl : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [Finite Cl] (S : DiscreteShortExact G A B C)
    (hB : Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ G B)))
    (ψ : H0 G C → Cl)
    (h : ∀ c₁ c₂ : H0 G C, ψ c₁ = ψ c₂ →
      ∃ s : H0 G B, explicitCoeff0 G B S.projDistribMulActionHom s = c₁ - c₂) :
    Finite (continuousCohomology 1 (ofDiscreteModule ℤ G A)) := by
  let _ : Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ G B)) := hB
  let φ : H0 G C →+ continuousCohomology 1 (ofDiscreteModule ℤ G A) :=
    (S.delta 0).hom.toAddMonoidHom.comp
      (explicitH0IsoContinuousCohomology G C).hom.hom.toAddMonoidHom
  refine finite_of_surjective_factor φ (surjective_delta0_h0 S) ψ fun c₁ c₂ hψ ↦ ?_
  obtain ⟨s, hs⟩ := h c₁ c₂ hψ
  have hdiff0 : φ (c₁ - c₂) = 0 := by
    rw [← hs]
    exact delta0_h0_comp_proj_eq_zero S s
  exact sub_eq_zero.mp ((map_sub φ c₁ c₂).symm.trans hdiff0)

private theorem ideleClassMk_mul_inv_unitEmbedding
    {F : IntermediateField ℚ (SeparableClosure ℚ)} [NumberField F]
    (b₁ b₂ : IdeleGroup (𝓞 F) F) (a : Fˣ) :
    ideleClassMk ℚ (ideleCoeffOfIntermediateField ℚ F
        (.ofMul (b₁ * b₂⁻¹ * IdeleGroup.unitEmbedding (𝓞 F) F a))) =
      ideleClassMk ℚ (ideleCoeffOfIntermediateField ℚ F (.ofMul b₁)) -
        ideleClassMk ℚ (ideleCoeffOfIntermediateField ℚ F (.ofMul b₂)) := by
  have hpr : principalIdele ℚ
      (.ofMul (Units.map (algebraMap F (SeparableClosure ℚ)).toMonoidHom a)) =
      ideleCoeffOfIntermediateField ℚ F (.ofMul (IdeleGroup.unitEmbedding (𝓞 F) F a)) :=
    principalIdele_ofMul_map_algebraMap a
  rw [ofMul_mul, ofMul_mul, ofMul_inv,
    map_add (ideleCoeffOfIntermediateField ℚ F),
    map_add (ideleCoeffOfIntermediateField ℚ F),
    map_neg (ideleCoeffOfIntermediateField ℚ F),
    ← sub_eq_add_neg, ← hpr, map_add, map_sub, ideleClassMk_eq_zero_iff.mpr ⟨_, rfl⟩, add_zero]

private def sClassHom (F : IntermediateField ℚ (SeparableClosure ℚ)) [NumberField F]
    (S_F : Finset (HeightOneSpectrum (𝓞 F))) :
    IdeleGroup (𝓞 F) F →*
      ClassGroup (𝓞 F) ⧸
        Subgroup.closure (HeightOneSpectrum.classGroupMk ''
          (S_F : Set (HeightOneSpectrum (𝓞 F)))) :=
  (QuotientGroup.mk' _).comp
    ((FiniteAdeleRing.toClassGroup (𝓞 F) F).comp (IdeleGroup.toFiniteIdele (𝓞 F) F))

private theorem exists_unitEmbedding_sIdele_of_toClassGroup_eq
    {F : IntermediateField ℚ (SeparableClosure ℚ)} [NumberField F]
    (S_F : Finset (HeightOneSpectrum (𝓞 F))) (b₁ b₂ : IdeleGroup (𝓞 F) F)
    (h : sClassHom F S_F b₁ = sClassHom F S_F b₂) :
    ∃ a : Fˣ, ∀ v : HeightOneSpectrum (𝓞 F), v ∉ (S_F : Set (HeightOneSpectrum (𝓞 F))) →
      Valued.v (v.ideleFiniteCoord (b₁ * b₂⁻¹ * IdeleGroup.unitEmbedding (𝓞 F) F a) :
        v.adicCompletion F) = 1 := by
  have hcl_mem : FiniteAdeleRing.toClassGroup (𝓞 F) F
      (IdeleGroup.toFiniteIdele (𝓞 F) F (b₁ * b₂⁻¹)) ∈
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' (S_F : Set _)) := by
    have h1 : sClassHom F S_F (b₁ * b₂⁻¹) = 1 := by
      rw [map_mul, map_inv, h, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp h1
  obtain ⟨a, ha⟩ := (FiniteAdeleRing.toClassGroup_mem_closure_iff
    (IdeleGroup.toFiniteIdele (𝓞 F) F (b₁ * b₂⁻¹))).mp hcl_mem
  refine ⟨a, fun v hv ↦ ?_⟩
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele, map_mul,
    IdeleGroup.toFiniteIdele_unitEmbedding]
  exact ha v hv

private theorem h0_q0IdeleIm_proj_eq_sub (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (s : H0 W.toSubgroup (q0SIdelesAddSubgroup p N))
    (c₁ c₂ : H0 W.toSubgroup (q0IdeleImAddSubgroup p N))
    (h : ideleClassMk ℚ s.1.1.1 = c₁.1.1.1 - c₂.1.1.1) :
    explicitCoeff0 W.toSubgroup (q0SIdelesAddSubgroup p N)
      ((q0SIdeleShortExact p N).restrict W.toSubgroup).projDistribMulActionHom s = c₁ - c₂ := by
  apply Subtype.ext
  rw [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply,
    DiscreteShortExact.restrict_proj]
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_coe_q0SIdeleShortExact_proj, h]
  simp only [AddSubgroup.coe_sub]

private theorem exists_sIdele_proj_eq_sub (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (c₁ c₂ : H0 W.toSubgroup (q0IdeleImAddSubgroup p N))
    (hψ : sClassHom (q0FixedField p N W) (q0RamifiedFinset p N hN W)
        (exists_idele_of_h0_q0IdeleIm p N W c₁).choose =
      sClassHom (q0FixedField p N W) (q0RamifiedFinset p N hN W)
        (exists_idele_of_h0_q0IdeleIm p N W c₂).choose) :
    ∃ s : H0 W.toSubgroup (q0SIdelesAddSubgroup p N),
      explicitCoeff0 W.toSubgroup (q0SIdelesAddSubgroup p N)
        ((q0SIdeleShortExact p N).restrict W.toSubgroup).projDistribMulActionHom s = c₁ - c₂ := by
  obtain ⟨a, ha⟩ := exists_unitEmbedding_sIdele_of_toClassGroup_eq
    (q0RamifiedFinset p N hN W) (exists_idele_of_h0_q0IdeleIm p N W c₁).choose
    (exists_idele_of_h0_q0IdeleIm p N W c₂).choose hψ
  obtain ⟨s, hs⟩ := sIdeles_mem_of_q0FixedField_sIdeles p N hN W ha
  refine ⟨s, h0_q0IdeleIm_proj_eq_sub p N W s c₁ c₂ ?_⟩
  rw [hs, ideleClassMk_mul_inv_unitEmbedding,
    (exists_idele_of_h0_q0IdeleIm p N W c₁).choose_spec,
    (exists_idele_of_h0_q0IdeleIm p N W c₂).choose_spec]

/-- Finiteness of `H¹(W, Q0SUnits)` via the finite `S`-class quotient of `q0FixedField p N W`. -/
theorem finite_h1_q0SUnits (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    Finite (continuousCohomology 1
      (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N))) := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : Finite (ClassGroup (𝓞 (q0FixedField p N W)) ⧸
      Subgroup.closure (HeightOneSpectrum.classGroupMk ''
        (q0RamifiedFinset p N hN W : Set (HeightOneSpectrum (𝓞 (q0FixedField p N W)))))) :=
    Quotient.finite _
  exact finite_h1_of_shortExact_factor ((q0SIdeleShortExact p N).restrict W.toSubgroup)
    (subsingleton_h1_q0SIdeles p N hN W)
    (fun c ↦ sClassHom (q0FixedField p N W) (q0RamifiedFinset p N hN W)
      (exists_idele_of_h0_q0IdeleIm p N W c).choose)
    (exists_sIdele_proj_eq_sub p N hN W)

end DegreeZeroAndClassFiniteness

/-! ### 2. Hermite–Minkowski `H¹` Finiteness on Open Subgroups of `Q₀` -/

section HermiteH1Finiteness

private theorem finite_openSubgroup_q0_openSubgroup_index_le (p N : ℕ) [hp : Fact p.Prime]
    (hN : 0 < N) (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (d : ℕ) :
    {U : OpenSubgroup W.toSubgroup | U.toSubgroup.index ≤ d}.Finite := by
  have hfinS : (ratModularRamifiedSet p N).Finite :=
    finite_sPrimesAboveSet ℚ (ℓ := 2 * N * p)
      (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hN.ne') hp.out.ne_zero)
  have hbddG := finite_openSubgroup_sRamifiedGalois_index_le hfinS
    (le_rfl : sRamifiedMaximalField ℚ (ratModularRamifiedSet p N) ≤ _)
    (d * W.toSubgroup.index)
  have _ : Finite {V : OpenSubgroup (sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)) |
      V.toSubgroup.index ≤ d * W.toSubgroup.index} := hbddG.to_subtype
  let e := sepQuotEquivSRamified p N
  let φ : {U : OpenSubgroup W.toSubgroup | U.toSubgroup.index ≤ d} →
      {V : OpenSubgroup (sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)) |
        V.toSubgroup.index ≤ d * W.toSubgroup.index} := fun ⟨U, hU⟩ ↦
    let UQ : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) :=
      { toSubgroup := U.toSubgroup.map W.toSubgroup.subtype
        isOpen' := W.isOpen.isOpenMap_subtype_val _ U.isOpen }
    let VG : OpenSubgroup (sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)) :=
      { toSubgroup := UQ.toSubgroup.map e.toMonoidHom
        isOpen' := e.toHomeomorph.isOpenMap _ UQ.isOpen }
    have hidxQ : UQ.toSubgroup.index = U.toSubgroup.index * W.toSubgroup.index := by
      have hle : UQ.toSubgroup ≤ W.toSubgroup := by
        rintro _ ⟨w, _, rfl⟩
        exact w.2
      have hrel : UQ.toSubgroup.relIndex W.toSubgroup = U.toSubgroup.index := by
        rw [Subgroup.relIndex]
        congr 1
        ext w
        simp only [Subgroup.mem_subgroupOf, UQ, Subgroup.mem_map, Subgroup.coe_subtype]
        exact ⟨fun ⟨u, hu, huw⟩ ↦ (Subtype.ext huw : u = w) ▸ hu, fun hw ↦ ⟨w, hw, rfl⟩⟩
      rw [← hrel, Subgroup.relIndex_mul_index hle]
    have hidxG : VG.toSubgroup.index = UQ.toSubgroup.index :=
      Subgroup.index_map_equiv UQ.toSubgroup e.toMulEquiv
    ⟨VG, show VG.toSubgroup.index ≤ d * W.toSubgroup.index by
      rw [hidxG, hidxQ]
      exact Nat.mul_le_mul_right W.toSubgroup.index hU⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective φ fun ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩ hφ ↦ Subtype.ext ?_)
  have hVG : (φ ⟨U₁, hU₁⟩).1.toSubgroup = (φ ⟨U₂, hU₂⟩).1.toSubgroup :=
    congrArg (fun x ↦ x.1.toSubgroup) hφ
  ext w
  have hm := SetLike.ext_iff.mp hVG (e w.1)
  have hmem : ∀ (U : OpenSubgroup W.toSubgroup) (hU : U.toSubgroup.index ≤ d),
      e w.1 ∈ (φ ⟨U, hU⟩).1.toSubgroup ↔ w ∈ U.toSubgroup := fun U hU ↦ by
    change e w.1 ∈ (U.toSubgroup.map W.toSubgroup.subtype).map e.toMonoidHom ↔ w ∈ U.toSubgroup
    simp only [Subgroup.mem_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
      have huw : u = w := Subtype.ext (e.injective heq)
      exact huw ▸ hu
    · intro hw
      exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
  rw [hmem U₁ hU₁, hmem U₂ hU₂] at hm
  exact hm

/-- Unconditional Hermite–Minkowski finiteness of `H¹(W, M)` for every open subgroup `W ≤ Q₀` and
every finite discrete `W`-module `M`. -/
theorem finite_h1_q0Discrete (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction W.toSubgroup M] [ContinuousSMul W.toSubgroup M] [Finite M] :
    Finite (continuousCohomology 1 (ofDiscreteModule ℤ W.toSubgroup M)) := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : Finite (H1 W.toSubgroup M) :=
    (finite_z1_and_h1_of_finite_openSubgroup
      (finite_openSubgroup_q0_openSubgroup_index_le p N hN W) M).2
  exact Finite.of_equiv (H1 W.toSubgroup M)
    (explicitH1AddEquivContinuousCohomology W.toSubgroup M).toEquiv

end HermiteH1Finiteness

/-! ### 3. Kummer Euler–Poincaré Cardinality for `Q0Roots` and General Finiteness -/

section KummerEulerAndGeneralFiniteness

private theorem natCard_quotient_nsmul_eq_natCard_ker {A : Type} [AddCommGroup A] [Finite A]
    (n : ℕ) :
    Nat.card (A ⧸ (nsmulAddMonoidHom n : A →+ A).range) =
      Nat.card (nsmulAddMonoidHom n : A →+ A).ker := by
  set φ : A →+ A := nsmulAddMonoidHom n
  have hq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have hk := AddSubgroup.card_ker_mul_card_range φ
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := φ.range)) (hq.symm.trans hk.symm)

private theorem natCard_middle_of_shortExact {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : B →+ C) (hf : Injective f) (hfg : Exact f g)
    (hg : Surjective g) :
    Nat.card B = Nat.card A * Nat.card C := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have hker : g.ker = f.range := hfg.addMonoidHom_ker_eq
  have h2 : Nat.card (B ⧸ f.range) = Nat.card C := by
    rw [← hker]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv
  have h3 : Nat.card f.range = Nat.card A :=
    (Nat.card_congr (AddEquiv.ofBijective f.rangeRestrict
      ⟨fun x y h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).toEquiv).symm
  rw [h1, h2, h3, mul_comm]

private theorem coeffMap_eq_nsmul_apply {G M : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
    {p : ℕ} (proj : M →+ M)
    (hproj_smul : ∀ (g : G) (m : M), proj.toIntLinearMap (g • m) = g • proj.toIntLinearMap m)
    (hproj_apply : ∀ m : M, proj m = p • m) (n : ℕ)
    (w : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap proj.toIntLinearMap hproj_smul) n).hom w = p • w := by
  let idR := CategoryTheory.CategoryStruct.id (ofDiscreteModule ℤ G M)
  have hf : ofDiscreteModuleMap proj.toIntLinearMap hproj_smul = p • idR := by
    ext m
    exact hproj_apply m
  have hmap : TauCeti.ContinuousCohomology.coeffMap (p • idR) n =
      p • TauCeti.ContinuousCohomology.coeffMap idR n :=
    (TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ G n).map_nsmul
  rw [← hf, TauCeti.ContinuousCohomology.coeffMap_id] at hmap
  have hw := congrArg (fun φ ↦ φ.hom w) hmap
  simpa [TopModuleCat.hom_id, TopModuleCat.hom_nsmul] using hw

private theorem kummer_shortExact_card_step {G R U : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup R] [TopologicalSpace R] [DiscreteTopology R]
    [DistribMulAction G R]
    [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U]
    {p : ℕ} (S : DiscreteShortExact G R U U) (hproj : ∀ m : U, S.proj m = p • m) (n : ℕ) :
    Nat.card (continuousCohomology (n + 1) (ofDiscreteModule ℤ G R)) =
      Nat.card (continuousCohomology n (ofDiscreteModule ℤ G U) ⧸
        (nsmulAddMonoidHom p : continuousCohomology n (ofDiscreteModule ℤ G U) →+ _).range) *
      Nat.card (nsmulAddMonoidHom p :
        continuousCohomology (n + 1) (ofDiscreteModule ℤ G U) →+ _).ker := by
  let A := continuousCohomology n (ofDiscreteModule ℤ G U)
  let B := continuousCohomology (n + 1) (ofDiscreteModule ℤ G R)
  let C := continuousCohomology (n + 1) (ofDiscreteModule ℤ G U)
  let φ_p0 : A →+ A := nsmulAddMonoidHom p
  let φ_p1 : C →+ C := nsmulAddMonoidHom p
  have hproj0 : (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) n).hom.toAddMonoidHom = φ_p0 :=
    AddMonoidHom.ext fun x ↦ coeffMap_eq_nsmul_apply S.proj S.proj_equivariant hproj n x
  have hproj1 : (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) (n + 1)).hom.toAddMonoidHom =
      φ_p1 :=
    AddMonoidHom.ext fun x ↦ coeffMap_eq_nsmul_apply S.proj S.proj_equivariant hproj (n + 1) x
  let d : A →+ B := (S.delta n).hom.toAddMonoidHom
  let ι : B →+ C := (TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) (n + 1)).hom.toAddMonoidHom
  have hd_ker : d.ker = φ_p0.range := by
    rw [← hproj0]
    exact (S.longExact_exact₃ n).addMonoidHom_ker_eq
  have hι_range : ι.range = φ_p1.ker := by
    rw [← hproj1]
    exact (S.longExact_exact₂ (n + 1)).addMonoidHom_ker_eq.symm
  let f : A ⧸ φ_p0.range →+ B :=
    (QuotientAddGroup.kerLift d).comp
      (QuotientAddGroup.quotientAddEquivOfEq hd_ker.symm).toAddMonoidHom
  let g : B →+ φ_p1.ker := ι.codRestrict φ_p1.ker fun b ↦ hι_range ▸ ⟨b, rfl⟩
  have hf_inj : Injective f :=
    (QuotientAddGroup.kerLift_injective d).comp (QuotientAddGroup.quotientAddEquivOfEq _).injective
  have hg_surj : Surjective g := fun ⟨c, hc⟩ ↦ by
    rw [← hι_range] at hc
    obtain ⟨b, rfl⟩ := hc
    exact ⟨b, rfl⟩
  have hfg : Exact f g := fun b ↦ by
    change g b = 0 ↔ b ∈ f.range
    have hgb : g b = 0 ↔ ι b = 0 := ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    rw [hgb]
    constructor
    · intro hιb
      obtain ⟨a, ha⟩ := (S.longExact_exact₁ n b).mp hιb
      exact ⟨QuotientAddGroup.mk a, ha⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact (S.longExact_exact₁ n (d a)).mpr ⟨a, rfl⟩
  exact natCard_middle_of_shortExact f g hf_inj hfg hg_surj

private def quotNsmulEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : ℕ) :
    (A ⧸ (nsmulAddMonoidHom p : A →+ A).range) ≃+
      (B ⧸ (nsmulAddMonoidHom p : B →+ B).range) :=
  let toF : (A ⧸ (nsmulAddMonoidHom p : A →+ A).range) →+
      (B ⧸ (nsmulAddMonoidHom p : B →+ B).range) :=
    QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp e.toAddMonoidHom) fun a ha ↦ by
      rcases ha with ⟨y, rfl⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      refine ⟨e y, ?_⟩
      rw [nsmulAddMonoidHom_apply, nsmulAddMonoidHom_apply, map_nsmul]
      rfl
  let invF : (B ⧸ (nsmulAddMonoidHom p : B →+ B).range) →+
      (A ⧸ (nsmulAddMonoidHom p : A →+ A).range) :=
    QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp e.symm.toAddMonoidHom) fun b hb ↦ by
      rcases hb with ⟨y, rfl⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      refine ⟨e.symm y, ?_⟩
      rw [nsmulAddMonoidHom_apply, nsmulAddMonoidHom_apply, map_nsmul]
      rfl
  { toFun := toF
    invFun := invF
    left_inv := fun q ↦ QuotientAddGroup.induction_on q fun a ↦
      congrArg QuotientAddGroup.mk (e.symm_apply_apply a)
    right_inv := fun q ↦ QuotientAddGroup.induction_on q fun b ↦
      congrArg QuotientAddGroup.mk (e.apply_symm_apply b)
    map_add' := toF.map_add }

private theorem kummer_euler_from_cards {H0R H1R H2R : Type}
    {q0 k1 q1 k2 r0 sF vInf rReal p : ℕ} (hp : p.Prime)
    (h1 : Nat.card H1R = q0 * k1)
    (h2 : Nat.card H2R = q1 * k2)
    (h1eq : q1 = k1) (hk1 : 0 < k1)
    (h0 : Nat.card H0R = r0)
    (hq0 : q0 = p ^ (sF + vInf - 1) * r0)
    (hk2 : k2 = p ^ (sF - 1) * (Nat.gcd p 2) ^ rReal)
    (hsF : 1 ≤ sF) :
    Finite H2R ∧
      Nat.card H0R * Nat.card H2R * p ^ vInf = Nat.card H1R * (Nat.gcd p 2) ^ rReal := by
  have hH2R_ne : Nat.card H2R ≠ 0 := by
    rw [h2, h1eq, hk2]
    exact mul_ne_zero hk1.ne' (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
      (pow_ne_zero _ (Nat.gcd_pos_of_pos_left 2 hp.pos).ne'))
  refine ⟨Nat.finite_of_card_ne_zero hH2R_ne, ?_⟩
  rw [h0, h2, h1eq, hk2, h1, hq0]
  have hexp : sF - 1 + vInf = sF + vInf - 1 := by omega
  calc r0 * (k1 * (p ^ (sF - 1) * (Nat.gcd p 2) ^ rReal)) * p ^ vInf
      = (p ^ (sF - 1) * p ^ vInf) * r0 * k1 * (Nat.gcd p 2) ^ rReal := by ring
    _ = p ^ (sF + vInf - 1) * r0 * k1 * (Nat.gcd p 2) ^ rReal := by rw [← pow_add, hexp]

private def additiveQuotNsmulEquiv {M : Type} [CommGroup M] (p : ℕ) :
    (Additive M ⧸ (nsmulAddMonoidHom p : Additive M →+ Additive M).range) ≃
      (M ⧸ (powMonoidHom p : M →* M).range) :=
  Quotient.congr Additive.toMul fun a b ↦ by
    simp only [QuotientAddGroup.leftRel_apply, QuotientGroup.leftRel_apply,
      AddMonoidHom.mem_range, MonoidHom.mem_range, nsmulAddMonoidHom_apply, powMonoidHom_apply]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.toMul, Additive.ofMul.injective (by
        rw [ofMul_pow, ofMul_toMul, hc, ofMul_mul, ofMul_inv, ofMul_toMul, ofMul_toMul])⟩,
      fun ⟨c, hc⟩ ↦ ⟨Additive.ofMul c, by
        have h1 := congrArg Additive.ofMul hc
        rw [ofMul_pow, ofMul_mul, ofMul_inv, ofMul_toMul, ofMul_toMul] at h1
        exact h1⟩⟩

private def kerNsmulEquivTorsionBy {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : ℕ) :
    (nsmulAddMonoidHom p : B →+ B).ker ≃+ AddSubgroup.torsionBy A (p ^ 1) where
  toFun x := ⟨e.symm x.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [pow_one, ← map_nsmul, show p • x.1 = 0 from x.2, map_zero])⟩
  invFun y := ⟨e y.1, by
    change p • e y.1 = 0
    have hy : p • y.1 = 0 := by simpa [pow_one] using AddSubgroup.torsionBy.nsmul_iff.mp y.2
    rw [← map_nsmul, hy, map_zero]⟩
  left_inv x := Subtype.ext (e.apply_symm_apply x.1)
  right_inv y := Subtype.ext (e.symm_apply_apply y.1)
  map_add' a b := Subtype.ext (map_add e.symm a.1 b.1)

/-- Finiteness of `H²(W, Q0Roots)` and exact Kummer Euler–Poincaré cardinality identity for every
open subgroup `W ≤ Q₀`. -/
theorem finite_h2_and_natCard_kummer_euler_q0Roots (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    Finite (continuousCohomology 2 (ofDiscreteModule ℤ W.toSubgroup (q0RootsAddSubgroup p N))) ∧
    Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ W.toSubgroup (q0RootsAddSubgroup p N))) *
      Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ W.toSubgroup (q0RootsAddSubgroup p N))) *
      p ^ Fintype.card (InfinitePlace (q0FixedField p N W)) =
    Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ W.toSubgroup (q0RootsAddSubgroup p N))) *
      (Nat.gcd p 2) ^ InfinitePlace.nrRealPlaces (q0FixedField p N W) := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let F := q0FixedField p N W
  let S_F := q0RamifiedFinset p N hN W
  let S := (q0KummerShortExact p N).restrict W.toSubgroup
  have hproj : ∀ m : q0SUnitsAddSubgroup p N, S.proj m = p • m := fun m ↦ by
    rw [DiscreteShortExact.restrict_proj, q0KummerShortExact_proj]
    rfl
  have hstep1 := kummer_shortExact_card_step S hproj 0
  have hstep2 := kummer_shortExact_card_step S hproj 1
  have _ : Finite (continuousCohomology 1
      (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N))) :=
    finite_h1_q0SUnits p N hN W
  have hH1U_eq : Nat.card (continuousCohomology 1
        (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N)) ⧸
        (nsmulAddMonoidHom p : continuousCohomology 1
          (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N)) →+ _).range) =
      Nat.card (nsmulAddMonoidHom p : continuousCohomology 1
        (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N)) →+ _).ker :=
    natCard_quotient_nsmul_eq_natCard_ker p
  have hH0R : Nat.card (continuousCohomology 0
        (ofDiscreteModule ℤ W.toSubgroup (q0RootsAddSubgroup p N))) =
      Nat.card (rootsOfUnity p F) := by
    have e0 := (explicitH0IsoContinuousCohomology W.toSubgroup
      (q0RootsAddSubgroup p N)).toContinuousLinearEquiv.toEquiv
    exact (Nat.card_congr e0.symm).trans
      ((Nat.card_congr (q0RootsH0Equiv p N hN W).toEquiv).trans
        (Nat.card_congr Additive.toMul))
  have hH0U_quot : Nat.card (continuousCohomology 0
        (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N)) ⧸
        (nsmulAddMonoidHom p : continuousCohomology 0
          (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N)) →+ _).range) =
      p ^ (S_F.card + Fintype.card (InfinitePlace F) - 1) * Nat.card (rootsOfUnity p F) := by
    let e0 : continuousCohomology 0 (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N)) ≃+
        Additive ((S_F : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
      (explicitH0IsoContinuousCohomology W.toSubgroup
        (q0SUnitsAddSubgroup p N)).symm.toContinuousLinearEquiv.toLinearEquiv.toAddEquiv.trans
        (q0SUnitsH0Equiv p N hN W)
    let eQ := quotNsmulEquiv e0 p
    let eM := additiveQuotNsmulEquiv
      (M := (S_F : Set (HeightOneSpectrum (𝓞 F))).unit F) p
    exact (Nat.card_congr eQ.toEquiv).trans ((Nat.card_congr eM).trans
      (GaloisCohomology.KummerSelmer.natCard_sUnits_quotient_pow_numberField F S_F p))
  have hH2U_ker : Nat.card (nsmulAddMonoidHom p : continuousCohomology 2
        (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N)) →+ _).ker =
      p ^ (S_F.card - 1) * (Nat.gcd p 2) ^ InfinitePlace.nrRealPlaces F := by
    let e2 := explicitH2AddEquivContinuousCohomology W.toSubgroup (q0SUnitsAddSubgroup p N)
    let _ : AddCommGroup (H2 W.toSubgroup (q0SUnitsAddSubgroup p N)) :=
      QuotientAddGroup.Quotient.addCommGroup _
    let eKer := kerNsmulEquivTorsionBy e2 p
    have eBr : AddSubgroup.torsionBy (H2 W.toSubgroup (q0SUnitsAddSubgroup p N)) (p ^ 1) ≃+
        GaloisCohomology.BrauerTorsion.sBrauerTorsion F S_F (p ^ 1) :=
      h2Q0SUnitsTorsionEquivSBrauer p N hN W 1
    rw [Nat.card_congr eKer.toEquiv, Nat.card_congr eBr.toEquiv, pow_one]
    exact GaloisCohomology.BrauerTorsion.natCard_sBrauerTorsion F p
      (nonempty_q0RamifiedFinset p N hN W)
  have hS_pos : 1 ≤ S_F.card := Finset.card_pos.mpr (nonempty_q0RamifiedFinset p N hN W)
  have hker_pos : 0 < Nat.card (nsmulAddMonoidHom p : continuousCohomology 1
      (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N)) →+ _).ker := Nat.card_pos
  exact kummer_euler_from_cards hp.out hstep1 hstep2 hH1U_eq hker_pos hH0R hH0U_quot hH2U_ker hS_pos

/-- General cohomological finiteness in degrees `i ≤ 2` for every open subgroup `W ≤ Q₀` and every
finite `p`-primary discrete `W`-module `M`. -/
theorem finite_continuousCohomology_q0_le_two (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction W.toSubgroup M] [ContinuousSMul W.toSubgroup M] [Finite M]
    (hM : IsAddPGroup p M) {i : ℕ} (hi : i ≤ 2) :
    Finite (continuousCohomology i (ofDiscreteModule ℤ W.toSubgroup M)) := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : TotallyDisconnectedSpace W.toSubgroup := Subtype.totallyDisconnectedSpace
  obtain ⟨k, hk⟩ := hM.exists_card_eq
  have hM_ann : ∀ m : M, p ^ k • m = 0 := fun m ↦ by
    have hpow : (Multiplicative.ofAdd m) ^ Nat.card (Multiplicative M) = 1 := pow_card_eq_one'
    rw [Nat.card_congr Multiplicative.toAdd, hk, ← ofAdd_nsmul] at hpow
    exact Multiplicative.ofAdd.injective hpow
  obtain ⟨K₀, hK₀⟩ := (Set.finite_univ (α := M)).exists_openNormalSubgroup_smul_eq_self
    (G := W.toSubgroup)
  let Wplus : OpenNormalSubgroup W.toSubgroup :=
    { toSubgroup := (q0PlusOpenSubgroup p N).toSubgroup.comap W.toSubgroup.subtype
      isOpen' := (q0PlusOpenSubgroup p N).isOpen.preimage continuous_subtype_val
      isNormal' := Subgroup.Normal.comap (normal_q0PlusOpenSubgroup p N) W.toSubgroup.subtype }
  let V : OpenNormalSubgroup W.toSubgroup :=
    { toSubgroup := K₀.toSubgroup ⊓ Wplus.toSubgroup
      isOpen' := K₀.isOpen.inter Wplus.isOpen
      isNormal' := inferInstance }
  have hV_triv : ∀ v ∈ V.toSubgroup, ∀ m : M, v • m = m := fun v hv m ↦ hK₀ v hv.1 m trivial
  refine TauCeti.ContinuousCohomology.finite_continuousCohomology_of_isOpen_of_normal_of_prime
    V.isOpen i (fun j hj0 hji A _ _ _ _ _ _ hA_prime hA_dvd hA_triv ↦ ?_) M hM_ann hV_triv
  have hA_card : Nat.card A = p :=
    (Nat.prime_dvd_prime_iff_eq hA_prime hp.out).mp (hA_prime.dvd_of_dvd_pow hA_dvd)
  let VW : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) :=
    { toSubgroup := V.toSubgroup.map W.toSubgroup.subtype
      isOpen' := W.isOpen.isOpenMap_subtype_val _ V.isOpen }
  have hVW_le : VW ≤ q0PlusOpenSubgroup p N := by
    rintro _ ⟨v, hv, rfl⟩
    exact hv.2
  have hmemW : ∀ q : VW.toSubgroup, q.1 ∈ W.toSubgroup := fun q ↦ by
    rcases q.2 with ⟨v, _, hvq⟩
    exact hvq ▸ v.2
  have hmemV : ∀ q : VW.toSubgroup, (⟨q.1, hmemW q⟩ : W.toSubgroup) ∈ V.toSubgroup := fun q ↦ by
    rcases q.2 with ⟨v, hv, hvq⟩
    have hv_eq : v = ⟨q.1, hmemW q⟩ := Subtype.ext hvq
    rwa [← hv_eq]
  let eV : V.toSubgroup ≃ₜ* VW.toSubgroup :=
    { toFun := fun v ↦ ⟨v.1.1, v.1, v.2, rfl⟩
      invFun := fun q ↦ ⟨⟨q.1, hmemW q⟩, hmemV q⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun v ↦ ⟨v.1, v.2, rfl⟩)
      continuous_invFun := (continuous_subtype_val.subtype_mk hmemW).subtype_mk hmemV }
  have hR_triv : ∀ (q : VW.toSubgroup) (r : q0RootsAddSubgroup p N), q • r = r := fun q r ↦
    smul_q0Roots_eq_self_of_plus p N q.1 ((mem_q0PlusOpenSubgroup_iff p N q.1).mp (hVW_le q.2)) r
  have _ : IsAddCyclic (q0RootsAddSubgroup p N) :=
    isAddCyclic_of_prime_card (natCard_q0RootsAddSubgroup p N)
  have _ : IsAddCyclic A := isAddCyclic_of_prime_card hA_card
  let eRA : q0RootsAddSubgroup p N ≃+ A :=
    addEquivOfAddCyclicCardEq ((natCard_q0RootsAddSubgroup p N).trans hA_card.symm)
  have hbij := TauCeti.ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
    eV (AddEquiv.toIntLinearEquiv eRA)
    (fun v r ↦ by
      change eRA (eV v • r) = v • eRA r
      rw [hR_triv, hA_triv]) j
  have hfin_j : Finite (continuousCohomology j
      (ofDiscreteModule ℤ VW.toSubgroup (q0RootsAddSubgroup p N))) := by
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hj12 with rfl | rfl
    · have _ : Finite (q0RootsAddSubgroup p N) := Nat.finite_of_card_ne_zero (by
        rw [natCard_q0RootsAddSubgroup p N]
        exact hp.out.ne_zero)
      exact finite_h1_q0Discrete p N hN VW (q0RootsAddSubgroup p N)
    · exact (finite_h2_and_natCard_kummer_euler_q0Roots p N hN VW).1
  exact Finite.of_equiv _ (Equiv.ofBijective _ hbij)

end KummerEulerAndGeneralFiniteness

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
