/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.UnitsDefect

import Mathlib.Algebra.Module.Submodule.Pointwise
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Permutation.Augmentation
import TauCeti.RepresentationTheory.Homological.ContCohomology.ComparisonDegreeTwo
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.ConnectingMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Equivariant Kummer Steps and `S`-Brauer `p`-Torsion in `G₀(𝔽_p[Gal(E/F)])`

This file establishes the equivariant `G₀(𝔽_p[H])` Kummer step identities for discrete Kummer
short exact sequences and identifies the `p`-torsion `S`-Brauer class `[H²(V, Q0SUnits)[p]]` in
`G₀(𝔽_p[Gal(E/F)])` with the augmentation subrepresentation `[𝔽_p[S_E]] - 1` whenever
`V' ≤ Q₀⁺`.

## Main results

* `kummer_k0_step`, `kummer_k0_deg0`: equivariant Grothendieck-group Kummer step identities
  relating `[H^{n+1}(V, R)]` to `[Hⁿ(V, U)/p] + [H^{n+1}(V, U)[p]]` and `[H⁰(V, R)]` to
  `[H⁰(V, U)[p]]`.
* `finite_torsionBy_h2_q0SUnits_V`: finiteness of `H²(V, Q0SUnits)[p]`.
* `h2Q0SUnits_torsion_k0`: `[H²(V, Q0SUnits)[p]] + 1 = permK0 (ZMod p) Gal(E/F) ↥S_E` in
  `G₀(𝔽_p[Gal(E/F)])` when `V' ≤ Q₀⁺`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter VIII, §1 and §7.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField IsDedekindDomain Module MonoidalCategory
open IsDedekindDomain.HeightOneSpectrum NumberField TauCeti TauCeti.ClassFieldTheory
open TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped MonoidAlgebra NumberField Pointwise TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Abstract Conjugation Action, Reduction Comparison, and Kummer Cancellation -/

section AbstractKummerK0

@[instance_reducible]
private def moduleZModQuotSMulTop {A : Type} [AddCommGroup A] (p : ℕ) [Fact p.Prime] :
    Module (ZMod p) (QuotSMulTop (p : ℤ) A) :=
  AddCommGroup.zmodModule fun q ↦ Submodule.Quotient.induction_on _ q fun a ↦ by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← natCast_zsmul]
    exact Submodule.smul_mem_pointwise_smul a (p : ℤ) ⊤ trivial

@[instance_reducible]
private def distribMulActionQuotSMulTop {H A : Type} [Monoid H] [AddCommGroup A]
    [DistribMulAction H A] (p : ℕ) :
    DistribMulAction H (QuotSMulTop (p : ℤ) A) where
  smul h q := ((Representation.ofDistribMulAction ℤ H A).quotSMulTop (p : ℤ)) h q
  one_smul q := by
    change ((Representation.ofDistribMulAction ℤ H A).quotSMulTop (p : ℤ)) 1 q = q
    rw [_root_.map_one]
    rfl
  mul_smul h₁ h₂ q := by
    change ((Representation.ofDistribMulAction ℤ H A).quotSMulTop (p : ℤ)) (h₁ * h₂) q = _
    rw [_root_.map_mul]
    rfl
  smul_zero h := _root_.map_zero _
  smul_add h x y := _root_.map_add _ x y

@[instance_reducible]
private def moduleZModTorsionBy {A : Type} [AddCommGroup A] (p : ℕ) [Fact p.Prime] :
    Module (ZMod p) (Submodule.torsionBy ℤ A (p : ℤ)) :=
  AddCommGroup.zmodModule fun c ↦ Subtype.ext <| by
    change p • c.1 = 0
    have hc : (p : ℤ) • c.1 = 0 := c.2
    rwa [natCast_zsmul] at hc

@[instance_reducible]
private def distribMulActionTorsionBy {H A : Type} [Monoid H] [AddCommGroup A]
    [DistribMulAction H A] (p : ℕ) :
    DistribMulAction H (Submodule.torsionBy ℤ A (p : ℤ)) where
  smul h c := ((Representation.ofDistribMulAction ℤ H A).torsionBy (p : ℤ)) h c
  one_smul c := by
    change ((Representation.ofDistribMulAction ℤ H A).torsionBy (p : ℤ)) 1 c = c
    rw [_root_.map_one]
    rfl
  mul_smul h₁ h₂ c := by
    change ((Representation.ofDistribMulAction ℤ H A).torsionBy (p : ℤ)) (h₁ * h₂) c = _
    rw [_root_.map_mul]
    rfl
  smul_zero h := _root_.map_zero _
  smul_add h x y := _root_.map_add _ x y

private theorem reductionK0_quotSMulTop_eq {p : ℕ} [Fact p.Prime] {H A : Type} [Monoid H]
    [AddCommGroup A] [DistribMulAction H A] [Finite (QuotSMulTop (p : ℤ) A)] :
    let _ : Module (ZMod p) (QuotSMulTop (p : ℤ) A) := moduleZModQuotSMulTop p
    let _ : DistribMulAction H (QuotSMulTop (p : ℤ) A) := distribMulActionQuotSMulTop p
    have _ : Module.Finite ℤ (QuotSMulTop (p : ℤ) A) := AddMonoid.FG.to_moduleFinite_int
    have _ : Module.Finite (ZMod p) (QuotSMulTop (p : ℤ) A) := Module.Finite.of_finite
    have _ : Module.Finite (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H (QuotSMulTop (p : ℤ) A)).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    reductionK0 (ZMod p) ((Representation.ofDistribMulAction ℤ H A).quotSMulTop (p : ℤ)) =
      ExactK0.of (FGModuleCat.of (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H (QuotSMulTop (p : ℤ) A)).asModule) := by
  let _ : Module (ZMod p) (QuotSMulTop (p : ℤ) A) := moduleZModQuotSMulTop p
  let _ : DistribMulAction H (QuotSMulTop (p : ℤ) A) := distribMulActionQuotSMulTop p
  exact reductionK0_eq_of_zmod (p := p) (H := H) (W := QuotSMulTop (p : ℤ) A)

private theorem reductionK0_torsionBy_eq {p : ℕ} [Fact p.Prime] {H A : Type} [Monoid H]
    [AddCommGroup A] [DistribMulAction H A] [Finite (Submodule.torsionBy ℤ A (p : ℤ))] :
    let _ : Module (ZMod p) (Submodule.torsionBy ℤ A (p : ℤ)) := moduleZModTorsionBy p
    let _ : DistribMulAction H (Submodule.torsionBy ℤ A (p : ℤ)) := distribMulActionTorsionBy p
    have _ : Module.Finite ℤ (Submodule.torsionBy ℤ A (p : ℤ)) := AddMonoid.FG.to_moduleFinite_int
    have _ : Module.Finite (ZMod p) (Submodule.torsionBy ℤ A (p : ℤ)) := Module.Finite.of_finite
    have _ : Module.Finite (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H
          (Submodule.torsionBy ℤ A (p : ℤ))).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    reductionK0 (ZMod p) ((Representation.ofDistribMulAction ℤ H A).torsionBy (p : ℤ)) =
      ExactK0.of (FGModuleCat.of (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H
          (Submodule.torsionBy ℤ A (p : ℤ))).asModule) := by
  let _ : Module (ZMod p) (Submodule.torsionBy ℤ A (p : ℤ)) := moduleZModTorsionBy p
  let _ : DistribMulAction H (Submodule.torsionBy ℤ A (p : ℤ)) := distribMulActionTorsionBy p
  exact reductionK0_eq_of_zmod (p := p) (H := H) (W := Submodule.torsionBy ℤ A (p : ℤ))

/-- Equivariant Kummer step in `G₀(𝔽_p[H])`: for a discrete short exact sequence
`0 → R → U → U → 0` with projection `u ↦ p • u` and `p • R = 0`,
`[H^{n+1}(V, R)] = [Hⁿ(V, U)/p] + [H^{n+1}(V, U)[p]]` in `G₀(𝔽_p[H])`. -/
theorem kummer_k0_step {G H R U : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (V : Subgroup G) [V.Normal] [CompactSpace V] [Group H] (e : (G ⧸ V) ≃* H)
    [AddCommGroup R] [TopologicalSpace R] [DiscreteTopology R]
    [DistribMulAction G R]
    [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U]
    (p : ℕ) [Fact p.Prime] (hpR : ∀ r : R, p • r = 0)
    (S : DiscreteShortExact G R U U) (hproj : ∀ u : U, S.proj u = p • u) (n : ℕ)
    [Finite (continuousCohomology (n + 1) (ofDiscreteModule ℤ V R))]
    [Finite (QuotSMulTop (p : ℤ) (CohomAddGroup (continuousCohomology n
      (ofDiscreteModule ℤ V U))))]
    [Finite (Submodule.torsionBy ℤ (CohomAddGroup (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ V U))) (p : ℤ))] :
    let _ : Module (ZMod p) (continuousCohomology (n + 1) (ofDiscreteModule ℤ V R)) :=
      moduleZModContinuousCohomology p hpR (n + 1)
    let _ : DistribMulAction H (continuousCohomology (n + 1) (ofDiscreteModule ℤ V R)) :=
      conjQuotDistribMulAction V e (n + 1)
    let _ : DistribMulAction H (continuousCohomology n (ofDiscreteModule ℤ V U)) :=
      conjQuotDistribMulAction V e n
    let _ : DistribMulAction H (continuousCohomology (n + 1) (ofDiscreteModule ℤ V U)) :=
      conjQuotDistribMulAction V e (n + 1)
    let _ : DistribMulAction H (CohomAddGroup (continuousCohomology n
      (ofDiscreteModule ℤ V U))) := instDistribMulActionCohomAddGroup
    let _ : DistribMulAction H (CohomAddGroup (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ V U))) := instDistribMulActionCohomAddGroup
    have _ : Module.Finite (ZMod p) (continuousCohomology (n + 1) (ofDiscreteModule ℤ V R)) :=
      Module.Finite.of_finite
    have _ : Module.Finite (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology (n + 1) (ofDiscreteModule ℤ V R))).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    have _ : Module.Finite ℤ (QuotSMulTop (p : ℤ)
        (CohomAddGroup (continuousCohomology n (ofDiscreteModule ℤ V U)))) :=
      AddMonoid.FG.to_moduleFinite_int
    have _ : Module.Finite ℤ (Submodule.torsionBy ℤ
        (CohomAddGroup (continuousCohomology (n + 1) (ofDiscreteModule ℤ V U))) (p : ℤ)) :=
      AddMonoid.FG.to_moduleFinite_int
    (ExactK0.of (FGModuleCat.of (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology (n + 1) (ofDiscreteModule ℤ V R))).asModule) :
      ExactK0 (finiteModulesExactStructure (ZMod p)[H])) =
      reductionK0 (ZMod p)
        ((Representation.ofDistribMulAction ℤ H
          (CohomAddGroup (continuousCohomology n (ofDiscreteModule ℤ V U)))).quotSMulTop p) +
      reductionK0 (ZMod p)
        ((Representation.ofDistribMulAction ℤ H
          (CohomAddGroup (continuousCohomology (n + 1)
            (ofDiscreteModule ℤ V U)))).torsionBy p) := by
  let _ : Module (ZMod p) (continuousCohomology (n + 1) (ofDiscreteModule ℤ V R)) :=
    moduleZModContinuousCohomology p hpR (n + 1)
  let _ : DistribMulAction H (continuousCohomology (n + 1) (ofDiscreteModule ℤ V R)) :=
    conjQuotDistribMulAction V e (n + 1)
  let _ : DistribMulAction H (continuousCohomology n (ofDiscreteModule ℤ V U)) :=
    conjQuotDistribMulAction V e n
  let _ : DistribMulAction H (continuousCohomology (n + 1) (ofDiscreteModule ℤ V U)) :=
    conjQuotDistribMulAction V e (n + 1)
  let _ : DistribMulAction H (CohomAddGroup (continuousCohomology n
    (ofDiscreteModule ℤ V U))) := instDistribMulActionCohomAddGroup
  let _ : DistribMulAction H (CohomAddGroup (continuousCohomology (n + 1)
    (ofDiscreteModule ℤ V U))) := instDistribMulActionCohomAddGroup
  let A := CohomAddGroup (continuousCohomology n (ofDiscreteModule ℤ V U))
  let B := continuousCohomology (n + 1) (ofDiscreteModule ℤ V R)
  let C := CohomAddGroup (continuousCohomology (n + 1) (ofDiscreteModule ℤ V U))
  let QA := QuotSMulTop (p : ℤ) A
  let TC := Submodule.torsionBy ℤ C (p : ℤ)
  let _ : Module (ZMod p) QA := moduleZModQuotSMulTop p
  let _ : Module (ZMod p) TC := moduleZModTorsionBy p
  let _ : DistribMulAction H QA := distribMulActionQuotSMulTop p
  let _ : DistribMulAction H TC := distribMulActionTorsionBy p
  have hdelta_smul : ∀ (h : H) (a : A),
      ((S.restrict V).delta n).hom (h • a.val) = h • ((S.restrict V).delta n).hom a.val :=
    fun h a ↦ by
      obtain ⟨q, rfl⟩ := e.surjective h
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [conjQuotDistribMulAction_mk, conjQuotDistribMulAction_mk]
      exact (congrArg (fun φ ↦ φ.hom a.val) (S.delta_conjNormalMap V g n)).symm
  let inclG : R →+[G] U :=
    { S.incl with map_smul' := S.incl_equivariant }
  have hincl_smul : ∀ (h : H) (b : B),
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (S.restrict V).incl.toIntLinearMap
          (S.restrict V).incl_equivariant) (n + 1)).hom (h • b) =
        h • (TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap (S.restrict V).incl.toIntLinearMap
            (S.restrict V).incl_equivariant) (n + 1)).hom b := fun h b ↦ by
    obtain ⟨q, rfl⟩ := e.surjective h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [conjQuotDistribMulAction_mk, conjQuotDistribMulAction_mk]
    have hnat := congrArg (fun φ ↦ φ.hom b) (conjNormalMap_naturality V R U inclG g (n + 1))
    simpa only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
      DiscreteShortExact.restrict_incl] using hnat
  have hprojV : ∀ u : U, (S.restrict V).proj u = p • u := fun u ↦ by
    rw [DiscreteShortExact.restrict_proj]
    exact hproj u
  have hproj0 : ∀ a : continuousCohomology n (ofDiscreteModule ℤ V U),
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (S.restrict V).proj.toIntLinearMap
          (S.restrict V).proj_equivariant) n).hom a = p • a :=
    coeffMap_nsmul_eq p (S.restrict V).proj (S.restrict V).proj_equivariant hprojV n
  have hproj1 : ∀ c : continuousCohomology (n + 1) (ofDiscreteModule ℤ V U),
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (S.restrict V).proj.toIntLinearMap
          (S.restrict V).proj_equivariant) (n + 1)).hom c = p • c :=
    coeffMap_nsmul_eq p (S.restrict V).proj (S.restrict V).proj_equivariant hprojV (n + 1)
  let deltaAdd : A →+ B :=
    ((S.restrict V).delta n).hom.toAddMonoidHom.comp (cohomAddGroupEquiv _).toAddMonoidHom
  have hdeltaAdd : ∀ a : A, deltaAdd a = ((S.restrict V).delta n).hom a.val := fun a ↦
    congrArg ((S.restrict V).delta n).hom (cohomAddGroupEquiv_apply a)
  let deltaLin : A →ₗ[ℤ] B :=
    { deltaAdd with
      map_smul' := fun k a ↦ by
        rw [RingHom.id_apply]
        have h1 := (Int.cast_smul_eq_zsmul ℤ k (deltaAdd a)).trans
          (_root_.map_zsmul deltaAdd k a).symm
        rw [Int.cast_id] at h1
        exact h1.symm }
  have hker_delta : ∀ a : A, a ∈ (p : ℤ) • (⊤ : Submodule ℤ A) → deltaLin a = 0 := fun a ha ↦ by
    rcases (Submodule.mem_smul_pointwise_iff_exists a (p : ℤ) ⊤).mp ha with ⟨a', _, rfl⟩
    change deltaAdd ((p : ℤ) • a') = 0
    rw [hdeltaAdd]
    change ((S.restrict V).delta n).hom ((p : ℤ) • a'.val) = 0
    rw [natCast_zsmul, ← hproj0 a'.val]
    exact ((S.restrict V).longExact_exact₃ n _).mpr ⟨a'.val, rfl⟩
  let fLin : QA →ₗ[ℤ] B :=
    Submodule.liftQ ((p : ℤ) • (⊤ : Submodule ℤ A)) deltaLin (fun a ha ↦ hker_delta a ha)
  have hfLin_mk : ∀ a : A, fLin (Submodule.Quotient.mk a) = ((S.restrict V).delta n).hom a.val :=
    fun a ↦ hdeltaAdd a
  let fH : QA →+[H] B :=
    { fLin.toAddMonoidHom with
      map_smul' := fun h q ↦ Submodule.Quotient.induction_on _ q fun a ↦ by
        change fLin (((Representation.ofDistribMulAction ℤ H A).quotSMulTop (p : ℤ)) h
          (Submodule.Quotient.mk a)) = h • fLin (Submodule.Quotient.mk a)
        rw [Representation.quotSMulTop_apply_mk, hfLin_mk, hfLin_mk]
        change ((S.restrict V).delta n).hom ((h • a).val) = _
        rw [cohomAddGroup_smul_val]
        exact hdelta_smul h a }
  let gH : B →+[H] TC :=
    { toFun := fun b ↦
        ⟨⟨(TauCeti.ContinuousCohomology.coeffMap
            (ofDiscreteModuleMap (S.restrict V).incl.toIntLinearMap
              (S.restrict V).incl_equivariant) (n + 1)).hom b⟩, by
          change (p : ℤ) • (⟨_⟩ : C) = 0
          refine CohomAddGroup.ext ?_
          change (p : ℤ) • _ = (0 : continuousCohomology (n + 1) (ofDiscreteModule ℤ V U))
          rw [natCast_zsmul, ← hproj1]
          exact ((S.restrict V).longExact_exact₂ (n + 1) _).mpr ⟨b, rfl⟩⟩
      map_zero' := Subtype.ext (CohomAddGroup.ext (_root_.map_zero _))
      map_add' := fun x y ↦ Subtype.ext (CohomAddGroup.ext (_root_.map_add _ x y))
      map_smul' := fun h b ↦ Subtype.ext <| by
        change (⟨(TauCeti.ContinuousCohomology.coeffMap _ (n + 1)).hom (h • b)⟩ : C) =
          (((Representation.ofDistribMulAction ℤ H C).torsionBy (p : ℤ)) h _).1
        rw [Representation.coe_torsionBy_apply]
        exact CohomAddGroup.ext ((hincl_smul h b).trans
          (cohomAddGroup_smul_val h
            (⟨(TauCeti.ContinuousCohomology.coeffMap _ (n + 1)).hom b⟩ : C)).symm) }
  have hf_inj : Injective fH := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H a =>
      have ha : ((S.restrict V).delta n).hom a.val = 0 := (hfLin_mk a).symm.trans hq
      obtain ⟨a', ha'⟩ := ((S.restrict V).longExact_exact₃ n a.val).mp ha
      rw [hproj0] at ha'
      rw [Submodule.Quotient.mk_eq_zero]
      have ha_eq : (p : ℤ) • (⟨a'⟩ : A) = a := CohomAddGroup.ext <| by
        change (p : ℤ) • a' = a.val
        rwa [natCast_zsmul]
      exact ha_eq ▸ Submodule.smul_mem_pointwise_smul (⟨a'⟩ : A) (p : ℤ) ⊤ trivial
  have hg_surj : Surjective gH := fun ⟨c, hc⟩ ↦ by
    have hc' : p • c.val = 0 := by
      have h1 : (p : ℤ) • c = 0 := hc
      have h2 := congrArg CohomAddGroup.val h1
      change (p : ℤ) • c.val = 0 at h2
      rwa [natCast_zsmul] at h2
    rw [← hproj1] at hc'
    obtain ⟨b, hb⟩ := ((S.restrict V).longExact_exact₂ (n + 1) c.val).mp hc'
    exact ⟨b, Subtype.ext (CohomAddGroup.ext hb)⟩
  have hfg : Exact fH gH := fun b ↦ by
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
    constructor
    · intro hb
      have hb' := congrArg CohomAddGroup.val hb
      obtain ⟨a, ha⟩ := ((S.restrict V).longExact_exact₁ n b).mp hb'
      exact ⟨Submodule.Quotient.mk (⟨a⟩ : A), (hfLin_mk ⟨a⟩).trans ha⟩
    · rintro ⟨q, rfl⟩
      induction q using Submodule.Quotient.induction_on with
      | H a =>
        refine CohomAddGroup.ext ?_
        change (TauCeti.ContinuousCohomology.coeffMap _ (n + 1)).hom
          (fLin (Submodule.Quotient.mk a)) = 0
        rw [hfLin_mk]
        exact ((S.restrict V).longExact_exact₁ n _).mpr ⟨a.val, rfl⟩
  have hshort := exactK0_shortExact_of_distribMulActionHom
    (p := p) (H := H) fH gH hf_inj hfg hg_surj
  have hQA := reductionK0_quotSMulTop_eq (p := p) (H := H) (A := A)
  have hTC := reductionK0_torsionBy_eq (p := p) (H := H) (A := C)
  dsimp only
  dsimp only at hshort hQA hTC
  rw [hshort, hQA, hTC]

/-- Degree-zero equivariant Kummer identification in `G₀(𝔽_p[H])`:
`[H⁰(V, R)] = [H⁰(V, U)[p]]` for a discrete short exact sequence `0 → R → U → U → 0` with
projection `u ↦ p • u` and `p • R = 0`. -/
theorem kummer_k0_deg0 {G H R U : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (V : Subgroup G) [V.Normal] [CompactSpace V] [Group H] (e : (G ⧸ V) ≃* H)
    [AddCommGroup R] [TopologicalSpace R] [DiscreteTopology R]
    [DistribMulAction G R]
    [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U]
    (p : ℕ) [Fact p.Prime] (hpR : ∀ r : R, p • r = 0)
    (S : DiscreteShortExact G R U U) (hproj : ∀ u : U, S.proj u = p • u)
    [Finite (continuousCohomology 0 (ofDiscreteModule ℤ V R))]
    [Finite (Submodule.torsionBy ℤ
      (CohomAddGroup (continuousCohomology 0 (ofDiscreteModule ℤ V U))) (p : ℤ))] :
    let _ : Module (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ V R)) :=
      moduleZModContinuousCohomology p hpR 0
    let _ : DistribMulAction H (continuousCohomology 0 (ofDiscreteModule ℤ V R)) :=
      conjQuotDistribMulAction V e 0
    let _ : DistribMulAction H (continuousCohomology 0 (ofDiscreteModule ℤ V U)) :=
      conjQuotDistribMulAction V e 0
    let _ : DistribMulAction H (CohomAddGroup (continuousCohomology 0
      (ofDiscreteModule ℤ V U))) := instDistribMulActionCohomAddGroup
    have _ : Module.Finite (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ V R)) :=
      Module.Finite.of_finite
    have _ : Module.Finite (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology 0 (ofDiscreteModule ℤ V R))).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    have _ : Module.Finite ℤ (Submodule.torsionBy ℤ
        (CohomAddGroup (continuousCohomology 0 (ofDiscreteModule ℤ V U))) (p : ℤ)) :=
      AddMonoid.FG.to_moduleFinite_int
    (ExactK0.of (FGModuleCat.of (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology 0 (ofDiscreteModule ℤ V R))).asModule) :
      ExactK0 (finiteModulesExactStructure (ZMod p)[H])) =
      reductionK0 (ZMod p)
        ((Representation.ofDistribMulAction ℤ H
          (CohomAddGroup (continuousCohomology 0 (ofDiscreteModule ℤ V U)))).torsionBy p) := by
  let _ : Module (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ V R)) :=
    moduleZModContinuousCohomology p hpR 0
  let _ : DistribMulAction H (continuousCohomology 0 (ofDiscreteModule ℤ V R)) :=
    conjQuotDistribMulAction V e 0
  let _ : DistribMulAction H (continuousCohomology 0 (ofDiscreteModule ℤ V U)) :=
    conjQuotDistribMulAction V e 0
  let _ : DistribMulAction H (CohomAddGroup (continuousCohomology 0
    (ofDiscreteModule ℤ V U))) := instDistribMulActionCohomAddGroup
  let B := continuousCohomology 0 (ofDiscreteModule ℤ V R)
  let C := CohomAddGroup (continuousCohomology 0 (ofDiscreteModule ℤ V U))
  let TC := Submodule.torsionBy ℤ C (p : ℤ)
  let _ : Module (ZMod p) TC := moduleZModTorsionBy p
  let _ : DistribMulAction H TC := distribMulActionTorsionBy p
  let inclG : R →+[G] U := { S.incl with map_smul' := S.incl_equivariant }
  have hincl_smul : ∀ (h : H) (b : B),
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (S.restrict V).incl.toIntLinearMap
          (S.restrict V).incl_equivariant) 0).hom (h • b) =
        h • (TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap (S.restrict V).incl.toIntLinearMap
            (S.restrict V).incl_equivariant) 0).hom b := fun h b ↦ by
    obtain ⟨q, rfl⟩ := e.surjective h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [conjQuotDistribMulAction_mk, conjQuotDistribMulAction_mk]
    have hnat := congrArg (fun φ ↦ φ.hom b) (conjNormalMap_naturality V R U inclG g 0)
    simpa only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
      DiscreteShortExact.restrict_incl] using hnat
  have hprojV : ∀ u : U, (S.restrict V).proj u = p • u := fun u ↦ by
    rw [DiscreteShortExact.restrict_proj]
    exact hproj u
  have hproj0 : ∀ c : continuousCohomology 0 (ofDiscreteModule ℤ V U),
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (S.restrict V).proj.toIntLinearMap
          (S.restrict V).proj_equivariant) 0).hom c = p • c :=
    coeffMap_nsmul_eq p (S.restrict V).proj (S.restrict V).proj_equivariant hprojV 0
  let gH : B →+[H] TC :=
    { toFun := fun b ↦
        ⟨⟨(TauCeti.ContinuousCohomology.coeffMap
            (ofDiscreteModuleMap (S.restrict V).incl.toIntLinearMap
              (S.restrict V).incl_equivariant) 0).hom b⟩, by
          change (p : ℤ) • (⟨_⟩ : C) = 0
          refine CohomAddGroup.ext ?_
          change (p : ℤ) • _ = (0 : continuousCohomology 0 (ofDiscreteModule ℤ V U))
          rw [natCast_zsmul, ← hproj0]
          exact ((S.restrict V).longExact_exact₂ 0 _).mpr ⟨b, rfl⟩⟩
      map_zero' := Subtype.ext (CohomAddGroup.ext (_root_.map_zero _))
      map_add' := fun x y ↦ Subtype.ext (CohomAddGroup.ext (_root_.map_add _ x y))
      map_smul' := fun h b ↦ Subtype.ext <| by
        change (⟨(TauCeti.ContinuousCohomology.coeffMap _ 0).hom (h • b)⟩ : C) =
          (((Representation.ofDistribMulAction ℤ H C).torsionBy (p : ℤ)) h _).1
        rw [Representation.coe_torsionBy_apply]
        exact CohomAddGroup.ext ((hincl_smul h b).trans
          (cohomAddGroup_smul_val h
            (⟨(TauCeti.ContinuousCohomology.coeffMap _ 0).hom b⟩ : C)).symm) }
  have hg_bij : Bijective gH := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have h1 := congrArg (fun z : TC ↦ z.1.val) hxy
      let inclV : R →+[V] U :=
        { (S.restrict V).incl with map_smul' := (S.restrict V).incl_equivariant }
      exact coeffMap_zero_injective (G := V) inclV (S.restrict V).incl_injective h1
    · have hc' : p • c.val = 0 := by
        have h1 : (p : ℤ) • c = 0 := hc
        have h2 := congrArg CohomAddGroup.val h1
        change (p : ℤ) • c.val = 0 at h2
        rwa [natCast_zsmul] at h2
      rw [← hproj0] at hc'
      obtain ⟨b, hb⟩ := ((S.restrict V).longExact_exact₂ 0 c.val).mp hc'
      exact ⟨b, Subtype.ext (CohomAddGroup.ext hb)⟩
  have _ : Module.Finite (ZMod p) B := Module.Finite.of_finite
  have _ : Module.Finite (ZMod p) TC := Module.Finite.of_finite
  have _ : Module.Finite (ZMod p)[H]
      (Representation.ofDistribMulAction (ZMod p) H B).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
  have _ : Module.Finite (ZMod p)[H]
      (Representation.ofDistribMulAction (ZMod p) H TC).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
  have hTC := reductionK0_torsionBy_eq (p := p) (H := H) (A := C)
  dsimp only
  dsimp only at hTC
  rw [hTC]
  exact ExactK0.of_congr
    (LinearEquiv.ofBijective (repAsModuleMap (p := p) gH)
      (repAsModuleMap_bijective (p := p) hg_bij)).toFGModuleCatIso

end AbstractKummerK0

/-! ### 2. Equivariant `S`-Brauer `p`-Torsion Identification in `G₀(𝔽_p[Gal(E/F)])` -/

section EquivariantSBrauer

private theorem mapRingEquiv_mem_smul_primesAbove_iff {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    (S_F : Set (HeightOneSpectrum (𝓞 F))) (σ : E ≃ₐ[F] E)
    (w : ↥(primesAbove (𝓞 F) (𝓞 E) S_F)) (a : 𝓞 E) :
    a ∈ w.1.asIdeal ↔ NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv a ∈
      (σ • w).1.asIdeal := by
  rw [asIdeal_smul_primesAbove_ringOfIntegers (K := F) (L := E) S_F σ w]
  have hmap : NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv a = σ • a :=
    NumberField.RingOfIntegers.ext (NumberField.algebraMap_smul_eq_apply σ a).symm
  rw [hmap]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · rw [Ideal.pointwise_smul_def]
    exact Ideal.mem_map_of_mem _ ha
  · have hinv : MulSemiringAction.toRingHom (E ≃ₐ[F] E) (𝓞 E) σ⁻¹ (σ • a) ∈
        (σ • w.1.asIdeal).map (MulSemiringAction.toRingHom (E ≃ₐ[F] E) (𝓞 E) σ⁻¹) :=
      Ideal.mem_map_of_mem _ ha
    rw [← Ideal.pointwise_smul_def, inv_smul_smul] at hinv
    exact inv_smul_smul σ a ▸ hinv

private def explicitH2OfContinuousMulEquiv {G H M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (V : Subgroup G)
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    [DistribMulAction H M] [ContinuousSMul H M]
    (eV : V ≃ₜ* H) (heV : ∀ (v : V) (m : M), (LinearEquiv.refl ℤ M) (eV v • m) = v • m) :
    continuousCohomology 2 (ofDiscreteModule ℤ V M) ≃+ H2 H M :=
  (AddEquiv.ofBijective
    (_root_.ContinuousCohomology.map (eV : V →ₜ* H)
      (ofDiscreteModulePair (eV : V →* H) (LinearMap.id : M →ₗ[ℤ] M) heV) 2).hom.toAddMonoidHom
    (ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv eV
      (LinearEquiv.refl ℤ M) heV 2)).symm.trans
    (explicitH2AddEquivContinuousCohomology H M).symm

private theorem explicitH2OfContinuousMulEquiv_conj {G H M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (V : Subgroup G) [V.Normal]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    [DistribMulAction H M] [ContinuousSMul H M]
    (eV : V ≃ₜ* H) (heV : ∀ (v : V) (m : M), (LinearEquiv.refl ℤ M) (eV v • m) = v • m)
    (u : G) (cH : H →ₜ* H) (aM : M →+ M) (haM_u : ∀ m : M, aM m = u • m)
    (hcH : ∀ v : V, eV ((ContinuousAut.conjNormal u⁻¹) v) = cH (eV v))
    (haM : ∀ (h : H) (m : M), aM (cH h • m) = h • aM m)
    (x : continuousCohomology 2 (ofDiscreteModule ℤ V M)) :
    explicitH2OfContinuousMulEquiv V eV heV ((conjNormalMap V M u 2).hom x) =
      explicitMap2 H M H M cH aM continuous_of_discreteTopology haM
        (explicitH2OfContinuousMulEquiv V eV heV x) := by
  let e2 := explicitH2AddEquivContinuousCohomology H M
  let fV := _root_.ContinuousCohomology.map (eV : V →ₜ* H)
    (ofDiscreteModulePair (eV : V →* H) (LinearMap.id : M →ₗ[ℤ] M) heV) 2
  let eCont := AddEquiv.ofBijective fV.hom.toAddMonoidHom
    (ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv eV
      (LinearEquiv.refl ℤ M) heV 2)
  let cV' := _root_.ContinuousCohomology.map cH
    (ofDiscreteModulePair (cH : H →* H) aM.toIntLinearMap haM) 2
  apply e2.injective
  have he2_L : ∀ y, e2 (explicitH2OfContinuousMulEquiv V eV heV y) = eCont.symm y := fun y ↦
    e2.apply_symm_apply _
  have he2_R : e2 (explicitMap2 H M H M cH aM continuous_of_discreteTopology haM
        (explicitH2OfContinuousMulEquiv V eV heV x)) =
      cV'.hom (e2 (explicitH2OfContinuousMulEquiv V eV heV x)) :=
    (explicitH2AddEquivContinuousCohomology_map H M H M cH aM haM
      (explicitH2OfContinuousMulEquiv V eV heV x)).symm
  rw [he2_L, he2_R, he2_L]
  apply eCont.injective
  rw [eCont.apply_symm_apply]
  have hcomp_eq : fV ≫ conjNormalMap V M u 2 = cV' ≫ fV := by
    let f1 := ofDiscreteModulePair (eV : V →* H) (LinearMap.id : M →ₗ[ℤ] M) heV
    let f2 := conjNormalPair V M u
    let g1 := ofDiscreteModulePair (cH : H →* H) aM.toIntLinearMap haM
    let cV : V →ₜ* V := ContinuousMonoidHom.toContinuousMonoidHom (ContinuousAut.conjNormal u⁻¹)
    dsimp only [fV, cV']
    rw [conjNormalMap_def,
      ← _root_.ContinuousCohomology.map_comp (eV : V →ₜ* H) cV f1 f2 2,
      ← _root_.ContinuousCohomology.map_comp cH (eV : V →ₜ* H) g1 f1 2]
    refine map_congr_of_hom_apply (ContinuousMonoidHom.ext hcH) _ _ (fun (m : M) ↦ ?_) 2
    let m1 : M := f1.hom m
    let m2 : M := g1.hom m
    have h1 : m1 = m :=
      ofDiscreteModulePair_hom_apply (eV : V →* H) (LinearMap.id : M →ₗ[ℤ] M) heV m
    have h2 : m2 = aM m :=
      ofDiscreteModulePair_hom_apply (cH : H →* H) aM.toIntLinearMap haM m
    have h3 : f1.hom m2 = m2 :=
      ofDiscreteModulePair_hom_apply (eV : V →* H) (LinearMap.id : M →ₗ[ℤ] M) heV m2
    have h4 : f2.hom m1 = u • m1 := conjNormalPair_hom_apply V M u m1
    exact h4.trans ((congrArg (u • ·) h1).trans ((haM_u m).symm.trans (h2.symm.trans h3.symm)))
  have hcomp_app := congrArg (fun φ ↦ φ.hom (eCont.symm x)) hcomp_eq
  change (conjNormalMap V M u 2).hom x = fV.hom (cV'.hom (eCont.symm x))
  have hfx : fV.hom (eCont.symm x) = x := eCont.apply_symm_apply x
  conv_lhs => rw [← hfx]
  simpa only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] using hcomp_app

private theorem openSubgroupMapEquiv_q0SUnits_smul (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (v : V.toSubgroup) (m : q0SUnitsAddSubgroup p N) :
    (LinearEquiv.refl ℤ _) (openSubgroupMapEquiv U V.toOpenSubgroup v • m) =
      v • (LinearEquiv.refl ℤ _) m := by
  change (openSubgroupMapEquiv U V.toOpenSubgroup v).1 • m = v.1.1 • m
  rw [openSubgroupMapEquiv_apply_val]

private def h2OpenSubgroupMapEquiv (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : CompactSpace V.toSubgroup :=
      isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
    continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)) ≃+
      H2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup (q0SUnitsAddSubgroup p N) :=
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : CompactSpace V.toSubgroup :=
    isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
  have _ : CompactSpace (openSubgroupMap U V.toOpenSubgroup).toSubgroup :=
    compactSpace_openSubgroup (openSubgroupMap U V.toOpenSubgroup)
  explicitH2OfContinuousMulEquiv V.toSubgroup (openSubgroupMapEquiv U V.toOpenSubgroup)
    (openSubgroupMapEquiv_q0SUnits_smul p N U V)

private theorem h2OpenSubgroupMapEquiv_conj (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup)
    (x : continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))) :
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : CompactSpace V.toSubgroup :=
      isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
    h2OpenSubgroupMapEquiv p N U V
        ((conjNormalMap V.toSubgroup (q0SUnitsAddSubgroup p N) u 2).hom x) =
      explicitMap2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup _
        (openSubgroupMap U V.toOpenSubgroup).toSubgroup _ (q0ConjOpenSubgroupMap p N U V u)
        (DistribSMul.toAddMonoidHom (q0SUnitsAddSubgroup p N) u.1)
        continuous_of_discreteTopology (fun g m ↦ by
          change u.1 • ((q0ConjOpenSubgroupMap p N U V u g).1 • m) = g.1 • (u.1 • m)
          rw [q0ConjOpenSubgroupMap_apply_val, smul_smul, smul_smul]
          congr 1
          group) (h2OpenSubgroupMapEquiv p N U V x) := by
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : CompactSpace V.toSubgroup :=
    isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
  have _ : CompactSpace (openSubgroupMap U V.toOpenSubgroup).toSubgroup :=
    compactSpace_openSubgroup (openSubgroupMap U V.toOpenSubgroup)
  exact explicitH2OfContinuousMulEquiv_conj V.toSubgroup (openSubgroupMapEquiv U V.toOpenSubgroup)
    (openSubgroupMapEquiv_q0SUnits_smul p N U V) u (q0ConjOpenSubgroupMap p N U V u)
    (DistribSMul.toAddMonoidHom (q0SUnitsAddSubgroup p N) u.1) (fun _ ↦ rfl)
    (fun v ↦ Subtype.ext <| by
      rw [q0ConjOpenSubgroupMap_apply_val, openSubgroupMapEquiv_apply_val,
        openSubgroupMapEquiv_apply_val]
      simp) _ x

private theorem addEquiv_mem_torsionBy_pow_one {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : ℕ) (x : Submodule.torsionBy ℤ A (p : ℤ)) :
    e x.1 ∈ AddSubgroup.torsionBy B (p ^ 1) := by
  change ((p : ℤ) ^ 1) • e x.1 = 0
  rw [pow_one, ← _root_.map_zsmul]
  have hx : (p : ℤ) • x.1 = 0 := x.2
  rw [hx, _root_.map_zero]

private theorem addEquiv_symm_mem_submodule_torsionBy {A B : Type} [AddCommGroup A]
    [AddCommGroup B] (e : A ≃+ B) (p : ℕ) (y : AddSubgroup.torsionBy B (p ^ 1)) :
    e.symm y.1 ∈ Submodule.torsionBy ℤ A (p : ℤ) := by
  change (p : ℤ) • e.symm y.1 = 0
  rw [← _root_.map_zsmul]
  have hy : (p : ℤ) • y.1 = 0 := by
    have h : ((p : ℤ) ^ 1) • y.1 = 0 := y.2
    simpa [pow_one] using h
  rw [hy, _root_.map_zero]

private theorem finite_sBrauerTorsion_pow_one (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (V' : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    Finite (GaloisCohomology.BrauerTorsion.sBrauerTorsion
      (q0FixedField p N V') (q0RamifiedFinset p N hN V') (p ^ 1)) := by
  rw [pow_one]
  refine Nat.finite_of_card_ne_zero ?_
  rw [GaloisCohomology.BrauerTorsion.natCard_sBrauerTorsion _ p
    (nonempty_q0RamifiedFinset p N hN V')]
  exact mul_ne_zero (pow_ne_zero _ hp.out.ne_zero)
    (pow_ne_zero _ (Nat.gcd_pos_of_pos_right p (by omega)).ne')

/-- Finiteness of the `p`-torsion subgroup `H²(V, Q0SUnits)[p]` for every open normal subgroup
`V ◁ U ≤ Q₀`. -/
theorem finite_torsionBy_h2_q0SUnits_V (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : CompactSpace V.toSubgroup :=
      isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
    Finite (Submodule.torsionBy ℤ
      (CohomAddGroup (continuousCohomology 2
        (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) (p : ℤ)) := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : CompactSpace V.toSubgroup :=
    isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
  let _ : AddCommGroup (H2 V'.toSubgroup (q0SUnitsAddSubgroup p N)) :=
    QuotientAddGroup.Quotient.addCommGroup _
  let e2 := (cohomAddGroupEquiv _).trans (h2OpenSubgroupMapEquiv p N U V)
  let f : Submodule.torsionBy ℤ
      (CohomAddGroup (continuousCohomology 2
        (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) (p : ℤ) →
      AddSubgroup.torsionBy (H2 V'.toSubgroup (q0SUnitsAddSubgroup p N)) (p ^ 1) :=
    fun x ↦ ⟨e2 x.1, addEquiv_mem_torsionBy_pow_one e2 p x⟩
  have hf_inj : Injective f := fun a b h ↦ Subtype.ext (e2.injective (congrArg Subtype.val h))
  have _ : Finite (GaloisCohomology.BrauerTorsion.sBrauerTorsion
      (q0FixedField p N V') (q0RamifiedFinset p N hN V') (p ^ 1)) :=
    finite_sBrauerTorsion_pow_one p N hN V'
  have _ : Finite (AddSubgroup.torsionBy (H2 V'.toSubgroup (q0SUnitsAddSubgroup p N)) (p ^ 1)) :=
    Finite.of_equiv _ (h2Q0SUnitsTorsionEquivSBrauer p N hN V' 1).symm.toEquiv
  exact Finite.of_injective f hf_inj

private theorem exists_equiv_augmentation_of_sBrauerTorsion {F E TC : Type}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [NumberField.IsTotallyComplex E]
    (S_F : Finset (HeightOneSpectrum (𝓞 F))) (S_E_fin : Finset (HeightOneSpectrum (𝓞 E)))
    (hS_eq : primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F))) =
      (S_E_fin : Set (HeightOneSpectrum (𝓞 E))))
    (p : ℕ) [hp : Fact p.Prime]
    [AddCommGroup TC] [Module (ZMod p) TC] [DistribMulAction (E ≃ₐ[F] E) TC]
    (toSB : TC ≃+ GaloisCohomology.BrauerTorsion.sBrauerTorsion E S_E_fin (p ^ 1))
    (htoSB_equiv : ∀ (σ : E ≃ₐ[F] E) (x : TC)
      (w : ↥(primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F))))),
      finiteInvAt E w.1 (toSB (σ • x)).1 = finiteInvAt E (σ⁻¹ • w).1 (toSB x).1) :
    let S_E := primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))
    let _ : Finite S_E := (primesAbove_finite (𝓞 F) (𝓞 E) S_F.finite_toSet).to_subtype
    Nonempty ((Representation.ofDistribMulAction (ZMod p) (E ≃ₐ[F] E) TC).Equiv
      (augmentationSubrepresentation (ZMod p) (E ≃ₐ[F] E) ↥S_E).toRepresentation) := by
  classical
  let H := E ≃ₐ[F] E
  let S_E := primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))
  let _ : Finite S_E := (primesAbove_finite (𝓞 F) (𝓞 E) S_F.finite_toSet).to_subtype
  let _ : Fintype S_E := Fintype.ofFinite S_E
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let eCircle := GaloisCohomology.BrauerTorsion.addCircleTorsionEquivZMod p
  let invAt (x : TC) (w : ↥S_E) : ZMod p :=
    eCircle.symm ⟨finiteInvAt E w.1 (toSB x).1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
      rw [← _root_.map_nsmul, show p • (toSB x).1 = 0 from by simpa [pow_one] using (toSB x).2.1,
        _root_.map_zero]⟩
  have hinvAt_val : ∀ (x : TC) (w : ↥S_E),
      (eCircle (invAt x w) : AddCircle (1 : ℚ)) = finiteInvAt E w.1 (toSB x).1 := fun x w ↦
    congrArg Subtype.val (eCircle.apply_symm_apply _)
  have hinvAt_sum : ∀ x : TC, ∑ w : ↥S_E, invAt x w = 0 := fun x ↦ by
    apply eCircle.injective
    rw [_root_.map_zero, _root_.map_sum]
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ← AddSubgroup.coe_subtype, _root_.map_sum]
    have hsum0 := sumLocalInv_brLocalization_eq_zero E (toSB x).1
    rw [sumLocalInv_eq_sum E (brLocalization E (toSB x).1) (S := S_E_fin) (fun v hv ↦ by
      rw [brLocalization_fst_apply]
      exact (invMap (v.adicCompletion E)).injective (by
        rw [_root_.map_zero, ← finiteInvAt_apply]
        exact (toSB x).2.2 v hv))] at hsum0
    have hinf0 : ∑ w : InfinitePlace E,
        infiniteInvMap w ((brLocalization E (toSB x).1).2 w) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by
        rw [brLocalization_snd_apply, ← infiniteInvAt_apply]
        exact infiniteInvAt_eq_zero_of_isComplex E w (NumberField.IsTotallyComplex.isComplex w) _
    rw [hinf0, add_zero] at hsum0
    have heq_sum : ∑ w : ↥S_E, (eCircle (invAt x w) : AddCircle (1 : ℚ)) =
        ∑ v ∈ S_E_fin, invMap (v.adicCompletion E) ((brLocalization E (toSB x).1).1 v) := by
      rw [← Finset.sum_coe_sort S_E_fin]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by
        change v ∈ primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F))) ↔ v ∈ S_E_fin
        rw [hS_eq, Finset.mem_coe]) _ _ fun w ↦ ?_
      rw [hinvAt_val, brLocalization_fst_apply, ← finiteInvAt_apply]
      rfl
    exact heq_sum.trans hsum0
  have hcoeff_sum : ∀ (g : ↥S_E → ZMod p) (w : ↥S_E),
      (∑ w' : ↥S_E, MonoidAlgebra.single w' (g w')).coeff w = g w := fun g w ↦ by
    rw [MonoidAlgebra.coeff_sum]
    simp [Finsupp.single_apply]
  let Φ_add : TC →+ (augmentationSubrepresentation (ZMod p) H ↥S_E).toSubmodule :=
    { toFun := fun x ↦ ⟨∑ w : ↥S_E, MonoidAlgebra.single w (invAt x w), by
        rw [Subrepresentation.mem_toSubmodule, mem_augmentationSubrepresentation_iff,
          _root_.map_sum]
        have h1 : ∀ w : ↥S_E, (MonoidAlgebra.basis (↥S_E) (ZMod p)).sumCoords
            (MonoidAlgebra.single w (invAt x w)) = invAt x w := fun w ↦ by
          simp [MonoidAlgebra.basis_repr]
        simp_rw [h1]
        exact hinvAt_sum x⟩
      map_zero' := Subtype.ext <| by
        change ∑ w : ↥S_E, MonoidAlgebra.single w (invAt 0 w) = 0
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have h0 : invAt 0 w = 0 := by
          apply eCircle.injective
          apply Subtype.ext
          rw [hinvAt_val, _root_.map_zero toSB, ZeroMemClass.coe_zero,
            _root_.map_zero (finiteInvAt E w.1), _root_.map_zero eCircle, ZeroMemClass.coe_zero]
        rw [h0, MonoidAlgebra.single_zero]
      map_add' := fun a b ↦ Subtype.ext <| by
        change ∑ w : ↥S_E, MonoidAlgebra.single w (invAt (a + b) w) =
          (∑ w : ↥S_E, MonoidAlgebra.single w (invAt a w)) +
            (∑ w : ↥S_E, MonoidAlgebra.single w (invAt b w))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hadd : invAt (a + b) w = invAt a w + invAt b w := by
          apply eCircle.injective
          apply Subtype.ext
          rw [_root_.map_add eCircle, AddSubgroup.coe_add, hinvAt_val, hinvAt_val, hinvAt_val,
            _root_.map_add toSB, AddSubgroup.coe_add, _root_.map_add (finiteInvAt E w.1)]
        rw [hadd, MonoidAlgebra.single_add] }
  let Φ_lin : TC →ₗ[ZMod p] (augmentationSubrepresentation (ZMod p) H ↥S_E).toSubmodule :=
    AddMonoidHom.toZModLinearMap p Φ_add
  have hΦ_bij : Bijective Φ_lin := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      apply toSB.injective
      rw [_root_.map_zero]
      apply Subtype.ext
      apply brLocalization_injective E
      rw [ZeroMemClass.coe_zero, _root_.map_zero]
      apply Prod.ext
      · refine DFinsupp.ext fun v ↦ ?_
        rw [brLocalization_fst_apply]
        apply (invMap (v.adicCompletion E)).injective
        simp only [Prod.fst_zero, DFinsupp.zero_apply, _root_.map_zero, ← finiteInvAt_apply]
        by_cases hv : v ∈ S_E_fin
        · let w : ↥S_E := ⟨v, show v ∈ primesAbove (𝓞 F) (𝓞 E)
            (S_F : Set (HeightOneSpectrum (𝓞 F))) from hS_eq.symm ▸ Finset.mem_coe.mpr hv⟩
          have hcoeff := congrArg
            (fun t : (augmentationSubrepresentation (ZMod p) H ↥S_E).toSubmodule ↦
              t.1.coeff w) hx
          have hlhs : (Φ_lin x).1.coeff w = invAt x w := hcoeff_sum (invAt x) w
          rw [hlhs] at hcoeff
          have h0 : invAt x w = 0 := hcoeff
          have h1 := congrArg (fun c : ZMod p ↦ (eCircle c : AddCircle (1 : ℚ))) h0
          simpa [invAt] using h1
        · exact (toSB x).2.2 v hv
      · funext w
        rw [brLocalization_snd_apply]
        apply infiniteInvMap_injective w
        simp only [Prod.snd_zero, Pi.zero_apply, _root_.map_zero, ← infiniteInvAt_apply]
        exact infiniteInvAt_eq_zero_of_isComplex E w (NumberField.IsTotallyComplex.isComplex w) _
    · rintro ⟨f, hf⟩
      have hsumf : ∑ w : ↥S_E, f.coeff w = 0 := by
        have hm := mem_augmentationSubrepresentation_iff.mp hf
        rw [Module.Basis.coe_sumCoords] at hm
        rw [← hm]
        exact (Finsupp.sum_fintype f.coeff (fun _ a ↦ a) (fun _ ↦ rfl)).symm
      let fCirc : HeightOneSpectrum (𝓞 E) → AddCircle (1 : ℚ) := fun v ↦
        if hv : v ∈ S_E then (eCircle (f.coeff ⟨v, hv⟩) : AddCircle (1 : ℚ)) else 0
      have hfCirc_out : ∀ v ∉ S_E_fin, fCirc v = 0 := fun v hv ↦ by
        dsimp only [fCirc]
        split_ifs with h
        · exact absurd (Finset.mem_coe.mp (hS_eq ▸ h)) hv
        · rfl
      have hfCirc_sum : ∑ v ∈ S_E_fin, fCirc v +
          ∑ _ : InfinitePlace E, (0 : AddCircle (1 : ℚ)) = 0 := by
        rw [Finset.sum_const_zero, add_zero, ← Finset.sum_coe_sort S_E_fin]
        have heq : ∑ v : S_E_fin, fCirc v.1 =
            ∑ w : ↥S_E, (eCircle (f.coeff w) : AddCircle (1 : ℚ)) :=
          Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by
            change v ∈ S_E_fin ↔ v ∈ primesAbove (𝓞 F) (𝓞 E)
              (S_F : Set (HeightOneSpectrum (𝓞 F)))
            rw [hS_eq, Finset.mem_coe]) _ _ fun v ↦ by
              have hvS : v.1 ∈ S_E := show v.1 ∈ primesAbove (𝓞 F) (𝓞 E)
                (S_F : Set (HeightOneSpectrum (𝓞 F))) from hS_eq.symm ▸ Finset.mem_coe.mpr v.2
              simp [fCirc, hvS]
              rfl
        have hsum_sub : ∑ w : ↥S_E, (eCircle (f.coeff w) : AddCircle (1 : ℚ)) =
            ((∑ w : ↥S_E, eCircle (f.coeff w) : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) p) :
              AddCircle (1 : ℚ)) :=
          (_root_.map_sum (AddSubgroup.subtype _) (fun w : ↥S_E ↦ eCircle (f.coeff w)) _).symm
        rw [heq, hsum_sub, ← _root_.map_sum eCircle, hsumf, _root_.map_zero eCircle,
          ZeroMemClass.coe_zero]
      obtain ⟨b, hbf, hbi⟩ := exists_br_of_sum_eq_zero E S_E_fin fCirc
        hfCirc_out (fun _ ↦ 0) (fun _ _ ↦ zero_mem _) (fun _ _ ↦ rfl) hfCirc_sum
      have hpb : p • b = 0 := by
        apply brLocalization_injective E
        rw [_root_.map_zero]
        apply Prod.ext
        · refine DFinsupp.ext fun v ↦ ?_
          rw [brLocalization_fst_apply]
          apply (invMap (v.adicCompletion E)).injective
          simp only [Prod.fst_zero, DFinsupp.zero_apply, _root_.map_zero, ← finiteInvAt_apply,
            _root_.map_nsmul, hbf v]
          dsimp only [fCirc]
          split_ifs with hv
          · exact AddSubgroup.torsionBy.nsmul_iff.mp (eCircle (f.coeff ⟨v, hv⟩)).2
          · exact smul_zero p
        · funext w
          rw [brLocalization_snd_apply]
          apply infiniteInvMap_injective w
          simp only [Prod.snd_zero, Pi.zero_apply, _root_.map_zero, ← infiniteInvAt_apply,
            _root_.map_nsmul, hbi w, smul_zero]
      let bs : GaloisCohomology.BrauerTorsion.sBrauerTorsion E S_E_fin (p ^ 1) :=
        ⟨b, by simpa [pow_one] using hpb, fun v hv ↦ (hbf v).trans (hfCirc_out v hv)⟩
      refine ⟨toSB.symm bs, Subtype.ext ?_⟩
      ext w
      rw [show (Φ_lin (toSB.symm bs)).1.coeff w = invAt (toSB.symm bs) w from
        hcoeff_sum (invAt (toSB.symm bs)) w]
      apply eCircle.injective
      apply Subtype.ext
      rw [hinvAt_val, toSB.apply_symm_apply]
      change finiteInvAt E w.1 b = _
      rw [hbf w.1]
      simp [fCirc, w.2]
  have hΦ_equiv : ∀ σ : H,
      Φ_lin ∘ₗ (Representation.ofDistribMulAction (ZMod p) H TC) σ =
        ((augmentationSubrepresentation (ZMod p) H ↥S_E).toRepresentation σ) ∘ₗ Φ_lin := by
    intro σ
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    ext w
    change (Φ_lin (σ • x)).1.coeff w =
      (((augmentationSubrepresentation (ZMod p) H ↥S_E).toRepresentation σ) (Φ_lin x)).1.coeff w
    have hlhs : (Φ_lin (σ • x)).1.coeff w = invAt (σ • x) w := hcoeff_sum (invAt (σ • x)) w
    have hrhs : (((augmentationSubrepresentation (ZMod p) H ↥S_E).toRepresentation
        σ (Φ_lin x) : _)).1.coeff w = invAt x (σ⁻¹ • w) := by
      change (Representation.ofMulAction (ZMod p) H ↥S_E σ (Φ_lin x).1).coeff w = _
      rw [Representation.coeff_ofMulAction]
      exact hcoeff_sum (invAt x) (σ⁻¹ • w)
    rw [hlhs, hrhs]
    apply eCircle.injective
    apply Subtype.ext
    rw [hinvAt_val, hinvAt_val]
    exact htoSB_equiv σ x w
  exact ⟨Representation.Equiv.mk (LinearEquiv.ofBijective Φ_lin hΦ_bij) hΦ_equiv⟩

private theorem exactK0_of_repEquiv {k H V W : Type} [CommRing k] [Monoid H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ₁ : Representation k H V} {ρ₂ : Representation k H W} (e : ρ₁.Equiv ρ₂)
    [Module.Finite k[H] ρ₁.asModule] [Module.Finite k[H] ρ₂.asModule] :
    (ExactK0.of (FGModuleCat.of k[H] ρ₁.asModule) :
      ExactK0 (finiteModulesExactStructure k[H])) =
      ExactK0.of (FGModuleCat.of k[H] ρ₂.asModule) :=
  ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso

private theorem reductionK0_torsionBy_add_one_eq_permK0_of_sBrauerTorsion {F E A : Type}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [NumberField.IsTotallyComplex E]
    (S_F : Finset (HeightOneSpectrum (𝓞 F))) (S_E_fin : Finset (HeightOneSpectrum (𝓞 E)))
    [Finite ↥(primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F))))]
    (hS_eq : primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F))) =
      (S_E_fin : Set (HeightOneSpectrum (𝓞 E))))
    (hS_ne : Nonempty ↥(primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))))
    (p : ℕ) [Fact p.Prime] [AddCommGroup A] [DistribMulAction (E ≃ₐ[F] E) A]
    [Finite (Submodule.torsionBy ℤ A (p : ℤ))]
    [Module.Finite ℤ (Submodule.torsionBy ℤ A (p : ℤ))]
    (toSB : Submodule.torsionBy ℤ A (p : ℤ) ≃+
      GaloisCohomology.BrauerTorsion.sBrauerTorsion E S_E_fin (p ^ 1))
    (htoSB_equiv : ∀ (σ : E ≃ₐ[F] E) (x : Submodule.torsionBy ℤ A (p : ℤ))
      (w : ↥(primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F))))),
      let _ : DistribMulAction (E ≃ₐ[F] E) (Submodule.torsionBy ℤ A (p : ℤ)) :=
        distribMulActionTorsionBy p
      finiteInvAt E w.1 (toSB (σ • x)).1 = finiteInvAt E (σ⁻¹ • w).1 (toSB x).1) :
    reductionK0 (ZMod p) ((Representation.ofDistribMulAction ℤ (E ≃ₐ[F] E) A).torsionBy p) + 1 =
      permK0 (ZMod p) (E ≃ₐ[F] E)
        ↥(primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))) := by
  let H := E ≃ₐ[F] E
  let S_E := primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))
  let TC := Submodule.torsionBy ℤ A (p : ℤ)
  let _ : Module (ZMod p) TC := moduleZModTorsionBy p
  let _ : DistribMulAction H TC := distribMulActionTorsionBy p
  have _ : Nonempty ↥S_E := hS_ne
  obtain ⟨eRep⟩ := exists_equiv_augmentation_of_sBrauerTorsion S_F S_E_fin hS_eq p toSB htoSB_equiv
  have hTC_eq := reductionK0_torsionBy_eq (p := p) (H := H) (A := A)
  have _ : Module.Finite (ZMod p) TC := Module.Finite.of_finite
  have _ : Module.Finite (ZMod p)[H]
      (Representation.ofDistribMulAction (ZMod p) H TC).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
  have _ : Module.Finite (ZMod p)[H]
      (augmentationSubrepresentation (ZMod p) H ↥S_E).toRepresentation.asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
  have _ : Module.Finite (ZMod p)[H] (Representation.trivial (ZMod p) H (ZMod p)).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
  dsimp only at hTC_eq
  rw [hTC_eq, exactK0_of_repEquiv eRep,
    exactK0_one_eq_of_trivial, ← permK0_eq_augmentation_add_trivial (ZMod p) H ↥S_E]

private def torsionByEquivOfAddEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (p : ℕ) :
    Submodule.torsionBy ℤ A (p : ℤ) ≃+ AddSubgroup.torsionBy B (p ^ 1) :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨e x.1, addEquiv_mem_torsionBy_pow_one e p x⟩
       map_zero' := Subtype.ext (_root_.map_zero e)
       map_add' := fun a b ↦ Subtype.ext (_root_.map_add e a.1 b.1) } :
      Submodule.torsionBy ℤ A (p : ℤ) →+ AddSubgroup.torsionBy B (p ^ 1))
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
      fun y ↦ ⟨⟨e.symm y.1, addEquiv_symm_mem_submodule_torsionBy e p y⟩,
        Subtype.ext (e.apply_symm_apply y.1)⟩⟩

private theorem h2OpenSubgroupMapEquiv_q0Act (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup) :
    let V' := openSubgroupMap U V.toOpenSubgroup
    let F := q0FixedField p N U
    let E := q0FixedField p N V'
    let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
    have _ : CompactSpace V.toSubgroup :=
      isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
    let _ : DistribMulAction (E ≃ₐ[F] E)
        (continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))) :=
      conjQuotDistribMulAction V.toSubgroup (q0FixedFieldQuotEquivGal p N U V) 2
    ∀ x : continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)),
      h2OpenSubgroupMapEquiv p N U V (q0FixedFieldAct p N U V u • x) =
        explicitMap2 V'.toSubgroup _ V'.toSubgroup _ (q0ConjOpenSubgroupMap p N U V u)
          (DistribSMul.toAddMonoidHom (q0SUnitsAddSubgroup p N) u.1)
          continuous_of_discreteTopology (fun g m ↦ by
            change u.1 • ((q0ConjOpenSubgroupMap p N U V u g).1 • m) = g.1 • (u.1 • m)
            rw [q0ConjOpenSubgroupMap_apply_val, smul_smul, smul_smul]
            congr 1
            group) (h2OpenSubgroupMapEquiv p N U V x) := by
  intro V' F E _ _ _ _ _ x
  have hact : q0FixedFieldAct p N U V u • x =
      (conjNormalMap V.toSubgroup (q0SUnitsAddSubgroup p N) u 2).hom x :=
    (congrArg (· • x) (q0FixedFieldQuotEquivGal_mk p N U V u)).symm.trans
      (conjQuotDistribMulAction_mk V.toSubgroup (q0FixedFieldQuotEquivGal p N U V) 2 u x)
  exact (congrArg (h2OpenSubgroupMapEquiv p N U V) hact).trans
    (h2OpenSubgroupMapEquiv_conj p N U V u x)

/-- **Equivariant `S`-Brauer `p`-torsion class**: for `V ◁ U ≤ Q₀` with `V' ≤ Q₀⁺`,
`[H²(V, Q0SUnits)[p]] + 1 = permK0 (ZMod p) (E ≃ₐ[F] E) ↥S_E` in `G₀(𝔽_p[Gal(E/F)])`. -/
theorem h2Q0SUnits_torsion_k0 (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N) :
    let V' := openSubgroupMap U V.toOpenSubgroup
    let F := q0FixedField p N U
    let E := q0FixedField p N V'
    let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    let H := E ≃ₐ[F] E
    let S_F := q0RamifiedFinset p N hN U
    let S_E := primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))
    let _ : Finite S_E := (primesAbove_finite (𝓞 F) (𝓞 E) S_F.finite_toSet).to_subtype
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
    have _ : CompactSpace V.toSubgroup :=
      isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
    let _ : DistribMulAction H
        (continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))) :=
      conjQuotDistribMulAction V.toSubgroup (q0FixedFieldQuotEquivGal p N U V) 2
    let _ : DistribMulAction H (CohomAddGroup
        (continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) :=
      instDistribMulActionCohomAddGroup
    have _ : Finite (Submodule.torsionBy ℤ
        (CohomAddGroup (continuousCohomology 2
          (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) (p : ℤ)) :=
      finite_torsionBy_h2_q0SUnits_V p N hN U V
    have _ : Module.Finite ℤ (Submodule.torsionBy ℤ
        (CohomAddGroup (continuousCohomology 2
          (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) (p : ℤ)) :=
      AddMonoid.FG.to_moduleFinite_int
    reductionK0 (ZMod p)
        ((Representation.ofDistribMulAction ℤ H
          (CohomAddGroup (continuousCohomology 2
            (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))))).torsionBy p) + 1 =
      permK0 (ZMod p) H ↥S_E := by
  intro V' F E _ H S_F S_E _ _ _ _ _ _ _ _
  have _ : CompactSpace V'.toSubgroup := compactSpace_openSubgroup V'
  have hS_eq : S_E = (q0RamifiedFinset p N hN V' : Set (HeightOneSpectrum (𝓞 E))) :=
    primesAbove_q0RamifiedFinset_eq p N hN U V
  have hS_ne : Nonempty ↥S_E := by
    obtain ⟨w, hw⟩ := nonempty_q0RamifiedFinset p N hN V'
    exact ⟨⟨w, hS_eq.symm ▸ Finset.mem_coe.mpr hw⟩⟩
  have _ : NumberField.IsTotallyComplex E := isTotallyComplex_q0FixedField_of_le_plus p N hVplus
  let _ : AddCommGroup (H2 V'.toSubgroup (q0SUnitsAddSubgroup p N)) :=
    QuotientAddGroup.Quotient.addCommGroup _
  let toH2 := h2OpenSubgroupMapEquiv p N U V
  let A := CohomAddGroup (continuousCohomology 2
    (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))
  let TC := Submodule.torsionBy ℤ A (p : ℤ)
  let toSB : TC ≃+ GaloisCohomology.BrauerTorsion.sBrauerTorsion E
      (q0RamifiedFinset p N hN V') (p ^ 1) :=
    (torsionByEquivOfAddEquiv ((cohomAddGroupEquiv _).trans toH2) p).trans
      (h2Q0SUnitsTorsionEquivSBrauer p N hN V' 1)
  have htoSB_val : ∀ x : TC, (toSB x : Br E) = h2Q0SUnitsToBr p N V' (toH2 x.1.val) := fun x ↦
    (coe_h2Q0SUnitsTorsionEquivSBrauer_apply p N hN V' 1 _).trans
      (congrArg (h2Q0SUnitsToBr p N V') (congrArg toH2 (cohomAddGroupEquiv_apply x.1)))
  refine reductionK0_torsionBy_add_one_eq_permK0_of_sBrauerTorsion S_F (q0RamifiedFinset p N hN V')
    hS_eq hS_ne p toSB fun σ x w ↦ ?_
  intro _
  let q := (q0FixedFieldQuotEquivGal p N U V).symm σ
  let u := Quotient.out q
  have hσ : σ = q0FixedFieldAct p N U V u := by
    have hqu : q0FixedFieldQuotEquivGal p N U V (QuotientGroup.mk u) = σ := by
      rw [QuotientGroup.out_eq']
      exact (q0FixedFieldQuotEquivGal p N U V).apply_symm_apply σ
    exact hqu.symm.trans (q0FixedFieldQuotEquivGal_mk p N U V u)
  have hcoe : (q0FixedFieldAct p N U V u • x).1 = q0FixedFieldAct p N U V u • x.1 :=
    Representation.coe_torsionBy_apply _ _ _ x
  have hL : finiteInvAt E w.1 (toSB (σ • x)).1 =
      finiteInvAt E w.1 (h2Q0SUnitsToBr p N V' (toH2 (q0FixedFieldAct p N U V u • x.1.val))) :=
    (congrArg (fun τ : H ↦ finiteInvAt E w.1 (toSB (τ • x)).1) hσ).trans <|
      (congrArg (finiteInvAt E w.1) (htoSB_val (q0FixedFieldAct p N U V u • x))).trans <|
        congrArg (fun z ↦ finiteInvAt E w.1 (h2Q0SUnitsToBr p N V' (toH2 z)))
          ((congrArg CohomAddGroup.val hcoe).trans
            (cohomAddGroup_smul_val (q0FixedFieldAct p N U V u) x.1))
  have hR : finiteInvAt E (σ⁻¹ • w).1 (toSB x).1 =
      finiteInvAt E ((q0FixedFieldAct p N U V u)⁻¹ • w).1
        (h2Q0SUnitsToBr p N V' (toH2 x.1.val)) :=
    (congrArg (fun τ : H ↦ finiteInvAt E (τ⁻¹ • w).1 (toSB x).1) hσ).trans
      (congrArg (finiteInvAt E ((q0FixedFieldAct p N U V u)⁻¹ • w).1) (htoSB_val x))
  refine hL.trans ((congrArg (fun z ↦ finiteInvAt E w.1 (h2Q0SUnitsToBr p N V' z))
    (h2OpenSubgroupMapEquiv_q0Act p N U V u x.1.val)).trans (Eq.trans ?_ hR.symm))
  refine finiteInvAt_h2Q0SUnitsToBr_conj p N U V u (q0FixedFieldAct p N U V u).toRingEquiv
    (fun g y hg ↦ q0FixedFieldAct_apply_val p N U V u hg y)
    ((q0FixedFieldAct p N U V u)⁻¹ • w).1 w.1 (fun a ↦ ?_) (toH2 x.1.val)
  have h1 := mapRingEquiv_mem_smul_primesAbove_iff (S_F : Set _) (q0FixedFieldAct p N U V u)
    ((q0FixedFieldAct p N U V u)⁻¹ • w) a
  simpa only [smul_inv_smul] using h1

end EquivariantSBrauer

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
