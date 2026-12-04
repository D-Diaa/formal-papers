module

public import PaperLib.AlgebraicGeometry.AffineGroupScheme.LimitsDescent
public import TauCeti.AlgebraicGeometry.Chow.DivisorClass
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic

import PaperLib.AlgebraicGeometry.AlgebraicCycle.NormOrder
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.RingTheory.Localization.FiniteDimensional
import TauCeti.RingTheory.OrderOfVanishing
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Finite Pushforward of Principal Cycles, Chow Groups, and Curve Zero-Cycle Degree

This module establishes the geometric pushforward of principal cycles and rational equivalence
along finite morphisms of schemes over a field, together with the zero-cycle Chow degree on proper
integral curves and explicit degree-scaling witnesses:

1. **Function-field norm and pushforward of principal cycles**
   (`AlgebraicGeometry.Scheme.Hom.instIsDominantOfSurjective`,
   `AlgebraicGeometry.Scheme.Hom.finiteDimensional_functionField`,
   `AlgebraicGeometry.Scheme.Hom.functionFieldNorm`,
   `AlgebraicGeometry.Scheme.Hom.map_height_div_eq_div_functionFieldNorm`): every finite surjective
   morphism `f : W ⟶ V` of integral schemes locally of finite type over `Spec k` is dominant,
   induces a finite extension `K(W) / K(V)` with norm homomorphism
   `f.functionFieldNorm : K(W)ˣ →* K(V)ˣ`, and satisfies `f_*(div r) = div(N_f(r))`.
2. **Finite pushforward of Chow groups** (`TauCeti.AlgebraicGeometry.Chow.cyclesMap_mem_ratEquiv`,
   `TauCeti.AlgebraicGeometry.Chow.ChowGroup.finitePushforward`): cycle pushforward along a finite
   morphism over `Spec k` preserves `RatEquiv`, descending to a functorial homomorphism
   `CH_n(X) →+ CH_n(Y)` agreeing with closed-immersion pushforward.
3. **Curve zero-cycle Chow degree and extension witness**
   (`TauCeti.AlgebraicGeometry.Chow.ChowGroup.curveDegree`,
   `TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique_finitePushforward_spec`): on a proper
   Noetherian integral curve over `Spec k` with discrete valuation codimension-one stalks and
   finite-dimensional `H¹(X, 𝒪_X)`, `cyclesDegree k X` descends to `CH_0(X) →+ ℤ`; for any finite
   extension `L / k`, `CH_0(Spec L) ≃+ ℤ` and `CH_0(Spec k) ≃+ ℤ` are nontrivial and finite
   pushforward multiplies by `[L : k] > 0`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.instIsDominantOfSurjective`
* `AlgebraicGeometry.Scheme.Hom.genericPoint_eq_of_surjective`
* `AlgebraicGeometry.Scheme.Hom.finite_functionFieldMap`
* `AlgebraicGeometry.Scheme.Hom.finiteDimensional_functionField`
* `AlgebraicGeometry.Scheme.Hom.functionFieldNorm`
* `AlgebraicGeometry.Scheme.Hom.functionFieldNorm_def`
* `AlgebraicGeometry.Scheme.Hom.coe_functionFieldNorm`
* `AlgebraicGeometry.Scheme.Hom.map_height_div_eq_div_functionFieldNorm`
* `TauCeti.AlgebraicGeometry.Chow.cyclesMap_mem_ratEquiv`
* `TauCeti.AlgebraicGeometry.Chow.ChowGroup.finitePushforward`
* `TauCeti.AlgebraicGeometry.Chow.ChowGroup.finitePushforward_def`
* `TauCeti.AlgebraicGeometry.Chow.ChowGroup.finitePushforward_cycleClass`
* `TauCeti.AlgebraicGeometry.Chow.ChowGroup.finitePushforward_id`
* `TauCeti.AlgebraicGeometry.Chow.ChowGroup.finitePushforward_comp`
* `TauCeti.AlgebraicGeometry.Chow.ChowGroup.finitePushforward_eq_pushforward`
* `TauCeti.AlgebraicGeometry.Chow.cyclesDegree_eq_zero_of_mem_ratEquiv`
* `TauCeti.AlgebraicGeometry.Chow.ChowGroup.curveDegree`
* `TauCeti.AlgebraicGeometry.Chow.ChowGroup.curveDegree_def`
* `TauCeti.AlgebraicGeometry.Chow.ChowGroup.curveDegree_cycleClass`
* `AlgebraicGeometry.instIsFiniteSpecMapOfFiniteDimensional`
* `TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique_finitePushforward_spec`
-/

public section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

/-! ### 1. Pushforward of Principal Cycles Along Finite Surjective Morphisms -/

namespace AlgebraicGeometry.Scheme.Hom

/-- Every surjective morphism between irreducible schemes is dominant. -/
instance instIsDominantOfSurjective {W V : Scheme.{u}} [IrreducibleSpace W] [IrreducibleSpace V]
    (f : W ⟶ V) [Surjective f] : IsDominant f := by
  obtain ⟨w, hw⟩ := f.surjective (genericPoint V)
  have hspec : f (genericPoint W) ⤳ genericPoint V :=
    hw ▸ (genericPoint_specializes w).map f.continuous
  exact isDominant_iff_genericPoint_eq.mpr
    (hspec.antisymm (genericPoint_specializes (f (genericPoint W)))).eq

/-- A surjective morphism between irreducible schemes maps the generic point to the generic
point. -/
theorem genericPoint_eq_of_surjective {W V : Scheme.{u}} [IrreducibleSpace W] [IrreducibleSpace V]
    (f : W ⟶ V) [Surjective f] : f (genericPoint W) = genericPoint V :=
  f.genericPoint_eq_of_isDominant

/-- Along a finite dominant morphism `f : W ⟶ V` of integral schemes (in particular any finite
surjective morphism), the pullback of rational functions `f.functionFieldMap` is module-finite. -/
theorem finite_functionFieldMap {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    (f : W ⟶ V) [IsFinite f] [IsDominant f] :
    f.functionFieldMap.hom.Finite := by
  let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  obtain ⟨U, hU, hv₀, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top v₀)
  have : Nonempty U := ⟨⟨v₀, hv₀⟩⟩
  have hW_aff : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have := functionField_isFractionRing_of_isAffineOpen V U hU
  have := functionField_isFractionRing_of_isAffineOpen W (f ⁻¹ᵁ U) hW_aff
  let _ : Algebra Γ(V, U) Γ(W, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(V, U) Γ(W, f ⁻¹ᵁ U) := f.finite_app U hU
  let _ : Algebra Γ(V, U) W.functionField :=
    ((W.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
  have : IsScalarTower Γ(V, U) Γ(W, f ⁻¹ᵁ U) W.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(V, U) V.functionField W.functionField := .of_algebraMap_eq fun a ↦
    congr($(f.germToFunctionField_functionFieldMap U).hom a).symm
  exact TauCeti.IsFractionRing.finiteDimensional_of_finite
    Γ(V, U) Γ(W, f ⁻¹ᵁ U) V.functionField W.functionField

/-- Along a finite dominant morphism `f : W ⟶ V` of integral schemes (in particular any finite
surjective morphism), `W.functionField` is finite-dimensional over `V.functionField` via
`f.functionFieldMap`. -/
theorem finiteDimensional_functionField {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    (f : W ⟶ V) [IsFinite f] [IsDominant f] :
    let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
    FiniteDimensional V.functionField W.functionField :=
  f.finite_functionFieldMap

/-- The multiplicative norm homomorphism `K(W)ˣ →* K(V)ˣ` induced on function-field units by a
dominant morphism `f : W ⟶ V` of integral schemes (in particular any finite surjective
morphism). -/
@[expose] noncomputable def functionFieldNorm {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    (f : W ⟶ V) [IsDominant f] : W.functionFieldˣ →* V.functionFieldˣ :=
  let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
  Units.map (Algebra.norm V.functionField)

/-- `Scheme.Hom.functionFieldNorm f` restricts `Algebra.norm V.functionField` to units. -/
theorem functionFieldNorm_def {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    (f : W ⟶ V) [IsDominant f] : f.functionFieldNorm =
      let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
      Units.map (Algebra.norm V.functionField) := rfl

/-- Evaluating `f.functionFieldNorm r` in `K(V)` yields the field norm of `r` along
`f.functionFieldMap`. -/
@[simp, grind =]
theorem coe_functionFieldNorm {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    (f : W ⟶ V) [IsDominant f] (r : W.functionFieldˣ) :
    (f.functionFieldNorm r : V.functionField) =
      @Algebra.norm V.functionField W.functionField _ _ f.functionFieldMap.hom.toAlgebra
        (r : W.functionField) :=
  rfl

private lemma coheight_eq_of_isFinite_of_surjective (k : Type u) [Field k]
    {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (f : W ⟶ V) [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f] [Surjective f] (x : W) :
    coheight x = coheight (f x) := by
  let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
  have : FiniteDimensional V.functionField W.functionField := f.finiteDimensional_functionField
  have : IsScalarTower k V.functionField W.functionField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.functionFieldMap_algebraMap k c).symm
  have htrdeg : Algebra.trdeg k W.functionField = Algebra.trdeg k V.functionField := by
    rw [← trdeg_add_eq k V.functionField (A := W.functionField),
      trdeg_eq_zero (R := V.functionField), add_zero]
  have hdim_eq : topologicalKrullDim W = topologicalKrullDim V := by
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField k,
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField k, htrdeg]
  have hdeg : f.residueDegree x ≠ 0 :=
    (f.residueDegree_ne_zero_iff x).mpr (f.finite_residueField x)
  have hht : height (f x) = height x :=
    TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero k f hdeg
  have h1 := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k x
  have h2 := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k (f x)
  rw [hdim_eq, ← h2, hht] at h1
  have hht_ne : height x ≠ ⊤ := by
    rw [TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField k]
    exact ENat.natCast_ne_top _
  exact WithTop.add_right_cancel hht_ne (by exact_mod_cast h1)

private lemma ord_eq_ordFracAdd_of_isAffineOpen {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U)
    (hx_coht : coheight x = 1)
    [IsNoetherianRing (Localization.AtPrime (hU.primeIdealOf ⟨x, hxU⟩).asIdeal)]
    [Ring.KrullDimLE 1 (Localization.AtPrime (hU.primeIdealOf ⟨x, hxU⟩).asIdeal)]
    [IsFractionRing Γ(X, U) X.functionField] (g : X.functionField) :
    X.ord g x = Ring.ordFracAdd (Localization.AtPrime (hU.primeIdealOf ⟨x, hxU⟩).asIdeal) g := by
  set q := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  let _ := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  let e : X.presheaf.stalk x ≃ₐ[Γ(X, U)] Localization.AtPrime q :=
    IsLocalization.algEquiv q.primeCompl (X.presheaf.stalk x) (Localization.AtPrime q)
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx_coht.le
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk x) X.functionField :=
    functionField_isScalarTower X U ⟨x, hxU⟩
  rw [X.ord_eq_ordHom_of_coheight_eq_one hx_coht, Ring.ordFracAdd_def]
  congr 2
  have hcomm : (algebraMap (Localization.AtPrime q) X.functionField).comp
      e.toRingEquiv.toRingHom = algebraMap (X.presheaf.stalk x) X.functionField := by
    apply IsLocalization.ringHom_ext q.primeCompl; ext r₀
    change algebraMap (Localization.AtPrime q) X.functionField
        (e (algebraMap Γ(X, U) (X.presheaf.stalk x) r₀)) =
      algebraMap (X.presheaf.stalk x) X.functionField (algebraMap Γ(X, U) (X.presheaf.stalk x) r₀)
    rw [AlgEquiv.commutes e r₀,
      ← IsScalarTower.algebraMap_apply Γ(X, U) (Localization.AtPrime q) X.functionField,
      ← IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk x) X.functionField]
  exact (TauCeti.Ring.ordFrac_map_of_ringEquiv e.toRingEquiv (RingHom.id X.functionField)
    (fun s ↦ (congr($hcomm s)).symm) g).symm

private noncomputable def fiberEquivMaxSpec {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    (f : W ⟶ V) [Surjective f] {U : V.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (hU' : IsAffineOpen (f ⁻¹ᵁ U))
    [Algebra Γ(V, U) Γ(W, f ⁻¹ᵁ U)] (hAlg : algebraMap Γ(V, U) Γ(W, f ⁻¹ᵁ U) = (f.app U).hom)
    [Module.Finite Γ(V, U) Γ(W, f ⁻¹ᵁ U)] {y : V} (hyU : y ∈ U)
    [Ring.KrullDimLE 1 (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal)]
    (hRS_inj : Function.Injective (algebraMap Γ(V, U) Γ(W, f ⁻¹ᵁ U)))
    (hSub_le : Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U)
      (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl ≤ nonZeroDivisors Γ(W, f ⁻¹ᵁ U))
    (hq_ne_bot : (hU.primeIdealOf ⟨y, hyU⟩).asIdeal ≠ ⊥) :
    Equiv (f ⁻¹' {y}) {m : Ideal (Localization (Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U)
      (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl)) | m.IsMaximal} :=
  let q := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  let A := Localization.AtPrime q
  let B := Localization (Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U) q.primeCompl)
  have : IsDomain B := IsLocalization.isDomain_localization hSub_le
  let _ : Algebra A B := localizationAlgebra q.primeCompl Γ(W, f ⁻¹ᵁ U)
  have : IsScalarTower Γ(V, U) A B := isScalarTower_localizationAlgebra q.primeCompl Γ(W, f ⁻¹ᵁ U)
  have : Module.Finite A B := Module.Finite.of_isLocalization Γ(V, U) Γ(W, f ⁻¹ᵁ U) q.primeCompl
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr
    ((TauCeti.ringKrullDim_le_of_isIntegral (R := A) (S := B)).trans
      (Ring.krullDimLE_iff.mp inferInstance))
  have hxU'_mem (x : f ⁻¹' {y}) : x.1 ∈ f ⁻¹ᵁ U := by change f x.1 ∈ U; rw [x.2]; exact hyU
  have hp_comap_eq (x : f ⁻¹' {y}) :
      (hU'.primeIdealOf ⟨x.1, hxU'_mem x⟩).asIdeal.comap
        (algebraMap Γ(V, U) Γ(W, f ⁻¹ᵁ U)) = q := by
    have hqfx : hU.primeIdealOf ⟨f x.1, hxU'_mem x⟩ = hU.primeIdealOf ⟨y, hyU⟩ :=
      congrArg hU.primeIdealOf (Subtype.ext x.2)
    have hc := congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U hU (f ⁻¹ᵁ U) hU' le_rfl (hxU'_mem x))
    rwa [hqfx, ← f.app_eq_appLE, ← hAlg] at hc
  let toMaxSpec : f ⁻¹' {y} → {m : Ideal B | m.IsMaximal} := fun x ↦
    let p := (hU'.primeIdealOf ⟨x.1, hxU'_mem x⟩).asIdeal
    have hp_prime : p.IsPrime := (hU'.primeIdealOf ⟨x.1, hxU'_mem x⟩).isPrime
    have : p.LiesOver q := ⟨(hp_comap_eq x).symm⟩
    have hp_disj := Ideal.disjoint_primeCompl_of_liesOver p q
    have : (p.map (algebraMap Γ(W, f ⁻¹ᵁ U) B)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint _ B p hp_prime hp_disj
    ⟨p.map (algebraMap Γ(W, f ⁻¹ᵁ U) B),
      Ideal.isMaximal_of_isPrime_of_ne_bot _ fun hbot ↦ hq_ne_bot <| by
        have hp_under := IsLocalization.under_map_of_isPrime_disjoint _ B hp_prime hp_disj
        rw [hbot, Ideal.under_def,
          Ideal.comap_bot_of_injective _ (IsLocalization.injective B hSub_le)] at hp_under
        have hp_bot : (hU'.primeIdealOf ⟨x.1, hxU'_mem x⟩).asIdeal = ⊥ := hp_under.symm
        exact (hp_comap_eq x).symm.trans (hp_bot ▸ Ideal.comap_bot_of_injective _ hRS_inj)⟩
  let fromMaxSpec : {m : Ideal B | m.IsMaximal} → f ⁻¹' {y} := fun m ↦
    have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
    let p : PrimeSpectrum Γ(W, f ⁻¹ᵁ U) :=
      ⟨m.1.comap (algebraMap Γ(W, f ⁻¹ᵁ U) B), m.1.comap_isPrime _⟩
    have hp_comap : PrimeSpectrum.comap (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom p =
        hU.primeIdealOf ⟨y, hyU⟩ := by
      ext1
      rw [← f.app_eq_appLE, ← hAlg]
      change (m.1.comap (algebraMap Γ(W, f ⁻¹ᵁ U) B)).comap
        (algebraMap Γ(V, U) Γ(W, f ⁻¹ᵁ U)) = q
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq Γ(V, U) Γ(W, f ⁻¹ᵁ U) B,
        IsScalarTower.algebraMap_eq Γ(V, U) A B, ← Ideal.comap_comap,
        Algebra.comap_eq_maximalIdeal_of_isMaximal (A := A) m.1]
      exact Localization.AtPrime.under_maximalIdeal
    ⟨hU'.fromSpec (p : Spec Γ(W, f ⁻¹ᵁ U)), by
      have hm_eq := congrArg (fun g : Spec Γ(W, f ⁻¹ᵁ U) ⟶ V ↦ g.base (p : Spec Γ(W, f ⁻¹ᵁ U)))
        (IsAffineOpen.SpecMap_appLE_fromSpec f hU hU' le_rfl).symm
      dsimp only at hm_eq
      change f (hU'.fromSpec (p : Spec Γ(W, f ⁻¹ᵁ U))) =
        hU.fromSpec (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl) (p : Spec Γ(W, f ⁻¹ᵁ U))) at hm_eq
      exact hm_eq.trans ((congrArg hU.fromSpec hp_comap).trans
        (hU.fromSpec_primeIdealOf ⟨y, hyU⟩))⟩
  { toFun := toMaxSpec
    invFun := fromMaxSpec
    left_inv := fun x ↦ Subtype.ext <| by
      let p := (hU'.primeIdealOf ⟨x.1, hxU'_mem x⟩).asIdeal
      have hp_prime : p.IsPrime := (hU'.primeIdealOf ⟨x.1, hxU'_mem x⟩).isPrime
      have : p.LiesOver q := ⟨(hp_comap_eq x).symm⟩
      have hp_under :
          (p.map (algebraMap Γ(W, f ⁻¹ᵁ U) B)).comap (algebraMap Γ(W, f ⁻¹ᵁ U) B) = p :=
        IsLocalization.under_map_of_isPrime_disjoint _ B hp_prime
          (Ideal.disjoint_primeCompl_of_liesOver p q)
      have hp_spec :
          (⟨(p.map (algebraMap Γ(W, f ⁻¹ᵁ U) B)).comap (algebraMap Γ(W, f ⁻¹ᵁ U) B),
            ((toMaxSpec x).2.isPrime).comap _⟩ : PrimeSpectrum Γ(W, f ⁻¹ᵁ U)) =
          hU'.primeIdealOf ⟨x.1, hxU'_mem x⟩ := PrimeSpectrum.ext hp_under
      change hU'.fromSpec _ = x.1
      rw [hp_spec, hU'.fromSpec_primeIdealOf]
    right_inv := fun m ↦ Subtype.ext <| by
      have : m.1.IsPrime := m.2.isPrime
      let p : PrimeSpectrum Γ(W, f ⁻¹ᵁ U) :=
        ⟨m.1.comap (algebraMap Γ(W, f ⁻¹ᵁ U) B), m.1.comap_isPrime _⟩
      have hxp : hU'.primeIdealOf ⟨(fromMaxSpec m).1, hxU'_mem (fromMaxSpec m)⟩ = p := by
        have h1 : (⟨(fromMaxSpec m).1, hxU'_mem (fromMaxSpec m)⟩ : ↥(f ⁻¹ᵁ U)) =
            hU'.isoSpec.inv (p : Spec Γ(W, f ⁻¹ᵁ U)) := Subtype.ext rfl
        rw [h1]; exact Scheme.inv_hom_apply hU'.isoSpec (p : Spec Γ(W, f ⁻¹ᵁ U))
      change (hU'.primeIdealOf _).asIdeal.map (algebraMap Γ(W, f ⁻¹ᵁ U) B) = m.1
      rw [hxp]
      exact IsLocalization.map_under
        (Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U) q.primeCompl) B m.1 }

private lemma residueDegree_eq_finrank_of_affine {W V : Scheme.{u}} (f : W ⟶ V)
    {U : V.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen (f ⁻¹ᵁ U)) {y : V} (hyU : y ∈ U)
    {x : W} (hxy : f x = y) (hxU' : x ∈ f ⁻¹ᵁ U) (hfxU : f x ∈ U)
    [Algebra Γ(V, U) Γ(W, f ⁻¹ᵁ U)] (hAlgRS : algebraMap Γ(V, U) Γ(W, f ⁻¹ᵁ U) = (f.app U).hom)
    {B : Type u} [CommRing B] [Algebra Γ(V, U) B] [Algebra Γ(W, f ⁻¹ᵁ U) B]
    [Algebra (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) B]
    [Module.Finite (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) B]
    [IsScalarTower Γ(V, U) Γ(W, f ⁻¹ᵁ U) B]
    [IsScalarTower Γ(V, U) (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) B]
    [IsLocalization (Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U)
      (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl) B]
    (m : Ideal B) [m.IsMaximal]
    (hp_comap : (hU'.primeIdealOf ⟨x, hxU'⟩).asIdeal = m.comap (algebraMap Γ(W, f ⁻¹ᵁ U) B)) :
    f.residueDegree x =
      Module.finrank
        (IsLocalRing.ResidueField (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal))
        m.ResidueField := by
  let q := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  let A := Localization.AtPrime q
  set p := (hU'.primeIdealOf ⟨x, hxU'⟩).asIdeal
  have hp_compl : p.primeCompl = (m.comap (algebraMap Γ(W, f ⁻¹ᵁ U) B)).primeCompl := by
    ext s; simp [hp_comap]
  have hloc_mp : IsLocalization p.primeCompl (Localization.AtPrime m) := by
    rw [hp_compl]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U) q.primeCompl) (Localization.AtPrime m) m
  let _ := W.presheaf.algebra_section_stalk ⟨x, hxU'⟩
  have := hU'.isLocalization_stalk ⟨x, hxU'⟩
  let eBm_alg : W.presheaf.stalk x ≃ₐ[Γ(W, f ⁻¹ᵁ U)] Localization.AtPrime m :=
    IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk x) (Localization.AtPrime m)
  let _ := V.presheaf.algebra_section_stalk ⟨f x, hfxU⟩
  have hq_compl : q.primeCompl = (hU.primeIdealOf ⟨f x, hfxU⟩).asIdeal.primeCompl := by
    have hqfx : (hU.primeIdealOf ⟨f x, hfxU⟩).asIdeal = q :=
      congrArg PrimeSpectrum.asIdeal (congrArg hU.primeIdealOf (Subtype.ext hxy))
    ext s; simp [hqfx]
  have hloc_Vfx : IsLocalization q.primeCompl (V.presheaf.stalk (f x)) := by
    rw [hq_compl]; exact hU.isLocalization_stalk ⟨f x, hfxU⟩
  let eA_alg : V.presheaf.stalk (f x) ≃ₐ[Γ(V, U)] A :=
    IsLocalization.algEquiv q.primeCompl (V.presheaf.stalk (f x)) A
  have hcomm_stalk : (algebraMap A (Localization.AtPrime m)).comp eA_alg.toRingEquiv.toRingHom =
      eBm_alg.toRingEquiv.toRingHom.comp (f.stalkMap x).hom := by
    apply IsLocalization.ringHom_ext q.primeCompl; ext r₀
    change algebraMap A (Localization.AtPrime m)
        (eA_alg (algebraMap Γ(V, U) (V.presheaf.stalk (f x)) r₀)) =
      eBm_alg ((f.stalkMap x) (V.presheaf.germ U (f x) hfxU r₀))
    rw [AlgEquiv.commutes eA_alg r₀,
      IsScalarTower.algebraMap_apply A B (Localization.AtPrime m),
      ← IsScalarTower.algebraMap_apply Γ(V, U) A B,
      IsScalarTower.algebraMap_apply Γ(V, U) Γ(W, f ⁻¹ᵁ U) B,
      ← IsScalarTower.algebraMap_apply Γ(W, f ⁻¹ᵁ U) B (Localization.AtPrime m),
      hAlgRS, Scheme.Hom.germ_stalkMap_apply f U x hxU' r₀]
    exact (AlgEquiv.commutes eBm_alg ((f.app U).hom r₀)).symm
  let _ : Algebra (V.residueField (f x)) (W.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  rw [Scheme.Hom.residueDegree]
  refine Algebra.finrank_eq_of_equiv_equiv
    (IsLocalRing.ResidueField.mapEquiv eA_alg.toRingEquiv)
    (IsLocalRing.ResidueField.mapEquiv eBm_alg.toRingEquiv) (RingHom.ext fun κv ↦ ?_)
  obtain ⟨sv, rfl⟩ := IsLocalRing.residue_surjective κv
  change IsLocalRing.ResidueField.map (algebraMap A (Localization.AtPrime m))
      ((IsLocalRing.ResidueField.mapEquiv eA_alg.toRingEquiv) (IsLocalRing.residue _ sv)) =
    (IsLocalRing.ResidueField.mapEquiv eBm_alg.toRingEquiv)
      (IsLocalRing.ResidueField.map (f.stalkMap x).hom (IsLocalRing.residue _ sv))
  rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.mapEquiv_apply,
    IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.map_residue]
  exact congrArg (IsLocalRing.residue _) (congr($hcomm_stalk sv))

private lemma ord_eq_ordFracAdd_localizationAtPrime_maximal {W : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] {U' : W.Opens} [Nonempty U'] (hU' : IsAffineOpen U') {x : W}
    (hxU' : x ∈ U') (hx_coht : coheight x = 1) [IsFractionRing Γ(W, U') W.functionField]
    {M : Submonoid Γ(W, U')} {B : Type u} [CommRing B] [IsDomain B]
    [Algebra Γ(W, U') B] [IsLocalization M B] [Algebra B W.functionField]
    [IsFractionRing B W.functionField] [IsScalarTower Γ(W, U') B W.functionField]
    (m : Ideal B) [m.IsMaximal] [IsNoetherianRing (Localization.AtPrime m)]
    [Ring.KrullDimLE 1 (Localization.AtPrime m)]
    (hp_comap : (hU'.primeIdealOf ⟨x, hxU'⟩).asIdeal = m.comap (algebraMap Γ(W, U') B))
    (g : W.functionField) :
    W.ord g x = Ring.ordFracAdd (Localization.AtPrime m) g := by
  have : IsNoetherianRing Γ(W, U') := IsLocallyNoetherian.component_noetherian ⟨U', hU'⟩
  set p := (hU'.primeIdealOf ⟨x, hxU'⟩).asIdeal
  have hp_compl : p.primeCompl = (m.comap (algebraMap Γ(W, U') B)).primeCompl := by
    ext s; simp [hp_comap]
  have hloc_mp : IsLocalization p.primeCompl (Localization.AtPrime m) := by
    rw [hp_compl]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      M (Localization.AtPrime m) m
  let e_p_m : Localization.AtPrime p ≃ₐ[Γ(W, U')] Localization.AtPrime m :=
    IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (Localization.AtPrime m)
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  have : Ring.KrullDimLE 1 (Localization.AtPrime p) := by
    rw [Ring.krullDimLE_iff, RingEquiv.ringKrullDim e_p_m.toRingEquiv]
    exact Ring.krullDimLE_iff.mp inferInstance
  rw [ord_eq_ordFracAdd_of_isAffineOpen hU' hxU' hx_coht g,
    Ring.ordFracAdd_def, Ring.ordFracAdd_def]
  congr 2
  have hcommW : (algebraMap (Localization.AtPrime m) W.functionField).comp
      e_p_m.toRingEquiv.toRingHom =
      algebraMap (Localization.AtPrime p) W.functionField := by
    apply IsLocalization.ringHom_ext p.primeCompl; ext s₀
    change algebraMap (Localization.AtPrime m) W.functionField
        (e_p_m (algebraMap Γ(W, U') (Localization.AtPrime p) s₀)) =
      algebraMap (Localization.AtPrime p) W.functionField
        (algebraMap Γ(W, U') (Localization.AtPrime p) s₀)
    rw [AlgEquiv.commutes e_p_m s₀]
    change algebraMap (Localization.AtPrime m) W.functionField
        (algebraMap B (Localization.AtPrime m) (algebraMap Γ(W, U') B s₀)) = _
    rw [← IsScalarTower.algebraMap_apply B (Localization.AtPrime m) W.functionField,
      ← IsScalarTower.algebraMap_apply Γ(W, U') B W.functionField,
      ← IsScalarTower.algebraMap_apply Γ(W, U') (Localization.AtPrime p) W.functionField]
  exact (TauCeti.Ring.ordFrac_map_of_ringEquiv e_p_m.toRingEquiv
    (RingHom.id W.functionField) (fun s ↦ (congr($hcommW s)).symm) g).symm

private lemma ordFracAdd_norm_localization_bridge {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    (f : W ⟶ V) [IsFinite f] [Surjective f]
    {U : V.Opens} [Nonempty U] (hU : IsAffineOpen U)
    [IsFractionRing Γ(V, U) V.functionField]
    [Algebra Γ(V, U) Γ(W, f ⁻¹ᵁ U)] (hAlg : algebraMap Γ(V, U) Γ(W, f ⁻¹ᵁ U) = (f.app U).hom)
    {y : V} (hyU : y ∈ U)
    (hdimA : ringKrullDim (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) = 1)
    [IsNoetherianRing (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal)]
    [Ring.KrullDimLE 1 (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal)]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra Γ(W, f ⁻¹ᵁ U) B]
    [Algebra B W.functionField] [IsFractionRing B W.functionField]
    [IsScalarTower Γ(W, f ⁻¹ᵁ U) B W.functionField]
    [Algebra (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) B]
    [Algebra Γ(V, U) B] [IsScalarTower Γ(V, U) Γ(W, f ⁻¹ᵁ U) B]
    [IsScalarTower Γ(V, U) (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) B]
    [Module.Finite (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) B]
    (hAB_inj : Function.Injective
      (algebraMap (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) B))
    (r : W.functionFieldˣ) :
    let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
    Ring.ordFracAdd (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal)
        (Algebra.norm V.functionField (r : W.functionField)) =
      ∑ᶠ m : {m : Ideal B | m.IsMaximal},
        (have : m.1.IsMaximal := m.2
        have : m.1.IsPrime := m.2.isPrime
        have : IsNoetherianRing (Localization.AtPrime m.1) :=
          (Algebra.ringKrullDim_localizationAtPrime_eq_one hdimA hAB_inj m.1).1
        have : Ring.KrullDimLE 1 (Localization.AtPrime m.1) :=
          (Algebra.ringKrullDim_localizationAtPrime_eq_one hdimA hAB_inj m.1).2.1
        (Module.finrank
          (IsLocalRing.ResidueField (Localization.AtPrime (hU.primeIdealOf ⟨y, hyU⟩).asIdeal))
          m.1.ResidueField : ℤ) *
          Ring.ordFracAdd (Localization.AtPrime m.1) (r : W.functionField)) := by
  let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
  have : FiniteDimensional V.functionField W.functionField := f.finiteDimensional_functionField
  set q := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  set A := Localization.AtPrime q
  let _ : Algebra Γ(V, U) W.functionField :=
    ((W.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (algebraMap Γ(V, U) Γ(W, f ⁻¹ᵁ U))).toAlgebra
  have : IsScalarTower Γ(V, U) Γ(W, f ⁻¹ᵁ U) W.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(V, U) V.functionField W.functionField := .of_algebraMap_eq fun a ↦ by
    change (W.germToFunctionField (f ⁻¹ᵁ U)).hom (algebraMap Γ(V, U) Γ(W, f ⁻¹ᵁ U) a) = _
    rw [hAlg]
    exact congr($(f.germToFunctionField_functionFieldMap U).hom a).symm
  let _ : Algebra A W.functionField :=
    ((algebraMap V.functionField W.functionField).comp (algebraMap A V.functionField)).toAlgebra
  have : IsScalarTower A V.functionField W.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(V, U) A W.functionField := .of_algebraMap_eq fun r₀ ↦ by
    rw [IsScalarTower.algebraMap_apply Γ(V, U) V.functionField W.functionField,
      IsScalarTower.algebraMap_apply Γ(V, U) A V.functionField,
      ← IsScalarTower.algebraMap_apply A V.functionField W.functionField]
  have : IsScalarTower A B W.functionField := by
    refine IsScalarTower.of_algebraMap_eq fun z ↦ ?_
    obtain ⟨r₀, s₀, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
    have hs₀_unit : IsUnit (algebraMap Γ(V, U) W.functionField s₀) := by
      rw [IsScalarTower.algebraMap_apply Γ(V, U) V.functionField W.functionField]
      exact (IsLocalization.map_units V.functionField
        ⟨s₀.1, q.primeCompl_le_nonZeroDivisors s₀.2⟩).map _
    apply hs₀_unit.mul_right_injective
    calc algebraMap Γ(V, U) W.functionField s₀ *
          algebraMap A W.functionField (IsLocalization.mk' A r₀ s₀)
        = algebraMap Γ(V, U) W.functionField r₀ := by
            rw [IsScalarTower.algebraMap_apply Γ(V, U) A W.functionField, ← map_mul,
              IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left,
              ← IsScalarTower.algebraMap_apply Γ(V, U) A W.functionField]
      _ = algebraMap B W.functionField
            (algebraMap A B (algebraMap Γ(V, U) A s₀ * IsLocalization.mk' A r₀ s₀)) := by
            rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left,
              ← IsScalarTower.algebraMap_apply Γ(V, U) A B,
              IsScalarTower.algebraMap_apply Γ(V, U) Γ(W, f ⁻¹ᵁ U) B,
              ← IsScalarTower.algebraMap_apply Γ(W, f ⁻¹ᵁ U) B W.functionField,
              ← IsScalarTower.algebraMap_apply Γ(V, U) Γ(W, f ⁻¹ᵁ U) W.functionField]
      _ = algebraMap Γ(V, U) W.functionField s₀ *
            algebraMap B W.functionField (algebraMap A B (IsLocalization.mk' A r₀ s₀)) := by
            rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply Γ(V, U) A B,
              IsScalarTower.algebraMap_apply Γ(V, U) Γ(W, f ⁻¹ᵁ U) B,
              ← IsScalarTower.algebraMap_apply Γ(W, f ⁻¹ᵁ U) B W.functionField,
              ← IsScalarTower.algebraMap_apply Γ(V, U) Γ(W, f ⁻¹ᵁ U) W.functionField]
  exact Algebra.ordFracAdd_norm_eq_finsum_of_ringKrullDim_eq_one
    V.functionField W.functionField hdimA hAB_inj r

private lemma ordFracAdd_norm_affine_fiber (k : Type u) [Field k]
    {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    [IsLocallyNoetherian W] [IsLocallyNoetherian V]
    [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (f : W ⟶ V) [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f] [Surjective f]
    {y : V} (hy : coheight y = 1) {U : V.Opens} (hU : IsAffineOpen U) (hyU : y ∈ U)
    (r : W.functionFieldˣ) :
    ∑ᶠ x ∈ f ⁻¹' {y},
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div r x * (f.residueDegree x : ℤ) =
    V.ord (f.functionFieldNorm r : V.functionField) y := by
  classical
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have hU' : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have : IsNoetherianRing Γ(V, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := functionField_isFractionRing_of_isAffineOpen V U hU
  have := functionField_isFractionRing_of_isAffineOpen W (f ⁻¹ᵁ U) hU'
  let _ : Algebra Γ(V, U) Γ(W, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(V, U) Γ(W, f ⁻¹ᵁ U) := f.finite_app U hU
  have hRS_inj : Function.Injective (algebraMap Γ(V, U) Γ(W, f ⁻¹ᵁ U)) := by
    change Function.Injective (f.app U)
    rw [f.app_eq_appLE]; exact f.appLE_injective_of_isDominant U (f ⁻¹ᵁ U) le_rfl
  let q := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  let A := Localization.AtPrime q
  let B := Localization (Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U) q.primeCompl)
  have hdimA : ringKrullDim A = 1 := by
    let _ := V.presheaf.algebra_section_stalk ⟨y, hyU⟩
    have := hU.isLocalization_stalk ⟨y, hyU⟩
    let e := IsLocalization.algEquiv q.primeCompl (V.presheaf.stalk y) A
    rw [← RingEquiv.ringKrullDim e.toRingEquiv,
      AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, hy]; rfl
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing q.primeCompl A inferInstance
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hdimA.le
  have hSub_le : Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U) q.primeCompl ≤
      nonZeroDivisors Γ(W, f ⁻¹ᵁ U) := by
    rintro _ ⟨r₀, hr₀, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      hr₀ (((map_eq_zero_iff _ hRS_inj).mp h0) ▸ q.zero_mem)
  have : IsDomain B := IsLocalization.isDomain_localization hSub_le
  let _ : Algebra B W.functionField :=
    IsLocalization.localizationAlgebraOfSubmonoidLe B W.functionField _
      (nonZeroDivisors Γ(W, f ⁻¹ᵁ U)) hSub_le
  have : IsScalarTower Γ(W, f ⁻¹ᵁ U) B W.functionField :=
    IsLocalization.localization_isScalarTower_of_submonoid_le B W.functionField _
      (nonZeroDivisors Γ(W, f ⁻¹ᵁ U)) hSub_le
  have : IsFractionRing B W.functionField :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U) q.primeCompl) B W.functionField
  let _ : Algebra A B := localizationAlgebra q.primeCompl Γ(W, f ⁻¹ᵁ U)
  have : IsScalarTower Γ(V, U) A B := isScalarTower_localizationAlgebra q.primeCompl Γ(W, f ⁻¹ᵁ U)
  have : Module.Finite A B := Module.Finite.of_isLocalization Γ(V, U) Γ(W, f ⁻¹ᵁ U) q.primeCompl
  have hAB_inj : Function.Injective (algebraMap A B) :=
    localizationAlgebra_injective A B hRS_inj
  have hord_norm := ordFracAdd_norm_localization_bridge f hU rfl hyU hdimA (B := B) hAB_inj r
  let _ : Algebra V.functionField W.functionField := f.functionFieldMap.hom.toAlgebra
  have hRHS : V.ord (f.functionFieldNorm r : V.functionField) y =
      Ring.ordFracAdd A (Algebra.norm V.functionField (r : W.functionField)) := by
    rw [coe_functionFieldNorm]
    exact ord_eq_ordFracAdd_of_isAffineOpen hU hyU hy _
  have hq_ne_bot : q ≠ ⊥ := fun hbot ↦ by
    have hht := IsLocalization.AtPrime.ringKrullDim_eq_height q A
    rw [hdimA, hbot, Ideal.height_bot (R := Γ(V, U))] at hht; norm_num at hht
  let hbij := fiberEquivMaxSpec f hU hU' rfl hyU hRS_inj hSub_le hq_ne_bot
  let instFinMax : Fintype {m : Ideal B | m.IsMaximal} :=
    (Algebra.finite_isMaximal_of_ringKrullDim_eq_one hdimA hAB_inj).fintype
  let instFinFib : Fintype (f ⁻¹' {y}) := Fintype.ofEquiv _ hbij.symm
  have hfib_fin : (f ⁻¹' {y}).Finite := Set.toFinite (f ⁻¹' {y})
  let termMax : {m : Ideal B | m.IsMaximal} → ℤ := fun m ↦
    have : m.1.IsMaximal := m.2
    have : m.1.IsPrime := m.2.isPrime
    have : IsNoetherianRing (Localization.AtPrime m.1) :=
      (Algebra.ringKrullDim_localizationAtPrime_eq_one hdimA hAB_inj m.1).1
    have : Ring.KrullDimLE 1 (Localization.AtPrime m.1) :=
      (Algebra.ringKrullDim_localizationAtPrime_eq_one hdimA hAB_inj m.1).2.1
    (Module.finrank (IsLocalRing.ResidueField A) m.1.ResidueField : ℤ) *
      Ring.ordFracAdd (Localization.AtPrime m.1) (r : W.functionField)
  have hLHS_eq :
      (∑ᶠ x ∈ f ⁻¹' {y},
        TauCeti.AlgebraicGeometry.AlgebraicCycle.div r x * (f.residueDegree x : ℤ)) =
      ∑ x : f ⁻¹' {y},
        TauCeti.AlgebraicGeometry.AlgebraicCycle.div r x.1 * (f.residueDegree x.1 : ℤ) :=
    (finsum_mem_eq_finite_toFinset_sum _ hfib_fin).trans
      (Finset.sum_bij (fun x hx ↦ ⟨x, hfib_fin.mem_toFinset.mp hx⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x _ ↦ ⟨x.1, hfib_fin.mem_toFinset.mpr x.2, rfl⟩) (fun _ _ ↦ rfl))
  have hRHS_eq : V.ord (f.functionFieldNorm r : V.functionField) y =
      ∑ x : f ⁻¹' {y}, termMax (hbij x) :=
    hRHS.trans (hord_norm.trans
      ((finsum_eq_sum_of_fintype termMax).trans (Equiv.sum_comp hbij termMax).symm))
  refine hLHS_eq.trans (Eq.trans ?_ hRHS_eq.symm)
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hxU' : x.1 ∈ f ⁻¹ᵁ U := by change f x.1 ∈ U; rw [x.2]; exact hyU
  have hp_comap_q :
      (hU'.primeIdealOf ⟨x.1, hxU'⟩).asIdeal.comap (algebraMap Γ(V, U) Γ(W, f ⁻¹ᵁ U)) = q := by
    have hqfx : hU.primeIdealOf ⟨f x.1, hxU'⟩ = hU.primeIdealOf ⟨y, hyU⟩ :=
      congrArg hU.primeIdealOf (Subtype.ext x.2)
    have hc := congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U hU (f ⁻¹ᵁ U) hU' le_rfl hxU')
    rwa [hqfx, ← f.app_eq_appLE] at hc
  have : (hU'.primeIdealOf ⟨x.1, hxU'⟩).asIdeal.LiesOver q := ⟨hp_comap_q.symm⟩
  let m : Ideal B := (hbij x).1
  have : m.IsMaximal := (hbij x).2; have : m.IsPrime := (hbij x).2.isPrime
  have := (Algebra.ringKrullDim_localizationAtPrime_eq_one hdimA hAB_inj m).1
  have := (Algebra.ringKrullDim_localizationAtPrime_eq_one hdimA hAB_inj m).2.1
  have hp_comap : (hU'.primeIdealOf ⟨x.1, hxU'⟩).asIdeal =
      m.comap (algebraMap Γ(W, f ⁻¹ᵁ U) B) :=
    (IsLocalization.under_map_of_isPrime_disjoint
      (Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U) q.primeCompl) B
      (hU'.primeIdealOf ⟨x.1, hxU'⟩).isPrime
      (Ideal.disjoint_primeCompl_of_liesOver _ q)).symm
  have hx_coht : coheight x.1 = 1 := by
    rw [coheight_eq_of_isFinite_of_surjective k f x.1, x.2]; exact hy
  have hord_x : W.ord (r : W.functionField) x.1 =
      Ring.ordFracAdd (Localization.AtPrime m) (r : W.functionField) :=
    ord_eq_ordFracAdd_localizationAtPrime_maximal hU' hxU' hx_coht
      (M := Algebra.algebraMapSubmonoid Γ(W, f ⁻¹ᵁ U) q.primeCompl) (B := B) m hp_comap
      (r : W.functionField)
  have hdeg_x :
      f.residueDegree x.1 = Module.finrank (IsLocalRing.ResidueField A) m.ResidueField :=
    residueDegree_eq_finrank_of_affine f hU hU' hyU x.2 hxU' hxU' rfl (B := B) m hp_comap
  exact (congrArg (· * (f.residueDegree x.1 : ℤ))
    (TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply r x.1)).trans
    ((congrArg₂ (· * ·) hord_x (congrArg Nat.cast hdeg_x)).trans (mul_comm _ _))

/-- **Pushforward of principal cycles along finite surjective morphisms.** Let `k` be a field, let
`W` and `V` be integral schemes locally of finite type over `Spec k`, and let `f : W ⟶ V` be a
finite surjective morphism over `Spec k`. For every nonzero rational function `r ∈ K(W)ˣ`,
height-weighted pushforward of `div r` along `f` equals `div (f.functionFieldNorm r)`. -/
theorem map_height_div_eq_div_functionFieldNorm (k : Type u) [Field k]
    {W V : Scheme.{u}} [IsIntegral W] [IsIntegral V]
    [IsLocallyNoetherian W] [IsLocallyNoetherian V]
    [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (f : W ⟶ V) [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f] [Surjective f]
    (r : W.functionFieldˣ) :
    AlgebraicCycle.map f height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div (f.functionFieldNorm r) := by
  ext y
  rw [AlgebraicCycle.map_height_apply k, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
  by_cases hy : coheight y = 1
  · obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
    exact ordFracAdd_norm_affine_fiber k f hy hU hyU r
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hy]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hx_coht : coheight x ≠ 1 := by
      rw [coheight_eq_of_isFinite_of_surjective k f x, hx]; exact hy
    rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
      Scheme.ord_eq_zero_of_coheight_neq_one hx_coht, zero_mul]

end AlgebraicGeometry.Scheme.Hom

/-! ### 2. Finite Pushforward of Chow Groups and Curve Zero-Cycle Degree -/

namespace TauCeti.AlgebraicGeometry.Chow

section FinitePushforward

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}}
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (Z ↘ Spec (.of k))]

/-- Pushforward of `n`-cycles along a finite morphism `f : X ⟶ Y` over `Spec k` maps cycles
rationally equivalent to zero on `X` into cycles rationally equivalent to zero on `Y`. -/
theorem cyclesMap_mem_ratEquiv (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f]
    {n : ℤ} {α : cyclesOfDimension X n} (hα : α ∈ RatEquiv X n) :
    cyclesMap k f α ∈ RatEquiv Y n := by
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  let ξ (j : F.ι) : Y := f (F.i j (genericPoint (F.W j)))
  let Z_cl (j : F.ι) : Closeds Y := ⟨closure {ξ j}, isClosed_closure⟩
  let V (j : F.ι) : Scheme.{u} := (Scheme.IdealSheafData.vanishingIdeal (Z_cl j)).subscheme
  let i' (j : F.ι) : V j ⟶ Y := (Scheme.IdealSheafData.vanishingIdeal (Z_cl j)).subschemeι
  have _ (j : F.ι) : IsLocallyNoetherian (V j) := LocallyOfFiniteType.isLocallyNoetherian (i' j)
  let _ (j : F.ι) : Scheme.Over (F.W j) (Spec (.of k)) := ⟨F.i j ≫ (X ↘ Spec (.of k))⟩
  have _ (j : F.ι) : Scheme.Hom.IsOver (F.i j) (Spec (.of k)) := ⟨rfl⟩
  have _ (j : F.ι) : LocallyOfFiniteType ((F.W j) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (F.i j ≫ (X ↘ Spec (.of k))))
  let _ (j : F.ι) : Scheme.Over (V j) (Spec (.of k)) := ⟨i' j ≫ (Y ↘ Spec (.of k))⟩
  have _ (j : F.ι) : Scheme.Hom.IsOver (i' j) (Spec (.of k)) := ⟨rfl⟩
  have _ (j : F.ι) : LocallyOfFiniteType ((V j) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (i' j ≫ (Y ↘ Spec (.of k))))
  have hrange_eq (j : F.ι) : Set.range (F.i j ≫ f) = closure {ξ j} := by
    have hclosed : IsClosed (Set.range (F.i j ≫ f)) := by
      have : IsFinite (F.i j ≫ f) := inferInstance
      exact (F.i j ≫ f).isClosedMap.isClosed_range
    refine subset_antisymm ?_ (hclosed.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨genericPoint (F.W j), rfl⟩))
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact ((genericPoint_specializes w).map (F.i j ≫ f).continuous).mem_closed
      isClosed_closure (subset_closure rfl)
  have hker (j : F.ι) : (i' j).ker ≤ (F.i j ≫ f).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (F.i j ≫ f)
      (by rw [hrange_eq]; exact Set.Subset.rfl)
  let g (j : F.ι) : F.W j ⟶ V j := IsClosedImmersion.lift (i' j) (F.i j ≫ f) (hker j)
  have hg_fac (j : F.ι) : g j ≫ i' j = F.i j ≫ f :=
    IsClosedImmersion.lift_fac (i' j) (F.i j ≫ f) (hker j)
  have _ (j : F.ι) : Scheme.Hom.IsOver (g j) (Spec (.of k)) :=
    ⟨by change g j ≫ (i' j ≫ (Y ↘ Spec (.of k))) = F.i j ≫ (X ↘ Spec (.of k))
        rw [← Category.assoc, hg_fac, Category.assoc, comp_over]⟩
  have _ (j : F.ι) : IsFinite (g j) := by
    have : IsFinite (g j ≫ i' j) := by rw [hg_fac]; infer_instance
    exact IsFinite.of_comp (g j) (i' j)
  have _ (j : F.ι) : Surjective (g j) := ⟨fun v ↦ by
    have hv : i' j v ∈ Set.range (F.i j ≫ f) := by
      rw [hrange_eq]
      have hmem : i' j v ∈ Set.range (i' j) := ⟨v, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, (i' j).isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hg_fac, hw])⟩⟩
  have hV_gen (j : F.ι) : genericPoint (V j) ∈ pointsOfDimension (V j) (n + 1) := by
    have hη : i' j (genericPoint (V j)) = ξ j :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton (ξ j)
    have hdeg : f.residueDegree (F.i j (genericPoint (F.W j))) ≠ 0 :=
      (f.residueDegree_ne_zero_iff _).mpr (f.finite_residueField _)
    rw [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height (i' j), hη,
      height_apply_eq_height_of_residueDegree_ne_zero k f hdeg,
      Scheme.Hom.height_apply_eq_height (F.i j), ← mem_pointsOfDimension]
    exact F.genericPoint_mem j
  have hlocFin : LocallyFinite fun j ↦ Set.range (i' j) := by
    have heq : (fun j ↦ Set.range (i' j)) = fun j ↦ f '' Set.range (F.i j) := by
      funext j
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk, ← hrange_eq]
      ext; simp
    rw [heq]
    exact F.locallyFinite.image_of_isClosedMap f.isClosedMap
      fun y ↦ (f.finite_preimage_singleton y).isCompact
  let F' : RatEquivFamily Y n :=
    { ι := F.ι
      W := V
      i := i'
      genericPoint_mem := hV_gen
      r := fun j ↦ (g j).functionFieldNorm (F.r j)
      locallyFinite := hlocFin }
  refine mem_ratEquiv_iff.mpr ⟨F', ?_⟩
  have hmap_sum := AlgebraicCycle.map_locallyFiniteSum f height height
    F.component F.locallyFinite_support_component
  have hF_eq : F.cycle =
      Function.locallyFinsupp.locallyFiniteSum F.component F.locallyFinite_support_component := by
    ext; simp
  rw [coe_cyclesMap, ← hF, hF_eq, hmap_sum]
  ext y
  rw [RatEquivFamily.cycle_apply, Function.locallyFinsupp.locallyFiniteSum_apply]
  refine finsum_congr fun j ↦ ?_
  have hmap_congr : ∀ (h₁ h₂ : F.W j ⟶ Y) [QuasiCompact h₁] [QuasiCompact h₂], h₁ = h₂ →
      AlgebraicCycle.map h₁ height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (F.r j)) =
      AlgebraicCycle.map h₂ height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (F.r j)) :=
    by rintro h _ _ _ rfl; rfl
  have hcomp : AlgebraicCycle.map f height height (F.component j) = F'.component j := by
    rw [RatEquivFamily.component_def, RatEquivFamily.component_def,
      ← AlgebraicCycle.map_height_comp k (F.i j) f, hmap_congr _ _ (hg_fac j).symm,
      AlgebraicCycle.map_height_comp k (g j) (i' j),
      Scheme.Hom.map_height_div_eq_div_functionFieldNorm k (g j) (F.r j)]
  exact congr($hcomp y).symm

namespace ChowGroup

/-- The finite pushforward homomorphism `f_* : CH_n(X) →+ CH_n(Y)` on Chow groups induced by a
finite morphism `f : X ⟶ Y` of schemes locally of finite type over `Spec k`. -/
@[expose] noncomputable def finitePushforward (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [IsFinite f] {n : ℤ} : ChowGroup X n →+ ChowGroup Y n :=
  lift (cycleClass.comp (cyclesMap k f)) fun _ hα ↦
    cycleClass_eq_zero_iff.mpr (cyclesMap_mem_ratEquiv k f hα)

/-- `ChowGroup.finitePushforward k f` descends `cycleClass.comp (cyclesMap k f)`. -/
theorem finitePushforward_def (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f]
    {n : ℤ} : finitePushforward k f (n := n) =
      lift (cycleClass.comp (cyclesMap k f))
        (fun _ hα ↦ cycleClass_eq_zero_iff.mpr (cyclesMap_mem_ratEquiv k f hα)) := rfl

/-- Finite Chow pushforward sends the Chow class of `α` to the Chow class of `cyclesMap k f α`. -/
@[simp]
theorem finitePushforward_cycleClass (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f]
    {n : ℤ} (α : cyclesOfDimension X n) :
    finitePushforward k f (cycleClass α) = cycleClass (cyclesMap k f α) :=
  lift_cycleClass _ _ α

/-- Finite Chow pushforward along the identity morphism `𝟙 X` is the identity on `CH_n(X)`. -/
@[simp]
theorem finitePushforward_id {n : ℤ} :
    finitePushforward k (𝟙 X) (n := n) = AddMonoidHom.id (ChowGroup X n) := by
  ext α; simp

/-- Functoriality `(g ∘ f)_* = g_* ∘ f_*` of finite Chow pushforward over `Spec k`. -/
theorem finitePushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Scheme.Hom.IsOver f (Spec (.of k))]
    [Scheme.Hom.IsOver g (Spec (.of k))] [IsFinite f] [IsFinite g] {n : ℤ} :
    finitePushforward k (f ≫ g) (n := n) =
      (finitePushforward k g).comp (finitePushforward k f) := by
  ext α; simp [cyclesMap_comp]

/-- When `i : X ⟶ Y` is a closed immersion over `Spec k`, `ChowGroup.finitePushforward k i`
coincides with the closed-immersion pushforward `ChowGroup.pushforward i`. -/
theorem finitePushforward_eq_pushforward (i : X ⟶ Y) [Scheme.Hom.IsOver i (Spec (.of k))]
    [IsClosedImmersion i] {n : ℤ} :
    finitePushforward k i (n := n) = pushforward i := by
  ext α; simp [cyclesMap_eq_cyclesPushforward]

end ChowGroup

end FinitePushforward

section CurveDegree

variable (k : Type u) [Field k] (X : Scheme.{u}) [IsNoetherian X] [IsIntegral X]
  [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]

/-- On a proper Noetherian integral curve `X` over `Spec k` whose codimension-one stalks are
discrete valuation rings and whose `H¹(X, 𝒪_X)` is finite-dimensional over `k`, every zero-cycle
rationally equivalent to zero has degree zero. -/
theorem cyclesDegree_eq_zero_of_mem_ratEquiv
    (hdim : topologicalKrullDim X = 1) {α : cyclesOfDimension X 0} (hα : α ∈ RatEquiv X 0) :
    cyclesDegree k X α = 0 := by
  classical
  have hdim1 : topologicalKrullDim X = (1 : ℕ) := by simpa using hdim
  have hcoht : ∀ y : X, coheight y ≤ 1 := fun y ↦ by
    have h := coheight_le_topologicalKrullDim y; rw [hdim] at h; exact_mod_cast h
  have hsub_eq : cyclesOfDimension X ((1 : ℕ) - 1) = cyclesOfDimension X 0 :=
    congrArg (cyclesOfDimension X) (by norm_num : ((1 : ℕ) - 1 : ℤ) = 0)
  let α' : cyclesOfDimension X ((1 : ℕ) - 1) := (AddEquiv.addSubgroupCongr hsub_eq).symm α
  have hα'_mem : α' ∈ RatEquiv X ((1 : ℕ) - 1) := by
    obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
    let F' : RatEquivFamily X ((1 : ℕ) - 1) :=
      { ι := F.ι, W := F.W, i := F.i, r := F.r, locallyFinite := F.locallyFinite
        genericPoint_mem := fun j ↦ by simpa using F.genericPoint_mem j }
    exact mem_ratEquiv_iff.mpr ⟨F', hF⟩
  have hcls : cycleClass α' = 0 := cycleClass_eq_zero_iff.mpr hα'_mem
  let D : SchemeWeilDivisor X := (weilDivisorEquivCyclesOfDimension k hdim1).symm α'
  have hD_cls : (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme X).divisorClass D = 0 :=
    by rw [← classGroupEquivChowGroup_symm_cycleClass k hdim1 α', hcls, map_zero]
  obtain ⟨g, hg⟩ :=
    (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme X).mem_principalSubgroup.mp
      ((TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass_eq_zero_iff _).mp hD_cls)
  have hcoe : (α : AlgebraicCycle X ℤ) = SchemeWeilDivisor.toAlgebraicCycle D := by
    have h1 : α' = weilDivisorEquivCyclesOfDimension k hdim1 D := by simp [D]
    change (α' : AlgebraicCycle X ℤ) = _
    rw [h1, coe_weilDivisorEquivCyclesOfDimension_apply]
  have hdeg_eq : cyclesDegree k X α = SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k)) D := by
    rw [cyclesDegree_apply, hcoe, SchemeWeilDivisor.relativeDegree_apply]
    have hsupp : (Function.support fun x : X ↦
        (X ↘ Spec (.of k)).residueDegree x • SchemeWeilDivisor.toAlgebraicCycle D x) ⊆
        D.support.image Subtype.val := by
      intro x hx
      rw [Function.mem_support] at hx
      have hDx : SchemeWeilDivisor.toAlgebraicCycle D x ≠ 0 := fun h0 ↦ hx (by rw [h0, smul_zero])
      have hx1 : coheight x = 1 := by
        by_contra hne
        exact hDx (SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one D x hne)
      rw [SchemeWeilDivisor.toAlgebraicCycle_apply D ⟨x, hx1⟩] at hDx
      exact Finset.mem_image.mpr
        ⟨(⟨x, hx1⟩ : CodimensionOnePoint X), Finsupp.mem_support_iff.mpr hDx, rfl⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp,
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.val_injective h), Finsupp.sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [SchemeWeilDivisor.toAlgebraicCycle_apply D y, nsmul_eq_mul, mul_comm]
  rw [hdeg_eq, ← hg]
  exact SchemeWeilDivisor.relativeDegree_principalDivisor k hcoht g

namespace ChowGroup

/-- The zero-cycle Chow degree homomorphism `deg_k : CH_0(X) →+ ℤ` on a proper Noetherian integral
curve `X` over `Spec k` whose codimension-one stalks are discrete valuation rings and whose
`H¹(X, 𝒪_X)` is finite-dimensional over `k`. -/
@[expose] noncomputable def curveDegree (hdim : topologicalKrullDim X = 1) : ChowGroup X 0 →+ ℤ :=
  lift (cyclesDegree k X) fun _ hα ↦ cyclesDegree_eq_zero_of_mem_ratEquiv k X hdim hα

/-- `ChowGroup.curveDegree k X hdim` descends `cyclesDegree k X` modulo `RatEquiv X 0`. -/
theorem curveDegree_def (hdim : topologicalKrullDim X = 1) : curveDegree k X hdim =
    lift (cyclesDegree k X) (fun _ hα ↦ cyclesDegree_eq_zero_of_mem_ratEquiv k X hdim hα) := rfl

/-- Evaluating `ChowGroup.curveDegree` on `cycleClass α` recovers `cyclesDegree k X α`. -/
@[simp]
theorem curveDegree_cycleClass (hdim : topologicalKrullDim X = 1) (α : cyclesOfDimension X 0) :
    curveDegree k X hdim (cycleClass α) = cyclesDegree k X α :=
  lift_cycleClass _ _ α

end ChowGroup

end CurveDegree

end TauCeti.AlgebraicGeometry.Chow

/-! ### 3. Finite Field Extension Witness -/

namespace AlgebraicGeometry

/-- For any finite field extension `L / k`, the induced morphism `Spec L ⟶ Spec k` is finite. -/
instance instIsFiniteSpecMapOfFiniteDimensional {k L : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]; infer_instance

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Chow.ChowGroup

/-- **Nontrivial degree-scaling witness on `Spec L ⟶ Spec k`.** For any finite field extension
`L / k` of positive degree `d = Module.finrank k L > 0`, both `CH_0(Spec L)` and `CH_0(Spec k)` are
nontrivial infinite cyclic groups identified with `ℤ` via `equivIntOfUnique`, and under those
identifications the finite Chow pushforward along `π_L = Spec (algebraMap k L)` is multiplication
by `d = [L : k] > 0` for every `m : ℤ`. -/
theorem equivIntOfUnique_finitePushforward_spec (k L : Type u) [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] :
    let π_L : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
    0 < Module.finrank k L ∧ Nontrivial (ChowGroup (Spec (.of L)) 0) ∧
      Nontrivial (ChowGroup (Spec (.of k)) 0) ∧ ∀ m : ℤ,
        equivIntOfUnique (Spec (.of k))
          (finitePushforward k π_L ((equivIntOfUnique (Spec (.of L))).symm m)) =
        (Module.finrank k L : ℤ) * m := by
  intro π_L
  refine ⟨Module.finrank_pos, (equivIntOfUnique (Spec (.of L))).toEquiv.nontrivial,
    (equivIntOfUnique (Spec (.of k))).toEquiv.nontrivial, fun m ↦ ?_⟩
  obtain ⟨α, hα⟩ := cycleClass_surjective ((equivIntOfUnique (Spec (.of L))).symm m)
  have hm_eq : (α : AlgebraicCycle (Spec (.of L)) ℤ) default = m := by
    have h := congrArg (equivIntOfUnique (Spec (.of L))) hα
    rwa [AddEquiv.apply_symm_apply, equivIntOfUnique_cycleClass] at h
  rw [← hα, finitePushforward_cycleClass, equivIntOfUnique_cycleClass, cyclesMap_apply]
  have hpre : π_L ⁻¹' {(default : Spec (.of k))} = {default} := by
    ext x; simp [Unique.eq_default x, Subsingleton.elim (π_L default) default]
  rw [hpre, finsum_mem_singleton, hm_eq]
  have hdeg : π_L.residueDegree default = Module.finrank k L := by
    rw [Scheme.Hom.residueDegree_eq_finrank π_L default]
    let e : ((Spec (.of L)).residueField default : Type u) ≃+* L :=
      (Scheme.Spec.residueFieldIsoOfField (default : Spec (.of L))).commRingCatIsoToRingEquiv
    let _ := Algebra.compHom ((Spec (.of L)).residueField default)
      (((Spec (.of L)).Γevaluation default).hom.comp
        ((Scheme.ΓSpecIso (.of k)).inv ≫ π_L.appTop).hom)
    refine (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl k) e.symm ?_).symm
    ext c
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.refl_apply, Algebra.compHom_algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    change (Scheme.Spec.residueFieldIsoOfField (default : Spec (.of L))).hom
      (((Scheme.ΓSpecIso (.of k)).inv ≫ π_L.appTop ≫
        (Spec (.of L)).Γevaluation default) c) = algebraMap k L c
    have h1 : (Scheme.ΓSpecIso (.of k)).inv ≫ π_L.appTop =
        CommRingCat.ofHom (algebraMap k L) ≫ (Scheme.ΓSpecIso (.of L)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k L))).symm
    have h2 : (Scheme.ΓSpecIso (.of L)).inv ≫ (Spec (.of L)).Γevaluation default =
        (Scheme.Spec.residueFieldIsoOfField (default : Spec (.of L))).inv := by
      simp [Scheme.Spec.residueFieldIsoOfField]
    rw [← Category.assoc, h1, Category.assoc, h2, ← CommRingCat.comp_apply, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [hdeg, mul_comm]

end TauCeti.AlgebraicGeometry.Chow.ChowGroup
