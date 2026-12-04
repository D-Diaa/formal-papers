module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
public import PaperLib.AlgebraicGeometry.AlgebraicCycle.NormOrder
public import PaperLib.AlgebraicGeometry.ChowGroup.Cycles
public import PaperLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import PaperLib.AlgebraicGeometry.ChowGroup.ProperPushforward
public import PaperLib.AlgebraicGeometry.ChowGroup.RationalEquivalence
public import PaperLib.AlgebraicGeometry.Chow.HigherChow.Excision
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DualNumber
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension

import PaperLib.AlgebraicGeometry.AlgebraicCycle.Localization
import PaperLib.AlgebraicGeometry.ChowGroup.ProperDivisorPushforward
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.LocallyFinsupp
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.RingTheory.Length

/-!
# Proper–Flat Base Change on Algebraic Cycles and Chow Groups (Fulton Prop. 1.7)

Artinian tensor-length base change, scheme-theoretic fiber multiplicity identification, the
fiberwise proper–flat base-change identity, and commutativity of proper pushforward and flat
pullback on cycle groups `Z_*(X)`, integral Chow groups `CH_*(X)`, and rational Chow groups
`CH_*(X)_ℚ` (Fulton, *Intersection Theory*, Proposition 1.7; Stacks Project, Tag `02RD`).

## Main declarations

- `IsLocalRing.length_tensorProduct_eq_finrank_mul_length`,
  `IsLocalRing.length_tensorProduct_eq_finsum_primeSpectrum`,
  `IsLocalRing.finrank_mul_length_eq_finsum_primeSpectrum`: Artinian tensor-length base change.
- `AlgebraicGeometry.Scheme.Hom`: `length_stalk_fiber_asFiber`,
  `geometricMultiplicity_fiber_asFiber`,
  `finsum_fiberMultiplicity_mul_residueDegree_of_isPullback`,
  `preimage_genericPoint_eq_singleton_of_dim_eq`,
  `finsum_fiberMultiplicity_mul_residueDegree_genericPoint_of_isPullback`:
  fiber multiplicity on scheme-theoretic fibers and the fiberwise base-change identity.
- `AlgebraicGeometry.Chow`: `cyclesFlatPullback_cyclesMap_of_isPullback`,
  `cyclesFlatPullbackLinear_comp_cyclesMapLinear_of_isPullback`:
  cycle-level proper–flat base change.
- `AlgebraicGeometry.Chow`: `flatPullback_properPushforward_of_isPullback`,
  `flatPullback_comp_properPushforward_of_isPullback`,
  `rationalFlatPullback_rationalProperPushforward_of_isPullback`,
  `rationalFlatPullback_comp_rationalProperPushforward_of_isPullback`,
  `flatPullback_pushforwardLinear_of_isPullback`,
  `openPullbackLinear_properPushforward_of_isPullback`,
  `openPullbackLinear_pushforwardLinear_of_isPullback`,
  `properPushforward_flatPullback_structureMorphism_of_isPullback`,
  `chowDegree_flatPullback_spec_field_extension`:
  Chow-level base change, closed/open specializations, and proper degree base change.
- `AlgebraicGeometry.Chow`: `flatPullback_properPushforward_projectiveLine_dualNumber_witness`,
  `flatPullback_properPushforward_projectiveLine_polynomial_witness`:
  non-degenerate witnesses on `ℙ¹_k` under ramified and positive-relative-dimension base change.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open PaperLib.AlgebraicGeometry.HigherChow
open scoped TensorProduct Polynomial

universe u

/-! ### 1. Artinian tensor-length base change -/

namespace IsLocalRing

section ArtinianTensorLength

variable (K L A : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [CommRing A] [Algebra K A]

/-- Base change of an `A`-module along a finite field extension `L / K` multiplies `A`-length by
`[L : K]`. -/
theorem length_tensorProduct_eq_finrank_mul_length :
    Module.length A (A ⊗[K] L) = (Module.finrank K L : ℕ∞) * Module.length A A := by
  let b := (Module.finBasis K L).baseChange A
  rw [b.equivFun.length_eq, Module.length_pi, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

variable [IsLocalRing A] [IsNoetherianRing A] [Ring.KrullDimLE 0 A]

omit [IsLocalRing A] in
private lemma isArtinianRing_tensorProduct_of_krullDimLE_zero :
    IsArtinianRing (A ⊗[K] L) := by
  have : IsArtinianRing A := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
  have : IsArtinian A (A ⊗[K] L) := isArtinian_of_fg_of_artinian'
  exact isArtinian_of_tower A ‹_›

/-- For a finite field extension `L / K` and an Artinian local `K`-algebra `A`, the `A`-length of
`A ⊗[K] L` decomposes over `Spec (A ⊗[K] L)` into residue degrees times local lengths. -/
theorem length_tensorProduct_eq_finsum_primeSpectrum :
    Module.length A (A ⊗[K] L) =
      ∑ᶠ m : PrimeSpectrum (A ⊗[K] L),
        (have : m.asIdeal.IsPrime := m.isPrime
        have : IsArtinianRing A := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
        have : IsArtinian A (A ⊗[K] L) := isArtinian_of_fg_of_artinian'
        have : IsArtinianRing (A ⊗[K] L) := isArtinian_of_tower A ‹_›
        have : m.asIdeal.IsMaximal :=
          Ring.krullDimLE_zero_iff.mp (isArtinianRing_iff_krullDimLE_zero.mp ‹_›)
            m.asIdeal m.isPrime
        have := Algebra.instIsLocalHomLocalizationAtPrimeOfIsMaximal (A := A) m.asIdeal
        (Module.finrank (ResidueField A) m.asIdeal.ResidueField : ℕ∞) *
          Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal)) := by
  classical
  have : IsArtinianRing (A ⊗[K] L) := isArtinianRing_tensorProduct_of_krullDimLE_zero K L A
  let _ : Fintype (PrimeSpectrum (A ⊗[K] L)) := Fintype.ofFinite _
  rw [((PrimeSpectrum.toPiLocalizationEquiv (A ⊗[K] L)).toLinearEquiv.restrictScalars A).length_eq,
    Module.length_pi_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have : m.asIdeal.IsPrime := m.isPrime
  have : m.asIdeal.IsMaximal :=
    Ring.krullDimLE_zero_iff.mp (isArtinianRing_iff_krullDimLE_zero.mp ‹_›) m.asIdeal m.isPrime
  have := Algebra.instIsLocalHomLocalizationAtPrimeOfIsMaximal (A := A) m.asIdeal
  have := Algebra.moduleFinite_residueField_of_isMaximal (A := A) m.asIdeal
  exact IsLocalRing.length_eq_finrank_residueField_mul_length (A := A)
    (C := Localization.AtPrime m.asIdeal) (M := Localization.AtPrime m.asIdeal)

/-- **Artinian tensor-length base-change identity:** for a finite field extension `L / K` and an
Artinian local `K`-algebra `A`,
`[L : K] · ℓ_A(A) = ∑_{m ∈ Spec(A ⊗_K L)} [κ(m) : κ(A)] · ℓ_{(A ⊗_K L)_m}((A ⊗_K L)_m)`. -/
theorem finrank_mul_length_eq_finsum_primeSpectrum :
    (Module.finrank K L : ℕ∞) * Module.length A A =
      ∑ᶠ m : PrimeSpectrum (A ⊗[K] L),
        (have : m.asIdeal.IsPrime := m.isPrime
        have : IsArtinianRing A := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
        have : IsArtinian A (A ⊗[K] L) := isArtinian_of_fg_of_artinian'
        have : IsArtinianRing (A ⊗[K] L) := isArtinian_of_tower A ‹_›
        have : m.asIdeal.IsMaximal :=
          Ring.krullDimLE_zero_iff.mp (isArtinianRing_iff_krullDimLE_zero.mp ‹_›)
            m.asIdeal m.isPrime
        have := Algebra.instIsLocalHomLocalizationAtPrimeOfIsMaximal (A := A) m.asIdeal
        (Module.finrank (ResidueField A) m.asIdeal.ResidueField : ℕ∞) *
          Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal)) :=
  (length_tensorProduct_eq_finrank_mul_length K L A).symm.trans
    (length_tensorProduct_eq_finsum_primeSpectrum K L A)

end ArtinianTensorLength

end IsLocalRing

/-! ### 2. Fiber stalk lengths, fiber geometric multiplicities, and fiberwise base change -/

namespace AlgebraicGeometry.Scheme.Hom

private lemma length_quotient_eq_self {R : Type*} [CommRing R] (I : Ideal R) :
    Module.length R (R ⧸ I) = Module.length (R ⧸ I) (R ⧸ I) := by
  have : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  let f : (R ⧸ I) →ₛₗ[Ideal.Quotient.mk I] (R ⧸ I) :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact LinearMap.length_eq_of_bijective f Function.bijective_id

private lemma length_self_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  have : RingHomSurjective (e : R →+* S) := ⟨e.surjective⟩
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.symm (e : R →+* S) e.symm
  exact LinearMap.length_eq_of_bijective e.toSemilinearEquiv.toLinearMap
    e.toSemilinearEquiv.bijective

private lemma length_quotient_of_arrowIso {A₁ B₁ A₂ B₂ : CommRingCat.{u}}
    [IsLocalRing A₁] [IsLocalRing A₂]
    (φ₁ : A₁ ⟶ B₁) (φ₂ : A₂ ⟶ B₂)
    (e : Arrow.mk φ₁ ≅ Arrow.mk φ₂) :
    Module.length B₁ (B₁ ⧸ (IsLocalRing.maximalIdeal A₁).map φ₁.hom) =
      Module.length B₂ (B₂ ⧸ (IsLocalRing.maximalIdeal A₂).map φ₂.hom) := by
  let eA : A₁ ≃+* A₂ := (Arrow.leftFunc.mapIso e).commRingCatIsoToRingEquiv
  let eB : B₁ ≃+* B₂ := (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv
  have : IsLocalHom eA.toRingHom := ⟨fun _ ha ↦ by simpa using ha.map eA.symm.toRingHom⟩
  have hw : eB.toRingHom.comp φ₁.hom = φ₂.hom.comp eA.toRingHom :=
    congrArg CommRingCat.Hom.hom (Arrow.w e.hom).symm
  have hmA : (IsLocalRing.maximalIdeal A₁).map eA.toRingHom = IsLocalRing.maximalIdeal A₂ :=
    IsLocalRing.eq_maximalIdeal <|
      (Ideal.map_eq_top_or_isMaximal_of_surjective eA.toRingHom eA.surjective
        (IsLocalRing.maximalIdeal.isMaximal A₁)).resolve_left
        (IsLocalRing.map_maximalIdeal_lt_top eA.toRingHom).ne
  have hmB : ((IsLocalRing.maximalIdeal A₁).map φ₁.hom).map eB.toRingHom =
      (IsLocalRing.maximalIdeal A₂).map φ₂.hom := by
    rw [Ideal.map_map, hw, ← Ideal.map_map, hmA]
  have := RingHomInvPair.of_ringEquiv eB
  have := RingHomInvPair.symm (eB : B₁ →+* B₂) eB.symm
  exact (Submodule.Quotient.equiv _ _ eB.toSemilinearEquiv (by
    ext b; rw [Submodule.mem_map, ← hmB,
      Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective]; rfl)).toLinearMap
    |>.length_eq_of_bijective (LinearEquiv.bijective _)

/-- The stalk of the scheme-theoretic fiber `f.fiber (f x)` at `f.asFiber x` has the same length as
the fiber local ring `𝒪_{X, x} ⧸ f.fiberMaximalIdeal x`. -/
theorem length_stalk_fiber_asFiber {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    Module.length ((f.fiber (f x)).presheaf.stalk (f.asFiber x))
      ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) =
      Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x) := by
  obtain ⟨V, hV, hfxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f x))
  obtain ⟨U, hU, hxU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (f ⁻¹ᵁ V) from hfxV)
  let R : CommRingCat.{u} := Γ(Y, V); let S : CommRingCat.{u} := Γ(X, U)
  let φ : R ⟶ S := f.appLE V U hUV
  algebraize [φ.hom]
  let p_ps : PrimeSpectrum R := hV.primeIdealOf ⟨f x, hfxV⟩
  let q_ps : PrimeSpectrum S := hU.primeIdealOf ⟨x, hxU⟩
  let p : Spec R := p_ps; let q : Spec S := q_ps
  have hp : hV.fromSpec p = f x := hV.fromSpec_primeIdealOf ⟨f x, hfxV⟩
  have hq : hU.fromSpec q = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  have hsq_aff : hU.fromSpec ≫ f = Spec.map φ ≫ hV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV).symm
  have hφq : Spec.map φ q = p := hV.fromSpec.isOpenEmbedding.injective <| by
    change (Spec.map φ ≫ hV.fromSpec) q = hV.fromSpec p
    rw [← hsq_aff, Scheme.Hom.comp_apply, hq, hp]
  have hqp : q_ps.comap φ.hom = p_ps := hφq
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : IsIso (hV.fromSpec.residueFieldMap p) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr <|
      (Scheme.Hom.residueDegree_eq_one_iff hV.fromSpec p).mp
        (Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks hV.fromSpec p)
  let eRes : Y.residueField (f x) ≅ (Spec R).residueField p :=
    (Y.residueFieldCongr hp.symm) ≪≫ asIso (hV.fromSpec.residueFieldMap p)
  let eSpec : Spec ((Spec R).residueField p) ≅ Spec (Y.residueField (f x)) :=
    Scheme.Spec.mapIso eRes.op
  have heSpec : eSpec.hom ≫ Y.fromSpecResidueField (f x) =
      (Spec R).fromSpecResidueField p ≫ hV.fromSpec := by
    change Spec.map eRes.hom ≫ Y.fromSpecResidueField (f x) = _
    dsimp [eRes]
    rw [Spec.map_comp, Category.assoc,
      Y.residueFieldCongr_fromSpecResidueField hp.symm]
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (f := hV.fromSpec) p
  let α : (Spec.map φ).fiber p ⟶ f.fiber (f x) :=
    pullback.lift ((Spec.map φ).fiberι p ≫ hU.fromSpec)
      ((Spec.map φ).fiberToSpecResidueField p ≫ eSpec.hom) <| by
      rw [Category.assoc, hsq_aff, ← Category.assoc, Scheme.Hom.fiber_fac,
        Category.assoc, Category.assoc, heSpec]
  have hα_fst : α ≫ f.fiberι (f x) = (Spec.map φ).fiberι p ≫ hU.fromSpec := pullback.lift_fst ..
  have hα_snd : α ≫ f.fiberToSpecResidueField (f x) =
      (Spec.map φ).fiberToSpecResidueField p ≫ eSpec.hom := pullback.lift_snd ..
  have hpb_outer : IsPullback ((Spec.map φ).fiberι p)
      ((Spec.map φ).fiberToSpecResidueField p ≫ eSpec.hom)
      (hU.fromSpec ≫ f) (Y.fromSpecResidueField (f x)) := by
    let pbfst : (Spec.map φ).fiber p ⟶ Spec S := (Spec.map φ).fiberι p
    let pbsnd : (Spec.map φ).fiber p ⟶ Spec ((Spec R).residueField p) :=
      (Spec.map φ).fiberToSpecResidueField p
    have h0 : IsPullback pbfst pbsnd (Spec.map φ) ((Spec R).fromSpecResidueField p) :=
      IsPullback.of_hasPullback (Spec.map φ) ((Spec R).fromSpecResidueField p)
    refine ⟨⟨by rw [Category.assoc, hsq_aff, ← Category.assoc, Scheme.Hom.fiber_fac,
        Category.assoc, heSpec]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦ h0.lift s.fst (s.snd ≫ eSpec.inv) <|
        (cancel_mono hV.fromSpec).mp <| by
          rw [Category.assoc, Category.assoc, ← heSpec, Category.assoc, Iso.inv_hom_id_assoc,
            ← hsq_aff, ← Category.assoc]
          exact s.condition)
        (fun s ↦ h0.lift_fst ..)
        (fun s ↦ by
          rw [← Category.assoc, h0.lift_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id])
        (fun s m hm1 hm2 ↦ h0.hom_ext (hm1.trans (h0.lift_fst ..).symm) <|
          (cancel_mono eSpec.hom).mp <| by
            rw [Category.assoc, hm2, h0.lift_snd, Category.assoc, Iso.inv_hom_id,
              Category.comp_id])⟩⟩
  have hpb_top : IsPullback ((Spec.map φ).fiberι p) α hU.fromSpec (f.fiberι (f x)) :=
    IsPullback.of_bot (hα_snd.symm ▸ hpb_outer) hα_fst.symm
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField (f x)))
  have : IsOpenImmersion α := MorphismProperty.of_isPullback hpb_top ‹_›
  let qFib : (Spec.map φ).fiber p := ((Spec.map φ).fiberHomeo p).symm ⟨q, hφq⟩
  have hqFib_ι : (Spec.map φ).fiberι p qFib = q :=
    (Spec.map φ).fiberι_fiberHomeo_symm p ⟨q, hφq⟩
  have hα_pt : α qFib = f.asFiber x := (f.fiberι (f x)).isEmbedding.injective <| by
    change (α ≫ f.fiberι (f x)) qFib = _
    rw [hα_fst, Scheme.Hom.comp_apply, hqFib_ι, hq, f.fiberι_asFiber]
  let eF₁ := pullbackSymmetry (Spec.map φ) ((Spec R).fromSpecResidueField p)
  let eF₂ := pullback.congrHom
    (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField R p).symm
    (rfl : Spec.map φ = Spec.map φ)
  let eF₃ : pullback (Spec.map (Scheme.Spec.residueFieldIso R p).inv ≫
      Spec.map (CommRingCat.ofHom (algebraMap (↑R) p.asIdeal.ResidueField))) (Spec.map φ) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap (↑R) p.asIdeal.ResidueField)))
        (Spec.map (CommRingCat.ofHom (algebraMap (↑R) (↑S)))) :=
    asIso (pullback.map _ _ _ _ (Spec.map (Scheme.Spec.residueFieldIso R p).inv) (𝟙 (Spec S))
      (𝟙 (Spec R)) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm))
  let eF_pull : pullback (Spec.map φ) ((Spec R).fromSpecResidueField p) ≅
      Spec (.of (p_ps.asIdeal.Fiber S)) :=
    eF₁ ≪≫ eF₂ ≪≫ eF₃ ≪≫ pullbackSpecIso (↑R) p.asIdeal.ResidueField (↑S)
  let eF : (Spec.map φ).fiber p ≅ Spec (.of (p_ps.asIdeal.Fiber S)) := eF_pull
  let Q_sp : Spec (.of (p_ps.asIdeal.Fiber S)) := eF.hom qFib
  let Q : PrimeSpectrum (p_ps.asIdeal.Fiber S) := Q_sp
  let incR : (S : Type u) →+* p_ps.asIdeal.Fiber S :=
    (Algebra.TensorProduct.includeRight (R := R)
      (A := p_ps.asIdeal.ResidueField) (B := S)).toRingHom
  have heF_hom_fst : eF.hom ≫ Spec.map (CommRingCat.ofHom incR) = (Spec.map φ).fiberι p := by
    change eF_pull.hom ≫ Spec.map (CommRingCat.ofHom incR) =
      pullback.fst (Spec.map φ) ((Spec R).fromSpecResidueField p)
    dsimp [eF_pull, eF₁, eF₂, eF₃, incR]
    simp only [Category.assoc, pullbackSpecIso_hom_snd, pullback.lift_snd, Category.comp_id,
      pullback.congrHom_hom]
    exact Limits.pullbackSymmetry_hom_comp_snd _ _
  have hQ_comap : Q.asIdeal.comap Algebra.TensorProduct.includeRight = q_ps.asIdeal := by
    have hpt : (Spec.map (CommRingCat.ofHom incR)) Q_sp = q := by
      change (eF.hom ≫ Spec.map (CommRingCat.ofHom incR)) qFib = q
      rw [heF_hom_fst]; exact hqFib_ι
    exact congrArg PrimeSpectrum.asIdeal hpt
  have : Q.asIdeal.IsPrime := Q.isPrime
  have : p_ps.asIdeal.IsPrime := p_ps.isPrime
  have : q_ps.asIdeal.IsPrime := q_ps.isPrime
  let eStalk₁ : (f.fiber (f x)).presheaf.stalk (f.asFiber x) ≅
      ((Spec.map φ).fiber p).presheaf.stalk qFib :=
    ((f.fiber (f x)).presheaf.stalkCongr (Inseparable.of_eq hα_pt.symm)) ≪≫ asIso (α.stalkMap qFib)
  let eStalk₂ : ((Spec.map φ).fiber p).presheaf.stalk qFib ≅
      (Spec (.of (p_ps.asIdeal.Fiber S))).presheaf.stalk Q_sp :=
    (((Spec.map φ).fiber p).presheaf.stalkCongr
      (Inseparable.of_eq (show qFib = eF.inv Q_sp from by
        change qFib = (eF.hom ≫ eF.inv) qFib; rw [eF.hom_inv_id]; rfl))) ≪≫
      asIso (eF.inv.stalkMap Q_sp)
  let eStalk₃ : (Spec (.of (p_ps.asIdeal.Fiber S))).presheaf.stalk Q_sp ≅
      CommRingCat.of (Localization.AtPrime Q.asIdeal) :=
    Spec.stalkIso (CommRingCat.of (p_ps.asIdeal.Fiber S)) Q
  have hQ_comap' : Q.asIdeal.comap Algebra.TensorProduct.includeRight =
      q_ps.asIdeal.comap (RingEquiv.refl S) := hQ_comap
  let eLoc : Localization.AtPrime (Q.asIdeal.comap Algebra.TensorProduct.includeRight) ≃+*
      Localization.AtPrime q_ps.asIdeal :=
    Localization.localRingEquiv _ _ (RingEquiv.refl S) hQ_comap'
  let eFib : Localization.AtPrime Q.asIdeal ≃+*
      (Localization.AtPrime q_ps.asIdeal ⧸
        (p_ps.asIdeal.map φ.hom).map (algebraMap S (Localization.AtPrime q_ps.asIdeal))) :=
    (Ideal.Fiber.algEquivAux₂ p_ps.asIdeal Q.asIdeal).toRingEquiv.trans <|
      Ideal.quotientEquiv _ _ eLoc (by
        rw [Ideal.map_map, Ideal.map_map]
        have hcomp :
            eLoc.toRingHom.comp (algebraMap S
              (Localization.AtPrime (Q.asIdeal.comap Algebra.TensorProduct.includeRight))) =
            algebraMap S (Localization.AtPrime q_ps.asIdeal) := by
          ext s
          change Localization.localRingEquiv _ q_ps.asIdeal (RingEquiv.refl S) hQ_comap'
            (algebraMap S _ s) = _
          rw [Localization.localRingEquiv_apply]
          exact Localization.localRingHom_to_map _ _ _ _ s
        rw [Ideal.map_map]
        congr 1; ext r; exact (RingHom.congr_fun hcomp (φ.hom r)).symm)
  let eTot : (f.fiber (f x)).presheaf.stalk (f.asFiber x) ≃+*
      (Localization.AtPrime q_ps.asIdeal ⧸
        (p_ps.asIdeal.map φ.hom).map (algebraMap S (Localization.AtPrime q_ps.asIdeal))) :=
    (eStalk₁ ≪≫ eStalk₂ ≪≫ eStalk₃).commRingCatIsoToRingEquiv.trans eFib
  rw [length_self_of_ringEquiv eTot, ← length_quotient_eq_self]
  let φ_loc : CommRingCat.of (Localization.AtPrime (q_ps.comap φ.hom).asIdeal) ⟶
      CommRingCat.of (Localization.AtPrime q_ps.asIdeal) :=
    CommRingCat.ofHom (Localization.localRingHom (q_ps.comap φ.hom).asIdeal q_ps.asIdeal φ.hom rfl)
  have : IsLocalHom φ_loc.hom :=
    Localization.isLocalHom_localRingHom (q_ps.comap φ.hom).asIdeal q_ps.asIdeal φ.hom rfl
  have hmap_id :
      (IsLocalRing.maximalIdeal (Localization.AtPrime (q_ps.comap φ.hom).asIdeal)).map
          φ_loc.hom =
        (p_ps.asIdeal.map φ.hom).map (algebraMap S (Localization.AtPrime q_ps.asIdeal)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    have hcomp : φ_loc.hom.comp (algebraMap R (Localization.AtPrime (q_ps.comap φ.hom).asIdeal)) =
        (algebraMap S (Localization.AtPrime q_ps.asIdeal)).comp φ.hom :=
      RingHom.ext fun r ↦ Localization.localRingHom_to_map _ _ _ rfl r
    rw [hcomp, ← Ideal.map_map, hqp]
  rw [← hmap_id, f.fiberMaximalIdeal_def x]
  let eLeft : Y.presheaf.stalk (f x) ≅ (Spec R).presheaf.stalk (Spec.map φ q) :=
    Y.presheaf.stalkCongr (Inseparable.of_eq (hp.symm.trans (congrArg hV.fromSpec hφq.symm))) ≪≫
      asIso (hV.fromSpec.stalkMap (Spec.map φ q))
  let eRight : X.presheaf.stalk x ≅ (Spec S).presheaf.stalk q :=
    X.presheaf.stalkCongr (Inseparable.of_eq hq.symm) ≪≫ asIso (hU.fromSpec.stalkMap q)
  have hArr : f.stalkMap x ≫ eRight.hom = eLeft.hom ≫ (Spec.map φ).stalkMap q := by
    dsimp [eLeft, eRight]
    have h1 : f.stalkMap x ≫ (X.presheaf.stalkCongr (Inseparable.of_eq hq.symm)).hom =
        (Y.presheaf.stalkCongr (Inseparable.of_eq (congrArg f hq.symm))).hom ≫
          f.stalkMap (hU.fromSpec q) := by
      rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkCongr_hom]
      exact (Scheme.Hom.stalkSpecializes_stalkMap f _ _ _).symm
    rw [← Category.assoc, h1, Category.assoc, ← Scheme.Hom.stalkMap_comp hU.fromSpec f q,
      Scheme.Hom.stalkMap_congr_hom _ _ hsq_aff q, Scheme.Hom.stalkMap_comp]
    have hsc : (Y.presheaf.stalkCongr (Inseparable.of_eq (congrArg f hq.symm))).hom ≫
        (Y.presheaf.stalkCongr (Inseparable.of_eq (congrArg (fun g ↦ g q) hsq_aff))).hom =
        (Y.presheaf.stalkCongr
          (Inseparable.of_eq (hp.symm.trans (congrArg hV.fromSpec hφq.symm)))).hom := by
      rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkCongr_hom,
        TopCat.Presheaf.stalkCongr_hom]
      exact TopCat.Presheaf.stalkSpecializes_comp Y.presheaf _ _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (hV.fromSpec.stalkMap (Spec.map φ q) ≫ (Spec.map φ).stalkMap q))
        hsc).trans (Category.assoc _ _ _).symm)
  exact (length_quotient_of_arrowIso (f.stalkMap x) φ_loc
    ((Arrow.isoMk eLeft eRight hArr.symm).trans (Scheme.arrowStalkMapSpecIso φ q_ps))).symm

/-- For any morphism `f : X ⟶ Y` of schemes and every `x : X`, the geometric multiplicity of
`f.asFiber x` in the scheme-theoretic fiber `f.fiber (f x)` equals `f.fiberMultiplicity x`. -/
theorem geometricMultiplicity_fiber_asFiber {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    (f.fiber (f x)).geometricMultiplicity (f.asFiber x) = f.fiberMultiplicity x := by
  have hcoh_iff : Order.coheight (f.asFiber x) = 0 ↔ Maximal (fun z : X ↦ f z = f x) x := by
    rw [Order.coheight_eq_zero]
    refine ⟨fun hmax ↦ ⟨rfl, fun z hfz hxz ↦ ?_⟩, fun hmax w hxw ↦ ?_⟩
    · let z₀ : f.fiber (f x) := (f.fiberHomeo (f x)).symm ⟨z, hfz⟩
      have hz₀ : f.fiberι (f x) z₀ = z := f.fiberι_fiberHomeo_symm (f x) ⟨z, hfz⟩
      have hspec : z₀ ⤳ f.asFiber x := (f.fiberι (f x)).isEmbedding.specializes_iff.mp <| by
        rw [hz₀, f.fiberι_asFiber]; exact Scheme.le_iff_specializes.mp hxz
      have hle : z₀ ≤ f.asFiber x := hmax (Scheme.le_iff_specializes.mpr hspec)
      exact Scheme.le_iff_specializes.mpr <| by
        simpa [hz₀, f.fiberι_asFiber] using
          (Scheme.le_iff_specializes.mp hle).map (f.fiberι (f x)).continuous
    · have hfw : f (f.fiberι (f x) w) = f x :=
        Set.mem_singleton_iff.mp (Set.mem_preimage.mp (f.range_fiberι (f x) ▸ ⟨w, rfl⟩))
      have hspecX : f.fiberι (f x) w ⤳ x := by
        simpa [f.fiberι_asFiber] using
          (Scheme.le_iff_specializes.mp hxw).map (f.fiberι (f x)).continuous
      have hleX := hmax.2 hfw (Scheme.le_iff_specializes.mpr hspecX)
      exact Scheme.le_iff_specializes.mpr <| (f.fiberι (f x)).isEmbedding.specializes_iff.mp <| by
        simpa [f.fiberι_asFiber] using Scheme.le_iff_specializes.mp hleX
  by_cases hm : Maximal (fun z : X ↦ f z = f x) x
  · rw [Scheme.geometricMultiplicity_of_coheight_eq_zero (hcoh_iff.mpr hm),
      f.fiberMultiplicity_of_maximal hm, length_stalk_fiber_asFiber]
  · rw [Scheme.geometricMultiplicity_of_coheight_ne_zero (mt hcoh_iff.mp hm),
      f.fiberMultiplicity_of_not_maximal hm]

private lemma geometricMultiplicity_fiber_eq_fiberMultiplicity {X Y : Scheme.{u}} (f : X ⟶ Y)
    {y : Y} (z : f.fiber y) :
    (f.fiber y).geometricMultiplicity z = f.fiberMultiplicity (f.fiberι y z) := by
  have hfz : y = f (f.fiberι y z) :=
    (Set.mem_singleton_iff.mp (Set.mem_preimage.mp (f.range_fiberι y ▸ ⟨z, rfl⟩))).symm
  generalize hx : f.fiberι y z = x at hfz ⊢
  subst hfz
  have hz : z = f.asFiber x :=
    (f.fiberι (f x)).isEmbedding.injective (hx.trans (f.fiberι_asFiber x).symm)
  rw [hz, geometricMultiplicity_fiber_asFiber]

private lemma height_eq_add_of_maximal_fiber_public (k : Type u) [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (d : ℕ) (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [PureRelativeDimension d f]
    {x : X} (hx : Maximal (fun z : X ↦ f z = f x) x) :
    Order.height x = Order.height (f x) + d := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let n : ℕ := (Algebra.trdeg k (Y.residueField (f x))).toNat
  have hfy : f x ∈ pointsOfDimension Y (n : ℤ) :=
    mem_pointsOfDimension.mpr ⟨n, height_eq_toNat_trdeg_residueField k (f x), rfl⟩
  have hsupp : x ∈ (AlgebraicCycle.flatPullback f (AlgebraicCycle.primeCycle (f x))).support := by
    rw [Function.mem_support, AlgebraicCycle.flatPullback_apply,
      AlgebraicCycle.primeCycle_apply_self, nsmul_eq_mul, mul_one, ne_eq, Nat.cast_eq_zero,
      f.fiberMultiplicity_eq_zero_iff, not_not]
    exact hx
  have hmem : x ∈ pointsOfDimension X ((n : ℤ) + d) :=
    (mem_cyclesOfDimension_iff.mp (flatPullback_mem_cyclesOfDimension k d f
      (AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hfy))) hsupp
  obtain ⟨m, hm1, hm2⟩ := mem_pointsOfDimension.mp hmem
  have hm_eq : m = n + d := by omega
  rw [hm1, hm_eq, Nat.cast_add, height_eq_toNat_trdeg_residueField k (f x)]

private lemma trdeg_residueField_lt_aleph0_local (k : Type u) [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] (x : X) :
    Algebra.trdeg k (X.residueField x) < Cardinal.aleph0 := by
  obtain ⟨R, g, _, y, φ, hφ, rfl, hR⟩ := (X ↘ Spec (.of k)).exists_isOpenImmersion_finiteType x
  let _ := φ.hom.toAlgebra; have : Algebra.FiniteType k R := hR; have := y.isPrime
  have : Algebra.EssFiniteType (R ⧸ y.asIdeal) y.asIdeal.ResidueField :=
    .of_isLocalization y.asIdeal.ResidueField (nonZeroDivisors (R ⧸ y.asIdeal))
  have : Algebra.EssFiniteType k y.asIdeal.ResidueField :=
    Algebra.EssFiniteType.comp k (R ⧸ y.asIdeal) y.asIdeal.ResidueField
  rw [(g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y).trdeg_eq]
  exact trdeg_lt_aleph0 k y.asIdeal.ResidueField

private lemma essFiniteType_residueField_local (k : Type u) [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] (x : X) :
    Algebra.EssFiniteType k (X.residueField x) := by
  obtain ⟨R, g, _, y, φ, hφ, rfl, hR⟩ := (X ↘ Spec (.of k)).exists_isOpenImmersion_finiteType x
  let _ := φ.hom.toAlgebra; have : Algebra.FiniteType k R := hR; have := y.isPrime
  have : Algebra.EssFiniteType (R ⧸ y.asIdeal) y.asIdeal.ResidueField :=
    .of_isLocalization y.asIdeal.ResidueField (nonZeroDivisors (R ⧸ y.asIdeal))
  have : Algebra.EssFiniteType k y.asIdeal.ResidueField :=
    Algebra.EssFiniteType.comp k (R ⧸ y.asIdeal) y.asIdeal.ResidueField
  let e := (g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y).symm
  exact Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective

private lemma height_apply_le_height_local (k : Type u) [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X) : Order.height (f x) ≤ Order.height x := by
  let _ : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  rw [height_eq_toNat_trdeg_residueField k, height_eq_toNat_trdeg_residueField k]
  have hle : Algebra.trdeg k (Y.residueField (f x)) ≤ Algebra.trdeg k (X.residueField x) := by
    rw [← trdeg_add_eq k (Y.residueField (f x)) (A := X.residueField x)]; exact le_self_add
  exact_mod_cast Cardinal.toNat_le_toNat hle (trdeg_residueField_lt_aleph0_local k x)

private lemma residueDegree_ne_zero_of_height_eq (k : Type u) [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X}
    (hht : Order.height x = Order.height (f x)) : f.residueDegree x ≠ 0 := by
  rw [f.residueDegree_ne_zero_iff x]
  let _ : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  have : Algebra.EssFiniteType k (X.residueField x) := essFiniteType_residueField_local k x
  have : Algebra.EssFiniteType (Y.residueField (f x)) (X.residueField x) :=
    Algebra.EssFiniteType.of_comp k (Y.residueField (f x)) (X.residueField x)
  rw [height_eq_toNat_trdeg_residueField k x, height_eq_toNat_trdeg_residueField k (f x)] at hht
  have htoNat : (Algebra.trdeg k (X.residueField x)).toNat =
      (Algebra.trdeg k (Y.residueField (f x))).toNat := by exact_mod_cast hht
  have htr : Algebra.trdeg k (X.residueField x) = Algebra.trdeg k (Y.residueField (f x)) := by
    rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_residueField_lt_aleph0_local k x),
      ← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_residueField_lt_aleph0_local k (f x)), htoNat]
  have hadd := trdeg_add_eq k (Y.residueField (f x)) (A := X.residueField x)
  rw [htr] at hadd
  have hzero : Algebra.trdeg (Y.residueField (f x)) (X.residueField x) = 0 :=
    nonpos_iff_eq_zero.mp <| (Cardinal.add_le_add_iff_of_lt_aleph0
      (trdeg_residueField_lt_aleph0_local k (f x))).mp <| by rw [zero_add, add_comm, hadd]
  have : Algebra.IsAlgebraic (Y.residueField (f x)) (X.residueField x) :=
    trdeg_eq_zero_iff.mp hzero
  exact RingHom.finite_algebraMap.mpr Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- **Fiberwise proper–flat base-change identity:** for any Cartesian square `IsPullback g' f' f g`
of schemes locally of finite type over `Spec k` with `g` of pure relative dimension `d`, and any
pair `x : X`, `y' : Y'` with `f x = g y'`,
`m_g(y') · [κ(x) : κ(f(x))] = ∑_{f'(x') = y', g'(x') = x} m_{g'}(x') · [κ(x') : κ(y')]`. -/
theorem finsum_fiberMultiplicity_mul_residueDegree_of_isPullback (k : Type u) [Field k]
    {X Y X' Y' : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [Scheme.Over X' (Spec (.of k))] [Scheme.Over Y' (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (X' ↘ Spec (.of k))] [LocallyOfFiniteType (Y' ↘ Spec (.of k))]
    (d : ℕ) {g' : X' ⟶ X} {f' : X' ⟶ Y'} (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [PureRelativeDimension d g] (H : IsPullback g' f' f g)
    {x : X} {y' : Y'} (hxy : f x = g y') :
    g.fiberMultiplicity y' * f.residueDegree x =
      ∑ᶠ x' ∈ {x' : X' | f' x' = y' ∧ g' x' = x},
        g'.fiberMultiplicity x' * f'.residueDegree x' := by
  have : LocallyOfFiniteType g := by
    have : LocallyOfFiniteType (g ≫ (Y ↘ Spec (.of k))) := by rw [comp_over]; infer_instance
    exact locallyOfFiniteType_of_comp g (Y ↘ Spec (.of k))
  have : LocallyOfFiniteType g' := by
    have : LocallyOfFiniteType (g' ≫ (X ↘ Spec (.of k))) := by rw [comp_over]; infer_instance
    exact locallyOfFiniteType_of_comp g' (X ↘ Spec (.of k))
  have : PureRelativeDimension d g' := PureRelativeDimension.of_isPullback H.flip
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (X' ↘ Spec (.of k))
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  by_cases hdeg : f.residueDegree x = 0
  · rw [hdeg, mul_zero]; symm
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x' ⟨hf'x', hg'x'⟩ ↦ ?_
    by_contra hne
    have hm_pos : 0 < g'.fiberMultiplicity x' :=
      Nat.pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp hne).1
    have hd_ne : f'.residueDegree x' ≠ 0 := (mul_ne_zero_iff.mp hne).2
    have hmax' : Maximal (fun z : X' ↦ g' z = g' x') x' :=
      (g'.fiberMultiplicity_pos_iff x').mp hm_pos
    have hht_x' : Order.height x' = Order.height x + d := by
      simpa [hg'x'] using height_eq_add_of_maximal_fiber_public k d g' hmax'
    have hht_y' : Order.height y' = Order.height x' := by
      simpa [hf'x'] using height_apply_eq_height_of_residueDegree_ne_zero k f' hd_ne
    let y'₀ : g.fiber (f x) := (g.fiberHomeo (f x)).symm ⟨y', hxy.symm⟩
    obtain ⟨C, hC, hy'C⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (isIrreducible_singleton (x := y'₀))
    have hgenC : closure {hC.1.genericPoint} = C :=
      hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
    have hspec₀ : hC.1.genericPoint ⤳ y'₀ :=
      specializes_iff_mem_closure.mpr (hgenC.symm ▸ hy'C (Set.mem_singleton y'₀))
    let y'' : Y' := g.fiberι (f x) hC.1.genericPoint
    have hgy'' : g y'' = f x :=
      Set.mem_singleton_iff.mp
        (Set.mem_preimage.mp (g.range_fiberι (f x) ▸ ⟨hC.1.genericPoint, rfl⟩))
    have hspec : y'' ⤳ y' := by
      simpa [y'', y'₀, g.fiberι_fiberHomeo_symm] using hspec₀.map (g.fiberι (f x)).continuous
    have hmax_y'' : Maximal (fun z : Y' ↦ g z = g y'') y'' := by
      refine ⟨rfl, fun z hgz hyz ↦ ?_⟩
      let z₀ : g.fiber (f x) := (g.fiberHomeo (f x)).symm ⟨z, hgz.trans hgy''⟩
      have hz₀ : g.fiberι (f x) z₀ = z := g.fiberι_fiberHomeo_symm (f x) ⟨z, hgz.trans hgy''⟩
      have hspecZ : z₀ ⤳ hC.1.genericPoint := (g.fiberι (f x)).isEmbedding.specializes_iff.mp <| by
        rw [hz₀]; exact Scheme.le_iff_specializes.mp hyz
      have hsub : C ⊆ closure {z₀} := hgenC ▸ (specializes_iff_closure_subset.mp hspecZ)
      have heqC : C = closure {z₀} :=
        subset_antisymm hsub (hC.2 isIrreducible_singleton.closure hsub)
      have hgen_eq : hC.1.genericPoint = z₀ :=
        IsGenericPoint.eq (hgenC.trans heqC) isGenericPoint_closure
      exact le_of_eq (by rw [← hz₀, ← hgen_eq])
    have hht_y'' : Order.height y'' = Order.height (f x) + d := by
      simpa [hgy''] using height_eq_add_of_maximal_fiber_public k d g hmax_y''
    have hle1 : Order.height (f x) + d ≤ Order.height x + d :=
      add_le_add_left (height_apply_le_height_local k f x) (d : ℕ∞)
    have hle2 : Order.height y' ≤ Order.height y'' :=
      Order.height_mono (Scheme.le_iff_specializes.mpr hspec)
    have heq_add : Order.height x + d = Order.height (f x) + d :=
      le_antisymm (by rw [← hht_x', ← hht_y', ← hht_y'']; exact hle2) hle1
    have hht_eq : Order.height x = Order.height (f x) :=
      WithTop.add_right_cancel (ENat.natCast_ne_top d) heq_add
    exact absurd hdeg (residueDegree_ne_zero_of_height_eq k f hht_eq)
  · let pFib : g'.fiber x ⟶ g.fiber (f x) :=
      pullback.map _ _ _ _ f' (Spec.map (f.residueFieldMap x)) f H.w (by simp)
    have hpb : IsPullback pFib (g'.fiberToSpecResidueField x)
        (g.fiberToSpecResidueField (f x)) (Spec.map (f.residueFieldMap x)) :=
      isPullback_fiberToSpecResidueField_of_isPullback H.flip x
    let _ : Algebra (Y.residueField (f x)) (X.residueField x) :=
      (f.residueFieldMap x).hom.toAlgebra
    have hfin_hom : (f.residueFieldMap x).hom.Finite :=
      (f.residueDegree_ne_zero_iff x).mp hdeg
    have : Module.Finite (Y.residueField (f x)) (X.residueField x) :=
      RingHom.finite_algebraMap.mp hfin_hom
    have : IsFinite (Spec.map (f.residueFieldMap x)) :=
      (IsFinite.SpecMap_iff _).mpr hfin_hom
    have : Flat (Spec.map (f.residueFieldMap x)) :=
      (Flat.SpecMap_iff).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have : IsFinite pFib := MorphismProperty.of_isPullback hpb.flip ‹_›
    have : Flat pFib := MorphismProperty.of_isPullback hpb.flip ‹_›
    have : LocallyOfFiniteType (g.fiberToSpecResidueField (f x)) :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd g (Y.fromSpecResidueField (f x))))
    have : LocallyOfFiniteType (g'.fiberToSpecResidueField x) :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd g' (X.fromSpecResidueField x)))
    have : IsLocallyNoetherian (g.fiber (f x)) :=
      LocallyOfFiniteType.isLocallyNoetherian (g.fiberToSpecResidueField (f x))
    have : IsLocallyNoetherian (g'.fiber x) :=
      LocallyOfFiniteType.isLocallyNoetherian (g'.fiberToSpecResidueField x)
    let y'₀ : g.fiber (f x) := (g.fiberHomeo (f x)).symm ⟨y', hxy.symm⟩
    have hy'₀ : g.fiberι (f x) y'₀ = y' := g.fiberι_fiberHomeo_symm (f x) ⟨y', hxy.symm⟩
    have hfinrank : pFib.finrank y'₀ = f.residueDegree x := by
      rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb.flip y'₀]
      let q_y' : PrimeSpectrum (Y.residueField (f x)) := g.fiberToSpecResidueField (f x) y'₀
      have hsp := Scheme.Hom.finrank_SpecMap_algebraMap (Y.residueField (f x)) (X.residueField x)
        q_y'
      change (Spec.map (f.residueFieldMap x)).finrank q_y' = _ at hsp
      rw [hsp, Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply]; rfl
    have hpFib_ι : pFib ≫ g.fiberι (f x) = g'.fiberι x ≫ f' := pullback.lift_fst ..
    have hgeom_y' : (g.fiber (f x)).geometricMultiplicity y'₀ = g.fiberMultiplicity y' := by
      rw [geometricMultiplicity_fiber_eq_fiberMultiplicity g y'₀, hy'₀]
    have hsum := pFib.finsum_fiberMultiplicity_mul_residueDegree_eq_finrank y'₀
    rw [hfinrank] at hsum
    have hfin_fib : (pFib ⁻¹' {y'₀}).Finite := pFib.finite_preimage_singleton y'₀
    have hbij_img : g'.fiberι x '' (pFib ⁻¹' {y'₀}) = {x' : X' | f' x' = y' ∧ g' x' = x} := by
      ext x'; simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x'₀, hx'₀, rfl⟩
        refine ⟨?_, Set.mem_singleton_iff.mp
          (Set.mem_preimage.mp (g'.range_fiberι x ▸ ⟨x'₀, rfl⟩))⟩
        change (g'.fiberι x ≫ f') x'₀ = y'
        rw [← hpFib_ι, Scheme.Hom.comp_apply, hx'₀, hy'₀]
      · rintro ⟨hf'x', hg'x'⟩
        let x'₀ : g'.fiber x := (g'.fiberHomeo x).symm ⟨x', hg'x'⟩
        have hx'₀ : g'.fiberι x x'₀ = x' := g'.fiberι_fiberHomeo_symm x ⟨x', hg'x'⟩
        refine ⟨x'₀, (g.fiberι (f x)).isEmbedding.injective ?_, hx'₀⟩
        change (pFib ≫ g.fiberι (f x)) x'₀ = g.fiberι (f x) y'₀
        rw [hpFib_ι, Scheme.Hom.comp_apply, hx'₀, hf'x', hy'₀]
    have hfin_tgt : ({x' : X' | f' x' = y' ∧ g' x' = x}).Finite :=
      hbij_img ▸ hfin_fib.image (g'.fiberι x)
    rw [← hgeom_y', ← hsum, finsum_mem_eq_finite_toFinset_sum _ hfin_fib, Finset.mul_sum,
      finsum_mem_eq_finite_toFinset_sum _ hfin_tgt]
    refine Finset.sum_bij (fun x'₀ _ ↦ g'.fiberι x x'₀)
      (fun x'₀ hx'₀ ↦ hfin_tgt.mem_toFinset.mpr <| hbij_img ▸
        ⟨x'₀, hfin_fib.mem_toFinset.mp hx'₀, rfl⟩)
      (fun _ _ _ _ h ↦ (g'.fiberι x).isEmbedding.injective h)
      (fun x' hx' ↦ by
        obtain ⟨x'₀, hx'₀, rfl⟩ := hbij_img.symm ▸ hfin_tgt.mem_toFinset.mp hx'
        exact ⟨x'₀, hfin_fib.mem_toFinset.mpr hx'₀, rfl⟩)
      (fun x'₀ hx'₀ ↦ ?_)
    have hp_eq : pFib x'₀ = y'₀ :=
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hfin_fib.mem_toFinset.mp hx'₀))
    have hgeom_x' : (g'.fiber x).geometricMultiplicity x'₀ =
        g'.fiberMultiplicity (g'.fiberι x x'₀) :=
      geometricMultiplicity_fiber_eq_fiberMultiplicity g' x'₀
    have hres_x' : pFib.residueDegree x'₀ = f'.residueDegree (g'.fiberι x x'₀) := by
      have hc1 := Scheme.Hom.residueDegree_comp pFib (g.fiberι (f x)) x'₀
      have hc2 := Scheme.Hom.residueDegree_comp (g'.fiberι x) f' x'₀
      rw [hpFib_ι] at hc1
      rw [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (g.fiberι (f x)), one_mul] at hc1
      rw [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (g'.fiberι x), mul_one] at hc2
      exact hc1.symm.trans hc2
    have hmul := pFib.fiberMultiplicity_mul_geometricMultiplicity_of_flat x'₀
    rw [hp_eq] at hmul
    rw [← mul_assoc, mul_comm ((g.fiber (f x)).geometricMultiplicity y'₀), hmul, hgeom_x', hres_x']

/-- For a dominant morphism `f : V ⟶ W` between integral schemes of equal dimension locally of
finite type over `Spec k`, the generic fiber `f ⁻¹' {η_W}` consists solely of `η_V`. -/
theorem preimage_genericPoint_eq_singleton_of_dim_eq (k : Type u) [Field k]
    {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    [Scheme.Over V (Spec (.of k))] [Scheme.Over W (Spec (.of k))]
    [LocallyOfFiniteType (V ↘ Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]
    (f : V ⟶ W) [f.IsOver (Spec (.of k))] [IsDominant f]
    (hdim : topologicalKrullDim W = topologicalKrullDim V) :
    f ⁻¹' {genericPoint W} = {genericPoint V} := by
  ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun hfv ↦ ?_, fun hv ↦ hv ▸ isDominant_iff_genericPoint_eq.mp ‹_›⟩
  have hhtW : Order.height (genericPoint W) = Order.height (genericPoint V) := by
    have hW := coheight_add_height_eq_topologicalKrullDim k (genericPoint W)
    have hV := coheight_add_height_eq_topologicalKrullDim k (genericPoint V)
    simp only [Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint,
      WithBot.coe_zero, zero_add] at hW hV
    exact WithBot.coe_injective ((hW.trans hdim).trans hV.symm)
  have hsum := coheight_add_height_eq_topologicalKrullDim k v
  have hVgen := coheight_add_height_eq_topologicalKrullDim k (genericPoint V)
  simp only [Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint,
    WithBot.coe_zero, zero_add] at hVgen
  have hle : Order.height (genericPoint V) ≤ Order.height v := by
    rw [← hhtW, ← hfv]; exact height_apply_le_height_local k f v
  have hge : Order.height v ≤ Order.height (genericPoint V) :=
    Order.height_mono (Scheme.le_iff_specializes.mpr (genericPoint_specializes v))
  have hht_v : Order.height v = Order.height (genericPoint V) := le_antisymm hge hle
  rw [← hVgen, hht_v] at hsum
  have hne : Order.height (genericPoint V) ≠ ⊤ := by
    rw [height_eq_toNat_trdeg_residueField k]; exact ENat.natCast_ne_top _
  have hsum' : Order.coheight v + Order.height (genericPoint V) =
      0 + Order.height (genericPoint V) := by
    have h : Order.coheight v + Order.height (genericPoint V) = Order.height (genericPoint V) := by
      exact_mod_cast hsum
    simpa [zero_add] using h
  have hcoh0 : Order.coheight v = 0 := WithTop.add_right_cancel hne hsum'
  exact TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp hcoh0)

/-- **Generic-fiber base-change identity:** for a Cartesian square `IsPullback g' f' f g` over
`Spec k` with `f : V ⟶ W` dominant between equal-dimensional integral schemes and `g : W' ⟶ W` of
pure relative dimension `d`, at every `w' : W'` with `g w' = genericPoint W`,
`[K(V) : K(W)] · m_g(w') = ∑_{v' ∈ f' ⁻¹' {w'}} m_{g'}(v') · [κ(v') : κ(w')]`. -/
theorem finsum_fiberMultiplicity_mul_residueDegree_genericPoint_of_isPullback
    (k : Type u) [Field k] {V W V' W' : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    [Scheme.Over V (Spec (.of k))] [Scheme.Over W (Spec (.of k))]
    [Scheme.Over V' (Spec (.of k))] [Scheme.Over W' (Spec (.of k))]
    [LocallyOfFiniteType (V ↘ Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]
    [LocallyOfFiniteType (V' ↘ Spec (.of k))] [LocallyOfFiniteType (W' ↘ Spec (.of k))]
    (d : ℕ) {g' : V' ⟶ V} {f' : V' ⟶ W'} (f : V ⟶ W) (g : W' ⟶ W)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [IsDominant f] [PureRelativeDimension d g] (H : IsPullback g' f' f g)
    (hdim : topologicalKrullDim W = topologicalKrullDim V)
    {w' : W'} (hgw' : g w' = genericPoint W) :
    f.residueDegree (genericPoint V) * g.fiberMultiplicity w' =
      ∑ᶠ v' ∈ f' ⁻¹' {w'}, g'.fiberMultiplicity v' * f'.residueDegree v' := by
  have hgen : f (genericPoint V) = g w' :=
    (isDominant_iff_genericPoint_eq.mp ‹_›).trans hgw'.symm
  have hset : {v' : V' | f' v' = w' ∧ g' v' = genericPoint V} = f' ⁻¹' {w'} := by
    ext v'; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    intro hf'v'
    have hfv : f (g' v') = genericPoint W := by
      change (g' ≫ f) v' = _; rw [H.w, Scheme.Hom.comp_apply, hf'v', hgw']
    exact Set.mem_singleton_iff.mp <|
      (preimage_genericPoint_eq_singleton_of_dim_eq k f hdim) ▸ hfv
  rw [mul_comm, finsum_fiberMultiplicity_mul_residueDegree_of_isPullback k d f g H hgen, hset]

end AlgebraicGeometry.Scheme.Hom

/-! ### 3. Cycle-level proper–flat base change -/

namespace AlgebraicGeometry.Chow

section CycleBaseChange

variable (k : Type u) [Field k] {X Y X' Y' : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [Scheme.Over X' (Spec (.of k))] [Scheme.Over Y' (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (X' ↘ Spec (.of k))] [LocallyOfFiniteType (Y' ↘ Spec (.of k))]

private lemma finsum_mem_eq_sum_of_inter_subset {α M : Type*} [AddCommMonoid M]
    (f : α → M) {t : Set α} {s : Finset α}
    (hs : t ∩ Function.support f ⊆ (s : Set α)) (ht : (s : Set α) ⊆ t) :
    ∑ᶠ x ∈ t, f x = ∑ x ∈ s, f x := by
  classical
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (fun x hx ↦ by
    rw [Function.mem_support, Set.indicator_apply] at hx
    split_ifs at hx with hxt
    · exact hs ⟨hxt, hx⟩
    · exact (hx rfl).elim)]
  exact Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (ht hx) f

/-- **Cycle-level proper–flat base change (Fulton Prop. 1.7 / Stacks Tag `02RD`):** for a Cartesian
square `IsPullback g' f' f g` of schemes locally of finite type over `Spec k` with `f, f'`
quasi-compact and `g, g'` of pure relative dimension `d`, `g^* (f_* α) = f'_* (g'^* α)` for every
`m`-cycle `α ∈ Z_m(X)`. -/
theorem cyclesFlatPullback_cyclesMap_of_isPullback (d : ℕ) {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [QuasiCompact f] [QuasiCompact f']
    [PureRelativeDimension d g] [PureRelativeDimension d g']
    (H : IsPullback g' f' f g) {m : ℤ} (α : cyclesOfDimension X m) :
    cyclesFlatPullback k d g (cyclesMap k f α) =
      cyclesMap k f' (cyclesFlatPullback k d g' α) := by
  classical
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (X' ↘ Spec (.of k))
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  apply Subtype.ext; ext y'
  rw [cyclesFlatPullback_apply, cyclesMap_apply, cyclesMap_apply]
  have hfinS : (f ⁻¹' {g y'} ∩ α.1.support).Finite :=
    α.1.locallyFiniteSupport.finite_inter_support_of_isCompact
      (f.isCompact_preimage_singleton (g y'))
  have hfinT : (f' ⁻¹' {y'} ∩ (cyclesFlatPullback k d g' α).1.support).Finite :=
    (cyclesFlatPullback k d g' α).1.locallyFiniteSupport.finite_inter_support_of_isCompact
      (f'.isCompact_preimage_singleton y')
  set S : Finset X := hfinS.toFinset
  set T : Finset X' := hfinT.toFinset
  have hLHS : (g.fiberMultiplicity y') • ∑ᶠ x ∈ f ⁻¹' {g y'}, α.1 x * (f.residueDegree x : ℤ) =
      ∑ x ∈ S, α.1 x * ((g.fiberMultiplicity y' * f.residueDegree x : ℕ) : ℤ) := by
    rw [finsum_mem_eq_sum_of_inter_subset _ (s := S)
        (fun x ⟨hx1, hx2⟩ ↦ hfinS.mem_toFinset.mpr ⟨hx1, fun h0 ↦
          hx2 (show α.1 x * (f.residueDegree x : ℤ) = 0 by rw [h0, zero_mul])⟩)
        (fun x hx ↦ (hfinS.mem_toFinset.mp hx).1),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [nsmul_eq_mul, Nat.cast_mul]; ring
  have hRHS : (∑ᶠ x' ∈ f' ⁻¹' {y'}, (cyclesFlatPullback k d g' α).1 x' *
      (f'.residueDegree x' : ℤ)) =
      ∑ x' ∈ T, α.1 (g' x') * ((g'.fiberMultiplicity x' * f'.residueDegree x' : ℕ) : ℤ) := by
    rw [finsum_mem_eq_sum_of_inter_subset _ (s := T)
        (fun x' ⟨hx1, hx2⟩ ↦ hfinT.mem_toFinset.mpr ⟨hx1, fun h0 ↦
          hx2 (show (cyclesFlatPullback k d g' α).1 x' * (f'.residueDegree x' : ℤ) = 0 by
            rw [h0, zero_mul])⟩)
        (fun x' hx' ↦ (hfinT.mem_toFinset.mp hx').1)]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [cyclesFlatPullback_apply, nsmul_eq_mul, Nat.cast_mul]; ring
  rw [hLHS, hRHS]
  have hmaps : ∀ x' ∈ T, g' x' ∈ S := fun x' hx' ↦ by
    obtain ⟨hf'x', hsupp⟩ := hfinT.mem_toFinset.mp hx'
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hf'x'
    refine hfinS.mem_toFinset.mpr ⟨?_, fun h0 ↦ hsupp ?_⟩
    · rw [Set.mem_preimage, Set.mem_singleton_iff]
      change (g' ≫ f) x' = g y'; rw [H.w, Scheme.Hom.comp_apply, hf'x']
    · rw [cyclesFlatPullback_apply, h0, smul_zero]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hfx, hαx⟩ := hfinS.mem_toFinset.mp hx
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hfx
  have hrew : ∑ x' ∈ T with g' x' = x,
      α.1 (g' x') * ((g'.fiberMultiplicity x' * f'.residueDegree x' : ℕ) : ℤ) =
      ∑ x' ∈ T with g' x' = x,
        α.1 x * ((g'.fiberMultiplicity x' * f'.residueDegree x' : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun x' hx' ↦ by rw [(Finset.mem_filter.mp hx').2]
  rw [hrew, ← Finset.mul_sum, ← Nat.cast_sum]
  congr 2
  rw [Scheme.Hom.finsum_fiberMultiplicity_mul_residueDegree_of_isPullback k d f g H hfx]
  have hfib_sub : {x' : X' | f' x' = y' ∧ g' x' = x} ∩
      Function.support (fun x' ↦ g'.fiberMultiplicity x' * f'.residueDegree x') ⊆
      (T.filter fun x' ↦ g' x' = x) := by
    rintro x' ⟨⟨hf'x', hg'x'⟩, hne⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨hfinT.mem_toFinset.mpr ⟨hf'x', ?_⟩, hg'x'⟩
    rw [Function.mem_support, cyclesFlatPullback_apply, hg'x', nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (mul_ne_zero_iff.mp hne).1) hαx
  rw [finsum_mem_eq_sum_of_inter_subset _ hfib_sub (fun x' hx' ↦ by
    obtain ⟨hx'T, hg'x'⟩ := Finset.mem_filter.mp hx'
    exact ⟨(hfinT.mem_toFinset.mp hx'T).1, hg'x'⟩)]

/-- Linear-map composition form of `cyclesFlatPullback_cyclesMap_of_isPullback`. -/
theorem cyclesFlatPullbackLinear_comp_cyclesMapLinear_of_isPullback (d : ℕ)
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [QuasiCompact f] [QuasiCompact f']
    [PureRelativeDimension d g] [PureRelativeDimension d g']
    (H : IsPullback g' f' f g) {m : ℤ} :
    (cyclesFlatPullbackLinear k d g (m := m)).comp (cyclesMapLinear k f (n := m)) =
      (cyclesMapLinear k f' (n := m + d)).comp (cyclesFlatPullbackLinear k d g' (m := m)) :=
  LinearMap.ext fun α ↦ by
    simp only [LinearMap.comp_apply, cyclesFlatPullbackLinear_apply, cyclesMapLinear_apply]
    exact cyclesFlatPullback_cyclesMap_of_isPullback k d f g H α

end CycleBaseChange

/-! ### 4. Chow-level proper–flat base change and specializations -/

section ChowBaseChange

variable (k : Type u) [Field k] {X Y X' Y' : Scheme.{u}}
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [Scheme.Over X' (Spec (.of k))] [Scheme.Over Y' (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (X' ↘ Spec (.of k))] [LocallyOfFiniteType (Y' ↘ Spec (.of k))]

/-- **Proper–flat base change on Chow groups (Fulton Prop. 1.7 / Stacks Tag `02RD`):**
for any Cartesian square `IsPullback g' f' f g` over `Spec k` with `f, f'` proper and `g, g'`
flat of pure relative dimension `d`, `g^* (f_* α) = f'_* (g'^* α)` in `CH_{m + d}(Y')`. -/
theorem flatPullback_properPushforward_of_isPullback (d : ℕ) {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [IsProper f] [IsProper f'] [Flat g] [Flat g']
    [PureRelativeDimension d g] [PureRelativeDimension d g']
    (H : IsPullback g' f' f g) {m : ℤ} (α : ChowGroup X m) :
    flatPullback k d g (properPushforward k f α) =
      properPushforward k f' (flatPullback k d g' α) := by
  obtain ⟨β, rfl⟩ := cycleClass_surjective α
  rw [properPushforward_cycleClass, flatPullback_cycleClass, flatPullback_cycleClass,
    properPushforward_cycleClass, cyclesFlatPullback_cyclesMap_of_isPullback k d f g H β]

/-- Linear-map composition form of `flatPullback_properPushforward_of_isPullback`. -/
theorem flatPullback_comp_properPushforward_of_isPullback (d : ℕ) {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [IsProper f] [IsProper f'] [Flat g] [Flat g']
    [PureRelativeDimension d g] [PureRelativeDimension d g']
    (H : IsPullback g' f' f g) {m : ℤ} :
    (flatPullback k d g (m := m)).comp (properPushforward k f (n := m)) =
      (properPushforward k f' (n := m + d)).comp (flatPullback k d g' (m := m)) :=
  LinearMap.ext fun α ↦ flatPullback_properPushforward_of_isPullback k d f g H α

/-- **Proper–flat base change on rational Chow groups:**
`g^*_ℚ (f_{*,ℚ} α) = f'_{*,ℚ} (g'^*_ℚ α)` in `CH_{m + d}(Y')_ℚ`. -/
theorem rationalFlatPullback_rationalProperPushforward_of_isPullback (d : ℕ)
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [IsProper f] [IsProper f'] [Flat g] [Flat g']
    [PureRelativeDimension d g] [PureRelativeDimension d g']
    (H : IsPullback g' f' f g) {m : ℤ} (α : rationalChowGroup X m) :
    rationalFlatPullback k d g (rationalProperPushforward k f α) =
      rationalProperPushforward k f' (rationalFlatPullback k d g' α) := by
  have hcomp :
      (rationalFlatPullback k d g (m := m)).comp (rationalProperPushforward k f (n := m)) =
        (rationalProperPushforward k f' (n := m + d)).comp
          (rationalFlatPullback k d g' (m := m)) := by
    refine rationalHom_ext (LinearMap.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | tmul q β =>
      change rationalFlatPullback k d g
          (rationalProperPushforward k f (rationalCycleClass X m (q ⊗ₜ[ℤ] β))) =
        rationalProperPushforward k f'
          (rationalFlatPullback k d g' (rationalCycleClass X m (q ⊗ₜ[ℤ] β)))
      rw [rationalCycleClass_tmul, rationalProperPushforward_tmul, rationalFlatPullback_tmul,
        rationalFlatPullback_tmul, rationalProperPushforward_tmul,
        flatPullback_properPushforward_of_isPullback k d f g H]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  exact LinearMap.congr_fun hcomp α

/-- Linear-map composition form of
`rationalFlatPullback_rationalProperPushforward_of_isPullback`. -/
theorem rationalFlatPullback_comp_rationalProperPushforward_of_isPullback (d : ℕ)
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [IsProper f] [IsProper f'] [Flat g] [Flat g']
    [PureRelativeDimension d g] [PureRelativeDimension d g']
    (H : IsPullback g' f' f g) {m : ℤ} :
    (rationalFlatPullback k d g (m := m)).comp (rationalProperPushforward k f (n := m)) =
      (rationalProperPushforward k f' (n := m + d)).comp
        (rationalFlatPullback k d g' (m := m)) :=
  LinearMap.ext fun α ↦ rationalFlatPullback_rationalProperPushforward_of_isPullback k d f g H α

/-- **Closed–flat base change on `CH_*`:** for a Cartesian square with closed immersions `i, i'`
and flat morphisms `g, g'` of pure relative dimension `d`, `g^* (i_* α) = i'_* (g'^* α)`. -/
theorem flatPullback_pushforwardLinear_of_isPullback (d : ℕ) {g' : X' ⟶ X} {i' : X' ⟶ Y'}
    (i : X ⟶ Y) (g : Y' ⟶ Y)
    [Scheme.Hom.IsOver i (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver i' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat g] [Flat g']
    [PureRelativeDimension d g] [PureRelativeDimension d g']
    (H : IsPullback g' i' i g) {m : ℤ} (α : ChowGroup X m) :
    flatPullback k d g (pushforwardLinear i m α) =
      pushforwardLinear i' (m + d) (flatPullback k d g' α) := by
  rw [← properPushforward_eq_pushforward k i, ← properPushforward_eq_pushforward k i']
  exact flatPullback_properPushforward_of_isPullback k d i g H α

/-- Composition form of `flatPullback_pushforwardLinear_of_isPullback`. -/
theorem flatPullback_comp_pushforwardLinear_of_isPullback (d : ℕ) {g' : X' ⟶ X} {i' : X' ⟶ Y'}
    (i : X ⟶ Y) (g : Y' ⟶ Y)
    [Scheme.Hom.IsOver i (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver i' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat g] [Flat g']
    [PureRelativeDimension d g] [PureRelativeDimension d g']
    (H : IsPullback g' i' i g) {m : ℤ} :
    (flatPullback k d g (m := m)).comp (pushforwardLinear i m) =
      (pushforwardLinear i' (m + d)).comp (flatPullback k d g' (m := m)) :=
  LinearMap.ext fun α ↦ flatPullback_pushforwardLinear_of_isPullback k d i g H α

/-- **Closed–flat base change on `CH_*(-)_ℚ`.** -/
theorem rationalFlatPullback_rationalPushforward_of_isPullback (d : ℕ) {g' : X' ⟶ X}
    {i' : X' ⟶ Y'} (i : X ⟶ Y) (g : Y' ⟶ Y)
    [Scheme.Hom.IsOver i (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [Scheme.Hom.IsOver i' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat g] [Flat g']
    [PureRelativeDimension d g] [PureRelativeDimension d g']
    (H : IsPullback g' i' i g) {m : ℤ} (α : rationalChowGroup X m) :
    rationalFlatPullback k d g (rationalPushforward i m α) =
      rationalPushforward i' (m + d) (rationalFlatPullback k d g' α) := by
  rw [← rationalProperPushforward_eq_rationalPushforward k i,
    ← rationalProperPushforward_eq_rationalPushforward k i']
  exact rationalFlatPullback_rationalProperPushforward_of_isPullback k d i g H α

/-- **Proper–open base change on `CH_*`:** for a Cartesian square with proper `f, f'` and open
immersions `j, j'`, `j^* (f_* α) = f'_* (j'^* α)`. -/
theorem openPullbackLinear_properPushforward_of_isPullback {j' : X' ⟶ X} {f' : X' ⟶ Y'}
    (f : X ⟶ Y) (j : Y' ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver j (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver j' (Spec (.of k))]
    [IsProper f] [IsProper f'] [IsOpenImmersion j] [IsOpenImmersion j']
    (H : IsPullback j' f' f j) {m : ℤ} (α : ChowGroup X m) :
    openPullbackLinear k j m (properPushforward k f α) =
      properPushforward k f' (openPullbackLinear k j' m α) := by
  apply (chowGroupCongr (X := Y') (by omega : m = m + (0 : ℕ))).injective
  have h1 := LinearMap.congr_fun (flatPullback_eq_openPullback k j (m := m))
    (properPushforward k f α)
  have h2 := LinearMap.congr_fun (flatPullback_eq_openPullback k j' (m := m)) α
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
  rw [← h1, flatPullback_properPushforward_of_isPullback k 0 f j H α, h2]
  obtain ⟨β, hβ⟩ := cycleClass_surjective (openPullbackLinear k j' m α)
  rw [← hβ, chowGroupCongr_cycleClass, properPushforward_cycleClass, properPushforward_cycleClass,
    chowGroupCongr_cycleClass]
  congr 1; apply Subtype.ext
  rw [coe_cyclesMap, coe_cyclesOfDimensionCongr, coe_cyclesOfDimensionCongr, coe_cyclesMap]

/-- Composition form of `openPullbackLinear_properPushforward_of_isPullback`. -/
theorem openPullbackLinear_comp_properPushforward_of_isPullback {j' : X' ⟶ X} {f' : X' ⟶ Y'}
    (f : X ⟶ Y) (j : Y' ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver j (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver j' (Spec (.of k))]
    [IsProper f] [IsProper f'] [IsOpenImmersion j] [IsOpenImmersion j']
    (H : IsPullback j' f' f j) {m : ℤ} :
    (openPullbackLinear k j m).comp (properPushforward k f (n := m)) =
      (properPushforward k f' (n := m)).comp (openPullbackLinear k j' m) :=
  LinearMap.ext fun α ↦ openPullbackLinear_properPushforward_of_isPullback k f j H α

/-- **Proper–open base change on `CH_*(-)_ℚ`.** -/
theorem rationalOpenPullback_rationalProperPushforward_of_isPullback {j' : X' ⟶ X} {f' : X' ⟶ Y'}
    (f : X ⟶ Y) (j : Y' ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver j (Spec (.of k))]
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver j' (Spec (.of k))]
    [IsProper f] [IsProper f'] [IsOpenImmersion j] [IsOpenImmersion j']
    (H : IsPullback j' f' f j) {m : ℤ} (α : rationalChowGroup X m) :
    rationalOpenPullback k j m (rationalProperPushforward k f α) =
      rationalProperPushforward k f' (rationalOpenPullback k j' m α) := by
  have hcomp :
      (rationalOpenPullback k j m).comp (rationalProperPushforward k f (n := m)) =
        (rationalProperPushforward k f' (n := m)).comp (rationalOpenPullback k j' m) := by
    refine rationalHom_ext (LinearMap.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | tmul q β =>
      have hq : q ⊗ₜ[ℤ] β = q • (1 ⊗ₜ[ℤ] β) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hq, map_smul, map_smul]; congr 1
      change rationalOpenPullback k j m
          (rationalProperPushforward k f (rationalCycleClass X m (1 ⊗ₜ[ℤ] β))) =
        rationalProperPushforward k f'
          (rationalOpenPullback k j' m (rationalCycleClass X m (1 ⊗ₜ[ℤ] β)))
      rw [rationalCycleClass_tmul, rationalProperPushforward_tmul, rationalOpenPullback_one_tmul,
        rationalOpenPullback_one_tmul, rationalProperPushforward_tmul]
      congr 1
      simpa only [openPullbackLinear_apply] using
        openPullbackLinear_properPushforward_of_isPullback k f j H (cycleClass β)
    | add _ _ hx hy => simp only [map_add, hx, hy]
  exact LinearMap.congr_fun hcomp α

/-- **Closed–open base change on `CH_*`:** for a Cartesian square with closed immersions `i, i'`
and open immersions `j, j'`, `j^* (i_* α) = i'_* (j'^* α)`. -/
theorem openPullbackLinear_pushforwardLinear_of_isPullback {j' : X' ⟶ X} {i' : X' ⟶ Y'}
    (i : X ⟶ Y) (j : Y' ⟶ Y)
    [Scheme.Hom.IsOver i (Spec (.of k))] [Scheme.Hom.IsOver j (Spec (.of k))]
    [Scheme.Hom.IsOver i' (Spec (.of k))] [Scheme.Hom.IsOver j' (Spec (.of k))]
    [IsClosedImmersion i] [IsClosedImmersion i'] [IsOpenImmersion j] [IsOpenImmersion j']
    (H : IsPullback j' i' i j) {m : ℤ} (α : ChowGroup X m) :
    openPullbackLinear k j m (pushforwardLinear i m α) =
      pushforwardLinear i' m (openPullbackLinear k j' m α) := by
  rw [← properPushforward_eq_pushforward k i, ← properPushforward_eq_pushforward k i']
  exact openPullbackLinear_properPushforward_of_isPullback k i j H α

/-- Composition form of `openPullbackLinear_pushforwardLinear_of_isPullback`. -/
theorem openPullbackLinear_comp_pushforwardLinear_of_isPullback {j' : X' ⟶ X} {i' : X' ⟶ Y'}
    (i : X ⟶ Y) (j : Y' ⟶ Y)
    [Scheme.Hom.IsOver i (Spec (.of k))] [Scheme.Hom.IsOver j (Spec (.of k))]
    [Scheme.Hom.IsOver i' (Spec (.of k))] [Scheme.Hom.IsOver j' (Spec (.of k))]
    [IsClosedImmersion i] [IsClosedImmersion i'] [IsOpenImmersion j] [IsOpenImmersion j']
    (H : IsPullback j' i' i j) {m : ℤ} :
    (openPullbackLinear k j m).comp (pushforwardLinear i m) =
      (pushforwardLinear i' m).comp (openPullbackLinear k j' m) :=
  LinearMap.ext fun α ↦ openPullbackLinear_pushforwardLinear_of_isPullback k i j H α

/-- **Closed–open base change on `CH_*(-)_ℚ`.** -/
theorem rationalOpenPullback_rationalPushforward_of_isPullback {j' : X' ⟶ X} {i' : X' ⟶ Y'}
    (i : X ⟶ Y) (j : Y' ⟶ Y)
    [Scheme.Hom.IsOver i (Spec (.of k))] [Scheme.Hom.IsOver j (Spec (.of k))]
    [Scheme.Hom.IsOver i' (Spec (.of k))] [Scheme.Hom.IsOver j' (Spec (.of k))]
    [IsClosedImmersion i] [IsClosedImmersion i'] [IsOpenImmersion j] [IsOpenImmersion j']
    (H : IsPullback j' i' i j) {m : ℤ} (α : rationalChowGroup X m) :
    rationalOpenPullback k j m (rationalPushforward i m α) =
      rationalPushforward i' m (rationalOpenPullback k j' m α) := by
  rw [← rationalProperPushforward_eq_rationalPushforward k i,
    ← rationalProperPushforward_eq_rationalPushforward k i']
  exact rationalOpenPullback_rationalProperPushforward_of_isPullback k i j H α

end ChowBaseChange

section ProperDegreeBaseChange

variable (k : Type u) [Field k]

private lemma spec_chowGroup_eq_smul_fundamentalClass (c : ChowGroup (Spec (.of k)) 0) :
    c = (ChowGroup.equivIntOfUnique (Spec (.of k)) c) •
      fundamentalClass (Spec (.of k)) mem_pointsOfDimension_zero_of_unique := by
  apply (ChowGroup.equivIntOfUnique (Spec (.of k))).injective
  rw [map_zsmul, fundamentalClass_eq_primeCycle_of_isIntegral,
    ChowGroup.equivIntOfUnique_cycleClass]
  change _ = _ • AlgebraicCycle.primeCycle (genericPoint (Spec (.of k))) default
  rw [Unique.eq_default (genericPoint (Spec (.of k))), AlgebraicCycle.primeCycle_apply_self,
    smul_eq_mul, mul_one]

/-- **Base change of a proper structure morphism on zero-cycles:** for a proper `k`-scheme `X`,
flat `g : S ⟶ Spec k` of pure relative dimension `d`, and Cartesian square
`IsPullback g' f' (X ↘ Spec k) g`, `f'_* (g'^* α) = deg_k(α) • g^* [Spec k]` in `CH_d(S)`. -/
theorem properPushforward_flatPullback_structureMorphism_of_isPullback
    {X S X' : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian S]
    [IsLocallyNoetherian X']
    [Scheme.Over X (Spec (.of k))] [Scheme.Over S (Spec (.of k))]
    [Scheme.Over X' (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (X' ↘ Spec (.of k))]
    (d : ℕ) {g' : X' ⟶ X} {f' : X' ⟶ S} (g : S ⟶ Spec (.of k))
    [Scheme.Hom.IsOver g (Spec (.of k))] [Scheme.Hom.IsOver f' (Spec (.of k))]
    [Scheme.Hom.IsOver g' (Spec (.of k))]
    [IsProper f'] [Flat g] [Flat g']
    [PureRelativeDimension d g] [PureRelativeDimension d g']
    (H : IsPullback g' f' (X ↘ Spec (.of k)) g) (α : ChowGroup X 0) :
    properPushforward k f' (flatPullback k d g' α) =
      chowDegree k X α •
        flatPullback k d g
          (fundamentalClass (Spec (.of k)) mem_pointsOfDimension_zero_of_unique) := by
  have := isOver_structureMorphism k X
  rw [← flatPullback_properPushforward_of_isPullback k d (X ↘ Spec (.of k)) g H α]
  have hspec := spec_chowGroup_eq_smul_fundamentalClass k
    (properPushforward k (X ↘ Spec (.of k)) α)
  conv_lhs => rw [hspec, map_zsmul]
  rw [chowDegree_def]; rfl

/-- **Zero-cycle degree under base change along a finite field extension `L / k`:** for a proper
`k`-scheme `X`, a finite field extension `L / k`, and Cartesian square
`IsPullback g' f' (X ↘ Spec k) π_L`, the fiberwise `L`-degree of `g'^* α` equals `deg_k(α)` while
its `k`-degree equals `[L : k] · deg_k(α)`. -/
theorem chowDegree_flatPullback_spec_field_extension (L : Type u) [Field L] [Algebra k L]
    [FiniteDimensional k L] {X X' : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    [Scheme.Over X (Spec (.of k))] [Scheme.Over X' (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [LocallyOfFiniteType (X' ↘ Spec (.of k))]
    {g' : X' ⟶ X} {f' : X' ⟶ Spec (.of L)}
    [Scheme.Hom.IsOver f' (Spec (.of k))] [Scheme.Hom.IsOver g' (Spec (.of k))]
    [IsProper f'] [Flat g'] [PureRelativeDimension 0 g']
    (H : IsPullback g' f' (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (α : ChowGroup X 0) :
    have : IsProper (X' ↘ Spec (.of k)) := by
      have : IsProper (Spec (.of L) ↘ Spec (.of k)) := by
        rw [specOverSpec_over]; infer_instance
      rw [← comp_over f' (Spec (.of k))]; infer_instance
    ChowGroup.equivIntOfUnique (Spec (.of L))
        (chowGroupCongr (by omega : (0 : ℤ) + (0 : ℕ) = 0)
          (properPushforward k f' (flatPullback k 0 g' α))) = chowDegree k X α ∧
      chowDegree k X'
        (chowGroupCongr (by omega : (0 : ℤ) + (0 : ℕ) = 0) (flatPullback k 0 g' α)) =
        (Module.finrank k L : ℤ) * chowDegree k X α := by
  let π_L : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : IsProper (Spec (.of L) ↘ Spec (.of k)) := by rw [specOverSpec_over]; infer_instance
  have : IsProper (X' ↘ Spec (.of k)) := by rw [← comp_over f' (Spec (.of k))]; infer_instance
  have : Flat π_L := (Flat.SpecMap_iff).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hfp := properPushforward_flatPullback_structureMorphism_of_isPullback k 0 π_L H α
  have hfund : flatPullback k 0 π_L
      (fundamentalClass (Spec (.of k)) mem_pointsOfDimension_zero_of_unique) =
      fundamentalClass (Spec (.of L)) mem_pointsOfDimension_zero_of_unique :=
    flatPullback_fundamentalClass_of_isIntegral k 0 π_L
      mem_pointsOfDimension_zero_of_unique mem_pointsOfDimension_zero_of_unique
  have h1 : chowGroupCongr (by omega : (0 : ℤ) + (0 : ℕ) = 0)
      (properPushforward k f' (flatPullback k 0 g' α)) =
      chowDegree k X α •
        fundamentalClass (Spec (.of L)) mem_pointsOfDimension_zero_of_unique := by
    rw [hfp, hfund, map_zsmul]; congr 1
    rw [fundamentalClass_eq_primeCycle_of_isIntegral, chowGroupCongr_cycleClass]
    congr 1; apply Subtype.ext; exact coe_cyclesOfDimensionCongr _ _
  have hL1 : ChowGroup.equivIntOfUnique (Spec (.of L))
      (fundamentalClass (Spec (.of L)) mem_pointsOfDimension_zero_of_unique) = 1 := by
    rw [fundamentalClass_eq_primeCycle_of_isIntegral, ChowGroup.equivIntOfUnique_cycleClass]
    change AlgebraicCycle.primeCycle (genericPoint (Spec (.of L))) default = 1
    rw [Unique.eq_default (genericPoint (Spec (.of L))), AlgebraicCycle.primeCycle_apply_self]
  have hL_deg : ChowGroup.equivIntOfUnique (Spec (.of L))
      (chowGroupCongr (by omega : (0 : ℤ) + (0 : ℕ) = 0)
        (properPushforward k f' (flatPullback k 0 g' α))) = chowDegree k X α := by
    rw [h1, map_zsmul, hL1, smul_eq_mul, mul_one]
  refine ⟨hL_deg, ?_⟩
  have hcomp_eq : properPushforward k f'
      (chowGroupCongr (by omega : (0 : ℤ) + (0 : ℕ) = 0) (flatPullback k 0 g' α)) =
      chowGroupCongr (by omega : (0 : ℤ) + (0 : ℕ) = 0)
        (properPushforward k f' (flatPullback k 0 g' α)) := by
    obtain ⟨β, hβ⟩ := cycleClass_surjective (flatPullback k 0 g' α)
    rw [← hβ, chowGroupCongr_cycleClass, properPushforward_cycleClass,
      properPushforward_cycleClass, chowGroupCongr_cycleClass]
    congr 1; apply Subtype.ext
    rw [coe_cyclesMap, coe_cyclesOfDimensionCongr, coe_cyclesOfDimensionCongr, coe_cyclesMap]
  have : IsProper (Spec (.of k) ↘ Spec (.of k)) := isProper_specOverSpec_self k
  rw [← chowDegree_properPushforward k f', hcomp_eq, h1, map_zsmul,
    ← chowDegree_properPushforward k π_L]
  have hw := (chowDegree_spec_field_extension k L).2.2 1
  have hsymm1 : (ChowGroup.equivIntOfUnique (Spec (.of L))).symm 1 =
      fundamentalClass (Spec (.of L)) mem_pointsOfDimension_zero_of_unique :=
    (ChowGroup.equivIntOfUnique (Spec (.of L))).injective (by
      rw [AddEquiv.apply_symm_apply, hL1])
  rw [← hsymm1, hw, mul_one, smul_eq_mul, mul_comm]

end ProperDegreeBaseChange

/-! ### 5. Non-degenerate intended-domain witnesses on `ℙ¹_k` -/

section Witnesses

variable (k : Type u) [Field k]

/-- **Ramified proper–flat base-change witness on `ℙ¹_k ⟶ Spec k` along `Spec k[ε] ⟶ Spec k`.**
Pulling back the non-finite proper morphism `π : ℙ¹_k ⟶ Spec k` along the rank-`2` finite flat
projection `g : Spec k[ε] ⟶ Spec k` (`d = 0`), on the degree-`1` zero-cycle class
`α = (i_∞)_*[Spec k] ∈ CH_0(ℙ¹_k)` we have
`g^*(π_* α) = π'_*(g'^* α) = [Spec k[ε]] = 2 • s_*[Spec k]`,
which is nonzero and distinct from `s_*[Spec k]`. -/
theorem flatPullback_properPushforward_projectiveLine_dualNumber_witness :
    let π : projectiveLine k ⟶ Spec (.of k) := projectiveLine k ↘ Spec (.of k)
    let g : Spec (.of (DualNumber k)) ⟶ Spec (.of k) := specDualNumberProj k
    let X' : Scheme.{u} := pullback π g
    let g' : X' ⟶ projectiveLine k := pullback.fst π g
    let f' : X' ⟶ Spec (.of (DualNumber k)) := pullback.snd π g
    let _ : Scheme.Over X' (Spec (.of k)) := ⟨g' ≫ π⟩
    have : Scheme.Hom.IsOver π (Spec (.of k)) := isOver_structureMorphism k (projectiveLine k)
    have : Scheme.Hom.IsOver g (Spec (.of k)) :=
      ⟨by simp [g, specDualNumberProj_def, specOverSpec_over]⟩
    have : Scheme.Hom.IsOver g' (Spec (.of k)) := ⟨rfl⟩
    have : Scheme.Hom.IsOver f' (Spec (.of k)) := ⟨by
      change f' ≫ (Spec (.of (DualNumber k)) ↘ Spec (.of k)) = g' ≫ π
      rw [specOverSpec_over, ← specDualNumberProj_def]
      exact pullback.condition.symm⟩
    have : IsProper f' :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback π g)
        (inferInstance : IsProper π)
    have : Flat g' :=
      Flat.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback π g).flip
        (inferInstance : Flat g)
    have : LocallyOfFiniteType (X' ↘ Spec (.of k)) := by
      change LocallyOfFiniteType (g' ≫ π); infer_instance
    have : PureRelativeDimension 0 g' := PureRelativeDimension.pullback_fst π g
    have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (X' ↘ Spec (.of k))
    let i : Spec (.of k) ⟶ projectiveLine k := projectiveLine.infinitySection k
    have : Scheme.Hom.IsOver i (Spec (.of k)) :=
      ⟨(projectiveLine.infinitySection_over k).trans (specOverSpec_self_eq_id k).symm⟩
    let α : ChowGroup (projectiveLine k) 0 :=
      properPushforward k i (fundamentalClass (Spec (.of k)) mem_pointsOfDimension_zero_of_unique)
    flatPullback k 0 g (properPushforward k π α) =
        properPushforward k f' (flatPullback k 0 g' α) ∧
      flatPullback k 0 g (properPushforward k π α) =
        (2 : ℤ) • ChowGroup.pushforward (dualNumberReduction k)
          (fundamentalClass (Spec (.of k)) mem_pointsOfDimension_zero_of_unique) ∧
      flatPullback k 0 g (properPushforward k π α) ≠ 0 ∧
      flatPullback k 0 g (properPushforward k π α) ≠
        ChowGroup.pushforward (dualNumberReduction k)
          (fundamentalClass (Spec (.of k)) mem_pointsOfDimension_zero_of_unique) := by
  intro π g X' g' f' _ _ _ _ _ _ _ _ _ _ i _ α
  have hbc := flatPullback_properPushforward_of_isPullback k 0 π g (IsPullback.of_hasPullback π g) α
  have hpi : properPushforward k π α =
      fundamentalClass (Spec (.of k)) mem_pointsOfDimension_zero_of_unique := by
    have := isProper_specOverSpec_self k
    rw [spec_chowGroup_eq_smul_fundamentalClass k (properPushforward k π α),
      ← chowDegree_spec_field k, chowDegree_properPushforward k π,
      (chowDegree_projectiveLine_infinity k).1, one_zsmul]
  have hfund := flatPullback_fundamentalClass_of_isThickening k 0 g (dualNumberReduction k)
    mem_pointsOfDimension_zero_of_unique mem_pointsOfDimension_zero_of_unique
    mem_pointsOfDimension_zero_of_unique
  have heq2 : flatPullback k 0 g (properPushforward k π α) =
      (2 : ℤ) • ChowGroup.pushforward (dualNumberReduction k)
        (fundamentalClass (Spec (.of k)) mem_pointsOfDimension_zero_of_unique) := by
    rw [hpi, hfund, fundamentalClass_spec_dualNumber_eq_two_smul k]
  refine ⟨hbc, heq2, fun h0 ↦ ?_, by rw [hpi, hfund]; exact
    fundamentalClass_spec_dualNumber_ne_pushforward k⟩
  have h2 := congrArg (ChowGroup.equivIntOfUnique (Spec (.of (DualNumber k)))) (heq2.symm.trans h0)
  rw [map_zero, map_zsmul, fundamentalClass_eq_primeCycle_of_isIntegral,
    ChowGroup.pushforward_cycleClass, ChowGroup.equivIntOfUnique_cycleClass] at h2
  have hval : (cyclesPushforward (dualNumberReduction k)
      ⟨AlgebraicCycle.primeCycle (genericPoint (Spec (.of k))),
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr
          (mem_pointsOfDimension_zero_of_subsingleton (genericPoint (Spec (.of k))))⟩).1
      default = 1 := by
    rw [← Unique.eq_default (dualNumberReduction k (genericPoint (Spec (.of k)))),
      cyclesPushforward_apply]
    exact AlgebraicCycle.primeCycle_apply_self _
  rw [hval, smul_eq_mul, mul_one] at h2
  exact absurd h2 (by decide)

/-- **Positive-relative-dimension proper–flat base-change witness on `ℙ¹_k ⟶ Spec k` along
`Spec k[T] ⟶ Spec k`.** Pulling back `π : ℙ¹_k ⟶ Spec k` along `p = specPolynomialProj k`
(`d = 1`), on `α = (i_∞)_*[Spec k] ∈ CH_0(ℙ¹_k)` we have
`p^*(π_* α) = π'_*(p'^* α) = [Spec k[T]] ≠ 0` in `CH_1(Spec k[T])`. -/
theorem flatPullback_properPushforward_projectiveLine_polynomial_witness :
    let π : projectiveLine k ⟶ Spec (.of k) := projectiveLine k ↘ Spec (.of k)
    let p : Spec (.of k[X]) ⟶ Spec (.of k) := specPolynomialProj k
    let X' : Scheme.{u} := pullback π p
    let g' : X' ⟶ projectiveLine k := pullback.fst π p
    let f' : X' ⟶ Spec (.of k[X]) := pullback.snd π p
    let _ : Scheme.Over X' (Spec (.of k)) := ⟨g' ≫ π⟩
    have : Flat p := flat_specPolynomialProj k
    have : PureRelativeDimension 1 p := pureRelativeDimension_specPolynomialProj k
    have : LocallyOfFiniteType p := by
      rw [show p = Spec.map (CommRingCat.ofHom (algebraMap k k[X])) from specPolynomialProj_def k]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    have : Scheme.Hom.IsOver π (Spec (.of k)) := isOver_structureMorphism k (projectiveLine k)
    have : Scheme.Hom.IsOver p (Spec (.of k)) :=
      ⟨by simp [p, specPolynomialProj_def, specOverSpec_over]⟩
    have : Scheme.Hom.IsOver g' (Spec (.of k)) := ⟨rfl⟩
    have : Scheme.Hom.IsOver f' (Spec (.of k)) := ⟨by
      change f' ≫ (Spec (.of k[X]) ↘ Spec (.of k)) = g' ≫ π
      rw [specOverSpec_over, ← specPolynomialProj_def]
      exact pullback.condition.symm⟩
    have : LocallyOfFiniteType (Spec (.of k[X]) ↘ Spec (.of k)) := by
      rw [specOverSpec_over, ← specPolynomialProj_def]; exact ‹LocallyOfFiniteType p›
    have : IsProper f' :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback π p)
        (inferInstance : IsProper π)
    have : Flat g' :=
      Flat.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback π p).flip
        (inferInstance : Flat p)
    have : LocallyOfFiniteType (X' ↘ Spec (.of k)) := by
      change LocallyOfFiniteType (g' ≫ π); infer_instance
    have : PureRelativeDimension 1 g' := PureRelativeDimension.pullback_fst π p
    have : IsLocallyNoetherian (Spec (.of k[X])) := LocallyOfFiniteType.isLocallyNoetherian p
    have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (X' ↘ Spec (.of k))
    let i : Spec (.of k) ⟶ projectiveLine k := projectiveLine.infinitySection k
    have : Scheme.Hom.IsOver i (Spec (.of k)) :=
      ⟨(projectiveLine.infinitySection_over k).trans (specOverSpec_self_eq_id k).symm⟩
    let α : ChowGroup (projectiveLine k) 0 :=
      properPushforward k i (fundamentalClass (Spec (.of k)) mem_pointsOfDimension_zero_of_unique)
    let hdimA : ∀ x : Spec (.of k[X]), coheight x = 0 →
        x ∈ pointsOfDimension (Spec (.of k[X])) 1 := fun x hx ↦ by
      rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp hx),
        pointsOfDimension_spec_polynomial_one]; exact Set.mem_singleton _
    flatPullback k 1 p (properPushforward k π α) =
        properPushforward k f' (flatPullback k 1 g' α) ∧
      flatPullback k 1 p (properPushforward k π α) =
        fundamentalClass (Spec (.of k[X])) hdimA ∧
      flatPullback k 1 p (properPushforward k π α) ≠ 0 := by
  intro π p X' g' f' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i _ α hdimA
  have hbc := flatPullback_properPushforward_of_isPullback k 1 π p (IsPullback.of_hasPullback π p) α
  have hpi : properPushforward k π α =
      fundamentalClass (Spec (.of k)) mem_pointsOfDimension_zero_of_unique := by
    have := isProper_specOverSpec_self k
    rw [spec_chowGroup_eq_smul_fundamentalClass k (properPushforward k π α),
      ← chowDegree_spec_field k, chowDegree_properPushforward k π,
      (chowDegree_projectiveLine_infinity k).1, one_zsmul]
  have hfund := flatPullback_fundamentalClass_of_isIntegral k 1 p
    mem_pointsOfDimension_zero_of_unique hdimA
  have heq : flatPullback k 1 p (properPushforward k π α) =
      fundamentalClass (Spec (.of k[X])) hdimA := by rw [hpi, hfund]
  refine ⟨hbc, heq, fun h0 ↦ ?_⟩
  have htop := chowGroupTopEquivInt_fundamentalClass_of_isIntegral k
    (topologicalKrullDim_spec_polynomial k) hdimA
  rw [← heq, h0, map_zero] at htop
  exact zero_ne_one htop

end Witnesses

end AlgebraicGeometry.Chow
