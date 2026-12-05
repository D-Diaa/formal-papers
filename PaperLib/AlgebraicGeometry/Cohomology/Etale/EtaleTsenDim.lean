/- Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Unramified.LocalRing
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.GaloisEtaleSpec
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.SchemeHilbert90
import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.EtaleFilteredLimit
import PaperLib.FieldTheory.IsAlgClosed.BrauerC1
import PaperLib.FieldTheory.IsAlgClosed.TsenLang
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Torsion
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.StrictHenselization.Field
/-! # Tsen–Lang Cohomological Dimension, Artin Semi-Perversity, and Ground Realizations
Establishes unconditionally on `X.smallEtaleTopology` under standard Lean axioms: (1) purely
inseparable invariance of absolute Galois groups, algebraic permanence of `cd_ℓ`, and
`L ⊗_K K(X) ≃ₐ[L] L(X)`; (2) Tsen–Lang `C_r` cohomological dimension bounds
`cd_ℓ(G_L) ≤ cd_ℓ(G_K) + d` and generic-point small-étale vanishing for fields of bounded
transcendence degree and function fields of finite-type domains; (3) Artin semi-perversity
(SGA 4 XIV §3.1) and closed-support vanishing steps; (4) closed ground realizations over
`AlgebraicClosure ℚ` and sharpness counterexamples (`ℙ¹` non-finite `R² ≠ 0`, `j_*` vs `j_!`).
References: SGA 4 VIII, X & XIV (LNM 270/305, 1972–1973); Milne (1980); Lang (1952). -/
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme PaperLib.EtaleCohomology PaperLib.AlgebraicGeometry.Cohomology
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open Category (assoc id_comp comp_id)
open scoped AlgebraicGeometry.Scheme ZeroObject _root_.Polynomial TensorProduct IntermediateField
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private abbrev crH := @CommRingCat.ofHom.{u}

private abbrev ptEt := @Scheme.pointSmallEtale.{u}

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePullback Ab.{u}

private local instance instHasExtEtaleTsenDim (X : Scheme.{u}) : HasExt.{u} (EtSh.{u} X) :=
  inferInstance

private def pullbackIsoCohAddEquiv {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y)
    (e : X₁ ≅ X₂) (he : e.hom ≫ f₂ = f₁) (F : EtSh.{u} Y) (q : ℕ) :
    ((eB f₁).obj F).H q ≃+ ((eB f₂).obj F).H q :=
  (((Sheaf.functorH X₁.smallEtaleTopology q).mapIso ((smallEtalePullbackEq he.symm).app F ≪≫
    (smallEtalePullbackComp e.hom f₂).app F)).addCommGroupIsoToAddEquiv).trans
    (AddEquiv.ofBijective _ (e.hom.bijective_smallEtaleCohomologyPullback ((eB f₂).obj F) q)).symm
/-! ### Section 1: Unconditional Tsen–Lang $C_r$ Generic-Point Galois Cohomology Vanishing -/
section TsenLangGenericVanishing
private lemma continuous_restrictScalars_gal {K E L : Type u} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L] [Algebra.IsAlgebraic K L] :
    Continuous (fun g : Gal(L/E) ↦ (g.restrictScalars K : Gal(L/K))) := by
  let φ : Gal(L/E) →* Gal(L/K) := ⟨⟨fun g ↦ g.restrictScalars K, rfl⟩, fun _ _ ↦ rfl⟩
  refine continuous_of_continuousAt_one φ (continuousAt_def.mpr fun N hN ↦ ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN; obtain ⟨M, hM, hMN⟩ := hN
  have hfg : Algebra.EssFiniteType K M := inferInstance
  rw [IntermediateField.essFiniteType_iff, IntermediateField.fg_def] at hfg
  obtain ⟨t, ht, rfl⟩ := hfg; rw [krullTopology_mem_nhds_one_iff]; have : Finite t := ht.to_subtype
  refine ⟨IntermediateField.adjoin E (t : Set L),
    IntermediateField.finiteDimensional_adjoin fun y _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := K) y).tower_top E |>.isIntegral, fun g hg ↦ hMN ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  have hle : (IntermediateField.adjoin K (t : Set L)).toSubfield ≤
      (IntermediateField.adjoin E (t : Set L)).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro z (⟨c, rfl⟩ | hz)
    · rw [IsScalarTower.algebraMap_apply K E L]; exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin E _ hz
  exact fun y hy ↦ hg y (hle hy)

private lemma galConj_continuous {K L₁ L₂ : Type u} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [Algebra.IsAlgebraic K L₂]
    (e : L₁ ≃ₐ[K] L₂) : Continuous (fun σ : Gal(L₂/K) ↦ (e.trans σ).trans e.symm) := by
  let m : Gal(L₂/K) →* Gal(L₁/K) :=
    { toFun σ := (e.trans σ).trans e.symm
      map_one' := AlgEquiv.ext fun _ ↦ by simp [AlgEquiv.trans_apply]
      map_mul' _ _ := AlgEquiv.ext fun _ ↦ by simp [AlgEquiv.trans_apply] }
  refine continuous_of_continuousAt_one m (continuousAt_def.mpr fun N hN ↦ ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN; obtain ⟨M, hM, hMN⟩ := hN
  have hfg : Algebra.EssFiniteType K M := inferInstance
  rw [IntermediateField.essFiniteType_iff, IntermediateField.fg_def] at hfg
  obtain ⟨t, ht, rfl⟩ := hfg; rw [krullTopology_mem_nhds_one_iff]
  have : Finite (e '' t) := (ht.image e).to_subtype
  refine ⟨IntermediateField.adjoin K (e '' t), IntermediateField.finiteDimensional_adjoin
    fun y _ ↦ Algebra.IsIntegral.isIntegral y, fun σ hσ ↦ hMN ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢; intro y hy
  let fix : Subfield L₁ :=
    { carrier := {x | m σ x = x}, one_mem' := map_one _, zero_mem' := map_zero _
      mul_mem' := fun ha hb ↦ by change m σ (_ * _) = _; rw [map_mul, ha, hb]
      add_mem' := fun ha hb ↦ by change m σ (_ + _) = _; rw [map_add, ha, hb]
      neg_mem' := fun ha ↦ by change m σ (-_) = _; rw [map_neg, ha]
      inv_mem' := fun _ ha ↦ by change m σ _⁻¹ = _; rw [map_inv₀, ha] }
  have hle : (IntermediateField.adjoin K (t : Set L₁)).toSubfield ≤ fix := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]; rintro z (⟨c, rfl⟩ | hz)
    · exact (m σ).commutes c
    · change e.symm (σ (e z)) = z
      rw [hσ _ (IntermediateField.subset_adjoin K _ ⟨z, hz, rfl⟩), e.symm_apply_apply]
  exact hle hy

/-- Purely inseparable invariance of the absolute Galois group: if `E / K` is purely inseparable,
then `G_E ≃ₜ* G_K` as topological groups. -/
@[expose] def absoluteGaloisGroupEquivOfIsPurelyInseparable {K E : Type u} [Field K] [Field E]
    [Algebra K E] [IsPurelyInseparable K E] :
    TauCeti.AbsoluteGaloisGroup E ≃ₜ* TauCeti.AbsoluteGaloisGroup K :=
  let _ : Algebra.IsAlgebraic K E := IsPurelyInseparable.isAlgebraic K E
  let ΩE := AlgebraicClosure E
  let eA : AlgebraicClosure K ≃ₐ[K] ΩE := IsAlgClosure.equiv K (AlgebraicClosure K) ΩE
  let m1 : Gal(ΩE/E) ≃* Gal(ΩE/K) :=
    { toFun g := g.restrictScalars K
      invFun σ :=
        { σ.toRingEquiv with
          commutes' x := by
            let q := ringExpChar K
            have : ExpChar ΩE q := expChar_of_injective_algebraMap (algebraMap K ΩE).injective q
            obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem K q x
            exact (iterateFrobenius ΩE q n).injective (by
              change (σ (algebraMap E ΩE x)) ^ q ^ n = (algebraMap E ΩE x) ^ q ^ n
              rw [← map_pow, ← map_pow, ← ha, ← IsScalarTower.algebraMap_apply K E ΩE,
                σ.commutes]) }
      left_inv _ := rfl, right_inv _ := rfl, map_mul' _ _ := rfl }
  let e1 : Gal(ΩE/E) ≃ₜ* Gal(ΩE/K) :=
    { m1 with
      continuous_toFun := by exact continuous_restrictScalars_gal
      continuous_invFun := by
        exact (Continuous.homeoOfEquivCompactToT2 (f := m1.toEquiv)
          continuous_restrictScalars_gal).symm.continuous }
  let e2 : Gal(ΩE/K) ≃ₜ* Gal(AlgebraicClosure K/K) :=
    { toFun σ := (eA.trans σ).trans eA.symm, invFun τ := (eA.symm.trans τ).trans eA
      left_inv _ := AlgEquiv.ext fun _ ↦ by simp [AlgEquiv.trans_apply]
      right_inv _ := AlgEquiv.ext fun _ ↦ by simp [AlgEquiv.trans_apply]
      map_mul' _ _ := AlgEquiv.ext fun _ ↦ by simp [AlgEquiv.trans_apply]
      continuous_toFun := by exact galConj_continuous eA
      continuous_invFun := by exact galConj_continuous eA.symm }
  (TauCeti.separableClosureRestrictEquiv E ΩE).symm.trans
    ((e1.trans e2).trans (TauCeti.separableClosureRestrictEquiv K (AlgebraicClosure K)))

open TauCeti.ContinuousCohomology in
private lemma cdAt_congr {p : ℕ} {G H : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H) :
    TauCeti.cohomologicalDimensionAt.{u} p G = TauCeti.cohomologicalDimensionAt.{u} p H := by
  have hle : ∀ {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group B]
      [TopologicalSpace B] [IsTopologicalGroup B], (A ≃ₜ* B) →
      TauCeti.cohomologicalDimensionAt.{u} p A ≤ TauCeti.cohomologicalDimensionAt.{u} p B := by
    intro A B _ _ _ _ _ _ f
    induction hcd : TauCeti.cohomologicalDimensionAt.{u} p B using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      rw [TauCeti.cohomologicalDimensionAt_le_iff, TauCeti.cohomologicalDimensionLE_iff]
      intro M _ _ _ _ _ hM i hi
      let _ : DistribMulAction B M := DistribMulAction.compHom M (f.symm : B →* A)
      have : ContinuousSMul B M := ⟨(continuous_smul (M := A) (X := M)).comp
        ((f.symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩
      have := TauCeti.cohomologicalDimensionLE_iff.mp
        ((TauCeti.cohomologicalDimensionAt_le_iff p B n).mp hcd.le) M hM i hi
      exact subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv f
        (LinearEquiv.refl ℤ M) (fun _ _ ↦ by simp [MulAction.compHom_smul_def]) i
  exact (hle e).antisymm (hle e.symm)

/-- **Algebraic permanence of cohomological dimension**: if `E / K` is algebraic, then
`cd_ℓ(G_E) ≤ cd_ℓ(G_K)` for every `ℓ : ℕ`. -/
theorem cohomologicalDimensionAt_le_of_isAlgebraic {K E : Type u} [Field K] [Field E]
    [Algebra K E] [Algebra.IsAlgebraic K E] (ℓ : ℕ) :
    TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup E) ≤
      TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup K) := by
  let S := separableClosure K E
  have : IsPurelyInseparable S E := separableClosure.isPurelyInseparable K E
  rw [cdAt_congr (absoluteGaloisGroupEquivOfIsPurelyInseparable (K := S) (E := E))]
  obtain ⟨σ⟩ : Nonempty (S →ₐ[K] SeparableClosure K) := ⟨(IsSepClosed.lift : S →ₐ[K] _)⟩
  rw [cdAt_congr (TauCeti.absoluteGaloisGroupEquivFixingSubgroup K S σ)]
  exact TauCeti.cohomologicalDimensionAt_le_of_isClosed
    (InfiniteGalois.fixingSubgroup_isClosed σ.fieldRange)

/-- Functorial ring homomorphism `K(X) →+* L(X)` induced by a field extension `L / K`. -/
@[expose] def ratFuncMapRingHom (K L : Type u) [Field K] [Field L] [Algebra K L] :
    RatFunc K →+* RatFunc L :=
  IsLocalization.map (M := nonZeroDivisors K[X]) (T := nonZeroDivisors L[X])
    (RatFunc L) (Polynomial.mapRingHom (algebraMap K L)) fun p hp ↦
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hp
        (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective (by simpa using h0))

private lemma ratFuncMapRingHom_algebraMap (K L : Type u) [Field K] [Field L] [Algebra K L]
    (p : K[X]) :
    ratFuncMapRingHom K L (algebraMap K[X] (RatFunc K) p) =
      algebraMap L[X] (RatFunc L) (p.map (algebraMap K L)) :=
  IsLocalization.map_eq _ p

private lemma polyEquivTensor'_monomial (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]
    (n : ℕ) (a : L) :
    _root_.polyEquivTensor' K L (Polynomial.monomial n a) = a ⊗ₜ[K] Polynomial.monomial n 1 :=
  (_root_.polyEquivTensor' K L).symm.injective (by
    rw [AlgEquiv.symm_apply_apply, _root_.coe_polyEquivTensor'_symm,
      _root_.polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.smul_eq_C_mul,
      Polynomial.map_monomial, map_one, Polynomial.C_mul_monomial, mul_one])

/-- For an algebraic field extension `L / K`, `L ⊗_K K(X) ≃ₐ[L] L(X)`. -/
@[expose] def ratFuncTensorAlgEquiv (K L : Type u) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : L ⊗[K] RatFunc K ≃ₐ[L] RatFunc L :=
  let rfHom : RatFunc K →ₐ[K] RatFunc L :=
    { ratFuncMapRingHom K L with
      commutes' c := by
        change ratFuncMapRingHom K L (algebraMap K[X] (RatFunc K) (Polynomial.C c)) = _
        rw [ratFuncMapRingHom_algebraMap, Polynomial.map_C]; rfl }
  let φ : L ⊗[K] RatFunc K →ₐ[L] RatFunc L :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) rfHom (fun _ _ ↦ mul_comm _ _)
  AlgEquiv.ofBijective φ (by
    let toLR :=
      Algebra.TensorProduct.map (AlgHom.id K L) (IsScalarTower.toAlgHom K K[X] (RatFunc K))
    have hφP (P : L[X]) :
        φ (toLR (_root_.polyEquivTensor' K L P)) = algebraMap L[X] (RatFunc L) P := by
        induction P using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add, hp, hq]
        | monomial n a =>
          rw [polyEquivTensor'_monomial]
          change algebraMap L (RatFunc L) a * ratFuncMapRingHom K L
            (algebraMap K[X] (RatFunc K) (Polynomial.monomial n 1)) = _
          rw [ratFuncMapRingHom_algebraMap, Polynomial.map_monomial, map_one,
            IsScalarTower.algebraMap_apply L L[X] (RatFunc L), ← map_mul,
            show algebraMap L L[X] a = Polynomial.C a from rfl, Polynomial.C_mul_monomial, mul_one]
    have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      have hclear (w : L ⊗[K] RatFunc K) : ∃ (d : K[X]) (_ : d ≠ 0) (P : L[X]),
          (1 : L) ⊗ₜ[K] (algebraMap K[X] (RatFunc K) d) * w =
            toLR (_root_.polyEquivTensor' K L P) := by
        induction w using TensorProduct.inductionOn with
        | tmul a f =>
          obtain ⟨p, ⟨d, hd⟩, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors K[X]) f
          refine ⟨d, nonZeroDivisors.ne_zero hd, Polynomial.C a * p.map (algebraMap K L), ?_⟩
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, IsLocalization.mk'_spec' _ p ⟨d, hd⟩,
            show _root_.polyEquivTensor' K L (Polynomial.C a * p.map (algebraMap K L)) =
              a ⊗ₜ[K] p from (_root_.polyEquivTensor' K L).symm.injective (by
                rw [AlgEquiv.symm_apply_apply, _root_.coe_polyEquivTensor'_symm,
                  _root_.polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.smul_eq_C_mul])]; rfl
        | add x y hx hy =>
          obtain ⟨d₁, hd₁, P₁, hP₁⟩ := hx; obtain ⟨d₂, hd₂, P₂, hP₂⟩ := hy
          refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂,
            P₁ * d₂.map (algebraMap K L) + P₂ * d₁.map (algebraMap K L), ?_⟩
          have hmul (d : K[X]) (P : L[X]) : ((1 : L) ⊗ₜ[K] algebraMap K[X] (RatFunc K) d) *
              toLR (_root_.polyEquivTensor' K L P) =
              toLR (_root_.polyEquivTensor' K L (P * d.map (algebraMap K L))) := by
            rw [map_mul, show _root_.polyEquivTensor' K L (d.map (algebraMap K L)) = 1 ⊗ₜ[K] d from
              (_root_.polyEquivTensor' K L).symm.injective (by
                rw [AlgEquiv.symm_apply_apply, _root_.coe_polyEquivTensor'_symm,
                  _root_.polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]), map_mul, mul_comm]
            rfl
          have h12 : (1 : L) ⊗ₜ[K] algebraMap K[X] (RatFunc K) (d₁ * d₂) =
              ((1 : L) ⊗ₜ[K] algebraMap K[X] (RatFunc K) d₁) *
                ((1 : L) ⊗ₜ[K] algebraMap K[X] (RatFunc K) d₂) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
          calc (1 : L) ⊗ₜ[K] algebraMap K[X] (RatFunc K) (d₁ * d₂) * (x + y)
            _ = ((1 : L) ⊗ₜ[K] algebraMap K[X] (RatFunc K) d₂) *
                  (((1 : L) ⊗ₜ[K] algebraMap K[X] (RatFunc K) d₁) * x) +
                ((1 : L) ⊗ₜ[K] algebraMap K[X] (RatFunc K) d₁) *
                  (((1 : L) ⊗ₜ[K] algebraMap K[X] (RatFunc K) d₂) * y) := by rw [h12]; ring
            _ = toLR (_root_.polyEquivTensor' K L
                  (P₁ * d₂.map (algebraMap K L) + P₂ * d₁.map (algebraMap K L))) := by
                rw [hP₁, hP₂, hmul d₂ P₁, hmul d₁ P₂, ← map_add, ← map_add]
      obtain ⟨d, hd, P, hP⟩ := hclear z
      have hP0 : P = 0 := RatFunc.algebraMap_injective L (by
        rw [← hφP, ← hP, map_mul, hz, mul_zero, map_zero])
      rw [hP0, map_zero, map_zero] at hP
      exact (isUnit_iff_exists_inv.mpr ⟨(1 : L) ⊗ₜ[K] (algebraMap K[X] (RatFunc K) d)⁻¹, by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero hd)]; rfl⟩).mul_right_eq_zero.mp hP
    have hsurj : Function.Surjective φ := fun f ↦ by
      classical
      obtain ⟨p, ⟨q, hq⟩, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors L[X]) f
      let E : IntermediateField K L := IntermediateField.adjoin K
        ((p.support.image p.coeff ∪ q.support.image q.coeff : Finset L) : Set L)
      have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
      let imgE : RatFunc K ⊗[K] E →ₐ[K] L ⊗[K] RatFunc K :=
        (Algebra.TensorProduct.map E.val (AlgHom.id K (RatFunc K))).comp
          (Algebra.TensorProduct.comm K (RatFunc K) E).toAlgHom
      have himg : Function.Injective imgE :=
        (Module.Flat.rTensor_preserves_injective_linearMap E.val.toLinearMap E.val.injective).comp
          (Algebra.TensorProduct.comm K (RatFunc K) E).injective
      have : IsDomain (RatFunc K ⊗[K] E) :=
        (hinj.comp himg).isDomain (φ.toRingHom.comp imgE.toRingHom)
      have : Module.Finite (RatFunc K) (RatFunc K ⊗[K] E) :=
        Module.Finite.of_basis ((Module.finBasis K E).baseChange (RatFunc K))
      let _ : Field (RatFunc K ⊗[K] E) :=
        ((Algebra.IsIntegral.isField_iff_isField (R := RatFunc K) (S := RatFunc K ⊗[K] E)
          (algebraMap (RatFunc K) _).injective).mp (Field.toIsField (RatFunc K))).toField
      let liftP (r : L[X]) (hr : ∀ n ∈ r.support, r.coeff n ∈ E) : E[X] :=
        ⟨r.support, fun n ↦ ⟨r.coeff n, if hn : n ∈ r.support then hr n hn else
          (by rw [Polynomial.notMem_support_iff.mp hn]; exact E.zero_mem)⟩, fun n ↦ by
          simp only [Polynomial.mem_support_iff, ne_eq, Subtype.ext_iff, ZeroMemClass.coe_zero]⟩
      let pE := liftP p fun _ hn ↦ IntermediateField.subset_adjoin K _
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)))
      let qE := liftP q fun _ hn ↦ IntermediateField.subset_adjoin K _
        (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)))
      let toRE : E ⊗[K] K[X] →ₐ[K] RatFunc K ⊗[K] E :=
        (Algebra.TensorProduct.comm K E (RatFunc K)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id K E) (IsScalarTower.toAlgHom K K[X] (RatFunc K)))
      have hφE (P : E[X]) : φ (imgE (toRE (_root_.polyEquivTensor' K E P))) =
          algebraMap L[X] (RatFunc L) (P.map E.val.toRingHom) := by
        rw [← hφP]; congr 1; induction P using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
        | monomial n a =>
          rw [polyEquivTensor'_monomial, Polynomial.map_monomial, polyEquivTensor'_monomial]; rfl
      have hpE : pE.map E.val.toRingHom = p := by ext n; simp [pE, liftP]
      have hqE : qE.map E.val.toRingHom = q := by ext n; simp [qE, liftP]
      let pe := toRE (_root_.polyEquivTensor' K E pE)
      let qe := toRE (_root_.polyEquivTensor' K E qE)
      have hqe0 : qe ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hq (RatFunc.algebraMap_injective L <|
        by
        rw [← hqE, ← hφE qE]; change φ (imgE qe) = algebraMap L[X] (RatFunc L) 0
        rw [h0, map_zero, map_zero, map_zero])
      refine ⟨imgE (pe * qe⁻¹), (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
      symm; rw [Subtype.coe_mk, ← hqE, ← hφE qE, ← hpE, ← hφE pE, ← map_mul, ← map_mul]
      change φ (imgE (pe * qe⁻¹ * qe)) = φ (imgE pe); rw [mul_assoc, inv_mul_cancel₀ hqe0, mul_one]
    exact ⟨hinj, hsurj⟩)

/-- `ratFuncTensorAlgEquiv` sends `a ⊗ₜ 1` to `algebraMap L (RatFunc L) a`. -/
@[simp] theorem ratFuncTensorAlgEquiv_tmul_one (K L : Type u) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (a : L) :
    ratFuncTensorAlgEquiv K L (a ⊗ₜ[K] 1) = algebraMap L (RatFunc L) a :=
  (ratFuncTensorAlgEquiv K L).commutes a

/-- Purely inseparable extensions remain purely inseparable after adjoining an indeterminate. -/
theorem isPurelyInseparable_ratFunc_of_isPurelyInseparable {K E : Type u} [Field K] [Field E]
    [Algebra K E] [IsPurelyInseparable K E] :
    @IsPurelyInseparable (RatFunc K) (RatFunc E) _ _ (ratFuncMapRingHom K E).toAlgebra := by
  classical
  let _ : Algebra (RatFunc K) (RatFunc E) := (ratFuncMapRingHom K E).toAlgebra
  let q := ringExpChar K
  have : ExpChar (RatFunc K) q := expChar_of_injective_algebraMap (algebraMap K _).injective q
  have : ExpChar E q := expChar_of_injective_algebraMap (algebraMap K E).injective q
  have : ExpChar E[X] q := expChar_of_injective_algebraMap Polynomial.C_injective q
  have hpoly (p : E[X]) : ∃ n : ℕ, ∃ p₀ : K[X], p ^ q ^ n = p₀.map (algebraMap K E) := by
    choose fn fa hfa using fun c : E ↦ IsPurelyInseparable.pow_mem K q c
    let N := p.support.sup fun i ↦ fn (p.coeff i)
    have hcoeff (i : ℕ) : ∃ a : K, algebraMap K E a = (p.coeff i) ^ q ^ N := by
      by_cases hi : i ∈ p.support
      · exact ⟨(fa (p.coeff i)) ^ q ^ (N - fn (p.coeff i)), by rw [map_pow, hfa, ← pow_mul,
          ← pow_add, Nat.add_sub_of_le (Finset.le_sup (f := fun j ↦ fn (p.coeff j)) hi)]⟩
      · exact ⟨0, by rw [Polynomial.notMem_support_iff.mp hi,
          zero_pow (pow_ne_zero N (expChar_ne_zero K q)), map_zero]⟩
    choose g hg using hcoeff
    refine ⟨N, Polynomial.expand K (q ^ N) (⟨p.support, g, fun i ↦ by
      rw [Polynomial.mem_support_iff, ne_eq, ne_eq]
      exact ⟨fun hpi hgi ↦ hpi (eq_zero_of_pow_eq_zero (by rw [← hg i, hgi, map_zero])),
        fun hgi hpi ↦ hgi ((algebraMap K E).injective (by
          rw [hg i, hpi, zero_pow (pow_ne_zero N (expChar_ne_zero K q)), map_zero]))⟩⟩ : K[X]), ?_⟩
    have hexp (r : E[X]) : r ^ q ^ N =
        (Polynomial.expand E (q ^ N)) (r.map (iterateFrobenius E q N)) := by
      induction r using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [add_pow_expChar_pow, Polynomial.map_add, map_add, hp₁, hp₂]
      | monomial i c => rw [Polynomial.monomial_pow, Polynomial.map_monomial,
          Polynomial.expand_monomial, iterateFrobenius_def, mul_comm]
    rw [hexp p, Polynomial.map_expand]; congr 1; ext i
    simp only [Polynomial.coeff_map, iterateFrobenius_def]; exact (hg i).symm
  rw [isPurelyInseparable_iff_pow_mem (RatFunc K) q]; intro f
  obtain ⟨p, ⟨d, hd⟩, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors E[X]) f
  obtain ⟨np, p₀, hp₀⟩ := hpoly p; obtain ⟨nd, d₀, hd₀⟩ := hpoly d; let N := max np nd
  let p₁ := p₀ ^ q ^ (N - np); let d₁ := d₀ ^ q ^ (N - nd)
  have hp₁ : p ^ q ^ N = p₁.map (algebraMap K E) := by
    rw [Polynomial.map_pow, ← hp₀, ← pow_mul, ← pow_add, Nat.add_sub_of_le (le_max_left np nd)]
  have hd₁ : d ^ q ^ N = d₁.map (algebraMap K E) := by
    rw [Polynomial.map_pow, ← hd₀, ← pow_mul, ← pow_add, Nat.add_sub_of_le (le_max_right np nd)]
  have hd₁0 : d₁ ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hd
    (eq_zero_of_pow_eq_zero (by rw [hd₁, h0]; simp))
  refine ⟨N, IsLocalization.mk' (RatFunc K) p₁ ⟨d₁, mem_nonZeroDivisors_of_ne_zero hd₁0⟩, ?_⟩
  change ratFuncMapRingHom K E _ = _; unfold ratFuncMapRingHom
  refine (IsLocalization.map_mk' (S := RatFunc K) (Q := RatFunc E) _ p₁
    ⟨d₁, mem_nonZeroDivisors_of_ne_zero hd₁0⟩).trans ?_
  rw [← IsLocalization.mk'_pow]; apply IsLocalization.mk'_eq_iff_eq.mpr
  simp only [Polynomial.coe_mapRingHom, ← hp₁, ← hd₁, SubmonoidClass.coe_pow]

private lemma topRepHom_map_nsmul {R G : Type*} [Ring R] [TopologicalSpace R] [Monoid G]
    {A B : TopRep R G} (f : A ⟶ B) (n : ℕ) (x : A.V) : f.hom (n • x) = n • f.hom x :=
  map_nsmul f.hom.toContinuousLinearMap n x

private lemma topRepHom_map_zero {R G : Type*} [Ring R] [TopologicalSpace R] [Monoid G]
    {A B : TopRep R G} (f : A ⟶ B) : f.hom 0 = 0 := map_zero f.hom.toContinuousLinearMap

private lemma nsmul_id_apply {A : AddCommGrpCat.{u}} (n : ℕ) (x : A) : (n • 𝟙 A) x = n • x := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ k ih => rw [add_smul, one_smul, add_smul, one_smul]; exact congrArg (· + x) ih

private lemma nsmul_eq_zero_of_nsmul_id_eq_zero {A : AddCommGrpCat.{u}} {n : ℕ}
    (h : n • 𝟙 A = 0) (x : A) : n • x = 0 := by rw [← nsmul_id_apply n x, h]; rfl

private lemma nsmul_galoisStalk_eq_zero {L : Type u} [Field L] {F : EtSh.{u} (Spec (.of L))}
    {n : ℕ} (hF : IsNTorsionSheaf n F) (x : galoisStalk L (SeparableClosure L) F) : n • x = 0 := by
  let Φ := ptEt (specGeomPoint L (SeparableClosure L))
  let x' : (Φ.presheafFiber (A := Ab.{u})).obj F.obj := x; change n • x' = 0
  obtain ⟨U, u, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective x'
  rw [← map_nsmul, hF U s, map_zero]

private lemma sheafFiber_map_nsmul_id {L : Type u} [Field L] (F : EtSh.{u} (Spec (.of L))) (n : ℕ)
    (x : galoisStalk L (SeparableClosure L) F) :
    ((ptEt (specGeomPoint L (SeparableClosure L))).sheafFiber (A := Ab.{u})).map (n • 𝟙 F) x =
      n • x := by
  let Φ := ptEt (specGeomPoint L (SeparableClosure L))
  let x' : (Φ.presheafFiber (A := Ab.{u})).obj F.obj := x
  change (Φ.presheafFiber (A := Ab.{u})).map (n • 𝟙 F).hom x' = n • x'
  obtain ⟨U, u, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective x'
  have hnat := cH (Φ.toPresheafFiber_naturality (n • 𝟙 F).hom U u) s
  simp only [ConcreteCategory.comp_apply] at hnat
  refine hnat.trans ?_; change Φ.toPresheafFiber U u F.obj ((n • 𝟙 (F.obj.obj (op U))) s) = _
  rw [nsmul_id_apply, map_nsmul]

private lemma sheafFiber_map_zero {L : Type u} [Field L] (F : EtSh.{u} (Spec (.of L)))
    (x : galoisStalk L (SeparableClosure L) F) :
    ((ptEt (specGeomPoint L (SeparableClosure L))).sheafFiber (A := Ab.{u})).map (0 : F ⟶ F) x =
      0 := by
  have h0 : (0 : F ⟶ F) = 0 • 𝟙 F := (zero_smul ℕ (𝟙 F)).symm
  rw [h0, sheafFiber_map_nsmul_id, zero_smul]; rfl

private def discreteRepOfModule {G : Type u} [Group G] [TopologicalSpace G]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] : TauCeti.DiscreteRep.{0, u, u} ℤ G :=
  { V := M, continuousSMulRing := TauCeti.continuousSMul_of_discreteTopology
    smulCommClass := ⟨fun σ n x ↦ by
      have hnat (k : ℕ) : σ • (k • x) = k • (σ • x) := by
        induction k with | zero => simp | succ k ih => simp [add_smul, smul_add, ih]
      cases n with
      | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using hnat k
      | negSucc k => simpa only [negSucc_zsmul, smul_neg] using congrArg Neg.neg (hnat (k + 1))⟩ }

private def counitTopRepIso (L : Type u) [Field L] (M : Type u) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (TauCeti.AbsoluteGaloisGroup L) M]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup L) M] :
    galoisTopRep L (SeparableClosure L)
      ((etaleSheafOfDiscreteRep L (SeparableClosure L)).obj (discreteRepOfModule M)) ≅
    TauCeti.ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup L) M := by
  let G := TauCeti.AbsoluteGaloisGroup L; let Mrep := discreteRepOfModule (G := G) M
  let eC0 : (galoisStalkFunctor L (SeparableClosure L)).obj
      ((etaleSheafOfDiscreteRep L (SeparableClosure L)).obj Mrep) ≅ Mrep :=
    (eqToIso (by rw [← smallEtaleSheafEquivDiscreteRep_functor,
      ← smallEtaleSheafEquivDiscreteRep_inverse]; rfl)) ≪≫
    (smallEtaleSheafEquivDiscreteRep L (SeparableClosure L)).counitIso.app Mrep
  exact ((ObjectProperty.ι _).mapIso ((TauCeti.toSmoothDiscrete ℤ G).mapIso eC0)) ≪≫ Iso.refl _

private lemma specSheaf_hom_ext_of_stalk {L : Type u} [Field L]
    {F G : EtSh.{u} (Spec (.of L))} {φ ψ : F ⟶ G}
    (h : ∀ x : galoisStalk L (SeparableClosure L) F,
      ((ptEt (specGeomPoint L (SeparableClosure L))).sheafFiber (A := Ab.{u})).map φ x =
      ((ptEt (specGeomPoint L (SeparableClosure L))).sheafFiber (A := Ab.{u})).map ψ x) :
    φ = ψ := by
  have hfaith : (galoisStalkFunctor L (SeparableClosure L) ⋙
      TauCeti.toSmoothDiscrete ℤ (TauCeti.AbsoluteGaloisGroup L)).Faithful := by
    rw [← smallEtaleSheafEquivSmoothTopRep_functor]
    exact (smallEtaleSheafEquivSmoothTopRep L (SeparableClosure L)).faithful_functor
  apply hfaith.map_injective; apply ObjectProperty.hom_ext
  change galoisTopRepMap L (SeparableClosure L) φ = galoisTopRepMap L (SeparableClosure L) ψ
  rw [← cancel_epi (galoisTopRepIsoOfDiscreteModule L (SeparableClosure L) F).inv,
    ← cancel_mono (galoisTopRepIsoOfDiscreteModule L (SeparableClosure L) G).hom]
  apply TopRep.hom_ext; ext x
  exact (galoisTopRepMap_comp_iso_apply L (SeparableClosure L) φ x).trans
    ((h x).trans (galoisTopRepMap_comp_iso_apply L (SeparableClosure L) ψ x).symm)

private def etaleCohEquivDiscreteContCoh (L : Type u) [Field L] (F : EtSh.{u} (Spec (.of L)))
    (q : ℕ) : F.H q ≃+ continuousCohomology q (TauCeti.ofDiscreteModule ℤ
      (TauCeti.AbsoluteGaloisGroup L) (galoisStalk L (SeparableClosure L) F)) :=
  (etaleCohomologyEquivContCohomology L (SeparableClosure L) F q).trans
    (((TauCeti.ContinuousCohomology.continuousCohomologyFunctor (R := ℤ)
      (G := TauCeti.AbsoluteGaloisGroup L) q).mapIso
      (galoisTopRepIsoOfDiscreteModule L (SeparableClosure L) F)
      ).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv)

private def contCohIsoOfCounit (L : Type u) [Field L] (M : Type u) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (TauCeti.AbsoluteGaloisGroup L) M]
    [ContinuousSMul (TauCeti.AbsoluteGaloisGroup L) M] (q : ℕ) :
    ((etaleSheafOfDiscreteRep L (SeparableClosure L)).obj (discreteRepOfModule M)).H q ≃+
      continuousCohomology q (TauCeti.ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup L) M) :=
  (etaleCohomologyEquivContCohomology L (SeparableClosure L) _ q).trans
    (((TauCeti.ContinuousCohomology.continuousCohomologyFunctor (R := ℤ)
      (G := TauCeti.AbsoluteGaloisGroup L) q).mapIso (counitTopRepIso L M)
      ).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv)

/-- **Unconditional transcendence step for cohomological dimension**: for any field `K` and prime
`ℓ` invertible in `K`, `cd_ℓ(G_{K(X)}) ≤ cd_ℓ(G_K) + 1`. -/
theorem cohomologicalDimensionAt_ratFunc_le_add_one (K : Type u) [Field K] {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup (RatFunc K)) ≤
      TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup K) + 1 := by
  induction hcd : TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup K)
      using ENat.recTopCoe with
  | top => simp
  | coe r =>
    have hcdK : TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup K) ≤ r := hcd.le
    rw [← Nat.cast_one, ← Nat.cast_add,
      TauCeti.cohomologicalDimensionAt_le_iff_forall_finite_subsingleton_succ ℓ _
        (Fact.out : ℓ.Prime).ne_zero (r + 1)]
    intro M _ _ _ _ _ _ hM; let G := TauCeti.AbsoluteGaloisGroup (RatFunc K)
    let Mrep := discreteRepOfModule (G := G) M
    let F := (etaleSheafOfDiscreteRep (RatFunc K) (SeparableClosure (RatFunc K))).obj Mrep
    obtain ⟨k, hkF⟩ : ∃ k : ℕ, IsNTorsionSheaf (ℓ ^ k) F := by
      classical
      let _ := Fintype.ofFinite M; choose fk hfk using hM; let k := Finset.univ.sup fk
      have hMk (m : M) : (ℓ ^ k) • m = 0 := by
        have hle : fk m ≤ k := Finset.le_sup (Finset.mem_univ m)
        rw [← Nat.add_sub_of_le hle, pow_add, mul_comm, mul_smul, hfk m, smul_zero]
      let eStalk := (galoisTopRepIsoOfDiscreteModule (RatFunc K)
        (SeparableClosure (RatFunc K)) F).symm ≪≫ counitTopRepIso (RatFunc K) M
      have hSt0 (x : galoisStalk (RatFunc K) (SeparableClosure (RatFunc K)) F) :
          (ℓ ^ k) • x = 0 := by
        have hinj : Function.Injective eStalk.hom.hom := Function.LeftInverse.injective
          (g := eStalk.inv.hom) fun z ↦ cA (fun α : TauCeti.ofDiscreteModule ℤ G
            (galoisStalk (RatFunc K) (SeparableClosure (RatFunc K)) F) ⟶ _ ↦ α.hom z)
            eStalk.hom_inv_id
        exact hinj ((topRepHom_map_nsmul eStalk.hom (ℓ ^ k) x).trans
          ((hMk (eStalk.hom.hom x)).trans (topRepHom_map_zero eStalk.hom).symm))
      have hF0 : (ℓ ^ k) • 𝟙 F = 0 := specSheaf_hom_ext_of_stalk fun x ↦ by
        rw [sheafFiber_map_nsmul_id, sheafFiber_map_zero]; exact hSt0 x
      exact ⟨k, fun U s ↦ cH (cA (fun η : F ⟶ F ↦ η.hom.app (op U)) hF0) s⟩
    have hcdKs : TauCeti.cohomologicalDimensionAt.{u} ℓ
        (TauCeti.AbsoluteGaloisGroup (RatFunc (SeparableClosure K))) ≤ 1 := by
      let Ω := AlgebraicClosure K
      let _ : Algebra (RatFunc (SeparableClosure K)) (RatFunc Ω) :=
        (ratFuncMapRingHom (SeparableClosure K) Ω).toAlgebra
      have : IsPurelyInseparable (RatFunc (SeparableClosure K)) (RatFunc Ω) :=
        isPurelyInseparable_ratFunc_of_isPurelyInseparable (K := SeparableClosure K) (E := Ω)
      rw [cdAt_congr (absoluteGaloisGroupEquivOfIsPurelyInseparable
        (K := RatFunc (SeparableClosure K)) (E := RatFunc Ω)).symm]
      have : _root_.Field.IsC1 (RatFunc Ω) :=
        (PaperLib.Field.IsStrongCr.ratFunc_succ (r := 0) (K := Ω)).isCr.isC1
      exact PaperLib.Field.IsC1.cohomologicalDimensionAt_absoluteGaloisGroup_le_one (by
        simpa only [map_natCast] using hℓ.map ((algebraMap Ω (RatFunc Ω)).comp (algebraMap K Ω)))
    let f : Spec (.of (RatFunc K)) ⟶ Spec (.of K) := Spec.map (crH (algebraMap K (RatFunc K)))
    have hRF_sub : Subsingleton (F.H (r + 1 + 1)) := by
      refine subsingleton_smallEtaleH_of_forall_higherDirectImage f (r + 1 + 1) F fun p q hpq ↦ ?_
      let Rq := (f.smallEtaleHigherDirectImage q).obj F
      have hRq_tor : ∀ x : galoisStalk K (SeparableClosure K) Rq, (ℓ ^ k) • x = 0 :=
        nsmul_galoisStalk_eq_zero (isNTorsionSheaf_higherDirectImage f q hkF)
      by_cases hq2 : 2 ≤ q
      · have hstalk0 : Subsingleton (galoisStalk K (SeparableClosure K) Rq) := by
          let Rsh := TauCeti.StrictHenselization.algebra K (SeparableClosure K)
          let eT : RatFunc K ⊗[K] Rsh ≃ₐ[K] RatFunc (SeparableClosure K) :=
            ((Algebra.TensorProduct.congr (AlgEquiv.refl : RatFunc K ≃ₐ[K] RatFunc K)
              (TauCeti.StrictHenselization.algEquivOfField K (SeparableClosure K))).trans
              (Algebra.TensorProduct.comm K (RatFunc K) (SeparableClosure K))).trans
              ((ratFuncTensorAlgEquiv K (SeparableClosure K)).restrictScalars K)
          let ePb : Spec (.of (RatFunc (SeparableClosure K))) ≅
              pullback f (Spec.map (crH (algebraMap K Rsh)) ≫ 𝟙 (Spec (.of K))) :=
            Scheme.Spec.mapIso eT.toRingEquiv.toCommRingCatIso.op ≪≫
              (pullbackSpecIso K (RatFunc K) Rsh).symm ≪≫ pullback.congrHom rfl (comp_id _).symm
          let e0 : ((ptEt (specGeomPoint K (SeparableClosure K))).sheafFiber (A := Ab.{u})).obj Rq ≅
              ((ptEt (Spec.map (crH (algebraMap K (SeparableClosure K))) ≫ 𝟙 (Spec (.of K))))
                |>.sheafFiber (A := Ab.{u})).obj Rq := eqToIso (by rw [comp_id]; rfl)
          let e1 := e0.addCommGroupIsoToAddEquiv.trans (higherDirectImageStalkIsoStrictLocal
            (Ω := SeparableClosure K) f (𝟙 (Spec (.of K))) F q |>.addCommGroupIsoToAddEquiv)
          let e2 := pullbackIsoCohAddEquiv (pullback.fst f _) (ePb.hom ≫ pullback.fst f _)
            ePb.symm (by dsimp only [Iso.symm_hom]; rw [← assoc, ePb.inv_hom_id, id_comp]) F q
          let F' := ((ePb.hom ≫ pullback.fst f _).smallEtalePullback Ab.{u}).obj F
          let Ks := SeparableClosure K; let Ksf := RatFunc Ks
          have hF'tor : ∀ x : galoisStalk Ksf (SeparableClosure Ksf) F', (ℓ ^ k) • x = 0 :=
            nsmul_galoisStalk_eq_zero (isNTorsionSheaf_pullback _ hkF)
          have : Subsingleton (continuousCohomology q (TauCeti.ofDiscreteModule ℤ
              (TauCeti.AbsoluteGaloisGroup Ksf) (galoisStalk Ksf (SeparableClosure Ksf) F'))) :=
            TauCeti.cohomologicalDimensionLE_iff.mp ((TauCeti.cohomologicalDimensionAt_le_iff ℓ _ 1
              ).mp hcdKs) _ (fun x ↦ ⟨k, hF'tor x⟩) q (by omega)
          have := (etaleCohEquivDiscreteContCoh Ksf F' q).injective.subsingleton
          exact (e1.trans e2).injective.subsingleton
        have hid : 𝟙 Rq = 0 := specSheaf_hom_ext_of_stalk fun _ ↦ @Subsingleton.elim _ hstalk0 _ _
        have hzero : IsZero Rq :=
          ⟨fun _ ↦ ⟨⟨⟨0⟩, fun g ↦ (id_comp g).symm.trans ((cA (· ≫ g) hid).trans zero_comp)⟩⟩,
           fun _ ↦ ⟨⟨⟨0⟩, fun g ↦ (comp_id g).symm.trans ((cA (g ≫ ·) hid).trans comp_zero)⟩⟩⟩
        exact Sheaf.subsingleton_H_of_isZero hzero p
      · have : Subsingleton (continuousCohomology p (TauCeti.ofDiscreteModule ℤ
            (TauCeti.AbsoluteGaloisGroup K) (galoisStalk K (SeparableClosure K) Rq))) :=
          TauCeti.cohomologicalDimensionLE_iff.mp ((TauCeti.cohomologicalDimensionAt_le_iff ℓ _ r
            ).mp hcdK) _ (fun x ↦ ⟨k, hRq_tor x⟩) p (by omega)
        exact (etaleCohEquivDiscreteContCoh K Rq p).injective.subsingleton
    exact (contCohIsoOfCounit (RatFunc K) M (r + 1 + 1)).symm.injective.subsingleton

private lemma trdeg_le_pred_of_adjoin_transc {F L : Type u} [Field F] [Field L] [Algebra F L]
    {s : ℕ} {x : L} (hx : Transcendental F x) (htr : Algebra.trdeg F L ≤ ((s + 1 : ℕ) : Cardinal)) :
    Algebra.trdeg F⟮x⟯ L ≤ (s : Cardinal) := by
  have hsum : 1 + Algebra.trdeg F⟮x⟯ L ≤ ((s + 1 : ℕ) : Cardinal) := by
    rw [← Transcendental.trdeg_adjoin_eq_one hx, trdeg_add_eq (A := L) F F⟮x⟯]; exact htr
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp (by
    by_contra! hinf; exact Cardinal.natCast_lt_aleph0.not_ge
      ((hinf.trans (le_add_of_nonneg_left (OrderBot.bot_le (1 : Cardinal)))).trans hsum))
  rw [hk] at hsum ⊢
  exact Nat.cast_le.mpr (by have := Nat.cast_le.mp (show ((1 + k : ℕ) : Cardinal) ≤
    ((s + 1 : ℕ) : Cardinal) by simpa [Nat.cast_add] using hsum); omega)

/-- **Relative Tsen–Lang cohomological dimension bound**: if `Algebra.trdeg K L ≤ d` and `ℓ` is a
prime invertible in `K`, then `cd_ℓ(G_L) ≤ cd_ℓ(G_K) + d`. -/
theorem cohomologicalDimensionAt_le_of_trdeg_le {L : Type u} [Field L] :
    ∀ (d : ℕ) {K : Type u} [Field K] [Algebra K L],
      Algebra.trdeg K L ≤ (d : Cardinal) → ∀ {ℓ : ℕ} [Fact ℓ.Prime], IsUnit (ℓ : K) →
      TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup L) ≤
        TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup K) + d
  | 0, K, _, _, htr, ℓ, _, _ => by
    have : Algebra.IsAlgebraic K L :=
      trdeg_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by simpa only [Nat.cast_zero] using htr))
    simpa only [Nat.cast_zero, add_zero] using
      cohomologicalDimensionAt_le_of_isAlgebraic (K := K) (E := L) ℓ
  | d + 1, K, _, _, htr, ℓ, _, hℓ => by
    by_cases halg : Algebra.IsAlgebraic K L
    · exact (cohomologicalDimensionAt_le_of_isAlgebraic (K := K) (E := L) ℓ).trans le_self_add
    · obtain ⟨x, hx⟩ : ∃ x : L, Transcendental K x := by
        by_contra! hall; exact halg ⟨fun x ↦ not_not.mp (hall x)⟩
      let E : IntermediateField K L := K⟮x⟯
      have hℓE : IsUnit (ℓ : E) := by simpa only [map_natCast] using hℓ.map (algebraMap K E)
      have hE : TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup E) ≤
          TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup K) + 1 := by
        rw [cdAt_congr (RatFunc.algEquivOfTranscendental x hx).toRingEquiv.absoluteGaloisGroupCongr]
        exact cohomologicalDimensionAt_ratFunc_le_add_one K hℓ
      have hL := cohomologicalDimensionAt_le_of_trdeg_le d (K := E)
        (trdeg_le_pred_of_adjoin_transc hx htr) hℓE
      rw [Nat.cast_add, Nat.cast_one, add_comm (d : ENat) 1, ← add_assoc]
      exact hL.trans (add_le_add_left hE d)

/-- Over a separably closed field `Ω`, any field extension `K / Ω` of transcendence degree `≤ d`
satisfies `cd_ℓ(G_K) ≤ d` for every prime `ℓ` invertible in `Ω`. -/
theorem cohomologicalDimensionAt_le_of_isSepClosed_trdeg_le {Ω K : Type u} [Field Ω]
    [IsSepClosed Ω] [Field K] [Algebra Ω K] {d : ℕ} (htr : Algebra.trdeg Ω K ≤ (d : Cardinal))
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Ω)) :
    TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup K) ≤ d := by
  have h0 : TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup Ω) ≤ 0 := by
    rw [← Nat.cast_zero, TauCeti.cohomologicalDimensionAt_le_iff,
      TauCeti.cohomologicalDimensionLE_iff]
    intro M _ _ _ _ _ _ q hq; obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have := subsingleton_H_succ_spec_of_isSepClosed Ω
      ((etaleSheafOfDiscreteRep Ω (SeparableClosure Ω)).obj (discreteRepOfModule M)) q'
    exact (contCohIsoOfCounit Ω M (q' + 1)).symm.injective.subsingleton
  simpa using (cohomologicalDimensionAt_le_of_trdeg_le d htr hℓ).trans (add_le_add_left h0 d)

private lemma eq_zero_of_nsmul_eq_zero_of_primaryComponent_bot {A : Type*} [AddCommGroup A] :
    ∀ n : ℕ, n ≠ 0 → ∀ x : A, n • x = 0 →
      (∀ p : ℕ, p.Prime → p ∣ n → AddCommGroup.primaryComponent A p = ⊥) → x = 0 := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn x hnx hprim; rcases eq_or_ne n 1 with rfl | hn1
    · simpa using hnx
    · let p := n.minFac; have hp := Nat.minFac_prime hn1; have hpdvd := Nat.minFac_dvd n
      obtain ⟨b, c, hc, hcard⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
      have hbpos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ hc
        (by rw [hb0, pow_zero, one_mul] at hcard; exact hcard ▸ hpdvd)
      have hc0 : c ≠ 0 := fun h0 ↦ hn (by rw [hcard, h0, mul_zero])
      have hc_lt : c < n := calc c = 1 * c := (one_mul c).symm
        _ < p ^ b * c := Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt hbpos.ne')
          (Nat.pos_of_ne_zero hc0)
        _ = n := hcard.symm
      have hcx : c • x = 0 := by
        have hmem : c • x ∈ AddCommGroup.primaryComponent A p :=
          ⟨b, by rw [smul_smul, ← hcard, hnx]⟩
        rwa [hprim p hp hpdvd, AddSubgroup.mem_bot] at hmem
      exact ih c hc_lt hc0 x hcx fun q hq hqc ↦ hprim q hq (hqc.trans (hcard ▸ dvd_mul_left c _))

/-- **Tsen–Lang generic-point small-étale vanishing**: over a separably closed field `Ω`, for any
field extension `K / Ω` with `Algebra.trdeg Ω K ≤ d`, `l` invertible in `Ω`, and `l`-torsion
`F` on `(Spec K)_ét`, `H^q_ét(Spec K, F) = 0` for all `q > d`. -/
theorem subsingleton_smallEtaleH_spec_field_of_trdeg_le {Ω K : Type u} [Field Ω] [IsSepClosed Ω]
    [Field K] [Algebra Ω K] {d : ℕ} (htr : Algebra.trdeg Ω K ≤ (d : Cardinal))
    {l : ℕ} (hl : IsUnit (l : Ω))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (hF : IsNTorsionSheaf l F)
    {q : ℕ} (hq : d < q) : Subsingleton (F.H q) := by
  have hl0 : l ≠ 0 := fun h0 ↦ not_isUnit_zero (by rwa [h0, Nat.cast_zero] at hl)
  have htorM : IsAddTorsion (galoisStalk K (SeparableClosure K) F) := fun x ↦
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨l, Nat.pos_of_ne_zero hl0, nsmul_galoisStalk_eq_zero hF x⟩
  have hlH (x : F.H q) : l • x = 0 := by
    have hF0 : l • 𝟙 F = 0 := by apply Sheaf.hom_ext; ext V s; exact hF V.unop s
    have hmap (k : ℕ) : (Sheaf.functorH (Spec (.of K)).smallEtaleTopology q).map (k • 𝟙 F) =
        k • 𝟙 ((Sheaf.functorH (Spec (.of K)).smallEtaleTopology q).obj F) := by
      induction k with
      | zero => rw [zero_smul, zero_smul, Functor.map_zero]
      | succ k ih => rw [add_smul, one_smul, add_smul, one_smul, Functor.map_add, ih,
          (Sheaf.functorH (Spec (.of K)).smallEtaleTopology q).map_id]
    have h0 : l • 𝟙 ((Sheaf.functorH (Spec (.of K)).smallEtaleTopology q).obj F) = 0 := by
      rw [← hmap l, hF0, Functor.map_zero]
    exact nsmul_eq_zero_of_nsmul_id_eq_zero h0 x
  have hprim (p : ℕ) (hp : p.Prime) (hpl : p ∣ l) :
      AddCommGroup.primaryComponent (continuousCohomology q (TauCeti.ofDiscreteModule ℤ
        (TauCeti.AbsoluteGaloisGroup K) (galoisStalk K (SeparableClosure K) F))) p = ⊥ := by
    have : Fact p.Prime := ⟨hp⟩
    have hp_unit : IsUnit (p : Ω) := by
      obtain ⟨m, rfl⟩ := hpl; exact isUnit_of_mul_isUnit_left (by simpa [Nat.cast_mul] using hl)
    exact (TauCeti.cohomologicalDimensionAt_le_iff_torsion hp d).mp
      (cohomologicalDimensionAt_le_of_isSepClosed_trdeg_le htr hp_unit) _ htorM q hq
  have hsub (e : F.H q ≃+ continuousCohomology q (TauCeti.ofDiscreteModule ℤ
      (TauCeti.AbsoluteGaloisGroup K) (galoisStalk K (SeparableClosure K) F))) :
      Subsingleton (F.H q) := subsingleton_of_forall_eq 0 fun x ↦ e.injective <| by
    rw [map_zero]; exact eq_zero_of_nsmul_eq_zero_of_primaryComponent_bot l hl0 (e x)
      (by rw [← map_nsmul, hlH x, map_zero]) hprim
  exact hsub (etaleCohEquivDiscreteContCoh K F q)

/-- **Generic-point vanishing for function fields of finite-type `Ω`-domains**: for a finite-type
domain `A` over a separably closed field `Ω` with `ringKrullDim A ≤ d` and fraction field `K`,
`H^q_ét(Spec K, F) = 0` for every `l`-torsion sheaf `F` (`IsUnit (l : Ω)`) and `q > d`. -/
theorem subsingleton_smallEtaleH_functionField_of_ringKrullDim_le {Ω A K : Type u} [Field Ω]
    [IsSepClosed Ω] [CommRing A] [Algebra Ω A] [Algebra.FiniteType Ω A]
    [Field K] [Algebra A K] [Algebra Ω K] [IsScalarTower Ω A K] [IsFractionRing A K]
    {d : ℕ} (hdim : ringKrullDim A ≤ (d : WithBot ℕ∞)) {l : ℕ} (hl : IsUnit (l : Ω))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (hF : IsNTorsionSheaf l F)
    {q : ℕ} (hq : d < q) : Subsingleton (F.H q) := by
  have : IsDomain A := (IsFractionRing.injective A K).isDomain (algebraMap A K)
  have := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg Ω A
  have hsd : s ≤ d := by
    have hdim_s : ringKrullDim A = (s : WithBot ℕ∞) := by simpa [Nat.card_fin] using
      TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hinj hint
    rw [hdim_s] at hdim; exact_mod_cast hdim
  let _ : Algebra (MvPolynomial (Fin s) Ω) A := g.toRingHom.toAlgebra
  have : IsScalarTower Ω (MvPolynomial (Fin s) Ω) A :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have : FaithfulSMul (MvPolynomial (Fin s) Ω) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) Ω) A := ⟨hint⟩
  have h1 := lift_trdeg_add_eq Ω (MvPolynomial (Fin s) Ω) A
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero (R := MvPolynomial (Fin s) Ω) (A := A),
    Cardinal.lift_zero, add_zero, Cardinal.mk_fin] at h1
  have h2 := lift_trdeg_add_eq Ω A K
  rw [trdeg_eq_zero (R := A) (A := K), Cardinal.lift_zero, add_zero] at h2
  exact subsingleton_smallEtaleH_spec_field_of_trdeg_le (Ω := Ω) (K := K)
    ((Cardinal.lift_injective.{u, u} (by simpa using h2.symm.trans h1.symm)).le.trans
      (Nat.cast_le.mpr hsd)) hl F hF hq
end TsenLangGenericVanishing
/-! ### Section 2: Artin Semi-Perversity (SGA 4 XIV §3.1), Ground Realizations, and Sharpness -/
section SemiPerversityAndSharpness
/-- **Artin semi-perversity bound** (SGA 4 XIV §3.1): if `R^q π_* F = 0` for `q ≥ 2` and every
`l`-torsion sheaf on `S_ét` has vanishing `H^p` for `p > d_S`, then `H^p(S_ét, R^q π_* F) = 0`
whenever `p + q > d_S + 1`, and consequently `H^n(U_ét, F) = 0` for all `n > d_S + 1`. -/
theorem artin_semiPerversity_higherDirectImage {U S : Scheme.{u}} (π : U ⟶ S) {l dS : ℕ}
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (hF : IsNTorsionSheaf l F)
    (hfib : ∀ q : ℕ, 2 ≤ q → IsZero ((π.smallEtaleHigherDirectImage q).obj F))
    (hbase : ∀ (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}),
      IsNTorsionSheaf l G → ∀ p : ℕ, dS < p → Subsingleton (G.H p))
    {p q : ℕ} (hpq : dS + 1 < p + q) :
    Subsingleton (((π.smallEtaleHigherDirectImage q).obj F).H p) :=
  if hq2 : 2 ≤ q then Sheaf.subsingleton_H_of_isZero (hfib q hq2) p
  else hbase _ (isNTorsionSheaf_higherDirectImage π q hF) p (by omega)

/-- **Artin affine vanishing step**: under `artin_semiPerversity_higherDirectImage`, `H^n(U, F) = 0`
for all `n > d_S + 1`. -/
theorem artin_affine_vanishing_step {U S : Scheme.{u}} (π : U ⟶ S) {l dS : ℕ}
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (hF : IsNTorsionSheaf l F)
    (hfib : ∀ q : ℕ, 2 ≤ q → IsZero ((π.smallEtaleHigherDirectImage q).obj F))
    (hbase : ∀ (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}),
      IsNTorsionSheaf l G → ∀ p : ℕ, dS < p → Subsingleton (G.H p))
    {n : ℕ} (hn : dS + 1 < n) : Subsingleton (F.H n) :=
  subsingleton_smallEtaleH_of_forall_higherDirectImage π n F fun _ _ hpq ↦
    artin_semiPerversity_higherDirectImage π F hF hfib hbase (hpq.symm ▸ hn)

/-- **Support-dimension semi-perversity** (SGA 4 XIV §3.1): if each `R^q π_* F` is supported on
closed `i_q : Z_q ↪ S` with `H^p(Z_q, i_q^* R^q π_* F) = 0` (`p + q > d`), then `H^n(U, F) = 0`. -/
theorem artin_semiPerversity_of_closedSupport {U S : Scheme.{u}} (π : U ⟶ S) {d : ℕ}
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (hsupp : ∀ q : ℕ, ∃ (V Z : Scheme.{u}) (j : V ⟶ S) (i : Z ⟶ S)
      (_ : IsOpenImmersion j) (_ : IsClosedImmersion i), Set.range j = (Set.range i)ᶜ ∧
      IsZero ((j.smallEtalePullback AddCommGrpCat.{u}).obj
        ((π.smallEtaleHigherDirectImage q).obj F)) ∧
      ∀ p : ℕ, d < p + q → Subsingleton (((i.smallEtalePullback AddCommGrpCat.{u}).obj
        ((π.smallEtaleHigherDirectImage q).obj F)).H p)) :
    (∀ p q : ℕ, d < p + q → Subsingleton (((π.smallEtaleHigherDirectImage q).obj F).H p)) ∧
    (∀ n : ℕ, d < n → Subsingleton (F.H n)) := by
  have hterm : ∀ p q : ℕ, d < p + q →
      Subsingleton (((π.smallEtaleHigherDirectImage q).obj F).H p) := fun p q hpq ↦ by
    obtain ⟨_, _, j, i, _, _, hcompl, hzero, hZ⟩ := hsupp q; have := hZ p hpq
    exact (smallEtaleHIsoClosedSubschemeOfIsZeroPullback j i hcompl _ hzero p).injective
      |>.subsingleton
  exact ⟨hterm, fun n hn ↦ subsingleton_smallEtaleH_of_forall_higherDirectImage π n F
    fun _ _ hpq ↦ hterm _ _ (hpq.symm ▸ hn)⟩

private abbrev Qbar : Type := AlgebraicClosure ℚ

/-- **Ground realization (`Spec Qbar`)**: `H^{q+1}_ét(Spec (AlgebraicClosure ℚ), μ_2) = 0`. -/
theorem ground_spec_algClosed_acyclicity (q : ℕ) :
    Subsingleton (((Spec (.of (AlgebraicClosure ℚ))).smallEtaleMu 2).H (q + 1)) :=
  subsingleton_H_succ_spec_of_isSepClosed Qbar ((Spec (.of Qbar)).smallEtaleMu 2) q

/-- **Ground realization (finite double cover `t ↦ t^2` on `𝔸¹_{Qbar}`)**: the morphism
`Spec Qbar[X] ⟶ Spec Qbar[X]` induced by `X ↦ X^2` is finite, has vanishing higher direct images
`R^{q+1} f_* F = 0`, and induces `H^n(Spec Qbar[X], F) ≃+ H^n(Spec Qbar[X], f_* F)`. -/
theorem ground_finite_doubleCover_cohomology :
    let f : Spec (.of (AlgebraicClosure ℚ)[X]) ⟶ Spec (.of (AlgebraicClosure ℚ)[X]) :=
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval ((Polynomial.X : (AlgebraicClosure ℚ)[X]) ^ 2)).toRingHom)
    IsFinite f ∧
    ∀ (F : Sheaf (Spec (.of (AlgebraicClosure ℚ)[X])).smallEtaleTopology AddCommGrpCat.{0})
      (q n : ℕ), IsZero ((f.smallEtaleHigherDirectImage (q + 1)).obj F) ∧
      Nonempty (F.H n ≃+ ((f.smallEtalePushforward AddCommGrpCat.{0}).obj F).H n) := by
  intro f
  let φ : Qbar[X] →+* Qbar[X] := (Polynomial.aeval ((Polynomial.X : Qbar[X]) ^ 2)).toRingHom
  have hfin_mod : φ.Finite := by
    classical
    let m : Module Qbar[X] Qbar[X] := φ.toAlgebra.toModule
    change @Module.Finite Qbar[X] Qbar[X] _ _ m; rw [@Module.finite_def Qbar[X] Qbar[X] _ _ m]
    refine ⟨{(1 : Qbar[X]), Polynomial.X},
      (@Submodule.eq_top_iff' Qbar[X] Qbar[X] _ _ m _).mpr fun p ↦ ?_⟩
    induction p using Polynomial.induction_on' with
    | add a b ha hb => exact @Submodule.add_mem Qbar[X] Qbar[X] _ _ m _ _ _ ha hb
    | monomial n c =>
      have hC (k : ℕ) : φ (Polynomial.C c * Polynomial.X ^ k) =
          Polynomial.C c * Polynomial.X ^ (2 * k) := by
        simp [φ, Polynomial.aeval_C, Polynomial.aeval_X, ← pow_mul]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : Polynomial.monomial (k + k) c = @SMul.smul Qbar[X] Qbar[X] m.toSMul
            (Polynomial.C c * Polynomial.X ^ k) 1 := by
          change _ = φ _ * 1; rw [mul_one, hC, two_mul, Polynomial.C_mul_X_pow_eq_monomial]
        rw [h1]; exact @Submodule.smul_mem Qbar[X] Qbar[X] _ _ m _ _ _
          (@Submodule.subset_span Qbar[X] Qbar[X] _ _ m _ _ (by simp))
      · have h1 : Polynomial.monomial (2 * k + 1) c = @SMul.smul Qbar[X] Qbar[X] m.toSMul
            (Polynomial.C c * Polynomial.X ^ k) Polynomial.X := by
          change _ = φ _ * _; rw [hC, mul_assoc, ← pow_succ, Polynomial.C_mul_X_pow_eq_monomial]
        rw [h1]; exact @Submodule.smul_mem Qbar[X] Qbar[X] _ _ m _ _ _
          (@Submodule.subset_span Qbar[X] Qbar[X] _ _ m _ _ (by simp))
  have hf : IsFinite f := (IsFinite.SpecMap_iff _).mpr hfin_mod
  exact ⟨hf, fun F q n ↦ ⟨isZero_higherDirectImage_succ_of_isFinite f F q,
    ⟨(finitePushforwardCohomologyAddEquiv f F n).symm⟩⟩⟩

/-- **Ground realization (`𝔸¹ \ {0} ↪ 𝔸¹` localization exact sequence)**: for the complementary open
`j : Spec Qbar[X, X⁻¹] ↪ Spec Qbar[X]` and closed `i : Spec Qbar ↪ Spec Qbar[X]` at `0`,
`0 → j_! j^* F → F → i_* i^* F → 0` is short exact for every abelian sheaf `F`. -/
theorem ground_puncturedAffineLine_localization_exact :
    let j : Spec (.of (Localization.Away (Polynomial.X : (AlgebraicClosure ℚ)[X]))) ⟶
        Spec (.of (AlgebraicClosure ℚ)[X]) :=
      Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure ℚ)[X]
        (Localization.Away (Polynomial.X : (AlgebraicClosure ℚ)[X]))))
    let i : Spec (.of (AlgebraicClosure ℚ)) ⟶ Spec (.of (AlgebraicClosure ℚ)[X]) :=
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : AlgebraicClosure ℚ)))
    ∃ (_ : IsOpenImmersion j) (_ : IsClosedImmersion i) (hcompl : Set.range j = (Set.range i)ᶜ),
      ∀ (F : Sheaf (Spec (.of (AlgebraicClosure ℚ)[X])).smallEtaleTopology AddCommGrpCat.{0}),
        (openClosedLocalizationShortComplex j i hcompl F).ShortExact := by
  intro j i
  have hj : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (Polynomial.X : Qbar[X])
  have hsurj : Function.Surjective (Polynomial.evalRingHom (0 : Qbar)) := fun a ↦ ⟨.C a, by simp⟩
  have hi : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hsurj
  have hcompl : Set.range j = (Set.range i)ᶜ := by
    ext p; simp only [Set.mem_compl_iff]
    have hj_iff : p ∈ Set.range j ↔ (Polynomial.X : Qbar[X]) ∉ p.asIdeal := by
      change p ∈ Set.range (PrimeSpectrum.comap (algebraMap Qbar[X] _)) ↔ _
      rw [PrimeSpectrum.localization_away_comap_range
        (Localization.Away (Polynomial.X : Qbar[X])) Polynomial.X]; rfl
    have hi_iff : p ∈ Set.range i ↔ (Polynomial.X : Qbar[X]) ∈ p.asIdeal := by
      change p ∈ Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : Qbar))) ↔ _
      rw [_root_.range_comap_of_surjective _ _ hsurj]
      have hker : RingHom.ker (Polynomial.evalRingHom (0 : Qbar)) = Ideal.span {Polynomial.X} := by
        ext f; simp only [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
          Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact (show RingHom.ker (Polynomial.evalRingHom (0 : Qbar)) ≤ p.asIdeal ↔ _ by
        rw [hker, Ideal.span_singleton_le_iff_mem])
    rw [hj_iff, hi_iff]
  exact ⟨hj, hi, hcompl, fun F ↦ shortExact_openClosedLocalizationShortComplex j i hcompl F⟩

/-- **Sharpness (proper non-finite `ℙ¹_{Qbar} ⟶ Spec Qbar` has `R² ≠ 0`)**: dropping `IsFinite` to
`IsProper` in SGA 4 VIII §5.5 fails: `H²_ét(ℙ¹_{Qbar}, μ_2)` is nontrivial and `R² π_* μ_2 ≠ 0`. -/
theorem sharpness_nonFinite_projectiveLine_higherDirectImage_two_ne_zero :
    let P := projectiveLine (AlgebraicClosure ℚ)
    let π : P ⟶ Spec (.of (AlgebraicClosure ℚ)) :=
      TauCeti.SymmetricAlgebra.projToSpec (AlgebraicClosure ℚ) (Fin 2 → AlgebraicClosure ℚ)
    Nontrivial ((P.smallEtaleMu 2).H 2) ∧
    ¬ IsZero ((π.smallEtaleHigherDirectImage 2).obj (P.smallEtaleMu 2)) := by
  intro P π; have h2_Q : IsUnit (2 : Qbar) := (by norm_num : (2 : Qbar) ≠ 0).isUnit
  have h2_P : IsUnit (2 : Γ(P, ⊤)) := by
    simpa only [map_ofNat] using h2_Q.map (π.appTop.hom.comp (Scheme.ΓSpecIso (.of Qbar)).inv.hom)
  have hSE := Scheme.shortExact_smallEtaleKummerShortComplex P 2 h2_P
  let e := projectiveLineH1GmEquivInt Qbar; let c := Sheaf.H.δ hSE 1 2 rfl (e.symm 1)
  have hpow : P.smallEtalePowHom 2 = 𝟙 P.smallEtaleGm + 𝟙 P.smallEtaleGm := by
    apply Sheaf.hom_ext; ext ⟨U⟩ u; let u' : Additive Γ(U.left, ⊤)ˣ := u
    exact (Scheme.smallEtalePowHom_app_apply P 2 U u').trans
      (by change Additive.ofMul (u'.toMul ^ 2) = u' + u'; rw [pow_two]; rfl)
  have hmap : (Sheaf.functorH P.smallEtaleTopology 1).map (P.smallEtalePowHom 2) =
      𝟙 ((Sheaf.functorH P.smallEtaleTopology 1).obj P.smallEtaleGm) +
      𝟙 ((Sheaf.functorH P.smallEtaleTopology 1).obj P.smallEtaleGm) := by
    rw [hpow, Functor.map_add, (Sheaf.functorH P.smallEtaleTopology 1).map_id]
  have hadd {A : AddCommGrpCat.{0}} {f : A ⟶ A} (hf : f = 𝟙 A + 𝟙 A) (z : A) : f z = z + z := by
    rw [hf]; rfl
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    obtain ⟨y, hy⟩ := (Sheaf.H.exact_map_δ hSE 1 2 rfl (e.symm 1)).mp hc0
    have hz : e y + e y = 1 :=
      (e.map_add y y).symm.trans ((cA e ((hadd hmap y).symm.trans hy)).trans (e.apply_symm_apply 1))
    omega
  refine ⟨⟨⟨c, 0, hc_ne⟩⟩, fun hzero ↦ hc_ne <|
    (subsingleton_smallEtaleH_of_forall_higherDirectImage π 2 (P.smallEtaleMu 2)
      (fun p q hpq ↦ by
        rcases p with _ | _ | _ | p <;> rcases q with _ | _ | _ | q
        all_goals first
          | omega
          | exact Sheaf.subsingleton_H_of_isZero hzero 0
          | exact subsingleton_H_succ_spec_of_isSepClosed Qbar _ 0
          | exact subsingleton_H_succ_spec_of_isSepClosed Qbar _ 1)).elim c 0⟩

private lemma not_exists_sq_eq_X_in_etale_localRing (k : Type) [Field k] (B : Type) [CommRing B]
    [Algebra k[X] B] [Algebra.Etale k[X] B] [Algebra k[X] k] (pt : B →ₐ[k[X]] k)
    (hpt0 : algebraMap k[X] k = Polynomial.evalRingHom (0 : k)) :
    ¬ ∃ u : Localization.Away (algebraMap k[X] B Polynomial.X),
      u ^ 2 = algebraMap B _ (algebraMap k[X] B Polynomial.X) := by
  rintro ⟨u, hu⟩; let q : Ideal B := RingHom.ker pt.toRingHom
  let p : Ideal k[X] := Ideal.span {Polynomial.X}
  have : q.IsMaximal := RingHom.ker_isMaximal_of_surjective pt.toRingHom fun a ↦
    ⟨algebraMap k[X] B (Polynomial.C a), by
      change pt (algebraMap k[X] B (Polynomial.C a)) = a
      rw [pt.commutes, hpt0]; exact Polynomial.eval_C⟩
  have : q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hker0 : RingHom.ker (Polynomial.evalRingHom (0 : k)) = p := by
    ext f; simp only [RingHom.mem_ker, Polynomial.coe_evalRingHom, p, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have : p.IsPrime := (Ideal.Quotient.maximal_ideal_iff_isField_quotient p |>.mpr <| hker0 ▸
    (RingHom.quotientKerEquivOfSurjective (f := Polynomial.evalRingHom (0 : k))
      fun a ↦ ⟨Polynomial.C a, Polynomial.eval_C⟩).toMulEquiv.isField (Field.toIsField k)).isPrime
  have : q.LiesOver p := ⟨(by ext f; simp only [Ideal.mem_comap, q, RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pt.commutes, hpt0, ← hker0] :
    q.comap (algebraMap k[X] B) = p).symm⟩
  let L := Localization.AtPrime q; let t : L := algebraMap k[X] L Polynomial.X
  let _ : Algebra (Localization.AtPrime p) L := (Localization.localRingHom p q (algebraMap k[X] B)
    (Ideal.LiesOver.over (p := p) (P := q))).toAlgebra
  have : IsScalarTower k[X] (Localization.AtPrime p) L := IsScalarTower.of_algebraMap_eq fun x ↦
    (Localization.localRingHom_to_map p q (algebraMap k[X] B) _ x).symm
  have : Algebra.IsUnramifiedAt k[X] q := inferInstance
  have hmax : IsLocalRing.maximalIdeal L = Ideal.span {t} := by
    rw [← Algebra.IsUnramifiedAt.map_eq (R := k[X]) (p := p) (q := q), Ideal.map_span,
      Set.image_singleton]
  have : Module.Flat k[X] L := Module.Flat.trans k[X] B L
  have ht_inj : Function.Injective (fun x : L ↦ t * x) := fun x y hxy ↦ by
    let mulX : k[X] →ₗ[k[X]] k[X] := LinearMap.mulLeft k[X] Polynomial.X
    have htm (z : L) : z ⊗ₜ[k[X]] (Polynomial.X : k[X]) = (t * z) ⊗ₜ[k[X]] (1 : k[X]) := by
      have h1 : z ⊗ₜ[k[X]] ((Polynomial.X : k[X]) • (1 : k[X])) =
          ((Polynomial.X : k[X]) • z) ⊗ₜ[k[X]] (1 : k[X]) :=
        ((TensorProduct.mk k[X] L k[X] z).map_smul Polynomial.X 1).trans
          (((TensorProduct.mk k[X] L k[X]).flip 1).map_smul Polynomial.X z).symm
      simpa [Algebra.smul_def, t] using h1
    have h1 : x ⊗ₜ[k[X]] (1 : k[X]) = y ⊗ₜ[k[X]] (1 : k[X]) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := L) mulX
        (fun _ _ hab ↦ mul_left_cancel₀ Polynomial.X_ne_zero hab) (by
          simp only [LinearMap.lTensor_tmul, mulX, LinearMap.mulLeft_apply, mul_one, htm, hxy])
    simpa [TensorProduct.rid] using cA (TensorProduct.rid k[X] L) h1
  have ht_pow_inj (n : ℕ) : Function.Injective (fun x : L ↦ t ^ n * x) :=
    Nat.rec (fun _ _ h ↦ by simpa using h)
      (fun _ ih _ _ h ↦ ih (ht_inj (by simpa only [pow_succ', mul_assoc] using h))) n
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k[X] B
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing q.primeCompl L inferInstance
  have hinf : ⨅ n : ℕ, (Ideal.span {t}) ^ n = ⊥ :=
    hmax ▸ Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal L).ne_top
  let toLoc : Localization.Away (algebraMap k[X] B Polynomial.X) →+* Localization.Away t :=
    IsLocalization.map (Localization.Away t) (algebraMap B L) (M := Submonoid.powers
      (algebraMap k[X] B Polynomial.X)) (T := Submonoid.powers t)
      fun _ ⟨n, hn⟩ ↦ ⟨n, by rw [← hn, map_pow]; rfl⟩
  have huL : (toLoc u) ^ 2 = algebraMap L (Localization.Away t) t := by
    rw [← map_pow, hu]; exact IsLocalization.map_eq _ (algebraMap k[X] B Polynomial.X)
  obtain ⟨a, ⟨_, m, rfl⟩, ha⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers t) (toLoc u)
  have ha2 : a ^ 2 = t ^ (2 * m + 1) := by
    have hmk : IsLocalization.mk' (Localization.Away t) (a ^ 2)
        (⟨t ^ (2 * m), ⟨2 * m, rfl⟩⟩ : Submonoid.powers t) =
        IsLocalization.mk' (Localization.Away t) t (1 : Submonoid.powers t) := by
      rw [IsLocalization.mk'_one (M := Submonoid.powers t), ← huL, ← ha,
        ← IsLocalization.mk'_pow]; congr 1; apply Subtype.ext; simp [pow_mul, mul_comm 2 m]
    obtain ⟨⟨_, c, rfl⟩, hc⟩ := IsLocalization.eq.mp hmk
    exact ht_pow_inj c (by simpa [mul_comm, mul_left_comm, mul_assoc, pow_succ] using hc)
  have hnotall : ∃ n : ℕ, a ∉ (Ideal.span {t}) ^ n := by
    by_contra! hall; have ha0 : a = 0 := (Ideal.mem_bot).mp (hinf ▸ Ideal.mem_iInf.mpr hall)
    rw [ha0, zero_pow (by norm_num)] at ha2
    exact one_ne_zero (ht_pow_inj (2 * m + 1)
      (by dsimp only; rw [mul_one, mul_zero]; exact ha2.symm))
  classical
  let r := Nat.find hnotall - 1
  have hr_pos : 0 < Nat.find hnotall := Nat.pos_of_ne_zero fun h0 ↦ by
    have h := Nat.find_spec hnotall; rw [h0, pow_zero, Ideal.one_eq_top] at h; exact h trivial
  have hr_mem : a ∈ (Ideal.span {t}) ^ r := by
    by_contra hnm; exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.find_min' hnotall hnm)
      (Nat.sub_lt hr_pos Nat.zero_lt_one))
  have hr_not : a ∉ (Ideal.span {t}) ^ (r + 1) := Nat.sub_add_cancel hr_pos ▸ Nat.find_spec hnotall
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr_mem hr_not; obtain ⟨w, hw⟩ := hr_mem
  have hw_unit : IsUnit w := IsLocalRing.notMem_maximalIdeal.mp fun hwm ↦ by
    rw [hmax, Ideal.mem_span_singleton] at hwm; obtain ⟨w', rfl⟩ := hwm
    exact hr_not ⟨w', by rw [hw, pow_succ]; ring⟩
  have heq : t ^ (2 * r) * w ^ 2 = t ^ (2 * m + 1) := by
    rw [hw] at ha2; simpa [mul_pow, ← pow_mul, mul_comm r 2] using ha2
  rcases le_or_gt (2 * r) (2 * m + 1) with hle | hgt
  · have hw2 : w ^ 2 = t ^ (2 * m + 1 - 2 * r) := ht_pow_inj (2 * r)
      (by dsimp only; rw [heq, ← pow_add, Nat.add_sub_of_le hle])
    exact IsLocalRing.notMem_maximalIdeal.mpr (hw_unit.pow 2) (by
      rw [hmax, hw2, Ideal.mem_span_singleton]
      exact ⟨t ^ (2 * m + 1 - 2 * r - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega)]⟩)
  · have h1 : t ^ (2 * r - (2 * m + 1)) * w ^ 2 = 1 := ht_pow_inj (2 * m + 1)
      (by dsimp only; rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le]; exact heq)
    exact IsLocalRing.notMem_maximalIdeal.mpr (IsUnit.of_mul_eq_one
      (t ^ (2 * r - (2 * m + 1) - 1) * w ^ 2)
      (by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]; exact h1))
      (hmax ▸ Ideal.subset_span rfl)

/-- **Sharpness (`j_*` fails exactness vs exact `j_!`)**: for `j : 𝔸¹_{Qbar} \ {0} ↪ 𝔸¹_{Qbar}` and
the Kummer sequence `S` (`n = 2`), `j_! S` is short exact whereas `j_* S` is not short exact. -/
theorem sharpness_openPushforward_not_exact_vs_extendByZero :
    let U := Spec (.of (Localization.Away (Polynomial.X : (AlgebraicClosure ℚ)[X])))
    let A1 := Spec (.of (AlgebraicClosure ℚ)[X])
    let j : U ⟶ A1 := Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure ℚ)[X]
      (Localization.Away (Polynomial.X : (AlgebraicClosure ℚ)[X]))))
    have : IsOpenImmersion j :=
      IsOpenImmersion.of_isLocalization (Polynomial.X : (AlgebraicClosure ℚ)[X])
    (U.smallEtaleKummerShortComplex 2 |>.map (smallEtaleExtendByZero j)).ShortExact ∧
    ¬ (U.smallEtaleKummerShortComplex 2 |>.map
      (j.smallEtalePushforward AddCommGrpCat.{0})).ShortExact := by
  intro U A1 j
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (Polynomial.X : Qbar[X])
  have h2U : IsUnit (2 : Γ(U, ⊤)) := by
    have h2Q : IsUnit (2 : Qbar) := (by norm_num : (2 : Qbar) ≠ 0).isUnit
    simpa only [map_ofNat] using h2Q.map ((Scheme.ΓSpecIso (.of (Localization.Away
      (Polynomial.X : Qbar[X])))).inv.hom.comp ((algebraMap Qbar[X]
        (Localization.Away (Polynomial.X : Qbar[X]))).comp Polynomial.C))
  refine ⟨shortExact_map_smallEtaleExtendByZero j
    (Scheme.shortExact_smallEtaleKummerShortComplex U 2 h2U), fun hSE_push ↦ ?_⟩
  let _ : Algebra Qbar[X] Qbar := (Polynomial.evalRingHom (0 : Qbar)).toAlgebra
  let zeroPt : Spec (.of Qbar) ⟶ A1 := Spec.map (CommRingCat.ofHom (algebraMap Qbar[X] Qbar))
  let Φ := Scheme.pointSmallEtale zeroPt; let jPush := j.smallEtalePushforward AddCommGrpCat.{0}
  have : Epi (jPush.map (U.smallEtalePowHom 2)) := hSE_push.epi_g
  have : Epi ((Φ.sheafFiber (A := AddCommGrpCat.{0})).map (jPush.map (U.smallEtalePowHom 2))) :=
    Functor.PreservesEpimorphisms.preserves _
  let T : A1.Etale := Scheme.Etale.mk (𝟙 A1)
  let t0 : Φ.fiber.obj T := Over.homMk zeroPt (comp_id _)
  let eFst : pullback j (𝟙 A1) ≅ U :=
    { hom := pullback.fst j (𝟙 A1), inv := pullback.lift (𝟙 U) j (by simp)
      hom_inv_id := by ext <;> simp [pullback.condition], inv_hom_id := by simp }
  let eTU : (j.smallEtaleBaseChange.obj T).left ≅ U := smallEtaleBaseChangeIsoPullback j T ≪≫ eFst
  let xUnit : Γ((j.smallEtaleBaseChange.obj T).left, ⊤)ˣ :=
    Units.map (eTU.hom.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom).toMonoidHom
      (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Qbar[X])).unit
  let Pgm := (jPush.obj U.smallEtaleGm).obj; let xSec : Pgm.obj (op T) := Additive.ofMul xUnit
  obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective ((Φ.sheafFiber (A := AddCommGrpCat.{0})).map
    (jPush.map (U.smallEtalePowHom 2)))).mp inferInstance (Φ.toPresheafFiber T t0 Pgm xSec)
  obtain ⟨V, v, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective y
  have hy' : Φ.toPresheafFiber V v Pgm ((U.smallEtalePowHom 2).hom.app _ s) =
      Φ.toPresheafFiber T t0 Pgm xSec :=
    (cH (Φ.toPresheafFiber_naturality (jPush.map (U.smallEtalePowHom 2)).hom V v) s).symm.trans hy
  let gVT : V ⟶ T := MorphismProperty.Over.homMk V.hom (comp_id V.hom) trivial
  have hxV : Φ.toPresheafFiber T t0 Pgm xSec = Φ.toPresheafFiber V v Pgm (Pgm.map gVT.op xSec) := by
    rw [show t0 = Φ.fiber.map gVT v from (Over.OverMorphism.ext (Over.w v)).symm]
    exact (cH (Φ.toPresheafFiber_w gVT v Pgm) xSec).symm
  obtain ⟨W, g, w, hw, hEqW⟩ := (Φ.toPresheafFiber_eq_iff' V v _ _).mp (hy'.trans hxV)
  obtain ⟨B, _, _, _, pt, m, hm_w, _⟩ :=
    exists_affineEtale_nbhd (𝟙 A1) W w.left ((Over.w w).trans (comp_id _).symm)
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap Qbar[X] B))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let B_Et : A1.Etale := Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap Qbar[X] B)))
  let Rx := Localization.Away (Polynomial.X : Qbar[X])
  let Bx := Localization.Away (algebraMap Qbar[X] B Polynomial.X)
  let locMap : Rx →+* Bx := IsLocalization.map Bx (algebraMap Qbar[X] B)
    (M := Submonoid.powers (Polynomial.X : Qbar[X]))
    (T := Submonoid.powers (algebraMap Qbar[X] B Polynomial.X))
    fun _ ⟨n, hn⟩ ↦ ⟨n, by rw [← hn, map_pow]⟩
  let locAlg : Rx →ₐ[Qbar[X]] Bx :=
    { locMap with
      commutes' := fun r ↦
        (IsLocalization.map_eq _ r).trans (IsScalarTower.algebraMap_apply Qbar[X] B Bx r).symm }
  let fwd : Rx ⊗[Qbar[X]] B →ₐ[Qbar[X]] Bx := Algebra.TensorProduct.lift
    locAlg (IsScalarTower.toAlgHom Qbar[X] B Bx) (fun _ _ ↦ mul_comm _ _)
  have hfwd (a : Rx) (b : B) : fwd (a ⊗ₜ[Qbar[X]] b) = locMap a * algebraMap B Bx b :=
    Algebra.TensorProduct.lift_tmul locAlg (IsScalarTower.toAlgHom Qbar[X] B Bx) _ a b
  let bwdHom : Bx →+* Rx ⊗[Qbar[X]] B :=
    IsLocalization.lift (M := Submonoid.powers (algebraMap Qbar[X] B Polynomial.X))
      (g := Algebra.TensorProduct.includeRight.toRingHom) (by
        rintro ⟨_, n, rfl⟩; rw [map_pow]
        change IsUnit ((Algebra.TensorProduct.includeRight (R := Qbar[X]) (A := Rx)
          (algebraMap Qbar[X] B Polynomial.X)) ^ n)
        rw [show Algebra.TensorProduct.includeRight (R := Qbar[X]) (A := Rx)
            (algebraMap Qbar[X] B Polynomial.X) =
            (algebraMap Qbar[X] Rx Polynomial.X) ⊗ₜ[Qbar[X]] (1 : B) by
          change (1 : Rx) ⊗ₜ[Qbar[X]] (algebraMap Qbar[X] B Polynomial.X) = _
          rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
            Algebra.algebraMap_eq_smul_one]]
        exact ((IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Qbar[X])).map
          (Algebra.TensorProduct.includeLeftRingHom : Rx →+* Rx ⊗[Qbar[X]] B)).pow n)
  let bwd : Bx →ₐ[Qbar[X]] Rx ⊗[Qbar[X]] B :=
    { bwdHom with
      commutes' := fun r ↦ by
        change bwdHom (algebraMap Qbar[X] Bx r) = _
        rw [IsScalarTower.algebraMap_apply Qbar[X] B Bx, IsLocalization.lift_eq]
        exact Algebra.TensorProduct.includeRight.commutes r }
  let eRing : Rx ⊗[Qbar[X]] B ≃ₐ[Qbar[X]] Bx := AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext
      (Submonoid.powers (algebraMap Qbar[X] B Polynomial.X)) <| RingHom.ext fun b ↦ by
        change fwd (bwdHom (algebraMap B Bx b)) = algebraMap B Bx b
        rw [IsLocalization.lift_eq]; exact (hfwd 1 b).trans (by rw [map_one, one_mul]))
    (Algebra.TensorProduct.ext (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext
      (Submonoid.powers (Polynomial.X : Qbar[X])) <| RingHom.ext fun r ↦ by
        change bwdHom (fwd ((algebraMap Qbar[X] Rx r) ⊗ₜ[Qbar[X]] 1)) = _
        rw [hfwd, map_one, mul_one, IsLocalization.map_eq, IsLocalization.lift_eq]
        exact (Algebra.TensorProduct.includeRight.commutes r).trans
          (Algebra.TensorProduct.includeLeft.commutes r).symm)
      (AlgHom.ext fun b ↦ by
        change bwdHom (fwd ((1 : Rx) ⊗ₜ[Qbar[X]] b)) = (1 : Rx) ⊗ₜ[Qbar[X]] b
        rw [hfwd, map_one, one_mul, IsLocalization.lift_eq]; rfl))
  let eB_U : Spec (.of Bx) ≅ (j.smallEtaleBaseChange.obj B_Et).left :=
    Scheme.Spec.mapIso eRing.toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso Qbar[X] Rx B).symm ≪≫ (smallEtaleBaseChangeIsoPullback j B_Et).symm
  let mEt : B_Et ⟶ W := MorphismProperty.Over.homMk m (hm_w.trans (comp_id _)) trivial
  let sB : Additive Γ((j.smallEtaleBaseChange.obj B_Et).left, ⊤)ˣ :=
    (jPush.obj U.smallEtaleGm).obj.map (mEt ≫ g).op s
  let rB : Γ((j.smallEtaleBaseChange.obj B_Et).left, ⊤) →+* Bx :=
    (Scheme.ΓSpecIso _).hom.hom.comp eB_U.hom.appTop.hom
  refine not_exists_sq_eq_X_in_etale_localRing Qbar B pt rfl ⟨rB sB.toMul.val, ?_⟩
  have hpowB : (rB sB.toMul.val) ^ 2 =
      rB (((jPush.obj U.smallEtaleGm).obj.map (mEt ≫ g ≫ gVT).op xSec).toMul.val) := by
    refine (rB.map_pow sB.toMul.val 2).symm.trans (cA rB ?_)
    refine (Units.val_pow_eq_pow_val sB.toMul 2).symm.trans ?_
    apply congrArg Units.val; apply Additive.ofMul.injective
    rw [← Scheme.smallEtalePowHom_app_apply U 2 (j.smallEtaleBaseChange.obj B_Et) sB]
    have hnat1 : (U.smallEtalePowHom 2).hom.app (op (j.smallEtaleBaseChange.obj B_Et)) sB =
        (jPush.obj U.smallEtaleGm).obj.map (mEt ≫ g).op ((U.smallEtalePowHom 2).hom.app _ s) :=
      cH ((U.smallEtalePowHom 2).hom.naturality (j.smallEtaleBaseChange.map (mEt ≫ g)).op) s
    have h2 : (jPush.obj U.smallEtaleGm).obj.map (mEt ≫ g).op ((U.smallEtalePowHom 2).hom.app _ s) =
        (jPush.obj U.smallEtaleGm).obj.map (mEt ≫ g ≫ gVT).op xSec :=
      (cH ((jPush.obj U.smallEtaleGm).obj.map_comp g.op mEt.op) _).trans
        ((cA ((jPush.obj U.smallEtaleGm).obj.map mEt.op) hEqW).trans
          ((cA ((jPush.obj U.smallEtaleGm).obj.map mEt.op)
            (cH ((jPush.obj U.smallEtaleGm).obj.map_comp gVT.op g.op) xSec).symm).trans
            (cH ((jPush.obj U.smallEtaleGm).obj.map_comp (g ≫ gVT).op mEt.op) xSec).symm))
    exact hnat1.trans h2
  refine hpowB.trans ?_
  have hstep1 : (j.smallEtaleBaseChange.map (mEt ≫ g ≫ gVT)).left ≫ eTU.hom =
      (smallEtaleBaseChangeIsoPullback j B_Et).hom ≫ pullback.fst j B_Et.hom :=
    (cA ((j.smallEtaleBaseChange.map (mEt ≫ g ≫ gVT)).left ≫ ·)
      (smallEtaleBaseChangeIsoPullback_hom_fst j T)).trans
      ((MorphismProperty.Over.w (j.smallEtaleBaseChange.map (mEt ≫ g ≫ gVT))).trans
        (smallEtaleBaseChangeIsoPullback_hom_fst j B_Et).symm)
  have hstep2 : ((pullbackSpecIso Qbar[X] Rx B).inv ≫
      (smallEtaleBaseChangeIsoPullback j B_Et).inv) ≫
      ((smallEtaleBaseChangeIsoPullback j B_Et).hom ≫ pullback.fst j B_Et.hom) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        Rx →+* Rx ⊗[Qbar[X]] B)) :=
    (assoc _ _ _).trans ((cA ((pullbackSpecIso Qbar[X] Rx B).inv ≫ ·)
      (Iso.inv_hom_id_assoc _ _)).trans (pullbackSpecIso_inv_fst Qbar[X] Rx B))
  have hcomp_mor : eB_U.hom ≫ (j.smallEtaleBaseChange.map (mEt ≫ g ≫ gVT)).left ≫ eTU.hom =
      Spec.map (CommRingCat.ofHom locMap) := by
    refine (cA (eB_U.hom ≫ ·) hstep1).trans (((assoc _ _ _).trans
      (cA (Spec.map (CommRingCat.ofHom fwd.toRingHom) ≫ ·) hstep2)).trans ?_)
    rw [← Spec.map_comp]; apply cA Spec.map; apply CommRingCat.hom_ext; ext x
    exact (hfwd x 1).trans (by rw [map_one, mul_one]; rfl)
  have happ := cA (fun ψ : Spec (.of Bx) ⟶ U ↦ (Scheme.ΓSpecIso _).hom.hom
    (ψ.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (algebraMap Qbar[X] Rx Polynomial.X)))) hcomp_mor
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at happ
  refine happ.trans ?_
  have hnatΓ : (Scheme.ΓSpecIso (.of Rx)).inv ≫ (Spec.map (CommRingCat.ofHom locMap)).appTop ≫
      (Scheme.ΓSpecIso (.of Bx)).hom = CommRingCat.ofHom locMap := by
    have h0 := Quiver.Hom.op_inj (ΓSpec.adjunction.counit.naturality (CommRingCat.ofHom locMap).op)
    dsimp at h0; rw [← assoc, h0, assoc, Iso.inv_hom_id, comp_id]
  have h1 := cH hnatΓ (algebraMap Qbar[X] Rx Polynomial.X)
  simp only [ConcreteCategory.comp_apply] at h1
  have h2_loc : locMap (algebraMap Qbar[X] Rx Polynomial.X) =
      algebraMap B Bx (algebraMap Qbar[X] B Polynomial.X) := IsLocalization.map_eq _ Polynomial.X
  exact h1.trans h2_loc
end SemiPerversityAndSharpness
end PaperLib.AlgebraicGeometry.Cohomology.Etale
