module

public import PaperLib.NumberTheory.Iwasawa.OutsideClassCoker
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.DegreeThree
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Splitting
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.GaloisModule

import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.UnitsLayer
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.ClassFieldTheory.Global.PrescribedInvariant
import TauCeti.NumberTheory.ClassFieldTheory.Global.SemilocalUnits
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CoeffMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialGroup
import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees

/-!
# Global Brauer Inflation and Degree-Three Multiplicative Cohomology

For a number field $E$, an odd prime $\ell \ne 2$, and $T \supseteq S_{E, \ell}$, this module
identifies $H^2_{\mathrm{cont}}(G_{E, T}, E_T^\times)[\ell^\infty]$ with
$\mathrm{Br}(E)[\ell^\infty]$, establishes odd-prime global Brauer reciprocity on $S$-ramified
Kummer cohomology, and proves unconditionally from standard Lean axioms that
$H^3_{\mathrm{cont}}(G_{E, T}, E_T^\times)[\ell^\infty] = 0$ when $E$ is totally complex.

## Main declarations
* `Iwasawa.sClosureToBr`, `Iwasawa.sRamifiedMuToBr`, `Iwasawa.sClosureToBr_injective`,
  `Iwasawa.exists_sClosureToBr_eq_of_pow_nsmul_eq_zero`: Brauer inflation and $\ell$-primary
  isomorphism with $\mathrm{Br}(E)[\ell^\infty]$.
* `Iwasawa.finiteInvAt_sClosureToBr_eq_zero_of_units`, `Iwasawa.nonempty_primesAboveSet`,
  `Iwasawa.sum_finiteInvAt_sRamifiedMuToBr_eq_zero`: local triviality and reciprocity.
* `Iwasawa.subsingleton_h3_ideleFormation_of_isTotallyComplex`,
  `Iwasawa.pow_nsmul_h3_closureUnits_eq_zero`: degree-three $\ell$-primary vanishing.
-/
public section
noncomputable section
open CategoryTheory CategoryTheory.Limits IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open TauCeti.ContinuousCohomology hiding map_zero map_add map_smul
open scoped CategoryTheory NumberField Pointwise Topology
  AdicCompletionExtension
namespace PaperLib.NumberTheory.Iwasawa
universe u
section BrauerDictionary
/-- Canonical continuous surjection $\mathrm{Gal}(E^{\mathrm{s}} / E) \to G_{E, T}$. -/
@[expose]
def absToOutsideHom (E : Type) [Field E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    AbsoluteGaloisGroup E →ₜ* unramifiedOutsideGaloisGroup E T :=
  (unramifiedOutsideMk E T).comp (absoluteGaloisGroupRestrictEquiv E).symm

/-- Evaluation of `absToOutsideHom`. -/
@[scoped simp]
theorem absToOutsideHom_apply (E : Type) [Field E]
    (T : Set (HeightOneSpectrum (𝓞 E))) (g : AbsoluteGaloisGroup E) :
    absToOutsideHom E T g = unramifiedOutsideMk E T ((absoluteGaloisGroupRestrictEquiv E).symm g) :=
  rfl

/-- Surjectivity of `absToOutsideHom`. -/
theorem surjective_absToOutsideHom (E : Type) [Field E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    Function.Surjective (absToOutsideHom E T) :=
  (surjective_unramifiedOutsideMk E T).comp (absoluteGaloisGroupRestrictEquiv E).symm.surjective

/-- Ring equivalence $E^{\mathrm{s}} \simeq_E \overline{E}$ in characteristic zero. -/
@[expose]
def sepEquivAlgClosure (E : Type) [Field E] [CharZero E] :
    SeparableClosure E ≃ₐ[E] AlgebraicClosure E :=
  { toFun := Subtype.val, invFun := fun x ↦ ⟨x, Algebra.IsSeparable.isSeparable E x⟩
    left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- Additive embedding $E_T^\times \hookrightarrow (E^{\mathrm{s}})^\times$ into `UnitsCoeff E`. -/
@[expose]
def sClosureUnitsCoeffHom (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) : SClosureFieldUnitsAdd E T →+ UnitsCoeff E where
  toFun x := Additive.ofMul <| Units.map (sepEquivAlgClosure E).symm.toRingHom.toMonoidHom
    (Units.map (unramifiedOutsideMaximalField E T).val.toRingHom.toMonoidHom x.toMul)
  map_zero' := by simp [ofMul_one]
  map_add' x y := by simp [ofMul_mul]

/-- Underlying separable-closure value of `sClosureUnitsCoeffHom`. -/
@[scoped simp]
theorem toMul_sClosureUnitsCoeffHom_coe (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) (x : SClosureFieldUnitsAdd E T) :
    (((sClosureUnitsCoeffHom E T x).toMul : (SeparableClosure E)ˣ) : SeparableClosure E) =
      (sepEquivAlgClosure E).symm ((x.toMul : ↥(unramifiedOutsideMaximalField E T)) :
          AlgebraicClosure E) := rfl

/-- Injectivity of `sClosureUnitsCoeffHom`. -/
theorem sClosureUnitsCoeffHom_injective (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) : Function.Injective (sClosureUnitsCoeffHom E T) :=
  fun _ _ h ↦ SClosureFieldUnitsAdd.ext (Units.ext (Subtype.ext (congrArg
    (fun u : (SeparableClosure E)ˣ ↦ ((u : SeparableClosure E) : AlgebraicClosure E))
    (congrArg Additive.toMul h))))

/-- Equivariance of `sClosureUnitsCoeffHom` along `absToOutsideHom`. -/
theorem sClosureUnitsCoeffHom_smul (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) (g : AbsoluteGaloisGroup E)
    (x : SClosureFieldUnitsAdd E T) :
    sClosureUnitsCoeffHom E T (absToOutsideHom E T g • x) =
      g • sClosureUnitsCoeffHom E T x := by
  refine Additive.toMul.injective (Units.ext (Subtype.ext ?_))
  let σ : Field.absoluteGaloisGroup E := (absoluteGaloisGroupRestrictEquiv E).symm g
  have h1 : (((sClosureUnitsCoeffHom E T (absToOutsideHom E T g • x)).toMul :
      (SeparableClosure E)ˣ) : AlgebraicClosure E) =
      (galAut σ) ((x.toMul : ↥(unramifiedOutsideMaximalField E T)) : AlgebraicClosure E) := by
    change (((absToOutsideHom E T g • x.toMul : (↥(unramifiedOutsideMaximalField E T))ˣ) :
        ↥(unramifiedOutsideMaximalField E T)) :
      AlgebraicClosure E) = _
    change ((unramifiedOutsideMk E T σ) (x.toMul : ↥(unramifiedOutsideMaximalField E T)) :
        AlgebraicClosure E) = _
    rw [unramifiedOutsideMk_apply]
    exact (galAut σ).restrictNormal_commutes (unramifiedOutsideMaximalField E T) _
  have h2 : (((g • sClosureUnitsCoeffHom E T x).toMul : (SeparableClosure E)ˣ) :
      AlgebraicClosure E) =
      (galAut σ) ((x.toMul : ↥(unramifiedOutsideMaximalField E T)) : AlgebraicClosure E) := by
    let uSep : SeparableClosure E :=
      ⟨((x.toMul : ↥(unramifiedOutsideMaximalField E T)) : AlgebraicClosure E),
        Algebra.IsSeparable.isSeparable E _⟩
    exact (absoluteGaloisGroupRestrictEquiv_symm_apply_coe E g uSep).symm
  exact h1.trans h2.symm

/-- Equivariant inclusion $U_T(E_T) \hookrightarrow E_T^\times$. -/
@[expose]
def sClosureUnitsInclHom (E : Type u) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    SClosureUnitsAdd E T →+[unramifiedOutsideGaloisGroup E T] SClosureFieldUnitsAdd E T :=
  (sClosureQuotientShortExact E T).inclDistribMulActionHom

/-- Multiplicative evaluation of `sClosureUnitsInclHom`. -/
@[scoped simp]
theorem toMul_sClosureUnitsInclHom (E : Type u) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) (u : SClosureUnitsAdd E T) :
    (sClosureUnitsInclHom E T u).toMul = u.toMul.1 := by
  change ((sClosureQuotientShortExact E T).inclDistribMulActionHom u).toMul = u.toMul.1
  rw [(sClosureQuotientShortExact E T).inclDistribMulActionHom_apply]
  rfl

/-- Equivariant inclusion $\mu_m(E_T) \hookrightarrow U_T(E_T)$ for $m > 0$. -/
@[expose]
def sClosureRootsInclHom (E : Type u) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) {m : ℕ} (hm : 0 < m) :
    SClosureRootsAdd E T m →+[unramifiedOutsideGaloisGroup E T] SClosureUnitsAdd E T where
  toFun ζ := ⟨⟨ζ.toMul, rootsOfUnity_le_sClosureUnits hm ζ.toMul⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplicative evaluation of `sClosureRootsInclHom`. -/
@[scoped simp]
theorem toMul_sClosureRootsInclHom (E : Type u) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) {m : ℕ} (hm : 0 < m) (ζ : SClosureRootsAdd E T m) :
    (sClosureRootsInclHom E T hm ζ).toMul = ⟨ζ.toMul, rootsOfUnity_le_sClosureUnits hm ζ.toMul⟩ :=
  rfl

/-- Global Brauer inflation $H^2_{\mathrm{cont}}(G_{E, T}, E_T^\times) \to \mathrm{Br}(E)$. -/
@[expose]
def sClosureToBr (E : Type) [Field E] [NumberField E] (T : Set (HeightOneSpectrum (𝓞 E))) :
    H2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T) →+ Br E :=
  (unitsRepH2Equiv E).toAddMonoidHom.comp <|
    explicitMap2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T)
      (AbsoluteGaloisGroup E) (UnitsCoeff E) (absToOutsideHom E T) (sClosureUnitsCoeffHom E T)
      continuous_of_discreteTopology (sClosureUnitsCoeffHom_smul E T)

/-- Evaluation of `sClosureToBr`. -/
@[scoped simp]
theorem sClosureToBr_apply (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E)))
    (x : H2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T)) :
    sClosureToBr E T x = unitsRepH2Equiv E
      (explicitMap2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T)
        (AbsoluteGaloisGroup E) (UnitsCoeff E) (absToOutsideHom E T) (sClosureUnitsCoeffHom E T)
        continuous_of_discreteTopology (sClosureUnitsCoeffHom_smul E T) x) := rfl

/-- Global Brauer map $H^2_{\mathrm{cont}}(G_{E, T}, \mu_m(E_T)) \to \mathrm{Br}(E)$. -/
@[expose]
def sRamifiedMuToBr (E : Type) [Field E] [NumberField E] (T : Set (HeightOneSpectrum (𝓞 E)))
    {m : ℕ} (hm : 0 < m) :
    H2 (unramifiedOutsideGaloisGroup E T) (SClosureRootsAdd E T m) →+ Br E :=
  (sClosureToBr E T).comp <|
    (explicitCoeff2 (unramifiedOutsideGaloisGroup E T) (SClosureUnitsAdd E T)
      (sClosureUnitsInclHom E T) continuous_of_discreteTopology).comp
      (explicitCoeff2 (unramifiedOutsideGaloisGroup E T) (SClosureRootsAdd E T m)
        (sClosureRootsInclHom E T hm) continuous_of_discreteTopology)

/-- Evaluation of `sRamifiedMuToBr`. -/
@[scoped simp]
theorem sRamifiedMuToBr_apply (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) {m : ℕ} (hm : 0 < m)
    (x : H2 (unramifiedOutsideGaloisGroup E T) (SClosureRootsAdd E T m)) :
    sRamifiedMuToBr E T hm x = sClosureToBr E T
      (explicitCoeff2 (unramifiedOutsideGaloisGroup E T) (SClosureUnitsAdd E T)
        (sClosureUnitsInclHom E T) continuous_of_discreteTopology
        (explicitCoeff2 (unramifiedOutsideGaloisGroup E T) (SClosureRootsAdd E T m)
          (sClosureRootsInclHom E T hm) continuous_of_discreteTopology x)) := rfl

/-- Kernel of `absToOutsideHom E T` in `AbsoluteGaloisGroup E`. -/
@[expose]
def outsideKerSubgroup (E : Type) [Field E]
    (T : Set (HeightOneSpectrum (𝓞 E))) : Subgroup (AbsoluteGaloisGroup E) :=
  (absToOutsideHom E T).toMonoidHom.ker

/-- `outsideKerSubgroup E T` is normal in `AbsoluteGaloisGroup E`. -/
scoped instance instNormalOutsideKerSubgroup (E : Type) [Field E]
    (T : Set (HeightOneSpectrum (𝓞 E))) : (outsideKerSubgroup E T).Normal :=
  MonoidHom.normal_ker _

private theorem isClosed_outsideKerSubgroup (E : Type) [Field E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    IsClosed (outsideKerSubgroup E T : Set (AbsoluteGaloisGroup E)) :=
  (@isClosed_singleton (unramifiedOutsideGaloisGroup E T) _
    (@T2Space.t1Space _ _ krullTopology_t2) 1).preimage (absToOutsideHom E T).continuous

private def outsideQuotTopEquiv (E : Type) [Field E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    (AbsoluteGaloisGroup E ⧸ outsideKerSubgroup E T) ≃ₜ* unramifiedOutsideGaloisGroup E T :=
  let qEquiv := QuotientGroup.quotientKerEquivOfSurjective (absToOutsideHom E T).toMonoidHom
    (surjective_absToOutsideHom E T)
  have hq_cont : Continuous qEquiv :=
    (QuotientGroup.isQuotientMap_mk (outsideKerSubgroup E T)).continuous_iff.mpr
      (absToOutsideHom E T).continuous
  { toMulEquiv := qEquiv, continuous_toFun := hq_cont
    continuous_invFun := @Continuous.continuous_symm_of_equiv_compact_to_t2 _ _ _ _
      Quotient.compactSpace krullTopology_t2 qEquiv.toEquiv hq_cont }

private theorem t2Space_outsideQuot (E : Type) [Field E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    T2Space (AbsoluteGaloisGroup E ⧸ outsideKerSubgroup E T) :=
  @Topology.IsEmbedding.t2Space _ _ _ _ krullTopology_t2 _
    (outsideQuotTopEquiv E T).toHomeomorph.isEmbedding

private theorem totallyDisconnectedSpace_outsideQuot (E : Type) [Field E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    TotallyDisconnectedSpace (AbsoluteGaloisGroup E ⧸ outsideKerSubgroup E T) :=
  ⟨fun _ _ hs ↦ (outsideQuotTopEquiv E T).injective.subsingleton_image_iff.mp
    ((isTotallyDisconnected_of_totallyDisconnectedSpace
      (Set.univ : Set (unramifiedOutsideGaloisGroup E T))) _ (Set.subset_univ _)
      (hs.image _ (outsideQuotTopEquiv E T).continuous.continuousOn))⟩

private theorem mem_fixedPoints_outsideKerSubgroup_iff (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) (y : UnitsCoeff E) :
    y ∈ FixedPoints.addSubgroup (outsideKerSubgroup E T) (UnitsCoeff E) ↔
      y ∈ Set.range (sClosureUnitsCoeffHom E T) := by
  rw [FixedPoints.mem_addSubgroup]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · let a : AlgebraicClosure E := ((y.toMul : (SeparableClosure E)ˣ) : SeparableClosure E)
    have ha_fix : ∀ τ ∈ (unramifiedOutsideMaximalField E T).fixingSubgroup, τ • a = a := by
      intro τ hτ
      let σ : Field.absoluteGaloisGroup E := τ
      let g : AbsoluteGaloisGroup E := absoluteGaloisGroupRestrictEquiv E σ
      have hg_ker : g ∈ outsideKerSubgroup E T := by
        change unramifiedOutsideMk E T ((absoluteGaloisGroupRestrictEquiv E).symm g) = 1
        rw [(absoluteGaloisGroupRestrictEquiv E).symm_apply_apply σ, unramifiedOutsideMk_apply]
        exact AlgEquiv.ext fun z ↦ Subtype.ext
          ((σ.restrictNormal_commutes (unramifiedOutsideMaximalField E T) z).trans (hτ z))
      have hyg := congrArg (fun w : UnitsCoeff E ↦
        (((w.toMul : (SeparableClosure E)ˣ) : SeparableClosure E) : AlgebraicClosure E))
        (hy ⟨g, hg_ker⟩)
      have hact := absoluteGaloisGroupRestrictEquiv_symm_apply_coe E g
        ((y.toMul : (SeparableClosure E)ˣ) : SeparableClosure E)
      rw [(absoluteGaloisGroupRestrictEquiv E).symm_apply_apply σ] at hact
      exact hact.trans hyg
    have ha_mem : a ∈ unramifiedOutsideMaximalField E T :=
      InfiniteGalois.fixedField_fixingSubgroup (unramifiedOutsideMaximalField E T) ▸
        (IntermediateField.mem_fixedField_iff _ _).mpr ha_fix
    exact ⟨⟨Units.mk0 ⟨a, ha_mem⟩ fun h0 ↦ (y.toMul).ne_zero (Subtype.ext
      (congrArg (Subtype.val : ↥(unramifiedOutsideMaximalField E T) → AlgebraicClosure E) h0))⟩,
      Additive.toMul.injective (Units.ext (Subtype.ext rfl))⟩
  · rintro ⟨x, rfl⟩ ⟨g, hg⟩
    change g • sClosureUnitsCoeffHom E T x = sClosureUnitsCoeffHom E T x
    rw [← sClosureUnitsCoeffHom_smul E T g x, show absToOutsideHom E T g = 1 from hg, one_smul]

private def outsideUnitsFixedEquiv (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    SClosureFieldUnitsAdd E T ≃+ FixedPoints.addSubgroup (outsideKerSubgroup E T) (UnitsCoeff E) :=
  AddEquiv.ofBijective
    ((sClosureUnitsCoeffHom E T).codRestrict _ fun x ↦
      (mem_fixedPoints_outsideKerSubgroup_iff E T _).mpr ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ sClosureUnitsCoeffHom_injective E T (congrArg Subtype.val h), fun y ↦ by
      obtain ⟨x, hx⟩ := (mem_fixedPoints_outsideKerSubgroup_iff E T y.1).mp y.2
      exact ⟨x, Subtype.ext hx⟩⟩

private theorem outsideUnitsFixedEquiv_smul (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) (q : AbsoluteGaloisGroup E ⧸ outsideKerSubgroup E T)
    (x : SClosureFieldUnitsAdd E T) :
    outsideUnitsFixedEquiv E T (outsideQuotTopEquiv E T q • x) =
      q • outsideUnitsFixedEquiv E T x := by
  induction q using QuotientGroup.induction_on with
  | H g => exact Subtype.ext (sClosureUnitsCoeffHom_smul E T g x)

/-- Injectivity of `sClosureToBr E T` via Hilbert's Theorem 90 on `outsideKerSubgroup E T`. -/
theorem sClosureToBr_injective (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    Function.Injective (sClosureToBr E T) := by
  let N := outsideKerSubgroup E T
  let G := unramifiedOutsideGaloisGroup E T
  let FT := SClosureFieldUnitsAdd E T
  let GE := AbsoluteGaloisGroup E
  let A := UnitsCoeff E
  have h_inst1 : Subsingleton (H1 N A) :=
    subsingleton_H1_unitsCoeff_of_isClosed E N (isClosed_outsideKerSubgroup E T)
  have h_inst2 : ContinuousSMul (GE ⧸ N) (FixedPoints.addSubgroup N A) :=
    continuousSMulQuotientFixedPointsOfContinuousSMul _ _ _
  let h2Equiv := explicitMap2Equiv G FT (GE ⧸ N) (FixedPoints.addSubgroup N A)
    (outsideQuotTopEquiv E T) (outsideUnitsFixedEquiv E T)
    continuous_of_discreteTopology continuous_of_discreteTopology (outsideUnitsFixedEquiv_smul E T)
  have hcomp : sClosureToBr E T = (unitsRepH2Equiv E).toAddMonoidHom.comp
      ((explicitInfl2 GE A N).comp h2Equiv.toAddMonoidHom) := by
    refine AddMonoidHom.ext fun z ↦ congrArg (unitsRepH2Equiv E) ?_
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      explicitMap2Equiv_apply G FT (GE ⧸ N) (FixedPoints.addSubgroup N A) (outsideQuotTopEquiv E T)
        (outsideUnitsFixedEquiv E T) continuous_of_discreteTopology continuous_of_discreteTopology
        (outsideUnitsFixedEquiv_smul E T) z,
      explicitInfl2_eq_explicitMap2]
    refine DFunLike.congr_fun (Eq.trans ?_ (explicitMap2_comp G FT (GE ⧸ N)
      (FixedPoints.addSubgroup N A) (outsideQuotTopEquiv E T)
      (outsideUnitsFixedEquiv E T).toAddMonoidHom continuous_of_discreteTopology
      (outsideUnitsFixedEquiv_smul E T) GE A N.quotientMkContinuousMonoidHom
      (FixedPoints.addSubgroup N A).subtype (continuous_fixedPoints_addSubgroup_subtype GE A N)
      N.fixedPoints_subtype_quotientMk_smul)) z
    exact explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
      (ContinuousMonoidHom.ext fun g ↦ (congrArg (outsideQuotTopEquiv E T)
        (Subgroup.quotientMkContinuousMonoidHom_apply N g)).symm)
      (AddMonoidHom.ext fun _ ↦ rfl)
  rw [hcomp]
  exact (unitsRepH2Equiv E).injective.comp ((explicitInfl2_injective GE A N).comp h2Equiv.injective)

private theorem cyclotomicSimple_le_unramifiedOutside {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (hTℓ : primesAboveSet E ℓ ⊆ T) (r : ℕ) {ζ : SeparableClosure E} (hζ : ζ ^ (ℓ ^ r) = 1) :
    (IntermediateField.adjoin E {ζ}).map (sepEquivAlgClosure E).toAlgHom ≤
      unramifiedOutsideMaximalField E T := by
  rintro x ⟨y, hy, rfl⟩
  induction hy using IntermediateField.adjoin_induction with
  | mem b hb =>
    rw [Set.mem_singleton_iff] at hb
    subst hb
    have hpow : (sepEquivAlgClosure E b) ^ (ℓ ^ r) = 1 := by
      rw [← map_pow, hζ, map_one]
    exact kummer_mem_unramifiedOutsideMaximalField hTℓ r 1 (by simpa using hpow)
  | algebraMap a => simp
  | add _ _ _ _ ha hb =>
    exact (sepEquivAlgClosure E).map_add _ _ ▸ (unramifiedOutsideMaximalField E T).add_mem ha hb
  | mul _ _ _ _ ha hb =>
    exact (sepEquivAlgClosure E).map_mul _ _ ▸ (unramifiedOutsideMaximalField E T).mul_mem ha hb
  | inv _ _ ha =>
    exact (map_inv₀ (sepEquivAlgClosure E) _) ▸ (unramifiedOutsideMaximalField E T).inv_mem ha

private theorem outsideKerSubgroup_le_fixingSubgroup {E : Type} [Field E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (M : IntermediateField E (SeparableClosure E))
    (hM_sub : ∀ x : M,
      ((x.1 : SeparableClosure E) : AlgebraicClosure E) ∈ unramifiedOutsideMaximalField E T) :
    outsideKerSubgroup E T ≤ M.fixingSubgroup := fun g hg x ↦ by
  have hxT := hM_sub x
  have hg1 : absToOutsideHom E T g = 1 := hg
  have hact := congrArg (fun φ : unramifiedOutsideGaloisGroup E T ↦
    (φ ⟨((x.1 : SeparableClosure E) : AlgebraicClosure E), hxT⟩ : AlgebraicClosure E)) hg1
  change ((unramifiedOutsideMk E T ((absoluteGaloisGroupRestrictEquiv E).symm g)) _ :
    AlgebraicClosure E) = _ at hact
  rw [unramifiedOutsideMk_apply] at hact
  exact Subtype.ext ((absoluteGaloisGroupRestrictEquiv_symm_apply_coe E g x.1).symm.trans
    (((galAut ((absoluteGaloisGroupRestrictEquiv E).symm g)).restrictNormal_commutes
      (unramifiedOutsideMaximalField E T) ⟨_, hxT⟩).symm.trans hact))

private theorem exists_openNormal_unitsRepH2_of_subfield {E : Type} [Field E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (M : IntermediateField E (SeparableClosure E))
    [FiniteDimensional E M] [IsGalois E M] (hM_sub : ∀ x : M,
      ((x.1 : SeparableClosure E) : AlgebraicClosure E) ∈ unramifiedOutsideMaximalField E T)
    {β : Br E} (hbc : brBaseChange E M β = 0) :
    ∃ (V : OpenNormalSubgroup (AbsoluteGaloisGroup E)), outsideKerSubgroup E T ≤ V.toSubgroup ∧
      ∃ zU : H2 (AbsoluteGaloisGroup E ⧸ V.toSubgroup)
          (FixedPoints.addSubgroup V.toSubgroup (UnitsCoeff E)),
        unitsRepH2Equiv E (explicitInfl2 (AbsoluteGaloisGroup E) (UnitsCoeff E) V.toSubgroup zU) =
          β := by
  obtain ⟨y, hy⟩ := (mem_range_relBrInfl_iff_brBaseChange_eq_zero E M M.val β).mpr hbc
  obtain ⟨yL, hyL⟩ := (layerCohomologyEquiv M.val 2).surjective y
  have hN_le_V : outsideKerSubgroup E T ≤ (fixingOpenNormalSubgroup E M).toSubgroup := by
    rw [fixingOpenNormalSubgroup_eq_galoisOpenNormalSubgroup M.val,
      galoisOpenNormalSubgroup_toSubgroup, IntermediateField.fieldRange_val]
    exact outsideKerSubgroup_le_fixingSubgroup M hM_sub
  let V := fixingOpenNormalSubgroup E M
  refine ⟨V, hN_le_V, layerBrLevelEquiv V yL, ?_⟩
  exact (brLevelInfl_apply V (layerBrLevelEquiv V yL)).symm.trans
    ((brInfl_apply V yL).symm.trans
      ((relBrInfl_layerCohomologyEquiv E M M.val yL).symm.trans
        ((congrArg (relBrInfl E M M.val) hyL).trans hy)))

private theorem exists_cyclotomicAdjoin_subfield {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {E : Type} [Field E]
    [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primesAboveSet E ℓ ⊆ T) (r : ℕ) :
    ∃ (C : IntermediateField E (SeparableClosure E)),
      IsCyclotomicExtension {ℓ ^ r} E C ∧ FiniteDimensional E C ∧ NumberField C ∧
      ∀ x : C,
        ((x.1 : SeparableClosure E) : AlgebraicClosure E) ∈ unramifiedOutsideMaximalField E T := by
  have h_inst3 : NeZero (ℓ ^ r) := ⟨pow_ne_zero r hℓ.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure E) (ℓ ^ r)
  let C : IntermediateField E (SeparableClosure E) := IntermediateField.adjoin E {ζ}
  have h_inst4 : IsCyclotomicExtension {ℓ ^ r} E C :=
      hζ.intermediateField_adjoin_isCyclotomicExtension E
  have h_inst5 : FiniteDimensional E C := IsCyclotomicExtension.finiteDimensional {ℓ ^ r} E C
  exact ⟨C, inferInstance, inferInstance, NumberField.of_module_finite E C,
    fun x ↦ cyclotomicSimple_le_unramifiedOutside hTℓ r hζ.pow_eq_one ⟨x.1, x.2, rfl⟩⟩

private theorem exists_subfield_brBaseChange_eq_zero_of_subfield {E : Type} [Field E]
    [NumberField E] (C : IntermediateField E (SeparableClosure E)) [FiniteDimensional E C]
    [NumberField C] {β : Br E} (M₀ : IntermediateField E C) [IsGalois E M₀]
    (hloc0 : brLocalization M₀ (brBaseChange E M₀ β) = 0) :
    ∃ (M : IntermediateField E (SeparableClosure E)),
      FiniteDimensional E M ∧ IsGalois E M ∧ M ≤ C ∧ brBaseChange E M β = 0 := by
  have h_inst6 : FiniteDimensional E M₀ := FiniteDimensional.left E M₀ C
  have h_inst7 : NumberField M₀ := NumberField.of_module_finite E M₀
  have hβM₀ : brBaseChange E M₀ β = 0 :=
    brLocalization_injective M₀ (hloc0.trans (map_zero _).symm)
  let M : IntermediateField E (SeparableClosure E) := IntermediateField.lift M₀
  let eM : M₀ ≃ₐ[E] M := IntermediateField.liftAlgEquiv M₀
  exact ⟨M, eM.toLinearEquiv.finiteDimensional, IsGalois.of_algEquiv eM,
    IntermediateField.lift_le M₀, brBaseChange_eq_zero_of_algHom eM.toAlgHom hβM₀⟩

/-- Every $\ell$-primary global Brauer class $\beta \in \mathrm{Br}(E)[\ell^k]$ is inflated from a
unique $\ell^k$-torsion class in $H^2_{\mathrm{cont}}(G_{E, T}, E_T^\times)$ when
$S_{E, \ell} \subseteq T$. -/
theorem exists_sClosureToBr_eq_of_pow_nsmul_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (hTℓ : primesAboveSet E ℓ ⊆ T) {k : ℕ} (β : Br E) (hβ : (ℓ ^ k) • β = 0) :
    ∃ z : H2 (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T),
      (ℓ ^ k) • z = 0 ∧ sClosureToBr E T z = β := by
  let GE := AbsoluteGaloisGroup E
  let G := unramifiedOutsideGaloisGroup E T
  let FT := SClosureFieldUnitsAdd E T
  let A := UnitsCoeff E
  have hex_V : ∃ (V : OpenNormalSubgroup GE), outsideKerSubgroup E T ≤ V.toSubgroup ∧
      ∃ zU : H2 (GE ⧸ V.toSubgroup) (FixedPoints.addSubgroup V.toSubgroup A),
        unitsRepH2Equiv E (explicitInfl2 GE A V.toSubgroup zU) = β := by
    obtain ⟨r, hr⟩ := (eventually_exists_isCyclic_brLocalization_eq_zero E hℓ.out β hβ).exists
    obtain ⟨C, _, _, _, hC_sub⟩ := exists_cyclotomicAdjoin_subfield hTℓ r
    obtain ⟨M₀, _, _, hloc0⟩ := hr C
    obtain ⟨M, _, _, hM_le_C, hbcM⟩ := exists_subfield_brBaseChange_eq_zero_of_subfield C M₀ hloc0
    exact exists_openNormal_unitsRepH2_of_subfield M (fun x ↦ hC_sub ⟨x.1, hM_le_C x.2⟩) hbcM
  obtain ⟨V, hN_le_V, zU, hβ_eq⟩ := hex_V
  have hmap_cont : Continuous
      (QuotientGroup.map (outsideKerSubgroup E T) V.toSubgroup (MonoidHom.id _) hN_le_V) :=
    (QuotientGroup.isQuotientMap_mk (outsideKerSubgroup E T)).continuous_iff.mpr
      continuous_quotient_mk'
  let φQ : G →ₜ* (AbsoluteGaloisGroup E ⧸ V.toSubgroup) :=
    { toMonoidHom :=
        (QuotientGroup.map (outsideKerSubgroup E T) V.toSubgroup (MonoidHom.id _) hN_le_V).comp
          (outsideQuotTopEquiv E T).symm.toMonoidHom
      continuous_toFun := hmap_cont.comp (outsideQuotTopEquiv E T).symm.continuous }
  have hφg : ∀ g : GE, φQ (absToOutsideHom E T g) = (QuotientGroup.mk g : GE ⧸ V.toSubgroup) := by
    intro g
    have hsymm : (outsideQuotTopEquiv E T).symm (absToOutsideHom E T g) = QuotientGroup.mk g :=
      (outsideQuotTopEquiv E T).symm_apply_apply (QuotientGroup.mk g)
    change QuotientGroup.map (outsideKerSubgroup E T) V.toSubgroup (MonoidHom.id _) hN_le_V
      ((outsideQuotTopEquiv E T).symm (absToOutsideHom E T g)) = _
    rw [hsymm]
    rfl
  let fQ : FixedPoints.addSubgroup V.toSubgroup A →+ FT :=
    (outsideUnitsFixedEquiv E T).symm.toAddMonoidHom.comp (fixedPointsInclusion (M := A) hN_le_V)
  have hfQ_spec : ∀ u : FixedPoints.addSubgroup V.toSubgroup A,
      sClosureUnitsCoeffHom E T (fQ u) = u.1 := fun u ↦
    (congrArg Subtype.val ((outsideUnitsFixedEquiv E T).apply_symm_apply
      (fixedPointsInclusion (M := A) hN_le_V u))).trans (coe_fixedPointsInclusion hN_le_V u)
  have hfQ_smul : ∀ (γ : G) (u : FixedPoints.addSubgroup V.toSubgroup A),
      fQ (φQ γ • u) = γ • fQ u := by
    intro γ u
    obtain ⟨g, rfl⟩ := surjective_absToOutsideHom E T γ
    apply sClosureUnitsCoeffHom_injective E T
    rw [hfQ_spec, sClosureUnitsCoeffHom_smul E T g (fQ u), hfQ_spec, hφg g]
    rfl
  have hz_br : sClosureToBr E T (explicitMap2 (GE ⧸ V.toSubgroup)
      (FixedPoints.addSubgroup V.toSubgroup A) G FT φQ fQ continuous_of_discreteTopology
      hfQ_smul zU) = unitsRepH2Equiv E (explicitInfl2 GE A V.toSubgroup zU) := by
    dsimp only [sClosureToBr, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    apply congrArg (unitsRepH2Equiv E)
    rw [explicitInfl2_eq_explicitMap2]
    refine DFunLike.congr_fun (Eq.trans (explicitMap2_comp (GE ⧸ V.toSubgroup)
      (FixedPoints.addSubgroup V.toSubgroup A) G FT φQ fQ continuous_of_discreteTopology
      hfQ_smul GE A (absToOutsideHom E T) (sClosureUnitsCoeffHom E T)
      continuous_of_discreteTopology (sClosureUnitsCoeffHom_smul E T)).symm ?_) zU
    exact explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
      (ContinuousMonoidHom.ext fun g ↦
        (hφg g).trans (Subgroup.quotientMkContinuousMonoidHom_apply V.toSubgroup g).symm)
      (AddMonoidHom.ext hfQ_spec)
  refine ⟨_, ?_, hz_br.trans hβ_eq⟩
  apply sClosureToBr_injective E T
  rw [map_nsmul, hz_br, hβ_eq, hβ, map_zero]

/-- Any class in $H^2_{\mathrm{cont}}(G_{E, T}, U_T(E_T))$ inflates to a global Brauer class with
vanishing local invariant at every prime $v \notin T$. -/
theorem finiteInvAt_sClosureToBr_eq_zero_of_units {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (u : H2 (unramifiedOutsideGaloisGroup E T) (SClosureUnitsAdd E T))
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ T) :
    finiteInvAt E v
      (sClosureToBr E T
        (explicitCoeff2 (unramifiedOutsideGaloisGroup E T) (SClosureUnitsAdd E T)
          (sClosureUnitsInclHom E T) continuous_of_discreteTopology u)) = 0 := by
  classical
  induction u using QuotientAddGroup.induction_on with
  | _ c =>
    let G := unramifiedOutsideGaloisGroup E T
    let GE := AbsoluteGaloisGroup E
    let UT := SClosureUnitsAdd E T
    let FT := SClosureFieldUnitsAdd E T
    let β := sClosureToBr E T (explicitCoeff2 G UT (sClosureUnitsInclHom E T)
      continuous_of_discreteTopology (c : H2 G UT))
    obtain ⟨U_c, c_desc, hc_desc⟩ := exists_openNormalSubgroup_descendZ2 c
    obtain ⟨M_bar, ⟨_, _, hurM⟩, hM_le, hfix_le⟩ :=
      exists_galois_unramifiedOutside_fixing_le U_c.isOpen
    have h_inst8 : NumberField M_bar := NumberField.of_module_finite E M_bar
    let M : IntermediateField E (SeparableClosure E) := M_bar.comap (sepEquivAlgClosure E).toAlgHom
    let eM : M ≃ₐ[E] M_bar :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, Algebra.IsSeparable.isSeparable E x.1⟩, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have h_inst9 : FiniteDimensional E M := eM.symm.toLinearEquiv.finiteDimensional
    have h_inst10 : IsGalois E M := IsGalois.of_algEquiv eM.symm
    have h_inst11 : NumberField M := NumberField.of_module_finite E M
    have hur_M : Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal :=
      isUnramifiedIn_congr_ringEquiv eM (hurM v hv)
    have hval_mem_M : ∀ p : G × G, (((c : G × G → UT) p).toMul.1 : AlgebraicClosure E) ∈ M_bar :=
      fun ⟨g₁, g₂⟩ ↦ by
        have hfix_u : ∀ τ ∈ (M_bar.comap (unramifiedOutsideMaximalField E T).val).fixingSubgroup,
            τ • (((c : G × G → UT) (g₁, g₂)).toMul.1 : ↥(unramifiedOutsideMaximalField E T)) =
              ((c : G × G → UT) (g₁, g₂)).toMul.1 := fun τ hτ ↦ by
          have hst := (FixedPoints.mem_addSubgroup _ _ _).mp
            (c_desc.1 (QuotientGroup.mk g₁, QuotientGroup.mk g₂)).2 ⟨τ, hfix_le hτ⟩
          rw [hc_desc g₁ g₂] at hst
          exact congrArg (fun w : UT ↦ ((w.toMul.1 : (↥(unramifiedOutsideMaximalField E T))ˣ) :
              ↥(unramifiedOutsideMaximalField E T))) hst
        exact (InfiniteGalois.fixedField_fixingSubgroup
          (M_bar.comap (unramifiedOutsideMaximalField E T).val) ▸
            (IntermediateField.mem_fixedField_iff _ _).mpr hfix_u :
              (((c : G × G → UT) (g₁, g₂)).toMul.1 : ↥(unramifiedOutsideMaximalField E T)) ∈
                M_bar.comap (unramifiedOutsideMaximalField E T).val)
    let jM : M →ₐ[E] ↥(unramifiedOutsideMaximalField E T) :=
        (IntermediateField.inclusion hM_le).comp eM.toAlgHom
    let unitInM (p : G × G) : Mˣ :=
      Units.mk0 ⟨⟨(((c : G × G → UT) p).toMul.1 : AlgebraicClosure E),
        Algebra.IsSeparable.isSeparable E _⟩, hval_mem_M p⟩
        (fun h0 ↦ (((c : G × G → UT) p).toMul.1).ne_zero
          (Subtype.ext (congrArg (fun z : M ↦ (z.1 : AlgebraicClosure E)) h0)))
    have hunit_val : ∀ (p : G × G) (w : HeightOneSpectrum (𝓞 M)),
        w.under (𝓞 E) = v → w.valuation M (unitInM p : M) = 1 := fun p w hw ↦ by
      have hmap : Units.map jM.toMonoidHom (unitInM p) = ((c : G × G → UT) p).toMul.1 :=
        Units.ext (Subtype.ext rfl)
      exact (mem_sClosureUnits_iff_valuation_eq_one jM (unitInM p)).mp
        (hmap ▸ ((c : G × G → UT) p).toMul.2) w (hw.symm ▸ hv)
    let UM := M.val.fieldRange.fixingSubgroup
    have hUM_sub_ker : ∀ u ∈ UM, absToOutsideHom E T u ∈
        (M_bar.comap (unramifiedOutsideMaximalField E T).val).fixingSubgroup := fun u hu x ↦ by
      have hxM : (⟨(x.1 : AlgebraicClosure E), Algebra.IsSeparable.isSeparable E _⟩ :
          SeparableClosure E) ∈ M.val.fieldRange := by
        rw [IntermediateField.fieldRange_val]
        exact x.2
      have h1 := congrArg (Subtype.val : SeparableClosure E → AlgebraicClosure E)
        (hu ⟨⟨(x.1 : AlgebraicClosure E), Algebra.IsSeparable.isSeparable E _⟩, hxM⟩)
      have h2 := (absoluteGaloisGroupRestrictEquiv_symm_apply_coe E u
        ⟨(x.1 : AlgebraicClosure E), Algebra.IsSeparable.isSeparable E _⟩).symm
      have h3 : (((absToOutsideHom E T u) x.1 : ↥(unramifiedOutsideMaximalField E T)) :
          AlgebraicClosure E) =
          (galAut ((absoluteGaloisGroupRestrictEquiv E).symm u)) (x.1 : AlgebraicClosure E) := by
        change ((unramifiedOutsideMk E T _ x.1) : AlgebraicClosure E) = _
        rw [unramifiedOutsideMk_apply]
        exact (galAut ((absoluteGaloisGroupRestrictEquiv E).symm u)).restrictNormal_commutes
          (unramifiedOutsideMaximalField E T) (x.1 : ↥(unramifiedOutsideMaximalField E T))
      exact Subtype.ext (h3.trans (h2.symm.trans h1))
    let zBr : Z2 GE (UnitsCoeff E) :=
      cocyclesMap2 G FT GE (UnitsCoeff E) (absToOutsideHom E T) (sClosureUnitsCoeffHom E T)
        continuous_of_discreteTopology (sClosureUnitsCoeffHom_smul E T)
        (cocyclesMap2 G UT G FT (ContinuousMonoidHom.id G) (sClosureUnitsInclHom E T).toAddMonoidHom
          continuous_of_discreteTopology (fun g' m' ↦ (sClosureUnitsInclHom E T).map_smul g' m') c)
    have hzBr_val : ∀ a b : GE, zBr.1 (a, b) = sClosureUnitsCoeffHom E T
        (sClosureUnitsInclHom E T (c.1 (absToOutsideHom E T a, absToOutsideHom E T b))) :=
      fun a b ↦ (cocyclesMap2_apply G FT GE (UnitsCoeff E) (absToOutsideHom E T)
        (sClosureUnitsCoeffHom E T) continuous_of_discreteTopology
        (sClosureUnitsCoeffHom_smul E T) _ a b).trans (congrArg (sClosureUnitsCoeffHom E T)
          (cocyclesMap2_apply G UT G FT (ContinuousMonoidHom.id G)
            (sClosureUnitsInclHom E T).toAddMonoidHom continuous_of_discreteTopology
            (fun g' m' ↦ (sClosureUnitsInclHom E T).map_smul g' m')
            c (absToOutsideHom E T a) (absToOutsideHom E T b)))
    have hzBr_class : unitsRepH2Equiv E (zBr : H2 _ _) = β := by
      dsimp only [β, sClosureToBr, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [explicitCoeff2_mk, explicitMap2_mk]
      rfl
    have hzBr_const : ∀ (g₁ g₂ : GE) (u₁ u₂ : UM),
        zBr.1 (g₁ * u₁.1, g₂ * u₂.1) = zBr.1 (g₁, g₂) := fun g₁ g₂ u₁ u₂ ↦ by
      rw [hzBr_val, hzBr_val, map_mul, map_mul, ← hc_desc, ← hc_desc,
        (QuotientGroup.eq.mpr (by simpa using hfix_le (hUM_sub_ker u₁.1 u₁.2)) :
          (QuotientGroup.mk (absToOutsideHom E T g₁ * absToOutsideHom E T u₁.1) :
            G ⧸ U_c.toSubgroup) = QuotientGroup.mk (absToOutsideHom E T g₁)),
        (QuotientGroup.eq.mpr (by simpa using hfix_le (hUM_sub_ker u₂.1 u₂.2)) :
          (QuotientGroup.mk (absToOutsideHom E T g₂ * absToOutsideHom E T u₂.1) :
            G ⧸ U_c.toSubgroup) = QuotientGroup.mk (absToOutsideHom E T g₂))]
    let eGal : GE ⧸ UM ≃* Gal(M/E) := quotientFixingSubgroupFieldRangeEquiv E M M.val
    let uGal : Gal(M/E) × Gal(M/E) → Mˣ := fun q ↦
      unitInM (absToOutsideHom E T (Quotient.out (eGal.symm q.1)),
        absToOutsideHom E T (Quotient.out (eGal.symm q.2)))
    obtain ⟨cGal, hcGal_u, hcGal_eq⟩ := exists_relBrCocycle_eq E M M.val zBr uGal fun g₁ g₂ ↦ by
      rw [← quotientFixingSubgroupFieldRangeEquiv_mk E M M.val g₁,
        ← quotientFixingSubgroupFieldRangeEquiv_mk E M M.val g₂]
      set r₁ := Quotient.out (eGal.symm (eGal (QuotientGroup.mk g₁)))
      set r₂ := Quotient.out (eGal.symm (eGal (QuotientGroup.mk g₂)))
      have hcos1 : r₁⁻¹ * g₁ ∈ UM := by
        simpa only [r₁, eGal.symm_apply_apply] using
          QuotientGroup.eq.mp (QuotientGroup.out_eq' (g₁ : GE ⧸ UM))
      have hcos2 : r₂⁻¹ * g₂ ∈ UM := by
        simpa only [r₂, eGal.symm_apply_apply] using
          QuotientGroup.eq.mp (QuotientGroup.out_eq' (g₂ : GE ⧸ UM))
      have heq_z := hzBr_const r₁ r₂ ⟨r₁⁻¹ * g₁, hcos1⟩ ⟨r₂⁻¹ * g₂, hcos2⟩
      rw [mul_inv_cancel_left, mul_inv_cancel_left] at heq_z
      rw [heq_z, hzBr_val, embeddedUnitsEquivInvariants_apply]
      apply Additive.toMul.injective
      rw [toMul_coe_embeddedUnitsInvariants]
      dsimp only [sClosureUnitsInclHom]
      rw [(sClosureQuotientShortExact E T).inclDistribMulActionHom_apply]
      exact Units.ext (Subtype.ext rfl)
    have hrel_eq : relBrInfl E M M.val (groupCohomology.H2π _ cGal) = β := by
      rw [relBrInfl_H2π, hcGal_eq, hzBr_class]
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 E) (𝓞 M) v
    have h_inst12 : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
    have h_inst13 : Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal := hur_M w inferInstance inferInstance
    have h_inst14 : IsUnramified (v.adicCompletion E) (w.adicCompletion M) := by
      subst hw
      exact HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt _ w
    change finiteInvAt E v β = 0
    rw [← hrel_eq, finiteInvAt_eq_zero_iff]
    exact brBaseChange_relBrInfl_eq_zero (v.adicCompletion E) (w.adicCompletion M) E M M.val cGal
      fun σ₁ σ₂ ↦ by
        rw [hcGal_u (σ₁, σ₂)]
        exact (HeightOneSpectrum.unitsMap_algebraMap_mem_unitFiltration_zero_iff w _).mpr
          (hunit_val _ w hw)

/-- Global Brauer reciprocity on $S$-ramified $\ell^n$-Kummer cohomology for odd primes
$\ell \ne 2$: for any finite set $S$ of places of $F$, the local invariants of
`sRamifiedMuToBr F ↑S (pow_pos hℓ.out.pos n) w` vanish outside $S$ and sum to zero over $S$. -/
theorem sum_finiteInvAt_sRamifiedMuToBr_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ)
    (w : H2 (unramifiedOutsideGaloisGroup F ↑S) (SClosureRootsAdd F ↑S (ℓ ^ n))) :
    ∑ v ∈ S, finiteInvAt F v (sRamifiedMuToBr F ↑S (pow_pos hℓ.out.pos n) w) = 0 := by
  let β := sRamifiedMuToBr F ↑S (pow_pos hℓ.out.pos n) w
  have hout : ∀ v ∉ S, finiteInvAt F v β = 0 := fun v hv ↦
    finiteInvAt_sClosureToBr_eq_zero_of_units _ (by simpa using hv)
  have hβ_tors : (ℓ ^ n) • β = 0 := by
    have hw_tors : (ℓ ^ n) • w = 0 := nsmul_H2_eq_zero SClosureRootsAdd.nsmul_self_eq_zero w
    dsimp only [β]
    rw [← map_nsmul, hw_tors, map_zero]
  have hinf : ∀ u : InfinitePlace F, infiniteInvAt F u β = 0 := by
    intro u
    have h2 : 2 • infiniteInvAt F u β = 0 := infiniteInvAt_mem_torsionBy_two F u β
    have hln : (ℓ ^ n) • infiniteInvAt F u β = 0 := by
      rw [← map_nsmul, hβ_tors, map_zero]
    have hcop : Nat.Coprime (ℓ ^ n) 2 := ((Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr fun hdvd ↦
        hℓ2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hℓ.out.two_le)).pow_left n
    exact eq_zero_of_coprime_nsmul_eq_zero hcop hln h2
  have hsum := sumLocalInv_brLocalization_eq_zero F β
  rw [sumLocalInv_eq_sum F (brLocalization F β) fun v hv ↦ by
    rw [brLocalization_fst_apply, ← finiteInvAt_eq_zero_iff]
    exact hout v hv] at hsum
  have hfin_eq : (∑ v ∈ S, invMap (v.adicCompletion F) ((brLocalization F β).1 v)) =
      ∑ v ∈ S, finiteInvAt F v β :=
    Finset.sum_congr rfl fun v _ ↦ by rw [brLocalization_fst_apply, ← finiteInvAt_apply]
  have hinf_eq : (∑ u : InfinitePlace F, infiniteInvMap u ((brLocalization F β).2 u)) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by rw [brLocalization_snd_apply, ← infiniteInvAt_apply, hinf u]
  rw [hfin_eq, hinf_eq, add_zero] at hsum
  exact hsum

end BrauerDictionary
section DegreeThreeUnits

/-- For any prime $\ell$ and number field $E$, `primesAboveSet E ℓ` is nonempty. -/
theorem nonempty_primesAboveSet {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (E : Type u) [Field E]
    [NumberField E] : (primesAboveSet E ℓ).Nonempty := by
  have hne_top : Ideal.span {(ℓ : 𝓞 E)} ≠ ⊤ := fun htop ↦ by
    have hnorm_unit : IsUnit (Algebra.norm ℤ (ℓ : 𝓞 E)) :=
      (Ideal.span_singleton_eq_top.mp htop).map (Algebra.norm ℤ)
    have hnorm_eq : Algebra.norm ℤ (ℓ : 𝓞 E) = (ℓ : ℤ) ^ Module.finrank ℤ (𝓞 E) := by
      rw [show (ℓ : 𝓞 E) = algebraMap ℤ (𝓞 E) (ℓ : ℤ) by simp, Algebra.norm_algebraMap]
    rw [hnorm_eq] at hnorm_unit
    have hpos_rank : 0 < Module.finrank ℤ (𝓞 E) := RingOfIntegers.rank E ▸ Module.finrank_pos
    have hgt1 : (1 : ℤ) < (ℓ : ℤ) ^ Module.finrank ℤ (𝓞 E) :=
      one_lt_pow₀ (by exact_mod_cast hℓ.out.one_lt) hpos_rank.ne'
    have hpos : (0 : ℤ) < (ℓ : ℤ) ^ Module.finrank ℤ (𝓞 E) := by positivity
    have hu := Int.isUnit_iff.mp hnorm_unit
    omega
  obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(ℓ : 𝓞 E)}) hne_top
  exact ⟨⟨P, hP_max.isPrime, fun hbot ↦ hℓ.out.ne_zero (Nat.cast_eq_zero.mp
    (Ideal.mem_bot.mp (hbot ▸ hle (Ideal.mem_span_singleton_self _))))⟩,
    mem_primesAboveSet_iff.mpr (hle (Ideal.mem_span_singleton_self _))⟩

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver in
private theorem subsingleton_tateCohomology_idelesRep_three (E : Type) [Field E] [NumberField E]
    [IsTotallyComplex E] (M : Type) [Field M] [NumberField M] [Algebra E M] [IsGalois E M] :
    Subsingleton (tateCohomology (idelesRep E M) (3 : ℕ)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦
    eq_zero_of_forall_map_semilocal_eq_zero M 3 (fun v ↦ ?_) (fun w ↦ ?_)
  · obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 E) (𝓞 M) v
    let Kv := (w.under (𝓞 E)).adicCompletion E
    let Mw := w.adicCompletion M
    let ι : Mw →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift
    have h_inst17 : Subsingleton
        ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv Mw)).H (unitsFormation Kv) 3) :=
      (localClassFormation Kv).subsingleton_H3 _
    have hsub_loc : Subsingleton ↥(groupCohomology (Rep.ofAlgebraAutOnUnits Kv Mw) 3) :=
      (layerCohomologyEquiv ι 3).toEquiv.symm.subsingleton
    have hzero : IsZero (tateCohomology (semilocalUnitsRep M (w.under (𝓞 E))) 3) :=
      (@ModuleCat.isZero_of_subsingleton _ _
        (groupCohomology (Rep.ofAlgebraAutOnUnits Kv Mw) 3) hsub_loc).of_iso <|
        semilocalUnitsTateCohomologyIsoPos (w.under (𝓞 E)) w 3 ≪≫
          (TateCohomology.isoGroupCohomology 3).app _
    exact (ModuleCat.subsingleton_of_isZero hzero).elim _ 0
  · obtain ⟨u, hu⟩ := InfinitePlace.comap_surjective (K := M) w
    have hu' : u.comap (algebraMap E M) = w := hu
    have : u.LiesOver w := ⟨congrArg Subtype.val hu'⟩
    have hcard1 : Nat.card (u.Completion ≃ₐ[w.Completion] u.Completion) = 1 := by
      have hu_unr : u.IsUnramified E :=
        InfinitePlace.isUnramified_iff.mpr (.inr (hu'.symm ▸ IsTotallyComplex.isComplex w))
      obtain ⟨eComp⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr
        (InfinitePlace.IsUnramified.finrank_eq_one w hu_unr)
      have hsub : Subsingleton (u.Completion ≃ₐ[w.Completion] u.Completion) :=
        eComp.autCongr.toEquiv.symm.subsingleton
      exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩
    have hsub_inf : Subsingleton
        ↥(tateCohomology (Rep.ofAlgebraAutOnUnits w.Completion u.Completion) (3 : ℕ)) :=
      TauCeti.TateCohomology.subsingleton_tateCohomology_of_isUnit_natCard
        (hcard1 ▸ Nat.cast_one (R := ℤ) ▸ isUnit_one) (3 : ℕ)
    let eInf := (InfinitePlace.infiniteSemilocalUnitsTateCohomologyIsoPos w u 3).toLinearEquiv
    exact eInf.injective (hsub_inf.elim (eInf _) (eInf 0))

/-- Over a totally complex number field $E$, $H^3(\mathrm{Gal}(M/E), I_M) = 0$ on every open normal
layer $V \trianglelefteq G_E$. -/
theorem subsingleton_h3_ideleFormation_of_isTotallyComplex (E : Type) [Field E] [NumberField E]
    [IsTotallyComplex E] (V : OpenNormalSubgroup (AbsoluteGaloisGroup E)) :
    Subsingleton ((NormalLayer.ofOpenNormal V).H (ideleFormation E) 3) := by
  obtain ⟨M, _, _, rfl⟩ := exists_galoisOpenNormalSubgroup_eq V
  have h_inst15 : NumberField M := NumberField.of_module_finite E M
  let L := NormalLayer.ofOpenNormal (galoisOpenNormalSubgroup E M M.val)
  have htop : IntermediateField.fixedField L.top.toSubgroup = M := by
    rw [NormalLayer.top_ofOpenNormal]
    change IntermediateField.fixedField M.val.fieldRange.fixingSubgroup = M
    rw [IntermediateField.fieldRange_val]
    exact InfiniteGalois.fixedField_fixingSubgroup M
  let eGal : L.Gal ≃* Gal(M/E) := (NormalLayer.galOfOpenNormalEquiv _).trans
      ((QuotientGroup.quotientMulEquivOfEq (galoisOpenNormalSubgroup_toSubgroup E M M.val)).trans
        (quotientFixingSubgroupFieldRangeEquiv E M M.val))
  have heGal : ∀ (u : L.ground) (x : M),
      ((eGal (QuotientGroup.mk u) x : M) : SeparableClosure E) = (u : AbsoluteGaloisGroup E) x :=
    fun u x ↦ by
      have hmk : eGal (QuotientGroup.mk u) = M.val.restrictNormalHom u.1 := by
        dsimp only [eGal, MulEquiv.trans_apply]
        rw [NormalLayer.galOfOpenNormalEquiv_mk, QuotientGroup.quotientMulEquivOfEq_mk,
          quotientFixingSubgroupFieldRangeEquiv_mk]
      rw [hmk]
      exact M.val.restrictNormalHom_commutes u.1 x
  have := subsingleton_tateCohomology_idelesRep_three E M
  have hsub_ideles : Subsingleton ↥(groupCohomology (idelesRep E M) 3) :=
    ((TateCohomology.isoGroupCohomology 3).app
      (idelesRep E M)).toLinearEquiv.symm.toEquiv.subsingleton
  exact @Equiv.subsingleton _ _ (L.ideleCohomologyEquiv htop heGal 3).toEquiv hsub_ideles

private def toOfOpenNormalGround {E : Type} [Field E]
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup E)) (g : AbsoluteGaloisGroup E) :
    (NormalLayer.ofOpenNormal V).ground :=
  ⟨g, (NormalLayer.ground_ofOpenNormal V).symm ▸ Subgroup.mem_top g⟩

private theorem exists_ideleSumLocalInv_eq_of_cyclicSubfield {ℓ : ℕ} {E : Type} [Field E]
    [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (C : IntermediateField E (SeparableClosure E)) [FiniteDimensional E C] [NumberField C]
    [IsGalois E C] [IsCyclic Gal(C/E)] (hC_sub : ∀ x : C,
      ((x.1 : SeparableClosure E) : AlgebraicClosure E) ∈ unramifiedOutsideMaximalField E T)
    {b : ℕ} (w₀ : HeightOneSpectrum (𝓞 C))
    (hdvd_loc : ℓ ^ b ∣ Module.finrank ((w₀.under (𝓞 E)).adicCompletion E) (w₀.adicCompletion C))
    {q : AddCircle (1 : ℚ)} (hq : (ℓ ^ b) • q = 0) :
    ∃ (Vcyc : OpenNormalSubgroup (AbsoluteGaloisGroup E)),
      outsideKerSubgroup E T ≤ Vcyc.toSubgroup ∧
      ∃ y : (NormalLayer.ofOpenNormal Vcyc).H (ideleFormation E) 2,
        ideleSumLocalInv E (NormalLayer.ofOpenNormal Vcyc) y = q := by
  let Vcyc : OpenNormalSubgroup (AbsoluteGaloisGroup E) := galoisOpenNormalSubgroup E C C.val
  have hVcyc_ker : outsideKerSubgroup E T ≤ Vcyc.toSubgroup := by
    rw [galoisOpenNormalSubgroup_toSubgroup, IntermediateField.fieldRange_val]
    exact outsideKerSubgroup_le_fixingSubgroup C hC_sub
  let Lcyc := NormalLayer.ofOpenNormal Vcyc
  let eC : Lcyc.Gal ≃* Gal(C/E) := (NormalLayer.galOfOpenNormalEquiv Vcyc).trans
      ((QuotientGroup.quotientMulEquivOfEq (galoisOpenNormalSubgroup_toSubgroup E C C.val)).trans
        (quotientFixingSubgroupFieldRangeEquiv E C C.val))
  have h_inst19 : IsCyclic Lcyc.Gal := isCyclic_of_surjective eC.symm eC.symm.surjective
  obtain ⟨τ, hτ_stab⟩ :=
    C.val.exists_stabilizer_le_range_restrictNormalHom_comp_absoluteGaloisGroupMap
      (v := w₀.under (𝓞 E)) w₀
  let mapLoc : AbsoluteGaloisGroup ((w₀.under (𝓞 E)).adicCompletion E) →* Lcyc.Gal :=
    (QuotientGroup.mk' Lcyc.relativeTop).comp
      { toFun := fun g ↦ toOfOpenNormalGround Vcyc (absoluteGaloisGroupMap τ g)
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  have hstab_card : Module.finrank ((w₀.under (𝓞 E)).adicCompletion E) (w₀.adicCompletion C) ∣
      Nat.card mapLoc.range := by
    have hbij_decomp : Function.Bijective (decompositionHom (w₀.under (𝓞 E)) w₀) :=
      ⟨decompositionHom_injective (w₀.under (𝓞 E)) w₀,
        decompositionHom_surjective (w₀.under (𝓞 E)) w₀⟩
    have hcard_stab : Nat.card (MulAction.stabilizer Gal(C/E) w₀.asIdeal) =
        Module.finrank ((w₀.under (𝓞 E)).adicCompletion E) (w₀.adicCompletion C) :=
      (Nat.card_congr (Equiv.ofBijective _ hbij_decomp)).trans
        (IsGalois.card_aut_eq_finrank ((w₀.under (𝓞 E)).adicCompletion E) (w₀.adicCompletion C))
    let subStab : Subgroup Lcyc.Gal :=
      (MulAction.stabilizer Gal(C/E) w₀.asIdeal).comap eC.toMonoidHom
    have hsub_le : subStab ≤ mapLoc.range := fun γ hγ ↦ by
      obtain ⟨g, hg⟩ := hτ_stab hγ
      refine ⟨g, eC.injective ?_⟩
      change eC (QuotientGroup.mk
        (toOfOpenNormalGround Vcyc (absoluteGaloisGroupMap τ g))) = eC γ
      dsimp only [eC, MulEquiv.trans_apply]
      rw [NormalLayer.galOfOpenNormalEquiv_mk, QuotientGroup.quotientMulEquivOfEq_mk,
        quotientFixingSubgroupFieldRangeEquiv_mk]
      exact hg
    have hcard_sub : Nat.card (MulAction.stabilizer Gal(C/E) w₀.asIdeal) = Nat.card subStab :=
      Nat.card_congr { toFun := fun s ↦ ⟨eC.symm s.1, by simp [subStab, s.2]⟩
                       invFun := fun s ↦ ⟨eC s.1, s.2⟩
                       left_inv := fun s ↦ Subtype.ext (eC.apply_symm_apply s.1)
                       right_inv := fun s ↦ Subtype.ext (eC.symm_apply_apply s.1) }
    rw [← hcard_stab, hcard_sub]
    exact Subgroup.card_dvd_of_le hsub_le
  have hdvd_range : ℓ ^ b ∣ Nat.card mapLoc.range := dvd_trans hdvd_loc hstab_card
  have h_inst20 : IsCyclic mapLoc.range := Subgroup.isCyclic mapLoc.range
  obtain ⟨⟨γ, g₀, hg₀⟩, hord_γ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := mapLoc.range)
  have hord_gal : orderOf γ = Nat.card mapLoc.range := (Subgroup.orderOf_mk _ _).symm.trans hord_γ
  have h_inst21 : CommGroup Lcyc.Gal := IsCyclic.commGroup
  have hab_inj : Function.Injective (Group.Abelianization.of (G := Lcyc.Gal)) := fun a b h ↦ by
    simpa using congrArg (Group.Abelianization.lift (MonoidHom.id Lcyc.Gal)) h
  have hord_ab : orderOf (Group.Abelianization.of γ) = orderOf γ := orderOf_injective _ hab_inj γ
  obtain ⟨χ', hχ'⟩ :=
    CharacterModule.exists_apply_eq_inv_addOrderOf (Additive.ofMul (Group.Abelianization.of γ))
  have hg₀_mem : absoluteGaloisGroupMap τ g₀ ∈ Lcyc.ground :=
    (toOfOpenNormalGround Vcyc (absoluteGaloisGroupMap τ g₀)).2
  obtain ⟨y_cyc, hy_cyc⟩ :=
    exists_ideleSumLocalInv_eq_apply_absoluteGaloisGroupMap Lcyc χ' τ g₀ hg₀_mem
  have hmk_eq : (QuotientGroup.mk (⟨absoluteGaloisGroupMap τ g₀, hg₀_mem⟩ : Lcyc.ground) :
      Lcyc.Gal) = γ := hg₀
  rw [hmk_eq] at hy_cyc
  have hord_add : addOrderOf (Additive.ofMul (Group.Abelianization.of γ)) = Nat.card mapLoc.range :=
    (@addOrderOf_ofMul_eq_orderOf (Group.Abelianization Lcyc.Gal) _ (Group.Abelianization.of
      γ)).trans
      (hord_ab.trans hord_gal)
  have hy_inv : ideleSumLocalInv E Lcyc y_cyc =
      ((1 / (Nat.card mapLoc.range : ℚ) : ℚ) : AddCircle (1 : ℚ)) :=
    hy_cyc.trans (hχ'.trans (by rw [hord_add]))
  have hq_tors : (Nat.card mapLoc.range) • q = 0 := by
    obtain ⟨m_d, hm_d⟩ := hdvd_range
    rw [hm_d, mul_comm, mul_nsmul', hq, smul_zero]
  obtain ⟨z_m, hzm⟩ := AddCircle.exists_zsmul_eq_of_mem_torsionBy (1 : ℚ)
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α := mapLoc.range)).ne') hq_tors
  refine ⟨Vcyc, hVcyc_ker, z_m • y_cyc, ?_⟩
  rw [map_zsmul, hy_inv, ← hzm]

private theorem exists_openNormalSubgroup_ideleSumLocalInv_eq {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) {E : Type} [Field E] [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (hTℓ : primesAboveSet E ℓ ⊆ T) {b : ℕ} {q : AddCircle (1 : ℚ)} (hq : (ℓ ^ b) • q = 0) :
    ∃ (Vcyc : OpenNormalSubgroup (AbsoluteGaloisGroup E)),
      outsideKerSubgroup E T ≤ Vcyc.toSubgroup ∧
      ∃ y : (NormalLayer.ofOpenNormal Vcyc).H (ideleFormation E) 2,
        ideleSumLocalInv E (NormalLayer.ofOpenNormal Vcyc) y = q := by
  obtain ⟨v₀, _⟩ := nonempty_primesAboveSet (ℓ := ℓ) E
  obtain ⟨r, hr⟩ :=
    (IsCyclotomicExtension.eventually_pow_dvd_finrank_adicCompletion.{0} hℓ.out b v₀).exists
  have h_inst22 : NeZero (ℓ ^ r) := ⟨pow_ne_zero r hℓ.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure E) (ℓ ^ r)
  set C : IntermediateField E (SeparableClosure E) := IntermediateField.adjoin E {ζ}
  have h_inst23 : IsCyclotomicExtension {ℓ ^ r} E C :=
      hζ.intermediateField_adjoin_isCyclotomicExtension E
  have h_inst24 : FiniteDimensional E C := IsCyclotomicExtension.finiteDimensional {ℓ ^ r} E C
  have h_inst25 : NumberField C := NumberField.of_module_finite E C
  have h_inst26 : IsGalois E C := IsCyclotomicExtension.isGalois {ℓ ^ r} E C
  have h_inst27 : IsCyclic (ZMod (ℓ ^ r))ˣ := ZMod.isCyclic_units_of_prime_pow ℓ hℓ.out hℓ2 r
  have h_inst28 : IsCyclic Gal(C/E) := IsCyclotomicExtension.isCyclic_aut (n := ℓ ^ r) E C
  obtain ⟨w₀, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 E) (𝓞 C) v₀
  exact exists_ideleSumLocalInv_eq_of_cyclicSubfield C
    (fun x ↦ cyclotomicSimple_le_unramifiedOutside hTℓ r hζ.pow_eq_one ⟨x.1, x.2, rfl⟩)
    w₀ (hr C w₀) hq

private theorem exists_refinement_ideleToClassH2_eq_of_pow_nsmul {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) {E : Type} [Field E] [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (hTℓ : primesAboveSet E ℓ ⊆ T) (V₀ : OpenNormalSubgroup (AbsoluteGaloisGroup E))
    (hV₀ : outsideKerSubgroup E T ≤ V₀.toSubgroup) {b : ℕ}
    (c₁ : (NormalLayer.ofOpenNormal V₀).H (globalFormation E) 2) (hc₁ : (ℓ ^ b) • c₁ = 0) :
    ∃ (V₁ : OpenNormalSubgroup (AbsoluteGaloisGroup E)) (_ : outsideKerSubgroup E T ≤ V₁.toSubgroup)
      (R : LayerRefinement (NormalLayer.ofOpenNormal V₀) (NormalLayer.ofOpenNormal V₁))
      (y₁ : (NormalLayer.ofOpenNormal V₁).H (ideleFormation E) 2),
      ideleToClassH2 E (NormalLayer.ofOpenNormal V₁) y₁ =
        R.cohomologyInfl (globalFormation E) 2 c₁ := by
  have hq_tors : (ℓ ^ b) • globalInv E (NormalLayer.ofOpenNormal V₀) c₁ = 0 := by
    rw [← map_nsmul, hc₁, map_zero]
  obtain ⟨Vcyc, hVcyc_ker, y_cyc, hy_cyc⟩ :=
    exists_openNormalSubgroup_ideleSumLocalInv_eq hℓ2 hTℓ hq_tors
  let V₁ : OpenNormalSubgroup (AbsoluteGaloisGroup E) := V₀ ⊓ Vcyc
  let R₀ := LayerRefinement.ofOpenNormal (inf_le_left : V₁ ≤ V₀)
  let Rcyc := LayerRefinement.ofOpenNormal (inf_le_right : V₁ ≤ Vcyc)
  refine ⟨V₁, le_inf hV₀ hVcyc_ker, R₀, Rcyc.cohomologyInfl (ideleFormation E) 2 y_cyc, ?_⟩
  apply globalInv_injective (NormalLayer.ofOpenNormal V₁)
  rw [globalInv_ideleToClassH2, ideleSumLocalInv_infl, hy_cyc, globalInv_infl]

private def outsideIdeleShortExact (E : Type) [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) :
    DiscreteShortExact (AbsoluteGaloisGroup E ⧸ outsideKerSubgroup E T)
      (FixedPoints.addSubgroup (outsideKerSubgroup E T) (UnitsCoeff E))
      (FixedPoints.addSubgroup (outsideKerSubgroup E T) (IdeleCoeff E))
      (FixedPoints.addSubgroup (outsideKerSubgroup E T) (IdeleClassCoeff E)) :=
  let N := outsideKerSubgroup E T
  { incl := { toFun := fun x ↦ ⟨principalIdele E x.1, (FixedPoints.mem_addSubgroup N _ _).mpr
                fun n ↦ (map_smul (principalIdele E) n.1 x.1).symm.trans (congrArg
                  (principalIdele E) ((FixedPoints.mem_addSubgroup N _ x.1).mp x.2 n))⟩
              map_zero' := Subtype.ext (map_zero _)
              map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    proj := { toFun := fun x ↦ ⟨ideleClassMk E x.1, (FixedPoints.mem_addSubgroup N _ _).mpr
                fun n ↦ (map_smul (ideleClassMk E) n.1 x.1).symm.trans (congrArg
                  (ideleClassMk E) ((FixedPoints.mem_addSubgroup N _ x.1).mp x.2 n))⟩
              map_zero' := Subtype.ext (map_zero _)
              map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    incl_equivariant := fun q x ↦ by
      induction q using QuotientGroup.induction_on with
      | H g => exact Subtype.ext (map_smul (principalIdele E) g x.1)
    proj_equivariant := fun q x ↦ by
      induction q using QuotientGroup.induction_on with
      | H g => exact Subtype.ext (map_smul (ideleClassMk E) g x.1)
    incl_injective := fun _ _ h ↦ Subtype.ext (principalIdele_injective (congrArg Subtype.val h))
    proj_surjective := fun c ↦ by
      obtain ⟨b, hb_fix, hbc⟩ := exists_ideleClassMk_eq_of_isClosed N
        (isClosed_outsideKerSubgroup E T) fun v hv ↦
          (FixedPoints.mem_addSubgroup N (IdeleClassCoeff E) c.1).mp c.2 ⟨v, hv⟩
      exact ⟨⟨b, (FixedPoints.mem_addSubgroup N (IdeleCoeff E) b).mpr fun v ↦ hb_fix v.1 v.2⟩,
        Subtype.ext hbc⟩
    exact := fun b ↦ ⟨fun hb ↦ by
        obtain ⟨a, ha⟩ := ideleClassMk_eq_zero_iff.mp (congrArg Subtype.val hb)
        refine ⟨⟨a, (FixedPoints.mem_addSubgroup N (UnitsCoeff E) a).mpr fun v ↦
          principalIdele_injective ?_⟩, Subtype.ext ha⟩
        change principalIdele E (v.1 • a) = principalIdele E a
        rw [map_smul (principalIdele E) v.1 a, ha]
        exact (FixedPoints.mem_addSubgroup N (IdeleCoeff E) b.1).mp b.2 v,
      fun ⟨a, ha⟩ ↦ Subtype.ext (ideleClassMk_eq_zero_iff.mpr ⟨a.1, congrArg Subtype.val ha⟩)⟩ }

section QuotLayer
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TotallyDisconnectedSpace Γ] {N : Subgroup Γ} [N.Normal]
  {M : Type} [AddCommGroup M] [DistribMulAction Γ M]
private def toNormalLayerGround (V : OpenNormalSubgroup Γ) (g : Γ) :
    (NormalLayer.ofOpenNormal V).ground :=
  ⟨g, (NormalLayer.ground_ofOpenNormal V).symm ▸ Subgroup.mem_top g⟩

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
private theorem outsideQuotGal_ker (U : OpenNormalSubgroup (Γ ⧸ N)) (V : OpenNormalSubgroup Γ)
    (hpre : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup) :
    ((QuotientGroup.mk' U.toSubgroup).comp (QuotientGroup.mk' N)).ker = V.toSubgroup := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, ← Subgroup.mem_comap, hpre]

private def outsideQuotGalEquiv (U : OpenNormalSubgroup (Γ ⧸ N)) (V : OpenNormalSubgroup Γ)
    (hpre : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup) :
    ((Γ ⧸ N) ⧸ U.toSubgroup) ≃* (NormalLayer.ofOpenNormal V).Gal :=
  (QuotientGroup.quotientKerEquivOfSurjective
    ((QuotientGroup.mk' U.toSubgroup).comp (QuotientGroup.mk' N))
    ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _))).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (outsideQuotGal_ker U V hpre)).trans
      (NormalLayer.galOfOpenNormalEquiv V).symm)

private theorem outsideQuotGalEquiv_mk (U : OpenNormalSubgroup (Γ ⧸ N)) (V : OpenNormalSubgroup Γ)
    (hpre : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup) (g₀ : Γ) :
    outsideQuotGalEquiv U V hpre (QuotientGroup.mk (QuotientGroup.mk g₀)) =
      QuotientGroup.mk (toNormalLayerGround V g₀) := by
  apply (NormalLayer.galOfOpenNormalEquiv V).injective
  rw [NormalLayer.galOfOpenNormalEquiv_mk]
  dsimp only [outsideQuotGalEquiv, MulEquiv.trans_apply]
  rw [MulEquiv.apply_symm_apply]
  apply (QuotientGroup.quotientMulEquivOfEq (outsideQuotGal_ker U V hpre)).symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply (QuotientGroup.quotientKerEquivOfSurjective
    ((QuotientGroup.mk' U.toSubgroup).comp (QuotientGroup.mk' N))
    ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _))).injective
  rw [MulEquiv.apply_symm_apply]
  rfl

private def outsideQuotLevelEquiv (F : Formation Γ) (eM : M ≃+ F.toRep.V)
    (heM : ∀ (g : Γ) (m : M), eM (g • m) = F.toRep.ρ g (eM m))
    (U : OpenNormalSubgroup (Γ ⧸ N)) (V : OpenNormalSubgroup Γ) (hNV : N ≤ V.toSubgroup)
    (hpre : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup) :
    FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M) ≃+
      ((NormalLayer.ofOpenNormal V).rep F).V :=
  let fwd : FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M) →+
      ((NormalLayer.ofOpenNormal V).rep F).V :=
    { toFun := fun m ↦ ⟨eM m.1.1, F.mem_level.mpr fun g hg ↦ by
        rw [NormalLayer.top_ofOpenNormal] at hg
        change g ∈ V.toSubgroup at hg
        rw [← hpre] at hg
        rw [← heM]
        exact congrArg eM (congrArg Subtype.val
          ((FixedPoints.mem_addSubgroup _ _ _).mp m.2 ⟨QuotientGroup.mk g, hg⟩))⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  AddEquiv.ofBijective fwd
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (eM.injective (congrArg Subtype.val h))), fun w ↦ by
      obtain ⟨u, hu⟩ := eM.surjective w.1
      have huN : u ∈ FixedPoints.addSubgroup N M :=
        (FixedPoints.mem_addSubgroup _ _ _).mpr fun n ↦ eM.injective <| by
          change eM (n.1 • u) = _
          rw [heM, hu]
          exact F.mem_level.mp w.2 n.1 ((NormalLayer.top_ofOpenNormal V).symm ▸ hNV n.2)
      let uSub : FixedPoints.addSubgroup N M := ⟨u, huN⟩
      refine ⟨⟨uSub, (FixedPoints.mem_addSubgroup _ _ _).mpr fun q ↦ ?_⟩, Subtype.ext hu⟩
      obtain ⟨g, hg_eq⟩ := QuotientGroup.mk_surjective q.1
      have hg_top : g ∈ (NormalLayer.ofOpenNormal V).top := by
        rw [NormalLayer.top_ofOpenNormal]
        change g ∈ V.toSubgroup
        rw [← hpre]
        change QuotientGroup.mk' N g ∈ U.toSubgroup
        rw [QuotientGroup.mk'_apply, hg_eq]
        exact q.2
      change q.1 • uSub = uSub
      rw [← hg_eq]
      exact Subtype.ext (eM.injective ((heM g u).trans (hu ▸ F.mem_level.mp w.2 g hg_top)))⟩

private theorem outsideQuotLevelEquiv_coe (F : Formation Γ) (eM : M ≃+ F.toRep.V)
    (heM : ∀ (g : Γ) (m : M), eM (g • m) = F.toRep.ρ g (eM m))
    (U : OpenNormalSubgroup (Γ ⧸ N)) (V : OpenNormalSubgroup Γ) (hNV : N ≤ V.toSubgroup)
    (hpre : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup)
    (m : FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M)) :
    (outsideQuotLevelEquiv F eM heM U V hNV hpre m : F.toRep.V) = eM m.1.1 := rfl

private theorem outsideQuotLevelEquiv_smul (F : Formation Γ) (eM : M ≃+ F.toRep.V)
    (heM : ∀ (g : Γ) (m : M), eM (g • m) = F.toRep.ρ g (eM m))
    (U : OpenNormalSubgroup (Γ ⧸ N)) (V : OpenNormalSubgroup Γ) (hNV : N ≤ V.toSubgroup)
    (hpre : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup) (q : (Γ ⧸ N) ⧸ U.toSubgroup)
    (m : FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M)) :
    outsideQuotLevelEquiv F eM heM U V hNV hpre (q • m) =
      ((NormalLayer.ofOpenNormal V).rep F).ρ (outsideQuotGalEquiv U V hpre q)
        (outsideQuotLevelEquiv F eM heM U V hNV hpre m) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective g
  rw [outsideQuotGalEquiv_mk U V hpre g₀]
  refine Subtype.ext
    ((outsideQuotLevelEquiv_coe F eM heM U V hNV hpre _).trans ((heM g₀ m.1.1).trans ?_))
  have hrep := ((NormalLayer.ofOpenNormal V).rep_ρ_mk_apply_coe F (toNormalLayerGround V g₀)
    (outsideQuotLevelEquiv F eM heM U V hNV hpre m)).symm
  rwa [outsideQuotLevelEquiv_coe] at hrep

private def outsideQuotH2Equiv [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
    (F : Formation Γ) (eM : M ≃+ F.toRep.V)
    (heM : ∀ (g : Γ) (m : M), eM (g • m) = F.toRep.ρ g (eM m))
    (U : OpenNormalSubgroup (Γ ⧸ N)) (V : OpenNormalSubgroup Γ) (hNV : N ≤ V.toSubgroup)
    (hpre : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup) :
    H2 ((Γ ⧸ N) ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M)) ≃+
      (NormalLayer.ofOpenNormal V).H F 2 :=
  explicitH2AddEquivGroupCohomology (outsideQuotGalEquiv U V hpre)
    (outsideQuotLevelEquiv F eM heM U V hNV hpre)
    (outsideQuotLevelEquiv_smul F eM heM U V hNV hpre)

private theorem isOfFinAddOrder_outsideQuotH2 [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DiscreteTopology M] (F : Formation Γ) (eM : M ≃+ F.toRep.V)
    (heM : ∀ (g : Γ) (m : M), eM (g • m) = F.toRep.ρ g (eM m))
    (U : OpenNormalSubgroup (Γ ⧸ N)) (V : OpenNormalSubgroup Γ) (hNV : N ≤ V.toSubgroup)
    (hpre : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup)
    (d : H2 ((Γ ⧸ N) ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M))) :
    IsOfFinAddOrder d := by
  let eL := outsideQuotH2Equiv F eM heM U V hNV hpre
  let eT := ((TateCohomology.isoGroupCohomology 2).app
    ((NormalLayer.ofOpenNormal V).rep F)).toLinearEquiv
  have hkill_grp : Nat.card (NormalLayer.ofOpenNormal V).Gal • eL d = 0 :=
    eT.symm.injective ((map_nsmul eT.symm.toAddEquiv.toAddMonoidHom _ (eL d)).trans
      ((TauCeti.TateCohomology.natCard_nsmul_eq_zero _).trans eT.symm.map_zero.symm))
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨Nat.card (NormalLayer.ofOpenNormal V).Gal,
    Nat.card_pos, eL.injective ((map_nsmul eL.toAddMonoidHom _ d).trans
      (hkill_grp.trans eL.map_zero.symm))⟩

private theorem outsideQuotH2Equiv_transition [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DiscreteTopology M] (F : Formation Γ) (eM : M ≃+ F.toRep.V)
    (heM : ∀ (g : Γ) (m : M), eM (g • m) = F.toRep.ρ g (eM m))
    (U₀ U₁ : OpenNormalSubgroup (Γ ⧸ N)) (V₀ V₁ : OpenNormalSubgroup Γ)
    (hNV₀ : N ≤ V₀.toSubgroup) (hNV₁ : N ≤ V₁.toSubgroup)
    (hpre₀ : U₀.toSubgroup.comap (QuotientGroup.mk' N) = V₀.toSubgroup)
    (hpre₁ : U₁.toSubgroup.comap (QuotientGroup.mk' N) = V₁.toSubgroup) (hU : U₁ ≤ U₀)
    (R : LayerRefinement (NormalLayer.ofOpenNormal V₀) (NormalLayer.ofOpenNormal V₁))
    (d₀ : H2 ((Γ ⧸ N) ⧸ U₀.toSubgroup)
      (FixedPoints.addSubgroup U₀.toSubgroup (FixedPoints.addSubgroup N M))) :
    outsideQuotH2Equiv F eM heM U₁ V₁ hNV₁ hpre₁
      (explicitFiniteQuotientTransition2 (Γ ⧸ N) (FixedPoints.addSubgroup N M) U₀ U₁ hU d₀) =
      R.cohomologyInfl F 2 (outsideQuotH2Equiv F eM heM U₀ V₀ hNV₀ hpre₀ d₀) := by
  let qEquiv₀ := outsideQuotGalEquiv U₀ V₀ hpre₀
  let cEquiv₀ := outsideQuotLevelEquiv F eM heM U₀ V₀ hNV₀ hpre₀
  have hcEquiv₀_smul := outsideQuotLevelEquiv_smul F eM heM U₀ V₀ hNV₀ hpre₀
  let qEquiv₁ := outsideQuotGalEquiv U₁ V₁ hpre₁
  induction d₀ using QuotientAddGroup.induction_on with
  | _ z =>
    let cz₀ : groupCohomology.cocycles₂ ((NormalLayer.ofOpenNormal V₀).rep F) :=
      ⟨fun p ↦ cEquiv₀ ((z : ((Γ ⧸ N) ⧸ U₀.toSubgroup) × ((Γ ⧸ N) ⧸ U₀.toSubgroup) → _)
          (qEquiv₀.symm p.1, qEquiv₀.symm p.2)), by
        refine (groupCohomology.mem_cocycles₂_iff _).mpr fun a₁ a₂ a₃ ↦ ?_
        have hz := congrArg cEquiv₀
          ((mem_Z2_iff.mp z.2).2 (qEquiv₀.symm a₁) (qEquiv₀.symm a₂) (qEquiv₀.symm a₃))
        have ha := hcEquiv₀_smul (qEquiv₀.symm a₁)
          ((z : ((Γ ⧸ N) ⧸ U₀.toSubgroup) × ((Γ ⧸ N) ⧸ U₀.toSubgroup) → _)
            (qEquiv₀.symm a₂, qEquiv₀.symm a₃))
        rw [qEquiv₀.apply_symm_apply] at ha
        rw [map_add, map_add, ha] at hz
        simpa only [map_mul] using hz⟩
    have hc₁_mk : outsideQuotH2Equiv F eM heM U₀ V₀ hNV₀ hpre₀ (z : H2 _ _) =
        groupCohomology.H2π _ cz₀ :=
      explicitH2AddEquivGroupCohomology_mk qEquiv₀ cEquiv₀ hcEquiv₀_smul z cz₀ fun _ ↦ rfl
    rw [hc₁_mk, LayerRefinement.cohomologyInfl_def]
    have hmap := ConcreteCategory.congr_hom (groupCohomology.H2π_comp_map R.galHom (R.repHom F)) cz₀
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hmap
    rw [hmap, explicitFiniteQuotientTransition2_mk (Γ ⧸ N) (FixedPoints.addSubgroup N M) hU z]
    apply explicitH2AddEquivGroupCohomology_mk
    intro ⟨p₁, p₂⟩
    rw [TauCeti.groupCohomology.mapCocycles₂_apply]
    have hcoef := cocyclesMap2_apply ((Γ ⧸ N) ⧸ U₀.toSubgroup)
      (FixedPoints.addSubgroup U₀.toSubgroup (FixedPoints.addSubgroup N M))
      ((Γ ⧸ N) ⧸ U₁.toSubgroup)
      (FixedPoints.addSubgroup U₁.toSubgroup (FixedPoints.addSubgroup N M))
      (continuousFiniteQuotientMap (Γ ⧸ N) hU) (fixedPointsInclusion hU)
      continuous_of_discreteTopology
      (fixedPointsInclusion_continuousFiniteQuotientMap_smul (Γ ⧸ N)
        (FixedPoints.addSubgroup N M) hU) z (qEquiv₁.symm p₁) (qEquiv₁.symm p₂)
    refine Eq.trans ?_ (congrArg (outsideQuotLevelEquiv F eM heM U₁ V₁ hNV₁ hpre₁) hcoef).symm
    have hgal_mk : ∀ (p : (NormalLayer.ofOpenNormal V₁).Gal) (u : Γ),
        QuotientGroup.mk (QuotientGroup.mk u) = qEquiv₁.symm p →
        qEquiv₀.symm (R.galHom p) = QuotientGroup.mk (QuotientGroup.mk u) := fun p u hu ↦ by
      have hp : p = QuotientGroup.mk (toNormalLayerGround V₁ u) := by
        rw [← outsideQuotGalEquiv_mk U₁ V₁ hpre₁ u, hu, qEquiv₁.apply_symm_apply]
      have heq₀ : Subgroup.inclusion R.same_ground_toSubgroup.ge (toNormalLayerGround V₁ u) =
          toNormalLayerGround V₀ u := Subtype.ext rfl
      rw [hp, R.galHom_mk, heq₀, ← outsideQuotGalEquiv_mk U₀ V₀ hpre₀ u, qEquiv₀.symm_apply_apply]
    obtain ⟨g₁, hg₁_eq⟩ := QuotientGroup.mk_surjective (qEquiv₁.symm p₁)
    obtain ⟨g₂, hg₂_eq⟩ := QuotientGroup.mk_surjective (qEquiv₁.symm p₂)
    obtain ⟨u₁, rfl⟩ := QuotientGroup.mk_surjective g₁
    obtain ⟨u₂, rfl⟩ := QuotientGroup.mk_surjective g₂
    have hgal₁ := hgal_mk p₁ u₁ hg₁_eq
    have hgal₂ := hgal_mk p₂ u₂ hg₂_eq
    refine Subtype.ext ((R.repHom_hom_apply_coe F _).trans ?_)
    have hrhs := outsideQuotLevelEquiv_coe F eM heM U₁ V₁ hNV₁ hpre₁
      (fixedPointsInclusion (M := FixedPoints.addSubgroup N M) hU
        (z.1 (continuousFiniteQuotientMap (Γ ⧸ N) hU (qEquiv₁.symm p₁),
          continuousFiniteQuotientMap (Γ ⧸ N) hU (qEquiv₁.symm p₂))))
    have hlhs := outsideQuotLevelEquiv_coe F eM heM U₀ V₀ hNV₀ hpre₀
      (z.1 (qEquiv₀.symm (R.galHom p₁), qEquiv₀.symm (R.galHom p₂)))
    have hinc : ((fixedPointsInclusion (M := FixedPoints.addSubgroup N M) hU
        (z.1 (continuousFiniteQuotientMap (Γ ⧸ N) hU (qEquiv₁.symm p₁),
          continuousFiniteQuotientMap (Γ ⧸ N) hU (qEquiv₁.symm p₂)))) :
        FixedPoints.addSubgroup N M) =
        (z.1 (continuousFiniteQuotientMap (Γ ⧸ N) hU (qEquiv₁.symm p₁),
          continuousFiniteQuotientMap (Γ ⧸ N) hU (qEquiv₁.symm p₂))).1 :=
      coe_fixedPointsInclusion hU _
    refine (hlhs.trans ?_).trans
      ((congrArg (fun u : FixedPoints.addSubgroup N M ↦ eM u.1) hinc).symm.trans hrhs.symm)
    rw [hgal₁, hgal₂, ← hg₁_eq, ← hg₂_eq]
    simp

private theorem outsideQuotH2Equiv_explicitCoeff2 {M' : Type} [AddCommGroup M']
    [DistribMulAction Γ M'] [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
    [TopologicalSpace M'] [IsTopologicalAddGroup M'] [DiscreteTopology M']
    (F₁ F₂ : Formation Γ) (e₁ : M ≃+ F₁.toRep.V)
    (he₁ : ∀ (g : Γ) (m : M), e₁ (g • m) = F₁.toRep.ρ g (e₁ m))
    (e₂ : M' ≃+ F₂.toRep.V) (he₂ : ∀ (g : Γ) (m : M'), e₂ (g • m) = F₂.toRep.ρ g (e₂ m))
    (U : OpenNormalSubgroup (Γ ⧸ N)) (V : OpenNormalSubgroup Γ) (hNV : N ≤ V.toSubgroup)
    (hpre : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup)
    (projN : FixedPoints.addSubgroup N M →+[Γ ⧸ N] FixedPoints.addSubgroup N M')
    (φF : F₁.toRep ⟶ F₂.toRep) (hcomm : ∀ m : FixedPoints.addSubgroup N M,
      e₂ (projN m).1 = φF.hom (e₁ m.1))
    (b : H2 ((Γ ⧸ N) ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M))) :
    outsideQuotH2Equiv F₂ e₂ he₂ U V hNV hpre
      (explicitCoeff2 ((Γ ⧸ N) ⧸ U.toSubgroup) _
        (projN.fixedPointsQuotientMap U.toSubgroup :
          FixedPoints.addSubgroup U.toSubgroup
            (FixedPoints.addSubgroup N M) →+[(Γ ⧸ N) ⧸ U.toSubgroup]
          FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M'))
        continuous_of_discreteTopology b) =
      groupCohomology.map (MonoidHom.id _) ((NormalLayer.ofOpenNormal V).repMap φF) 2
        (outsideQuotH2Equiv F₁ e₁ he₁ U V hNV hpre b) := by
  let projU : FixedPoints.addSubgroup U.toSubgroup
      (FixedPoints.addSubgroup N M) →+[(Γ ⧸ N) ⧸ U.toSubgroup]
      FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M') :=
    projN.fixedPointsQuotientMap U.toSubgroup
  dsimp only [outsideQuotH2Equiv]
  exact explicitH2AddEquivGroupCohomology_explicitCoeff2 (outsideQuotGalEquiv U V hpre)
    (outsideQuotLevelEquiv F₁ e₁ he₁ U V hNV hpre)
    (outsideQuotLevelEquiv F₂ e₂ he₂ U V hNV hpre)
    (outsideQuotLevelEquiv_smul F₁ e₁ he₁ U V hNV hpre)
    (outsideQuotLevelEquiv_smul F₂ e₂ he₂ U V hNV hpre)
    projU continuous_of_discreteTopology
    ((NormalLayer.ofOpenNormal V).repMap φF) (fun m ↦ Subtype.ext <| by
      rw [outsideQuotLevelEquiv_coe, (NormalLayer.ofOpenNormal V).repMap_hom_apply_coe φF _,
        outsideQuotLevelEquiv_coe]
      have hval : (projU m : FixedPoints.addSubgroup N M') = projN m.1 :=
        projN.coe_fixedPointsQuotientMap U.toSubgroup m
      exact (congrArg e₂ (congrArg Subtype.val hval)).trans (hcomm m.1)) b

private theorem subsingleton_outsideQuot_groupCohomology
    (F : Formation Γ) (eM : M ≃+ F.toRep.V)
    (heM : ∀ (g : Γ) (m : M), eM (g • m) = F.toRep.ρ g (eM m))
    (U : OpenNormalSubgroup (Γ ⧸ N)) (V : OpenNormalSubgroup Γ) (hNV : N ≤ V.toSubgroup)
    (hpre : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup)
    (n : ℕ) [hsub : Subsingleton ↥((NormalLayer.ofOpenNormal V).H F n)] :
    Subsingleton ↥(groupCohomology
      (Rep.ofDistribMulAction ℤ ((Γ ⧸ N) ⧸ U.toSubgroup)
        (FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M))) n) := by
  let qEquiv := (outsideQuotGalEquiv U V hpre).symm
  let mAddEquiv := outsideQuotLevelEquiv F eM heM U V hNV hpre
  let mEquiv : FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M) ≃ₗ[ℤ]
      ((NormalLayer.ofOpenNormal V).rep F).V :=
    mAddEquiv.toLinearEquiv fun (c : ℤ) m ↦ map_zsmul mAddEquiv c m
  let isoGrp := groupCohomology.mapIso (B := (NormalLayer.ofOpenNormal V).rep F)
    (A := Rep.ofDistribMulAction ℤ ((Γ ⧸ N) ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N M)))
    qEquiv mEquiv.symm (fun g ↦ LinearMap.ext fun w ↦ mEquiv.injective <| by
      obtain ⟨m, rfl⟩ := mEquiv.surjective w
      change mAddEquiv (mEquiv.symm (((NormalLayer.ofOpenNormal V).rep F).ρ g (mAddEquiv m))) =
        mAddEquiv (qEquiv g • mEquiv.symm (mEquiv m))
      rw [mEquiv.symm_apply_apply]
      refine (mEquiv.apply_symm_apply _).trans ?_
      rw [outsideQuotLevelEquiv_smul F eM heM U V hNV hpre (qEquiv g) m]
      change _ = (((NormalLayer.ofOpenNormal V).rep F).ρ (qEquiv.symm (qEquiv g))) (mAddEquiv m)
      rw [qEquiv.symm_apply_apply]) n
  exact @Equiv.subsingleton _ _ isoGrp.toLinearEquiv.toEquiv.symm hsub

private theorem pow_nsmul_h3_outsideQuot_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    [T2Space (Γ ⧸ N)] [TotallyDisconnectedSpace (Γ ⧸ N)]
    {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [DistribMulAction Γ M₁] [DistribMulAction Γ M₂] [DistribMulAction Γ M₃]
    [TopologicalSpace M₁] [IsTopologicalAddGroup M₁] [DiscreteTopology M₁]
    [TopologicalSpace M₂] [IsTopologicalAddGroup M₂] [DiscreteTopology M₂]
    [TopologicalSpace M₃] [IsTopologicalAddGroup M₃] [DiscreteTopology M₃]
    [ContinuousSMul (Γ ⧸ N) (FixedPoints.addSubgroup N M₂)]
    [ContinuousSMul (Γ ⧸ N) (FixedPoints.addSubgroup N M₃)]
    (SN : DiscreteShortExact (Γ ⧸ N) (FixedPoints.addSubgroup N M₁)
      (FixedPoints.addSubgroup N M₂) (FixedPoints.addSubgroup N M₃))
    [Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (Γ ⧸ N) (FixedPoints.addSubgroup N M₂)))]
    (F₂ F₃ : Formation Γ) (e₂ : M₂ ≃+ F₂.toRep.V)
    (he₂ : ∀ (g : Γ) (m : M₂), e₂ (g • m) = F₂.toRep.ρ g (e₂ m))
    (e₃ : M₃ ≃+ F₃.toRep.V) (he₃ : ∀ (g : Γ) (m : M₃), e₃ (g • m) = F₃.toRep.ρ g (e₃ m))
    (φF : F₂.toRep ⟶ F₃.toRep)
    (hcomm : ∀ m : FixedPoints.addSubgroup N M₂,
      e₃ (SN.projDistribMulActionHom m).1 = φF.hom (e₂ m.1))
    (hlift : ∀ (V₀ : OpenNormalSubgroup Γ), N ≤ V₀.toSubgroup → ∀ {b : ℕ}
      (c₁ : (NormalLayer.ofOpenNormal V₀).H F₃ 2), (ℓ ^ b) • c₁ = 0 →
      ∃ (V₁ : OpenNormalSubgroup Γ) (_ : N ≤ V₁.toSubgroup)
        (R₀ : LayerRefinement (NormalLayer.ofOpenNormal V₀) (NormalLayer.ofOpenNormal V₁))
        (y₁ : (NormalLayer.ofOpenNormal V₁).H F₂ 2),
        groupCohomology.map (MonoidHom.id _) ((NormalLayer.ofOpenNormal V₁).repMap φF) 2 y₁ =
          R₀.cohomologyInfl F₃ 2 c₁)
    {k : ℕ} {xQ : continuousCohomology 3
      (ofDiscreteModule ℤ (Γ ⧸ N) (FixedPoints.addSubgroup N M₁))}
    (hxQ : (ℓ ^ k) • xQ = 0) : xQ = 0 := by
  let Q := Γ ⧸ N
  let B_N := FixedPoints.addSubgroup N M₂
  let C_N := FixedPoints.addSubgroup N M₃
  have h_inst29 : CompactSpace Q := Quotient.compactSpace
  have h_inst30 : R1Space Q := T2Space.r1Space
  have h_inst31 : WeaklyLocallyCompactSpace Q := ⟨fun _ ↦ ⟨Set.univ, isCompact_univ,
      Filter.univ_mem⟩⟩
  have h_inst32 : LocallyCompactSpace Q := WeaklyLocallyCompactSpace.locallyCompactSpace
  obtain ⟨c_raw, hc_raw⟩ := (SN.longExact_exact₁ 2 xQ).1 (Subsingleton.elim _ _)
  obtain ⟨c_cont, ⟨b₀, hb₀⟩, hc_delta⟩ := exists_mem_primaryComponent_apply_eq
    (SN.delta 2).hom hℓ.out (isAddTorsion_continuousCohomology (k := ℤ) 1 c_raw)
    ⟨k, hc_raw.symm ▸ hxQ⟩
  rw [hc_raw] at hc_delta
  let c₂ : H2 Q C_N := (explicitH2AddEquivContinuousCohomology Q C_N).symm c_cont
  have hc₂_tors : (ℓ ^ b₀) • c₂ = 0 := by
    dsimp only [c₂]
    rw [← map_nsmul, hb₀, map_zero]
  obtain ⟨U₀, d_raw, hd_infl⟩ := exists_explicitInfl2_eq c₂
  let V₀ : OpenNormalSubgroup Γ :=
    { toSubgroup := U₀.toSubgroup.comap (QuotientGroup.mk' N)
      isOpen' := U₀.isOpen.preimage continuous_quotient_mk'
      isNormal' := Subgroup.Normal.comap inferInstance (QuotientGroup.mk' N) }
  have hNV₀ : N ≤ V₀.toSubgroup := fun g hg ↦ by
    change QuotientGroup.mk' N g ∈ U₀.toSubgroup
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg]
    exact U₀.toSubgroup.one_mem
  have hpre_U₀ : U₀.toSubgroup.comap (QuotientGroup.mk' N) = V₀.toSubgroup := rfl
  have hd_tor : IsOfFinAddOrder d_raw :=
    isOfFinAddOrder_outsideQuotH2 F₃ e₃ he₃ U₀ V₀ hNV₀ hpre_U₀ _
  obtain ⟨d₀, ⟨b, hb⟩, hd₀_infl⟩ := exists_mem_primaryComponent_apply_eq
    (explicitInfl2 Q C_N U₀.toSubgroup) hℓ.out hd_tor ⟨b₀, hd_infl.symm ▸ hc₂_tors⟩
  rw [hd_infl] at hd₀_infl
  let eLayerC₀ := outsideQuotH2Equiv F₃ e₃ he₃ U₀ V₀ hNV₀ hpre_U₀
  let c₁ := eLayerC₀ d₀
  have hc₁_tors : (ℓ ^ b) • c₁ = 0 :=
    (map_nsmul eLayerC₀.toAddMonoidHom (ℓ ^ b) d₀).symm.trans
      ((congrArg eLayerC₀ hb).trans eLayerC₀.map_zero)
  obtain ⟨V₁, hNV₁, R₀, y₁, hy₁_eq⟩ := hlift V₀ hNV₀ c₁ hc₁_tors
  have hex_U₁ : ∃ U₁ : OpenNormalSubgroup Q,
      U₁.toSubgroup.comap (QuotientGroup.mk' N) = V₁.toSubgroup ∧ U₁ ≤ U₀ := by
    refine ⟨{ toSubgroup := V₁.toSubgroup.map (QuotientGroup.mk' N)
              isOpen' := QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ V₁.isOpen
              isNormal' := Subgroup.Normal.map V₁.isNormal' (QuotientGroup.mk' N)
                (QuotientGroup.mk'_surjective N) }, ?_, ?_⟩
    · ext g
      simp only [Subgroup.mem_comap, QuotientGroup.mk'_apply]
      exact ⟨fun ⟨g', hg', heq⟩ ↦ by
        simpa using V₁.toSubgroup.mul_mem hg' (hNV₁ (QuotientGroup.eq.mp heq)),
        fun hg ↦ ⟨g, hg, rfl⟩⟩
    · rintro _ ⟨g, hg, rfl⟩
      have hg0 : g ∈ (NormalLayer.ofOpenNormal V₀).top.toSubgroup :=
        R₀.top_toSubgroup_le ((NormalLayer.top_ofOpenNormal V₁).symm ▸ hg)
      rwa [NormalLayer.top_ofOpenNormal, ← hpre_U₀] at hg0
  obtain ⟨U₁, hpre_U₁, hU₁_le⟩ := hex_U₁
  let eLayerB₁ := outsideQuotH2Equiv F₂ e₂ he₂ U₁ V₁ hNV₁ hpre_U₁
  let eLayerC₁ := outsideQuotH2Equiv F₃ e₃ he₃ U₁ V₁ hNV₁ hpre_U₁
  let projU₁ : FixedPoints.addSubgroup U₁.toSubgroup B_N →+[Q ⧸ U₁.toSubgroup]
      FixedPoints.addSubgroup U₁.toSubgroup C_N :=
    SN.projDistribMulActionHom.fixedPointsQuotientMap U₁.toSubgroup
  let b₁ := eLayerB₁.symm y₁
  have hproj_b₁ : eLayerC₁ (explicitCoeff2 (Q ⧸ U₁.toSubgroup) _ projU₁
      continuous_of_discreteTopology b₁) = R₀.cohomologyInfl F₃ 2 c₁ := by
    refine (outsideQuotH2Equiv_explicitCoeff2 F₂ F₃ e₂ he₂ e₃ he₃ U₁ V₁ hNV₁ hpre_U₁
      SN.projDistribMulActionHom φF hcomm b₁).trans ?_
    rw [eLayerB₁.apply_symm_apply y₁, hy₁_eq]
  have htrans_d₀ := outsideQuotH2Equiv_transition F₃ e₃ he₃ U₀ U₁ V₀ V₁ hNV₀ hNV₁ hpre_U₀ hpre_U₁
    hU₁_le R₀ d₀
  have hb₁_eq : explicitCoeff2 (Q ⧸ U₁.toSubgroup) _ projU₁
      continuous_of_discreteTopology b₁ =
      explicitFiniteQuotientTransition2 Q C_N U₀ U₁ hU₁_le d₀ :=
    eLayerC₁.injective (hproj_b₁.trans htrans_d₀.symm)
  let bQ : H2 Q B_N := explicitInfl2 Q B_N U₁.toSubgroup b₁
  have hbQ_proj : explicitCoeff2 Q B_N SN.projDistribMulActionHom
      continuous_of_discreteTopology bQ = c₂ := by
    have hinfl_comm : (explicitCoeff2 Q B_N SN.projDistribMulActionHom
          continuous_of_discreteTopology).comp (explicitInfl2 Q B_N U₁.toSubgroup) =
        (explicitInfl2 Q C_N U₁.toSubgroup).comp
          (explicitCoeff2 (Q ⧸ U₁.toSubgroup) (FixedPoints.addSubgroup U₁.toSubgroup B_N)
            projU₁ continuous_of_discreteTopology) := by
      rw [explicitCoeff2_eq_explicitMap2, explicitInfl2_eq_explicitMap2,
        explicitInfl2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2]
      have hlhs := (explicitMap2_comp (Q ⧸ U₁.toSubgroup)
        (FixedPoints.addSubgroup U₁.toSubgroup B_N) Q B_N
        U₁.toSubgroup.quotientMkContinuousMonoidHom
        (FixedPoints.addSubgroup U₁.toSubgroup B_N).subtype
        (continuous_fixedPoints_addSubgroup_subtype Q B_N U₁.toSubgroup)
        U₁.toSubgroup.fixedPoints_subtype_quotientMk_smul
        Q C_N (ContinuousMonoidHom.id Q) SN.projDistribMulActionHom.toAddMonoidHom
        continuous_of_discreteTopology (fun g m ↦ SN.projDistribMulActionHom.map_smul g m)).symm
      have hrhs := (explicitMap2_comp (Q ⧸ U₁.toSubgroup)
        (FixedPoints.addSubgroup U₁.toSubgroup B_N) (Q ⧸ U₁.toSubgroup)
        (FixedPoints.addSubgroup U₁.toSubgroup C_N) (ContinuousMonoidHom.id _)
        projU₁.toAddMonoidHom continuous_of_discreteTopology (fun g m ↦ projU₁.map_smul g m)
        Q C_N U₁.toSubgroup.quotientMkContinuousMonoidHom
        (FixedPoints.addSubgroup U₁.toSubgroup C_N).subtype
        (continuous_fixedPoints_addSubgroup_subtype Q C_N U₁.toSubgroup)
        U₁.toSubgroup.fixedPoints_subtype_quotientMk_smul).symm
      refine hlhs.trans (Eq.trans ?_ hrhs.symm)
      exact explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ (ContinuousMonoidHom.ext fun _ ↦ rfl)
        (AddMonoidHom.ext fun m ↦ (SN.projDistribMulActionHom.coe_fixedPointsQuotientMap
          U₁.toSubgroup m).symm)
    refine (DFunLike.congr_fun hinfl_comm b₁).trans ?_
    rw [AddMonoidHom.comp_apply, hb₁_eq,
      explicitInfl2_explicitFiniteQuotientTransition2 hU₁_le d₀, hd₀_infl]
  let b_cont := explicitH2AddEquivContinuousCohomology Q B_N bQ
  have hc_cont_eq : coeffMap
      (ofDiscreteModuleMap SN.proj.toIntLinearMap SN.proj_equivariant) 2 b_cont = c_cont := by
    rw [← SN.ofDiscreteModuleMap_projDistribMulActionHom,
      explicitH2AddEquivContinuousCohomology_coeffMap, hbQ_proj,
      (explicitH2AddEquivContinuousCohomology Q C_N).apply_symm_apply]
  rw [← hc_delta, ← hc_cont_eq]
  exact (SN.longExact_exact₃ 2).apply_apply_eq_zero b_cont

end QuotLayer

private theorem subsingleton_h3_outsideIdele_of_isTotallyComplex (E : Type) [Field E]
    [NumberField E] [IsTotallyComplex E] (T : Set (HeightOneSpectrum (𝓞 E))) :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup E ⧸ outsideKerSubgroup E T)
        (FixedPoints.addSubgroup (outsideKerSubgroup E T) (IdeleCoeff E)))) := by
  let N := outsideKerSubgroup E T
  let Q := AbsoluteGaloisGroup E ⧸ N
  have h_inst33 : CompactSpace Q := Quotient.compactSpace
  have h_inst34 : T2Space Q := t2Space_outsideQuot E T
  have h_inst35 : TotallyDisconnectedSpace Q := totallyDisconnectedSpace_outsideQuot E T
  have h_inst36 : ContinuousSMul Q (FixedPoints.addSubgroup N (IdeleCoeff E)) :=
    continuousSMulQuotientFixedPointsOfContinuousSMul _ _ _
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨U, z, rfl⟩ := exists_continuousFiniteQuotientComparisonApp_eq x
  let V : OpenNormalSubgroup (AbsoluteGaloisGroup E) :=
    { toSubgroup := U.toSubgroup.comap (QuotientGroup.mk' N)
      isOpen' := U.isOpen.preimage continuous_quotient_mk'
      isNormal' := Subgroup.Normal.comap inferInstance (QuotientGroup.mk' N) }
  have hNV : N ≤ V.toSubgroup := fun g hg ↦ by
    change QuotientGroup.mk' N g ∈ U.toSubgroup
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg]
    exact U.toSubgroup.one_mem
  have hpre_V : U.toSubgroup.comap (QuotientGroup.mk' N) = V.toSubgroup := rfl
  have h_inst37 : Subsingleton ↥((NormalLayer.ofOpenNormal V).H (ideleFormation E) 3) :=
    subsingleton_h3_ideleFormation_of_isTotallyComplex E V
  have hsub_grp := subsingleton_outsideQuot_groupCohomology (ideleFormation E)
    (ideleCoeffEquivIdeleFormation E) (ideleCoeffEquivIdeleFormation_smul E) U V hNV hpre_V 3
  obtain ⟨e⟩ := nonempty_continuousCohomology_addEquiv_groupCohomology (Q ⧸ U.toSubgroup)
    (FixedPoints.addSubgroup U.toSubgroup (FixedPoints.addSubgroup N (IdeleCoeff E))) 3
  rw [(@Equiv.subsingleton _ _ e.toEquiv hsub_grp).elim z 0, map_zero]

/-- For an odd prime $\ell \ne 2$, a totally complex number field $E$, and a set
$T \supseteq S_{E, \ell}$ of finite places of $E$, every $\ell$-primary class in
$H^3_{\mathrm{cont}}(G_{E, T}, E_T^\times)$ vanishes. -/
theorem pow_nsmul_h3_closureUnits_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primesAboveSet E ℓ ⊆ T) {k : ℕ}
    {x : continuousCohomology 3
      (ofDiscreteModule ℤ (unramifiedOutsideGaloisGroup E T) (SClosureFieldUnitsAdd E T))}
    (hx : (ℓ ^ k) • x = 0) : x = 0 := by
  let G := unramifiedOutsideGaloisGroup E T
  let N := outsideKerSubgroup E T
  let Q := AbsoluteGaloisGroup E ⧸ N
  have h_inst38 : CompactSpace Q := Quotient.compactSpace
  have h_inst39 : T2Space Q := t2Space_outsideQuot E T
  have h_inst40 : TotallyDisconnectedSpace Q := totallyDisconnectedSpace_outsideQuot E T
  have h_inst41 : ContinuousSMul Q (FixedPoints.addSubgroup N (UnitsCoeff E)) :=
    continuousSMulQuotientFixedPointsOfContinuousSMul _ _ _
  have h_inst42 : ContinuousSMul Q (FixedPoints.addSubgroup N (IdeleCoeff E)) :=
    continuousSMulQuotientFixedPointsOfContinuousSMul _ _ _
  have h_inst43 : ContinuousSMul Q (FixedPoints.addSubgroup N (IdeleClassCoeff E)) :=
    continuousSMulQuotientFixedPointsOfContinuousSMul _ _ _
  have h_inst44 : Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ Q (FixedPoints.addSubgroup N (IdeleCoeff E)))) :=
    subsingleton_h3_outsideIdele_of_isTotallyComplex E T
  let fLin : SClosureFieldUnitsAdd E T ≃ₗ[ℤ] FixedPoints.addSubgroup N (UnitsCoeff E) :=
    (outsideUnitsFixedEquiv E T).toLinearEquiv fun (c : ℤ) m ↦
      map_zsmul (outsideUnitsFixedEquiv E T) c m
  let mapToQ := ContinuousCohomology.map
    (ContinuousMonoidHom.toContinuousMonoidHom (outsideQuotTopEquiv E T))
    (ofDiscreteModulePair
      (ContinuousMonoidHom.toContinuousMonoidHom (outsideQuotTopEquiv E T) : Q →* G)
      fLin.toLinearMap (outsideUnitsFixedEquiv_smul E T)) 3
  have hbij_Q : Function.Bijective mapToQ.hom :=
    map_ofDiscreteModulePair_bijective_of_continuousMulEquiv (R := ℤ)
      (outsideQuotTopEquiv E T) fLin (outsideUnitsFixedEquiv_smul E T) 3
  suffices hxQ0 : mapToQ.hom x = 0 from hbij_Q.1 (hxQ0.trans (map_zero mapToQ.hom).symm)
  exact pow_nsmul_h3_outsideQuot_eq_zero (outsideIdeleShortExact E T)
    (ideleFormation E) (globalFormation E) (ideleCoeffEquivIdeleFormation E)
    (ideleCoeffEquivIdeleFormation_smul E) (ideleClassCoeffEquivGlobalFormation E)
    (ideleClassCoeffEquivGlobalFormation_smul E) (ideleClassHom E)
    (fun m ↦ ((outsideIdeleShortExact E T).projDistribMulActionHom_apply m ▸
      (ideleClassHom_hom_apply E m.1).symm))
    (fun V₀ hV₀ _ c₁ hc₁ ↦ by
      obtain ⟨V₁, hV₁, R₀, y₁, hy₁⟩ :=
        exists_refinement_ideleToClassH2_eq_of_pow_nsmul hℓ2 hTℓ V₀ hV₀ c₁ hc₁
      exact ⟨V₁, hV₁, R₀, y₁, (ideleToClassH2_apply E _ y₁).symm.trans hy₁⟩)
    ((map_nsmul mapToQ.hom (ℓ ^ k) x).symm.trans (hx ▸ map_zero mapToQ.hom))
end DegreeThreeUnits
end PaperLib.NumberTheory.Iwasawa
end
