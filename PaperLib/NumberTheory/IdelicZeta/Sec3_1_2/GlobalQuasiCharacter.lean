module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_2.RealModulation
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units

/-!
# Global Idele Class Group, Local Tensor Decomposition, and Unramified Loci

This module equips the idele class group `C_F = NumberField.IdeleClassGroup (𝓞 F) F` of a number
field `F` with its canonical `ℝ>0`-modulation `ideleClassModulation`, establishes second
countability of `𝕀_F`, `C_F`, and `C_F¹` (hence countability of the connected components
`PontryaginDual C_F¹` of `Ω(C_F)`), proves the restricted tensor product decomposition
`c = ⨂_{v ∈ Σ_F} c_v` of every global quasi-character, and constructs the open
unramified-outside-`S` loci `Ω_S(C_F)` forming an open cover of `Ω(C_F)` together with the
biholomorphic identification `Ω(C_F / K̄_S) ≃ₘ^ω Ω_S(C_F)`.

## Main declarations

* `NumberField.IdelicZeta.QuasiCharSurface.ideleClassNormHom`: the continuous idele class norm
  `C_F →ₜ* ℝ≥0ˣ`.
* `NumberField.IdelicZeta.QuasiCharSurface.ideleClassModulation`: canonical `ℝ>0`-modulation on
  `C_F`.
* `NumberField.IdelicZeta.QuasiCharSurface.countable_heightOneSpectrum`,
  `NumberField.IdelicZeta.QuasiCharSurface.secondCountableTopology_ideleGroup`,
  `NumberField.IdelicZeta.QuasiCharSurface.secondCountableTopology_ideleClassGroup`,
  `NumberField.IdelicZeta.QuasiCharSurface.secondCountableTopology_ideleClassNormOne`,
  `NumberField.IdelicZeta.QuasiCharSurface.countable_pontryaginDual_ideleClassNormOne`:
  countability of finite places, second countability of `𝕀_F`, `C_F`, `C_F¹`, and countability of
  `PontryaginDual C_F¹`.
* `NumberField.IdelicZeta.QuasiCharSurface.ideleClassQuasiCharBiholomorphOfSection`,
  `NumberField.IdelicZeta.QuasiCharSurface.ideleClassQuasiCharBiholomorphOfInfinitePlace`:
  biholomorphic identifications `Ω(C_F) ≃ₘ^ω ℂ × PontryaginDual C_F¹`.
* `NumberField.IdelicZeta.QuasiCharSurface.hasFiniteMulSupport_finiteComponent_ideleFiniteCoord`,
  `NumberField.IdelicZeta.QuasiCharSurface.ideleClassQuasiChar_eq_prod_localComponents`,
  `NumberField.IdelicZeta.QuasiCharSurface.ideleClassQuasiChar_ext_localComponents`: local tensor
  product decomposition `c = ⨂_{v ∈ Σ_F} c_v` and extensionality of global quasi-characters.
* `NumberField.IdelicZeta.QuasiCharSurface.integralUnitsOutsideS`,
  `NumberField.IdelicZeta.QuasiCharSurface.integralUnitsOutsideSClassSubgroup`: the compact
  subgroup `K_S ≤ 𝕀_F` of integral units outside `S` and its image `K̄_S ≤ C_F¹`.
* `NumberField.IdelicZeta.QuasiCharSurface.unramifiedOutsideS`,
  `NumberField.IdelicZeta.QuasiCharSurface.unramifiedOutsideSOpens`,
  `NumberField.IdelicZeta.QuasiCharSurface.iUnion_unramifiedOutsideS_eq_univ`: clopen
  unramified-outside-`S` loci `Ω_S(C_F)` forming an open cover of `Ω(C_F)`.
* `NumberField.IdelicZeta.QuasiCharSurface.UnramifiedIdeleClassQuotient`,
  `NumberField.IdelicZeta.QuasiCharSurface.unramifiedQuotientModulation`,
  `NumberField.IdelicZeta.QuasiCharSurface.unramifiedQuotientPullbackBiholomorph`: the unramified
  quotient `C_F / K̄_S`, its `ℝ>0`-modulation, and the biholomorphism `Ω(C_F / K̄_S) ≃ₘ^ω Ω_S(C_F)`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField Set Topology Filter TauCeti.GlobalNumberFields
open scoped Manifold ContDiff NNReal NumberField RestrictedProduct

namespace NumberField.IdelicZeta.QuasiCharSurface

/-! ### Part 1: `C_F` as an `ℝ>0`-modulated group and countability of components -/

/-- The idele class norm `C_F →ₜ* ℝ>0` as a continuous homomorphism. -/
def ideleClassNormHom (F : Type*) [Field F] [NumberField F] :
    NumberField.IdeleClassGroup (𝓞 F) F →ₜ* ℝ≥0ˣ :=
  ⟨TauCeti.GlobalNumberFields.ideleClassNorm, TauCeti.GlobalNumberFields.continuous_ideleClassNorm⟩

/-- Evaluating `ideleClassNormHom F` gives `TauCeti.GlobalNumberFields.ideleClassNorm`. -/
@[simp]
theorem ideleClassNormHom_apply {F : Type*} [Field F] [NumberField F]
    (c : NumberField.IdeleClassGroup (𝓞 F) F) :
    ideleClassNormHom F c = TauCeti.GlobalNumberFields.ideleClassNorm c := by
  rfl

/-- The kernel of `ideleClassNormHom F` is the norm-one idele class group `C_F¹`. -/
theorem ker_ideleClassNormHom_eq_normOne (F : Type*) [Field F] [NumberField F] :
    (ideleClassNormHom F).ker = TauCeti.GlobalNumberFields.IdeleClassGroup.normOne F := by
  ext c
  rw [MonoidHom.mem_ker, TauCeti.GlobalNumberFields.IdeleClassGroup.mem_normOne_iff]
  rfl

/-- The canonical `ℝ>0`-modulation on the idele class group `C_F` of a number field `F`, given by
the idele class norm `ideleClassNormHom F`, whose kernel `C_F¹` is compact and which admits
continuous homomorphic sections at every infinite place. -/
def ideleClassModulation (F : Type*) [Field F] [NumberField F] :
    RealModulation (NumberField.IdeleClassGroup (𝓞 F) F) where
  norm := ideleClassNormHom F
  compact_ker := by
    rw [ker_ideleClassNormHom_eq_normOne]
    exact TauCeti.GlobalNumberFields.IdeleClassGroup.compactSpace_normOne F
  exists_section := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
    exact ⟨TauCeti.GlobalNumberFields.ideleClassNormSection F w,
      TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w⟩

/-- The norm of `ideleClassModulation F` is `ideleClassNormHom F`. -/
@[simp]
theorem ideleClassModulation_norm (F : Type*) [Field F] [NumberField F] :
    (ideleClassModulation F).norm = ideleClassNormHom F := by
  rfl

/-- The set of finite places (nonzero prime ideals of `𝓞 F`) of a number field `F` is countable. -/
theorem countable_heightOneSpectrum (F : Type*) [Field F] [NumberField F] :
    Countable (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := by
  have : Countable (𝓞 F) := Countable.of_moduleFinite (R := ℤ)
  have hfg : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      ∃ s : Finset (𝓞 F), Ideal.span (s : Set (𝓞 F)) = v.asIdeal :=
    fun v ↦ IsNoetherian.noetherian v.asIdeal
  choose s hs using hfg
  refine Function.Injective.countable (f := s) fun v₁ v₂ h ↦ ?_
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [← hs v₁, ← hs v₂, h]

/-- Each archimedean completion `F_w` of a field is second countable. -/
private theorem secondCountableTopology_infiniteCompletion {F : Type*} [Field F]
    (w : NumberField.InfinitePlace F) : SecondCountableTopology w.Completion := by
  rcases w.isReal_or_isComplex with hw | hw
  · exact (NumberField.InfinitePlace.Completion.continuousMulEquivRealOfIsReal
      hw).toHomeomorph.secondCountableTopology
  · exact (NumberField.InfinitePlace.Completion.continuousMulEquivComplexOfIsComplex
      hw).toHomeomorph.secondCountableTopology

/-- The units of a second-countable topological monoid form a second-countable space. -/
private theorem secondCountableTopology_units {M : Type*} [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ := by
  have : SecondCountableTopology Mᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The idele group `𝕀_F` of a number field `F` is second countable. -/
theorem secondCountableTopology_ideleGroup (F : Type*) [Field F] [NumberField F] :
    SecondCountableTopology (NumberField.IdeleGroup (𝓞 F) F) := by
  have : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  have (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion w
  have (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
    secondCountableTopology_units
  have (v : HeightOneSpectrum (𝓞 F)) : SecondCountableTopology (v.adicCompletion F) :=
    inferInstance
  have (v : HeightOneSpectrum (𝓞 F)) : SecondCountableTopology (v.adicCompletion F)ˣ :=
    secondCountableTopology_units
  let R (v : HeightOneSpectrum (𝓞 F)) : Type _ := (v.adicCompletion F)ˣ
  let B (v : HeightOneSpectrum (𝓞 F)) : Set (R v) :=
    ((Submonoid.ofClass (v.adicCompletionIntegers F)).units : Set (R v))
  have hBopen (v : HeightOneSpectrum (𝓞 F)) : IsOpen (B v) :=
    Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)
  let U (S : Finset (HeightOneSpectrum (𝓞 F))) : Set (Πʳ v : HeightOneSpectrum (𝓞 F), [R v, B v]) :=
    Set.range (RestrictedProduct.inclusion R B
      (le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite))
  have hU_open (S : Finset (HeightOneSpectrum (𝓞 F))) : IsOpen (U S) :=
    (RestrictedProduct.isOpenEmbedding_inclusion_principal hBopen
      (le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite)).isOpen_range
  have (S : Finset (HeightOneSpectrum (𝓞 F))) : SecondCountableTopology (U S) := by
    have hS : (cofinite : Filter (HeightOneSpectrum (𝓞 F))) ≤ 𝓟 (S : Set _)ᶜ :=
      le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
    have : SecondCountableTopology (Πʳ v : HeightOneSpectrum (𝓞 F), [R v, B v]_[𝓟 (S : Set _)ᶜ]) :=
      (RestrictedProduct.isEmbedding_coe_of_principal (R := R) (A := B)
        (S := (S : Set _)ᶜ)).secondCountableTopology
    exact (RestrictedProduct.isEmbedding_inclusion_principal hS).toHomeomorph.symm
      |>.secondCountableTopology
  have hU_cover : ⋃ S : Finset (HeightOneSpectrum (𝓞 F)), U S = Set.univ := by
    classical
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    have hfin : {v : HeightOneSpectrum (𝓞 F) | x v ∉ B v}.Finite :=
      Filter.eventually_cofinite.mp x.2
    refine ⟨hfin.toFinset, ?_⟩
    refine ⟨⟨x, Filter.eventually_principal.mpr fun v hv ↦ ?_⟩, rfl⟩
    by_contra hnot
    exact hv (hfin.mem_toFinset.mpr hnot)
  have : SecondCountableTopology (Πʳ v : HeightOneSpectrum (𝓞 F), [R v, B v]) :=
    TopologicalSpace.secondCountableTopology_of_countable_cover hU_open hU_cover
  exact (NumberField.IdeleGroup.localUnitsEquiv (𝓞 F) F).toHomeomorph.secondCountableTopology

/-- The idele class group `C_F` of a number field `F` is second countable. -/
theorem secondCountableTopology_ideleClassGroup (F : Type*) [Field F] [NumberField F] :
    SecondCountableTopology (NumberField.IdeleClassGroup (𝓞 F) F) := by
  have : SecondCountableTopology (NumberField.IdeleGroup (𝓞 F) F) :=
    secondCountableTopology_ideleGroup F
  exact (QuotientGroup.isOpenQuotientMap_mk
    (N := IdeleGroup.principalSubgroup (𝓞 F) F)).secondCountableTopology

/-- The norm-one idele class group `C_F¹` of a number field `F` is second countable. -/
theorem secondCountableTopology_ideleClassNormOne (F : Type*) [Field F] [NumberField F] :
    SecondCountableTopology (ideleClassModulation F).norm.ker := by
  have : SecondCountableTopology (NumberField.IdeleClassGroup (𝓞 F) F) :=
    secondCountableTopology_ideleClassGroup F
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The Pontryagin dual of `C_F¹` (the space of connected components of `Ω(C_F)`) is countable. -/
theorem countable_pontryaginDual_ideleClassNormOne (F : Type*) [Field F] [NumberField F] :
    Countable (PontryaginDual (ideleClassModulation F).norm.ker) := by
  have : CompactSpace (ideleClassModulation F).norm.ker := (ideleClassModulation F).compact_ker
  have : SecondCountableTopology (ideleClassModulation F).norm.ker :=
    secondCountableTopology_ideleClassNormOne F
  exact countable_pontryaginDual

/-- A continuous homomorphic section `τ : ℝ>0 →ₜ* C_F` of the idele class norm identifies `Ω(C_F)`
biholomorphically with `ℂ × PontryaginDual C_F¹`. -/
def ideleClassQuasiCharBiholomorphOfSection (F : Type*) [Field F] [NumberField F]
    (τ : ℝ≥0ˣ →ₜ* NumberField.IdeleClassGroup (𝓞 F) F)
    (hτ : Function.RightInverse τ (ideleClassNormHom F)) :
    let _ := (ideleClassModulation F).compact_ker
    let _ := (ideleClassModulation F).chartedSpace
    (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      (ℂ × PontryaginDual (ideleClassModulation F).norm.ker) :=
  (ideleClassModulation F).biholomorphOfSection τ hτ

/-- Evaluating `ideleClassQuasiCharBiholomorphOfSection F τ hτ` gives the complex exponent along
`τ` and the restriction to `C_F¹`. -/
theorem ideleClassQuasiCharBiholomorphOfSection_apply (F : Type*) [Field F] [NumberField F]
    (τ : ℝ≥0ˣ →ₜ* NumberField.IdeleClassGroup (𝓞 F) F)
    (hτ : Function.RightInverse τ (ideleClassNormHom F))
    (χ : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) :
    let _ := (ideleClassModulation F).compact_ker
    let _ := (ideleClassModulation F).chartedSpace
    ideleClassQuasiCharBiholomorphOfSection F τ hτ χ =
      ((nnrealUnitsQuasiCharEquiv (χ.comp τ)).toAdd, (ideleClassModulation F).restrictKer χ) :=
  (ideleClassModulation F).biholomorphOfSection_apply τ hτ χ

/-- Evaluating `(ideleClassQuasiCharBiholomorphOfSection F τ hτ).symm` at `(s, 1)` gives the
idelic norm-power quasi-character `|·|_F^s`. -/
theorem ideleClassQuasiCharBiholomorphOfSection_symm_apply_one (F : Type*) [Field F] [NumberField F]
    (τ : ℝ≥0ˣ →ₜ* NumberField.IdeleClassGroup (𝓞 F) F)
    (hτ : Function.RightInverse τ (ideleClassNormHom F)) (s : ℂ) :
    let _ := (ideleClassModulation F).compact_ker
    let _ := (ideleClassModulation F).chartedSpace
    (ideleClassQuasiCharBiholomorphOfSection F τ hτ).symm (s, 1) =
      (ideleClassModulation F).normPow s :=
  (ideleClassModulation F).biholomorphOfSection_symm_apply_one τ hτ s

/-- The canonical norm section at an infinite place `w` identifies `Ω(C_F)` biholomorphically with
`ℂ × PontryaginDual C_F¹`. -/
def ideleClassQuasiCharBiholomorphOfInfinitePlace (F : Type*) [Field F] [NumberField F]
    (w : NumberField.InfinitePlace F) :
    let _ := (ideleClassModulation F).compact_ker
    let _ := (ideleClassModulation F).chartedSpace
    (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      (ℂ × PontryaginDual (ideleClassModulation F).norm.ker) :=
  ideleClassQuasiCharBiholomorphOfSection F
    (TauCeti.GlobalNumberFields.ideleClassNormSection F w)
    (TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w)

/-- Evaluating `ideleClassQuasiCharBiholomorphOfInfinitePlace F w` gives the complex exponent along
`ideleClassNormSection F w` and the restriction to `C_F¹`. -/
theorem ideleClassQuasiCharBiholomorphOfInfinitePlace_apply (F : Type*) [Field F] [NumberField F]
    (w : NumberField.InfinitePlace F)
    (χ : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) :
    let _ := (ideleClassModulation F).compact_ker
    let _ := (ideleClassModulation F).chartedSpace
    ideleClassQuasiCharBiholomorphOfInfinitePlace F w χ =
      ((nnrealUnitsQuasiCharEquiv
          (χ.comp (TauCeti.GlobalNumberFields.ideleClassNormSection F w))).toAdd,
        (ideleClassModulation F).restrictKer χ) :=
  ideleClassQuasiCharBiholomorphOfSection_apply F
    (TauCeti.GlobalNumberFields.ideleClassNormSection F w)
    (TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w) χ

/-- Evaluating `(ideleClassQuasiCharBiholomorphOfInfinitePlace F w).symm` at `(s, 1)` gives the
idelic norm-power quasi-character `|·|_F^s`. -/
theorem ideleClassQuasiCharBiholomorphOfInfinitePlace_symm_apply_one
    (F : Type*) [Field F] [NumberField F] (w : NumberField.InfinitePlace F) (s : ℂ) :
    let _ := (ideleClassModulation F).compact_ker
    let _ := (ideleClassModulation F).chartedSpace
    (ideleClassQuasiCharBiholomorphOfInfinitePlace F w).symm (s, 1) =
      (ideleClassModulation F).normPow s :=
  ideleClassQuasiCharBiholomorphOfSection_symm_apply_one F
    (TauCeti.GlobalNumberFields.ideleClassNormSection F w)
    (TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w) s

/-! ### Part 2: Tensor product decomposition `c = ⨂_{v ∈ Σ_F} c_v` -/

/-- Almost every finite coordinate of an idele has valuation `1`. -/
private theorem eventually_valued_ideleFiniteCoord_eq_one {F : Type*} [Field F] [NumberField F]
    (g : NumberField.IdeleGroup (𝓞 F) F) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      Valued.v (v.ideleFiniteCoord g : v.adicCompletion F) = 1 := by
  have hg : IsUnit (g : AdeleRing (𝓞 F) F).2 :=
    g.isUnit.map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
  simpa only [HeightOneSpectrum.coe_ideleFiniteCoord] using (FiniteAdeleRing.isUnit_iff.mp hg).2

/-- For any global quasi-character `c` and any idele `g`, the finite local component values
`c_v(g_v)` equal `1` at all but finitely many finite places `v`. -/
theorem hasFiniteMulSupport_finiteComponent_ideleFiniteCoord {F : Type*} [Field F] [NumberField F]
    (c : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F))
    (g : NumberField.IdeleGroup (𝓞 F) F) :
    Function.HasFiniteMulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦
      TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent c v (v.ideleFiniteCoord g)) := by
  refine Filter.eventually_cofinite.mp ?_
  filter_upwards [HeckeCharacter.eventually_conductorExponent_eq_zero c,
    eventually_valued_ideleFiniteCoord_eq_one g] with v hv0 hvu
  exact (HeckeCharacter.conductorExponent_eq_zero_iff c v).mp hv0 _
    ((HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff v).mpr hvu)

/-- **Tensor product decomposition of global quasi-characters**: every `c ∈ Ω(C_F)` evaluates on
the idele class of `g ∈ 𝕀_F` as the finite product of its archimedean and non-archimedean local
components. -/
theorem ideleClassQuasiChar_eq_prod_localComponents {F : Type*} [Field F] [NumberField F]
    (c : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F))
    (g : NumberField.IdeleGroup (𝓞 F) F) :
    c (QuotientGroup.mk g) =
      (∏ w : NumberField.InfinitePlace F,
        TauCeti.GlobalNumberFields.HeckeCharacter.infiniteComponent c w (w.ideleInfiniteCoord g)) *
      ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
        TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent c v (v.ideleFiniteCoord g) := by
  classical
  have hsplit := NumberField.IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele g
  set gInf : IdeleGroup (𝓞 F) F :=
    ∏ w : InfinitePlace F, IdeleGroup.ofCompletion (𝓞 F) F w (w.ideleInfiniteCoord g)
  set gFin : IdeleGroup (𝓞 F) F :=
    IdeleGroup.ofFiniteIdele (𝓞 F) F (IdeleGroup.toFiniteIdele (𝓞 F) F g)
  have hc_inf : c (QuotientGroup.mk gInf) =
      ∏ w : InfinitePlace F, HeckeCharacter.infiniteComponent c w (w.ideleInfiniteCoord g) := by
    rw [show gInf = ∏ w : InfinitePlace F,
      IdeleGroup.ofCompletion (𝓞 F) F w (w.ideleInfiniteCoord g) from rfl,
      QuotientGroup.mk_prod, map_prod]
    exact Finset.prod_congr rfl fun w _ ↦ by
      rw [HeckeCharacter.infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply]
  have hfin_cond :
      {v : HeightOneSpectrum (𝓞 F) | HeckeCharacter.conductorExponent c v ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (HeckeCharacter.eventually_conductorExponent_eq_zero c)
  have hfin_unit : {v : HeightOneSpectrum (𝓞 F) |
      Valued.v (v.ideleFiniteCoord g : v.adicCompletion F) ≠ 1}.Finite :=
    Filter.eventually_cofinite.mp (eventually_valued_ideleFiniteCoord_eq_one g)
  let S : Finset (HeightOneSpectrum (𝓞 F)) := hfin_cond.toFinset ∪ hfin_unit.toFinset
  let z : IdeleGroup (𝓞 F) F :=
    ∏ v ∈ S, IdeleGroup.ofAdicCompletion (𝓞 F) F v (v.ideleFiniteCoord g)
  let r : IdeleGroup (𝓞 F) F := gFin * z⁻¹
  have hgFin_coord (v : HeightOneSpectrum (𝓞 F)) :
      v.ideleFiniteCoord gFin = v.ideleFiniteCoord g :=
    Units.ext <| by
      simp only [gFin, HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
        IdeleGroup.coe_toFiniteIdele]
  have hr_coord (v : HeightOneSpectrum (𝓞 F)) :
      v.ideleFiniteCoord r = if v ∈ S then 1 else v.ideleFiniteCoord g := by
    simp only [r, z, map_mul, map_inv, hgFin_coord]
    rw [HeightOneSpectrum.ideleFiniteCoord_prod_ofAdicCompletion]
    split_ifs <;> simp
  have hr_fin : IdeleGroup.ofFiniteIdele (𝓞 F) F (IdeleGroup.toFiniteIdele (𝓞 F) F r) = r := by
    apply IdeleGroup.ext
    · intro w
      simp [r, gFin, z]
    · intro v
      exact Units.ext <| by
        simp only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
          IdeleGroup.coe_toFiniteIdele]
  have hr_filt (v : HeightOneSpectrum (𝓞 F)) :
      v.ideleFiniteCoord r ∈
        TauCeti.unitFiltration (v.adicCompletion F) (HeckeCharacter.conductorExponent c v) := by
    rw [hr_coord]
    split_ifs with hvS
    · exact one_mem _
    · have hcond0 : HeckeCharacter.conductorExponent c v = 0 := by
        by_contra hne
        exact hvS (Finset.mem_union_left _ (hfin_cond.mem_toFinset.mpr hne))
      have hval1 : Valued.v (v.ideleFiniteCoord g : v.adicCompletion F) = 1 := by
        by_contra hne
        exact hvS (Finset.mem_union_right _ (hfin_unit.mem_toFinset.mpr hne))
      rw [hcond0]
      exact (HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff v).mpr hval1
  have hc_r : c (QuotientGroup.mk r) = 1 := by
    have h := HeckeCharacter.finitePart_eq_one_of_forall_mem_unitFiltration c r hr_filt
    rwa [hr_fin] at h
  have hc_z : c (QuotientGroup.mk z) =
      ∏ v ∈ S, HeckeCharacter.finiteComponent c v (v.ideleFiniteCoord g) := by
    rw [show z = ∏ v ∈ S, IdeleGroup.ofAdicCompletion (𝓞 F) F v (v.ideleFiniteCoord g) from rfl,
      QuotientGroup.mk_prod, map_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by
      rw [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
  have hmulSupp_sub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) ↦
      HeckeCharacter.finiteComponent c v (v.ideleFiniteCoord g)) ⊆ S := by
    intro v hv
    by_contra hvS
    have hcond0 : HeckeCharacter.conductorExponent c v = 0 := by
      by_contra hne
      exact hvS (Finset.mem_union_left _ (hfin_cond.mem_toFinset.mpr hne))
    have hval1 : Valued.v (v.ideleFiniteCoord g : v.adicCompletion F) = 1 := by
      by_contra hne
      exact hvS (Finset.mem_union_right _ (hfin_unit.mem_toFinset.mpr hne))
    exact hv ((HeckeCharacter.conductorExponent_eq_zero_iff c v).mp hcond0 _
      ((HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff v).mpr hval1))
  have hc_fin : c (QuotientGroup.mk gFin) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F),
        HeckeCharacter.finiteComponent c v (v.ideleFiniteCoord g) := by
    have hgFin_eq : gFin = r * z := (inv_mul_cancel_right gFin z).symm
    rw [hgFin_eq, QuotientGroup.mk_mul, map_mul, hc_r, one_mul, hc_z,
      finprod_eq_prod_of_mulSupport_subset _ hmulSupp_sub]
  calc c (QuotientGroup.mk g)
      = c (QuotientGroup.mk (gInf * gFin)) := by rw [hsplit]
    _ = c (QuotientGroup.mk gInf) * c (QuotientGroup.mk gFin) := by
          rw [QuotientGroup.mk_mul, map_mul]
    _ = (∏ w : InfinitePlace F, HeckeCharacter.infiniteComponent c w (w.ideleInfiniteCoord g)) *
          ∏ᶠ v : HeightOneSpectrum (𝓞 F),
            HeckeCharacter.finiteComponent c v (v.ideleFiniteCoord g) := by
          rw [hc_inf, hc_fin]

/-- Two global quasi-characters with the same local components at every infinite and finite place
are equal. -/
theorem ideleClassQuasiChar_ext_localComponents {F : Type*} [Field F] [NumberField F]
    {c₁ c₂ : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)}
    (hinf : ∀ w : NumberField.InfinitePlace F,
      TauCeti.GlobalNumberFields.HeckeCharacter.infiniteComponent c₁ w =
        TauCeti.GlobalNumberFields.HeckeCharacter.infiniteComponent c₂ w)
    (hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent c₁ v =
        TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent c₂ v) :
    c₁ = c₂ := by
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [ideleClassQuasiChar_eq_prod_localComponents c₁ g,
    ideleClassQuasiChar_eq_prod_localComponents c₂ g]
  simp only [hinf, hfin]

/-! ### Part 3: Unramified-outside-`S` locus `Ω_S(C_F)`, open cover, and quotient `C_F / K̄_S` -/

/-- The subgroup `K_S ≤ 𝕀_F` of ideles equal to `1` at every infinite place and every finite place
in `S`, and integral units (`Valued.v x_v = 1`) at every finite place `v ∉ S`. -/
def integralUnitsOutsideS (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    Subgroup (NumberField.IdeleGroup (𝓞 F) F) where
  carrier := {x |
    (∀ w : NumberField.InfinitePlace F, w.ideleInfiniteCoord x = 1) ∧
    (∀ v ∈ S, v.ideleFiniteCoord x = 1) ∧
    (∀ v ∉ S, Valued.v (v.ideleFiniteCoord x : v.adicCompletion F) = 1)}
  one_mem' := ⟨fun _ ↦ map_one _, fun _ _ ↦ map_one _, fun _ _ ↦ by simp⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨fun w ↦ by rw [map_mul, hx1 w, hy1 w, mul_one],
      fun v hv ↦ by rw [map_mul, hx2 v hv, hy2 v hv, mul_one],
      fun v hv ↦ by rw [map_mul, Units.val_mul, map_mul, hx3 v hv, hy3 v hv, mul_one]⟩
  inv_mem' := by
    rintro x ⟨hx1, hx2, hx3⟩
    refine ⟨fun w ↦ by rw [map_inv, hx1 w, inv_one],
      fun v hv ↦ by rw [map_inv, hx2 v hv, inv_one],
      fun v hv ↦ by rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, hx3 v hv, inv_one]⟩

/-- Membership characterization for `integralUnitsOutsideS`. -/
@[simp]
theorem mem_integralUnitsOutsideS_iff {F : Type*} [Field F] [NumberField F]
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    {x : NumberField.IdeleGroup (𝓞 F) F} :
    x ∈ integralUnitsOutsideS F S ↔
      (∀ w : NumberField.InfinitePlace F, w.ideleInfiniteCoord x = 1) ∧
      (∀ v ∈ S, v.ideleFiniteCoord x = 1) ∧
      (∀ v ∉ S, Valued.v (v.ideleFiniteCoord x : v.adicCompletion F) = 1) := by
  rfl

/-- The image `K̄_S ≤ C_F` of `integralUnitsOutsideS F S` in the idele class group. -/
def integralUnitsOutsideSClassSubgroup (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    Subgroup (NumberField.IdeleClassGroup (𝓞 F) F) :=
  (integralUnitsOutsideS F S).map
    (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F))

/-- Membership characterization for `integralUnitsOutsideSClassSubgroup`. -/
@[simp]
theorem mem_integralUnitsOutsideSClassSubgroup_iff {F : Type*} [Field F] [NumberField F]
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    {x : NumberField.IdeleClassGroup (𝓞 F) F} :
    x ∈ integralUnitsOutsideSClassSubgroup F S ↔
      ∃ g ∈ integralUnitsOutsideS F S, QuotientGroup.mk g = x := by
  rfl

/-- Every idele in `K_S` has idele norm `1`, so `K̄_S ≤ C_F¹`. -/
theorem integralUnitsOutsideSClassSubgroup_le_ker (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    integralUnitsOutsideSClassSubgroup F S ≤ (ideleClassModulation F).norm.ker := by
  rintro _ ⟨x, hx, rfl⟩
  rw [MonoidHom.mem_ker, ideleClassModulation_norm]
  change ideleClassNormHom F (QuotientGroup.mk x) = 1
  rw [ideleClassNormHom_apply, ideleClassNorm_mk]
  obtain ⟨hxinf, hxS, hxOut⟩ := mem_integralUnitsOutsideS_iff.mp hx
  apply Units.ext
  apply NNReal.eq
  rw [coe_ideleNorm, Units.val_one, NNReal.coe_one]
  have hinf : (∏ w : InfinitePlace F,
      InfinitePlace.completionNormalizedAbsValue w (w.ideleInfiniteCoord x)) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by rw [hxinf w, Units.val_one, map_one]
  have hfin : ∀ v : HeightOneSpectrum (𝓞 F),
      ‖(v.ideleFiniteCoord x : v.adicCompletion F)‖ = 1 := by
    intro v
    by_cases hv : v ∈ S
    · rw [hxS v hv, Units.val_one, norm_one]
    · have hval : Valued.v (v.ideleFiniteCoord x : v.adicCompletion F) = 1 := hxOut v hv
      rw [FinitePlace.norm_def, hval, map_one, NNReal.coe_one]
  rw [hinf, finprod_congr hfin, finprod_one, mul_one]

/-- The locus `Ω_S(C_F)` of global quasi-characters unramified at every finite place outside `S`. -/
def unramifiedOutsideS (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    Set (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) :=
  {c | ∀ v ∉ S, ∀ u : (v.adicCompletion F)ˣ, Valued.v (u : v.adicCompletion F) = 1 →
    TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent c v u = 1}

/-- Membership characterization for `unramifiedOutsideS`. -/
theorem mem_unramifiedOutsideS_iff {F : Type*} [Field F] [NumberField F]
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    {c : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)} :
    c ∈ unramifiedOutsideS F S ↔
      ∀ v ∉ S, ∀ u : (v.adicCompletion F)ˣ, Valued.v (u : v.adicCompletion F) = 1 →
        TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent c v u = 1 := by
  rfl

/-- A global quasi-character lies in `Ω_S(C_F)` if and only if its conductor exponent vanishes at
every finite place outside `S`. -/
theorem mem_unramifiedOutsideS_iff_conductorExponent_eq_zero {F : Type*} [Field F] [NumberField F]
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    {c : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)} :
    c ∈ unramifiedOutsideS F S ↔
      ∀ v ∉ S, TauCeti.GlobalNumberFields.HeckeCharacter.conductorExponent c v = 0 := by
  simp only [mem_unramifiedOutsideS_iff, HeckeCharacter.conductorExponent_eq_zero_iff,
    HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]

/-- A global quasi-character is unramified outside `S` if and only if it is trivial on `K̄_S`. -/
theorem mem_unramifiedOutsideS_iff_trivialOn_integralUnitsOutsideSClassSubgroup
    {F : Type*} [Field F] [NumberField F]
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    {c : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)} :
    c ∈ unramifiedOutsideS F S ↔ ∀ k ∈ integralUnitsOutsideSClassSubgroup F S, c k = 1 := by
  constructor
  · rintro hc _ ⟨x, hx, rfl⟩
    obtain ⟨hxinf, hxS, hxOut⟩ := mem_integralUnitsOutsideS_iff.mp hx
    rw [QuotientGroup.mk'_apply, ideleClassQuasiChar_eq_prod_localComponents c x]
    have hinf : (∏ w : InfinitePlace F,
        HeckeCharacter.infiniteComponent c w (w.ideleInfiniteCoord x)) = 1 :=
      Finset.prod_eq_one fun w _ ↦ by rw [hxinf w, map_one]
    have hfin : ∀ v : HeightOneSpectrum (𝓞 F),
        HeckeCharacter.finiteComponent c v (v.ideleFiniteCoord x) = 1 := by
      intro v
      by_cases hv : v ∈ S
      · rw [hxS v hv, map_one]
      · exact hc v hv _ (hxOut v hv)
    rw [hinf, finprod_congr hfin, finprod_one, mul_one]
  · intro hc v hv u hu
    have hmem : IdeleGroup.ofAdicCompletion (𝓞 F) F v u ∈ integralUnitsOutsideS F S := by
      refine mem_integralUnitsOutsideS_iff.mpr ⟨fun w ↦ by simp, fun v' hv' ↦ ?_, fun v' _ ↦ ?_⟩
      · have hne : v' ≠ v := fun h ↦ hv (h ▸ hv')
        exact v'.ideleFiniteCoord_ofAdicCompletion_of_ne hne u
      · rcases eq_or_ne v' v with rfl | hne
        · rw [v'.ideleFiniteCoord_ofAdicCompletion_self]
          exact hu
        · rw [v'.ideleFiniteCoord_ofAdicCompletion_of_ne hne, Units.val_one, map_one]
    have hk : IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u ∈
        integralUnitsOutsideSClassSubgroup F S :=
      ⟨IdeleGroup.ofAdicCompletion (𝓞 F) F v u, hmem, rfl⟩
    rw [HeckeCharacter.finiteComponent_apply]
    exact hc _ hk

/-- `Ω_S(C_F)` is the set of global quasi-characters trivial on `K̄_S`. -/
theorem unramifiedOutsideS_eq_setOf_trivialOn (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    unramifiedOutsideS F S =
      {c | ∀ k ∈ integralUnitsOutsideSClassSubgroup F S, c k = 1} :=
  Set.ext fun _ ↦ mem_unramifiedOutsideS_iff_trivialOn_integralUnitsOutsideSClassSubgroup

/-- The unramified-outside-`S` locus `Ω_S(C_F)` is open in `Ω(C_F)`. -/
theorem isOpen_unramifiedOutsideS (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    IsOpen (unramifiedOutsideS F S) := by
  rw [unramifiedOutsideS_eq_setOf_trivialOn]
  exact (ideleClassModulation F).isOpen_trivialOn_of_le_ker
    (integralUnitsOutsideSClassSubgroup F S)
    (integralUnitsOutsideSClassSubgroup_le_ker F S)

/-- The unramified-outside-`S` locus `Ω_S(C_F)` is closed in `Ω(C_F)`. -/
theorem isClosed_unramifiedOutsideS (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    IsClosed (unramifiedOutsideS F S) := by
  rw [unramifiedOutsideS_eq_setOf_trivialOn]
  refine (ideleClassModulation F).isClosed_of_depends_on_ker fun χ ψ h hχ k hk ↦ ?_
  have hk_ker : k ∈ ((ideleClassModulation F).norm :
      NumberField.IdeleClassGroup (𝓞 F) F →* ℝ≥0ˣ).ker :=
    integralUnitsOutsideSClassSubgroup_le_ker F S hk
  have h1 := congrArg (fun η : PontryaginDual ((ideleClassModulation F).norm :
      NumberField.IdeleClassGroup (𝓞 F) F →* ℝ≥0ˣ).ker ↦ ((η ⟨k, hk_ker⟩ : Circle) : ℂ)) h
  have hχ_eq := (ideleClassModulation F).coe_restrictKer_apply χ ⟨k, hk_ker⟩
  have hψ_eq := (ideleClassModulation F).coe_restrictKer_apply ψ ⟨k, hk_ker⟩
  apply Units.ext
  rw [← hψ_eq, ← h1, hχ_eq, hχ k hk, Units.val_one]

/-- The open submanifold `Ω_S(C_F)` of `Ω(C_F)`. -/
def unramifiedOutsideSOpens (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    TopologicalSpace.Opens (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) :=
  ⟨unramifiedOutsideS F S, isOpen_unramifiedOutsideS F S⟩

/-- The underlying set of `unramifiedOutsideSOpens F S` is `unramifiedOutsideS F S`. -/
@[simp]
theorem coe_unramifiedOutsideSOpens (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    (unramifiedOutsideSOpens F S :
      Set (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F))) = unramifiedOutsideS F S := by
  rfl

/-- Membership in `unramifiedOutsideSOpens F S` coincides with membership in
`unramifiedOutsideS`. -/
@[simp]
theorem mem_unramifiedOutsideSOpens_iff {F : Type*} [Field F] [NumberField F]
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    {c : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)} :
    c ∈ unramifiedOutsideSOpens F S ↔ c ∈ unramifiedOutsideS F S := by
  rfl

/-- Enlarging `S` enlarges the unramified-outside-`S` locus `Ω_S(C_F)`. -/
theorem unramifiedOutsideS_mono {F : Type*} [Field F] [NumberField F]
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (h : S ⊆ T) :
    unramifiedOutsideS F S ⊆ unramifiedOutsideS F T :=
  fun _ hc v hv ↦ hc v (fun hvS ↦ hv (h hvS))

/-- The open submanifolds `Ω_S(C_F)` over all finite sets `S` of finite places cover `Ω(C_F)`. -/
theorem iUnion_unramifiedOutsideS_eq_univ (F : Type*) [Field F] [NumberField F] :
    (⋃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)), unramifiedOutsideS F S) =
      Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun c ↦ Set.mem_iUnion.mpr ?_
  have hfin : {v : HeightOneSpectrum (𝓞 F) | HeckeCharacter.conductorExponent c v ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (HeckeCharacter.eventually_conductorExponent_eq_zero c)
  refine ⟨hfin.toFinset, mem_unramifiedOutsideS_iff_conductorExponent_eq_zero.mpr fun v hv ↦ ?_⟩
  by_contra hne
  exact hv (hfin.mem_toFinset.mpr hne)

/-- The unramified idele class quotient `C_F / K̄_S`. -/
abbrev UnramifiedIdeleClassQuotient (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :=
  NumberField.IdeleClassGroup (𝓞 F) F ⧸ integralUnitsOutsideSClassSubgroup F S

/-- The `ℝ>0`-modulation on `C_F / K̄_S` descended from `ideleClassModulation F`. -/
def unramifiedQuotientModulation (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    RealModulation (UnramifiedIdeleClassQuotient F S) :=
  (ideleClassModulation F).quotientModulation
    (integralUnitsOutsideSClassSubgroup F S)
    (integralUnitsOutsideSClassSubgroup_le_ker F S)

/-- The norm of `unramifiedQuotientModulation F S` evaluated on a coset `QuotientGroup.mk c` is
`ideleClassNormHom F c`. -/
@[simp]
theorem unramifiedQuotientModulation_norm_mk (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (c : NumberField.IdeleClassGroup (𝓞 F) F) :
    (unramifiedQuotientModulation F S).norm (QuotientGroup.mk c) = ideleClassNormHom F c :=
  (ideleClassModulation F).quotientModulation_norm_mk
    (integralUnitsOutsideSClassSubgroup F S)
    (integralUnitsOutsideSClassSubgroup_le_ker F S) c

/-- Transporting `quotientPullbackBiholomorph` along the set equality between
`{c | ∀ k ∈ K̄_S, c k = 1}` and `unramifiedOutsideS F S`. -/
private def opensCongrBiholomorph {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {U V : TopologicalSpace.Opens M} (hUV : U = V) :
    U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V := by
  subst hUV
  exact Diffeomorph.refl 𝓘(ℂ) U ω

/-- Pullback along `C_F → C_F / K̄_S` identifies `Ω(C_F / K̄_S)` biholomorphically with the open
submanifold `Ω_S(C_F)`. -/
def unramifiedQuotientPullbackBiholomorph (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    let _ := (ideleClassModulation F).chartedSpace
    let _ := (unramifiedQuotientModulation F S).chartedSpace
    (QuasiCharacter (UnramifiedIdeleClassQuotient F S)) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      (unramifiedOutsideSOpens F S) :=
  let _ : ChartedSpace ℂ (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) :=
    (ideleClassModulation F).chartedSpace
  let _ : IsManifold 𝓘(ℂ) ω (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) :=
    (ideleClassModulation F).isManifold
  let _ : ChartedSpace ℂ (QuasiCharacter (UnramifiedIdeleClassQuotient F S)) :=
    (unramifiedQuotientModulation F S).chartedSpace
  have hEq :
      (⟨{c : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F) |
          ∀ k ∈ integralUnitsOutsideSClassSubgroup F S, c k = 1},
        (ideleClassModulation F).isOpen_trivialOn_of_le_ker
          (integralUnitsOutsideSClassSubgroup F S)
          (integralUnitsOutsideSClassSubgroup_le_ker F S)⟩ :
        TopologicalSpace.Opens (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F))) =
      unramifiedOutsideSOpens F S :=
    TopologicalSpace.Opens.ext (unramifiedOutsideS_eq_setOf_trivialOn F S).symm
  ((ideleClassModulation F).quotientPullbackBiholomorph
    (integralUnitsOutsideSClassSubgroup F S)
    (integralUnitsOutsideSClassSubgroup_le_ker F S)).trans (opensCongrBiholomorph hEq)

/-- Evaluating `unramifiedQuotientPullbackBiholomorph F S` pulls back a character along the
quotient projection `C_F → C_F / K̄_S`. -/
@[simp]
theorem coe_unramifiedQuotientPullbackBiholomorph_apply {F : Type*} [Field F] [NumberField F]
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    (η : QuasiCharacter (UnramifiedIdeleClassQuotient F S))
    (c : NumberField.IdeleClassGroup (𝓞 F) F) :
    let _ := (ideleClassModulation F).chartedSpace
    let _ := (unramifiedQuotientModulation F S).chartedSpace
    ((unramifiedQuotientPullbackBiholomorph F S η :
      QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) c) = η (QuotientGroup.mk c) := by
  let _ : ChartedSpace ℂ (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) :=
    (ideleClassModulation F).chartedSpace
  let _ : IsManifold 𝓘(ℂ) ω (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) :=
    (ideleClassModulation F).isManifold
  let _ : ChartedSpace ℂ (QuasiCharacter (UnramifiedIdeleClassQuotient F S)) :=
    (unramifiedQuotientModulation F S).chartedSpace
  have hval : ∀ {U V : TopologicalSpace.Opens
      (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F))}
      (hUV : U = V) (x : U),
      ((opensCongrBiholomorph hUV x : QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F))) =
        x.1 := by
    rintro U _ rfl x
    rfl
  change ((opensCongrBiholomorph _
    ((ideleClassModulation F).quotientPullbackBiholomorph
      (integralUnitsOutsideSClassSubgroup F S)
      (integralUnitsOutsideSClassSubgroup_le_ker F S) η) :
      QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) c) = η (QuotientGroup.mk c)
  rw [hval]
  exact (ideleClassModulation F).coe_quotientPullbackBiholomorph_apply
    (integralUnitsOutsideSClassSubgroup F S)
    (integralUnitsOutsideSClassSubgroup_le_ker F S) η c

/-- Evaluating the inverse of `unramifiedQuotientPullbackBiholomorph F S` on a coset recovers the
original global quasi-character. -/
@[simp]
theorem unramifiedQuotientPullbackBiholomorph_symm_apply_mk {F : Type*} [Field F] [NumberField F]
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    (c : unramifiedOutsideSOpens F S) (x : NumberField.IdeleClassGroup (𝓞 F) F) :
    let _ := (ideleClassModulation F).chartedSpace
    let _ := (unramifiedQuotientModulation F S).chartedSpace
    (unramifiedQuotientPullbackBiholomorph F S).symm c (QuotientGroup.mk x) = c.1 x := by
  let _ : ChartedSpace ℂ (QuasiCharacter (NumberField.IdeleClassGroup (𝓞 F) F)) :=
    (ideleClassModulation F).chartedSpace
  let _ : ChartedSpace ℂ (QuasiCharacter (UnramifiedIdeleClassQuotient F S)) :=
    (unramifiedQuotientModulation F S).chartedSpace
  dsimp only
  have h := coe_unramifiedQuotientPullbackBiholomorph_apply
    ((unramifiedQuotientPullbackBiholomorph F S).symm c) x
  have happ : (unramifiedQuotientPullbackBiholomorph F S)
      ((unramifiedQuotientPullbackBiholomorph F S).symm c) = c :=
    Diffeomorph.apply_symm_apply _ c
  rw [happ] at h
  exact h.symm

end NumberField.IdelicZeta.QuasiCharSurface
