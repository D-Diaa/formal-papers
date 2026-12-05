module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.NormOne

import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Geometry.Lie.Exponential.Units.Complex
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

/-!
# Modulated Locally Compact Abelian Groups, Hardy–Sobolev Weights, and Characters

This module develops **modulated locally compact abelian groups** `(G, ‖·‖)`: second-countable,
Hausdorff, locally compact abelian groups equipped with a proper continuous homomorphism
`norm : G →ₜ* ℝ≥0ˣ` admitting a continuous homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`.

## Main declarations

* Second countability: `secondCountableTopology_quotientGroup`, `countable_heightOneSpectrum`,
  `instSecondCountableTopology_adicCompletion`, `secondCountableTopology_finiteAdeleRing`,
  `secondCountableTopology_adeleRing`, `secondCountableTopology_ideleGroup`,
  `secondCountableTopology_ideleClassGroup`.
* Modulated groups: `ModulatedLCAGroup`, `normReal`, `normOne`, `splittingEquiv`,
  `ofCompactNormOne`, `quotient`, `posReal`, `ModulatedAbelianLie`, `abelianLie`,
  `ideleClassGroup`, `rayClassQuotientModulatedEquiv`.
* Hardy–Sobolev weights & spaces: `hardySobolevWeight`, `smoothHardySobolevWeight`,
  `hardySobolevMeasure`, `smoothHardySobolevMeasure`, `HardySobolevSpace`,
  `SmoothHardySobolevSpace`, and their `eLpNorm`/`MemLp` equivalence.
* Characters: `posRealCharacter`, `posRealCharacterEquiv`, `circleCharacter`,
  `circleCharacterEquiv`, `modulatedAbelianLieCharacter`, `modulatedAbelianLieCharacterEquiv`,
  `ModulatedLCAGroup.charExponent`, `charNormOnePart`, `char_eq_normOnePart_mul_cpow`,
  `norm_char_eq_rpow_re`, `ideleClass_charExponent_re_eq_shift`.
-/

public noncomputable section

namespace NumberTheory.HeckeAnalytic

open IsDedekindDomain NumberField MeasureTheory TauCeti TauCeti.GlobalNumberFields Topology
open scoped NNReal ENNReal NumberField

/-! ### 1. Second Countability of Adeles, Ideles, and Idele Class Group -/

section SecondCountability

/-- The quotient of a second-countable commutative topological group is second countable. -/
theorem secondCountableTopology_quotientGroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] (K : Subgroup G) :
    SecondCountableTopology (G ⧸ K) :=
  (QuotientGroup.isOpenQuotientMap_mk (N := K)).secondCountableTopology

variable (K : Type*) [Field K] [NumberField K]

/-- The set of nonzero prime ideals of the ring of integers of a number field is countable. -/
theorem countable_heightOneSpectrum : Countable (HeightOneSpectrum (𝓞 K)) := by
  classical
  have : Countable (𝓞 K) := Countable.of_moduleFinite (R := ℤ)
  have hsurj : Function.Surjective (fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) :=
    fun I ↦ IsNoetherian.noetherian I
  have : Countable (Ideal (𝓞 K)) := hsurj.countable
  exact Function.Injective.countable (f := HeightOneSpectrum.asIdeal) fun _ _ h ↦
    HeightOneSpectrum.ext h

/-- The `v`-adic completion of a number field at a finite place is second countable. -/
instance instSecondCountableTopology_adicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (v.adicCompletion K) := by
  let _ : IsNonarchimedeanLocalField (v.adicCompletion K) := inferInstance
  exact TauCeti.instSecondCountableTopologyOfIsNonarchimedeanLocalField

/-- The finite adele ring of a number field is second countable. -/
instance secondCountableTopology_finiteAdeleRing :
    SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) := by
  classical
  let ι := HeightOneSpectrum (𝓞 K)
  let R : ι → Type _ := fun v ↦ v.adicCompletion K
  let A : ∀ v : ι, Set (R v) := fun v ↦ (v.adicCompletionIntegers K : Set (R v))
  have : Countable ι := countable_heightOneSpectrum K
  have hAopen : ∀ v : ι, IsOpen (A v) := fun v ↦ Valued.isOpen_valuationSubring _
  have hS (S : Finset ι) : Filter.cofinite ≤ Filter.principal (S : Set ι)ᶜ := by
    rw [Filter.le_principal_iff, Filter.mem_cofinite, compl_compl]; exact S.finite_toSet
  let U : Finset ι → Set (RestrictedProduct R A Filter.cofinite) :=
    fun S ↦ Set.range (RestrictedProduct.inclusion R A (hS S))
  have hUopen : ∀ S : Finset ι, IsOpen (U S) := fun S ↦
    (RestrictedProduct.isOpenEmbedding_inclusion_principal hAopen (hS S)).isOpen_range
  have hUcov : ⋃ S : Finset ι, U S = Set.univ := Set.eq_univ_of_forall fun a ↦
    Set.mem_iUnion.mpr ⟨a.eventually.toFinset, ⟨a.1, fun v hv ↦ by
      by_contra hmem; exact hv (a.eventually.mem_toFinset.mpr hmem)⟩, rfl⟩
  have hUsc : ∀ S : Finset ι, SecondCountableTopology (U S) := fun S ↦ by
    have : SecondCountableTopology (RestrictedProduct R A (Filter.principal (S : Set ι)ᶜ)) :=
      (RestrictedProduct.isEmbedding_coe_of_principal (R := R) (A := A)
        (S := (S : Set ι)ᶜ)).secondCountableTopology
    exact (RestrictedProduct.isOpenEmbedding_inclusion_principal hAopen
      (hS S)).toIsEmbedding.toHomeomorph.symm.secondCountableTopology
  exact @TopologicalSpace.secondCountableTopology_of_countable_cover _ _ _ _ U hUsc hUopen hUcov

/-- The adele ring of a number field is second countable. -/
instance secondCountableTopology_adeleRing : SecondCountableTopology (AdeleRing (𝓞 K) K) := by
  have : SecondCountableTopology (InfiniteAdeleRing K) :=
    (InfiniteAdeleRing.homeomorphMixedSpace K).secondCountableTopology
  exact inferInstanceAs <| SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)

/-- The idele group of a number field is second countable. -/
instance secondCountableTopology_ideleGroup : SecondCountableTopology (IdeleGroup (𝓞 K) K) := by
  have : SecondCountableTopology (AdeleRing (𝓞 K) K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The idele class group of a number field is second countable. -/
instance secondCountableTopology_ideleClassGroup :
    SecondCountableTopology (IdeleClassGroup (𝓞 K) K) :=
  secondCountableTopology_quotientGroup (IdeleGroup.principalSubgroup (𝓞 K) K)

end SecondCountability

/-! ### 2. Modulated Locally Compact Abelian Groups -/

/-- A **modulated locally compact abelian group** is a second-countable, Hausdorff, locally compact
abelian group `G` equipped with a proper continuous homomorphism `norm : G →ₜ* ℝ≥0ˣ` and a
continuous homomorphic right inverse `sectionHom : ℝ≥0ˣ →ₜ* G`. -/
structure ModulatedLCAGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] where
  /-- The continuous norm homomorphism `G →ₜ* ℝ≥0ˣ`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- A continuous homomorphic section `ℝ≥0ˣ →ₜ* G` of `norm`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- The section is a right inverse to `norm`. -/
  norm_sectionHom : ∀ t : ℝ≥0ˣ, norm (sectionHom t) = t
  /-- The norm homomorphism is a proper map (equivalently, its kernel is compact). -/
  isProperMap_norm : IsProperMap norm

attribute [simp] ModulatedLCAGroup.norm_sectionHom

namespace ModulatedLCAGroup

/-- The quotient of a Hausdorff commutative topological group by a compact subgroup is T2. -/
theorem t2Space_quotient_of_isCompact {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (K : Subgroup G) (hK_compact : IsCompact (K : Set G)) :
    T2Space (G ⧸ K) := by let _ : IsClosed (K : Set G) := hK_compact.isClosed; infer_instance

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (M : ModulatedLCAGroup G)

/-- The real-valued norm `‖g‖ ∈ (0, ∞)` of an element of a modulated group. -/
@[expose] def normReal (g : G) : ℝ := ((M.norm g : ℝ≥0) : ℝ)

/-- The real-valued norm is strictly positive. -/
theorem normReal_pos (g : G) : 0 < M.normReal g := NNReal.coe_pos.mpr (M.norm g).ne_zero.bot_lt

/-- The real-valued norm is multiplicative. -/
@[simp] theorem normReal_mul (g h : G) :
    M.normReal (g * h) = M.normReal g * M.normReal h := by simp [normReal]

/-- The real-valued norm of an inverse is the inverse of the norm. -/
@[simp] theorem normReal_inv (g : G) : M.normReal g⁻¹ = (M.normReal g)⁻¹ := by simp [normReal]

/-- The real-valued norm of the identity is `1`. -/
@[simp] theorem normReal_one : M.normReal 1 = 1 := by simp [normReal]

/-- The real-valued norm is continuous. -/
@[continuity, fun_prop] theorem continuous_normReal : Continuous M.normReal :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp M.norm.continuous)

/-- The compact norm-one subgroup `G¹ = ker ‖·‖` of a modulated group. -/
@[expose] def normOne : Subgroup G := M.norm.toMonoidHom.ker

/-- An element lies in `M.normOne` if and only if its norm is `1`. -/
@[simp] theorem mem_normOne_iff {g : G} : g ∈ M.normOne ↔ M.norm g = 1 := Iff.rfl

/-- The norm homomorphism is surjective. -/
theorem norm_surjective : Function.Surjective M.norm :=
  Function.RightInverse.surjective M.norm_sectionHom

/-- The norm homomorphism is an open quotient map. -/
theorem isOpenQuotientMap_norm : IsOpenQuotientMap M.norm :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    IsQuotientMap.of_inverse M.sectionHom.continuous M.norm.continuous M.norm_sectionHom

/-- The norm-one subgroup is compact as a subset of `G`. -/
theorem isCompact_normOne : IsCompact (M.normOne : Set G) :=
  M.isProperMap_norm.isCompact_preimage isCompact_singleton

/-- The norm-one subgroup is a compact space. -/
instance compactSpace_normOne : CompactSpace M.normOne :=
  isCompact_iff_compactSpace.mp M.isCompact_normOne

/-- The topological group splitting `G ≃ₜ* G¹ × ℝ≥0ˣ` determined by `M.sectionHom`. -/
def splittingEquiv : G ≃ₜ* M.normOne × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.norm M.sectionHom M.norm_sectionHom (fun _ ↦ Iff.rfl)

/-- The norm-one component of `M.splittingEquiv g` is `g * (M.sectionHom (M.norm g))⁻¹`. -/
@[simp] theorem coe_splittingEquiv_fst (g : G) :
    ((M.splittingEquiv g).1 : G) = g * (M.sectionHom (M.norm g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst _ _ _ _ g

/-- The `ℝ≥0ˣ`-component of `M.splittingEquiv g` is `M.norm g`. -/
@[simp] theorem splittingEquiv_snd (g : G) : (M.splittingEquiv g).2 = M.norm g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd _ _ _ _ g

/-- The inverse of `M.splittingEquiv` multiplies the norm-one component by the section. -/
@[simp] theorem splittingEquiv_symm_apply (p : M.normOne × ℝ≥0ˣ) :
    M.splittingEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply _ _ _ _ p

/-- Construct a `ModulatedLCAGroup` from a continuous norm, a continuous section, and compactness
of `ker norm`, deducing properness of `norm` via `G ≃ₜ* ker norm × ℝ≥0ˣ`. -/
def ofCompactNormOne (norm : G →ₜ* ℝ≥0ˣ) (sectionHom : ℝ≥0ˣ →ₜ* G)
    (norm_sectionHom : ∀ t : ℝ≥0ˣ, norm (sectionHom t) = t)
    (hK : IsCompact (norm.toMonoidHom.ker : Set G)) : ModulatedLCAGroup G where
  norm := norm; sectionHom := sectionHom; norm_sectionHom := norm_sectionHom
  isProperMap_norm := by
    let e : G ≃ₜ* norm.toMonoidHom.ker × ℝ≥0ˣ :=
      ContinuousMulEquiv.kerProdOfRightInverse norm sectionHom norm_sectionHom (fun _ ↦ Iff.rfl)
    have : CompactSpace norm.toMonoidHom.ker := isCompact_iff_compactSpace.mp hK
    have hcomp : (norm : G → ℝ≥0ˣ) = Prod.snd ∘ e :=
      funext fun x ↦ (ContinuousMulEquiv.kerProdOfRightInverse_apply_snd _ _ _ _ x).symm
    rw [hcomp]; exact isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap

/-- The quotient of a modulated group by a compact subgroup `K ≤ G¹` is a modulated group. -/
def quotient (K : Subgroup G) (hK_compact : IsCompact (K : Set G)) (hK : K ≤ M.normOne) :
    @ModulatedLCAGroup (G ⧸ K) _ _ _ _ (t2Space_quotient_of_isCompact K hK_compact) _ := by
  let _ : T2Space (G ⧸ K) := t2Space_quotient_of_isCompact K hK_compact
  let normQ : G ⧸ K →ₜ* ℝ≥0ˣ :=
    { toMonoidHom := QuotientGroup.lift K M.norm.toMonoidHom hK
      continuous_toFun := (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr M.norm.continuous }
  let secQ : ℝ≥0ˣ →ₜ* G ⧸ K :=
    { toMonoidHom := (QuotientGroup.mk' K).comp M.sectionHom.toMonoidHom
      continuous_toFun := QuotientGroup.continuous_mk.comp M.sectionHom.continuous }
  exact
    { norm := normQ, sectionHom := secQ, norm_sectionHom := fun t ↦ M.norm_sectionHom t
      isProperMap_norm := isProperMap_of_comp_of_surj QuotientGroup.continuous_mk
        normQ.continuous M.isProperMap_norm QuotientGroup.mk_surjective }

/-- Evaluating the quotient norm on a coset recovers the original norm. -/
@[simp] theorem quotient_norm_mk (K : Subgroup G) (hK_compact : IsCompact (K : Set G))
    (hK : K ≤ M.normOne) (g : G) :
    (@ModulatedLCAGroup.norm (G ⧸ K) _ _ _ _ (t2Space_quotient_of_isCompact K hK_compact) _
      (M.quotient K hK_compact hK)) (g : G ⧸ K) = M.norm g := (rfl)

/-- Evaluating the quotient section sends `t` to the coset of `M.sectionHom t`. -/
@[simp] theorem quotient_sectionHom (K : Subgroup G) (hK_compact : IsCompact (K : Set G))
    (hK : K ≤ M.normOne) (t : ℝ≥0ˣ) :
    (@ModulatedLCAGroup.sectionHom (G ⧸ K) _ _ _ _ (t2Space_quotient_of_isCompact K hK_compact) _
      (M.quotient K hK_compact hK)) t = (M.sectionHom t : G ⧸ K) := (rfl)

end Basic

/-! ### Canonical Instances of Modulated Groups -/

/-- `ℝ≥0ˣ` is a second-countable topological space. -/
instance instSecondCountableTopology_nnrealUnits : SecondCountableTopology ℝ≥0ˣ := by
  have : SecondCountableTopology ℝ≥0ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- `ℝ≥0ˣ` is locally compact (homeomorphic to the open subset `{x : ℝ≥0 | x ≠ 0}`). -/
instance instLocallyCompactSpace_nnrealUnits : LocallyCompactSpace ℝ≥0ˣ := by
  let e : ℝ≥0ˣ ≃ₜ {x : ℝ≥0 // x ≠ 0} :=
    { toFun := fun t ↦ ⟨t.1, t.ne_zero⟩, invFun := fun x ↦ Units.mk0 x.1 x.2
      left_inv := fun _ ↦ Units.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := Units.continuous_val.subtype_mk _
      continuous_invFun := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val }
  have : LocallyCompactSpace {x : ℝ≥0 // x ≠ 0} := (isOpen_ne (x := (0 : ℝ≥0))).locallyCompactSpace
  exact e.isOpenEmbedding.locallyCompactSpace

/-- The canonical modulated group structure on `ℝ≥0ˣ` with identity norm and section. -/
def posReal : ModulatedLCAGroup ℝ≥0ˣ where
  norm := ContinuousMonoidHom.id ℝ≥0ˣ; sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  norm_sectionHom _ := rfl; isProperMap_norm := isProperMap_id

/-- The norm on `ModulatedLCAGroup.posReal` is the identity. -/
@[simp] theorem posReal_norm (t : ℝ≥0ˣ) : posReal.norm t = t := (rfl)

/-- The section on `ModulatedLCAGroup.posReal` is the identity. -/
@[simp] theorem posReal_sectionHom (t : ℝ≥0ˣ) : posReal.sectionHom t = t := (rfl)

end ModulatedLCAGroup

/-- A model **modulated abelian Lie group** `(S¹)^N × F × ℝ≥0ˣ` for finite discrete abelian `F`. -/
abbrev ModulatedAbelianLie (N : ℕ) (F : Type*) := (Fin N → Circle) × F × ℝ≥0ˣ

namespace ModulatedLCAGroup

/-- The canonical modulated group structure on `ModulatedAbelianLie N F = (S¹)^N × F × ℝ≥0ˣ`. -/
def abelianLie (N : ℕ) (F : Type*) [CommGroup F] [Fintype F] [TopologicalSpace F]
    [DiscreteTopology F] [IsTopologicalGroup F] : ModulatedLCAGroup (ModulatedAbelianLie N F) where
  norm := (ContinuousMonoidHom.snd F ℝ≥0ˣ).comp (ContinuousMonoidHom.snd (Fin N → Circle) _)
  sectionHom :=
    { toFun := fun t ↦ (1, 1, t), map_one' := rfl, map_mul' := fun _ _ ↦ by simp
      continuous_toFun := continuous_const.prodMk (continuous_const.prodMk continuous_id) }
  norm_sectionHom _ := rfl
  isProperMap_norm := isProperMap_snd_of_compactSpace.comp isProperMap_snd_of_compactSpace

/-- The norm of `(u, x, t)` in `ModulatedLCAGroup.abelianLie N F` is `t`. -/
@[simp] theorem abelianLie_norm (N : ℕ) (F : Type*) [CommGroup F] [Fintype F] [TopologicalSpace F]
    [DiscreteTopology F] [IsTopologicalGroup F] (p : ModulatedAbelianLie N F) :
    (abelianLie N F).norm p = p.2.2 := (rfl)

/-- The section of `ModulatedLCAGroup.abelianLie N F` sends `t` to `(1, 1, t)`. -/
@[simp] theorem abelianLie_sectionHom (N : ℕ) (F : Type*) [CommGroup F] [Fintype F]
    [TopologicalSpace F] [DiscreteTopology F] [IsTopologicalGroup F] (t : ℝ≥0ˣ) :
    (abelianLie N F).sectionHom t = (1, 1, t) := (rfl)

/-- The idele class group `C_K` of a number field `K` is a modulated locally compact abelian group
with respect to `ideleClassNorm` and `ideleClassNormSection K w`. -/
def ideleClassGroup (K : Type*) [Field K] [NumberField K] (w : InfinitePlace K) :
    ModulatedLCAGroup (IdeleClassGroup (𝓞 K) K) :=
  let f : IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ := ⟨ideleClassNorm, continuous_ideleClassNorm⟩
  ofCompactNormOne f (ideleClassNormSection K w) (ideleClassNorm_ideleClassNormSection w) <| by
    have heq : (f.toMonoidHom.ker : Set (IdeleClassGroup (𝓞 K) K)) =
        (IdeleClassGroup.normOne K : Set (IdeleClassGroup (𝓞 K) K)) :=
      Set.ext fun _ ↦ IdeleClassGroup.mem_normOne_iff.symm
    rw [heq]; exact IdeleClassGroup.isCompact_normOne K

/-- The norm of `ModulatedLCAGroup.ideleClassGroup K w` is `ideleClassNorm`. -/
@[simp] theorem ideleClassGroup_norm (K : Type*) [Field K] [NumberField K] (w : InfinitePlace K)
    (c : IdeleClassGroup (𝓞 K) K) : (ideleClassGroup K w).norm c = ideleClassNorm c := (rfl)

/-- The section of `ModulatedLCAGroup.ideleClassGroup K w` is `ideleClassNormSection K w`. -/
@[simp] theorem ideleClassGroup_sectionHom (K : Type*) [Field K] [NumberField K]
    (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    (ideleClassGroup K w).sectionHom t = ideleClassNormSection K w t := (rfl)

/-- The norm-one subgroup of `ModulatedLCAGroup.ideleClassGroup K w` is `normOne K`. -/
@[simp] theorem ideleClassGroup_normOne (K : Type*) [Field K] [NumberField K]
    (w : InfinitePlace K) : (ideleClassGroup K w).normOne = IdeleClassGroup.normOne K :=
  Subgroup.ext fun _ ↦ IdeleClassGroup.mem_normOne_iff.symm

end ModulatedLCAGroup

/-! ### Ray Class Quotients as Modulated Abelian Lie Groups -/

/-- The archimedean norm section `ideleClassNormSection K w t` lies in `raySubgroup 𝔪`. -/
theorem ideleClassNormSection_mem_raySubgroup (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    ideleClassNormSection K w t ∈ raySubgroup 𝔪 := by
  refine mem_raySubgroup_iff.mpr ⟨ideleNormSection K w t, ?_,
    (ideleClassNormSection_apply w t).symm⟩
  rw [ideleNormSection_apply]
  refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun w' _ ↦ ?_⟩
  by_cases hww' : w'.1 = w
  · cases w' with | mk w₁ hw₁ =>
      dsimp only at hww'; subst hww'
      rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_self,
        InfinitePlace.coe_completionNormSection,
        InfinitePlace.Completion.extensionEmbeddingOfIsReal_ofReal hw₁]
      exact NNReal.coe_pos.mpr (NNReal.rpow_pos (pos_iff_ne_zero.mpr t.ne_zero))
  · rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne _ hww', Units.val_one, map_one]
    exact one_pos

/-- The intersection `raySubgroup 𝔪 ⊓ IdeleClassGroup.normOne K` is a compact subgroup of `C_K`. -/
theorem isCompact_raySubgroup_inf_normOne (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) :
    IsCompact ((raySubgroup 𝔪 ⊓ IdeleClassGroup.normOne K :
      Subgroup (IdeleClassGroup (𝓞 K) K)) : Set (IdeleClassGroup (𝓞 K) K)) :=
  (IdeleClassGroup.isCompact_normOne K).inter_left
    (Subgroup.isClosed_of_isOpen (raySubgroup 𝔪) (isOpen_raySubgroup 𝔪))

/-- The ray-class quotient `C_K / (U_𝔪 ∩ C_K¹)` is Hausdorff. -/
instance instT2Space_rayClassQuotient (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) :
    T2Space (IdeleClassGroup (𝓞 K) K ⧸ (raySubgroup 𝔪 ⊓ IdeleClassGroup.normOne K)) := by
  let _ : IsClosed ((raySubgroup 𝔪 ⊓ IdeleClassGroup.normOne K :
      Subgroup (IdeleClassGroup (𝓞 K) K)) : Set (IdeleClassGroup (𝓞 K) K)) :=
    (isCompact_raySubgroup_inf_normOne K 𝔪).isClosed
  infer_instance

/-- The ray class quotient `C_K / (U_𝔪 ∩ C_K¹)` is topologically isomorphic to
`ModulatedAbelianLie 0 (RayClassGroup 𝔪) = (Fin 0 → Circle) × Cl_𝔪 × ℝ≥0ˣ`. -/
def rayClassQuotientModulatedEquiv (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) (w : InfinitePlace K)
    [TopologicalSpace (RayClassGroup 𝔪)] [DiscreteTopology (RayClassGroup 𝔪)] :
    IdeleClassGroup (𝓞 K) K ⧸ (raySubgroup 𝔪 ⊓ IdeleClassGroup.normOne K) ≃ₜ*
      ModulatedAbelianLie 0 (RayClassGroup 𝔪) := by
  let H : Subgroup (IdeleClassGroup (𝓞 K) K) := raySubgroup 𝔪 ⊓ IdeleClassGroup.normOne K
  let Φ : IdeleClassGroup (𝓞 K) K →* ModulatedAbelianLie 0 (RayClassGroup 𝔪) :=
    ⟨⟨fun c ↦ (1, rayClassQuotient 𝔪 c, ideleClassNorm c), by simp⟩, fun _ _ ↦ by simp⟩
  have hΦ_cont : Continuous Φ := continuous_const.prodMk
    ((MonoidHom.continuous_of_isOpen_ker _
      (by rw [ker_rayClassQuotient]; exact isOpen_raySubgroup 𝔪)).prodMk continuous_ideleClassNorm)
  have hker : Φ.ker = H := by
    ext c
    simp only [MonoidHom.mem_ker, Φ, MonoidHom.coe_mk, OneHom.coe_mk, Prod.ext_iff, Prod.fst_one,
      Prod.snd_one, true_and, H, Subgroup.mem_inf, ← ker_rayClassQuotient,
      IdeleClassGroup.mem_normOne_iff]
  let toHom := QuotientGroup.lift H Φ hker.ge
  let rep : RayClassGroup 𝔪 → IdeleClassGroup.normOne K :=
    fun r ↦ (IdeleClassGroup.rayClassQuotient_domRestrict_normOne_surjective 𝔪 r).choose
  have hrep (r : RayClassGroup 𝔪) : rayClassQuotient 𝔪 (rep r) = r :=
    (IdeleClassGroup.rayClassQuotient_domRestrict_normOne_surjective 𝔪 r).choose_spec
  have hsec_ray (t : ℝ≥0ˣ) : rayClassQuotient 𝔪 (ideleClassNormSection K w t) = 1 :=
    (MonoidHom.mem_ker.mp ((ker_rayClassQuotient 𝔪).symm ▸
      ideleClassNormSection_mem_raySubgroup K 𝔪 w t))
  let invFun : ModulatedAbelianLie 0 (RayClassGroup 𝔪) → IdeleClassGroup (𝓞 K) K ⧸ H :=
    fun p ↦ QuotientGroup.mk ((rep p.2.1 : IdeleClassGroup (𝓞 K) K) *
      ideleClassNormSection K w p.2.2)
  have hPhi_inv : ∀ p : ModulatedAbelianLie 0 (RayClassGroup 𝔪),
      Φ ((rep p.2.1 : IdeleClassGroup (𝓞 K) K) * ideleClassNormSection K w p.2.2) = p :=
    fun ⟨_, r, t⟩ ↦ Prod.ext (Subsingleton.elim _ _) (Prod.ext (by simp [Φ, hrep r, hsec_ray t])
      (by simp [Φ, IdeleClassGroup.mem_normOne_iff.mp (rep r).2]))
  exact
    { toFun := toHom, invFun := invFun, map_mul' := toHom.map_mul
      left_inv := fun q ↦ by
        obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
        dsimp only [toHom, invFun]
        rw [QuotientGroup.lift_mk, QuotientGroup.eq, ← hker, MonoidHom.mem_ker, map_mul, map_inv,
          hPhi_inv (Φ c), inv_mul_cancel]
      right_inv := fun p ↦ by
        dsimp only [toHom, invFun]; rw [QuotientGroup.lift_mk]; exact hPhi_inv p
      continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr hΦ_cont
      continuous_invFun := QuotientGroup.continuous_mk.comp
        ((((continuous_of_discreteTopology (f := fun r : RayClassGroup 𝔪 ↦
            (rep r : IdeleClassGroup (𝓞 K) K))).comp continuous_fst).mul
          ((ideleClassNormSection K w).continuous.comp continuous_snd)).comp continuous_snd) }

/-- Evaluating `rayClassQuotientModulatedEquiv` on the class of `c`. -/
@[simp] theorem rayClassQuotientModulatedEquiv_mk (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) (w : InfinitePlace K)
    [TopologicalSpace (RayClassGroup 𝔪)] [DiscreteTopology (RayClassGroup 𝔪)]
    (c : IdeleClassGroup (𝓞 K) K) :
    rayClassQuotientModulatedEquiv K 𝔪 w (c : IdeleClassGroup (𝓞 K) K ⧸
      (raySubgroup 𝔪 ⊓ IdeleClassGroup.normOne K)) =
      (1, rayClassQuotient 𝔪 c, ideleClassNorm c) := (rfl)

/-- `rayClassQuotientModulatedEquiv` intertwines the quotient norm with the abelian Lie norm. -/
theorem rayClassQuotientModulatedEquiv_norm (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) (w : InfinitePlace K)
    [Fintype (RayClassGroup 𝔪)] [TopologicalSpace (RayClassGroup 𝔪)]
    [DiscreteTopology (RayClassGroup 𝔪)] [IsTopologicalGroup (RayClassGroup 𝔪)]
    (q : IdeleClassGroup (𝓞 K) K ⧸ (raySubgroup 𝔪 ⊓ IdeleClassGroup.normOne K)) :
    (ModulatedLCAGroup.abelianLie 0 (RayClassGroup 𝔪)).norm
        (rayClassQuotientModulatedEquiv K 𝔪 w q) =
      ((ModulatedLCAGroup.ideleClassGroup K w).quotient
        (raySubgroup 𝔪 ⊓ IdeleClassGroup.normOne K)
        (isCompact_raySubgroup_inf_normOne K 𝔪)
        ((ModulatedLCAGroup.ideleClassGroup_normOne K w).symm ▸ inf_le_right)).norm q := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
  rw [rayClassQuotientModulatedEquiv_mk, ModulatedLCAGroup.abelianLie_norm,
    ModulatedLCAGroup.quotient_norm_mk, ModulatedLCAGroup.ideleClassGroup_norm]

/-! ### 3. Hardy–Sobolev Weights & Spaces `W_I^{s,2}(G)` -/

section HardySobolev

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- The **Hardy–Sobolev weight** `max(‖g‖^{-2α}, ‖g‖^{2α}) · (1 + (log ‖g‖)^2)^{s/2}`. -/
@[expose] def hardySobolevWeight (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) : ℝ :=
  max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) *
    (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2)

/-- The **smooth Hardy–Sobolev weight** `(‖g‖^{-2α} + ‖g‖^{2α}) · (1 + (log ‖g‖)^2)^{s/2}`. -/
@[expose] def smoothHardySobolevWeight (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) : ℝ :=
  (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) *
    (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2)

private lemma one_le_one_add_log_sq (M : ModulatedLCAGroup G) (g : G) :
    1 ≤ 1 + (Real.log (M.normReal g)) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)

private lemma logFactor_pos (M : ModulatedLCAGroup G) (s : ℝ) (g : G) :
    0 < (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_log_sq M g)) _

private lemma continuous_logFactor (M : ModulatedLCAGroup G) (s : ℝ) :
    Continuous fun g : G ↦ (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
  (continuous_const.add ((Real.continuousOn_log.comp_continuous M.continuous_normReal
    fun g ↦ (M.normReal_pos g).ne').pow 2)).rpow_const
    fun g ↦ Or.inl (lt_of_lt_of_le zero_lt_one (one_le_one_add_log_sq M g)).ne'

/-- The Hardy–Sobolev weight is strictly positive everywhere. -/
theorem hardySobolevWeight_pos (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    0 < hardySobolevWeight M α s g :=
  mul_pos (lt_max_of_lt_left (Real.rpow_pos_of_pos (M.normReal_pos g) _)) (logFactor_pos M s g)

/-- The smooth Hardy–Sobolev weight is strictly positive everywhere. -/
theorem smoothHardySobolevWeight_pos (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    0 < smoothHardySobolevWeight M α s g :=
  mul_pos (add_pos (Real.rpow_pos_of_pos (M.normReal_pos g) _)
    (Real.rpow_pos_of_pos (M.normReal_pos g) _)) (logFactor_pos M s g)

/-- The Hardy–Sobolev weight is continuous on `G`. -/
@[continuity, fun_prop] theorem continuous_hardySobolevWeight (M : ModulatedLCAGroup G) (α s : ℝ) :
    Continuous (hardySobolevWeight M α s) :=
  ((M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_pos g).ne').max
    (M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_pos g).ne')).mul
    (continuous_logFactor M s)

/-- The smooth Hardy–Sobolev weight is continuous on `G`. -/
@[continuity, fun_prop] theorem continuous_smoothHardySobolevWeight (M : ModulatedLCAGroup G)
    (α s : ℝ) : Continuous (smoothHardySobolevWeight M α s) :=
  ((M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_pos g).ne').add
    (M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_pos g).ne')).mul
    (continuous_logFactor M s)

/-- Pointwise lower bound: `hardySobolevWeight ≤ smoothHardySobolevWeight`. -/
theorem hardySobolevWeight_le_smooth (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    hardySobolevWeight M α s g ≤ smoothHardySobolevWeight M α s g :=
  mul_le_mul_of_nonneg_right
    (max_le (le_add_of_nonneg_right (Real.rpow_pos_of_pos (M.normReal_pos g) _).le)
      (le_add_of_nonneg_left (Real.rpow_pos_of_pos (M.normReal_pos g) _).le))
    (logFactor_pos M s g).le

/-- Pointwise upper bound: `smoothHardySobolevWeight ≤ 2 * hardySobolevWeight`. -/
theorem smoothHardySobolevWeight_le_two_mul (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    smoothHardySobolevWeight M α s g ≤ 2 * hardySobolevWeight M α s g := by
  unfold hardySobolevWeight smoothHardySobolevWeight; rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (logFactor_pos M s g).le
  linarith [le_max_left (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)),
    le_max_right (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α))]

/-- The Hardy–Sobolev weight is invariant under group inversion. -/
@[simp] theorem hardySobolevWeight_inv (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    hardySobolevWeight M α s g⁻¹ = hardySobolevWeight M α s g := by
  have hnn : 0 ≤ M.normReal g := (M.normReal_pos g).le
  simp only [hardySobolevWeight, M.normReal_inv, Real.inv_rpow hnn, ← Real.rpow_neg hnn,
    neg_mul, neg_neg, max_comm, Real.log_inv, neg_sq]

/-- The smooth Hardy–Sobolev weight is invariant under group inversion. -/
@[simp] theorem smoothHardySobolevWeight_inv (M : ModulatedLCAGroup G) (α s : ℝ) (g : G) :
    smoothHardySobolevWeight M α s g⁻¹ = smoothHardySobolevWeight M α s g := by
  have hnn : 0 ≤ M.normReal g := (M.normReal_pos g).le
  simp only [smoothHardySobolevWeight, M.normReal_inv, Real.inv_rpow hnn, ← Real.rpow_neg hnn,
    neg_mul, neg_neg, add_comm, Real.log_inv, neg_sq]

/-- Monotonicity of the Hardy–Sobolev weight in `α ≥ 0`. -/
theorem hardySobolevWeight_mono_alpha (M : ModulatedLCAGroup G) {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (s : ℝ) (g : G) :
    hardySobolevWeight M α₁ s g ≤ hardySobolevWeight M α₂ s g := by
  refine mul_le_mul_of_nonneg_right ?_ (logFactor_pos M s g).le
  rcases le_or_gt 1 (M.normReal g) with hx | hx
  · exact max_le ((Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans (le_max_right _ _))
      ((Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans (le_max_right _ _))
  · exact max_le
      ((Real.rpow_le_rpow_of_exponent_ge (M.normReal_pos g) hx.le (by linarith)).trans
        (le_max_left _ _))
      ((Real.rpow_le_rpow_of_exponent_ge (M.normReal_pos g) hx.le (by linarith)).trans
        (le_max_left _ _))

/-- Monotonicity of the Hardy–Sobolev weight in the Sobolev regularity parameter `s`. -/
theorem hardySobolevWeight_mono_s (M : ModulatedLCAGroup G) (α : ℝ) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (g : G) : hardySobolevWeight M α s₁ g ≤ hardySobolevWeight M α s₂ g :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_log_sq M g) (by linarith))
    (lt_max_of_lt_left (Real.rpow_pos_of_pos (M.normReal_pos g) _)).le

/-- Monotonicity of the smooth Hardy–Sobolev weight in the Sobolev regularity parameter `s`. -/
theorem smoothHardySobolevWeight_mono_s (M : ModulatedLCAGroup G) (α : ℝ) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (g : G) :
    smoothHardySobolevWeight M α s₁ g ≤ smoothHardySobolevWeight M α s₂ g :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_log_sq M g) (by linarith))
    (add_pos (Real.rpow_pos_of_pos (M.normReal_pos g) _)
      (Real.rpow_pos_of_pos (M.normReal_pos g) _)).le

section MeasuresAndSpaces

variable [MeasurableSpace G]

/-- The Hardy–Sobolev weighted measure `w_{α,s} · μ` on a modulated group `G`. -/
@[expose] def hardySobolevMeasure (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) : Measure G :=
  μ.withDensity fun g ↦ ENNReal.ofReal (hardySobolevWeight M α s g)

/-- The smooth Hardy–Sobolev weighted measure `w̃_{α,s} · μ` on a modulated group `G`. -/
@[expose] def smoothHardySobolevMeasure (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :
    Measure G := μ.withDensity fun g ↦ ENNReal.ofReal (smoothHardySobolevWeight M α s g)

/-- The **Hardy–Sobolev space** `W_{α}^{s,2}(G) = L²(G, w_{α,s} · μ)`. -/
abbrev HardySobolevSpace (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :=
  Lp ℂ 2 (hardySobolevMeasure M μ α s)

/-- The **smooth Hardy–Sobolev space** `L²(G, w̃_{α,s} · μ)`. -/
abbrev SmoothHardySobolevSpace (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :=
  Lp ℂ 2 (smoothHardySobolevMeasure M μ α s)

/-- The Hardy–Sobolev measure is bounded above by the smooth Hardy–Sobolev measure. -/
theorem hardySobolevMeasure_le_smooth (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :
    hardySobolevMeasure M μ α s ≤ smoothHardySobolevMeasure M μ α s :=
  withDensity_mono <| Filter.Eventually.of_forall fun g ↦
    ENNReal.ofReal_le_ofReal (hardySobolevWeight_le_smooth M α s g)

/-- The smooth Hardy–Sobolev measure is at most twice the Hardy–Sobolev measure. -/
theorem smoothHardySobolevMeasure_le_two_smul (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ) :
    smoothHardySobolevMeasure M μ α s ≤ (2 : ℝ≥0∞) • hardySobolevMeasure M μ α s := by
  rw [smoothHardySobolevMeasure, hardySobolevMeasure,
    ← withDensity_smul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
  refine withDensity_mono <| Filter.Eventually.of_forall fun g ↦
    (ENNReal.ofReal_le_ofReal (smoothHardySobolevWeight_le_two_mul M α s g)).trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; rfl

/-- Exact lower `eLpNorm` comparison between `hardySobolevMeasure` and the smooth measure. -/
theorem eLpNorm_hardySobolev_le_smooth (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ)
    (f : G → ℂ) :
    eLpNorm f 2 (hardySobolevMeasure M μ α s) ≤ eLpNorm f 2 (smoothHardySobolevMeasure M μ α s) :=
  eLpNorm_mono_measure f (hardySobolevMeasure_le_smooth M μ α s)

/-- Exact upper `eLpNorm` comparison between the smooth measure and `hardySobolevMeasure`. -/
theorem eLpNorm_smooth_le_hardySobolev (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ)
    (f : G → ℂ) :
    eLpNorm f 2 (smoothHardySobolevMeasure M μ α s) ≤
      (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 (hardySobolevMeasure M μ α s) := by
  simpa [ENNReal.toReal_div, ENNReal.smul_def] using
    eLpNorm_le_of_measure_le_smul (f := f) (p := 2) (smoothHardySobolevMeasure_le_two_smul M μ α s)

/-- Membership in `L²` is equivalent for the Hardy–Sobolev weight and the smooth weight. -/
theorem memLp_hardySobolev_iff_smooth (M : ModulatedLCAGroup G) (μ : Measure G) (α s : ℝ)
    (f : G → ℂ) :
    MemLp f 2 (hardySobolevMeasure M μ α s) ↔ MemLp f 2 (smoothHardySobolevMeasure M μ α s) :=
  ⟨fun hf ↦ hf.of_measure_le_smul ENNReal.ofNat_ne_top
    (smoothHardySobolevMeasure_le_two_smul M μ α s),
   fun hf ↦ hf.mono_measure (hardySobolevMeasure_le_smooth M μ α s)⟩

end MeasuresAndSpaces

end HardySobolev

/-! ### 4. Character Classifications for Modulated Groups & Abelian Lie Groups -/

section CharacterClassifications

private def expPosRealHom : Multiplicative ℝ →ₜ* ℝ≥0ˣ where
  toFun x := Units.mk0 (Real.toNNReal (Real.exp (Multiplicative.toAdd x)))
    (Real.toNNReal_pos.mpr (Real.exp_pos _)).ne'
  map_one' := Units.ext <| NNReal.eq <| by simp
  map_mul' x y := Units.ext <| NNReal.eq <| by simp [Real.exp_add, (Real.exp_pos _).le, mul_nonneg]
  continuous_toFun :=
    Units.isEmbedding_val₀.continuous_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp)

private lemma expPosRealHom_surjective : Function.Surjective expPosRealHom := fun t ↦
  ⟨Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ)), Units.ext <| NNReal.eq <| by
    have ht : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)
    simp [expPosRealHom, Real.exp_log ht]⟩

/-- The continuous character `t ↦ t ^ s` of `ℝ≥0ˣ` for a complex exponent `s`. -/
def posRealCharacter (s : ℂ) : ℝ≥0ˣ →ₜ* ℂˣ := (MonoidHom.id ℝ≥0ˣ).cpowCharacter continuous_id s

/-- Evaluating `posRealCharacter s` at `t` gives `t ^ s`. -/
@[simp] theorem coe_posRealCharacter_apply (s : ℂ) (t : ℝ≥0ˣ) :
    (posRealCharacter s t : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ s :=
  MonoidHom.coe_cpowCharacter_apply _ _ s t

/-- The absolute value of `posRealCharacter s t` is `t ^ Re(s)`. -/
theorem norm_coe_posRealCharacter_apply (s : ℂ) (t : ℝ≥0ˣ) :
    ‖(posRealCharacter s t : ℂ)‖ = ((t : ℝ≥0) : ℝ) ^ s.re :=
  MonoidHom.norm_coe_cpowCharacter_apply _ _ s t

/-- The exponent `0` gives the trivial character of `ℝ≥0ˣ`. -/
@[simp] theorem posRealCharacter_zero : posRealCharacter 0 = 1 := MonoidHom.cpowCharacter_zero _ _

/-- Adding exponents multiplies characters of `ℝ≥0ˣ`. -/
@[simp] theorem posRealCharacter_add (s t : ℂ) :
    posRealCharacter (s + t) = posRealCharacter s * posRealCharacter t :=
  MonoidHom.cpowCharacter_add _ _ s t

private theorem posRealCharacter_comp_expPosRealHom (s : ℂ) :
    (posRealCharacter s).comp expPosRealHom = TauCeti.expUnitHom s := by
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
  obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [ContinuousMonoidHom.comp_toFun, coe_posRealCharacter_apply, TauCeti.coe_expUnitHom_complex]
  simp only [expPosRealHom, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Units.val_mk0, toAdd_ofAdd, Real.coe_toNNReal _ (Real.exp_pos _).le, TauCeti.ofReal_exp_cpow]

/-- Distinct complex exponents define distinct characters of `ℝ≥0ˣ`. -/
theorem posRealCharacter_injective : Function.Injective posRealCharacter := fun s t h ↦
  TauCeti.expUnitHom_injective <| by
    rw [← posRealCharacter_comp_expPosRealHom s, ← posRealCharacter_comp_expPosRealHom t, h]

/-- Every continuous character of `ℝ≥0ˣ` is `posRealCharacter s` for some `s : ℂ`. -/
theorem exists_eq_posRealCharacter (χ : ℝ≥0ˣ →ₜ* ℂˣ) : ∃ s : ℂ, χ = posRealCharacter s := by
  obtain ⟨s, hs, -⟩ := TauCeti.existsUnique_eq_expUnitHom_complex (χ.comp expPosRealHom)
  refine ⟨s, ContinuousMonoidHom.ext fun t ↦ ?_⟩
  obtain ⟨x, rfl⟩ := expPosRealHom_surjective t
  exact (DFunLike.congr_fun hs x).trans
    (DFunLike.congr_fun (posRealCharacter_comp_expPosRealHom s) x).symm

/-- **Classification of continuous characters of `ℝ≥0ˣ`**: `Multiplicative ℂ ≃* (ℝ≥0ˣ →ₜ* ℂˣ)`. -/
def posRealCharacterEquiv : Multiplicative ℂ ≃* (ℝ≥0ˣ →ₜ* ℂˣ) :=
  MulEquiv.ofBijective
    ({ toFun := fun s ↦ posRealCharacter (Multiplicative.toAdd s), map_one' := posRealCharacter_zero
       map_mul' := fun _ _ ↦ posRealCharacter_add _ _ } : Multiplicative ℂ →* (ℝ≥0ˣ →ₜ* ℂˣ))
    ⟨posRealCharacter_injective.comp Multiplicative.toAdd.injective, fun χ ↦
      let ⟨s, hs⟩ := exists_eq_posRealCharacter χ; ⟨Multiplicative.ofAdd s, hs.symm⟩⟩

/-- Evaluating `posRealCharacterEquiv` at `.ofAdd s` gives `posRealCharacter s`. -/
@[simp] theorem posRealCharacterEquiv_apply (s : ℂ) :
    posRealCharacterEquiv (Multiplicative.ofAdd s) = posRealCharacter s := (rfl)

/-- The inverse of `posRealCharacterEquiv` recovers the exponent of `posRealCharacter s`. -/
@[simp] theorem posRealCharacterEquiv_symm_apply (s : ℂ) :
    posRealCharacterEquiv.symm (posRealCharacter s) = Multiplicative.ofAdd s :=
  (MulEquiv.symm_apply_eq posRealCharacterEquiv).2 rfl

private def circleToUnits : Circle →ₜ* ℂˣ :=
  ⟨Circle.toUnits, Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val⟩

private def circleExpHom : Multiplicative ℝ →ₜ* Circle :=
  ⟨⟨⟨fun x ↦ Circle.exp (Multiplicative.toAdd x), Circle.exp_zero⟩, fun _ _ ↦ Circle.exp_add _ _⟩,
    Circle.exp.continuous⟩

/-- The continuous character `z ↦ z ^ k` of `Circle` for an integer frequency `k`. -/
def circleCharacter (k : ℤ) : Circle →ₜ* ℂˣ := circleToUnits ^ k

/-- Evaluating `circleCharacter k` at `z : Circle` gives `(z : ℂ) ^ k`. -/
@[simp] theorem coe_circleCharacter_apply (k : ℤ) (z : Circle) :
    (circleCharacter k z : ℂ) = (z : ℂ) ^ k := by simp [circleCharacter, circleToUnits]

/-- The frequency `0` gives the trivial character of `Circle`. -/
@[simp] theorem circleCharacter_zero : circleCharacter 0 = 1 := zpow_zero _

/-- Adding frequencies multiplies characters of `Circle`. -/
@[simp] theorem circleCharacter_add (k l : ℤ) :
    circleCharacter (k + l) = circleCharacter k * circleCharacter l := zpow_add _ k l

private theorem circleCharacter_comp_circleExpHom (k : ℤ) :
    (circleCharacter k).comp circleExpHom = TauCeti.expUnitHom ((k : ℂ) * Complex.I) := by
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
  obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [ContinuousMonoidHom.comp_toFun, coe_circleCharacter_apply, TauCeti.coe_expUnitHom_complex]
  change (Complex.exp (t * Complex.I)) ^ k = Complex.exp (t * (k * Complex.I))
  rw [← Complex.exp_int_mul]; congr 1; ring

private theorem circleExpHom_surjective : Function.Surjective circleExpHom := fun z ↦
  ⟨Multiplicative.ofAdd (Complex.arg (z : ℂ)), Circle.ext <| by
    change Complex.exp (Complex.arg (z : ℂ) * Complex.I) = (z : ℂ)
    simpa [z.norm_coe] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)⟩

/-- Distinct integer frequencies define distinct characters of `Circle`. -/
theorem circleCharacter_injective : Function.Injective circleCharacter := fun k l h ↦ by
  have hk : (k : ℂ) * Complex.I = (l : ℂ) * Complex.I :=
    TauCeti.expUnitHom_injective <| by
      rw [← circleCharacter_comp_circleExpHom k, ← circleCharacter_comp_circleExpHom l, h]
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hk

/-- Every continuous character of `Circle` is `circleCharacter k` for some `k : ℤ`. -/
theorem exists_eq_circleCharacter (χ : Circle →ₜ* ℂˣ) : ∃ k : ℤ, χ = circleCharacter k := by
  obtain ⟨a, ha, -⟩ := TauCeti.existsUnique_eq_expUnitHom_complex (χ.comp circleExpHom)
  have h2pi : Complex.exp (2 * Real.pi * a) = 1 := by
    have h := DFunLike.congr_fun ha (Multiplicative.ofAdd (2 * Real.pi))
    have hone : circleExpHom (Multiplicative.ofAdd (2 * Real.pi)) = 1 := Circle.ext <| by
      change Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
    rw [ContinuousMonoidHom.comp_toFun, hone, map_one] at h
    have h' := congrArg Units.val h
    rwa [TauCeti.coe_expUnitHom_complex, Units.val_one, eq_comm, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at h'
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2pi
  have hak : a = (k : ℂ) * Complex.I := by
    apply mul_left_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne' : (2 * Real.pi : ℂ) ≠ 0)
    rw [hk]; ring
  refine ⟨k, ContinuousMonoidHom.ext fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := circleExpHom_surjective z
  exact (hak ▸ DFunLike.congr_fun ha x).trans
    (DFunLike.congr_fun (circleCharacter_comp_circleExpHom k) x).symm

/-- **Classification of continuous characters of `Circle`**: `Multiplicative ℤ ≃* (Circle →ₜ* ℂˣ)`.
-/
def circleCharacterEquiv : Multiplicative ℤ ≃* (Circle →ₜ* ℂˣ) :=
  MulEquiv.ofBijective
    ({ toFun := fun k ↦ circleCharacter (Multiplicative.toAdd k), map_one' := circleCharacter_zero
       map_mul' := fun _ _ ↦ circleCharacter_add _ _ } : Multiplicative ℤ →* (Circle →ₜ* ℂˣ))
    ⟨circleCharacter_injective.comp Multiplicative.toAdd.injective, fun χ ↦
      let ⟨k, hk⟩ := exists_eq_circleCharacter χ; ⟨Multiplicative.ofAdd k, hk.symm⟩⟩

/-- Evaluating `circleCharacterEquiv` at `.ofAdd k` gives `circleCharacter k`. -/
@[simp] theorem circleCharacterEquiv_apply (k : ℤ) :
    circleCharacterEquiv (Multiplicative.ofAdd k) = circleCharacter k := (rfl)

/-- The inverse of `circleCharacterEquiv` recovers the frequency of `circleCharacter k`. -/
@[simp] theorem circleCharacterEquiv_symm_apply (k : ℤ) :
    circleCharacterEquiv.symm (circleCharacter k) = Multiplicative.ofAdd k :=
  (MulEquiv.symm_apply_eq circleCharacterEquiv).2 rfl

section AbelianLieCharacters

variable {N : ℕ} {F : Type*} [CommGroup F] [TopologicalSpace F] [DiscreteTopology F]

private def circleInclusion (i : Fin N) : Circle →ₜ* ModulatedAbelianLie N F where
  toFun z := (Pi.mulSingle i z, 1, 1)
  map_one' := by simp
  map_mul' _ _ := by simp [Pi.mulSingle_mul]
  continuous_toFun := (continuous_pi fun j ↦ by
    by_cases hij : j = i
    · subst hij; simp only [Pi.mulSingle_eq_same]; exact continuous_id
    · simp only [Pi.mulSingle_eq_of_ne hij]; exact continuous_const).prodMk
    (continuous_const.prodMk continuous_const)

private def finiteInclusion : F →* ModulatedAbelianLie N F :=
  ⟨⟨fun x ↦ (1, x, 1), rfl⟩, fun _ _ ↦ by simp⟩

private def posRealInclusion : ℝ≥0ˣ →ₜ* ModulatedAbelianLie N F :=
  ⟨⟨⟨fun t ↦ (1, 1, t), rfl⟩, fun _ _ ↦ by simp⟩,
    continuous_const.prodMk (continuous_const.prodMk continuous_id)⟩

/-- Continuous character `(u, x, t) ↦ (∏ i, u_i ^ a_i) * η(x) * t ^ s` on `(S¹)^N × F × ℝ≥0ˣ`. -/
def modulatedAbelianLieCharacter (a : Fin N → ℤ) (η : F →* ℂˣ) (s : ℂ) :
    ModulatedAbelianLie N F →ₜ* ℂˣ where
  toFun p := (∏ i : Fin N, circleCharacter (a i) (p.1 i)) * η p.2.1 * posRealCharacter s p.2.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]; ac_rfl
  continuous_toFun :=
    ((by fun_prop : Continuous fun p : ModulatedAbelianLie N F ↦
      ∏ i : Fin N, circleCharacter (a i) (p.1 i)).mul
      (continuous_of_discreteTopology.comp (continuous_fst.comp continuous_snd))).mul
      ((posRealCharacter s).continuous.comp (continuous_snd.comp continuous_snd))

/-- Evaluating `modulatedAbelianLieCharacter a η s` at `(u, x, t)`. -/
@[simp] theorem modulatedAbelianLieCharacter_apply (a : Fin N → ℤ) (η : F →* ℂˣ) (s : ℂ)
    (p : ModulatedAbelianLie N F) :
    modulatedAbelianLieCharacter a η s p =
      (∏ i : Fin N, circleCharacter (a i) (p.1 i)) * η p.2.1 * posRealCharacter s p.2.2 := (rfl)

/-- **Classification of continuous characters of `ModulatedAbelianLie N F`**: continuous characters
`(S¹)^N × F × ℝ≥0ˣ →ₜ* ℂˣ` correspond bijectively to `(Fin N → ℤ) × (F →* ℂˣ) × ℂ`. -/
def modulatedAbelianLieCharacterEquiv :
    ((Fin N → ℤ) × (F →* ℂˣ) × ℂ) ≃ (ModulatedAbelianLie N F →ₜ* ℂˣ) where
  toFun p := modulatedAbelianLieCharacter p.1 p.2.1 p.2.2
  invFun χ :=
    (fun i ↦ Multiplicative.toAdd (circleCharacterEquiv.symm (χ.comp (circleInclusion i))),
      χ.toMonoidHom.comp finiteInclusion,
      Multiplicative.toAdd (posRealCharacterEquiv.symm (χ.comp posRealInclusion)))
  left_inv := fun ⟨a, η, s⟩ ↦ Prod.ext (funext fun i ↦ by
      have hcomp : (modulatedAbelianLieCharacter a η s).comp (circleInclusion i) =
          circleCharacter (a i) := ContinuousMonoidHom.ext fun z ↦ by
        simp only [ContinuousMonoidHom.comp_toFun, circleInclusion, ContinuousMonoidHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk, modulatedAbelianLieCharacter_apply, map_one, mul_one]
        rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.mulSingle_eq_of_ne hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp
      dsimp only; rw [hcomp, circleCharacterEquiv_symm_apply, toAdd_ofAdd])
    (Prod.ext (by ext x; simp [finiteInclusion]) (by
      have hcomp : (modulatedAbelianLieCharacter a η s).comp posRealInclusion =
          posRealCharacter s := ContinuousMonoidHom.ext fun t ↦ by simp [posRealInclusion]
      dsimp only; rw [hcomp, posRealCharacterEquiv_symm_apply, toAdd_ofAdd]))
  right_inv χ := ContinuousMonoidHom.ext fun ⟨u, x, t⟩ ↦ by
    have hdecomp : (u, x, t) =
        (∏ i : Fin N, circleInclusion (F := F) i (u i)) * finiteInclusion (N := N) x *
          posRealInclusion (N := N) (F := F) t := by
      refine Prod.ext (funext fun j ↦ ?_) (Prod.ext
        (by simp [Prod.snd_prod, circleInclusion, finiteInclusion, posRealInclusion])
        (by simp [Prod.snd_prod, circleInclusion, finiteInclusion, posRealInclusion]))
      simp only [Prod.fst_mul, Prod.fst_prod, Pi.mul_apply, Pi.one_apply, mul_one,
        Finset.prod_apply, circleInclusion, finiteInclusion, posRealInclusion,
        ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Finset.prod_eq_single j (fun i _ hij ↦ by simp [Pi.mulSingle_eq_of_ne (Ne.symm hij)])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    have hcirc (i : Fin N) (z : Circle) :
        circleCharacter (Multiplicative.toAdd
          (circleCharacterEquiv.symm (χ.comp (circleInclusion i)))) z = χ (circleInclusion i z) :=
      DFunLike.congr_fun (circleCharacterEquiv.apply_symm_apply (χ.comp (circleInclusion i))) z
    have hpos (r : ℝ≥0ˣ) :
        posRealCharacter (Multiplicative.toAdd
          (posRealCharacterEquiv.symm (χ.comp posRealInclusion))) r = χ (posRealInclusion r) :=
      DFunLike.congr_fun (posRealCharacterEquiv.apply_symm_apply (χ.comp posRealInclusion)) r
    conv_rhs => rw [hdecomp]
    rw [map_mul, map_mul, map_prod]
    simp only [modulatedAbelianLieCharacter_apply, hcirc, hpos, MonoidHom.comp_apply]; rfl

/-- Evaluating `modulatedAbelianLieCharacterEquiv` on `(a, η, s)`. -/
@[simp] theorem modulatedAbelianLieCharacterEquiv_apply (a : Fin N → ℤ) (η : F →* ℂˣ) (s : ℂ) :
    modulatedAbelianLieCharacterEquiv (a, η, s) = modulatedAbelianLieCharacter a η s := (rfl)

/-- The inverse of `modulatedAbelianLieCharacterEquiv` recovers `(a, η, s)`. -/
@[simp] theorem modulatedAbelianLieCharacterEquiv_symm_apply (a : Fin N → ℤ) (η : F →* ℂˣ) (s : ℂ) :
    modulatedAbelianLieCharacterEquiv.symm (modulatedAbelianLieCharacter a η s) = (a, η, s) :=
  modulatedAbelianLieCharacterEquiv.left_inv (a, η, s)

end AbelianLieCharacters

namespace ModulatedLCAGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (M : ModulatedLCAGroup G)

/-- The **complex exponent** `s ∈ ℂ` of `c : G →ₜ* ℂˣ` along `M.sectionHom`. -/
def charExponent (c : G →ₜ* ℂˣ) : ℂ :=
  Multiplicative.toAdd (posRealCharacterEquiv.symm (c.comp M.sectionHom))

/-- The **norm-one restriction** `c|_{G¹} : M.normOne →ₜ* ℂˣ` of a continuous character of `G`. -/
def charNormOnePart (c : G →ₜ* ℂˣ) : M.normOne →ₜ* ℂˣ :=
  c.comp (ContinuousMonoidHom.subgroupSubtype M.normOne)

/-- Along `M.sectionHom`, a continuous character equals `posRealCharacter` of its exponent. -/
theorem comp_sectionHom_eq_posRealCharacter (c : G →ₜ* ℂˣ) :
    c.comp M.sectionHom = posRealCharacter (M.charExponent c) :=
  (posRealCharacterEquiv.apply_symm_apply (c.comp M.sectionHom)).symm

/-- Evaluating `c` on `M.sectionHom t` gives `t ^ (M.charExponent c)`. -/
@[simp] theorem coe_char_sectionHom (c : G →ₜ* ℂˣ) (t : ℝ≥0ˣ) :
    (c (M.sectionHom t) : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ M.charExponent c :=
  (congrArg Units.val (DFunLike.congr_fun (M.comp_sectionHom_eq_posRealCharacter c) t)).trans
    (coe_posRealCharacter_apply _ _)

/-- **Factorization of a continuous character on a modulated group**: every `c : G →ₜ* ℂˣ`
factors into its unitary norm-one part and `‖g‖ ^ (M.charExponent c)`. -/
theorem char_eq_normOnePart_mul_cpow (c : G →ₜ* ℂˣ) (g : G) :
    (c g : ℂ) =
      (M.charNormOnePart c (M.splittingEquiv g).1 : ℂ) *
        ((M.normReal g : ℂ) ^ M.charExponent c) := by
  have hsplit : g = ((M.splittingEquiv g).1 : G) * M.sectionHom (M.norm g) := by
    simpa only [M.splittingEquiv_symm_apply, M.splittingEquiv_snd] using
      (M.splittingEquiv.symm_apply_apply g).symm
  conv_lhs => rw [hsplit]
  rw [map_mul, Units.val_mul, M.coe_char_sectionHom]; rfl

/-- The norm-one part of any continuous character on a modulated group is unitary. -/
theorem norm_charNormOnePart (c : G →ₜ* ℂˣ) (g : M.normOne) :
    ‖(M.charNormOnePart c g : ℂ)‖ = 1 :=
  (M.charNormOnePart c).norm_apply_eq_one_of_compactSpace g

/-- **Modulus of a character on a modulated group**: `|c(g)| = ‖g‖ ^ Re(charExponent c)`. -/
theorem norm_char_eq_rpow_re (c : G →ₜ* ℂˣ) (g : G) :
    ‖(c g : ℂ)‖ = M.normReal g ^ (M.charExponent c).re := by
  rw [M.char_eq_normOnePart_mul_cpow c g, norm_mul, M.norm_charNormOnePart, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (M.normReal_pos g)]

/-- The trivial character has exponent `0`. -/
@[simp] theorem charExponent_one : M.charExponent 1 = 0 := by
  have h1 : (1 : G →ₜ* ℂˣ).comp M.sectionHom = posRealCharacter 0 := by
    rw [posRealCharacter_zero]; rfl
  rw [charExponent, h1, posRealCharacterEquiv_symm_apply, toAdd_ofAdd]

/-- Character exponents add under multiplication of characters. -/
@[simp] theorem charExponent_mul (c₁ c₂ : G →ₜ* ℂˣ) :
    M.charExponent (c₁ * c₂) = M.charExponent c₁ + M.charExponent c₂ := by
  have hcomp : (c₁ * c₂).comp M.sectionHom = (c₁.comp M.sectionHom) * (c₂.comp M.sectionHom) := rfl
  rw [charExponent, hcomp, map_mul, toAdd_mul]; rfl

end ModulatedLCAGroup

/-- For any Hecke character `χ` of a number field `K` and any infinite place `w`, the real part of
its modulated character exponent equals `HeckeCharacter.shift χ`. -/
theorem ideleClass_charExponent_re_eq_shift (K : Type*) [Field K] [NumberField K]
    (w : InfinitePlace K) (χ : HeckeCharacter K) :
    ((ModulatedLCAGroup.ideleClassGroup K w).charExponent χ).re = χ.shift :=
  (HeckeCharacter.shift_eq_of_norm_apply_eq_rpow
    ((ModulatedLCAGroup.ideleClassGroup K w).norm_char_eq_rpow_re χ)).symm

end CharacterClassifications

/-! ### 5. Intended-Domain Witnesses -/

section Witnesses

/-- Non-degenerate intended-domain witness on `C_ℚ`: `‖·‖ ^ (3 + 2 i)` has real exponent `3 = shift`
and strictly positive, comparable Hardy–Sobolev weights. -/
theorem witness_rat_ideleClassGroup :
    let M := ModulatedLCAGroup.ideleClassGroup ℚ Rat.infinitePlace
    let χ : HeckeCharacter ℚ := HeckeCharacter.normPow ℚ (3 + 2 * Complex.I)
    (M.charExponent χ).re = 3 ∧ χ.shift = 3 ∧ 0 < hardySobolevWeight M 1 2 1 ∧
      hardySobolevWeight M 1 2 1 ≤ smoothHardySobolevWeight M 1 2 1 := by
  dsimp only
  have hshift : (HeckeCharacter.normPow ℚ (3 + 2 * Complex.I)).shift = 3 := by
    simp [HeckeCharacter.shift_normPow]
  exact ⟨by rw [ideleClass_charExponent_re_eq_shift, hshift], hshift,
    hardySobolevWeight_pos _ 1 2 1, hardySobolevWeight_le_smooth _ 1 2 1⟩

/-- Non-degenerate intended-domain witness on `ModulatedAbelianLie 2 (Multiplicative (ZMod 3))`:
verifies `charExponent`, modulus `2 ^ (1 / 2)` at norm `2`, and two-sided Hardy–Sobolev bounds. -/
theorem witness_abelianLie_two_zmodThree :
    let F := Multiplicative (ZMod 3)
    let M := ModulatedLCAGroup.abelianLie 2 F
    let s : ℂ := (1 / 2 : ℂ) + 5 * Complex.I
    let χ := modulatedAbelianLieCharacter (F := F) ![(-1 : ℤ), 2] 1 s
    let g : ModulatedAbelianLie 2 F :=
      (1, Multiplicative.ofAdd (1 : ZMod 3), Units.mk0 (2 : ℝ≥0) two_ne_zero)
    M.charExponent χ = s ∧ ‖(χ g : ℂ)‖ = (2 : ℝ) ^ (1 / 2 : ℝ) ∧
      hardySobolevWeight M 1 2 g ≤ smoothHardySobolevWeight M 1 2 g ∧
      smoothHardySobolevWeight M 1 2 g ≤ 2 * hardySobolevWeight M 1 2 g := by
  intro F M s χ g
  have hexp : M.charExponent χ = s := by
    have hcomp : χ.comp M.sectionHom = posRealCharacter s :=
      ContinuousMonoidHom.ext fun t ↦ by simp [χ, M]
    rw [ModulatedLCAGroup.charExponent, hcomp, posRealCharacterEquiv_symm_apply, toAdd_ofAdd]
  have hnorm : ‖(χ g : ℂ)‖ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [M.norm_char_eq_rpow_re χ g, hexp]; simp [M, g, s, ModulatedLCAGroup.normReal]
  exact ⟨hexp, hnorm, hardySobolevWeight_le_smooth M 1 2 g,
    smoothHardySobolevWeight_le_two_mul M 1 2 g⟩

end Witnesses

end NumberTheory.HeckeAnalytic
