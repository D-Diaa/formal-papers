module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_1_3
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_2.RestrictedProductMeasure
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Maps.Strict.Group
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.NumberTheory.NumberField.Units.Dirichlet

import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Maps.OpenQuotient
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The Idele Class Group, Norm-One Short Exact Sequence, and Finiteness Theorems

This module develops the topological-group theory and finiteness theorems for the idele class group
`C_F = IdeleClassGroup (𝓞 F) F = IdeleGroup (𝓞 F) F ⧸ IdeleGroup.principalSubgroup (𝓞 F) F` of a
number field `F`, building directly on Mathlib's `NumberField.IdeleClassGroup`, `TauCeti`'s
adelic/idelic norm theory (`TauCeti.GlobalNumberFields`), and the foundational norm and second
countability results in `PaperLib.NumberTheory.AdelicAnalysis.SecA_1_3` and
`PaperLib.NumberTheory.AdelicAnalysis.SecA_3_2.RestrictedProductMeasure`.

1. **Modulated LCA structure on `C_F`**:
   - The finite places `HeightOneSpectrum (𝓞 F)` are countable, and the infinite, finite, and full
     adele rings are second-countable topological rings (complementing the second-countability
     instances on `IdeleGroup (𝓞 F) F`, `IdeleClassGroup (𝓞 F) F`, and their norm-one subgroups).
   - The idele class norm `ideleClassNorm : IdeleClassGroup (𝓞 F) F →* ℝ≥0ˣ` (packaged as the
     continuous homomorphism `ideleClassNormHom`, together with its real-valued multiplicative
     version `ideleClassNormReal : IdeleClassGroup (𝓞 F) F →* ℝ`) is continuous, open, strict,
     surjective onto `ℝ>0`, and proper, with continuous homomorphic section
     `ideleClassNormSection F w` at every infinite place `w`, and compact preimages of compact
     subsets of `ℝ>0`.
   - In particular, `IdeleClassGroup (𝓞 F) F` carries the full modulated LCA group structure with
     compact Hausdorff norm-one kernel `IdeleClassGroup.normOne F`.
2. **Strict topological short exact sequence for the norm-one idele class group**:
   - Endowing `Fˣ` with the discrete topology (`DiscreteTopology Fˣ`), the diagonal principal-idele
     embedding `IdeleGroup.unitEmbedding (𝓞 F) F : Fˣ →* IdeleGroup (𝓞 F) F` and its corestriction
     `IdeleGroup.unitEmbeddingNormOne F : Fˣ →* IdeleGroup.normOne F` into the norm-one idele group
     `IdeleGroup.normOne F := (ideleNorm (K := F)).ker` are closed topological embeddings
     (`isClosedEmbedding_unitEmbedding`, `isClosedEmbedding_unitEmbeddingNormOne`), hence closed
     strict continuous homomorphisms, and `IdeleGroup.principalSubgroup (𝓞 F) F` is discrete in
     `IdeleGroup (𝓞 F) F`.
   - The restricted quotient projection `IdeleGroup.normOneToIdeleClassNormOne F` from
     `IdeleGroup.normOne F` to `IdeleClassGroup.normOne F` is a surjective open quotient
     homomorphism (hence strict), with kernel equal to the image of
     `IdeleGroup.unitEmbeddingNormOne F`
     (`mulExact_unitEmbeddingNormOne_normOneToIdeleClassNormOne`).
   - Consequently, the sequence `1 → Fˣ → IdeleGroup.normOne F → IdeleClassGroup.normOne F → 1`
     is topologically exact in the strict sense, and induces the canonical isomorphism of compact
     Hausdorff abelian topological groups `IdeleGroup.normOneQuotientEquiv F` between
     `IdeleGroup.normOne F ⧸ IdeleGroup.principalSubgroupNormOne F` and
     `IdeleClassGroup.normOne F`.
3. **Finiteness results on `C_F¹`, `(𝓞 F)ˣ`, and `ClassGroup (𝓞 F) ≃* Pic (𝓞 F)`**:
   - `IdeleClassGroup.normOne F` is a compact Hausdorff closed subgroup of `IdeleClassGroup (𝓞 F) F`
     (`IdeleClassGroup.isClosed_and_isCompact_normOne`).
   - Dirichlet's unit theorem: `(𝓞 F)ˣ` is finitely generated (`Monoid.FG (𝓞 F)ˣ`), its torsion
     subgroup `Units.torsion F` is finite cyclic, its maximal free subquotient
     `Additive ((𝓞 F)ˣ ⧸ Units.torsion F)` is a finitely generated free `ℤ`-module of rank
     `r₁ + r₂ - 1 = InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1`
     (`finrank_unitsModTorsion_eq_nrRealPlaces_add_nrComplexPlaces_sub_one`), and every
     homomorphism from `(𝓞 F)ˣ` to a torsion-free abelian group factors uniquely through
     `(𝓞 F)ˣ ⧸ Units.torsion F` (`unitsQuotientTorsion_universal`).
   - Class group finiteness and Picard identification: the class group `ClassGroup (𝓞 F)` of
     fractional ideals is canonically isomorphic to the Picard group `CommRing.Pic (𝓞 F)` via
     `ClassGroup.equivPic (𝓞 F)`, and both are finite (`classGroup_equivPic_and_finite`).

All results are proved under standard Lean axioms.

## Main declarations

- `TauCeti.GlobalNumberFields.instCountableHeightOneSpectrumRingOfIntegers`,
  `TauCeti.GlobalNumberFields.InfiniteAdeleRing.instSecondCountableTopology`,
  `TauCeti.GlobalNumberFields.FiniteAdeleRing.instSecondCountableTopology`,
  `TauCeti.GlobalNumberFields.AdeleRing.instSecondCountableTopology`: countability of finite places
  and second countability of the infinite, finite, and full adele rings.
- `TauCeti.GlobalNumberFields.ideleClassNormReal`,
  `TauCeti.GlobalNumberFields.ideleClassNormHom_mk`,
  `TauCeti.GlobalNumberFields.ker_ideleClassNormHom`,
  `TauCeti.GlobalNumberFields.isStrictMap_ideleClassNorm`,
  `TauCeti.GlobalNumberFields.isCompact_preimage_ideleClassNorm`,
  `TauCeti.GlobalNumberFields.isCompact_preimage_ideleClassNormReal`: the real-valued idele class
  norm, kernel and section identities, strictness, and compact-preimage properties.
- `TauCeti.GlobalNumberFields.IdeleGroup.principalSubgroupNormOne`,
  `TauCeti.GlobalNumberFields.IdeleGroup.discreteTopology_principalSubgroup`,
  `TauCeti.GlobalNumberFields.IdeleGroup.isClosedEmbedding_unitEmbedding`,
  `TauCeti.GlobalNumberFields.IdeleGroup.unitEmbeddingNormOne`,
  `TauCeti.GlobalNumberFields.IdeleGroup.isClosedEmbedding_unitEmbeddingNormOne`: discreteness and
  closed-embedding strictness of `Fˣ → IdeleGroup.normOne F`.
- `TauCeti.GlobalNumberFields.IdeleGroup.normOneToIdeleClassNormOne`,
  `TauCeti.GlobalNumberFields.IdeleGroup.mulExact_unitEmbeddingNormOne_normOneToIdeleClassNormOne`,
  `TauCeti.GlobalNumberFields.IdeleGroup.isOpenQuotientMap_normOneToIdeleClassNormOne`,
  `TauCeti.GlobalNumberFields.IdeleGroup.strictShortExact_normOne`,
  `TauCeti.GlobalNumberFields.IdeleGroup.normOneQuotientEquiv`: the strict topological short exact
  sequence `1 → Fˣ → GL₁(𝔸_F)¹ → C_F¹ → 1` and topological group isomorphism
  `GL₁(𝔸_F)¹ ⧸ Fˣ ≃ₜ* C_F¹`.
- `TauCeti.GlobalNumberFields.IdeleClassGroup.isClosed_and_isCompact_normOne`,
  `TauCeti.GlobalNumberFields.units_rank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one`,
  `TauCeti.GlobalNumberFields.finrank_unitsModTorsion_eq_nrRealPlaces_add_nrComplexPlaces_sub_one`,
  `TauCeti.GlobalNumberFields.unitsQuotientTorsion_universal`,
  `TauCeti.GlobalNumberFields.units_fg_and_maximalFreeSubquotient_rank`,
  `TauCeti.GlobalNumberFields.unitsMulEquivTorsionProdFree`,
  `TauCeti.GlobalNumberFields.classGroup_equivPic_and_finite`: the three finiteness theorems for
  `C_F¹`, `(𝓞 F)ˣ`, and `ClassGroup (𝓞 F) ≃* CommRing.Pic (𝓞 F)`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace Topology
open scoped NumberField NNReal RestrictedProduct

namespace TauCeti.GlobalNumberFields

/-! ### Second countability of adeles, ideles, and idele class groups -/

section SecondCountable

variable (F : Type*) [Field F] [NumberField F]

/-- The set of finite places `HeightOneSpectrum (𝓞 F)` of a number field is countable. -/
instance instCountableHeightOneSpectrumRingOfIntegers :
    Countable (HeightOneSpectrum (𝓞 F)) := by
  have hfin (n : ℕ) : Finite {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.absNorm = n} := by
    have hset : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ n}.Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n
    let f : {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.absNorm = n} →
        {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.absNorm ≤ n} :=
      fun v ↦ ⟨v.1, le_of_eq v.2⟩
    have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have : Finite {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.absNorm ≤ n} := hset.to_subtype
    exact Finite.of_injective f hf
  let e : HeightOneSpectrum (𝓞 F) ≃
      Σ n : ℕ, {v : HeightOneSpectrum (𝓞 F) // v.asIdeal.absNorm = n} :=
    { toFun := fun v ↦ ⟨v.asIdeal.absNorm, ⟨v, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl }
  exact Countable.of_equiv _ e.symm

/-- The infinite adele ring of a number field has a second-countable topology. -/
instance InfiniteAdeleRing.instSecondCountableTopology :
    SecondCountableTopology (InfiniteAdeleRing F) :=
  (InfiniteAdeleRing.homeomorphMixedSpace F).secondCountableTopology

/-- The finite adele ring of a number field has a second-countable topology. -/
instance FiniteAdeleRing.instSecondCountableTopology :
    SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) := by
  let _ (v : HeightOneSpectrum (𝓞 F)) : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    inferInstance
  have hAopen : ∀ v : HeightOneSpectrum (𝓞 F),
      IsOpen ((v.adicCompletionIntegers F : Set (v.adicCompletion F))) :=
    fun _ ↦ Valued.isOpen_valuationSubring _
  let U (S : Finset (HeightOneSpectrum (𝓞 F))) : Set (FiniteAdeleRing (𝓞 F) F) :=
    Set.range (RestrictedProduct.inclusion
      (fun v : HeightOneSpectrum (𝓞 F) ↦ v.adicCompletion F)
      (fun v ↦ (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
      (Filter.le_principal_iff.mpr (Filter.mem_cofinite.mpr (by
        simpa only [compl_compl] using S.finite_toSet)) :
        Filter.cofinite ≤ Filter.principal (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ))
  have hU_open (S : Finset (HeightOneSpectrum (𝓞 F))) : IsOpen (U S) :=
    (RestrictedProduct.isOpenEmbedding_inclusion_principal hAopen _).isOpen_range
  have hU_sc (S : Finset (HeightOneSpectrum (𝓞 F))) : SecondCountableTopology (U S) := by
    let hS : Filter.cofinite ≤ Filter.principal (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ :=
      Filter.le_principal_iff.mpr (Filter.mem_cofinite.mpr (by
        simpa only [compl_compl] using S.finite_toSet))
    have hemb : IsEmbedding
        (RestrictedProduct.inclusion
          (fun v : HeightOneSpectrum (𝓞 F) ↦ v.adicCompletion F)
          (fun v ↦ (v.adicCompletionIntegers F : Set (v.adicCompletion F))) hS) :=
      RestrictedProduct.isEmbedding_inclusion_principal hS
    have _ : SecondCountableTopology
        (Πʳ v : HeightOneSpectrum (𝓞 F),
          [v.adicCompletion F,
            (v.adicCompletionIntegers F : Set (v.adicCompletion F))]_[Filter.principal
              (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ]) :=
      (RestrictedProduct.isEmbedding_coe_of_principal
        (R := fun v : HeightOneSpectrum (𝓞 F) ↦ v.adicCompletion F)
        (A := fun v ↦ (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
        (S := (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ)).secondCountableTopology
    exact hemb.toHomeomorph.symm.secondCountableTopology
  have hU_cover : ⋃ S : Finset (HeightOneSpectrum (𝓞 F)), U S = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hfin : {v : HeightOneSpectrum (𝓞 F) | x v ∉ v.adicCompletionIntegers F}.Finite :=
      Filter.eventually_cofinite.mp x.2
    refine ⟨hfin.toFinset, ⟨x.1, fun v hv ↦ ?_⟩, rfl⟩
    by_contra hnot
    exact hv (hfin.mem_toFinset.mpr hnot)
  exact TopologicalSpace.secondCountableTopology_of_countable_cover hU_open hU_cover

/-- The adele ring of a number field has a second-countable topology. -/
instance AdeleRing.instSecondCountableTopology :
    SecondCountableTopology (AdeleRing (𝓞 F) F) :=
  inferInstanceAs <| SecondCountableTopology (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)

end SecondCountable

/-! ### Modulated LCA structure on the idele class group -/

section ModulatedLCA

variable (F : Type*) [Field F] [NumberField F]

/-- Evaluating `ideleClassNormHom` on the class of an idele gives its idele norm. -/
theorem ideleClassNormHom_mk (x : IdeleGroup (𝓞 F) F) :
    ideleClassNormHom F (x : IdeleClassGroup (𝓞 F) F) = ideleNorm x := by
  rw [ideleClassNormHom_apply, ideleClassNorm_mk]

/-- The kernel of `ideleClassNormHom` is `IdeleClassGroup.normOne F`. -/
@[simp]
theorem ker_ideleClassNormHom :
    ((ideleClassNormHom F : IdeleClassGroup (𝓞 F) F →* ℝ≥0ˣ)).ker = IdeleClassGroup.normOne F := by
  ext c
  rw [MonoidHom.mem_ker]
  change ideleClassNormHom F c = 1 ↔ _
  rw [ideleClassNormHom_apply, IdeleClassGroup.mem_normOne_iff]

/-- The real-valued idele class norm `|·|_F : C_F →* ℝ`, taking strictly positive values. -/
def ideleClassNormReal : IdeleClassGroup (𝓞 F) F →* ℝ :=
  NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp (ideleClassNorm (K := F)))

/-- Evaluating `ideleClassNormReal` recovers the real coercion of `ideleClassNorm`. -/
@[simp]
theorem ideleClassNormReal_apply (c : IdeleClassGroup (𝓞 F) F) :
    ideleClassNormReal F c = ((ideleClassNorm c : ℝ≥0) : ℝ) := by
  rfl

/-- The real-valued idele class norm is strictly positive everywhere. -/
theorem ideleClassNormReal_pos (c : IdeleClassGroup (𝓞 F) F) :
    0 < ideleClassNormReal F c := by
  rw [ideleClassNormReal_apply]
  exact coe_ideleClassNorm_pos c

/-- The real-valued idele class norm is continuous. -/
theorem continuous_ideleClassNormReal : Continuous (ideleClassNormReal F) :=
  (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleClassNorm)).congr
    fun c ↦ (ideleClassNormReal_apply F c).symm

/-- The image of `ideleClassNormReal` is `Set.Ioi (0 : ℝ)`. -/
theorem range_ideleClassNormReal : Set.range (ideleClassNormReal F) = Set.Ioi (0 : ℝ) := by
  ext r
  constructor
  · rintro ⟨c, rfl⟩
    exact ideleClassNormReal_pos F c
  · intro hr
    have hpos : 0 < r := Set.mem_Ioi.mp hr
    let t : ℝ≥0 := ⟨r, le_of_lt hpos⟩
    have ht0 : t ≠ 0 := fun h ↦ hpos.ne' (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := ideleClassNorm_surjective (K := F) (Units.mk0 t ht0)
    refine ⟨c, ?_⟩
    rw [ideleClassNormReal_apply, hc, Units.val_mk0]
    rfl

/-- Evaluating `ideleClassNormReal` on `ideleClassNormSection F w t` gives `(t : ℝ)`. -/
theorem ideleClassNormReal_section (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    ideleClassNormReal F (ideleClassNormSection F w t) = ((t : ℝ≥0) : ℝ) := by
  rw [ideleClassNormReal_apply, ideleClassNorm_ideleClassNormSection]

/-- The idele class norm is a strict homomorphism of topological groups. -/
theorem isStrictMap_ideleClassNorm : IsStrictMap (ideleClassNorm (K := F)) :=
  (isOpenQuotientMap_ideleClassNorm (K := F)).isOpenMap.isStrictMap continuous_ideleClassNorm

/-- Preimages of compact subsets of `ℝ>0` under the idele class norm are compact in `C_F`. -/
theorem isCompact_preimage_ideleClassNorm {K : Set ℝ≥0ˣ} (hK : IsCompact K) :
    IsCompact (ideleClassNorm (K := F) ⁻¹' K) :=
  (isProperMap_ideleClassNorm F).isCompact_preimage hK

/-- Preimages of compact subsets of `Set.Ioi (0 : ℝ)` under the real-valued idele class norm
`ideleClassNormReal` are compact in `C_F`. -/
theorem isCompact_preimage_ideleClassNormReal {K : Set ℝ} (hK : IsCompact K)
    (hpos : K ⊆ Set.Ioi (0 : ℝ)) :
    IsCompact (ideleClassNormReal F ⁻¹' K) := by
  let ι : ℝ≥0ˣ → ℝ := fun u ↦ ((u : ℝ≥0) : ℝ)
  have hK_nn : IsCompact (ι ⁻¹' K) := by
    let φ : {r : ℝ // 0 < r} → ℝ≥0ˣ := fun r ↦
      Units.mk0 ⟨r.1, le_of_lt r.2⟩ (fun h ↦ r.2.ne' (congrArg Subtype.val h))
    have hφ_cont : Continuous φ := by
      refine Units.continuous_iff.mpr ⟨continuous_subtype_val.subtype_mk _, ?_⟩
      refine continuous_induced_rng.mpr <|
        (continuous_subtype_val.inv₀ fun r : {r : ℝ // 0 < r} ↦ r.2.ne').congr fun r ↦ ?_
      change r.1⁻¹ = ((((φ r)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ)
      rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
      rfl
    let K' : Set {r : ℝ // 0 < r} := Subtype.val ⁻¹' K
    have hK'_cpt : IsCompact K' :=
      IsEmbedding.subtypeVal.isCompact_preimage_iff (by
        rw [Subtype.range_coe_subtype]
        exact hpos) |>.mpr hK
    have himg : ι ⁻¹' K = φ '' K' := by
      ext u
      constructor
      · intro hu
        have hu0 : 0 < ι u := NNReal.coe_pos.mpr u.ne_zero.bot_lt
        refine ⟨⟨ι u, hu0⟩, hu, ?_⟩
        ext
        rfl
      · rintro ⟨r, hr, rfl⟩
        exact hr
    rw [himg]
    exact hK'_cpt.image hφ_cont
  have hpre : ideleClassNormReal F ⁻¹' K = ideleClassNorm (K := F) ⁻¹' (ι ⁻¹' K) := rfl
  rw [hpre]
  exact isCompact_preimage_ideleClassNorm F hK_nn

/-- The idele class norm `ideleClassNorm` is right-inverted by `ideleClassNormSection F w` at every
infinite place `w`, exhibiting `C_F` as a modulated locally compact Hausdorff second-countable
abelian group. -/
theorem ideleClassNormHom_comp_section (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    ideleClassNormHom F (ideleClassNormSection F w t) = t := by
  rw [ideleClassNormHom_apply, ideleClassNorm_ideleClassNormSection]

end ModulatedLCA

/-! ### The norm-one idele group and strict topological short exact sequence -/

section NormOneExactSequence

variable (F : Type*) [Field F] [NumberField F]

/-- The principal idele embedding `Fˣ →* GL₁(𝔸_F)` is injective. -/
theorem IdeleGroup.unitEmbedding_injective :
    Function.Injective (IdeleGroup.unitEmbedding (𝓞 F) F) :=
  Units.map_injective (AdeleRing.algebraMap_injective (𝓞 F) F)

/-- The principal idele subgroup `Fˣ ⊂ GL₁(𝔸_F)` is discrete in the idele topology: it is the
inverse image of the discrete principal adele subgroup along the continuous inclusion
`GL₁(𝔸_F) → 𝔸_F`. -/
instance IdeleGroup.discreteTopology_principalSubgroup :
    DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 F) F) := by
  let f : IdeleGroup.principalSubgroup (𝓞 F) F → AdeleRing.principalSubgroup (𝓞 F) F :=
    fun x ↦ ⟨(x.1 : AdeleRing (𝓞 F) F), (IdeleGroup.mem_principalSubgroup_iff (𝓞 F) F x.1).mp x.2⟩
  have hf_cont : Continuous f :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Units.ext (congrArg Subtype.val h))
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hpre : f ⁻¹' {f x} = {x} :=
    Set.ext fun y ↦ ⟨fun hy ↦ hf_inj hy, fun hy ↦ by rw [Set.mem_singleton_iff.mp hy]; rfl⟩
  rw [← hpre]
  exact (isOpen_discrete {f x}).preimage hf_cont

/-- Endowing `Fˣ` with the discrete topology, the diagonal embedding `Fˣ → GL₁(𝔸_F)` is a closed
topological embedding (hence a closed strict continuous homomorphism). -/
theorem IdeleGroup.isClosedEmbedding_unitEmbedding [TopologicalSpace Fˣ] [DiscreteTopology Fˣ] :
    IsClosedEmbedding (IdeleGroup.unitEmbedding (𝓞 F) F) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
    (IdeleGroup.unitEmbedding_injective F) ?_
  intro s _
  let ι : IdeleGroup.principalSubgroup (𝓞 F) F → IdeleGroup (𝓞 F) F := Subtype.val
  have hclosed_sub : IsClosed (IdeleGroup.principalSubgroup (𝓞 F) F : Set (IdeleGroup (𝓞 F) F)) :=
    IdeleGroup.isClosed_principalSubgroup F
  have _ : DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 F) F : Set (IdeleGroup (𝓞 F) F)) :=
    IdeleGroup.discreteTopology_principalSubgroup F
  have himg : (IdeleGroup.unitEmbedding (𝓞 F) F) '' s =
      ι '' (ι ⁻¹' ((IdeleGroup.unitEmbedding (𝓞 F) F) '' s)) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, ι]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, _, hy, rfl⟩
      exact hy
  rw [himg]
  exact hclosed_sub.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)

/-- The diagonal embedding of `Fˣ` into the norm-one idele group `GL₁(𝔸_F)¹`, well-defined by the
product formula `ideleNorm_unitEmbedding`. -/
def IdeleGroup.unitEmbeddingNormOne : Fˣ →* IdeleGroup.normOne F :=
  (IdeleGroup.unitEmbedding (𝓞 F) F).codRestrict (IdeleGroup.normOne F) fun x ↦
    IdeleGroup.mem_normOne_iff F |>.mpr (ideleNorm_unitEmbedding x)

/-- The underlying idele of `unitEmbeddingNormOne F x` is `unitEmbedding (𝓞 F) F x`. -/
@[simp]
theorem IdeleGroup.coe_unitEmbeddingNormOne (x : Fˣ) :
    ((IdeleGroup.unitEmbeddingNormOne F x : IdeleGroup.normOne F) : IdeleGroup (𝓞 F) F) =
      IdeleGroup.unitEmbedding (𝓞 F) F x := by
  rfl

/-- The diagonal embedding `Fˣ →* GL₁(𝔸_F)¹` is injective. -/
theorem IdeleGroup.unitEmbeddingNormOne_injective :
    Function.Injective (IdeleGroup.unitEmbeddingNormOne F) :=
  fun _ _ h ↦ IdeleGroup.unitEmbedding_injective F (congrArg Subtype.val h)

/-- Endowing `Fˣ` with the discrete topology, the diagonal embedding `ι : Fˣ → GL₁(𝔸_F)¹` is a
closed topological embedding. -/
theorem IdeleGroup.isClosedEmbedding_unitEmbeddingNormOne
    [TopologicalSpace Fˣ] [DiscreteTopology Fˣ] :
    IsClosedEmbedding (IdeleGroup.unitEmbeddingNormOne F) :=
  IsClosedEmbedding.of_comp IsEmbedding.subtypeVal (IdeleGroup.isClosedEmbedding_unitEmbedding F)

/-- Endowing `Fˣ` with the discrete topology, `ι : Fˣ → GL₁(𝔸_F)¹` is a closed continuous
homomorphism, and in particular a strict homomorphism of topological groups. -/
theorem IdeleGroup.isClosedMap_and_isStrictMap_unitEmbeddingNormOne
    [TopologicalSpace Fˣ] [DiscreteTopology Fˣ] :
    IsClosedMap (IdeleGroup.unitEmbeddingNormOne F) ∧
      IsStrictMap (IdeleGroup.unitEmbeddingNormOne F) :=
  ⟨(IdeleGroup.isClosedEmbedding_unitEmbeddingNormOne F).isClosedMap,
    (IdeleGroup.isClosedEmbedding_unitEmbeddingNormOne F).isEmbedding.isStrictMap⟩

/-- The subgroup of principal ideles inside the norm-one idele group `GL₁(𝔸_F)¹`. -/
def IdeleGroup.principalSubgroupNormOne : Subgroup (IdeleGroup.normOne F) :=
  (IdeleGroup.unitEmbeddingNormOne F).range

/-- An element of `GL₁(𝔸_F)¹` lies in `principalSubgroupNormOne F` iff its underlying idele is
principal. -/
@[simp]
theorem IdeleGroup.mem_principalSubgroupNormOne_iff {x : IdeleGroup.normOne F} :
    x ∈ IdeleGroup.principalSubgroupNormOne F ↔
      (x : IdeleGroup (𝓞 F) F) ∈ IdeleGroup.principalSubgroup (𝓞 F) F := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩

/-- `principalSubgroupNormOne F` is a closed normal subgroup of `GL₁(𝔸_F)¹`. -/
theorem IdeleGroup.isClosed_principalSubgroupNormOne :
    IsClosed (IdeleGroup.principalSubgroupNormOne F : Set (IdeleGroup.normOne F)) := by
  have hset : (IdeleGroup.principalSubgroupNormOne F : Set (IdeleGroup.normOne F)) =
      Subtype.val ⁻¹' (IdeleGroup.principalSubgroup (𝓞 F) F : Set (IdeleGroup (𝓞 F) F)) :=
    Set.ext fun _ ↦ IdeleGroup.mem_principalSubgroupNormOne_iff F
  rw [hset]
  exact (IdeleGroup.isClosed_principalSubgroup F).preimage continuous_subtype_val

/-- The canonical continuous homomorphism `GL₁(𝔸_F)¹ →ₜ* C_F¹` obtained by restricting the quotient
projection `GL₁(𝔸_F) → C_F` to norm-one ideles. -/
def IdeleGroup.normOneToIdeleClassNormOne :
    IdeleGroup.normOne F →ₜ* IdeleClassGroup.normOne F where
  toMonoidHom :=
    ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)).comp
      (IdeleGroup.normOne F).subtype).codRestrict (IdeleClassGroup.normOne F) fun x ↦
      IdeleClassGroup.mk_mem_normOne_iff.mpr ((IdeleGroup.mem_normOne_iff F).mp x.2)
  continuous_toFun :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _

/-- Evaluating `normOneToIdeleClassNormOne` takes a norm-one idele to its idele class. -/
@[simp]
theorem IdeleGroup.coe_normOneToIdeleClassNormOne (x : IdeleGroup.normOne F) :
    ((IdeleGroup.normOneToIdeleClassNormOne F x : IdeleClassGroup.normOne F) :
      IdeleClassGroup (𝓞 F) F) = ((x : IdeleGroup (𝓞 F) F) : IdeleClassGroup (𝓞 F) F) := by
  rfl

/-- The map `GL₁(𝔸_F)¹ → C_F¹` is surjective. -/
theorem IdeleGroup.normOneToIdeleClassNormOne_surjective :
    Function.Surjective (IdeleGroup.normOneToIdeleClassNormOne F) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨⟨x, (IdeleGroup.mem_normOne_iff F).mpr (IdeleClassGroup.mk_mem_normOne_iff.mp hc)⟩,
    Subtype.ext rfl⟩

/-- The kernel of `GL₁(𝔸_F)¹ → C_F¹` is the principal subgroup `principalSubgroupNormOne F`. -/
@[simp]
theorem IdeleGroup.ker_normOneToIdeleClassNormOne :
    ((IdeleGroup.normOneToIdeleClassNormOne F :
      IdeleGroup.normOne F →* IdeleClassGroup.normOne F)).ker =
      IdeleGroup.principalSubgroupNormOne F := by
  ext x
  rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one]
  change ((x : IdeleGroup (𝓞 F) F) : IdeleClassGroup (𝓞 F) F) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, IdeleGroup.mem_principalSubgroupNormOne_iff]

/-- **Algebraic exactness of `1 → Fˣ → GL₁(𝔸_F)¹ → C_F¹ → 1`**: the image of `Fˣ →* GL₁(𝔸_F)¹`
equals the kernel of `GL₁(𝔸_F)¹ →* C_F¹`. -/
theorem IdeleGroup.mulExact_unitEmbeddingNormOne_normOneToIdeleClassNormOne :
    Function.MulExact (IdeleGroup.unitEmbeddingNormOne F)
      (IdeleGroup.normOneToIdeleClassNormOne F) :=
  MonoidHom.mulExact_iff.mpr (IdeleGroup.ker_normOneToIdeleClassNormOne F)

/-- The projection `GL₁(𝔸_F)¹ → C_F¹` is an open quotient map (and in particular a strict
homomorphism of topological groups). -/
theorem IdeleGroup.isOpenQuotientMap_normOneToIdeleClassNormOne :
    IsOpenQuotientMap (IdeleGroup.normOneToIdeleClassNormOne F) := by
  have hquot : IsQuotientMap (IdeleGroup.normOneToIdeleClassNormOne F) := by
    refine isQuotientMap_of_isOpenQuotientMap_of_isInducing
      (f := (Subtype.val : IdeleGroup.normOne F → IdeleGroup (𝓞 F) F))
      (g := (Subtype.val : IdeleClassGroup.normOne F → IdeleClassGroup (𝓞 F) F))
      (p := IdeleGroup.normOneToIdeleClassNormOne F)
      (q := (QuotientGroup.mk : IdeleGroup (𝓞 F) F → IdeleClassGroup (𝓞 F) F))
      rfl IsEmbedding.subtypeVal.isInducing (IdeleGroup.normOneToIdeleClassNormOne_surjective F)
      QuotientGroup.isOpenQuotientMap_mk IsEmbedding.subtypeVal ?_
    rintro x ⟨_, ⟨y, rfl⟩, hxy⟩
    have hx : ideleNorm x = 1 := by
      have hmk : (x : IdeleClassGroup (𝓞 F) F) = (y.1 : IdeleClassGroup (𝓞 F) F) := hxy.symm
      rw [← ideleClassNorm_mk x, hmk, ideleClassNorm_mk]
      exact (IdeleGroup.mem_normOne_iff F).mp y.2
    exact ⟨⟨x, (IdeleGroup.mem_normOne_iff F).mpr hx⟩, rfl⟩
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap hquot

/-- The projection `GL₁(𝔸_F)¹ → C_F¹` is a strict homomorphism of topological groups. -/
theorem IdeleGroup.isStrictMap_normOneToIdeleClassNormOne :
    IsStrictMap (IdeleGroup.normOneToIdeleClassNormOne F) :=
  (IdeleGroup.isOpenQuotientMap_normOneToIdeleClassNormOne F).isQuotientMap.isStrictMap

/-- **Strict topological short exactness of `1 → Fˣ → GL₁(𝔸_F)¹ → C_F¹ → 1`**:
with the discrete topology on `Fˣ`, the map `ι : Fˣ → GL₁(𝔸_F)¹` is a closed embedding (hence
injective and strict), the projection `π : GL₁(𝔸_F)¹ → C_F¹` is an open quotient map (hence
surjective and strict), and `im(ι) = ker(π)`. -/
theorem IdeleGroup.strictShortExact_normOne [TopologicalSpace Fˣ] [DiscreteTopology Fˣ] :
    IsClosedEmbedding (IdeleGroup.unitEmbeddingNormOne F) ∧
      IsStrictMap (IdeleGroup.unitEmbeddingNormOne F) ∧
      Function.MulExact (IdeleGroup.unitEmbeddingNormOne F)
        (IdeleGroup.normOneToIdeleClassNormOne F) ∧
      IsOpenQuotientMap (IdeleGroup.normOneToIdeleClassNormOne F) ∧
      IsStrictMap (IdeleGroup.normOneToIdeleClassNormOne F) :=
  ⟨IdeleGroup.isClosedEmbedding_unitEmbeddingNormOne F,
    (IdeleGroup.isClosedMap_and_isStrictMap_unitEmbeddingNormOne F).2,
    IdeleGroup.mulExact_unitEmbeddingNormOne_normOneToIdeleClassNormOne F,
    IdeleGroup.isOpenQuotientMap_normOneToIdeleClassNormOne F,
    IdeleGroup.isStrictMap_normOneToIdeleClassNormOne F⟩

/-- **Canonical topological group isomorphism `GL₁(𝔸_F)¹ ⧸ Fˣ ≃ₜ* C_F¹`**: the norm-one idele class
group `C_F¹` is isomorphic, as a compact Hausdorff locally compact abelian topological group, to the
quotient of the norm-one idele group `GL₁(𝔸_F)¹` by the discrete closed subgroup of principal
ideles. -/
def IdeleGroup.normOneQuotientEquiv :
    IdeleGroup.normOne F ⧸ IdeleGroup.principalSubgroupNormOne F ≃ₜ*
      IdeleClassGroup.normOne F :=
  ((ContinuousMulEquiv.refl _).quotientCongr
      (IdeleGroup.principalSubgroupNormOne F)
      ((IdeleGroup.normOneToIdeleClassNormOne F :
        IdeleGroup.normOne F →* IdeleClassGroup.normOne F)).ker <|
      Subgroup.ext fun x ↦ by
        rw [Subgroup.mem_map, IdeleGroup.ker_normOneToIdeleClassNormOne]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          exact ⟨x, hx, rfl⟩).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective
      (IdeleGroup.normOneToIdeleClassNormOne F :
        IdeleGroup.normOne F →* IdeleClassGroup.normOne F)
      (IdeleGroup.isStrictMap_normOneToIdeleClassNormOne F)
      (IdeleGroup.normOneToIdeleClassNormOne_surjective F)

/-- Evaluating `normOneQuotientEquiv` on the coset of a norm-one idele `x` gives its class in
`C_F¹`. -/
@[simp]
theorem IdeleGroup.normOneQuotientEquiv_mk (x : IdeleGroup.normOne F) :
    IdeleGroup.normOneQuotientEquiv F
        (x : IdeleGroup.normOne F ⧸ IdeleGroup.principalSubgroupNormOne F) =
      IdeleGroup.normOneToIdeleClassNormOne F x := by
  rw [IdeleGroup.normOneQuotientEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientCongr_mk, ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk,
    ContinuousMulEquiv.refl_apply]
  rfl

/-- The inverse of `normOneQuotientEquiv` sends the class of a norm-one idele `x` in `C_F¹` back to
its coset in `GL₁(𝔸_F)¹ ⧸ Fˣ`. -/
@[simp]
theorem IdeleGroup.normOneQuotientEquiv_symm_apply (x : IdeleGroup.normOne F) :
    (IdeleGroup.normOneQuotientEquiv F).symm (IdeleGroup.normOneToIdeleClassNormOne F x) =
      (x : IdeleGroup.normOne F ⧸ IdeleGroup.principalSubgroupNormOne F) := by
  rw [← IdeleGroup.normOneQuotientEquiv_mk F x, ContinuousMulEquiv.symm_apply_apply]

end NormOneExactSequence

/-! ### Finiteness theorems on `C_F¹`, `(𝓞 F)ˣ`, and `Cl(𝓞 F) = Pic(𝓞 F)` -/

section FinitenessTheorems

variable (F : Type*) [Field F] [NumberField F]

/-- **Compactness of the norm-one idele class group**: `C_F¹` is a closed, compact, Hausdorff
subgroup of the locally compact Hausdorff abelian group `C_F`. -/
theorem IdeleClassGroup.isClosed_and_isCompact_normOne :
    IsClosed (IdeleClassGroup.normOne F : Set (IdeleClassGroup (𝓞 F) F)) ∧
      IsCompact (IdeleClassGroup.normOne F : Set (IdeleClassGroup (𝓞 F) F)) ∧
      CompactSpace (IdeleClassGroup.normOne F) ∧
      T2Space (IdeleClassGroup.normOne F) :=
  ⟨IdeleClassGroup.isClosed_normOne F, IdeleClassGroup.isCompact_normOne F, inferInstance,
    inferInstance⟩

/-- The unit rank `NumberField.Units.rank F` equals `r₁ + r₂ - 1`, where `r₁` is the number of real
places and `r₂` is the number of complex places of `F`. -/
theorem units_rank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one :
    NumberField.Units.rank F =
      InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 := by
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

/-- In additive form avoiding natural-number subtraction, `rank F + 1 = r₁ + r₂`. -/
theorem units_rank_add_one_eq_nrRealPlaces_add_nrComplexPlaces :
    NumberField.Units.rank F + 1 =
      InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
  have hpos : 0 < Fintype.card (InfinitePlace F) := Fintype.card_pos
  rw [NumberField.Units.rank, ← InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

/-- The maximal torsion-free (hence maximal free) subquotient `Additive ((𝓞 F)ˣ ⧸ torsion F)` of
the unit group is a finitely generated free `ℤ`-module of rank `r₁ + r₂ - 1`. -/
theorem finrank_unitsModTorsion_eq_nrRealPlaces_add_nrComplexPlaces_sub_one :
    Module.finrank ℤ (Additive ((𝓞 F)ˣ ⧸ NumberField.Units.torsion F)) =
      InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 := by
  rw [NumberField.Units.finrank_modTorsion,
    units_rank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one]

end FinitenessTheorems

section UnitUniversal

variable (F : Type*) [Field F]

/-- Universal property of the maximal torsion-free quotient `(𝓞 F)ˣ ⧸ torsion F`: every
homomorphism from `(𝓞 F)ˣ` into a torsion-free abelian group `A` annihilates `Units.torsion F` and
therefore factors uniquely through `(𝓞 F)ˣ ⧸ Units.torsion F`. -/
theorem unitsQuotientTorsion_universal {A : Type*} [CommGroup A] [IsMulTorsionFree A]
    (f : (𝓞 F)ˣ →* A) :
    ∃! g : (𝓞 F)ˣ ⧸ NumberField.Units.torsion F →* A,
      g.comp (QuotientGroup.mk' (NumberField.Units.torsion F)) = f := by
  have hker : NumberField.Units.torsion F ≤ f.ker := by
    intro u hu
    rw [MonoidHom.mem_ker]
    have hfin : IsOfFinOrder u := hu
    obtain ⟨n, hn, hun⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hpow : (f u) ^ n = 1 := by rw [← map_pow, hun, map_one]
    exact (pow_eq_one_iff_left hn.ne').mp hpow
  refine ⟨QuotientGroup.lift (NumberField.Units.torsion F) f hker, ?_, ?_⟩
  · ext u
    rfl
  · intro g hg
    ext u
    exact DFunLike.congr_fun hg u

end UnitUniversal

section FinitenessTheoremsCont

variable (F : Type*) [Field F] [NumberField F]

/-- **Dirichlet's unit theorem**: the unit group `(𝓞 F)ˣ` is finitely generated (`Monoid.FG`), its
torsion subgroup is finite cyclic, and its maximal free quotient
`Additive ((𝓞 F)ˣ ⧸ Units.torsion F)` is finitely generated free of `ℤ`-rank `r₁ + r₂ - 1`. -/
theorem units_fg_and_maximalFreeSubquotient_rank :
    Monoid.FG (𝓞 F)ˣ ∧
      Finite (NumberField.Units.torsion F) ∧
      IsCyclic (NumberField.Units.torsion F) ∧
      Module.Free ℤ (Additive ((𝓞 F)ˣ ⧸ NumberField.Units.torsion F)) ∧
      Module.Finite ℤ (Additive ((𝓞 F)ˣ ⧸ NumberField.Units.torsion F)) ∧
      Module.finrank ℤ (Additive ((𝓞 F)ˣ ⧸ NumberField.Units.torsion F)) =
        InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    finrank_unitsModTorsion_eq_nrRealPlaces_add_nrComplexPlaces_sub_one F⟩

/-- Structural Dirichlet decomposition indexed explicitly by `r₁ + r₂ - 1`. -/
def unitsMulEquivTorsionProdFree :
    (𝓞 F)ˣ ≃*
      NumberField.Units.torsion F ×
        Multiplicative (Fin (InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1) →
          ℤ) :=
  (NumberField.unitsMulEquivTorsionProdMultiplicative F).trans <|
    MulEquiv.prodCongr (MulEquiv.refl _) <|
      (LinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ)
        (finCongr (units_rank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one F)))
        |>.toAddEquiv.toMultiplicative

/-- The torsion component of `unitsMulEquivTorsionProdFree` agrees with
`NumberField.unitsMulEquivTorsionProdMultiplicative`. -/
@[simp]
theorem unitsMulEquivTorsionProdFree_fst (u : (𝓞 F)ˣ) :
    (unitsMulEquivTorsionProdFree F u).1 =
      (NumberField.unitsMulEquivTorsionProdMultiplicative F u).1 := by
  rfl

/-- The Picard group `CommRing.Pic (𝓞 F)` of the ring of integers of a number field is finite. -/
instance instFinitePicRingOfIntegers : Finite (CommRing.Pic (𝓞 F)) :=
  Finite.of_equiv (ClassGroup (𝓞 F)) (ClassGroup.equivPic (𝓞 F)).toEquiv

/-- The cardinality of the Picard group `CommRing.Pic (𝓞 F)` equals the class number
`NumberField.classNumber F`. -/
theorem natCard_pic_ringOfIntegers_eq_classNumber :
    Nat.card (CommRing.Pic (𝓞 F)) = NumberField.classNumber F := by
  rw [Nat.card_congr (ClassGroup.equivPic (𝓞 F)).symm.toEquiv, Nat.card_eq_fintype_card]
  rfl

/-- **Finiteness of the ideal class group and Picard group**: the ideal class group
`ClassGroup (𝓞 F)` is canonically isomorphic to the Picard group `CommRing.Pic (𝓞 F)` via
`ClassGroup.equivPic (𝓞 F)`, and both groups are finite of cardinality
`NumberField.classNumber F`. -/
theorem classGroup_equivPic_and_finite :
    Nonempty (ClassGroup (𝓞 F) ≃* CommRing.Pic (𝓞 F)) ∧
      Finite (ClassGroup (𝓞 F)) ∧
      Finite (CommRing.Pic (𝓞 F)) ∧
      Nat.card (ClassGroup (𝓞 F)) = NumberField.classNumber F ∧
      Nat.card (CommRing.Pic (𝓞 F)) = NumberField.classNumber F :=
  ⟨⟨ClassGroup.equivPic (𝓞 F)⟩, inferInstance, inferInstance,
    by rw [Nat.card_eq_fintype_card]; rfl,
    natCard_pic_ringOfIntegers_eq_classNumber F⟩

end FinitenessTheoremsCont

end TauCeti.GlobalNumberFields
