module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.LocalField.FiniteGalois
public import TauCeti.NumberTheory.LocalField.Herbrand.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
public import TauCeti.NumberTheory.LocalField.WildInertia
public import TauCeti.NumberTheory.NumberField.ArtinSymbol
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.Topology.Algebra.Group.Profinite.Basic
public import TauCeti.Topology.Algebra.Group.Subgroup

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
import TauCeti.NumberTheory.LocalField.Frobenius
import TauCeti.NumberTheory.LocalField.Herbrand.Unramified
import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient
import TauCeti.NumberTheory.LocalField.Unramified.Factorization
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex

/-!
# Local–Global Absolute Galois Subgroups, Upper Ramification, and Frobenius Density

Profinite Galois-theoretic foundations connecting local and global absolute Galois groups of local
fields and algebraic number fields, formalized under standard Lean axioms:

1. **Embedded local decomposition, inertia, and wild inertia subgroups**: separable-closure
   transport (`NumberTheory.Galois.sepClosureInertiaSubgroup`,
   `NumberTheory.Galois.sepClosureWildInertiaSubgroup`), embedded subgroups
   `NumberTheory.Galois.localDecompositionSubgroup`, `NumberTheory.Galois.localInertiaSubgroup`,
   `NumberTheory.Galois.localWildInertiaSubgroup`, and
   `NumberTheory.Galois.archimedeanDecompositionSubgroup`, existence and `G_K`-conjugacy
   uniqueness of local embeddings, closedness, normal subgroup chains, embedding-independence of
   normal-subgroup containment, and archimedean order bounds (`∣ 2`, trivial at complex places).
2. **Absolute upper-numbering ramification filtration and infinite Herbrand theorem**:
   `NumberTheory.Galois.finiteGaloisUpperRamificationGroup`,
   `NumberTheory.Galois.absoluteUpperRamificationGroup`, and
   `NumberTheory.Galois.sepClosureUpperRamificationGroup`, closedness, normality, antitonicity,
   infinite Herbrand surjectivity onto `Gal(L/F)^u`, and boundary identifications at `-1`, `0`,
   and `u > 0`.
3. **Global Galois group with restricted ramification**:
   `NumberTheory.Galois.unramifiedOutsideNormalKernel`,
   `NumberTheory.Galois.GaloisGroupUnramifiedOutside`, `NumberTheory.Galois.mkUnramifiedOutside`,
   and universal descent into Hausdorff topological groups
   (`NumberTheory.Galois.existsUnique_comp_mkUnramifiedOutside_iff`).
4. **Geometric Frobenius lifts, geometric Artin symbols, and profinite Chebotarev density**:
   `NumberTheory.Galois.IsGeomFrobeniusLift`, `NumberTheory.Galois.IsSepGeomFrobeniusLift`,
   `NumberTheory.Galois.isGeomFrobeniusLift_of_mk_eq_geometricArtinMap_uniformizer`,
   `NumberField.geomArtinSymbol` with tower and local uniformizer compatibility, profinite
   Chebotarev topological density in `G_K` and `G_{K, S_f}`, and explicit cyclotomic separation in
   `ℚ(ζ₅)/ℚ` at `(2)`.

## Main declarations

* `NumberTheory.Galois.sepClosureInertiaSubgroup`,
  `NumberTheory.Galois.sepClosureWildInertiaSubgroup`,
  `NumberTheory.Galois.localDecompositionSubgroup`, `NumberTheory.Galois.localInertiaSubgroup`,
  `NumberTheory.Galois.localWildInertiaSubgroup`,
  `NumberTheory.Galois.archimedeanDecompositionSubgroup`.
* `NumberTheory.Galois.finiteGaloisUpperRamificationGroup`,
  `NumberTheory.Galois.absoluteUpperRamificationGroup`,
  `NumberTheory.Galois.map_restrictNormalHom_absoluteUpperRamificationGroup`,
  `NumberTheory.Galois.sepClosureUpperRamificationGroup`.
* `NumberTheory.Galois.unramifiedOutsideNormalKernel`,
  `NumberTheory.Galois.GaloisGroupUnramifiedOutside`, `NumberTheory.Galois.mkUnramifiedOutside`,
  `NumberTheory.Galois.liftUnramifiedOutside`,
  `NumberTheory.Galois.existsUnique_comp_mkUnramifiedOutside_iff`.
* `NumberTheory.Galois.IsGeomFrobeniusLift`, `NumberTheory.Galois.IsSepArithFrobeniusLift`,
  `NumberTheory.Galois.IsSepGeomFrobeniusLift`,
  `NumberTheory.Galois.isGeomFrobeniusLift_of_mk_eq_geometricArtinMap_uniformizer`,
  `NumberTheory.Galois.exists_isGeomFrobeniusLift_mk_eq_geometricArtinMap_uniformizer`,
  `NumberField.geomArtinSymbol`, `NumberTheory.Galois.arithFrobeniusElementSet`,
  `NumberTheory.Galois.geomFrobeniusElementSet`,
  `NumberTheory.Galois.dense_arithFrobeniusElementSet`,
  `NumberTheory.Galois.dense_geomFrobeniusElementSet`,
  `NumberField.artinSymbol_ne_geomArtinSymbol_cyclotomic_five_two`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField IntermediateField ValuativeRel TauCeti.LocalFieldsRamification
open scoped NumberField Pointwise AdicCompletionExtension

namespace NumberTheory.Galois

open TauCeti TauCeti.ClassFieldTheory

/-! ### 1. Embedded local decomposition, inertia, and wild inertia subgroups -/

section GeneralSeparableClosureEmbeddings
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem t2Space_absoluteGaloisGroup (E : Type*) [Field E] :
    T2Space (AbsoluteGaloisGroup E) := krullTopology_t2

/-- Every field extension `L/K` admits a `K`-embedding of separable closures. -/
theorem nonempty_separableClosure_algHom :
    Nonempty (SeparableClosure K →ₐ[K] SeparableClosure L) := ⟨IsSepClosed.lift⟩

/-- Any two `K`-embeddings `τ, τ' : SeparableClosure K →ₐ[K] SeparableClosure L` differ by
precomposition with a unique `σ ∈ AbsoluteGaloisGroup K`: `τ' = τ ∘ σ`. -/
theorem existsUnique_comp_separableClosure_eq
    (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L) :
    ∃! σ : AbsoluteGaloisGroup K,
      τ' = τ.comp (σ : SeparableClosure K →ₐ[K] SeparableClosure K) := by
  obtain ⟨σ, hσ⟩ := τ.exists_comp_eq_of_normal τ'
  refine ⟨σ, hσ.symm, fun σ' hσ' ↦ AlgEquiv.ext fun x ↦ τ.injective ?_⟩
  exact (AlgHom.congr_fun hσ'.symm x).trans (AlgHom.congr_fun hσ x).symm

/-- Mapping a subgroup along `absoluteGaloisGroupMap (τ.comp σ.toAlgHom)` conjugates by `σ⁻¹`. -/
theorem map_absoluteGaloisGroupMap_comp (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (σ : AbsoluteGaloisGroup K) (S : Subgroup (AbsoluteGaloisGroup L)) :
    S.map (absoluteGaloisGroupMap (τ.comp (σ : SeparableClosure K →ₐ[K] SeparableClosure K)) :
        AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K) =
      (S.map (absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K)).map
          (MulAut.conj σ⁻¹).toMonoidHom := by
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  exact ⟨fun ⟨g, hg, h⟩ ↦ ⟨_, ⟨g, hg, rfl⟩, (absoluteGaloisGroupMap_comp τ σ g).symm.trans h⟩,
    fun ⟨_, ⟨g, hg, rfl⟩, h⟩ ↦ ⟨g, hg, (absoluteGaloisGroupMap_comp τ σ g).trans h⟩⟩

private theorem map_conj_le_of_normal {G : Type*} [Group G] {H N : Subgroup G} [N.Normal]
    (h : H ≤ N) (g : G) : H.map (MulAut.conj g).toMonoidHom ≤ N := by
  rintro _ ⟨x, hx, rfl⟩; exact (inferInstance : N.Normal).conj_mem x (h hx) g

private theorem map_absoluteGaloisGroupMap_le_normal_iff
    (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L)
    (S : Subgroup (AbsoluteGaloisGroup L)) (N : Subgroup (AbsoluteGaloisGroup K)) [N.Normal] :
    S.map (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K) ≤ N ↔
      S.map (absoluteGaloisGroupMap τ' :
        AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K) ≤ N :=
  ⟨fun h ↦ let ⟨σ, hσ, _⟩ := existsUnique_comp_separableClosure_eq τ τ'
    hσ ▸ (map_absoluteGaloisGroupMap_comp τ σ S).symm ▸ map_conj_le_of_normal h σ⁻¹,
   fun h ↦ let ⟨σ, hσ, _⟩ := existsUnique_comp_separableClosure_eq τ' τ
    hσ ▸ (map_absoluteGaloisGroupMap_comp τ' σ S).symm ▸ map_conj_le_of_normal h σ⁻¹⟩

private theorem normal_subgroupOf_map_of_normal {G H : Type*} [Group G] [Group H] (f : G →* H)
    (N M : Subgroup G) [N.Normal] : ((N.map f).subgroupOf (M.map f)).Normal where
  conj_mem x hx := fun ⟨_, ⟨m, _, rfl⟩⟩ ↦ by
    obtain ⟨n, hn, hfx⟩ : x.1 ∈ N.map f := hx
    refine Subgroup.mem_subgroupOf.mpr ⟨m * n * m⁻¹, (inferInstance : N.Normal).conj_mem n hn m, ?_⟩
    change f (m * n * m⁻¹) = f m * x.1 * (f m)⁻¹; rw [map_mul, map_mul, map_inv, hfx]

private theorem normal_subgroupOf_range_of_normal {G H : Type*} [Group G] [Group H] (f : G →* H)
    (N : Subgroup G) [N.Normal] : ((N.map f).subgroupOf f.range).Normal where
  conj_mem x hx := fun ⟨_, ⟨m, rfl⟩⟩ ↦ by
    obtain ⟨n, hn, hfx⟩ : x.1 ∈ N.map f := hx
    refine Subgroup.mem_subgroupOf.mpr ⟨m * n * m⁻¹, (inferInstance : N.Normal).conj_mem n hn m, ?_⟩
    change f (m * n * m⁻¹) = f m * x.1 * (f m)⁻¹; rw [map_mul, map_mul, map_inv, hfx]
end GeneralSeparableClosureEmbeddings

section LocalSeparableClosureSubgroups
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The inertia subgroup inside `AbsoluteGaloisGroup F = Gal(SeparableClosure F / F)`. -/
def sepClosureInertiaSubgroup : Subgroup (AbsoluteGaloisGroup F) :=
  (inertiaSubgroup F).map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom

/-- Definitional expansion of `sepClosureInertiaSubgroup`. -/
theorem sepClosureInertiaSubgroup_def :
    sepClosureInertiaSubgroup F =
      (inertiaSubgroup F).map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom := (rfl)

/-- Membership in `sepClosureInertiaSubgroup F` via `absoluteGaloisGroupRestrictEquiv F`. -/
@[simp, grind =] theorem mem_sepClosureInertiaSubgroup_iff {g : AbsoluteGaloisGroup F} :
    g ∈ sepClosureInertiaSubgroup F ↔
      (absoluteGaloisGroupRestrictEquiv F).symm g ∈ inertiaSubgroup F :=
  ⟨by rintro ⟨σ, hσ, rfl⟩; simpa using hσ,
    fun h ↦ ⟨_, h, (absoluteGaloisGroupRestrictEquiv F).apply_symm_apply g⟩⟩

/-- `sepClosureInertiaSubgroup F` is the fixing subgroup of `maximalUnramifiedExtension`. -/
theorem sepClosureInertiaSubgroup_eq_fixingSubgroup :
    sepClosureInertiaSubgroup F =
      (maximalUnramifiedExtension F (SeparableClosure F)).fixingSubgroup :=
  map_inertiaSubgroup_absoluteGaloisGroupRestrictEquiv F

/-- `sepClosureInertiaSubgroup F` is closed in `AbsoluteGaloisGroup F`. -/
instance isClosed_sepClosureInertiaSubgroup :
    IsClosed (sepClosureInertiaSubgroup F : Set (AbsoluteGaloisGroup F)) := by
  rw [sepClosureInertiaSubgroup_def, Subgroup.coe_map]
  exact (absoluteGaloisGroupRestrictEquiv F).toHomeomorph.isClosedMap _ (isClosed_inertiaSubgroup F)

/-- `sepClosureInertiaSubgroup F` is a normal subgroup of `AbsoluteGaloisGroup F`. -/
instance instNormalSepClosureInertiaSubgroup : (sepClosureInertiaSubgroup F).Normal := by
  rw [sepClosureInertiaSubgroup_eq_fixingSubgroup]; infer_instance

/-- The wild inertia subgroup inside `AbsoluteGaloisGroup F = Gal(SeparableClosure F / F)`. -/
def sepClosureWildInertiaSubgroup : Subgroup (AbsoluteGaloisGroup F) :=
  (wildInertiaSubgroup F).map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Definitional expansion of `sepClosureWildInertiaSubgroup`. -/
theorem sepClosureWildInertiaSubgroup_def :
    sepClosureWildInertiaSubgroup F =
      (wildInertiaSubgroup F).map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom := (rfl)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Membership in `sepClosureWildInertiaSubgroup F` via `absoluteGaloisGroupRestrictEquiv F`. -/
@[simp, grind =] theorem mem_sepClosureWildInertiaSubgroup_iff {g : AbsoluteGaloisGroup F} :
    g ∈ sepClosureWildInertiaSubgroup F ↔
      (absoluteGaloisGroupRestrictEquiv F).symm g ∈ wildInertiaSubgroup F :=
  ⟨by rintro ⟨σ, hσ, rfl⟩; simpa using hσ,
    fun h ↦ ⟨_, h, (absoluteGaloisGroupRestrictEquiv F).apply_symm_apply g⟩⟩

/-- `sepClosureWildInertiaSubgroup F` is closed in `AbsoluteGaloisGroup F`. -/
instance isClosed_sepClosureWildInertiaSubgroup :
    IsClosed (sepClosureWildInertiaSubgroup F : Set (AbsoluteGaloisGroup F)) := by
  rw [sepClosureWildInertiaSubgroup_def, Subgroup.coe_map]
  exact (absoluteGaloisGroupRestrictEquiv F).toHomeomorph.isClosedMap _
    (isClosed_wildInertiaSubgroup F)

/-- `sepClosureWildInertiaSubgroup F` is a normal subgroup of `AbsoluteGaloisGroup F`. -/
instance instNormalSepClosureWildInertiaSubgroup : (sepClosureWildInertiaSubgroup F).Normal :=
  Subgroup.Normal.map inferInstance _ (absoluteGaloisGroupRestrictEquiv F).surjective

/-- Wild inertia is contained in inertia inside `AbsoluteGaloisGroup F`. -/
theorem sepClosureWildInertiaSubgroup_le_sepClosureInertiaSubgroup :
    sepClosureWildInertiaSubgroup F ≤ sepClosureInertiaSubgroup F :=
  Subgroup.map_mono (wildInertiaSubgroup_le_inertiaSubgroup F)
end LocalSeparableClosureSubgroups

section GlobalEmbeddedFinitePlaces
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
  (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- Every finite place `v` of `K` admits a `K`-embedding of separable closures. -/
theorem exists_localSeparableClosureEmbedding :
    Nonempty (SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :=
  nonempty_separableClosure_algHom

/-- The embedded local decomposition subgroup `D_τ(v) ≤ AbsoluteGaloisGroup K` at `v`. -/
def localDecompositionSubgroup : Subgroup (AbsoluteGaloisGroup K) :=
  (absoluteGaloisGroupMap τ :
    AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K).range

/-- Definitional expansion of `localDecompositionSubgroup`. -/
theorem localDecompositionSubgroup_def :
    localDecompositionSubgroup v τ =
      (absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K).range := (rfl)

/-- The embedded local inertia subgroup `I_τ(v) ≤ AbsoluteGaloisGroup K` at `v`. -/
def localInertiaSubgroup : Subgroup (AbsoluteGaloisGroup K) :=
  (sepClosureInertiaSubgroup (v.adicCompletion K)).map
    (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K)

/-- Definitional expansion of `localInertiaSubgroup`. -/
theorem localInertiaSubgroup_def :
    localInertiaSubgroup v τ =
      (sepClosureInertiaSubgroup (v.adicCompletion K)).map
        (absoluteGaloisGroupMap τ :
          AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K) := (rfl)

/-- The embedded local wild inertia subgroup `P_τ(v) ≤ AbsoluteGaloisGroup K` at `v`. -/
def localWildInertiaSubgroup : Subgroup (AbsoluteGaloisGroup K) :=
  (sepClosureWildInertiaSubgroup (v.adicCompletion K)).map
    (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K)

/-- Definitional expansion of `localWildInertiaSubgroup`. -/
theorem localWildInertiaSubgroup_def :
    localWildInertiaSubgroup v τ =
      (sepClosureWildInertiaSubgroup (v.adicCompletion K)).map
        (absoluteGaloisGroupMap τ :
          AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K) := (rfl)

variable {v τ} in
/-- Membership in `localDecompositionSubgroup v τ`. -/
@[simp, grind =] theorem mem_localDecompositionSubgroup_iff {g : AbsoluteGaloisGroup K} :
    g ∈ localDecompositionSubgroup v τ ↔
      ∃ h : AbsoluteGaloisGroup (v.adicCompletion K), absoluteGaloisGroupMap τ h = g := Iff.rfl

variable {v τ} in
/-- Membership in `localInertiaSubgroup v τ`. -/
@[simp, grind =] theorem mem_localInertiaSubgroup_iff {g : AbsoluteGaloisGroup K} :
    g ∈ localInertiaSubgroup v τ ↔
      ∃ h ∈ sepClosureInertiaSubgroup (v.adicCompletion K),
        absoluteGaloisGroupMap τ h = g := Iff.rfl

variable {v τ} in
/-- Membership in `localWildInertiaSubgroup v τ`. -/
@[simp, grind =] theorem mem_localWildInertiaSubgroup_iff {g : AbsoluteGaloisGroup K} :
    g ∈ localWildInertiaSubgroup v τ ↔
      ∃ h ∈ sepClosureWildInertiaSubgroup (v.adicCompletion K),
        absoluteGaloisGroupMap τ h = g := Iff.rfl

/-- `localDecompositionSubgroup v τ` is closed in `AbsoluteGaloisGroup K`. -/
instance isClosed_localDecompositionSubgroup :
    IsClosed (localDecompositionSubgroup v τ : Set (AbsoluteGaloisGroup K)) := by
  have := t2Space_absoluteGaloisGroup K
  exact MonoidHom.isClosed_range_of_continuous (absoluteGaloisGroupMap τ).continuous

/-- `localInertiaSubgroup v τ` is closed in `AbsoluteGaloisGroup K`. -/
instance isClosed_localInertiaSubgroup :
    IsClosed (localInertiaSubgroup v τ : Set (AbsoluteGaloisGroup K)) := by
  have := t2Space_absoluteGaloisGroup K
  exact Subgroup.isClosed_map (isClosed_sepClosureInertiaSubgroup (v.adicCompletion K)).isCompact _
    (absoluteGaloisGroupMap τ).continuous

/-- `localWildInertiaSubgroup v τ` is closed in `AbsoluteGaloisGroup K`. -/
instance isClosed_localWildInertiaSubgroup :
    IsClosed (localWildInertiaSubgroup v τ : Set (AbsoluteGaloisGroup K)) := by
  have := t2Space_absoluteGaloisGroup K
  exact Subgroup.isClosed_map
    (isClosed_sepClosureWildInertiaSubgroup (v.adicCompletion K)).isCompact _
    (absoluteGaloisGroupMap τ).continuous

/-- `localWildInertiaSubgroup v τ ≤ localInertiaSubgroup v τ`. -/
theorem localWildInertiaSubgroup_le_localInertiaSubgroup :
    localWildInertiaSubgroup v τ ≤ localInertiaSubgroup v τ :=
  Subgroup.map_mono (sepClosureWildInertiaSubgroup_le_sepClosureInertiaSubgroup _)

/-- `localInertiaSubgroup v τ ≤ localDecompositionSubgroup v τ`. -/
theorem localInertiaSubgroup_le_localDecompositionSubgroup :
    localInertiaSubgroup v τ ≤ localDecompositionSubgroup v τ := by
  rintro _ ⟨g, _, rfl⟩; exact ⟨g, rfl⟩

/-- `localWildInertiaSubgroup v τ ≤ localDecompositionSubgroup v τ`. -/
theorem localWildInertiaSubgroup_le_localDecompositionSubgroup :
    localWildInertiaSubgroup v τ ≤ localDecompositionSubgroup v τ :=
  (localWildInertiaSubgroup_le_localInertiaSubgroup v τ).trans
    (localInertiaSubgroup_le_localDecompositionSubgroup v τ)

/-- `localInertiaSubgroup v τ` is normal inside `localDecompositionSubgroup v τ`. -/
instance instNormalLocalInertiaSubgroupOfDecomposition :
    ((localInertiaSubgroup v τ).subgroupOf (localDecompositionSubgroup v τ)).Normal :=
  normal_subgroupOf_range_of_normal _ _

/-- `localWildInertiaSubgroup v τ` is normal inside `localInertiaSubgroup v τ`. -/
instance instNormalLocalWildInertiaSubgroupOfInertia :
    ((localWildInertiaSubgroup v τ).subgroupOf (localInertiaSubgroup v τ)).Normal :=
  normal_subgroupOf_map_of_normal _ _ _

/-- `localWildInertiaSubgroup v τ` is normal inside `localDecompositionSubgroup v τ`. -/
instance instNormalLocalWildInertiaSubgroupOfDecomposition :
    ((localWildInertiaSubgroup v τ).subgroupOf (localDecompositionSubgroup v τ)).Normal :=
  normal_subgroupOf_range_of_normal _ _

/-- Changing `τ' = τ ∘ σ` conjugates `localDecompositionSubgroup` by `σ⁻¹`. -/
theorem localDecompositionSubgroup_conj_of_comp
    (τ' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {σ : AbsoluteGaloisGroup K}
    (hσ : τ' = τ.comp (σ : SeparableClosure K →ₐ[K] SeparableClosure K)) :
    localDecompositionSubgroup v τ' =
      (localDecompositionSubgroup v τ).map (MulAut.conj σ⁻¹).toMonoidHom := by
  subst hσ; simp only [localDecompositionSubgroup_def, MonoidHom.range_eq_map]
  exact map_absoluteGaloisGroupMap_comp τ σ ⊤

/-- Changing `τ' = τ ∘ σ` conjugates `localInertiaSubgroup` by `σ⁻¹`. -/
theorem localInertiaSubgroup_conj_of_comp
    (τ' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {σ : AbsoluteGaloisGroup K}
    (hσ : τ' = τ.comp (σ : SeparableClosure K →ₐ[K] SeparableClosure K)) :
    localInertiaSubgroup v τ' =
      (localInertiaSubgroup v τ).map (MulAut.conj σ⁻¹).toMonoidHom := by
  subst hσ; exact map_absoluteGaloisGroupMap_comp τ σ _

/-- Changing `τ' = τ ∘ σ` conjugates `localWildInertiaSubgroup` by `σ⁻¹`. -/
theorem localWildInertiaSubgroup_conj_of_comp
    (τ' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {σ : AbsoluteGaloisGroup K}
    (hσ : τ' = τ.comp (σ : SeparableClosure K →ₐ[K] SeparableClosure K)) :
    localWildInertiaSubgroup v τ' =
      (localWildInertiaSubgroup v τ).map (MulAut.conj σ⁻¹).toMonoidHom := by
  subst hσ; exact map_absoluteGaloisGroupMap_comp τ σ _

/-- Containment of `localDecompositionSubgroup v τ` in `N ◁ G_K` is independent of `τ`. -/
theorem localDecompositionSubgroup_le_normal_iff
    (τ' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (N : Subgroup (AbsoluteGaloisGroup K)) [N.Normal] :
    localDecompositionSubgroup v τ ≤ N ↔ localDecompositionSubgroup v τ' ≤ N := by
  simp only [localDecompositionSubgroup_def, MonoidHom.range_eq_map]
  exact map_absoluteGaloisGroupMap_le_normal_iff τ τ' ⊤ N

/-- Containment of `localInertiaSubgroup v τ` in `N ◁ G_K` is independent of `τ`. -/
theorem localInertiaSubgroup_le_normal_iff
    (τ' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (N : Subgroup (AbsoluteGaloisGroup K)) [N.Normal] :
    localInertiaSubgroup v τ ≤ N ↔ localInertiaSubgroup v τ' ≤ N :=
  map_absoluteGaloisGroupMap_le_normal_iff τ τ' _ N

/-- Containment of `localWildInertiaSubgroup v τ` in `N ◁ G_K` is independent of `τ`. -/
theorem localWildInertiaSubgroup_le_normal_iff
    (τ' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (N : Subgroup (AbsoluteGaloisGroup K)) [N.Normal] :
    localWildInertiaSubgroup v τ ≤ N ↔ localWildInertiaSubgroup v τ' ≤ N :=
  map_absoluteGaloisGroupMap_le_normal_iff τ τ' _ N

/-- Existential vs universal equivalence for `localInertiaSubgroup v τ ≤ N` when `N ◁ G_K`. -/
theorem exists_localInertiaSubgroup_le_normal_iff_forall
    (N : Subgroup (AbsoluteGaloisGroup K)) [N.Normal] :
    (∃ τ, localInertiaSubgroup v τ ≤ N) ↔ ∀ τ, localInertiaSubgroup v τ ≤ N :=
  ⟨fun ⟨τ₀, hτ₀⟩ τ ↦ (localInertiaSubgroup_le_normal_iff v τ₀ τ N).mp hτ₀,
    fun h ↦ let ⟨τ₀⟩ := exists_localSeparableClosureEmbedding (K := K) v; ⟨τ₀, h τ₀⟩⟩
end GlobalEmbeddedFinitePlaces

section ArchimedeanEmbeddedPlaces
variable {K : Type*} [Field K] (w : InfinitePlace K)
  (τ_w : SeparableClosure K →ₐ[K] SeparableClosure w.Completion)

/-- Every archimedean place `w` of `K` admits a `K`-embedding of separable closures. -/
theorem exists_archimedeanSeparableClosureEmbedding :
    Nonempty (SeparableClosure K →ₐ[K] SeparableClosure w.Completion) :=
  nonempty_separableClosure_algHom

/-- The embedded archimedean decomposition subgroup `D_{τ_w}(w) ≤ AbsoluteGaloisGroup K`. -/
def archimedeanDecompositionSubgroup : Subgroup (AbsoluteGaloisGroup K) :=
  (absoluteGaloisGroupMap τ_w :
    AbsoluteGaloisGroup w.Completion →* AbsoluteGaloisGroup K).range

/-- Definitional expansion of `archimedeanDecompositionSubgroup`. -/
theorem archimedeanDecompositionSubgroup_def :
    archimedeanDecompositionSubgroup w τ_w =
      (absoluteGaloisGroupMap τ_w :
        AbsoluteGaloisGroup w.Completion →* AbsoluteGaloisGroup K).range := (rfl)

variable {w τ_w} in
/-- Membership in `archimedeanDecompositionSubgroup w τ_w`. -/
@[simp, grind =] theorem mem_archimedeanDecompositionSubgroup_iff {g : AbsoluteGaloisGroup K} :
    g ∈ archimedeanDecompositionSubgroup w τ_w ↔
      ∃ h : AbsoluteGaloisGroup w.Completion, absoluteGaloisGroupMap τ_w h = g := Iff.rfl

/-- `archimedeanDecompositionSubgroup w τ_w` is closed in `AbsoluteGaloisGroup K`. -/
instance isClosed_archimedeanDecompositionSubgroup :
    IsClosed (archimedeanDecompositionSubgroup w τ_w : Set (AbsoluteGaloisGroup K)) := by
  have := t2Space_absoluteGaloisGroup K
  exact MonoidHom.isClosed_range_of_continuous (absoluteGaloisGroupMap τ_w).continuous

/-- Changing `τ_w' = τ_w ∘ σ` conjugates `archimedeanDecompositionSubgroup` by `σ⁻¹`. -/
theorem archimedeanDecompositionSubgroup_conj_of_comp
    (τ_w' : SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
    {σ : AbsoluteGaloisGroup K}
    (hσ : τ_w' = τ_w.comp (σ : SeparableClosure K →ₐ[K] SeparableClosure K)) :
    archimedeanDecompositionSubgroup w τ_w' =
      (archimedeanDecompositionSubgroup w τ_w).map (MulAut.conj σ⁻¹).toMonoidHom := by
  subst hσ; simp only [archimedeanDecompositionSubgroup_def, MonoidHom.range_eq_map]
  exact map_absoluteGaloisGroupMap_comp τ_w σ ⊤

variable {w} in
/-- At a complex archimedean place `w`, `AbsoluteGaloisGroup w.Completion` is trivial. -/
theorem subsingleton_absoluteGaloisGroup_of_isComplex (hw : w.IsComplex) :
    Subsingleton (AbsoluteGaloisGroup w.Completion) := by
  let e : AbsoluteGaloisGroup w.Completion ≃* AbsoluteGaloisGroup ℂ :=
    (absoluteGaloisGroupRestrictEquiv w.Completion).symm.toMulEquiv.trans <|
      (absoluteGaloisGroupMapEquiv
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)).symm.toMulEquiv.trans
        (absoluteGaloisGroupRestrictEquiv ℂ).toMulEquiv
  exact e.toEquiv.subsingleton

variable {w} in
/-- At a complex archimedean place `w`, `archimedeanDecompositionSubgroup w τ_w = ⊥`. -/
theorem archimedeanDecompositionSubgroup_eq_bot_of_isComplex (hw : w.IsComplex) :
    archimedeanDecompositionSubgroup w τ_w = ⊥ := by
  have := subsingleton_absoluteGaloisGroup_of_isComplex hw
  rw [eq_bot_iff]; rintro _ ⟨g, rfl⟩; rw [Subsingleton.elim g 1, map_one]; exact one_mem ⊥

variable {w} in
/-- At a real archimedean place `w`, `AbsoluteGaloisGroup w.Completion` has cardinality `2`. -/
theorem natCard_absoluteGaloisGroup_of_isReal (hw : w.IsReal) :
    Nat.card (AbsoluteGaloisGroup w.Completion) = 2 := by
  have hAlg : Algebra.IsAlgebraic ℝ ℂ := Algebra.IsAlgebraic.of_finite ℝ ℂ
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, hAlg⟩
  have : Normal ℝ ℂ := { toIsAlgebraic := hAlg, splits' := fun _ ↦ IsAlgClosed.splits _ }
  have : IsGalois ℝ ℂ := ⟨⟩
  let e : AbsoluteGaloisGroup w.Completion ≃* (ℂ ≃ₐ[ℝ] ℂ) :=
    (absoluteGaloisGroupRestrictEquiv w.Completion).symm.toMulEquiv.trans <|
      (absoluteGaloisGroupMapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal hw)).symm.toMulEquiv.trans
        (AlgEquiv.autCongr (IsAlgClosure.equiv ℝ (AlgebraicClosure ℝ) ℂ))
  rw [Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank, Complex.finrank_real_complex]

/-- At every archimedean place `w`, `Nat.card (archimedeanDecompositionSubgroup w τ_w) ∣ 2`. -/
theorem natCard_archimedeanDecompositionSubgroup_dvd_two :
    Nat.card (archimedeanDecompositionSubgroup w τ_w) ∣ 2 := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · let f : AbsoluteGaloisGroup w.Completion →* AbsoluteGaloisGroup K :=
      (absoluteGaloisGroupMap τ_w).toMonoidHom
    have : Finite (AbsoluteGaloisGroup w.Completion) :=
      Nat.finite_of_card_ne_zero (by rw [natCard_absoluteGaloisGroup_of_isReal hw]; decide)
    have hcard : Nat.card (archimedeanDecompositionSubgroup w τ_w) = f.ker.index :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).symm.toEquiv
    rw [hcard, ← natCard_absoluteGaloisGroup_of_isReal hw]
    exact Subgroup.index_dvd_card f.ker
  · rw [archimedeanDecompositionSubgroup_eq_bot_of_isComplex τ_w hw, Subgroup.card_bot]
    exact one_dvd 2
end ArchimedeanEmbeddedPlaces

/-! ### 2. Absolute upper-numbering ramification filtration and infinite Herbrand theorem -/

section AbsoluteUpperRamification
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Restriction `Field.absoluteGaloisGroup F →* (E ≃ₐ[F] E)` using the derived group structure of
`Field.absoluteGaloisGroup F`. -/
def restrictNormalAbsHom (E : IntermediateField F (AlgebraicClosure F)) [Normal F E] :
    Field.absoluteGaloisGroup F →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Evaluating `restrictNormalAbsHom F E` gives `AlgEquiv.restrictNormalHom E`. -/
@[simp] theorem restrictNormalAbsHom_apply (E : IntermediateField F (AlgebraicClosure F))
    [Normal F E] (σ : Field.absoluteGaloisGroup F) :
    restrictNormalAbsHom F E σ = AlgEquiv.restrictNormalHom E σ := (rfl)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `restrictNormalAbsHom F E` is continuous in the Krull topology. -/
theorem continuous_restrictNormalAbsHom (E : IntermediateField F (AlgebraicClosure F))
    [Normal F E] : Continuous (restrictNormalAbsHom F E) :=
  InfiniteGalois.restrictNormalHom_continuous E

/-- The `u`-th upper ramification group of a finite Galois subextension `E` of
`AlgebraicClosure F`, equipped with its canonical spectral-norm local-field structure. -/
def finiteGaloisUpperRamificationGroup
    (E : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (u : RamificationIndexDomain) :
    Subgroup (E.toIntermediateField ≃ₐ[F] E.toIntermediateField) := by
  let _ := algebraicExtensionValuativeRel F E.toIntermediateField
  let _ := algebraicExtensionNormedFieldTopology F E.toIntermediateField
  have := algebraicExtension_valuativeExtension F E.toIntermediateField
  have := finiteExtension_isNonarchimedeanLocalField F E.toIntermediateField
  exact upperRamificationGroup F E.toIntermediateField u

/-- Agreement of `finiteGaloisUpperRamificationGroup` with `upperRamificationGroup` for any
compatible local-field structure on `E`. -/
@[simp] theorem finiteGaloisUpperRamificationGroup_eq
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E]
    [vE : ValuativeRel E] [tE : TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension F E] (u : RamificationIndexDomain) :
    finiteGaloisUpperRamificationGroup F ⟨E⟩ u = upperRamificationGroup F E u := by
  have hv : algebraicExtensionValuativeRel F E = vE := algebraicExtensionValuativeRel_eq F E
  have ht : algebraicExtensionNormedFieldTopology F E = tE :=
    algebraicExtensionNormedFieldTopology_eq F E
  unfold finiteGaloisUpperRamificationGroup; subst hv ht; rfl

/-- `finiteGaloisUpperRamificationGroup F E u` is a normal subgroup of `Gal(E/F)`. -/
instance instNormalFiniteGaloisUpperRamificationGroup
    (E : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (u : RamificationIndexDomain) :
    (finiteGaloisUpperRamificationGroup F E u).Normal := by
  let _ := algebraicExtensionValuativeRel F E.toIntermediateField
  let _ := algebraicExtensionNormedFieldTopology F E.toIntermediateField
  have := algebraicExtension_valuativeExtension F E.toIntermediateField
  have := finiteExtension_isNonarchimedeanLocalField F E.toIntermediateField
  rw [finiteGaloisUpperRamificationGroup_eq F E.toIntermediateField u]; infer_instance

/-- The absolute upper-numbering ramification subgroup `G_F^u ≤ Field.absoluteGaloisGroup F`. -/
def absoluteUpperRamificationGroup (u : RamificationIndexDomain) :
    Subgroup (Field.absoluteGaloisGroup F) :=
  ⨅ E : FiniteGaloisIntermediateField F (AlgebraicClosure F),
    (finiteGaloisUpperRamificationGroup F E u).comap
      (restrictNormalAbsHom F E.toIntermediateField)

/-- Definitional expansion of `absoluteUpperRamificationGroup`. -/
theorem absoluteUpperRamificationGroup_def (u : RamificationIndexDomain) :
    absoluteUpperRamificationGroup F u =
      ⨅ E : FiniteGaloisIntermediateField F (AlgebraicClosure F),
        (finiteGaloisUpperRamificationGroup F E u).comap
          (restrictNormalAbsHom F E.toIntermediateField) := (rfl)

/-- Membership in `absoluteUpperRamificationGroup F u` across `FiniteGaloisIntermediateField`. -/
@[simp, grind =] theorem mem_absoluteUpperRamificationGroup_iff {u : RamificationIndexDomain}
    {σ : Field.absoluteGaloisGroup F} :
    σ ∈ absoluteUpperRamificationGroup F u ↔
      ∀ E : FiniteGaloisIntermediateField F (AlgebraicClosure F),
        restrictNormalAbsHom F E.toIntermediateField σ ∈
          finiteGaloisUpperRamificationGroup F E u := Subgroup.mem_iInf

/-- Membership in `absoluteUpperRamificationGroup F u` quantified over all finite Galois
intermediate fields carrying any compatible local-field structure. -/
theorem mem_absoluteUpperRamificationGroup_iff_forall_intermediateField
    {u : RamificationIndexDomain} {σ : Field.absoluteGaloisGroup F} :
    σ ∈ absoluteUpperRamificationGroup F u ↔
      ∀ (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E]
        [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
        [ValuativeExtension F E],
        restrictNormalAbsHom F E σ ∈ upperRamificationGroup F E u := by
  rw [mem_absoluteUpperRamificationGroup_iff]
  refine ⟨fun h E _ _ _ _ _ _ ↦ ?_, fun h E ↦ ?_⟩
  · simpa only [finiteGaloisUpperRamificationGroup_eq] using h ⟨E⟩
  · let _ := algebraicExtensionValuativeRel F E.toIntermediateField
    let _ := algebraicExtensionNormedFieldTopology F E.toIntermediateField
    have := algebraicExtension_valuativeExtension F E.toIntermediateField
    have := finiteExtension_isNonarchimedeanLocalField F E.toIntermediateField
    rw [finiteGaloisUpperRamificationGroup_eq F E.toIntermediateField u]
    exact h E.toIntermediateField

/-- `absoluteUpperRamificationGroup F u` is closed in `Field.absoluteGaloisGroup F`. -/
instance isClosed_absoluteUpperRamificationGroup (u : RamificationIndexDomain) :
    IsClosed (absoluteUpperRamificationGroup F u : Set (Field.absoluteGaloisGroup F)) := by
  rw [absoluteUpperRamificationGroup_def, Subgroup.coe_iInf]
  refine isClosed_iInter fun E ↦ ?_
  have : T2Space (E.toIntermediateField ≃ₐ[F] E.toIntermediateField) := krullTopology_t2
  exact (Set.toFinite (finiteGaloisUpperRamificationGroup F E u : Set _)).isClosed.preimage
    (continuous_restrictNormalAbsHom F E.toIntermediateField)

/-- `absoluteUpperRamificationGroup F u` is normal in `Field.absoluteGaloisGroup F`. -/
instance instNormalAbsoluteUpperRamificationGroup (u : RamificationIndexDomain) :
    (absoluteUpperRamificationGroup F u).Normal where
  conj_mem n hn g := by
    rw [mem_absoluteUpperRamificationGroup_iff] at hn ⊢; intro E
    rw [map_mul, map_mul, map_inv]
    exact (inferInstance : (finiteGaloisUpperRamificationGroup F E u).Normal).conj_mem _ (hn E) _

/-- `absoluteUpperRamificationGroup F` is antitone on `[-1, ∞)`. -/
theorem absoluteUpperRamificationGroup_antitone :
    Antitone (absoluteUpperRamificationGroup F) := fun u w huw ↦ by
  refine iInf_mono fun E ↦ Subgroup.comap_mono ?_
  let _ := algebraicExtensionValuativeRel F E.toIntermediateField
  let _ := algebraicExtensionNormedFieldTopology F E.toIntermediateField
  have := algebraicExtension_valuativeExtension F E.toIntermediateField
  have := finiteExtension_isNonarchimedeanLocalField F E.toIntermediateField
  rw [finiteGaloisUpperRamificationGroup_eq F E.toIntermediateField w,
    finiteGaloisUpperRamificationGroup_eq F E.toIntermediateField u]
  exact upperRamificationGroup_antitone F E.toIntermediateField huw

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem restrictNormal_inclusion_eq
    {A B : IntermediateField F (AlgebraicClosure F)} [Normal F A] [Normal F B] (hAB : A ≤ B)
    (g : Field.absoluteGaloisGroup F) :
    (inclusion hAB).restrictNormalHom (restrictNormalAbsHom F B g) =
      restrictNormalAbsHom F A g := by
  have hcomp : B.val.comp (inclusion hAB) = A.val := rfl
  simpa only [restrictNormalAbsHom_apply, ← IntermediateField.restrictNormalHom_val, hcomp] using
    AlgHom.restrictNormalHom_restrictNormalHom B.val (inclusion hAB) g

private theorem map_restrictNormal_le_finiteGaloisUpperRamificationGroup
    {A B : FiniteGaloisIntermediateField F (AlgebraicClosure F)}
    (hAB : A.toIntermediateField ≤ B.toIntermediateField) (u : RamificationIndexDomain)
    (g : Field.absoluteGaloisGroup F)
    (hg : restrictNormalAbsHom F B.toIntermediateField g ∈
      finiteGaloisUpperRamificationGroup F B u) :
    restrictNormalAbsHom F A.toIntermediateField g ∈
      finiteGaloisUpperRamificationGroup F A u := by
  set E₁ := A.toIntermediateField; set E₂ := B.toIntermediateField
  let _ := algebraicExtensionValuativeRel F E₁
  let _ := algebraicExtensionNormedFieldTopology F E₁
  have := algebraicExtension_valuativeExtension F E₁
  have := finiteExtension_isNonarchimedeanLocalField F E₁
  let _ := algebraicExtensionValuativeRel F E₂
  let _ := algebraicExtensionNormedFieldTopology F E₂
  have := algebraicExtension_valuativeExtension F E₂
  have := finiteExtension_isNonarchimedeanLocalField F E₂
  let _ : Algebra E₁ E₂ := (inclusion hAB).toRingHom.toAlgebra
  have : IsScalarTower F E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension E₁ E₂ := (inclusion hAB).valuativeExtension
  have : Module.Finite E₁ E₂ := FiniteDimensional.right F E₁ E₂
  have hinc : inclusion hAB = IsScalarTower.toAlgHom F E₁ E₂ := rfl
  rw [finiteGaloisUpperRamificationGroup_eq F E₂ u] at hg
  rw [finiteGaloisUpperRamificationGroup_eq F E₁ u, ← restrictNormal_inclusion_eq F hAB g, hinc,
    AlgHom.restrictNormalHom_toAlgHom, ← map_restrictNormalHom_upperRamificationGroup F E₁ E₂ u]
  exact Subgroup.mem_map_of_mem _ hg

/-- **Infinite Herbrand theorem.** For every finite Galois subextension `L` of `AlgebraicClosure F`
carrying a compatible local-field structure, restriction `G_F → Gal(L/F)` maps
`absoluteUpperRamificationGroup F u` surjectively onto `upperRamificationGroup F L u`. -/
@[simp] theorem map_restrictNormalHom_absoluteUpperRamificationGroup
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
    (u : RamificationIndexDomain) :
    (absoluteUpperRamificationGroup F u).map (restrictNormalAbsHom F L) =
      upperRamificationGroup F L u := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact (mem_absoluteUpperRamificationGroup_iff_forall_intermediateField F).mp hg L
  · intro σ₀ hσ₀
    let L₀ : FiniteGaloisIntermediateField F (AlgebraicClosure F) := ⟨L⟩
    let C : FiniteGaloisIntermediateField F (AlgebraicClosure F) →
        Set (Field.absoluteGaloisGroup F) := fun E ↦
      {g | restrictNormalAbsHom F (L₀ ⊔ E).toIntermediateField g ∈
            finiteGaloisUpperRamificationGroup F (L₀ ⊔ E) u ∧ restrictNormalAbsHom F L g = σ₀}
    have hC_closed : ∀ E, IsClosed (C E) := fun E ↦ by
      have : T2Space ((L₀ ⊔ E).toIntermediateField ≃ₐ[F] (L₀ ⊔ E).toIntermediateField) :=
        krullTopology_t2
      have : T2Space (L ≃ₐ[F] L) := krullTopology_t2
      exact ((Set.toFinite (finiteGaloisUpperRamificationGroup F (L₀ ⊔ E) u : Set _)).isClosed
        |>.preimage (continuous_restrictNormalAbsHom F (L₀ ⊔ E).toIntermediateField))
        |>.inter (isClosed_singleton.preimage (continuous_restrictNormalAbsHom F L))
    have hC_nonempty : ∀ E, (C E).Nonempty := fun E ↦ by
      set M := (L₀ ⊔ E).toIntermediateField
      have hLM : L ≤ M := le_sup_left
      let _ := algebraicExtensionValuativeRel F M
      let _ := algebraicExtensionNormedFieldTopology F M
      have := algebraicExtension_valuativeExtension F M
      have := finiteExtension_isNonarchimedeanLocalField F M
      let _ : Algebra L M := (inclusion hLM).toRingHom.toAlgebra
      have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : ValuativeExtension L M := (inclusion hLM).valuativeExtension
      have : Module.Finite L M := FiniteDimensional.right F L M
      have hinc : inclusion hLM = IsScalarTower.toAlgHom F L M := rfl
      have hmem : σ₀ ∈ (upperRamificationGroup F M u).map (AlgEquiv.restrictNormalHom L) := by
        rwa [map_restrictNormalHom_upperRamificationGroup F L M u]
      obtain ⟨τ_M, hτ_M, hτ_res⟩ := hmem
      obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) τ_M
      have hg' : restrictNormalAbsHom F M g = τ_M := hg
      refine ⟨g, ?_, ?_⟩
      · change restrictNormalAbsHom F M g ∈ finiteGaloisUpperRamificationGroup F (L₀ ⊔ E) u
        rw [finiteGaloisUpperRamificationGroup_eq F M u, hg']; exact hτ_M
      · rw [← restrictNormal_inclusion_eq F hLM g, hg', hinc, AlgHom.restrictNormalHom_toAlgHom]
        exact hτ_res
    have hC_dir : Directed (· ⊇ ·) C := fun E₁ E₂ ↦
      ⟨E₁ ⊔ E₂,
        fun g hg ↦ ⟨map_restrictNormal_le_finiteGaloisUpperRamificationGroup F
          (sup_le_sup_left le_sup_left _) u g hg.1, hg.2⟩,
        fun g hg ↦ ⟨map_restrictNormal_le_finiteGaloisUpperRamificationGroup F
          (sup_le_sup_left le_sup_right _) u g hg.1, hg.2⟩⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
      hC_dir hC_nonempty (fun E ↦ (hC_closed E).isCompact) hC_closed
    rw [Set.mem_iInter] at hg
    refine ⟨g, (mem_absoluteUpperRamificationGroup_iff F).mpr fun E ↦ ?_, (hg L₀).2⟩
    exact map_restrictNormal_le_finiteGaloisUpperRamificationGroup F
      (le_sup_right : E.toIntermediateField ≤ (L₀ ⊔ E).toIntermediateField) u g (hg E).1

/-- At `u = -1`, `absoluteUpperRamificationGroup F` is `⊤`. -/
@[simp] theorem absoluteUpperRamificationGroup_neg_one :
    absoluteUpperRamificationGroup F ⟨-1, le_rfl⟩ = ⊤ := by
  rw [eq_top_iff]; intro σ _; rw [mem_absoluteUpperRamificationGroup_iff]; intro E
  let _ := algebraicExtensionValuativeRel F E.toIntermediateField
  let _ := algebraicExtensionNormedFieldTopology F E.toIntermediateField
  have := algebraicExtension_valuativeExtension F E.toIntermediateField
  have := finiteExtension_isNonarchimedeanLocalField F E.toIntermediateField
  rw [finiteGaloisUpperRamificationGroup_eq F E.toIntermediateField,
    upperRamificationGroup_of_coe_le_zero F E.toIntermediateField (by norm_num),
    lowerRamificationGroupReal_def, Int.ceil_neg, Int.floor_one,
    lowerRamificationGroup_eq_top_of_le_neg_one F E.toIntermediateField le_rfl]
  exact Subgroup.mem_top _

/-- At `u = 0`, `absoluteUpperRamificationGroup F` equals `inertiaSubgroup F`. -/
@[simp] theorem absoluteUpperRamificationGroup_zero :
    absoluteUpperRamificationGroup F ⟨0, by norm_num⟩ = inertiaSubgroup F := by
  ext σ; rw [mem_absoluteUpperRamificationGroup_iff]; constructor
  · intro h; rw [mem_inertiaSubgroup_iff]; intro x hx
    obtain ⟨f, -, hxf⟩ := mem_maximalUnramifiedExtension_iff.mp hx
    set K_f := unramifiedExtension F (AlgebraicClosure F) f
    let _ := algebraicExtensionValuativeRel F K_f
    let _ := algebraicExtensionNormedFieldTopology F K_f
    have := finiteExtension_isNonarchimedeanLocalField F K_f
    have := algebraicExtension_valuativeExtension F K_f
    have : IsUnramified F K_f := isUnramified_unramifiedExtension
    have hKf : restrictNormalAbsHom F K_f σ ∈ upperRamificationGroup F K_f ⟨0, by norm_num⟩ := by
      simpa only [finiteGaloisUpperRamificationGroup_eq] using h ⟨K_f⟩
    rw [upperRamificationGroup_eq_bot_of_isUnramified F K_f le_rfl, Subgroup.mem_bot] at hKf
    have hcomm := AlgEquiv.restrictNormal_commutes σ K_f ⟨x, hxf⟩
    have hfix : (AlgEquiv.restrictNormal σ K_f ⟨x, hxf⟩ : AlgebraicClosure F) = x := by
      change ((restrictNormalAbsHom F K_f σ ⟨x, hxf⟩ : K_f) : AlgebraicClosure F) = x
      rw [hKf]; rfl
    exact hcomm.symm.trans hfix
  · intro hσ E
    let _ := algebraicExtensionValuativeRel F E.toIntermediateField
    let _ := algebraicExtensionNormedFieldTopology F E.toIntermediateField
    have := algebraicExtension_valuativeExtension F E.toIntermediateField
    have := finiteExtension_isNonarchimedeanLocalField F E.toIntermediateField
    rw [finiteGaloisUpperRamificationGroup_eq F E.toIntermediateField,
      upperRamificationGroup_of_coe_le_zero F E.toIntermediateField le_rfl,
      lowerRamificationGroupReal_def, Int.ceil_zero]
    exact restrictNormal_mem_lowerRamificationGroup_zero E.toIntermediateField hσ

/-- For every `u > 0`, `absoluteUpperRamificationGroup F u ≤ wildInertiaSubgroup F`. -/
theorem absoluteUpperRamificationGroup_le_wildInertiaSubgroup {u : RamificationIndexDomain}
    (hu : 0 < (u : ℝ)) :
    absoluteUpperRamificationGroup F u ≤ wildInertiaSubgroup F := by
  intro σ hσ
  refine mem_wildInertiaSubgroup_iff_forall_restrictNormal_mem_finiteGaloisLowerRamificationGroup
    |>.mpr fun E ↦ ?_
  have hE := (mem_absoluteUpperRamificationGroup_iff F).mp hσ E
  let _ := finiteIntermediateFieldValuativeRel F (AlgebraicClosure F) E.toIntermediateField
  let _ := finiteIntermediateFieldTopology F (AlgebraicClosure F) E.toIntermediateField
  have := finiteIntermediateField_valuativeExtension F (AlgebraicClosure F) E.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField F (AlgebraicClosure F)
    E.toIntermediateField
  rw [finiteGaloisUpperRamificationGroup_eq F E.toIntermediateField u,
    upperRamificationGroup_def, lowerRamificationGroupReal_def] at hE
  rw [finiteGaloisLowerRamificationGroup_def]
  have hpos : (0 : ℝ) < inverseHerbrand F E.toIntermediateField u := by
    have hmono := inverseHerbrand_strictMono F E.toIntermediateField
      (Subtype.mk_lt_mk.mpr hu : (⟨0, by norm_num⟩ : RamificationIndexDomain) < u)
    rw [inverseHerbrand_of_coe_le_zero F E.toIntermediateField le_rfl] at hmono
    exact Subtype.mk_lt_mk.mp hmono
  exact lowerRamificationGroup_antitone F E.toIntermediateField (Int.one_le_ceil_iff.mpr hpos) hE

/-- The upper-numbering ramification subgroup inside `AbsoluteGaloisGroup F`. -/
def sepClosureUpperRamificationGroup (u : RamificationIndexDomain) :
    Subgroup (AbsoluteGaloisGroup F) :=
  (absoluteUpperRamificationGroup F u).map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom

/-- Definitional expansion of `sepClosureUpperRamificationGroup`. -/
theorem sepClosureUpperRamificationGroup_def (u : RamificationIndexDomain) :
    sepClosureUpperRamificationGroup F u =
      (absoluteUpperRamificationGroup F u).map
        (absoluteGaloisGroupRestrictEquiv F).toMonoidHom := (rfl)

/-- Boundary identification `sepClosureUpperRamificationGroup F 0 = sepClosureInertiaSubgroup F`. -/
@[simp] theorem sepClosureUpperRamificationGroup_zero :
    sepClosureUpperRamificationGroup F ⟨0, by norm_num⟩ = sepClosureInertiaSubgroup F := by
  rw [sepClosureUpperRamificationGroup_def, absoluteUpperRamificationGroup_zero,
    sepClosureInertiaSubgroup_def]

/-- For `u > 0`, `sepClosureUpperRamificationGroup F u ≤ sepClosureWildInertiaSubgroup F`. -/
theorem sepClosureUpperRamificationGroup_le_sepClosureWildInertiaSubgroup
    {u : RamificationIndexDomain} (hu : 0 < (u : ℝ)) :
    sepClosureUpperRamificationGroup F u ≤ sepClosureWildInertiaSubgroup F :=
  Subgroup.map_mono (absoluteUpperRamificationGroup_le_wildInertiaSubgroup F hu)
end AbsoluteUpperRamification

/-! ### 3. Global Galois group with restricted ramification -/

section RestrictedRamification
variable (K : Type*) [Field K] [NumberField K] (S_f : Set (HeightOneSpectrum (𝓞 K)))

/-- The closed normal subgroup `N_{K, S_f} ◁ AbsoluteGaloisGroup K` topologically normally
generated by all embedded local inertia subgroups `I_τ(v)` at finite places `v ∉ S_f`. -/
def unramifiedOutsideNormalKernel : Subgroup (AbsoluteGaloisGroup K) :=
  (Subgroup.normalClosure
    (⋃ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ S_f)
       (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
      (localInertiaSubgroup v τ : Set (AbsoluteGaloisGroup K)))).topologicalClosure

/-- Definitional expansion of `unramifiedOutsideNormalKernel`. -/
theorem unramifiedOutsideNormalKernel_def :
    unramifiedOutsideNormalKernel K S_f =
      (Subgroup.normalClosure
        (⋃ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ S_f)
           (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
          (localInertiaSubgroup v τ : Set (AbsoluteGaloisGroup K)))).topologicalClosure := (rfl)

/-- `unramifiedOutsideNormalKernel K S_f` is a normal subgroup of `AbsoluteGaloisGroup K`. -/
instance instNormalUnramifiedOutsideNormalKernel :
    (unramifiedOutsideNormalKernel K S_f).Normal := Subgroup.is_normal_topologicalClosure _

/-- `unramifiedOutsideNormalKernel K S_f` is closed in `AbsoluteGaloisGroup K`. -/
instance isClosed_unramifiedOutsideNormalKernel :
    IsClosed (unramifiedOutsideNormalKernel K S_f : Set (AbsoluteGaloisGroup K)) :=
  Subgroup.isClosed_topologicalClosure _

/-- Every `localInertiaSubgroup v τ` with `v ∉ S_f` lies in `unramifiedOutsideNormalKernel`. -/
theorem localInertiaSubgroup_le_unramifiedOutsideNormalKernel {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S_f) (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    localInertiaSubgroup v τ ≤ unramifiedOutsideNormalKernel K S_f := fun _ hg ↦
  Subgroup.le_topologicalClosure (Subgroup.normalClosure _) <|
    Subgroup.subset_normalClosure (Set.mem_iUnion₂.mpr ⟨v, hv, Set.mem_iUnion.mpr ⟨τ, hg⟩⟩)

/-- Minimality of `unramifiedOutsideNormalKernel K S_f` among closed normal subgroups. -/
theorem unramifiedOutsideNormalKernel_le_iff {N : Subgroup (AbsoluteGaloisGroup K)} [N.Normal]
    (hN : IsClosed (N : Set (AbsoluteGaloisGroup K))) :
    unramifiedOutsideNormalKernel K S_f ≤ N ↔
      ∀ v ∉ S_f, ∀ τ, localInertiaSubgroup v τ ≤ N := by
  rw [unramifiedOutsideNormalKernel_def, Subgroup.topologicalClosure_normalClosure_le_iff hN]
  simp [Set.iUnion_subset_iff]

/-- Enlarging `S_f` shrinks `unramifiedOutsideNormalKernel K S_f`. -/
theorem unramifiedOutsideNormalKernel_antitone {S₁ S₂ : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S₁ ⊆ S₂) :
    unramifiedOutsideNormalKernel K S₂ ≤ unramifiedOutsideNormalKernel K S₁ :=
  (unramifiedOutsideNormalKernel_le_iff K S₂
    (isClosed_unramifiedOutsideNormalKernel K S₁)).mpr fun _ hv τ ↦
      localInertiaSubgroup_le_unramifiedOutsideNormalKernel K S₁ (fun h ↦ hv (hS h)) τ

/-- The global Galois group `G_{K, S_f}` with ramification restricted to `S_f` (and the
archimedean places), realized as `AbsoluteGaloisGroup K ⧸ unramifiedOutsideNormalKernel K S_f`. -/
abbrev GaloisGroupUnramifiedOutside : Type _ :=
  AbsoluteGaloisGroup K ⧸ unramifiedOutsideNormalKernel K S_f

/-- The canonical continuous surjective quotient projection
`π_{K, S_f} : AbsoluteGaloisGroup K →ₜ* GaloisGroupUnramifiedOutside K S_f`. -/
def mkUnramifiedOutside : AbsoluteGaloisGroup K →ₜ* GaloisGroupUnramifiedOutside K S_f :=
  Subgroup.quotientMkContinuousMonoidHom (unramifiedOutsideNormalKernel K S_f)

/-- Evaluating `mkUnramifiedOutside K S_f` gives the quotient coset. -/
@[simp, grind =] theorem mkUnramifiedOutside_apply (g : AbsoluteGaloisGroup K) :
    mkUnramifiedOutside K S_f g = (g : GaloisGroupUnramifiedOutside K S_f) :=
  Subgroup.quotientMkContinuousMonoidHom_apply _ g

/-- `mkUnramifiedOutside K S_f` is surjective. -/
theorem mkUnramifiedOutside_surjective : Function.Surjective (mkUnramifiedOutside K S_f) :=
  fun q ↦ let ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ q
    ⟨g, (mkUnramifiedOutside_apply K S_f g).trans hg⟩

/-- The kernel of `mkUnramifiedOutside K S_f` is `unramifiedOutsideNormalKernel K S_f`. -/
@[simp] theorem ker_mkUnramifiedOutside :
    (mkUnramifiedOutside K S_f :
      AbsoluteGaloisGroup K →* GaloisGroupUnramifiedOutside K S_f).ker =
      unramifiedOutsideNormalKernel K S_f := by
  ext g; change mkUnramifiedOutside K S_f g = 1 ↔ _
  rw [mkUnramifiedOutside_apply, QuotientGroup.eq_one_iff]

/-- `mkUnramifiedOutside K S_f` annihilates `localInertiaSubgroup v τ` for `v ∉ S_f`. -/
theorem localInertiaSubgroup_le_ker_mkUnramifiedOutside {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S_f) (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    localInertiaSubgroup v τ ≤ (mkUnramifiedOutside K S_f).toMonoidHom.ker := by
  rw [ContinuousMonoidHom.coe_toMonoidHom, ker_mkUnramifiedOutside]
  exact localInertiaSubgroup_le_unramifiedOutsideNormalKernel K S_f hv τ

section UniversalProperty
variable {K S_f} {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]

/-- Universal continuous descent of `f : AbsoluteGaloisGroup K →ₜ* H` to
`GaloisGroupUnramifiedOutside K S_f`. -/
def liftUnramifiedOutside (f : AbsoluteGaloisGroup K →ₜ* H)
    (hf : ∀ v ∉ S_f, ∀ τ, localInertiaSubgroup v τ ≤ f.toMonoidHom.ker) :
    GaloisGroupUnramifiedOutside K S_f →ₜ* H :=
  f.quotientLift (unramifiedOutsideNormalKernel K S_f)
    ((unramifiedOutsideNormalKernel_le_iff K S_f f.isClosed_ker).mpr hf)

/-- Evaluation of `liftUnramifiedOutside` on `mkUnramifiedOutside K S_f g`. -/
@[grind =] theorem liftUnramifiedOutside_mk (f : AbsoluteGaloisGroup K →ₜ* H)
    (hf : ∀ v ∉ S_f, ∀ τ, localInertiaSubgroup v τ ≤ f.toMonoidHom.ker)
    (g : AbsoluteGaloisGroup K) :
    liftUnramifiedOutside f hf (mkUnramifiedOutside K S_f g) = f g := by
  rw [liftUnramifiedOutside, mkUnramifiedOutside_apply]; exact f.quotientLift_mk _ _ g

/-- Evaluation of `liftUnramifiedOutside` on a quotient coset
`(g : GaloisGroupUnramifiedOutside K S_f)`. -/
@[simp, grind =] theorem liftUnramifiedOutside_coe (f : AbsoluteGaloisGroup K →ₜ* H)
    (hf : ∀ v ∉ S_f, ∀ τ, localInertiaSubgroup v τ ≤ f.toMonoidHom.ker)
    (g : AbsoluteGaloisGroup K) :
    liftUnramifiedOutside f hf (g : GaloisGroupUnramifiedOutside K S_f) = f g := by
  rw [← mkUnramifiedOutside_apply K S_f g, liftUnramifiedOutside_mk]

/-- Composition of `liftUnramifiedOutside` with `mkUnramifiedOutside` recovers `f`. -/
@[simp] theorem liftUnramifiedOutside_comp_mkUnramifiedOutside (f : AbsoluteGaloisGroup K →ₜ* H)
    (hf : ∀ v ∉ S_f, ∀ τ, localInertiaSubgroup v τ ≤ f.toMonoidHom.ker) :
    (liftUnramifiedOutside f hf).comp (mkUnramifiedOutside K S_f) = f :=
  f.quotientLift_comp_quotientMk _ _

/-- Universal factorization criterion for continuous homomorphisms into a Hausdorff group `H`. -/
theorem existsUnique_comp_mkUnramifiedOutside_iff (f : AbsoluteGaloisGroup K →ₜ* H) :
    (∃! fBar : GaloisGroupUnramifiedOutside K S_f →ₜ* H,
      fBar.comp (mkUnramifiedOutside K S_f) = f) ↔
      ∀ v ∉ S_f, ∀ τ, localInertiaSubgroup v τ ≤ f.toMonoidHom.ker := by
  constructor
  · rintro ⟨fBar, rfl, -⟩ v hv τ g hg
    change fBar (mkUnramifiedOutside K S_f g) = 1
    have hg1 : mkUnramifiedOutside K S_f g = 1 :=
      localInertiaSubgroup_le_ker_mkUnramifiedOutside K S_f hv τ hg
    rw [hg1, map_one]
  · intro hf
    refine ⟨liftUnramifiedOutside f hf, liftUnramifiedOutside_comp_mkUnramifiedOutside f hf,
      fun g hg ↦ ?_⟩
    ext q; obtain ⟨x, rfl⟩ := mkUnramifiedOutside_surjective K S_f q
    rw [liftUnramifiedOutside_mk]; exact DFunLike.congr_fun hg x

/-- Embedding-choice-free universal factorization criterion into a Hausdorff group `H`. -/
theorem existsUnique_comp_mkUnramifiedOutside_iff_exists (f : AbsoluteGaloisGroup K →ₜ* H) :
    (∃! fBar : GaloisGroupUnramifiedOutside K S_f →ₜ* H,
      fBar.comp (mkUnramifiedOutside K S_f) = f) ↔
      ∀ v ∉ S_f, ∃ τ, localInertiaSubgroup v τ ≤ f.toMonoidHom.ker := by
  rw [existsUnique_comp_mkUnramifiedOutside_iff]
  exact forall₂_congr fun v _ ↦ (exists_localInertiaSubgroup_le_normal_iff_forall v _).symm
end UniversalProperty
end RestrictedRamification

/-! ### 4. Geometric Frobenius lifts, geometric Artin symbols, and profinite Chebotarev density -/

section LocalGeometricFrobenius
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A **geometric Frobenius lift** `Φ ∈ Field.absoluteGaloisGroup F` of a nonarchimedean local
field `F` is an element whose inverse `Φ⁻¹` is an arithmetic Frobenius lift. -/
def IsGeomFrobeniusLift (Φ : Field.absoluteGaloisGroup F) : Prop := IsArithFrobeniusLift F Φ⁻¹

/-- Definitional expansion of `IsGeomFrobeniusLift`. -/
theorem isGeomFrobeniusLift_def {Φ : Field.absoluteGaloisGroup F} :
    IsGeomFrobeniusLift F Φ ↔ IsArithFrobeniusLift F Φ⁻¹ := Iff.rfl

/-- `IsGeomFrobeniusLift F Φ` holds iff `IsArithFrobeniusLift F Φ⁻¹`. -/
@[simp, grind =] theorem isGeomFrobeniusLift_iff {Φ : Field.absoluteGaloisGroup F} :
    IsGeomFrobeniusLift F Φ ↔ IsArithFrobeniusLift F Φ⁻¹ := Iff.rfl

/-- Inversion swaps arithmetic and geometric Frobenius lifts on `Field.absoluteGaloisGroup F`. -/
@[grind =] theorem isGeomFrobeniusLift_inv_iff {σ : Field.absoluteGaloisGroup F} :
    IsGeomFrobeniusLift F σ⁻¹ ↔ IsArithFrobeniusLift F σ := by
  rw [isGeomFrobeniusLift_iff, inv_inv]

/-- Geometric Frobenius lifts exist in `Field.absoluteGaloisGroup F`. -/
theorem exists_isGeomFrobeniusLift :
    ∃ Φ : Field.absoluteGaloisGroup F, IsGeomFrobeniusLift F Φ :=
  let ⟨σ, hσ⟩ := exists_isArithFrobeniusLift F; ⟨σ⁻¹, (isGeomFrobeniusLift_inv_iff F).mpr hσ⟩

variable {F} in
/-- Any two geometric Frobenius lifts in `Field.absoluteGaloisGroup F` differ by inertia. -/
theorem IsGeomFrobeniusLift.inv_mul_mem_inertiaSubgroup {Φ₁ Φ₂ : Field.absoluteGaloisGroup F}
    (h₁ : IsGeomFrobeniusLift F Φ₁) (h₂ : IsGeomFrobeniusLift F Φ₂) :
    Φ₁⁻¹ * Φ₂ ∈ inertiaSubgroup F := by
  have hmem : (Φ₂⁻¹)⁻¹ * Φ₁⁻¹ ∈ inertiaSubgroup F :=
    (IsArithFrobeniusLift.isArithFrobeniusLift_iff_inv_mul_mem h₂).mp h₁
  rw [inv_inv] at hmem
  simpa [mul_assoc] using (inertiaSubgroup_normal F).conj_mem _ hmem Φ₁⁻¹

/-- An **arithmetic Frobenius lift** in `AbsoluteGaloisGroup F = Gal(SeparableClosure F / F)`. -/
def IsSepArithFrobeniusLift (σ : AbsoluteGaloisGroup F) : Prop :=
  IsArithFrobeniusLift F ((absoluteGaloisGroupRestrictEquiv F).symm σ)

/-- Definitional expansion of `IsSepArithFrobeniusLift`. -/
theorem isSepArithFrobeniusLift_def {σ : AbsoluteGaloisGroup F} :
    IsSepArithFrobeniusLift F σ ↔
      IsArithFrobeniusLift F ((absoluteGaloisGroupRestrictEquiv F).symm σ) := Iff.rfl

/-- `absoluteGaloisGroupRestrictEquiv F` intertwines `IsArithFrobeniusLift`. -/
@[simp, grind =] theorem isSepArithFrobeniusLift_restrictEquiv_iff
    {σ : Field.absoluteGaloisGroup F} :
    IsSepArithFrobeniusLift F (absoluteGaloisGroupRestrictEquiv F σ) ↔
      IsArithFrobeniusLift F σ := by
  rw [isSepArithFrobeniusLift_def, ContinuousMulEquiv.symm_apply_apply]

/-- A **geometric Frobenius lift** in `AbsoluteGaloisGroup F = Gal(SeparableClosure F / F)`. -/
def IsSepGeomFrobeniusLift (Φ : AbsoluteGaloisGroup F) : Prop := IsSepArithFrobeniusLift F Φ⁻¹

/-- Definitional expansion of `IsSepGeomFrobeniusLift`. -/
theorem isSepGeomFrobeniusLift_def {Φ : AbsoluteGaloisGroup F} :
    IsSepGeomFrobeniusLift F Φ ↔ IsSepArithFrobeniusLift F Φ⁻¹ := Iff.rfl

/-- Inversion swaps `IsSepArithFrobeniusLift` and `IsSepGeomFrobeniusLift`. -/
@[grind =] theorem isSepGeomFrobeniusLift_inv_iff {σ : AbsoluteGaloisGroup F} :
    IsSepGeomFrobeniusLift F σ⁻¹ ↔ IsSepArithFrobeniusLift F σ := by
  rw [isSepGeomFrobeniusLift_def, inv_inv]

/-- `IsSepGeomFrobeniusLift` agrees with `IsGeomFrobeniusLift` via `.symm`. -/
@[simp, grind =] theorem isSepGeomFrobeniusLift_iff_symm {Φ : AbsoluteGaloisGroup F} :
    IsSepGeomFrobeniusLift F Φ ↔
      IsGeomFrobeniusLift F ((absoluteGaloisGroupRestrictEquiv F).symm Φ) := by
  rw [isSepGeomFrobeniusLift_def, isSepArithFrobeniusLift_def, map_inv, isGeomFrobeniusLift_iff]

/-- `absoluteGaloisGroupRestrictEquiv F` intertwines `IsGeomFrobeniusLift`. -/
@[grind =] theorem isSepGeomFrobeniusLift_restrictEquiv_iff
    {Φ : Field.absoluteGaloisGroup F} :
    IsSepGeomFrobeniusLift F (absoluteGaloisGroupRestrictEquiv F Φ) ↔
      IsGeomFrobeniusLift F Φ := by
  rw [isSepGeomFrobeniusLift_iff_symm, ContinuousMulEquiv.symm_apply_apply]

/-- Arithmetic Frobenius lifts exist in `AbsoluteGaloisGroup F`. -/
theorem exists_isSepArithFrobeniusLift :
    ∃ σ : AbsoluteGaloisGroup F, IsSepArithFrobeniusLift F σ :=
  let ⟨σ, hσ⟩ := exists_isArithFrobeniusLift F
  ⟨absoluteGaloisGroupRestrictEquiv F σ, (isSepArithFrobeniusLift_restrictEquiv_iff F).mpr hσ⟩

/-- Geometric Frobenius lifts exist in `AbsoluteGaloisGroup F`. -/
theorem exists_isSepGeomFrobeniusLift :
    ∃ Φ : AbsoluteGaloisGroup F, IsSepGeomFrobeniusLift F Φ :=
  let ⟨Φ, hΦ⟩ := exists_isGeomFrobeniusLift F
  ⟨absoluteGaloisGroupRestrictEquiv F Φ, (isSepGeomFrobeniusLift_restrictEquiv_iff F).mpr hΦ⟩

variable {F} in
/-- Any two geometric Frobenius lifts in `AbsoluteGaloisGroup F` differ by inertia. -/
theorem IsSepGeomFrobeniusLift.inv_mul_mem_sepClosureInertiaSubgroup
    {Φ₁ Φ₂ : AbsoluteGaloisGroup F}
    (h₁ : IsSepGeomFrobeniusLift F Φ₁) (h₂ : IsSepGeomFrobeniusLift F Φ₂) :
    Φ₁⁻¹ * Φ₂ ∈ sepClosureInertiaSubgroup F := by
  rw [mem_sepClosureInertiaSubgroup_iff, map_mul, map_inv]
  exact IsGeomFrobeniusLift.inv_mul_mem_inertiaSubgroup
    ((isSepGeomFrobeniusLift_iff_symm F).mp h₁) ((isSepGeomFrobeniusLift_iff_symm F).mp h₂)

/-- Embedded images in `AbsoluteGaloisGroup K` of any two geometric Frobenius lifts at `v` differ
by an element of `localInertiaSubgroup v τ`. -/
theorem inv_mul_absoluteGaloisGroupMap_mem_localInertiaSubgroup {K : Type*} [Field K]
    [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ₁ Φ₂ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (h₁ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ₁)
    (h₂ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ₂) :
    (absoluteGaloisGroupMap τ Φ₁)⁻¹ * absoluteGaloisGroupMap τ Φ₂ ∈
      localInertiaSubgroup v τ :=
  ⟨Φ₁⁻¹ * Φ₂, h₁.inv_mul_mem_sepClosureInertiaSubgroup h₂, by
    change absoluteGaloisGroupMap τ (Φ₁⁻¹ * Φ₂) = _; rw [map_mul, map_inv]⟩
end LocalGeometricFrobenius

section LocalGeometricArtinMap
-- Universe-0 `Type` is required by upstream `TauCeti.ClassFieldTheory.geometricArtinMap`.
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Every lift to `Field.absoluteGaloisGroup F` of `geometricArtinMap F ϖ` at a uniformizer `ϖ` is
a geometric Frobenius lift. -/
theorem isGeomFrobeniusLift_of_mk_eq_geometricArtinMap_uniformizer {ϖ : Fˣ}
    (hϖ : IsUniformizer F ϖ) (Φ : Field.absoluteGaloisGroup F)
    (hΦ : (Φ : Field.absoluteGaloisGroupAbelianization F) = geometricArtinMap F ϖ) :
    IsGeomFrobeniusLift F Φ :=
  isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer F hϖ Φ hΦ

/-- For every uniformizer `ϖ ∈ Fˣ`, `geometricArtinMap F ϖ` is the abelianized class of a geometric
Frobenius lift `Φ ∈ Field.absoluteGaloisGroup F`. -/
theorem exists_isGeomFrobeniusLift_mk_eq_geometricArtinMap_uniformizer {ϖ : Fˣ}
    (hϖ : IsUniformizer F ϖ) :
    ∃ Φ : Field.absoluteGaloisGroup F,
      IsGeomFrobeniusLift F Φ ∧
        (Φ : Field.absoluteGaloisGroupAbelianization F) = geometricArtinMap F ϖ :=
  let ⟨Φ, hΦ⟩ := QuotientGroup.mk'_surjective _ (geometricArtinMap F ϖ)
  ⟨Φ, isGeomFrobeniusLift_of_mk_eq_geometricArtinMap_uniformizer F hϖ Φ hΦ, hΦ⟩
end LocalGeometricArtinMap

end NumberTheory.Galois

namespace NumberField
section GlobalGeomArtinSymbol

private theorem conjClasses_map_inv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (φ : G₁ →* G₂)
    (c : ConjClasses G₁) : ConjClasses.map φ c⁻¹ = (ConjClasses.map φ c)⁻¹ := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  rw [ConjClasses.inv_mk, ConjClasses.map_mk, ConjClasses.map_mk, map_inv, ConjClasses.inv_mk]

variable {K : Type*} [Field K] [NumberField K]

/-- The **geometric Artin symbol** of an unramified maximal ideal `𝔭` of `𝓞 K` in a finite Galois
extension `L/K`, defined as `(artinSymbol 𝔭 hur)⁻¹` in `ConjClasses (L ≃ₐ[K] L)`. -/
def geomArtinSymbol {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q) : ConjClasses (L ≃ₐ[K] L) := (artinSymbol 𝔭 hur)⁻¹

/-- Definitional expansion of `geomArtinSymbol`. -/
theorem geomArtinSymbol_def {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    geomArtinSymbol 𝔭 hur = (artinSymbol 𝔭 hur)⁻¹ := (rfl)

/-- Representative evaluation of `geomArtinSymbol` from an arithmetic Frobenius at `Q`. -/
theorem geomArtinSymbol_eq_mk_inv_of_isArithFrobAt {L : Type*} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q)
    (Q : Ideal (𝓞 L)) [Q.LiesOver 𝔭] (σ : L ≃ₐ[K] L) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    geomArtinSymbol 𝔭 hur = ConjClasses.mk σ⁻¹ := by
  rw [geomArtinSymbol_def, artinSymbol_eq_mk_of_isArithFrobAt 𝔭 hur Q σ hσ, ConjClasses.inv_mk]

/-- **Tower restriction compatibility of `geomArtinSymbol`.** Restricting `geomArtinSymbol 𝔭` along
`K ⊆ E ⊆ L` gives `geomArtinSymbol 𝔭` for `E/K`. -/
theorem geomArtinSymbol_map_restrictNormalHom {E L : Type*} [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [IsGalois K L] [IsGalois K E]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    ConjClasses.map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E) (geomArtinSymbol 𝔭 hur) =
      geomArtinSymbol 𝔭 (fun P _ _ ↦
        TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 L)
          (fun Q hQ hQ' ↦ @hur Q hQ hQ') P) := by
  rw [geomArtinSymbol_def, conjClasses_map_inv, artinSymbol_map_restrictNormalHom,
    geomArtinSymbol_def]
end GlobalGeomArtinSymbol
end NumberField

namespace NumberTheory.Galois

open TauCeti TauCeti.ClassFieldTheory

section ProfiniteChebotarevDensity
variable (K : Type*) [Field K] [NumberField K]

/-- The set `ℱ_T^{\mathrm{arith}} ⊆ AbsoluteGaloisGroup K` of embedded arithmetic Frobenius lifts
across all finite places `v ∉ T` and all local separable-closure embeddings `τ` at `v`. -/
def arithFrobeniusElementSet (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Set (AbsoluteGaloisGroup K) :=
  {g | ∃ v ∉ T, ∃ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (σ : AbsoluteGaloisGroup (v.adicCompletion K)),
    IsSepArithFrobeniusLift (v.adicCompletion K) σ ∧ absoluteGaloisGroupMap τ σ = g}

/-- Membership in `arithFrobeniusElementSet K T`. -/
@[simp, grind =] theorem mem_arithFrobeniusElementSet_iff {T : Finset (HeightOneSpectrum (𝓞 K))}
    {g : AbsoluteGaloisGroup K} :
    g ∈ arithFrobeniusElementSet K T ↔
      ∃ v ∉ T, ∃ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
        (σ : AbsoluteGaloisGroup (v.adicCompletion K)),
        IsSepArithFrobeniusLift (v.adicCompletion K) σ ∧
          absoluteGaloisGroupMap τ σ = g := Iff.rfl

/-- The set `ℱ_T^{\mathrm{geom}} ⊆ AbsoluteGaloisGroup K` of embedded geometric Frobenius lifts
across all finite places `v ∉ T` and all local separable-closure embeddings `τ` at `v`. -/
def geomFrobeniusElementSet (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Set (AbsoluteGaloisGroup K) :=
  {g | ∃ v ∉ T, ∃ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (Φ : AbsoluteGaloisGroup (v.adicCompletion K)),
    IsSepGeomFrobeniusLift (v.adicCompletion K) Φ ∧ absoluteGaloisGroupMap τ Φ = g}

/-- Membership in `geomFrobeniusElementSet K T`. -/
@[simp, grind =] theorem mem_geomFrobeniusElementSet_iff {T : Finset (HeightOneSpectrum (𝓞 K))}
    {g : AbsoluteGaloisGroup K} :
    g ∈ geomFrobeniusElementSet K T ↔
      ∃ v ∉ T, ∃ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
        (Φ : AbsoluteGaloisGroup (v.adicCompletion K)),
        IsSepGeomFrobeniusLift (v.adicCompletion K) Φ ∧
          absoluteGaloisGroupMap τ Φ = g := Iff.rfl

/-- `geomFrobeniusElementSet K T` is the elementwise inverse `(arithFrobeniusElementSet K T)⁻¹`. -/
theorem geomFrobeniusElementSet_eq_inv (T : Finset (HeightOneSpectrum (𝓞 K))) :
    geomFrobeniusElementSet K T = (arithFrobeniusElementSet K T)⁻¹ := by
  ext g; simp only [Set.mem_inv, mem_geomFrobeniusElementSet_iff, mem_arithFrobeniusElementSet_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ exists_congr fun τ ↦ ?_
  exact ⟨fun ⟨Φ, hΦ, h⟩ ↦ ⟨Φ⁻¹, hΦ, by rw [map_inv, h]⟩,
    fun ⟨σ, hσ, h⟩ ↦ ⟨σ⁻¹, (isSepGeomFrobeniusLift_inv_iff _).mpr hσ, by rw [map_inv, h, inv_inv]⟩⟩

private theorem sepArithFrobeniusLift_commutes_frobeniusAlgEquiv
    {F_v E_w : Type*} [Field F_v] [ValuativeRel F_v] [TopologicalSpace F_v]
    [IsNonarchimedeanLocalField F_v] [Field E_w] [ValuativeRel E_w] [TopologicalSpace E_w]
    [IsNonarchimedeanLocalField E_w] [Algebra F_v E_w] [ValuativeExtension F_v E_w]
    [FiniteDimensional F_v E_w] [IsGalois F_v E_w] [IsUnramified F_v E_w]
    (τ' : E_w →ₐ[F_v] SeparableClosure F_v) {σ : AbsoluteGaloisGroup F_v}
    (hσ : IsSepArithFrobeniusLift F_v σ) (y : E_w) :
    σ (τ' y) = τ' (frobeniusAlgEquiv (K := F_v) (L := E_w) y) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_natCard_pow_inertiaDegree_sub_one F_v E_w
  set f := inertiaDegree F_v E_w
  have hf : f ≠ 0 := inertiaDegree_pos.ne'
  have hadj : Algebra.adjoin F_v {ζ} = ⊤ := Algebra.adjoin_eq_top_of_primitive_element
    (Algebra.IsAlgebraic.isAlgebraic ζ) (by
      rw [← unramifiedExtension_eq_adjoin_simple hf hζ,
        IsUnramified.unramifiedExtension_inertiaDegree_eq_top])
  have hζpow : ζ ^ Nat.card 𝓀[F_v] ^ f = ζ := by
    calc ζ ^ Nat.card 𝓀[F_v] ^ f
      _ = ζ ^ (Nat.card 𝓀[F_v] ^ f - 1 + 1) := by
          rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ Nat.card_pos)]
      _ = ζ ^ (Nat.card 𝓀[F_v] ^ f - 1) * ζ := by rw [pow_succ]
      _ = ζ := by rw [hζ.pow_eq_one, one_mul]
  suffices hhom : (σ : SeparableClosure F_v →ₐ[F_v] SeparableClosure F_v).comp τ' =
      τ'.comp (frobeniusAlgEquiv (K := F_v) (L := E_w)).toAlgHom from
    AlgHom.congr_fun hhom y
  refine AlgHom.ext_of_adjoin_eq_top hadj fun z hz ↦ ?_
  rw [Set.mem_singleton_iff.mp hz]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [frobeniusAlgEquiv_apply_of_pow_natCard_pow_eq_self hf hζpow, map_pow]
  apply Subtype.ext
  have hσ_alg : IsArithFrobeniusLift F_v ((absoluteGaloisGroupRestrictEquiv F_v).symm σ) := hσ
  rw [← absoluteGaloisGroupRestrictEquiv_symm_apply_coe F_v σ (τ' ζ)]
  exact isArithFrobeniusLift_iff.mp hσ_alg (τ' ζ : AlgebraicClosure F_v) f hf
    (by rw [← SubmonoidClass.coe_pow, ← map_pow, hζpow])

variable {K} in
private theorem exists_local_arithFrobenius_extending {L : Type*}
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (g_L : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal]
    (hQ_frob : IsArithFrobAt (𝓞 K) g_L w.asIdeal) :
    ∃ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
      (σ : AbsoluteGaloisGroup (v.adicCompletion K)),
      IsSepArithFrobeniusLift (v.adicCompletion K) σ ∧
      ∀ x : L, absoluteGaloisGroupMap τ σ (ι x) = ι (g_L x) := by
  have : IsGalois (v.adicCompletion K) (w.adicCompletion L) :=
    HeightOneSpectrum.isGalois_adicCompletion v w
  have : IsUnramified (v.adicCompletion K) (w.adicCompletion L) :=
    HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
  have hdecomp : HeightOneSpectrum.decompositionHom v w ⟨g_L, hQ_frob.mem_stabilizer⟩ =
      frobeniusAlgEquiv (K := v.adicCompletion K) (L := w.adicCompletion L) :=
    HeightOneSpectrum.decompositionHom_eq_frobeniusAlgEquiv v w hQ_frob
  have : Algebra.IsSeparable (v.adicCompletion K) (w.adicCompletion L) := inferInstance
  let τ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K) :=
    IsSepClosed.lift
  have hKL (x : K) : algebraMap L (w.adicCompletion L) (algebraMap K L x) =
      algebraMap (v.adicCompletion K) (w.adicCompletion L)
        (algebraMap K (v.adicCompletion K) x) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
    exact (HeightOneSpectrum.adicCompletionExtension_coe K L v w x).symm
  have hcomm (x : K) : τ' (algebraMap L (w.adicCompletion L) (algebraMap K L x)) =
      algebraMap K (SeparableClosure (v.adicCompletion K)) x := by
    rw [hKL, τ'.commutes,
      IsScalarTower.algebraMap_apply K (v.adicCompletion K) (SeparableClosure _)]
  let j : L →ₐ[K] SeparableClosure (v.adicCompletion K) :=
    { τ'.toRingHom.comp (algebraMap L (w.adicCompletion L)) with commutes' := hcomm }
  obtain ⟨τ, hτ⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (K := K) ι.fieldRange
    (E := SeparableClosure K) (M := SeparableClosure (v.adicCompletion K))
    (j.comp (ι.equivFieldRange.symm : ι.fieldRange →ₐ[K] L))
  have hτι (x : L) : τ (ι x) = τ' (algebraMap L (w.adicCompletion L) x) :=
    (congrArg (fun φ : ι.fieldRange →ₐ[K] _ ↦ φ (ι.equivFieldRange x)) hτ).trans
      (congrArg j (ι.equivFieldRange.symm_apply_apply x))
  obtain ⟨σ, hσ⟩ := exists_isSepArithFrobeniusLift (v.adicCompletion K)
  refine ⟨τ, σ, hσ, fun x ↦ τ.injective ?_⟩
  change τ (absoluteGaloisGroupMap τ σ (ι x)) = τ (ι (g_L x))
  rw [absoluteGaloisGroupMap_commutes, hτι,
    sepArithFrobeniusLift_commutes_frobeniusAlgEquiv τ' hσ, ← hdecomp,
    HeightOneSpectrum.decompositionHom_algebraMap (v := v) ⟨g_L, hQ_frob.mem_stabilizer⟩ x, ← hτι]

/-- **Profinite Chebotarev topological density (arithmetic Frobenius lifts).** For every finite set
`T` of finite places of `K`, `arithFrobeniusElementSet K T` is dense in `AbsoluteGaloisGroup K`. -/
theorem dense_arithFrobeniusElementSet (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Dense (arithFrobeniusElementSet K T) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨g₀, hg₀⟩
  have hnhds : (fun h : AbsoluteGaloisGroup K ↦ g₀ * h) ⁻¹' U ∈ nhds 1 :=
    (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hg₀)
  obtain ⟨L, hLfin, hLnorm, hLU⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (SeparableClosure K) _).mp hnhds
  have : Algebra.IsSeparable K L :=
    Algebra.isSeparable_tower_bot_of_isSeparable K L (SeparableClosure K)
  have : IsGalois K L := ⟨⟩
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := ⟨⟩
  set g_L : L ≃ₐ[K] L := AlgEquiv.restrictNormalHom L g₀
  have hinf : (NumberField.Chebotarev.frobeniusPrimeSet K L (ConjClasses.mk g_L) \ ↑T).Infinite :=
    (NumberField.Chebotarev.infinite_frobeniusPrimeSet K L (ConjClasses.mk g_L)).sdiff
      T.finite_toSet
  obtain ⟨v, hv_frob, hvT⟩ := hinf.nonempty
  rw [Finset.mem_coe] at hvT
  obtain ⟨Q, hQ_frob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
  let _ : Q.1.IsPrime := Q.2.1; let _ : Q.1.LiesOver v.asIdeal := Q.2.2
  have : Algebra.IsUnramifiedAt (𝓞 K) Q.1 :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv_frob Q.1
  obtain ⟨τ, σ, hσ, hτ_act⟩ := exists_local_arithFrobenius_extending L.val g_L v
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1⟩ hQ_frob
  have hg_mem_fix : g₀⁻¹ * absoluteGaloisGroupMap τ σ ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]; intro z hz
    have hgx : absoluteGaloisGroupMap τ σ z = g₀ z :=
      (hτ_act ⟨z, hz⟩).trans (AlgEquiv.restrictNormal_commutes g₀ L ⟨z, hz⟩)
    calc (g₀⁻¹ * absoluteGaloisGroupMap τ σ) z = g₀⁻¹ (absoluteGaloisGroupMap τ σ z) := rfl
      _ = g₀⁻¹ (g₀ z) := by rw [hgx]
      _ = z := g₀.symm_apply_apply z
  exact ⟨_, by simpa only [Set.mem_preimage, mul_inv_cancel_left] using hLU hg_mem_fix,
    v, hvT, τ, σ, hσ, rfl⟩

/-- **Profinite Chebotarev topological density (geometric Frobenius lifts).** For every finite set
`T` of finite places of `K`, `geomFrobeniusElementSet K T` is dense in `AbsoluteGaloisGroup K`. -/
theorem dense_geomFrobeniusElementSet (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Dense (geomFrobeniusElementSet K T) := by
  have himg : geomFrobeniusElementSet K T =
      (Homeomorph.inv (AbsoluteGaloisGroup K)) '' arithFrobeniusElementSet K T := by
    rw [geomFrobeniusElementSet_eq_inv]; ext g; simp [inv_eq_iff_eq_inv, eq_comm]
  rw [himg]
  exact (Homeomorph.inv (AbsoluteGaloisGroup K)).surjective.denseRange.dense_image
    (Homeomorph.inv (AbsoluteGaloisGroup K)).continuous (dense_arithFrobeniusElementSet K T)

/-- Image of `arithFrobeniusElementSet K T` is dense in `GaloisGroupUnramifiedOutside K S_f`. -/
theorem dense_image_mkUnramifiedOutside_arithFrobeniusElementSet
    (S_f : Set (HeightOneSpectrum (𝓞 K))) (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Dense (mkUnramifiedOutside K S_f '' arithFrobeniusElementSet K T) :=
  (mkUnramifiedOutside_surjective K S_f).denseRange.dense_image
    (mkUnramifiedOutside K S_f).continuous (dense_arithFrobeniusElementSet K T)

/-- Image of `geomFrobeniusElementSet K T` is dense in `GaloisGroupUnramifiedOutside K S_f`. -/
theorem dense_image_mkUnramifiedOutside_geomFrobeniusElementSet
    (S_f : Set (HeightOneSpectrum (𝓞 K))) (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Dense (mkUnramifiedOutside K S_f '' geomFrobeniusElementSet K T) :=
  (mkUnramifiedOutside_surjective K S_f).denseRange.dense_image
    (mkUnramifiedOutside K S_f).continuous (dense_geomFrobeniusElementSet K T)
end ProfiniteChebotarevDensity

end NumberTheory.Galois

/-! ### 5. Explicit cyclotomic separation of arithmetic and geometric Artin symbols -/

namespace NumberField
section CyclotomicFiveWitness

local instance instNeZeroFiveRat : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩

local instance instCyclotomicFiveRat : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
  CyclotomicField.isCyclotomicExtension 5 ℚ

local instance instIsGaloisRatCyclotomicFive : IsGalois ℚ (CyclotomicField 5 ℚ) :=
  IsCyclotomicExtension.isGalois {5} ℚ (CyclotomicField 5 ℚ)

/-- The height-one prime `(2)` of `𝓞 ℚ` corresponding to the rational prime `2`. -/
def ratPrimeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩

/-- The underlying ideal of `ratPrimeTwo` is `Ideal.span {(2 : 𝓞 ℚ)}`. -/
@[simp] theorem ratPrimeTwo_asIdeal : ratPrimeTwo.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
  rw [ratPrimeTwo, Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator]
  have hgen : (Rat.HeightOneSpectrum.natGenerator
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) |>.symm ⟨2, Nat.prime_two⟩) : ℕ) = 2 :=
    congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨2, Nat.prime_two⟩)
  rw [hgen]; norm_num

/-- `Ideal.absNorm ratPrimeTwo.asIdeal = 2`. -/
theorem absNorm_ratPrimeTwo : Ideal.absNorm ratPrimeTwo.asIdeal = 2 := by
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal, ratPrimeTwo]
  exact congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨2, Nat.prime_two⟩)

/-- Every prime of `𝓞 (CyclotomicField 5 ℚ)` lying over `(2)` is unramified over `𝓞 ℚ`. -/
theorem isUnramifiedAt_cyclotomic_five_two
    (Q : Ideal (𝓞 (CyclotomicField 5 ℚ))) [Q.IsPrime] [Q.LiesOver ratPrimeTwo.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
  have hm : ((5 : ℕ) : 𝓞 ℚ) ∉ ratPrimeTwo.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, absNorm_ratPrimeTwo]; decide
  exact IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem (CyclotomicField 5 ℚ) 5 hm Q

/-- Explicit evaluation of the arithmetic and geometric Artin symbols of `(2)` in
`CyclotomicField 5 ℚ / ℚ`: the arithmetic Artin symbol acts on primitive fifth roots via
`ζ₅ ↦ ζ₅²`, whereas the geometric Artin symbol acts via `ζ₅ ↦ ζ₅³`. -/
theorem cyclotomic_five_two_artinSymbol_and_geomArtinSymbol :
    ∃ σ₂ σ₃ : CyclotomicField 5 ℚ ≃ₐ[ℚ] CyclotomicField 5 ℚ,
      (∀ ζ : CyclotomicField 5 ℚ, IsPrimitiveRoot ζ 5 → σ₂ ζ = ζ ^ 2 ∧ σ₃ ζ = ζ ^ 3) ∧
      artinSymbol ratPrimeTwo.asIdeal
        (fun Q _ _ ↦ isUnramifiedAt_cyclotomic_five_two Q) = ConjClasses.mk σ₂ ∧
      geomArtinSymbol ratPrimeTwo.asIdeal
        (fun Q _ _ ↦ isUnramifiedAt_cyclotomic_five_two Q) = ConjClasses.mk σ₃ ∧
      ConjClasses.mk σ₂ ≠ ConjClasses.mk σ₃ := by
  let u₂ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let u₃ : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩
  have hu_inv : u₂⁻¹ = u₃ := rfl
  have hu_ne : u₂ ≠ u₃ := by intro h; have := congrArg Units.val h; revert this; decide
  let σ₂ := (IsCyclotomicExtension.Rat.galEquivZMod 5 (CyclotomicField 5 ℚ)).symm u₂
  let σ₃ := (IsCyclotomicExtension.Rat.galEquivZMod 5 (CyclotomicField 5 ℚ)).symm u₃
  have hm : ((5 : ℕ) : 𝓞 ℚ) ∉ ratPrimeTwo.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, absNorm_ratPrimeTwo]; decide
  have hfrob : ratPrimeTwo ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ (CyclotomicField 5 ℚ)
      (ConjClasses.mk σ₂) := by
    rw [NumberField.Chebotarev.mem_frobeniusPrimeSet_galEquivZMod_symm_iff (CyclotomicField 5 ℚ)
      5 hm u₂, absNorm_ratPrimeTwo]; rfl
  have hartin : artinSymbol ratPrimeTwo.asIdeal
      (fun Q _ _ ↦ isUnramifiedAt_cyclotomic_five_two Q) = ConjClasses.mk σ₂ :=
    (NumberField.Chebotarev.mem_frobeniusPrimeSet_iff_artinSymbol_eq
      (fun Q _ _ ↦ isUnramifiedAt_cyclotomic_five_two Q) (ConjClasses.mk σ₂)).mp hfrob
  have hσ_inv : σ₂⁻¹ = σ₃ := by
    change ((IsCyclotomicExtension.Rat.galEquivZMod 5 (CyclotomicField 5 ℚ)).symm u₂)⁻¹ = _
    rw [← map_inv, hu_inv]
  have hgeom : geomArtinSymbol ratPrimeTwo.asIdeal
      (fun Q _ _ ↦ isUnramifiedAt_cyclotomic_five_two Q) = ConjClasses.mk σ₃ := by
    rw [geomArtinSymbol_def, hartin, ConjClasses.inv_mk, hσ_inv]
  refine ⟨σ₂, σ₃, fun ζ hζ ↦ ⟨?_, ?_⟩, hartin, hgeom, ?_⟩
  · have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 5 (CyclotomicField 5 ℚ)
      ((IsCyclotomicExtension.Rat.galEquivZMod 5 (CyclotomicField 5 ℚ)).symm u₂) hζ.pow_eq_one
    rwa [MulEquiv.apply_symm_apply] at h
  · have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 5 (CyclotomicField 5 ℚ)
      ((IsCyclotomicExtension.Rat.galEquivZMod 5 (CyclotomicField 5 ℚ)).symm u₃) hζ.pow_eq_one
    rwa [MulEquiv.apply_symm_apply] at h
  · intro heq
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
    have hcomm := congrArg (IsCyclotomicExtension.Rat.galEquivZMod 5 (CyclotomicField 5 ℚ)) hc
    dsimp only [σ₂, σ₃] at hcomm
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      mul_right_comm, mul_inv_cancel, one_mul] at hcomm
    exact hu_ne hcomm

/-- In `CyclotomicField 5 ℚ / ℚ`, the arithmetic and geometric Artin symbols at `(2)` are
distinct. -/
theorem artinSymbol_ne_geomArtinSymbol_cyclotomic_five_two :
    artinSymbol (L := CyclotomicField 5 ℚ) ratPrimeTwo.asIdeal
      (fun Q _ _ ↦ isUnramifiedAt_cyclotomic_five_two Q) ≠
    geomArtinSymbol (L := CyclotomicField 5 ℚ) ratPrimeTwo.asIdeal
      (fun Q _ _ ↦ isUnramifiedAt_cyclotomic_five_two Q) := by
  obtain ⟨σ₂, σ₃, -, hartin, hgeom, hne⟩ := cyclotomic_five_two_artinSymbol_and_geomArtinSymbol
  rwa [hartin, hgeom]
end CyclotomicFiveWitness
end NumberField

end
