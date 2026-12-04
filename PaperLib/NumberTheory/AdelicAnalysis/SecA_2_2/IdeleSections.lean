/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_2.RatIdeles
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_2.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Extension, relative norms, and continuous homomorphic sections to the idelic norm

This module bundles the global idelic and idele-class norms as continuous homomorphisms, proves
closedness of the adele and idele extension embeddings `𝔸_K → 𝔸_L` and `i_{L/K} : 𝕀_K →ₜ* 𝕀_L`,
records the commutative norm-compatibility diagram `(‖·‖_K) ∘ N_{L/K} = ‖·‖_L` and the identities
`N_{L/K} ∘ i_{L/K} = (·)^[L : K]` on ideles and idele classes, establishes openness and local
compactness of the `S_∞`-ideles `sIdeles F ∅` (`GL_1(𝔸_{F, S_∞})`), characterizes the positive-real
ray subgroup `T_{v₀} ⊆ F_{v₀}ˣ` (`NumberField.InfinitePlace.completionNormSectionSubgroup`),
constructs the canonical (`s_F`) and diagonal (`s_{F, δ}`) continuous homomorphic sections to
`‖·‖_F`, and records the coordinate and closed-embedding APIs for `ideleNormSection F v₀`
(`s_{F, v₀}`).

## Main declarations

* `NumberField.isClosedEmbedding_adeleExtension` and
  `NumberField.InfinitePlace.continuous_ideleInfiniteCoord`: topological properties of extensions
  and archimedean coordinate projections.
* `NumberField.InfinitePlace.isClosedEmbedding_completionNormSection`,
  `NumberField.InfinitePlace.completionNormSectionSubgroup`, and
  `NumberField.InfinitePlace.completionNormSectionEquiv`: the closed locally compact subgroup
  `T_{v₀} ⊆ F_{v₀}ˣ` and the isomorphism `ℝ>0 ≃ₜ* T_{v₀}`.
* `GlobalNumberFields.ideleNormContinuous` and `GlobalNumberFields.ideleClassNormContinuous`:
  bundled continuous norm homomorphisms, with `ideleNormContinuous_comp_ideleNormMap` and
  `ideleClassNormContinuous_comp_ideleClassNormMap`.
* `GlobalNumberFields.ideleExtensionContinuous`, `GlobalNumberFields.ideleClassExtensionContinuous`,
  `GlobalNumberFields.isClosedEmbedding_ideleExtension`,
  `GlobalNumberFields.ideleNormMap_comp_ideleExtension`, and
  `GlobalNumberFields.ideleClassNormMap_comp_ideleClassExtension`: closed extension of ideles and
  its composition with relative norms.
* `GlobalNumberFields.isOpen_sIdeles_empty` and
  `GlobalNumberFields.locallyCompactSpace_sIdeles_empty`: openness and local compactness of
  `GL_1(𝔸_{F, S_∞})` inside `𝕀_F`.
* `GlobalNumberFields.canonicalIdeleNormSection` and
  `GlobalNumberFields.canonicalIdeleClassNormSection`: the canonical section `s_F`.
* `GlobalNumberFields.isClosedEmbedding_ofCompletion` and
  `GlobalNumberFields.isClosedEmbedding_ideleNormSection`: closed-embedding and coordinate APIs for
  `TauCeti.GlobalNumberFields.ideleNormSection` (`s_{F, v₀}`).
* `GlobalNumberFields.diagonalIdeleNormSection`,
  `GlobalNumberFields.diagonalIdeleNormSectionToSIdeles`, and
  `GlobalNumberFields.diagonalIdeleClassNormSection`: the diagonal section `s_{F, δ}`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
open TauCeti TauCeti.GlobalNumberFields
open scoped NNReal TensorProduct AdeleExtension

/-! ### Closed adele extension, coordinate projections, and the local ray subgroup `T_{v₀}` -/

namespace NumberField

/-- **Extension of adeles is a closed embedding**: `𝔸_K → 𝔸_L` identifies `𝔸_K` with the closed
subspace `𝔸_K ⊗ 1` of `𝔸_K ⊗[K] L ≃ 𝔸_L`. -/
theorem isClosedEmbedding_adeleExtension (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    Topology.IsClosedEmbedding (adeleExtension (𝓞 K) K (𝓞 L) L) := by
  classical
  let instTop : TopologicalSpace (AdeleRing (𝓞 K) K ⊗[K] L) :=
    moduleTopology (AdeleRing (𝓞 K) K) (AdeleRing (𝓞 K) K ⊗[K] L)
  have instModTop : IsModuleTopology (AdeleRing (𝓞 K) K) (AdeleRing (𝓞 K) K ⊗[K] L) := ⟨rfl⟩
  let e := adeleBaseChangeEquiv K L
  let b := Module.finBasis K L
  let B := b.baseChange (AdeleRing (𝓞 K) K)
  let coord : (AdeleRing (𝓞 K) K ⊗[K] L) ≃L[AdeleRing (𝓞 K) K]
      (Fin (Module.finrank K L) → AdeleRing (𝓞 K) K) :=
    B.equivFun.toContinuousLinearEquivOfIsModuleTopology
  have h1 : (1 : L) ≠ 0 := one_ne_zero
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr 1 i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h1 (b.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
  let f : AdeleRing (𝓞 K) K → (AdeleRing (𝓞 K) K ⊗[K] L) := fun a ↦ a ⊗ₜ[K] (1 : L)
  have hf_eq : (adeleExtension (𝓞 K) K (𝓞 L) L : AdeleRing (𝓞 K) K → AdeleRing (𝓞 L) L) =
      e ∘ f :=
    funext fun a ↦ (adeleBaseChangeEquiv_tmul_one K L a).symm
  rw [hf_eq]
  refine e.toHomeomorph.isClosedEmbedding.comp ?_
  refine (Topology.IsClosedEmbedding.of_comp_iff coord.toHomeomorph.isClosedEmbedding).mp ?_
  let c : Fin (Module.finrank K L) → AdeleRing (𝓞 K) K :=
    fun i ↦ algebraMap K (AdeleRing (𝓞 K) K) (b.repr 1 i)
  have hcf (a : AdeleRing (𝓞 K) K) (i : Fin (Module.finrank K L)) :
      coord (f a) i = a * c i := by
    have hsum : (1 : L) = ∑ j, b.repr 1 j • b j := (b.sum_repr 1).symm
    have htmul : a ⊗ₜ[K] (1 : L) = ∑ j, (a * c j) • B j := by
      conv_lhs => rw [hsum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm (c j) a,
        Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hcoord_eq : coord (f a) = B.equivFun (a ⊗ₜ[K] (1 : L)) := by simp [coord, f]
    rw [hcoord_eq, htmul, map_sum, Finset.sum_apply]
    simp [B.equivFun_apply, B.repr_self, Finsupp.single_apply]
  let g : (Fin (Module.finrank K L) → AdeleRing (𝓞 K) K) → AdeleRing (𝓞 K) K :=
    fun v ↦ v i₀ * algebraMap K (AdeleRing (𝓞 K) K) (b.repr 1 i₀)⁻¹
  have hg_cont : Continuous g := (continuous_apply i₀).mul continuous_const
  have hgf : Function.LeftInverse g (coord ∘ f) := by
    intro a
    simp only [g, Function.comp_apply, hcf, c, mul_assoc, ← map_mul, mul_inv_cancel₀ hi₀,
      map_one, mul_one]
  have hf_cont : Continuous f := by
    have hfe : f = e.symm ∘ adeleExtension (𝓞 K) K (𝓞 L) L := by
      funext a
      apply e.toHomeomorph.injective
      change e (a ⊗ₜ[K] 1) = e (e.symm (adeleExtension (𝓞 K) K (𝓞 L) L a))
      rw [adeleBaseChangeEquiv_tmul_one, ContinuousAlgEquiv.apply_symm_apply]
    rw [hfe]
    exact e.symm.continuous.comp (continuous_adeleExtension (𝓞 K) K (𝓞 L) L)
  exact hgf.isClosedEmbedding hg_cont (coord.continuous.comp hf_cont)

namespace InfinitePlace

/-- Continuity of the coordinate projection `w.ideleInfiniteCoord : 𝕀_K → K_wˣ` at an
archimedean place `w`. -/
theorem continuous_ideleInfiniteCoord (R : Type*) [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (w : InfinitePlace K) :
    Continuous (w.ideleInfiniteCoord : IdeleGroup R K → w.Completionˣ) := by
  have h1 : Continuous fun x : IdeleGroup R K ↦ (w.ideleInfiniteCoord x : w.Completion) := by
    have heq : (fun x : IdeleGroup R K ↦ (w.ideleInfiniteCoord x : w.Completion)) =
        fun x : IdeleGroup R K ↦ ((x : AdeleRing R K).1 w) :=
      funext fun x ↦ InfinitePlace.coe_ideleInfiniteCoord w x
    rw [heq]
    exact (continuous_apply w).comp (continuous_fst.comp Units.continuous_val)
  have h2 : Continuous fun x : IdeleGroup R K ↦
      (((w.ideleInfiniteCoord x)⁻¹ : w.Completionˣ) : w.Completion) := by
    have heq : (fun x : IdeleGroup R K ↦
          (((w.ideleInfiniteCoord x)⁻¹ : w.Completionˣ) : w.Completion)) =
        fun x : IdeleGroup R K ↦ (w.ideleInfiniteCoord x⁻¹ : w.Completion) := by
      funext x
      rw [map_inv]
    rw [heq]
    exact h1.comp continuous_inv
  exact Units.continuous_iff.mpr ⟨h1, h2⟩

section CompletionNormSection

variable {F : Type*} [Field F]

private def completionAbsUnitsHom (v₀ : InfinitePlace F) : v₀.Completionˣ →ₜ* ℝ≥0ˣ :=
  let φ : v₀.Completionˣ →* ℝ≥0 :=
    { toFun u := Real.toNNReal (completionNormalizedAbsValue v₀ u)
      map_one' := by simp
      map_mul' x y := by
        rw [Units.val_mul, map_mul,
          Real.toNNReal_mul (by simp [completionNormalizedAbsValue_apply])] }
  { toMonoidHom := MonoidHom.toHomUnits φ
    continuous_toFun := by
      have h : Continuous φ :=
        continuous_real_toNNReal.comp
          ((continuous_completionNormalizedAbsValue v₀).comp Units.continuous_val)
      refine Units.continuous_iff.mpr ⟨h, (h.comp continuous_inv).congr fun u ↦ ?_⟩
      change φ u⁻¹ = (((MonoidHom.toHomUnits φ u)⁻¹ : ℝ≥0ˣ) : ℝ≥0)
      rw [← map_inv]
      rfl }

private theorem coe_completionAbsUnitsHom (v₀ : InfinitePlace F) (u : v₀.Completionˣ) :
    ((completionAbsUnitsHom v₀ u : ℝ≥0ˣ) : ℝ) = completionNormalizedAbsValue v₀ u :=
  Real.coe_toNNReal _ (by simp [completionNormalizedAbsValue_apply])

/-- The local positive-real section `completionNormSection v₀ : ℝ>0 →ₜ* F_{v₀}ˣ` is a closed
topological embedding onto its image `T_{v₀} ⊆ F_{v₀}ˣ`. -/
theorem isClosedEmbedding_completionNormSection (v₀ : InfinitePlace F) :
    Topology.IsClosedEmbedding (completionNormSection v₀) := by
  have hleft : Function.LeftInverse (completionAbsUnitsHom v₀) (completionNormSection v₀) :=
    fun t ↦ Units.ext <| NNReal.eq <| by
      rw [coe_completionAbsUnitsHom, completionNormalizedAbsValue_completionNormSection]
  exact hleft.isClosedEmbedding (completionAbsUnitsHom v₀).continuous
    (completionNormSection v₀).continuous

/-- The closed subgroup `T_{v₀} ⊆ F_{v₀}ˣ` given by the range of `completionNormSection v₀`
(the positive real ray inside the archimedean completion `F_{v₀}ˣ`). -/
def completionNormSectionSubgroup (v₀ : InfinitePlace F) : Subgroup v₀.Completionˣ :=
  (completionNormSection v₀).toMonoidHom.range

/-- Membership in `completionNormSectionSubgroup v₀` means being of the form
`completionNormSection v₀ t` for some `t : ℝ≥0ˣ`. -/
@[simp]
theorem mem_completionNormSectionSubgroup_iff (v₀ : InfinitePlace F) (u : v₀.Completionˣ) :
    u ∈ completionNormSectionSubgroup v₀ ↔ ∃ t : ℝ≥0ˣ, completionNormSection v₀ t = u :=
  Iff.rfl

/-- The subgroup `completionNormSectionSubgroup v₀` (`T_{v₀} ⊆ F_{v₀}ˣ`) is closed. -/
theorem isClosed_completionNormSectionSubgroup (v₀ : InfinitePlace F) :
    IsClosed (completionNormSectionSubgroup v₀ : Set v₀.Completionˣ) :=
  (isClosedEmbedding_completionNormSection v₀).isClosed_range

/-- The subgroup `completionNormSectionSubgroup v₀` (`T_{v₀} ⊆ F_{v₀}ˣ`) is locally compact. -/
theorem locallyCompactSpace_completionNormSectionSubgroup (v₀ : InfinitePlace F) :
    LocallyCompactSpace (completionNormSectionSubgroup v₀) :=
  (isClosed_completionNormSectionSubgroup v₀).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The topological group isomorphism `ℝ>0 ≃ₜ* T_{v₀}` between `ℝ≥0ˣ` and the positive-real
subgroup `completionNormSectionSubgroup v₀ ⊆ F_{v₀}ˣ`. -/
def completionNormSectionEquiv (v₀ : InfinitePlace F) :
    ℝ≥0ˣ ≃ₜ* completionNormSectionSubgroup v₀ where
  toFun t := ⟨completionNormSection v₀ t, t, rfl⟩
  invFun u := completionAbsUnitsHom v₀ u.1
  left_inv t := Units.ext <| NNReal.eq <| by
    rw [coe_completionAbsUnitsHom, completionNormalizedAbsValue_completionNormSection]
  right_inv u := by
    obtain ⟨t, ht⟩ := (mem_completionNormSectionSubgroup_iff v₀ u.1).mp u.2
    apply Subtype.ext
    dsimp only
    have h : completionAbsUnitsHom v₀ u.1 = t := Units.ext <| NNReal.eq <| by
      rw [coe_completionAbsUnitsHom, ← ht, completionNormalizedAbsValue_completionNormSection]
    rw [h, ht]
  map_mul' x y := Subtype.ext (map_mul (completionNormSection v₀) x y)
  continuous_toFun := (completionNormSection v₀).continuous.subtype_mk fun t ↦ ⟨t, rfl⟩
  continuous_invFun := (completionAbsUnitsHom v₀).continuous.comp continuous_subtype_val

/-- Underlying completion unit of `completionNormSectionEquiv v₀ t` is
`completionNormSection v₀ t`. -/
@[simp]
theorem coe_completionNormSectionEquiv (v₀ : InfinitePlace F) (t : ℝ≥0ˣ) :
    (completionNormSectionEquiv v₀ t : v₀.Completionˣ) = completionNormSection v₀ t :=
  (rfl)

/-- Real value of `(completionNormSectionEquiv v₀).symm u` is
`completionNormalizedAbsValue v₀ (u.1 : v₀.Completion)`. -/
@[simp]
theorem completionNormSectionEquiv_symm_apply (v₀ : InfinitePlace F)
    (u : completionNormSectionSubgroup v₀) :
    (((completionNormSectionEquiv v₀).symm u : ℝ≥0ˣ) : ℝ) =
      completionNormalizedAbsValue v₀ (u.1 : v₀.Completion) :=
  coe_completionAbsUnitsHom v₀ u.1

end CompletionNormSection

end InfinitePlace

end NumberField

namespace GlobalNumberFields

/-- Continuity of the projection `𝕀_K → (𝔸_{K, f})ˣ` onto the finite idele group. -/
private theorem continuous_toFiniteIdele (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    Continuous (IdeleGroup.toFiniteIdele R K) := by
  have hval : Continuous fun x : IdeleGroup R K ↦
      (IdeleGroup.toFiniteIdele R K x : FiniteAdeleRing R K) := by
    have heq : (fun x : IdeleGroup R K ↦
          (IdeleGroup.toFiniteIdele R K x : FiniteAdeleRing R K)) =
        fun x : IdeleGroup R K ↦ (x : AdeleRing R K).2 :=
      funext fun x ↦ IdeleGroup.coe_toFiniteIdele R K x
    rw [heq]
    exact continuous_snd.comp Units.continuous_val
  have hinv : Continuous fun x : IdeleGroup R K ↦
      (((IdeleGroup.toFiniteIdele R K x)⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) := by
    have heq : (fun x : IdeleGroup R K ↦
          (((IdeleGroup.toFiniteIdele R K x)⁻¹ : (FiniteAdeleRing R K)ˣ) :
            FiniteAdeleRing R K)) =
        fun x : IdeleGroup R K ↦
          (IdeleGroup.toFiniteIdele R K x⁻¹ : FiniteAdeleRing R K) := by
      funext x
      rw [map_inv]
    rw [heq]
    exact hval.comp continuous_inv
  exact Units.continuous_iff.mpr ⟨hval, hinv⟩

/-! ### Bundled continuous norms, relative norm compatibility, and closedness of extension -/

section ExtensionAndNorm

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The global idelic norm `‖·‖_K : 𝕀_K →ₜ* ℝ>0`** as a bundled continuous homomorphism of
Hausdorff locally compact abelian groups. -/
def ideleNormContinuous : IdeleGroup (𝓞 K) K →ₜ* ℝ≥0ˣ where
  toMonoidHom := ideleNorm
  continuous_toFun := continuous_ideleNorm

/-- Evaluation of `ideleNormContinuous`. -/
@[simp]
theorem ideleNormContinuous_apply (x : IdeleGroup (𝓞 K) K) :
    ideleNormContinuous K x = ideleNorm x :=
  (rfl)

/-- **The idele-class norm `‖·‖_K : C_K →ₜ* ℝ>0`** as a bundled continuous homomorphism of
Hausdorff locally compact abelian groups. -/
def ideleClassNormContinuous : IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ where
  toMonoidHom := ideleClassNorm
  continuous_toFun := continuous_ideleClassNorm

/-- Evaluation of `ideleClassNormContinuous`. -/
@[simp]
theorem ideleClassNormContinuous_apply (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormContinuous K c = ideleClassNorm c :=
  (rfl)

/-- **Commutativity of the relative norm diagram on ideles**: for any extension of number fields
`L/K` (in particular `K = ℚ`, `L = F`), `(‖·‖_K) ∘ N_{L/K} = ‖·‖_L` as continuous homomorphisms
`𝕀_L →ₜ* ℝ>0`. -/
@[simp]
theorem ideleNormContinuous_comp_ideleNormMap :
    (ideleNormContinuous K).comp (ideleNormMap K L) = ideleNormContinuous L := by
  ext x : 1
  exact ideleNorm_ideleNormMap x

/-- **Commutativity of the relative norm diagram on idele classes**: `(‖·‖_K) ∘ N_{L/K} = ‖·‖_L`
as continuous homomorphisms `C_L →ₜ* ℝ>0`. -/
@[simp]
theorem ideleClassNormContinuous_comp_ideleClassNormMap :
    (ideleClassNormContinuous K).comp (ideleClassNormMap K L) = ideleClassNormContinuous L := by
  ext c : 1
  exact ideleClassNorm_ideleClassNormMap c

/-- **The extension map of ideles `i_{L/K} : 𝕀_K →ₜ* 𝕀_L`** as a bundled continuous homomorphism.
-/
def ideleExtensionContinuous : IdeleGroup (𝓞 K) K →ₜ* IdeleGroup (𝓞 L) L where
  toMonoidHom := ideleExtension K L
  continuous_toFun := continuous_ideleExtension K L

/-- Underlying evaluation of `ideleExtensionContinuous`. -/
@[simp]
theorem ideleExtensionContinuous_apply (x : IdeleGroup (𝓞 K) K) :
    ideleExtensionContinuous K L x = ideleExtension K L x :=
  (rfl)

/-- **The extension map of idele classes `i_{L/K} : C_K →ₜ* C_L`** as a bundled continuous
homomorphism. -/
def ideleClassExtensionContinuous : IdeleClassGroup (𝓞 K) K →ₜ* IdeleClassGroup (𝓞 L) L where
  toMonoidHom := ideleClassExtension K L
  continuous_toFun := continuous_ideleClassExtension K L

/-- Underlying evaluation of `ideleClassExtensionContinuous`. -/
@[simp]
theorem ideleClassExtensionContinuous_apply (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtensionContinuous K L c = ideleClassExtension K L c :=
  (rfl)

/-- **Closed embedding of ideles**: the canonical continuous homomorphism `i_{L/K} : 𝕀_K →ₜ* 𝕀_L`
is a closed topological embedding (hence injective and closed). -/
theorem isClosedEmbedding_ideleExtension :
    Topology.IsClosedEmbedding (ideleExtension K L) := by
  have heq : (ideleExtension K L : IdeleGroup (𝓞 K) K → IdeleGroup (𝓞 L) L) =
      Units.map (adeleExtension (𝓞 K) K (𝓞 L) L).toMonoidHom := by
    funext x
    apply Units.ext
    rw [coe_ideleExtension]
    rfl
  rw [heq]
  exact (isClosedEmbedding_adeleExtension K L).units_map

/-- **Composition of relative norm and extension**: for any extension of number fields `L/K`
(in particular `K = ℚ`, `L = F`), `N_{L/K} ∘ i_{L/K} = (·)^[L : K]` as continuous endomorphisms
of `𝕀_K`. -/
theorem ideleNormMap_comp_ideleExtension :
    (ideleNormMap K L).comp (ideleExtensionContinuous K L) =
      powContinuousMonoidHom (IdeleGroup (𝓞 K) K) (Module.finrank K L) := by
  ext x : 1
  simp

/-- **Composition of relative norm and extension on idele classes**:
`N_{L/K} ∘ i_{L/K} = (·)^[L : K]` as continuous endomorphisms of `C_K`. -/
theorem ideleClassNormMap_comp_ideleClassExtension :
    (ideleClassNormMap K L).comp (ideleClassExtensionContinuous K L) =
      powContinuousMonoidHom (IdeleClassGroup (𝓞 K) K) (Module.finrank K L) := by
  ext c : 1
  simp

/-- Extension of ideles raises the global idelic norm to the field degree `[L : K]` as continuous
homomorphisms `𝕀_K →ₜ* ℝ>0`. -/
@[simp]
theorem ideleNormContinuous_comp_ideleExtensionContinuous :
    (ideleNormContinuous L).comp (ideleExtensionContinuous K L) =
      (nnrealUnitsRpowHom (Module.finrank K L : ℝ)).comp (ideleNormContinuous K) := by
  ext x : 1
  simp

end ExtensionAndNorm

/-! ### Openness of `S_∞`-ideles and three continuous homomorphic sections to `‖·‖_F` -/

section Sections

variable (F : Type*) [Field F] [NumberField F]

/-- Membership in `sIdeles F ∅` (`GL_1(𝔸_{F, S_∞})`) is equivalent to the finite idele component
lying in `FiniteAdeleRing.integralUnits (𝓞 F) F`. -/
theorem mem_sIdeles_empty_iff {x : IdeleGroup (𝓞 F) F} :
    x ∈ sIdeles (K := ℚ) F (∅ : Set (HeightOneSpectrum (𝓞 ℚ))) ↔
      IdeleGroup.toFiniteIdele (𝓞 F) F x ∈ FiniteAdeleRing.integralUnits (𝓞 F) F := by
  simp only [mem_sIdeles_iff, Set.mem_empty_iff_false, not_false_eq_true, forall_true_left,
    FiniteAdeleRing.mem_integralUnits_iff, IdeleGroup.coe_toFiniteIdele,
    HeightOneSpectrum.coe_ideleFiniteCoord]

/-- **The `S_∞`-ideles `GL_1(𝔸_{F, S_∞})` (`sIdeles F ∅`) form an open subgroup of `𝕀_F`.** -/
theorem isOpen_sIdeles_empty :
    IsOpen
      (sIdeles (K := ℚ) F (∅ : Set (HeightOneSpectrum (𝓞 ℚ))) : Set (IdeleGroup (𝓞 F) F)) := by
  have hpre :
      (sIdeles (K := ℚ) F (∅ : Set (HeightOneSpectrum (𝓞 ℚ))) : Set (IdeleGroup (𝓞 F) F)) =
        IdeleGroup.toFiniteIdele (𝓞 F) F ⁻¹'
          (FiniteAdeleRing.integralUnits (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)ˣ) :=
    Set.ext fun _ ↦ mem_sIdeles_empty_iff F
  rw [hpre]
  exact (TauCeti.isOpen_integralUnits (𝓞 F) F).preimage
    (continuous_toFiniteIdele (𝓞 F) F)

/-- Being an open (hence closed) subgroup of `𝕀_F`, `sIdeles F ∅` (`GL_1(𝔸_{F, S_∞})`) is locally
compact in its subspace topology. -/
theorem locallyCompactSpace_sIdeles_empty :
    LocallyCompactSpace (sIdeles (K := ℚ) F (∅ : Set (HeightOneSpectrum (𝓞 ℚ)))) :=
  (Subgroup.isClosed_of_isOpen _
    (isOpen_sIdeles_empty F)).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-! #### The canonical section `s_F` -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- **The canonical section `s_F`**: for a number field `F`, the canonical diagonal continuous
homomorphic section `s_F : ℝ>0 →ₜ* 𝕀_F` (satisfying `s_F = i_F ∘ s_ℚ ∘ (·)^(1/[F : ℚ])`),
unified onto `NumberField.AdelicTheta.canonicalIdeleNormSection`. -/
abbrev canonicalIdeleNormSection : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F :=
  NumberField.AdelicTheta.canonicalIdeleNormSection F

/-- **Explicit archimedean coordinates of `s_F`**: for each archimedean place `v` of `F`, the
`v`-coordinate of `s_F(t)` is the positive real number `t^(1/[F : ℚ])` inside `F_v`. -/
theorem coe_ideleInfiniteCoord_canonicalIdeleNormSection (v : InfinitePlace F) (t : ℝ≥0ˣ) :
    (v.ideleInfiniteCoord (canonicalIdeleNormSection F t) : v.Completion) =
      Completion.ofReal v (((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ F : ℝ)⁻¹)) := by
  rw [InfinitePlace.coe_ideleInfiniteCoord, ← NumberField.AdelicTheta.coe_toInfiniteIdele,
    canonicalIdeleNormSection, NumberField.AdelicTheta.toInfiniteIdele_canonicalIdeleNormSection,
    NumberField.AdelicTheta.coe_canonicalInfiniteNormSection_apply, NNReal.coe_rpow]

/-- Archimedean adele component of `canonicalIdeleNormSection F t` at `v`. -/
@[simp]
theorem fst_apply_canonicalIdeleNormSection (v : InfinitePlace F) (t : ℝ≥0ˣ) :
    (canonicalIdeleNormSection F t : AdeleRing (𝓞 F) F).1 v =
      Completion.ofReal v (((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ F : ℝ)⁻¹)) := by
  rw [← InfinitePlace.coe_ideleInfiniteCoord, coe_ideleInfiniteCoord_canonicalIdeleNormSection]

/-- **Explicit non-archimedean coordinates of `s_F`**: for each non-archimedean place `v` of `F`,
the `v`-coordinate of `s_F(t)` is `1`. -/
@[simp]
theorem ideleFiniteCoord_canonicalIdeleNormSection (v : HeightOneSpectrum (𝓞 F)) (t : ℝ≥0ˣ) :
    v.ideleFiniteCoord (canonicalIdeleNormSection F t) = 1 := by
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele,
    canonicalIdeleNormSection, NumberField.AdelicTheta.toFiniteIdele_canonicalIdeleNormSection,
    Units.val_one, FiniteAdeleRing.one_apply, Units.val_one]

/-- Defining formula for `canonicalIdeleNormSection`:
`s_F(t) = i_{F/ℚ}(s_ℚ(t^(1/[F : ℚ])))`. -/
theorem canonicalIdeleNormSection_apply (t : ℝ≥0ˣ) :
    canonicalIdeleNormSection F t =
      ideleExtension ℚ F
        (ratCanonicalIdeleNormSection (nnrealUnitsRpowHom ((Module.finrank ℚ F : ℝ)⁻¹) t)) := by
  refine IdeleGroup.ext (fun v ↦ Units.ext ?_) (fun v ↦ ?_)
  · rw [coe_ideleInfiniteCoord_canonicalIdeleNormSection, ideleInfiniteCoord_ideleExtension,
      Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      coe_ideleInfiniteCoord_ratCanonicalIdeleNormSection, coe_nnrealUnitsRpowHom,
      NNReal.coe_rpow, eq_comm, Completion.eq_ofReal_iff]
    have hmap_real (r : ℝ) :
        Completion.extensionEmbedding v
          (AbsoluteValue.Completion.map (v.comap (algebraMap ℚ F)).1 v.1
            (Completion.ofReal (v.comap (algebraMap ℚ F)) r)) = r := by
      have hcont : Continuous fun x : ℝ ↦
          Completion.extensionEmbedding v
            (AbsoluteValue.Completion.map (v.comap (algebraMap ℚ F)).1 v.1
              (Completion.ofReal (v.comap (algebraMap ℚ F)) x)) :=
        (Completion.isometry_extensionEmbedding v).continuous.comp <|
          (AbsoluteValue.Completion.continuous_map _ v.1).comp (Completion.continuous_ofReal _)
      have hrat (q : ℚ) :
          Completion.extensionEmbedding v
            (AbsoluteValue.Completion.map (v.comap (algebraMap ℚ F)).1 v.1
              (Completion.ofReal (v.comap (algebraMap ℚ F)) (q : ℝ))) = (q : ℂ) := by
        have hofReal_q :
            (q : (v.comap (algebraMap ℚ F)).Completion) =
              Completion.ofReal (v.comap (algebraMap ℚ F)) (q : ℝ) := by
          rw [Completion.eq_ofReal_iff]
          simp [map_ratCast]
        rw [← hofReal_q]
        have hmap_q :
            AbsoluteValue.Completion.map (v.comap (algebraMap ℚ F)).1 v.1
              (q : (v.comap (algebraMap ℚ F)).Completion) = (q : v.Completion) :=
          map_ratCast (AbsoluteValue.Completion.map (v.comap (algebraMap ℚ F)).1 v.1) q
        rw [hmap_q, map_ratCast]
      exact congrFun (Rat.denseRange_cast.equalizer hcont Complex.continuous_ofReal
        (funext fun q ↦ hrat q)) r
    exact hmap_real _
  · rw [ideleFiniteCoord_canonicalIdeleNormSection, ideleFiniteCoord_ideleExtension,
      ideleFiniteCoord_ratCanonicalIdeleNormSection, map_one]

/-- Bundled continuous-homomorphism formula for `canonicalIdeleNormSection`:
`s_F = i_{F/ℚ} ∘ s_ℚ ∘ (·)^(1/[F : ℚ])`. -/
theorem canonicalIdeleNormSection_def :
    canonicalIdeleNormSection F =
      (ideleExtensionContinuous ℚ F).comp
        (ratCanonicalIdeleNormSection.comp (nnrealUnitsRpowHom ((Module.finrank ℚ F : ℝ)⁻¹))) := by
  ext t : 1
  exact canonicalIdeleNormSection_apply F t

/-- The canonical section `s_F` lands in `GL_1(𝔸_{F, S_∞})` (`sIdeles F ∅`). -/
theorem canonicalIdeleNormSection_mem_sIdeles_empty (t : ℝ≥0ˣ) :
    canonicalIdeleNormSection F t ∈
      sIdeles (K := ℚ) F (∅ : Set (HeightOneSpectrum (𝓞 ℚ))) :=
  mem_sIdeles_iff.mpr fun v _ ↦ by
    rw [ideleFiniteCoord_canonicalIdeleNormSection, Units.val_one, map_one]

/-- **Section property of `s_F`**: `s_F` is a continuous homomorphic section to the idelic norm
on `𝕀_F`. -/
theorem ideleNorm_canonicalIdeleNormSection (t : ℝ≥0ˣ) :
    ideleNorm (canonicalIdeleNormSection F t) = t :=
  NumberField.AdelicTheta.ideleNorm_canonicalIdeleNormSection F t

/-- The canonical continuous homomorphic section `ℝ>0 →ₜ* C_F` induced by `s_F`. -/
def canonicalIdeleClassNormSection : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F :=
  (Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 F) F)).comp
    (canonicalIdeleNormSection F)

/-- Defining formula for `canonicalIdeleClassNormSection`. -/
theorem canonicalIdeleClassNormSection_apply (t : ℝ≥0ˣ) :
    canonicalIdeleClassNormSection F t =
      (canonicalIdeleNormSection F t : IdeleClassGroup (𝓞 F) F) := by
  simp [canonicalIdeleClassNormSection]

/-- `canonicalIdeleClassNormSection` is a continuous homomorphic section to `ideleClassNorm`. -/
@[simp]
theorem ideleClassNorm_canonicalIdeleClassNormSection (t : ℝ≥0ˣ) :
    ideleClassNorm (canonicalIdeleClassNormSection F t) = t := by
  rw [canonicalIdeleClassNormSection_apply, ideleClassNorm_mk,
    ideleNorm_canonicalIdeleNormSection]

/-! #### The section `ideleNormSection F v₀` (`s_{F, v₀}`) along a single archimedean place `v₀` -/

/-- The inclusion `i_{v₀} : F_{v₀}ˣ → 𝕀_F` of the local unit group at an infinite place `v₀` is a
closed topological embedding (hence a closed injective continuous homomorphism). -/
theorem isClosedEmbedding_ofCompletion (v₀ : InfinitePlace F) :
    Topology.IsClosedEmbedding (IdeleGroup.ofCompletion (𝓞 F) F v₀) := by
  have hleft : Function.LeftInverse v₀.ideleInfiniteCoord (IdeleGroup.ofCompletion (𝓞 F) F v₀) :=
    InfinitePlace.ideleInfiniteCoord_ofCompletion_self v₀
  exact hleft.isClosedEmbedding
    (InfinitePlace.continuous_ideleInfiniteCoord (𝓞 F) v₀)
    (IdeleGroup.continuous_ofCompletion (𝓞 F) F v₀)

/-- The single-place section `ideleNormSection F v₀ : ℝ>0 →ₜ* 𝕀_F` is a closed topological
embedding. -/
theorem isClosedEmbedding_ideleNormSection (v₀ : InfinitePlace F) :
    Topology.IsClosedEmbedding (ideleNormSection F v₀) := by
  have heq : (ideleNormSection F v₀ : ℝ≥0ˣ → IdeleGroup (𝓞 F) F) =
      IdeleGroup.ofCompletion (𝓞 F) F v₀ ∘ completionNormSection v₀ :=
    funext fun t ↦ ideleNormSection_apply v₀ t
  rw [heq]
  exact (isClosedEmbedding_ofCompletion F v₀).comp
    (InfinitePlace.isClosedEmbedding_completionNormSection v₀)

/-- At `v₀`, the coordinate of `ideleNormSection F v₀ t` (`s_{F, v₀}(t)`) is
`t^(1/[F_{v₀} : ℝ])`. -/
theorem coe_ideleInfiniteCoord_ideleNormSection_self (v₀ : InfinitePlace F) (t : ℝ≥0ˣ) :
    (v₀.ideleInfiniteCoord (ideleNormSection F v₀ t) : v₀.Completion) =
      Completion.ofReal v₀ (((t : ℝ≥0) : ℝ) ^ ((v₀.mult : ℝ)⁻¹)) := by
  rw [ideleNormSection_apply, InfinitePlace.ideleInfiniteCoord_ofCompletion_self,
    coe_completionNormSection, NNReal.coe_rpow]

/-- Archimedean adele component of `ideleNormSection F v₀ t` at `v₀`. -/
@[scoped simp]
theorem fst_apply_ideleNormSection_self (v₀ : InfinitePlace F) (t : ℝ≥0ˣ) :
    (ideleNormSection F v₀ t : AdeleRing (𝓞 F) F).1 v₀ =
      Completion.ofReal v₀ (((t : ℝ≥0) : ℝ) ^ ((v₀.mult : ℝ)⁻¹)) := by
  rw [← InfinitePlace.coe_ideleInfiniteCoord, coe_ideleInfiniteCoord_ideleNormSection_self]

/-- At a real place `v₀`, the `v₀`-coordinate of `ideleNormSection F v₀ t` is `t`. -/
theorem coe_ideleInfiniteCoord_ideleNormSection_self_of_isReal
    {v₀ : InfinitePlace F} (hv₀ : v₀.IsReal) (t : ℝ≥0ˣ) :
    (v₀.ideleInfiniteCoord (ideleNormSection F v₀ t) : v₀.Completion) =
      Completion.ofReal v₀ ((t : ℝ≥0) : ℝ) := by
  rw [coe_ideleInfiniteCoord_ideleNormSection_self, hv₀.mult_eq_one]
  simp

/-- At a complex place `v₀`, the `v₀`-coordinate of `ideleNormSection F v₀ t` is `t^(1/2)`. -/
theorem coe_ideleInfiniteCoord_ideleNormSection_self_of_isComplex
    {v₀ : InfinitePlace F} (hv₀ : v₀.IsComplex) (t : ℝ≥0ˣ) :
    (v₀.ideleInfiniteCoord (ideleNormSection F v₀ t) : v₀.Completion) =
      Completion.ofReal v₀ (((t : ℝ≥0) : ℝ) ^ (2 : ℝ)⁻¹) := by
  rw [coe_ideleInfiniteCoord_ideleNormSection_self, hv₀.mult_eq_two]
  norm_num

/-- Away from `v₀`, the infinite coordinates of `ideleNormSection F v₀ t` are `1`. -/
@[scoped simp]
theorem ideleInfiniteCoord_ideleNormSection_of_ne {v v₀ : InfinitePlace F} (h : v ≠ v₀)
    (t : ℝ≥0ˣ) :
    v.ideleInfiniteCoord (ideleNormSection F v₀ t) = 1 := by
  rw [ideleNormSection_apply]
  exact InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne v h _

/-- Every non-archimedean coordinate of `ideleNormSection F v₀ t` is `1`. -/
@[scoped simp]
theorem ideleFiniteCoord_ideleNormSection (v : HeightOneSpectrum (𝓞 F))
    (v₀ : InfinitePlace F) (t : ℝ≥0ˣ) :
    v.ideleFiniteCoord (ideleNormSection F v₀ t) = 1 := by
  rw [ideleNormSection_apply]
  exact HeightOneSpectrum.ideleFiniteCoord_ofCompletion v v₀ _

/-- The single-place section `ideleNormSection F v₀` lands in `GL_1(𝔸_{F, S_∞})`
(`sIdeles F ∅`). -/
theorem ideleNormSection_mem_sIdeles_empty (v₀ : InfinitePlace F) (t : ℝ≥0ˣ) :
    ideleNormSection F v₀ t ∈
      sIdeles (K := ℚ) F (∅ : Set (HeightOneSpectrum (𝓞 ℚ))) :=
  mem_sIdeles_iff.mpr fun v _ ↦ by
    rw [ideleFiniteCoord_ideleNormSection, Units.val_one, map_one]

/-! #### The diagonal section `s_{F, δ}` into `GL_1(𝔸_{F, S_∞})` -/

/-- **The diagonal section `s_{F, δ}`**: for a number field `F`, the continuous homomorphism
`s_{F, δ} : ℝ>0 →ₜ* 𝕀_F` whose coordinate at every non-archimedean place is `1` and whose
coordinate at every archimedean place `v` is `t^(1 / (N_v * (r₁ + r₂)))`, where `N_v = 1` if `v`
is real and `N_v = 2` if `v` is complex (`v.mult`). -/
def diagonalIdeleNormSection : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F :=
  ∏ v : InfinitePlace F,
    (ideleNormSection F v).comp
      (nnrealUnitsRpowHom ((InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F : ℝ)⁻¹))

/-- Evaluation of `diagonalIdeleNormSection` as a product over all infinite places of `F`. -/
theorem diagonalIdeleNormSection_apply (t : ℝ≥0ˣ) :
    diagonalIdeleNormSection F t =
      ∏ v : InfinitePlace F,
        ideleNormSection F v
          (nnrealUnitsRpowHom
            ((InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F : ℝ)⁻¹) t) := by
  rw [diagonalIdeleNormSection]
  induction (Finset.univ : Finset (InfinitePlace F)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.prod_cons, ih]

/-- At each archimedean place `v`, the coordinate of `s_{F, δ}(t)` is
`t^(1 / (N_v * (r₁ + r₂)))` inside `F_v`. -/
theorem coe_ideleInfiniteCoord_diagonalIdeleNormSection (v : InfinitePlace F) (t : ℝ≥0ˣ) :
    (v.ideleInfiniteCoord (diagonalIdeleNormSection F t) : v.Completion) =
      Completion.ofReal v
        (((t : ℝ≥0) : ℝ) ^
          ((v.mult *
            (InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F) : ℝ)⁻¹)) := by
  classical
  rw [diagonalIdeleNormSection_apply, map_prod]
  rw [Finset.prod_eq_single v
    (fun w _ hw ↦ ideleInfiniteCoord_ideleNormSection_of_ne F hw.symm _)
    (fun h ↦ (h (Finset.mem_univ v)).elim)]
  rw [coe_ideleInfiniteCoord_ideleNormSection_self, coe_nnrealUnitsRpowHom, NNReal.coe_rpow,
    ← Real.rpow_mul (NNReal.coe_nonneg _)]
  congr 2
  rw [mul_inv, mul_comm]

/-- Archimedean adele component of `diagonalIdeleNormSection F t` at `v`. -/
@[simp]
theorem fst_apply_diagonalIdeleNormSection (v : InfinitePlace F) (t : ℝ≥0ˣ) :
    (diagonalIdeleNormSection F t : AdeleRing (𝓞 F) F).1 v =
      Completion.ofReal v
        (((t : ℝ≥0) : ℝ) ^
          ((v.mult *
            (InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F) : ℝ)⁻¹)) := by
  rw [← InfinitePlace.coe_ideleInfiniteCoord, coe_ideleInfiniteCoord_diagonalIdeleNormSection]

/-- At each non-archimedean place `v`, the coordinate of `s_{F, δ}(t)` is `1`. -/
@[simp]
theorem ideleFiniteCoord_diagonalIdeleNormSection (v : HeightOneSpectrum (𝓞 F)) (t : ℝ≥0ˣ) :
    v.ideleFiniteCoord (diagonalIdeleNormSection F t) = 1 := by
  rw [diagonalIdeleNormSection_apply, map_prod]
  exact Finset.prod_eq_one fun w _ ↦ ideleFiniteCoord_ideleNormSection F v w _

/-- The diagonal section `s_{F, δ}` lands in `GL_1(𝔸_{F, S_∞})` (`sIdeles F ∅`). -/
theorem diagonalIdeleNormSection_mem_sIdeles_empty (t : ℝ≥0ˣ) :
    diagonalIdeleNormSection F t ∈
      sIdeles (K := ℚ) F (∅ : Set (HeightOneSpectrum (𝓞 ℚ))) :=
  mem_sIdeles_iff.mpr fun v _ ↦ by
    rw [ideleFiniteCoord_diagonalIdeleNormSection, Units.val_one, map_one]

/-- The diagonal section `s_{F, δ}` viewed directly as a continuous homomorphism into the
locally compact `S_∞`-idele group `sIdeles F ∅` (`GL_1(𝔸_{F, S_∞})`). -/
def diagonalIdeleNormSectionToSIdeles :
    ℝ≥0ˣ →ₜ* sIdeles (K := ℚ) F (∅ : Set (HeightOneSpectrum (𝓞 ℚ))) where
  toMonoidHom :=
    (diagonalIdeleNormSection F).toMonoidHom.codRestrict _
      (diagonalIdeleNormSection_mem_sIdeles_empty F)
  continuous_toFun :=
    (diagonalIdeleNormSection F).continuous.subtype_mk
      (diagonalIdeleNormSection_mem_sIdeles_empty F)

/-- Underlying idele of `diagonalIdeleNormSectionToSIdeles F t` equals
`diagonalIdeleNormSection F t`. -/
@[simp]
theorem coe_diagonalIdeleNormSectionToSIdeles (t : ℝ≥0ˣ) :
    (diagonalIdeleNormSectionToSIdeles F t : IdeleGroup (𝓞 F) F) =
      diagonalIdeleNormSection F t :=
  (rfl)

/-- **Section property of `s_{F, δ}`**: `s_{F, δ}` is a continuous homomorphic section to the
idelic norm on `𝕀_F`. -/
@[simp]
theorem ideleNorm_diagonalIdeleNormSection (t : ℝ≥0ˣ) :
    ideleNorm (diagonalIdeleNormSection F t) = t := by
  rw [diagonalIdeleNormSection_apply, map_prod]
  simp only [ideleNorm_ideleNormSection, Finset.prod_const, Finset.card_univ]
  have hcard : Fintype.card (InfinitePlace F) =
      InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F :=
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
  have hcast : ((InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F : ℕ) : ℝ) =
      (InfinitePlace.nrRealPlaces F : ℝ) + (InfinitePlace.nrComplexPlaces F : ℝ) := by
    push_cast
    rfl
  have hpos : (0 : ℝ) < InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
    have hne : 0 < Fintype.card (InfinitePlace F) := Fintype.card_pos
    rw [hcard] at hne
    exact_mod_cast hne
  rw [hcard, ← nnrealUnitsRpowHom_natCast, hcast, nnrealUnitsRpowHom_apply_nnrealUnitsRpowHom,
    inv_mul_cancel₀ hpos.ne', nnrealUnitsRpowHom_one]
  rfl

/-- Underlying `𝕀_F` norm of `diagonalIdeleNormSectionToSIdeles F t` is `t`. -/
theorem ideleNorm_diagonalIdeleNormSectionToSIdeles (t : ℝ≥0ˣ) :
    ideleNorm (diagonalIdeleNormSectionToSIdeles F t : IdeleGroup (𝓞 F) F) = t := by
  simp

/-- The induced continuous homomorphic section `ℝ>0 →ₜ* C_F` from the diagonal section
`s_{F, δ}`. -/
def diagonalIdeleClassNormSection : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F :=
  (Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 F) F)).comp
    (diagonalIdeleNormSection F)

/-- Defining formula for `diagonalIdeleClassNormSection`. -/
theorem diagonalIdeleClassNormSection_apply (t : ℝ≥0ˣ) :
    diagonalIdeleClassNormSection F t =
      (diagonalIdeleNormSection F t : IdeleClassGroup (𝓞 F) F) := by
  simp [diagonalIdeleClassNormSection]

/-- `diagonalIdeleClassNormSection` is a continuous homomorphic section to `ideleClassNorm`. -/
@[simp]
theorem ideleClassNorm_diagonalIdeleClassNormSection (t : ℝ≥0ˣ) :
    ideleClassNorm (diagonalIdeleClassNormSection F t) = t := by
  rw [diagonalIdeleClassNormSection_apply, ideleClassNorm_mk, ideleNorm_diagonalIdeleNormSection]

end Sections

end GlobalNumberFields
