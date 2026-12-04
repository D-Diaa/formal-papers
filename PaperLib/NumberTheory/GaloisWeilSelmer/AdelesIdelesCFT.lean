module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Norm
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormSubgroup
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# Idelic Class Field Reciprocity and Class-Field Lattice

This module establishes the continuous global absolute Artin reciprocity map
`globalAbsoluteArtinMap : C_K →ₜ* G_K^ab` of a number field $K$, its projections onto finite
Galois layers, surjectivity on $C_K^1$ and $C_K$, vanishing on principal idèles, norm
functoriality, local--global compatibility at finite and archimedean places, and the class-field
inclusion lattice inside $K^{\mathrm{sep}}$ under standard Lean axioms.

## Main declarations

* `NumberTheory.IdelicCFT.abGaloisGroupMap`,
  `NumberTheory.IdelicCFT.localToGlobalAbelianGaloisMap`,
  `NumberTheory.IdelicCFT.galAbelianizationRestrict`,
  `NumberTheory.IdelicCFT.galAbelianRestrict`,
  `NumberTheory.IdelicCFT.globalAbsoluteArtinMap`,
  `NumberTheory.IdelicCFT.eq_globalAbsoluteArtinMap_of_forall_galAbelianizationRestrict`,
  `NumberTheory.IdelicCFT.image_normOne_globalAbsoluteArtinMap`,
  `NumberTheory.IdelicCFT.globalAbsoluteArtinMap_surjective`,
  `NumberTheory.IdelicCFT.globalAbsoluteArtinMap_principal`,
  `NumberTheory.IdelicCFT.globalAbsoluteArtinMap_ideleClassNormMap`,
  `NumberTheory.IdelicCFT.globalAbsoluteArtinMap_ofAdicCompletion`,
  `NumberTheory.IdelicCFT.globalAbsoluteArtinMap_ofCompletion`,
  `NumberTheory.IdelicCFT.finrank_narrowHilbertClassField_over_hilbertClassField_dvd`,
  `NumberTheory.IdelicCFT.classField_lattice_inclusions_and_narrow_degree`.
-/

public section
noncomputable section

open IntermediateField IsDedekindDomain NumberField TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open scoped NumberField NNReal

namespace NumberTheory.IdelicCFT

attribute [local instance] Subgroup.isClosed_topologicalClosure

/-- Continuous functorial map $G_E^{\mathrm{ab}} \to G_K^{\mathrm{ab}}$ induced by
$\tau : K^{\mathrm{sep}} \hookrightarrow E^{\mathrm{sep}}$. -/
@[expose] def abGaloisGroupMap {K E : Type*} [Field K] [Field E] [Algebra K E]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure E) :
    TopologicalAbelianization (AbsoluteGaloisGroup E) →ₜ*
      TopologicalAbelianization (AbsoluteGaloisGroup K) :=
  TopologicalAbelianization.lift <|
    (Subgroup.quotientMkContinuousMonoidHom
      (commutator (AbsoluteGaloisGroup K)).topologicalClosure).comp (absoluteGaloisGroupMap τ)

/-- Definitional expansion of `abGaloisGroupMap`. -/
theorem abGaloisGroupMap_def {K E : Type*} [Field K] [Field E] [Algebra K E]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure E) :
    abGaloisGroupMap τ =
      TopologicalAbelianization.lift
        ((Subgroup.quotientMkContinuousMonoidHom
          (commutator (AbsoluteGaloisGroup K)).topologicalClosure).comp
            (absoluteGaloisGroupMap τ)) := rfl

@[simp, grind =]
theorem abGaloisGroupMap_mk {K E : Type*} [Field K] [Field E] [Algebra K E]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure E) (g : AbsoluteGaloisGroup E) :
    abGaloisGroupMap τ (g : TopologicalAbelianization (AbsoluteGaloisGroup E)) =
      (absoluteGaloisGroupMap τ g : TopologicalAbelianization (AbsoluteGaloisGroup K)) := by
  rw [abGaloisGroupMap, TopologicalAbelianization.lift_mk]
  exact Subgroup.quotientMkContinuousMonoidHom_apply _ _

/-- The abelianized restriction map $G_E^{\mathrm{ab}} \to G_K^{\mathrm{ab}}$ is independent of
the chosen embedding $\tau : K^{\mathrm{sep}} \to_K E^{\mathrm{sep}}$. -/
theorem abGaloisGroupMap_eq_of_algHom {K E : Type*} [Field K] [Field E] [Algebra K E]
    (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure E) :
    abGaloisGroupMap τ = abGaloisGroupMap τ' := by
  ext g; simp only [abGaloisGroupMap_mk]
  obtain ⟨h, rfl⟩ := τ'.exists_comp_eq_of_normal τ
  rw [absoluteGaloisGroupMap_comp, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    mul_comm _ (h : TopologicalAbelianization (AbsoluteGaloisGroup K)), ← mul_assoc,
    mul_inv_cancel, one_mul]

/-- Canonical local-to-global continuous homomorphism $G_F^{\mathrm{ab}} \to G_K^{\mathrm{ab}}$
along $\tau : K^{\mathrm{sep}} \to_K F^{\mathrm{sep}}$. -/
@[expose] def localToGlobalAbelianGaloisMap {K F : Type*} [Field K] [Field F] [Algebra K F]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F) :
    Field.absoluteGaloisGroupAbelianization F →ₜ*
      TopologicalAbelianization (AbsoluteGaloisGroup K) :=
  (abGaloisGroupMap τ).comp
    { toMonoidHom :=
        (absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr.toMonoidHom
      continuous_toFun := by
        exact (absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr.continuous }

/-- Definitional expansion of `localToGlobalAbelianGaloisMap`. -/
theorem localToGlobalAbelianGaloisMap_def {K F : Type*} [Field K] [Field F] [Algebra K F]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F) :
    localToGlobalAbelianGaloisMap τ =
      (abGaloisGroupMap τ).comp
        { toMonoidHom :=
            (absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr.toMonoidHom
          continuous_toFun :=
            (absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr.continuous } :=
  rfl

@[simp, grind =]
theorem localToGlobalAbelianGaloisMap_mk {K F : Type*} [Field K] [Field F] [Algebra K F]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F) (σ : Field.absoluteGaloisGroup F) :
    localToGlobalAbelianGaloisMap τ (σ : Field.absoluteGaloisGroupAbelianization F) =
      (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv F σ) :
        TopologicalAbelianization (AbsoluteGaloisGroup K)) := by
  change abGaloisGroupMap τ
    ((absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr σ) = _
  rw [ContinuousMulEquiv.topologicalAbelianizationCongr_mk, abGaloisGroupMap_mk]

/-- Restriction projection $G_K^{\mathrm{ab}} \to \mathrm{Gal}(L/K)^{\mathrm{ab}}$ onto a finite
Galois extension $L/K$. -/
def galAbelianizationRestrict (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) :
    TopologicalAbelianization (AbsoluteGaloisGroup K) →* Group.Abelianization Gal(L/K) :=
  let : TopologicalSpace (Group.Abelianization Gal(L/K)) := ⊥
  have : DiscreteTopology (Group.Abelianization Gal(L/K)) := ⟨rfl⟩
  have : FiniteDimensional K ι.fieldRange :=
    LinearEquiv.finiteDimensional ι.equivFieldRange.toLinearEquiv
  have hker : IsOpen ((Group.Abelianization.of.comp ι.restrictNormalHom).ker :
      Set (AbsoluteGaloisGroup K)) := by
    refine Subgroup.isOpen_mono (fun g hg ↦ ?_) ι.fieldRange.fixingSubgroup_isOpen
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    have h1 : ι.restrictNormalHom g = 1 := AlgEquiv.ext fun x ↦
      ι.injective ((ι.restrictNormalHom_commutes g x).trans (by
        have hfix := congrArg Subtype.val (hg ⟨ι x, ⟨x, rfl⟩⟩)
        simpa [Subgroup.smul_def] using hfix))
    rw [h1, map_one]
  (TopologicalAbelianization.lift
    ⟨Group.Abelianization.of.comp ι.restrictNormalHom,
      (Group.Abelianization.of.comp ι.restrictNormalHom).continuous_of_isOpen_ker hker⟩).toMonoidHom

@[simp, grind =]
theorem galAbelianizationRestrict_mk (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    (g : AbsoluteGaloisGroup K) :
    galAbelianizationRestrict K L ι (g : TopologicalAbelianization (AbsoluteGaloisGroup K)) =
      Group.Abelianization.of (ι.restrictNormalHom g) := by
  let _ : TopologicalSpace (Group.Abelianization Gal(L/K)) := ⊥
  have _ : DiscreteTopology (Group.Abelianization Gal(L/K)) := ⟨rfl⟩
  exact TopologicalAbelianization.lift_mk _ g

open scoped IsMulCommutative in
/-- Restriction projection $G_K^{\mathrm{ab}} \to \mathrm{Gal}(L/K)$ onto a finite abelian Galois
extension $L/K$. -/
@[expose] def galAbelianRestrict (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    TopologicalAbelianization (AbsoluteGaloisGroup K) →* Gal(L/K) :=
  Group.Abelianization.equivOfComm.symm.toMonoidHom.comp
    (galAbelianizationRestrict K L IsSepClosed.lift)

open scoped IsMulCommutative in
/-- Definitional expansion of `galAbelianRestrict`. -/
theorem galAbelianRestrict_def (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    galAbelianRestrict K L =
      Group.Abelianization.equivOfComm.symm.toMonoidHom.comp
        (galAbelianizationRestrict K L IsSepClosed.lift) := rfl

open scoped IsMulCommutative in
/-- Evaluation of `galAbelianRestrict` on the abelianization class of $g \in G_K$ via any
embedding $\iota : L \to_K K^{\mathrm{sep}}$. -/
theorem galAbelianRestrict_mk (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    (g : AbsoluteGaloisGroup K) :
    galAbelianRestrict K L (g : TopologicalAbelianization (AbsoluteGaloisGroup K)) =
      ι.restrictNormalHom g := by
  rw [galAbelianRestrict, MonoidHom.comp_apply, galAbelianizationRestrict_mk]
  obtain ⟨σ, hσ⟩ := ι.exists_comp_eq_of_normal (IsSepClosed.lift : L →ₐ[K] SeparableClosure K)
  have hconj : (IsSepClosed.lift : L →ₐ[K] SeparableClosure K).restrictNormalHom g =
      σ⁻¹ * ι.restrictNormalHom g * σ := by rw [← hσ, AlgHom.restrictNormalHom_comp]
  rw [hconj, mul_comm (σ⁻¹ * _), ← mul_assoc, mul_inv_cancel, one_mul]
  exact Group.Abelianization.equivOfComm.symm_apply_apply _

section GlobalAbsoluteArtin

variable (K : Type) [Field K] [NumberField K]

/-- The **continuous global absolute Artin reciprocity map**
$\mathrm{art}_K : C_K = \mathbb{A}_K^\times / K^\times \to G_K^{\mathrm{ab}}$. -/
def globalAbsoluteArtinMap :
    IdeleClassGroup (𝓞 K) K →ₜ* TopologicalAbelianization (AbsoluteGaloisGroup K) :=
  let toHom : IdeleClassGroup (𝓞 K) K →* TopologicalAbelianization (AbsoluteGaloisGroup K) :=
    MonoidHom.toAdditive.symm <|
      (globalClassFormation K).absoluteArtinMap.comp (globalGroundEquiv K).toAddMonoidHom
  { toMonoidHom := toHom
    continuous_toFun := by
      rw [continuous_iff_forall_continuous_mk]; intro U
      let φ : IdeleClassGroup (𝓞 K) K →*
          TopologicalAbelianization (AbsoluteGaloisGroup K) ⧸ U.toSubgroup :=
        (QuotientGroup.mk' U.toSubgroup).comp toHom
      obtain ⟨V, hV⟩ := (globalClassFormation K).exists_absoluteArtinMap_mem_iff U.toOpenSubgroup
      have hker : φ.ker = globalNormSubgroup K V := by
        ext c; rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]
        exact (hV (globalGroundEquiv K (.ofMul c))).trans mem_globalNormSubgroup_iff.symm
      exact φ.continuous_of_isOpen_ker (hker ▸ isOpen_globalNormSubgroup K V) }

/-- Definitional characterization of `globalAbsoluteArtinMap K` via `globalClassFormation K`. -/
theorem globalAbsoluteArtinMap_def (c : IdeleClassGroup (𝓞 K) K) :
    Additive.ofMul (globalAbsoluteArtinMap K c) =
      (globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c)) :=
  ofMul_toMul _

@[simp, grind =]
theorem galAbelianizationRestrict_globalAbsoluteArtinMap
    (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (c : IdeleClassGroup (𝓞 K) K) :
    galAbelianizationRestrict K L ι (globalAbsoluteArtinMap K c) =
      (globalArtinMap K L ι (.ofMul c)).toMul := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (globalAbsoluteArtinMap K c)
  have hg' : Additive.ofMul (g : TopologicalAbelianization (AbsoluteGaloisGroup K)) =
      (globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c)) := by
    rw [hg, globalAbsoluteArtinMap_def]
  rw [← hg, galAbelianizationRestrict_mk,
    globalArtinMap_eq_of_mk_eq_absoluteArtinMap K L ι g hg', toMul_ofMul]

open scoped IsMulCommutative in
@[simp, grind =]
theorem galAbelianRestrict_globalAbsoluteArtinMap
    (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (c : IdeleClassGroup (𝓞 K) K) :
    galAbelianRestrict K L (globalAbsoluteArtinMap K c) = ideleClassArtinMap K L c := by
  apply Group.Abelianization.equivOfComm.injective
  have hL : Group.Abelianization.equivOfComm (ideleClassArtinMap K L c) =
      (globalArtinMap K L IsSepClosed.lift (.ofMul c)).toMul := by
    rw [Group.Abelianization.equivOfComm_apply]
    exact of_ideleClassArtinMap K L IsSepClosed.lift c
  rw [hL, Group.Abelianization.equivOfComm_apply,
    galAbelianRestrict, MonoidHom.comp_apply, galAbelianizationRestrict_globalAbsoluteArtinMap,
    MulEquiv.coe_toMonoidHom, ← Group.Abelianization.equivOfComm_apply,
    Group.Abelianization.equivOfComm.apply_symm_apply]

private lemma abelianizationRestrict_eq_galAbelianizationRestrict
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L]
    (z : TopologicalAbelianization (AbsoluteGaloisGroup K)) :
    (MulEquiv.toAdditive
      (layerGalEquiv (IsScalarTower.toAlgHom K L (SeparableClosure K))).abelianizationCongr)
        (NormalLayer.abelianizationRestrict (fixingOpenNormalSubgroup K L) (.ofMul z)) =
      .ofMul (galAbelianizationRestrict K L
        (IsScalarTower.toAlgHom K L (SeparableClosure K)) z) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  have hg : g ∈ (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ground := by simp
  rw [NormalLayer.abelianizationRestrict_mk _ ⟨g, hg⟩, galAbelianizationRestrict_mk]; simp

private lemma eq_of_forall_galAbelianizationRestrict
    {x y : TopologicalAbelianization (AbsoluteGaloisGroup K)}
    (h : ∀ (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L],
      galAbelianizationRestrict K L (IsScalarTower.toAlgHom K L (SeparableClosure K)) x =
        galAbelianizationRestrict K L (IsScalarTower.toAlgHom K L (SeparableClosure K)) y) :
    x = y := by
  refine Additive.ofMul.injective (NormalLayer.eq_of_forall_abelianizationRestrict_eq fun V ↦ ?_)
  let L : IntermediateField K (SeparableClosure K) := classField K V
  rw [← fixingOpenNormalSubgroup_classField (F := K) V]
  apply (MulEquiv.toAdditive
    (layerGalEquiv (IsScalarTower.toAlgHom K L (SeparableClosure K))).abelianizationCongr).injective
  rw [abelianizationRestrict_eq_galAbelianizationRestrict,
    abelianizationRestrict_eq_galAbelianizationRestrict, h L]

/-- Uniqueness of `globalAbsoluteArtinMap K` from its projections onto finite Galois layers. -/
theorem eq_globalAbsoluteArtinMap_of_forall_galAbelianizationRestrict
    (φ : IdeleClassGroup (𝓞 K) K →* TopologicalAbelianization (AbsoluteGaloisGroup K))
    (hφ : ∀ (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L]
      (c : IdeleClassGroup (𝓞 K) K),
      have : NumberField L := NumberField.of_module_finite K L
      galAbelianizationRestrict K L (IsScalarTower.toAlgHom K L (SeparableClosure K)) (φ c) =
        (globalArtinMap K L (IsScalarTower.toAlgHom K L (SeparableClosure K)) (.ofMul c)).toMul) :
    φ = (globalAbsoluteArtinMap K).toMonoidHom :=
  MonoidHom.ext fun c ↦ eq_of_forall_galAbelianizationRestrict K fun L _ _ ↦ by
    have : NumberField L := NumberField.of_module_finite K L
    rw [hφ L c, ← galAbelianizationRestrict_globalAbsoluteArtinMap K L _ c]; rfl

private def expNNRealUnits (t : ℝ) : ℝ≥0ˣ where
  val := ⟨Real.exp t, (Real.exp_pos t).le⟩
  inv := ⟨Real.exp (-t), (Real.exp_pos (-t)).le⟩
  val_inv := NNReal.eq (by change Real.exp t * Real.exp (-t) = 1; rw [← Real.exp_add]; simp)
  inv_val := NNReal.eq (by change Real.exp (-t) * Real.exp t = 1; rw [← Real.exp_add]; simp)

@[simp, grind =]
theorem globalAbsoluteArtinMap_ideleClassNormSection (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    globalAbsoluteArtinMap K (ideleClassNormSection K w t) = 1 := by
  have hcont : Continuous expNNRealUnits :=
    Units.isInducing_embedProduct.continuous_iff.mpr <|
      Continuous.prodMk (Continuous.subtype_mk Real.continuous_exp _)
        (MulOpposite.continuous_op.comp
          (Continuous.subtype_mk (Real.continuous_exp.comp continuous_neg) _))
  have ht : expNNRealUnits (Real.log ((t : ℝ≥0) : ℝ)) = t :=
    Units.ext (NNReal.eq (Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)))
  rw [← ht]
  let f : ℝ → TopologicalAbelianization (AbsoluteGaloisGroup K) :=
    fun s ↦ globalAbsoluteArtinMap K (ideleClassNormSection K w (expNNRealUnits s))
  have hf : Continuous f :=
    (globalAbsoluteArtinMap K).continuous.comp ((ideleClassNormSection K w).continuous.comp hcont)
  have h0 : f 0 = 1 := by
    have hexp0 : expNNRealUnits 0 = 1 := Units.ext (NNReal.eq Real.exp_zero)
    simp [f, hexp0]
  exact (isPreconnected_univ.image f hf.continuousOn).subsingleton
    ⟨_, trivial, rfl⟩ ⟨0, trivial, h0⟩

/-- `globalAbsoluteArtinMap K` maps the compact norm-$1$ idèle class subgroup $C_K^1$ onto
$G_K^{\mathrm{ab}}$. -/
theorem image_normOne_globalAbsoluteArtinMap :
    globalAbsoluteArtinMap K '' (IdeleClassGroup.normOne K : Set (IdeleClassGroup (𝓞 K) K)) =
      Set.univ := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hrange : Set.range (globalAbsoluteArtinMap K) =
      globalAbsoluteArtinMap K '' (IdeleClassGroup.normOne K : Set (IdeleClassGroup (𝓞 K) K)) := by
    ext x; simp only [Set.mem_range, Set.mem_image, SetLike.mem_coe]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨(normOneProdEquiv w c).1, (normOneProdEquiv w c).1.2, ?_⟩,
      fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩
    have h := ((normOneProdEquiv w).symm_apply_apply c).symm
    rw [normOneProdEquiv_symm_apply, normOneProdEquiv_snd] at h
    rwa [h, map_mul, globalAbsoluteArtinMap_ideleClassNormSection, mul_one] at hc
  have : TotallyDisconnectedSpace (TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  have : T2Space (TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  have hcomp : IsCompact (Set.range (globalAbsoluteArtinMap K)) :=
    hrange ▸ (IdeleClassGroup.isCompact_normOne K).image (globalAbsoluteArtinMap K).continuous
  have hdense : DenseRange (globalAbsoluteArtinMap K) := by
    rw [DenseRange, dense_iff_inter_open]; intro W hW ⟨x, hx⟩
    obtain ⟨_, hyW, a, rfl⟩ :=
      dense_iff_inter_open.mp (globalClassFormation K).denseRange_absoluteArtinMap
        (Additive.toMul ⁻¹' W) hW ⟨.ofMul x, hx⟩
    obtain ⟨c, rfl⟩ := (globalGroundEquiv K).surjective a
    refine ⟨globalAbsoluteArtinMap K c.toMul, ?_, c.toMul, rfl⟩
    change ((globalClassFormation K).absoluteArtinMap
      (globalGroundEquiv K (.ofMul c.toMul))).toMul ∈ W
    rwa [ofMul_toMul]
  exact hrange ▸ hcomp.isClosed.closure_eq ▸ hdense.closure_eq

/-- **Surjectivity of `globalAbsoluteArtinMap`**. -/
theorem globalAbsoluteArtinMap_surjective :
    Function.Surjective (globalAbsoluteArtinMap K) := by
  rw [← Set.range_eq_univ]
  exact Set.eq_univ_of_subset (Set.image_subset_range _ _) (image_normOne_globalAbsoluteArtinMap K)

/-- **Reciprocity on principal idèles**. -/
@[simp, grind =]
theorem globalAbsoluteArtinMap_principal (x : Kˣ) :
    globalAbsoluteArtinMap K
      (IdeleGroup.unitEmbedding (𝓞 K) K x : IdeleClassGroup (𝓞 K) K) = 1 := by
  rw [(QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup (𝓞 K) K) _).2 ⟨x, rfl⟩, map_one]

/-- **Norm functoriality of `globalAbsoluteArtinMap`** along finite extensions $E/K$. -/
theorem globalAbsoluteArtinMap_ideleClassNormMap
    (E : Type) [Field E] [NumberField E] [Algebra K E]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure E) (c : IdeleClassGroup (𝓞 E) E) :
    globalAbsoluteArtinMap K (ideleClassNormMap K E c) =
      abGaloisGroupMap τ (globalAbsoluteArtinMap E c) := by
  let jE : E →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let _ : Algebra E (SeparableClosure K) := jE.toRingHom.toAlgebra
  have _ : IsScalarTower K E (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (jE.commutes k).symm
  have _ : Algebra.IsAlgebraic E (SeparableClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) (L := E) (A := SeparableClosure K)
  let τ₀ : SeparableClosure K →ₐ[E] SeparableClosure E := IsSepClosed.lift
  let τ' : SeparableClosure K →ₐ[K] SeparableClosure E := τ₀.restrictScalars K
  rw [abGaloisGroupMap_eq_of_algHom τ τ']
  have : FiniteDimensional K jE.fieldRange :=
    LinearEquiv.finiteDimensional jE.equivFieldRange.toLinearEquiv
  let M := normalClosure K jE.fieldRange (SeparableClosure K)
  have : FiniteDimensional K M := normalClosure.is_finiteDimensional K jE.fieldRange _
  have : IsGalois K M := IsGalois.mk
  let N₀ : OpenNormalSubgroup (AbsoluteGaloisGroup K) := fixingOpenNormalSubgroup K M
  refine Additive.ofMul.injective
    (NormalLayer.eq_of_forall_le_abelianizationRestrict_eq N₀ fun V hVN₀ ↦ ?_)
  let L : IntermediateField K (SeparableClosure K) := classField K V
  have hjEL : jE.fieldRange ≤ L := (IntermediateField.le_normalClosure jE.fieldRange).trans <| by
    have hM := classField_fixingOpenNormalSubgroup
      (IsScalarTower.toAlgHom K M (SeparableClosure K))
    have hEq : (IsScalarTower.toAlgHom K M (SeparableClosure K)).fieldRange = M := by
      ext y; exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
    rw [hEq] at hM
    exact (le_of_eq hM.symm).trans ((classField_le_classField_iff K V N₀).mpr hVN₀)
  let eEL : E →ₐ[K] L :=
    { toFun := fun x ↦ ⟨jE x, hjEL ⟨x, rfl⟩⟩
      map_one' := Subtype.ext jE.map_one, map_mul' := fun x y ↦ Subtype.ext (jE.map_mul x y)
      map_zero' := Subtype.ext jE.map_zero, map_add' := fun x y ↦ Subtype.ext (jE.map_add x y)
      commutes' := fun k ↦ Subtype.ext (jE.commutes k) }
  let _ : Algebra E L := eEL.toRingHom.toAlgebra
  have _ : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x ↦ (eEL.commutes x).symm
  have _ : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  let ι : L →ₐ[K] SeparableClosure K := IsScalarTower.toAlgHom K L (SeparableClosure K)
  let ι' : L →ₐ[E] SeparableClosure E :=
    { toRingHom := (τ'.comp ι).toRingHom, commutes' := fun x ↦ τ₀.commutes x }
  rw [← fixingOpenNormalSubgroup_classField (F := K) V]
  apply (MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr).injective
  rw [abelianizationRestrict_eq_galAbelianizationRestrict,
    abelianizationRestrict_eq_galAbelianizationRestrict,
    galAbelianizationRestrict_globalAbsoluteArtinMap]
  obtain ⟨gE, hgE⟩ := QuotientGroup.mk_surjective (globalAbsoluteArtinMap E c)
  have hgE' : Additive.ofMul (gE : TopologicalAbelianization (AbsoluteGaloisGroup E)) =
      (globalClassFormation E).absoluteArtinMap (globalGroundEquiv E (.ofMul c)) := by
    rw [hgE, globalAbsoluteArtinMap_def]
  rw [← hgE, abGaloisGroupMap_mk, galAbelianizationRestrict_mk]
  have hres : ι.restrictNormalHom (absoluteGaloisGroupMap τ' gE) =
      AlgEquiv.restrictScalarsHom K (ι'.restrictNormalHom gE) := by
    refine AlgEquiv.ext fun y ↦ ?_
    apply (τ'.comp ι).injective
    have h1 : (τ'.comp ι) (ι.restrictNormalHom (absoluteGaloisGroupMap τ' gE) y) =
        τ' (absoluteGaloisGroupMap τ' gE (ι y)) :=
      congrArg τ' (ι.restrictNormalHom_commutes (absoluteGaloisGroupMap τ' gE) y)
    have h2 : τ' (absoluteGaloisGroupMap τ' gE (ι y)) = gE (τ' (ι y)) :=
      absoluteGaloisGroupMap_commutes τ' gE (ι y)
    have h3 : gE (τ' (ι y)) =
        (τ'.comp ι) ((AlgEquiv.restrictScalarsHom K (ι'.restrictNormalHom gE)) y) :=
      (ι'.restrictNormalHom_commutes gE y).symm
    exact h1.trans (h2.trans h3)
  rw [hres, globalArtinMap_ideleClassNormMap ι ι' c,
    globalArtinMap_eq_of_mk_eq_absoluteArtinMap E L ι' gE hgE']
  simp

/-- **Local--global compatibility at a finite place**. -/
theorem globalAbsoluteArtinMap_ofAdicCompletion (v : HeightOneSpectrum (𝓞 K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (x : (v.adicCompletion K)ˣ) :
    globalAbsoluteArtinMap K (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      localToGlobalAbelianGaloisMap τ (artinMap (v.adicCompletion K) x) := by
  refine eq_of_forall_galAbelianizationRestrict K fun L _ _ ↦ ?_
  have : NumberField L := NumberField.of_module_finite K L
  let ι : L →ₐ[K] SeparableClosure K := IsScalarTower.toAlgHom K L (SeparableClosure K)
  rw [galAbelianizationRestrict_globalAbsoluteArtinMap]
  change (globalArtinMap K L ι (.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x))).toMul = _
  rw [IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local, toMul_ofMul]
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap (v.adicCompletion K) x)
  rw [← hσ, localToGlobalAbelianGaloisMap_mk, galAbelianizationRestrict_mk, localArtinAt_apply,
    ← hσ, decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap ι τ σ]

/-- **Local--global compatibility at an archimedean place**. -/
theorem globalAbsoluteArtinMap_ofCompletion (w : InfinitePlace K)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure w.Completion) (x : w.Completionˣ) :
    globalAbsoluteArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w x) =
      localToGlobalAbelianGaloisMap τ (infiniteArtinAt w x) := by
  refine eq_of_forall_galAbelianizationRestrict K fun L _ _ ↦ ?_
  have : NumberField L := NumberField.of_module_finite K L
  let ι : L →ₐ[K] SeparableClosure K := IsScalarTower.toAlgHom K L (SeparableClosure K)
  rw [galAbelianizationRestrict_globalAbsoluteArtinMap]
  change (globalArtinMap K L ι (.ofMul (IdeleClassGroup.ofCompletion (𝓞 K) K w x))).toMul = _
  rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, toMul_ofMul]
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (infiniteArtinAt w x)
  rw [← hσ, localToGlobalAbelianGaloisMap_mk, galAbelianizationRestrict_mk,
    infiniteLocalArtinAt_apply, ← hσ,
    decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap ι τ σ]

/-- The relative degree $[H^+(K) : H(K)]$ divides $2^{r_1(K)}$. -/
theorem finrank_narrowHilbertClassField_over_hilbertClassField_dvd :
    Module.finrank (hilbertClassField K)
      (IntermediateField.extendScalars (hilbertClassField_le_narrowHilbertClassField K)) ∣
      2 ^ InfinitePlace.nrRealPlaces K := by
  classical
  let H : IntermediateField K (SeparableClosure K) := hilbertClassField K
  let Hplus : IntermediateField H (SeparableClosure K) :=
    IntermediateField.extendScalars (hilbertClassField_le_narrowHilbertClassField K)
  have _ : Module.Free H Hplus := Module.Free.of_divisionRing H Hplus
  have hmul : Module.finrank K (narrowHilbertClassField K) =
      Module.finrank K H * Module.finrank H Hplus := (Module.finrank_mul_finrank K H Hplus).symm
  change Module.finrank K (narrowHilbertClassField K) =
    Module.finrank K (hilbertClassField K) * Module.finrank H Hplus at hmul
  rw [finrank_narrowHilbertClassField, finrank_hilbertClassField] at hmul
  have hlagr : Nat.card (RayClassGroup (narrowModulus K)) =
      Nat.card (ClassGroup (𝓞 K)) * Nat.card (rayClassToClassGroup (narrowModulus K)).ker := by
    have heqv := QuotientGroup.quotientKerEquivOfSurjective
      (rayClassToClassGroup (narrowModulus K)) (rayClassToClassGroup_surjective (narrowModulus K))
    have hidx := Subgroup.card_mul_index (rayClassToClassGroup (narrowModulus K)).ker
    rw [Subgroup.index, Nat.card_congr heqv.toEquiv] at hidx; linarith
  rw [← Nat.card_congr (narrowEquivNarrowClassGroup (K := K)).toEquiv, hlagr,
    classNumber, ← Nat.card_eq_fintype_card] at hmul
  have hpos : 0 < Nat.card (ClassGroup (𝓞 K)) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hdeg_eq : Module.finrank H Hplus =
      Nat.card (rayClassToClassGroup (narrowModulus K)).ker :=
    Nat.eq_of_mul_eq_mul_left hpos hmul.symm
  change Module.finrank H Hplus ∣ 2 ^ InfinitePlace.nrRealPlaces K
  rw [hdeg_eq, ← range_residueSignRayClass]
  have hcardA : Nat.card ((𝓞 K ⧸ (narrowModulus K).finitePart)ˣ ×
      ((narrowModulus K).infinitePart → ℤˣ)) = 2 ^ InfinitePlace.nrRealPlaces K := by
    have : Subsingleton (𝓞 K ⧸ (narrowModulus K).finitePart) :=
      Ideal.Quotient.subsingleton_iff.mpr narrowModulus_finitePart
    have hunits : Nat.card (𝓞 K ⧸ (narrowModulus K).finitePart)ˣ = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    have huniv : (narrowModulus K).infinitePart = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr mem_narrowModulus_infinitePart
    have hz : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
    rw [Nat.card_prod, hunits, one_mul, Nat.card_pi]
    simp_rw [hz]; simp [huniv, Fintype.card_subtype]
  rw [← hcardA, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv, ← Subgroup.index]
  exact Subgroup.index_dvd_card _

/-- **Class-field lattice inclusions and narrow Hilbert degree bound**. -/
theorem classField_lattice_inclusions_and_narrow_degree (𝔪 : Modulus K) (O : NumberFieldOrder K) :
    hilbertClassField K ≤ narrowHilbertClassField K ∧
      hilbertClassField K ≤ rayClassField 𝔪 ∧
      hilbertClassField K ≤ ringClassField O ∧
      Module.finrank (hilbertClassField K)
        (IntermediateField.extendScalars (hilbertClassField_le_narrowHilbertClassField K)) ∣
        2 ^ InfinitePlace.nrRealPlaces K ∧
      (IsTotallyComplex K → narrowHilbertClassField K = hilbertClassField K) :=
  ⟨hilbertClassField_le_narrowHilbertClassField K, hilbertClassField_le_rayClassField 𝔪,
    hilbertClassField_le_ringClassField O,
    finrank_narrowHilbertClassField_over_hilbertClassField_dvd K,
    fun h ↦ @narrowHilbertClassField_eq_hilbertClassField K _ _ h⟩

end GlobalAbsoluteArtin

end NumberTheory.IdelicCFT
