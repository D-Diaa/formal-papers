/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.RelativeTrace
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.TraceShortExact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegreeTransitivity
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.TraceExact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup

/-!
# Cyclic Trace-Kernel Control and Naturality in Continuous Cohomology

This file develops cyclic trace-kernel control and tower naturality for continuous cohomology of
a profinite group `G` of `p`-cohomological dimension `≤ 2`, an open normal subgroup `V ◁ G` with
cyclic quotient `G ⧸ V = ⟨σ⟩`, and a discrete `p`-primary `G`-module `M`:
1. The surjective `G`-equivariant conjugation-difference cover
   `conjDiffTraceKerMap : DiscreteCoind G V M ↠ traceKer G V M`, `f ↦ conj σ f - f`.
2. Surjectivity of `cyclicTraceControlMap : H²(V, M) ↠ H²(G, traceKer G V M)` and the exact
   corestriction kernel identity `ker(cor : H²(V, M) → H²(G, M)) = im(conjNormalMap σ - 𝟙)`.
3. Full functorial naturality along towers `V₂ ≤ V₁ ≤ G` (with `G ⧸ V₂` abelian) and
   `G`-equivariant coefficient maps `φ : M₂ →+[G] M₁`, together with `G`-equivariance of
   `corestrictionLe`.

## Main definitions

* `coindConj`, `coindConjDiff`, `conjDiffTraceKerMap`, `conjDiffKer`, `conjDiffShortExact`:
  conjugation action on coinduced modules and the cyclic conjugation-difference short exact
  sequence covering `DiscreteCoind.traceKer G V M`.
* `cyclicTraceControlMap`: the map `H²(V, M) → H²(G, traceKer G V M)` via Shapiro's isomorphism.
* `relativeTraceCoeffMap`, `relativeTraceKerMap`: combined relative-trace and coefficient maps
  along `V₂ ≤ V₁` and `φ : M₂ →+[G] M₁`.

## Main results

* `conjDiffTraceKerMap_surjective`: surjectivity of `conj σ - 1` onto `traceKer G V M`.
* `cyclicTraceControlMap_surjective`, `ker_corestriction_h2_eq_range_conj_sub_id`,
  `exists_conj_fixed_cyclicTraceControlMap_eq`: `H²`-surjectivity, exact corestriction kernel, and
  surjectivity from `H²(V, M)^{σ = 1}` onto `ker(ι_*)`.
* `delta_naturality_relativeTraceKer`, `cyclicTraceControlMap_naturality`,
  `conjNormalMap_comp_corestrictionLe`: naturality along subgroup towers and coefficient maps.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapters I and III.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter I.
-/

public section

noncomputable section

open CategoryTheory Function TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Surjective Conjugation-Difference Cover of `traceKer` for Cyclic Quotients -/

section CyclicConjugationCover

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : Subgroup G) [V.Normal] (M : Type) [AddCommGroup M] [DistribMulAction G M]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem normal_map_conj_ge (g : G) : V ≤ V.map (MulAut.conj g).toMonoidHom :=
  (show V.map (MulAut.conj g).toMonoidHom = V from Subgroup.Normal.map_conj_eq V g).ge

/-- Conjugation by `g` on `DiscreteCoind G V M` for a normal subgroup `V ◁ G`. -/
def coindConj (g : G) : DiscreteCoind G V M →+[G] DiscreteCoind G V M :=
  DiscreteCoind.conj V V M g (normal_map_conj_ge V g)

@[simp]
theorem coindConj_apply (g : G) (f : DiscreteCoind G V M) (x : G) :
    coindConj V M g f x = g • f (g⁻¹ * x) :=
  DiscreteCoind.conj_apply g (normal_map_conj_ge V g) f x

theorem coindConj_one (f : DiscreteCoind G V M) : coindConj V M 1 f = f := by
  ext x
  rw [coindConj_apply, inv_one, one_mul, one_smul]

theorem coindConj_mul (g h : G) (f : DiscreteCoind G V M) :
    coindConj V M (g * h) f = coindConj V M g (coindConj V M h f) := by
  ext x
  rw [coindConj_apply, coindConj_apply, coindConj_apply, mul_inv_rev, mul_assoc, mul_smul]

theorem coindConj_of_mem {v : G} (hv : v ∈ V) (f : DiscreteCoind G V M) :
    coindConj V M v f = f := by
  ext x
  rw [coindConj_apply]
  have h1 : f (v⁻¹ * x) = (⟨v⁻¹, V.inv_mem hv⟩ : V) • f x :=
    DiscreteCoind.apply_mul f ⟨v⁻¹, V.inv_mem hv⟩ x
  rw [h1, Subgroup.smul_def, smul_smul, mul_inv_cancel, one_smul]

theorem coindConj_eq_of_mk_eq {g h : G}
    (hgh : (QuotientGroup.mk g : G ⧸ V) = QuotientGroup.mk h) (f : DiscreteCoind G V M) :
    coindConj V M g f = coindConj V M h f := by
  have hmem : h⁻¹ * g ∈ V := QuotientGroup.eq.mp hgh.symm
  have hfac : g = h * (h⁻¹ * g) := by group
  rw [hfac, coindConj_mul, coindConj_of_mem V M hmem]

/-- The `G`-equivariant endomorphism `conj σ - 1` of `DiscreteCoind G V M`. -/
@[expose] def coindConjDiff (σ : G) : DiscreteCoind G V M →+[G] DiscreteCoind G V M where
  toFun f := coindConj V M σ f - f
  map_zero' := by rw [_root_.map_zero, sub_zero]
  map_add' f₁ f₂ := by rw [_root_.map_add]; abel
  map_smul' g f := by rw [_root_.map_smul, smul_sub]; rfl

@[simp]
theorem coindConjDiff_apply (σ : G) (f : DiscreteCoind G V M) :
    coindConjDiff V M σ f = coindConj V M σ f - f :=
  rfl

variable [V.FiniteIndex]

/-- The `G`-equivariant map `conj σ - 1 : DiscreteCoind G V M → traceKer G V M`. -/
@[expose] def conjDiffTraceKerMap (σ : G) :
    DiscreteCoind G V M →+[G] DiscreteCoind.traceKer G V M where
  toFun f := ⟨coindConjDiff V M σ f, by
    rw [DiscreteCoind.mem_traceKer_iff, coindConjDiff_apply, map_sub,
      coindConj, DiscreteCoind.trace_conj σ (show V = V.map (MulAut.conj σ).toMonoidHom from
        (Subgroup.Normal.map_conj_eq V σ).symm), sub_self]⟩
  map_zero' := Subtype.ext (_root_.map_zero _)
  map_add' f₁ f₂ := Subtype.ext (_root_.map_add _ f₁ f₂)
  map_smul' g f := Subtype.ext (_root_.map_smul (coindConjDiff V M σ) g f)

@[simp]
theorem coe_conjDiffTraceKerMap_apply (σ : G) (f : DiscreteCoind G V M) :
    (conjDiffTraceKerMap V M σ f : DiscreteCoind G V M) = coindConj V M σ f - f :=
  rfl

/-- If `G ⧸ V` is cyclic generated by `σ`, then `conj σ - 1 : Coind_V^G M → traceKer G V M`
is surjective. -/
theorem conjDiffTraceKerMap_surjective [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul V M] (hV : IsOpen (V : Set G)) (σ : G)
    (hσ : ∀ q : G ⧸ V, q ∈ Subgroup.zpowers (QuotientGroup.mk σ)) :
    Surjective (conjDiffTraceKerMap V M σ) := by
  have _ : Finite (G ⧸ V) := Subgroup.finite_quotient_of_finiteIndex
  have hpow_nat : ∀ g : G, ∃ k : ℕ, (QuotientGroup.mk g : G ⧸ V) = QuotientGroup.mk (σ ^ k) := by
    intro g
    obtain ⟨z, hz⟩ := hσ (QuotientGroup.mk g)
    have hfin : IsOfFinOrder (QuotientGroup.mk σ : G ⧸ V) := isOfFinOrder_of_finite _
    have hpos : 0 < orderOf (QuotientGroup.mk σ : G ⧸ V) := hfin.orderOf_pos
    let ord := orderOf (QuotientGroup.mk σ : G ⧸ V)
    let k : ℕ := (z % (ord : ℤ)).toNat
    have hk_mod : (k : ℤ) = z % (ord : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hpos.ne'))
    have hpow_eq : (QuotientGroup.mk σ : G ⧸ V) ^ k = (QuotientGroup.mk σ : G ⧸ V) ^ z := by
      rw [← zpow_natCast, hk_mod, zpow_mod_orderOf]
    refine ⟨k, ?_⟩
    rw [QuotientGroup.mk_pow, hpow_eq]
    exact hz.symm
  have hmem_range_single : ∀ (g : G) (φ : DiscreteCoind G V M),
      ∃ ψ : DiscreteCoind G V M, coindConjDiff V M σ ψ = coindConj V M g φ - φ := fun g φ ↦ by
    obtain ⟨k, hk⟩ := hpow_nat g
    rw [coindConj_eq_of_mk_eq V M hk]
    refine ⟨∑ i ∈ Finset.range k, coindConj V M (σ ^ i) φ, ?_⟩
    rw [coindConjDiff_apply, map_sum, ← Finset.sum_sub_distrib]
    have hstep : ∀ i : ℕ, coindConj V M σ (coindConj V M (σ ^ i) φ) =
        coindConj V M (σ ^ (i + 1)) φ := fun i ↦ by
      rw [pow_succ', coindConj_mul]
    have htele : ∀ m : ℕ, ∑ i ∈ Finset.range m,
          (coindConj V M σ (coindConj V M (σ ^ i) φ) - coindConj V M (σ ^ i) φ) =
        coindConj V M (σ ^ m) φ - coindConj V M (σ ^ 0) φ := fun m ↦ by
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, hstep m,
          add_comm (coindConj V M (σ ^ m) φ - coindConj V M (σ ^ 0) φ), sub_add_sub_cancel]
    rw [htele k, pow_zero, coindConj_one]
  intro y
  have hy_mem :
      (y : DiscreteCoind G V M) ∈ (DiscreteCoind.traceKerCover V M).toAddMonoidHom.range := by
    rw [DiscreteCoind.range_traceKerCover V M hV]
    exact y.2
  obtain ⟨Φ, hΦ⟩ := hy_mem
  have hterm : ∀ x : G ⧸ V, ∃ ψ : DiscreteCoind G V M,
      coindConjDiff V M σ ψ = coindConj V M x.out⁻¹ (Φ x) - Φ x :=
    fun x ↦ hmem_range_single x.out⁻¹ (Φ x)
  let _ : Fintype (G ⧸ V) := Subgroup.fintypeQuotientOfFiniteIndex
  refine ⟨∑ x : G ⧸ V, (hterm x).choose, Subtype.ext ?_⟩
  rw [coe_conjDiffTraceKerMap_apply, ← coindConjDiff_apply, map_sum]
  calc ∑ x : G ⧸ V, coindConjDiff V M σ (hterm x).choose
      = ∑ x : G ⧸ V, (coindConj V M x.out⁻¹ (Φ x) - Φ x) :=
        Finset.sum_congr rfl fun x _ ↦ (hterm x).choose_spec
    _ = DiscreteCoind.traceKerCover V M Φ := (DiscreteCoind.traceKerCover_apply V M Φ).symm
    _ = y.1 := hΦ

/-- Kernel of `conjDiffTraceKerMap V M σ`, as a `G`-stable additive subgroup of `Coind_V^G M`. -/
def conjDiffKer (σ : G) : AddSubgroup (DiscreteCoind G V M) :=
  (conjDiffTraceKerMap V M σ).toAddMonoidHom.ker

instance instDistribMulActionConjDiffKer (σ : G) : DistribMulAction G (conjDiffKer V M σ) :=
  (conjDiffKer V M σ).restrictDistribMulAction fun g f hf ↦ by
    have hf' : conjDiffTraceKerMap V M σ f = 0 := hf
    change conjDiffTraceKerMap V M σ (g • f) = 0
    rw [_root_.map_smul, hf', smul_zero]

instance instContinuousSMulConjDiffKer [CompactSpace G] (σ : G) :
    ContinuousSMul G (conjDiffKer V M σ) :=
  (conjDiffKer V M σ).restrictDistribMulAction_continuousSMul fun g f hf ↦ by
    have hf' : conjDiffTraceKerMap V M σ f = 0 := hf
    change conjDiffTraceKerMap V M σ (g • f) = 0
    rw [_root_.map_smul, hf', smul_zero]

theorem isAddPGroup_conjDiffKer {p : ℕ} [CompactSpace G] (hM : IsAddPGroup p M) (σ : G) :
    IsAddPGroup p (conjDiffKer V M σ) :=
  (TauCeti.isAddPGroup_discreteCoind G V M hM).of_injective (conjDiffKer V M σ).subtype
    Subtype.val_injective

/-- Short exact sequence `0 → conjDiffKer → Coind_V^G M →[conj σ - 1] traceKer G V M → 0`. -/
def conjDiffShortExact [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
    (hV : IsOpen (V : Set G)) (σ : G)
    (hσ : ∀ q : G ⧸ V, q ∈ Subgroup.zpowers (QuotientGroup.mk σ)) :
    DiscreteShortExact G (conjDiffKer V M σ) (DiscreteCoind G V M) (DiscreteCoind.traceKer G V M)
    where
  incl := (conjDiffKer V M σ).subtype
  proj := (conjDiffTraceKerMap V M σ).toAddMonoidHom
  incl_equivariant _ _ := rfl
  proj_equivariant g f := _root_.map_smul (conjDiffTraceKerMap V M σ) g f
  incl_injective := Subtype.val_injective
  proj_surjective := conjDiffTraceKerMap_surjective V M hV σ hσ
  exact f := ⟨fun hf ↦ ⟨⟨f, hf⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩

end CyclicConjugationCover

/-! ### 2. `H²` Surjectivity, Corestriction Kernel, and Cyclic Trace Control Map -/

section CyclicTraceControlMap

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (V : Subgroup G) [V.Normal] [V.FiniteIndex]
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The map `H²(V, M) → H²(G, traceKer G V M)` induced by `conj σ - 1` through `shapiroIso`. -/
def cyclicTraceControlMap (hV : IsOpen (V : Set G)) (σ : G) :
    continuousCohomology 2 (ofDiscreteModule ℤ V M) ⟶
      continuousCohomology 2 (ofDiscreteModule ℤ G (DiscreteCoind.traceKer G V M)) :=
  (shapiroIso V (V.isClosed_of_isOpen hV) M 2).inv ≫
    coeffMap (ofDiscreteModuleMap (conjDiffTraceKerMap V M σ).toAddMonoidHom.toIntLinearMap
      fun g f ↦ _root_.map_smul (conjDiffTraceKerMap V M σ) g f) 2

/-- Under `shapiroIso`, `ι_* ∘ cyclicTraceControlMap` equals `conjNormalMap σ - 𝟙`. -/
theorem cyclicTraceControlMap_comp_incl_comp_shapiro (hV : IsOpen (V : Set G)) (σ : G)
    (y : continuousCohomology 2 (ofDiscreteModule ℤ V M)) :
    (shapiroMap V M 2).hom
        ((coeffMap (ofDiscreteModuleMap (DiscreteCoind.traceKer G V M).subtype.toIntLinearMap
          (fun _ _ ↦ rfl)) 2).hom ((cyclicTraceControlMap V M hV σ).hom y)) =
      (conjNormalMap V M σ 2).hom y - y := by
  have hcomp_mod : ofDiscreteModuleMap (conjDiffTraceKerMap V M σ).toAddMonoidHom.toIntLinearMap
        (fun g f ↦ _root_.map_smul (conjDiffTraceKerMap V M σ) g f) ≫
      ofDiscreteModuleMap (DiscreteCoind.traceKer G V M).subtype.toIntLinearMap (fun _ _ ↦ rfl) =
      ofDiscreteModuleMap (coindConj V M σ).toAddMonoidHom.toIntLinearMap
        (fun g f ↦ _root_.map_smul (coindConj V M σ) g f) -
      𝟙 (ofDiscreteModule ℤ G (DiscreteCoind G V M)) := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun (f : DiscreteCoind G V M) ↦ ?_)
    rfl
  change (cyclicTraceControlMap V M hV σ ≫
    coeffMap (ofDiscreteModuleMap (DiscreteCoind.traceKer G V M).subtype.toIntLinearMap
      (fun _ _ ↦ rfl)) 2 ≫ shapiroMap V M 2).hom y = _
  rw [cyclicTraceControlMap, Category.assoc, ← coeffMap_comp_assoc, hcomp_mod]
  have hsub : coeffMap (ofDiscreteModuleMap (coindConj V M σ).toAddMonoidHom.toIntLinearMap
        (fun g f ↦ _root_.map_smul (coindConj V M σ) g f) -
      𝟙 (ofDiscreteModule ℤ G (DiscreteCoind G V M))) 2 =
      coeffMap (ofDiscreteModuleMap (coindConj V M σ).toAddMonoidHom.toIntLinearMap
        (fun g f ↦ _root_.map_smul (coindConj V M σ) g f)) 2 -
      𝟙 (continuousCohomology 2 (ofDiscreteModule ℤ G (DiscreteCoind G V M))) := by
    have h1 : (continuousCohomologyFunctor ℤ G 2).map
        (ofDiscreteModuleMap (coindConj V M σ).toAddMonoidHom.toIntLinearMap
          (fun g f ↦ _root_.map_smul (coindConj V M σ) g f) -
        𝟙 (ofDiscreteModule ℤ G (DiscreteCoind G V M))) =
        (continuousCohomologyFunctor ℤ G 2).map
          (ofDiscreteModuleMap (coindConj V M σ).toAddMonoidHom.toIntLinearMap
            (fun g f ↦ _root_.map_smul (coindConj V M σ) g f)) -
        (continuousCohomologyFunctor ℤ G 2).map
          (𝟙 (ofDiscreteModule ℤ G (DiscreteCoind G V M))) :=
      (continuousCohomologyFunctor ℤ G 2).map_sub
    rw [continuousCohomologyFunctor_map, continuousCohomologyFunctor_map,
      continuousCohomologyFunctor_map, coeffMap_id] at h1
    exact h1
  rw [hsub, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub]
  have hsh : coeffMap (ofDiscreteModuleMap (coindConj V M σ).toAddMonoidHom.toIntLinearMap
        (fun g f ↦ _root_.map_smul (coindConj V M σ) g f)) 2 ≫ shapiroMap V M 2 =
      shapiroMap V M 2 ≫ conjNormalMap V M σ 2 :=
    (shapiroMap_comp_conjNormalMap V M σ 2).symm
  rw [hsh, ← Category.assoc, shapiroIso_inv_shapiroMap, Category.id_comp]
  rfl

/-- `cyclicTraceControlMap` is surjective whenever `cd_p(G) ≤ 2` and `M` is `p`-primary. -/
theorem cyclicTraceControlMap_surjective {p : ℕ}
    (hcd : cohomologicalDimensionAt.{0} p G ≤ 2) (hM : IsAddPGroup p M)
    (hV : IsOpen (V : Set G)) (σ : G)
    (hσ : ∀ q : G ⧸ V, q ∈ Subgroup.zpowers (QuotientGroup.mk σ)) :
    Surjective (cyclicTraceControlMap V M hV σ).hom := by
  have _ : Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ G (conjDiffKer V M σ))) :=
    (cohomologicalDimensionLE_iff.mp ((cohomologicalDimensionAt_le_iff p G 2).mp hcd))
      (conjDiffKer V M σ) (isAddPGroup_conjDiffKer V M hM σ) 3 (by omega)
  have hproj_surj : Surjective
      (coeffMap (ofDiscreteModuleMap (conjDiffTraceKerMap V M σ).toAddMonoidHom.toIntLinearMap
        fun g f ↦ _root_.map_smul (conjDiffTraceKerMap V M σ) g f) 2).hom :=
    (conjDiffShortExact V M hV σ hσ).coeffMap_proj_surjective (n := 2)
  intro z
  obtain ⟨u, hu⟩ := hproj_surj z
  refine ⟨(shapiroMap V M 2).hom u, ?_⟩
  change (coeffMap _ 2).hom (((shapiroIso V (V.isClosed_of_isOpen hV) M 2).inv).hom
    ((shapiroMap V M 2).hom u)) = z
  have hcancel : ((shapiroIso V (V.isClosed_of_isOpen hV) M 2).inv).hom
      ((shapiroMap V M 2).hom u) = u := by
    have h := congrArg (fun φ ↦ φ.hom u)
      (shapiroMap_shapiroIso_inv V (V.isClosed_of_isOpen hV) M 2)
    simpa only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, TopModuleCat.hom_id,
      ContinuousLinearMap.id_apply] using h
  rw [hcancel, hu]

/-- Kernel of `ι_* ∘ cyclicTraceControlMap` is precisely the `σ`-fixed subgroup of `H²(V, M)`. -/
theorem coeffMap_incl_cyclicTraceControlMap_eq_zero_iff (hV : IsOpen (V : Set G)) (σ : G)
    (y : continuousCohomology 2 (ofDiscreteModule ℤ V M)) :
    (coeffMap (ofDiscreteModuleMap (DiscreteCoind.traceKer G V M).subtype.toIntLinearMap
      (fun _ _ ↦ rfl)) 2).hom ((cyclicTraceControlMap V M hV σ).hom y) = 0 ↔
      (conjNormalMap V M σ 2).hom y = y := by
  have hsh_inj : Injective (shapiroMap V M 2).hom :=
    Function.LeftInverse.injective (g := (shapiroIso V (V.isClosed_of_isOpen hV) M 2).inv.hom)
      fun u ↦ by
        have h := congrArg (fun φ ↦ φ.hom u)
          (shapiroMap_shapiroIso_inv V (V.isClosed_of_isOpen hV) M 2)
        simpa only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, TopModuleCat.hom_id,
          ContinuousLinearMap.id_apply] using h
  constructor
  · intro h0
    have h1 := cyclicTraceControlMap_comp_incl_comp_shapiro V M hV σ y
    rw [h0, _root_.map_zero] at h1
    exact sub_eq_zero.mp h1.symm
  · intro hfix
    apply hsh_inj
    rw [_root_.map_zero, cyclicTraceControlMap_comp_incl_comp_shapiro V M hV σ y, hfix, sub_self]

/-- **Corestriction kernel on `H²`**: under `cd_p(G) ≤ 2` and cyclic quotient `G ⧸ V = ⟨σ⟩`,
`ker(cor : H²(V, M) → H²(G, M)) = im(conjNormalMap σ - 𝟙)`. -/
theorem ker_corestriction_h2_eq_range_conj_sub_id {p : ℕ}
    (hcd : cohomologicalDimensionAt.{0} p G ≤ 2) (hM : IsAddPGroup p M)
    (hV : IsOpen (V : Set G)) (σ : G)
    (hσ : ∀ q : G ⧸ V, q ∈ Subgroup.zpowers (QuotientGroup.mk σ))
    (x : continuousCohomology 2 (ofDiscreteModule ℤ V M)) :
    (corestriction V M hV 2).hom x = 0 ↔
      ∃ y : continuousCohomology 2 (ofDiscreteModule ℤ V M),
        (conjNormalMap V M σ 2).hom y - y = x := by
  let S := DiscreteCoind.traceShortExact G V M hV
  have hcor_eq : (corestriction V M hV 2).hom x =
      (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 2).hom
        ((shapiroIso V (V.isClosed_of_isOpen hV) M 2).inv.hom x) := by
    have h := congrArg (fun φ ↦ φ.hom x) (corestriction_def V M hV 2)
    simpa only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, S,
      DiscreteCoind.traceShortExact_proj] using h
  have hincl_eq : coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 2 =
      coeffMap (ofDiscreteModuleMap (DiscreteCoind.traceKer G V M).subtype.toIntLinearMap
        (fun _ _ ↦ rfl)) 2 := by
    congr 1
    refine TopRep.hom_ext (DFunLike.ext _ _ fun f ↦ ?_)
    change S.incl f = f.1
    rw [DiscreteCoind.traceShortExact_incl]
    rfl
  constructor
  · intro h0
    rw [hcor_eq] at h0
    obtain ⟨w, hw⟩ := (S.longExact_exact₂ 2 _).mp h0
    obtain ⟨y, rfl⟩ := cyclicTraceControlMap_surjective V M hcd hM hV σ hσ w
    refine ⟨y, ?_⟩
    rw [← cyclicTraceControlMap_comp_incl_comp_shapiro V M hV σ y]
    have hw' : (coeffMap (ofDiscreteModuleMap (DiscreteCoind.traceKer G V M).subtype.toIntLinearMap
          (fun _ _ ↦ rfl)) 2).hom ((cyclicTraceControlMap V M hV σ).hom y) =
        (shapiroIso V (V.isClosed_of_isOpen hV) M 2).inv.hom x := by
      simpa only [hincl_eq] using hw
    have hsh := congrArg (shapiroMap V M 2).hom hw'
    have hinv : (shapiroMap V M 2).hom
        ((shapiroIso V (V.isClosed_of_isOpen hV) M 2).inv.hom x) = x := by
      have h := congrArg (fun φ ↦ φ.hom x)
        (shapiroIso_inv_shapiroMap V (V.isClosed_of_isOpen hV) M 2)
      simpa only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, TopModuleCat.hom_id,
        ContinuousLinearMap.id_apply] using h
    exact hsh.trans hinv
  · rintro ⟨y, rfl⟩
    rw [← cyclicTraceControlMap_comp_incl_comp_shapiro V M hV σ y]
    change (coeffMap _ 2 ≫ shapiroMap V M 2 ≫ corestriction V M hV 2).hom
      ((cyclicTraceControlMap V M hV σ).hom y) = 0
    rw [shapiroMap_comp_corestriction V M hV 2]
    have hmem : (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 2).hom
        ((coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 2).hom
          ((cyclicTraceControlMap V M hV σ).hom y)) = 0 :=
      (S.longExact_exact₂ 2 _).mpr ⟨(cyclicTraceControlMap V M hV σ).hom y, rfl⟩
    simpa only [hincl_eq, TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, S,
      DiscreteCoind.traceShortExact_proj] using hmem

/-- Surjectivity of `cyclicTraceControlMap` from `H²(V, M)^{σ = 1}` onto `ker(ι_*) = im(δ₁)`. -/
theorem exists_conj_fixed_cyclicTraceControlMap_eq {p : ℕ}
    (hcd : cohomologicalDimensionAt.{0} p G ≤ 2) (hM : IsAddPGroup p M)
    (hV : IsOpen (V : Set G)) (σ : G)
    (hσ : ∀ q : G ⧸ V, q ∈ Subgroup.zpowers (QuotientGroup.mk σ))
    (z : continuousCohomology 2 (ofDiscreteModule ℤ G (DiscreteCoind.traceKer G V M)))
    (hz : (coeffMap (ofDiscreteModuleMap (DiscreteCoind.traceKer G V M).subtype.toIntLinearMap
      (fun _ _ ↦ rfl)) 2).hom z = 0) :
    ∃ y : continuousCohomology 2 (ofDiscreteModule ℤ V M),
      (conjNormalMap V M σ 2).hom y = y ∧ (cyclicTraceControlMap V M hV σ).hom y = z := by
  obtain ⟨y, rfl⟩ := cyclicTraceControlMap_surjective V M hcd hM hV σ hσ z
  exact ⟨y, (coeffMap_incl_cyclicTraceControlMap_eq_zero_iff V M hV σ y).mp hz, rfl⟩

end CyclicTraceControlMap

/-! ### 3. Tower Naturality and `G`-Equivariance of Relative Corestriction -/

section TowerNaturality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  (V₁ V₂ : Subgroup G) [V₁.Normal] [V₂.Normal] [V₁.FiniteIndex] [V₂.FiniteIndex]
  (hV₂₁ : V₂ ≤ V₁)
  {M₁ M₂ : Type} [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
  [DistribMulAction G M₁] [ContinuousSMul G M₁]
  [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
  [DistribMulAction G M₂] [ContinuousSMul G M₂]

/-- Combined relative-trace and coefficient map `Coind_{V₂}^G M₂ →+[G] Coind_{V₁}^G M₁`. -/
def relativeTraceCoeffMap (φ : M₂ →+[G] M₁) :
    DiscreteCoind G V₂ M₂ →+[G] DiscreteCoind G V₁ M₁ where
  toAddMonoidHom :=
    (DiscreteCoind.map (G := G) (U := V₁) φ.toAddMonoidHom.toIntLinearMap
      (fun v m ↦ _root_.map_smul φ (v : G) m)).toAddMonoidHom.comp
    (DiscreteCoind.relativeTrace V₁ V₂ hV₂₁ M₂ (Subgroup.subgroupOf_smul_eq V₁ V₂ M₂)
      isClosed_closure.isCompact).toAddMonoidHom
  map_smul' g f := by
    change DiscreteCoind.map _ _ (DiscreteCoind.relativeTrace _ _ _ _ _ _ (g • f)) =
      g • DiscreteCoind.map _ _ (DiscreteCoind.relativeTrace _ _ _ _ _ _ f)
    rw [_root_.map_smul]
    exact DiscreteCoind.map_smul (G := G) (U := V₁) φ.toAddMonoidHom.toIntLinearMap
      (fun v m ↦ _root_.map_smul φ (v : G) m) g _

omit [TotallyDisconnectedSpace G] [V₁.Normal] [V₂.Normal] [V₁.FiniteIndex]
  [TopologicalSpace M₁] [DiscreteTopology M₁] [ContinuousSMul G M₁]
  [TopologicalSpace M₂] [DiscreteTopology M₂] [ContinuousSMul G M₂] in
theorem relativeTraceCoeffMap_apply (φ : M₂ →+[G] M₁) (f : DiscreteCoind G V₂ M₂) (x : G) :
    relativeTraceCoeffMap V₁ V₂ hV₂₁ φ f x =
      φ (DiscreteCoind.relativeTrace V₁ V₂ hV₂₁ M₂ (Subgroup.subgroupOf_smul_eq V₁ V₂ M₂)
        isClosed_closure.isCompact f x) :=
  DiscreteCoind.map_apply _ _ _ _

omit [TotallyDisconnectedSpace G] [V₁.Normal] [V₂.Normal]
  [TopologicalSpace M₁] [DiscreteTopology M₁] [ContinuousSMul G M₁]
  [TopologicalSpace M₂] [DiscreteTopology M₂] [ContinuousSMul G M₂] in
/-- `relativeTraceCoeffMap` commutes with `DiscreteCoind.trace`. -/
theorem trace_relativeTraceCoeffMap (φ : M₂ →+[G] M₁) (f : DiscreteCoind G V₂ M₂) :
    DiscreteCoind.trace G V₁ M₁ (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ f) =
      φ (DiscreteCoind.trace G V₂ M₂ f) := by
  let _ : Fintype (G ⧸ V₁) := Subgroup.fintypeQuotientOfFiniteIndex
  let _ : Fintype (G ⧸ V₂) := Subgroup.fintypeQuotientOfFiniteIndex
  let _ : Fintype (V₁ ⧸ V₂.subgroupOf V₁) := Subgroup.fintypeQuotientOfFiniteIndex
  have htr_map : DiscreteCoind.trace G V₁ M₁ (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ f) =
      φ (DiscreteCoind.trace G V₁ M₂
        (DiscreteCoind.relativeTrace V₁ V₂ hV₂₁ M₂ (Subgroup.subgroupOf_smul_eq V₁ V₂ M₂)
          isClosed_closure.isCompact f)) := by
    rw [DiscreteCoind.trace_apply, DiscreteCoind.trace_apply, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [_root_.map_smul, relativeTraceCoeffMap_apply]
  rw [htr_map]
  congr 1
  let e := Subgroup.quotientEquivProdOfLE' hV₂₁ Quotient.out Quotient.out_eq
  rw [DiscreteCoind.trace_eq_sum_transversal
    (Subgroup.compositeTransversal G V₁ V₂ hV₂₁ Quotient.out Quotient.out_eq Quotient.out)
    (Subgroup.compositeTransversal_spec G V₁ V₂ hV₂₁ Quotient.out Quotient.out_eq
      Quotient.out Quotient.out_eq), DiscreteCoind.trace_apply, ← e.symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [DiscreteCoind.relativeTrace_apply_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Subgroup.compositeTransversal_apply, e, e.apply_symm_apply, mul_smul,
    Subgroup.smul_def, mul_inv_rev]
  rfl

/-- Restriction of `relativeTraceCoeffMap` to `traceKer G V₂ M₂ →+[G] traceKer G V₁ M₁`. -/
def relativeTraceKerMap (φ : M₂ →+[G] M₁) :
    DiscreteCoind.traceKer G V₂ M₂ →+[G] DiscreteCoind.traceKer G V₁ M₁ where
  toFun f := ⟨relativeTraceCoeffMap V₁ V₂ hV₂₁ φ f.1, by
    rw [DiscreteCoind.mem_traceKer_iff, trace_relativeTraceCoeffMap,
      DiscreteCoind.mem_traceKer_iff.mp f.2, _root_.map_zero]⟩
  map_zero' := Subtype.ext (_root_.map_zero _)
  map_add' f₁ f₂ := Subtype.ext (_root_.map_add _ f₁.1 f₂.1)
  map_smul' g f := Subtype.ext (_root_.map_smul (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ) g f.1)

omit [TotallyDisconnectedSpace G] [V₁.FiniteIndex]
  [TopologicalSpace M₁] [DiscreteTopology M₁] [ContinuousSMul G M₁]
  [TopologicalSpace M₂] [DiscreteTopology M₂] [ContinuousSMul G M₂] in
/-- `relativeTraceCoeffMap` commutes with conjugation by any `g : G` when `G ⧸ V₂` is abelian. -/
theorem relativeTraceCoeffMap_coindConj (hab : ∀ g t : G, g⁻¹ * t * g * t⁻¹ ∈ V₂)
    (φ : M₂ →+[G] M₁) (g : G) (f : DiscreteCoind G V₂ M₂) :
    relativeTraceCoeffMap V₁ V₂ hV₂₁ φ (coindConj V₂ M₂ g f) =
      coindConj V₁ M₁ g (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ f) := by
  let _ : Fintype (V₁ ⧸ V₂.subgroupOf V₁) := Subgroup.fintypeQuotientOfFiniteIndex
  ext x
  rw [coindConj_apply, relativeTraceCoeffMap_apply, relativeTraceCoeffMap_apply,
    DiscreteCoind.relativeTrace_apply_eq_sum, DiscreteCoind.relativeTrace_apply_eq_sum,
    map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Subgroup.smul_def, Subgroup.smul_def, _root_.map_smul, _root_.map_smul, coindConj_apply,
    _root_.map_smul, smul_smul, smul_smul]
  have hcomm : g⁻¹ * (t.out : G)⁻¹ * g * (t.out : G) ∈ V₂ := by
    simpa only [inv_inv] using hab g (t.out : G)⁻¹
  have hfac : g⁻¹ * ((t.out⁻¹ : V₁) : G) * x =
      (⟨g⁻¹ * (t.out : G)⁻¹ * g * (t.out : G), hcomm⟩ : V₂) *
        (((t.out⁻¹ : V₁) : G) * (g⁻¹ * x)) := by
    change g⁻¹ * (t.out : G)⁻¹ * x =
      (g⁻¹ * (t.out : G)⁻¹ * g * (t.out : G)) * ((t.out : G)⁻¹ * (g⁻¹ * x))
    group
  rw [← mul_assoc, hfac, DiscreteCoind.apply_mul f, Subgroup.smul_def, _root_.map_smul, smul_smul]
  congr 1
  change (t.out : G) * g * (g⁻¹ * (t.out : G)⁻¹ * g * (t.out : G)) = g * (t.out : G)
  group

omit [TotallyDisconnectedSpace G] [V₁.Normal] [V₂.Normal] in
/-- Naturality of the trace connecting map `δ₁` along `relativeTraceKerMap`. -/
theorem delta_naturality_relativeTraceKer (hV₁ : IsOpen (V₁ : Set G)) (hV₂ : IsOpen (V₂ : Set G))
    (φ : M₂ →+[G] M₁) :
    (DiscreteCoind.traceShortExact G V₂ M₂ hV₂).delta 1 ≫
        coeffMap (ofDiscreteModuleMap
          (relativeTraceKerMap V₁ V₂ hV₂₁ φ).toAddMonoidHom.toIntLinearMap
          fun g f ↦ _root_.map_smul (relativeTraceKerMap V₁ V₂ hV₂₁ φ) g f) 2 =
      coeffMap (ofDiscreteModuleMap φ.toAddMonoidHom.toIntLinearMap
          fun g m ↦ _root_.map_smul φ g m) 1 ≫
        (DiscreteCoind.traceShortExact G V₁ M₁ hV₁).delta 1 :=
  (DiscreteCoind.traceShortExact G V₂ M₂ hV₂).delta_naturality
    (DiscreteCoind.traceShortExact G V₁ M₁ hV₁)
    (relativeTraceKerMap V₁ V₂ hV₂₁ φ) (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ) φ
    (fun _ ↦ by
      rw [DiscreteCoind.traceShortExact_incl, DiscreteCoind.traceShortExact_incl]
      rfl)
    (fun f ↦ by
      rw [DiscreteCoind.traceShortExact_proj, DiscreteCoind.traceShortExact_proj]
      exact (trace_relativeTraceCoeffMap V₁ V₂ hV₂₁ φ f).symm) 1

omit [V₁.Normal] [V₂.Normal] [V₁.FiniteIndex] [ContinuousSMul G M₁] in
/-- Under `shapiroMap`, `relativeTraceCoeffMap` is `corestrictionLe` followed by `coeffMap φ`. -/
theorem coeffMap_relativeTraceCoeffMap_comp_shapiro (hV₁ : IsOpen (V₁ : Set G))
    (hV₂ : IsOpen (V₂ : Set G)) (φ : M₂ →+[G] M₁) (n : ℕ) :
    coeffMap (ofDiscreteModuleMap (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ).toAddMonoidHom.toIntLinearMap
        fun g f ↦ _root_.map_smul (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ) g f) n ≫
      shapiroMap V₁ M₁ n =
      shapiroMap V₂ M₂ n ≫
        corestrictionLe V₁ V₂ hV₂₁ M₂ (V₁.isClosed_of_isOpen hV₁)
          (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) n ≫
        coeffMap (ofDiscreteModuleMap (G := V₁) φ.toAddMonoidHom.toIntLinearMap
          fun v m ↦ by
            change φ ((v : G) • m) = (v : G) • φ m
            exact _root_.map_smul φ (v : G) m) n := by
  let _ : CompactSpace V₁ := isCompact_iff_compactSpace.mp (V₁.isClosed_of_isOpen hV₁).isCompact
  let c := DiscreteCoind.transIso (A := M₂) (U := V₁) (V := V₂.subgroupOf V₁) (W := V₂)
    (Subgroup.map_subgroupOf_eq_of_le hV₂₁) (Subgroup.subgroupOf_smul_eq V₁ V₂ M₂)
    isClosed_closure.isCompact
  let tV₂₁ : ofDiscreteModule ℤ G (DiscreteCoind G V₁ (DiscreteCoind V₁ (V₂.subgroupOf V₁) M₂)) ⟶
      ofDiscreteModule ℤ G (DiscreteCoind G V₁ M₂) :=
    ofDiscreteModuleMap
      (DiscreteCoind.map (G := G) (U := V₁)
        (DiscreteCoind.trace V₁ (V₂.subgroupOf V₁) M₂).toAddMonoidHom.toIntLinearMap
        (fun u f ↦ by
          change DiscreteCoind.trace V₁ (V₂.subgroupOf V₁) M₂ (u • f) =
            u • DiscreteCoind.trace V₁ (V₂.subgroupOf V₁) M₂ f
          exact _root_.map_smul (DiscreteCoind.trace V₁ (V₂.subgroupOf V₁) M₂) u f)
        ).toAddMonoidHom.toIntLinearMap
      fun g f ↦ DiscreteCoind.map_smul _ _ g f
  let mφ : ofDiscreteModule ℤ G (DiscreteCoind G V₁ M₂) ⟶
      ofDiscreteModule ℤ G (DiscreteCoind G V₁ M₁) :=
    ofDiscreteModuleMap
      (DiscreteCoind.map (G := G) (U := V₁) φ.toAddMonoidHom.toIntLinearMap
        fun v m ↦ by
          change φ ((v : G) • m) = (v : G) • φ m
          exact _root_.map_smul φ (v : G) m).toAddMonoidHom.toIntLinearMap
      fun g f ↦ DiscreteCoind.map_smul _ _ g f
  have hfac : ofDiscreteModuleMap (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ).toAddMonoidHom.toIntLinearMap
        (fun g f ↦ _root_.map_smul (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ) g f) =
      c.inv ≫ tV₂₁ ≫ mφ := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun (f : DiscreteCoind G V₂ M₂) ↦
      DiscreteCoind.ext fun x ↦ ?_)
    let rhs : DiscreteCoind G V₁ M₁ := (c.inv ≫ tV₂₁ ≫ mφ).hom f
    let f0 : DiscreteCoind G V₁ (DiscreteCoind V₁ (V₂.subgroupOf V₁) M₂) := c.inv.hom f
    let g1 : DiscreteCoind G V₁ M₂ := tV₂₁.hom f0
    have hc : f0 =
        (DiscreteCoind.transEquiv (A := M₂) (U := V₁) (V := V₂.subgroupOf V₁) (W := V₂)
          (Subgroup.map_subgroupOf_eq_of_le hV₂₁) (Subgroup.subgroupOf_smul_eq V₁ V₂ M₂)
          isClosed_closure.isCompact).symm f :=
      DiscreteCoind.transIso_inv_apply _ _ _ f
    have hg1 : g1 x = DiscreteCoind.trace V₁ (V₂.subgroupOf V₁) M₂ (f0 x) :=
      DiscreteCoind.map_apply _ _ f0 x
    have hg2 : rhs x = φ (g1 x) :=
      DiscreteCoind.map_apply _ _ g1 x
    change relativeTraceCoeffMap V₁ V₂ hV₂₁ φ f x = rhs x
    rw [relativeTraceCoeffMap_apply, DiscreteCoind.relativeTrace_apply, hg2, hg1, hc]
  have hsh_cor : shapiroMap (V₂.subgroupOf V₁) M₂ n ≫
      corestriction (G := V₁) (V₂.subgroupOf V₁) M₂ (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) n =
      coeffMap (ofDiscreteModuleMap
        (DiscreteCoind.trace V₁ (V₂.subgroupOf V₁) M₂).toAddMonoidHom.toIntLinearMap
        fun u f ↦ _root_.map_smul (DiscreteCoind.trace V₁ (V₂.subgroupOf V₁) M₂) u f) n :=
    shapiroMap_comp_corestriction (G := V₁) (V₂.subgroupOf V₁) M₂
      (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) n
  have htr : coeffMap c.inv n ≫ shapiroMap V₁ (DiscreteCoind V₁ (V₂.subgroupOf V₁) M₂) n ≫
      shapiroMap (V₂.subgroupOf V₁) M₂ n =
      shapiroMap V₂ M₂ n ≫ subgroupOfMap V₁ V₂ hV₂₁ M₂ n :=
    shapiroMap_trans V₁ V₂ hV₂₁ M₂ n
  have hnat1 := shapiroMap_naturality V₁ M₂ (B := M₁) φ.toAddMonoidHom
    (fun v m ↦ by change φ ((v : G) • m) = (v : G) • φ m; exact _root_.map_smul φ (v : G) m) n
  have hnat2 := shapiroMap_naturality V₁ (DiscreteCoind V₁ (V₂.subgroupOf V₁) M₂) (B := M₂)
    (DiscreteCoind.trace V₁ (V₂.subgroupOf V₁) M₂).toAddMonoidHom
    (fun u f ↦ _root_.map_smul (DiscreteCoind.trace V₁ (V₂.subgroupOf V₁) M₂) u f) n
  calc coeffMap (ofDiscreteModuleMap
          (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ).toAddMonoidHom.toIntLinearMap
          fun g f ↦ _root_.map_smul (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ) g f) n ≫
        shapiroMap V₁ M₁ n
      = coeffMap c.inv n ≫ coeffMap tV₂₁ n ≫ coeffMap mφ n ≫ shapiroMap V₁ M₁ n := by
        rw [hfac, coeffMap_comp, coeffMap_comp, Category.assoc, Category.assoc]
    _ = coeffMap c.inv n ≫ (coeffMap tV₂₁ n ≫ shapiroMap V₁ M₂ n) ≫
        coeffMap (ofDiscreteModuleMap (G := V₁) φ.toAddMonoidHom.toIntLinearMap
          fun v m ↦ by
            change φ ((v : G) • m) = (v : G) • φ m
            exact _root_.map_smul φ (v : G) m) n := by
        rw [hnat1, Category.assoc]
    _ = (coeffMap c.inv n ≫ shapiroMap V₁ (DiscreteCoind V₁ (V₂.subgroupOf V₁) M₂) n ≫
        shapiroMap (V₂.subgroupOf V₁) M₂ n) ≫
        corestriction (G := V₁) (V₂.subgroupOf V₁) M₂ (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) n ≫
        coeffMap (ofDiscreteModuleMap (G := V₁) φ.toAddMonoidHom.toIntLinearMap
          fun v m ↦ by
            change φ ((v : G) • m) = (v : G) • φ m
            exact _root_.map_smul φ (v : G) m) n := by
        rw [hnat2, ← hsh_cor]
        simp only [Category.assoc]
    _ = shapiroMap V₂ M₂ n ≫
        corestrictionLe V₁ V₂ hV₂₁ M₂ (V₁.isClosed_of_isOpen hV₁)
          (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) n ≫
        coeffMap (ofDiscreteModuleMap (G := V₁) φ.toAddMonoidHom.toIntLinearMap
          fun v m ↦ by
            change φ ((v : G) • m) = (v : G) • φ m
            exact _root_.map_smul φ (v : G) m) n := by
        rw [htr, corestrictionLe_def]
        simp only [Category.assoc]

/-- Naturality of `cyclicTraceControlMap` along `V₂ ≤ V₁` and `φ : M₂ →+[G] M₁`. -/
theorem cyclicTraceControlMap_naturality (hab : ∀ g t : G, g⁻¹ * t * g * t⁻¹ ∈ V₂)
    (hV₁ : IsOpen (V₁ : Set G)) (hV₂ : IsOpen (V₂ : Set G)) (φ : M₂ →+[G] M₁) (σ : G) :
    corestrictionLe V₁ V₂ hV₂₁ M₂ (V₁.isClosed_of_isOpen hV₁)
        (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) 2 ≫
      coeffMap (ofDiscreteModuleMap (G := V₁) φ.toAddMonoidHom.toIntLinearMap
        fun v m ↦ by
          change φ ((v : G) • m) = (v : G) • φ m
          exact _root_.map_smul φ (v : G) m) 2 ≫
      cyclicTraceControlMap V₁ M₁ hV₁ σ =
      cyclicTraceControlMap V₂ M₂ hV₂ σ ≫
        coeffMap (ofDiscreteModuleMap
          (relativeTraceKerMap V₁ V₂ hV₂₁ φ).toAddMonoidHom.toIntLinearMap
          fun g f ↦ _root_.map_smul (relativeTraceKerMap V₁ V₂ hV₂₁ φ) g f) 2 := by
  have _ := isIso_shapiroMap V₂ (V₂.isClosed_of_isOpen hV₂) M₂ 2
  rw [← cancel_epi (shapiroMap V₂ M₂ 2)]
  have hsh_left : shapiroMap V₂ M₂ 2 ≫
      corestrictionLe V₁ V₂ hV₂₁ M₂ (V₁.isClosed_of_isOpen hV₁)
        (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) 2 ≫
      coeffMap (ofDiscreteModuleMap (G := V₁) φ.toAddMonoidHom.toIntLinearMap
        fun v m ↦ by
          change φ ((v : G) • m) = (v : G) • φ m
          exact _root_.map_smul φ (v : G) m) 2 =
      coeffMap (ofDiscreteModuleMap
        (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ).toAddMonoidHom.toIntLinearMap
        fun g f ↦ _root_.map_smul (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ) g f) 2 ≫
      shapiroMap V₁ M₁ 2 :=
    (coeffMap_relativeTraceCoeffMap_comp_shapiro V₁ V₂ hV₂₁ hV₁ hV₂ φ 2).symm
  have hL : shapiroMap V₂ M₂ 2 ≫
      corestrictionLe V₁ V₂ hV₂₁ M₂ (V₁.isClosed_of_isOpen hV₁)
        (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) 2 ≫
      coeffMap (ofDiscreteModuleMap (G := V₁) φ.toAddMonoidHom.toIntLinearMap
        fun v m ↦ by
          change φ ((v : G) • m) = (v : G) • φ m
          exact _root_.map_smul φ (v : G) m) 2 ≫
      cyclicTraceControlMap V₁ M₁ hV₁ σ =
      coeffMap (ofDiscreteModuleMap
        (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ).toAddMonoidHom.toIntLinearMap
        fun g f ↦ _root_.map_smul (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ) g f) 2 ≫
      coeffMap (ofDiscreteModuleMap (conjDiffTraceKerMap V₁ M₁ σ).toAddMonoidHom.toIntLinearMap
        fun g f ↦ _root_.map_smul (conjDiffTraceKerMap V₁ M₁ σ) g f) 2 := by
    calc _ = (shapiroMap V₂ M₂ 2 ≫
          corestrictionLe V₁ V₂ hV₂₁ M₂ (V₁.isClosed_of_isOpen hV₁)
            (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) 2 ≫
          coeffMap (ofDiscreteModuleMap (G := V₁) φ.toAddMonoidHom.toIntLinearMap
            fun v m ↦ by
              change φ ((v : G) • m) = (v : G) • φ m
              exact _root_.map_smul φ (v : G) m) 2) ≫
          cyclicTraceControlMap V₁ M₁ hV₁ σ := by simp only [Category.assoc]
      _ = coeffMap (ofDiscreteModuleMap
            (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ).toAddMonoidHom.toIntLinearMap
            fun g f ↦ _root_.map_smul (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ) g f) 2 ≫
          (shapiroMap V₁ M₁ 2 ≫ (shapiroIso V₁ (V₁.isClosed_of_isOpen hV₁) M₁ 2).inv) ≫
          coeffMap (ofDiscreteModuleMap (conjDiffTraceKerMap V₁ M₁ σ).toAddMonoidHom.toIntLinearMap
            fun g f ↦ _root_.map_smul (conjDiffTraceKerMap V₁ M₁ σ) g f) 2 := by
            rw [hsh_left, cyclicTraceControlMap]
            simp only [Category.assoc]
      _ = _ := by rw [shapiroMap_shapiroIso_inv, Category.id_comp]
  have hR : shapiroMap V₂ M₂ 2 ≫ cyclicTraceControlMap V₂ M₂ hV₂ σ ≫
      coeffMap (ofDiscreteModuleMap
        (relativeTraceKerMap V₁ V₂ hV₂₁ φ).toAddMonoidHom.toIntLinearMap
        fun g f ↦ _root_.map_smul (relativeTraceKerMap V₁ V₂ hV₂₁ φ) g f) 2 =
      coeffMap (ofDiscreteModuleMap (conjDiffTraceKerMap V₂ M₂ σ).toAddMonoidHom.toIntLinearMap
        fun g f ↦ _root_.map_smul (conjDiffTraceKerMap V₂ M₂ σ) g f) 2 ≫
      coeffMap (ofDiscreteModuleMap
        (relativeTraceKerMap V₁ V₂ hV₂₁ φ).toAddMonoidHom.toIntLinearMap
        fun g f ↦ _root_.map_smul (relativeTraceKerMap V₁ V₂ hV₂₁ φ) g f) 2 := by
    rw [cyclicTraceControlMap, ← Category.assoc, ← Category.assoc, shapiroMap_shapiroIso_inv,
      Category.id_comp]
  rw [hL, hR, ← coeffMap_comp, ← coeffMap_comp]
  congr 1
  refine TopRep.hom_ext (DFunLike.ext _ _ fun (f : DiscreteCoind G V₂ M₂) ↦ ?_)
  apply Subtype.ext
  change coindConj V₁ M₁ σ (relativeTraceCoeffMap V₁ V₂ hV₂₁ φ f) -
      relativeTraceCoeffMap V₁ V₂ hV₂₁ φ f =
    relativeTraceCoeffMap V₁ V₂ hV₂₁ φ (coindConj V₂ M₂ σ f - f)
  rw [map_sub, relativeTraceCoeffMap_coindConj V₁ V₂ hV₂₁ hab φ σ f]

omit [V₁.FiniteIndex] in
/-- `corestrictionLe` commutes with `conjNormalMap` when `G ⧸ V₂` is abelian. -/
theorem conjNormalMap_comp_corestrictionLe (hab : ∀ g t : G, g⁻¹ * t * g * t⁻¹ ∈ V₂)
    (hV₁ : IsOpen (V₁ : Set G)) (hV₂ : IsOpen (V₂ : Set G)) (g : G) (n : ℕ) :
    conjNormalMap V₂ M₂ g n ≫
      corestrictionLe V₁ V₂ hV₂₁ M₂ (V₁.isClosed_of_isOpen hV₁)
        (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) n =
      corestrictionLe V₁ V₂ hV₂₁ M₂ (V₁.isClosed_of_isOpen hV₁)
        (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) n ≫
      conjNormalMap V₁ M₂ g n := by
  have _ := isIso_shapiroMap V₂ (V₂.isClosed_of_isOpen hV₂) M₂ n
  rw [← cancel_epi (shapiroMap V₂ M₂ n)]
  let idφ : M₂ →+[G] M₂ := DistribMulActionHom.id G
  have hid_coeff : coeffMap (ofDiscreteModuleMap (G := V₁) idφ.toAddMonoidHom.toIntLinearMap
      fun v m ↦ by
        change idφ ((v : G) • m) = (v : G) • idφ m
        exact _root_.map_smul idφ (v : G) m) n = 𝟙 _ := coeffMap_id _ n
  have hrel : coeffMap (ofDiscreteModuleMap
      (relativeTraceCoeffMap V₁ V₂ hV₂₁ idφ).toAddMonoidHom.toIntLinearMap
      fun h f ↦ _root_.map_smul (relativeTraceCoeffMap V₁ V₂ hV₂₁ idφ) h f) n ≫ shapiroMap V₁ M₂ n =
      shapiroMap V₂ M₂ n ≫ corestrictionLe V₁ V₂ hV₂₁ M₂ (V₁.isClosed_of_isOpen hV₁)
        (Subgroup.subgroupOf_isOpen V₁ V₂ hV₂) n := by
    have h1 := coeffMap_relativeTraceCoeffMap_comp_shapiro V₁ V₂ hV₂₁ hV₁ hV₂ idφ n
    rw [hid_coeff, Category.comp_id] at h1
    exact h1
  rw [← Category.assoc, shapiroMap_comp_conjNormalMap V₂ M₂ g n, Category.assoc, ← hrel,
    ← Category.assoc, ← coeffMap_comp, ← Category.assoc, ← hrel, Category.assoc,
    shapiroMap_comp_conjNormalMap V₁ M₂ g n, ← Category.assoc, ← coeffMap_comp]
  congr 2
  refine TopRep.hom_ext (DFunLike.ext _ _ fun (f : DiscreteCoind G V₂ M₂) ↦ ?_)
  exact relativeTraceCoeffMap_coindConj V₁ V₂ hV₂₁ hab idφ g f

end TowerNaturality

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
