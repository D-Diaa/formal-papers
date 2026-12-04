module

public import PaperLib.InformationTheory.GeneralizedHammingWeight.Coweight
public import Mathlib.Algebra.Ring.Aut
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.InformationTheory.Coding.Semilinear.Aut

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Semilinear Monomial Equivalences, Automorphism Groups, and Generalized Coweights

This module bridges `TauCeti.InformationTheory.Coding.Semilinear.{Basic,Aut}` and
`TauCeti.GroupTheory.Perm.WreathProduct.Basic` with Wei's generalized Hamming weight and coweight
hierarchy (`PaperLib.InformationTheory.GeneralizedHammingWeight.Coweight`):

1. **Word and subcode cosupport invariance**: `semilinearMonomialEquiv` transports `wordCosupport`,
   `subcodeSupport`, and `subcodeCosupport` along coordinate relabelling, preserving `wordCoweight`,
   subcode dimension `Module.finrank`, and cosupport cardinality across `semilinearCodeEquiv`
   (`semilinearMonomialEquiv_preserves_wordCoweight`,
   `semilinearCodeEquiv_subcodeCosupport_card`).
2. **Wei hierarchy, threshold, and dual invariance**: `IsSemilinearEquivalent` preserves the
   entire generalized Hamming weight and generalized coweight hierarchies
   (`generalizedHammingWeight`, `generalizedCoweight`, `ghwFinset`, `coweightFinset`, `gapFinset`,
   `gapNumber`, `coweightThreshold`), Euclidean dual equivalence, scaled dual equivalence, and
   self-orthogonality/self-duality under `u_i^2 = 1`.
3. **Semilinear automorphism action on the subcode hierarchy**: `semilinearImage` induces group
   actions of `semilinearMonomialGroup` and `semilinearAut C` on subcodes `D ≤ C` preserving
   inclusions, dimensions, support and cosupport cardinalities, and partitioning the
   `r`-dimensional subcodes of `C` into orbits on which support/cosupport sizes are constant
   (`semilinearAut_actsOn_subcodeHierarchy`).
4. **Wreath–semidirect decomposition**: constructs the canonical semidirect-product action of
   `RingAut R` on `TauCeti.WreathProduct Rˣ ι`, proving surjectivity for all commutative
   semirings and the exact group isomorphism
   `(TauCeti.WreathProduct Rˣ ι ⋊[semilinearWreathAction R ι] RingAut R) ≃*
   semilinearMonomialGroup R ι` whenever `[Nontrivial R]` and `[Nonempty ι]`
   (`semilinearMonomialGroup_wreathSemidirect`), together with finite-field cardinality formulas
   and empty-index sharpness witnesses.
5. **Non-vacuity and strictness witnesses**: explicit witnesses over an order-`4` finite field
   (with nontrivial Frobenius automorphism and strict inclusion `monomialAut < semilinearAut`
   acting on 1-dimensional subcodes) and over `ZMod 2`.
-/

public section

namespace InformationTheory.SemilinearWeightInterop

open Function TauCeti
open scoped Pointwise

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### Section 1: Word and subcode cosupports under semilinear monomial equivalences -/

section WordAndSubcodeCosupport

variable {R F ι κ : Type*}

section CommSemiring

variable [CommSemiring R]

/-- Semilinear monomial transformations transport word cosupport along the coordinate equivalence
`e`. -/
@[simp]
theorem wordCosupport_semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (x : ι → R) :
    wordCosupport (semilinearMonomialEquiv u e σ x) = e '' wordCosupport x := by
  rw [wordCosupport_eq_compl_support, support_semilinearMonomialEquiv,
    ← Equiv.image_compl e (Function.support x), ← wordCosupport_eq_compl_support]

/-- Coordinate membership in `wordCosupport (semilinearMonomialEquiv u e σ x)`. -/
theorem mem_wordCosupport_semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (x : ι → R) (j : κ) :
    j ∈ wordCosupport (semilinearMonomialEquiv u e σ x) ↔ e.symm j ∈ wordCosupport x := by
  rw [wordCosupport_semilinearMonomialEquiv, Equiv.image_eq_preimage_symm]
  rfl

/-- Inverse semilinear monomial transformations transport word cosupport along `e.symm`. -/
@[simp]
theorem wordCosupport_semilinearMonomialEquiv_symm (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (y : κ → R) :
    wordCosupport ((semilinearMonomialEquiv u e σ).symm y) = e.symm '' wordCosupport y := by
  rw [semilinearMonomialEquiv_symm_apply_eq_apply, wordCosupport_semilinearMonomialEquiv]

/-- **Word coweight invariance**: semilinear monomial transformations preserve `wordCoweight`. -/
@[simp]
theorem semilinearMonomialEquiv_preserves_wordCoweight (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (x : ι → R) :
    wordCoweight (semilinearMonomialEquiv u e σ x) = wordCoweight x := by
  rw [wordCoweight_def, wordCoweight_def, wordCosupport_semilinearMonomialEquiv,
    Set.ncard_image_of_injective _ e.injective]

/-- Inverse semilinear monomial transformations preserve `wordCoweight`. -/
@[simp]
theorem wordCoweight_semilinearMonomialEquiv_symm (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (y : κ → R) :
    wordCoweight ((semilinearMonomialEquiv u e σ).symm y) = wordCoweight y := by
  rw [wordCoweight_def, wordCoweight_def, wordCosupport_semilinearMonomialEquiv_symm,
    Set.ncard_image_of_injective _ e.symm.injective]

/-- Every element of `semilinearMonomialGroup R ι` preserves `wordCoweight`. -/
@[simp]
theorem wordCoweight_apply_of_mem_semilinearMonomialGroup {f : Equiv.Perm (ι → R)}
    (hf : f ∈ semilinearMonomialGroup R ι) (x : ι → R) :
    wordCoweight (f x) = wordCoweight x := by
  obtain ⟨σ, u, e, rfl⟩ := mem_semilinearMonomialGroup.mp hf
  exact semilinearMonomialEquiv_preserves_wordCoweight u e σ x

/-- Every semilinear automorphism of a code preserves `wordCoweight`. -/
@[simp]
theorem wordCoweight_semilinearAut_apply {C : LinearCode R ι} (f : semilinearAut C)
    (x : ι → R) :
    wordCoweight ((f : Equiv.Perm (ι → R)) x) = wordCoweight x :=
  wordCoweight_apply_of_mem_semilinearMonomialGroup (semilinearAut_le_semilinearMonomialGroup f.2)
    x

/-- Semilinear monomial transformations transport `subcodeSupport` along `e`. -/
@[simp]
theorem subcodeSupport_map_semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (D : LinearCode R ι) :
    subcodeSupport (D.map (semilinearMonomialEquiv u e σ).toLinearMap) =
      e '' subcodeSupport D := by
  rw [subcodeSupport_eq_biUnion_support, subcodeSupport_eq_biUnion_support]
  ext j
  simp only [Set.mem_iUnion, Submodule.mem_map, LinearEquiv.coe_coe, exists_prop,
    Set.mem_image, Function.mem_support]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hcj⟩
    refine ⟨e.symm j, ⟨c, hc, ?_⟩, e.apply_symm_apply j⟩
    intro hzero
    apply hcj
    simp [semilinearMonomialEquiv_apply, hzero]
  · rintro ⟨i, ⟨c, hc, hci⟩, rfl⟩
    refine ⟨semilinearMonomialEquiv u e σ c, ⟨c, hc, rfl⟩, ?_⟩
    simp [semilinearMonomialEquiv_apply, Units.mul_right_eq_zero, hci]

/-- Semilinear monomial transformations transport `subcodeCosupport` along `e`. -/
@[simp]
theorem subcodeCosupport_map_semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (D : LinearCode R ι) :
    subcodeCosupport (D.map (semilinearMonomialEquiv u e σ).toLinearMap) =
      e '' subcodeCosupport D := by
  rw [subcodeCosupport_eq_compl_subcodeSupport, subcodeSupport_map_semilinearMonomialEquiv,
    ← Equiv.image_compl e (subcodeSupport D), ← subcodeCosupport_eq_compl_subcodeSupport]

/-- Semilinear monomial transformations preserve `(subcodeSupport D).ncard`. -/
theorem ncard_subcodeSupport_map_semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ)
    (σ : R ≃+* R) (D : LinearCode R ι) :
    (subcodeSupport (D.map (semilinearMonomialEquiv u e σ).toLinearMap)).ncard =
      (subcodeSupport D).ncard := by
  rw [subcodeSupport_map_semilinearMonomialEquiv, Set.ncard_image_of_injective _ e.injective]

/-- Semilinear monomial transformations preserve `(subcodeCosupport D).ncard`. -/
theorem ncard_subcodeCosupport_map_semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ)
    (σ : R ≃+* R) (D : LinearCode R ι) :
    (subcodeCosupport (D.map (semilinearMonomialEquiv u e σ).toLinearMap)).ncard =
      (subcodeCosupport D).ncard := by
  rw [subcodeCosupport_map_semilinearMonomialEquiv, Set.ncard_image_of_injective _ e.injective]

private lemma map_semilinearCodeEquiv_subtype {C : LinearCode R ι} {D : LinearCode R κ}
    (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) (U : Submodule R C) :
    (U.map (semilinearCodeEquiv u e σ h).toLinearMap).map D.subtype =
      (U.map C.subtype).map (semilinearMonomialEquiv u e σ).toLinearMap := by
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.coe_subtype,
    exists_exists_and_eq_and]
  constructor
  · rintro ⟨x, hxU, hy⟩
    refine ⟨x, hxU, ?_⟩
    simpa [coe_semilinearCodeEquiv_apply] using hy
  · rintro ⟨x, hxU, rfl⟩
    exact ⟨x, hxU, by simp [coe_semilinearCodeEquiv_apply]⟩

/-- Restricting `semilinearCodeEquiv u e σ h` to any subcode `U : Submodule R C` preserves the
coordinate cosupport cardinality in the ambient word spaces. -/
theorem semilinearCodeEquiv_subcodeCosupport_card {C : LinearCode R ι} {D : LinearCode R κ}
    (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) (U : Submodule R C) :
    (subcodeCosupport ((U.map (semilinearCodeEquiv u e σ h).toLinearMap).map D.subtype)).ncard =
      (subcodeCosupport (U.map C.subtype)).ncard := by
  rw [map_semilinearCodeEquiv_subtype, ncard_subcodeCosupport_map_semilinearMonomialEquiv]

/-- Restricting `semilinearCodeEquiv u e σ h` to any subcode `U : Submodule R C` preserves the
coordinate support cardinality in the ambient word spaces. -/
theorem semilinearCodeEquiv_subcodeSupport_card {C : LinearCode R ι} {D : LinearCode R κ}
    (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) (U : Submodule R C) :
    (subcodeSupport ((U.map (semilinearCodeEquiv u e σ h).toLinearMap).map D.subtype)).ncard =
      (subcodeSupport (U.map C.subtype)).ncard := by
  rw [map_semilinearCodeEquiv_subtype, ncard_subcodeSupport_map_semilinearMonomialEquiv]

/-- Semilinearly equivalent codes have equal coordinate cosupport cardinalities. -/
theorem ncard_subcodeCosupport_eq_of_isSemilinearEquivalent {C : LinearCode R ι}
    {D : LinearCode R κ} (h : IsSemilinearEquivalent C D) :
    (subcodeCosupport C).ncard = (subcodeCosupport D).ncard := by
  obtain ⟨σ, u, e, rfl⟩ := isSemilinearEquivalent_iff.mp h
  exact (ncard_subcodeCosupport_map_semilinearMonomialEquiv u e σ C).symm

/-- Semilinearly equivalent codes have equal coordinate support cardinalities. -/
theorem ncard_subcodeSupport_eq_of_isSemilinearEquivalent {C : LinearCode R ι}
    {D : LinearCode R κ} (h : IsSemilinearEquivalent C D) :
    (subcodeSupport C).ncard = (subcodeSupport D).ncard := by
  obtain ⟨σ, u, e, rfl⟩ := isSemilinearEquivalent_iff.mp h
  exact (ncard_subcodeSupport_map_semilinearMonomialEquiv u e σ C).symm

end CommSemiring

section FieldFinrank

variable [Field F]

/-- Mapping a linear code under a semilinear monomial equivalence preserves `Module.finrank`. -/
@[simp]
theorem finrank_map_semilinearMonomialEquiv (u : ι → Fˣ) (e : ι ≃ κ) (σ : F ≃+* F)
    (D : LinearCode F ι) :
    Module.finrank F (D.map (semilinearMonomialEquiv u e σ).toLinearMap) = Module.finrank F D := by
  let g := (semilinearMonomialEquiv u e σ).submoduleMap D
  simpa only [Cardinal.toNat_lift, Module.finrank] using (congrArg Cardinal.toNat
    (lift_rank_eq_of_equiv_equiv σ g.toAddEquiv σ.bijective (fun r x ↦ g.map_smulₛₗ r x))).symm

end FieldFinrank

end WordAndSubcodeCosupport

/-! ### Section 2: Wei hierarchy, threshold, and dual invariance -/

section WeiHierarchyInvariance

variable {R F ι κ : Type*}

/-- Any witness `C.map (semilinearMonomialEquiv u e σ).toLinearMap = D` induces an order
isomorphism between the subcode lattices `{U : LinearCode R ι // U ≤ C}` and
`{V : LinearCode R κ // V ≤ D}`. -/
@[expose] def subcodeOrderIsoOfSemilinearEquiv [CommSemiring R] {C : LinearCode R ι}
    {D : LinearCode R κ} (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) :
    {U : LinearCode R ι // U ≤ C} ≃o {V : LinearCode R κ // V ≤ D} where
  toFun U := ⟨U.1.map (semilinearMonomialEquiv u e σ).toLinearMap,
    h ▸ Submodule.map_mono U.2⟩
  invFun V := ⟨V.1.map (semilinearMonomialEquiv u e σ).symm.toLinearMap, by
    have hback : D.map (semilinearMonomialEquiv u e σ).symm.toLinearMap = C :=
      (Submodule.map_symm_eq_iff (semilinearMonomialEquiv u e σ)).2 h
    exact hback ▸ Submodule.map_mono V.2⟩
  left_inv U := by
    ext x
    simp
  right_inv V := by
    ext y
    simp
  map_rel_iff' {U₁ U₂} := by
    constructor
    · intro hle x hx
      have hx' : semilinearMonomialEquiv u e σ x ∈
          U₂.1.map (semilinearMonomialEquiv u e σ).toLinearMap :=
        hle (Submodule.mem_map_of_mem hx)
      rcases Submodule.mem_map.mp hx' with ⟨z, hz, hzx⟩
      have heq : z = x := (semilinearMonomialEquiv u e σ).injective hzx
      exact heq ▸ hz
    · intro hle
      exact Submodule.map_mono hle

@[simp]
theorem subcodeOrderIsoOfSemilinearEquiv_apply [CommSemiring R] {C : LinearCode R ι}
    {D : LinearCode R κ} (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D)
    (U : {U : LinearCode R ι // U ≤ C}) :
    (subcodeOrderIsoOfSemilinearEquiv u e σ h U : LinearCode R κ) =
      U.1.map (semilinearMonomialEquiv u e σ).toLinearMap := rfl

@[simp]
theorem subcodeOrderIsoOfSemilinearEquiv_symm_apply [CommSemiring R] {C : LinearCode R ι}
    {D : LinearCode R κ} (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D)
    (V : {V : LinearCode R κ // V ≤ D}) :
    ((subcodeOrderIsoOfSemilinearEquiv u e σ h).symm V : LinearCode R ι) =
      V.1.map (semilinearMonomialEquiv u e σ).symm.toLinearMap := rfl

private lemma toLinearMap_semilinearMonomialEquiv_symm [Field F] (u : ι → Fˣ) (e : ι ≃ κ)
    (σ : F ≃+* F) :
    (semilinearMonomialEquiv u e σ).symm.toLinearMap =
      (semilinearMonomialEquiv
        (fun j ↦ Units.map σ.symm.toMonoidHom (u (e.symm j))⁻¹) e.symm σ.symm).toLinearMap := by
  ext z j
  exact congrFun (semilinearMonomialEquiv_symm_apply_eq_apply u e σ z) j

private lemma subcode_set_image_eq_of_semilinear [Field F] {C : LinearCode F ι}
    {D : LinearCode F κ} (u : ι → Fˣ) (e : ι ≃ κ) (σ : F ≃+* F)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) (r : ℕ) :
    {w : ℕ | ∃ U : LinearCode F ι,
      U ≤ C ∧ Module.finrank F U = r ∧ (subcodeSupport U).ncard = w} =
    {w : ℕ | ∃ V : LinearCode F κ,
      V ≤ D ∧ Module.finrank F V = r ∧ (subcodeSupport V).ncard = w} := by
  ext w
  let iso := subcodeOrderIsoOfSemilinearEquiv u e σ h
  constructor
  · rintro ⟨U, hUC, hdim, rfl⟩
    refine ⟨(iso ⟨U, hUC⟩).1, (iso ⟨U, hUC⟩).2, ?_, ?_⟩
    · rw [subcodeOrderIsoOfSemilinearEquiv_apply, finrank_map_semilinearMonomialEquiv, hdim]
    · rw [subcodeOrderIsoOfSemilinearEquiv_apply,
        ncard_subcodeSupport_map_semilinearMonomialEquiv]
  · rintro ⟨V, hVD, hdim, rfl⟩
    refine ⟨(iso.symm ⟨V, hVD⟩).1, (iso.symm ⟨V, hVD⟩).2, ?_, ?_⟩
    · rw [subcodeOrderIsoOfSemilinearEquiv_symm_apply, toLinearMap_semilinearMonomialEquiv_symm,
        finrank_map_semilinearMonomialEquiv, hdim]
    · rw [subcodeOrderIsoOfSemilinearEquiv_symm_apply, toLinearMap_semilinearMonomialEquiv_symm,
        ncard_subcodeSupport_map_semilinearMonomialEquiv]

private lemma subcode_coset_image_eq_of_semilinear [Field F] {C : LinearCode F ι}
    {D : LinearCode F κ} (u : ι → Fˣ) (e : ι ≃ κ) (σ : F ≃+* F)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) (s : ℕ) :
    {w : ℕ | ∃ U : LinearCode F ι,
      U ≤ C ∧ Module.finrank F U = s ∧ (subcodeCosupport U).ncard = w} =
    {w : ℕ | ∃ V : LinearCode F κ,
      V ≤ D ∧ Module.finrank F V = s ∧ (subcodeCosupport V).ncard = w} := by
  ext w
  let iso := subcodeOrderIsoOfSemilinearEquiv u e σ h
  constructor
  · rintro ⟨U, hUC, hdim, rfl⟩
    refine ⟨(iso ⟨U, hUC⟩).1, (iso ⟨U, hUC⟩).2, ?_, ?_⟩
    · rw [subcodeOrderIsoOfSemilinearEquiv_apply, finrank_map_semilinearMonomialEquiv, hdim]
    · rw [subcodeOrderIsoOfSemilinearEquiv_apply,
        ncard_subcodeCosupport_map_semilinearMonomialEquiv]
  · rintro ⟨V, hVD, hdim, rfl⟩
    refine ⟨(iso.symm ⟨V, hVD⟩).1, (iso.symm ⟨V, hVD⟩).2, ?_, ?_⟩
    · rw [subcodeOrderIsoOfSemilinearEquiv_symm_apply, toLinearMap_semilinearMonomialEquiv_symm,
        finrank_map_semilinearMonomialEquiv, hdim]
    · rw [subcodeOrderIsoOfSemilinearEquiv_symm_apply, toLinearMap_semilinearMonomialEquiv_symm,
        ncard_subcodeCosupport_map_semilinearMonomialEquiv]

/-- **Wei GHW hierarchy invariance**: semilinearly equivalent linear codes over a field `F` have
identical generalized Hamming weight hierarchies `(d_1, …, d_k)` (for all `r : ℕ`). -/
theorem IsSemilinearEquivalent.generalizedHammingWeight_eq [Field F] {C : LinearCode F ι}
    {D : LinearCode F κ} (h : IsSemilinearEquivalent C D) (r : ℕ) :
    generalizedHammingWeight C r = generalizedHammingWeight D r := by
  obtain ⟨σ, u, e, hmap⟩ := isSemilinearEquivalent_iff.mp h
  rw [generalizedHammingWeight_def, generalizedHammingWeight_def,
    subcode_set_image_eq_of_semilinear u e σ hmap r]

/-- **Wei coweight hierarchy invariance**: semilinearly equivalent linear codes over a field `F`
have identical generalized coweight hierarchies `(M_1, …, M_k)` (for all `s : ℕ`). -/
theorem IsSemilinearEquivalent.generalizedCoweight_eq [Field F] {C : LinearCode F ι}
    {D : LinearCode F κ} (h : IsSemilinearEquivalent C D) (s : ℕ) :
    generalizedCoweight C s = generalizedCoweight D s := by
  obtain ⟨σ, u, e, hmap⟩ := isSemilinearEquivalent_iff.mp h
  rw [generalizedCoweight_def, generalizedCoweight_def,
    subcode_coset_image_eq_of_semilinear u e σ hmap s]

/-- Semilinearly equivalent codes have the same finite set of generalized Hamming weights. -/
theorem isSemilinearEquivalent_ghwFinset_eq [Field F] {C : LinearCode F ι}
    {D : LinearCode F κ} (h : IsSemilinearEquivalent C D) :
    ghwFinset C = ghwFinset D := by
  rw [ghwFinset_def, ghwFinset_def, h.finrank_eq]
  exact Finset.image_congr fun r _ ↦ IsSemilinearEquivalent.generalizedHammingWeight_eq h r

/-- Semilinearly equivalent codes have the same generalized Hamming weight set. -/
theorem isSemilinearEquivalent_ghwSet_eq [Field F] {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsSemilinearEquivalent C D) :
    ghwSet C = ghwSet D := by
  rw [ghwSet_def, ghwSet_def, isSemilinearEquivalent_ghwFinset_eq h]

/-- Semilinearly equivalent codes have the same finite set of generalized coweights. -/
theorem isSemilinearEquivalent_coweightFinset_eq [Field F] {C : LinearCode F ι}
    {D : LinearCode F κ} (h : IsSemilinearEquivalent C D) :
    coweightFinset C = coweightFinset D := by
  rw [coweightFinset_def, coweightFinset_def, h.finrank_eq]
  exact Finset.image_congr fun s _ ↦ IsSemilinearEquivalent.generalizedCoweight_eq h s

/-- Semilinearly equivalent codes have the same generalized coweight set. -/
theorem isSemilinearEquivalent_coweightSet_eq [Field F] {C : LinearCode F ι}
    {D : LinearCode F κ} (h : IsSemilinearEquivalent C D) :
    coweightSet C = coweightSet D := by
  rw [coweightSet_def, coweightSet_def, isSemilinearEquivalent_coweightFinset_eq h]

section FiniteWeiInvariants

variable [Field F] [Fintype ι] [Fintype κ]

/-- Semilinearly equivalent finite-length codes have the same Wei gap finset. -/
theorem isSemilinearEquivalent_gapFinset_eq {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsSemilinearEquivalent C D) :
    gapFinset C = gapFinset D := by
  obtain ⟨_, _, e, _⟩ := isSemilinearEquivalent_iff.mp h
  rw [gapFinset_def, gapFinset_def, Fintype.card_congr e,
    isSemilinearEquivalent_ghwFinset_eq h]

/-- Semilinearly equivalent finite-length codes have the same Wei gap set. -/
theorem isSemilinearEquivalent_gapSet_eq {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsSemilinearEquivalent C D) :
    gapSet C = gapSet D := by
  rw [gapSet_def, gapSet_def, isSemilinearEquivalent_gapFinset_eq h]

private lemma gapNumber_congr {s₁ s₂ : Finset ℕ} (hs : s₁ = s₂) (i : ℕ) :
    (if h : 1 ≤ i ∧ i ≤ s₁.card then s₁.orderEmbOfFin rfl ⟨i - 1, by omega⟩ else 0) =
      (if h : 1 ≤ i ∧ i ≤ s₂.card then s₂.orderEmbOfFin rfl ⟨i - 1, by omega⟩ else 0) := by
  subst hs
  rfl

/-- Semilinearly equivalent finite-length codes have identical ordered gap numbers `g_i`. -/
theorem isSemilinearEquivalent_gapNumber_eq {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsSemilinearEquivalent C D) (i : ℕ) :
    gapNumber C i = gapNumber D i := by
  rw [gapNumber_def, gapNumber_def]
  exact gapNumber_congr (isSemilinearEquivalent_gapFinset_eq h) i

/-- Semilinearly equivalent finite-length codes have identical coweight threshold functions
`E_C(e)`. -/
theorem isSemilinearEquivalent_coweightThreshold_eq {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsSemilinearEquivalent C D) (t : ℕ) :
    coweightThreshold C t = coweightThreshold D t := by
  obtain ⟨_, _, e, _⟩ := isSemilinearEquivalent_iff.mp h
  have hcard : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
  by_cases ht : t ≤ Fintype.card ι
  · have ht' : t ≤ Fintype.card κ := hcard ▸ ht
    rw [coweightThreshold_eq_card_filter C ht, coweightThreshold_eq_card_filter D ht',
      isSemilinearEquivalent_coweightFinset_eq h]
  · rw [coweightThreshold_def, coweightThreshold_def]
    have h1 : (Finset.univ : Finset ι).powersetCard t = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_le ht)
    have h2 : (Finset.univ : Finset κ).powersetCard t = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa [← hcard] using Nat.lt_of_not_le ht)
    simp [h1, h2]

end FiniteWeiInvariants

section SemilinearDuality

variable [CommSemiring R] [Fintype ι] [Fintype κ]

/-- Semilinear dot-product adjoint identity:
`(semilinearMonomialEquiv u e σ x) ⬝ᵥ y = σ (x ⬝ᵥ (semilinearMonomialEquiv u⁻¹ e σ).symm y)`. -/
theorem semilinearMonomialEquiv_dotProduct (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (x : ι → R) (y : κ → R) :
    semilinearMonomialEquiv u e σ x ⬝ᵥ y =
      σ (x ⬝ᵥ (semilinearMonomialEquiv u⁻¹ e σ).symm y) := by
  simp only [dotProduct, map_sum, map_mul, semilinearMonomialEquiv_apply,
    semilinearMonomialEquiv_symm_apply, Pi.inv_apply, inv_inv, RingEquiv.apply_symm_apply]
  refine (Fintype.sum_equiv e (fun i ↦ (u i : R) * σ (x i) * y (e i))
    (fun j ↦ (u (e.symm j) : R) * σ (x (e.symm j)) * y j) fun i ↦ by simp).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Euclidean dual of the semilinear image of a code equals the semilinear image of the Euclidean
dual with inverted units. -/
@[simp]
theorem euclideanDual_map_semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (C : LinearCode R ι) :
    Submodule.euclideanDual (C.map (semilinearMonomialEquiv u e σ).toLinearMap) =
      (Submodule.euclideanDual C).map (semilinearMonomialEquiv u⁻¹ e σ).toLinearMap := by
  ext y
  rw [Submodule.mem_euclideanDual, Submodule.mem_map]
  constructor
  · intro hy
    refine ⟨(semilinearMonomialEquiv u⁻¹ e σ).symm y, ?_, by simp⟩
    rw [Submodule.mem_euclideanDual]
    intro x hx
    apply σ.injective
    rw [map_zero, ← semilinearMonomialEquiv_dotProduct u e σ x y]
    exact hy _ (Submodule.mem_map_of_mem hx)
  · rintro ⟨z, hz, rfl⟩ w hw
    rcases Submodule.mem_map.mp hw with ⟨x, hx, rfl⟩
    simp only [LinearEquiv.coe_coe]
    rw [semilinearMonomialEquiv_dotProduct u e σ x, LinearEquiv.symm_apply_apply]
    rw [Submodule.mem_euclideanDual] at hz
    rw [hz x hx, map_zero]

/-- Semilinear equivalence of codes descends to their Euclidean duals. -/
theorem isSemilinearEquivalent_euclideanDual {C : LinearCode R ι} {D : LinearCode R κ}
    (h : IsSemilinearEquivalent C D) :
    IsSemilinearEquivalent (Submodule.euclideanDual C) (Submodule.euclideanDual D) := by
  obtain ⟨σ, u, e, rfl⟩ := isSemilinearEquivalent_iff.mp h
  exact isSemilinearEquivalent_iff.mpr
    ⟨σ, u⁻¹, e, (euclideanDual_map_semilinearMonomialEquiv u e σ C).symm⟩

/-- Semilinear equivalence of codes preserves `IsSemilinearEquivalent` between any scaled
Euclidean duals `scaledDual C v` and `scaledDual D w`. -/
theorem isSemilinearEquivalent_scaledDual {C : LinearCode R ι} {D : LinearCode R κ}
    (h : IsSemilinearEquivalent C D) (v : ι → Rˣ) (w : κ → Rˣ) :
    IsSemilinearEquivalent (scaledDual C v) (scaledDual D w) := by
  have h1 : IsSemilinearEquivalent (scaledDual C v) (Submodule.euclideanDual C) := by
    refine IsMonomialEquivalent.isSemilinearEquivalent ?_
    refine isMonomialEquivalent_iff.mpr ⟨v, Equiv.refl ι, ?_⟩
    rw [scaledDual_def]
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      convert hx using 1
      ext i
      simp [monomialEquiv_apply]
    · intro hy
      refine ⟨monomialEquiv v⁻¹ (Equiv.refl ι) y, ⟨y, hy, rfl⟩, ?_⟩
      ext i
      simp [monomialEquiv_apply]
  have h2 : IsSemilinearEquivalent (Submodule.euclideanDual D) (scaledDual D w) := by
    refine IsMonomialEquivalent.isSemilinearEquivalent ?_
    exact isMonomialEquivalent_iff.mpr ⟨w⁻¹, Equiv.refl κ, (scaledDual_def D w).symm⟩
  exact h1.trans ((isSemilinearEquivalent_euclideanDual h).trans h2)

/-- When coordinate units satisfy `u_i^2 = 1`, a semilinear monomial equivalence preserves
self-orthogonality. -/
theorem isSemilinearEquivalent_isSelfOrthogonal_iff_of_sq_eq_one {C : LinearCode R ι}
    {D : LinearCode R κ} (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (hu : ∀ i : ι, (u i : R) ^ 2 = 1)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) :
    C.IsSelfOrthogonal ↔ D.IsSelfOrthogonal := by
  have hinv : u⁻¹ = u := by
    ext i
    have hsq : u i * u i = 1 := Units.ext (by simpa [sq] using hu i)
    exact congrArg Units.val (inv_eq_iff_mul_eq_one.mpr hsq)
  have hdual : Submodule.euclideanDual D =
      (Submodule.euclideanDual C).map (semilinearMonomialEquiv u e σ).toLinearMap := by
    rw [← h, euclideanDual_map_semilinearMonomialEquiv, hinv]
  rw [Submodule.isSelfOrthogonal_iff_le, Submodule.isSelfOrthogonal_iff_le, hdual, ← h]
  exact ⟨fun hle ↦ Submodule.map_mono hle, fun hle x hx ↦ by
    have hx' : semilinearMonomialEquiv u e σ x ∈
        (Submodule.euclideanDual C).map (semilinearMonomialEquiv u e σ).toLinearMap :=
      hle (Submodule.mem_map_of_mem hx)
    rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
    exact (semilinearMonomialEquiv u e σ).injective hyx ▸ hy⟩

/-- When coordinate units satisfy `u_i^2 = 1`, a semilinear monomial equivalence preserves
self-duality. -/
theorem isSemilinearEquivalent_isSelfDual_iff_of_sq_eq_one {C : LinearCode R ι}
    {D : LinearCode R κ} (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (hu : ∀ i : ι, (u i : R) ^ 2 = 1)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) :
    C.IsSelfDual ↔ D.IsSelfDual := by
  have hinv : u⁻¹ = u := by
    ext i
    exact congrArg Units.val (inv_eq_iff_mul_eq_one.mpr (Units.ext (by simpa [sq] using hu i)))
  have hdual : Submodule.euclideanDual D =
      (Submodule.euclideanDual C).map (semilinearMonomialEquiv u e σ).toLinearMap := by
    rw [← h, euclideanDual_map_semilinearMonomialEquiv, hinv]
  rw [Submodule.isSelfDual_iff, Submodule.isSelfDual_iff, hdual, ← h]
  exact ⟨fun hC ↦ congrArg (Submodule.map (semilinearMonomialEquiv u e σ).toLinearMap) hC,
    fun hD ↦ by
      ext x
      constructor
      · intro hx
        have hx' : semilinearMonomialEquiv u e σ x ∈
            (Submodule.euclideanDual C).map (semilinearMonomialEquiv u e σ).toLinearMap :=
          hD ▸ Submodule.mem_map_of_mem hx
        rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
        exact (semilinearMonomialEquiv u e σ).injective hyx ▸ hy
      · intro hx
        have hx' : semilinearMonomialEquiv u e σ x ∈
            C.map (semilinearMonomialEquiv u e σ).toLinearMap :=
          hD.symm ▸ Submodule.mem_map_of_mem hx
        rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
        exact (semilinearMonomialEquiv u e σ).injective hyx ▸ hy⟩

end SemilinearDuality

end WeiHierarchyInvariance

/-! ### Section 3: Semilinear group and automorphism actions on the subcode hierarchy -/

section SubcodeHierarchyAction

variable {R F ι : Type*}

section SemilinearImage

variable [CommSemiring R]

/-- The image of a linear code `D : LinearCode R ι` under an element
`f ∈ semilinearMonomialGroup R ι`. -/
@[expose] def semilinearImage (f : semilinearMonomialGroup R ι) (D : LinearCode R ι) :
    LinearCode R ι where
  carrier := (f : Equiv.Perm (ι → R)) '' (D : Set (ι → R))
  zero_mem' := ⟨0, D.zero_mem, map_zero_of_mem_semilinearMonomialGroup f.2⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, D.add_mem hx hy, map_add_of_mem_semilinearMonomialGroup f.2 x y⟩
  smul_mem' := by
    rintro r _ ⟨x, hx, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_map_smul_of_mem_semilinearMonomialGroup f.2
    refine ⟨σ.symm r • x, D.smul_mem (σ.symm r) hx, ?_⟩
    rw [hσ, RingEquiv.apply_symm_apply]

@[simp]
theorem coe_semilinearImage (f : semilinearMonomialGroup R ι) (D : LinearCode R ι) :
    (semilinearImage f D : Set (ι → R)) = (f : Equiv.Perm (ι → R)) '' (D : Set (ι → R)) := rfl

@[simp, grind =]
theorem mem_semilinearImage {f : semilinearMonomialGroup R ι} {D : LinearCode R ι} {y : ι → R} :
    y ∈ semilinearImage f D ↔ (f : Equiv.Perm (ι → R))⁻¹ y ∈ D := by
  change y ∈ (f : Equiv.Perm (ι → R)) '' (D : Set (ι → R)) ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨(f : Equiv.Perm (ι → R))⁻¹ y, hy, by simp⟩

@[simp]
theorem semilinearImage_one (D : LinearCode R ι) :
    semilinearImage (1 : semilinearMonomialGroup R ι) D = D := by
  ext y
  simp

@[simp]
theorem semilinearImage_mul (f g : semilinearMonomialGroup R ι) (D : LinearCode R ι) :
    semilinearImage (f * g) D = semilinearImage f (semilinearImage g D) := by
  ext y
  simp [mul_inv_rev]

@[simp]
theorem semilinearImage_semilinearMonomialEquiv (u : ι → Rˣ) (e : Equiv.Perm ι) (σ : R ≃+* R)
    (D : LinearCode R ι) :
    semilinearImage
        ⟨(semilinearMonomialEquiv u e σ).toEquiv,
          semilinearMonomialEquiv_toEquiv_mem_semilinearMonomialGroup u e σ⟩ D =
      D.map (semilinearMonomialEquiv u e σ).toLinearMap := by
  ext y
  simp only [mem_semilinearImage, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hy
    refine ⟨(semilinearMonomialEquiv u e σ).symm y, hy, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

private lemma exists_semilinearImage_eq_map (f : semilinearMonomialGroup R ι)
    (D : LinearCode R ι) :
    ∃ (σ : R ≃+* R) (u : ι → Rˣ) (e : Equiv.Perm ι),
      semilinearImage f D = D.map (semilinearMonomialEquiv u e σ).toLinearMap := by
  obtain ⟨σ, u, e, hf⟩ := mem_semilinearMonomialGroup.mp f.2
  have hf' : f = ⟨(semilinearMonomialEquiv u e σ).toEquiv,
      semilinearMonomialEquiv_toEquiv_mem_semilinearMonomialGroup u e σ⟩ :=
    Subtype.ext hf.symm
  exact ⟨σ, u, e, hf' ▸ semilinearImage_semilinearMonomialEquiv u e σ D⟩

/-- `semilinearImage` preserves subcode inclusion (`D₁ ≤ D₂ → f • D₁ ≤ f • D₂`). -/
theorem semilinearImage_mono (f : semilinearMonomialGroup R ι) {D₁ D₂ : LinearCode R ι}
    (h : D₁ ≤ D₂) : semilinearImage f D₁ ≤ semilinearImage f D₂ := by
  intro y hy
  exact mem_semilinearImage.mpr (h (mem_semilinearImage.mp hy))

/-- `semilinearImage` is an order embedding on linear codes (`f • D₁ ≤ f • D₂ ↔ D₁ ≤ D₂`). -/
@[simp]
theorem semilinearImage_le_iff (f : semilinearMonomialGroup R ι) {D₁ D₂ : LinearCode R ι} :
    semilinearImage f D₁ ≤ semilinearImage f D₂ ↔ D₁ ≤ D₂ := by
  refine ⟨fun h x hx ↦ ?_, semilinearImage_mono f⟩
  have hx' := h (mem_semilinearImage.mpr (by simpa using hx : (f : Equiv.Perm (ι → R))⁻¹
    ((f : Equiv.Perm (ι → R)) x) ∈ D₁))
  simpa using mem_semilinearImage.mp hx'

/-- `semilinearImage` preserves `(subcodeSupport D).ncard`. -/
@[simp]
theorem ncard_subcodeSupport_semilinearImage (f : semilinearMonomialGroup R ι)
    (D : LinearCode R ι) :
    (subcodeSupport (semilinearImage f D)).ncard = (subcodeSupport D).ncard := by
  obtain ⟨σ, u, e, hmap⟩ := exists_semilinearImage_eq_map f D
  rw [hmap, ncard_subcodeSupport_map_semilinearMonomialEquiv]

/-- `semilinearImage` preserves `(subcodeCosupport D).ncard`. -/
@[simp]
theorem ncard_subcodeCosupport_semilinearImage (f : semilinearMonomialGroup R ι)
    (D : LinearCode R ι) :
    (subcodeCosupport (semilinearImage f D)).ncard = (subcodeCosupport D).ncard := by
  obtain ⟨σ, u, e, hmap⟩ := exists_semilinearImage_eq_map f D
  rw [hmap, ncard_subcodeCosupport_map_semilinearMonomialEquiv]

/-- An element `f ∈ semilinearMonomialGroup R ι` belongs to `semilinearAut C` iff
`semilinearImage f C = C`. -/
theorem semilinearAut_mem_iff_semilinearImage_eq {C : LinearCode R ι}
    (f : semilinearMonomialGroup R ι) :
    (f : Equiv.Perm (ι → R)) ∈ semilinearAut C ↔ semilinearImage f C = C := by
  have hsmul : (f : Equiv.Perm (ι → R)) • (C : Set (ι → R)) =
      (semilinearImage f C : Set (ι → R)) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, coe_semilinearImage]
    exact ⟨fun hx ↦ ⟨(f : Equiv.Perm (ι → R)).symm x, hx, by simp⟩,
      fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩
  rw [mem_semilinearAut, and_iff_right f.2, hsmul, SetLike.coe_set_eq]

/-- Action of `semilinearAut C` on `{D : LinearCode R ι // D ≤ C}` via `semilinearImage`. -/
@[expose] def semilinearAutImage {C : LinearCode R ι} (f : semilinearAut C)
    (D : {U : LinearCode R ι // U ≤ C}) : {U : LinearCode R ι // U ≤ C} :=
  ⟨semilinearImage ⟨(f : Equiv.Perm (ι → R)), semilinearAut_le_semilinearMonomialGroup f.2⟩ D.1,
    (semilinearImage_mono _ D.2).trans
      ((semilinearAut_mem_iff_semilinearImage_eq _).mp f.2).le⟩

@[simp]
theorem coe_semilinearAutImage {C : LinearCode R ι} (f : semilinearAut C)
    (D : {U : LinearCode R ι // U ≤ C}) :
    (semilinearAutImage f D : LinearCode R ι) =
      semilinearImage ⟨(f : Equiv.Perm (ι → R)), semilinearAut_le_semilinearMonomialGroup f.2⟩
        D.1 := rfl

/-- Explicit `MulAction` of `semilinearMonomialGroup R ι` on `LinearCode R ι`. -/
@[instance_reducible] def semilinearMonomialGroupSubcodeAction :
    MulAction (semilinearMonomialGroup R ι) (LinearCode R ι) where
  smul := semilinearImage
  one_smul := semilinearImage_one
  mul_smul := semilinearImage_mul

/-- Explicit `MulAction` of `semilinearAut C` on `{D : LinearCode R ι // D ≤ C}`. -/
@[instance_reducible] def semilinearAutSubcodeAction (C : LinearCode R ι) :
    MulAction (semilinearAut C) {D : LinearCode R ι // D ≤ C} where
  smul := semilinearAutImage
  one_smul D := Subtype.ext (by
    change semilinearImage 1 D.1 = D.1
    exact semilinearImage_one D.1)
  mul_smul f g D := Subtype.ext (by
    change semilinearImage
        (⟨(f : Equiv.Perm (ι → R)), semilinearAut_le_semilinearMonomialGroup f.2⟩ *
          ⟨(g : Equiv.Perm (ι → R)), semilinearAut_le_semilinearMonomialGroup g.2⟩) D.1 =
      semilinearImage ⟨(f : Equiv.Perm (ι → R)), semilinearAut_le_semilinearMonomialGroup f.2⟩
        (semilinearImage ⟨(g : Equiv.Perm (ι → R)),
          semilinearAut_le_semilinearMonomialGroup g.2⟩ D.1)
    exact semilinearImage_mul _ _ D.1)

end SemilinearImage

section FieldAction

variable [Field F]

/-- `semilinearImage` preserves `Module.finrank F`. -/
@[simp]
theorem finrank_semilinearImage (f : semilinearMonomialGroup F ι) (D : LinearCode F ι) :
    Module.finrank F (semilinearImage f D) = Module.finrank F D := by
  obtain ⟨σ, u, e, hmap⟩ := exists_semilinearImage_eq_map f D
  rw [hmap, finrank_map_semilinearMonomialEquiv]

/-- Explicit `MulAction` of `semilinearAut C` on `r`-dimensional subcodes
`{D : LinearCode F ι // D ≤ C ∧ Module.finrank F D = r}`. -/
@[instance_reducible] def semilinearAutFixedDimSubcodeAction (C : LinearCode F ι) (r : ℕ) :
    MulAction (semilinearAut C) {D : LinearCode F ι // D ≤ C ∧ Module.finrank F D = r} where
  smul f D :=
    ⟨(semilinearAutImage f ⟨D.1, D.2.1⟩).1,
      (semilinearAutImage f ⟨D.1, D.2.1⟩).2, by
        rw [coe_semilinearAutImage, finrank_semilinearImage, D.2.2]⟩
  one_smul D := Subtype.ext (by
    change semilinearImage 1 D.1 = D.1
    exact semilinearImage_one D.1)
  mul_smul f g D := Subtype.ext (by
    change semilinearImage
        (⟨(f : Equiv.Perm (ι → F)), semilinearAut_le_semilinearMonomialGroup f.2⟩ *
          ⟨(g : Equiv.Perm (ι → F)), semilinearAut_le_semilinearMonomialGroup g.2⟩) D.1 =
      semilinearImage ⟨(f : Equiv.Perm (ι → F)), semilinearAut_le_semilinearMonomialGroup f.2⟩
        (semilinearImage ⟨(g : Equiv.Perm (ι → F)),
          semilinearAut_le_semilinearMonomialGroup g.2⟩ D.1)
    exact semilinearImage_mul _ _ D.1)

/-- **Semilinear automorphism action on the Wei subcode hierarchy**:
`semilinearAut C` acts via `semilinearAutFixedDimSubcodeAction C r` on the `r`-dimensional
subcodes of `C`, preserving subcode inclusions, `Module.finrank`, `subcodeSupport` cardinality,
and `subcodeCosupport` cardinality; consequently every `semilinearAut C`-orbit has constant
support and cosupport cardinalities, its cardinality divides `Nat.card (semilinearAut C)`, and
both the Wei-minimal (`generalizedHammingWeight C r`) and coweight-maximal
(`generalizedCoweight C r`) `r`-dimensional subcode families are `semilinearAut C`-invariant. -/
theorem semilinearAut_actsOn_subcodeHierarchy (C : LinearCode F ι) (r : ℕ) :
    let _ := semilinearAutFixedDimSubcodeAction C r
    (∀ (f : semilinearAut C)
        (D₁ D₂ : {D : LinearCode F ι // D ≤ C ∧ Module.finrank F D = r}),
        (f • D₁).1 ≤ (f • D₂).1 ↔ D₁.1 ≤ D₂.1) ∧
    (∀ (f : semilinearAut C)
        (D : {D : LinearCode F ι // D ≤ C ∧ Module.finrank F D = r}),
        (subcodeSupport (f • D).1).ncard = (subcodeSupport D.1).ncard ∧
        (subcodeCosupport (f • D).1).ncard = (subcodeCosupport D.1).ncard) ∧
    (∀ (D₁ D₂ : {D : LinearCode F ι // D ≤ C ∧ Module.finrank F D = r}),
        D₂ ∈ MulAction.orbit (semilinearAut C) D₁ →
        (subcodeSupport D₂.1).ncard = (subcodeSupport D₁.1).ncard ∧
        (subcodeCosupport D₂.1).ncard = (subcodeCosupport D₁.1).ncard) ∧
    (∀ (D : {D : LinearCode F ι // D ≤ C ∧ Module.finrank F D = r}),
        Nat.card (MulAction.orbit (semilinearAut C) D) ∣ Nat.card (semilinearAut C)) ∧
    (∀ (f : semilinearAut C)
        (D : {D : LinearCode F ι // D ≤ C ∧ Module.finrank F D = r}),
        ((subcodeSupport (f • D).1).ncard = generalizedHammingWeight C r ↔
          (subcodeSupport D.1).ncard = generalizedHammingWeight C r) ∧
        ((subcodeCosupport (f • D).1).ncard = generalizedCoweight C r ↔
          (subcodeCosupport D.1).ncard = generalizedCoweight C r)) := by
  let _ := semilinearAutFixedDimSubcodeAction C r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f D₁ D₂
    exact semilinearImage_le_iff _
  · intro f D
    exact ⟨ncard_subcodeSupport_semilinearImage _ D.1,
      ncard_subcodeCosupport_semilinearImage _ D.1⟩
  · rintro D₁ D₂ ⟨f, rfl⟩
    exact ⟨ncard_subcodeSupport_semilinearImage _ D₁.1,
      ncard_subcodeCosupport_semilinearImage _ D₁.1⟩
  · intro D
    have hcard : Nat.card (MulAction.orbit (semilinearAut C) D) =
        (MulAction.stabilizer (semilinearAut C) D).index := by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (semilinearAut C) D)]
      rfl
    rw [hcard]
    exact Subgroup.index_dvd_card (MulAction.stabilizer (semilinearAut C) D)
  · intro f D
    change ((subcodeSupport (semilinearImage _ D.1)).ncard = generalizedHammingWeight C r ↔ _) ∧
      ((subcodeCosupport (semilinearImage _ D.1)).ncard = generalizedCoweight C r ↔ _)
    rw [ncard_subcodeSupport_semilinearImage, ncard_subcodeCosupport_semilinearImage]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Orbit partition sum for `r`-dimensional subcodes under `semilinearAut C`: the total number
of `r`-dimensional subcodes of `C` equals the sum of the cardinalities of the
`semilinearAut C`-orbits. -/
theorem semilinearAut_orbit_sum_card_subcodes [Finite F] [Finite ι] (C : LinearCode F ι)
    (r : ℕ) :
    let _ := semilinearAutFixedDimSubcodeAction C r
    let α := {D : LinearCode F ι // D ≤ C ∧ Module.finrank F D = r}
    ∃ (orbits : Finset (Quotient (MulAction.orbitRel (semilinearAut C) α))),
      (∀ q : Quotient (MulAction.orbitRel (semilinearAut C) α), q ∈ orbits) ∧
      Nat.card α =
        ∑ q ∈ orbits, Nat.card (MulAction.orbit (semilinearAut C) (Quotient.out q)) := by
  let _ := semilinearAutFixedDimSubcodeAction C r
  let α := {D : LinearCode F ι // D ≤ C ∧ Module.finrank F D = r}
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype ι := Fintype.ofFinite ι
  have _ : Finite (ι → F) := inferInstance
  have _ : Finite (Set (ι → F)) := Finite.of_equiv ((ι → F) → Bool)
    { toFun := fun f ↦ {x : ι → F | f x = true}
      invFun := fun s x ↦ by classical exact decide (x ∈ s)
      left_inv := fun f ↦ funext fun x ↦ by
        cases hx : f x <;> simp [hx]
      right_inv := fun s ↦ by
        ext x
        simp }
  have _ : Finite (LinearCode F ι) :=
    Finite.of_injective (fun V : LinearCode F ι ↦ (V : Set (ι → F))) SetLike.coe_injective
  have _ : Finite α := Subtype.finite
  let _ := Fintype.ofFinite α
  classical
  let _ := Fintype.ofFinite (Quotient (MulAction.orbitRel (semilinearAut C) α))
  refine ⟨Finset.univ, fun q ↦ Finset.mem_univ q, ?_⟩
  rw [Nat.card_eq_fintype_card]
  have hpart : Fintype.card α =
      ∑ q : Quotient (MulAction.orbitRel (semilinearAut C) α),
        (Finset.univ.filter fun x : α ↦
          Quotient.mk (MulAction.orbitRel (semilinearAut C) α) x = q).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (MulAction.orbitRel (semilinearAut C) α))
      (t := (Finset.univ : Finset (Quotient (MulAction.orbitRel (semilinearAut C) α))))
      fun x _ ↦ Finset.mem_univ _]
  rw [hpart]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact Equiv.subtypeEquivRight fun x ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Quotient.mk (MulAction.orbitRel (semilinearAut C) α) x = q ↔
      x ∈ MulAction.orbit (semilinearAut C) (Quotient.out q)
    nth_rw 1 [← Quotient.out_eq q]
    rw [Quotient.eq]
    change x ∈ MulAction.orbit (semilinearAut C) (Quotient.out q) ↔
      x ∈ MulAction.orbit (semilinearAut C) (Quotient.out q)
    exact Iff.rfl

end FieldAction

end SubcodeHierarchyAction

/-! ### Section 4: Wreath–semidirect structure of `semilinearMonomialGroup` -/

section WreathSemidirect

variable (R ι : Type*) [CommSemiring R]

/-- Canonical group action of `RingAut R` on `TauCeti.WreathProduct Rˣ ι`, acting coordinatewise on
the unit base `ι → Rˣ` and trivially on the coordinate permutation `Equiv.Perm ι`. -/
@[expose] def semilinearWreathAction : RingAut R →* MulAut (TauCeti.WreathProduct Rˣ ι) where
  toFun σ :=
    { toFun := WreathProduct.map (Units.map σ.toMonoidHom)
      invFun := WreathProduct.map (Units.map σ.symm.toMonoidHom)
      left_inv := fun w ↦ by
        apply SemidirectProduct.ext
        · funext i
          exact Units.ext (by simp [WreathProduct.map_left])
        · simp [WreathProduct.map_right]
      right_inv := fun w ↦ by
        apply SemidirectProduct.ext
        · funext i
          exact Units.ext (by simp [WreathProduct.map_left])
        · simp [WreathProduct.map_right]
      map_mul' := (WreathProduct.map (Units.map σ.toMonoidHom)).map_mul }
  map_one' := by
    ext w
    · simp [WreathProduct.map_left]
    · simp [WreathProduct.map_right]
  map_mul' σ τ := by
    ext w
    · simp [WreathProduct.map_left]
    · simp [WreathProduct.map_right]

@[simp]
theorem semilinearWreathAction_left (σ : RingAut R) (w : TauCeti.WreathProduct Rˣ ι) (i : ι) :
    (semilinearWreathAction R ι σ w).left i = Units.map σ.toMonoidHom (w.left i) :=
  WreathProduct.map_left (Units.map σ.toMonoidHom) w i

@[simp]
theorem semilinearWreathAction_right (σ : RingAut R) (w : TauCeti.WreathProduct Rˣ ι) :
    (semilinearWreathAction R ι σ w).right = w.right :=
  WreathProduct.map_right (Units.map σ.toMonoidHom) w

/-- Group homomorphism from `(TauCeti.WreathProduct Rˣ ι ⋊[semilinearWreathAction R ι] RingAut R)`
into `semilinearMonomialGroup R ι`, sending `(w, σ)` to the transformation
`x ↦ (j ↦ (w.left j : R) * σ (x (w.right⁻¹ j)))`. -/
@[expose] def semilinearWreathHom :
    (TauCeti.WreathProduct Rˣ ι ⋊[semilinearWreathAction R ι] RingAut R) →*
      semilinearMonomialGroup R ι where
  toFun g :=
    ⟨(semilinearMonomialEquiv (fun i ↦ g.left.left (g.left.right i)) g.left.right g.right).toEquiv,
      semilinearMonomialEquiv_toEquiv_mem_semilinearMonomialGroup _ _ _⟩
  map_one' := by
    apply Subtype.ext
    ext x j
    change (semilinearMonomialEquiv (fun i ↦ (1 : TauCeti.WreathProduct Rˣ ι).left
      ((1 : TauCeti.WreathProduct Rˣ ι).right i))
      (1 : Equiv.Perm ι) (1 : RingAut R)) x j = x j
    simp [semilinearMonomialEquiv_apply, Equiv.Perm.one_def]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    ext x j
    change (semilinearMonomialEquiv
      (fun i ↦ (g₁ * g₂).left.left ((g₁ * g₂).left.right i))
      (g₁ * g₂).left.right (g₁ * g₂).right) x j =
      (semilinearMonomialEquiv (fun i ↦ g₁.left.left (g₁.left.right i)) g₁.left.right g₁.right)
        ((semilinearMonomialEquiv (fun i ↦ g₂.left.left (g₂.left.right i)) g₂.left.right g₂.right)
          x) j
    simp only [semilinearMonomialEquiv_apply, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, PermutationWreathProduct.mul_left,
      semilinearWreathAction_right, ← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.coe_mul,
      Function.comp_apply]
    have he₁ : g₁.left.right (g₂.left.right (g₂.left.right⁻¹ (g₁.left.right⁻¹ j))) = j := by
      simp
    rw [he₁]
    simp [mul_assoc]

@[simp]
theorem semilinearWreathHom_apply
    (g : TauCeti.WreathProduct Rˣ ι ⋊[semilinearWreathAction R ι] RingAut R)
    (x : ι → R) (j : ι) :
    ((semilinearWreathHom R ι g : semilinearMonomialGroup R ι) : Equiv.Perm (ι → R)) x j =
      (g.left.left j : R) * g.right (x (g.left.right⁻¹ j)) := by
  change (semilinearMonomialEquiv (fun i ↦ g.left.left (g.left.right i)) g.left.right g.right) x j =
    _
  simp [semilinearMonomialEquiv_apply]

/-- `semilinearWreathHom` is always surjective onto `semilinearMonomialGroup R ι`. -/
theorem semilinearWreathHom_surjective :
    Function.Surjective (semilinearWreathHom R ι) := by
  rintro ⟨f, hf⟩
  obtain ⟨σ, u, e, rfl⟩ := mem_semilinearMonomialGroup.mp hf
  let w : TauCeti.WreathProduct Rˣ ι := ⟨fun j ↦ u (e.symm j), e⟩
  refine ⟨⟨w, σ⟩, Subtype.ext ?_⟩
  ext x j
  change ((semilinearWreathHom R ι ⟨w, σ⟩ : semilinearMonomialGroup R ι) :
      Equiv.Perm (ι → R)) x j =
    semilinearMonomialEquiv u e σ x j
  rw [semilinearWreathHom_apply]
  simp [w, semilinearMonomialEquiv_apply]

/-- When `[Nontrivial R]` and `[Nonempty ι]`, `semilinearWreathHom` is injective. -/
theorem semilinearWreathHom_injective [Nontrivial R] [Nonempty ι] :
    Function.Injective (semilinearWreathHom R ι) := by
  classical
  rw [injective_iff_map_eq_one]
  intro g hg
  have heval : ∀ (x : ι → R) (j : ι),
      (g.left.left j : R) * g.right (x (g.left.right⁻¹ j)) = x j := fun x j ↦ by
    have h := congrFun (congrArg (fun f : semilinearMonomialGroup R ι ↦ (f : Equiv.Perm (ι → R)) x)
      hg) j
    simpa [semilinearWreathHom_apply] using h
  have hright : g.left.right = 1 := by
    ext i
    have h := heval (Pi.single (g.left.right⁻¹ i) 1) i
    simp only [Pi.single_eq_same, map_one, mul_one] at h
    by_contra hne
    have hne' : i ≠ g.left.right⁻¹ i := by
      intro heq
      apply hne
      simpa using congrArg g.left.right heq
    rw [Pi.single_eq_of_ne hne'] at h
    exact (g.left.left i).ne_zero h
  have hleft_unit : g.left.left = 1 := by
    funext j
    apply Units.ext
    have h := heval (fun _ ↦ 1) j
    simpa [hright] using h
  have hleft : g.left = 1 := SemidirectProduct.ext hleft_unit hright
  have hring : g.right = 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    ext r
    have h := heval (fun _ ↦ r) i₀
    simpa [hleft_unit, hright] using h
  exact SemidirectProduct.ext hleft hring

/-- **Wreath–semidirect structure of `semilinearMonomialGroup`**: for any nontrivial commutative
semiring `R` and nonempty coordinate set `ι`,
`(TauCeti.WreathProduct Rˣ ι ⋊[semilinearWreathAction R ι] RingAut R) ≃*
semilinearMonomialGroup R ι`. -/
@[expose, nolint defsWithUnderscore] noncomputable def semilinearMonomialGroup_wreathSemidirect
    [Nontrivial R] [Nonempty ι] :
    (TauCeti.WreathProduct Rˣ ι ⋊[semilinearWreathAction R ι] RingAut R) ≃*
      semilinearMonomialGroup R ι :=
  MulEquiv.ofBijective (semilinearWreathHom R ι)
    ⟨semilinearWreathHom_injective R ι, semilinearWreathHom_surjective R ι⟩

@[simp]
theorem semilinearMonomialGroup_wreathSemidirect_apply [Nontrivial R] [Nonempty ι]
    (g : TauCeti.WreathProduct Rˣ ι ⋊[semilinearWreathAction R ι] RingAut R) :
    semilinearMonomialGroup_wreathSemidirect R ι g = semilinearWreathHom R ι g := rfl

@[simp]
theorem semilinearMonomialGroup_wreathSemidirect_symm_semilinearMonomialEquiv
    [Nontrivial R] [Nonempty ι] (u : ι → Rˣ) (e : Equiv.Perm ι) (σ : RingAut R) :
    (semilinearMonomialGroup_wreathSemidirect R ι).symm
        ⟨(semilinearMonomialEquiv u e σ).toEquiv,
          semilinearMonomialEquiv_toEquiv_mem_semilinearMonomialGroup u e σ⟩ =
      ⟨⟨fun j ↦ u (e.symm j), e⟩, σ⟩ := by
  apply (semilinearMonomialGroup_wreathSemidirect R ι).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  ext x j
  rw [semilinearMonomialGroup_wreathSemidirect_apply, semilinearWreathHom_apply]
  simp [semilinearMonomialEquiv_apply]

/-- Cardinality of `semilinearMonomialGroup R ι` for nontrivial commutative semirings and
finite nonempty index sets: `|Rˣ|^|ι| * |ι|! * |RingAut R|`. -/
theorem card_semilinearMonomialGroup [Finite ι] [Nontrivial R] [Nonempty ι] :
    Nat.card (semilinearMonomialGroup R ι) =
      Nat.card Rˣ ^ Nat.card ι * (Nat.card ι).factorial * Nat.card (RingAut R) := by
  rw [← Nat.card_congr (semilinearMonomialGroup_wreathSemidirect R ι).toEquiv,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, WreathProduct.card]

private def ringAutEquivGalZModAux (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] : RingAut F ≃* Gal(F/ZMod p) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ) fun x ↦ by
    have hhom : (σ : F →+* F).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F :=
      Subsingleton.elim _ _
    exact RingHom.congr_fun hhom x
  invFun τ := τ.toRingEquiv
  left_inv _ := rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Over a finite field `F` of prime-power cardinality `q = p ^ [F : 𝔽_p]`, the semilinear
monomial group on a finite nonempty coordinate set `ι` has order
`(q - 1)^|ι| * |ι|! * [F : 𝔽_p]`. -/
theorem card_semilinearMonomialGroup_field (p : ℕ) [Fact p.Prime] {F ι : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] [Finite ι] [Nonempty ι] :
    Nat.card (semilinearMonomialGroup F ι) =
      (Nat.card F - 1) ^ Nat.card ι * (Nat.card ι).factorial * Module.finrank (ZMod p) F := by
  rw [card_semilinearMonomialGroup F ι]
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hunits : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have haut : Nat.card (RingAut F) = Module.finrank (ZMod p) F := by
    rw [Nat.card_congr (ringAutEquivGalZModAux p F).toEquiv, IsGalois.card_aut_eq_finrank]
  rw [hunits, haut]

private lemma exists_nontrivial_ringAut_gf4 :
    ∃ σ : RingAut (GaloisField 2 2), σ ≠ 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
  have _ : Finite (RingAut (GaloisField 2 2)) :=
    Finite.of_equiv _ (ringAutEquivGalZModAux 2 (GaloisField 2 2)).symm.toEquiv
  have hcard : Nat.card (RingAut (GaloisField 2 2)) = 2 := by
    rw [Nat.card_congr (ringAutEquivGalZModAux 2 (GaloisField 2 2)).toEquiv,
      IsGalois.card_aut_eq_finrank, hfin]
  have _ : Nontrivial (RingAut (GaloisField 2 2)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact exists_ne (1 : RingAut (GaloisField 2 2))

/-- Sharpness witness for `[Nonempty ι]` in `semilinearMonomialGroup_wreathSemidirect`:
over `ι = Empty` and an order-`4` field `F`, `semilinearWreathHom` fails to be injective because
`RingAut F` is nontrivial while `semilinearMonomialGroup F Empty` is trivial. -/
theorem semilinearWreathHom_empty_not_injective_witness :
    ∃ (F : Type) (_ : Field F) (_ : Finite F),
      Nat.card F = 4 ∧ ¬ Function.Injective (semilinearWreathHom F Empty) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨GaloisField 2 2, inferInstance, inferInstance,
    GaloisField.card 2 2 (by decide), ?_⟩
  intro hinj
  obtain ⟨σ, hσ⟩ := exists_nontrivial_ringAut_gf4
  let g₁ : TauCeti.WreathProduct (GaloisField 2 2)ˣ Empty ⋊[semilinearWreathAction
      (GaloisField 2 2) Empty] RingAut (GaloisField 2 2) := ⟨1, σ⟩
  let g₂ : TauCeti.WreathProduct (GaloisField 2 2)ˣ Empty ⋊[semilinearWreathAction
      (GaloisField 2 2) Empty] RingAut (GaloisField 2 2) := 1
  have heq : semilinearWreathHom (GaloisField 2 2) Empty g₁ =
      semilinearWreathHom (GaloisField 2 2) Empty g₂ := by
    apply Subtype.ext
    ext x i
    exact i.elim
  exact hσ (congrArg SemidirectProduct.right (hinj heq))

end WreathSemidirect

/-! ### Section 5: Concrete non-vacuity and strictness witnesses -/

section Witnesses

/-- Concrete cardinality and strictness witness over an order-`4` field `F`:
`Nat.card (semilinearMonomialGroup F (Fin 2)) = 36`, strictly exceeding the monomial group of
order `18`. -/
theorem semilinearMonomialGroup_galoisField_two_two_card_witness :
    ∃ (F : Type) (_ : Field F) (_ : Finite F),
      Nat.card F = 4 ∧
      Nat.card (semilinearMonomialGroup F (Fin 2)) = 36 ∧
      (monomialGroup F (Fin 2)).map
          (MulAction.toPermHom ((Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (Fin 2 → F)) <
        semilinearMonomialGroup F (Fin 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard_f : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
  have hcard_semi : Nat.card (semilinearMonomialGroup (GaloisField 2 2) (Fin 2)) = 36 := by
    rw [card_semilinearMonomialGroup_field 2, hcard_f, hfin, Nat.card_fin]
    decide
  obtain ⟨σ, hσ⟩ := exists_nontrivial_ringAut_gf4
  have hσ' : (σ : GaloisField 2 2 ≃+* GaloisField 2 2) ≠ RingEquiv.refl (GaloisField 2 2) := hσ
  refine ⟨GaloisField 2 2, inferInstance, inferInstance, hcard_f, hcard_semi,
    lt_of_le_of_ne map_monomialGroup_le_semilinearMonomialGroup fun heq ↦ ?_⟩
  have hmem : (semilinearMonomialEquiv (1 : Fin 2 → (GaloisField 2 2)ˣ)
      (Equiv.refl (Fin 2)) σ).toEquiv ∈
      semilinearMonomialGroup (GaloisField 2 2) (Fin 2) :=
    semilinearMonomialEquiv_toEquiv_mem_semilinearMonomialGroup _ _ _
  rw [← heq] at hmem
  exact semilinearMonomialEquiv_toEquiv_not_mem_map_of_ne_refl _ _ hσ' _ hmem

/-- Non-vacuity witness over an order-`4` field `F` for `semilinearAut_actsOn_subcodeHierarchy`
and the Wei GHW/coweight hierarchy: for the `[3, 2, 2]` single parity-check code `C` over `F`,
1. Frobenius induces a semilinear automorphism `f ∈ semilinearAut C` outside `monomialAut C`;
2. `f` moves a non-binary 1-dimensional subcode `D₀` to a distinct 1-dimensional subcode `f • D₀`
   with `(subcodeSupport (f • D₀)).ncard = 3` and `(subcodeCosupport (f • D₀)).ncard = 0`;
3. `generalizedHammingWeight C 1 = 2`, `generalizedHammingWeight C 2 = 3`,
   `generalizedCoweight C 1 = 1`, and `generalizedCoweight C 2 = 0`. -/
theorem semilinearAut_singleParityCheckCode_galoisField_two_two_witness :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (C : LinearCode F (Fin 3)),
      Nat.card F = 4 ∧
      (∃ f : semilinearAut C,
        (f : Equiv.Perm (Fin 3 → F)) ∉ (monomialAut C).map
          (MulAction.toPermHom ((Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (Fin 3 → F)) ∧
        ∃ D₀ : {D : LinearCode F (Fin 3) // D ≤ C ∧ Module.finrank F D = 1},
          let _ := semilinearAutFixedDimSubcodeAction C 1
          (f • D₀).1 ≠ D₀.1 ∧
          (subcodeSupport (f • D₀).1).ncard = 3 ∧
          (subcodeCosupport (f • D₀).1).ncard = 0) ∧
      generalizedHammingWeight C 1 = 2 ∧
      generalizedHammingWeight C 2 = 3 ∧
      generalizedCoweight C 1 = 1 ∧
      generalizedCoweight C 2 = 0 := by
  classical
  let F := GaloisField 2 2
  let C := singleParityCheckCode F (Fin 3)
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨σ, hσ⟩ := exists_nontrivial_ringAut_gf4
  have hσ' : (σ : F ≃+* F) ≠ RingEquiv.refl F := hσ
  have hmapC : C.map (semilinearMonomialEquiv (1 : Fin 3 → Fˣ)
      (Equiv.refl (Fin 3)) σ).toLinearMap = C := by
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_singleParityCheckCode] at hx ⊢
      have hsum : ∑ i : Fin 3, (semilinearMonomialEquiv (1 : Fin 3 → Fˣ)
          (Equiv.refl (Fin 3)) σ x) i = σ (∑ i : Fin 3, x i) := by
        simp [semilinearMonomialEquiv_apply, map_sum]
      rw [hsum, hx, map_zero]
    · intro hy
      rw [mem_singleParityCheckCode] at hy
      refine ⟨semilinearMonomialEquiv (1 : Fin 3 → Fˣ) (Equiv.refl (Fin 3)) σ.symm y, ?_, ?_⟩
      · rw [mem_singleParityCheckCode]
        have hsum : ∑ i : Fin 3, (semilinearMonomialEquiv (1 : Fin 3 → Fˣ)
            (Equiv.refl (Fin 3)) σ.symm y) i = σ.symm (∑ i : Fin 3, y i) := by
          simp only [semilinearMonomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
            Pi.one_apply, Units.val_one, one_mul, map_sum]
        rw [hsum, hy, map_zero]
      · ext i
        simp only [semilinearMonomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
          Pi.one_apply, Units.val_one, one_mul, RingEquiv.apply_symm_apply]
  let f : semilinearAut C :=
    ⟨(semilinearMonomialEquiv (1 : Fin 3 → Fˣ) (Equiv.refl (Fin 3)) σ).toEquiv,
      (semilinearMonomialEquiv_toEquiv_mem_semilinearAut_iff _ _ _).mpr hmapC⟩
  have hf_not : (f : Equiv.Perm (Fin 3 → F)) ∉ (monomialAut C).map
      (MulAction.toPermHom ((Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (Fin 3 → F)) :=
    semilinearMonomialEquiv_toEquiv_not_mem_map_of_ne_refl _ _ hσ' _
  obtain ⟨ω, hω⟩ : ∃ ω : F, σ ω ≠ ω := DFunLike.ne_iff.mp hσ
  have hω0 : ω ≠ 0 := by
    rintro rfl
    exact hω (map_zero σ)
  have hω1 : ω ≠ 1 := by
    rintro rfl
    exact hω (map_one σ)
  have h1ω : 1 + ω ≠ 0 := by
    intro hzero
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have heq : ω = 1 := by
      calc
        ω = 0 + ω := (zero_add ω).symm
        _ = (1 + 1) + ω := by rw [one_add_one_eq_two, h2]
        _ = 1 + (1 + ω) := add_assoc _ _ _
        _ = 1 := by rw [hzero, add_zero]
    exact hω1 heq
  let v : Fin 3 → F := ![1, ω, 1 + ω]
  have hv_mem : v ∈ C := by
    rw [mem_singleParityCheckCode, Fin.sum_univ_three]
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    calc
      v 0 + v 1 + v 2 = 1 + ω + (1 + ω) := rfl
      _ = (2 : F) * 1 + (2 : F) * ω := by ring
      _ = 0 := by rw [h2, zero_mul, zero_mul, add_zero]
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v] at this
  let D₀ : {D : LinearCode F (Fin 3) // D ≤ C ∧ Module.finrank F D = 1} :=
    ⟨Submodule.span F ({v} : Set (Fin 3 → F)),
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem),
      finrank_span_singleton hv_ne⟩
  have hsupp_D₀ : (subcodeSupport D₀.1).ncard = 3 := by
    have hsupp : subcodeSupport D₀.1 = Set.univ := by
      rw [subcodeSupport_span_singleton]
      ext i
      fin_cases i <;> simp [v, hω0, h1ω]
    simp [hsupp]
  have hcosupp_D₀ : (subcodeCosupport D₀.1).ncard = 0 := by
    have hsum := ncard_subcodeSupport_add_ncard_subcodeCosupport D₀.1
    rw [Nat.card_fin, hsupp_D₀] at hsum
    omega
  have hne_sub :
      ((semilinearAutFixedDimSubcodeAction C 1).toSMul.smul f D₀).1 ≠ D₀.1 := by
    intro heq
    have hfv : semilinearMonomialEquiv (1 : Fin 3 → Fˣ) (Equiv.refl (Fin 3)) σ v ∈ D₀.1 := by
      have hmem : semilinearMonomialEquiv (1 : Fin 3 → Fˣ) (Equiv.refl (Fin 3)) σ v ∈
          ((semilinearAutFixedDimSubcodeAction C 1).toSMul.smul f D₀).1 := by
        change semilinearMonomialEquiv (1 : Fin 3 → Fˣ) (Equiv.refl (Fin 3)) σ v ∈
          semilinearImage
            ⟨(semilinearMonomialEquiv (1 : Fin 3 → Fˣ) (Equiv.refl (Fin 3)) σ).toEquiv,
              semilinearMonomialEquiv_toEquiv_mem_semilinearMonomialGroup _ _ _⟩ D₀.1
        rw [semilinearImage_semilinearMonomialEquiv]
        exact Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton v))
      rwa [heq] at hmem
    rcases Submodule.mem_span_singleton.mp hfv with ⟨a, ha⟩
    have ha0 : a = 1 := by
      have h0 := congrFun ha 0
      simpa [v, semilinearMonomialEquiv_apply] using h0
    have h1 := congrFun ha 1
    simp only [ha0, one_smul, v, semilinearMonomialEquiv_apply, Equiv.refl_symm,
      Equiv.refl_apply, Pi.one_apply, Units.val_one, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    exact hω h1.symm
  have hhier := semilinearAut_actsOn_subcodeHierarchy C 1
  have hinv_cards := hhier.2.1 f D₀
  have hmds : IsMDS C := isMDS_singleParityCheckCode (by decide)
  have hfinC : Module.finrank F C = 2 := by
    change Module.finrank F (singleParityCheckCode F (Fin 3)) = 2
    simp
  have hd1 : generalizedHammingWeight C 1 = 2 := by
    simpa [C, hfinC] using generalizedHammingWeight_eq_of_isMDS hmds le_rfl (by omega)
  have hd2 : generalizedHammingWeight C 2 = 3 := by
    simpa [C, hfinC] using generalizedHammingWeight_eq_of_isMDS hmds (by decide) (by omega)
  have hc1 : generalizedCoweight C 1 = 1 := by
    have hsum :=
      generalizedHammingWeight_add_generalizedCoweight C (by omega : 1 ≤ Module.finrank F C)
    rw [Fintype.card_fin, hd1] at hsum
    omega
  have hc2 : generalizedCoweight C 2 = 0 := by
    have hsum :=
      generalizedHammingWeight_add_generalizedCoweight C (by omega : 2 ≤ Module.finrank F C)
    rw [Fintype.card_fin, hd2] at hsum
    omega
  refine ⟨F, inferInstance, inferInstance, C, GaloisField.card 2 2 (by decide),
    ⟨f, hf_not, D₀, hne_sub, ?_, ?_⟩, hd1, hd2, hc1, hc2⟩
  · simpa [hsupp_D₀] using hinv_cards.1
  · simpa [hcosupp_D₀] using hinv_cards.2

/-- Non-vacuity witness for `semilinearCodeEquiv_subcodeCosupport_card` and
`IsSemilinearEquivalent.generalizedCoweight_eq`: under coordinate swap on `Fin 4 → ZMod 2`, the
image of the `[4, 3, 2]` single parity-check code preserves subcode cosupport sizes, Wei weights
`d_1 = 2, d_2 = 3, d_3 = 4`, and generalized coweights `M_1 = 2, M_2 = 1, M_3 = 0`. -/
theorem semilinearEquiv_binary_singleParityCheckCode_coweight_witness :
    let C := singleParityCheckCode (ZMod 2) (Fin 4)
    let e := Equiv.swap (0 : Fin 4) 1
    let D := C.map (semilinearMonomialEquiv (1 : Fin 4 → (ZMod 2)ˣ) e
      (RingEquiv.refl (ZMod 2))).toLinearMap
    IsSemilinearEquivalent C D ∧
      (∀ U : Submodule (ZMod 2) C,
        (subcodeCosupport
          ((U.map (semilinearCodeEquiv (1 : Fin 4 → (ZMod 2)ˣ) e (RingEquiv.refl (ZMod 2))
            rfl).toLinearMap).map D.subtype)).ncard =
        (subcodeCosupport (U.map C.subtype)).ncard) ∧
      generalizedCoweight D 1 = 2 ∧
      generalizedCoweight D 2 = 1 ∧
      generalizedCoweight D 3 = 0 := by
  let C := singleParityCheckCode (ZMod 2) (Fin 4)
  let e := Equiv.swap (0 : Fin 4) 1
  let D := C.map (semilinearMonomialEquiv (1 : Fin 4 → (ZMod 2)ˣ) e
    (RingEquiv.refl (ZMod 2))).toLinearMap
  have heq : IsSemilinearEquivalent C D :=
    isSemilinearEquivalent_iff.mpr ⟨RingEquiv.refl (ZMod 2), 1, e, rfl⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmds : IsMDS C := isMDS_singleParityCheckCode (by decide)
  have hc1 : generalizedCoweight C 1 = 2 := by
    have hd1 : generalizedHammingWeight C 1 = 2 := by
      simpa [C] using generalizedHammingWeight_eq_of_isMDS hmds le_rfl (by simp [C])
    have hsum := generalizedHammingWeight_add_generalizedCoweight C
      (by simp [C] : 1 ≤ Module.finrank _ _)
    rw [Fintype.card_fin, hd1] at hsum
    omega
  have hc2 : generalizedCoweight C 2 = 1 := by
    have hd2 : generalizedHammingWeight C 2 = 3 := by
      simpa [C] using generalizedHammingWeight_eq_of_isMDS hmds (by decide) (by simp [C])
    have hsum := generalizedHammingWeight_add_generalizedCoweight C
      (by simp [C] : 2 ≤ Module.finrank _ _)
    rw [Fintype.card_fin, hd2] at hsum
    omega
  have hc3 : generalizedCoweight C 3 = 0 := by
    have hd3 : generalizedHammingWeight C 3 = 4 := by
      simpa [C] using generalizedHammingWeight_eq_of_isMDS hmds (by decide) (by simp [C])
    have hsum := generalizedHammingWeight_add_generalizedCoweight C
      (by simp [C] : 3 ≤ Module.finrank _ _)
    rw [Fintype.card_fin, hd3] at hsum
    omega
  refine ⟨heq, fun U ↦
    semilinearCodeEquiv_subcodeCosupport_card 1 e (RingEquiv.refl (ZMod 2)) rfl U, ?_, ?_, ?_⟩
  · rw [← IsSemilinearEquivalent.generalizedCoweight_eq heq 1, hc1]
  · rw [← IsSemilinearEquivalent.generalizedCoweight_eq heq 2, hc2]
  · rw [← IsSemilinearEquivalent.generalizedCoweight_eq heq 3, hc3]

end Witnesses

end InformationTheory.SemilinearWeightInterop
