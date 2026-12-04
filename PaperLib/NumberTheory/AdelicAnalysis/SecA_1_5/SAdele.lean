/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Maps.Strict.Group
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# `S`-adeles, `S`-integers, and the `S`-adele class group of a number field

Let `K` be a number field and `S` a finite set of finite places of `K` (elements of
`IsDedekindDomain.HeightOneSpectrum (𝓞 K)`). The ring of `S`-adeles is the finite product
`NumberField.SAdeleRing K S := InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)` over all
archimedean places together with the finite places in `S`. The ring of `S`-integers
`(S : Set (HeightOneSpectrum (𝓞 K))).integer K` embeds diagonally into `SAdeleRing K S`, and the
quotient by its image is the `S`-adele class group `NumberField.SAdeleClassGroup K S`.

Inside the full adele ring `𝔸[K]`, the subring `SAdeleRing.sIntegralSubring K S` of adeles that
are integral outside `S` is open and closed, and splits as a topological ring as
`SAdeleRing K S × ((v : {v // v ∉ S}) → v.1.adicCompletionIntegers K)`. By strong approximation,
its quotient by the diagonal copy of the `S`-integers is isomorphic as a topological additive group
to the additive adele class group `𝔸[K] / K`. Projecting onto `SAdeleRing K S` yields a proper,
open, surjective continuous homomorphism `𝔸[K] / K →ₜ+ SAdeleClassGroup K S`, establishing that
`SAdeleClassGroup K S` is compact, Hausdorff, regular, and divisible, while `𝔸[K] / K` carries a
canonical `K`-vector space (hence `ℚ`-vector space) structure. In contrast, `SAdeleClassGroup K S`
need not be a `ℚ`-vector space: for `K = ℚ` and `S = ∅`, it has elements of exact order `2`, so no
`Module ℚ` structure exists on `SAdeleClassGroup ℚ ∅`.

## Main declarations

* `NumberField.SAdeleRing`: the ring of `S`-adeles `K∞ × ∏_{v ∈ S} K_v`, with topological ring,
  Hausdorff, and local compactness instances (via
  `NumberField.SAdeleRing.instLocallyCompactSpaceAdicCompletion`).
* `NumberField.SAdeleRing.algebraMapS`, `NumberField.SAdeleRing.sIntegerEmbedding`,
  `NumberField.SAdeleRing.sIntegerSubgroup`: the diagonal embeddings of `K` and `𝒪_{K,S}` into
  `SAdeleRing K S`.
* `NumberField.SAdeleClassGroup`: the quotient `SAdeleRing K S ⧸ SAdeleRing.sIntegerSubgroup K S`.
* `NumberField.SAdeleRing.sIntegralSubring`, `NumberField.SAdeleRing.ofSIntegralSubring`,
  `NumberField.SAdeleRing.sIntegralSubringHomeomorph`,
  `NumberField.SAdeleRing.sIntegralSubringRingEquiv`: the open-and-closed subring of `𝔸[K]`
  consisting of adeles integral outside `S`, and its topological ring splitting.
* `NumberField.SAdeleRing.discreteTopology_sIntegerSubgroup`,
  `NumberField.SAdeleRing.isClosed_sIntegerSubgroup`,
  `NumberField.SAdeleRing.isClosedEmbedding_sIntegerEmbedding`,
  `NumberField.SAdeleRing.exact_sIntegerEmbedding_mk'`: discreteness, closedness, and strict
  topological exactness of `0 → 𝒪_{K,S} → A_{K,S} → A_{K,S} / 𝒪_{K,S} → 0`.
* `NumberField.SAdeleRing.t3Space_sAdeleClassGroup`,
  `NumberField.SAdeleRing.compactSpace_sAdeleClassGroup`: Hausdorffness, regularity, and
  compactness of `SAdeleClassGroup K S`.
* `NumberField.SAdeleRing.sIntegralQuotientEquivAdeleClass`,
  `NumberField.SAdeleRing.sIntegralQuotientToSAdeleClass`,
  `NumberField.SAdeleRing.adeleClassToSAdeleClass`: the topological isomorphism
  `(A_{K,S} × ∏_{v ∉ S} 𝒪_v) / 𝒪_{K,S} ≃ₜ+ 𝔸[K] / K` and the proper open quotient maps onto
  `SAdeleClassGroup K S`.
* `NumberField.SAdeleRing.adeleClassGroupModuleK`,
  `NumberField.SAdeleRing.adeleClassGroupModuleRat`,
  `NumberField.SAdeleRing.instDivisibleBySAdeleClassGroup`,
  `NumberField.SAdeleRing.not_torsionFree_sAdeleClassGroup_rat_empty`,
  `NumberField.SAdeleRing.isEmpty_module_rat_sAdeleClassGroup_rat_empty`: vector-space structure on
  `𝔸[K] / K`, divisibility of `SAdeleClassGroup K S`, and the torsion obstruction for
  `K = ℚ, S = ∅`.
-/

public section

open IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing

namespace NumberField

/-! ### The `S`-adele ring and its diagonal embeddings -/

/-- The ring of `S`-adeles `A_{K, S} = K∞ × ∏_{v ∈ S} K_v` of a number field `K` for a finite set
`S` of finite places. -/
abbrev SAdeleRing (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Type _ :=
  InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)

namespace SAdeleRing

section Basic

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- Every adic completion of a number field is locally compact. -/
instance instLocallyCompactSpaceAdicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    LocallyCompactSpace (v.adicCompletion K) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : IsNonarchimedeanLocalField (v.adicCompletion K) := inferInstance
  infer_instance

/-- The diagonal embedding `K →+* A_{K, S}` into the ring of `S`-adeles. -/
noncomputable def algebraMapS : K →+* SAdeleRing K S :=
  RingHom.prod (algebraMap K (InfiniteAdeleRing K))
    (RingHom.pi fun v : S ↦ algebraMap K (v.1.adicCompletion K))

@[simp]
theorem algebraMapS_fst (x : K) :
    (algebraMapS K S x).1 = algebraMap K (InfiniteAdeleRing K) x := by
  rw [algebraMapS]
  rfl

@[simp]
theorem algebraMapS_snd (x : K) (v : S) :
    (algebraMapS K S x).2 v = algebraMap K (v.1.adicCompletion K) x := by
  rw [algebraMapS]
  rfl

/-- The diagonal embedding `K →+* A_{K, S}` is injective. -/
theorem algebraMapS_injective : Function.Injective (algebraMapS K S) :=
  fun _ _ h ↦ (algebraMap K (InfiniteAdeleRing K)).injective (by
    simpa only [algebraMapS_fst] using congrArg Prod.fst h)

/-- The diagonal embedding `𝒪_{K, S} →+* A_{K, S}` of the ring of `S`-integers into the ring of
`S`-adeles. -/
noncomputable def sIntegerEmbedding :
    ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) →+* SAdeleRing K S :=
  (algebraMapS K S).comp ((S : Set (HeightOneSpectrum (𝓞 K))).integer K).val.toRingHom

@[simp]
theorem sIntegerEmbedding_apply (x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    sIntegerEmbedding K S x = algebraMapS K S (x : K) := by
  rw [sIntegerEmbedding]
  rfl

theorem sIntegerEmbedding_fst (x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    (sIntegerEmbedding K S x).1 = algebraMap K (InfiniteAdeleRing K) (x : K) := by
  rw [sIntegerEmbedding_apply, algebraMapS_fst]

theorem sIntegerEmbedding_snd (x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) (v : S) :
    (sIntegerEmbedding K S x).2 v = algebraMap K (v.1.adicCompletion K) (x : K) := by
  rw [sIntegerEmbedding_apply, algebraMapS_snd]

/-- The diagonal embedding of the `S`-integers into the `S`-adeles is injective. -/
theorem sIntegerEmbedding_injective : Function.Injective (sIntegerEmbedding K S) :=
  (algebraMapS_injective K S).comp Subtype.val_injective

/-- The additive subgroup of `S`-integers embedded diagonally in `SAdeleRing K S`. -/
noncomputable def sIntegerSubgroup : AddSubgroup (SAdeleRing K S) :=
  (sIntegerEmbedding K S).toAddMonoidHom.range

variable {K S} in
@[simp]
theorem mem_sIntegerSubgroup_iff {a : SAdeleRing K S} :
    a ∈ sIntegerSubgroup K S ↔
      ∃ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, sIntegerEmbedding K S x = a := by
  rw [sIntegerSubgroup]
  exact Iff.rfl

end Basic

end SAdeleRing

/-- The `S`-adele class group `A_{K, S} / 𝒪_{K, S}` of a number field `K`. -/
abbrev SAdeleClassGroup (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Type _ :=
  SAdeleRing K S ⧸ SAdeleRing.sIntegerSubgroup K S

namespace SAdeleRing

/-! ### The `S`-integral adele subring `A_{K, S} × ∏_{v ∉ S} 𝒪_{K_v}` -/

section SIntegralSubring

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The subring of `𝔸[K]` consisting of adeles integral at every finite place outside `S`. -/
def sIntegralSubring : Subring 𝔸[K] where
  carrier := {a | a.2 ∈ FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _)}
  mul_mem' ha hb := (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _)).mul_mem ha hb
  one_mem' := (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _)).one_mem
  add_mem' ha hb := (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _)).add_mem ha hb
  zero_mem' := (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _)).zero_mem
  neg_mem' ha := (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _)).neg_mem ha

variable {K S} in
@[simp]
theorem mem_sIntegralSubring_iff {a : 𝔸[K]} :
    a ∈ sIntegralSubring K S ↔ a.2 ∈ FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _) := by
  rw [sIntegralSubring]
  exact Iff.rfl

/-- The `S`-integral subring is open in the full adele ring `𝔸[K]`. -/
theorem isOpen_sIntegralSubring : IsOpen (sIntegralSubring K S : Set 𝔸[K]) := by
  have h : (sIntegralSubring K S : Set 𝔸[K]) =
      Prod.snd ⁻¹' (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _) : Set 𝔸ᶠ[K]) := by
    ext a
    exact mem_sIntegralSubring_iff
  rw [h]
  exact (FiniteAdeleRing.isOpen_sIntegralAdeles (𝓞 K) K (S : Set _)).preimage
    (continuous_snd : Continuous (Prod.snd : 𝔸[K] → 𝔸ᶠ[K]))

/-- The `S`-integral subring is closed in the full adele ring `𝔸[K]`. -/
theorem isClosed_sIntegralSubring : IsClosed (sIntegralSubring K S : Set 𝔸[K]) := by
  have h : (sIntegralSubring K S : Set 𝔸[K]) =
      Prod.snd ⁻¹' (FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _) : Set 𝔸ᶠ[K]) := by
    ext a
    exact mem_sIntegralSubring_iff
  rw [h]
  exact (FiniteAdeleRing.isClosed_sIntegralAdeles (𝓞 K) K (S : Set _)).preimage
    (continuous_snd : Continuous (Prod.snd : 𝔸[K] → 𝔸ᶠ[K]))

/-- The projection ring homomorphism `sIntegralSubring K S →+* SAdeleRing K S` forgetting the
integral components outside `S`. -/
noncomputable def ofSIntegralSubring : sIntegralSubring K S →+* SAdeleRing K S where
  toFun a := (a.1.1, fun v : S ↦ a.1.2 v.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem ofSIntegralSubring_fst (a : sIntegralSubring K S) :
    (ofSIntegralSubring K S a).1 = a.1.1 := by
  rw [ofSIntegralSubring]
  rfl

@[simp]
theorem ofSIntegralSubring_snd (a : sIntegralSubring K S) (v : S) :
    (ofSIntegralSubring K S a).2 v = a.1.2 v.1 := by
  rw [ofSIntegralSubring]
  rfl

/-- The ring equivalence splitting the `S`-integral adeles into `SAdeleRing K S` and the product of
local integer rings outside `S`. -/
noncomputable def sIntegralSubringRingEquiv :
    sIntegralSubring K S ≃+*
      SAdeleRing K S ×
        ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) → v.1.adicCompletionIntegers K) := by
  classical
  exact
    { toFun := fun a ↦
        (ofSIntegralSubring K S a,
          fun v ↦ ⟨a.1.2 v.1,
            FiniteAdeleRing.mem_sIntegralAdeles.mp (mem_sIntegralSubring_iff.mp a.2) v.1 v.2⟩)
      invFun := fun p ↦
        ⟨(p.1.1,
          ⟨fun v ↦ if hv : v ∈ S then p.1.2 ⟨v, hv⟩ else (p.2 ⟨v, hv⟩).1,
            Filter.eventually_cofinite.mpr <| S.finite_toSet.subset fun v hv ↦ by
              by_contra hvS
              have hvS' : v ∉ S := hvS
              have hmem : (if hv' : v ∈ S then p.1.2 ⟨v, hv'⟩ else (p.2 ⟨v, hv'⟩).1) ∈
                  v.adicCompletionIntegers K := by
                rw [dite_eq_right hvS']
                exact (p.2 ⟨v, hvS'⟩).2
              exact hv hmem⟩),
          mem_sIntegralSubring_iff.mpr <| FiniteAdeleRing.mem_sIntegralAdeles.mpr fun v hv ↦ by
            have hv' : v ∉ S := hv
            change (if h : v ∈ S then p.1.2 ⟨v, h⟩ else (p.2 ⟨v, h⟩).1) ∈
              v.adicCompletionIntegers K
            rw [dite_eq_right hv']
            exact (p.2 ⟨v, hv'⟩).2⟩
      left_inv := fun a ↦ by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        apply RestrictedProduct.ext
        intro v
        by_cases hv : v ∈ S
        · change (if h : v ∈ S then (ofSIntegralSubring K S a).2 ⟨v, h⟩ else _) = a.1.2 v
          rw [dite_eq_left hv, ofSIntegralSubring_snd]
        · change (if h : v ∈ S then _ else a.1.2 v) = a.1.2 v
          rw [dite_eq_right hv]
      right_inv := fun p ↦ by
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · funext v
          change (if h : v.1 ∈ S then p.1.2 ⟨v.1, h⟩ else _) = p.1.2 v
          rw [dite_eq_left v.2]
        · funext v
          apply Subtype.ext
          change (if h : v.1 ∈ S then _ else (p.2 ⟨v.1, h⟩).1) = (p.2 v).1
          rw [dite_eq_right v.2]
      map_mul' := fun a b ↦ by
        refine Prod.ext (map_mul (ofSIntegralSubring K S) a b) ?_
        funext v
        rfl
      map_add' := fun a b ↦ by
        refine Prod.ext (map_add (ofSIntegralSubring K S) a b) ?_
        funext v
        rfl }

@[simp]
theorem sIntegralSubringRingEquiv_fst (a : sIntegralSubring K S) :
    (sIntegralSubringRingEquiv K S a).1 = ofSIntegralSubring K S a := by
  rw [sIntegralSubringRingEquiv]
  rfl

@[simp]
theorem sIntegralSubringRingEquiv_snd (a : sIntegralSubring K S)
    (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) :
    ((sIntegralSubringRingEquiv K S a).2 v : v.1.adicCompletion K) = a.1.2 v.1 := by
  rw [sIntegralSubringRingEquiv]
  rfl

@[simp]
theorem sIntegralSubringRingEquiv_symm_fst
    (p : SAdeleRing K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) → v.1.adicCompletionIntegers K)) :
    ((sIntegralSubringRingEquiv K S).symm p).1.1 = p.1.1 := by
  have h := congrArg (fun q ↦ q.1.1) ((sIntegralSubringRingEquiv K S).apply_symm_apply p)
  simpa only [sIntegralSubringRingEquiv_fst, ofSIntegralSubring_fst] using h

@[simp]
theorem sIntegralSubringRingEquiv_symm_snd_of_mem
    (p : SAdeleRing K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) → v.1.adicCompletionIntegers K))
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    ((sIntegralSubringRingEquiv K S).symm p).1.2 v = p.1.2 ⟨v, hv⟩ := by
  have h := congrArg (fun q ↦ q.1.2 ⟨v, hv⟩) ((sIntegralSubringRingEquiv K S).apply_symm_apply p)
  simpa only [sIntegralSubringRingEquiv_fst, ofSIntegralSubring_snd] using h

@[simp]
theorem sIntegralSubringRingEquiv_symm_snd_of_not_mem
    (p : SAdeleRing K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) → v.1.adicCompletionIntegers K))
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    ((sIntegralSubringRingEquiv K S).symm p).1.2 v = (p.2 ⟨v, hv⟩).1 := by
  have h := congrArg (fun q ↦ (q.2 ⟨v, hv⟩ : v.adicCompletion K))
    ((sIntegralSubringRingEquiv K S).apply_symm_apply p)
  simpa only [sIntegralSubringRingEquiv_snd] using h

/-- The ring equivalence `sIntegralSubringRingEquiv K S` is also a homeomorphism, giving the
topological ring splitting `A_{K, S} × ∏_{v ∉ S} 𝒪_{K_v}`. -/
noncomputable def sIntegralSubringHomeomorph :
    sIntegralSubring K S ≃ₜ
      SAdeleRing K S ×
        ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) → v.1.adicCompletionIntegers K) where
  toEquiv := (sIntegralSubringRingEquiv K S).toEquiv
  continuous_toFun := by
    have hfin_cont : Continuous (fun a : sIntegralSubring K S ↦ ⇑(a.1.2 : 𝔸ᶠ[K])) :=
      (FiniteAdeleRing.isEmbedding_coe_sIntegralAdeles (R := 𝓞 K) (K := K)
        S.finite_toSet).continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun a ↦
          mem_sIntegralSubring_iff.mp a.2)
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.prodMk ?_ ?_
      · exact (continuous_fst.comp continuous_subtype_val).congr fun a ↦ by
          change a.1.1 = (sIntegralSubringRingEquiv K S a).1.1
          rw [sIntegralSubringRingEquiv_fst, ofSIntegralSubring_fst]
      · refine continuous_pi fun v ↦ ?_
        exact ((continuous_apply v.1).comp hfin_cont).congr fun a ↦ by
          change a.1.2 v.1 = (sIntegralSubringRingEquiv K S a).1.2 v
          rw [sIntegralSubringRingEquiv_fst, ofSIntegralSubring_snd]
    · refine continuous_pi fun v ↦ continuous_induced_rng.mpr ?_
      exact ((continuous_apply v.1).comp hfin_cont).congr fun a ↦ by
        change a.1.2 v.1 = ((sIntegralSubringRingEquiv K S a).2 v : v.1.adicCompletion K)
        rw [sIntegralSubringRingEquiv_snd]
  continuous_invFun := by
    have h1 : IsEmbedding (fun a : sIntegralSubring K S ↦
        (a.1.1, (⟨a.1.2, mem_sIntegralSubring_iff.mp a.2⟩ :
          FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _)))) := by
      have hcont : Continuous (fun a : sIntegralSubring K S ↦
          (a.1.1, (⟨a.1.2, mem_sIntegralSubring_iff.mp a.2⟩ :
            FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _)))) :=
        Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun a ↦
            mem_sIntegralSubring_iff.mp a.2)
      have houter : Continuous (fun p : InfiniteAdeleRing K ×
            FiniteAdeleRing.sIntegralAdeles (𝓞 K) K (S : Set _) ↦
            ((p.1, (p.2 : 𝔸ᶠ[K])) : 𝔸[K])) :=
        continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
      exact IsEmbedding.of_comp hcont houter IsEmbedding.subtypeVal
    have hsub : IsEmbedding (fun a : sIntegralSubring K S ↦
        (a.1.1, ⇑(a.1.2 : 𝔸ᶠ[K]))) :=
      (IsEmbedding.id.prodMap
        (FiniteAdeleRing.isEmbedding_coe_sIntegralAdeles (R := 𝓞 K) (K := K)
          S.finite_toSet)).comp h1
    rw [hsub.continuous_iff]
    let P := SAdeleRing K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) → v.1.adicCompletionIntegers K)
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_fst : Continuous (Prod.fst : SAdeleRing K S → _)).comp
        (continuous_fst : Continuous (Prod.fst : P → _))).congr fun p ↦
        (sIntegralSubringRingEquiv_symm_fst K S p).symm
    · refine continuous_pi fun v ↦ ?_
      by_cases hv : v ∈ S
      · exact ((continuous_apply (⟨v, hv⟩ : S)).comp
          ((continuous_snd : Continuous (Prod.snd : SAdeleRing K S → _)).comp
            (continuous_fst : Continuous (Prod.fst : P → _)))).congr fun p ↦
          (sIntegralSubringRingEquiv_symm_snd_of_mem K S p hv).symm
      · exact (continuous_subtype_val.comp
          ((continuous_apply (⟨v, hv⟩ : {w : HeightOneSpectrum (𝓞 K) // w ∉ S})).comp
            (continuous_snd : Continuous (Prod.snd : P → _)))).congr fun p ↦
          (sIntegralSubringRingEquiv_symm_snd_of_not_mem K S p hv).symm

@[simp]
theorem sIntegralSubringHomeomorph_apply (a : sIntegralSubring K S) :
    sIntegralSubringHomeomorph K S a = sIntegralSubringRingEquiv K S a := by
  rw [sIntegralSubringHomeomorph]
  rfl

@[simp]
theorem sIntegralSubringHomeomorph_symm_apply
    (p : SAdeleRing K S ×
      ((v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) → v.1.adicCompletionIntegers K)) :
    (sIntegralSubringHomeomorph K S).symm p = (sIntegralSubringRingEquiv K S).symm p := by
  rw [sIntegralSubringHomeomorph]
  rfl

/-- The projection `ofSIntegralSubring K S` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofSIntegralSubring : Continuous (ofSIntegralSubring K S) :=
  (continuous_fst.comp (sIntegralSubringHomeomorph K S).continuous).congr fun a ↦ by
    simp only [Function.comp_apply, sIntegralSubringHomeomorph_apply,
      sIntegralSubringRingEquiv_fst]

/-- The projection `ofSIntegralSubring K S` is surjective. -/
theorem ofSIntegralSubring_surjective : Function.Surjective (ofSIntegralSubring K S) := fun a ↦
  ⟨(sIntegralSubringRingEquiv K S).symm (a, 0), by
    simpa only [sIntegralSubringRingEquiv_fst] using
      congrArg Prod.fst ((sIntegralSubringRingEquiv K S).apply_symm_apply (a, 0))⟩

/-- The projection `ofSIntegralSubring K S` is an open map. -/
theorem isOpenMap_ofSIntegralSubring : IsOpenMap (ofSIntegralSubring K S) := by
  have heq : ⇑(ofSIntegralSubring K S) = Prod.fst ∘ ⇑(sIntegralSubringHomeomorph K S) := by
    funext a
    simp only [Function.comp_apply, sIntegralSubringHomeomorph_apply,
      sIntegralSubringRingEquiv_fst]
  rw [heq]
  exact isOpenMap_fst.comp (sIntegralSubringHomeomorph K S).isOpenMap

/-- The diagonal embedding of the `S`-integers into `sIntegralSubring K S`. -/
noncomputable def sIntegerToSIntegralSubring :
    ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) →+* sIntegralSubring K S where
  toFun x := ⟨algebraMap K 𝔸[K] (x : K), by
    rw [mem_sIntegralSubring_iff, AdeleRing.algebraMap_snd_def,
      FiniteAdeleRing.algebraMap_mem_sIntegralAdeles_iff]
    exact x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp]
theorem coe_sIntegerToSIntegralSubring (x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    (sIntegerToSIntegralSubring K S x : 𝔸[K]) = algebraMap K 𝔸[K] (x : K) := by
  rw [sIntegerToSIntegralSubring]
  rfl

@[simp]
theorem ofSIntegralSubring_sIntegerToSIntegralSubring
    (x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    ofSIntegralSubring K S (sIntegerToSIntegralSubring K S x) = sIntegerEmbedding K S x := by
  refine Prod.ext ?_ ?_
  · rw [ofSIntegralSubring_fst, coe_sIntegerToSIntegralSubring, AdeleRing.algebraMap_fst_def,
      sIntegerEmbedding_fst]
  · funext v
    rw [ofSIntegralSubring_snd, coe_sIntegerToSIntegralSubring, AdeleRing.algebraMap_snd_def,
      FiniteAdeleRing.algebraMap_apply, sIntegerEmbedding_snd,
      HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply]

/-- The diagonal copy of the `S`-integers inside `sIntegralSubring K S`. -/
noncomputable def sIntegralSIntegerSubgroup : AddSubgroup (sIntegralSubring K S) :=
  (sIntegerToSIntegralSubring K S).toAddMonoidHom.range

variable {K S} in
@[simp]
theorem mem_sIntegralSIntegerSubgroup_iff {a : sIntegralSubring K S} :
    a ∈ sIntegralSIntegerSubgroup K S ↔
      ∃ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
        sIntegerToSIntegralSubring K S x = a := by
  rw [sIntegralSIntegerSubgroup]
  exact Iff.rfl

/-- The `S`-integers in `sIntegralSubring K S` are the pullback of the principal adeles along
the inclusion `sIntegralSubring K S ↪ 𝔸[K]`. -/
theorem sIntegralSIntegerSubgroup_eq_comap :
    sIntegralSIntegerSubgroup K S =
      (AdeleRing.principalSubgroup (𝓞 K) K).comap
        (sIntegralSubring K S).subtype.toAddMonoidHom := by
  ext a
  rw [mem_sIntegralSIntegerSubgroup_iff, AddSubgroup.mem_comap]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x : K), (coe_sIntegerToSIntegralSubring K S x).symm⟩
  · rintro ⟨x, hx⟩
    have hx' : algebraMap K 𝔸[K] x = (a : 𝔸[K]) := hx
    have hxS : x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K := by
      rw [← FiniteAdeleRing.algebraMap_mem_sIntegralAdeles_iff (R := 𝓞 K),
        ← AdeleRing.algebraMap_snd_def, congrArg Prod.snd hx']
      exact mem_sIntegralSubring_iff.mp a.2
    refine ⟨⟨x, hxS⟩, Subtype.ext ?_⟩
    rw [coe_sIntegerToSIntegralSubring]
    exact hx'

end SIntegralSubring

/-! ### Discreteness, closedness, and strict topological exactness -/

section Discreteness

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The diagonal copy of `𝒪_{K, S}` in `SAdeleRing K S` is discrete. -/
instance discreteTopology_sIntegerSubgroup :
    DiscreteTopology (sIntegerSubgroup K S) := by
  let U : Set (SAdeleRing K S) :=
    (⋂ w : InfinitePlace K, {a : SAdeleRing K S | ‖a.1 w‖ < 1}) ∩
      (⋂ v : S, {a : SAdeleRing K S | a.2 v ∈ v.1.adicCompletionIntegers K})
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_iInter_of_finite fun w ↦ isOpen_lt
        (continuous_norm.comp ((continuous_apply w).comp continuous_fst)) continuous_const
    · exact isOpen_iInter_of_finite fun v ↦
        (Valued.isOpen_valuationSubring (v.1.adicCompletion K)).preimage
          ((continuous_apply v).comp continuous_snd)
  rw [discreteTopology_iff_isOpen_singleton_zero]
  convert hU.preimage continuous_subtype_val
  ext ⟨a, ha⟩
  obtain ⟨x, rfl⟩ := mem_sIntegerSubgroup_iff.mp ha
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq, U]
  constructor
  · intro h
    obtain rfl : x = 0 := (sIntegerEmbedding_injective K S) <| by
      have hval : sIntegerEmbedding K S x = 0 := congrArg Subtype.val h
      rw [hval, map_zero]
    refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
    · rw [sIntegerEmbedding_fst, ZeroMemClass.coe_zero, map_zero]
      change ‖(0 : w.Completion)‖ < 1
      simp
    · rw [sIntegerEmbedding_snd, ZeroMemClass.coe_zero, map_zero]
      exact zero_mem _
  · rintro ⟨hinf, hfinS⟩
    have hfin : (algebraMap K 𝔸[K] (x : K)).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
      rw [FiniteAdeleRing.mem_integralAdeles]
      intro v
      rw [AdeleRing.algebraMap_snd_def, FiniteAdeleRing.algebraMap_apply]
      by_cases hv : v ∈ S
      · have h := hfinS ⟨v, hv⟩
        rw [sIntegerEmbedding_snd, HeightOneSpectrum.algebraMap_adicCompletion,
          Function.comp_apply, Algebra.algebraMap_self_apply] at h
        exact h
      · rw [mem_adicCompletionIntegers, valuedAdicCompletion_eq_valuation']
        exact x.2 v hv
    have hinf' : ∀ w : InfinitePlace K, ‖(algebraMap K 𝔸[K] (x : K)).1 w‖ < 1 := fun w ↦ by
      rw [AdeleRing.algebraMap_fst_def]
      simpa only [sIntegerEmbedding_fst] using hinf w
    have hx0 : (x : K) = 0 :=
      TauCeti.GlobalNumberFields.eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles hinf' hfin
    apply Subtype.ext
    change sIntegerEmbedding K S x = 0
    rw [sIntegerEmbedding_apply, hx0, map_zero]

/-- The diagonal copy of `𝒪_{K, S}` in `SAdeleRing K S` is closed. -/
theorem isClosed_sIntegerSubgroup :
    IsClosed (sIntegerSubgroup K S : Set (SAdeleRing K S)) :=
  AddSubgroup.isClosed_of_discreteTopology

/-- With the discrete topology on `𝒪_{K, S}`, the diagonal embedding `𝒪_{K, S} → SAdeleRing K S`
is a closed embedding (hence a strict, closed, injective continuous homomorphism). -/
theorem isClosedEmbedding_sIntegerEmbedding
    [TopologicalSpace (Set.integer (SetLike.coe S) K)]
    [DiscreteTopology (Set.integer (SetLike.coe S) K)] :
    IsClosedEmbedding (sIntegerEmbedding K S) := by
  have hrange : Set.range (sIntegerEmbedding K S) =
      (sIntegerSubgroup K S : Set (SAdeleRing K S)) := by
    ext a
    simp only [Set.mem_range, SetLike.mem_coe, mem_sIntegerSubgroup_iff]
  refine ⟨⟨?_, sIntegerEmbedding_injective K S⟩, hrange ▸ isClosed_sIntegerSubgroup K S⟩
  rw [isInducing_iff]
  refine eq_of_le_of_ge ?_ ?_
  · rw [DiscreteTopology.eq_bot (α := Set.integer (SetLike.coe S) K)]
    exact bot_le
  · rw [DiscreteTopology.eq_bot (α := Set.integer (SetLike.coe S) K)]
    intro s _
    have hs_sub : IsOpen ((Subtype.val : sIntegerSubgroup K S → SAdeleRing K S) ⁻¹'
        (sIntegerEmbedding K S '' s)) := isOpen_discrete _
    rw [isOpen_induced_iff] at hs_sub
    obtain ⟨U, hU, hUs⟩ := hs_sub
    refine ⟨U, hU, ?_⟩
    ext x
    constructor
    · intro hx
      have hmem : (⟨sIntegerEmbedding K S x, mem_sIntegerSubgroup_iff.mpr ⟨x, rfl⟩⟩ :
            sIntegerSubgroup K S) ∈
          (Subtype.val ⁻¹' (sIntegerEmbedding K S '' s)) := by
        rw [← hUs]
        exact hx
      obtain ⟨y, hy, hxy⟩ := hmem
      exact (sIntegerEmbedding_injective K S hxy) ▸ hy
    · intro hx
      have hmem : (⟨sIntegerEmbedding K S x, mem_sIntegerSubgroup_iff.mpr ⟨x, rfl⟩⟩ :
            sIntegerSubgroup K S) ∈ (Subtype.val ⁻¹' U) := by
        rw [hUs]
        exact ⟨x, hx, rfl⟩
      exact hmem

/-- With the discrete topology on `𝒪_{K, S}`, `sIntegerEmbedding K S` is a strict map. -/
theorem isStrictMap_sIntegerEmbedding
    [TopologicalSpace (Set.integer (SetLike.coe S) K)]
    [DiscreteTopology (Set.integer (SetLike.coe S) K)] :
    IsStrictMap (sIntegerEmbedding K S) :=
  (isClosedEmbedding_sIntegerEmbedding K S).isEmbedding.isStrictMap

/-- With the discrete topology on `𝒪_{K, S}`, `sIntegerEmbedding K S` is a closed map. -/
theorem isClosedMap_sIntegerEmbedding
    [TopologicalSpace (Set.integer (SetLike.coe S) K)]
    [DiscreteTopology (Set.integer (SetLike.coe S) K)] :
    IsClosedMap (sIntegerEmbedding K S) :=
  (isClosedEmbedding_sIntegerEmbedding K S).isClosedMap

/-- Exactness of `0 → 𝒪_{K, S} → A_{K, S} → A_{K, S} / 𝒪_{K, S} → 0`: the kernel of the quotient
projection equals the range of `sIntegerEmbedding K S`. -/
theorem exact_sIntegerEmbedding_mk' :
    (QuotientAddGroup.mk' (sIntegerSubgroup K S)).ker =
      (sIntegerEmbedding K S).toAddMonoidHom.range := by
  rw [QuotientAddGroup.ker_mk', sIntegerSubgroup]

/-- The quotient projection `A_{K, S} → A_{K, S} / 𝒪_{K, S}` is an open quotient map. -/
theorem isOpenQuotientMap_mk' :
    IsOpenQuotientMap (QuotientAddGroup.mk' (sIntegerSubgroup K S)) :=
  QuotientAddGroup.isOpenQuotientMap_mk

end Discreteness

/-! ### Hausdorffness, isomorphism with `𝔸[K] / K`, compactness, and properness -/

section ClassGroup

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The `S`-adele class group `A_{K, S} / 𝒪_{K, S}` is regular (and in particular Hausdorff). -/
instance t3Space_sAdeleClassGroup : T3Space (SAdeleClassGroup K S) :=
  let _ : IsClosed (sIntegerSubgroup K S : Set (SAdeleRing K S)) :=
    isClosed_sIntegerSubgroup K S
  inferInstance

/-- The canonical isomorphism of topological additive groups
`(A_{K, S} × ∏_{v ∉ S} 𝒪_{K_v}) / 𝒪_{K, S} ≃ₜ+ 𝔸[K] / K` induced by the open inclusion of
`sIntegralSubring K S` into `𝔸[K]` and strong approximation. -/
noncomputable def sIntegralQuotientEquivAdeleClass :
    (sIntegralSubring K S ⧸ sIntegralSIntegerSubgroup K S) ≃ₜ+
      (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := by
  let f : sIntegralSubring K S →+ (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :=
    (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 K) K)).comp
      (sIntegralSubring K S).subtype.toAddMonoidHom
  have hf_cont : Continuous f :=
    continuous_quot_mk.comp continuous_subtype_val
  have hf_open : IsOpenMap f :=
    QuotientAddGroup.isOpenMap_coe.comp (isOpen_sIntegralSubring K S).isOpenMap_subtype_val
  have hf_strict : IsStrictMap f := hf_open.isStrictMap hf_cont
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (AdeleRing.principalSubgroup (𝓞 K) K) q
    obtain ⟨x, hx⟩ :=
      FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers a.2
    have hmem : a - algebraMap K 𝔸[K] x ∈ sIntegralSubring K S := by
      rw [mem_sIntegralSubring_iff, FiniteAdeleRing.mem_sIntegralAdeles]
      intro v _
      change a.2 v - algebraMap K (v.adicCompletion K) x ∈ v.adicCompletionIntegers K
      exact hx v
    refine ⟨⟨a - algebraMap K 𝔸[K] x, hmem⟩, ?_⟩
    change QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 K) K)
      (a - algebraMap K 𝔸[K] x) = QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 K) K) a
    have hmem_princ : algebraMap K 𝔸[K] x ∈ AdeleRing.principalSubgroup (𝓞 K) K :=
      RingHom.mem_range.mpr ⟨x, rfl⟩
    rw [map_sub]
    simp only [QuotientAddGroup.mk'_apply]
    rw [(QuotientAddGroup.eq_zero_iff (algebraMap K 𝔸[K] x)).mpr hmem_princ, sub_zero]
  have hker : sIntegralSIntegerSubgroup K S = f.ker := by
    rw [sIntegralSIntegerSubgroup_eq_comap, ← AddMonoidHom.comap_ker, QuotientAddGroup.ker_mk']
  exact (AddSubgroup.quotientContinuousAddEquivOfEq hker).trans
    (ContinuousAddEquiv.quotientKerEquivOfSurjective f hf_strict hf_surj)

@[simp]
theorem sIntegralQuotientEquivAdeleClass_mk (a : sIntegralSubring K S) :
    sIntegralQuotientEquivAdeleClass K S
        (a : sIntegralSubring K S ⧸ sIntegralSIntegerSubgroup K S) =
      ((a : 𝔸[K]) : 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := by
  simp only [sIntegralQuotientEquivAdeleClass, ContinuousAddEquiv.trans_apply,
    AddSubgroup.quotientContinuousAddEquivOfEq_mk]
  exact ContinuousAddEquiv.quotientKerEquivOfSurjective_apply_mk _ _ _ a

@[simp]
theorem sIntegralQuotientEquivAdeleClass_symm_mk (a : sIntegralSubring K S) :
    (sIntegralQuotientEquivAdeleClass K S).symm
        ((a : 𝔸[K]) : 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) =
      (a : sIntegralSubring K S ⧸ sIntegralSIntegerSubgroup K S) := by
  rw [← sIntegralQuotientEquivAdeleClass_mk K S a, ContinuousAddEquiv.symm_apply_apply]

/-- The quotient of the `S`-integral adeles by the `S`-integers is compact. -/
noncomputable instance compactSpace_sIntegralQuotient :
    CompactSpace (sIntegralSubring K S ⧸ sIntegralSIntegerSubgroup K S) :=
  (sIntegralQuotientEquivAdeleClass K S).symm.toHomeomorph.compactSpace

/-- The continuous additive homomorphism
`(A_{K, S} × ∏_{v ∉ S} 𝒪_{K_v}) / 𝒪_{K, S} →ₜ+ SAdeleClassGroup K S` induced by the projection
`ofSIntegralSubring K S`. -/
noncomputable def sIntegralQuotientToSAdeleClass :
    (sIntegralSubring K S ⧸ sIntegralSIntegerSubgroup K S) →ₜ+ SAdeleClassGroup K S := by
  let g : sIntegralSubring K S →+ SAdeleClassGroup K S :=
    (QuotientAddGroup.mk' (sIntegerSubgroup K S)).comp (ofSIntegralSubring K S).toAddMonoidHom
  have hg_cont : Continuous g :=
    continuous_quot_mk.comp (continuous_ofSIntegralSubring K S)
  have hle : sIntegralSIntegerSubgroup K S ≤ g.ker := by
    intro a ha
    obtain ⟨x, rfl⟩ := mem_sIntegralSIntegerSubgroup_iff.mp ha
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk' (sIntegerSubgroup K S)
      (ofSIntegralSubring K S (sIntegerToSIntegralSubring K S x)) = 0
    rw [ofSIntegralSubring_sIntegerToSIntegralSubring, QuotientAddGroup.mk'_apply]
    exact (QuotientAddGroup.eq_zero_iff (sIntegerEmbedding K S x)).mpr
      (mem_sIntegerSubgroup_iff.mpr ⟨x, rfl⟩)
  exact
    { toAddMonoidHom := QuotientAddGroup.lift (sIntegralSIntegerSubgroup K S) g hle
      continuous_toFun :=
        (QuotientAddGroup.isQuotientMap_mk (sIntegralSIntegerSubgroup K S)).continuous_iff.mpr
          hg_cont }

@[simp]
theorem sIntegralQuotientToSAdeleClass_mk (a : sIntegralSubring K S) :
    sIntegralQuotientToSAdeleClass K S (a : sIntegralSubring K S ⧸ sIntegralSIntegerSubgroup K S) =
      (ofSIntegralSubring K S a : SAdeleClassGroup K S) := by
  rw [sIntegralQuotientToSAdeleClass]
  rfl

/-- The projection `(A_{K, S} × ∏_{v ∉ S} 𝒪_{K_v}) / 𝒪_{K, S} →ₜ+ SAdeleClassGroup K S` is
surjective. -/
theorem sIntegralQuotientToSAdeleClass_surjective :
    Function.Surjective (sIntegralQuotientToSAdeleClass K S) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (sIntegerSubgroup K S) q
  obtain ⟨b, rfl⟩ := ofSIntegralSubring_surjective K S a
  exact ⟨b, sIntegralQuotientToSAdeleClass_mk K S b⟩

/-- The `S`-adele class group `A_{K, S} / 𝒪_{K, S}` is compact. -/
noncomputable instance compactSpace_sAdeleClassGroup :
    CompactSpace (SAdeleClassGroup K S) := by
  refine ⟨?_⟩
  rw [← Set.range_eq_univ.mpr (sIntegralQuotientToSAdeleClass_surjective K S)]
  exact isCompact_range (sIntegralQuotientToSAdeleClass K S).continuous

/-- The continuous quotient map `sIntegralQuotientToSAdeleClass K S` is a proper map. -/
theorem isProperMap_sIntegralQuotientToSAdeleClass :
    IsProperMap (sIntegralQuotientToSAdeleClass K S) :=
  (sIntegralQuotientToSAdeleClass K S).continuous.isProperMap

/-- The continuous quotient map `sIntegralQuotientToSAdeleClass K S` is an open quotient map. -/
theorem isOpenQuotientMap_sIntegralQuotientToSAdeleClass :
    IsOpenQuotientMap (sIntegralQuotientToSAdeleClass K S) := by
  have hcomp :
      ⇑(sIntegralQuotientToSAdeleClass K S) ∘
        QuotientAddGroup.mk' (sIntegralSIntegerSubgroup K S) =
      QuotientAddGroup.mk' (sIntegerSubgroup K S) ∘ ⇑(ofSIntegralSubring K S) := by
    funext a
    exact sIntegralQuotientToSAdeleClass_mk K S a
  have hopen_comp :
      IsOpenMap (QuotientAddGroup.mk' (sIntegerSubgroup K S) ∘ ⇑(ofSIntegralSubring K S)) :=
    QuotientAddGroup.isOpenMap_coe.comp (isOpenMap_ofSIntegralSubring K S)
  have hopen : IsOpenMap (sIntegralQuotientToSAdeleClass K S) := by
    intro U hU
    have hpre : IsOpen ((QuotientAddGroup.mk' (sIntegralSIntegerSubgroup K S)) ⁻¹' U) :=
      hU.preimage continuous_quot_mk
    have himg :
        ⇑(sIntegralQuotientToSAdeleClass K S) '' U =
        (QuotientAddGroup.mk' (sIntegerSubgroup K S) ∘ ⇑(ofSIntegralSubring K S)) ''
          ((QuotientAddGroup.mk' (sIntegralSIntegerSubgroup K S)) ⁻¹' U) := by
      rw [← hcomp, Set.image_comp,
        Set.image_preimage_eq U (QuotientAddGroup.mk'_surjective _)]
    rw [himg]
    exact hopen_comp _ hpre
  exact ⟨sIntegralQuotientToSAdeleClass_surjective K S,
    (sIntegralQuotientToSAdeleClass K S).continuous, hopen⟩

/-- The canonical proper open quotient homomorphism `𝔸[K] / K →ₜ+ SAdeleClassGroup K S`. -/
noncomputable def adeleClassToSAdeleClass :
    (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) →ₜ+ SAdeleClassGroup K S :=
  (sIntegralQuotientToSAdeleClass K S).comp
    (ContinuousAddMonoidHom.toContinuousAddMonoidHom (sIntegralQuotientEquivAdeleClass K S).symm)

@[simp]
theorem adeleClassToSAdeleClass_mk_sIntegral (a : sIntegralSubring K S) :
    adeleClassToSAdeleClass K S ((a : 𝔸[K]) : 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) =
      (ofSIntegralSubring K S a : SAdeleClassGroup K S) := by
  rw [adeleClassToSAdeleClass]
  change sIntegralQuotientToSAdeleClass K S
    ((sIntegralQuotientEquivAdeleClass K S).symm
      ((a : 𝔸[K]) : 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K)) = _
  rw [sIntegralQuotientEquivAdeleClass_symm_mk, sIntegralQuotientToSAdeleClass_mk]

/-- The map `adeleClassToSAdeleClass K S` is surjective. -/
theorem adeleClassToSAdeleClass_surjective :
    Function.Surjective (adeleClassToSAdeleClass K S) :=
  (sIntegralQuotientToSAdeleClass_surjective K S).comp
    (sIntegralQuotientEquivAdeleClass K S).symm.surjective

/-- The map `adeleClassToSAdeleClass K S` is a proper map. -/
theorem isProperMap_adeleClassToSAdeleClass :
    IsProperMap (adeleClassToSAdeleClass K S) :=
  (adeleClassToSAdeleClass K S).continuous.isProperMap

/-- The map `adeleClassToSAdeleClass K S` is an open quotient map. -/
theorem isOpenQuotientMap_adeleClassToSAdeleClass :
    IsOpenQuotientMap (adeleClassToSAdeleClass K S) :=
  (isOpenQuotientMap_sIntegralQuotientToSAdeleClass K S).comp
    (sIntegralQuotientEquivAdeleClass K S).symm.toHomeomorph.isOpenQuotientMap

end ClassGroup

/-! ### Vector-space structure, divisibility, and the torsion obstruction -/

section VectorSpaceAndDivisibility

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The principal subgroup of `𝔸[K]` as a `K`-submodule of `𝔸[K]`. -/
noncomputable def principalSubmodule : Submodule K 𝔸[K] :=
  (Algebra.linearMap K 𝔸[K]).range

/-- The underlying additive subgroup of `principalSubmodule K` is `AdeleRing.principalSubgroup`. -/
theorem principalSubmodule_toAddSubgroup :
    (principalSubmodule K).toAddSubgroup = AdeleRing.principalSubgroup (𝓞 K) K := by
  rw [principalSubmodule]
  rfl

/-- The additive adele class group `𝔸[K] / K` carries a canonical `K`-vector space structure. -/
@[instance_reducible]
noncomputable def adeleClassGroupModuleK :
    Module K (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :=
  inferInstanceAs <| Module K (𝔸[K] ⧸ principalSubmodule K)

/-- The additive adele class group `𝔸[K] / K` carries a canonical `ℚ`-vector space structure. -/
@[instance_reducible]
noncomputable def adeleClassGroupModuleRat :
    Module ℚ (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :=
  let _ : Module K (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := adeleClassGroupModuleK K
  Module.compHom (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) (algebraMap ℚ K)

/-- The quotient `(A_{K, S} × ∏_{v ∉ S} 𝒪_{K_v}) / 𝒪_{K, S}` inherits a `K`-vector space structure
from `𝔸[K] / K` via `sIntegralQuotientEquivAdeleClass K S`. -/
@[instance_reducible]
noncomputable def sIntegralQuotientModuleK :
    Module K (sIntegralSubring K S ⧸ sIntegralSIntegerSubgroup K S) :=
  let _ : Module K (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := adeleClassGroupModuleK K
  (sIntegralQuotientEquivAdeleClass K S).toAddEquiv.module K

/-- The quotient `(A_{K, S} × ∏_{v ∉ S} 𝒪_{K_v}) / 𝒪_{K, S}` inherits a `ℚ`-vector space structure
from `𝔸[K] / K` via `sIntegralQuotientEquivAdeleClass K S`. -/
@[instance_reducible]
noncomputable def sIntegralQuotientModuleRat :
    Module ℚ (sIntegralSubring K S ⧸ sIntegralSIntegerSubgroup K S) :=
  let _ : Module ℚ (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := adeleClassGroupModuleRat K
  (sIntegralQuotientEquivAdeleClass K S).toAddEquiv.module ℚ

/-- The `S`-adele class group `A_{K, S} / 𝒪_{K, S}` is `ℤ`-divisible, as a quotient of the
`ℚ`-vector space `𝔸[K] / K`. -/
noncomputable instance instDivisibleBySAdeleClassGroup :
    DivisibleBy (SAdeleClassGroup K S) ℤ := by
  let _ : Module ℚ (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := adeleClassGroupModuleRat K
  have hdiv : DivisibleBy (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) ℤ :=
    divisibleByOfSMulRightSurj _ _ fun {n} hn x ↦ by
      refine ⟨(n : ℚ)⁻¹ • x, ?_⟩
      dsimp only
      rw [← Int.cast_smul_eq_zsmul ℚ n, smul_smul,
        mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]
  exact (adeleClassToSAdeleClass_surjective K S).divisibleBy _ fun a n ↦
    map_zsmul (adeleClassToSAdeleClass K S) n a

/-- Every element of `SAdeleClassGroup K S` is divisible by every nonzero natural number. -/
theorem exists_nsmul_eq_sAdeleClassGroup {n : ℕ} (hn : n ≠ 0) (x : SAdeleClassGroup K S) :
    ∃ y : SAdeleClassGroup K S, n • y = x := by
  refine ⟨DivisibleBy.div x (n : ℤ), ?_⟩
  simpa only [natCast_zsmul] using DivisibleBy.div_cancel x (Int.natCast_ne_zero.mpr hn)

/-- For `K = ℚ` and `S = ∅`, the `S`-adele class group `A_{ℚ, ∅} / ℤ` is not torsion-free: the
class of `1 / 2` has exact order `2`. -/
theorem not_torsionFree_sAdeleClassGroup_rat_empty :
    ∃ x : SAdeleClassGroup ℚ ∅, x ≠ 0 ∧ (2 : ℕ) • x = 0 := by
  let a : SAdeleRing ℚ ∅ :=
    (algebraMap ℚ (InfiniteAdeleRing ℚ) (1 / 2 : ℚ),
      fun v ↦ False.elim (Finset.notMem_empty v.1 v.2))
  refine ⟨(a : SAdeleClassGroup ℚ ∅), ?_, ?_⟩
  · intro h0
    rw [QuotientAddGroup.eq_zero_iff, mem_sIntegerSubgroup_iff] at h0
    obtain ⟨r, hr⟩ := h0
    have hfst : algebraMap ℚ (InfiniteAdeleRing ℚ) (r : ℚ) =
        algebraMap ℚ (InfiniteAdeleRing ℚ) (1 / 2 : ℚ) := by
      simpa only [sIntegerEmbedding_fst] using congrArg Prod.fst hr
    have hr_eq : (r : ℚ) = 1 / 2 := (algebraMap ℚ (InfiniteAdeleRing ℚ)).injective hfst
    have hr_int : (r : ℚ) ∈ (algebraMap (𝓞 ℚ) ℚ).range :=
      HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ (r : ℚ) fun v ↦
        r.2 v (by simp)
    obtain ⟨z, hz⟩ := hr_int
    let n : ℤ := Rat.ringOfIntegersEquiv z
    have hn : (n : ℚ) = 1 / 2 := by
      rw [← hr_eq, ← hz]
      exact Rat.ringOfIntegersEquiv_apply_coe z
    have h2n : (2 : ℤ) * n = 1 := by
      exact_mod_cast (show ((2 * n : ℤ) : ℚ) = 1 by push_cast; linarith)
    omega
  · change QuotientAddGroup.mk' (sIntegerSubgroup ℚ ∅) ((2 : ℕ) • a) = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, mem_sIntegerSubgroup_iff]
    refine ⟨1, ?_⟩
    refine Prod.ext ?_ ?_
    · rw [map_one]
      change (1 : InfiniteAdeleRing ℚ) = (2 : ℕ) • algebraMap ℚ (InfiniteAdeleRing ℚ) (1 / 2 : ℚ)
      rw [← map_nsmul, show (2 : ℕ) • (1 / 2 : ℚ) = 1 by norm_num, map_one]
    · funext v
      exact False.elim (Finset.notMem_empty v.1 v.2)

/-- For `K = ℚ` and `S = ∅`, the `S`-adele class group `A_{ℚ, ∅} / ℤ` admits no `ℚ`-vector space
structure (since it contains a nontrivial `2`-torsion element). -/
theorem isEmpty_module_rat_sAdeleClassGroup_rat_empty :
    IsEmpty (Module ℚ (SAdeleClassGroup ℚ ∅)) := by
  refine ⟨fun hM ↦ ?_⟩
  obtain ⟨x, hx0, h2x⟩ := not_torsionFree_sAdeleClassGroup_rat_empty
  have h2q : (2 : ℚ) • x = 0 := by
    rw [← Nat.cast_ofNat (n := 2), Nat.cast_smul_eq_nsmul]
    exact h2x
  have hx : x = 0 := by
    calc
      x = (1 : ℚ) • x := (one_smul ℚ x).symm
      _ = ((2 : ℚ)⁻¹ * (2 : ℚ)) • x := by norm_num
      _ = (2 : ℚ)⁻¹ • ((2 : ℚ) • x) := mul_smul _ _ _
      _ = (2 : ℚ)⁻¹ • (0 : SAdeleClassGroup ℚ ∅) := by rw [h2q]
      _ = 0 := smul_zero _
  exact hx0 hx

end VectorSpaceAndDivisibility

end SAdeleRing

end NumberField
