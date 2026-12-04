/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker.BernsteinZelevinskyDistributions
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.LinearHaarMeasure
public import PaperLib.RepresentationTheory.PadicGL.Defs
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.PadicGLPrimitives

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# `l`-Group Topology and Unimodularity of Closed Unipotent Subgroups

This module establishes the `l`-group (`ZeroDimensionalSpace`, `NonarchimedeanGroup`,
`SigmaCompactSpace`) foundations for `GL (Fin n) F` over a non-Archimedean local field `F`, the
weighted congruence subgroups `weightedUnipSubgroup F n C M` of `N_n(F)`, and the unimodularity
of every closed subgroup of `N_n(F)` and `N_n(F) × N_n(F)`.

## Main definitions

* `weightedUnipSubgroup`: weighted congruence subgroup `K_{C, M}` of
  `TauCeti.upperUnitriangularGroup (Fin n) F` with `u_{i,j} ∈ ϖ^{C + M (n - (j - i))} 𝒪_F`.

## Main results

* `zeroDimensionalSpace_of_nonarchimedeanGroup`, `nonarchimedeanGroup_gl`, `sigmaCompactSpace_gl`,
  `zeroDimensionalSpace_gl`: `l`-group properties of `GL (Fin n) F` and closed subgroups.
* `isOpen_weightedUnipSubgroup`, `isCompact_weightedUnipSubgroup`,
  `conj_mem_weightedUnipSubgroup_of_bound`: compact open subgroups normalized by conjugation.
* `unimodular_closed_subgroup_upperUnitriangular`,
  `unimodular_closed_subgroup_prod_maxUnipotent`: every closed subgroup of `N_n(F)` or
  `N_n(F) × N_n(F)` is unimodular.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n, F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys **31** (1976), no. 3, 1–68, §1.
* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n, K)` where `K` is a local
  field*, in *Lie Groups and their Representations*, Halsted Press, New York, 1975, 95–118.
-/

public section

open Function Filter MeasureTheory
open scoped Pointwise Topology

namespace PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker

universe u

section LocalFieldGroupAndUnimodular

/-- Identification of `TauCeti.upperUnitriangularGroup` with `AutomorphicForm.maxUnipotentSubgroup`
over any commutative ring. -/
theorem upperUnitriangularGroup_eq_maxUnipotentSubgroup (R : Type*) [CommRing R] (n : ℕ) :
    TauCeti.upperUnitriangularGroup (Fin n) R = AutomorphicForm.maxUnipotentSubgroup R n := by
  ext u
  refine ⟨fun hu ↦ ?_, fun ⟨hu1, hu2, _, _⟩ ↦ ?_⟩
  · have hu_t := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
    have hi_t := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem hu)
    refine ⟨fun i j hij ↦ ?_, fun _ _ hij ↦ hu_t.isUpperTriangular hij,
      fun i j hij ↦ ?_, fun _ _ hij ↦ hi_t.isUpperTriangular hij⟩
    · cases (show i = j from hij)
      exact (hu_t.apply_diag i).trans (Matrix.one_apply_eq i).symm
    · cases (show i = j from hij)
      exact (hi_t.apply_diag i).trans (Matrix.one_apply_eq i).symm
  · rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    exact ⟨fun i j hij ↦ hu2 i j hij, fun i ↦ (hu1 i i rfl).trans (Matrix.one_apply_eq i)⟩

/-- Closedness of `AutomorphicForm.maxUnipotentSubgroup R n` in `GL (Fin n) R`. -/
theorem isClosed_maxUnipotentSubgroup (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (n : ℕ) :
    IsClosed (AutomorphicForm.maxUnipotentSubgroup R n : Set (GL (Fin n) R)) := by
  have heq : (AutomorphicForm.maxUnipotentSubgroup R n : Set (GL (Fin n) R)) =
      (⋂ i : Fin n, {u : GL (Fin n) R | u.val i i = 1}) ∩
      (⋂ (i : Fin n) (j : Fin n) (_ : j < i), {u : GL (Fin n) R | u.val i j = 0}) := by
    ext u
    rw [SetLike.mem_coe, ← upperUnitriangularGroup_eq_maxUnipotentSubgroup,
      TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.2, fun i j hij ↦ h.1 hij⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h2 i j hij, h1⟩⟩
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_eq (Units.continuous_val.matrix_elem i i)
    continuous_const).inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ isClosed_eq (Units.continuous_val.matrix_elem i j)
        continuous_const)

/-- A topological space admitting a basis of clopen neighborhoods at every point has small
inductive dimension `< 1` (`ZeroDimensionalSpace`). -/
theorem zeroDimensionalSpace_of_clopen_nhds {X : Type*} [TopologicalSpace X]
    (hbasis : ∀ (x : X) (U : Set X), U ∈ 𝓝 x → ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U) :
    ZeroDimensionalSpace X := by
  let s : Set (Set X) := {V : Set X | IsClopen V}
  have hs_basis : TopologicalSpace.IsTopologicalBasis s :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hV.isOpen)
      fun x U hxU hUo ↦
        let ⟨V, hVc, hxV, hVU⟩ := hbasis x U (hUo.mem_nhds hxU)
        ⟨V, hVc, hxV, hVU⟩
  refine HasSmallInductiveDimensionLT.succ 0 s hs_basis fun V hV ↦ ?_
  have hemp : IsEmpty (frontier V) := by
    rw [hV.frontier_eq]
    exact Set.isEmpty_coe_sort.mpr rfl
  exact HasSmallInductiveDimensionLT.zero

/-- Any subtype of a `ZeroDimensionalSpace` is a `ZeroDimensionalSpace`. -/
theorem zeroDimensionalSpace_subtype {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X]
    (s : Set X) : ZeroDimensionalSpace s := by
  refine zeroDimensionalSpace_of_clopen_nhds fun x U hU ↦ ?_
  rw [nhds_subtype] at hU
  obtain ⟨W, hWx, hWU⟩ := Filter.mem_comap.mp hU
  obtain ⟨V, hVc, hxV, hVW⟩ :=
    (isTopologicalBasis_isClopen (X := X)).mem_nhds_iff.mp hWx
  exact ⟨Subtype.val ⁻¹' V, hVc.preimage continuous_subtype_val, hxV,
    (Set.preimage_mono hVW).trans hWU⟩

/-- Any `T2Space` `NonarchimedeanGroup` is a `ZeroDimensionalSpace`. -/
theorem zeroDimensionalSpace_of_nonarchimedeanGroup {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] : ZeroDimensionalSpace G := by
  refine zeroDimensionalSpace_of_clopen_nhds fun g U hU ↦ ?_
  have h1U : (fun x : G ↦ g * x) ⁻¹' U ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨K, hK⟩ := NonarchimedeanGroup.is_nonarchimedean _ h1U
  refine ⟨g • (K : Set G), ?_, ⟨1, K.one_mem, mul_one g⟩, ?_⟩
  · have hKc : IsClopen (K : Set G) := ⟨K.isClosed, K.isOpen⟩
    exact ⟨hKc.isClosed.smul g, hKc.isOpen.smul g⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact hK hk

/-- Every closed subgroup of a `NonarchimedeanGroup` is a `NonarchimedeanGroup`. -/
theorem nonarchimedeanGroup_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (S : Subgroup G) : NonarchimedeanGroup S :=
  NonarchimedeanGroup.mk fun U hU ↦ by
    rw [nhds_subtype] at hU
    obtain ⟨W, hW1, hWU⟩ := Filter.mem_comap.mp hU
    obtain ⟨K, hKW⟩ := NonarchimedeanGroup.is_nonarchimedean W hW1
    exact ⟨K.comap S.subtype continuous_subtype_val, fun s hs ↦ hWU (hKW hs)⟩

/-- `GL (Fin n) F` over a non-Archimedean local field `F` is a `NonarchimedeanGroup`. -/
theorem nonarchimedeanGroup_gl (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : NonarchimedeanGroup (GL (Fin n) F) :=
  NonarchimedeanGroup.mk fun U hU ↦
    let ⟨H, _, hHU⟩ :=
      (PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.isLocallyProfinite_gl
        F n).2.2.2 U hU
    ⟨H, hHU⟩

/-- `GL (Fin n) F` over a non-Archimedean local field `F` is `σ`-compact. -/
theorem sigmaCompactSpace_gl (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : SigmaCompactSpace (GL (Fin n) F) := by
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instSecondCountableTopologyGL (F := F) n
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

/-- `GL (Fin n) F` over a non-Archimedean local field `F` is a `ZeroDimensionalSpace`. -/
theorem zeroDimensionalSpace_gl (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : ZeroDimensionalSpace (GL (Fin n) F) := by
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := nonarchimedeanGroup_gl F n
  exact zeroDimensionalSpace_of_nonarchimedeanGroup

/-- Product of two `NonarchimedeanGroup`s is a `NonarchimedeanGroup`. -/
theorem nonarchimedeanGroup_prod {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁]
    [NonarchimedeanGroup G₁] [Group G₂] [TopologicalSpace G₂] [NonarchimedeanGroup G₂] :
    NonarchimedeanGroup (G₁ × G₂) :=
  NonarchimedeanGroup.mk fun U hU ↦ by
    rw [nhds_prod_eq] at hU
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.mp hU
    obtain ⟨K₁, hK₁⟩ := NonarchimedeanGroup.is_nonarchimedean U₁ hU₁
    obtain ⟨K₂, hK₂⟩ := NonarchimedeanGroup.is_nonarchimedean U₂ hU₂
    exact ⟨K₁.prod K₂, fun p hp ↦ hU₁₂ (Set.mk_mem_prod (hK₁ hp.1) (hK₂ hp.2))⟩

private lemma valuationBall_antitone {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {m k : ℤ} (hmk : m ≤ k) {x : F}
    (hx : x ∈ TauCeti.valuationBall F k) : x ∈ TauCeti.valuationBall F m := by
  have hx1 : (fun _ : Fin 1 ↦ x) ∈ TauCeti.localLatticeBox F 1 k := by
    rw [TauCeti.mem_localLatticeBox_iff]; intro _; exact hx
  have hx2 := TauCeti.localLatticeBox_antitone (F := F) 1 hmk hx1
  rw [TauCeti.mem_localLatticeBox_iff] at hx2
  exact hx2 0

private lemma sum_mem_valuationBall {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ι : Type*} (s : Finset ι) (k : ℤ) (f : ι → F)
    (hf : ∀ i ∈ s, f i ∈ TauCeti.valuationBall F k) :
    ∑ i ∈ s, f i ∈ TauCeti.valuationBall F k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (TauCeti.valuationBallAddSubgroup F k).zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact TauCeti.add_mem_valuationBall (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_uniformizer_bound_of_mem_localField {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (x : F) :
    ∃ r : ℕ, x ∈ TauCeti.valuationBall F (-r : ℤ) := by
  obtain ⟨m, hm⟩ := TauCeti.exists_mem_localLatticeBox (F := F) (d := 1) (fun _ ↦ x)
  have hm' : x ∈ TauCeti.valuationBall F m := by
    simpa [TauCeti.mem_localLatticeBox_iff] using hm 0
  refine ⟨m.natAbs, ?_⟩
  exact valuationBall_antitone (by omega : (-((m.natAbs : ℕ) : ℤ)) ≤ m) hm'

/-- Weighted congruence subgroup `K_{C, M}` of `TauCeti.upperUnitriangularGroup (Fin n) F`,
consisting of upper-unitriangular matrices `u` with `u_{i, j} ∈ ϖ^{C + M * (n - (j - i))} 𝒪_F`
for all `i < j`. -/
@[expose] def weightedUnipSubgroup (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n C M : ℕ) :
    Subgroup (TauCeti.upperUnitriangularGroup (Fin n) F) where
  carrier :=
    {u : TauCeti.upperUnitriangularGroup (Fin n) F |
      ∀ (i j : Fin n), i < j →
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈
          TauCeti.valuationBall F ((C + M * (n - (j.1 - i.1)) : ℕ) : ℤ)}
  mul_mem' {u v} hu hv i j hij := by
    change ((u : GL (Fin n) F).val * (v : GL (Fin n) F).val) i j ∈ _
    rw [Matrix.mul_apply]
    refine sum_mem_valuationBall Finset.univ _ _ fun k _ ↦ ?_
    have hu_ut := TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2
    have hv_ut := TauCeti.UpperUnitriangularGroup.mem_iff.mp v.2
    rcases lt_trichotomy i k with hik | rfl | hki
    · rcases lt_trichotomy k j with hkj | hkj_eq | hjk
      · have h1 := hu i k hik
        have h2 := hv k j hkj
        have hmul := TauCeti.mul_mem_valuationBall h1 h2
        refine valuationBall_antitone ?_ hmul
        have hik' : i.1 ≤ k.1 := (hik : i.1 < k.1).le
        have hkj' : k.1 ≤ j.1 := (hkj : k.1 < j.1).le
        have hij' : i.1 ≤ j.1 := (hij : i.1 < j.1).le
        have hb1 : k.1 - i.1 ≤ n := by omega
        have hb2 : j.1 - k.1 ≤ n := by omega
        have hb3 : j.1 - i.1 ≤ n := by omega
        zify [hik', hkj', hij', hb1, hb2, hb3]
        nlinarith
      · rw [hkj_eq, hv_ut.apply_diag j, mul_one]
        exact hu i j hij
      · rw [hv_ut.isUpperTriangular hjk, mul_zero]
        exact (TauCeti.valuationBallAddSubgroup F _).zero_mem
    · rw [hu_ut.apply_diag i, one_mul]
      exact hv i j hij
    · rw [hu_ut.isUpperTriangular hki, zero_mul]
      exact (TauCeti.valuationBallAddSubgroup F _).zero_mem
  one_mem' i j hij := by
    have h0 : ((1 : GL (Fin n) F).val) i j = 0 := Matrix.one_apply_ne hij.ne
    rw [Subgroup.coe_one, h0]
    exact (TauCeti.valuationBallAddSubgroup F _).zero_mem
  inv_mem' {u} hu := by
    let uG : GL (Fin n) F := (u : GL (Fin n) F)
    let vG : GL (Fin n) F := ((u⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F)
    have huv : uG.val * vG.val = 1 := by
      have h1 : uG * vG = 1 := Units.ext (by simp [uG, vG])
      rw [← Units.val_mul, h1, Units.val_one]
    have hu_ut : uG.val.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2
    have hv_ut : vG.val.IsUpperUnitriangular :=
      TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem u.2)
    have hinv_k : ∀ k : ℕ, ∀ (i j : Fin n), i < j → j.1 - i.1 ≤ k →
        vG.val i j ∈ TauCeti.valuationBall F ((C + M * (n - (j.1 - i.1)) : ℕ) : ℤ) := by
      intro k
      induction k with
      | zero =>
        intro i j hij hle
        have _hlt : i.1 < j.1 := hij
        omega
      | succ k ih =>
        intro i j hij hle
        have huinv : (uG.val * vG.val) i j = 0 := by
          rw [huv, Matrix.one_apply_ne hij.ne]
        have hsum_split : (uG.val * vG.val) i j =
            vG.val i j + ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ i < m ∧ m ≤ j),
              uG.val i m * vG.val m j := by
          rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ m = i)]
          have hfirst : ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m = i),
              uG.val i m * vG.val m j = vG.val i j := by
            rw [Finset.filter_eq' _ i]
            simp [hu_ut.apply_diag i]
          rw [hfirst]
          congr 1
          refine Finset.sum_bij_ne_zero (fun m _ _ ↦ m) ?_ ?_ ?_ ?_
          · intro m hm hnz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            have him : i < m := by
              by_contra hle'
              rcases lt_or_eq_of_le (not_lt.mp hle') with hlt' | rfl
              · exact hnz (by rw [hu_ut.isUpperTriangular hlt', zero_mul])
              · exact hm rfl
            have hmj : m ≤ j := by
              by_contra hgt'
              exact hnz (by rw [hv_ut.isUpperTriangular (not_le.mp hgt'), mul_zero])
            exact ⟨him, hmj⟩
          · intro _ _ _ _ _ _ heq; exact heq
          · intro m hm hnz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            exact ⟨m, by simp [hm.1.ne'], hnz, rfl⟩
          · intro _ _ _; rfl
        rw [hsum_split] at huinv
        have heq_neg : vG.val i j =
            -∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ i < m ∧ m ≤ j),
              uG.val i m * vG.val m j :=
          eq_neg_of_add_eq_zero_left huinv
        rw [heq_neg]
        refine TauCeti.neg_mem_valuationBall ?_
        refine sum_mem_valuationBall _ _ _ fun m hm ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases eq_or_lt_of_le hm.2 with hmj_eq | hmj
        · rw [hmj_eq, hv_ut.apply_diag j, mul_one]
          exact hu i j hij
        · have hm_lt : j.1 - m.1 ≤ k := by
            have : i.1 < m.1 := hm.1
            omega
          have h1 := hu i m hm.1
          have h2 := ih m j hmj hm_lt
          have hmul := TauCeti.mul_mem_valuationBall h1 h2
          refine valuationBall_antitone ?_ hmul
          have him' : i.1 ≤ m.1 := (hm.1 : i.1 < m.1).le
          have hmj' : m.1 ≤ j.1 := (hmj : m.1 < j.1).le
          have hij' : i.1 ≤ j.1 := (hij : i.1 < j.1).le
          have hb1 : m.1 - i.1 ≤ n := by omega
          have hb2 : j.1 - m.1 ≤ n := by omega
          have hb3 : j.1 - i.1 ≤ n := by omega
          zify [him', hmj', hij', hb1, hb2, hb3]
          nlinarith
    exact fun i j hij ↦ hinv_k n i j hij (by omega)

lemma mem_weightedUnipSubgroup_iff {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n C M : ℕ}
    {u : TauCeti.upperUnitriangularGroup (Fin n) F} :
    u ∈ weightedUnipSubgroup F n C M ↔
      ∀ (i j : Fin n), i < j →
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈
          TauCeti.valuationBall F ((C + M * (n - (j.1 - i.1)) : ℕ) : ℤ) := Iff.rfl

theorem isOpen_weightedUnipSubgroup {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n C M : ℕ) :
    IsOpen (weightedUnipSubgroup F n C M : Set (TauCeti.upperUnitriangularGroup (Fin n) F)) := by
  have hset : (weightedUnipSubgroup F n C M :
      Set (TauCeti.upperUnitriangularGroup (Fin n) F)) =
      ⋂ (i : Fin n) (j : Fin n) (_ : i < j),
        (fun u : TauCeti.upperUnitriangularGroup (Fin n) F ↦
          ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j) ⁻¹'
            TauCeti.valuationBall F ((C + M * (n - (j.1 - i.1)) : ℕ) : ℤ) := by
    ext u
    simp only [SetLike.mem_coe, mem_weightedUnipSubgroup_iff, Set.mem_iInter, Set.mem_preimage]
  rw [hset]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  have hcont : Continuous fun u : TauCeti.upperUnitriangularGroup (Fin n) F ↦
      ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  have hball_eq : TauCeti.valuationBall F ((C + M * (n - (j.1 - i.1)) : ℕ) : ℤ) =
      (fun x : F ↦ fun _ : Fin 1 ↦ x) ⁻¹'
        (TauCeti.localLatticeBox F 1 ((C + M * (n - (j.1 - i.1)) : ℕ) : ℤ) :
          Set (Fin 1 → F)) := by
    ext x; simp [TauCeti.mem_localLatticeBox_iff]
  have hbo : IsOpen (TauCeti.valuationBall F ((C + M * (n - (j.1 - i.1)) : ℕ) : ℤ)) := by
    rw [hball_eq]
    exact (TauCeti.isOpen_localLatticeBox (F := F) 1
      ((C + M * (n - (j.1 - i.1)) : ℕ) : ℤ)).preimage (continuous_pi fun _ ↦ continuous_id)
  exact hbo.preimage hcont

theorem isCompact_weightedUnipSubgroup {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n C M : ℕ) :
    IsCompact (weightedUnipSubgroup F n C M :
      Set (TauCeti.upperUnitriangularGroup (Fin n) F)) := by
  have hB0 : IsCompact (TauCeti.valuationBall F 0) := by
    have hcomp : IsCompact ((TauCeti.localLatticeBox F 1 0 : Set (Fin 1 → F))) :=
      TauCeti.isCompact_localLatticeBox (F := F) 1 0
    have himg : TauCeti.valuationBall F 0 = (fun v : Fin 1 → F ↦ v 0) ''
        (TauCeti.localLatticeBox F 1 0 : Set (Fin 1 → F)) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe, TauCeti.mem_localLatticeBox_iff]
      exact ⟨fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩, fun ⟨_v, hv, hx⟩ ↦ hx ▸ hv 0⟩
    rw [himg]
    exact hcomp.image (continuous_apply 0)
  let B : Set (Matrix (Fin n) (Fin n) F) :=
    Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦
      TauCeti.valuationBall F 0 ∪ ({1} : Set F)
  have hBc : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hB0.union isCompact_singleton
  have hgl_comp : IsCompact {g : GL (Fin n) F | g.val ∈ B ∧ g.inv ∈ B} := by
    have heq : {g : GL (Fin n) F | g.val ∈ B ∧ g.inv ∈ B} =
        Units.embedProduct (Matrix (Fin n) (Fin n) F) ⁻¹'
          (B ×ˢ (MulOpposite.op '' B)) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_image,
        Units.embedProduct_apply]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨g.inv, h, rfl⟩, fun ⟨M, hM, hop⟩ ↦ ?_⟩
      rcases MulOpposite.op_injective hop with rfl
      exact hM
    rw [heq]
    exact Units.isClosedEmbedding_embedProduct.isProperMap.isCompact_preimage
      (hBc.prod (hBc.image MulOpposite.continuous_op))
  have hsub_comp : IsCompact {u : TauCeti.upperUnitriangularGroup (Fin n) F |
      (u : GL (Fin n) F).val ∈ B ∧ (u : GL (Fin n) F).inv ∈ B} :=
    (GeneralLinearSatakeHecke.isClosed_upperUnitriangularGroup
      n).isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hgl_comp
  have hle : (weightedUnipSubgroup F n C M :
      Set (TauCeti.upperUnitriangularGroup (Fin n) F)) ⊆
      {u : TauCeti.upperUnitriangularGroup (Fin n) F |
        (u : GL (Fin n) F).val ∈ B ∧ (u : GL (Fin n) F).inv ∈ B} := by
    intro u hu
    have hmem_B : ∀ (v : TauCeti.upperUnitriangularGroup (Fin n) F),
        v ∈ weightedUnipSubgroup F n C M → (v : GL (Fin n) F).val ∈ B := by
      intro v hv i _ j _
      have hv_ut := TauCeti.UpperUnitriangularGroup.mem_iff.mp v.2
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inl (valuationBall_antitone (Int.natCast_nonneg _) (hv i j hij))
      · exact Or.inr (hv_ut.apply_diag i)
      · rw [hv_ut.isUpperTriangular hji]
        exact Or.inl (TauCeti.valuationBallAddSubgroup F 0).zero_mem
    refine ⟨hmem_B u hu, ?_⟩
    exact hmem_B u⁻¹ ((weightedUnipSubgroup F n C M).inv_mem hu)
  let K : OpenSubgroup (TauCeti.upperUnitriangularGroup (Fin n) F) :=
    ⟨weightedUnipSubgroup F n C M, isOpen_weightedUnipSubgroup n C M⟩
  exact hsub_comp.of_isClosed_subset K.isClosed hle

theorem conj_mem_weightedUnipSubgroup_of_bound {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (s : TauCeti.upperUnitriangularGroup (Fin n) F) (C R M : ℕ) (hM : 2 * R ≤ M)
    (hs_bd : ∀ i j : Fin n, ((s : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈
      TauCeti.valuationBall F (-R : ℤ))
    (hsi_bd : ∀ i j : Fin n, (((s⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) F) :
      GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ TauCeti.valuationBall F (-R : ℤ))
    {u : TauCeti.upperUnitriangularGroup (Fin n) F} (hu : u ∈ weightedUnipSubgroup F n C M) :
    s * u * s⁻¹ ∈ weightedUnipSubgroup F n C M := by
  intro i j hij
  let sG : GL (Fin n) F := (s : GL (Fin n) F)
  let uG : GL (Fin n) F := (u : GL (Fin n) F)
  let siG : GL (Fin n) F := ((s⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F)
  have hs_ut : sG.val.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.mem_iff.mp s.2
  have hu_ut : uG.val.IsUpperUnitriangular := TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2
  have hsi_ut : siG.val.IsUpperUnitriangular :=
    TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem s.2)
  have hconj_mat : (((s * u * s⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) F) :
      GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (sG.val * (uG.val - 1) * siG.val) i j := by
    have hmul : (((s * u * s⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) F) :
        GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
        1 + sG.val * (uG.val - 1) * siG.val := by
      have hss : sG.val * siG.val = 1 := by
        rw [← Units.val_mul]
        have : sG * siG = 1 := Units.ext (by simp [sG, siG])
        rw [this, Units.val_one]
      change sG.val * uG.val * siG.val = _
      calc sG.val * uG.val * siG.val
          = sG.val * (1 + (uG.val - 1)) * siG.val := by rw [add_sub_cancel]
        _ = sG.val * siG.val + sG.val * (uG.val - 1) * siG.val := by
              simp only [mul_add, add_mul, mul_one]
        _ = _ := by rw [hss]
    rw [hmul, Matrix.add_apply, Matrix.one_apply_ne hij.ne, zero_add]
  rw [hconj_mat, Matrix.mul_apply]
  refine sum_mem_valuationBall Finset.univ _ _ fun b _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine sum_mem_valuationBall Finset.univ _ _ fun a _ ↦ ?_
  by_cases ha : i ≤ a
  · by_cases hab : a < b
    · by_cases hbj : b ≤ j
      · have hua : (uG.val - 1) a b = uG.val a b := by
          rw [Matrix.sub_apply, Matrix.one_apply_ne hab.ne, sub_zero]
        rw [hua]
        rcases eq_or_lt_of_le ha with hia_eq | hia <;>
          rcases eq_or_lt_of_le hbj with hbj_eq | hbj'
        · rw [← hia_eq, hbj_eq, hs_ut.apply_diag i, one_mul, hsi_ut.apply_diag j, mul_one]
          exact hu i j hij
        · rw [← hia_eq, hs_ut.apply_diag i, one_mul]
          have hmul := TauCeti.mul_mem_valuationBall (hu i b (hia_eq ▸ hab)) (hsi_bd b j)
          refine valuationBall_antitone ?_ hmul
          have h1' : i.1 ≤ b.1 := (hia_eq ▸ hab : i.1 < b.1).le
          have h2' : b.1 + 1 ≤ j.1 := hbj'
          have h3' : i.1 ≤ j.1 := (hij : i.1 < j.1).le
          have hb1 : b.1 - i.1 ≤ n := by omega
          have hb2 : j.1 - i.1 ≤ n := by omega
          have _hM_z : (2 * R : ℤ) ≤ M := by exact_mod_cast hM
          have _hR_z : (0 : ℤ) ≤ R := Int.natCast_nonneg R
          zify [h1', h2', h3', hb1, hb2]
          nlinarith
        · rw [hbj_eq, hsi_ut.apply_diag j, mul_one]
          have hmul := TauCeti.mul_mem_valuationBall (hs_bd i a) (hu a j (hbj_eq ▸ hab))
          refine valuationBall_antitone ?_ hmul
          have h1' : i.1 + 1 ≤ a.1 := hia
          have h2' : a.1 ≤ j.1 := (hbj_eq ▸ hab : a.1 < j.1).le
          have h3' : i.1 ≤ j.1 := (hij : i.1 < j.1).le
          have hb1 : j.1 - a.1 ≤ n := by omega
          have hb2 : j.1 - i.1 ≤ n := by omega
          have _hM_z : (2 * R : ℤ) ≤ M := by exact_mod_cast hM
          have _hR_z : (0 : ℤ) ≤ R := Int.natCast_nonneg R
          zify [h1', h2', h3', hb1, hb2]
          nlinarith
        · have hmul := TauCeti.mul_mem_valuationBall
            (TauCeti.mul_mem_valuationBall (hs_bd i a) (hu a b hab)) (hsi_bd b j)
          refine valuationBall_antitone ?_ hmul
          have h1' : i.1 + 1 ≤ a.1 := hia
          have h2' : a.1 ≤ b.1 := (hab : a.1 < b.1).le
          have h3' : b.1 + 1 ≤ j.1 := hbj'
          have h4' : i.1 ≤ j.1 := (hij : i.1 < j.1).le
          have hb1 : b.1 - a.1 ≤ n := by omega
          have hb2 : j.1 - i.1 ≤ n := by omega
          have _hM_z : (2 * R : ℤ) ≤ M := by exact_mod_cast hM
          zify [h1', h2', h3', h4', hb1, hb2]
          nlinarith
      · rw [hsi_ut.isUpperTriangular (not_le.mp hbj), mul_zero]
        exact (TauCeti.valuationBallAddSubgroup F _).zero_mem
    · have h0 : (uG.val - 1) a b = 0 := by
        rw [Matrix.sub_apply]
        rcases eq_or_lt_of_le (not_lt.mp hab) with hab_eq | hba
        · rw [hab_eq, hu_ut.apply_diag a, Matrix.one_apply_eq, sub_self]
        · rw [hu_ut.isUpperTriangular hba, Matrix.one_apply_ne hba.ne', sub_zero]
      rw [h0, mul_zero, zero_mul]
      exact (TauCeti.valuationBallAddSubgroup F _).zero_mem
  · rw [hs_ut.isUpperTriangular (not_le.mp ha), zero_mul, zero_mul]
    exact (TauCeti.valuationBallAddSubgroup F _).zero_mem

/-- Every closed subgroup `S` of `TauCeti.upperUnitriangularGroup (Fin n) F` is unimodular. -/
theorem unimodular_closed_subgroup_upperUnitriangular {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (S : Subgroup (TauCeti.upperUnitriangularGroup (Fin n) F))
    (hS_closed : IsClosed (S : Set (TauCeti.upperUnitriangularGroup (Fin n) F)))
    [MeasurableSpace S] [BorelSpace S] (μ_S : Measure S) [μ_S.IsHaarMeasure] (s : S) :
    Measure.map (· * s) μ_S = μ_S := by
  have := PaperLib.ZelevinskyLanglands.instSecondCountableTopologyGL (F := F) n
  have : SecondCountableTopology (TauCeti.upperUnitriangularGroup (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology
      {x : GL (Fin n) F // x ∈ (TauCeti.upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F))})
  have : SecondCountableTopology S :=
    inferInstanceAs (SecondCountableTopology
      {x : TauCeti.upperUnitriangularGroup (Fin n) F // x ∈ (S : Set _)})
  have : LocallyCompactSpace (TauCeti.upperUnitriangularGroup (Fin n) F) :=
    GeneralLinearSatakeHecke.locallyCompactSpace_upperUnitriangular F n
  have : LocallyCompactSpace S := hS_closed.locallyCompactSpace
  have hcont_mul : Continuous (· * s : S → S) := continuous_id.mul continuous_const
  have hleft : Measure.IsHaarMeasure (Measure.map (· * s) μ_S) :=
    { toIsFiniteMeasureOnCompacts := ⟨fun K hK ↦ by
        rw [Measure.map_apply hcont_mul.measurable hK.measurableSet]
        exact ((Homeomorph.mulRight s).isClosedEmbedding.isProperMap.isCompact_preimage
          hK).measure_lt_top⟩
      toIsOpenPosMeasure := ⟨fun U hU hne ↦ by
        rw [Measure.map_apply hcont_mul.measurable hU.measurableSet]
        obtain ⟨x, hx⟩ := hne
        exact ((hU.preimage hcont_mul).measure_pos μ_S ⟨x * s⁻¹, by simpa using hx⟩).ne'⟩
      toIsMulLeftInvariant := ⟨fun g ↦ by
        have hg : Continuous (fun x : S ↦ g * x) := continuous_const.mul continuous_id
        rw [Measure.map_map hg.measurable hcont_mul.measurable]
        have heq : ((fun x : S ↦ g * x) ∘ (· * s)) = (· * s) ∘ (fun x : S ↦ g * x) :=
          funext fun x ↦ by simp [mul_assoc]
        rw [heq, ← Measure.map_map hcont_mul.measurable hg.measurable,
          MeasureTheory.map_mul_left_eq_self μ_S g]⟩ }
  have hbound : ∃ R : ℕ,
      (∀ i j : Fin n, ((s.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈
        TauCeti.valuationBall F (-R : ℤ)) ∧
      (∀ i j : Fin n, (((s.1⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) F) :
        GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ TauCeti.valuationBall F (-R : ℤ)) := by
    choose R₁ hR₁ using fun p : Fin n × Fin n ↦
      exists_uniformizer_bound_of_mem_localField (F := F)
        ((s.1 : GL (Fin n) F).val p.1 p.2)
    choose R₂ hR₂ using fun p : Fin n × Fin n ↦
      exists_uniformizer_bound_of_mem_localField (F := F)
        (((s.1⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F).val p.1 p.2)
    let fsup : Fin n × Fin n → ℕ := fun p ↦ max (R₁ p) (R₂ p)
    let R : ℕ := (Finset.univ : Finset (Fin n × Fin n)).sup fsup
    refine ⟨R, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hle : R₁ (i, j) ≤ R :=
        (le_max_left (R₁ (i, j)) (R₂ (i, j))).trans (Finset.le_sup (f := fsup) (Finset.mem_univ _))
      exact valuationBall_antitone (by omega) (hR₁ (i, j))
    · have hle : R₂ (i, j) ≤ R :=
        (le_max_right (R₁ (i, j)) (R₂ (i, j))).trans
          (Finset.le_sup (f := fsup) (Finset.mem_univ _))
      exact valuationBall_antitone (by omega) (hR₂ (i, j))
  obtain ⟨R, hs_bd, hsi_bd⟩ := hbound
  let K : OpenSubgroup S :=
    (⟨weightedUnipSubgroup F n 0 (2 * R), isOpen_weightedUnipSubgroup n 0 (2 * R)⟩ :
      OpenSubgroup (TauCeti.upperUnitriangularGroup (Fin n) F)).comap
      S.subtype continuous_subtype_val
  have hKc : IsCompact (K : Set S) := by
    have hpre : (K : Set S) = Subtype.val ⁻¹'
        (weightedUnipSubgroup F n 0 (2 * R) :
          Set (TauCeti.upperUnitriangularGroup (Fin n) F)) := rfl
    rw [hpre]
    exact hS_closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
      (isCompact_weightedUnipSubgroup n 0 (2 * R))
  have hK_pre : (· * s) ⁻¹' (K : Set S) = s⁻¹ • (K : Set S) := by
    have hconj1 : ∀ x : S, x ∈ (K : Set S) → s * x * s⁻¹ ∈ (K : Set S) := fun x hx ↦
      conj_mem_weightedUnipSubgroup_of_bound s.1 0 R (2 * R) le_rfl hs_bd hsi_bd hx
    have hconj2 : ∀ x : S, x ∈ (K : Set S) → s⁻¹ * x * s ∈ (K : Set S) := fun x hx ↦ by
      have h1 : s.1⁻¹ * x.1 * (s.1⁻¹)⁻¹ ∈ weightedUnipSubgroup F n 0 (2 * R) :=
        conj_mem_weightedUnipSubgroup_of_bound s.1⁻¹ 0 R (2 * R) le_rfl hsi_bd
          (by simpa using hs_bd) hx
      change ((s⁻¹ * x * s : S) : TauCeti.upperUnitriangularGroup (Fin n) F) ∈
        weightedUnipSubgroup F n 0 (2 * R)
      simpa [mul_assoc] using h1
    ext x
    simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul]
    refine ⟨fun hxs ↦ ?_, fun hsx ↦ ?_⟩
    · have h1 : s * (x * s) * s⁻¹ ∈ (K : Set S) := hconj1 (x * s) hxs
      simpa [mul_assoc] using h1
    · have h1 : s⁻¹ * (s * x) * s ∈ (K : Set S) := hconj2 (s * x) hsx
      simpa [mul_assoc] using h1
  let Kpos : TopologicalSpace.PositiveCompacts S :=
    ⟨⟨K, hKc⟩, ⟨1, K.isOpen.subset_interior_iff.mpr le_rfl K.one_mem⟩⟩
  have huniq1 := Measure.haarMeasure_unique (Measure.map (· * s) μ_S) Kpos
  have huniq2 := Measure.haarMeasure_unique μ_S Kpos
  have hmeas_eq : (Measure.map (· * s) μ_S) (Kpos : Set S) = μ_S (Kpos : Set S) := by
    change (Measure.map (· * s) μ_S) (K : Set S) = μ_S (K : Set S)
    rw [Measure.map_apply hcont_mul.measurable K.isOpen.measurableSet, hK_pre,
      MeasureTheory.measure_smul]
  rw [huniq1, hmeas_eq, ← huniq2]

/-- Every closed subgroup `S` of `N_n × N_n` is unimodular. -/
theorem unimodular_closed_subgroup_prod_maxUnipotent {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (S : Subgroup (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n))
    (hS_closed : IsClosed (S : Set (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n)))
    [MeasurableSpace S] [BorelSpace S] (μ_S : Measure S) [μ_S.IsHaarMeasure] (s : S) :
    Measure.map (· * s) μ_S = μ_S := by
  let φ : (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) →*
      TauCeti.upperUnitriangularGroup (Fin (n + n)) F :=
    { toFun := fun p ↦ ⟨PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1), by
        rw [upperUnitriangularGroup_eq_maxUnipotentSubgroup]
        exact PaperLib.ZelevinskyLanglands.embedBlockDiag_mem_maxUnipotent p.1 p.2⟩
      map_one' := Subtype.ext (by
        change (PaperLib.ZelevinskyLanglands.embedBlockDiag n n) (1, 1) = 1
        exact (PaperLib.ZelevinskyLanglands.embedBlockDiag n n).map_one)
      map_mul' := fun p q ↦ Subtype.ext (by
        change (PaperLib.ZelevinskyLanglands.embedBlockDiag n n)
            (p.1.1 * q.1.1, p.2.1 * q.2.1) =
          (PaperLib.ZelevinskyLanglands.embedBlockDiag n n) (p.1.1, p.2.1) *
            (PaperLib.ZelevinskyLanglands.embedBlockDiag n n) (q.1.1, q.2.1)
        exact (PaperLib.ZelevinskyLanglands.embedBlockDiag n n).map_mul
          (p.1.1, p.2.1) (q.1.1, q.2.1)) }
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hval : PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1) =
        PaperLib.ZelevinskyLanglands.embedBlockDiag n n (q.1.1, q.2.1) :=
      congrArg Subtype.val hpq
    refine Prod.ext (Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_)))
      (Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_)))
    · have h := congrArg (fun g : GL (Fin (n + n)) F ↦
          g.val (Fin.castAdd n i) (Fin.castAdd n j)) hval
      simpa [PaperLib.ZelevinskyLanglands.embedBlockDiag_apply] using h
    · have h := congrArg (fun g : GL (Fin (n + n)) F ↦
          g.val (Fin.natAdd n i) (Fin.natAdd n j)) hval
      simpa [PaperLib.ZelevinskyLanglands.embedBlockDiag_apply] using h
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · refine continuous_matrix fun i j ↦ ?_
      change Continuous (fun p : AutomorphicForm.maxUnipotentSubgroup F n ×
          AutomorphicForm.maxUnipotentSubgroup F n ↦
        (PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1)).val i j)
      simp_rw [PaperLib.ZelevinskyLanglands.embedBlockDiag_apply]
      split_ifs
      · exact (Units.continuous_val.matrix_elem _ _).comp
          (continuous_subtype_val.comp continuous_fst)
      · exact continuous_const
      · exact continuous_const
      · exact (Units.continuous_val.matrix_elem _ _).comp
          (continuous_subtype_val.comp continuous_snd)
    · refine continuous_matrix fun i j ↦ ?_
      change Continuous (fun p : AutomorphicForm.maxUnipotentSubgroup F n ×
          AutomorphicForm.maxUnipotentSubgroup F n ↦
        ((PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1))⁻¹).val i j)
      have hinv : ∀ p : AutomorphicForm.maxUnipotentSubgroup F n ×
          AutomorphicForm.maxUnipotentSubgroup F n,
          (PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1))⁻¹ =
            PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1⁻¹, p.2.1⁻¹) := fun p ↦ by
        rw [← map_inv]; rfl
      simp_rw [hinv, PaperLib.ZelevinskyLanglands.embedBlockDiag_apply]
      split_ifs
      · exact (Units.continuous_coe_inv.matrix_elem _ _).comp
          (continuous_subtype_val.comp continuous_fst)
      · exact continuous_const
      · exact continuous_const
      · exact (Units.continuous_coe_inv.matrix_elem _ _).comp
          (continuous_subtype_val.comp continuous_snd)
  let proj : TauCeti.upperUnitriangularGroup (Fin (n + n)) F →
      (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) ×
        (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) := fun u ↦
    ((fun i j ↦ (u.1.val (Fin.castAdd n i) (Fin.castAdd n j)),
      fun i j ↦ (u.1.inv (Fin.castAdd n i) (Fin.castAdd n j))),
     (fun i j ↦ (u.1.val (Fin.natAdd n i) (Fin.natAdd n j)),
      fun i j ↦ (u.1.inv (Fin.natAdd n i) (Fin.natAdd n j))))
  have hproj_cont : Continuous proj := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_matrix fun i j ↦
        (Units.continuous_val.matrix_elem (Fin.castAdd n i) (Fin.castAdd n j)).comp
          continuous_subtype_val).prodMk
        (continuous_matrix fun i j ↦
          (Units.continuous_coe_inv.matrix_elem (Fin.castAdd n i) (Fin.castAdd n j)).comp
            continuous_subtype_val)
    · exact (continuous_matrix fun i j ↦
        (Units.continuous_val.matrix_elem (Fin.natAdd n i) (Fin.natAdd n j)).comp
          continuous_subtype_val).prodMk
        (continuous_matrix fun i j ↦
          (Units.continuous_coe_inv.matrix_elem (Fin.natAdd n i) (Fin.natAdd n j)).comp
            continuous_subtype_val)
  let emb : (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) →
      (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) ×
        (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) := fun p ↦
    ((p.1.1.val, p.1.1.inv), (p.2.1.val, p.2.1.inv))
  have hemb_isInd : Topology.IsInducing emb := by
    have h1 : Topology.IsInducing (fun u : AutomorphicForm.maxUnipotentSubgroup F n ↦
        (u.1.val, u.1.inv)) := by
      let f : AutomorphicForm.maxUnipotentSubgroup F n →
          Matrix (Fin n) (Fin n) F × (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ :=
        Units.embedProduct _ ∘ Subtype.val
      have hf : Topology.IsInducing f :=
        Units.isEmbedding_embedProduct.isInducing.comp Topology.IsInducing.subtypeVal
      let mopHomeo : (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ ≃ₜ Matrix (Fin n) (Fin n) F :=
        { toFun := MulOpposite.unop, invFun := MulOpposite.op,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          continuous_toFun := MulOpposite.continuous_unop,
          continuous_invFun := MulOpposite.continuous_op }
      have heq : (fun u : AutomorphicForm.maxUnipotentSubgroup F n ↦ (u.1.val, u.1.inv)) =
          (Homeomorph.prodCongr (Homeomorph.refl _) mopHomeo) ∘ f := rfl
      rw [heq]
      exact (Homeomorph.prodCongr (Homeomorph.refl _) mopHomeo).isInducing.comp hf
    exact h1.prodMap h1
  have hproj_φ : proj ∘ φ = emb := by
    ext p : 1
    simp only [Function.comp_apply, proj, φ, emb, Prod.mk.injEq]
    refine ⟨Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_),
      Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)⟩
    · simp [PaperLib.ZelevinskyLanglands.embedBlockDiag_apply]
    · have hinv : (PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1))⁻¹ =
          PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1⁻¹, p.2.1⁻¹) := by
        rw [← map_inv]; rfl
      change ((PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1))⁻¹).val
        (Fin.castAdd n i) (Fin.castAdd n j) = p.1.1.inv i j
      rw [hinv, PaperLib.ZelevinskyLanglands.embedBlockDiag_apply]; simp
    · change (PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1)).val
        (Fin.natAdd n i) (Fin.natAdd n j) = p.2.1.val i j
      rw [PaperLib.ZelevinskyLanglands.embedBlockDiag_apply]; simp
    · have hinv : (PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1))⁻¹ =
          PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1⁻¹, p.2.1⁻¹) := by
        rw [← map_inv]; rfl
      change ((PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1))⁻¹).val
        (Fin.natAdd n i) (Fin.natAdd n j) = p.2.1.inv i j
      rw [hinv, PaperLib.ZelevinskyLanglands.embedBlockDiag_apply]; simp
  have hφ_ind : Topology.IsInducing φ :=
    Topology.IsInducing.of_comp hφ_cont hproj_cont (hproj_φ ▸ hemb_isInd)
  have hφ_range : IsClosed (Set.range φ) := by
    have heq : Set.range φ = {u : TauCeti.upperUnitriangularGroup (Fin (n + n)) F |
        (∀ i j : Fin n, u.1.val (Fin.castAdd n i) (Fin.natAdd n j) = 0) ∧
        (∀ i j : Fin n, u.1.val (Fin.natAdd n i) (Fin.castAdd n j) = 0)} := by
      ext u; refine ⟨?_, fun ⟨h12, h21⟩ ↦ ?_⟩
      · rintro ⟨p, rfl⟩
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
        · change (PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1)).val
            (Fin.castAdd n i) (Fin.natAdd n j) = 0
          rw [PaperLib.ZelevinskyLanglands.embedBlockDiag_apply]; simp
        · change (PaperLib.ZelevinskyLanglands.embedBlockDiag n n (p.1.1, p.2.1)).val
            (Fin.natAdd n i) (Fin.castAdd n j) = 0
          rw [PaperLib.ZelevinskyLanglands.embedBlockDiag_apply]; simp
      · let M₁ : Matrix (Fin n) (Fin n) F := fun i j ↦ u.1.val (Fin.castAdd n i) (Fin.castAdd n j)
        let N₁ : Matrix (Fin n) (Fin n) F := fun i j ↦ u.1.inv (Fin.castAdd n i) (Fin.castAdd n j)
        let M₂ : Matrix (Fin n) (Fin n) F := fun i j ↦ u.1.val (Fin.natAdd n i) (Fin.natAdd n j)
        let N₂ : Matrix (Fin n) (Fin n) F := fun i j ↦ u.1.inv (Fin.natAdd n i) (Fin.natAdd n j)
        have hMN : ∀ a b : Fin n, (M₁ * N₁) a b = (1 : Matrix (Fin n) (Fin n) F) a b ∧
            (N₁ * M₁) a b = (1 : Matrix (Fin n) (Fin n) F) a b ∧
            (M₂ * N₂) a b = (1 : Matrix (Fin n) (Fin n) F) a b ∧
            (N₂ * M₂) a b = (1 : Matrix (Fin n) (Fin n) F) a b := fun a b ↦ by
          have hui_ut := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem u.2)
          have h12' : ∀ (c d : Fin n),
              u.1.inv (Fin.natAdd n c) (Fin.castAdd n d) = 0 := fun c d ↦
            hui_ut.isUpperTriangular (by simp [Fin.lt_def]; omega)
          have hv1 : (u.1.val * u.1.inv) (Fin.castAdd n a) (Fin.castAdd n b) =
              (1 : Matrix (Fin (n + n)) (Fin (n + n)) F) (Fin.castAdd n a) (Fin.castAdd n b) := by
            rw [u.1.val_inv]
          have hv2 : (u.1.inv * u.1.val) (Fin.castAdd n a) (Fin.castAdd n b) =
              (1 : Matrix (Fin (n + n)) (Fin (n + n)) F) (Fin.castAdd n a) (Fin.castAdd n b) := by
            rw [u.1.inv_val]
          have hv3 : (u.1.val * u.1.inv) (Fin.natAdd n a) (Fin.natAdd n b) =
              (1 : Matrix (Fin (n + n)) (Fin (n + n)) F) (Fin.natAdd n a) (Fin.natAdd n b) := by
            rw [u.1.val_inv]
          have hv4 : (u.1.inv * u.1.val) (Fin.natAdd n a) (Fin.natAdd n b) =
              (1 : Matrix (Fin (n + n)) (Fin (n + n)) F) (Fin.natAdd n a) (Fin.natAdd n b) := by
            rw [u.1.inv_val]
          simp only [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, Fin.castAdd_inj,
            Fin.natAdd_inj] at hv1 hv2 hv3 hv4
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Matrix.mul_apply, Matrix.one_apply, ← hv1]
            exact (add_eq_left.mpr (Finset.sum_eq_zero fun k _ ↦ by
              rw [h12 a k, zero_mul])).symm
          · rw [Matrix.mul_apply, Matrix.one_apply, ← hv2]
            exact (add_eq_left.mpr (Finset.sum_eq_zero fun k _ ↦ by
              rw [h21 k b, mul_zero])).symm
          · rw [Matrix.mul_apply, Matrix.one_apply, ← hv3]
            exact (add_eq_right.mpr (Finset.sum_eq_zero fun k _ ↦ by
              rw [h21 a k, zero_mul])).symm
          · rw [Matrix.mul_apply, Matrix.one_apply, ← hv4]
            exact (add_eq_right.mpr (Finset.sum_eq_zero fun k _ ↦ by
              rw [h12' a k, zero_mul])).symm
        let g₁ : GL (Fin n) F := ⟨M₁, N₁, Matrix.ext fun a b ↦ (hMN a b).1,
          Matrix.ext fun a b ↦ (hMN a b).2.1⟩
        let g₂ : GL (Fin n) F := ⟨M₂, N₂, Matrix.ext fun a b ↦ (hMN a b).2.2.1,
          Matrix.ext fun a b ↦ (hMN a b).2.2.2⟩
        have hg₁ : g₁ ∈ AutomorphicForm.maxUnipotentSubgroup F n := by
          rw [← upperUnitriangularGroup_eq_maxUnipotentSubgroup,
            TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
          have hu_ut := TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2
          exact ⟨fun i j hij ↦ hu_ut.isUpperTriangular (show Fin.castAdd n j < Fin.castAdd n i
            from hij), fun i ↦ hu_ut.apply_diag (Fin.castAdd n i)⟩
        have hg₂ : g₂ ∈ AutomorphicForm.maxUnipotentSubgroup F n := by
          rw [← upperUnitriangularGroup_eq_maxUnipotentSubgroup,
            TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
          have hu_ut := TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2
          exact ⟨fun i j hij ↦ hu_ut.isUpperTriangular (by
            change (Fin.natAdd n j).1 < (Fin.natAdd n i).1
            have : j.1 < i.1 := hij
            simp [this]), fun i ↦ hu_ut.apply_diag (Fin.natAdd n i)⟩
        refine ⟨(⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩), Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))⟩
        change (PaperLib.ZelevinskyLanglands.embedBlockDiag n n (g₁, g₂)).val i j = u.1.val i j
        rw [PaperLib.ZelevinskyLanglands.embedBlockDiag_apply]
        split_ifs with hi hj hj
        · rfl
        · have hj' : j = Fin.natAdd n ⟨j.1 - n, by omega⟩ := Fin.ext (by simp; omega)
          have hi' : i = Fin.castAdd n ⟨i.1, hi⟩ := Fin.ext rfl
          rw [hi', hj', h12]
        · have hi' : i = Fin.natAdd n ⟨i.1 - n, by omega⟩ := Fin.ext (by simp; omega)
          have hj' : j = Fin.castAdd n ⟨j.1, hj⟩ := Fin.ext rfl
          rw [hi', hj', h21]
        · have hi' : i = Fin.natAdd n ⟨i.1 - n, by omega⟩ := Fin.ext (by simp; omega)
          have hj' : j = Fin.natAdd n ⟨j.1 - n, by omega⟩ := Fin.ext (by simp; omega)
          change u.1.val (Fin.natAdd n ⟨i.1 - n, by omega⟩) (Fin.natAdd n ⟨j.1 - n, by omega⟩) =
            u.1.val i j
          rw [← hi', ← hj']
    have hset : Set.range φ =
        (⋂ (i : Fin n) (j : Fin n),
          {u : TauCeti.upperUnitriangularGroup (Fin (n + n)) F |
            u.1.val (Fin.castAdd n i) (Fin.natAdd n j) = (0 : F)}) ∩
        (⋂ (i : Fin n) (j : Fin n),
          {u : TauCeti.upperUnitriangularGroup (Fin (n + n)) F |
            u.1.val (Fin.natAdd n i) (Fin.castAdd n j) = (0 : F)}) := by
      rw [heq]; ext u
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    have hcontGL : Continuous (fun u : TauCeti.upperUnitriangularGroup (Fin (n + n)) F ↦
        (u : GL (Fin (n + n)) F).val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hcontGL.matrix_elem (Fin.castAdd n i) (Fin.natAdd n j)) continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (hcontGL.matrix_elem (Fin.natAdd n i) (Fin.castAdd n j)) continuous_const)
  have hφ_closedEmb : Topology.IsClosedEmbedding φ := ⟨⟨hφ_ind, hφ_inj⟩, hφ_range⟩
  let S' : Subgroup (TauCeti.upperUnitriangularGroup (Fin (n + n)) F) := Subgroup.map φ S
  have hS'_closed : IsClosed (S' : Set (TauCeti.upperUnitriangularGroup (Fin (n + n)) F)) := by
    rw [Subgroup.coe_map]
    exact hφ_closedEmb.isClosedMap (S : Set _) hS_closed
  let e : S ≃* S' := (Subgroup.equivMapOfInjective S φ hφ_inj).symm.symm
  have he_cont : Continuous e := (hφ_cont.comp continuous_subtype_val).subtype_mk _
  have he_inv_cont : Continuous e.symm := by
    have hinv_ind : Topology.IsInducing (φ ∘ Subtype.val : S →
        TauCeti.upperUnitriangularGroup (Fin (n + n)) F) :=
      hφ_ind.comp Topology.IsInducing.subtypeVal
    rw [hinv_ind.continuous_iff]
    have heq : ((φ ∘ Subtype.val) ∘ (e.symm : S' → S)) = Subtype.val := by
      funext y
      exact congrArg Subtype.val (e.apply_symm_apply y)
    rw [heq]
    exact continuous_subtype_val
  have := PaperLib.ZelevinskyLanglands.instSecondCountableTopologyGL (F := F) (n + n)
  have : SecondCountableTopology (TauCeti.upperUnitriangularGroup (Fin (n + n)) F) :=
    inferInstanceAs (SecondCountableTopology
      {x : GL (Fin (n + n)) F // x ∈ (TauCeti.upperUnitriangularGroup (Fin (n + n)) F :
        Set (GL (Fin (n + n)) F))})
  have : SecondCountableTopology S' :=
    inferInstanceAs (SecondCountableTopology
      {x : TauCeti.upperUnitriangularGroup (Fin (n + n)) F // x ∈ (S' : Set _)})
  have : LocallyCompactSpace (TauCeti.upperUnitriangularGroup (Fin (n + n)) F) :=
    GeneralLinearSatakeHecke.locallyCompactSpace_upperUnitriangular F (n + n)
  have : LocallyCompactSpace S' := hS'_closed.locallyCompactSpace
  have hS_closed_sub : IsClosed (S : Set (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n)) := hS_closed
  have : LocallyCompactSpace (AutomorphicForm.maxUnipotentSubgroup F n ×
      AutomorphicForm.maxUnipotentSubgroup F n) := by
    have hc : IsClosed (AutomorphicForm.maxUnipotentSubgroup F n : Set (GL (Fin n) F)) :=
      isClosed_maxUnipotentSubgroup F n
    have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
    have := hc.locallyCompactSpace
    infer_instance
  have : LocallyCompactSpace S := hS_closed_sub.locallyCompactSpace
  have he_tendsto : Filter.Tendsto e (Filter.cocompact S) (Filter.cocompact S') := by
    rw [Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact]
    intro K hK
    refine ⟨e.symm '' K, hK.image he_inv_cont, fun x hx hmem ↦ hx ?_⟩
    exact ⟨e x, hmem, e.symm_apply_apply x⟩
  have haux : ∀ [MeasurableSpace S'] [BorelSpace S'], Measure.map (· * s) μ_S = μ_S := by
    intro _ _
    let μ' : Measure S' := Measure.map e μ_S
    have hμ'_haar : μ'.IsHaarMeasure :=
      Measure.isHaarMeasure_map μ_S e.toMonoidHom he_cont e.surjective he_tendsto
    have hunim := unimodular_closed_subgroup_upperUnitriangular S' hS'_closed μ' (e s)
    have hmul_cont : Continuous (fun x : S' ↦ x * e s) := continuous_id.mul continuous_const
    have hstep1 : Measure.map ((fun x : S' ↦ x * e s) ∘ e) μ_S =
        Measure.map (fun x : S' ↦ x * e s) μ' :=
      (Measure.map_map hmul_cont.measurable he_cont.measurable).symm
    have hstep2 : Measure.map (e.symm ∘ ((fun x : S' ↦ x * e s) ∘ e)) μ_S =
        Measure.map e.symm (Measure.map (fun x : S' ↦ x * e s) μ') := by
      rw [← Measure.map_map he_inv_cont.measurable (hmul_cont.comp he_cont).measurable, hstep1]
    calc Measure.map (· * s) μ_S
        = Measure.map (e.symm ∘ ((fun x : S' ↦ x * e s) ∘ e)) μ_S := by
          congr 1; funext x; simp [map_mul, e.symm_apply_apply]
      _ = Measure.map e.symm (Measure.map (fun x : S' ↦ x * e s) μ') := hstep2
      _ = Measure.map e.symm μ' := by rw [hunim]
      _ = μ_S := by
          rw [Measure.map_map he_inv_cont.measurable he_cont.measurable]
          simp [Function.comp_def, e.symm_apply_apply]
  exact @haux (borel S') (@BorelSpace.mk S' _ (borel S') rfl)

end LocalFieldGroupAndUnimodular

end PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker
