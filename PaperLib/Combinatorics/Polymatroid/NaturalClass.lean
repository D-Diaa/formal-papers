/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polymatroid.NaturalMatroid

/-!
# Lifted Minor-Closed Polymatroid Classes

Polymatroid classes lifted from matroid classes via McDiarmid's natural matroid and `k`-natural
matroid (`InNatMatroidClass`, `InBoundNatMatroidClass`, `InKNatMatroidClass`), their isomorphism
invariance and minor-closedness, the simplification theorem and `k = 2` equivalence, direct-sum
closure and connectedness of excluded minors, `k`-duality closure for classes, excluded minors,
and compression-minimal excluded minors, and the compression lemma with compression-minimal
descent and decompression induction.

## Main declarations

- `Polymatroid.simplify_kNaturalMatroid_simplify_isIso`, `Polymatroid.simplify_isKPolymatroid_iff`:
  simplification bridge for `k`-natural matroids and `k`-polymatroids.
- `Polymatroid.InNatMatroidClass`, `Polymatroid.InBoundNatMatroidClass`,
  `Polymatroid.InKNatMatroidClass`: lifted classes with isomorphism and minor-closedness APIs.
- `Polymatroid.inKNatMatroidClass_iff_kNaturalMatroid_simplify`,
  `Polymatroid.inKNatMatroidClass_iff_simplify`,
  `Polymatroid.simple_of_isExcludedMinor_inKNatMatroidClass`,
  `Polymatroid.inBoundNatMatroidClass_two_iff_inKNatMatroidClass`,
  `Polymatroid.isExcludedMinor_inBoundNatMatroidClass_two_iff`: simplification and `k = 2` bridge.
- `Polymatroid.inKNatMatroidClass_disjointSum`, `Polymatroid.inKNatMatroidClass_biUnionSum`,
  `Polymatroid.connected_of_isExcludedMinor_inKNatMatroidClass`: direct-sum closure and
  connectedness of excluded minors.
- `Polymatroid.inKNatMatroidClass_kDual_iff`,
  `Polymatroid.isExcludedMinor_inKNatMatroidClass_kDual_iff`,
  `Polymatroid.IsKPolymatroid.isCompression_kDual_iff`,
  `Polymatroid.IsKPolymatroid.isDecompression_kDual_iff`,
  `Polymatroid.isCompressionMinimalExcludedMinor_inKNatMatroidClass_kDual_iff`: `k`-duality
  closure for classes, excluded minors, and compressions.
- `Polymatroid.inKNatMatroidClass_lCompress`,
  `Polymatroid.isExcludedMinor_inKNatMatroidClass_lCompress_iff`,
  `Polymatroid.exists_reflTransGen_isCompressionMinimalExcludedMinor_inKNatMatroidClass`,
  `Polymatroid.induction_on_isExcludedMinor_inKNatMatroidClass`: compression lemma and descent.
-/

@[expose] public section

open Set Function
open scoped Matroid

namespace Polymatroid

/-! ### 1. Simplification `k`-Natural Bridge -/

section SimplifyBridge
variable {α : Type*}

/-- Simplifying a polymatroid commutes with taking the simplified `k`-natural matroid up to
matroid isomorphism. -/
theorem simplify_kNaturalMatroid_simplify_isIso (P : Polymatroid α) (k : ℕ) :
    ((P.simplify.kNaturalMatroid k).simplify).IsIso (P.kNaturalMatroid k).simplify := by
  rw [P.simplify_eq_restrict]
  exact P.restrict_kNaturalMatroid_simplify_isIso k P.simplify_subset_ground
    (fun _ he h2 ↦ mem_simplify_of_two_le_rk he h2)
    (fun _ he ↦ exists_mem_simplify_parallel_of_isPoint he)

/-- A polymatroid is a `k`-polymatroid if and only if its simplification is a `k`-polymatroid. -/
@[simp] lemma simplify_isKPolymatroid_iff (P : Polymatroid α) (k : ℕ) :
    P.simplify.IsKPolymatroid k ↔ P.IsKPolymatroid k := by
  refine ⟨fun hS e he ↦ ?_, fun hP ↦ simplify_isKPolymatroid hP⟩
  by_cases h0 : P.rk {e} = 0
  · rw [h0]; exact Nat.zero_le k
  · by_cases h1 : P.rk {e} = 1
    · obtain ⟨f, hfS, hef⟩ := exists_mem_simplify_parallel_of_isPoint ⟨he, h1⟩
      have hrf := hS f hfS
      rw [P.simplify_rk_of_subset (singleton_subset_iff.mpr hfS)] at hrf
      exact hef.rk_eq.trans_le hrf
    · have heS : e ∈ P.simplify.E := mem_simplify_of_two_le_rk he (by omega)
      have hre := hS e heS
      rwa [P.simplify_rk_of_subset (singleton_subset_iff.mpr heS)] at hre

end SimplifyBridge

/-! ### 2. Lifted Polymatroid Classes -/

section LiftedClasses
universe u
variable {α β : Type u} {C : ∀ {γ : Type u}, Matroid γ → Prop} {k : ℕ}
  {P : Polymatroid α} {Q : Polymatroid β}

/-- The lifted class of polymatroids whose variable-multiplicity natural matroid lies in `C`. -/
def InNatMatroidClass (C : ∀ {γ : Type u}, Matroid γ → Prop) {α : Type u}
    (P : Polymatroid α) : Prop :=
  C P.naturalMatroid

lemma inNatMatroidClass_def (C : ∀ {γ : Type u}, Matroid γ → Prop) (P : Polymatroid α) :
    InNatMatroidClass C P ↔ C P.naturalMatroid := Iff.rfl

@[simp, grind =] lemma inNatMatroidClass_iff :
    InNatMatroidClass C P ↔ C P.naturalMatroid := Iff.rfl

lemma InNatMatroidClass.naturalMatroid (h : InNatMatroidClass C P) : C P.naturalMatroid := h

lemma IsIso.inNatMatroidClass_iff (hC : Matroid.IsMinorClosedClass C) (hPQ : P.IsIso Q) :
    InNatMatroidClass C P ↔ InNatMatroidClass C Q :=
  hC.iff_of_isIso hPQ.naturalMatroid

/-- If `C` is a minor-closed class of matroids, then `InNatMatroidClass C` is minor-closed. -/
theorem isMinorClosed_inNatMatroidClass (hC : Matroid.IsMinorClosedClass C) :
    IsMinorClosed (α := α) (InNatMatroidClass C) :=
  fun _ _ hQP hP ↦ hC hQP.naturalMatroid hP

/-- The lifted class of `k`-polymatroids whose variable-multiplicity natural matroid lies in `C`. -/
def InBoundNatMatroidClass (k : ℕ) (C : ∀ {γ : Type u}, Matroid γ → Prop) {α : Type u}
    (P : Polymatroid α) : Prop :=
  P.IsKPolymatroid k ∧ C P.naturalMatroid

lemma inBoundNatMatroidClass_def (k : ℕ) (C : ∀ {γ : Type u}, Matroid γ → Prop)
    (P : Polymatroid α) :
    InBoundNatMatroidClass k C P ↔ P.IsKPolymatroid k ∧ C P.naturalMatroid := Iff.rfl

@[simp, grind =] lemma inBoundNatMatroidClass_iff :
    InBoundNatMatroidClass k C P ↔ P.IsKPolymatroid k ∧ C P.naturalMatroid := Iff.rfl

lemma InBoundNatMatroidClass.isKPolymatroid (h : InBoundNatMatroidClass k C P) :
    P.IsKPolymatroid k := h.1

lemma InBoundNatMatroidClass.naturalMatroid (h : InBoundNatMatroidClass k C P) :
    C P.naturalMatroid := h.2

lemma InBoundNatMatroidClass.inNatMatroidClass (h : InBoundNatMatroidClass k C P) :
    InNatMatroidClass C P := h.2

lemma InBoundNatMatroidClass.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : InBoundNatMatroidClass k₁ C P) : InBoundNatMatroidClass k₂ C P :=
  ⟨h.1.mono hk, h.2⟩

lemma IsIso.inBoundNatMatroidClass_iff (hC : Matroid.IsMinorClosedClass C) (hPQ : P.IsIso Q) :
    InBoundNatMatroidClass k C P ↔ InBoundNatMatroidClass k C Q :=
  and_congr (hPQ.isKPolymatroid_iff k) (hC.iff_of_isIso hPQ.naturalMatroid)

/-- If `C` is a minor-closed class of matroids, then `InBoundNatMatroidClass k C` is minor-closed.
-/
theorem isMinorClosed_inBoundNatMatroidClass (k : ℕ) (hC : Matroid.IsMinorClosedClass C) :
    IsMinorClosed (α := α) (InBoundNatMatroidClass k C) :=
  fun _ _ hQP ⟨hPk, hPC⟩ ↦ ⟨hQP.isKPolymatroid hPk, hC hQP.naturalMatroid hPC⟩

/-- The lifted class of `k`-polymatroids whose `k`-natural matroid lies in `C`. -/
def InKNatMatroidClass (k : ℕ) (C : ∀ {γ : Type u}, Matroid γ → Prop) {α : Type u}
    (P : Polymatroid α) : Prop :=
  P.IsKPolymatroid k ∧ C (P.kNaturalMatroid k)

lemma inKNatMatroidClass_def (k : ℕ) (C : ∀ {γ : Type u}, Matroid γ → Prop)
    (P : Polymatroid α) :
    InKNatMatroidClass k C P ↔ P.IsKPolymatroid k ∧ C (P.kNaturalMatroid k) := Iff.rfl

@[simp, grind =] lemma inKNatMatroidClass_iff :
    InKNatMatroidClass k C P ↔ P.IsKPolymatroid k ∧ C (P.kNaturalMatroid k) := Iff.rfl

lemma InKNatMatroidClass.isKPolymatroid (h : InKNatMatroidClass k C P) :
    P.IsKPolymatroid k := h.1

lemma InKNatMatroidClass.kNaturalMatroid (h : InKNatMatroidClass k C P) :
    C (P.kNaturalMatroid k) := h.2

lemma IsIso.inKNatMatroidClass_iff (hC : Matroid.IsMinorClosedClass C) (hPQ : P.IsIso Q) :
    InKNatMatroidClass k C P ↔ InKNatMatroidClass k C Q :=
  and_congr (hPQ.isKPolymatroid_iff k) (hC.iff_of_isIso (hPQ.kNaturalMatroid k))

/-- For a minor-closed matroid class `C`, every polymatroid in `InKNatMatroidClass k C` also lies
in `InBoundNatMatroidClass k C`. -/
lemma InKNatMatroidClass.inBoundNatMatroidClass (hC : Matroid.IsMinorClosedClass C)
    (h : InKNatMatroidClass k C P) : InBoundNatMatroidClass k C P := by
  refine ⟨h.1, ?_⟩
  let R : Set (α × Fin k) := {p | p.1 ∈ P.E ∧ p.2.1 < P.rk {p.1}}
  have hRE : R ⊆ (P.kNaturalMatroid k).E := fun p hp ↦ by
    rw [kNaturalMatroid_ground]; exact mem_kLift_iff.mpr hp.1
  obtain ⟨D, -, hD⟩ := (Matroid.restrict_isRestriction _ R hRE).exists_eq_delete
  have hmin : ((P.kNaturalMatroid k) ↾ R) ≤m P.kNaturalMatroid k :=
    hD ▸ by simpa using Matroid.contract_delete_isMinor (P.kNaturalMatroid k) ∅ D
  exact hC ⟨(P.kNaturalMatroid k) ↾ R, hmin,
    h.1.naturalMatroid_isIso_kNaturalMatroid_restrict.symm⟩ h.2

/-- If `C` is a minor-closed class of matroids, then `InKNatMatroidClass k C` is minor-closed. -/
theorem isMinorClosed_inKNatMatroidClass (k : ℕ) (hC : Matroid.IsMinorClosedClass C) :
    IsMinorClosed (α := α) (InKNatMatroidClass k C) :=
  fun _ _ hQP ⟨hPk, hPC⟩ ↦
    ⟨hQP.isKPolymatroid hPk, hC.of_isMinor (hPk.isMinor_kNaturalMatroid hQP) hPC⟩

end LiftedClasses

/-! ### 3. Simplification Theorem and `k = 2` Equivalence -/

section Simplification
universe u
variable {α : Type u} {C : ∀ {γ : Type u}, Matroid γ → Prop} {k : ℕ} {P : Polymatroid α}
  (hC : Matroid.IsMinorClosedClass C)
  (hSimple : ∀ {γ : Type u} {N : Matroid γ},
    N.Finite → Matroid.IsExcludedMinorOf C N → N.Simple)
include hC hSimple

private lemma mem_class_simplify_iff {γ : Type u} (M : Matroid γ) [M.Finite] :
    C M.simplify ↔ C M := by
  refine ⟨fun hS ↦ by_contra fun hnot ↦ ?_, hC.of_isMinor M.simplify_isMinor⟩
  obtain ⟨N, hNM, hNex⟩ := hC.exists_isExcludedMinorOf_of_not.mp hnot
  have hNfin : N.Finite := ⟨M.ground_finite.subset hNM.subset⟩
  have : N.Simple := hSimple hNfin hNex
  have hSmin : M.simplify.HasIsoMinor N :=
    Matroid.hasIsoMinor_simplify_iff_of_simple.mpr hNM.hasIsoMinor
  exact hNex.1 (hC hSmin hS)

/-- If `C` is minor-closed with exclusively simple finite excluded minors, membership in
`InKNatMatroidClass k C` depends only on the simplified `k`-natural matroid. -/
theorem inKNatMatroidClass_iff_kNaturalMatroid_simplify :
    InKNatMatroidClass k C P ↔ P.IsKPolymatroid k ∧ C (P.kNaturalMatroid k).simplify := by
  rw [inKNatMatroidClass_iff, mem_class_simplify_iff hC hSimple]

/-- If `C` is minor-closed with exclusively simple finite excluded minors, a polymatroid belongs to
`InKNatMatroidClass k C` iff its simplification `P.simplify` belongs to `InKNatMatroidClass k C`.
-/
theorem inKNatMatroidClass_iff_simplify :
    InKNatMatroidClass k C P ↔ InKNatMatroidClass k C P.simplify := by
  rw [inKNatMatroidClass_iff_kNaturalMatroid_simplify hC hSimple,
    inKNatMatroidClass_iff_kNaturalMatroid_simplify hC hSimple, simplify_isKPolymatroid_iff]
  exact and_congr_right fun _ ↦
    (hC.iff_of_isIso (simplify_kNaturalMatroid_simplify_isIso P k)).symm

/-- **Simplification Theorem**: if `C` is a minor-closed class of matroids whose finite excluded
minors are all simple, then every excluded minor for `InKNatMatroidClass k C` is simple (has no
loops and no nontrivial parallel classes of points). -/
theorem simple_of_isExcludedMinor_inKNatMatroidClass
    (hEx : IsExcludedMinor (InKNatMatroidClass k C) P) : P.Simple := by
  rw [← simplify_eq_self_iff]
  by_contra hne
  exact hEx.1 ((inKNatMatroidClass_iff_simplify hC hSimple).mpr (hEx.2 P.simplify_isMinor hne))

/-- For `k = 2` and any minor-closed matroid class `C` whose finite excluded minors are all simple,
`InBoundNatMatroidClass 2 C` and `InKNatMatroidClass 2 C` coincide. -/
theorem inBoundNatMatroidClass_two_iff_inKNatMatroidClass (P : Polymatroid α) :
    InBoundNatMatroidClass 2 C P ↔ InKNatMatroidClass 2 C P := by
  simp only [inBoundNatMatroidClass_iff, inKNatMatroidClass_iff]
  refine and_congr_right fun hP ↦ ?_
  rw [← mem_class_simplify_iff hC hSimple P.naturalMatroid,
    ← mem_class_simplify_iff hC hSimple (P.kNaturalMatroid 2)]
  exact (hC.iff_of_isIso hP.twoNaturalMatroid_simplify_isIso_naturalMatroid_simplify).symm

/-- Consequently, for `k = 2` and any minor-closed matroid class `C` with simple finite excluded
minors, `InBoundNatMatroidClass 2 C` and `InKNatMatroidClass 2 C` have the exact same excluded
minors. -/
theorem isExcludedMinor_inBoundNatMatroidClass_two_iff (P : Polymatroid α) :
    IsExcludedMinor (InBoundNatMatroidClass 2 C) P ↔
      IsExcludedMinor (InKNatMatroidClass 2 C) P := by
  have hEq : (InBoundNatMatroidClass 2 C : Polymatroid α → Prop) = InKNatMatroidClass 2 C :=
    funext fun Q ↦ propext (inBoundNatMatroidClass_two_iff_inKNatMatroidClass hC hSimple Q)
  rw [hEq]

end Simplification

/-! ### 4. Connectedness and Direct-Sum Closure -/

section Connectedness
universe u
variable {α : Type u} {C : ∀ {γ : Type u}, Matroid γ → Prop} {k : ℕ} {P : Polymatroid α}
  (hC : Matroid.IsMinorClosedClass C)
  (hConn : ∀ {γ : Type u} {N : Matroid γ},
    N.Finite → Matroid.IsExcludedMinorOf C N → N.Connected)
include hC hConn

private lemma mem_class_disjointSum_of_connected {γ : Type u} {M₁ M₂ : Matroid γ}
    [M₁.Finite] [M₂.Finite] (h : Disjoint M₁.E M₂.E) (h₁ : C M₁) (h₂ : C M₂) :
    C (M₁.disjointSum M₂ h) := by
  have : (M₁.disjointSum M₂ h).Finite :=
    ⟨by rw [Matroid.disjointSum_ground_eq]; exact M₁.ground_finite.union M₂.ground_finite⟩
  by_contra hnot
  obtain ⟨N, hNM, hNex⟩ := hC.exists_isExcludedMinorOf_of_not.mp hnot
  have hNfin : N.Finite := ⟨(M₁.disjointSum M₂ h).ground_finite.subset hNM.subset⟩
  have : N.Connected := hConn hNfin hNex
  rcases Matroid.exists_isMinor_disjointSum_of_connected h hNM with hNM₁ | hNM₂
  · exact hNex.1 (hC.of_isMinor hNM₁ h₁)
  · exact hNex.1 (hC.of_isMinor hNM₂ h₂)

/-- If `C` is minor-closed and every finite excluded minor of `C` is connected, then
`InKNatMatroidClass k C` is closed under internal disjoint direct sums. -/
theorem inKNatMatroidClass_disjointSum {P₁ P₂ : Polymatroid α} (h : Disjoint P₁.E P₂.E)
    (h₁ : InKNatMatroidClass k C P₁) (h₂ : InKNatMatroidClass k C P₂) :
    InKNatMatroidClass k C (P₁.disjointSum P₂ h) := by
  refine ⟨h₁.1.disjointSum h₂.1 h, ?_⟩
  rw [disjointSum_kNaturalMatroid]
  exact mem_class_disjointSum_of_connected hC hConn _ h₁.2 h₂.2

/-- If `C` is minor-closed and every finite excluded minor of `C` is connected, then
`InKNatMatroidClass k C` is closed under nonempty finite indexed direct sums `biUnionSum`. -/
theorem inKNatMatroidClass_biUnionSum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Polymatroid α) (h : Set.PairwiseDisjoint (s : Set ι) (fun i ↦ (f i).E))
    (hf : ∀ i ∈ s, InKNatMatroidClass k C (f i)) :
    InKNatMatroidClass k C (biUnionSum s f h) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert i t hi ih =>
    by_cases ht : t.Nonempty
    · rw [biUnionSum_insert hi f h]
      exact inKNatMatroidClass_disjointSum hC hConn _
        (hf i (Finset.mem_insert_self i t))
        (ih ht (h.subset (by simp)) fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    · obtain rfl : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have hEq : biUnionSum (insert i ∅) f h = f i :=
        Polymatroid.ext (by simp) fun X _ ↦ by simp
      rw [hEq]
      exact hf i (Finset.mem_insert_self i ∅)

/-- **Connectedness of Excluded Minors**: if `C` is minor-closed and every finite excluded minor of
`C` is connected, then every excluded minor for `InKNatMatroidClass k C` is connected. -/
theorem connected_of_isExcludedMinor_inKNatMatroidClass
    (hEx : IsExcludedMinor (InKNatMatroidClass k C) P) : P.Connected := by
  intro P₁ P₂ h ⟨a, ha⟩ ⟨b, hb⟩ hIso
  have hExS : IsExcludedMinor (InKNatMatroidClass k C) (P₁.disjointSum P₂ h) :=
    (hIso.isExcludedMinor_iff (fun h' ↦ h'.inKNatMatroidClass_iff hC)).mp hEx
  have hne₁ : P₁ ≠ P₁.disjointSum P₂ h := fun heq ↦
    h.notMem_of_mem_right hb (heq.symm ▸ (by rw [disjointSum_ground]; exact Or.inr hb))
  have hne₂ : P₂ ≠ P₁.disjointSum P₂ h := fun heq ↦
    h.notMem_of_mem_left ha (heq.symm ▸ (by rw [disjointSum_ground]; exact Or.inl ha))
  exact hExS.1 (inKNatMatroidClass_disjointSum hC hConn h
    (hExS.2 (isMinor_disjointSum_left P₁ P₂ h) hne₁)
    (hExS.2 (isMinor_disjointSum_right P₁ P₂ h) hne₂))

end Connectedness

/-! ### 5. `k`-Duality Closure and Compression Duality -/

section KDuality
universe u
variable {α : Type u} {C : ∀ {γ : Type u}, Matroid γ → Prop} {k : ℕ} {P Q : Polymatroid α}

/-- If `C` is dual-closed on finite matroids, then `InKNatMatroidClass k C` is closed under
`k`-duality. -/
theorem inKNatMatroidClass_kDual_iff (hDual : Matroid.IsDualClosedClass C)
    (hP : P.IsKPolymatroid k) :
    InKNatMatroidClass k C (P.kDual hP) ↔ InKNatMatroidClass k C P := by
  simp only [inKNatMatroidClass_iff, kDual_isKPolymatroid hP, hP, true_and,
    hP.kDual_kNaturalMatroid]
  refine ⟨fun h ↦ ?_, hDual inferInstance⟩
  simpa only [Matroid.dual_dual] using hDual inferInstance h

/-- If `C` is dual-closed on finite matroids, then the `k`-dual of a `k`-polymatroid is an excluded
minor for `InKNatMatroidClass k C` iff the original polymatroid is. -/
theorem isExcludedMinor_inKNatMatroidClass_kDual_iff (hDual : Matroid.IsDualClosedClass C)
    (hP : P.IsKPolymatroid k) :
    IsExcludedMinor (InKNatMatroidClass k C) (P.kDual hP) ↔
      IsExcludedMinor (InKNatMatroidClass k C) P :=
  ⟨fun h ↦ by
    simpa only [kDual_kDual] using
      h.kDual (fun _ hR ↦ (inKNatMatroidClass_kDual_iff hDual hR).mpr) (kDual_isKPolymatroid hP),
   fun h ↦ h.kDual (fun _ hR ↦ (inKNatMatroidClass_kDual_iff hDual hR).mpr) hP⟩

/-- `k`-duality exchanges `l`-compression with `(k - l)`-compression on `k`-polymatroids. -/
theorem IsKPolymatroid.isLCompression_kDual_iff (hP : P.IsKPolymatroid k)
    (hQ : Q.IsKPolymatroid k) (l : ℕ) :
    IsLCompression k (k - l) (Q.kDual hQ) (P.kDual hP) ↔ IsLCompression k l Q P := by
  have hbounds : (1 ≤ k - l ∧ k - l ≤ k - 1) ↔ (1 ≤ l ∧ l ≤ k - 1) := by omega
  simp only [isLCompression_def, kDual_ground]
  refine ⟨fun ⟨h1, h2, e, he, hEq⟩ ↦ ?_, fun ⟨h1, h2, e, he, hEq⟩ ↦ ?_⟩
  · have hl : 1 ≤ l ∧ l ≤ k - 1 := hbounds.mp ⟨h1, h2⟩
    refine ⟨hl.1, hl.2, e, he, ?_⟩
    rw [← hP.kDual_lCompress e (by omega)] at hEq
    exact (kDual_eq_iff hQ (P.lCompress_isKPolymatroid e l hP)).mp hEq
  · have hkl : 1 ≤ k - l ∧ k - l ≤ k - 1 := hbounds.mpr ⟨h1, h2⟩
    refine ⟨hkl.1, hkl.2, e, he, ?_⟩
    rw [← hP.kDual_lCompress e (by omega)]
    exact (kDual_eq_iff hQ (P.lCompress_isKPolymatroid e l hP)).mpr hEq

/-- `k`-duality preserves the compression relation on `k`-polymatroids. -/
theorem IsKPolymatroid.isCompression_kDual_iff (hP : P.IsKPolymatroid k)
    (hQ : Q.IsKPolymatroid k) :
    IsCompression k (Q.kDual hQ) (P.kDual hP) ↔ IsCompression k Q P := by
  refine ⟨fun ⟨l, hl⟩ ↦ ⟨k - l, ?_⟩,
    fun ⟨l, hl⟩ ↦ ⟨k - l, (hP.isLCompression_kDual_iff hQ l).mpr hl⟩⟩
  have hsub : k - (k - l) = l := by have := hl.1; have := hl.2.1; omega
  exact (hP.isLCompression_kDual_iff hQ (k - l)).mp (hsub.symm ▸ hl)

/-- `k`-duality preserves the decompression relation on `k`-polymatroids. -/
theorem IsKPolymatroid.isDecompression_kDual_iff (hP : P.IsKPolymatroid k)
    (hQ : Q.IsKPolymatroid k) :
    IsDecompression k (P.kDual hP) (Q.kDual hQ) ↔ IsDecompression k P Q :=
  hP.isCompression_kDual_iff hQ

/-- If `C` is dual-closed on finite matroids, then `k`-duality preserves compression-minimal
excluded minors of `InKNatMatroidClass k C`. -/
theorem isCompressionMinimalExcludedMinor_inKNatMatroidClass_kDual_iff
    (hDual : Matroid.IsDualClosedClass C) (hP : P.IsKPolymatroid k) :
    IsCompressionMinimalExcludedMinor k (InKNatMatroidClass k C) (P.kDual hP) ↔
      IsCompressionMinimalExcludedMinor k (InKNatMatroidClass k C) P := by
  suffices ∀ {R : Polymatroid α} (hR : R.IsKPolymatroid k),
      IsCompressionMinimalExcludedMinor k (InKNatMatroidClass k C) R →
      IsCompressionMinimalExcludedMinor k (InKNatMatroidClass k C) (R.kDual hR) from
    ⟨fun h ↦ by simpa only [kDual_kDual] using this (kDual_isKPolymatroid hP) h, this hP⟩
  intro R hR ⟨hExR, hCompR⟩
  refine ⟨(isExcludedMinor_inKNatMatroidClass_kDual_iff hDual hR).mpr hExR, fun Q hQcomp ↦ ?_⟩
  have hQk : Q.IsKPolymatroid k := hQcomp.isKPolymatroid (kDual_isKPolymatroid hR)
  have hQ'comp : IsCompression k (Q.kDual hQk) R := by
    rw [← hR.isCompression_kDual_iff (kDual_isKPolymatroid hQk), kDual_kDual]
    exact hQcomp
  exact (inKNatMatroidClass_kDual_iff hDual hQk).mp (hCompR (Q.kDual hQk) hQ'comp)

end KDuality

/-! ### 6. Compression Lemma and Compression-Minimal Descent -/

section Compression
universe u
variable {α : Type u} {C : ∀ {γ : Type u}, Matroid γ → Prop} {k : ℕ} {P : Polymatroid α}
  (hC : Matroid.IsMinorClosedClass C)
include hC

/-- If `C` is a minor-closed class of matroids, then `InKNatMatroidClass k C` is closed under
elementary `l`-compression for every `e : α` and `l : ℕ`. -/
theorem inKNatMatroidClass_lCompress (hP : InKNatMatroidClass k C P) (e : α) (l : ℕ) :
    InKNatMatroidClass k C (P.lCompress e l) := by
  by_cases he : e ∈ P.E
  · by_cases hl : l ≤ k
    · refine ⟨P.lCompress_isKPolymatroid e l hP.1, ?_⟩
      rw [hP.1.lCompress_kNaturalMatroid he (kFiberPrefix_subset_kFiber k e l)
        (kFiberPrefix_ncard e hl)]
      exact hC.of_isMinor (Matroid.contract_delete_isMinor _ _ _) hP.2
    · rw [P.lCompress_of_rk_le e ((hP.1 e he).trans (by omega))]
      exact isMinorClosed_inKNatMatroidClass k hC (P.contract_isMinor {e}) hP
  · rwa [P.lCompress_of_notMem he l]

/-- **Compression Lemma**: if `C` is minor-closed and `P` is an excluded minor for
`InKNatMatroidClass k C`, then any elementary `l`-compression `P.lCompress e l` is an excluded
minor for `InKNatMatroidClass k C` iff it lies outside `InKNatMatroidClass k C`. -/
theorem isExcludedMinor_inKNatMatroidClass_lCompress_iff
    (hEx : IsExcludedMinor (InKNatMatroidClass k C) P) (e : α) (l : ℕ) :
    IsExcludedMinor (InKNatMatroidClass k C) (P.lCompress e l) ↔
      ¬ InKNatMatroidClass k C (P.lCompress e l) := by
  have hMC := isMinorClosed_inKNatMatroidClass (α := α) k hC
  rw [isExcludedMinor_iff_forall_elem hMC]
  refine ⟨And.left, fun hnot ↦ ⟨hnot, fun f hf ↦ ?_⟩⟩
  rw [lCompress_ground] at hf
  have hne : e ∉ ({f} : Set α) := fun h ↦ hf.2 (mem_singleton_iff.mp h).symm
  have hElem := ((isExcludedMinor_iff_forall_elem hMC P).mp hEx).2 f hf.1
  rw [P.lCompress_delete_comm hne l, P.lCompress_contract_comm hne l]
  exact ⟨inKNatMatroidClass_lCompress hC hElem.1 e l,
    inKNatMatroidClass_lCompress hC hElem.2 e l⟩

/-- Every excluded minor for `InKNatMatroidClass k C` (with `C` minor-closed) descends via a finite
sequence of high-rank excluded-minor compressions to a compression-minimal excluded minor. -/
theorem exists_reflTransGen_isCompressionMinimalExcludedMinor_inKNatMatroidClass
    (hEx : IsExcludedMinor (InKNatMatroidClass k C) P) :
    ∃ Q : Polymatroid α,
      Relation.ReflTransGen (IsExcludedMinorCompressionStep k (InKNatMatroidClass k C)) P Q ∧
        IsCompressionMinimalExcludedMinor k (InKNatMatroidClass k C) Q :=
  exists_reflTransGen_isCompressionMinimalExcludedMinor
    (fun _ _ _ hEx' _ _ _ _ hnot ↦
      (isExcludedMinor_inKNatMatroidClass_lCompress_iff hC hEx' _ _).mpr hnot) hEx

/-- Decompression induction principle for excluded minors of `InKNatMatroidClass k C` (`C`
minor-closed): a property holding on all compression-minimal excluded minors and preserved under
high-rank excluded-minor decompression holds for every excluded minor. -/
theorem induction_on_isExcludedMinor_inKNatMatroidClass {Motive : Polymatroid α → Prop}
    (hbase : ∀ ⦃Q : Polymatroid α⦄,
      IsCompressionMinimalExcludedMinor k (InKNatMatroidClass k C) Q → Motive Q)
    (hstep : ∀ ⦃P Q : Polymatroid α⦄,
      IsExcludedMinor (InKNatMatroidClass k C) P →
      IsExcludedMinor (InKNatMatroidClass k C) Q →
      IsHighRankCompression k Q P → Motive Q → Motive P)
    (hEx : IsExcludedMinor (InKNatMatroidClass k C) P) : Motive P :=
  isExcludedMinor_compression_induction
    (fun _ _ _ hEx' _ _ _ _ hnot ↦
      (isExcludedMinor_inKNatMatroidClass_lCompress_iff hC hEx' _ _).mpr hnot)
    hbase hstep hEx

end Compression

/-! ### 7. Non-Vacuity, Non-Tautology, and Separation Witnesses -/

section Witnesses
universe u

private lemma isBinary_of_ground_ncard_lt_four {γ : Type u} (M : Matroid γ) [M.Finite]
    (hcard : M.E.ncard < 4) : M.IsBinary := by
  rw [Matroid.isBinary_iff_not_hasIsoMinor_unif_two_four]
  rintro ⟨M', hM', ⟨e⟩⟩
  have h4 : M'.E.ncard = 4 := by
    have h1 := e.ncard_image Subset.rfl
    rw [e.image_ground, Matroid.unif_ground, ncard_univ, Nat.card_fin] at h1
    exact h1.symm
  have hle : M'.E.ncard ≤ M.E.ncard := ncard_le_ncard hM'.subset M.ground_finite
  omega

private lemma not_isBinary_kNaturalMatroid_of_rk_two {α : Type u} {P : Polymatroid α} {k : ℕ}
    {R : Set (α × Fin k)} (hR : R ⊆ kLift k P.E)
    (hP2 : ∀ A ⊆ P.E, A.Nonempty → P.rk A = 2)
    (hPne : P.E.Nonempty) (f : ((P.kNaturalMatroid k) ↾ R).E ≃ (Matroid.unif 2 4).E) :
    ¬ (P.kNaturalMatroid k).IsBinary := by
  have hRE : R ⊆ (P.kNaturalMatroid k).E := kNaturalMatroid_ground P k ▸ hR
  have hIso : ((P.kNaturalMatroid k) ↾ R).Iso (Matroid.unif 2 4) := by
    refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
    have hIR : ((↑) '' I : Set (α × Fin k)) ⊆ R := by
      rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
    have hIsub : ((↑) '' I : Set (α × Fin k)) ⊆ kLift k P.E := hIR.trans hR
    have hIfin : ((↑) '' I : Set (α × Fin k)).Finite :=
      (kLift_finite P.finite_ground k).subset hIsub
    have hcard : (((↑) '' (f '' I) : Set (Fin 4)).encard) =
        (((↑) '' I : Set (α × Fin k)).ncard : ℕ∞) := by
      have h1 : (((↑) '' (f '' I) : Set (Fin 4)).ncard) =
          ((↑) '' I : Set (α × Fin k)).ncard := by
        rw [ncard_image_of_injective _ Subtype.val_injective,
          ncard_image_of_injective _ f.injective,
          ncard_image_of_injective _ Subtype.val_injective]
      rw [← (Set.toFinite _).cast_ncard_eq, h1]
    rw [Matroid.restrict_indep_iff, kNaturalMatroid_indep_iff, Matroid.unif_indep_iff,
      and_iff_left hIR, and_iff_right hIsub, hcard, Nat.cast_le]
    refine ⟨fun hall ↦ ?_, fun hle A hA ↦ ?_⟩
    · have h' := hall P.E Subset.rfl
      rwa [inter_eq_self_of_subset_left hIsub, hP2 P.E Subset.rfl hPne] at h'
    · rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp
      · rw [hP2 A hA hAne]; exact (ncard_le_ncard inter_subset_left hIfin).trans hle
  obtain ⟨D, -, hD⟩ := (Matroid.restrict_isRestriction _ R hRE).exists_eq_delete
  have hmin : ((P.kNaturalMatroid k) ↾ R) ≤m P.kNaturalMatroid k :=
    hD ▸ by simpa using Matroid.contract_delete_isMinor (P.kNaturalMatroid k) ∅ D
  exact Matroid.isBinary_iff_not_hasIsoMinor_unif_two_four.not.mpr
    (not_not.mpr ⟨(P.kNaturalMatroid k) ↾ R, hmin, ⟨hIso⟩⟩)

/-- Non-vacuity witness for `InKNatMatroidClass`, `InBoundNatMatroidClass`, and `InNatMatroidClass`
with the binary matroid class on any nontrivial carrier `α` for all `1 ≤ k`: `singleton a 1` lies
in all three classes. -/
theorem exists_inKNatMatroidClass_isBinary (α : Type u) [Nontrivial α] {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧
      InKNatMatroidClass k (fun {_} M ↦ M.IsBinary) P ∧
      InBoundNatMatroidClass k (fun {_} M ↦ M.IsBinary) P ∧
      InNatMatroidClass (fun {_} M ↦ M.IsBinary) P := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  let P : Polymatroid α := singleton a 1
  have hPk : P.IsKPolymatroid k := (isKPolymatroid_singleton_iff k a 1).mpr hk
  have hS : P.Simple := ⟨fun e ⟨he, hrk⟩ ↦ by
      obtain rfl : e = a := mem_singleton_iff.mp he; simp [P] at hrk,
    fun e f he hf _ ↦ (mem_singleton_iff.mp he.1).trans (mem_singleton_iff.mp hf.1).symm⟩
  have hcard : ((P.kNaturalMatroid k).simplify).E.ncard = 1 := by
    rw [hS.kNaturalMatroid_simplify_ncard hk]
    have h1 : {e ∈ P.E | P.rk {e} = 1} = {a} := by
      ext x; simp only [P, singleton_ground, mem_singleton_iff]
      exact ⟨And.left, fun h ↦ ⟨h, by rw [h, singleton_rk_self]⟩⟩
    have h2 : {e ∈ P.E | 2 ≤ P.rk {e}} = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      obtain rfl : x = a := mem_singleton_iff.mp hx.1; exact absurd hx.2 (by simp [P])
    rw [h1, h2, ncard_singleton, ncard_empty, mul_zero, add_zero]
  have hK : InKNatMatroidClass k (fun {_} M ↦ M.IsBinary) P :=
    ⟨hPk, (Matroid.isBinary_simplify_iff _).mp (isBinary_of_ground_ncard_lt_four _ (by omega))⟩
  have hB := hK.inBoundNatMatroidClass Matroid.isMinorClosedClass_isBinary
  exact ⟨P, ⟨a, mem_singleton a⟩, hK, hB, hB.inNatMatroidClass⟩

/-- Non-tautology and separation witness for `InKNatMatroidClass` with the binary matroid class on
any nontrivial carrier `α` for `4 ≤ k`: `singleton a 2` is a `k`-polymatroid belonging to
`InBoundNatMatroidClass k` yet outside `InKNatMatroidClass k`. -/
theorem exists_isKPolymatroid_not_inKNatMatroidClass_isBinary (α : Type u) [Nontrivial α]
    {k : ℕ} (hk : 4 ≤ k) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ P.IsKPolymatroid k ∧
      InBoundNatMatroidClass k (fun {_} M ↦ M.IsBinary) P ∧
      ¬ InKNatMatroidClass k (fun {_} M ↦ M.IsBinary) P := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  let P : Polymatroid α := singleton a 2
  have hPk : P.IsKPolymatroid k := (isKPolymatroid_singleton_iff k a 2).mpr (by omega)
  have hNatBin : P.naturalMatroid.IsBinary := isBinary_of_ground_ncard_lt_four _ <| by
    rw [naturalMatroid_ground, singleton_ground, natLift_singleton_ncard]; simp [P]
  let f : ((P.kNaturalMatroid k) ↾ kFiberPrefix k a 4).E ≃ (Matroid.unif 2 4).E :=
    { toFun := fun ⟨⟨_, i⟩, hi⟩ ↦ ⟨⟨i.1, hi.2⟩, trivial⟩
      invFun := fun ⟨j, _⟩ ↦ ⟨(a, ⟨j.1, lt_of_lt_of_le j.2 hk⟩), ⟨rfl, j.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, hi⟩ ↦ Subtype.ext <| Prod.ext hi.1.symm (Fin.ext rfl)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hnotBin : ¬ (P.kNaturalMatroid k).IsBinary :=
    not_isBinary_kNaturalMatroid_of_rk_two
      (by rw [singleton_ground, kLift_singleton]; exact kFiberPrefix_subset_kFiber k a 4)
      (fun A hA hne ↦ (subset_singleton_iff_eq.mp hA).elim
        (fun h ↦ absurd (h ▸ hne) Set.not_nonempty_empty) fun h ↦ h ▸ singleton_rk_self a 2)
      ⟨a, mem_singleton a⟩ f
  exact ⟨P, ⟨a, mem_singleton a⟩, hPk, ⟨hPk, hNatBin⟩, fun hK ↦ hnotBin hK.2⟩

/-- Non-tautology witness for `InNatMatroidClass` and `InBoundNatMatroidClass` with the binary
matroid class on any nontrivial carrier `α` for `2 ≤ k`: `uniformOn {a, b} _ 2 2` is a
`k`-polymatroid whose natural matroid is isomorphic to `unif 2 4`. -/
theorem exists_not_inNatMatroidClass_isBinary (α : Type u) [Nontrivial α] {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ P.IsKPolymatroid k ∧
      ¬ InNatMatroidClass (fun {_} M ↦ M.IsBinary) P ∧
      ¬ InBoundNatMatroidClass k (fun {_} M ↦ M.IsBinary) P := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  let P : Polymatroid α := uniformOn {a, b} hfin 2 2
  have hP2 : P.IsKPolymatroid 2 := uniformOn_isKPolymatroid {a, b} hfin 2 2
  have hrk2 : ∀ A ⊆ P.E, A.Nonempty → P.rk A = 2 := fun A hA ⟨x, hxA⟩ ↦ by
    have hle : P.rk A ≤ 2 := (P.rk_le_r A).trans_eq (by rw [uniformOn_r, ncard_pair hab]; rfl)
    have hx2 : P.rk {x} = 2 := by
      rw [uniformOn_rk_of_subset hfin 2 2 (singleton_subset_iff.mpr (hA hxA)), ncard_singleton]
      rfl
    have hge : 2 ≤ P.rk A := hx2 ▸ P.rk_mono (singleton_subset_iff.mpr hxA)
    omega
  have hR_eq :
      {p : α × Fin 2 | p.1 ∈ P.E ∧ p.2.1 < P.rk {p.1}} = (P.kNaturalMatroid 2).E := by
    ext p; rw [kNaturalMatroid_ground, mem_kLift_iff]
    exact ⟨And.left, fun hp ↦ ⟨hp, by
      rw [hrk2 {p.1} (singleton_subset_iff.mpr hp) (singleton_nonempty _)]; exact p.2.2⟩⟩
  have hNatIso : P.naturalMatroid.IsIso (P.kNaturalMatroid 2) := by
    simpa only [hR_eq, Matroid.restrict_ground_eq_self] using
      hP2.naturalMatroid_isIso_kNaturalMatroid_restrict
  let f : ((P.kNaturalMatroid 2) ↾ kLift 2 P.E).E ≃ (Matroid.unif 2 4).E :=
    { toFun := fun ⟨⟨x, i⟩, _⟩ ↦
        ⟨⟨if x = a then i.1 else i.1 + 2, by split_ifs <;> omega⟩, trivial⟩
      invFun := fun ⟨j, _⟩ ↦
        if hj : j.1 < 2 then ⟨(a, ⟨j.1, hj⟩), mem_kLift_iff.mpr (mem_insert a {b})⟩
        else ⟨(b, ⟨j.1 - 2, by omega⟩), mem_kLift_iff.mpr (mem_insert_of_mem a rfl)⟩
      left_inv := fun ⟨⟨x, i⟩, hx⟩ ↦ by
        rcases mem_kLift_iff.mp hx with hxa | hxb
        · change x = a at hxa; subst hxa; simp [i.2]
        · change x = b at hxb; have hnot : ¬ i.1 + 2 < 2 := by omega
          apply Subtype.ext; apply Prod.ext
          · simp only [hxb, hab.symm, ↓reduceIte, hnot, ↓reduceDIte]
          · apply Fin.ext; simp only [hxb, hab.symm, ↓reduceIte, hnot, ↓reduceDIte]; omega
      right_inv := fun ⟨j, _⟩ ↦ by
        by_cases hj : j.1 < 2
        · simp [hj]
        · apply Subtype.ext; apply Fin.ext
          simp only [hj, ↓reduceDIte, hab.symm, ↓reduceIte]; omega }
  have hnotBin : ¬ P.naturalMatroid.IsBinary := fun hbin ↦
    not_isBinary_kNaturalMatroid_of_rk_two Subset.rfl hrk2 ⟨a, mem_insert a {b}⟩ f
      (hNatIso.isBinary_iff.mp hbin)
  exact ⟨P, ⟨a, mem_insert a {b}⟩, hP2.mono hk, hnotBin, fun hB ↦ hnotBin hB.2⟩

end Witnesses

end Polymatroid
