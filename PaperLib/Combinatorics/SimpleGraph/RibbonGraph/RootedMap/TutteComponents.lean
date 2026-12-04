module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.TutteEquation

/-!
# Root-Relabeling and Two-Component Decomposition for Rooted Orientable Maps

This module provides the root-relabeling invariance and two-component edge-splitting machinery
used in the Tutte root-edge deletion recurrence:

* `PaperLib.RootedMap.LabeledMarkedMapAt`: labeled cellular genus-`g` maps with an arbitrary
  designated root dart `u : Fin (2 * n)` and `card_labeledMarkedMapAt` showing cardinality
  independence of `u`.
* `PaperLib.RootedMap.splitDartEquiv` and `PaperLib.RootedMap.joinPerm`: canonical decomposition of
  two-component dart ribbon graphs along a proper edge subset `A : Finset (Fin n)`.
-/

public section

namespace PaperLib.RootedMap

open Equiv TauCeti
open scoped Nat

/-! ### 1. Arbitrary-Root Marked Maps and Root-Relabeling Invariance -/

section RootRelabeling

/-- A labeled cellular genus-`g` map on `n ≥ 1` edges with root dart `u : Fin (2 * n)` of face
degree `d₀` and additional marked darts on `S : Finset ℕ` pairwise distinct faces (all distinct from
`faceOf u`) with prescribed degrees `ds i`. -/
@[ext]
structure LabeledMarkedMapAt (g n : ℕ) (S : Finset ℕ) (u : Fin (2 * n))
    (d₀ : ℕ) (ds : ℕ → ℕ) : Type where
  /-- Dart rotation permutation on `Fin (2 * n)`. -/
  rot : Perm (Fin (2 * n))
  /-- Marked darts for the additional distinguished faces indexed by `S`. -/
  marks : S → Fin (2 * n)
  /-- Cellular genus-`g` condition on `rot`. -/
  isCellular : IsCellularDartRotation g n rot
  /-- Root face degree at `u` equals `d₀`. -/
  rootFaceDegree : (dartRibbonGraph n rot).faceDegree ((dartRibbonGraph n rot).faceOf u) = d₀
  /-- Marked faces are distinct from the root face at `u`. -/
  marks_ne_root : ∀ i : S,
    (dartRibbonGraph n rot).faceOf (marks i) ≠ (dartRibbonGraph n rot).faceOf u
  /-- Marked faces are pairwise distinct. -/
  marks_inj : ∀ i j : S,
    (dartRibbonGraph n rot).faceOf (marks i) = (dartRibbonGraph n rot).faceOf (marks j) → i = j
  /-- Marked face degrees match `ds`. -/
  marks_degree : ∀ i : S,
    (dartRibbonGraph n rot).faceDegree ((dartRibbonGraph n rot).faceOf (marks i)) = ds i.1

noncomputable instance instFiniteLabeledMarkedMapAt (g n : ℕ) (S : Finset ℕ)
    (u : Fin (2 * n)) (d₀ : ℕ) (ds : ℕ → ℕ) : Finite (LabeledMarkedMapAt g n S u d₀ ds) :=
  Finite.of_injective (fun x ↦ (x.rot, x.marks)) (fun a b h ↦ by
    simp only [Prod.mk.injEq] at h
    exact LabeledMarkedMapAt.ext h.1 h.2)

/-- Conjugation by `edgeSwapPerm n u` gives a bijection between `LabeledMarkedMap` (rooted at `0`)
and `LabeledMarkedMapAt` (rooted at `u`). -/
noncomputable def labeledMarkedMapEquivAt (g n : ℕ) (hn : 0 < n) (S : Finset ℕ)
    (u : Fin (2 * n)) (d₀ : ℕ) (ds : ℕ → ℕ) :
    LabeledMarkedMap g n hn S d₀ ds ≃ LabeledMarkedMapAt g n S u d₀ ds :=
  let π := edgeSwapPerm n u
  let hπ : π * dartEdgeInvolution n = dartEdgeInvolution n * π := edgeSwapPerm_comm u
  let hπ_inv : π⁻¹ * dartEdgeInvolution n = dartEdgeInvolution n * π⁻¹ := by
    have h1 := congrArg (fun ρ ↦ π⁻¹ * ρ * π⁻¹) hπ
    simpa [mul_assoc] using h1.symm
  let hπ0 : π ⟨0, by omega⟩ = u := edgeSwapPerm_apply_zero u
  { toFun := fun x ↦
      let σ := x.rot
      let m := x.marks
      let e := dartRibbonGraphIsoOfEdgeAut σ π hπ
      ⟨π * σ * π⁻¹, fun i ↦ π (m i),
        (isCellularDartRotation_conj hπ).mpr x.isCellular,
        by
          have h1 := iso_faceDegree_eq e ⟨0, by omega⟩
          change (dartRibbonGraph n (π * σ * π⁻¹)).faceDegree
            ((dartRibbonGraph n (π * σ * π⁻¹)).faceOf (π ⟨0, by omega⟩)) = _ at h1
          rw [hπ0] at h1
          exact h1.trans x.rootFaceDegree,
        fun i h ↦ x.marks_ne_root i ((iso_faceOf_eq_iff e (m i) ⟨0, by omega⟩).mp (by
          change (dartRibbonGraph n (π * σ * π⁻¹)).faceOf (π (m i)) =
            (dartRibbonGraph n (π * σ * π⁻¹)).faceOf (π ⟨0, by omega⟩)
          rwa [hπ0])),
        fun i j h ↦ x.marks_inj i j ((iso_faceOf_eq_iff e (m i) (m j)).mp h),
        fun i ↦ (iso_faceDegree_eq e (m i)).trans (x.marks_degree i)⟩
    invFun := fun x ↦
      let σ := x.rot
      let m := x.marks
      let e := dartRibbonGraphIsoOfEdgeAut σ π⁻¹ hπ_inv
      have hπu : π⁻¹ u = ⟨0, by omega⟩ := by
        apply π.injective
        change π (π.symm u) = π ⟨0, by omega⟩
        rw [π.apply_symm_apply, hπ0]
      ⟨π⁻¹ * σ * (π⁻¹)⁻¹, fun i ↦ π⁻¹ (m i),
        (isCellularDartRotation_conj hπ_inv).mpr x.isCellular,
        by
          have h1 := iso_faceDegree_eq e u
          change (dartRibbonGraph n (π⁻¹ * σ * (π⁻¹)⁻¹)).faceDegree
            ((dartRibbonGraph n (π⁻¹ * σ * (π⁻¹)⁻¹)).faceOf (π⁻¹ u)) = _ at h1
          rw [hπu] at h1
          exact h1.trans x.rootFaceDegree,
        fun i h ↦ x.marks_ne_root i ((iso_faceOf_eq_iff e (m i) u).mp (by
          change (dartRibbonGraph n (π⁻¹ * σ * (π⁻¹)⁻¹)).faceOf (π⁻¹ (m i)) =
            (dartRibbonGraph n (π⁻¹ * σ * (π⁻¹)⁻¹)).faceOf (π⁻¹ u)
          rwa [hπu])),
        fun i j h ↦ x.marks_inj i j ((iso_faceOf_eq_iff e (m i) (m j)).mp h),
        fun i ↦ (iso_faceDegree_eq e (m i)).trans (x.marks_degree i)⟩
    left_inv := fun x ↦ by
      ext : 1
      · simp [mul_assoc]
      · funext i
        exact π.symm_apply_apply (x.marks i)
    right_inv := fun x ↦ by
      ext : 1
      · simp [mul_assoc]
      · funext i
        exact π.apply_symm_apply (x.marks i) }

lemma card_labeledMarkedMapAt (g n : ℕ) (hn : 0 < n) (S : Finset ℕ) (u : Fin (2 * n))
    (d₀ : ℕ) (ds : ℕ → ℕ) :
    Nat.card (LabeledMarkedMapAt g n S u d₀ ds) =
      Nat.card (LabeledMarkedMap g n hn S d₀ ds) :=
  (Nat.card_congr (labeledMarkedMapEquivAt g n hn S u d₀ ds)).symm

end RootRelabeling

/-! ### 2. Connected-Component Utilities and Two-Component Edge Splitting -/

section TwoComponentSplit

/-- An isomorphism of ribbon graphs induces an equivalence on connected components preserving
`componentOf`. -/
lemma iso_componentOf_eq_iff {M N : RibbonGraph.{0}} (e : M.Iso N) (x y : M.D) :
    N.componentOf (e.dart x) = N.componentOf (e.dart y) ↔
      M.componentOf x = M.componentOf y := by
  have hmono : ∀ (g : M.monodromyGroup), e.dart.permCongr g.1 ∈ N.monodromyGroup := by
    intro g
    have hsub : Subgroup.map e.dart.permCongrHom.toMonoidHom M.monodromyGroup ≤
        N.monodromyGroup := by
      rw [Subgroup.map_le_iff_le_comap, M.monodromyGroup_def, Subgroup.closure_le]
      intro ρ hρ
      change e.dart.permCongr ρ ∈ N.monodromyGroup
      rcases hρ with rfl | rfl
      · have hrot : e.dart.permCongr M.rot = N.rot := by
          ext z; rw [Equiv.permCongr_apply, e.map_rot, e.dart.apply_symm_apply]
        rw [hrot]; exact N.rot_mem_monodromyGroup
      · have hedge : e.dart.permCongr M.edgeRev = N.edgeRev := by
          ext z; rw [Equiv.permCongr_apply, e.map_edgeRev, e.dart.apply_symm_apply]
        rw [hedge]; exact N.edgeRev_mem_monodromyGroup
    exact hsub ⟨g.1, g.2, rfl⟩
  have hmono_symm : ∀ (g : N.monodromyGroup),
      e.dart.symm.permCongr g.1 ∈ M.monodromyGroup := by
    intro g
    have hsub : Subgroup.map e.dart.symm.permCongrHom.toMonoidHom N.monodromyGroup ≤
        M.monodromyGroup := by
      rw [Subgroup.map_le_iff_le_comap, N.monodromyGroup_def, Subgroup.closure_le]
      intro ρ hρ
      change e.dart.symm.permCongr ρ ∈ M.monodromyGroup
      rcases hρ with rfl | rfl
      · have hrot : e.dart.symm.permCongr N.rot = M.rot := by
          ext z
          apply e.dart.injective
          rw [Equiv.permCongr_apply, Equiv.symm_symm, e.dart.apply_symm_apply, e.map_rot]
        rw [hrot]; exact M.rot_mem_monodromyGroup
      · have hedge : e.dart.symm.permCongr N.edgeRev = M.edgeRev := by
          ext z
          apply e.dart.injective
          rw [Equiv.permCongr_apply, Equiv.symm_symm, e.dart.apply_symm_apply, e.map_edgeRev]
        rw [hedge]; exact M.edgeRev_mem_monodromyGroup
    exact hsub ⟨g.1, g.2, rfl⟩
  rw [N.componentOf_eq_componentOf_iff, M.componentOf_eq_componentOf_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨⟨e.dart.symm.permCongr g.1, hmono_symm g⟩, ?_⟩
    have hg' : g.1 (e.dart y) = e.dart x := hg
    change e.dart.symm (g.1 (e.dart.symm.symm y)) = x
    rw [Equiv.symm_symm, hg', e.dart.symm_apply_apply]
  · rintro ⟨g, hg⟩
    refine ⟨⟨e.dart.permCongr g.1, hmono g⟩, ?_⟩
    have hg' : g.1 y = x := hg
    change e.dart (g.1 (e.dart.symm (e.dart y))) = e.dart x
    rw [e.dart.symm_apply_apply, hg']

lemma iso_componentCount_eq {M N : RibbonGraph.{0}} (e : M.Iso N) :
    M.componentCount = N.componentCount := by
  classical
  rw [M.componentCount_def, N.componentCount_def]
  let f : M.ConnectedComponent → N.ConnectedComponent := fun c ↦
    N.componentOf (e.dart (M.componentOf_surjective c).choose)
  have hf_eq : ∀ x : M.D, f (M.componentOf x) = N.componentOf (e.dart x) := fun x ↦ by
    dsimp only [f]
    exact (iso_componentOf_eq_iff e _ x).mpr
      (M.componentOf_surjective (M.componentOf x)).choose_spec
  have hbij : Function.Bijective f := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨x₁, rfl⟩ := M.componentOf_surjective c₁
      obtain ⟨x₂, rfl⟩ := M.componentOf_surjective c₂
      rw [hf_eq, hf_eq, iso_componentOf_eq_iff] at h
      exact h
    · obtain ⟨y, rfl⟩ := N.componentOf_surjective c
      refine ⟨M.componentOf (e.dart.symm y), ?_⟩
      rw [hf_eq, e.dart.apply_symm_apply]
  exact Fintype.card_of_bijective hbij

/-- Deleting edge `d` is isomorphic to deleting `M.edgeRev d`. -/
def deleteEdgeIsoEdgeRev (M : RibbonGraph.{0}) (d : M.D) :
    (M.deleteEdge d).Iso (M.deleteEdge (M.edgeRev d)) where
  dart :=
    { toFun := fun x ↦ ⟨x.1, x.2.2, by rw [M.edgeRev_apply_apply]; exact x.2.1⟩
      invFun := fun x ↦ ⟨x.1, fun h ↦ x.2.2 (h.trans (M.edgeRev_apply_apply d).symm), x.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rot x := by
    apply Subtype.ext
    change skipStep M.rot d (M.edgeRev d) x.1 =
      skipStep M.rot (M.edgeRev d) (M.edgeRev (M.edgeRev d)) x.1
    rw [M.edgeRev_apply_apply, skipStep_comm]
  map_edgeRev _ := rfl

/-- Local copy of `Fin (2 * n) ≃ Fin n × Bool` (`x ↦ (x / 2, x % 2 = 1)`). -/
private def dartSplitPairEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n × Bool where
  toFun i := (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
  invFun p := ⟨2 * p.1.1 + if p.2 then 1 else 0, by cases p.2 <;> dsimp <;> omega⟩
  left_inv i := by
    ext
    by_cases h : i.1 % 2 = 1 <;> simp [h] <;> omega
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, b⟩
    cases b <;> ext <;> simp; omega

private lemma dartSplitPairEquiv_edgeRev (n : ℕ) (i : Fin (2 * n)) :
    dartSplitPairEquiv n (dartEdgeInvolution n i) =
      ((dartSplitPairEquiv n i).1, !(dartSplitPairEquiv n i).2) := by
  simp only [dartSplitPairEquiv, Equiv.coe_fn_mk, dartEdgeInvolution_val]
  ext
  · simp only; split_ifs <;> omega
  · simp only
    split_ifs with h1
    · have h2 : (i.1 + 1) % 2 = 1 := by omega
      simp [h1, h2]
    · have h2 : (i.1 - 1) % 2 = 0 := by omega
      have h3 : i.1 % 2 = 1 := by omega
      simp [h2, h3]

/-- Canonical edge-index bijection `Fin A.card ⊕ Fin (n - A.card) ≃ Fin n` induced by `A`. -/
def splitEdgeEquiv {n : ℕ} (A : Finset (Fin n)) :
    Fin A.card ⊕ Fin (n - A.card) ≃ Fin n :=
  have hcompl : Aᶜ.card = n - A.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  (Equiv.sumCongr (A.orderIsoOfFin rfl).toEquiv
    ((Aᶜ.orderIsoOfFin hcompl).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans
    (Equiv.sumCompl (· ∈ A))

lemma splitEdgeEquiv_inl_mem {n : ℕ} (A : Finset (Fin n)) (i : Fin A.card) :
    splitEdgeEquiv A (Sum.inl i) ∈ A :=
  (A.orderIsoOfFin rfl i).2

lemma splitEdgeEquiv_inr_not_mem {n : ℕ} (A : Finset (Fin n)) (j : Fin (n - A.card)) :
    splitEdgeEquiv A (Sum.inr j) ∉ A := by
  have hcompl : Aᶜ.card = n - A.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  exact Finset.mem_compl.mp (Aᶜ.orderIsoOfFin hcompl j).2

/-- Canonical edge-preserving dart bijection
`Fin (2 * A.card) ⊕ Fin (2 * (n - A.card)) ≃ Fin (2 * n)` sending left darts to edges in `A` and
right darts to edges in `Aᶜ`. -/
def splitDartEquiv {n : ℕ} (A : Finset (Fin n)) :
    Fin (2 * A.card) ⊕ Fin (2 * (n - A.card)) ≃ Fin (2 * n) :=
  (Equiv.sumCongr (dartSplitPairEquiv A.card) (dartSplitPairEquiv (n - A.card))).trans
    ((Equiv.sumProdDistrib (Fin A.card) (Fin (n - A.card)) Bool).symm.trans
      ((Equiv.prodCongrLeft fun _ ↦ splitEdgeEquiv A).trans (dartSplitPairEquiv n).symm))

/-- The edge index of a dart `d : Fin (2 * n)`. -/
def dartEdgeIdx {n : ℕ} (d : Fin (2 * n)) : Fin n :=
  ⟨d.1 / 2, by omega⟩

lemma dartEdgeIdx_val {n : ℕ} (d : Fin (2 * n)) : (dartEdgeIdx d).1 = d.1 / 2 := by rfl

lemma dartEdgeIdx_edgeRev {n : ℕ} (d : Fin (2 * n)) :
    dartEdgeIdx (dartEdgeInvolution n d) = dartEdgeIdx d := by
  ext
  simp only [dartEdgeIdx, dartEdgeInvolution_val]
  split_ifs <;> omega

lemma dartEdgeIdx_splitDartEquiv_inl {n : ℕ} (A : Finset (Fin n)) (x : Fin (2 * A.card)) :
    dartEdgeIdx (splitDartEquiv A (Sum.inl x)) ∈ A := by
  have h := congrArg Prod.fst ((dartSplitPairEquiv n).apply_symm_apply
    (splitEdgeEquiv A (Sum.inl (dartSplitPairEquiv A.card x).1), (dartSplitPairEquiv A.card x).2))
  change dartEdgeIdx (splitDartEquiv A (Sum.inl x)) =
    splitEdgeEquiv A (Sum.inl (dartSplitPairEquiv A.card x).1) at h
  rw [h]
  exact splitEdgeEquiv_inl_mem A _

lemma dartEdgeIdx_splitDartEquiv_inr {n : ℕ} (A : Finset (Fin n)) (y : Fin (2 * (n - A.card))) :
    dartEdgeIdx (splitDartEquiv A (Sum.inr y)) ∉ A := by
  have h := congrArg Prod.fst ((dartSplitPairEquiv n).apply_symm_apply
    (splitEdgeEquiv A (Sum.inr (dartSplitPairEquiv (n - A.card) y).1),
      (dartSplitPairEquiv (n - A.card) y).2))
  change dartEdgeIdx (splitDartEquiv A (Sum.inr y)) =
    splitEdgeEquiv A (Sum.inr (dartSplitPairEquiv (n - A.card) y).1) at h
  rw [h]
  exact splitEdgeEquiv_inr_not_mem A _

lemma splitDartEquiv_edgeRev_inl {n : ℕ} (A : Finset (Fin n)) (x : Fin (2 * A.card)) :
    splitDartEquiv A (Sum.inl (dartEdgeInvolution A.card x)) =
      dartEdgeInvolution n (splitDartEquiv A (Sum.inl x)) := by
  apply (dartSplitPairEquiv n).injective
  rw [dartSplitPairEquiv_edgeRev]
  simp [splitDartEquiv, dartSplitPairEquiv_edgeRev]

lemma splitDartEquiv_edgeRev_inr {n : ℕ} (A : Finset (Fin n)) (y : Fin (2 * (n - A.card))) :
    splitDartEquiv A (Sum.inr (dartEdgeInvolution (n - A.card) y)) =
      dartEdgeInvolution n (splitDartEquiv A (Sum.inr y)) := by
  apply (dartSplitPairEquiv n).injective
  rw [dartSplitPairEquiv_edgeRev]
  simp [splitDartEquiv, dartSplitPairEquiv_edgeRev]

/-- Combine dart rotations `τ₁` on `A` and `τ₂` on `Aᶜ` into a dart rotation on `Fin (2 * n)`. -/
def joinPerm {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) : Perm (Fin (2 * n)) :=
  (splitDartEquiv A).permCongr (Equiv.sumCongr τ₁ τ₂)

lemma joinPerm_apply_inl {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (x : Fin (2 * A.card)) :
    joinPerm A τ₁ τ₂ (splitDartEquiv A (Sum.inl x)) = splitDartEquiv A (Sum.inl (τ₁ x)) := by
  simp [joinPerm, Equiv.permCongr_apply]

lemma joinPerm_apply_inr {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (y : Fin (2 * (n - A.card))) :
    joinPerm A τ₁ τ₂ (splitDartEquiv A (Sum.inr y)) = splitDartEquiv A (Sum.inr (τ₂ y)) := by
  simp [joinPerm, Equiv.permCongr_apply]

lemma joinPerm_facePerm_inl {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (x : Fin (2 * A.card)) :
    (dartRibbonGraph n (joinPerm A τ₁ τ₂)).facePerm (splitDartEquiv A (Sum.inl x)) =
      splitDartEquiv A (Sum.inl ((dartRibbonGraph A.card τ₁).facePerm x)) := by
  change (joinPerm A τ₁ τ₂)⁻¹ (dartEdgeInvolution n (splitDartEquiv A (Sum.inl x))) =
    splitDartEquiv A (Sum.inl (τ₁⁻¹ (dartEdgeInvolution A.card x)))
  rw [← splitDartEquiv_edgeRev_inl]
  apply (joinPerm A τ₁ τ₂).injective
  change (joinPerm A τ₁ τ₂) ((joinPerm A τ₁ τ₂).symm _) = _
  rw [(joinPerm A τ₁ τ₂).apply_symm_apply, joinPerm_apply_inl]
  congr 2
  exact (τ₁.apply_symm_apply _).symm

lemma joinPerm_facePerm_inr {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (y : Fin (2 * (n - A.card))) :
    (dartRibbonGraph n (joinPerm A τ₁ τ₂)).facePerm (splitDartEquiv A (Sum.inr y)) =
      splitDartEquiv A (Sum.inr ((dartRibbonGraph (n - A.card) τ₂).facePerm y)) := by
  change (joinPerm A τ₁ τ₂)⁻¹ (dartEdgeInvolution n (splitDartEquiv A (Sum.inr y))) =
    splitDartEquiv A (Sum.inr (τ₂⁻¹ (dartEdgeInvolution (n - A.card) y)))
  rw [← splitDartEquiv_edgeRev_inr]
  apply (joinPerm A τ₁ τ₂).injective
  change (joinPerm A τ₁ τ₂) ((joinPerm A τ₁ τ₂).symm _) = _
  rw [(joinPerm A τ₁ τ₂).apply_symm_apply, joinPerm_apply_inr]
  congr 2
  exact (τ₂.apply_symm_apply _).symm

lemma joinPerm_facePerm_zpow_inl {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (x : Fin (2 * A.card)) (k : ℤ) :
    ((dartRibbonGraph n (joinPerm A τ₁ τ₂)).facePerm ^ k) (splitDartEquiv A (Sum.inl x)) =
      splitDartEquiv A (Sum.inl (((dartRibbonGraph A.card τ₁).facePerm ^ k) x)) := by
  set f := (dartRibbonGraph n (joinPerm A τ₁ τ₂)).facePerm
  set f₁ := (dartRibbonGraph A.card τ₁).facePerm
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    have h1 : (f ^ ((k : ℤ) + 1)) (splitDartEquiv A (Sum.inl x)) =
        f ((f ^ (k : ℤ)) (splitDartEquiv A (Sum.inl x))) := by
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]; rfl
    have h2 : (f₁ ^ ((k : ℤ) + 1)) x = f₁ ((f₁ ^ (k : ℤ)) x) := by
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]; rfl
    rw [h1, h2, ih]
    exact joinPerm_facePerm_inl A τ₁ τ₂ _
  | pred k ih =>
    have h1 : (f ^ ((-k : ℤ) - 1)) (splitDartEquiv A (Sum.inl x)) =
        f⁻¹ ((f ^ (-k : ℤ)) (splitDartEquiv A (Sum.inl x))) := by
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one]; rfl
    have h2 : (f₁ ^ ((-k : ℤ) - 1)) x = f₁⁻¹ ((f₁ ^ (-k : ℤ)) x) := by
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one]; rfl
    rw [h1, h2, ih]
    apply f.injective
    have hl : f (f⁻¹ (splitDartEquiv A (Sum.inl ((f₁ ^ (-k : ℤ)) x)))) =
        splitDartEquiv A (Sum.inl ((f₁ ^ (-k : ℤ)) x)) := f.apply_symm_apply _
    rw [hl]
    exact (congrArg (fun z ↦ splitDartEquiv A (Sum.inl z))
      (f₁.apply_symm_apply ((f₁ ^ (-k : ℤ)) x)).symm).trans
        (joinPerm_facePerm_inl A τ₁ τ₂ (f₁⁻¹ ((f₁ ^ (-k : ℤ)) x))).symm

lemma joinPerm_facePerm_zpow_inr {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (y : Fin (2 * (n - A.card))) (k : ℤ) :
    ((dartRibbonGraph n (joinPerm A τ₁ τ₂)).facePerm ^ k) (splitDartEquiv A (Sum.inr y)) =
      splitDartEquiv A (Sum.inr (((dartRibbonGraph (n - A.card) τ₂).facePerm ^ k) y)) := by
  set f := (dartRibbonGraph n (joinPerm A τ₁ τ₂)).facePerm
  set f₂ := (dartRibbonGraph (n - A.card) τ₂).facePerm
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    have h1 : (f ^ ((k : ℤ) + 1)) (splitDartEquiv A (Sum.inr y)) =
        f ((f ^ (k : ℤ)) (splitDartEquiv A (Sum.inr y))) := by
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]; rfl
    have h2 : (f₂ ^ ((k : ℤ) + 1)) y = f₂ ((f₂ ^ (k : ℤ)) y) := by
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]; rfl
    rw [h1, h2, ih]
    exact joinPerm_facePerm_inr A τ₁ τ₂ _
  | pred k ih =>
    have h1 : (f ^ ((-k : ℤ) - 1)) (splitDartEquiv A (Sum.inr y)) =
        f⁻¹ ((f ^ (-k : ℤ)) (splitDartEquiv A (Sum.inr y))) := by
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one]; rfl
    have h2 : (f₂ ^ ((-k : ℤ) - 1)) y = f₂⁻¹ ((f₂ ^ (-k : ℤ)) y) := by
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one]; rfl
    rw [h1, h2, ih]
    apply f.injective
    have hl : f (f⁻¹ (splitDartEquiv A (Sum.inr ((f₂ ^ (-k : ℤ)) y)))) =
        splitDartEquiv A (Sum.inr ((f₂ ^ (-k : ℤ)) y)) := f.apply_symm_apply _
    rw [hl]
    exact (congrArg (fun z ↦ splitDartEquiv A (Sum.inr z))
      (f₂.apply_symm_apply ((f₂ ^ (-k : ℤ)) y)).symm).trans
        (joinPerm_facePerm_inr A τ₁ τ₂ (f₂⁻¹ ((f₂ ^ (-k : ℤ)) y))).symm

lemma joinPerm_faceOf_inl_ne_inr {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (x : Fin (2 * A.card)) (y : Fin (2 * (n - A.card))) :
    (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf (splitDartEquiv A (Sum.inl x)) ≠
      (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf (splitDartEquiv A (Sum.inr y)) := by
  intro h
  obtain ⟨k, hk⟩ := (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf_eq_faceOf_iff.mp h
  have hk' : splitDartEquiv A (Sum.inl (((dartRibbonGraph A.card τ₁).facePerm ^ k) x)) =
      splitDartEquiv A (Sum.inr y) :=
    (joinPerm_facePerm_zpow_inl A τ₁ τ₂ x k).symm.trans hk
  exact Sum.inl_ne_inr ((splitDartEquiv A).injective hk')

lemma joinPerm_faceOf_inl_eq_iff {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (x₁ x₂ : Fin (2 * A.card)) :
    (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf (splitDartEquiv A (Sum.inl x₁)) =
      (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf (splitDartEquiv A (Sum.inl x₂)) ↔
      (dartRibbonGraph A.card τ₁).faceOf x₁ = (dartRibbonGraph A.card τ₁).faceOf x₂ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf_eq_faceOf_iff.mp h
    have hk' : splitDartEquiv A (Sum.inl (((dartRibbonGraph A.card τ₁).facePerm ^ k) x₁)) =
        splitDartEquiv A (Sum.inl x₂) :=
      (joinPerm_facePerm_zpow_inl A τ₁ τ₂ x₁ k).symm.trans hk
    exact (dartRibbonGraph A.card τ₁).faceOf_eq_faceOf_iff.mpr
      ⟨k, Sum.inl.inj ((splitDartEquiv A).injective hk')⟩
  · intro h
    obtain ⟨k, hk⟩ := (dartRibbonGraph A.card τ₁).faceOf_eq_faceOf_iff.mp h
    exact (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf_eq_faceOf_iff.mpr
      ⟨k, (joinPerm_facePerm_zpow_inl A τ₁ τ₂ x₁ k).trans (by rw [hk])⟩

lemma joinPerm_faceOf_inr_eq_iff {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (y₁ y₂ : Fin (2 * (n - A.card))) :
    (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf (splitDartEquiv A (Sum.inr y₁)) =
      (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf (splitDartEquiv A (Sum.inr y₂)) ↔
      (dartRibbonGraph (n - A.card) τ₂).faceOf y₁ =
        (dartRibbonGraph (n - A.card) τ₂).faceOf y₂ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf_eq_faceOf_iff.mp h
    have hk' : splitDartEquiv A (Sum.inr (((dartRibbonGraph (n - A.card) τ₂).facePerm ^ k) y₁)) =
        splitDartEquiv A (Sum.inr y₂) :=
      (joinPerm_facePerm_zpow_inr A τ₁ τ₂ y₁ k).symm.trans hk
    exact (dartRibbonGraph (n - A.card) τ₂).faceOf_eq_faceOf_iff.mpr
      ⟨k, Sum.inr.inj ((splitDartEquiv A).injective hk')⟩
  · intro h
    obtain ⟨k, hk⟩ := (dartRibbonGraph (n - A.card) τ₂).faceOf_eq_faceOf_iff.mp h
    exact (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf_eq_faceOf_iff.mpr
      ⟨k, (joinPerm_facePerm_zpow_inr A τ₁ τ₂ y₁ k).trans (by rw [hk])⟩

lemma joinPerm_faceDegree_inl {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (x : Fin (2 * A.card)) :
    (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceDegree
        ((dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf (splitDartEquiv A (Sum.inl x))) =
      (dartRibbonGraph A.card τ₁).faceDegree ((dartRibbonGraph A.card τ₁).faceOf x) := by
  have h1 := (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceDegree_faceOf_eq_minimalPeriod
    (splitDartEquiv A (Sum.inl x))
  have h2 := (dartRibbonGraph A.card τ₁).faceDegree_faceOf_eq_minimalPeriod x
  rw [h1, h2]
  have hpow : ∀ k : ℕ, ((dartRibbonGraph n (joinPerm A τ₁ τ₂)).facePerm^[k])
      (splitDartEquiv A (Sum.inl x)) =
      splitDartEquiv A (Sum.inl (((dartRibbonGraph A.card τ₁).facePerm^[k]) x)) := fun k ↦ by
    have hz := joinPerm_facePerm_zpow_inl A τ₁ τ₂ x (k : ℤ)
    rw [zpow_natCast, Perm.coe_pow, zpow_natCast, Perm.coe_pow] at hz
    exact hz
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, hpow]
  exact ⟨fun h ↦ Sum.inl.inj ((splitDartEquiv A).injective h), fun h ↦ by rw [h]⟩

lemma joinPerm_faceDegree_inr {n : ℕ} (A : Finset (Fin n)) (τ₁ : Perm (Fin (2 * A.card)))
    (τ₂ : Perm (Fin (2 * (n - A.card)))) (y : Fin (2 * (n - A.card))) :
    (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceDegree
        ((dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceOf (splitDartEquiv A (Sum.inr y))) =
      (dartRibbonGraph (n - A.card) τ₂).faceDegree
        ((dartRibbonGraph (n - A.card) τ₂).faceOf y) := by
  have h1 := (dartRibbonGraph n (joinPerm A τ₁ τ₂)).faceDegree_faceOf_eq_minimalPeriod
    (splitDartEquiv A (Sum.inr y))
  have h2 := (dartRibbonGraph (n - A.card) τ₂).faceDegree_faceOf_eq_minimalPeriod y
  rw [h1, h2]
  have hpow : ∀ k : ℕ, ((dartRibbonGraph n (joinPerm A τ₁ τ₂)).facePerm^[k])
      (splitDartEquiv A (Sum.inr y)) =
      splitDartEquiv A (Sum.inr (((dartRibbonGraph (n - A.card) τ₂).facePerm^[k]) y)) := fun k ↦ by
    have hz := joinPerm_facePerm_zpow_inr A τ₁ τ₂ y (k : ℤ)
    rw [zpow_natCast, Perm.coe_pow, zpow_natCast, Perm.coe_pow] at hz
    exact hz
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, hpow]
  exact ⟨fun h ↦ Sum.inr.inj ((splitDartEquiv A).injective h), fun h ↦ by rw [h]⟩

/-- Orbit count of a conjugated sum permutation equals the sum of orbit counts. -/
private lemma orbitCount_permCongr_sumCongr {α β γ : Type*} [Finite α] [Finite β]
    (e : α ⊕ β ≃ γ) (π₁ : Perm α) (π₂ : Perm β) :
    orbitCount (e.permCongr (Equiv.sumCongr π₁ π₂)) = orbitCount π₁ + orbitCount π₂ := by
  classical
  set σ := e.permCongr (Equiv.sumCongr π₁ π₂)
  have hzpow_inl : ∀ (k : ℤ) (x : α), (σ ^ k) (e (Sum.inl x)) = e (Sum.inl ((π₁ ^ k) x)) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Perm.mul_apply,
        Perm.mul_apply, ih]
      simp [σ, Equiv.permCongr_apply]
    | pred k ih =>
      intro x
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply, ih]
      apply σ.injective
      change σ (σ.symm _) = _
      rw [σ.apply_symm_apply]
      simp only [σ, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl]
      congr 2
      exact (π₁.apply_symm_apply _).symm
  have hzpow_inr : ∀ (k : ℤ) (y : β), (σ ^ k) (e (Sum.inr y)) = e (Sum.inr ((π₂ ^ k) y)) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Perm.mul_apply,
        Perm.mul_apply, ih]
      simp [σ, Equiv.permCongr_apply]
    | pred k ih =>
      intro y
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply, ih]
      apply σ.injective
      change σ (σ.symm _) = _
      rw [σ.apply_symm_apply]
      simp only [σ, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr]
      congr 2
      exact (π₂.apply_symm_apply _).symm
  let f : Quotient (Perm.SameCycle.setoid π₁) ⊕ Quotient (Perm.SameCycle.setoid π₂) →
      Quotient (Perm.SameCycle.setoid σ) :=
    Sum.elim
      (Quotient.lift (fun x ↦ Quotient.mk _ (e (Sum.inl x))) fun x₁ x₂ ⟨k, hk⟩ ↦
        Quotient.sound ⟨k, (hzpow_inl k x₁).trans (by rw [hk])⟩)
      (Quotient.lift (fun y ↦ Quotient.mk _ (e (Sum.inr y))) fun y₁ y₂ ⟨k, hk⟩ ↦
        Quotient.sound ⟨k, (hzpow_inr k y₁).trans (by rw [hk])⟩)
  have hbij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ?_⟩
    · rcases q₁ with q₁ | q₁ <;> rcases q₂ with q₂ | q₂
      · induction q₁ using Quotient.inductionOn with | _ x₁ =>
        induction q₂ using Quotient.inductionOn with | _ x₂ =>
        obtain ⟨k, hk⟩ := Quotient.exact h
        rw [hzpow_inl] at hk
        exact congrArg Sum.inl (Quotient.sound ⟨k, Sum.inl.inj (e.injective hk)⟩)
      · induction q₁ using Quotient.inductionOn with | _ x₁ =>
        induction q₂ using Quotient.inductionOn with | _ y₂ =>
        obtain ⟨k, hk⟩ := Quotient.exact h
        rw [hzpow_inl] at hk
        exact absurd (e.injective hk) Sum.inl_ne_inr
      · induction q₁ using Quotient.inductionOn with | _ y₁ =>
        induction q₂ using Quotient.inductionOn with | _ x₂ =>
        obtain ⟨k, hk⟩ := Quotient.exact h
        rw [hzpow_inr] at hk
        exact absurd (e.injective hk) Sum.inr_ne_inl
      · induction q₁ using Quotient.inductionOn with | _ y₁ =>
        induction q₂ using Quotient.inductionOn with | _ y₂ =>
        obtain ⟨k, hk⟩ := Quotient.exact h
        rw [hzpow_inr] at hk
        exact congrArg Sum.inr (Quotient.sound ⟨k, Sum.inr.inj (e.injective hk)⟩)
    · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      rcases h : e.symm z with x | y
      · refine ⟨Sum.inl (Quotient.mk _ x), ?_⟩
        change Quotient.mk (Perm.SameCycle.setoid σ) (e (Sum.inl x)) = Quotient.mk _ z
        have hz : e (Sum.inl x) = z := by rw [← h, e.apply_symm_apply]
        rw [hz]
      · refine ⟨Sum.inr (Quotient.mk _ y), ?_⟩
        change Quotient.mk (Perm.SameCycle.setoid σ) (e (Sum.inr y)) = Quotient.mk _ z
        have hz : e (Sum.inr y) = z := by rw [← h, e.apply_symm_apply]
        rw [hz]
  rw [orbitCount_def, orbitCount_def, orbitCount_def, ← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

/-- For any `A` (`0 < A.card < n`) and connected `τ₁, τ₂`, `dartRibbonGraph n (joinPerm A τ₁ τ₂)`
has `componentCount = 2`, distinct components on left and right darts, and Euler characteristic
equal to the sum of the two Euler characteristics. -/
lemma joinPerm_componentCount_and_eulerChar {n : ℕ} (A : Finset (Fin n))
    (hA1 : 0 < A.card) (hA2 : A.card < n)
    (τ₁ : Perm (Fin (2 * A.card))) (τ₂ : Perm (Fin (2 * (n - A.card))))
    (h1 : (dartRibbonGraph A.card τ₁).IsConnected)
    (h2 : (dartRibbonGraph (n - A.card) τ₂).IsConnected) :
    let M := dartRibbonGraph n (joinPerm A τ₁ τ₂)
    M.componentCount = 2 ∧
    (∀ x y, M.componentOf (splitDartEquiv A (Sum.inl x)) ≠
      M.componentOf (splitDartEquiv A (Sum.inr y))) ∧
    M.eulerChar = (dartRibbonGraph A.card τ₁).eulerChar +
      (dartRibbonGraph (n - A.card) τ₂).eulerChar := by
  intro M
  have hstab : ∀ g : M.monodromyGroup, ∀ d : Fin (2 * n),
      dartEdgeIdx (g.1 d) ∈ A ↔ dartEdgeIdx d ∈ A := by
    intro g
    have hsub : M.monodromyGroup ≤
        { carrier := {ρ : Perm M.D | ∀ d : Fin (2 * n), dartEdgeIdx (ρ d) ∈ A ↔ dartEdgeIdx d ∈ A}
          mul_mem' := fun {ρ₁ ρ₂} h₁ h₂ d ↦ (h₁ (ρ₂ d)).trans (h₂ d)
          one_mem' := fun _ ↦ Iff.rfl
          inv_mem' := fun {ρ} hρ d ↦
            (hρ (ρ⁻¹ d)).symm.trans (by
              have hinv : ρ (ρ⁻¹ d) = d := ρ.apply_symm_apply d
              rw [hinv]) } := by
      rw [M.monodromyGroup_def, Subgroup.closure_le]
      intro ρ hρ d
      rcases hρ with hρ | hρ
      · rw [hρ]
        rcases hsplit : (splitDartEquiv A).symm d with x | y
        · have hd : d = splitDartEquiv A (Sum.inl x) := by
            rw [← hsplit, (splitDartEquiv A).apply_symm_apply]
          rw [hd]
          change dartEdgeIdx (joinPerm A τ₁ τ₂ (splitDartEquiv A (Sum.inl x))) ∈ A ↔ _
          rw [joinPerm_apply_inl]
          simp [dartEdgeIdx_splitDartEquiv_inl]
        · have hd : d = splitDartEquiv A (Sum.inr y) := by
            rw [← hsplit, (splitDartEquiv A).apply_symm_apply]
          rw [hd]
          change dartEdgeIdx (joinPerm A τ₁ τ₂ (splitDartEquiv A (Sum.inr y))) ∈ A ↔ _
          rw [joinPerm_apply_inr]
          simp [dartEdgeIdx_splitDartEquiv_inr]
      · rw [hρ]
        change dartEdgeIdx (dartEdgeInvolution n d) ∈ A ↔ dartEdgeIdx d ∈ A
        rw [dartEdgeIdx_edgeRev]
    exact hsub g.2
  have hne_comp : ∀ x y, M.componentOf (splitDartEquiv A (Sum.inl x)) ≠
      M.componentOf (splitDartEquiv A (Sum.inr y)) := fun x y h ↦ by
    obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp h
    have hmem := (hstab g (splitDartEquiv A (Sum.inr y))).mp (by
      have hg' : g.1 (splitDartEquiv A (Sum.inr y)) = splitDartEquiv A (Sum.inl x) := hg
      rw [hg']; exact dartEdgeIdx_splitDartEquiv_inl A x)
    exact dartEdgeIdx_splitDartEquiv_inr A y hmem
  have hsame_inl : ∀ x₁ x₂, M.componentOf (splitDartEquiv A (Sum.inl x₁)) =
      M.componentOf (splitDartEquiv A (Sum.inl x₂)) := fun x₁ x₂ ↦ by
    have hsub : (dartRibbonGraph A.card τ₁).monodromyGroup ≤
        { carrier := {ρ : Perm (dartRibbonGraph A.card τ₁).D |
            ∀ x : Fin (2 * A.card), M.componentOf (splitDartEquiv A (Sum.inl (ρ x))) =
              M.componentOf (splitDartEquiv A (Sum.inl x))}
          mul_mem' := fun {ρ₁ ρ₂} h₁ h₂ x ↦ (h₁ (ρ₂ x)).trans (h₂ x)
          one_mem' := fun _ ↦ rfl
          inv_mem' := fun {ρ} hρ x ↦
            (hρ (ρ⁻¹ x)).symm.trans (by
              have hinv : ρ (ρ⁻¹ x) = x := ρ.apply_symm_apply x
              rw [hinv]) } := by
      rw [(dartRibbonGraph A.card τ₁).monodromyGroup_def, Subgroup.closure_le]
      intro ρ hρ x
      rcases hρ with hρ | hρ
      · rw [hρ]
        change M.componentOf (splitDartEquiv A (Sum.inl (τ₁ x))) = _
        rw [← joinPerm_apply_inl A τ₁ τ₂ x]
        exact M.componentOf_rot (splitDartEquiv A (Sum.inl x))
      · rw [hρ]
        change M.componentOf (splitDartEquiv A (Sum.inl (dartEdgeInvolution A.card x))) = _
        rw [splitDartEquiv_edgeRev_inl]
        exact M.componentOf_edgeRev (splitDartEquiv A (Sum.inl x))
    obtain ⟨g, hg⟩ := ((dartRibbonGraph A.card τ₁).isConnected_iff.mp h1).2.exists_smul_eq x₁ x₂
    have hEq := hsub g.2 x₁
    have hg' : g.1 x₁ = x₂ := hg
    change M.componentOf (splitDartEquiv A (Sum.inl (g.1 x₁))) = _ at hEq
    rw [hg'] at hEq
    exact hEq.symm
  have hsame_inr : ∀ y₁ y₂, M.componentOf (splitDartEquiv A (Sum.inr y₁)) =
      M.componentOf (splitDartEquiv A (Sum.inr y₂)) := fun y₁ y₂ ↦ by
    have hsub : (dartRibbonGraph (n - A.card) τ₂).monodromyGroup ≤
        { carrier := {ρ : Perm (dartRibbonGraph (n - A.card) τ₂).D |
            ∀ y : Fin (2 * (n - A.card)), M.componentOf (splitDartEquiv A (Sum.inr (ρ y))) =
              M.componentOf (splitDartEquiv A (Sum.inr y))}
          mul_mem' := fun {ρ₁ ρ₂} h₁ h₂ y ↦ (h₁ (ρ₂ y)).trans (h₂ y)
          one_mem' := fun _ ↦ rfl
          inv_mem' := fun {ρ} hρ y ↦
            (hρ (ρ⁻¹ y)).symm.trans (by
              have hinv : ρ (ρ⁻¹ y) = y := ρ.apply_symm_apply y
              rw [hinv]) } := by
      rw [(dartRibbonGraph (n - A.card) τ₂).monodromyGroup_def, Subgroup.closure_le]
      intro ρ hρ y
      rcases hρ with hρ | hρ
      · rw [hρ]
        change M.componentOf (splitDartEquiv A (Sum.inr (τ₂ y))) = _
        rw [← joinPerm_apply_inr A τ₁ τ₂ y]
        exact M.componentOf_rot (splitDartEquiv A (Sum.inr y))
      · rw [hρ]
        change M.componentOf (splitDartEquiv A (Sum.inr (dartEdgeInvolution (n - A.card) y))) = _
        rw [splitDartEquiv_edgeRev_inr]
        exact M.componentOf_edgeRev (splitDartEquiv A (Sum.inr y))
    obtain ⟨g, hg⟩ :=
      ((dartRibbonGraph (n - A.card) τ₂).isConnected_iff.mp h2).2.exists_smul_eq y₁ y₂
    have hEq := hsub g.2 y₁
    have hg' : g.1 y₁ = y₂ := hg
    change M.componentOf (splitDartEquiv A (Sum.inr (g.1 y₁))) = _ at hEq
    rw [hg'] at hEq
    exact hEq.symm
  let x₀ : Fin (2 * A.card) := ⟨0, by omega⟩
  let y₀ : Fin (2 * (n - A.card)) := ⟨0, by omega⟩
  let c₁ := M.componentOf (splitDartEquiv A (Sum.inl x₀))
  let c₂ := M.componentOf (splitDartEquiv A (Sum.inr y₀))
  have hc_ne : c₁ ≠ c₂ := hne_comp x₀ y₀
  have hcomp_univ : (Finset.univ : Finset M.ConnectedComponent) = {c₁, c₂} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨d, rfl⟩ := M.componentOf_surjective c
    let d' : Fin (2 * n) := d
    rcases hsplit : (splitDartEquiv A).symm d' with x | y
    · have hd : d = splitDartEquiv A (Sum.inl x) :=
        ((splitDartEquiv A).apply_symm_apply d').symm.trans (congrArg (splitDartEquiv A) hsplit)
      rw [hd]
      exact Or.inl (hsame_inl x x₀)
    · have hd : d = splitDartEquiv A (Sum.inr y) :=
        ((splitDartEquiv A).apply_symm_apply d').symm.trans (congrArg (splitDartEquiv A) hsplit)
      rw [hd]
      exact Or.inr (hsame_inr y y₀)
  have hcount : M.componentCount = 2 := by
    rw [M.componentCount_def, ← Finset.card_univ, hcomp_univ, Finset.card_pair hc_ne]
  have hV : M.vertexCount = (dartRibbonGraph A.card τ₁).vertexCount +
      (dartRibbonGraph (n - A.card) τ₂).vertexCount := by
    rw [M.vertexCount_eq_orbitCount, (dartRibbonGraph A.card τ₁).vertexCount_eq_orbitCount,
      (dartRibbonGraph (n - A.card) τ₂).vertexCount_eq_orbitCount]
    exact orbitCount_permCongr_sumCongr (splitDartEquiv A) τ₁ τ₂
  have hE : M.edgeCount = (dartRibbonGraph A.card τ₁).edgeCount +
      (dartRibbonGraph (n - A.card) τ₂).edgeCount := by
    have h0 := M.two_mul_edgeCount
    have h1' := (dartRibbonGraph A.card τ₁).two_mul_edgeCount
    have h2' := (dartRibbonGraph (n - A.card) τ₂).two_mul_edgeCount
    change 2 * M.edgeCount = Fintype.card (Fin (2 * n)) at h0
    change 2 * (dartRibbonGraph A.card τ₁).edgeCount = Fintype.card (Fin (2 * A.card)) at h1'
    change 2 * (dartRibbonGraph (n - A.card) τ₂).edgeCount =
      Fintype.card (Fin (2 * (n - A.card))) at h2'
    simp only [Fintype.card_fin] at h0 h1' h2'
    omega
  have hF : M.faceCount = (dartRibbonGraph A.card τ₁).faceCount +
      (dartRibbonGraph (n - A.card) τ₂).faceCount := by
    rw [M.faceCount_eq_orbitCount, (dartRibbonGraph A.card τ₁).faceCount_eq_orbitCount,
      (dartRibbonGraph (n - A.card) τ₂).faceCount_eq_orbitCount]
    have hfp_eq : M.facePerm = (splitDartEquiv A).permCongr
        (Equiv.sumCongr (dartRibbonGraph A.card τ₁).facePerm
          (dartRibbonGraph (n - A.card) τ₂).facePerm) := by
      ext d
      let d' : Fin (2 * n) := d
      rcases hsplit : (splitDartEquiv A).symm d' with x | y
      · have hd : d = splitDartEquiv A (Sum.inl x) :=
          ((splitDartEquiv A).apply_symm_apply d').symm.trans (congrArg (splitDartEquiv A) hsplit)
        rw [hd]
        exact (joinPerm_facePerm_inl A τ₁ τ₂ x).trans
          (joinPerm_apply_inl A (dartRibbonGraph A.card τ₁).facePerm
            (dartRibbonGraph (n - A.card) τ₂).facePerm x).symm
      · have hd : d = splitDartEquiv A (Sum.inr y) :=
          ((splitDartEquiv A).apply_symm_apply d').symm.trans (congrArg (splitDartEquiv A) hsplit)
        rw [hd]
        exact (joinPerm_facePerm_inr A τ₁ τ₂ y).trans
          (joinPerm_apply_inr A (dartRibbonGraph A.card τ₁).facePerm
            (dartRibbonGraph (n - A.card) τ₂).facePerm y).symm
    rw [hfp_eq]
    exact orbitCount_permCongr_sumCongr (splitDartEquiv A) _ _
  have heuler : M.eulerChar = (dartRibbonGraph A.card τ₁).eulerChar +
      (dartRibbonGraph (n - A.card) τ₂).eulerChar := by
    rw [M.eulerChar_def, (dartRibbonGraph A.card τ₁).eulerChar_def,
      (dartRibbonGraph (n - A.card) τ₂).eulerChar_def, hV, hE, hF]
    omega
  exact ⟨hcount, hne_comp, heuler⟩

/-- Conversely, if `M' = dartRibbonGraph n τ` has `componentCount = 2` and `u₁, u₂` lie in distinct
components, then `A = {e | M'.componentOf (2e) = M'.componentOf u₁}` satisfies `0 < A.card < n` and
`τ = joinPerm A τ₁ τ₂` for unique connected `τ₁, τ₂`, with `u₁` on the left and `u₂` on the right.
-/
lemma exists_joinPerm_of_componentCount_two {n : ℕ} (τ : Perm (Fin (2 * n)))
    {u₁ u₂ : Fin (2 * n)}
    (hc2 : (dartRibbonGraph n τ).componentCount = 2)
    (hne : (dartRibbonGraph n τ).componentOf u₁ ≠ (dartRibbonGraph n τ).componentOf u₂) :
    let M := dartRibbonGraph n τ
    let A : Finset (Fin n) :=
      Finset.univ.filter fun e ↦ M.componentOf ⟨2 * e.1, by omega⟩ = M.componentOf u₁
    0 < A.card ∧ A.card < n ∧
    ∃ (τ₁ : Perm (Fin (2 * A.card))) (τ₂ : Perm (Fin (2 * (n - A.card)))),
      τ = joinPerm A τ₁ τ₂ ∧
      (dartRibbonGraph A.card τ₁).IsConnected ∧
      (dartRibbonGraph (n - A.card) τ₂).IsConnected ∧
      (∃ x₁, splitDartEquiv A (Sum.inl x₁) = u₁) ∧
      (∃ y₂, splitDartEquiv A (Sum.inr y₂) = u₂) := by
  classical
  intro M A
  have hcomp_iff : ∀ d : Fin (2 * n), dartEdgeIdx d ∈ A ↔ M.componentOf d = M.componentOf u₁ := by
    intro d
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, dartEdgeIdx]
    by_cases hpar : d.1 % 2 = 0
    · have hd : (⟨2 * (d.1 / 2), by omega⟩ : Fin (2 * n)) = d := by ext; dsimp; omega
      rw [hd]
    · have hd : dartEdgeInvolution n ⟨2 * (d.1 / 2), by omega⟩ = d := by
        apply Fin.ext; rw [dartEdgeInvolution_val]; dsimp; split_ifs <;> omega
      have hce := M.componentOf_edgeRev ⟨2 * (d.1 / 2), by omega⟩
      change M.componentOf (dartEdgeInvolution n ⟨2 * (d.1 / 2), by omega⟩) = _ at hce
      rw [hd] at hce
      rw [hce]
  have hA_u1 : dartEdgeIdx u₁ ∈ A := (hcomp_iff u₁).mpr rfl
  have hA_u2 : dartEdgeIdx u₂ ∉ A := fun h ↦ hne.symm ((hcomp_iff u₂).mp h)
  have hA1 : 0 < A.card := Finset.card_pos.mpr ⟨dartEdgeIdx u₁, hA_u1⟩
  have hA2 : A.card < n := by
    have hlt : A.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h ↦ hA_u2 (h ▸ Finset.mem_univ _)⟩)
    simpa using hlt
  have hτ_mem : ∀ d, dartEdgeIdx (τ d) ∈ A ↔ dartEdgeIdx d ∈ A := fun d ↦ by
    rw [hcomp_iff, hcomp_iff]
    exact Iff.of_eq (congrArg (· = M.componentOf u₁) (M.componentOf_rot d))
  have hτ_inl : ∀ x : Fin (2 * A.card),
      ∃ x', (splitDartEquiv A).symm (τ (splitDartEquiv A (Sum.inl x))) = Sum.inl x' := fun x ↦ by
    rcases h : (splitDartEquiv A).symm (τ (splitDartEquiv A (Sum.inl x))) with x' | y'
    · exact ⟨x', rfl⟩
    · have hEq : τ (splitDartEquiv A (Sum.inl x)) = splitDartEquiv A (Sum.inr y') := by
        rw [← h, (splitDartEquiv A).apply_symm_apply]
      have h1 : dartEdgeIdx (τ (splitDartEquiv A (Sum.inl x))) ∈ A :=
        (hτ_mem _).mpr (dartEdgeIdx_splitDartEquiv_inl A x)
      rw [hEq] at h1
      exact absurd h1 (dartEdgeIdx_splitDartEquiv_inr A y')
  have hτ_inr : ∀ y : Fin (2 * (n - A.card)),
      ∃ y', (splitDartEquiv A).symm (τ (splitDartEquiv A (Sum.inr y))) = Sum.inr y' := fun y ↦ by
    rcases h : (splitDartEquiv A).symm (τ (splitDartEquiv A (Sum.inr y))) with x' | y'
    · have hEq : τ (splitDartEquiv A (Sum.inr y)) = splitDartEquiv A (Sum.inl x') := by
        rw [← h, (splitDartEquiv A).apply_symm_apply]
      have h1 : dartEdgeIdx (τ (splitDartEquiv A (Sum.inr y))) ∉ A :=
        fun hm ↦ dartEdgeIdx_splitDartEquiv_inr A y ((hτ_mem _).mp hm)
      rw [hEq] at h1
      exact absurd (dartEdgeIdx_splitDartEquiv_inl A x') h1
    · exact ⟨y', rfl⟩
  let f₁ : Fin (2 * A.card) → Fin (2 * A.card) := fun x ↦ (hτ_inl x).choose
  have hf₁ : ∀ x, τ (splitDartEquiv A (Sum.inl x)) = splitDartEquiv A (Sum.inl (f₁ x)) :=
    fun x ↦ by
      have := congrArg (splitDartEquiv A) (hτ_inl x).choose_spec
      simpa [f₁] using this
  have hf₁_inj : Function.Injective f₁ := fun x₁ x₂ h ↦
    Sum.inl.inj ((splitDartEquiv A).injective (τ.injective (by rw [hf₁, hf₁, h])))
  let τ₁ : Perm (Fin (2 * A.card)) :=
    Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
  let f₂ : Fin (2 * (n - A.card)) → Fin (2 * (n - A.card)) := fun y ↦ (hτ_inr y).choose
  have hf₂ : ∀ y, τ (splitDartEquiv A (Sum.inr y)) = splitDartEquiv A (Sum.inr (f₂ y)) := fun y ↦ by
    have := congrArg (splitDartEquiv A) (hτ_inr y).choose_spec
    simpa [f₂] using this
  have hf₂_inj : Function.Injective f₂ := fun y₁ y₂ h ↦
    Sum.inr.inj ((splitDartEquiv A).injective (τ.injective (by rw [hf₂, hf₂, h])))
  let τ₂ : Perm (Fin (2 * (n - A.card))) :=
    Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
  have hτ_eq : τ = joinPerm A τ₁ τ₂ := by
    ext d
    apply congrArg Fin.val
    rcases h : (splitDartEquiv A).symm d with x | y
    · have hd : d = splitDartEquiv A (Sum.inl x) := by
        rw [← h, (splitDartEquiv A).apply_symm_apply]
      rw [hd, joinPerm_apply_inl]
      exact hf₁ x
    · have hd : d = splitDartEquiv A (Sum.inr y) := by
        rw [← h, (splitDartEquiv A).apply_symm_apply]
      rw [hd, joinPerm_apply_inr]
      exact hf₂ y
  have hx₁ : ∃ x₁, splitDartEquiv A (Sum.inl x₁) = u₁ := by
    rcases h : (splitDartEquiv A).symm u₁ with x₁ | y₁
    · exact ⟨x₁, by rw [← h, (splitDartEquiv A).apply_symm_apply]⟩
    · have hu : u₁ = splitDartEquiv A (Sum.inr y₁) := by
        rw [← h, (splitDartEquiv A).apply_symm_apply]
      exact absurd (hu ▸ hA_u1) (dartEdgeIdx_splitDartEquiv_inr A y₁)
  have hy₂ : ∃ y₂, splitDartEquiv A (Sum.inr y₂) = u₂ := by
    rcases h : (splitDartEquiv A).symm u₂ with x₂ | y₂
    · have hu : u₂ = splitDartEquiv A (Sum.inl x₂) := by
        rw [← h, (splitDartEquiv A).apply_symm_apply]
      exact absurd (dartEdgeIdx_splitDartEquiv_inl A x₂) (hu ▸ hA_u2)
    · exact ⟨y₂, by rw [← h, (splitDartEquiv A).apply_symm_apply]⟩
  have hcomp_univ : (Finset.univ : Finset M.ConnectedComponent) =
      {M.componentOf u₁, M.componentOf u₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← M.componentCount_def, hc2, Finset.card_pair hne]
  have hcomp_inr : ∀ y : Fin (2 * (n - A.card)),
      M.componentOf (splitDartEquiv A (Sum.inr y)) = M.componentOf u₂ := fun y ↦ by
    have hmem : M.componentOf (splitDartEquiv A (Sum.inr y)) ∈
        ({M.componentOf u₁, M.componentOf u₂} : Finset M.ConnectedComponent) := by
      rw [← hcomp_univ]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact absurd ((hcomp_iff _).mpr h1) (dartEdgeIdx_splitDartEquiv_inr A y)
    · exact h2
  have hmono_restrict : ∀ g : M.monodromyGroup,
      ∃ (g₁ : (dartRibbonGraph A.card τ₁).monodromyGroup)
        (g₂ : (dartRibbonGraph (n - A.card) τ₂).monodromyGroup),
        (∀ x, g.1 (splitDartEquiv A (Sum.inl x)) = splitDartEquiv A (Sum.inl (g₁.1 x))) ∧
        (∀ y, g.1 (splitDartEquiv A (Sum.inr y)) = splitDartEquiv A (Sum.inr (g₂.1 y))) := by
    intro g
    have hsub : M.monodromyGroup ≤
        { carrier := {ρ : Perm M.D |
            ∃ (g₁ : (dartRibbonGraph A.card τ₁).monodromyGroup)
              (g₂ : (dartRibbonGraph (n - A.card) τ₂).monodromyGroup),
              (∀ x, ρ (splitDartEquiv A (Sum.inl x)) = splitDartEquiv A (Sum.inl (g₁.1 x))) ∧
              (∀ y, ρ (splitDartEquiv A (Sum.inr y)) = splitDartEquiv A (Sum.inr (g₂.1 y)))}
          mul_mem' := fun {ρ₁ ρ₂} ⟨g₁, g₂, hl₁, hr₁⟩ ⟨h₁, h₂, hl₂, hr₂⟩ ↦
            ⟨g₁ * h₁, g₂ * h₂,
              fun x ↦ (congrArg ρ₁ (hl₂ x)).trans (hl₁ (h₁.1 x)),
              fun y ↦ (congrArg ρ₁ (hr₂ y)).trans (hr₁ (h₂.1 y))⟩
          one_mem' := ⟨1, 1, fun _ ↦ rfl, fun _ ↦ rfl⟩
          inv_mem' := fun {ρ} ⟨g₁, g₂, hl, hr⟩ ↦
            ⟨g₁⁻¹, g₂⁻¹,
              fun x ↦ ρ.injective (by
                have hL : ρ (ρ⁻¹ (splitDartEquiv A (Sum.inl x))) =
                    splitDartEquiv A (Sum.inl x) := ρ.apply_symm_apply _
                have hR : ρ (splitDartEquiv A (Sum.inl (g₁⁻¹.1 x))) =
                    splitDartEquiv A (Sum.inl (g₁.1 (g₁⁻¹.1 x))) := hl (g₁⁻¹.1 x)
                have hg1 : g₁.1 (g₁⁻¹.1 x) = x := g₁.1.apply_symm_apply x
                exact hL.trans (by rw [hR, hg1])),
              fun y ↦ ρ.injective (by
                have hL : ρ (ρ⁻¹ (splitDartEquiv A (Sum.inr y))) =
                    splitDartEquiv A (Sum.inr y) := ρ.apply_symm_apply _
                have hR : ρ (splitDartEquiv A (Sum.inr (g₂⁻¹.1 y))) =
                    splitDartEquiv A (Sum.inr (g₂.1 (g₂⁻¹.1 y))) := hr (g₂⁻¹.1 y)
                have hg2 : g₂.1 (g₂⁻¹.1 y) = y := g₂.1.apply_symm_apply y
                exact hL.trans (by rw [hR, hg2]))⟩ } := by
      rw [M.monodromyGroup_def, Subgroup.closure_le]
      intro ρ hρ
      rcases hρ with hρ | hρ
      · rw [hρ]
        refine ⟨⟨τ₁, (dartRibbonGraph A.card τ₁).rot_mem_monodromyGroup⟩,
          ⟨τ₂, (dartRibbonGraph (n - A.card) τ₂).rot_mem_monodromyGroup⟩,
          fun x ↦ by change τ _ = _; rw [hτ_eq, joinPerm_apply_inl]; rfl,
          fun y ↦ by change τ _ = _; rw [hτ_eq, joinPerm_apply_inr]; rfl⟩
      · rw [hρ]
        refine ⟨⟨dartEdgeInvolution A.card,
            (dartRibbonGraph A.card τ₁).edgeRev_mem_monodromyGroup⟩,
          ⟨dartEdgeInvolution (n - A.card),
            (dartRibbonGraph (n - A.card) τ₂).edgeRev_mem_monodromyGroup⟩,
          fun x ↦ (splitDartEquiv_edgeRev_inl A x).symm,
          fun y ↦ (splitDartEquiv_edgeRev_inr A y).symm⟩
    exact hsub g.2
  have hconn₁ : (dartRibbonGraph A.card τ₁).IsConnected := by
    rw [(dartRibbonGraph A.card τ₁).isConnected_iff]
    refine ⟨⟨⟨0, by omega⟩⟩, ⟨fun x₁ x₂ ↦ ?_⟩⟩
    have hc : M.componentOf (splitDartEquiv A (Sum.inl x₂)) =
        M.componentOf (splitDartEquiv A (Sum.inl x₁)) :=
      ((hcomp_iff _).mp (dartEdgeIdx_splitDartEquiv_inl A x₂)).trans
        ((hcomp_iff _).mp (dartEdgeIdx_splitDartEquiv_inl A x₁)).symm
    obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp hc
    obtain ⟨g₁, _, hl, _⟩ := hmono_restrict g
    refine ⟨g₁, ?_⟩
    have hg' : g.1 (splitDartEquiv A (Sum.inl x₁)) = splitDartEquiv A (Sum.inl x₂) := hg
    have hEq : splitDartEquiv A (Sum.inl (g₁.1 x₁)) = splitDartEquiv A (Sum.inl x₂) :=
      (hl x₁).symm.trans hg'
    exact Sum.inl.inj ((splitDartEquiv A).injective hEq)
  have hconn₂ : (dartRibbonGraph (n - A.card) τ₂).IsConnected := by
    rw [(dartRibbonGraph (n - A.card) τ₂).isConnected_iff]
    refine ⟨⟨⟨0, by omega⟩⟩, ⟨fun y₁ y₂ ↦ ?_⟩⟩
    have hc : M.componentOf (splitDartEquiv A (Sum.inr y₂)) =
        M.componentOf (splitDartEquiv A (Sum.inr y₁)) :=
      (hcomp_inr y₂).trans (hcomp_inr y₁).symm
    obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp hc
    obtain ⟨_, g₂, _, hr⟩ := hmono_restrict g
    refine ⟨g₂, ?_⟩
    have hg' : g.1 (splitDartEquiv A (Sum.inr y₁)) = splitDartEquiv A (Sum.inr y₂) := hg
    have hEq : splitDartEquiv A (Sum.inr (g₂.1 y₁)) = splitDartEquiv A (Sum.inr y₂) :=
      (hr y₁).symm.trans hg'
    exact Sum.inr.inj ((splitDartEquiv A).injective hEq)
  exact ⟨hA1, hA2, τ₁, τ₂, hτ_eq, hconn₁, hconn₂, hx₁, hy₂⟩

end TwoComponentSplit

end PaperLib.RootedMap
