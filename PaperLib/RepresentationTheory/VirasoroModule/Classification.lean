module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.List.TFAE
public import PaperLib.RepresentationTheory.VirasoroModule.HighestWeight
public import PaperLib.RepresentationTheory.VirasoroModule.LocalFiniteness

/-!
# Classification of Simple Virasoro Modules Locally Finite over a Positive Part

This file establishes the equivalence between modewise and subalgebra local finiteness on simple
Virasoro modules, positive-tail annihilator recovery, and the classification of simple Virasoro
modules locally finite over a positive part:

* `finite_lieSpan_posTail_of_eigenvalue`, `isLocallyFinite_posTail_iff_forall_virasoroModeSpan`,
  and `isLocallyFinite_posTail_iff_forall_gen`: over an algebraically closed field `K` of
  characteristic zero, an irreducible `VirasoroAlgebra K`-module is locally finite over
  `posTailSubalgebra K k` iff it is locally finite over every individual mode `l_i` (`i > k`).
* `exists_posTail_annihilator_of_forall_gen_nilpotent`: if every mode `l_i` (`i > k`) acts locally
  nilpotently on a nontrivial `posTailSubalgebra K k`-module `V`, then `V` contains a nonzero
  vector killed by all `l_i` (`i > k`).
* `inducedCentralPosTailAnnihilatorEquiv`: for minimal `k ≥ 1` such that `posTailAnnihilator K k L`
  is nontrivial on an irreducible `VirasoroAlgebra K`-module `L` of central charge `θ`,
  `posTailAnnihilator K k L` (`N`) is an irreducible `nonnegSubalgebra K`-module on which `l_k`
  acts injectively, and `InducedCentral K θ N ≃ₗ⁅K,VirasoroAlgebra K⁆ L`.

## Main declarations

* `VirasoroAlgebra.virasoroModeSpan`: 1-dimensional Lie subalgebra spanned by `gen K i`.
* `VirasoroAlgebra.finite_lieSpan_posTail_of_eigenvalue`,
  `VirasoroAlgebra.isLocallyFinite_posTail_iff_forall_virasoroModeSpan`, and
  `VirasoroAlgebra.isLocallyFinite_posTail_iff_forall_gen`: equivalence between modewise and
  subalgebra local finiteness over `posTailSubalgebra K k`.
* `VirasoroAlgebra.exists_posTail_annihilator_of_forall_gen_nilpotent`: existence of a nonzero
  positive-tail annihilator vector under modewise local nilpotency.
* `VirasoroAlgebra.inducedCentralPosTailAnnihilatorEquiv` and
  `VirasoroAlgebra.isIrreducible_and_injective_posTailAnnihilator`: canonical isomorphism
  `InducedCentral K θ (posTailAnnihilator K k L) ≃ₗ⁅K,VirasoroAlgebra K⁆ L`.
* `VirasoroAlgebra.locallyFinite_posTail_tfae`: three-way classification of simple Virasoro modules
  locally finite over a positive part.
-/

public section

universe u

namespace VirasoroAlgebra

section LocalFinitenessEquiv

/-- One-dimensional subalgebra of `VirasoroAlgebra K` spanned by `gen K i`. -/
noncomputable def virasoroModeSpan (K : Type*) [Field K] [CharZero K] (i : ℤ) :
    LieSubalgebra K (VirasoroAlgebra K) :=
  LieSubalgebra.lieSpan K (VirasoroAlgebra K) {gen K i}

/-- Underlying set characterization of `virasoroModeSpan`. -/
theorem virasoroModeSpan_def (K : Type*) [Field K] [CharZero K] (i : ℤ) :
    virasoroModeSpan K i = LieSubalgebra.lieSpan K (VirasoroAlgebra K) {gen K i} := by rfl

variable {K : Type*} [Field K] [CharZero K]

private abbrev PosIdx (k : ℕ) : Type := {j : ℕ // k < j}

private noncomputable def extendByMode {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V]
    (i : ℕ) (hi : k < i)
    (hlf : LieModule.IsLocallyFinite K (posTailModeSpan K k i hi) V)
    (uh : {U : Submodule K V // U.FG}) : {U : Submodule K V // U.FG} := by
  classical
  let F : Finset V := uh.2.choose
  let U' : Submodule K V :=
    F.sup fun u ↦ (LieSubmodule.lieSpan K (posTailModeSpan K k i hi) {u}).toSubmodule
  have hFG : U'.FG := by
    dsimp [U']
    induction F using Finset.induction_on with
    | empty => simp [Submodule.fg_bot]
    | @insert u S _ ih =>
      rw [Finset.sup_insert]
      have hu_fg : (LieSubmodule.lieSpan K (posTailModeSpan K k i hi) {u}).toSubmodule.FG :=
        Module.Finite.iff_fg.mp ((LieModule.isLocallyFinite_def K _ V).mp hlf u)
      exact Submodule.FG.sup hu_fg ih
  exact ⟨U', hFG⟩

private lemma le_extendByMode {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V]
    (i : ℕ) (hi : k < i) (hlf : LieModule.IsLocallyFinite K (posTailModeSpan K k i hi) V)
    (uh : {U : Submodule K V // U.FG}) :
    uh.1 ≤ (extendByMode i hi hlf uh).1 := by
  classical
  have hspan := uh.2.choose_spec
  rw [← hspan, Submodule.span_le]
  intro u hu
  change u ∈ uh.2.choose.sup
    fun w ↦ (LieSubmodule.lieSpan K (posTailModeSpan K k i hi) {w}).toSubmodule
  have hu_mem : u ∈ (LieSubmodule.lieSpan K (posTailModeSpan K k i hi) {u}).toSubmodule :=
    LieSubmodule.subset_lieSpan (Set.mem_singleton u)
  exact Finset.le_sup (f := fun w ↦
    (LieSubmodule.lieSpan K (posTailModeSpan K k i hi) {w}).toSubmodule) hu hu_mem

private lemma lie_mem_extendByMode {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V]
    (i : ℕ) (hi : k < i) (hlf : LieModule.IsLocallyFinite K (posTailModeSpan K k i hi) V)
    (uh : {U : Submodule K V // U.FG}) {w : V} (hw : w ∈ (extendByMode i hi hlf uh).1) :
    ⁅posTailGen K k i hi, w⁆ ∈ (extendByMode i hi hlf uh).1 := by
  classical
  change w ∈ uh.2.choose.sup _ at hw
  change ⁅posTailGen K k i hi, w⁆ ∈ uh.2.choose.sup _
  let g (u : V) : Submodule K V :=
    (LieSubmodule.lieSpan K (posTailModeSpan K k i hi) {u}).toSubmodule
  have hg : ∀ (u : V) {z : V}, z ∈ g u → ⁅posTailGen K k i hi, z⁆ ∈ g u := fun u {z} hz ↦ by
    have hx : posTailGen K k i hi ∈ posTailModeSpan K k i hi := by
      rw [posTailModeSpan_def K]
      exact LieSubalgebra.subset_lieSpan (Set.mem_singleton _)
    exact (LieSubmodule.lieSpan K (posTailModeSpan K k i hi) {u}).lie_mem
      (x := ⟨posTailGen K k i hi, hx⟩) hz
  have hsup : ∀ (S : Finset V) {z : V}, z ∈ S.sup g → ⁅posTailGen K k i hi, z⁆ ∈ S.sup g := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro z hz; simp at hz; simp [hz]
    | @insert u S _ ih =>
      intro z hz; rw [Finset.sup_insert] at hz ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      rw [lie_add]; exact Submodule.add_mem_sup (hg u ha) (ih hb)
  exact hsup uh.2.choose hw

private noncomputable def modeChain {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V]
    (hlf : ∀ i : ℕ, (hi : k < i) → LieModule.IsLocallyFinite K (posTailModeSpan K k i hi) V)
    (v : V) : ℕ → {U : Submodule K V // U.FG}
  | 0 => ⟨Submodule.span K {v}, Submodule.fg_span_singleton v⟩
  | t + 1 =>
      extendByMode (k + 2 + t) (show k < k + 2 + t by omega)
        (hlf (k + 2 + t) (show k < k + 2 + t by omega)) (modeChain hlf v t)

private lemma modeChain_zero {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V]
    (hlf : ∀ i : ℕ, (hi : k < i) → LieModule.IsLocallyFinite K (posTailModeSpan K k i hi) V)
    (v : V) :
    (modeChain hlf v 0).1 = Submodule.span K {v} := by rfl

private lemma modeChain_succ {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V]
    (hlf : ∀ i : ℕ, (hi : k < i) → LieModule.IsLocallyFinite K (posTailModeSpan K k i hi) V)
    (v : V) (t : ℕ) :
    modeChain hlf v (t + 1) =
      extendByMode (k + 2 + t) (show k < k + 2 + t by omega)
        (hlf (k + 2 + t) (show k < k + 2 + t by omega)) (modeChain hlf v t) := by rfl

private noncomputable def actPosWord {k : ℕ} {V : Type*} [AddCommGroup V]
    [LieRingModule (posTailSubalgebra K k) V]
    (w : List (PosIdx k)) (u : V) : V :=
  w.foldr (fun j x ↦ ⁅posTailGen K k j.1 j.2, x⁆) u

@[simp] private lemma actPosWord_nil {k : ℕ} {V : Type*} [AddCommGroup V]
    [LieRingModule (posTailSubalgebra K k) V] (u : V) :
    actPosWord (K := K) ([] : List (PosIdx k)) u = u := rfl

@[simp] private lemma actPosWord_cons {k : ℕ} {V : Type*} [AddCommGroup V]
    [LieRingModule (posTailSubalgebra K k) V]
    (j : PosIdx k) (w : List (PosIdx k)) (u : V) :
    actPosWord (K := K) (j :: w) u = ⁅posTailGen K k j.1 j.2, actPosWord (K := K) w u⁆ := rfl

private lemma actPosWord_append {k : ℕ} {V : Type*} [AddCommGroup V]
    [LieRingModule (posTailSubalgebra K k) V]
    (w₁ w₂ : List (PosIdx k)) (u : V) :
    actPosWord (K := K) (w₁ ++ w₂) u = actPosWord (K := K) w₁ (actPosWord (K := K) w₂ u) :=
  List.foldr_append

private lemma actPosWord_add {k : ℕ} {V : Type*} [AddCommGroup V]
    [LieRingModule (posTailSubalgebra K k) V]
    (w : List (PosIdx k)) (a b : V) :
    actPosWord (K := K) w (a + b) = actPosWord (K := K) w a + actPosWord (K := K) w b := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [actPosWord_cons, ih, lie_add]

private lemma actPosWord_sub {k : ℕ} {V : Type*} [AddCommGroup V]
    [LieRingModule (posTailSubalgebra K k) V]
    (w : List (PosIdx k)) (a b : V) :
    actPosWord (K := K) w (a - b) = actPosWord (K := K) w a - actPosWord (K := K) w b := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [actPosWord_cons, ih, lie_sub]

private lemma actPosWord_smul {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    (w : List (PosIdx k)) (c : K) (a : V) :
    actPosWord (K := K) w (c • a) = c • actPosWord (K := K) w a := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [actPosWord_cons, ih, lie_smul]

private lemma actPosWord_swap_sub {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    (u₁ : List (PosIdx k)) (a b : PosIdx k) (u₂ : List (PosIdx k)) (v : V) :
    actPosWord (K := K) (u₁ ++ a :: b :: u₂) v - actPosWord (K := K) (u₁ ++ b :: a :: u₂) v =
      (((b.1 : ℤ) - (a.1 : ℤ) : K)) •
        actPosWord (K := K) (u₁ ++ ⟨a.1 + b.1, by have := a.2; omega⟩ :: u₂) v := by
  rw [actPosWord_append, actPosWord_append, ← actPosWord_sub, actPosWord_cons, actPosWord_cons,
    actPosWord_cons, actPosWord_cons, leibniz_lie, add_sub_cancel_right, lie_posTailGen,
    smul_lie, actPosWord_smul, actPosWord_append, actPosWord_cons]

private def insDesc {k : ℕ} (a : PosIdx k) : List (PosIdx k) → List (PosIdx k)
  | [] => [a]
  | b :: l => if b.1 ≤ a.1 then a :: b :: l else b :: insDesc a l

private def sortDesc {k : ℕ} : List (PosIdx k) → List (PosIdx k)
  | [] => []
  | a :: l => insDesc a (sortDesc l)

private lemma length_insDesc {k : ℕ} (a : PosIdx k) (l : List (PosIdx k)) :
    (insDesc a l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => dsimp [insDesc]; by_cases h : b.1 ≤ a.1 <;> simp [h, ih]

private lemma length_sortDesc {k : ℕ} (w : List (PosIdx k)) :
    (sortDesc w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [sortDesc, length_insDesc, ih]

private lemma mem_insDesc {k : ℕ} {a x : PosIdx k} {l : List (PosIdx k)} :
    x ∈ insDesc a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [insDesc]
  | cons b l ih =>
    dsimp [insDesc]
    by_cases h : b.1 ≤ a.1 <;> [ simp [h]; simp [h, ih, or_left_comm] ]

private lemma mem_sortDesc {k : ℕ} {x : PosIdx k} {w : List (PosIdx k)} :
    x ∈ sortDesc w ↔ x ∈ w := by
  induction w with
  | nil => simp [sortDesc]
  | cons a w ih => simp [sortDesc, mem_insDesc, ih]

private lemma pairwise_insDesc {k : ℕ} (a : PosIdx k) {l : List (PosIdx k)}
    (hl : l.Pairwise (fun x y ↦ y.1 ≤ x.1)) :
    (insDesc a l).Pairwise (fun x y ↦ y.1 ≤ x.1) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons b l ih =>
    obtain ⟨hbl, hl'⟩ := List.pairwise_cons.mp hl
    dsimp [insDesc]
    by_cases h : b.1 ≤ a.1
    · simp only [h, ↓reduceIte]
      exact List.pairwise_cons.mpr
        ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ h) (fun hm ↦ le_trans (hbl y hm) h),
          hl⟩
    · simp only [h, ↓reduceIte]
      exact List.pairwise_cons.mpr
        ⟨fun y hy ↦ (mem_insDesc.mp hy).elim (fun e ↦ e ▸ by omega) (hbl y), ih hl'⟩

private lemma pairwise_sortDesc {k : ℕ} (w : List (PosIdx k)) :
    (sortDesc w).Pairwise (fun x y ↦ y.1 ≤ x.1) := by
  induction w with
  | nil => exact List.Pairwise.nil
  | cons a w ih => exact pairwise_insDesc a ih

private lemma actPosWord_insDesc_sub_mem {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    {W : Submodule K V} {v : V} {D : ℕ}
    (hshort : ∀ u : List (PosIdx k), u.length < D → actPosWord (K := K) u v ∈ W)
    (a : PosIdx k) (l : List (PosIdx k)) :
    ∀ u₁ : List (PosIdx k), u₁.length + (a :: l).length = D →
      actPosWord (K := K) (u₁ ++ a :: l) v - actPosWord (K := K) (u₁ ++ insDesc a l) v ∈ W := by
  induction l with
  | nil => intro _ _; simp [insDesc]
  | cons b l ih =>
    intro u₁ hlen
    dsimp [insDesc]
    by_cases h : b.1 ≤ a.1
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hsw := actPosWord_swap_sub (K := K) u₁ a b l v
      have hsw_mem : actPosWord (K := K) (u₁ ++ a :: b :: l) v -
          actPosWord (K := K) (u₁ ++ b :: a :: l) v ∈ W := by
        rw [hsw]
        refine W.smul_mem _ (hshort _ ?_)
        simp only [List.length_append, List.length_cons] at hlen ⊢; omega
      have hih := ih (u₁ ++ [b])
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
      simp only [List.append_assoc, List.singleton_append] at hih
      have hadd := W.add_mem hsw_mem hih
      rwa [sub_add_sub_cancel] at hadd

private lemma actPosWord_sortDesc_sub_mem {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    {W : Submodule K V} {v : V} {D : ℕ}
    (hshort : ∀ u : List (PosIdx k), u.length < D → actPosWord (K := K) u v ∈ W)
    (w : List (PosIdx k)) :
    ∀ u₁ : List (PosIdx k), u₁.length + w.length = D →
      actPosWord (K := K) (u₁ ++ w) v - actPosWord (K := K) (u₁ ++ sortDesc w) v ∈ W := by
  induction w with
  | nil => intro _ _; simp [sortDesc]
  | cons a w ih =>
    intro u₁ hlen
    dsimp only [sortDesc]
    have h1 := ih (u₁ ++ [a])
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
    simp only [List.append_assoc, List.singleton_append] at h1
    have h2 := actPosWord_insDesc_sub_mem hshort a (sortDesc w) u₁
      (by simp only [List.length_cons, length_sortDesc] at hlen ⊢; exact hlen)
    have hadd := W.add_mem h1 h2
    rwa [sub_add_sub_cancel] at hadd

private lemma actPosWord_moveToEnd_sub_mem {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    {W : Submodule K V} {v : V} {D : ℕ}
    (hshort : ∀ u : List (PosIdx k), u.length < D → actPosWord (K := K) u v ∈ W)
    (j₀ : PosIdx k) (u₂ : List (PosIdx k)) :
    ∀ u₁ : List (PosIdx k), u₁.length + (j₀ :: u₂).length = D →
      actPosWord (K := K) (u₁ ++ j₀ :: u₂) v - actPosWord (K := K) ((u₁ ++ u₂) ++ [j₀]) v ∈ W := by
  induction u₂ with
  | nil => intro _ _; simp
  | cons b u₂ ih =>
    intro u₁ hlen
    have hsw := actPosWord_swap_sub (K := K) u₁ j₀ b u₂ v
    have hsw_mem : actPosWord (K := K) (u₁ ++ j₀ :: b :: u₂) v -
        actPosWord (K := K) (u₁ ++ b :: j₀ :: u₂) v ∈ W := by
      rw [hsw]
      refine W.smul_mem _ (hshort _ ?_)
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hih := ih (u₁ ++ [b])
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
    simp only [List.append_assoc, List.singleton_append] at hih
    have hadd := W.add_mem hsw_mem hih
    rw [sub_add_sub_cancel] at hadd
    simpa only [List.append_assoc, List.cons_append] using hadd

private lemma actPosWord_mem_of_sorted_and_span {k m : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    {W : Submodule K V} {v : V}
    (hsorted : ∀ w : List (PosIdx k), w.Pairwise (fun x y ↦ y.1 ≤ x.1) →
      (∀ j ∈ w, k + 2 ≤ j.1 ∧ j.1 ≤ m) → actPosWord (K := K) w v ∈ W)
    (hspan_v : ∀ j : ℕ, (hj : k < j) →
      ⁅posTailGen K k j hj, v⁆ ∈ Submodule.span K ({v} ∪
        Set.range fun q : Finset.Icc (k + 2) m ↦
          ⁅posTailGen K k q.1 (by have := (Finset.mem_Icc.mp q.2).1; omega), v⁆)) :
    ∀ (D B : ℕ) (w : List (PosIdx k)), w.length = D →
      (w.filter fun j ↦ ¬ (k + 2 ≤ j.1 ∧ j.1 ≤ m)).length = B →
      actPosWord (K := K) w v ∈ W := by
  classical
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ihD =>
    have hshort : ∀ u : List (PosIdx k), u.length < D → actPosWord (K := K) u v ∈ W :=
      fun u hu ↦ ihD u.length hu _ u rfl rfl
    intro B
    induction B with
    | zero =>
      intro w hlen hB0
      have hgood : ∀ j ∈ w, k + 2 ≤ j.1 ∧ j.1 ≤ m := fun j hj ↦ by
        by_contra hnot
        have hmem_f : j ∈ w.filter (fun x ↦ ¬ (k + 2 ≤ x.1 ∧ x.1 ≤ m)) :=
          List.mem_filter.mpr ⟨hj, decide_eq_true hnot⟩
        have hpos : 0 < (w.filter _).length := List.length_pos_of_mem hmem_f
        omega
      have hsort_W : actPosWord (K := K) (sortDesc w) v ∈ W :=
        hsorted (sortDesc w) (pairwise_sortDesc w) fun j hj ↦ hgood j (mem_sortDesc.mp hj)
      have hdiff := actPosWord_sortDesc_sub_mem hshort w [] (by simpa using hlen)
      simp only [List.nil_append] at hdiff
      have hadd := W.add_mem hdiff hsort_W
      rwa [sub_add_cancel] at hadd
    | succ B ihB =>
      intro w hlen hB
      have hne : (w.filter fun j ↦ ¬ (k + 2 ≤ j.1 ∧ j.1 ≤ m)) ≠ [] :=
        List.ne_nil_of_length_eq_add_one hB
      obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil _ hne
      have hj₀_mem : j₀ ∈ w := (List.mem_filter.mp hj₀).1
      have hj₀_bad : ¬ (k + 2 ≤ j₀.1 ∧ j₀.1 ≤ m) :=
        of_decide_eq_true (List.mem_filter.mp hj₀).2
      obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hj₀_mem
      let u := u₁ ++ u₂
      have hu_len : u.length + 1 = D := by
        dsimp [u]
        simp only [List.length_append, List.length_cons] at hlen ⊢; omega
      have hu_B : (u.filter fun j ↦ ¬ (k + 2 ≤ j.1 ∧ j.1 ≤ m)).length = B := by
        dsimp [u] at hB ⊢
        rw [List.filter_append, List.filter_cons] at hB
        simp only [decide_eq_true hj₀_bad, ↓reduceIte, List.length_append, List.length_cons] at hB
        rw [List.filter_append, List.length_append]; omega
      have hmove := actPosWord_moveToEnd_sub_mem hshort j₀ u₂ u₁
        (by rw [← List.length_append]; exact hlen)
      have hend_mem : actPosWord (K := K) (u ++ [j₀]) v ∈ W := by
        rw [actPosWord_append (w₁ := u) (w₂ := [j₀]), actPosWord_cons, actPosWord_nil]
        have hu0 : actPosWord (K := K) u (0 : V) = 0 := by
          clear hmove hu_B hu_len hshort ihB ihD
          induction u with | nil => rfl | cons x xs ih => simp [actPosWord_cons, ih]
        refine Submodule.span_induction ?_ (by rw [hu0]; exact W.zero_mem)
          (fun a b _ _ ha hb ↦ by rw [actPosWord_add]; exact W.add_mem ha hb)
          (fun c a _ ha ↦ by rw [actPosWord_smul]; exact W.smul_mem c ha) (hspan_v j₀.1 j₀.2)
        intro y hy
        rcases hy with rfl | ⟨⟨q, hq_Icc⟩, rfl⟩
        · exact hshort u (by omega)
        · let qp : PosIdx k := ⟨q, by have := (Finset.mem_Icc.mp hq_Icc).1; omega⟩
          have heq_q : actPosWord (K := K) u ⁅posTailGen K k qp.1 qp.2, v⁆ =
              actPosWord (K := K) (u ++ [qp]) v := by
            rw [actPosWord_append (w₁ := u) (w₂ := [qp]), actPosWord_cons, actPosWord_nil]
          rw [heq_q]
          refine ihB (u ++ [qp]) (by simp [hu_len]) ?_
          have hqp_neg : decide (¬ (k + 2 ≤ qp.1 ∧ qp.1 ≤ m)) = false :=
            decide_eq_false (not_not.mpr (Finset.mem_Icc.mp hq_Icc))
          rw [List.filter_append, List.filter_cons]
          simp only [hqp_neg, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
          exact hu_B
      have hadd := W.add_mem hmove hend_mem
      rwa [sub_add_cancel] at hadd

/-- **Core finite-submodule construction**:
if every `l_i` (`i > k`) acts locally finitely on a `posTailSubalgebra K k`-module `V` and `v : V`
satisfies `l_{k+1} v = μ • v`, then `LieSubmodule.lieSpan K (posTailSubalgebra K k) {v}` is
finite-dimensional over `K`. -/
theorem finite_lieSpan_posTail_of_eigenvalue {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    (hlf : ∀ i : ℕ, (hi : k < i) → LieModule.IsLocallyFinite K (posTailModeSpan K k i hi) V)
    {v : V} {μ : K} (hv : ⁅posTailGen K k (k + 1) (lt_add_one k), v⁆ = μ • v) :
    Module.Finite K (LieSubmodule.lieSpan K (posTailSubalgebra K k) {v}) := by
  classical
  obtain ⟨m, hm_ge, hspan_v⟩ :=
    exists_finset_span_posTail_of_eigenvalue (hlf (k + 1) (lt_add_one k)) hv
  have hchain_mono : ∀ {a b : ℕ}, a ≤ b → (modeChain hlf v a).1 ≤ (modeChain hlf v b).1 := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step b _ ih => rw [modeChain_succ]; exact le_trans ih (le_extendByMode _ _ _ _)
  let W : Submodule K V := (modeChain hlf v (m - (k + 1))).1
  have _ : Module.Finite K W := Module.Finite.iff_fg.mpr (modeChain hlf v (m - (k + 1))).2
  have hsorted : ∀ (t : ℕ) (w : List (PosIdx k)),
      w.Pairwise (fun x y ↦ y.1 ≤ x.1) →
      (∀ j ∈ w, k + 2 ≤ j.1 ∧ j.1 ≤ k + 1 + t) →
      actPosWord (K := K) w v ∈ (modeChain hlf v t).1 := by
    intro t
    induction t with
    | zero =>
      intro w _ hrange
      cases w with
      | nil =>
        rw [actPosWord_nil, modeChain_zero]
        exact Submodule.subset_span (Set.mem_singleton v)
      | cons j _ => exfalso; have := hrange j List.mem_cons_self; omega
    | succ t iht =>
      intro w hpw hrange
      induction w with
      | nil =>
        rw [actPosWord_nil]
        refine hchain_mono (Nat.zero_le _) ?_
        rw [modeChain_zero]
        exact Submodule.subset_span (Set.mem_singleton v)
      | cons j w ihw =>
        obtain ⟨hjw, hpw'⟩ := List.pairwise_cons.mp hpw
        by_cases hj_le : j.1 ≤ k + 1 + t
        · refine hchain_mono (Nat.le_succ t) (iht (j :: w) hpw fun x hx ↦ ?_)
          rcases List.mem_cons.mp hx with hxj | hxw
          · rw [hxj]; exact ⟨(hrange j List.mem_cons_self).1, hj_le⟩
          · exact ⟨(hrange x (List.mem_cons_of_mem j hxw)).1, le_trans (hjw x hxw) hj_le⟩
        · have hj_eq : j.1 = k + 2 + t := by have := (hrange j List.mem_cons_self).2; omega
          have hw_mem : actPosWord (K := K) w v ∈ (modeChain hlf v (t + 1)).1 :=
            ihw hpw' fun x hx ↦ hrange x (List.mem_cons_of_mem j hx)
          rw [actPosWord_cons]
          have hgen_eq : posTailGen K k j.1 j.2 =
              posTailGen K k (k + 2 + t) (show k < k + 2 + t by omega) := by
            apply Subtype.ext; simp only [coe_posTailGen, hj_eq]
          rw [hgen_eq]
          rw [modeChain_succ] at hw_mem ⊢
          exact lie_mem_extendByMode _ _ _ _ hw_mem
  have hall_words := actPosWord_mem_of_sorted_and_span (W := W)
    (fun w hpw hr ↦ hsorted (m - (k + 1)) w hpw fun j hj ↦ by
      rw [show k + 1 + (m - (k + 1)) = m by omega]; exact hr j hj) hspan_v
  let S_all : Submodule K V :=
    Submodule.span K (Set.range fun w : List (PosIdx k) ↦ actPosWord (K := K) w v)
  have hS_le_W : S_all ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨w, rfl⟩; exact hall_words w.length _ w rfl rfl
  have hS_lie : ∀ (x : posTailSubalgebra K k) (z : V), z ∈ S_all → ⁅x, z⁆ ∈ S_all :=
    fun x z hz ↦ by
      have hx : x ∈ (⊤ : Submodule K (posTailSubalgebra K k)) := trivial
      rw [← posTailSubalgebra_span_posTailGen K k] at hx
      refine Submodule.span_induction ?_ (by rw [zero_lie]; exact S_all.zero_mem)
        (fun a b _ _ ha hb ↦ by rw [add_lie]; exact S_all.add_mem ha hb)
        (fun c a _ ha ↦ by rw [smul_lie]; exact S_all.smul_mem c ha) hx
      rintro _ ⟨j, rfl⟩
      refine Submodule.span_induction ?_ (by rw [lie_zero]; exact S_all.zero_mem)
        (fun a b _ _ ha hb ↦ by rw [lie_add]; exact S_all.add_mem ha hb)
        (fun c a _ ha ↦ by rw [lie_smul]; exact S_all.smul_mem c ha) hz
      rintro _ ⟨w, rfl⟩
      exact Submodule.subset_span ⟨j :: w, rfl⟩
  let SLie : LieSubmodule K (posTailSubalgebra K k) V :=
    { S_all with lie_mem := fun {x z} hz ↦ hS_lie x z hz }
  have hvS : v ∈ SLie := Submodule.subset_span ⟨[], rfl⟩
  have hle : (LieSubmodule.lieSpan K (posTailSubalgebra K k) {v} : Submodule K V) ≤ W :=
    le_trans (LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hvS)) hS_le_W
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- **Fixed-index Modewise vs Subalgebra Local Finiteness**:
Over an algebraically closed field `K` of characteristic zero, an irreducible
`VirasoroAlgebra K`-module `L` is locally finite over `posTailSubalgebra K k` if and only if
every mode `l_i` (`i > k`) acts locally finitely on `L`. -/
theorem isLocallyFinite_posTail_iff_forall_virasoroModeSpan [IsAlgClosed K]
    {L : Type*} [AddCommGroup L] [Module K L] [LieRingModule (VirasoroAlgebra K) L]
    [LieModule K (VirasoroAlgebra K) L] [LieModule.IsIrreducible K (VirasoroAlgebra K) L]
    (k : ℕ) :
    LieModule.IsLocallyFinite K (posTailSubalgebra K k) L ↔
      ∀ i : ℤ, (k : ℤ) < i → LieModule.IsLocallyFinite K (virasoroModeSpan K i) L := by
  constructor
  · intro hlf i hi
    refine (LieModule.isLocallyFinite_def K _ L).mpr fun m ↦ ?_
    let X := LieSubmodule.lieSpan K (posTailSubalgebra K k) {m}
    have _ : Module.Finite K X := (LieModule.isLocallyFinite_def K _ L).mp hlf m
    have hi_mem : gen K i ∈ posTailSubalgebra K k := gen_mem_posTailSubalgebra K hi
    have hX_lie : ∀ (y : virasoroModeSpan K i) (w : L), w ∈ X.toSubmodule →
        ⁅y, w⁆ ∈ X.toSubmodule := fun y w hw ↦ by
      have hy_le : virasoroModeSpan K i ≤ posTailSubalgebra K k :=
        LieSubalgebra.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hi_mem)
      exact X.lie_mem (x := ⟨y.1, hy_le y.2⟩) hw
    let XLie : LieSubmodule K (virasoroModeSpan K i) L :=
      { X.toSubmodule with lie_mem := fun {y w} hw ↦ hX_lie y w hw }
    have hmX : m ∈ XLie := LieSubmodule.subset_lieSpan (Set.mem_singleton m)
    have hle : (LieSubmodule.lieSpan K (virasoroModeSpan K i) {m} : Submodule K L) ≤
        X.toSubmodule := LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hmX)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · intro hmodes
    have hlf_pos : ∀ i : ℕ, (hi : k < i) →
        LieModule.IsLocallyFinite K (posTailModeSpan K k i hi) L := fun i hi ↦
        (LieModule.isLocallyFinite_def K _ L).mpr fun m ↦ by
      let Y := LieSubmodule.lieSpan K (virasoroModeSpan K (i : ℤ)) {m}
      have _ : Module.Finite K Y :=
        (LieModule.isLocallyFinite_def K _ L).mp (hmodes (i : ℤ) (by exact_mod_cast hi)) m
      have hY_lie : ∀ (y : posTailModeSpan K k i hi) (w : L), w ∈ Y.toSubmodule →
          ⁅y, w⁆ ∈ Y.toSubmodule := fun y w hw ↦ by
        have hsub : posTailModeSpan K k i hi ≤
            (virasoroModeSpan K (i : ℤ)).comap (posTailSubalgebra K k).incl := by
          rw [posTailModeSpan_def K, LieSubalgebra.lieSpan_le, Set.singleton_subset_iff]
          change (posTailGen K k i hi : VirasoroAlgebra K) ∈ virasoroModeSpan K (i : ℤ)
          rw [coe_posTailGen, virasoroModeSpan_def]
          exact LieSubalgebra.subset_lieSpan (Set.mem_singleton _)
        exact Y.lie_mem (x := ⟨(y : posTailSubalgebra K k).1, hsub y.2⟩) hw
      let YLie : LieSubmodule K (posTailModeSpan K k i hi) L :=
        { Y.toSubmodule with lie_mem := fun {y w} hw ↦ hY_lie y w hw }
      have hmY : m ∈ YLie := LieSubmodule.subset_lieSpan (Set.mem_singleton m)
      have hle : (LieSubmodule.lieSpan K (posTailModeSpan K k i hi) {m} : Submodule K L) ≤
          Y.toSubmodule := LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hmY)
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have _ : Nontrivial L := LieModule.nontrivial_of_isIrreducible K (VirasoroAlgebra K) L
    obtain ⟨w₀, hw₀_ne⟩ := exists_ne (0 : L)
    let U₀ := LieSubmodule.lieSpan K (posTailModeSpan K k (k + 1) (lt_add_one k)) {w₀}
    have _ : Module.Finite K U₀ :=
      (LieModule.isLocallyFinite_def K _ L).mp (hlf_pos (k + 1) (lt_add_one k)) w₀
    have hw₀U : w₀ ∈ U₀ := LieSubmodule.subset_lieSpan (Set.mem_singleton w₀)
    have _ : Nontrivial U₀ := ⟨⟨⟨w₀, hw₀U⟩, 0, fun h ↦ hw₀_ne (congrArg Subtype.val h)⟩⟩
    have hg₁_mem : posTailGen K k (k + 1) (lt_add_one k) ∈
        posTailModeSpan K k (k + 1) (lt_add_one k) := by
      rw [posTailModeSpan_def K]
      exact LieSubalgebra.subset_lieSpan (Set.mem_singleton _)
    let g₁ : posTailModeSpan K k (k + 1) (lt_add_one k) :=
      ⟨posTailGen K k (k + 1) (lt_add_one k), hg₁_mem⟩
    let endU₀ : Module.End K U₀ :=
      LieModule.toEnd K (posTailModeSpan K k (k + 1) (lt_add_one k)) U₀ g₁
    obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue endU₀
    obtain ⟨⟨v, _⟩, hv_eig⟩ := hμ_eig.exists_hasEigenvector
    have hv_ne : v ≠ 0 := fun h0 ↦ hv_eig.2 (Subtype.ext h0)
    have hv_eq : ⁅posTailGen K k (k + 1) (lt_add_one k), v⁆ = μ • v :=
      congrArg Subtype.val (Module.End.HasEigenvector.apply_eq_smul hv_eig)
    let X := LieSubmodule.lieSpan K (posTailSubalgebra K k) {v}
    have _ : Module.Finite K X := finite_lieSpan_posTail_of_eigenvalue hlf_pos hv_eq
    have _ : Nontrivial X := ⟨⟨⟨v, LieSubmodule.subset_lieSpan (Set.mem_singleton v)⟩, 0,
      fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
    exact isLocallyFinite_posTail_of_exists_finite_submodule X

/-- **Modewise vs Subalgebra Local Finiteness**:
Over an algebraically closed field `K` of characteristic zero, an irreducible
`VirasoroAlgebra K`-module `L` is locally finite over `posTailSubalgebra K k` for some `k ≥ 1` if
and only if there exists `k ≥ 1` such that every mode `l_i` (`i > k`) acts locally finitely on `L`.
-/
theorem isLocallyFinite_posTail_iff_forall_gen [IsAlgClosed K]
    {L : Type*} [AddCommGroup L] [Module K L] [LieRingModule (VirasoroAlgebra K) L]
    [LieModule K (VirasoroAlgebra K) L] [LieModule.IsIrreducible K (VirasoroAlgebra K) L] :
    (∃ k : ℕ, 1 ≤ k ∧ LieModule.IsLocallyFinite K (posTailSubalgebra K k) L) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∀ i : ℤ, (k : ℤ) < i →
        LieModule.IsLocallyFinite K (virasoroModeSpan K i) L :=
  exists_congr fun k ↦
    and_congr_right fun _ ↦
      isLocallyFinite_posTail_iff_forall_virasoroModeSpan (K := K) (L := L) k

end LocalFinitenessEquiv

section NilpotencyClassification

private lemma exists_last_nonzero_pow {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] (f : Module.End K V) {u : V} (hu : u ≠ 0) (hnil : ∃ N : ℕ, (f ^ N) u = 0) :
    ∃ d : ℕ, (f ^ d) u ≠ 0 ∧ f ((f ^ d) u) = 0 := by
  classical
  have hex : ∃ d : ℕ, (f ^ (d + 1)) u = 0 := by
    obtain ⟨N, hN⟩ := hnil
    rcases N with _ | d
    · rw [pow_zero, one_apply_eq_self] at hN; exact absurd hN hu
    · exact ⟨d, hN⟩
  let d := Nat.find hex
  have hd_spec : (f ^ (d + 1)) u = 0 := Nat.find_spec hex
  have hd_ne : (f ^ d) u ≠ 0 := by
    rcases eq_or_ne d 0 with hd0 | hd_pos
    · rw [hd0, pow_zero, one_apply_eq_self]; exact hu
    · intro h0
      have hlt : d - 1 < d := by omega
      have hprev : (f ^ ((d - 1) + 1)) u = 0 := by rwa [show d - 1 + 1 = d by omega]
      exact Nat.find_min hex hlt hprev
  refine ⟨d, hd_ne, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact hd_spec

variable {K : Type*} [Field K] [CharZero K]

/-- **Modewise local nilpotency yields a nonzero positive-tail annihilated vector**:
if `V` is a nontrivial `posTailSubalgebra K k`-module on which every
generator `l_i` (`i > k`) acts locally nilpotently, then there exists `v ≠ 0` in `V` killed by
all `l_i` (`i > k`). -/
theorem exists_posTail_annihilator_of_forall_gen_nilpotent {k : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    [Nontrivial V]
    (hnilp : ∀ i : ℕ, (hi : k < i) → ∀ v : V,
      ∃ N : ℕ, (LieModule.toEnd K (posTailSubalgebra K k) V (posTailGen K k i hi) ^ N) v = 0) :
    ∃ v : V, v ≠ 0 ∧ ∀ i : ℕ, (hi : k < i) → ⁅posTailGen K k i hi, v⁆ = 0 := by
  classical
  have hlf : ∀ i : ℕ, (hi : k < i) →
      LieModule.IsLocallyFinite K (posTailModeSpan K k i hi) V := fun i hi ↦
        (LieModule.isLocallyFinite_def K _ V).mpr fun m ↦ by
    obtain ⟨N, hN⟩ := hnilp i hi m
    let g := LieModule.toEnd K (posTailSubalgebra K k) V (posTailGen K k i hi)
    let S : Submodule K V :=
      Submodule.span K (Set.range fun d : Fin (N + 1) ↦ (g ^ d.1) m)
    have _ : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range _)
    have hS_inv : ∀ w ∈ S, g w ∈ S := fun w hw ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact S.add_mem ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact S.smul_mem c ha) hw
      rintro _ ⟨d, rfl⟩
      dsimp only
      by_cases hdN : d.1 = N
      · rw [hdN, hN, map_zero]; exact S.zero_mem
      · rw [← mul_apply_eq_comp, ← pow_succ']
        exact Submodule.subset_span ⟨⟨d.1 + 1, by omega⟩, rfl⟩
    have hS_lie : ∀ (y : posTailModeSpan K k i hi) (w : V), w ∈ S → ⁅y, w⁆ ∈ S := fun y w hw ↦ by
      have hy : y.1 ∈ Submodule.span K {posTailGen K k i hi} := by
        have hsub : posTailModeSpan K k i hi ≤
            { carrier := Submodule.span K {posTailGen K k i hi}
              add_mem' := Submodule.add_mem _
              zero_mem' := Submodule.zero_mem _
              smul_mem' := fun c {_} hx ↦ Submodule.smul_mem _ c hx
              lie_mem' := fun {a b} ha hb ↦ by
                obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp ha
                obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.mp hb
                rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
                exact Submodule.zero_mem _ } := by
          rw [posTailModeSpan_def K]
          exact LieSubalgebra.lieSpan_le.mpr
            (Set.singleton_subset_iff.mpr (Submodule.subset_span rfl))
        exact hsub y.2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
      change ⁅(y : posTailSubalgebra K k), w⁆ ∈ S
      rw [← hc, smul_lie]
      exact S.smul_mem c (hS_inv w hw)
    let SLie : LieSubmodule K (posTailModeSpan K k i hi) V :=
      { S with lie_mem := fun {y w} hw ↦ hS_lie y w hw }
    have hmS : m ∈ SLie :=
      Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ N⟩, by simp [one_apply_eq_self]⟩
    have hle : (LieSubmodule.lieSpan K (posTailModeSpan K k i hi) {m} : Submodule K V) ≤ S :=
      LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hmS)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  obtain ⟨w₀, hw₀_ne⟩ := exists_ne (0 : V)
  obtain ⟨d₀, hd₀_ne, hd₀_ann⟩ := exists_last_nonzero_pow
    (LieModule.toEnd K (posTailSubalgebra K k) V (posTailGen K k (k + 1) (lt_add_one k)))
    hw₀_ne (hnilp (k + 1) (lt_add_one k) w₀)
  let v₁ := (LieModule.toEnd K (posTailSubalgebra K k) V
    (posTailGen K k (k + 1) (lt_add_one k)) ^ d₀) w₀
  have hv₁_eig : ⁅posTailGen K k (k + 1) (lt_add_one k), v₁⁆ = (0 : K) • v₁ := by
    rw [zero_smul]; exact hd₀_ann
  let X := LieSubmodule.lieSpan K (posTailSubalgebra K k) {v₁}
  have _ : Module.Finite K X := finite_lieSpan_posTail_of_eigenvalue hlf hv₁_eig
  let _ : LieRing (Module.End K X) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (Module.End K X) := LieAlgebra.ofAssociativeAlgebra
  let ρ := LieModule.toEnd K (posTailSubalgebra K k) X
  let I : LieIdeal K (posTailSubalgebra K k) := ρ.ker
  let quotToEnd : (posTailSubalgebra K k ⧸ I.toSubmodule) →ₗ[K] Module.End K X :=
    Submodule.liftQ I.toSubmodule ρ.toLinearMap le_rfl
  have hquot_inj : Function.Injective quotToEnd := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot I.toSubmodule ρ.toLinearMap le_rfl le_rfl
  have _ : Module.Finite K (posTailSubalgebra K k ⧸ I.toSubmodule) :=
    Module.Finite.of_injective quotToEnd hquot_inj
  obtain ⟨M₀, hkM₀, hM₀_ann⟩ := exists_posTail_le_of_finite_codim_ideal le_rfl I
  have hX_ann : ∀ (u : V), u ∈ X → ∀ j : ℕ, (hj : M₀ < j) →
      ⁅posTailGen K k j (lt_of_le_of_lt hkM₀ hj), u⁆ = 0 := fun u hu j hj ↦ by
    have hj_mem : gen K (j : ℤ) ∈ posTailSubalgebra K M₀ :=
      gen_mem_posTailSubalgebra K (by exact_mod_cast hj)
    have hmemI' := hM₀_ann (gen K (j : ℤ)) hj_mem
    have hsub_eq : (⟨gen K (j : ℤ), posTailSubalgebra_antitone K hkM₀ hj_mem⟩ :
        posTailSubalgebra K k) = posTailGen K k j (lt_of_le_of_lt hkM₀ hj) := by
      apply Subtype.ext; simp only [coe_posTailGen]
    rw [hsub_eq, LieHom.mem_ker] at hmemI'
    exact congrArg Subtype.val (LinearMap.congr_fun hmemI' ⟨u, hu⟩)
  have hdown : ∀ (s : ℕ) (_ : s ≤ M₀ - k),
      ∃ u ∈ X, u ≠ 0 ∧ ∀ j : ℕ, (hj : M₀ - s < j) →
        ⁅posTailGen K k j (by omega), u⁆ = 0 := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨v₁, LieSubmodule.subset_lieSpan (Set.mem_singleton v₁), hd₀_ne,
        fun j hj ↦ hX_ann v₁ (LieSubmodule.subset_lieSpan (Set.mem_singleton v₁)) j (by omega)⟩
    | succ s ih =>
      intro hs
      obtain ⟨u, huX, hu_ne, hu_ann⟩ := ih (by omega)
      let r := M₀ - s
      have hr : k < r := by dsimp [r]; omega
      let gr := LieModule.toEnd K (posTailSubalgebra K k) V (posTailGen K k r hr)
      obtain ⟨d, hd_ne, hd_ann⟩ := exists_last_nonzero_pow gr hu_ne (hnilp r hr u)
      have hpow_X : ∀ c : ℕ, (gr ^ c) u ∈ X := fun c ↦ by
        induction c with
        | zero => simpa [one_apply_eq_self] using huX
        | succ c ihc => rw [pow_succ', mul_apply_eq_comp]; exact X.lie_mem ihc
      have hpow_ann : ∀ c : ℕ, ∀ j : ℕ, (hj : r < j) →
          ⁅posTailGen K k j (by omega), (gr ^ c) u⁆ = 0 := fun c ↦ by
        induction c with
        | zero => intro j hj; simpa [one_apply_eq_self] using hu_ann j hj
        | succ c ihc =>
          intro j hj
          rw [pow_succ', mul_apply_eq_comp]
          change ⁅posTailGen K k j (by omega), ⁅posTailGen K k r hr, (gr ^ c) u⁆⁆ = 0
          rw [leibniz_lie, lie_posTailGen, smul_lie, ihc (j + r) (by omega), smul_zero, zero_add,
            ihc j hj, lie_zero]
      refine ⟨(gr ^ d) u, hpow_X d, hd_ne, fun j hj ↦ ?_⟩
      by_cases hjr : j = r
      · subst hjr; exact hd_ann
      · exact hpow_ann d j (by omega)
  obtain ⟨v, _, hv_ne, hv_ann⟩ := hdown (M₀ - k) le_rfl
  refine ⟨v, hv_ne, fun i hi ↦ ?_⟩
  simpa [show M₀ - (M₀ - k) = k by omega] using hv_ann i (by omega)

/-- **Positive-Tail Annihilator Recovery**:
Let `L` be an irreducible `VirasoroAlgebra K`-module of central charge `θ : K`, and let `k ≥ 1` be
such that `posTailAnnihilator K k L` is nontrivial while `posTailAnnihilator K (k - 1) L = ⊥`
(in particular when `k ≥ 1` is minimal such that all `l_i` for `i > k` act locally nilpotently on
`L`). Then `posTailAnnihilator K k L` is an irreducible `nonnegSubalgebra K`-module on which `l_k`
acts injectively, and `InducedCentral K θ (posTailAnnihilator K k L)` is isomorphic to `L`. -/
noncomputable def inducedCentralPosTailAnnihilatorEquiv {θ : K}
    {L : Type*} [AddCommGroup L] [Module K L] [LieRingModule (VirasoroAlgebra K) L]
    [LieModule K (VirasoroAlgebra K) L] [LieModule.IsIrreducible K (VirasoroAlgebra K) L]
    (hθ : ∀ m : L, ⁅central K, m⁆ = θ • m) {k : ℕ} (hk : 1 ≤ k)
    [Nontrivial (posTailAnnihilator K k L)]
    (hmin : posTailAnnihilator K (k - 1) L = ⊥) :
    InducedCentral K θ (posTailAnnihilator K k L) ≃ₗ⁅K,VirasoroAlgebra K⁆ L := by
  let N := posTailAnnihilator K k L
  have hinj : Function.Injective (LieModule.toEnd K (nonnegSubalgebra K) N (nonnegGen K k)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hvN⟩ hv_ker
    rw [LinearMap.mem_ker] at hv_ker
    have hv_k0 : ⁅gen K (k : ℤ), v⁆ = 0 := by
      have hval : ⁅(nonnegGen K k : VirasoroAlgebra K), v⁆ = 0 := congrArg Subtype.val hv_ker
      rwa [coe_nonnegGen] at hval
    have hv_prev : v ∈ posTailAnnihilator K (k - 1) L := by
      rw [mem_posTailAnnihilator_iff]
      intro i hi
      by_cases hik : i = k
      · subst hik; exact hv_k0
      · exact ((mem_posTailAnnihilator_iff K).mp hvN) i (by omega)
    rw [hmin, LieSubmodule.mem_bot] at hv_prev
    exact Subtype.ext hv_prev
  have hann : ∀ i : ℕ, k < i → ∀ v : N, ⁅nonnegGen K i, v⁆ = 0 := fun i hi ⟨v, hvN⟩ ↦ by
    apply Subtype.ext
    change ⁅(nonnegGen K i : VirasoroAlgebra K), v⁆ = 0
    rw [coe_nonnegGen]
    exact ((mem_posTailAnnihilator_iff K).mp hvN) i hi
  have hf_lie : ∀ (x : nonnegSubalgebra K) (n : N),
      N.incl.toLinearMap ⁅x, n⁆ = ⁅(x : VirasoroAlgebra K), N.incl.toLinearMap n⁆ :=
    fun _ _ ↦ rfl
  let Ψ := inducedCentralLift K hθ N.incl.toLinearMap hf_lie
  have hbij : Function.Bijective Ψ :=
    inducedCentralLift_bijective hk hinj hann hθ N.incl.toLinearMap Subtype.val_injective hf_lie
  let eLin := LinearEquiv.ofBijective Ψ.toLinearMap hbij
  exact
    { eLin with
      toFun := eLin
      map_lie' := fun {x m} ↦ Ψ.map_lie x m }

/-- `inducedCentralPosTailAnnihilatorEquiv` sends an embedded annihilator vector
`includeInducedCentral K θ _ n` to its ambient element `(n : L)`. -/
@[simp] theorem inducedCentralPosTailAnnihilatorEquiv_include {θ : K}
    {L : Type*} [AddCommGroup L] [Module K L] [LieRingModule (VirasoroAlgebra K) L]
    [LieModule K (VirasoroAlgebra K) L] [LieModule.IsIrreducible K (VirasoroAlgebra K) L]
    (hθ : ∀ m : L, ⁅central K, m⁆ = θ • m) {k : ℕ} (hk : 1 ≤ k)
    [Nontrivial (posTailAnnihilator K k L)]
    (hmin : posTailAnnihilator K (k - 1) L = ⊥)
    (n : posTailAnnihilator K k L) :
    inducedCentralPosTailAnnihilatorEquiv hθ hk hmin
        (includeInducedCentral K θ (posTailAnnihilator K k L) n) = (n : L) := by
  exact (inducedCentralLift_include K hθ
    (posTailAnnihilator K k L).incl.toLinearMap
    (fun _ _ ↦ rfl) n)

/-- Under `inducedCentralPosTailAnnihilatorEquiv` hypotheses, `posTailAnnihilator K k L` is an
irreducible `nonnegSubalgebra K`-module on which `nonnegGen K k` acts injectively. -/
theorem isIrreducible_and_injective_posTailAnnihilator {θ : K}
    {L : Type*} [AddCommGroup L] [Module K L] [LieRingModule (VirasoroAlgebra K) L]
    [LieModule K (VirasoroAlgebra K) L] [LieModule.IsIrreducible K (VirasoroAlgebra K) L]
    (hθ : ∀ m : L, ⁅central K, m⁆ = θ • m) {k : ℕ} (hk : 1 ≤ k)
    [Nontrivial (posTailAnnihilator K k L)]
    (hmin : posTailAnnihilator K (k - 1) L = ⊥) :
    LieModule.IsIrreducible K (nonnegSubalgebra K) (posTailAnnihilator K k L) ∧
      Function.Injective
        (LieModule.toEnd K (nonnegSubalgebra K) (posTailAnnihilator K k L) (nonnegGen K k)) := by
  let e := inducedCentralPosTailAnnihilatorEquiv hθ hk hmin
  have hirr_ind : LieModule.IsIrreducible K (VirasoroAlgebra K)
      (InducedCentral K θ (posTailAnnihilator K k L)) := by
    refine LieModule.IsIrreducible.mk fun P hP ↦ ?_
    have hmap_ne : P.map e.toLieModuleHom ≠ ⊥ := fun hb ↦ by
      obtain ⟨z, hzP, hz_ne⟩ : ∃ z ∈ P, z ≠ 0 := by
        by_contra hall
        exact hP ((LieSubmodule.eq_bot_iff P).mpr fun w hw ↦ Classical.not_not.mp fun hne ↦
          hall ⟨w, hw, hne⟩)
      have hm : e z ∈ P.map e.toLieModuleHom := ⟨z, hzP, rfl⟩
      rw [hb, LieSubmodule.mem_bot] at hm
      exact hz_ne (e.injective (hm.trans (map_zero e).symm))
    have hmap_top : P.map e.toLieModuleHom = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hmap_ne
    ext z; simp only [LieSubmodule.mem_top, iff_true]
    have hez : e z ∈ P.map e.toLieModuleHom := by rw [hmap_top]; trivial
    obtain ⟨w, hwP, hw_eq⟩ := hez
    change e w = e z at hw_eq
    exact (e.injective hw_eq) ▸ hwP
  refine ⟨isIrreducible_of_isIrreducible_inducedCentral hirr_ind, ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨v, hvN⟩ hv_ker
  rw [LinearMap.mem_ker] at hv_ker
  have hv_k0 : ⁅gen K (k : ℤ), v⁆ = 0 := by
    have hval : ⁅(nonnegGen K k : VirasoroAlgebra K), v⁆ = 0 := congrArg Subtype.val hv_ker
    rwa [coe_nonnegGen] at hval
  have hv_prev : v ∈ posTailAnnihilator K (k - 1) L := by
    rw [mem_posTailAnnihilator_iff]
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hv_k0
    · exact ((mem_posTailAnnihilator_iff K).mp hvN) i (by omega)
  rw [hmin, LieSubmodule.mem_bot] at hv_prev
  exact Subtype.ext hv_prev

/-- **Positively Locally Finite Simple Virasoro Classification**:
Over an uncountable algebraically closed field `K` of characteristic zero, for any irreducible
`VirasoroAlgebra K`-module `L : Type u`, the following three conditions are equivalent:
1. `(a)` There exists `k ≥ 1` such that `L` is locally finite over `posTailSubalgebra K k`.
2. `(b)` There exists `n ≥ 1` such that `L` is locally nilpotent over `posTailSubalgebra K n`.
3. `(c)` Either `L` is a simple highest-weight module (`IsSimpleHighestWeightModule K L`), or there
   exist `θ : K`, `k ≥ 1`, and an irreducible `nonnegSubalgebra K`-module `N : Type u` such that
   `l_k` acts injectively on `N`, `l_i N = 0` for all `i > k`, and
   `InducedCentral K θ N ≃ₗ⁅K,VirasoroAlgebra K⁆ L`. -/
theorem locallyFinite_posTail_tfae [IsAlgClosed K] [Uncountable K]
    {L : Type u} [AddCommGroup L] [Module K L] [LieRingModule (VirasoroAlgebra K) L]
    [LieModule K (VirasoroAlgebra K) L] [LieModule.IsIrreducible K (VirasoroAlgebra K) L] :
    List.TFAE
      [ ∃ k : ℕ, 1 ≤ k ∧ LieModule.IsLocallyFinite K (posTailSubalgebra K k) L,
        ∃ n : ℕ, 1 ≤ n ∧ LieModule.IsLocallyNilpotent K (posTailSubalgebra K n) L,
        IsSimpleHighestWeightModule K L ∨
          ∃ (θ : K) (k : ℕ) (_ : 1 ≤ k) (N : Type u) (_ : AddCommGroup N) (_ : Module K N)
            (_ : LieRingModule (nonnegSubalgebra K) N) (_ : LieModule K (nonnegSubalgebra K) N),
            LieModule.IsIrreducible K (nonnegSubalgebra K) N ∧
            Function.Injective (LieModule.toEnd K (nonnegSubalgebra K) N (nonnegGen K k)) ∧
            (∀ i : ℕ, k < i → ∀ v : N, ⁅nonnegGen K i, v⁆ = 0) ∧
            Nonempty (InducedCentral K θ N ≃ₗ⁅K,VirasoroAlgebra K⁆ L) ] := by
  classical
  have _ : Nontrivial L := LieModule.nontrivial_of_isIrreducible K (VirasoroAlgebra K) L
  tfae_have 1 → 2 := by
    rintro ⟨k, hk, hlf⟩
    obtain ⟨w₀, hw₀_ne⟩ := exists_ne (0 : L)
    let X := LieSubmodule.lieSpan K (posTailSubalgebra K k) {w₀}
    have _ : Module.Finite K X := (LieModule.isLocallyFinite_def K _ L).mp hlf w₀
    let _ : LieRing (Module.End K X) := LieRing.ofAssociativeRing
    let _ : LieAlgebra K (Module.End K X) := LieAlgebra.ofAssociativeAlgebra
    let ρ := LieModule.toEnd K (posTailSubalgebra K k) X
    let I : LieIdeal K (posTailSubalgebra K k) := ρ.ker
    let quotToEnd : (posTailSubalgebra K k ⧸ I.toSubmodule) →ₗ[K] Module.End K X :=
      Submodule.liftQ I.toSubmodule ρ.toLinearMap le_rfl
    have hquot_inj : Function.Injective quotToEnd := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot I.toSubmodule ρ.toLinearMap le_rfl le_rfl
    have _ : Module.Finite K (posTailSubalgebra K k ⧸ I.toSubmodule) :=
      Module.Finite.of_injective quotToEnd hquot_inj
    obtain ⟨m, hkm, hm_ann⟩ := exists_posTail_le_of_finite_codim_ideal le_rfl I
    have hw₀_ann : ∀ i : ℕ, m < i → ⁅gen K (i : ℤ), w₀⁆ = 0 := fun i hi ↦ by
      have hmemI' := hm_ann (gen K (i : ℤ)) (gen_mem_posTailSubalgebra K (by exact_mod_cast hi))
      rw [LieHom.mem_ker] at hmemI'
      exact congrArg Subtype.val
        (LinearMap.congr_fun hmemI' ⟨w₀, LieSubmodule.subset_lieSpan (Set.mem_singleton w₀)⟩)
    exact ⟨m, le_trans hk hkm,
      (isLocallyNilpotent_and_isLocallyFinite_of_posTail_annihilator hw₀_ne hw₀_ann).1⟩
  tfae_have 2 → 3 := by
    rintro ⟨n, _, hnilp⟩
    have hex_ann : ∃ r : ℕ, ∃ v : L, v ≠ 0 ∧ ∀ i : ℕ, r < i → ⁅gen K (i : ℤ), v⁆ = 0 := by
      obtain ⟨v, hv_ne, hv_ann⟩ := exists_posTail_annihilator_of_forall_gen_nilpotent (k := n)
        (V := L) fun i hi v ↦ hnilp.exists_pow_toEnd_eq_zero (posTailGen K n i hi) v
      refine ⟨n, v, hv_ne, fun i hi ↦ ?_⟩
      have h0 := hv_ann i hi
      rwa [← coe_posTailGen K n i hi]
    let k := Nat.find hex_ann
    obtain ⟨v₀, hv₀_ne, hv₀_ann⟩ := Nat.find_spec hex_ann
    by_cases hk0 : k = 0
    · refine Or.inl (isSimpleHighestWeightModule_of_posTail_zero_annihilator hv₀_ne fun i hi ↦ ?_)
      exact hv₀_ann i (by omega)
    · refine Or.inr ?_
      have hk1 : 1 ≤ k := by omega
      obtain ⟨θ, hθ, -⟩ := existsUnique_central_lie_eq_smul_of_isIrreducible (K := K) (M := L)
      have _ : Nontrivial (posTailAnnihilator K k L) :=
        ⟨⟨⟨v₀, (mem_posTailAnnihilator_iff K).mpr hv₀_ann⟩, 0,
          fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩⟩
      have hmin : posTailAnnihilator K (k - 1) L = ⊥ := by
        rw [LieSubmodule.eq_bot_iff]
        intro u hu
        by_contra hu_ne
        exact Nat.find_min hex_ann (by omega : k - 1 < k)
          ⟨u, hu_ne, (mem_posTailAnnihilator_iff K).mp hu⟩
      obtain ⟨hirr_N, hinj_N⟩ := isIrreducible_and_injective_posTailAnnihilator hθ hk1 hmin
      refine ⟨θ, k, hk1, ↥(posTailAnnihilator K k L), inferInstance, inferInstance,
        inferInstance, inferInstance, hirr_N, hinj_N, fun i hi ⟨v, hv⟩ ↦ ?_,
        ⟨inducedCentralPosTailAnnihilatorEquiv hθ hk1 hmin⟩⟩
      apply Subtype.ext
      change ⁅(nonnegGen K i : VirasoroAlgebra K), v⁆ = 0
      rw [coe_nonnegGen]
      exact ((mem_posTailAnnihilator_iff K).mp hv) i hi
  tfae_have 3 → 1 := by
    rintro (hhw | ⟨θ, k, hk, N, _, _, _, _, hirr_N, _, hann_N, ⟨e⟩⟩)
    · rw [isSimpleHighestWeightModule_iff] at hhw
      obtain ⟨h, c, v, hv_ne, _, _, hann_v⟩ := hhw
      refine ⟨1, le_rfl, ?_⟩
      exact (isLocallyNilpotent_and_isLocallyFinite_of_posTail_annihilator (n := 1) hv_ne
        fun i hi ↦ hann_v i (by omega)).2
    · have _ : Nontrivial N := LieModule.nontrivial_of_isIrreducible K (nonnegSubalgebra K) N
      obtain ⟨n₀, hn₀_ne⟩ := exists_ne (0 : N)
      let v₀ : L := e (includeInducedCentral K θ N n₀)
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hn₀_ne (includeInducedCentral_injective θ
        (e.injective (by dsimp only [v₀] at h0; rw [h0, map_zero, map_zero])))
      have hv₀_ann : ∀ i : ℕ, k < i → ⁅gen K (i : ℤ), v₀⁆ = 0 := fun i hi ↦ by
        dsimp only [v₀]
        have hm : e ⁅gen K (i : ℤ), includeInducedCentral K θ N n₀⁆ =
            ⁅gen K (i : ℤ), e (includeInducedCentral K θ N n₀)⁆ := e.map_lie'
        rw [← hm, ← coe_nonnegGen K i, lie_nonneg_includeInducedCentral, hann_N i hi n₀,
          map_zero, map_zero]
      exact ⟨k, hk,
        (isLocallyNilpotent_and_isLocallyFinite_of_posTail_annihilator hv₀_ne hv₀_ann).2⟩
  tfae_finish

end NilpotencyClassification

end VirasoroAlgebra
