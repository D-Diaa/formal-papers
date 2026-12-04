/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import PaperLib.Combinatorics.Matroid.ProjectivePlane
public import Mathlib.Order.WellQuasiOrder
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite Representable Matroid Minor Well-Quasi-Order, Core Decomposition, and Plücker Bridge

This module establishes foundational infrastructure for well-quasi-ordering of finite
`K`-representable matroids under the isomorphic minor relation:

1. **Finite matroid minor preorder and `K`-representable WQO**: `PaperLib.Matroid.FinMatroid`,
   `PaperLib.Matroid.finMinorRel`, `PaperLib.Matroid.FinRepMatroid`,
   `PaperLib.Matroid.finRepMinorRel`, and `PaperLib.Matroid.IsRepresentableMinorWQO`, together with
   the finite excluded-minor characterization
   `PaperLib.Matroid.isRepresentableMinorWQO_iff_forall_minorClosed_finite_excluded` and the
   universe-polymorphic sequence theorem
   `PaperLib.Matroid.exists_hasIsoMinor_of_isRepresentableMinorWQO`.
2. **Loop/coloop core decomposition and padding absorption (under standard Lean axioms)**:
   `PaperLib.Matroid.core`, looplessness and colooplessness of the core
   (`PaperLib.Matroid.core_loopless`, `PaperLib.Matroid.core_dual_loopless`), strict rank bounds
   `1 ≤ (core M).rank < (core M).E.ncard`, direct-sum decomposition
   `PaperLib.Matroid.iso_core_sum_unif`, padding minor absorption
   `PaperLib.Matroid.hasIsoMinor_of_hasIsoMinor_sum_loops_coloops`, and the core WQO reduction
   `PaperLib.Matroid.isRepresentableMinorWQO_of_core`.
3. **Plücker-to-matroid bridge over arbitrary fields**: Plücker characterization of bases
   (`PaperLib.Matrix.colMatroid_isBase_iff_plucker_ne_zero`), full-row-rank matrix realization
   (`PaperLib.Matroid.exists_matrix_colMatroid_eq`), and the deletion/contraction Plücker minor base
   criterion (`PaperLib.Matrix.colMatroid_contract_delete_isBase_iff`).
4. **Concrete `unif 2 4` examples and non-vacuity checks**: `unif 2 4` as a self-core matroid and
   `(unif 2 4).sum ((unif 0 1).sum (unif 1 1))` as a padded matroid with core isomorphic to
   `unif 2 4`.

## Main declarations

- `PaperLib.Matroid.FinMatroid`, `PaperLib.Matroid.finMinorRel`,
  `PaperLib.Matroid.FinRepMatroid`, `PaperLib.Matroid.finRepMinorRel`,
  `PaperLib.Matroid.IsRepresentableMinorWQO`,
  `PaperLib.Matroid.isRepresentableMinorWQO_iff_forall_minorClosed_finite_excluded`,
  `PaperLib.Matroid.exists_hasIsoMinor_of_isRepresentableMinorWQO`
- `PaperLib.Matroid.core`, `PaperLib.Matroid.core_loopless`,
  `PaperLib.Matroid.core_dual_loopless`, `PaperLib.Matroid.core_rank_pos_of_nonempty`,
  `PaperLib.Matroid.core_rank_lt_ncard_of_nonempty`, `PaperLib.Matroid.iso_core_sum_unif`,
  `PaperLib.Matroid.hasIsoMinor_of_hasIsoMinor_sum_loops_coloops`,
  `PaperLib.Matroid.isRepresentableMinorWQO_of_core`
- `PaperLib.Matrix.colMatroid_isBase_iff_plucker_ne_zero`,
  `PaperLib.Matroid.exists_matrix_colMatroid_eq`,
  `PaperLib.Matrix.exists_plucker_ne_zero_of_colMatroid_rank`,
  `PaperLib.Matrix.colMatroid_contract_delete_isBase_iff`
- `PaperLib.Matroid.unif_two_four_core_eq`,
  `PaperLib.Matroid.unif_two_four_sum_loop_coloop_core_isIso`
-/

public section

open Set Function

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Finite Matroid Minor Preorder and `K`-Representable WQO -/

section FinMatroidWQO

/-- Canonical finite matroids indexed by ground-set size `n : ℕ` on `Fin n` with full ground set
`Set.univ`. -/
abbrev FinMatroid : Type := Σ n : ℕ, {M : Matroid (Fin n) // M.E = Set.univ}

/-- The isomorphic-minor preorder on `FinMatroid`: `finMinorRel M N` holds iff `N` has an
isomorphic `M`-minor (`N.2.1.HasIsoMinor M.2.1`). -/
def finMinorRel (M N : FinMatroid) : Prop := N.2.1.HasIsoMinor M.2.1

/-- Definitional unfolding of `PaperLib.Matroid.finMinorRel`. -/
theorem finMinorRel_def (M N : FinMatroid) :
    finMinorRel M N = N.2.1.HasIsoMinor M.2.1 := by rfl

/-- Characterization of `PaperLib.Matroid.finMinorRel` in terms of `Matroid.HasIsoMinor`. -/
@[simp, grind =]
theorem finMinorRel_iff (M N : FinMatroid) :
    finMinorRel M N ↔ N.2.1.HasIsoMinor M.2.1 := Iff.rfl

/-- `PaperLib.Matroid.finMinorRel` is a preorder on `FinMatroid`. -/
instance instIsPreorderFinMinorRel : IsPreorder FinMatroid finMinorRel where
  refl M := hasIsoMinor_refl M.2.1
  trans _ _ _ h₁ h₂ := h₂.trans h₁

/-- Canonical finite `K`-representable matroids over a division ring `K`. -/
abbrev FinRepMatroid (K : Type*) [DivisionRing K] : Type :=
  {M : FinMatroid // M.2.1.IsRepresentableOver K}

/-- The isomorphic-minor preorder restricted to `FinRepMatroid K`. -/
def finRepMinorRel (K : Type*) [DivisionRing K] (M N : FinRepMatroid K) : Prop :=
  N.1.2.1.HasIsoMinor M.1.2.1

/-- Definitional unfolding of `PaperLib.Matroid.finRepMinorRel`. -/
theorem finRepMinorRel_def (K : Type*) [DivisionRing K] (M N : FinRepMatroid K) :
    finRepMinorRel K M N = N.1.2.1.HasIsoMinor M.1.2.1 := by rfl

/-- Characterization of `PaperLib.Matroid.finRepMinorRel` in terms of `Matroid.HasIsoMinor`. -/
@[simp, grind =]
theorem finRepMinorRel_iff (K : Type*) [DivisionRing K] (M N : FinRepMatroid K) :
    finRepMinorRel K M N ↔ N.1.2.1.HasIsoMinor M.1.2.1 := Iff.rfl

/-- `PaperLib.Matroid.finRepMinorRel K` is a preorder on `FinRepMatroid K`. -/
instance instIsPreorderFinRepMinorRel (K : Type*) [DivisionRing K] :
    IsPreorder (FinRepMatroid K) (finRepMinorRel K) where
  refl M := hasIsoMinor_refl M.1.2.1
  trans _ _ _ h₁ h₂ := h₂.trans h₁

/-- The class of finite `K`-representable matroids is well-quasi-ordered under the isomorphic-minor
relation `finRepMinorRel K`. -/
def IsRepresentableMinorWQO (K : Type*) [DivisionRing K] : Prop :=
  WellQuasiOrdered (finRepMinorRel K)

/-- Definitional unfolding of `PaperLib.Matroid.IsRepresentableMinorWQO`. -/
theorem isRepresentableMinorWQO_def (K : Type*) [DivisionRing K] :
    IsRepresentableMinorWQO K = WellQuasiOrdered (finRepMinorRel K) := by rfl

/-- Equivalence between `PaperLib.Matroid.IsRepresentableMinorWQO K` and
`WellQuasiOrdered (finRepMinorRel K)`. -/
@[simp, grind =]
theorem isRepresentableMinorWQO_iff (K : Type*) [DivisionRing K] :
    IsRepresentableMinorWQO K ↔ WellQuasiOrdered (finRepMinorRel K) := Iff.rfl

private def finRepSetoid (K : Type*) [DivisionRing K] : Setoid (FinRepMatroid K) where
  r M N := finRepMinorRel K M N ∧ finRepMinorRel K N M
  iseqv :=
    { refl := fun M ↦ ⟨refl M, refl M⟩
      symm := fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩
      trans := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ⟨_root_.trans h₁ h₃, _root_.trans h₄ h₂⟩ }

private lemma exists_finMatroid_isIso {α : Type*} (M : Matroid α) [M.Finite] :
    ∃ M₀ : FinMatroid, M.IsIso M₀.2.1 := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  let e : M.E ≃ Fin (Fintype.card M.E) := Fintype.equivFin M.E
  let Msub : Matroid M.E := M.restrictSubtype M.E
  have hEsub : Msub.E = Set.univ := by simp [Msub, restrictSubtype]
  have hE₀ : (Msub.mapEquiv e).E = Set.univ := by
    rw [mapEquiv_ground_eq, hEsub, image_univ, e.range_eq_univ]
  let f : M.E ≃ Msub.E :=
    { toFun := fun x ↦ ⟨x, hEsub.symm ▸ mem_univ x⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have h1 : M.Iso Msub := Iso.ofForallIndep f fun I ↦ by
    rw [restrictSubtype_indep_iff, show Subtype.val '' (Subtype.val '' (f '' I)) =
      Subtype.val '' I by
      ext a
      simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩,
        by rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨f y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩⟩]
  exact ⟨⟨Fintype.card M.E, ⟨Msub.mapEquiv e, hE₀⟩⟩, ⟨h1.trans (Iso.ofEquiv rfl)⟩⟩

/-- **WQO–Excluded-Minor Equivalence**: finite `K`-representable matroids are well-quasi-ordered
under minors if and only if every minor-closed subclass `P` of `FinRepMatroid K` has finitely many
`K`-representable excluded minors up to isomorphism. -/
theorem isRepresentableMinorWQO_iff_forall_minorClosed_finite_excluded
    (K : Type*) [DivisionRing K] :
    IsRepresentableMinorWQO K ↔
      ∀ P : Set (FinRepMatroid K),
        (∀ ⦃M N : FinRepMatroid K⦄, finRepMinorRel K M N → N ∈ P → M ∈ P) →
        ∃ S : Finset (FinRepMatroid K),
          (∀ s ∈ S, s ∉ P) ∧
          ∀ M : FinRepMatroid K, M ∈ P ↔ ∀ s ∈ S, ¬ finRepMinorRel K s M := by
  classical
  constructor
  · intro hwqo P hP
    let r := finRepMinorRel K
    let E : Set (FinRepMatroid K) :=
      {m | m ∉ P ∧ ∀ x : FinRepMatroid K, r x m → x ∉ P → r m x}
    let hasRep (q : Quotient (finRepSetoid K)) : Prop :=
      ∃ m ∈ E, Quotient.mk (finRepSetoid K) m = q
    let S₀ : Set (FinRepMatroid K) :=
      {s | ∃ (q : Quotient (finRepSetoid K)) (hq : hasRep q), s = Classical.choose hq}
    have hS₀_sub : S₀ ⊆ E := by
      rintro s ⟨q, hq, rfl⟩
      exact hq.choose_spec.1
    have hS₀_anti : IsAntichain r S₀ := by
      intro s₁ hs₁ s₂ hs₂ hne hr
      rcases hs₁ with ⟨q₁, hq₁, rfl⟩
      rcases hs₂ with ⟨q₂, hq₂, rfl⟩
      have hs₁E := hq₁.choose_spec.1
      have hs₂E := hq₂.choose_spec.1
      have hr' : r hq₂.choose hq₁.choose := hs₂E.2 hq₁.choose hr hs₁E.1
      have hqeq : q₁ = q₂ :=
        hq₁.choose_spec.2.symm.trans
          ((@Quotient.sound _ (finRepSetoid K) _ _ ⟨hr, hr'⟩).trans hq₂.choose_spec.2)
      subst hqeq
      exact hne rfl
    have hS₀_fin : S₀.Finite := hS₀_anti.finite_of_wellQuasiOrdered hwqo
    refine ⟨hS₀_fin.toFinset, fun s hs ↦ (hS₀_sub (hS₀_fin.mem_toFinset.mp hs)).1, fun M ↦ ?_⟩
    refine ⟨fun hM s hs hrel ↦ (hS₀_sub (hS₀_fin.mem_toFinset.mp hs)).1 (hP hrel hM),
      fun hno ↦ by_contra fun hnot ↦ ?_⟩
    have hwf : WellFounded (fun a b : FinRepMatroid K ↦ r a b ∧ ¬ r b a) := hwqo.wellFounded
    have hex_min : ∀ N : FinRepMatroid K, N ∉ P → ∃ m ∈ E, r m N := by
      intro N
      refine hwf.induction N (C := fun x ↦ x ∉ P → ∃ m ∈ E, r m x) fun X ih hX ↦ ?_
      by_cases hXE : X ∈ E
      · exact ⟨X, hXE, refl X⟩
      · have hex : ∃ Y, r Y X ∧ Y ∉ P ∧ ¬ r X Y := by
          by_contra! h
          exact hXE ⟨hX, fun Y hYX hY ↦ h Y hYX hY⟩
        obtain ⟨Y, hYX, hY, hnotXY⟩ := hex
        obtain ⟨m, hmE, hmY⟩ := ih Y ⟨hYX, hnotXY⟩ hY
        exact ⟨m, hmE, _root_.trans hmY hYX⟩
    obtain ⟨m, hmE, hmM⟩ := hex_min M hnot
    let q := Quotient.mk (finRepSetoid K) m
    have hq : hasRep q := ⟨m, hmE, rfl⟩
    let s := Classical.choose hq
    have hsS : s ∈ hS₀_fin.toFinset := hS₀_fin.mem_toFinset.mpr ⟨q, hq, rfl⟩
    have hsm : r s m := (Quotient.exact (hq.choose_spec.2 : Quotient.mk _ s = q)).1
    exact hno s hsS (_root_.trans hsm hmM)
  · intro hfin
    rw [isRepresentableMinorWQO_iff]
    intro f
    by_contra hbad
    push Not at hbad
    let P : Set (FinRepMatroid K) := {M | ∀ i : ℕ, ¬ finRepMinorRel K (f i) M}
    have hP : ∀ ⦃M N : FinRepMatroid K⦄, finRepMinorRel K M N → N ∈ P → M ∈ P := by
      intro M N hMN hN i hfiM
      exact hN i (_root_.trans hfiM hMN)
    obtain ⟨S, hSnot, hSchar⟩ := hfin P hP
    have hidx : ∀ s : S, ∃ i : ℕ, finRepMinorRel K (f i) s.1 := fun s ↦ by
      have hs : ¬ (∀ i : ℕ, ¬ finRepMinorRel K (f i) s.1) := hSnot s.1 s.2
      push Not at hs
      exact hs
    let g (s : FinRepMatroid K) : ℕ :=
      if hs : s ∈ S then (hidx ⟨s, hs⟩).choose else 0
    let N : ℕ := S.sup g + 1
    have hfN_not : f N ∉ P := fun hmem ↦ hmem N (refl (f N))
    have hnot_all : ¬ ∀ s ∈ S, ¬ finRepMinorRel K s (f N) := fun h ↦ hfN_not ((hSchar (f N)).mpr h)
    push Not at hnot_all
    obtain ⟨s, hsS, hsN⟩ := hnot_all
    have hgs_lt : g s < N := Nat.lt_succ_of_le (Finset.le_sup (f := g) hsS)
    have hgs_rel : finRepMinorRel K (f (g s)) s := by
      simp only [g, hsS, ↓reduceDIte]
      exact (hidx ⟨s, hsS⟩).choose_spec
    exact hbad (g s) N hgs_lt (_root_.trans hgs_rel hsN)

/-- Universe-polymorphic consequence of `IsRepresentableMinorWQO`: any infinite sequence of finite
`K`-representable matroids over an arbitrary type `α` admits `i < j` with `(f j).HasIsoMinor (f i)`.
-/
theorem exists_hasIsoMinor_of_isRepresentableMinorWQO {K α : Type*} [DivisionRing K]
    (hK : IsRepresentableMinorWQO K) (f : ℕ → Matroid α) [∀ i, (f i).Finite]
    (hrep : ∀ i, (f i).IsRepresentableOver K) :
    ∃ i j : ℕ, i < j ∧ (f j).HasIsoMinor (f i) := by
  have hex : ∀ i, ∃ M₀ : FinRepMatroid K, (f i).IsIso M₀.1.2.1 := fun i ↦ by
    obtain ⟨M₀, hIso⟩ := exists_finMatroid_isIso (f i)
    exact ⟨⟨M₀, hIso.isRepresentableOver_iff.mp (hrep i)⟩, hIso⟩
  choose g hg using hex
  obtain ⟨i, j, hij, hrel⟩ := hK g
  refine ⟨i, j, hij, ?_⟩
  rw [finRepMinorRel_iff] at hrel
  exact ((hg j).hasIsoMinor_iff_left).mpr (((hg i).hasIsoMinor_iff_right).mpr hrel)

end FinMatroidWQO

/-! ### 2. Loop / Coloop Core Decomposition and Padding Absorption -/

section CoreDecomposition

variable {α β : Type*}

/-- The loop- and coloop-free **core** of a matroid `M`, obtained by deleting all loops and coloops
of `M`. -/
def core (M : Matroid α) : Matroid α := M ＼ {e | M.IsLoop e ∨ M.IsColoop e}

/-- Definitional unfolding of `PaperLib.Matroid.core`. -/
theorem core_def (M : Matroid α) : core M = M ＼ {e | M.IsLoop e ∨ M.IsColoop e} := by rfl

/-- The ground set of `core M` consists of the elements of `M.E` that are neither loops nor
coloops. -/
@[simp, grind =]
theorem core_ground (M : Matroid α) : (core M).E = M.E \ {e | M.IsLoop e ∨ M.IsColoop e} := by rfl

/-- `core M` is a minor of `M`. -/
theorem core_isMinor (M : Matroid α) : core M ≤m M := by
  simpa [core_def] using contract_delete_isMinor M ∅ {e | M.IsLoop e ∨ M.IsColoop e}

/-- The core of a finite matroid is finite. -/
instance instFiniteCore (M : Matroid α) [M.Finite] : (core M).Finite :=
  ⟨M.ground_finite.subset (core_isMinor M).subset⟩

/-- The core of a finite-rank matroid has finite rank. -/
instance instRankFiniteCore (M : Matroid α) [M.RankFinite] : (core M).RankFinite :=
  (delete_isRestriction M _).rankFinite

/-- The core `core M` is always loopless. -/
theorem core_loopless (M : Matroid α) : (core M).Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro e he hloop
  rw [core_def, delete_isLoop_iff] at hloop
  exact hloop.2 (Or.inl hloop.1)

/-- Instance form of `PaperLib.Matroid.core_loopless`. -/
instance instLooplessCore (M : Matroid α) : (core M).Loopless := core_loopless M

/-- The dual `(core M)✶` of the core is always loopless (equivalently, `core M` has no coloops). -/
theorem core_dual_loopless (M : Matroid α) : (core M)✶.Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro e he hloop
  rw [dual_isLoop_iff_isColoop] at hloop
  simp only [dual_ground, core_ground, mem_sdiff, mem_ofPred_eq, not_or] at he
  obtain ⟨C, hC, heC⟩ := exists_mem_isCircuit_of_not_isColoop he.1 he.2.2
  have hdisj : Disjoint C {x | M.IsLoop x ∨ M.IsColoop x} := by
    rw [disjoint_left]
    rintro x hxC (hxL | hxK)
    · have hCx := hxL.eq_of_isCircuit_mem hC hxC
      subst hCx
      exact he.2.1 (mem_singleton_iff.mp heC ▸ hxL)
    · exact hxK.notMem_isCircuit hC hxC
  have hCcore : (core M).IsCircuit C := delete_isCircuit_iff.mpr ⟨hC, hdisj⟩
  exact hloop.notMem_isCircuit hCcore heC

/-- Instance form of `PaperLib.Matroid.core_dual_loopless`. -/
instance instLooplessDualCore (M : Matroid α) : (core M)✶.Loopless := core_dual_loopless M

/-- A matroid equals its own core iff both `M` and `M✶` are loopless. -/
theorem core_eq_self_iff {M : Matroid α} : core M = M ↔ M.Loopless ∧ M✶.Loopless := by
  rw [core_def, delete_eq_self_iff, disjoint_left]
  simp only [mem_ofPred_eq, loopless_iff_forall_not_isLoop, dual_ground, dual_isLoop_iff_isColoop]
  constructor
  · intro h
    exact ⟨fun e he hl ↦ h (Or.inl hl) he, fun e he hc ↦ h (Or.inr hc) he⟩
  · rintro ⟨hl, hc⟩ e (hLe | hCe) he
    · exact hl e he hLe
    · exact hc e he hCe

/-- If `M` is finite and `(core M).E` is nonempty, then `1 ≤ (core M).rank`. -/
theorem core_rank_pos_of_nonempty {M : Matroid α} [M.Finite] (hne : (core M).E.Nonempty) :
    1 ≤ (core M).rank := by
  have _ : (core M).Nonempty := ⟨hne⟩
  have _ : (core M).RankPos := inferInstance
  have hle : (1 : ℕ∞) ≤ ((core M).rank : ℕ∞) := by
    rw [cast_rank_eq]
    exact (core M).one_le_eRank
  exact Nat.cast_le.mp hle

/-- If `M` is finite and `(core M).E` is nonempty, then `(core M).rank < (core M).E.ncard`. -/
theorem core_rank_lt_ncard_of_nonempty {M : Matroid α} [M.Finite] (hne : (core M).E.Nonempty) :
    (core M).rank < (core M).E.ncard := by
  have _ : (core M)✶.Nonempty := ⟨by simpa using hne⟩
  have _ : (core M)✶.RankPos := inferInstance
  have hle : (1 : ℕ∞) ≤ ((core M)✶.rank : ℕ∞) := by
    rw [cast_rank_eq]
    exact (core M)✶.one_le_eRank
  have hdual_pos : 1 ≤ (core M)✶.rank := Nat.cast_le.mp hle
  have hsum := (core M).rank_add_dual_rank
  omega

private lemma iso_image_singleton {M : Matroid α} {N : Matroid β} (e : M.Iso N) {x : α}
    (hx : x ∈ M.E) : e.image {x} = {(e.toEquiv ⟨x, hx⟩ : β)} := by
  ext y
  rw [Iso.image_def]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hzx : z = ⟨x, hx⟩ := Subtype.ext (mem_singleton_iff.mp hz)
    rw [hzx]
    rfl
  · rintro rfl
    exact ⟨e.toEquiv ⟨x, hx⟩, ⟨⟨x, hx⟩, mem_singleton x, rfl⟩, rfl⟩

private lemma sum_dual (M : Matroid α) (N : Matroid β) : (M.sum N)✶ = M✶.sum N✶ := by
  refine ext_isBase (by simp) fun B hB ↦ ?_
  rw [dual_ground] at hB
  have hB' : B ⊆ Sum.inl '' M.E ∪ Sum.inr '' N.E := by simpa [sum_ground] using hB
  rw [dual_isBase_iff hB, sum_isBase_iff, sum_isBase_iff, sum_ground]
  have hinl : Sum.inl ⁻¹' ((Sum.inl '' M.E ∪ Sum.inr '' N.E) \ B) = M.E \ (Sum.inl ⁻¹' B) := by
    ext a
    simp
  have hinr : Sum.inr ⁻¹' ((Sum.inl '' M.E ∪ Sum.inr '' N.E) \ B) = N.E \ (Sum.inr ⁻¹' B) := by
    ext b
    simp
  have hsubA : Sum.inl ⁻¹' B ⊆ M.E := fun a ha ↦ by
    have ha' := hB' ha
    simp only [mem_union, mem_image] at ha'
    rcases ha' with ⟨x, hx, hEq⟩ | ⟨_, _, hEq⟩
    · exact Sum.inl.inj hEq ▸ hx
    · exact (Sum.inr_ne_inl hEq).elim
  have hsubB : Sum.inr ⁻¹' B ⊆ N.E := fun b hb ↦ by
    have hb' := hB' hb
    simp only [mem_union, mem_image] at hb'
    rcases hb' with ⟨_, _, hEq⟩ | ⟨y, hy, hEq⟩
    · exact (Sum.inl_ne_inr hEq).elim
    · exact Sum.inr.inj hEq ▸ hy
  rw [hinl, hinr, dual_isBase_iff hsubA, dual_isBase_iff hsubB]

private lemma sum_delete (M : Matroid α) (N : Matroid β) (D : Set (α ⊕ β)) :
    (M.sum N) ＼ D = (M ＼ (Sum.inl ⁻¹' D)).sum (N ＼ (Sum.inr ⁻¹' D)) := by
  refine ext_indep ?_ fun I _ ↦ ?_
  · ext (a | b) <;> simp
  · rw [delete_indep_iff, sum_indep_iff, sum_indep_iff, delete_indep_iff, delete_indep_iff]
    constructor
    · rintro ⟨⟨hM, hN⟩, hdisj⟩
      refine ⟨⟨hM, disjoint_left.mpr fun a ha haD ↦ disjoint_left.mp hdisj ha haD⟩,
        ⟨hN, disjoint_left.mpr fun b hb hbD ↦ disjoint_left.mp hdisj hb hbD⟩⟩
    · rintro ⟨⟨hM, hDM⟩, ⟨hN, hDN⟩⟩
      refine ⟨⟨hM, hN⟩, disjoint_left.mpr fun x hxI hxD ↦ ?_⟩
      cases x with
      | inl a => exact disjoint_left.mp hDM hxI hxD
      | inr b => exact disjoint_left.mp hDN hxI hxD

private lemma sum_contract (M : Matroid α) (N : Matroid β) (C : Set (α ⊕ β)) :
    (M.sum N) ／ C = (M ／ (Sum.inl ⁻¹' C)).sum (N ／ (Sum.inr ⁻¹' C)) := by
  rw [← dual_delete_dual, sum_dual, sum_delete, sum_dual, dual_delete_dual, dual_delete_dual]

private lemma sum_isLoop_inr (M : Matroid α) (N : Matroid β) (b : β) :
    (M.sum N).IsLoop (Sum.inr b) ↔ N.IsLoop b := by
  have hinl : Sum.inl ⁻¹' ({Sum.inr b} : Set (α ⊕ β)) = ∅ := by ext; simp
  have hinr : Sum.inr ⁻¹' ({Sum.inr b} : Set (α ⊕ β)) = {b} := by ext; simp
  rw [← singleton_dep, ← singleton_dep, dep_iff, dep_iff, sum_ground, sum_indep_iff, hinl, hinr,
    and_iff_right M.empty_indep]
  simp

private lemma sum_isColoop_inr (M : Matroid α) (N : Matroid β) (b : β) :
    (M.sum N).IsColoop (Sum.inr b) ↔ N.IsColoop b := by
  rw [← dual_isLoop_iff_isColoop, ← dual_isLoop_iff_isColoop, sum_dual, sum_isLoop_inr]

private lemma sum_isIso_left_of_ground_empty {M : Matroid α} {N : Matroid β}
    (hN : N.E = ∅) : M.IsIso (M.sum N) := by
  have hE : (M.sum N).E = Sum.inl '' M.E := by simp [hN]
  let f : M.E ≃ (M.sum N).E :=
    { toFun := fun x ↦ ⟨Sum.inl x.1, hE ▸ mem_image_of_mem Sum.inl x.2⟩
      invFun := fun y ↦ match y.1, y.2 with
        | Sum.inl a, hy => ⟨a, by
            rw [hE] at hy
            obtain ⟨x, hx, hEq⟩ := hy
            exact Sum.inl.inj hEq ▸ hx⟩
        | Sum.inr _, hy => False.elim (by rw [hE] at hy; rcases hy with ⟨_, _, hEq⟩; cases hEq)
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun y ↦ by
        rcases y with ⟨a | b, hy⟩
        · exact Subtype.ext rfl
        · rw [hE] at hy; rcases hy with ⟨_, _, hEq⟩; cases hEq }
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hinl : Sum.inl ⁻¹' (Subtype.val '' (f '' I)) = Subtype.val '' I := by
    ext a
    constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, hEq⟩
      exact ⟨x, hxI, Sum.inl.inj hEq⟩
    · rintro ⟨x, hxI, rfl⟩
      exact ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
  have hinr : Sum.inr ⁻¹' (Subtype.val '' (f '' I)) = ∅ := by
    ext b
    simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro _ ⟨x, _, rfl⟩ hEq
    exact Sum.inl_ne_inr hEq
  rw [sum_indep_iff, hinl, hinr, and_iff_left N.empty_indep]

private def isoSum {α₁ α₂ β₁ β₂ : Type*} {A₁ : Matroid α₁} {A₂ : Matroid α₂}
    {B₁ : Matroid β₁} {B₂ : Matroid β₂} (e₁ : A₁.Iso B₁) (e₂ : A₂.Iso B₂) :
    (A₁.sum A₂).Iso (B₁.sum B₂) := by
  let toFun : (A₁.sum A₂).E → (B₁.sum B₂).E := fun x ↦ match x.1, x.2 with
    | Sum.inl a, hx => ⟨Sum.inl (e₁.toEquiv ⟨a, by simpa using hx⟩).1, by simp⟩
    | Sum.inr b, hx => ⟨Sum.inr (e₂.toEquiv ⟨b, by simpa using hx⟩).1, by simp⟩
  let invFun : (B₁.sum B₂).E → (A₁.sum A₂).E := fun y ↦ match y.1, y.2 with
    | Sum.inl a, hy => ⟨Sum.inl (e₁.toEquiv.symm ⟨a, by simpa using hy⟩).1, by simp⟩
    | Sum.inr b, hy => ⟨Sum.inr (e₂.toEquiv.symm ⟨b, by simpa using hy⟩).1, by simp⟩
  let f : (A₁.sum A₂).E ≃ (B₁.sum B₂).E :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        rcases x with ⟨a | b, hx⟩ <;> apply Subtype.ext <;> simp [toFun, invFun]
      right_inv := fun y ↦ by
        rcases y with ⟨a | b, hy⟩ <;> apply Subtype.ext <;> simp [toFun, invFun] }
  refine Iso.ofForallIndep f fun I ↦ ?_
  have himg_inl : Sum.inl ⁻¹' (Subtype.val '' (f '' I)) =
      e₁.image (Sum.inl ⁻¹' (Subtype.val '' I)) := by
    ext b
    constructor
    · rintro ⟨_, ⟨⟨a | a', haA⟩, hxI, rfl⟩, hEq⟩
      · have haA₁ : a ∈ A₁.E := by simpa using haA
        refine ⟨e₁.toEquiv ⟨a, haA₁⟩, ⟨⟨a, haA₁⟩, ?_, rfl⟩, Sum.inl.inj hEq⟩
        exact ⟨⟨Sum.inl a, haA⟩, hxI, rfl⟩
      · exact False.elim (Sum.inr_ne_inl hEq)
    · rintro ⟨_, ⟨⟨a, haA₁⟩, ⟨⟨x, hxA⟩, hxI, hEqx⟩, rfl⟩, rfl⟩
      have haA : Sum.inl a ∈ (A₁.sum A₂).E := by simpa using haA₁
      have hmem : (⟨Sum.inl a, haA⟩ : (A₁.sum A₂).E) ∈ I := by
        have hEqSub : (⟨Sum.inl a, haA⟩ : (A₁.sum A₂).E) = ⟨x, hxA⟩ := Subtype.ext hEqx.symm
        exact hEqSub ▸ hxI
      exact ⟨⟨Sum.inl (e₁.toEquiv ⟨a, haA₁⟩).1, by simp⟩,
        ⟨⟨Sum.inl a, haA⟩, hmem, rfl⟩, rfl⟩
  have himg_inr : Sum.inr ⁻¹' (Subtype.val '' (f '' I)) =
      e₂.image (Sum.inr ⁻¹' (Subtype.val '' I)) := by
    ext b
    constructor
    · rintro ⟨_, ⟨⟨a | a', haA⟩, hxI, rfl⟩, hEq⟩
      · exact False.elim (Sum.inl_ne_inr hEq)
      · have haA₂ : a' ∈ A₂.E := by simpa using haA
        refine ⟨e₂.toEquiv ⟨a', haA₂⟩, ⟨⟨a', haA₂⟩, ?_, rfl⟩, Sum.inr.inj hEq⟩
        exact ⟨⟨Sum.inr a', haA⟩, hxI, rfl⟩
    · rintro ⟨_, ⟨⟨a', haA₂⟩, ⟨⟨x, hxA⟩, hxI, hEqx⟩, rfl⟩, rfl⟩
      have haA : Sum.inr a' ∈ (A₁.sum A₂).E := by simpa using haA₂
      have hmem : (⟨Sum.inr a', haA⟩ : (A₁.sum A₂).E) ∈ I := by
        have hEqSub : (⟨Sum.inr a', haA⟩ : (A₁.sum A₂).E) = ⟨x, hxA⟩ := Subtype.ext hEqx.symm
        exact hEqSub ▸ hxI
      exact ⟨⟨Sum.inr (e₂.toEquiv ⟨a', haA₂⟩).1, by simp⟩,
        ⟨⟨Sum.inr a', haA⟩, hmem, rfl⟩, rfl⟩
  have hsub₁ : Sum.inl ⁻¹' (Subtype.val '' I : Set (α₁ ⊕ α₂)) ⊆ A₁.E := by
    rintro a ⟨⟨x, hx⟩, _, h⟩
    cases x with
    | inl a' => exact Sum.inl.inj h ▸ (by simpa using hx)
    | inr _ => cases h
  have hsub₂ : Sum.inr ⁻¹' (Subtype.val '' I : Set (α₁ ⊕ α₂)) ⊆ A₂.E := by
    rintro b ⟨⟨x, hx⟩, _, h⟩
    cases x with
    | inl _ => cases h
    | inr b' => exact Sum.inr.inj h ▸ (by simpa using hx)
  rw [sum_indep_iff, sum_indep_iff, himg_inl, himg_inr, e₁.indep_image_iff hsub₁,
    e₂.indep_image_iff hsub₂]

private lemma hasIsoMinor_sum {α₁ α₂ β₁ β₂ : Type*} {M₁ : Matroid α₁} {M₂ : Matroid α₂}
    {N₁ : Matroid β₁} {N₂ : Matroid β₂} (h₁ : M₁.HasIsoMinor N₁) (h₂ : M₂.HasIsoMinor N₂) :
    (M₁.sum M₂).HasIsoMinor (N₁.sum N₂) := by
  obtain ⟨M₁', ⟨C₁, D₁, rfl⟩, ⟨e₁⟩⟩ := h₁
  obtain ⟨M₂', ⟨C₂, D₂, rfl⟩, ⟨e₂⟩⟩ := h₂
  refine ⟨(M₁.sum M₂) ／ (Sum.inl '' C₁ ∪ Sum.inr '' C₂) ＼ (Sum.inl '' D₁ ∪ Sum.inr '' D₂),
    contract_delete_isMinor _ _ _, ?_⟩
  rw [sum_contract, sum_delete]
  have hC₁ : Sum.inl ⁻¹' (Sum.inl '' C₁ ∪ Sum.inr '' C₂) = C₁ := by ext x; simp
  have hC₂ : Sum.inr ⁻¹' (Sum.inl '' C₁ ∪ Sum.inr '' C₂) = C₂ := by ext x; simp
  have hD₁ : Sum.inl ⁻¹' (Sum.inl '' D₁ ∪ Sum.inr '' D₂) = D₁ := by ext x; simp
  have hD₂ : Sum.inr ⁻¹' (Sum.inl '' D₁ ∪ Sum.inr '' D₂) = D₂ := by ext x; simp
  rw [hC₁, hC₂, hD₁, hD₂]
  exact ⟨isoSum e₁ e₂⟩

/-- **Core–Loop–Coloop Direct-Sum Decomposition**: every finite matroid `M` is isomorphic to
`(core M).sum ((unif 0 ℓ).sum (unif c c))`, where `ℓ` and `c` are the numbers of loops and coloops
of `M`. -/
theorem iso_core_sum_unif (M : Matroid α) [M.Finite] :
    M.IsIso ((core M).sum ((unif 0 {e ∈ M.E | M.IsLoop e}.ncard).sum
      (unif {e ∈ M.E | M.IsColoop e}.ncard {e ∈ M.E | M.IsColoop e}.ncard))) := by
  classical
  let L : Set α := {e ∈ M.E | M.IsLoop e}
  let K : Set α := {e ∈ M.E | M.IsColoop e}
  let ℓ : ℕ := L.ncard
  let c : ℕ := K.ncard
  have hLfin : L.Finite := M.ground_finite.subset fun _ h ↦ h.1
  have hKfin : K.Finite := M.ground_finite.subset fun _ h ↦ h.1
  let _ : Finite L := hLfin.to_subtype
  let _ : Finite K := hKfin.to_subtype
  let eL : L ≃ Fin ℓ := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq])
  let eK : K ≃ Fin c := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq])
  let P := (core M).sum ((unif 0 ℓ).sum (unif c c))
  let toFun : M.E → P.E := fun x ↦
    if hL : M.IsLoop x.1 then ⟨Sum.inr (Sum.inl (eL ⟨x.1, x.2, hL⟩)), by simp [P]⟩
    else if hK : M.IsColoop x.1 then ⟨Sum.inr (Sum.inr (eK ⟨x.1, x.2, hK⟩)), by simp [P]⟩
    else ⟨Sum.inl x.1, by simp [P, core_ground, x.2, hL, hK]⟩
  let invFun : P.E → M.E := fun y ↦ match y.1, y.2 with
    | Sum.inl a, hy => ⟨a, by
        simp only [P, sum_ground, mem_union, mem_image, core_ground] at hy
        rcases hy with ⟨x, hx, hEq⟩ | ⟨_, _, hEq⟩
        · exact Sum.inl.inj hEq ▸ hx.1
        · cases hEq⟩
    | Sum.inr (Sum.inl i), _ => ⟨(eL.symm i).1, (eL.symm i).2.1⟩
    | Sum.inr (Sum.inr j), _ => ⟨(eK.symm j).1, (eK.symm j).2.1⟩
  let f : M.E ≃ P.E :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        dsimp only [toFun]
        split_ifs with hL hK
        · simp [invFun]
        · simp [invFun]
        · simp [invFun]
      right_inv := fun y ↦ by
        rcases y with ⟨a | (i | j), hy⟩
        · have ha : a ∈ (core M).E := by
            simp only [P, sum_ground, mem_union, mem_image] at hy
            rcases hy with ⟨x, hx, hEq⟩ | ⟨_, _, hEq⟩
            · exact Sum.inl.inj hEq ▸ hx
            · cases hEq
          simp only [core_ground, mem_sdiff, mem_ofPred_eq, not_or] at ha
          apply Subtype.ext
          simp [invFun, toFun, ha.2.1, ha.2.2]
        · have hiL : M.IsLoop (eL.symm i).1 := (eL.symm i).2.2
          apply Subtype.ext
          simp [invFun, toFun, hiL]
        · have hjK : M.IsColoop (eK.symm j).1 := (eK.symm j).2.2
          have hjnotL : ¬ M.IsLoop (eK.symm j).1 := fun hL ↦ hL.not_isColoop hjK
          apply Subtype.ext
          simp [invFun, toFun, hjnotL, hjK] }
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  let I₀ : Set α := Subtype.val '' I
  have hI₀E : I₀ ⊆ M.E := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have h_inl : Sum.inl ⁻¹' (Subtype.val '' (f '' I)) = I₀ ∩ (core M).E := by
    ext a
    constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, hEq⟩
      change (toFun x).1 = Sum.inl a at hEq
      by_cases hL : M.IsLoop x.1
      · simp [toFun, hL] at hEq
      · by_cases hK : M.IsColoop x.1
        · simp [toFun, hL, hK] at hEq
        · simp only [toFun, hL, ↓reduceDIte, hK] at hEq
          have hxa : x.1 = a := Sum.inl.inj hEq
          subst hxa
          exact ⟨⟨x, hxI, rfl⟩, x.2, by simp [hL, hK]⟩
    · rintro ⟨⟨x, hxI, rfl⟩, hxcore⟩
      simp only [core_ground, mem_sdiff, mem_ofPred_eq, not_or] at hxcore
      refine ⟨⟨Sum.inl x.1, by simp [P, core_ground, x.2, hxcore.2.1, hxcore.2.2]⟩,
        ⟨x, hxI, ?_⟩, rfl⟩
      simp [f, toFun, hxcore.2.1, hxcore.2.2]
  have h_inrl : Sum.inl ⁻¹' (Sum.inr ⁻¹' (Subtype.val '' (f '' I))) =
      {i : Fin ℓ | (eL.symm i).1 ∈ I₀} := by
    ext i
    constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, hEq⟩
      change (toFun x).1 = Sum.inr (Sum.inl i) at hEq
      by_cases hL : M.IsLoop x.1
      · simp only [toFun, hL, ↓reduceDIte] at hEq
        have hi : eL ⟨x.1, x.2, hL⟩ = i := Sum.inl.inj (Sum.inr.inj hEq)
        have hval : (eL.symm i).1 = x.1 := by rw [← hi, Equiv.symm_apply_apply]
        change (eL.symm i).1 ∈ I₀
        rw [hval]
        exact ⟨x, hxI, rfl⟩
      · by_cases hK : M.IsColoop x.1 <;> simp [toFun, hL, hK] at hEq
    · rintro ⟨x, hxI, hval⟩
      have hL : M.IsLoop x.1 := hval.symm ▸ (eL.symm i).2.2
      refine ⟨⟨Sum.inr (Sum.inl i), by simp [P]⟩, ⟨x, hxI, ?_⟩, rfl⟩
      have hsub : (⟨x.1, x.2, hL⟩ : L) = eL.symm i := Subtype.ext hval
      change toFun x = ⟨Sum.inr (Sum.inl i), _⟩
      simp only [toFun, hL, ↓reduceDIte, hsub, Equiv.apply_symm_apply]
  have hcore_indep : (core M).Indep (I₀ ∩ (core M).E) ↔ M.Indep (I₀ ∩ (core M).E) := by
    rw [core_def, delete_indep_iff, and_iff_left]
    rw [disjoint_left]
    intro x hx
    exact hx.2.2
  have hunif_c : (unif c c).Indep (Sum.inr ⁻¹' (Sum.inr ⁻¹' (Subtype.val '' (f '' I)))) := by
    rw [unif_indep_iff, ← (Set.toFinite _).cast_ncard_eq, Nat.cast_le]
    simpa [Fintype.card_fin] using
      (Set.ncard_le_ncard (subset_univ _) Set.finite_univ :
        (Sum.inr ⁻¹' (Sum.inr ⁻¹' (Subtype.val '' (f '' I)))).ncard ≤ (univ : Set (Fin c)).ncard)
  rw [show P.Indep (Subtype.val '' (f '' I)) ↔
      (core M).Indep (Sum.inl ⁻¹' (Subtype.val '' (f '' I))) ∧
        (unif 0 ℓ).Indep (Sum.inl ⁻¹' (Sum.inr ⁻¹' (Subtype.val '' (f '' I)))) ∧
        (unif c c).Indep (Sum.inr ⁻¹' (Sum.inr ⁻¹' (Subtype.val '' (f '' I)))) by
      simp only [P, sum_indep_iff]]
  rw [h_inl, h_inrl, hcore_indep, and_iff_left hunif_c, unif_indep_iff, Nat.cast_zero,
    nonpos_iff_eq_zero, encard_eq_zero]
  constructor
  · intro hI₀
    refine ⟨hI₀.subset inter_subset_left, eq_empty_of_forall_notMem fun i hi ↦ ?_⟩
    exact (eL.symm i).2.2.not_indep_of_mem hi hI₀
  · rintro ⟨hIcore, hnoL⟩
    have hsub : I₀ ⊆ (I₀ ∩ (core M).E) ∪ M.coloops := fun x hxI ↦ by
      by_cases hL : M.IsLoop x
      · have hmem : eL ⟨x, hI₀E hxI, hL⟩ ∈ ({i : Fin ℓ | (eL.symm i).1 ∈ I₀} : Set (Fin ℓ)) := by
          simpa using hxI
        rw [hnoL] at hmem
        exact False.elim hmem
      · by_cases hK : M.IsColoop x
        · exact Or.inr hK
        · exact Or.inl ⟨hxI, hI₀E hxI, by simp [hL, hK]⟩
    have hunion : M.Indep ((I₀ ∩ (core M).E) ∪ M.coloops) := union_coloops_indep_iff.mpr hIcore
    exact hunion.subset hsub

/-- **Padding Minor Absorption**: if `M` is loopless and coloopless (`M.Loopless`, `M✶.Loopless`)
and `N.sum ((unif 0 L).sum (unif C C))` contains an isomorphic `M`-minor, then `N` itself contains
an isomorphic `M`-minor. -/
theorem hasIsoMinor_of_hasIsoMinor_sum_loops_coloops {M : Matroid α} {N : Matroid β}
    [M.Loopless] [M✶.Loopless] {L C : ℕ}
    (h : (N.sum ((unif 0 L).sum (unif C C))).HasIsoMinor M) : N.HasIsoMinor M := by
  let P := (unif 0 L).sum (unif C C)
  obtain ⟨M', hM', ⟨e⟩⟩ := h
  obtain ⟨C₀, D₀, rfl⟩ := hM'
  have hM'L : ((N.sum P) ／ C₀ ＼ D₀).Loopless := by
    rw [loopless_iff_forall_not_isLoop]
    intro a ha hl
    have hla : M.IsLoop (e.toEquiv ⟨a, ha⟩).1 := by
      rw [← singleton_dep, ← iso_image_singleton e ha,
        e.dep_image_iff (singleton_subset_iff.mpr ha), singleton_dep]
      exact hl
    exact M.not_isLoop _ hla
  have hM'K : ((N.sum P) ／ C₀ ＼ D₀)✶.Loopless := by
    rw [loopless_iff_forall_not_isLoop]
    intro a ha hl
    have hla : M✶.IsLoop (e.dual.toEquiv ⟨a, ha⟩).1 := by
      rw [← singleton_dep, ← iso_image_singleton e.dual ha,
        e.dual.dep_image_iff (singleton_subset_iff.mpr ha), singleton_dep]
      exact hl
    exact M✶.not_isLoop _ hla
  have hP_loop_or_coloop : ∀ z : Fin L ⊕ Fin C, P.IsLoop z ∨ P.IsColoop z := by
    rintro (x | y)
    · left
      have hinl : Sum.inl ⁻¹' ({Sum.inl x} : Set (Fin L ⊕ Fin C)) = {x} := by ext; simp
      have hinr : Sum.inr ⁻¹' ({Sum.inl x} : Set (Fin L ⊕ Fin C)) = ∅ := by ext; simp
      rw [← singleton_dep, dep_iff, sum_ground, sum_indep_iff, hinl, hinr, unif_indep_iff]
      simp
    · right
      rw [sum_isColoop_inr, IsColoop, unif_dual_eq le_rfl, Nat.sub_self, ← singleton_dep,
        dep_iff, unif_ground, unif_indep_iff]
      simp
  have hsplit : (N.sum P) ／ C₀ ＼ D₀ =
      (N ／ (Sum.inl ⁻¹' C₀) ＼ (Sum.inl ⁻¹' D₀)).sum
        (P ／ (Sum.inr ⁻¹' C₀) ＼ (Sum.inr ⁻¹' D₀)) := by
    rw [sum_contract, sum_delete]
  have hPE_empty : (P ／ (Sum.inr ⁻¹' C₀) ＼ (Sum.inr ⁻¹' D₀)).E = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    have hzM' : Sum.inr z ∈ ((N.sum P) ／ C₀ ＼ D₀).E := by
      rw [hsplit, sum_ground]
      exact Or.inr ⟨z, hz, rfl⟩
    rcases hP_loop_or_coloop z with hzL | hzK
    · have hloop : (N.sum P).IsLoop (Sum.inr z) := (sum_isLoop_inr N P z).mpr hzL
      exact (loopless_iff_forall_not_isLoop.mp hM'L) _ hzM'
        (hloop.of_isMinor hzM' (contract_delete_isMinor _ _ _))
    · have hcoloop : (N.sum P)✶.IsLoop (Sum.inr z) := (sum_isColoop_inr N P z).mpr hzK
      have hminDual : ((N.sum P) ／ C₀ ＼ D₀)✶ ≤m (N.sum P)✶ := by
        obtain ⟨C₁, D₁, -, -, hCD₁, hEq⟩ :=
          (contract_delete_isMinor (N.sum P) C₀ D₀).exists_eq_contract_delete_disjoint
        rw [hEq, dual_contract_delete, ← contract_delete_comm _ hCD₁.symm]
        exact contract_delete_isMinor _ _ _
      exact (loopless_iff_forall_not_isLoop.mp hM'K) _ (by simpa using hzM')
        (hcoloop.of_isMinor hzM' hminDual)
  have hIsoN : (N ／ (Sum.inl ⁻¹' C₀) ＼ (Sum.inl ⁻¹' D₀)).IsIso
      ((N.sum P) ／ C₀ ＼ D₀) := by
    rw [hsplit]
    exact sum_isIso_left_of_ground_empty hPE_empty
  exact ⟨N ／ (Sum.inl ⁻¹' C₀) ＼ (Sum.inl ⁻¹' D₀), contract_delete_isMinor _ _ _,
    hIsoN.trans ⟨e⟩⟩

private lemma unif_zero_hasIsoMinor {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    (unif 0 ℓ₂).HasIsoMinor (unif 0 ℓ₁) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact hasIsoMinor_refl _
  | succ d ih =>
    have hstep : (unif 0 (ℓ₁ + d + 1)).HasIsoMinor (unif 0 (ℓ₁ + d)) :=
      ⟨(unif 0 (ℓ₁ + d + 1)) ＼ ({0} : Set (Fin (ℓ₁ + d + 1))),
        by simpa using contract_delete_isMinor (unif 0 (ℓ₁ + d + 1)) ∅ {0},
        unif_deleteElem_isIso 0 (ℓ₁ + d) 0⟩
    exact hstep.trans ih

private lemma unif_self_hasIsoMinor {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    (unif c₂ c₂).HasIsoMinor (unif c₁ c₁) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact hasIsoMinor_refl _
  | succ d ih =>
    have hstep : (unif (c₁ + d + 1) (c₁ + d + 1)).HasIsoMinor (unif (c₁ + d) (c₁ + d)) :=
      ⟨(unif (c₁ + d + 1) (c₁ + d + 1)) ／ ({0} : Set (Fin (c₁ + d + 1))),
        by simpa using contract_delete_isMinor (unif (c₁ + d + 1) (c₁ + d + 1)) {0} ∅,
        unif_contractElem_isIso (c₁ + d) (c₁ + d) 0⟩
    exact hstep.trans ih

private lemma hasIsoMinor_of_ground_empty {M : Matroid α} {N : Matroid β} (hM : M.E = ∅) :
    N.HasIsoMinor M := by
  refine ⟨N ／ ∅ ＼ N.E, contract_delete_isMinor _ _ _, ?_⟩
  have hE : (N ／ ∅ ＼ N.E).E = ∅ := by simp
  refine ⟨Iso.ofForallIndep
    { toFun := fun ⟨x, hx⟩ ↦ False.elim (by rw [hE] at hx; exact hx)
      invFun := fun ⟨y, hy⟩ ↦ False.elim (by rw [hM] at hy; exact hy)
      left_inv := fun ⟨x, hx⟩ ↦ False.elim (by rw [hE] at hx; exact hx)
      right_inv := fun ⟨y, hy⟩ ↦ False.elim (by rw [hM] at hy; exact hy) } fun I ↦ ?_⟩
  have hI : I = ∅ := eq_empty_of_forall_notMem fun ⟨x, hx⟩ _ ↦ by rw [hE] at hx; exact hx
  subst hI
  simp

private lemma isLoopless_of_isIso {M : Matroid α} {N : Matroid β} (h : M.IsIso N) [M.Loopless] :
    N.Loopless := by
  obtain ⟨e⟩ := h
  rw [loopless_iff_forall_not_isLoop]
  intro b hb hloop
  obtain ⟨a, ha⟩ := e.toEquiv.surjective ⟨b, hb⟩
  have hval : (e.toEquiv a : β) = b := congr_arg Subtype.val ha
  have haL : M.IsLoop a.1 := by
    rw [← singleton_dep, ← e.dep_image_iff (singleton_subset_iff.mpr a.2),
      iso_image_singleton e a.2, hval, singleton_dep]
    exact hloop
  exact M.not_isLoop _ haL

/-- **Core WQO Reduction**: to prove `IsRepresentableMinorWQO K`, it suffices to check sequences of
nonempty, loopless, and coloopless finite `K`-representable matroids. -/
theorem isRepresentableMinorWQO_of_core (K : Type*) [DivisionRing K]
    (hcore : ∀ M : ℕ → FinRepMatroid K,
      (∀ i, (M i).1.2.1.E.Nonempty ∧ (M i).1.2.1.Loopless ∧ (M i).1.2.1✶.Loopless) →
      ∃ i j : ℕ, i < j ∧ finRepMinorRel K (M i) (M j)) :
    IsRepresentableMinorWQO K := by
  classical
  rw [isRepresentableMinorWQO_iff]
  intro f
  let ℓ (i : ℕ) : ℕ := {e ∈ (f i).1.2.1.E | (f i).1.2.1.IsLoop e}.ncard
  let c (i : ℕ) : ℕ := {e ∈ (f i).1.2.1.E | (f i).1.2.1.IsColoop e}.ncard
  let S₀ : Set ℕ := {i : ℕ | (core (f i).1.2.1).E = ∅}
  by_cases hinf : S₀.Infinite
  · let g : ℕ → ℕ := Nat.nth (· ∈ S₀)
    have hg_mono : StrictMono g := Nat.nth_strictMono hinf
    have hg_mem : ∀ n, g n ∈ S₀ := fun n ↦ Nat.nth_mem_of_infinite hinf n
    have hwqoNat : WellQuasiOrdered (fun x y : ℕ × ℕ ↦ x.1 ≤ y.1 ∧ x.2 ≤ y.2) :=
      (wellQuasiOrdered_le (α := ℕ)).prod (wellQuasiOrdered_le (α := ℕ))
    obtain ⟨a, b, hab, hℓ, hc⟩ := hwqoNat (fun n ↦ (ℓ (g n), c (g n)))
    refine ⟨g a, g b, hg_mono hab, ?_⟩
    rw [finRepMinorRel_iff]
    have hcore_min : (core (f (g b)).1.2.1).HasIsoMinor (core (f (g a)).1.2.1) :=
      hasIsoMinor_of_ground_empty (hg_mem a)
    have hsum_min := hasIsoMinor_sum hcore_min
      (hasIsoMinor_sum (unif_zero_hasIsoMinor hℓ) (unif_self_hasIsoMinor hc))
    exact ((iso_core_sum_unif (f (g b)).1.2.1).hasIsoMinor_iff_left).mpr
      (((iso_core_sum_unif (f (g a)).1.2.1).hasIsoMinor_iff_right).mpr hsum_min)
  · rw [Set.not_infinite] at hinf
    have hexN : ∃ N : ℕ, ∀ i ≥ N, (core (f i).1.2.1).E.Nonempty := by
      rcases Set.eq_empty_or_nonempty S₀ with hemp | hne
      · refine ⟨0, fun i _ ↦ by_contra fun hnot ↦ ?_⟩
        rw [not_nonempty_iff_eq_empty] at hnot
        have hi : i ∈ S₀ := hnot
        rw [hemp] at hi
        exact hi
      · refine ⟨hinf.toFinset.max' (hinf.toFinset_nonempty.mpr hne) + 1, fun i hi ↦ ?_⟩
        by_contra hnot
        rw [not_nonempty_iff_eq_empty] at hnot
        have hle := Finset.le_max' hinf.toFinset i (hinf.mem_toFinset.mpr hnot)
        omega
    obtain ⟨N, hN⟩ := hexN
    let CoreFinRep :=
      {M : FinRepMatroid K // M.1.2.1.E.Nonempty ∧ M.1.2.1.Loopless ∧ M.1.2.1✶.Loopless}
    let coreRel (M₁ M₂ : CoreFinRep) : Prop := finRepMinorRel K M₁.1 M₂.1
    have instPreCore : IsPreorder CoreFinRep coreRel :=
      { refl := fun M ↦ hasIsoMinor_refl M.1.1.2.1
        trans := fun _ _ _ h₁ h₂ ↦ _root_.trans h₁ h₂ }
    have hwqoCore : WellQuasiOrdered coreRel := fun seq ↦ by
      obtain ⟨i, j, hij, hrel⟩ := hcore (fun k ↦ (seq k).1) (fun k ↦ (seq k).2)
      exact ⟨i, j, hij, hrel⟩
    have hwqoProd : WellQuasiOrdered
        (fun x y : CoreFinRep × (ℕ × ℕ) ↦ coreRel x.1 y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2) :=
      hwqoCore.prod ((wellQuasiOrdered_le (α := ℕ)).prod (wellQuasiOrdered_le (α := ℕ)))
    have hcore_fin :
        ∀ k : ℕ, ∃ M₀ : CoreFinRep, (core (f (N + k)).1.2.1).IsIso M₀.1.1.2.1 := by
      intro k
      let C := core (f (N + k)).1.2.1
      have hC_fin : C.Finite := inferInstance
      obtain ⟨M₀, hIso⟩ := exists_finMatroid_isIso C
      have hC_rep : C.IsRepresentableOver K := (f (N + k)).2.minor (core_isMinor _)
      have hM₀_rep : M₀.2.1.IsRepresentableOver K := hIso.isRepresentableOver_iff.mp hC_rep
      have hM₀_ne : M₀.2.1.E.Nonempty := by
        obtain ⟨e⟩ := hIso
        obtain ⟨x, hx⟩ := hN (N + k) (Nat.le_add_right N k)
        exact ⟨(e.toEquiv ⟨x, hx⟩).1, (e.toEquiv ⟨x, hx⟩).2⟩
      have hM₀_loop : M₀.2.1.Loopless := isLoopless_of_isIso hIso
      have hM₀_dual : M₀.2.1✶.Loopless := by
        obtain ⟨e⟩ := hIso
        exact isLoopless_of_isIso ⟨e.dual⟩
      exact ⟨⟨⟨M₀, hM₀_rep⟩, hM₀_ne, hM₀_loop, hM₀_dual⟩, hIso⟩
    choose g hg using hcore_fin
    obtain ⟨a, b, hab, hcore_rel, hℓ, hc⟩ :=
      hwqoProd (fun k ↦ (g k, (ℓ (N + k), c (N + k))))
    refine ⟨N + a, N + b, Nat.add_lt_add_left hab N, ?_⟩
    rw [finRepMinorRel_iff]
    have hcore_min : (core (f (N + b)).1.2.1).HasIsoMinor (core (f (N + a)).1.2.1) :=
      ((hg b).hasIsoMinor_iff_left).mpr (((hg a).hasIsoMinor_iff_right).mpr hcore_rel)
    have hsum_min := hasIsoMinor_sum hcore_min
      (hasIsoMinor_sum (unif_zero_hasIsoMinor hℓ) (unif_self_hasIsoMinor hc))
    exact ((iso_core_sum_unif (f (N + b)).1.2.1).hasIsoMinor_iff_left).mpr
      (((iso_core_sum_unif (f (N + a)).1.2.1).hasIsoMinor_iff_right).mpr hsum_min)

end CoreDecomposition

end PaperLib.Matroid

/-! ### 3. Plücker-to-Matroid Bridge over Any Field -/

section PluckerBridge

namespace PaperLib.Matrix

open _root_.Matrix
open Set.powersetCard
open scoped _root_.Matroid

private lemma range_ofFinEmbEquiv_symm {ι : Type*} [LinearOrder ι] {p : ℕ}
    (s : Set.powersetCard ι p) :
    Set.range (ofFinEmbEquiv.symm s) = (s : Set ι) := by
  ext x
  rw [mem_range_ofFinEmbEquiv_symm_iff_mem, SetLike.mem_coe]

private lemma submatrix_ofFinEmbEquiv_det_eq_plucker {R ι : Type*} [CommRing R] [LinearOrder ι]
    {p : ℕ} (A : Matrix (Fin p) ι R) (s : Set.powersetCard ι p) :
    (A.submatrix id (ofFinEmbEquiv.symm s)).det = TauCeti.plucker A.row s := by
  rw [TauCeti.plucker_apply]
  rfl

/-- **Plücker Characterization of Column-Matroid Bases**: for a matrix `A : Matrix (Fin p) ι K` over
a field `K` having at least one nonzero Plücker coordinate, a subset `B : Set ι` is a base of
`A.colMatroid` iff `B` is the underlying set of a `p`-element subset `s` with nonzero Plücker
coordinate `TauCeti.plucker A.row s ≠ 0`. -/
theorem colMatroid_isBase_iff_plucker_ne_zero {K ι : Type*} [Field K] [LinearOrder ι] [Finite ι]
    {p : ℕ} (A : Matrix (Fin p) ι K)
    (hpl : ∃ s : Set.powersetCard ι p, TauCeti.plucker A.row s ≠ 0) (B : Set ι) :
    A.colMatroid.IsBase B ↔
      ∃ s : Set.powersetCard ι p, (s : Set ι) = B ∧ TauCeti.plucker A.row s ≠ 0 := by
  constructor
  · intro hB
    obtain ⟨s₀, hs₀⟩ := hpl
    have hdet₀ : (A.submatrix id (ofFinEmbEquiv.symm s₀)).det ≠ 0 := by
      rwa [submatrix_ofFinEmbEquiv_det_eq_plucker]
    have hB₀ : A.colMatroid.IsBase (s₀ : Set ι) := by
      rw [← range_ofFinEmbEquiv_symm s₀]
      exact colMatroid_isBase_of_det_ne_zero A hdet₀
    have hrank : A.colMatroid.rank = p := by
      rw [← hB₀.ncard_eq_rank, Set.powersetCard.ncard_eq]
    have hBcard : B.ncard = p := by rw [hB.ncard_eq_rank, hrank]
    let S : Finset ι := B.toFinite.toFinset
    have hS_eq : (S : Set ι) = B := Set.Finite.coe_toFinset B.toFinite
    have hS_card : S.card = p := by
      rw [← Set.ncard_coe_finset S, hS_eq, hBcard]
    let s : Set.powersetCard ι p := ⟨S, Set.powersetCard.mem_iff.mpr hS_card⟩
    have hs_eq : (s : Set ι) = B := hS_eq
    let f : Fin p ↪ ι := (ofFinEmbEquiv.symm s).toEmbedding
    have hrange : Set.range f = B := (range_ofFinEmbEquiv_symm s).trans hs_eq
    let e₀ := Equiv.ofInjective f f.injective
    let e : Fin p ≃ B :=
      { toFun := fun j ↦ ⟨f j, hrange ▸ Set.mem_range_self j⟩
        invFun := fun b ↦ e₀.symm ⟨b.1, hrange.symm ▸ b.2⟩
        left_inv := fun j ↦ by
          change e₀.symm ⟨f j, _⟩ = j
          exact e₀.symm_apply_apply j
        right_inv := fun b ↦ Subtype.ext <| by
          change (e₀ (e₀.symm ⟨b.1, hrange.symm ▸ b.2⟩)).1 = b.1
          rw [Equiv.apply_symm_apply] }
    have hdet : (A.submatrix id (fun j ↦ (e j : ι))).det ≠ 0 :=
      (colMatroid_isBase_iff_det_ne_zero A e).mp hB
    have he_val : (fun j : Fin p ↦ (e j : ι)) = ofFinEmbEquiv.symm s := by
      ext j
      rfl
    rw [he_val, submatrix_ofFinEmbEquiv_det_eq_plucker] at hdet
    exact ⟨s, hs_eq, hdet⟩
  · rintro ⟨s, rfl, hne⟩
    have hdet : (A.submatrix id (ofFinEmbEquiv.symm s)).det ≠ 0 := by
      rwa [submatrix_ofFinEmbEquiv_det_eq_plucker]
    rw [← range_ofFinEmbEquiv_symm s]
    exact colMatroid_isBase_of_det_ne_zero A hdet

/-- If a `p × ι` matrix `A` over a field `K` has full column-matroid rank `p`, then at least one
`p × p` Plücker coordinate of `A.row` is nonzero. -/
theorem exists_plucker_ne_zero_of_colMatroid_rank {K ι : Type*} [Field K] [LinearOrder ι]
    [Finite ι] {p : ℕ} (A : Matrix (Fin p) ι K) (hrank : A.colMatroid.rank = p) :
    ∃ s : Set.powersetCard ι p, TauCeti.plucker A.row s ≠ 0 := by
  obtain ⟨B, hB⟩ := A.colMatroid.exists_isBase
  have hBcard : B.ncard = p := by rw [hB.ncard_eq_rank, hrank]
  let S : Finset ι := B.toFinite.toFinset
  have hS_eq : (S : Set ι) = B := Set.Finite.coe_toFinset B.toFinite
  have hS_card : S.card = p := by rw [← Set.ncard_coe_finset S, hS_eq, hBcard]
  let s : Set.powersetCard ι p := ⟨S, Set.powersetCard.mem_iff.mpr hS_card⟩
  let f : Fin p ↪ ι := (ofFinEmbEquiv.symm s).toEmbedding
  have hrange : Set.range f = B := (range_ofFinEmbEquiv_symm s).trans hS_eq
  let e₀ := Equiv.ofInjective f f.injective
  let e : Fin p ≃ B :=
    { toFun := fun j ↦ ⟨f j, hrange ▸ Set.mem_range_self j⟩
      invFun := fun b ↦ e₀.symm ⟨b.1, hrange.symm ▸ b.2⟩
      left_inv := fun j ↦ by
        change e₀.symm ⟨f j, _⟩ = j
        exact e₀.symm_apply_apply j
      right_inv := fun b ↦ Subtype.ext <| by
        change (e₀ (e₀.symm ⟨b.1, hrange.symm ▸ b.2⟩)).1 = b.1
        rw [Equiv.apply_symm_apply] }
  have hdet : (A.submatrix id (fun j ↦ (e j : ι))).det ≠ 0 :=
    (colMatroid_isBase_iff_det_ne_zero A e).mp hB
  have he_val : (fun j : Fin p ↦ (e j : ι)) = ofFinEmbEquiv.symm s := by ext j; rfl
  rw [he_val, submatrix_ofFinEmbEquiv_det_eq_plucker] at hdet
  exact ⟨s, hdet⟩

/-- **Deletion & Contraction Plücker Theorem**: for `A : Matrix (Fin q) ι K` over a field `K` and
disjoint `C D : Finset ι` with `C.card + p = q`, if some `p`-element finset `S₀` disjoint from
`C ∪ D` satisfies `TauCeti.plucker A.row ⟨S₀ ∪ C, ...⟩ ≠ 0`, then the bases of
`(A.colMatroid ／ C) ＼ D` are precisely the `S : Finset ι` disjoint from `C ∪ D` such that
`(S ∪ C).card = q` and `TauCeti.plucker A.row ⟨S ∪ C, ...⟩ ≠ 0`. -/
theorem colMatroid_contract_delete_isBase_iff {K ι : Type*} [Field K] [LinearOrder ι]
    [Finite ι] {p q : ℕ} (A : Matrix (Fin q) ι K) (C D : Finset ι) (hCD : Disjoint C D)
    (hpq : C.card + p = q) (S₀ : Finset ι) (hS₀_card : S₀.card = p)
    (hS₀_disj : Disjoint S₀ (C ∪ D))
    (hS₀_pl : TauCeti.plucker A.row
      ⟨S₀ ∪ C, Set.powersetCard.mem_iff.mpr (by
        rw [Finset.card_union_of_disjoint (hS₀_disj.mono_right Finset.subset_union_left),
          hS₀_card, add_comm, hpq])⟩ ≠ 0)
    (B : Set ι) :
    ((A.colMatroid ／ (C : Set ι)) ＼ (D : Set ι)).IsBase B ↔
      ∃ S : Finset ι, (S : Set ι) = B ∧ Disjoint S (C ∪ D) ∧
        ∃ hcard : (S ∪ C).card = q, TauCeti.plucker A.row ⟨S ∪ C, hcard⟩ ≠ 0 := by
  have hS₀C_card : (S₀ ∪ C).card = q := by
    rw [Finset.card_union_of_disjoint (hS₀_disj.mono_right Finset.subset_union_left),
      hS₀_card, add_comm, hpq]
  let s₀ : Set.powersetCard ι q := ⟨S₀ ∪ C, Set.powersetCard.mem_iff.mpr hS₀C_card⟩
  have hpl : ∃ s : Set.powersetCard ι q, TauCeti.plucker A.row s ≠ 0 := ⟨s₀, hS₀_pl⟩
  have hB₀ : A.colMatroid.IsBase ((S₀ ∪ C : Finset ι) : Set ι) :=
    (colMatroid_isBase_iff_plucker_ne_zero A hpl _).mpr ⟨s₀, rfl, hS₀_pl⟩
  have hC_ind : A.colMatroid.Indep (C : Set ι) :=
    hB₀.indep.subset (Finset.coe_subset.mpr Finset.subset_union_right)
  have hS₀_baseC : (A.colMatroid ／ (C : Set ι)).IsBase (S₀ : Set ι) := by
    rw [hC_ind.contract_isBase_iff, ← Finset.coe_union, Finset.disjoint_coe]
    exact ⟨hB₀, hS₀_disj.mono_right Finset.subset_union_left⟩
  have hD_coind : (A.colMatroid ／ (C : Set ι)).Coindep (D : Set ι) := by
    rw [_root_.Matroid.coindep_iff_exists']
    refine ⟨⟨(S₀ : Set ι), hS₀_baseC, ?_⟩, ?_⟩
    · rw [_root_.Matroid.contract_ground, colMatroid_ground]
      intro x hx
      refine ⟨⟨Set.mem_univ x, fun hxC ↦ Finset.disjoint_left.mp hS₀_disj hx
        (Finset.mem_union_left D hxC)⟩,
        fun hxD ↦ Finset.disjoint_left.mp hS₀_disj hx (Finset.mem_union_right C hxD)⟩
    · rw [_root_.Matroid.contract_ground, colMatroid_ground, Set.subset_sdiff]
      exact ⟨Set.subset_univ _, Finset.disjoint_coe.mpr hCD.symm⟩
  rw [hD_coind.delete_isBase_iff, hC_ind.contract_isBase_iff]
  constructor
  · rintro ⟨⟨hBC, hdisjC⟩, hdisjD⟩
    have hB_fin : B.Finite := Set.toFinite B
    let S : Finset ι := hB_fin.toFinset
    have hS_eq : (S : Set ι) = B := hB_fin.coe_toFinset
    have hdisj : Disjoint S (C ∪ D) := by
      rw [Finset.disjoint_union_right, ← Finset.disjoint_coe, ← Finset.disjoint_coe, hS_eq]
      exact ⟨hdisjC, hdisjD⟩
    have hSC_base : A.colMatroid.IsBase ((S ∪ C : Finset ι) : Set ι) := by
      rwa [Finset.coe_union, hS_eq]
    obtain ⟨s, hs_eq, hs_pl⟩ := (colMatroid_isBase_iff_plucker_ne_zero A hpl _).mp hSC_base
    have hs_val : s.1 = S ∪ C := Finset.coe_injective hs_eq
    have hcard : (S ∪ C).card = q := hs_val ▸ s.2
    refine ⟨S, hS_eq, hdisj, hcard, ?_⟩
    have hs_sub : (⟨S ∪ C, hcard⟩ : Set.powersetCard ι q) = s := Subtype.ext hs_val.symm
    rwa [hs_sub]
  · rintro ⟨S, rfl, hdisj, hcard, hplS⟩
    have hdisjCD : Disjoint (S : Set ι) (C : Set ι) ∧ Disjoint (S : Set ι) (D : Set ι) := by
      have h' : Disjoint (S : Set ι) (C ∪ D : Finset ι) := Finset.disjoint_coe.mpr hdisj
      rw [Finset.coe_union, Set.disjoint_union_right] at h'
      exact h'
    refine ⟨⟨?_, hdisjCD.1⟩, hdisjCD.2⟩
    rw [← Finset.coe_union]
    exact (colMatroid_isBase_iff_plucker_ne_zero A hpl _).mpr
      ⟨⟨S ∪ C, hcard⟩, rfl, hplS⟩

end PaperLib.Matrix

namespace PaperLib.Matroid

open _root_.Matroid

/-- **Matrix Realization of Finite `K`-Representable Matroids**: every `K`-representable matroid
`M : Matroid ι` on a finite type `ι` with `M.E = Set.univ` and `M.rank = p` arises as
`A.colMatroid` for some `p × ι` matrix `A` over `K`. -/
theorem exists_matrix_colMatroid_eq {K ι : Type*} [DivisionRing K] [Finite ι]
    {M : Matroid ι} {p : ℕ} (hE : M.E = Set.univ) (hrep : M.IsRepresentableOver K)
    (hrank : M.rank = p) :
    ∃ A : _root_.Matrix (Fin p) ι K, A.colMatroid = M := by
  obtain ⟨v, hv⟩ := hrep
  let S := Submodule.span K (v '' M.E)
  have hfin : (v '' M.E).Finite := (Set.finite_univ.subset (subset_univ M.E)).image v
  have _ : Finite (v '' M.E) := hfin.to_subtype
  have _ : Module.Finite K S := Module.Finite.span_of_finite K hfin
  have hfinrank : Module.finrank K S = p := by
    have hr := vectorMatroid_rank_eq_finrank K v M.E
    rw [← hv] at hr
    rw [hr] at hrank
    exact hrank
  let b : Module.Basis (Fin p) K S := Module.finBasisOfFinrankEq K S hfinrank
  let vS : ι → S := fun j ↦ ⟨v j, Submodule.subset_span (mem_image_of_mem v (hE ▸ mem_univ j))⟩
  let A : _root_.Matrix (Fin p) ι K := _root_.Matrix.of fun i j ↦ b.repr (vS j) i
  refine ⟨A, ?_⟩
  have hcomp : (fun j i ↦ A i j) = b.equivFun.toLinearMap ∘ vS := by
    ext j i
    rfl
  have hcol : A.colMatroid = vectorMatroid K vS Set.univ := by
    rw [_root_.Matrix.colMatroid_def, hcomp]
    exact vectorMatroid_comp_of_injective b.equivFun.toLinearMap b.equivFun.injective vS Set.univ
  have hv_comp : v = S.subtype ∘ vS := rfl
  have hM : M = vectorMatroid K vS Set.univ := by
    have h1 : M = vectorMatroid K vS M.E := by
      conv_lhs => rw [hv, hv_comp]
      exact vectorMatroid_comp_of_injective S.subtype Subtype.coe_injective vS M.E
    exact h1.trans (congrArg (vectorMatroid K vS) hE)
  exact hcol.trans hM.symm

end PaperLib.Matroid

end PluckerBridge

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 4. Concrete Examples and Non-Vacuity Checks -/

section Witnesses

/-- `unif 2 4` is loopless and coloopless, and equals its own `core`. -/
theorem unif_two_four_core_eq :
    (unif 2 4).Loopless ∧ (unif 2 4)✶.Loopless ∧ core (unif 2 4) = unif 2 4 := by
  have hL : (unif 2 4).Loopless := by
    rw [loopless_iff_forall_not_isLoop]
    intro x _ hx
    rw [← singleton_dep, dep_iff, unif_indep_iff] at hx
    exact hx.1 (by simp)
  have hK : (unif 2 4)✶.Loopless := by
    rw [loopless_iff_forall_not_isLoop]
    intro x _ hx
    rw [← singleton_dep, dep_iff, unif_dual_eq (by omega), unif_indep_iff] at hx
    exact hx.1 (by simp)
  exact ⟨hL, hK, core_eq_self_iff.mpr ⟨hL, hK⟩⟩

/-- Padding `unif 2 4` with one loop and one coloop produces a matroid whose `core` is isomorphic
to `unif 2 4`. -/
theorem unif_two_four_sum_loop_coloop_core_isIso :
    (core ((unif 2 4).sum ((unif 0 1).sum (unif 1 1)))).IsIso (unif 2 4) := by
  let M := (unif 2 4).sum ((unif 0 1).sum (unif 1 1))
  let D : Set (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) := {e | M.IsLoop e ∨ M.IsColoop e}
  have hD_inl : Sum.inl ⁻¹' D = ∅ := by
    ext x
    simp only [D, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_or]
    have hinl : Sum.inl ⁻¹' ({Sum.inl x} : Set (Fin 4 ⊕ (Fin 1 ⊕ Fin 1))) = {x} := by ext; simp
    have hinr : Sum.inr ⁻¹' ({Sum.inl x} : Set (Fin 4 ⊕ (Fin 1 ⊕ Fin 1))) = ∅ := by ext; simp
    have hL : ¬ M.IsLoop (Sum.inl x) := by
      rw [← singleton_dep, dep_iff, sum_indep_iff, hinl, hinr,
        and_iff_left ((unif 0 1).sum (unif 1 1)).empty_indep]
      simp [unif_indep_iff]
    have hK : ¬ M.IsColoop (Sum.inl x) := by
      rw [IsColoop, sum_dual, ← singleton_dep, dep_iff, sum_indep_iff, hinl, hinr,
        unif_dual_eq (by omega), and_iff_left ((unif 0 1).sum (unif 1 1))✶.empty_indep]
      simp [unif_indep_iff]
    exact ⟨hL, hK⟩
  have hD_inr : Sum.inr ⁻¹' D = Set.univ := by
    ext (x | y)
    · simp only [D, mem_preimage, mem_ofPred_eq, mem_univ, iff_true]
      left
      have hinl : Sum.inl ⁻¹' ({Sum.inl x} : Set (Fin 1 ⊕ Fin 1)) = {x} := by ext; simp
      have hinr : Sum.inr ⁻¹' ({Sum.inl x} : Set (Fin 1 ⊕ Fin 1)) = ∅ := by ext; simp
      rw [sum_isLoop_inr, ← singleton_dep, dep_iff, sum_ground, sum_indep_iff, hinl, hinr,
        unif_indep_iff]
      simp
    · simp only [D, mem_preimage, mem_ofPred_eq, mem_univ, iff_true]
      right
      rw [sum_isColoop_inr, sum_isColoop_inr, IsColoop, unif_dual_eq le_rfl, Nat.sub_self,
        ← singleton_dep, dep_iff, unif_ground, unif_indep_iff]
      simp
  have hcore_eq : core M = ((unif 2 4) ＼ ∅).sum (((unif 0 1).sum (unif 1 1)) ＼ Set.univ) := by
    rw [core_def, sum_delete, hD_inl, hD_inr]
  rw [hcore_eq, delete_empty]
  exact (sum_isIso_left_of_ground_empty (by simp)).symm

private theorem unif_two_four_sum_loop_coloop_witness :
    let M := (unif 2 4).sum ((unif 0 1).sum (unif 1 1))
    ¬ M.Loopless ∧ ¬ M✶.Loopless ∧
      1 ≤ (core M).rank ∧ (core M).rank < (core M).E.ncard ∧
      M.HasIsoMinor (unif 2 4) := by
  intro M
  have hcore := unif_two_four_sum_loop_coloop_core_isIso
  have hne : (core M).E.Nonempty := by
    obtain ⟨e⟩ := hcore
    exact ⟨(e.toEquiv.symm ⟨0, mem_univ 0⟩).1, (e.toEquiv.symm ⟨0, mem_univ 0⟩).2⟩
  have hnotL : ¬ M.Loopless := fun hL ↦ by
    have hinl : Sum.inl ⁻¹' ({Sum.inl (0 : Fin 1)} : Set (Fin 1 ⊕ Fin 1)) = {0} := by ext; simp
    have hinr : Sum.inr ⁻¹' ({Sum.inl (0 : Fin 1)} : Set (Fin 1 ⊕ Fin 1)) = ∅ := by ext; simp
    have hl : M.IsLoop (Sum.inr (Sum.inl 0)) := by
      rw [sum_isLoop_inr, ← singleton_dep, dep_iff, sum_ground, sum_indep_iff, hinl, hinr,
        unif_indep_iff]
      simp
    exact (loopless_iff_forall_not_isLoop.mp hL) _ (by simp [M]) hl
  have hnotK : ¬ M✶.Loopless := fun hK ↦ by
    have hc : M✶.IsLoop (Sum.inr (Sum.inr 0)) := by
      rw [dual_isLoop_iff_isColoop, sum_isColoop_inr, sum_isColoop_inr, IsColoop,
        unif_dual_eq le_rfl, Nat.sub_self, ← singleton_dep, dep_iff, unif_ground, unif_indep_iff]
      simp
    exact (loopless_iff_forall_not_isLoop.mp hK) _ (by simp [M]) hc
  have hmin : M.HasIsoMinor (unif 2 4) :=
    (core_isMinor M).hasIsoMinor.trans hcore.hasIsoMinor
  exact ⟨hnotL, hnotK, core_rank_pos_of_nonempty hne, core_rank_lt_ncard_of_nonempty hne, hmin⟩

private theorem unif_two_four_plucker_witness :
    ∃ A : _root_.Matrix (Fin 2) (Fin 4) ℚ,
      A.colMatroid = unif 2 4 ∧
      ∃ s : Set.powersetCard (Fin 4) 2, TauCeti.plucker A.row s ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_matrix_colMatroid_eq (K := ℚ) (M := unif 2 4) (p := 2)
    (unif_ground 2 4) isRepresentableOver_unif_two_four_rat (by simp)
  exact ⟨A, hA, PaperLib.Matrix.exists_plucker_ne_zero_of_colMatroid_rank A (by rw [hA]; simp)⟩

end Witnesses

end PaperLib.Matroid
