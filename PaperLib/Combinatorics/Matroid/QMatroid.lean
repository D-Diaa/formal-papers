module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# q-Matroids: Rank Axioms, Circuits, Flats, Unions, and Submodular Induction

This module develops the rank-axiomatic foundations of `q`-matroids on a finite-dimensional
vector space `V` over a division ring `K`: rank bounds, canonical constructions (`rankOne`,
`loopy`, `free`, `uniform`), independent and dependent subspaces, circuits, bases, spanning
subspaces, flats, the loop space, cyclic subspaces and cyclic flats, nullity and the fundamental
circuit theorem, and submodular induction (`ofSubmodular`) together with binary and finite-set
`q`-matroid unions (`Max` and `finsetSup`).

## Main declarations

- `QMatroid`, `QMatroid.ext`, `QMatroid.rank`, `QMatroid.rk_bot`, `QMatroid.rk_le_rank`,
  `QMatroid.rank_le_finrank`, `QMatroid.rk_le_add_finrank_of_le`: rank-axiomatic `q`-matroid
  structure and core rank inequalities.
- `QMatroid.rankOne`, `QMatroid.rankOne_rk_of_le`, `QMatroid.rankOne_rk_of_not_le`,
  `QMatroid.rankOne_loopSpace`, `QMatroid.loopy`, `QMatroid.free`, `QMatroid.uniform`:
  canonical rank-one, loopy, free, and uniform `q`-matroids.
- `QMatroid.IsIndep`, `QMatroid.isIndep_iff`, `QMatroid.IsDep`, `QMatroid.isDep_iff_rk_lt`,
  `QMatroid.IsIndep.mono`, `QMatroid.isIndep_bot`, `QMatroid.IsCircuit`,
  `QMatroid.IsCircuit.rk_eq_finrank_sub_one`, `QMatroid.IsDep.exists_isCircuit_le`,
  `QMatroid.IsBasis`, `QMatroid.isBasis_iff_maximal_isIndep`, `QMatroid.IsIndep.exists_isBasis_ge`,
  `QMatroid.exists_isBasis`, `QMatroid.IsBasis.finrank_eq_rank`: independence, circuits, and
  basis exchange/extension.
- `QMatroid.IsSpanning`, `QMatroid.IsFlat`, `QMatroid.IsFlat.inf`, `QMatroid.loopSpace`,
  `QMatroid.rk_loopSpace`, `QMatroid.le_loopSpace_iff_rk_eq_zero`, `QMatroid.isFlat_loopSpace`,
  `QMatroid.IsCyclic`, `QMatroid.isCyclic_iff_forall_lt_exists_isCircuit`,
  `QMatroid.IsCyclicFlat`, `QMatroid.isCyclicFlat_loopSpace`: spanning subspaces, flats,
  loop space, and cyclic flats.
- `QMatroid.nullity`, `QMatroid.rk_add_nullity`, `QMatroid.nullity_mono`,
  `QMatroid.nullity_supermod`, `QMatroid.nullity_eq_zero_iff_isIndep`,
  `QMatroid.nullity_eq_one_of_isCircuit`, `QMatroid.existsUnique_isCircuit_le_of_nullity_eq_one`,
  `QMatroid.nullity_eq_ite_of_nullity_eq_one`: nullity supermodularity and the fundamental
  circuit theorem.
- `QMatroid.IsSubmodularRank`, `QMatroid.ofSubmodular`, `QMatroid.ofSubmodular_rk_eq`,
  `QMatroid.ofSubmodular_rk_le`, `QMatroid.ofSubmodular_isIndep_iff`,
  `QMatroid.eq_of_isIndep_iff`, `QMatroid.instMax`, `QMatroid.sup_isIndep_iff`,
  `QMatroid.sup_comm`, `QMatroid.sup_assoc`, `QMatroid.finsetSup`, `QMatroid.finsetSup_empty`,
  `QMatroid.finsetSup_insert`, `QMatroid.finsetSup_isIndep_iff`: submodular induction and
  `q`-matroid unions.
-/

@[expose] public section

open Set Finset Submodule Module

universe u v

namespace Matroid

/-- A `q`-matroid on a finite-dimensional vector space `V` over a division ring `K`, defined via
a dimension-bounded, monotone, submodular rank function on the lattice `Submodule K V`. -/
structure QMatroid (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] where
  /-- Rank function assigning a natural number `rk A` to every subspace `A ≤ V`. -/
  rk : Submodule K V → ℕ
  /-- The rank of every subspace is bounded by its vector-space dimension. -/
  rk_le_finrank : ∀ A, rk A ≤ Module.finrank K ↥A
  /-- The rank function is monotone with respect to subspace inclusion. -/
  rk_mono : Monotone rk
  /-- The rank function is submodular on the subspace lattice. -/
  rk_submod : ∀ A B, rk (A ⊔ B) + rk (A ⊓ B) ≤ rk A + rk B

namespace QMatroid

section RankAndExamples

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Two `q`-matroids on the same vector space are equal if they have the same rank function. -/
@[ext]
theorem ext {M N : QMatroid K V} (h : ∀ A, M.rk A = N.rk A) : M = N := by
  cases M
  cases N
  congr
  exact funext h

/-- The ambient rank `M.rk ⊤` of a `q`-matroid `M`. -/
def rank (M : QMatroid K V) : ℕ := M.rk ⊤

/-- Definitional unfolding of `QMatroid.rank`. -/
lemma rank_def (M : QMatroid K V) : M.rank = M.rk ⊤ := rfl

/-- The zero subspace has rank `0` in every `q`-matroid. -/
@[simp]
lemma rk_bot (M : QMatroid K V) : M.rk ⊥ = 0 := by
  have h := M.rk_le_finrank ⊥
  rw [finrank_bot] at h
  exact Nat.eq_zero_of_le_zero h

/-- The rank of every subspace is bounded above by the ambient rank `M.rank`. -/
lemma rk_le_rank (M : QMatroid K V) (A : Submodule K V) : M.rk A ≤ M.rank :=
  M.rk_mono le_top

/-- The ambient rank of a `q`-matroid is at most `Module.finrank K V`. -/
lemma rank_le_finrank (M : QMatroid K V) : M.rank ≤ Module.finrank K V := by
  simpa [rank_def] using M.rk_le_finrank ⊤

private lemma rk_le_add_finrank_aux (M : QMatroid K V) (n : ℕ) :
    ∀ {A B : Submodule K V}, A ≤ B → Module.finrank K ↥B - Module.finrank K ↥A ≤ n →
      M.rk B ≤ M.rk A + (Module.finrank K ↥B - Module.finrank K ↥A) := by
  induction n with
  | zero =>
    intro A B hAB hd
    have hfin : Module.finrank K ↥A = Module.finrank K ↥B :=
      le_antisymm (Submodule.finrank_mono hAB) (by omega)
    rw [Submodule.eq_of_le_of_finrank_eq hAB hfin]
    omega
  | succ n ih =>
    intro A B hAB hd
    by_cases hle : Module.finrank K ↥B - Module.finrank K ↥A ≤ n
    · exact ih hAB hle
    · have hlt : Module.finrank K ↥A < Module.finrank K ↥B := by omega
      have hne : A ≠ B := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      have hv_ex : ∃ v ∈ B, v ∉ A := by
        by_contra hAll
        push Not at hAll
        exact hne (le_antisymm hAB fun v hv ↦ hAll v hv)
      obtain ⟨v, hvB, hvA⟩ := hv_ex
      have hv0 : v ≠ 0 := fun h ↦ hvA (h ▸ A.zero_mem)
      let L : Submodule K V := Submodule.span K {v}
      have hLA : A ⊔ L ≤ B := sup_le hAB ((Submodule.span_singleton_le_iff_mem v B).mpr hvB)
      have hfinL : Module.finrank K ↥L = 1 := finrank_span_singleton hv0
      have hfinAL : Module.finrank K ↥(A ⊔ L) = Module.finrank K ↥A + 1 :=
        Submodule.finrank_sup_span_singleton hvA
      have hrkAL : M.rk (A ⊔ L) ≤ M.rk A + 1 := by
        have hsub := M.rk_submod A L
        have hL := M.rk_le_finrank L
        omega
      have hfinB : Module.finrank K ↥(A ⊔ L) ≤ Module.finrank K ↥B := Submodule.finrank_mono hLA
      have hstep := ih hLA (by omega)
      omega

/-- Rank growth along a subspace inclusion is bounded by the codimension:
`M.rk B ≤ M.rk A + (Module.finrank K ↥B - Module.finrank K ↥A)` whenever `A ≤ B`. -/
lemma rk_le_add_finrank_of_le (M : QMatroid K V) {A B : Submodule K V} (hAB : A ≤ B) :
    M.rk B ≤ M.rk A + (Module.finrank K ↥B - Module.finrank K ↥A) :=
  rk_le_add_finrank_aux M (Module.finrank K ↥B - Module.finrank K ↥A) hAB le_rfl

/-- The rank-one `q`-matroid determined by a hyperplane or arbitrary subspace `L ≤ V`, having
rank `0` on subspaces of `L` and rank `1` on all other subspaces. -/
noncomputable def rankOne (L : Submodule K V) : QMatroid K V where
  rk A := by
    classical
    exact if A ≤ L then 0 else 1
  rk_le_finrank A := by
    split_ifs with h
    · exact Nat.zero_le _
    · have hne : A ≠ ⊥ := fun hbot ↦ h (hbot ▸ bot_le)
      exact Submodule.one_le_finrank_iff.mpr hne
  rk_mono A B hAB := by
    dsimp only
    split_ifs with hA hB hB
    · exact le_rfl
    · exact Nat.zero_le _
    · exact (hA (hAB.trans hB)).elim
    · exact le_rfl
  rk_submod A B := by
    by_cases hA : A ≤ L <;> by_cases hB : B ≤ L
    · have hsup : A ⊔ B ≤ L := sup_le hA hB
      have hinf : A ⊓ B ≤ L := inf_le_left.trans hA
      simp only [hA, hB, hsup, hinf, ↓reduceIte, add_zero, le_refl]
    · have hinf : A ⊓ B ≤ L := inf_le_left.trans hA
      simp only [hA, hB, hinf, ↓reduceIte, zero_add, add_zero]
      split_ifs <;> omega
    · have hinf : A ⊓ B ≤ L := inf_le_right.trans hB
      simp only [hA, hB, hinf, ↓reduceIte, add_zero]
      split_ifs <;> omega
    · simp only [hA, hB, ↓reduceIte]
      split_ifs <;> omega

/-- On subspaces `A ≤ L`, `(rankOne L).rk A = 0`. -/
lemma rankOne_rk_of_le (L : Submodule K V) {A : Submodule K V} (h : A ≤ L) :
    (rankOne L).rk A = 0 := by
  classical
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

/-- On subspaces `A` not contained in `L`, `(rankOne L).rk A = 1`. -/
lemma rankOne_rk_of_not_le (L : Submodule K V) {A : Submodule K V} (h : ¬ A ≤ L) :
    (rankOne L).rk A = 1 := by
  classical
  exact ite_eq_right_iff.mpr fun hle ↦ (h hle).elim

end RankAndExamples

section CanonicalConstructors

/-- The loopy `q`-matroid on `V`, assigning rank `0` to every subspace. -/
noncomputable def loopy (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : QMatroid K V :=
  rankOne ⊤

/-- Every subspace has rank `0` in `loopy K V`. -/
@[simp]
lemma loopy_rk {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Submodule K V) : (loopy K V).rk A = 0 :=
  rankOne_rk_of_le ⊤ le_top

/-- The free `q`-matroid on `V`, where `rk A = Module.finrank K ↥A` for every subspace `A`. -/
noncomputable def free (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : QMatroid K V where
  rk A := Module.finrank K ↥A
  rk_le_finrank _ := le_rfl
  rk_mono _ _ hAB := Submodule.finrank_mono hAB
  rk_submod A B := by rw [Submodule.finrank_sup_add_finrank_inf_eq]

/-- Every subspace has rank equal to its dimension in `free K V`. -/
@[simp]
lemma free_rk {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Submodule K V) : (free K V).rk A = Module.finrank K ↥A := rfl

/-- The uniform `q`-matroid of rank `min k (Module.finrank K V)` on `V`, defined by
`rk A = min k (Module.finrank K ↥A)`. -/
noncomputable def uniform (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (k : ℕ) : QMatroid K V where
  rk A := min k (Module.finrank K ↥A)
  rk_le_finrank _ := Nat.min_le_right _ _
  rk_mono _ _ hAB := min_le_min_left k (Submodule.finrank_mono hAB)
  rk_submod A B := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
    have h1 : Module.finrank K ↥(A ⊓ B) ≤ Module.finrank K ↥A :=
      Submodule.finrank_mono inf_le_left
    have h2 : Module.finrank K ↥(A ⊓ B) ≤ Module.finrank K ↥B :=
      Submodule.finrank_mono inf_le_right
    have h3 : Module.finrank K ↥A ≤ Module.finrank K ↥(A ⊔ B) :=
      Submodule.finrank_mono le_sup_left
    have h4 : Module.finrank K ↥B ≤ Module.finrank K ↥(A ⊔ B) :=
      Submodule.finrank_mono le_sup_right
    omega

/-- In `uniform K V k`, the rank of `A` is `min k (Module.finrank K ↥A)`. -/
@[simp]
lemma uniform_rk {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (k : ℕ) (A : Submodule K V) :
    (uniform K V k).rk A = min k (Module.finrank K ↥A) := rfl

end CanonicalConstructors

/-! ### 1. Independence, Circuits, and Bases -/

section IndepCircuitsBases

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A subspace `A ≤ V` is *independent* in `M` if `M.rk A = Module.finrank K ↥A`. -/
def IsIndep (M : QMatroid K V) (A : Submodule K V) : Prop :=
  M.rk A = Module.finrank K ↥A

/-- Definitional unfolding of `QMatroid.IsIndep`. -/
lemma isIndep_def (M : QMatroid K V) (A : Submodule K V) :
    M.IsIndep A ↔ M.rk A = Module.finrank K ↥A := Iff.rfl

/-- Since `M.rk A ≤ Module.finrank K ↥A` always holds, independence is equivalent to the reverse
inequality `Module.finrank K ↥A ≤ M.rk A`. -/
lemma isIndep_iff (M : QMatroid K V) (A : Submodule K V) :
    M.IsIndep A ↔ Module.finrank K ↥A ≤ M.rk A :=
  ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (M.rk_le_finrank A) h⟩

/-- A subspace `A ≤ V` is *dependent* in `M` if it is not independent. -/
def IsDep (M : QMatroid K V) (A : Submodule K V) : Prop :=
  ¬ M.IsIndep A

/-- Definitional unfolding of `QMatroid.IsDep`. -/
lemma isDep_def (M : QMatroid K V) (A : Submodule K V) : M.IsDep A ↔ ¬ M.IsIndep A := Iff.rfl

/-- A subspace `A` is dependent iff `M.rk A < Module.finrank K ↥A`. -/
lemma isDep_iff_rk_lt (M : QMatroid K V) (A : Submodule K V) :
    M.IsDep A ↔ M.rk A < Module.finrank K ↥A := by
  rw [isDep_def, isIndep_def, lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨M.rk_le_finrank A, h⟩, fun h ↦ h.2⟩

/-- Hereditary property: every subspace of an independent subspace is independent. -/
lemma IsIndep.mono {M : QMatroid K V} {A B : Submodule K V} (hB : M.IsIndep B) (hAB : A ≤ B) :
    M.IsIndep A := by
  have hgrow := M.rk_le_add_finrank_of_le hAB
  have hrkA := M.rk_le_finrank A
  have hfin := Submodule.finrank_mono hAB
  rw [isIndep_def] at hB ⊢
  omega

/-- The zero subspace `⊥` is independent in every `q`-matroid. -/
@[simp]
lemma isIndep_bot (M : QMatroid K V) : M.IsIndep ⊥ := by
  simp [isIndep_def]

/-- A subspace `C ≤ V` is a *circuit* of `M` if `C` is dependent and every proper subspace
`A < C` is independent. -/
def IsCircuit (M : QMatroid K V) (C : Submodule K V) : Prop :=
  M.IsDep C ∧ ∀ A < C, M.IsIndep A

/-- Definitional unfolding of `QMatroid.IsCircuit`. -/
lemma isCircuit_def (M : QMatroid K V) (C : Submodule K V) :
    M.IsCircuit C ↔ M.IsDep C ∧ ∀ A < C, M.IsIndep A := Iff.rfl

/-- Every circuit is dependent. -/
lemma IsCircuit.isDep {M : QMatroid K V} {C : Submodule K V} (hC : M.IsCircuit C) : M.IsDep C :=
  hC.1

/-- Every proper subspace of a circuit is independent. -/
lemma IsCircuit.isIndep_of_lt {M : QMatroid K V} {C A : Submodule K V} (hC : M.IsCircuit C)
    (hAC : A < C) : M.IsIndep A :=
  hC.2 A hAC

/-- No circuit equals `⊥`. -/
lemma IsCircuit.ne_bot {M : QMatroid K V} {C : Submodule K V} (hC : M.IsCircuit C) : C ≠ ⊥ := by
  rintro rfl
  exact hC.1 M.isIndep_bot

/-- Every circuit `C` has rank `Module.finrank K ↥C - 1`. -/
theorem IsCircuit.rk_eq_finrank_sub_one {M : QMatroid K V} {C : Submodule K V}
    (hC : M.IsCircuit C) : M.rk C = Module.finrank K ↥C - 1 := by
  obtain ⟨v, hvC, hv0⟩ := (Submodule.ne_bot_iff C).mp hC.ne_bot
  let L₀ : Submodule K C := Submodule.span K {(⟨v, hvC⟩ : C)}
  obtain ⟨H₀, hCompl⟩ := Submodule.exists_isCompl L₀
  let H : Submodule K V := H₀.map C.subtype
  have hHC : H ≤ C := Submodule.map_subtype_le C H₀
  have hfinL₀ : Module.finrank K ↥L₀ = 1 :=
    finrank_span_singleton (fun h ↦ hv0 (congrArg Subtype.val h))
  have hfinSum : Module.finrank K ↥L₀ + Module.finrank K ↥H₀ = Module.finrank K ↥C :=
    Submodule.finrank_add_eq_of_isCompl hCompl
  have hfinH : Module.finrank K ↥H = Module.finrank K ↥H₀ := Submodule.finrank_map_subtype_eq C H₀
  have hHlt : H < C := Submodule.lt_of_le_of_finrank_lt_finrank hHC (by omega)
  have hrkH : M.rk H = Module.finrank K ↥H := hC.2 H hHlt
  have hmono : M.rk H ≤ M.rk C := M.rk_mono hHC
  have hlt : M.rk C < Module.finrank K ↥C := (M.isDep_iff_rk_lt C).mp hC.1
  omega

private lemma exists_isCircuit_le_aux (M : QMatroid K V) (n : ℕ) :
    ∀ {D : Submodule K V}, Module.finrank K ↥D ≤ n → M.IsDep D →
      ∃ C, M.IsCircuit C ∧ C ≤ D := by
  induction n with
  | zero =>
    intro D hfin hD
    have hbot : D = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hfin)
    subst hbot
    exact (hD M.isIndep_bot).elim
  | succ n ih =>
    intro D hfin hD
    by_cases hmin : ∀ A < D, M.IsIndep A
    · exact ⟨D, ⟨hD, hmin⟩, le_rfl⟩
    · push Not at hmin
      obtain ⟨A, hAD, hA⟩ := hmin
      have hfinA : Module.finrank K ↥A < Module.finrank K ↥D :=
        Submodule.finrank_lt_finrank_of_lt hAD
      obtain ⟨C, hC, hCA⟩ := ih (by omega) hA
      exact ⟨C, hC, hCA.trans hAD.le⟩

/-- Every dependent subspace contains at least one circuit. -/
theorem IsDep.exists_isCircuit_le {M : QMatroid K V} {D : Submodule K V} (hD : M.IsDep D) :
    ∃ C, M.IsCircuit C ∧ C ≤ D :=
  exists_isCircuit_le_aux M (Module.finrank K ↥D) le_rfl hD

/-- A subspace `B ≤ V` is a *basis* of `M` if `B` is independent and `M.rk B = M.rank`. -/
def IsBasis (M : QMatroid K V) (B : Submodule K V) : Prop :=
  M.IsIndep B ∧ M.rk B = M.rank

/-- Definitional unfolding of `QMatroid.IsBasis`. -/
lemma isBasis_def (M : QMatroid K V) (B : Submodule K V) :
    M.IsBasis B ↔ M.IsIndep B ∧ M.rk B = M.rank := Iff.rfl

/-- Every basis is independent. -/
lemma IsBasis.isIndep {M : QMatroid K V} {B : Submodule K V} (hB : M.IsBasis B) : M.IsIndep B :=
  hB.1

/-- Every basis has rank equal to `M.rank`. -/
lemma IsBasis.rk_eq_rank {M : QMatroid K V} {B : Submodule K V} (hB : M.IsBasis B) :
    M.rk B = M.rank :=
  hB.2

/-- Every basis of `M` has dimension equal to `M.rank`. -/
lemma IsBasis.finrank_eq_rank {M : QMatroid K V} {B : Submodule K V} (hB : M.IsBasis B) :
    Module.finrank K ↥B = M.rank :=
  hB.1.symm.trans hB.2

private lemma rk_sup_eq_of_forall_sup_span_eq (M : QMatroid K V) (B : Submodule K V)
    (hstep : ∀ v : V, M.rk (B ⊔ Submodule.span K {v}) = M.rk B) (n : ℕ) :
    ∀ W : Submodule K V, Module.finrank K ↥W ≤ n → M.rk (B ⊔ W) = M.rk B := by
  induction n with
  | zero =>
    intro W hW
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    simp [hbot]
  | succ n ih =>
    intro W hW
    by_cases hbot : W = ⊥
    · simp [hbot]
    · obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
      let L₀ : Submodule K W := Submodule.span K {(⟨v, hvW⟩ : W)}
      obtain ⟨H₀, hCompl⟩ := Submodule.exists_isCompl L₀
      let H : Submodule K V := H₀.map W.subtype
      have hfinL₀ : Module.finrank K ↥L₀ = 1 :=
        finrank_span_singleton (fun h ↦ hv0 (congrArg Subtype.val h))
      have hfinSum : Module.finrank K ↥L₀ + Module.finrank K ↥H₀ = Module.finrank K ↥W :=
        Submodule.finrank_add_eq_of_isCompl hCompl
      have hfinH : Module.finrank K ↥H = Module.finrank K ↥H₀ :=
        Submodule.finrank_map_subtype_eq W H₀
      have hW_eq : Submodule.span K {v} ⊔ H = W := by
        apply le_antisymm
        · exact sup_le ((Submodule.span_singleton_le_iff_mem v W).mpr hvW)
            (Submodule.map_subtype_le W H₀)
        · intro x hxW
          have hmem : (⟨x, hxW⟩ : W) ∈ L₀ ⊔ H₀ := by
            rw [hCompl.codisjoint.eq_top]
            exact Submodule.mem_top
          rcases Submodule.mem_sup.mp hmem with ⟨⟨y, hyW⟩, hyL, ⟨z, hzW⟩, hzH, hyz⟩
          have hval : y + z = x := congrArg Subtype.val hyz
          rw [← hval]
          refine Submodule.add_mem_sup ?_ ⟨⟨z, hzW⟩, hzH, rfl⟩
          rcases Submodule.mem_span_singleton.mp hyL with ⟨c, hc⟩
          exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
      have hrkH : M.rk (B ⊔ H) = M.rk B := ih H (by omega)
      have hrkv : M.rk (B ⊔ Submodule.span K {v}) = M.rk B := hstep v
      have hsub := M.rk_submod (B ⊔ Submodule.span K {v}) (B ⊔ H)
      have hsup_eq : (B ⊔ Submodule.span K {v}) ⊔ (B ⊔ H) = B ⊔ W := by
        calc
          (B ⊔ Submodule.span K {v}) ⊔ (B ⊔ H)
              = (B ⊔ B) ⊔ (Submodule.span K {v} ⊔ H) := sup_sup_sup_comm B _ B H
          _ = B ⊔ W := by rw [sup_idem, hW_eq]
      have hinf_ge : M.rk B ≤ M.rk ((B ⊔ Submodule.span K {v}) ⊓ (B ⊔ H)) :=
        M.rk_mono (le_inf le_sup_left le_sup_left)
      have hle_BW : M.rk B ≤ M.rk (B ⊔ W) := M.rk_mono le_sup_left
      rw [hsup_eq] at hsub
      omega

private lemma exists_sup_span_isIndep_of_rk_lt_rank {M : QMatroid K V} {I : Submodule K V}
    (hI : M.IsIndep I) (hlt : M.rk I < M.rank) :
    ∃ v, v ∉ I ∧ M.IsIndep (I ⊔ Submodule.span K {v}) := by
  by_contra hAll
  push Not at hAll
  have hstep : ∀ v : V, M.rk (I ⊔ Submodule.span K {v}) = M.rk I := by
    intro v
    by_cases hvI : v ∈ I
    · have : I ⊔ Submodule.span K {v} = I :=
        sup_of_le_left ((Submodule.span_singleton_le_iff_mem v I).mpr hvI)
      rw [this]
    · have hnotInd := hAll v hvI
      have hlt' : M.rk (I ⊔ Submodule.span K {v}) <
          Module.finrank K ↥(I ⊔ Submodule.span K {v}) :=
        (M.isDep_iff_rk_lt _).mp hnotInd
      rw [Submodule.finrank_sup_span_singleton hvI, ← hI] at hlt'
      exact le_antisymm (by omega) (M.rk_mono le_sup_left)
  have htop := rk_sup_eq_of_forall_sup_span_eq M I hstep (Module.finrank K ↥(⊤ : Submodule K V))
    ⊤ le_rfl
  rw [sup_top_eq] at htop
  exact hlt.ne htop.symm

/-- A subspace `B ≤ V` is a basis of `M` if and only if `B` is inclusion-maximal among
independent subspaces of `M`. -/
theorem isBasis_iff_maximal_isIndep (M : QMatroid K V) (B : Submodule K V) :
    M.IsBasis B ↔ M.IsIndep B ∧ ∀ I, M.IsIndep I → B ≤ I → I = B := by
  refine ⟨fun ⟨hB, hrk⟩ ↦ ⟨hB, fun I hI hBI ↦ ?_⟩, fun ⟨hB, hmax⟩ ↦ ⟨hB, ?_⟩⟩
  · have hfin : Module.finrank K ↥B = Module.finrank K ↥I := by
      have hle : M.rk I ≤ M.rk B := hrk ▸ M.rk_le_rank I
      have hge := Submodule.finrank_mono hBI
      rw [isIndep_def] at hB hI
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hBI hfin).symm
  · refine le_antisymm (M.rk_le_rank B) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hvB, hBv⟩ := exists_sup_span_isIndep_of_rk_lt_rank hB hlt
    have heq := hmax (B ⊔ Submodule.span K {v}) hBv le_sup_left
    have hvmem : v ∈ B ⊔ Submodule.span K {v} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    rw [heq] at hvmem
    exact hvB hvmem

private lemma exists_isBasis_ge_aux (M : QMatroid K V) (n : ℕ) :
    ∀ {I : Submodule K V}, Module.finrank K V - Module.finrank K ↥I ≤ n →
      M.IsIndep I → ∃ B, M.IsBasis B ∧ I ≤ B := by
  induction n with
  | zero =>
    intro I hn hI
    have hfin : Module.finrank K ↥I = Module.finrank K V :=
      le_antisymm (Submodule.finrank_le I) (by omega)
    have htop : I = ⊤ := Submodule.eq_top_of_finrank_eq hfin
    subst htop
    exact ⟨⊤, ⟨hI, rfl⟩, le_rfl⟩
  | succ n ih =>
    intro I hn hI
    by_cases hrk : M.rk I = M.rank
    · exact ⟨I, ⟨hI, hrk⟩, le_rfl⟩
    · have hlt : M.rk I < M.rank := lt_of_le_of_ne (M.rk_le_rank I) hrk
      obtain ⟨v, hvI, hIv⟩ := exists_sup_span_isIndep_of_rk_lt_rank hI hlt
      have hfinIv : Module.finrank K ↥(I ⊔ Submodule.span K {v}) = Module.finrank K ↥I + 1 :=
        Submodule.finrank_sup_span_singleton hvI
      have hleV : Module.finrank K ↥(I ⊔ Submodule.span K {v}) ≤ Module.finrank K V :=
        Submodule.finrank_le _
      obtain ⟨B, hB, hIvB⟩ := ih (by omega) hIv
      exact ⟨B, hB, le_sup_left.trans hIvB⟩

/-- Every independent subspace extends to a basis of `M`. -/
theorem IsIndep.exists_isBasis_ge {M : QMatroid K V} {I : Submodule K V} (hI : M.IsIndep I) :
    ∃ B, M.IsBasis B ∧ I ≤ B :=
  exists_isBasis_ge_aux M (Module.finrank K V - Module.finrank K ↥I) le_rfl hI

/-- Every `q`-matroid possesses at least one basis. -/
theorem exists_isBasis (M : QMatroid K V) : ∃ B, M.IsBasis B := by
  obtain ⟨B, hB, _⟩ := M.isIndep_bot.exists_isBasis_ge
  exact ⟨B, hB⟩

end IndepCircuitsBases

/-! ### 2. Spanning Subspaces, Flats, Loop Space, and Cyclic Flats -/

section FlatsAndCyclic

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A subspace `A ≤ V` is *spanning* in `M` if `M.rk A = M.rank`. -/
def IsSpanning (M : QMatroid K V) (A : Submodule K V) : Prop :=
  M.rk A = M.rank

/-- Definitional unfolding of `QMatroid.IsSpanning`. -/
lemma isSpanning_def (M : QMatroid K V) (A : Submodule K V) :
    M.IsSpanning A ↔ M.rk A = M.rank := Iff.rfl

/-- Superspaces of spanning subspaces are spanning. -/
lemma IsSpanning.mono {M : QMatroid K V} {A B : Submodule K V} (hA : M.IsSpanning A)
    (hAB : A ≤ B) : M.IsSpanning B :=
  le_antisymm (M.rk_le_rank B) (hA ▸ M.rk_mono hAB)

/-- The ambient space `⊤` is spanning in every `q`-matroid. -/
lemma isSpanning_top (M : QMatroid K V) : M.IsSpanning ⊤ := rfl

/-- A subspace is a basis iff it is both independent and spanning. -/
lemma isBasis_iff_isIndep_and_isSpanning (M : QMatroid K V) (B : Submodule K V) :
    M.IsBasis B ↔ M.IsIndep B ∧ M.IsSpanning B := Iff.rfl

/-- A subspace `F ≤ V` is a *flat* of `M` if every strict superspace `Y > F` has strictly
larger rank `M.rk F < M.rk Y`. -/
def IsFlat (M : QMatroid K V) (F : Submodule K V) : Prop :=
  ∀ Y, F < Y → M.rk F < M.rk Y

/-- Definitional unfolding of `QMatroid.IsFlat`. -/
lemma isFlat_def (M : QMatroid K V) (F : Submodule K V) :
    M.IsFlat F ↔ ∀ Y, F < Y → M.rk F < M.rk Y := Iff.rfl

/-- The ambient space `⊤` is a flat in every `q`-matroid. -/
@[simp]
lemma isFlat_top (M : QMatroid K V) : M.IsFlat ⊤ :=
  fun _ hY ↦ (not_top_lt hY).elim

/-- The intersection `F₁ ⊓ F₂` of two flats of `M` is again a flat of `M`. -/
theorem IsFlat.inf {M : QMatroid K V} {F₁ F₂ : Submodule K V} (hF₁ : M.IsFlat F₁)
    (hF₂ : M.IsFlat F₂) : M.IsFlat (F₁ ⊓ F₂) := by
  intro Y hY
  have hnot_both : ¬ (Y ≤ F₁ ∧ Y ≤ F₂) := fun ⟨h1, h2⟩ ↦ not_le_of_gt hY (le_inf h1 h2)
  by_cases hY1 : Y ≤ F₁
  · have hY2 : ¬ Y ≤ F₂ := fun h2 ↦ hnot_both ⟨hY1, h2⟩
    have hlt2 : F₂ < F₂ ⊔ Y := lt_of_le_of_ne le_sup_left (fun h ↦ hY2 (h ▸ le_sup_right))
    have hrk2 : M.rk F₂ < M.rk (F₂ ⊔ Y) := hF₂ (F₂ ⊔ Y) hlt2
    have hsub := M.rk_submod F₂ Y
    have hinf_le : F₁ ⊓ F₂ ≤ F₂ ⊓ Y := le_inf inf_le_right hY.le
    have hrk_inf : M.rk (F₁ ⊓ F₂) ≤ M.rk (F₂ ⊓ Y) := M.rk_mono hinf_le
    omega
  · have hlt1 : F₁ < F₁ ⊔ Y := lt_of_le_of_ne le_sup_left (fun h ↦ hY1 (h ▸ le_sup_right))
    have hrk1 : M.rk F₁ < M.rk (F₁ ⊔ Y) := hF₁ (F₁ ⊔ Y) hlt1
    have hsub := M.rk_submod F₁ Y
    have hinf_le : F₁ ⊓ F₂ ≤ F₁ ⊓ Y := le_inf inf_le_left hY.le
    have hrk_inf : M.rk (F₁ ⊓ F₂) ≤ M.rk (F₁ ⊓ Y) := M.rk_mono hinf_le
    omega

/-- The *loop space* of `M`, defined as the supremum of all rank-zero subspaces. -/
def loopSpace (M : QMatroid K V) : Submodule K V :=
  sSup {A | M.rk A = 0}

/-- Definitional unfolding of `QMatroid.loopSpace`. -/
lemma loopSpace_def (M : QMatroid K V) : M.loopSpace = sSup {A | M.rk A = 0} := rfl

private lemma exists_max_rk_zero_aux (M : QMatroid K V) (n : ℕ) :
    ∀ {A : Submodule K V}, M.rk A = 0 → Module.finrank K V - Module.finrank K ↥A ≤ n →
      ∃ L, M.rk L = 0 ∧ ∀ B, M.rk B = 0 → B ≤ L := by
  induction n with
  | zero =>
    intro A hA hfin
    have htop : A = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le A) (by omega))
    subst htop
    exact ⟨⊤, hA, fun B _ ↦ le_top⟩
  | succ n ih =>
    intro A hA hfin
    by_cases hmax : ∀ B, M.rk B = 0 → B ≤ A
    · exact ⟨A, hA, hmax⟩
    · push Not at hmax
      obtain ⟨B, hB, hBA⟩ := hmax
      have hlt : A < A ⊔ B := lt_of_le_of_ne le_sup_left (fun h ↦ hBA (h ▸ le_sup_right))
      have hrkAB : M.rk (A ⊔ B) = 0 := by
        have hsub := M.rk_submod A B
        omega
      have hfinlt : Module.finrank K ↥A < Module.finrank K ↥(A ⊔ B) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hleV : Module.finrank K ↥(A ⊔ B) ≤ Module.finrank K V := Submodule.finrank_le _
      exact ih hrkAB (by omega)

/-- The loop space of `M` itself has rank `0`. -/
@[simp]
theorem rk_loopSpace (M : QMatroid K V) : M.rk M.loopSpace = 0 := by
  obtain ⟨L, hL, hmax⟩ := exists_max_rk_zero_aux M (Module.finrank K V) M.rk_bot (by simp)
  have hle1 : M.loopSpace ≤ L := sSup_le fun B hB ↦ hmax B hB
  have hle2 : L ≤ M.loopSpace := le_sSup hL
  rw [le_antisymm hle1 hle2]
  exact hL

/-- A subspace has rank `0` if and only if it is contained in `M.loopSpace`. -/
theorem le_loopSpace_iff_rk_eq_zero (M : QMatroid K V) (A : Submodule K V) :
    A ≤ M.loopSpace ↔ M.rk A = 0 := by
  refine ⟨fun h ↦ Nat.eq_zero_of_le_zero (M.rk_loopSpace ▸ M.rk_mono h), fun h ↦ le_sSup h⟩

/-- The loop space `M.loopSpace` is a flat of `M`. -/
lemma isFlat_loopSpace (M : QMatroid K V) : M.IsFlat M.loopSpace := by
  intro Y hY
  have hne : M.rk Y ≠ 0 := fun h0 ↦ not_le_of_gt hY ((M.le_loopSpace_iff_rk_eq_zero Y).mpr h0)
  rw [M.rk_loopSpace]
  exact Nat.pos_of_ne_zero hne

/-- The loop space of `rankOne L` is `L`. -/
@[simp]
lemma rankOne_loopSpace (L : Submodule K V) : (rankOne L).loopSpace = L := by
  apply le_antisymm
  · by_contra hnot
    have hrk := rankOne_rk_of_not_le L hnot
    rw [(rankOne L).rk_loopSpace] at hrk
    omega
  · exact ((rankOne L).le_loopSpace_iff_rk_eq_zero L).mpr (rankOne_rk_of_le L le_rfl)

/-- A subspace `A ≤ V` is *cyclic* in `M` if it is the join of all circuits contained in `A`. -/
def IsCyclic (M : QMatroid K V) (A : Submodule K V) : Prop :=
  sSup {C | M.IsCircuit C ∧ C ≤ A} = A

/-- Definitional unfolding of `QMatroid.IsCyclic`. -/
lemma isCyclic_def (M : QMatroid K V) (A : Submodule K V) :
    M.IsCyclic A ↔ sSup {C | M.IsCircuit C ∧ C ≤ A} = A := Iff.rfl

/-- The zero subspace `⊥` is cyclic in every `q`-matroid. -/
@[simp]
lemma isCyclic_bot (M : QMatroid K V) : M.IsCyclic ⊥ := by
  rw [isCyclic_def]
  apply le_antisymm
  · exact sSup_le fun C hC ↦ hC.2
  · exact bot_le

/-- A subspace `A` is cyclic iff every strict subspace `Y < A` fails to contain at least one
circuit contained in `A`. -/
theorem isCyclic_iff_forall_lt_exists_isCircuit (M : QMatroid K V) (A : Submodule K V) :
    M.IsCyclic A ↔ ∀ Y < A, ∃ C, M.IsCircuit C ∧ C ≤ A ∧ ¬ C ≤ Y := by
  let S : Set (Submodule K V) := {C | M.IsCircuit C ∧ C ≤ A}
  have hleA : sSup S ≤ A := sSup_le fun C hC ↦ hC.2
  refine ⟨fun hcyc Y hYA ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hAll
    push Not at hAll
    have hAY : A ≤ Y := hcyc ▸ sSup_le fun C hC ↦ hAll C hC.1 hC.2
    exact not_le_of_gt hYA hAY
  · apply le_antisymm hleA
    by_contra hnot
    obtain ⟨C, hC, hCA, hCnot⟩ := hall (sSup S) (lt_of_le_of_ne hleA (fun h ↦ hnot h.ge))
    exact hCnot (le_sSup ⟨hC, hCA⟩)

/-- A subspace `F ≤ V` is a *cyclic flat* of `M` if it is both a flat and cyclic. -/
def IsCyclicFlat (M : QMatroid K V) (F : Submodule K V) : Prop :=
  M.IsFlat F ∧ M.IsCyclic F

/-- Definitional unfolding of `QMatroid.IsCyclicFlat`. -/
lemma isCyclicFlat_def (M : QMatroid K V) (F : Submodule K V) :
    M.IsCyclicFlat F ↔ M.IsFlat F ∧ M.IsCyclic F := Iff.rfl

/-- The loop space `M.loopSpace` is always a cyclic flat of `M`. -/
theorem isCyclicFlat_loopSpace (M : QMatroid K V) : M.IsCyclicFlat M.loopSpace := by
  refine ⟨M.isFlat_loopSpace, (M.isCyclic_iff_forall_lt_exists_isCircuit M.loopSpace).mpr ?_⟩
  intro Y hY
  have hv_ex : ∃ v ∈ M.loopSpace, v ∉ Y := by
    by_contra hAll
    push Not at hAll
    exact not_le_of_gt hY (fun v hv ↦ hAll v hv)
  obtain ⟨v, hvL, hvY⟩ := hv_ex
  have hv0 : v ≠ 0 := fun h ↦ hvY (h ▸ Y.zero_mem)
  let L : Submodule K V := Submodule.span K {v}
  have hLLoop : L ≤ M.loopSpace := (Submodule.span_singleton_le_iff_mem v M.loopSpace).mpr hvL
  have hfinL : Module.finrank K ↥L = 1 := finrank_span_singleton hv0
  have hdepL : M.IsDep L := by
    rw [M.isDep_iff_rk_lt L, hfinL]
    have hrk0 : M.rk L = 0 := (M.le_loopSpace_iff_rk_eq_zero L).mp hLLoop
    omega
  obtain ⟨C, hC, hCL⟩ := hdepL.exists_isCircuit_le
  have hfinC : Module.finrank K ↥C = 1 :=
    le_antisymm (hfinL ▸ Submodule.finrank_mono hCL) (Submodule.one_le_finrank_iff.mpr hC.ne_bot)
  have hCeq : C = L := Submodule.eq_of_le_of_finrank_eq hCL (hfinC.trans hfinL.symm)
  refine ⟨C, hC, hCL.trans hLLoop, fun hCY ↦ hvY (hCY ?_)⟩
  rw [hCeq]
  exact Submodule.mem_span_singleton_self v

end FlatsAndCyclic

/-! ### 3. Nullity and the Fundamental Circuit Theorem -/

section NullityAndFundamentalCircuit

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The *nullity* `Module.finrank K ↥A - M.rk A` of a subspace `A ≤ V` in `M`. -/
noncomputable def nullity (M : QMatroid K V) (A : Submodule K V) : ℕ :=
  Module.finrank K ↥A - M.rk A

/-- Definitional unfolding of `QMatroid.nullity`. -/
lemma nullity_def (M : QMatroid K V) (A : Submodule K V) :
    M.nullity A = Module.finrank K ↥A - M.rk A := rfl

/-- Rank-nullity identity: `M.rk A + M.nullity A = Module.finrank K ↥A`. -/
lemma rk_add_nullity (M : QMatroid K V) (A : Submodule K V) :
    M.rk A + M.nullity A = Module.finrank K ↥A :=
  Nat.add_sub_of_le (M.rk_le_finrank A)

/-- The nullity function of a `q`-matroid is monotone with respect to subspace inclusion. -/
lemma nullity_mono (M : QMatroid K V) : Monotone M.nullity := by
  intro A B hAB
  have hgrow := M.rk_le_add_finrank_of_le hAB
  have hrkA := M.rk_le_finrank A
  have hrkB := M.rk_le_finrank B
  have hfin := Submodule.finrank_mono hAB
  rw [nullity_def, nullity_def]
  omega

/-- Supermodularity of nullity:
`M.nullity A + M.nullity B ≤ M.nullity (A ⊔ B) + M.nullity (A ⊓ B)`. -/
theorem nullity_supermod (M : QMatroid K V) (A B : Submodule K V) :
    M.nullity A + M.nullity B ≤ M.nullity (A ⊔ B) + M.nullity (A ⊓ B) := by
  have hA := M.rk_add_nullity A
  have hB := M.rk_add_nullity B
  have hsup := M.rk_add_nullity (A ⊔ B)
  have hinf := M.rk_add_nullity (A ⊓ B)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsub := M.rk_submod A B
  omega

/-- A subspace has nullity `0` if and only if it is independent. -/
lemma nullity_eq_zero_iff_isIndep (M : QMatroid K V) (A : Submodule K V) :
    M.nullity A = 0 ↔ M.IsIndep A := by
  have hrk := M.rk_le_finrank A
  rw [nullity_def, isIndep_def]
  omega

/-- A subspace has positive nullity if and only if it is dependent. -/
lemma nullity_pos_iff_isDep (M : QMatroid K V) (A : Submodule K V) :
    0 < M.nullity A ↔ M.IsDep A := by
  rw [Nat.pos_iff_ne_zero, ne_eq, M.nullity_eq_zero_iff_isIndep, isDep_def]

/-- Every circuit has nullity `1`. -/
lemma nullity_eq_one_of_isCircuit {M : QMatroid K V} {C : Submodule K V} (hC : M.IsCircuit C) :
    M.nullity C = 1 := by
  have hrk := hC.rk_eq_finrank_sub_one
  have hpos : 1 ≤ Module.finrank K ↥C := Submodule.one_le_finrank_iff.mpr hC.ne_bot
  rw [nullity_def]
  omega

/-- **Fundamental Circuit Theorem (existence and uniqueness)**: every subspace `S` of nullity `1`
contains a unique circuit of `M`. -/
theorem existsUnique_isCircuit_le_of_nullity_eq_one {M : QMatroid K V} {S : Submodule K V}
    (hS : M.nullity S = 1) : ∃! C, M.IsCircuit C ∧ C ≤ S := by
  have hdepS : M.IsDep S := (M.nullity_pos_iff_isDep S).mp (by omega)
  obtain ⟨C, hC, hCS⟩ := hdepS.exists_isCircuit_le
  refine ⟨C, ⟨hC, hCS⟩, fun C' ⟨hC', hC'S⟩ ↦ ?_⟩
  have hsup_le : C' ⊔ C ≤ S := sup_le hC'S hCS
  have hnull_sup : M.nullity (C' ⊔ C) ≤ 1 := hS ▸ M.nullity_mono hsup_le
  have hsuper := M.nullity_supermod C' C
  have hnC' : M.nullity C' = 1 := nullity_eq_one_of_isCircuit hC'
  have hnC : M.nullity C = 1 := nullity_eq_one_of_isCircuit hC
  have hdep_inf : M.IsDep (C' ⊓ C) := (M.nullity_pos_iff_isDep (C' ⊓ C)).mp (by omega)
  have hinf_eq_C' : C' ⊓ C = C' := by
    by_contra hne
    exact hdep_inf (hC'.2 (C' ⊓ C) (lt_of_le_of_ne inf_le_left hne))
  have hinf_eq_C : C' ⊓ C = C := by
    by_contra hne
    exact hdep_inf (hC.2 (C' ⊓ C) (lt_of_le_of_ne inf_le_right hne))
  exact hinf_eq_C'.symm.trans hinf_eq_C

/-- **Fundamental Circuit Theorem (subspace nullity formula)**: if `C` is the unique circuit
contained in a nullity-`1` subspace `S`, then for every subspace `T ≤ S`,
`M.nullity T = if C ≤ T then 1 else 0`. -/
theorem nullity_eq_ite_of_nullity_eq_one {M : QMatroid K V} {C S T : Submodule K V}
    [Decidable (C ≤ T)]
    (hC : M.IsCircuit C) (hCS : C ≤ S) (hS : M.nullity S = 1) (hTS : T ≤ S) :
    M.nullity T = if C ≤ T then 1 else 0 := by
  split_ifs with hCT
  · have hge : 1 ≤ M.nullity T := (nullity_eq_one_of_isCircuit hC) ▸ M.nullity_mono hCT
    have hle : M.nullity T ≤ 1 := hS ▸ M.nullity_mono hTS
    omega
  · by_contra hne
    have hdepT : M.IsDep T := (M.nullity_pos_iff_isDep T).mp (Nat.pos_of_ne_zero hne)
    obtain ⟨C', hC', hC'T⟩ := hdepT.exists_isCircuit_le
    obtain ⟨_, _, huniq⟩ := existsUnique_isCircuit_le_of_nullity_eq_one hS
    have hC'eq : C' = C :=
      (huniq C' ⟨hC', hC'T.trans hTS⟩).trans (huniq C ⟨hC, hCS⟩).symm
    exact hCT (hC'eq ▸ hC'T)

end NullityAndFundamentalCircuit

/-! ### 4. Submodular Induction and q-Matroid Union -/

section SubmodularPredicate

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Predicate characterizing normalized, monotone, submodular functions `Submodule K V → ℕ`. -/
def IsSubmodularRank (f : Submodule K V → ℕ) : Prop :=
  f ⊥ = 0 ∧ Monotone f ∧ ∀ A B, f (A ⊔ B) + f (A ⊓ B) ≤ f A + f B

/-- Definitional unfolding of `QMatroid.IsSubmodularRank`. -/
lemma isSubmodularRank_def (f : Submodule K V → ℕ) :
    IsSubmodularRank f ↔ f ⊥ = 0 ∧ Monotone f ∧ ∀ A B, f (A ⊔ B) + f (A ⊓ B) ≤ f A + f B :=
  Iff.rfl

/-- Pointwise addition preserves `IsSubmodularRank`. -/
lemma IsSubmodularRank.add {f g : Submodule K V → ℕ} (hf : IsSubmodularRank f)
    (hg : IsSubmodularRank g) : IsSubmodularRank (fun A ↦ f A + g A) := by
  refine ⟨by simp [hf.1, hg.1], fun A B hAB ↦ add_le_add (hf.2.1 hAB) (hg.2.1 hAB), fun A B ↦ ?_⟩
  dsimp only
  have h1 := hf.2.2 A B
  have h2 := hg.2.2 A B
  omega

private lemma ofSubmodular_set_nonempty (f : Submodule K V → ℕ) (A : Submodule K V) :
    { k : ℕ | ∃ B ≤ A, k = f B + Module.finrank K ↥A - Module.finrank K ↥B }.Nonempty :=
  ⟨f A + Module.finrank K ↥A - Module.finrank K ↥A, ⟨A, le_rfl, rfl⟩⟩

end SubmodularPredicate

section SubmodularAndUnion

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The rank function of any `q`-matroid satisfies `IsSubmodularRank`. -/
lemma isSubmodularRank_rk (M : QMatroid K V) : IsSubmodularRank M.rk :=
  ⟨M.rk_bot, M.rk_mono, M.rk_submod⟩

/-- Submodular induction: any normalized, monotone, submodular function `f : Submodule K V → ℕ`
induces a `q`-matroid with rank function
`rk A = min_{B ≤ A} (f B + Module.finrank K ↥A - Module.finrank K ↥B)`. -/
noncomputable def ofSubmodular (f : Submodule K V → ℕ) (hf : IsSubmodularRank f) :
    QMatroid K V where
  rk A := sInf { k : ℕ | ∃ B ≤ A, k = f B + Module.finrank K ↥A - Module.finrank K ↥B }
  rk_le_finrank A := by
    have hmem : Module.finrank K ↥A ∈
        { k : ℕ | ∃ B ≤ A, k = f B + Module.finrank K ↥A - Module.finrank K ↥B } :=
      ⟨⊥, bot_le, by simp [hf.1]⟩
    exact Nat.sInf_le hmem
  rk_mono A₁ A₂ hA := by
    dsimp only
    obtain ⟨B, hBA₂, hB⟩ := Nat.sInf_mem (ofSubmodular_set_nonempty f A₂)
    have hle : sInf { k : ℕ | ∃ B' ≤ A₁, k = f B' + Module.finrank K ↥A₁ - Module.finrank K ↥B' } ≤
        f (B ⊓ A₁) + Module.finrank K ↥A₁ - Module.finrank K ↥(B ⊓ A₁) :=
      Nat.sInf_le ⟨B ⊓ A₁, inf_le_right, rfl⟩
    have hfB : f (B ⊓ A₁) ≤ f B := hf.2.1 inf_le_left
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq B A₁
    have hsup : Module.finrank K ↥(B ⊔ A₁) ≤ Module.finrank K ↥A₂ :=
      Submodule.finrank_mono (sup_le hBA₂ hA)
    have hfin1 : Module.finrank K ↥(B ⊓ A₁) ≤ Module.finrank K ↥A₁ :=
      Submodule.finrank_mono inf_le_right
    have hfin2 : Module.finrank K ↥B ≤ Module.finrank K ↥A₂ := Submodule.finrank_mono hBA₂
    omega
  rk_submod A B := by
    obtain ⟨X, hXA, hX⟩ := Nat.sInf_mem (ofSubmodular_set_nonempty f A)
    obtain ⟨Y, hYB, hY⟩ := Nat.sInf_mem (ofSubmodular_set_nonempty f B)
    have hsup_le :
        sInf { k : ℕ | ∃ C ≤ A ⊔ B, k = f C + Module.finrank K ↥(A ⊔ B) - Module.finrank K ↥C } ≤
        f (X ⊔ Y) + Module.finrank K ↥(A ⊔ B) - Module.finrank K ↥(X ⊔ Y) :=
      Nat.sInf_le ⟨X ⊔ Y, sup_le_sup hXA hYB, rfl⟩
    have hinf_le :
        sInf { k : ℕ | ∃ C ≤ A ⊓ B, k = f C + Module.finrank K ↥(A ⊓ B) - Module.finrank K ↥C } ≤
        f (X ⊓ Y) + Module.finrank K ↥(A ⊓ B) - Module.finrank K ↥(X ⊓ Y) :=
      Nat.sInf_le ⟨X ⊓ Y, inf_le_inf hXA hYB, rfl⟩
    have hf_sub := hf.2.2 X Y
    have hmodAB := Submodule.finrank_sup_add_finrank_inf_eq A B
    have hmodXY := Submodule.finrank_sup_add_finrank_inf_eq X Y
    have hfinXA : Module.finrank K ↥X ≤ Module.finrank K ↥A := Submodule.finrank_mono hXA
    have hfinYB : Module.finrank K ↥Y ≤ Module.finrank K ↥B := Submodule.finrank_mono hYB
    have hfinSup : Module.finrank K ↥(X ⊔ Y) ≤ Module.finrank K ↥(A ⊔ B) :=
      Submodule.finrank_mono (sup_le_sup hXA hYB)
    have hfinInf : Module.finrank K ↥(X ⊓ Y) ≤ Module.finrank K ↥(A ⊓ B) :=
      Submodule.finrank_mono (inf_le_inf hXA hYB)
    omega

/-- Rank formula for `ofSubmodular f hf`. -/
theorem ofSubmodular_rk_eq (f : Submodule K V → ℕ) (hf : IsSubmodularRank f)
    (A : Submodule K V) :
    (ofSubmodular f hf).rk A =
      sInf { k : ℕ | ∃ B ≤ A, k = f B + Module.finrank K ↥A - Module.finrank K ↥B } := rfl

/-- Upper-bound witness inequality for `ofSubmodular f hf`: for every `B ≤ A`,
`(ofSubmodular f hf).rk A ≤ f B + Module.finrank K ↥A - Module.finrank K ↥B`. -/
theorem ofSubmodular_rk_le (f : Submodule K V → ℕ) (hf : IsSubmodularRank f)
    {A B : Submodule K V} (hBA : B ≤ A) :
    (ofSubmodular f hf).rk A ≤ f B + Module.finrank K ↥A - Module.finrank K ↥B :=
  Nat.sInf_le ⟨B, hBA, rfl⟩

/-- Independence criterion for `ofSubmodular f hf`: a subspace `A` is independent in
`ofSubmodular f hf` if and only if `Module.finrank K ↥B ≤ f B` for every `B ≤ A`. -/
theorem ofSubmodular_isIndep_iff (f : Submodule K V → ℕ) (hf : IsSubmodularRank f)
    (A : Submodule K V) :
    (ofSubmodular f hf).IsIndep A ↔ ∀ B ≤ A, Module.finrank K ↥B ≤ f B := by
  refine ⟨fun hA B hBA ↦ ?_, fun hall ↦ ?_⟩
  · have hle := ofSubmodular_rk_le f hf hBA
    have hfin := Submodule.finrank_mono hBA
    rw [isIndep_def] at hA
    omega
  · obtain ⟨B, hBA, hB⟩ := Nat.sInf_mem (ofSubmodular_set_nonempty f A)
    have hfinB := hall B hBA
    have hfinBA := Submodule.finrank_mono hBA
    have hge : Module.finrank K ↥A ≤ (ofSubmodular f hf).rk A := by
      rw [ofSubmodular_rk_eq, hB]
      omega
    exact ((ofSubmodular f hf).isIndep_iff A).mpr hge

private lemma exists_isIndep_le_with_rk_eq_aux (M : QMatroid K V) (n : ℕ) :
    ∀ {A : Submodule K V}, Module.finrank K ↥A - M.rk A ≤ n →
      ∃ I ≤ A, M.IsIndep I ∧ M.rk I = M.rk A := by
  induction n with
  | zero =>
    intro A hn
    have hrk := M.rk_le_finrank A
    refine ⟨A, le_rfl, ?_, rfl⟩
    rw [isIndep_def]
    omega
  | succ n ih =>
    intro A hn
    by_cases hInd : M.IsIndep A
    · exact ⟨A, le_rfl, hInd, rfl⟩
    · have hdepA : M.IsDep A := hInd
      obtain ⟨C, hC, hCA⟩ := hdepA.exists_isCircuit_le
      obtain ⟨v, hvC, hv0⟩ := (Submodule.ne_bot_iff C).mp hC.ne_bot
      have hvA : v ∈ A := hCA hvC
      let L₀ : Submodule K A := Submodule.span K {(⟨v, hvA⟩ : A)}
      obtain ⟨H₀, hCompl⟩ := Submodule.exists_isCompl L₀
      let H : Submodule K V := H₀.map A.subtype
      have hHA : H ≤ A := Submodule.map_subtype_le A H₀
      have hfinL₀ : Module.finrank K ↥L₀ = 1 :=
        finrank_span_singleton (fun h ↦ hv0 (congrArg Subtype.val h))
      have hfinSum : Module.finrank K ↥L₀ + Module.finrank K ↥H₀ = Module.finrank K ↥A :=
        Submodule.finrank_add_eq_of_isCompl hCompl
      have hfinH : Module.finrank K ↥H = Module.finrank K ↥H₀ :=
        Submodule.finrank_map_subtype_eq A H₀
      have hv_not_H : v ∉ H := by
        rintro ⟨⟨z, hzA⟩, hzH, hzv⟩
        have hmemL : (⟨v, hvA⟩ : A) ∈ L₀ := Submodule.mem_span_singleton_self _
        have hzv' : (⟨z, hzA⟩ : A) = ⟨v, hvA⟩ := Subtype.ext hzv
        have hmemH : (⟨v, hvA⟩ : A) ∈ H₀ := hzv' ▸ hzH
        have hbot : (⟨v, hvA⟩ : A) ∈ (⊥ : Submodule K A) :=
          hCompl.disjoint.le_bot ⟨hmemL, hmemH⟩
        exact hv0 (congrArg Subtype.val ((Submodule.mem_bot K).mp hbot))
      have hCH_lt : C ⊓ H < C :=
        lt_of_le_of_ne inf_le_left (fun h ↦ hv_not_H (h ▸ hvC).2)
      have hCH_ind : M.IsIndep (C ⊓ H) := hC.2 (C ⊓ H) hCH_lt
      have hCH_sup : (C ⊓ H) ⊔ Submodule.span K {v} = C := by
        apply le_antisymm
        · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem v C).mpr hvC)
        · intro x hxC
          have hxA : x ∈ A := hCA hxC
          have hmem : (⟨x, hxA⟩ : A) ∈ L₀ ⊔ H₀ := by
            rw [hCompl.codisjoint.eq_top]
            exact Submodule.mem_top
          rcases Submodule.mem_sup.mp hmem with ⟨⟨y, hyA⟩, hyL, ⟨z, hzA⟩, hzH, hyz⟩
          have hval : y + z = x := congrArg Subtype.val hyz
          rcases Submodule.mem_span_singleton.mp hyL with ⟨c, hc⟩
          have hy_eq : c • v = y := congrArg Subtype.val hc
          have hyC : y ∈ C := hy_eq ▸ C.smul_mem c hvC
          have hzC : z ∈ C := by
            have : z = x - y := eq_sub_of_add_eq' hval
            rw [this]
            exact C.sub_mem hxC hyC
          have hzH' : z ∈ H := ⟨⟨z, hzA⟩, hzH, rfl⟩
          rw [← hval, add_comm]
          exact Submodule.add_mem_sup ⟨hzC, hzH'⟩ (Submodule.mem_span_singleton.mpr ⟨c, hy_eq⟩)
      have hv_not_CH : v ∉ C ⊓ H := fun h ↦ hv_not_H h.2
      have hfinC : Module.finrank K ↥C = Module.finrank K ↥(C ⊓ H) + 1 := by
        calc
          Module.finrank K ↥C = Module.finrank K ↥((C ⊓ H) ⊔ Submodule.span K {v}) := by
            rw [hCH_sup]
          _ = Module.finrank K ↥(C ⊓ H) + 1 :=
            Submodule.finrank_sup_span_singleton hv_not_CH
      have hrkCH_eq_C : M.rk (C ⊓ H) = M.rk C := by
        have hrkC := hC.rk_eq_finrank_sub_one
        rw [isIndep_def] at hCH_ind
        omega
      have hA_eq : A = H ⊔ Submodule.span K {v} := by
        apply le_antisymm
        · intro x hxA
          have hmem : (⟨x, hxA⟩ : A) ∈ L₀ ⊔ H₀ := by
            rw [hCompl.codisjoint.eq_top]
            exact Submodule.mem_top
          rcases Submodule.mem_sup.mp hmem with ⟨⟨y, hyA⟩, hyL, ⟨z, hzA⟩, hzH, hyz⟩
          have hval : y + z = x := congrArg Subtype.val hyz
          rcases Submodule.mem_span_singleton.mp hyL with ⟨c, hc⟩
          rw [← hval, add_comm]
          exact Submodule.add_mem_sup ⟨⟨z, hzA⟩, hzH, rfl⟩
            (Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩)
        · exact sup_le hHA ((Submodule.span_singleton_le_iff_mem v A).mpr hvA)
      have hCH_sup_H : C ⊔ H = A := by
        apply le_antisymm (sup_le hCA hHA)
        rw [hA_eq]
        exact sup_le le_sup_right
          (((Submodule.span_singleton_le_iff_mem v C).mpr hvC).trans le_sup_left)
      have hrkH_eq_A : M.rk H = M.rk A := by
        have hsub := M.rk_submod C H
        have hmono := M.rk_mono hHA
        rw [hCH_sup_H, hrkCH_eq_C] at hsub
        omega
      obtain ⟨I, hIH, hIInd, hIrk⟩ := ih (A := H) (by omega)
      exact ⟨I, hIH.trans hHA, hIInd, hIrk.trans hrkH_eq_A⟩

/-- Two `q`-matroids with the exact same independent subspaces are equal. -/
theorem eq_of_isIndep_iff {M N : QMatroid K V} (h : ∀ A, M.IsIndep A ↔ N.IsIndep A) :
    M = N := by
  ext A
  apply le_antisymm
  · obtain ⟨I, hIA, hIM, hIrk⟩ :=
      exists_isIndep_le_with_rk_eq_aux M (Module.finrank K ↥A) (Nat.sub_le _ _)
    have hIN : N.IsIndep I := (h I).mp hIM
    calc
      M.rk A = M.rk I := hIrk.symm
      _ = Module.finrank K ↥I := hIM
      _ = N.rk I := hIN.symm
      _ ≤ N.rk A := N.rk_mono hIA
  · obtain ⟨I, hIA, hIN, hIrk⟩ :=
      exists_isIndep_le_with_rk_eq_aux N (Module.finrank K ↥A) (Nat.sub_le _ _)
    have hIM : M.IsIndep I := (h I).mpr hIN
    calc
      N.rk A = N.rk I := hIrk.symm
      _ = Module.finrank K ↥I := hIN
      _ = M.rk I := hIM.symm
      _ ≤ M.rk A := M.rk_mono hIA

/-- Binary union `M ⊔ N` of two `q`-matroids, induced by `A ↦ M.rk A + N.rk A`. -/
noncomputable instance instMax : Max (QMatroid K V) where
  max M N := ofSubmodular (fun A ↦ M.rk A + N.rk A)
    (M.isSubmodularRank_rk.add N.isSubmodularRank_rk)

/-- Definitional unfolding of `M ⊔ N` on `QMatroid K V`. -/
lemma sup_def (M N : QMatroid K V) :
    M ⊔ N = ofSubmodular (fun A ↦ M.rk A + N.rk A)
      (M.isSubmodularRank_rk.add N.isSubmodularRank_rk) := rfl

/-- Independence characterization of the binary `q`-matroid union `M ⊔ N`. -/
theorem sup_isIndep_iff (M N : QMatroid K V) (A : Submodule K V) :
    (M ⊔ N).IsIndep A ↔ ∀ B ≤ A, Module.finrank K ↥B ≤ M.rk B + N.rk B :=
  ofSubmodular_isIndep_iff _ _ A

/-- Commutativity of `q`-matroid union: `M ⊔ N = N ⊔ M`. -/
theorem sup_comm (M N : QMatroid K V) : M ⊔ N = N ⊔ M := by
  apply eq_of_isIndep_iff
  intro A
  rw [sup_isIndep_iff, sup_isIndep_iff]
  simp_rw [Nat.add_comm]

/-- Associativity of `q`-matroid union: `(M₁ ⊔ M₂) ⊔ M₃ = M₁ ⊔ (M₂ ⊔ M₃)`. -/
theorem sup_assoc (M₁ M₂ M₃ : QMatroid K V) : (M₁ ⊔ M₂) ⊔ M₃ = M₁ ⊔ (M₂ ⊔ M₃) := by
  have h123 : IsSubmodularRank (fun A ↦ M₁.rk A + M₂.rk A + M₃.rk A) :=
    (M₁.isSubmodularRank_rk.add M₂.isSubmodularRank_rk).add M₃.isSubmodularRank_rk
  let M123 := ofSubmodular (fun A ↦ M₁.rk A + M₂.rk A + M₃.rk A) h123
  have hleft : (M₁ ⊔ M₂) ⊔ M₃ = M123 := by
    ext A
    apply le_antisymm
    · obtain ⟨B, hBA, hB⟩ := Nat.sInf_mem
        (ofSubmodular_set_nonempty (fun X ↦ M₁.rk X + M₂.rk X + M₃.rk X) A)
      have h12B : (M₁ ⊔ M₂).rk B ≤ M₁.rk B + M₂.rk B := by
        rw [sup_def]
        simpa using ofSubmodular_rk_le (fun X ↦ M₁.rk X + M₂.rk X)
          (M₁.isSubmodularRank_rk.add M₂.isSubmodularRank_rk) (le_rfl : B ≤ B)
      have hstep : ((M₁ ⊔ M₂) ⊔ M₃).rk A ≤
          (M₁ ⊔ M₂).rk B + M₃.rk B + Module.finrank K ↥A - Module.finrank K ↥B :=
        ofSubmodular_rk_le (fun X ↦ (M₁ ⊔ M₂).rk X + M₃.rk X)
          ((M₁ ⊔ M₂).isSubmodularRank_rk.add M₃.isSubmodularRank_rk) hBA
      have hM123 : M123.rk A =
          M₁.rk B + M₂.rk B + M₃.rk B + Module.finrank K ↥A - Module.finrank K ↥B := hB
      omega
    · obtain ⟨B, hBA, hB⟩ := Nat.sInf_mem
        (ofSubmodular_set_nonempty (fun X ↦ (M₁ ⊔ M₂).rk X + M₃.rk X) A)
      obtain ⟨C, hCB, hC⟩ := Nat.sInf_mem
        (ofSubmodular_set_nonempty (fun X ↦ M₁.rk X + M₂.rk X) B)
      have hCA : C ≤ A := hCB.trans hBA
      have hstep : M123.rk A ≤
          M₁.rk C + M₂.rk C + M₃.rk C + Module.finrank K ↥A - Module.finrank K ↥C :=
        ofSubmodular_rk_le (fun X ↦ M₁.rk X + M₂.rk X + M₃.rk X) h123 hCA
      have hrk3 : M₃.rk C ≤ M₃.rk B := M₃.rk_mono hCB
      have hfinCB : Module.finrank K ↥C ≤ Module.finrank K ↥B := Submodule.finrank_mono hCB
      have hfinBA : Module.finrank K ↥B ≤ Module.finrank K ↥A := Submodule.finrank_mono hBA
      have hleft_eq : ((M₁ ⊔ M₂) ⊔ M₃).rk A =
          (M₁ ⊔ M₂).rk B + M₃.rk B + Module.finrank K ↥A - Module.finrank K ↥B := hB
      have h12_eq : (M₁ ⊔ M₂).rk B =
          M₁.rk C + M₂.rk C + Module.finrank K ↥B - Module.finrank K ↥C := hC
      omega
  have hright : M₁ ⊔ (M₂ ⊔ M₃) = M123 := by
    rw [sup_comm]
    ext A
    apply le_antisymm
    · obtain ⟨B, hBA, hB⟩ := Nat.sInf_mem
        (ofSubmodular_set_nonempty (fun X ↦ M₁.rk X + M₂.rk X + M₃.rk X) A)
      have h23B : (M₂ ⊔ M₃).rk B ≤ M₂.rk B + M₃.rk B := by
        rw [sup_def]
        simpa using ofSubmodular_rk_le (fun X ↦ M₂.rk X + M₃.rk X)
          (M₂.isSubmodularRank_rk.add M₃.isSubmodularRank_rk) (le_rfl : B ≤ B)
      have hstep : ((M₂ ⊔ M₃) ⊔ M₁).rk A ≤
          (M₂ ⊔ M₃).rk B + M₁.rk B + Module.finrank K ↥A - Module.finrank K ↥B :=
        ofSubmodular_rk_le (fun X ↦ (M₂ ⊔ M₃).rk X + M₁.rk X)
          ((M₂ ⊔ M₃).isSubmodularRank_rk.add M₁.isSubmodularRank_rk) hBA
      have hM123 : M123.rk A =
          M₁.rk B + M₂.rk B + M₃.rk B + Module.finrank K ↥A - Module.finrank K ↥B := hB
      omega
    · obtain ⟨B, hBA, hB⟩ := Nat.sInf_mem
        (ofSubmodular_set_nonempty (fun X ↦ (M₂ ⊔ M₃).rk X + M₁.rk X) A)
      obtain ⟨C, hCB, hC⟩ := Nat.sInf_mem
        (ofSubmodular_set_nonempty (fun X ↦ M₂.rk X + M₃.rk X) B)
      have hCA : C ≤ A := hCB.trans hBA
      have hstep : M123.rk A ≤
          M₁.rk C + M₂.rk C + M₃.rk C + Module.finrank K ↥A - Module.finrank K ↥C :=
        ofSubmodular_rk_le (fun X ↦ M₁.rk X + M₂.rk X + M₃.rk X) h123 hCA
      have hrk1 : M₁.rk C ≤ M₁.rk B := M₁.rk_mono hCB
      have hfinCB : Module.finrank K ↥C ≤ Module.finrank K ↥B := Submodule.finrank_mono hCB
      have hfinBA : Module.finrank K ↥B ≤ Module.finrank K ↥A := Submodule.finrank_mono hBA
      have hright_eq : ((M₂ ⊔ M₃) ⊔ M₁).rk A =
          (M₂ ⊔ M₃).rk B + M₁.rk B + Module.finrank K ↥A - Module.finrank K ↥B := hB
      have h23_eq : (M₂ ⊔ M₃).rk B =
          M₂.rk C + M₃.rk C + Module.finrank K ↥B - Module.finrank K ↥C := hC
      omega
  exact hleft.trans hright.symm

/-- Finite sums of `q`-matroid rank functions satisfy `IsSubmodularRank`. -/
lemma isSubmodularRank_finset_sum {ι : Type*} (s : Finset ι)
    (M : ι → QMatroid K V) : IsSubmodularRank (fun A ↦ ∑ i ∈ s, (M i).rk A) := by
  refine ⟨by simp, fun A B hAB ↦ Finset.sum_le_sum fun i _ ↦ (M i).rk_mono hAB, fun A B ↦ ?_⟩
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (M i).rk_submod A B

/-- Finite-set union `finsetSup s M` of a family of `q`-matroids `(M i)_{i ∈ s}`, induced by
the submodular sum `A ↦ ∑ i ∈ s, (M i).rk A`. -/
noncomputable def finsetSup {ι : Type*} (s : Finset ι) (M : ι → QMatroid K V) : QMatroid K V :=
  ofSubmodular (fun A ↦ ∑ i ∈ s, (M i).rk A) (isSubmodularRank_finset_sum s M)

/-- Definitional unfolding of `QMatroid.finsetSup`. -/
lemma finsetSup_def {ι : Type*} (s : Finset ι) (M : ι → QMatroid K V) :
    finsetSup s M = ofSubmodular (fun A ↦ ∑ i ∈ s, (M i).rk A)
      (isSubmodularRank_finset_sum s M) := rfl

/-- The union over the empty `Finset` is the loopy `q`-matroid `loopy K V` (rank `0`). -/
@[simp]
theorem finsetSup_empty {ι : Type*} (M : ι → QMatroid K V) :
    finsetSup (∅ : Finset ι) M = loopy K V := by
  ext A
  apply le_antisymm
  · have h := ofSubmodular_rk_le (fun X ↦ ∑ i ∈ (∅ : Finset ι), (M i).rk X)
      (isSubmodularRank_finset_sum ∅ M) (le_rfl : A ≤ A)
    simpa [finsetSup_def] using h
  · simp

/-- Insertion step for `finsetSup`: `finsetSup (insert a s) M = M a ⊔ finsetSup s M` whenever
`a ∉ s`. -/
theorem finsetSup_insert {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι) (ha : a ∉ s)
    (M : ι → QMatroid K V) : finsetSup (insert a s) M = M a ⊔ finsetSup s M := by
  ext A
  apply le_antisymm
  · obtain ⟨B, hBA, hB⟩ := Nat.sInf_mem
      (ofSubmodular_set_nonempty (fun X ↦ (M a).rk X + (finsetSup s M).rk X) A)
    obtain ⟨C, hCB, hC⟩ := Nat.sInf_mem
      (ofSubmodular_set_nonempty (fun X ↦ ∑ i ∈ s, (M i).rk X) B)
    have hCA : C ≤ A := hCB.trans hBA
    have hstep : (finsetSup (insert a s) M).rk A ≤
        (∑ i ∈ insert a s, (M i).rk C) + Module.finrank K ↥A - Module.finrank K ↥C :=
      ofSubmodular_rk_le (fun X ↦ ∑ i ∈ insert a s, (M i).rk X)
        (isSubmodularRank_finset_sum (insert a s) M) hCA
    simp only [Finset.sum_insert ha] at hstep
    have hrka : (M a).rk C ≤ (M a).rk B := (M a).rk_mono hCB
    have hfinCB : Module.finrank K ↥C ≤ Module.finrank K ↥B := Submodule.finrank_mono hCB
    have hfinBA : Module.finrank K ↥B ≤ Module.finrank K ↥A := Submodule.finrank_mono hBA
    have hright_eq : (M a ⊔ finsetSup s M).rk A =
        (M a).rk B + (finsetSup s M).rk B + Module.finrank K ↥A - Module.finrank K ↥B := hB
    have hs_eq : (finsetSup s M).rk B =
        (∑ i ∈ s, (M i).rk C) + Module.finrank K ↥B - Module.finrank K ↥C := hC
    omega
  · obtain ⟨B, hBA, hB⟩ := Nat.sInf_mem
      (ofSubmodular_set_nonempty (fun X ↦ ∑ i ∈ insert a s, (M i).rk X) A)
    have hsB : (finsetSup s M).rk B ≤ ∑ i ∈ s, (M i).rk B := by
      simpa [finsetSup_def] using ofSubmodular_rk_le (fun X ↦ ∑ i ∈ s, (M i).rk X)
        (isSubmodularRank_finset_sum s M) (le_rfl : B ≤ B)
    have hstep : (M a ⊔ finsetSup s M).rk A ≤
        (M a).rk B + (finsetSup s M).rk B + Module.finrank K ↥A - Module.finrank K ↥B :=
      ofSubmodular_rk_le (fun X ↦ (M a).rk X + (finsetSup s M).rk X)
        ((M a).isSubmodularRank_rk.add (finsetSup s M).isSubmodularRank_rk) hBA
    have hleft_eq : (finsetSup (insert a s) M).rk A =
        (∑ i ∈ insert a s, (M i).rk B) + Module.finrank K ↥A - Module.finrank K ↥B := hB
    rw [Finset.sum_insert ha] at hleft_eq
    omega

/-- Independence characterization of `finsetSup s M`: a subspace `A` is independent in
`finsetSup s M` if and only if `Module.finrank K ↥B ≤ ∑ i ∈ s, (M i).rk B` for every `B ≤ A`. -/
theorem finsetSup_isIndep_iff {ι : Type*} (s : Finset ι) (M : ι → QMatroid K V)
    (A : Submodule K V) :
    (finsetSup s M).IsIndep A ↔ ∀ B ≤ A, Module.finrank K ↥B ≤ ∑ i ∈ s, (M i).rk B :=
  ofSubmodular_isIndep_iff _ _ A

end SubmodularAndUnion

end QMatroid

end Matroid
