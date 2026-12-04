/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Atoms

import Mathlib.Data.Fintype.EquivFin

/-!
# Cantor–Bendixson and Morley Rank on Boolean Algebras

Point-free inductive Cantor–Bendixson / Morley rank and Morley degree on arbitrary Boolean
algebras, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
recursive splitting rank lower bounds `BooleanAlgebra.MorleyRankGe`, exact Morley rank
`BooleanAlgebra.HasMorleyRank`, exact Morley degree `BooleanAlgebra.HasMorleyDegree`, order
isomorphism invariance, upward monotonicity, downward rank persistence, the ultrametric binary and
finite-supremum join laws, uniqueness and maximum join formulas for exact Morley rank, existence
and uniqueness of Morley degree for ranked elements, rank `(0, 1)` of atoms, and concrete
`[Nontrivial]` rank and degree witnesses on `Set (Fin 2)` and `Set ℕ`.

## Main definitions

* `BooleanAlgebra.MorleyRankGe`: inductive Morley rank lower bound `RM(x) ≥ n` on a Boolean algebra.
* `BooleanAlgebra.HasMorleyRank`: exact Morley rank `RM(x) = n`, defined as
  `MorleyRankGe n x ∧ ¬ MorleyRankGe (n + 1) x`.
* `BooleanAlgebra.HasMorleyDegree`: exact Morley rank `n` and Morley degree `d ≥ 1`, witnessed by a
  maximal finite size of pairwise disjoint rank-`≥ n` tuples below `x`.

## Main results

* **Order-isomorphism invariance**: `OrderIso.morleyRankGe_iff`, `OrderIso.hasMorleyRank_iff`,
  `OrderIso.hasMorleyDegree_iff`.
* **Monotonicity, persistence, and ultrametric join laws**: `BooleanAlgebra.MorleyRankGe.mono`,
  `BooleanAlgebra.MorleyRankGe.of_succ`, `BooleanAlgebra.MorleyRankGe.anti_left`,
  `BooleanAlgebra.not_morleyRankGe_bot`, `BooleanAlgebra.not_hasMorleyRank_bot`,
  `BooleanAlgebra.morleyRankGe_sup_iff`, `BooleanAlgebra.morleyRankGe_finset_sup_iff`,
  `BooleanAlgebra.HasMorleyRank.unique`, `BooleanAlgebra.HasMorleyRank.sup_max`,
  `BooleanAlgebra.HasMorleyRank.sup_self`.
* **Morley degree, atoms, and witnesses**: `BooleanAlgebra.HasMorleyDegree.hasMorleyRank`,
  `BooleanAlgebra.hasMorleyRank_iff_existsUnique_hasMorleyDegree`,
  `BooleanAlgebra.HasMorleyDegree.unique`, `BooleanAlgebra.HasMorleyDegree.unique_pair`,
  `BooleanAlgebra.HasMorleyRank.exists_hasMorleyDegree`, `IsAtom.hasMorleyDegree_zero_one`,
  `IsAtom.hasMorleyRank_zero`, `BooleanAlgebra.hasMorleyDegree_univ_fin_two`,
  `BooleanAlgebra.hasMorleyRank_univ_fin_two`, `BooleanAlgebra.morleyRankGe_one_univ_nat`,
  `BooleanAlgebra.not_hasMorleyRank_zero_univ_nat`.

## References

* M. Morley, *Categoricity in power*, Trans. Amer. Math. Soc. **114** (1965), 514–538,
  `doi:10.1090/s0002-9947-1965-0175782-0`.
* J. T. Baldwin and A. H. Lachlan, *On strongly minimal sets*, J. Symbolic Logic **36** (1971),
  79–96, `doi:10.2307/2271517`.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, vol. 217, Springer,
  New York, 2002, `doi:10.1007/b98860`.
* K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, vol. 40, Cambridge
  University Press, Cambridge, 2012, `doi:10.1017/cbo9781139015417`.
* B. Poizat, *A Course in Model Theory*, Springer, New York, 2000,
  `doi:10.1007/978-1-4419-8622-1`.
* A. Pillay, *Geometric Stability Theory*, Oxford Logic Guides, vol. 32, Oxford University Press,
  Oxford, 1996, `doi:10.1093/oso/9780198534372.001.0001`.
-/

public section

universe u u₁ u₂

open Function

/-! ### 1. Inductive Morley Rank and Morley Degree on Boolean Algebras -/

namespace BooleanAlgebra

section Defs

variable {B : Type u} [BooleanAlgebra B]

/-- The inductive Cantor–Bendixson / Morley rank lower bound `RM(x) ≥ n` on a Boolean algebra `B`:
`MorleyRankGe 0 x` holds iff `x ≠ ⊥`, and `MorleyRankGe (n + 1) x` holds iff for every `m : ℕ`
there exists a pairwise disjoint `m`-tuple `y : Fin m → B` below `x` with `MorleyRankGe n (y i)`
for all `i : Fin m`. -/
@[expose]
def MorleyRankGe : ℕ → B → Prop
  | 0, x => x ≠ ⊥
  | n + 1, x =>
    ∀ m : ℕ, ∃ y : Fin m → B,
      Pairwise (Disjoint on y) ∧ ∀ i : Fin m, y i ≤ x ∧ MorleyRankGe n (y i)

/-- Definitional base-case equality for `BooleanAlgebra.MorleyRankGe` at `0`. -/
theorem morleyRankGe_zero_def (x : B) : MorleyRankGe 0 x = (x ≠ ⊥) := rfl

/-- Definitional successor-step equality for `BooleanAlgebra.MorleyRankGe` at `n + 1`. -/
theorem morleyRankGe_succ_def (n : ℕ) (x : B) :
    MorleyRankGe (n + 1) x =
      ∀ m : ℕ, ∃ y : Fin m → B,
        Pairwise (Disjoint on y) ∧ ∀ i : Fin m, y i ≤ x ∧ MorleyRankGe n (y i) := rfl

/-- Base-case characterization of `BooleanAlgebra.MorleyRankGe` at rank `0`: `MorleyRankGe 0 x`
holds if and only if `x ≠ ⊥`. -/
@[simp, grind =]
theorem morleyRankGe_zero_iff {x : B} : MorleyRankGe 0 x ↔ x ≠ ⊥ := Iff.rfl

/-- Successor-step characterization of `BooleanAlgebra.MorleyRankGe` at rank `n + 1`. -/
@[grind =]
theorem morleyRankGe_succ_iff {n : ℕ} {x : B} :
    MorleyRankGe (n + 1) x ↔
      ∀ m : ℕ, ∃ y : Fin m → B,
        Pairwise (Disjoint on y) ∧ ∀ i : Fin m, y i ≤ x ∧ MorleyRankGe n (y i) := Iff.rfl

/-- An element `x : B` has exact Morley rank `n : ℕ` (`RM(x) = n`) if `MorleyRankGe n x` holds and
`MorleyRankGe (n + 1) x` fails. -/
@[expose]
def HasMorleyRank (x : B) (n : ℕ) : Prop :=
  MorleyRankGe n x ∧ ¬ MorleyRankGe (n + 1) x

/-- Definitional equality for `BooleanAlgebra.HasMorleyRank`. -/
theorem hasMorleyRank_def (x : B) (n : ℕ) :
    HasMorleyRank x n = (MorleyRankGe n x ∧ ¬ MorleyRankGe (n + 1) x) := rfl

/-- Unfolding characterization of `BooleanAlgebra.HasMorleyRank`. -/
@[grind =]
theorem hasMorleyRank_iff {x : B} {n : ℕ} :
    HasMorleyRank x n ↔ MorleyRankGe n x ∧ ¬ MorleyRankGe (n + 1) x := Iff.rfl

/-- Lower-bound projection from `HasMorleyRank x n`. -/
theorem HasMorleyRank.morleyRankGe {x : B} {n : ℕ} (h : HasMorleyRank x n) :
    MorleyRankGe n x := h.1

/-- Upper-bound projection from `HasMorleyRank x n`. -/
theorem HasMorleyRank.not_morleyRankGe_succ {x : B} {n : ℕ} (h : HasMorleyRank x n) :
    ¬ MorleyRankGe (n + 1) x := h.2

/-- An element `x : B` has Morley rank `n` and Morley degree `d` (`(RM(x), DM(x)) = (n, d)`) if
`1 ≤ d`, there exists a pairwise disjoint `d`-tuple below `x` of Morley rank at least `n`, and
there does not exist a pairwise disjoint `(d + 1)`-tuple below `x` of Morley rank at least `n`. -/
@[expose]
def HasMorleyDegree (x : B) (n d : ℕ) : Prop :=
  1 ≤ d ∧
    (∃ y : Fin d → B,
      Pairwise (Disjoint on y) ∧ ∀ i : Fin d, y i ≤ x ∧ MorleyRankGe n (y i)) ∧
    ¬ (∃ z : Fin (d + 1) → B,
      Pairwise (Disjoint on z) ∧ ∀ i : Fin (d + 1), z i ≤ x ∧ MorleyRankGe n (z i))

/-- Definitional equality for `BooleanAlgebra.HasMorleyDegree`. -/
theorem hasMorleyDegree_def (x : B) (n d : ℕ) :
    HasMorleyDegree x n d =
      (1 ≤ d ∧
        (∃ y : Fin d → B,
          Pairwise (Disjoint on y) ∧ ∀ i : Fin d, y i ≤ x ∧ MorleyRankGe n (y i)) ∧
        ¬ (∃ z : Fin (d + 1) → B,
          Pairwise (Disjoint on z) ∧ ∀ i : Fin (d + 1), z i ≤ x ∧ MorleyRankGe n (z i))) := rfl

/-- Unfolding characterization of `BooleanAlgebra.HasMorleyDegree`. -/
@[grind =]
theorem hasMorleyDegree_iff {x : B} {n d : ℕ} :
    HasMorleyDegree x n d ↔
      1 ≤ d ∧
        (∃ y : Fin d → B,
          Pairwise (Disjoint on y) ∧ ∀ i : Fin d, y i ≤ x ∧ MorleyRankGe n (y i)) ∧
        ¬ (∃ z : Fin (d + 1) → B,
          Pairwise (Disjoint on z) ∧ ∀ i : Fin (d + 1), z i ≤ x ∧ MorleyRankGe n (z i)) :=
  Iff.rfl

/-- Positivity projection `1 ≤ d` from `HasMorleyDegree x n d`. -/
theorem HasMorleyDegree.one_le {x : B} {n d : ℕ} (h : HasMorleyDegree x n d) : 1 ≤ d := h.1

/-- Lower-tuple witness projection from `HasMorleyDegree x n d`. -/
theorem HasMorleyDegree.exists_disjoint_tuple {x : B} {n d : ℕ} (h : HasMorleyDegree x n d) :
    ∃ y : Fin d → B, Pairwise (Disjoint on y) ∧ ∀ i : Fin d, y i ≤ x ∧ MorleyRankGe n (y i) :=
  h.2.1

/-- Upper-tuple non-existence projection from `HasMorleyDegree x n d`. -/
theorem HasMorleyDegree.not_exists_disjoint_tuple_succ {x : B} {n d : ℕ}
    (h : HasMorleyDegree x n d) :
    ¬ (∃ z : Fin (d + 1) → B,
      Pairwise (Disjoint on z) ∧ ∀ i : Fin (d + 1), z i ≤ x ∧ MorleyRankGe n (z i)) :=
  h.2.2

/-- Zero is never a Morley degree. -/
@[simp]
theorem not_hasMorleyDegree_zero (x : B) (n : ℕ) : ¬ HasMorleyDegree x n 0 :=
  fun h ↦ Nat.not_succ_le_zero 0 h.1

end Defs

end BooleanAlgebra

/-! ### 2. Order-Isomorphism Invariance of Morley Rank and Degree -/

namespace OrderIso

section BooleanAlgebra

variable {B₁ : Type u₁} {B₂ : Type u₂} [BooleanAlgebra B₁] [BooleanAlgebra B₂]

private lemma map_disjoint_tuple (e : B₁ ≃o B₂) {m : ℕ} {y : Fin m → B₁}
    (hdisj : Pairwise (Disjoint on y)) : Pairwise (Disjoint on (e ∘ y)) :=
  fun _ _ hij _ hb₁ hb₂ ↦
    e.symm.map_rel_iff.mp ((hdisj hij (e.symm_apply_le.mpr hb₁)
      (e.symm_apply_le.mpr hb₂)).trans e.symm.map_bot.symm.le)

private lemma morleyRankGe_map (e : B₁ ≃o B₂) {n : ℕ} {x : B₁}
    (hx : BooleanAlgebra.MorleyRankGe n x) : BooleanAlgebra.MorleyRankGe n (e x) := by
  induction n generalizing x with
  | zero => exact fun h ↦ hx (e.injective (h.trans e.map_bot.symm))
  | succ n ih =>
    intro m
    obtain ⟨y, hdisj, hy⟩ := hx m
    exact ⟨e ∘ y, map_disjoint_tuple e hdisj,
      fun i ↦ ⟨e.map_rel_iff.mpr (hy i).1, ih (hy i).2⟩⟩

/-- Order-isomorphism invariance of the Morley rank lower bound `BooleanAlgebra.MorleyRankGe`. -/
@[simp]
theorem morleyRankGe_iff (e : B₁ ≃o B₂) {n : ℕ} {x : B₁} :
    BooleanAlgebra.MorleyRankGe n (e x) ↔ BooleanAlgebra.MorleyRankGe n x :=
  ⟨fun h ↦ e.symm_apply_apply x ▸ morleyRankGe_map e.symm h, morleyRankGe_map e⟩

/-- Order-isomorphism invariance of exact Morley rank `BooleanAlgebra.HasMorleyRank`. -/
@[simp]
theorem hasMorleyRank_iff (e : B₁ ≃o B₂) {x : B₁} {n : ℕ} :
    BooleanAlgebra.HasMorleyRank (e x) n ↔ BooleanAlgebra.HasMorleyRank x n := by
  simp only [BooleanAlgebra.hasMorleyRank_iff, e.morleyRankGe_iff]

private lemma exists_disjoint_tuple_map_iff (e : B₁ ≃o B₂) {x : B₁} {n m : ℕ} :
    (∃ y : Fin m → B₂,
        Pairwise (Disjoint on y) ∧ ∀ i : Fin m, y i ≤ e x ∧ BooleanAlgebra.MorleyRankGe n (y i)) ↔
      ∃ y : Fin m → B₁,
        Pairwise (Disjoint on y) ∧ ∀ i : Fin m, y i ≤ x ∧ BooleanAlgebra.MorleyRankGe n (y i) := by
  refine ⟨fun ⟨y, hdisj, hy⟩ ↦ ⟨e.symm ∘ y, map_disjoint_tuple e.symm hdisj, fun i ↦ ?_⟩,
    fun ⟨y, hdisj, hy⟩ ↦ ⟨e ∘ y, map_disjoint_tuple e hdisj, fun i ↦ ?_⟩⟩
  · exact ⟨e.symm_apply_le.mpr (hy i).1, (e.symm.morleyRankGe_iff).mpr (hy i).2⟩
  · exact ⟨e.map_rel_iff.mpr (hy i).1, (e.morleyRankGe_iff).mpr (hy i).2⟩

/-- Order-isomorphism invariance of Morley degree `BooleanAlgebra.HasMorleyDegree`. -/
@[simp]
theorem hasMorleyDegree_iff (e : B₁ ≃o B₂) {x : B₁} {n d : ℕ} :
    BooleanAlgebra.HasMorleyDegree (e x) n d ↔ BooleanAlgebra.HasMorleyDegree x n d := by
  simp only [BooleanAlgebra.hasMorleyDegree_iff, exists_disjoint_tuple_map_iff e]

end BooleanAlgebra

end OrderIso

/-! ### 3. Monotonicity, Persistence, and the Ultrametric Join Law -/

namespace BooleanAlgebra

section UltrametricLaws

variable {B : Type u} [BooleanAlgebra B]

/-- Upward monotonicity of Morley rank in `B`: if `x ≤ y` and `MorleyRankGe n x`, then
`MorleyRankGe n y`. -/
@[gcongr]
theorem MorleyRankGe.mono {x y : B} {n : ℕ} (hxy : x ≤ y) (hx : MorleyRankGe n x) :
    MorleyRankGe n y := by
  cases n with
  | zero => exact ne_bot_of_le_ne_bot hx hxy
  | succ n =>
    intro m
    obtain ⟨z, hdisj, hz⟩ := hx m
    exact ⟨z, hdisj, fun i ↦ ⟨(hz i).1.trans hxy, (hz i).2⟩⟩

/-- Downward one-step persistence of Morley rank: `MorleyRankGe (n + 1) x` implies
`MorleyRankGe n x`. -/
theorem MorleyRankGe.of_succ {n : ℕ} {x : B} (hx : MorleyRankGe (n + 1) x) :
    MorleyRankGe n x := by
  obtain ⟨y, _, hy⟩ := hx 1
  exact (hy 0).2.mono (hy 0).1

/-- Downward persistence of Morley rank in the rank parameter: if `m ≤ n` and
`MorleyRankGe n x`, then `MorleyRankGe m x`. -/
@[gcongr]
theorem MorleyRankGe.anti_left {m n : ℕ} {x : B} (hmn : m ≤ n) (hx : MorleyRankGe n x) :
    MorleyRankGe m x := by
  induction hmn with
  | refl => exact hx
  | step _ ih => exact ih hx.of_succ

/-- Every element satisfying `MorleyRankGe n x` is non-bottom. -/
theorem MorleyRankGe.ne_bot {n : ℕ} {x : B} (hx : MorleyRankGe n x) : x ≠ ⊥ :=
  hx.anti_left (Nat.zero_le n)

/-- The bottom element `⊥` never satisfies `MorleyRankGe n ⊥`. -/
@[simp]
theorem not_morleyRankGe_bot (n : ℕ) : ¬ MorleyRankGe n (⊥ : B) :=
  fun h ↦ h.ne_bot rfl

/-- The bottom element `⊥` never has exact Morley rank `n`. -/
@[simp]
theorem not_hasMorleyRank_bot (n : ℕ) : ¬ HasMorleyRank (⊥ : B) n :=
  fun h ↦ not_morleyRankGe_bot n h.1

/-- The bottom element `⊥` never has Morley degree `(n, d)`. -/
@[simp]
theorem not_hasMorleyDegree_bot (n d : ℕ) : ¬ HasMorleyDegree (⊥ : B) n d := by
  rintro ⟨hd, ⟨y, _, hy⟩, _⟩
  let i₀ : Fin d := ⟨0, hd⟩
  exact not_morleyRankGe_bot n (le_bot_iff.mp (hy i₀).1 ▸ (hy i₀).2)

/-- Every element with exact Morley rank `n` is non-bottom. -/
theorem HasMorleyRank.ne_bot {x : B} {n : ℕ} (hx : HasMorleyRank x n) : x ≠ ⊥ :=
  hx.1.ne_bot

private lemma exists_disjoint_tuple_of_card_le {n k m : ℕ} {x : B} {z : Fin k → B}
    (hdisj : Pairwise (Disjoint on z)) (S : Finset (Fin k)) (hm : m ≤ S.card)
    (hS : ∀ i ∈ S, MorleyRankGe n (z i ⊓ x)) :
    ∃ y : Fin m → B, Pairwise (Disjoint on y) ∧ ∀ i : Fin m, y i ≤ x ∧ MorleyRankGe n (y i) := by
  let e : Fin m → S := fun i ↦ S.equivFin.symm (Fin.castLE hm i)
  have he : Function.Injective e := S.equivFin.symm.injective.comp (Fin.castLE_injective hm)
  refine ⟨fun i ↦ z (e i).1 ⊓ x, fun i j hij ↦ ?_, fun i ↦ ⟨inf_le_right, hS (e i).1 (e i).2⟩⟩
  have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (he (Subtype.ext h))
  exact (hdisj hne).mono inf_le_left inf_le_left

private lemma morleyRankGe_or_of_sup {n : ℕ} {x y : B} (h : MorleyRankGe n (x ⊔ y)) :
    MorleyRankGe n x ∨ MorleyRankGe n y := by
  induction n generalizing x y with
  | zero =>
    rw [morleyRankGe_zero_iff, morleyRankGe_zero_iff]
    by_contra! hbot
    exact h (sup_eq_bot_iff.mpr hbot)
  | succ n ih =>
    by_contra! hnot
    rcases hnot with ⟨hx, hy⟩
    rw [morleyRankGe_succ_iff, not_forall] at hx hy
    obtain ⟨mx, hmx⟩ := hx
    obtain ⟨my, hmy⟩ := hy
    obtain ⟨z, hdisj, hz⟩ := h (mx + my)
    classical
    let Sx : Finset (Fin (mx + my)) := Finset.univ.filter fun i ↦ MorleyRankGe n (z i ⊓ x)
    let Sy : Finset (Fin (mx + my)) := Finset.univ.filter fun i ↦ MorleyRankGe n (z i ⊓ y)
    have hcov : (Finset.univ : Finset (Fin (mx + my))) ⊆ Sx ∪ Sy := fun i _ ↦ by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have hzi : z i = z i ⊓ x ⊔ z i ⊓ y := by
        rw [← inf_sup_left, inf_eq_left.mpr (hz i).1]
      rcases ih (hzi ▸ (hz i).2) with hzx | hzy
      · exact Or.inl ⟨Finset.mem_univ i, hzx⟩
      · exact Or.inr ⟨Finset.mem_univ i, hzy⟩
    have hcard : mx + my ≤ Sx.card + Sy.card :=
      calc
        mx + my = (Finset.univ : Finset (Fin (mx + my))).card := Finset.card_fin (mx + my) |>.symm
        _ ≤ (Sx ∪ Sy).card := Finset.card_le_card hcov
        _ ≤ Sx.card + Sy.card := Finset.card_union_le Sx Sy
    rcases (by omega : mx ≤ Sx.card ∨ my ≤ Sy.card) with hle | hle
    · exact hmx (exists_disjoint_tuple_of_card_le hdisj Sx hle
        fun i hi ↦ (Finset.mem_filter.mp hi).2)
    · exact hmy (exists_disjoint_tuple_of_card_le hdisj Sy hle
        fun i hi ↦ (Finset.mem_filter.mp hi).2)

/-- Ultrametric binary join law for Morley rank: `RM(x ⊔ y) ≥ n` holds if and only if
`RM(x) ≥ n` or `RM(y) ≥ n`. -/
@[simp, grind =]
theorem morleyRankGe_sup_iff {n : ℕ} {x y : B} :
    MorleyRankGe n (x ⊔ y) ↔ MorleyRankGe n x ∨ MorleyRankGe n y :=
  ⟨morleyRankGe_or_of_sup,
    fun h ↦ h.elim (fun hx ↦ hx.mono le_sup_left) (fun hy ↦ hy.mono le_sup_right)⟩

/-- Ultrametric `Finset.sup` law for Morley rank: `MorleyRankGe n (s.sup f)` holds if and only if
some `i ∈ s` satisfies `MorleyRankGe n (f i)`. -/
@[grind =]
theorem morleyRankGe_finset_sup_iff {ι : Type*} {s : Finset ι} {f : ι → B} {n : ℕ} :
    MorleyRankGe n (s.sup f) ↔ ∃ i ∈ s, MorleyRankGe n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    rw [Finset.sup_insert, morleyRankGe_sup_iff, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Uniqueness of exact Morley rank: if `HasMorleyRank x m` and `HasMorleyRank x n`, then
`m = n`. -/
theorem HasMorleyRank.unique {x : B} {m n : ℕ} (hm : HasMorleyRank x m)
    (hn : HasMorleyRank x n) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hlt
  · exact (hm.2 (hn.1.anti_left hlt)).elim
  · rfl
  · exact (hn.2 (hm.1.anti_left hlt)).elim

/-- If `HasMorleyRank x n` and `¬ MorleyRankGe (n + 1) y`, then `HasMorleyRank (x ⊔ y) n`. -/
theorem HasMorleyRank.sup_of_not_morleyRankGe_succ {x y : B} {n : ℕ} (hx : HasMorleyRank x n)
    (hy : ¬ MorleyRankGe (n + 1) y) : HasMorleyRank (x ⊔ y) n :=
  ⟨morleyRankGe_sup_iff.mpr (Or.inl hx.1), mt morleyRankGe_sup_iff.mp (not_or.mpr ⟨hx.2, hy⟩)⟩

/-- Exact maximum join law for Morley rank: if `HasMorleyRank x m` and `HasMorleyRank y n`, then
`HasMorleyRank (x ⊔ y) (max m n)`. -/
theorem HasMorleyRank.sup_max {x y : B} {m n : ℕ} (hx : HasMorleyRank x m)
    (hy : HasMorleyRank y n) : HasMorleyRank (x ⊔ y) (max m n) := by
  rcases le_total m n with hmn | hnm
  · rw [max_eq_right hmn, sup_comm]
    exact hy.sup_of_not_morleyRankGe_succ fun hx' ↦ hx.2 (hx'.anti_left (Nat.succ_le_succ hmn))
  · rw [max_eq_left hnm]
    exact hx.sup_of_not_morleyRankGe_succ fun hy' ↦ hy.2 (hy'.anti_left (Nat.succ_le_succ hnm))

/-- Idempotent join law for exact Morley rank: if `HasMorleyRank x n` and `HasMorleyRank y n`,
then `HasMorleyRank (x ⊔ y) n`. -/
theorem HasMorleyRank.sup_self {x y : B} {n : ℕ} (hx : HasMorleyRank x n)
    (hy : HasMorleyRank y n) : HasMorleyRank (x ⊔ y) n :=
  max_self n ▸ hx.sup_max hy

end UltrametricLaws

/-! ### 4. Morley Degree, Atoms, and Concrete Nontrivial Witnesses -/

section DegreeAndAtoms

variable {B : Type u} [BooleanAlgebra B]

private lemma exists_disjoint_tuple_mono {x : B} {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h : ∃ y : Fin m₂ → B,
      Pairwise (Disjoint on y) ∧ ∀ i : Fin m₂, y i ≤ x ∧ MorleyRankGe n (y i)) :
    ∃ y : Fin m₁ → B,
      Pairwise (Disjoint on y) ∧ ∀ i : Fin m₁, y i ≤ x ∧ MorleyRankGe n (y i) := by
  obtain ⟨y, hdisj, hy⟩ := h
  refine ⟨fun i ↦ y (Fin.castLE hm i), fun i j hij ↦ hdisj ((Fin.castLE_injective hm).ne hij),
    fun i ↦ hy (Fin.castLE hm i)⟩

/-- If `x` has Morley rank `n` and Morley degree `d`, then `x` has exact Morley rank `n`. -/
theorem HasMorleyDegree.hasMorleyRank {x : B} {n d : ℕ} (h : HasMorleyDegree x n d) :
    HasMorleyRank x n := by
  rcases h with ⟨hd, ⟨y, _, hy⟩, hnot⟩
  let i₀ : Fin d := ⟨0, hd⟩
  exact ⟨(hy i₀).2.mono (hy i₀).1, fun hsucc ↦ hnot (hsucc (d + 1))⟩

/-- Uniqueness of Morley degree at fixed Morley rank `n`: if `HasMorleyDegree x n d₁` and
`HasMorleyDegree x n d₂`, then `d₁ = d₂`. -/
theorem HasMorleyDegree.unique {x : B} {n d₁ d₂ : ℕ} (h₁ : HasMorleyDegree x n d₁)
    (h₂ : HasMorleyDegree x n d₂) : d₁ = d₂ := by
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hlt
  · exact (h₁.2.2 (exists_disjoint_tuple_mono hlt h₂.2.1)).elim
  · rfl
  · exact (h₂.2.2 (exists_disjoint_tuple_mono hlt h₁.2.1)).elim

/-- Uniqueness of both Morley rank and Morley degree: if `HasMorleyDegree x n₁ d₁` and
`HasMorleyDegree x n₂ d₂`, then `n₁ = n₂` and `d₁ = d₂`. -/
theorem HasMorleyDegree.unique_pair {x : B} {n₁ n₂ d₁ d₂ : ℕ} (h₁ : HasMorleyDegree x n₁ d₁)
    (h₂ : HasMorleyDegree x n₂ d₂) : n₁ = n₂ ∧ d₁ = d₂ := by
  have hn : n₁ = n₂ := h₁.hasMorleyRank.unique h₂.hasMorleyRank
  subst hn
  exact ⟨rfl, h₁.unique h₂⟩

/-- Every element `x : B` of exact Morley rank `n` admits a Morley degree `d ≥ 1`. -/
theorem HasMorleyRank.exists_hasMorleyDegree {x : B} {n : ℕ} (hx : HasMorleyRank x n) :
    ∃ d : ℕ, HasMorleyDegree x n d := by
  classical
  let P : ℕ → Prop := fun m ↦ ¬ ∃ z : Fin m → B,
    Pairwise (Disjoint on z) ∧ ∀ i : Fin m, z i ≤ x ∧ MorleyRankGe n (z i)
  have hexP : ∃ m : ℕ, P m := by
    rcases hx with ⟨_, hnot⟩
    rw [morleyRankGe_succ_iff, not_forall] at hnot
    exact hnot
  let m₀ : ℕ := Nat.find hexP
  have hm₀_spec : P m₀ := Nat.find_spec hexP
  have hm₀_ne_zero : m₀ ≠ 0 := fun h0 ↦
    hm₀_spec (h0 ▸ ⟨finZeroElim, fun i ↦ i.elim0, fun i ↦ i.elim0⟩)
  have hm₀_ne_one : m₀ ≠ 1 := fun h1 ↦
    hm₀_spec (h1 ▸ ⟨fun _ ↦ x, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      fun _ ↦ ⟨le_rfl, hx.1⟩⟩)
  have hm₀_ge_two : 2 ≤ m₀ := by omega
  let d : ℕ := m₀ - 1
  have hd_ge_one : 1 ≤ d := by omega
  have hd_lt : d < m₀ := by omega
  have hd_succ : d + 1 = m₀ := by omega
  have h_not_P_d : ¬ P d := Nat.find_min hexP hd_lt
  rw [not_not] at h_not_P_d
  exact ⟨d, hd_ge_one, h_not_P_d, hd_succ ▸ hm₀_spec⟩

/-- An element `x : B` has exact Morley rank `n` if and only if there exists a unique `d : ℕ`
such that `HasMorleyDegree x n d`. -/
theorem hasMorleyRank_iff_existsUnique_hasMorleyDegree {x : B} {n : ℕ} :
    HasMorleyRank x n ↔ ∃! d : ℕ, HasMorleyDegree x n d := by
  refine ⟨fun hx ↦ ?_, fun ⟨d, hd, _⟩ ↦ hd.hasMorleyRank⟩
  obtain ⟨d, hd⟩ := hx.exists_hasMorleyDegree
  exact ⟨d, hd, fun d' hd' ↦ hd'.unique hd⟩

end DegreeAndAtoms

end BooleanAlgebra

section Atoms

variable {B : Type u} [BooleanAlgebra B]

/-- Every atom `a` of a Boolean algebra has Morley rank `0` and Morley degree `1`. -/
theorem IsAtom.hasMorleyDegree_zero_one {a : B} (ha : IsAtom a) :
    BooleanAlgebra.HasMorleyDegree a 0 1 := by
  refine ⟨le_rfl, ⟨fun _ ↦ a, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    fun _ ↦ ⟨le_rfl, ha.1⟩⟩, ?_⟩
  rintro ⟨z, hdisj, hz⟩
  have hz0 : z 0 = a := (ha.le_iff.mp (hz 0).1).resolve_left (hz 0).2
  have hz1 : z 1 = a := (ha.le_iff.mp (hz 1).1).resolve_left (hz 1).2
  have hd : Disjoint (z 0) (z 1) := hdisj (by decide)
  rw [hz0, hz1, disjoint_self] at hd
  exact ha.1 hd

/-- Every atom `a` of a Boolean algebra has exact Morley rank `0`. -/
theorem IsAtom.hasMorleyRank_zero {a : B} (ha : IsAtom a) :
    BooleanAlgebra.HasMorleyRank a 0 :=
  ha.hasMorleyDegree_zero_one.hasMorleyRank

end Atoms

namespace BooleanAlgebra

section Witnesses

/-- In the finite power-set Boolean algebra `Set (Fin 2)`, the top element `Set.univ` has Morley
rank `0` and Morley degree `2`. -/
theorem hasMorleyDegree_univ_fin_two :
    HasMorleyDegree (Set.univ : Set (Fin 2)) 0 2 := by
  refine ⟨by decide, ⟨fun i ↦ {i}, fun i j hij ↦ Set.disjoint_singleton.mpr hij,
    fun i ↦ ⟨Set.subset_univ _, Set.singleton_ne_empty i⟩⟩, ?_⟩
  rintro ⟨z, hdisj, hz⟩
  have hmem : ∀ i : Fin 3, ∃ x : Fin 2, x ∈ z i := fun i ↦
    Set.nonempty_iff_ne_empty.mpr (hz i).2
  choose f hf using hmem
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hf i) (hij ▸ hf j)
  have hle := Fintype.card_le_of_injective f hinj
  simp at hle

/-- In `Set (Fin 2)`, the top element `Set.univ` has exact Morley rank `0`. -/
theorem hasMorleyRank_univ_fin_two :
    HasMorleyRank (Set.univ : Set (Fin 2)) 0 :=
  hasMorleyDegree_univ_fin_two.hasMorleyRank

/-- In the infinite power-set Boolean algebra `Set ℕ`, the top element `Set.univ` satisfies
`MorleyRankGe 1 Set.univ`. -/
theorem morleyRankGe_one_univ_nat :
    MorleyRankGe 1 (Set.univ : Set ℕ) := by
  intro m
  refine ⟨fun i : Fin m ↦ ({(i : ℕ)} : Set ℕ),
    fun i j hij ↦ Set.disjoint_singleton.mpr (Fin.val_ne_of_ne hij),
    fun i ↦ ⟨Set.subset_univ _, Set.singleton_ne_empty (i : ℕ)⟩⟩

/-- In `Set ℕ`, the top element `Set.univ` does not have exact Morley rank `0`. -/
theorem not_hasMorleyRank_zero_univ_nat :
    ¬ HasMorleyRank (Set.univ : Set ℕ) 0 :=
  fun h ↦ h.2 morleyRankGe_one_univ_nat

/-- Positive `[Nontrivial]` witness for `BooleanAlgebra.MorleyRankGe` at positive rank `1`. -/
theorem exists_nontrivial_morleyRankGe :
    ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B) (x : B), MorleyRankGe 1 x :=
  ⟨Set ℕ, inferInstance, inferInstance, Set.univ, morleyRankGe_one_univ_nat⟩

/-- Negative `[Nontrivial]` witness for `BooleanAlgebra.MorleyRankGe` at positive rank `1` on a
non-bottom element. -/
theorem exists_nontrivial_not_morleyRankGe :
    ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B) (x : B),
      x ≠ ⊥ ∧ ¬ MorleyRankGe 1 x :=
  ⟨Set (Fin 2), inferInstance, inferInstance, Set.univ,
    hasMorleyRank_univ_fin_two.ne_bot, hasMorleyRank_univ_fin_two.2⟩

/-- Positive `[Nontrivial]` witness for `BooleanAlgebra.HasMorleyRank`. -/
theorem exists_nontrivial_hasMorleyRank :
    ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B) (x : B), HasMorleyRank x 0 :=
  ⟨Set (Fin 2), inferInstance, inferInstance, Set.univ, hasMorleyRank_univ_fin_two⟩

/-- Negative `[Nontrivial]` witness for `BooleanAlgebra.HasMorleyRank` on a non-bottom element. -/
theorem exists_nontrivial_not_hasMorleyRank :
    ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B) (x : B),
      x ≠ ⊥ ∧ ¬ HasMorleyRank x 0 :=
  ⟨Set ℕ, inferInstance, inferInstance, Set.univ,
    morleyRankGe_one_univ_nat.ne_bot, not_hasMorleyRank_zero_univ_nat⟩

/-- Positive `[Nontrivial]` witness for `BooleanAlgebra.HasMorleyDegree`. -/
theorem exists_nontrivial_hasMorleyDegree :
    ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B) (x : B), HasMorleyDegree x 0 2 :=
  ⟨Set (Fin 2), inferInstance, inferInstance, Set.univ, hasMorleyDegree_univ_fin_two⟩

/-- Negative `[Nontrivial]` witness for `BooleanAlgebra.HasMorleyDegree` on a non-bottom element. -/
theorem exists_nontrivial_not_hasMorleyDegree :
    ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B) (x : B),
      x ≠ ⊥ ∧ ¬ HasMorleyDegree x 0 1 :=
  ⟨Set (Fin 2), inferInstance, inferInstance, Set.univ,
    hasMorleyRank_univ_fin_two.ne_bot,
    fun h ↦ absurd (h.unique hasMorleyDegree_univ_fin_two) (by decide)⟩

end Witnesses

end BooleanAlgebra
