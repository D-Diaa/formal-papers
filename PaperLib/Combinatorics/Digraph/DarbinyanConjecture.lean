module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Meyniel
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import TauCeti.Combinatorics.Digraph.Connectivity

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Two-Vertex-Strong Semidegree Bounds, Darbinyan's Conjecture, and Meyniel Witnesses

This module proves `2`-vertex-strong order and semidegree lower bounds, formalizes Darbinyan's
open two-strong degree Hamiltonicity conjecture (2022) and its small-order verification (`n ≤ 5`),
and provides non-vacuity and sharpness witnesses for Meyniel's and Goldberg–Levitskaya–Satanovskyi's
theorems under standard Lean axioms:

1. **`2`-vertex-strong semidegree bounds & Darbinyan's conjecture**
   (S. Kh. Darbinyan, *Math. Probl. Comput. Sci.* 58 (2022), 20–31):
   `Digraph.three_le_card_of_isVertexStrong_two`, `Digraph.two_le_outDegree_of_isVertexStrong_two`,
   `Digraph.two_le_inDegree_of_isVertexStrong_two`,
   `Digraph.DarbinyanTwoStrongHamiltonConjectureAt`,
   `Digraph.DarbinyanTwoStrongHamiltonConjecture`, universe-polymorphic equivalence
   `Digraph.darbinyanTwoStrongHamiltonConjectureAt_iff_fintype`, and unconditional small-order
   resolution `Digraph.darbinyanTwoStrongHamiltonConjectureAt_of_le_five`.
2. **Non-vacuity & sharpness witnesses**:
   a `Fin 5` positive witness satisfying Meyniel's theorem while having two adjacent vertices of
   total degree `n - 1` (`Digraph.exists_fin_five_meyniel_not_goldberg`), plus `Fin 4` negative
   sharpness witnesses showing that allowing two vertices of total degree `n - 1` or one vertex of
   total degree `n - 2` breaks Hamiltonicity
   (`Digraph.not_hasDirectedHamiltonCycle_two_low_fin4`,
   `Digraph.not_hasDirectedHamiltonCycle_one_very_low_fin4`).

## Main declarations

- `Digraph.three_le_card_of_isVertexStrong_two`, `Digraph.two_le_outDegree_of_isVertexStrong_two`,
  `Digraph.two_le_inDegree_of_isVertexStrong_two`
- `Digraph.DarbinyanTwoStrongHamiltonConjectureAt`, `Digraph.DarbinyanTwoStrongHamiltonConjecture`,
  `Digraph.darbinyanTwoStrongHamiltonConjectureAt_iff_fintype`,
  `Digraph.darbinyanTwoStrongHamiltonConjectureAt_of_le_five`
- `Digraph.exists_fin_five_meyniel_not_goldberg`,
  `Digraph.not_hasDirectedHamiltonCycle_two_low_fin4`,
  `Digraph.not_hasDirectedHamiltonCycle_one_very_low_fin4`
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: `2`-Vertex-Strong Semidegree Bounds & Darbinyan's Conjecture -/

section TwoStrongAndDarbinyan

/-- Every `2`-vertex-strong finite digraph has at least `3` vertices. -/
theorem three_le_card_of_isVertexStrong_two {V : Type*} [Fintype V] {D : Digraph V}
    (h2 : TauCeti.IsVertexStrong D.AdjHom 2) : 3 ≤ Fintype.card V := by
  have hlt := h2.lt_natCard
  rw [Nat.card_eq_fintype_card] at hlt
  omega

/-- Every vertex in a loopless `2`-vertex-strong finite digraph has outdegree at least `2`. -/
theorem two_le_outDegree_of_isVertexStrong_two {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (h2 : TauCeti.IsVertexStrong D.AdjHom 2) (v : V) :
    2 ≤ D.outDegree v := by
  classical
  have h3 : 3 ≤ Fintype.card V := three_le_card_of_isVertexStrong_two h2
  by_contra! hlt
  have hsub : ∃ u : V, u ≠ v ∧ ∀ w : V, D.Adj v w → w = u := by
    rw [outDegree_eq_card_filter] at hlt
    rcases Nat.lt_succ_iff.mp hlt |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h0 | h1
    · rw [card_eq_zero, filter_eq_empty_iff] at h0
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, huv⟩ := exists_ne v
      exact ⟨u, huv, fun w hvw ↦ (h0 (mem_univ w) hvw).elim⟩
    · obtain ⟨u, hu_eq⟩ := card_eq_one.mp h1
      have hu_mem : u ∈ univ.filter (fun w ↦ D.Adj v w) := hu_eq ▸ mem_singleton_self u
      have hvu : D.Adj v u := (mem_filter.mp hu_mem).2
      refine ⟨u, (hloop.ne_of_adj hvu).symm, fun w hvw ↦ ?_⟩
      have hw_mem : w ∈ ({u} : Finset V) := hu_eq ▸ mem_filter.mpr ⟨mem_univ w, hvw⟩
      exact mem_singleton.mp hw_mem
  obtain ⟨u, huv, hu_out⟩ := hsub
  let X : Finset V := {u}
  have hcard_le : #(insert v X) ≤ 2 := (card_insert_le v X).trans (by simp [X])
  have hex : ∃ w : V, w ∉ insert v X := by
    by_contra! hall
    have huniv : Fintype.card V ≤ #(insert v X) := by
      rw [← card_univ]; exact card_le_card fun x _ ↦ hall x
    omega
  obtain ⟨w, hw⟩ := hex
  simp only [mem_insert, mem_singleton, not_or, X] at hw
  obtain ⟨hwv, hwu⟩ := hw
  have hvX : v ∉ (X : Finset V) := by simp [X, huv.symm]
  have hwX : w ∉ (X : Finset V) := by simp [X, hwu]
  have hreach := (Digraph.isVertexStrong_iff.mp h2).2 X (by simp [X])
    ⟨v, by simp [hvX]⟩ ⟨w, by simp [hwX]⟩
  have hinv : ∀ {a b : ↑((X : Set V)ᶜ)},
      ReflTransGen (D.induce (X : Set V)ᶜ).Adj a b → a.1 = v → b.1 = v := by
    intro a b hr ha
    induction hr with
    | refl => exact ha
    | @tail x y _ hxy ih =>
      have hx : x.1 = v := ih
      have hvy : D.Adj v y.1 := hx ▸ induce_adj.mp hxy
      exact absurd (hu_out y.1 hvy) (by simpa [X] using y.2)
  exact hwv (hinv hreach rfl)

/-- Every vertex in a loopless `2`-vertex-strong finite digraph has indegree at least `2`. -/
theorem two_le_inDegree_of_isVertexStrong_two {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (h2 : TauCeti.IsVertexStrong D.AdjHom 2) (v : V) :
    2 ≤ D.inDegree v := by
  have h2_rev : TauCeti.IsVertexStrong D.reverse.AdjHom 2 := by
    rw [Digraph.isVertexStrong_iff] at h2 ⊢
    refine ⟨h2.1, fun X hX s t ↦ ?_⟩
    rw [show D.reverse.induce (X : Set V)ᶜ = (D.induce (X : Set V)ᶜ).reverse from
      (reverse_induce D (X : Set V)ᶜ).symm, reflTransGen_reverse_iff]
    exact h2.2 X hX t s
  have hout := two_le_outDegree_of_isVertexStrong_two (isLoopless_reverse_iff.mpr hloop) h2_rev v
  rwa [outDegree_reverse] at hout

/-- **Darbinyan's Two-Strong Degree Hamiltonicity Conjecture at `(n, k)`** (S. Kh. Darbinyan,
*Math. Probl. Comput. Sci.* 58 (2022), 20–31): every loopless `2`-vertex-strong digraph `D` on
`Fin n` having a vertex `z` with `(n : ℤ) - (k : ℤ) - 4 ≤ (D.totalDegree z : ℤ)` and
`n + k ≤ D.totalDegree v` for every `v ≠ z` contains a directed Hamilton cycle. -/
def DarbinyanTwoStrongHamiltonConjectureAt (n k : ℕ) : Prop :=
  ∀ (D : Digraph (Fin n)) (_ : D.IsLoopless) (_ : TauCeti.IsVertexStrong D.AdjHom 2) (z : Fin n),
    (∀ v : Fin n, v ≠ z → n + k ≤ D.totalDegree v) →
    (n : ℤ) - (k : ℤ) - 4 ≤ (D.totalDegree z : ℤ) →
    D.HasDirectedHamiltonCycle

/-- Definitional unfolding of `Digraph.DarbinyanTwoStrongHamiltonConjectureAt`. -/
lemma darbinyanTwoStrongHamiltonConjectureAt_def (n k : ℕ) :
    DarbinyanTwoStrongHamiltonConjectureAt n k =
      (∀ (D : Digraph (Fin n)) (_ : D.IsLoopless) (_ : TauCeti.IsVertexStrong D.AdjHom 2)
        (z : Fin n), (∀ v : Fin n, v ≠ z → n + k ≤ D.totalDegree v) →
        (n : ℤ) - (k : ℤ) - 4 ≤ (D.totalDegree z : ℤ) → D.HasDirectedHamiltonCycle) := by rfl

/-- Characterization of `Digraph.DarbinyanTwoStrongHamiltonConjectureAt`. -/
@[simp, grind =] theorem darbinyanTwoStrongHamiltonConjectureAt_iff {n k : ℕ} :
    DarbinyanTwoStrongHamiltonConjectureAt n k ↔
      ∀ (D : Digraph (Fin n)) (_ : D.IsLoopless) (_ : TauCeti.IsVertexStrong D.AdjHom 2)
        (z : Fin n), (∀ v : Fin n, v ≠ z → n + k ≤ D.totalDegree v) →
        (n : ℤ) - (k : ℤ) - 4 ≤ (D.totalDegree z : ℤ) → D.HasDirectedHamiltonCycle := by rfl

/-- **Darbinyan's Two-Strong Degree Hamiltonicity Conjecture** (S. Kh. Darbinyan,
*Math. Probl. Comput. Sci.* 58 (2022), 20–31): `DarbinyanTwoStrongHamiltonConjectureAt n k` holds
for all `n, k : ℕ`. -/
@[expose] def DarbinyanTwoStrongHamiltonConjecture : Prop :=
  ∀ n k : ℕ, DarbinyanTwoStrongHamiltonConjectureAt n k

/-- Definitional unfolding of `Digraph.DarbinyanTwoStrongHamiltonConjecture`. -/
lemma darbinyanTwoStrongHamiltonConjecture_def :
    DarbinyanTwoStrongHamiltonConjecture =
      ∀ n k : ℕ, DarbinyanTwoStrongHamiltonConjectureAt n k := by rfl

/-- Characterization of `Digraph.DarbinyanTwoStrongHamiltonConjecture`. -/
@[simp, grind =] theorem darbinyanTwoStrongHamiltonConjecture_iff :
    DarbinyanTwoStrongHamiltonConjecture ↔
      ∀ n k : ℕ, DarbinyanTwoStrongHamiltonConjectureAt n k := by rfl

private lemma isVertexStrong_of_iso {U W : Type*} {D : Digraph U} {E : Digraph W} (φ : D.Iso E)
    {k : ℕ} (h : TauCeti.IsVertexStrong D.AdjHom k) : TauCeti.IsVertexStrong E.AdjHom k := by
  classical
  rw [Digraph.isVertexStrong_iff] at h ⊢
  refine ⟨?_, fun X hX s t ↦ ?_⟩
  · rw [← ENat.card_congr φ.toEquiv]; exact h.1
  · let X' : Finset U := X.image φ.symm
    have hX' : #X' < k := card_image_le.trans_lt hX
    have hs' : φ.symm s.1 ∉ X' := fun hm ↦ by
      rcases mem_image.mp hm with ⟨x, hx, hx_eq⟩
      exact s.2 (φ.symm.injective hx_eq ▸ hx)
    have ht' : φ.symm t.1 ∉ X' := fun hm ↦ by
      rcases mem_image.mp hm with ⟨x, hx, hx_eq⟩
      exact t.2 (φ.symm.injective hx_eq ▸ hx)
    have hreach := h.2 X' hX' ⟨φ.symm s.1, hs'⟩ ⟨φ.symm t.1, ht'⟩
    have hpush : ∀ {a b : ↑((X' : Set U)ᶜ)},
        ReflTransGen (D.induce (X' : Set U)ᶜ).Adj a b →
        ∀ ha : φ a.1 ∈ (X : Set W)ᶜ, ∀ hb : φ b.1 ∈ (X : Set W)ᶜ,
        ReflTransGen (E.induce (X : Set W)ᶜ).Adj ⟨φ a.1, ha⟩ ⟨φ b.1, hb⟩ := by
      intro a b hr
      induction hr with
      | refl => intro ha hb; exact .refl
      | @tail x y _ hxy ih =>
        intro ha hb
        have hx' : φ x.1 ∈ (X : Set W)ᶜ := fun hm ↦
          x.2 (mem_coe.mpr (mem_image.mpr ⟨φ x.1, mem_coe.mp hm, φ.symm_apply_apply x.1⟩))
        exact (ih ha hx').tail (induce_adj.mpr (φ.map_rel_iff.mpr (induce_adj.mp hxy)))
    have hfin := hpush hreach
      (by simp [φ.apply_symm_apply, s.2])
      (by simp [φ.apply_symm_apply, t.2])
    simpa only [φ.apply_symm_apply] using hfin

private lemma isVertexStrong_iff_of_iso {U W : Type*} {D : Digraph U} {E : Digraph W}
    (φ : D.Iso E) {k : ℕ} : TauCeti.IsVertexStrong D.AdjHom k ↔ TauCeti.IsVertexStrong E.AdjHom k :=
  ⟨isVertexStrong_of_iso φ, isVertexStrong_of_iso φ.symm⟩

private lemma totalDegree_of_iso {U W : Type*} [Fintype U] [Fintype W] {D : Digraph U}
    {E : Digraph W} (φ : D.Iso E) (u : U) : E.totalDegree (φ u) = D.totalDegree u := by
  rw [totalDegree_def, totalDegree_def, φ.outDegree_eq u, φ.inDegree_eq u]

/-- `DarbinyanTwoStrongHamiltonConjectureAt n k` is equivalent to the same statement quantified
over arbitrary `[Fintype V]` types of cardinality `n` in any universe `u`. -/
theorem darbinyanTwoStrongHamiltonConjectureAt_iff_fintype.{u} (n k : ℕ) :
    DarbinyanTwoStrongHamiltonConjectureAt n k ↔
      ∀ (V : Type u) [Fintype V] (D : Digraph V),
        Fintype.card V = n → D.IsLoopless → TauCeti.IsVertexStrong D.AdjHom 2 →
        ∀ z : V, (∀ v : V, v ≠ z → n + k ≤ D.totalDegree v) →
        (n : ℤ) - (k : ℤ) - 4 ≤ (D.totalDegree z : ℤ) →
        D.HasDirectedHamiltonCycle := by
  constructor
  · intro h V _ D hcard hloop h2 z hother hz
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let E : Digraph (Fin n) := D.mapEquiv e
    let φ : D.Iso E := D.isoMapEquiv e
    have hE_loop : E.IsLoopless := φ.isLoopless_iff.mp hloop
    have hE_2 : TauCeti.IsVertexStrong E.AdjHom 2 := (isVertexStrong_iff_of_iso φ).mp h2
    have hE_other : ∀ w : Fin n, w ≠ φ z → n + k ≤ E.totalDegree w := fun w hw ↦ by
      have hvw : φ.symm w ≠ z := fun hEq ↦ hw (by rw [← hEq, φ.apply_symm_apply])
      have hdeg := hother (φ.symm w) hvw
      have heq : E.totalDegree w = D.totalDegree (φ.symm w) := by
        simpa [φ.apply_symm_apply] using totalDegree_of_iso φ (φ.symm w)
      rwa [heq]
    have hE_z : (n : ℤ) - (k : ℤ) - 4 ≤ (E.totalDegree (φ z) : ℤ) := by
      rwa [totalDegree_of_iso φ z]
    exact φ.hasDirectedHamiltonCycle_iff.mpr (h E hE_loop hE_2 (φ z) hE_other hE_z)
  · intro h D hloop h2 z hother hz
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let E : Digraph (ULift.{u} (Fin n)) := D.mapEquiv e
    let φ : D.Iso E := D.isoMapEquiv e
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hE_loop : E.IsLoopless := φ.isLoopless_iff.mp hloop
    have hE_2 : TauCeti.IsVertexStrong E.AdjHom 2 := (isVertexStrong_iff_of_iso φ).mp h2
    have hE_other : ∀ w : ULift.{u} (Fin n), w ≠ φ z → n + k ≤ E.totalDegree w := fun w hw ↦ by
      have hvw : φ.symm w ≠ z := fun hEq ↦ hw (by rw [← hEq, φ.apply_symm_apply])
      have hdeg := hother (φ.symm w) hvw
      have heq : E.totalDegree w = D.totalDegree (φ.symm w) := by
        simpa [φ.apply_symm_apply] using totalDegree_of_iso φ (φ.symm w)
      rwa [heq]
    have hE_z : (n : ℤ) - (k : ℤ) - 4 ≤ (E.totalDegree (φ z) : ℤ) := by
      rwa [totalDegree_of_iso φ z]
    exact φ.hasDirectedHamiltonCycle_iff.mpr
      (h (ULift.{u} (Fin n)) E hcard hE_loop hE_2 (φ z) hE_other hE_z)

/-- **Unconditional small-order verification of Darbinyan's conjecture (`n ≤ 5`)**:
`DarbinyanTwoStrongHamiltonConjectureAt n k` holds unconditionally under standard Lean axioms
for all `n ≤ 5` and all `k : ℕ`. -/
theorem darbinyanTwoStrongHamiltonConjectureAt_of_le_five {n : ℕ} (hn : n ≤ 5) (k : ℕ) :
    DarbinyanTwoStrongHamiltonConjectureAt n k := by
  intro D hloop h2 z hother _
  have h3 : 3 ≤ n := by
    simpa only [Fintype.card_fin] using three_le_card_of_isVertexStrong_two h2
  have hstrong : D.IsStronglyConnected :=
    (Digraph.isVertexStrong_one_iff.mp (h2.anti (by omega))).2
  have hz4 : 4 ≤ D.totalDegree z := by
    rw [totalDegree_def]
    have h1 := two_le_outDegree_of_isVertexStrong_two hloop h2 z
    have h2' := two_le_inDegree_of_isVertexStrong_two hloop h2 z
    omega
  exact hasDirectedHamiltonCycle_of_isStronglyConnected_except_one_totalDegree hloop
    (by simpa only [Fintype.card_fin] using (by omega : 2 ≤ n)) hstrong z
    (fun v hv ↦ by simpa only [Fintype.card_fin] using (by have := hother v hv; omega : n ≤ _))
    (by simpa only [Fintype.card_fin] using (by omega : n - 1 ≤ D.totalDegree z))

end TwoStrongAndDarbinyan

/-! ### Section 2: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def meynielNotGoldbergFin5 : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 2 ∨ v = 4)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3))

private instance : DecidableRel meynielNotGoldbergFin5.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 2 ∨ v = 4)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3))))

private lemma totalDegree_eq_card_filter_add {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (v : V) :
    D.totalDegree v = #{w : V | D.Adj v w} + #{u : V | D.Adj u v} := by
  rw [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter]

/-- Positive non-vacuity witness for Meyniel's theorem beyond Goldberg–Levitskaya–Satanovskyi:
on `Fin 5`, `meynielNotGoldbergFin5` is loopless, strongly connected, satisfies Meyniel's
non-adjacent degree-sum condition (`9 ≤ d(x) + d(y)` for every non-adjacent pair `x ≠ y`), and
admits a directed Hamilton cycle, while having two adjacent vertices (`0` and `1`) of total degree
`4 < 5`. -/
theorem exists_fin_five_meyniel_not_goldberg :
    ∃ D : Digraph (Fin 5), D.IsLoopless ∧ D.IsStronglyConnected ∧
      (∀ x y : Fin 5, x ≠ y → ¬ D.Adj x y → ¬ D.Adj y x →
        2 * Fintype.card (Fin 5) - 1 ≤ D.totalDegree x + D.totalDegree y) ∧
      D.totalDegree 0 = Fintype.card (Fin 5) - 1 ∧
      D.totalDegree 1 = Fintype.card (Fin 5) - 1 ∧
      D.HasDirectedHamiltonCycle := by
  have hloop : meynielNotGoldbergFin5.IsLoopless := by intro v; fin_cases v <;> decide
  have hdeg0 : meynielNotGoldbergFin5.totalDegree 0 = Fintype.card (Fin 5) - 1 := by
    rw [totalDegree_eq_card_filter_add]; decide
  have hdeg1 : meynielNotGoldbergFin5.totalDegree 1 = Fintype.card (Fin 5) - 1 := by
    rw [totalDegree_eq_card_filter_add]; decide
  have hmey : ∀ x y : Fin 5, x ≠ y → ¬ meynielNotGoldbergFin5.Adj x y →
      ¬ meynielNotGoldbergFin5.Adj y x →
      2 * Fintype.card (Fin 5) - 1 ≤
        meynielNotGoldbergFin5.totalDegree x + meynielNotGoldbergFin5.totalDegree y := by
    intro x y hne h1 h2
    rw [totalDegree_eq_card_filter_add, totalDegree_eq_card_filter_add]
    revert x y hne h1 h2; decide
  have hham : meynielNotGoldbergFin5.HasDirectedHamiltonCycle := by
    let f : ZMod 5 → Fin 5
      | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 2
    let g : Fin 5 → ZMod 5
      | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3
    refine hasDirectedHamiltonCycle_iff.mpr
      ⟨⟨f, g, fun t ↦ by fin_cases t <;> rfl, fun v ↦ by fin_cases v <;> rfl⟩,
       fun t ↦ by fin_cases t <;> decide⟩
  exact ⟨meynielNotGoldbergFin5, hloop, isStronglyConnected_iff_quiver.mpr hham.isStronglyConnected,
    hmey, hdeg0, hdeg1, hham⟩

private def twoLowFin4 : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 3)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 2))

private instance : DecidableRel twoLowFin4.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 2) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 3)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 2))))

/-- Negative sharpness witness against allowing two vertices of total degree `n - 1` in the
Goldberg–Levitskaya–Satanovskyi theorem: on `Fin 4`, `twoLowFin4` is loopless and strongly
connected, with vertices `0, 1` of total degree `3 = n - 1` and vertices `2, 3` of total degree
`5 = n + 1`, yet contains no directed Hamilton cycle. -/
theorem not_hasDirectedHamiltonCycle_two_low_fin4 :
    ∃ D : Digraph (Fin 4), D.IsLoopless ∧ D.IsStronglyConnected ∧
      D.totalDegree 0 = 3 ∧ D.totalDegree 1 = 3 ∧ D.totalDegree 2 = 5 ∧ D.totalDegree 3 = 5 ∧
      ¬ D.HasDirectedHamiltonCycle := by
  have hloop : twoLowFin4.IsLoopless := by intro v; fin_cases v <;> decide
  have hstrong : twoLowFin4.IsStronglyConnected := fun u v ↦ by
    have h20 : twoLowFin4.Adj 2 0 := by decide
    have hu0 : ReflTransGen twoLowFin4.Adj u 0 := by
      fin_cases u
      · exact ReflTransGen.refl
      · exact (ReflTransGen.single (by decide : twoLowFin4.Adj 1 2)).tail h20
      · exact ReflTransGen.single h20
      · exact ReflTransGen.single (by decide)
    have h02 : twoLowFin4.Adj 0 2 := by decide
    have h0v : ReflTransGen twoLowFin4.Adj 0 v := by
      fin_cases v
      · exact ReflTransGen.refl
      · exact ((ReflTransGen.single h02).tail (by decide : twoLowFin4.Adj 2 3)).tail
          (by decide : twoLowFin4.Adj 3 1)
      · exact ReflTransGen.single h02
      · exact (ReflTransGen.single h02).tail (by decide : twoLowFin4.Adj 2 3)
    exact hu0.trans h0v
  refine ⟨twoLowFin4, hloop, hstrong,
    by rw [totalDegree_eq_card_filter_add]; decide,
    by rw [totalDegree_eq_card_filter_add]; decide,
    by rw [totalDegree_eq_card_filter_add]; decide,
    by rw [totalDegree_eq_card_filter_add]; decide,
    fun hham ↦ ?_⟩
  obtain ⟨C, hC, hlen⟩ :=
    exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
  rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    try (simp only [List.length_cons, List.length_nil, Fintype.card_fin] at hlen; omega)
  have h12 : twoLowFin4.Adj a b := (List.isChain_cons_cons.mp hC.isChain).1
  have h23 : twoLowFin4.Adj b c :=
    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hC.isChain).2).1
  have h34 : twoLowFin4.Adj c d :=
    (List.isChain_cons_cons.mp
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hC.isChain).2).2).1
  have h41 : twoLowFin4.Adj d a := hC.adj_getLast_head
  have hnd : [a, b, c, d].Nodup := hC.nodup
  clear hC hlen
  revert a b c d h12 h23 h34 h41 hnd; decide

private def oneVeryLowFin4 : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u ≠ v ∧ u ≠ 0 ∧ v ≠ 0)

private instance : DecidableRel oneVeryLowFin4.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u ≠ v ∧ u ≠ 0 ∧ v ≠ 0)))

/-- Negative sharpness witness against lowering `Fintype.card V - 1 ≤ D.totalDegree z` to
`n - 2` in the Goldberg–Levitskaya–Satanovskyi theorem: on `Fin 4`, `oneVeryLowFin4` is loopless
and strongly connected, satisfies `D.totalDegree 0 = 2 = n - 2` and `4 ≤ D.totalDegree v` for all
`v ≠ 0`, yet contains no directed Hamilton cycle. -/
theorem not_hasDirectedHamiltonCycle_one_very_low_fin4 :
    ∃ D : Digraph (Fin 4), D.IsLoopless ∧ D.IsStronglyConnected ∧
      D.totalDegree 0 = 2 ∧ (∀ v : Fin 4, v ≠ 0 → 4 ≤ D.totalDegree v) ∧
      ¬ D.HasDirectedHamiltonCycle := by
  have hloop : oneVeryLowFin4.IsLoopless := by intro v; fin_cases v <;> decide
  have hstrong : oneVeryLowFin4.IsStronglyConnected := fun u v ↦ by
    have hu1 : ReflTransGen oneVeryLowFin4.Adj u 1 := by
      fin_cases u
      · exact ReflTransGen.single (by decide)
      · exact ReflTransGen.refl
      · exact ReflTransGen.single (by decide)
      · exact ReflTransGen.single (by decide)
    have h1v : ReflTransGen oneVeryLowFin4.Adj 1 v := by
      fin_cases v
      · exact ReflTransGen.single (by decide)
      · exact ReflTransGen.refl
      · exact ReflTransGen.single (by decide)
      · exact ReflTransGen.single (by decide)
    exact hu1.trans h1v
  refine ⟨oneVeryLowFin4, hloop, hstrong,
    by rw [totalDegree_eq_card_filter_add]; decide,
    fun v hv ↦ by rw [totalDegree_eq_card_filter_add]; revert v hv; decide,
    fun hham ↦ ?_⟩
  obtain ⟨C, hC, hlen⟩ :=
    exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
  rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    try (simp only [List.length_cons, List.length_nil, Fintype.card_fin] at hlen; omega)
  have h12 : oneVeryLowFin4.Adj a b := (List.isChain_cons_cons.mp hC.isChain).1
  have h23 : oneVeryLowFin4.Adj b c :=
    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hC.isChain).2).1
  have h34 : oneVeryLowFin4.Adj c d :=
    (List.isChain_cons_cons.mp
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hC.isChain).2).2).1
  have h41 : oneVeryLowFin4.Adj d a := hC.adj_getLast_head
  have hnd : [a, b, c, d].Nodup := hC.nodup
  clear hC hlen
  revert a b c d h12 h23 h34 h41 hnd; decide

end Witnesses

end Digraph
