module

public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Vertex Crusades and Pathwidth

Inner vertex frontiers, vertex crusades, progressive vertex crusades, and vertex blockage
reachability for finite simple graphs, proving submodularity of the vertex frontier, the
Bienstock–Seymour monotonicity theorem for vertex crusades, and the resulting pathwidth bound.

## Main definitions

* `PaperLib.SimpleGraph.vertexFrontier`: inner vertex frontier of a vertex subset.
* `PaperLib.SimpleGraph.IsVertexCrusade`, `PaperLib.SimpleGraph.IsProgressiveVertexCrusade`,
  `PaperLib.SimpleGraph.HasVertexCrusade`: vertex crusades and progressive vertex crusades.
* `PaperLib.SimpleGraph.IsVertexBlockageReachable`: vertex-blockage reachability at width `k`.

## Main results

* `PaperLib.SimpleGraph.card_vertexFrontier_union_add_inter_le`: submodularity of vertex frontier
  cardinality.
* `PaperLib.SimpleGraph.exists_isProgressiveVertexCrusade_of_isVertexCrusade`: monotonicity of
  vertex crusades preserving length and width.
* `PaperLib.SimpleGraph.IsProgressiveVertexCrusade.hasPathwidthLe`,
  `PaperLib.SimpleGraph.HasVertexCrusade.hasPathwidthLe`: pathwidth upper bound from vertex
  crusades.
* `PaperLib.SimpleGraph.hasVertexCrusade_bot`,
  `PaperLib.SimpleGraph.not_hasVertexCrusade_completeGraph_fin`: witnesses and sharpness.

## References

* Daniel Bienstock and Paul D. Seymour, *Monotonicity in graph searching*,
  *J. Algorithms* **12** (1991), no. 2, 239–245.
* Daniel Bienstock, Neil Robertson, Paul D. Seymour, and Robin Thomas,
  *Quickly excluding a forest*, *J. Combin. Theory Ser. B* **52** (1991), no. 2, 274–283.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

variable {V : Type u}

/-! ### Vertex frontier -/

/-- The inner vertex frontier of a vertex set `X` in a finite simple graph `G`: the set of
vertices in `X` that have at least one neighbor outside `X`. -/
noncomputable def vertexFrontier [Fintype V] (G : SimpleGraph V) (X : Finset V) : Finset V := by
  classical exact X.filter fun u ↦ ∃ v : V, v ∉ X ∧ G.Adj u v

lemma mem_vertexFrontier_iff [Fintype V] {G : SimpleGraph V} {X : Finset V} {u : V} :
    u ∈ vertexFrontier G X ↔ u ∈ X ∧ ∃ v : V, v ∉ X ∧ G.Adj u v := by
  classical simp [vertexFrontier]

/-- Every vertex in the inner vertex frontier of `X` lies in `X`. -/
lemma vertexFrontier_subset [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    vertexFrontier G X ⊆ X := fun _ hu ↦ (mem_vertexFrontier_iff.mp hu).1

@[simp]
lemma vertexFrontier_empty [Fintype V] (G : SimpleGraph V) : vertexFrontier G ∅ = ∅ := by
  ext u; simp [mem_vertexFrontier_iff]

@[simp]
lemma vertexFrontier_univ [Fintype V] (G : SimpleGraph V) : vertexFrontier G Finset.univ = ∅ := by
  ext u; simp [mem_vertexFrontier_iff]

/-- Inserting a single vertex `v` into `X` adds at most `v` to the inner vertex frontier. -/
lemma vertexFrontier_insert_subset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    (X : Finset V) : vertexFrontier G (insert v X) ⊆ insert v (vertexFrontier G X) := by
  intro u hu
  rcases mem_vertexFrontier_iff.mp hu with ⟨huX, w, hw, hadj⟩
  rw [Finset.mem_insert] at huX ⊢
  rcases huX with rfl | huX
  · exact Or.inl rfl
  · exact Or.inr (mem_vertexFrontier_iff.mpr
      ⟨huX, w, fun hwX ↦ hw (Finset.mem_insert_of_mem hwX), hadj⟩)

/-- Inserting a single vertex increases the inner vertex frontier size by at most `1`. -/
lemma card_vertexFrontier_insert_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    (X : Finset V) : (vertexFrontier G (insert v X)).card ≤ (vertexFrontier G X).card + 1 :=
  (Finset.card_le_card (vertexFrontier_insert_subset G v X)).trans (Finset.card_insert_le _ _)

/-- If `X₀ ⊆ X` and `u ∈ X₀` lies in the inner vertex frontier of `X`, then `u` also lies in the
inner vertex frontier of `X₀`. -/
lemma vertexFrontier_subset_of_subset [Fintype V] {G : SimpleGraph V} {X₀ X : Finset V}
    (hsub : X₀ ⊆ X) {u : V} (huX₀ : u ∈ X₀) (hu : u ∈ vertexFrontier G X) :
    u ∈ vertexFrontier G X₀ := by
  rcases mem_vertexFrontier_iff.mp hu with ⟨_, v, hvX, hadj⟩
  exact mem_vertexFrontier_iff.mpr ⟨huX₀, v, fun hvX₀ ↦ hvX (hsub hvX₀), hadj⟩

/-- Submodularity of the vertex frontier size on finite vertex subsets. -/
theorem card_vertexFrontier_union_add_inter_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) :
    (vertexFrontier G (X ∪ Y)).card + (vertexFrontier G (X ∩ Y)).card ≤
      (vertexFrontier G X).card + (vertexFrontier G Y).card := by
  have hunion : vertexFrontier G (X ∪ Y) ∪ vertexFrontier G (X ∩ Y) ⊆
      vertexFrontier G X ∪ vertexFrontier G Y := by
    intro u hu
    rw [Finset.mem_union] at hu ⊢
    rcases hu with hu | hu
    · rcases mem_vertexFrontier_iff.mp hu with ⟨huXY, v, hvXY, hadj⟩
      rcases Finset.mem_union.mp huXY with huX | huY
      · exact Or.inl (mem_vertexFrontier_iff.mpr
          ⟨huX, v, fun h ↦ hvXY (Finset.mem_union_left Y h), hadj⟩)
      · exact Or.inr (mem_vertexFrontier_iff.mpr
          ⟨huY, v, fun h ↦ hvXY (Finset.mem_union_right X h), hadj⟩)
    · rcases mem_vertexFrontier_iff.mp hu with ⟨huXY, v, hvXY, hadj⟩
      rcases Finset.mem_inter.mp huXY with ⟨huX, huY⟩
      by_cases hvX : v ∈ X
      · exact Or.inr (mem_vertexFrontier_iff.mpr
          ⟨huY, v, fun hvY ↦ hvXY (Finset.mem_inter.mpr ⟨hvX, hvY⟩), hadj⟩)
      · exact Or.inl (mem_vertexFrontier_iff.mpr ⟨huX, v, hvX, hadj⟩)
  have hinter : vertexFrontier G (X ∪ Y) ∩ vertexFrontier G (X ∩ Y) ⊆
      vertexFrontier G X ∩ vertexFrontier G Y := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huU, huI⟩
    rcases mem_vertexFrontier_iff.mp huU with ⟨_, v, hvXY, hadj⟩
    rcases Finset.mem_inter.mp (vertexFrontier_subset G (X ∩ Y) huI) with ⟨huX, huY⟩
    exact Finset.mem_inter.mpr
      ⟨mem_vertexFrontier_iff.mpr ⟨huX, v, fun h ↦ hvXY (Finset.mem_union_left Y h), hadj⟩,
       mem_vertexFrontier_iff.mpr ⟨huY, v, fun h ↦ hvXY (Finset.mem_union_right X h), hadj⟩⟩
  rw [← Finset.card_union_add_card_inter (vertexFrontier G (X ∪ Y)),
    ← Finset.card_union_add_card_inter (vertexFrontier G X)]
  exact Nat.add_le_add (Finset.card_le_card hunion) (Finset.card_le_card hinter)

/-! ### Vertex crusades and monotonicity -/

/-- A vertex crusade of width at most `k` starts at `∅`, ends at `Finset.univ`, adds at most one
vertex per step, and keeps vertex frontier size at most `k`. -/
def IsVertexCrusade [Fintype V] (G : SimpleGraph V) (k : ℕ) {n : ℕ}
    (X : Fin (n + 1) → Finset V) : Prop :=
  X 0 = ∅ ∧ X (Fin.last n) = Finset.univ ∧
    (∀ i : Fin n, ∀ ⦃a b : V⦄,
      a ∈ X i.succ → a ∉ X i.castSucc → b ∈ X i.succ → b ∉ X i.castSucc → a = b) ∧
    ∀ i : Fin (n + 1), (vertexFrontier G (X i)).card ≤ k

lemma isVertexCrusade_iff [Fintype V] {G : SimpleGraph V} {k n : ℕ} {X : Fin (n + 1) → Finset V} :
    IsVertexCrusade G k X ↔ X 0 = ∅ ∧ X (Fin.last n) = Finset.univ ∧
      (∀ i : Fin n, ∀ ⦃a b : V⦄,
        a ∈ X i.succ → a ∉ X i.castSucc → b ∈ X i.succ → b ∉ X i.castSucc → a = b) ∧
      ∀ i : Fin (n + 1), (vertexFrontier G (X i)).card ≤ k := Iff.rfl

lemma isVertexCrusade_def [Fintype V] (G : SimpleGraph V) (k : ℕ) {n : ℕ}
    (X : Fin (n + 1) → Finset V) :
    IsVertexCrusade G k X = (X 0 = ∅ ∧ X (Fin.last n) = Finset.univ ∧
      (∀ i : Fin n, ∀ ⦃a b : V⦄,
        a ∈ X i.succ → a ∉ X i.castSucc → b ∈ X i.succ → b ∉ X i.castSucc → a = b) ∧
      ∀ i : Fin (n + 1), (vertexFrontier G (X i)).card ≤ k) := propext isVertexCrusade_iff

/-- A progressive vertex crusade is a vertex crusade whose subsets are monotone under inclusion. -/
def IsProgressiveVertexCrusade [Fintype V] (G : SimpleGraph V) (k : ℕ) {n : ℕ}
    (X : Fin (n + 1) → Finset V) : Prop :=
  IsVertexCrusade G k X ∧ ∀ i : Fin n, X i.castSucc ⊆ X i.succ

lemma isProgressiveVertexCrusade_iff [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    {X : Fin (n + 1) → Finset V} :
    IsProgressiveVertexCrusade G k X ↔
      IsVertexCrusade G k X ∧ ∀ i : Fin n, X i.castSucc ⊆ X i.succ := Iff.rfl

lemma isProgressiveVertexCrusade_def [Fintype V] (G : SimpleGraph V) (k : ℕ) {n : ℕ}
    (X : Fin (n + 1) → Finset V) :
    IsProgressiveVertexCrusade G k X =
      (IsVertexCrusade G k X ∧ ∀ i : Fin n, X i.castSucc ⊆ X i.succ) :=
  propext isProgressiveVertexCrusade_iff

/-- Existence of a vertex crusade of frontier width at most `k` in `G`. -/
def HasVertexCrusade [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (X : Fin (n + 1) → Finset V), IsVertexCrusade G k X

lemma hasVertexCrusade_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    HasVertexCrusade G k ↔ ∃ (n : ℕ) (X : Fin (n + 1) → Finset V), IsVertexCrusade G k X := Iff.rfl

lemma hasVertexCrusade_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    HasVertexCrusade G k = ∃ (n : ℕ) (X : Fin (n + 1) → Finset V), IsVertexCrusade G k X :=
  propext hasVertexCrusade_iff

private lemma sum_comp_update_le {ι β : Type*} [Fintype ι] [DecidableEq ι] (g : β → ℕ)
    (f : ι → β) (i : ι) (b : β) (hb : g b ≤ g (f i)) :
    ∑ j : ι, g (Function.update f i b j) ≤ ∑ j : ι, g (f j) :=
  Finset.sum_le_sum fun j _ ↦ by by_cases hj : j = i <;> simp [hj, hb]

private lemma sum_comp_update_lt {ι β : Type*} [Fintype ι] [DecidableEq ι] (g : β → ℕ)
    (f : ι → β) (i : ι) (b : β) (hb : g b < g (f i)) :
    ∑ j : ι, g (Function.update f i b j) < ∑ j : ι, g (f j) :=
  Finset.sum_lt_sum (fun j _ ↦ by by_cases hj : j = i <;> simp [hj, le_of_lt hb])
    ⟨i, Finset.mem_univ i, by simp [hb]⟩

private lemma isVertexCrusade_update_inter [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k n : ℕ} {X : Fin (n + 1) → Finset V} (hX : IsVertexCrusade G k X) (i : Fin n)
    (hnot : ¬ X i.castSucc ⊆ X i.succ)
    (hfr : (vertexFrontier G (X i.castSucc ∩ X i.succ)).card ≤
      (vertexFrontier G (X i.castSucc)).card) :
    IsVertexCrusade G k (Function.update X i.castSucc (X i.castSucc ∩ X i.succ)) := by
  rcases hX with ⟨h0, hlast, hstep, hbound⟩
  have hi0 : i.castSucc ≠ 0 := fun h ↦ hnot (by rw [h, h0]; exact Finset.empty_subset _)
  refine ⟨by simp [Function.update_of_ne hi0.symm, h0],
    by simp [Function.update_of_ne (Fin.castSucc_ne_last i).symm, hlast], ?_, ?_⟩
  · intro j a b ha hna hb hnb
    by_cases hji : j = i
    · rcases hji with rfl
      rw [Function.update_of_ne (ne_of_gt Fin.castSucc_lt_succ)] at ha hb
      rw [Function.update_self] at hna hnb
      exact hstep j ha (fun h ↦ hna (Finset.mem_inter.mpr ⟨h, ha⟩))
        hb (fun h ↦ hnb (Finset.mem_inter.mpr ⟨h, hb⟩))
    · rw [Function.update_of_ne (fun h ↦ hji (Fin.castSucc_injective n h))] at hna hnb
      by_cases hjs : j.succ = i.castSucc
      · rw [hjs, Function.update_self] at ha hb
        exact hstep j (by rw [hjs]; exact (Finset.mem_inter.mp ha).1) hna
          (by rw [hjs]; exact (Finset.mem_inter.mp hb).1) hnb
      · rw [Function.update_of_ne hjs] at ha hb; exact hstep j ha hna hb hnb
  · intro j
    by_cases hj : j = i.castSucc
    · subst hj; rw [Function.update_self]; exact le_trans hfr (hbound i.castSucc)
    · rw [Function.update_of_ne hj]; exact hbound j

private lemma isVertexCrusade_update_union [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k n : ℕ} {X : Fin (n + 1) → Finset V} (hX : IsVertexCrusade G k X) (i : Fin n)
    (hnot : ¬ X i.castSucc ⊆ X i.succ)
    (hfr : (vertexFrontier G (X i.castSucc ∪ X i.succ)).card ≤
      (vertexFrontier G (X i.succ)).card) :
    IsVertexCrusade G k (Function.update X i.succ (X i.castSucc ∪ X i.succ)) := by
  rcases hX with ⟨h0, hlast, hstep, hbound⟩
  have hilast : i.succ ≠ Fin.last n := fun h ↦ hnot (by rw [h, hlast]; exact Finset.subset_univ _)
  refine ⟨by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm, h0],
    by simp [Function.update_of_ne hilast.symm, hlast], ?_, ?_⟩
  · intro j a b ha hna hb hnb
    by_cases hji : j = i
    · rcases hji with rfl
      rw [Function.update_self] at ha hb
      rw [Function.update_of_ne (ne_of_lt Fin.castSucc_lt_succ)] at hna hnb
      exact hstep j ((Finset.mem_union.mp ha).resolve_left hna) hna
        ((Finset.mem_union.mp hb).resolve_left hnb) hnb
    · rw [Function.update_of_ne (fun h ↦ hji (Fin.succ_injective n h))] at ha hb
      by_cases hjc : j.castSucc = i.succ
      · rw [hjc, Function.update_self] at hna hnb
        exact hstep j ha (by rw [hjc]; exact fun h ↦ hna (Finset.mem_union_right _ h))
          hb (by rw [hjc]; exact fun h ↦ hnb (Finset.mem_union_right _ h))
      · rw [Function.update_of_ne hjc] at hna hnb; exact hstep j ha hna hb hnb
  · intro j
    by_cases hj : j = i.succ
    · subst hj; rw [Function.update_self]; exact le_trans hfr (hbound i.succ)
    · rw [Function.update_of_ne hj]; exact hbound j

/-- Every vertex crusade of frontier width at most `k` can be transformed into a progressive
vertex crusade of the same length and width. -/
theorem exists_isProgressiveVertexCrusade_of_isVertexCrusade [Fintype V] {G : SimpleGraph V}
    {k n : ℕ} {X : Fin (n + 1) → Finset V} (hX : IsVertexCrusade G k X) :
    ∃ Y : Fin (n + 1) → Finset V, IsProgressiveVertexCrusade G k Y := by
  classical
  let μ : (Fin (n + 1) → Finset V) → ℕ × ℕ := fun Z ↦
    (∑ j : Fin (n + 1), (vertexFrontier G (Z j)).card, ∑ j : Fin (n + 1), (Z j).card)
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  have hmain : ∀ p : ℕ × ℕ, ∀ Z : Fin (n + 1) → Finset V,
      μ Z = p → IsVertexCrusade G k Z →
        ∃ Y : Fin (n + 1) → Finset V, IsProgressiveVertexCrusade G k Y := fun p ↦
    hwf.induction
      (C := fun p ↦ ∀ Z : Fin (n + 1) → Finset V, μ Z = p → IsVertexCrusade G k Z →
        ∃ Y : Fin (n + 1) → Finset V, IsProgressiveVertexCrusade G k Y) p fun p ih Z hp hZ ↦ by
      by_cases hprog : ∀ i : Fin n, Z i.castSucc ⊆ Z i.succ
      · exact ⟨Z, hZ, hprog⟩
      · push Not at hprog
        rcases hprog with ⟨i, hnot⟩
        have hsubm := card_vertexFrontier_union_add_inter_le G (Z i.castSucc) (Z i.succ)
        by_cases hle :
            (vertexFrontier G (Z i.castSucc ∩ Z i.succ)).card ≤
              (vertexFrontier G (Z i.castSucc)).card
        · let Z' := Function.update Z i.castSucc (Z i.castSucc ∩ Z i.succ)
          have hcard_lt : (Z i.castSucc ∩ Z i.succ).card < (Z i.castSucc).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.inter_subset_left, fun heq ↦ hnot (heq ▸ Finset.inter_subset_right)⟩)
          have hfr_le : (μ Z').1 ≤ (μ Z).1 :=
            sum_comp_update_le (fun S ↦ (vertexFrontier G S).card) Z i.castSucc _ hle
          have hsum_lt : (μ Z').2 < (μ Z).2 :=
            sum_comp_update_lt Finset.card Z i.castSucc _ hcard_lt
          have hlex : Prod.Lex (· < ·) (· < ·) (μ Z') p := by
            rw [← hp, Prod.lex_def]
            rcases lt_or_eq_of_le hfr_le with hlt | heq
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, hsum_lt⟩
          exact ih (μ Z') hlex Z' rfl (isVertexCrusade_update_inter hZ i hnot hle)
        · have hlt_fr :
              (vertexFrontier G (Z i.castSucc ∪ Z i.succ)).card <
                (vertexFrontier G (Z i.succ)).card := by omega
          let Z' := Function.update Z i.succ (Z i.castSucc ∪ Z i.succ)
          have hfr_lt : (μ Z').1 < (μ Z).1 :=
            sum_comp_update_lt (fun S ↦ (vertexFrontier G S).card) Z i.succ _ hlt_fr
          exact ih (μ Z') (hp ▸ Prod.Lex.left _ _ hfr_lt) Z' rfl
            (isVertexCrusade_update_union hZ i hnot (le_of_lt hlt_fr))
  exact hmain (μ X) X rfl hX

/-! ### Pathwidth upper bound from vertex crusades -/

private lemma monotone_of_subset_succ {n : ℕ} {X : Fin (n + 1) → Finset V}
    (hmono : ∀ i : Fin n, X i.castSucc ⊆ X i.succ) : Monotone X := by
  intro i j hij
  induction j using Fin.induction with
  | zero => rw [Fin.le_zero_iff.mp hij]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Fin.le_castSucc_iff.mpr hlt)).trans (hmono j)

private lemma exists_first_mem [Fintype V] {n : ℕ} {X : Fin (n + 1) → Finset V}
    (h0 : X 0 = ∅) (hlast : X (Fin.last n) = Finset.univ) (v : V) :
    ∃ i : Fin n, v ∈ X i.succ ∧ v ∉ X i.castSucc := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n + 1, v ∈ X ⟨m, hm⟩ :=
    ⟨n, Nat.lt_succ_self n, by change v ∈ X (Fin.last n); rw [hlast]; exact Finset.mem_univ v⟩
  let m₀ : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨hm₀_lt, hv_m₀⟩
  have hm₀_ne : m₀ ≠ 0 := fun hzero ↦ Finset.notMem_empty v
    (h0 ▸ show v ∈ X 0 by convert hv_m₀ using 2; exact Fin.ext hzero.symm)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
  have hr_lt : r < n := by omega
  exact ⟨⟨r, hr_lt⟩, by convert hv_m₀ using 2; exact Fin.ext hr.symm,
    fun hv_prev ↦ Nat.find_min hex (show r < m₀ by omega) ⟨Nat.lt_succ_of_lt hr_lt, hv_prev⟩⟩

/-- Every progressive vertex crusade of width at most `k` yields a path decomposition of width
at most `k`. -/
theorem IsProgressiveVertexCrusade.hasPathwidthLe [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    {X : Fin (n + 1) → Finset V} (hX : IsProgressiveVertexCrusade G k X) :
    G.HasPathwidthLe k := by
  classical
  rcases hX with ⟨⟨h0, hlast, hstep, hbound⟩, hprog⟩
  cases n with
  | zero =>
    have hempty : ∀ v : V, False := fun v ↦ by
      have hv : v ∈ X 0 := by rw [show (0 : Fin 1) = Fin.last 0 from rfl, hlast]; simp
      rw [h0] at hv; exact Finset.notMem_empty v hv
    refine hasPathwidthLe_iff.mpr ⟨1, fun _ : Fin 1 ↦ ∅, isPathDecompositionOfWidthLe_iff.mpr
      ⟨isPathDecomposition_iff.mpr ⟨le_rfl, by ext v; exact (hempty v).elim,
        fun u _ _ ↦ (hempty u).elim, fun _ _ _ _ _ _ hv ↦ hv.1⟩,
       fun _ ↦ ⟨Set.finite_empty, by simp⟩⟩⟩
  | succ m =>
    have hmono : Monotone X := monotone_of_subset_succ hprog
    let Bfin : Fin (m + 1) → Finset V :=
      fun i ↦ vertexFrontier G (X i.castSucc) ∪ (X i.succ \ X i.castSucc)
    let B : Fin (m + 1) → Set V := fun i ↦ (Bfin i : Set V)
    refine hasPathwidthLe_iff.mpr ⟨m + 1, B, isPathDecompositionOfWidthLe_iff.mpr ⟨?_, ?_⟩⟩
    · refine isPathDecomposition_iff.mpr ⟨Nat.succ_pos m, ?_, ?_, ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨i, hvin, hvout⟩ := exists_first_mem h0 hlast v
        exact ⟨i, Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvin, hvout⟩))⟩
      · intro u v hadj
        obtain ⟨i, huin, huout⟩ := exists_first_mem h0 hlast u
        obtain ⟨j, hvin, hvout⟩ := exists_first_mem h0 hlast v
        have hij_ne : i ≠ j := fun heq ↦
          G.ne_of_adj hadj (by subst heq; exact hstep i huin huout hvin hvout)
        rcases lt_or_gt_of_ne hij_ne with hij | hji
        · have hu_j : u ∈ X j.castSucc := hmono (Fin.succ_le_castSucc_iff.mpr hij) huin
          have hu_fr : u ∈ vertexFrontier G (X j.castSucc) :=
            mem_vertexFrontier_iff.mpr ⟨hu_j, v, hvout, hadj⟩
          exact ⟨j, Finset.mem_coe.mpr (Finset.mem_union_left _ hu_fr),
            Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvin, hvout⟩))⟩
        · have hv_i : v ∈ X i.castSucc := hmono (Fin.succ_le_castSucc_iff.mpr hji) hvin
          have hv_fr : v ∈ vertexFrontier G (X i.castSucc) :=
            mem_vertexFrontier_iff.mpr ⟨hv_i, u, huout, hadj.symm⟩
          exact ⟨i,
            Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huin, huout⟩)),
            Finset.mem_coe.mpr (Finset.mem_union_left _ hv_fr)⟩
      · intro i j l hij hjl v ⟨hvi, hvl⟩
        rcases eq_or_lt_of_le hij with rfl | hij_lt
        · exact hvi
        rcases eq_or_lt_of_le hjl with rfl | hjl_lt
        · exact hvl
        have hvi_in : v ∈ X i.succ := by
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hvi) with hvfr | hvsdiff
          · exact hprog i (vertexFrontier_subset G (X i.castSucc) hvfr)
          · exact (Finset.mem_sdiff.mp hvsdiff).1
        have hv_j : v ∈ X j.castSucc := hmono (Fin.succ_le_castSucc_iff.mpr hij_lt) hvi_in
        have hj_le_l : j.castSucc ≤ l.castSucc := Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hjl_lt)
        have hv_l : v ∈ X l.castSucc := hmono hj_le_l hv_j
        have hv_fr_l : v ∈ vertexFrontier G (X l.castSucc) := by
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hvl) with hvfr | hvsdiff
          · exact hvfr
          · exact ((Finset.mem_sdiff.mp hvsdiff).2 hv_l).elim
        exact Finset.mem_coe.mpr (Finset.mem_union_left _
          (vertexFrontier_subset_of_subset (hmono hj_le_l) hv_j hv_fr_l))
    · intro i
      refine ⟨Finset.finite_toSet (Bfin i), ?_⟩
      rw [Set.ncard_coe_finset]
      have hdiff_le : (X i.succ \ X i.castSucc).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        hstep i (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2
          (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hbound i.castSucc) hdiff_le)

/-- Every finite graph admitting a vertex crusade of frontier width at most `k` has pathwidth at
most `k`. -/
theorem HasVertexCrusade.hasPathwidthLe [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasVertexCrusade G k) : G.HasPathwidthLe k := by
  rcases h with ⟨_, _, hX⟩
  obtain ⟨_, hY⟩ := exists_isProgressiveVertexCrusade_of_isVertexCrusade hX
  exact hY.hasPathwidthLe

/-! ### Vertex blockage reachability -/

/-- A vertex subset `X` is vertex-blockage reachable at width `k` if it is reached from `∅` by
adding at most one new vertex per step while keeping vertex frontier size at most `k`. -/
def IsVertexBlockageReachable [Fintype V] (G : SimpleGraph V) (k : ℕ) (X : Finset V) : Prop :=
  ∃ (n : ℕ) (S : Fin (n + 1) → Finset V), S 0 = ∅ ∧ S (Fin.last n) = X ∧
    (∀ i : Fin n, ∀ ⦃a b : V⦄,
      a ∈ S i.succ → a ∉ S i.castSucc → b ∈ S i.succ → b ∉ S i.castSucc → a = b) ∧
    ∀ i : Fin (n + 1), (vertexFrontier G (S i)).card ≤ k

lemma isVertexBlockageReachable_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {X : Finset V} :
    IsVertexBlockageReachable G k X ↔ ∃ (n : ℕ) (S : Fin (n + 1) → Finset V),
      S 0 = ∅ ∧ S (Fin.last n) = X ∧
        (∀ i : Fin n, ∀ ⦃a b : V⦄,
          a ∈ S i.succ → a ∉ S i.castSucc → b ∈ S i.succ → b ∉ S i.castSucc → a = b) ∧
        ∀ i : Fin (n + 1), (vertexFrontier G (S i)).card ≤ k :=
  Iff.rfl

lemma isVertexBlockageReachable_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (X : Finset V) :
    IsVertexBlockageReachable G k X = ∃ (n : ℕ) (S : Fin (n + 1) → Finset V),
      S 0 = ∅ ∧ S (Fin.last n) = X ∧
        (∀ i : Fin n, ∀ ⦃a b : V⦄,
          a ∈ S i.succ → a ∉ S i.castSucc → b ∈ S i.succ → b ∉ S i.castSucc → a = b) ∧
        ∀ i : Fin (n + 1), (vertexFrontier G (S i)).card ≤ k :=
  propext isVertexBlockageReachable_iff

/-- The empty vertex set is vertex-blockage reachable at every width `k`. -/
theorem isVertexBlockageReachable_empty [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsVertexBlockageReachable G k ∅ :=
  ⟨0, fun _ ↦ ∅, rfl, rfl, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩

/-- The full vertex set `Finset.univ` is vertex-blockage reachable at width `k` if and only if
`G` admits a vertex crusade of width at most `k`. -/
theorem isVertexBlockageReachable_univ_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsVertexBlockageReachable G k Finset.univ ↔ HasVertexCrusade G k :=
  Iff.rfl

/-- Every vertex-blockage reachable set at width `k` has inner vertex frontier of size at most
`k`. -/
theorem IsVertexBlockageReachable.card_vertexFrontier_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} (hX : IsVertexBlockageReachable G k X) : (vertexFrontier G X).card ≤ k := by
  rcases hX with ⟨n, S, _, hlast, _, hbound⟩; simpa [hlast] using hbound (Fin.last n)

/-- Vertex-blockage reachability at width `k` is closed under stepping to any set `Y` adding at
most one new vertex and having inner vertex frontier of size at most `k`. -/
theorem IsVertexBlockageReachable.step [Fintype V] {G : SimpleGraph V} {k : ℕ} {X Y : Finset V}
    (hX : IsVertexBlockageReachable G k X)
    (hstep : ∀ ⦃a b : V⦄, a ∈ Y → a ∉ X → b ∈ Y → b ∉ X → a = b)
    (hfr : (vertexFrontier G Y).card ≤ k) : IsVertexBlockageReachable G k Y := by
  rcases hX with ⟨n, S, h0, hlast, hSstep, hSbound⟩
  let S' : Fin (n + 2) → Finset V := Fin.snoc (α := fun _ ↦ Finset V) S Y
  refine ⟨n + 1, S', by change S' (0 : Fin (n + 1)).castSucc = ∅; simp [S', h0],
    by simp [S'], ?_, fun i ↦ Fin.lastCases (by simp [S', hfr]) (fun j ↦ by simp [S', hSbound j]) i⟩
  intro i
  refine Fin.lastCases ?_ ?_ i
  · intro a b ha hna hb hnb
    rw [Fin.succ_last] at ha hb
    simp only [S', Fin.snoc_last, Fin.snoc_castSucc, hlast] at ha hb hna hnb
    exact hstep ha hna hb hnb
  · intro j a b ha hna hb hnb
    change a ∈ S' j.succ.castSucc at ha; change b ∈ S' j.succ.castSucc at hb
    simp only [S', Fin.snoc_castSucc] at ha hb hna hnb
    exact hSstep j ha hna hb hnb

/-- Vertex-blockage reachability at width `k` is downward-closed for subsets whose inner vertex
frontier has size at most `k`. -/
theorem IsVertexBlockageReachable.subset [Fintype V] {G : SimpleGraph V} {k : ℕ} {X Y : Finset V}
    (hX : IsVertexBlockageReachable G k X) (hsub : Y ⊆ X)
    (hfr : (vertexFrontier G Y).card ≤ k) : IsVertexBlockageReachable G k Y :=
  hX.step (fun _ _ ha hna _ _ ↦ (hna (hsub ha)).elim) hfr

/-- Vertex-blockage reachability at width `k` is closed under inserting a single vertex whenever
the resulting inner vertex frontier has size at most `k`. -/
theorem IsVertexBlockageReachable.insert [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} (hX : IsVertexBlockageReachable G k X) (v : V)
    (hfr : (vertexFrontier G (insert v X)).card ≤ k) :
    IsVertexBlockageReachable G k (insert v X) :=
  hX.step (fun _ _ ha hna hb hnb ↦
    ((Finset.mem_insert.mp ha).resolve_right hna).trans
      ((Finset.mem_insert.mp hb).resolve_right hnb).symm) hfr

/-! ### Non-vacuity and sharpness witnesses -/

/-- Every edgeless finite graph admits a vertex crusade of any width `k`. -/
theorem hasVertexCrusade_bot [Fintype V] (k : ℕ) : HasVertexCrusade (⊥ : SimpleGraph V) k := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let n : ℕ := Fintype.card V
  let X : Fin (n + 1) → Finset V := fun i ↦ Finset.univ.filter fun v : V ↦ (e v).val < i.val
  refine ⟨n, X, by ext v; simp [X], by ext v; simp [X, n], ?_, ?_⟩
  · intro i a b ha hna hb hnb
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
      Fin.val_castSucc] at ha hna hb hnb
    exact e.injective (Fin.ext (by omega : (e a).val = (e b).val))
  · intro i
    simp [show vertexFrontier (⊥ : SimpleGraph V) (X i) = ∅ by
      ext u; simp [mem_vertexFrontier_iff]]

/-- The complete graph on `k + 2` vertices does not admit a vertex crusade of width at most `k`. -/
theorem not_hasVertexCrusade_completeGraph_fin (k : ℕ) :
    ¬ HasVertexCrusade (completeGraph (Fin (k + 2))) k := by
  intro h
  have hpw := pathwidth_le_iff.mpr h.hasPathwidthLe
  rw [pathwidth_completeGraph_fin (k + 2)] at hpw
  omega

end PaperLib.SimpleGraph
