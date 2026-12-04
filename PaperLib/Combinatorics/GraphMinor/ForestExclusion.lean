module

public import PaperLib.Combinatorics.GraphMinor.CompleteTernaryTree
public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import PaperLib.Combinatorics.GraphMinor.VertexCrusade
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.TightBlockage
import PaperLib.Combinatorics.GraphMinor.TreePeeling
import PaperLib.Combinatorics.GraphMinor.Treewidth

/-!
# The Excluded-Forest Pathwidth Theorem (Bienstock–Robertson–Seymour–Thomas)

This module proves the Bienstock–Robertson–Seymour–Thomas excluded-forest pathwidth bound on
canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Base cases and sharpness**:
   - Every `0`-vertex graph is a minor of every graph (`SimpleGraph.isMinor_fin_zero`), and
     excluding any `1`-vertex or `2`-vertex graph forces pathwidth `0`
     (`SimpleGraph.pathwidth_eq_zero_of_not_isMinor_fin_one`,
     `SimpleGraph.pathwidth_eq_zero_of_not_isMinor_fin_two`).
   - Sharpness of the `|V(F)| - 2` bound witnessed by `completeGraph (Fin (m - 1))`
     (`SimpleGraph.completeGraph_sub_one_not_isMinor_and_pathwidth_eq`).
   - Acyclicity excludes $K_3$ (`SimpleGraph.not_isMinor_completeGraph_fin_three_of_isAcyclic`) and
     sharpness of the acyclicity hypothesis via `completeTernaryTree`
     (`SimpleGraph.not_exists_bound_pathwidth_of_not_isAcyclic`).
2. **Tree minor from absence of a vertex crusade**:
   - `SimpleGraph.IsTree.isMinor_of_not_hasVertexCrusade`: every finite graph `G` without a vertex
     crusade of width `k` (`1 ≤ k`) contains every `(k + 2)`-vertex tree `T` as a minor, proved by
     maximizing a tight vertex blockage carrying a leaf-ordered subtree model and applying Menger
     linkage extension together with penultimate two-vertex tree removal.
3. **Bienstock–Robertson–Seymour–Thomas Forest Exclusion Theorem and corollaries**:
   - `SimpleGraph.pathwidth_le_of_not_isMinor_isAcyclic_fin` on `Fin m` and `Fin n`
     (Bienstock–Robertson–Seymour–Thomas 1991, *J. Combin. Theory Ser. B* **52**, no. 2, 274–283,
     Theorem (2.1)).
   - Universe-polymorphic consequences for general finite vertex types
     (`SimpleGraph.IsAcyclic.pathwidth_le_of_not_isMinor`,
     `SimpleGraph.IsAcyclic.hasPathwidthLe_of_not_isMinor`,
     `SimpleGraph.pathwidth_le_of_not_isMinor_forest`) and specialization to complete ternary
     trees (`SimpleGraph.pathwidth_le_of_not_isMinor_completeTernaryTree`).

All proofs use standard Lean axioms only.

## Main declarations

* `SimpleGraph.isMinor_fin_zero`, `SimpleGraph.pathwidth_eq_zero_of_not_isMinor_fin_one`,
  `SimpleGraph.pathwidth_eq_zero_of_not_isMinor_fin_two`,
  `SimpleGraph.completeGraph_sub_one_not_isMinor_and_pathwidth_eq`,
  `SimpleGraph.not_isMinor_completeGraph_fin_three_of_isAcyclic`,
  `SimpleGraph.not_exists_bound_pathwidth_of_not_isAcyclic`
* `SimpleGraph.IsTree.isMinor_of_not_hasVertexCrusade`
* `SimpleGraph.pathwidth_le_of_not_isMinor_isAcyclic_fin`
* `SimpleGraph.IsAcyclic.pathwidth_le_of_not_isMinor`,
  `SimpleGraph.IsAcyclic.hasPathwidthLe_of_not_isMinor`,
  `SimpleGraph.pathwidth_le_of_not_isMinor_forest`,
  `SimpleGraph.pathwidth_le_of_not_isMinor_completeTernaryTree`

## References

* Daniel Bienstock, Neil Robertson, Paul D. Seymour, and Robin Thomas,
  *Quickly excluding a forest*, *J. Combin. Theory Ser. B* **52** (1991), no. 2, 274–283,
  Theorem (2.1).
* Neil Robertson and Paul D. Seymour, *Graph Minors. I. Excluding a forest*,
  *J. Combin. Theory Ser. B* **35** (1983), no. 1, 39–61.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

universe u v

/-! ### Section 1: Base Cases and Sharpness -/

section BaseCasesAndSharpness

/-- Every simple graph on `Fin 0` is a minor of every simple graph `G`, so excluding a
`0`-vertex forest as a minor is impossible. -/
theorem isMinor_fin_zero {V : Type u} (G : SimpleGraph V) (F : SimpleGraph (Fin 0)) :
    IsMinor F G :=
  IsMinor.of_injective_of_adj (f := isEmptyElim) isEmptyElim fun x ↦ isEmptyElim x

/-- Compatibility alias for `SimpleGraph.isMinor_fin_zero`. -/
theorem not_isMinor_fin_zero {V : Type u} (G : SimpleGraph V) (F : SimpleGraph (Fin 0)) :
    IsMinor F G :=
  isMinor_fin_zero G F

/-- Every finite simple graph `G` excluding a `1`-vertex graph `F` on `Fin 1` as a minor has
empty vertex type and hence pathwidth `0`. -/
theorem pathwidth_eq_zero_of_not_isMinor_fin_one {V : Type u} [Finite V]
    {F : SimpleGraph (Fin 1)} {G : SimpleGraph V} (hmin : ¬ IsMinor F G) : G.pathwidth = 0 := by
  have hempty : IsEmpty V := by
    refine ⟨fun v ↦ hmin ?_⟩
    exact IsMinor.of_injective_of_adj (f := fun _ ↦ v)
      (fun x y _ ↦ Subsingleton.elim x y)
      (fun x y hadj ↦ (hadj.ne (Subsingleton.elim x y)).elim)
  have hbot : G = ⊥ := eq_bot_iff.mpr fun u ↦ isEmptyElim u
  rw [hbot, pathwidth_bot]

/-- Compatibility alias for `SimpleGraph.pathwidth_eq_zero_of_not_isMinor_fin_one`. -/
theorem pathwidth_le_zero_of_not_isMinor_fin_one {V : Type u} [Finite V]
    {F : SimpleGraph (Fin 1)} {G : SimpleGraph V} (hmin : ¬ IsMinor F G) : G.pathwidth = 0 :=
  pathwidth_eq_zero_of_not_isMinor_fin_one hmin

/-- Every finite simple graph `G` excluding a `2`-vertex graph `F` on `Fin 2` as a minor is
edgeless (`G = ⊥`) and hence has pathwidth `0`. -/
theorem pathwidth_eq_zero_of_not_isMinor_fin_two {V : Type u} [Finite V]
    {F : SimpleGraph (Fin 2)} {G : SimpleGraph V} (hmin : ¬ IsMinor F G) : G.pathwidth = 0 := by
  by_cases h01 : F.Adj 0 1
  · have hF : F = completeGraph (Fin 2) := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact ⟨fun h ↦ (F.loopless.irrefl 0 h).elim, fun h ↦ (h rfl).elim⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ h01⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ h01.symm⟩
      · exact ⟨fun h ↦ (F.loopless.irrefl 1 h).elim, fun h ↦ (h rfl).elim⟩
    rw [hF] at hmin
    rw [eq_bot_iff_not_isMinor_completeGraph_fin2.mpr hmin, pathwidth_bot]
  · have hF : F = ⊥ := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact ⟨fun h ↦ (F.loopless.irrefl 0 h).elim, False.elim⟩
      · exact ⟨fun h ↦ (h01 h).elim, False.elim⟩
      · exact ⟨fun h ↦ (h01 h.symm).elim, False.elim⟩
      · exact ⟨fun h ↦ (F.loopless.irrefl 1 h).elim, False.elim⟩
    have hbot : G = ⊥ := by
      rcases subsingleton_or_nontrivial V with hss | hnt
      · exact eq_bot_iff.mpr fun u v hadj ↦ hadj.ne (Subsingleton.elim u v)
      · obtain ⟨u, v, huv⟩ := exists_pair_ne V
        let f : Fin 2 → V := fun | 0 => u | 1 => v
        have hinj : Function.Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j
          exacts [rfl, (huv hij).elim, (huv hij.symm).elim, rfl]
        have hfadj : ∀ ⦃i j : Fin 2⦄, F.Adj i j → G.Adj (f i) (f j) := by
          intro i j hadj
          rw [hF] at hadj
          exact hadj.elim
        exact (hmin (IsMinor.of_injective_of_adj hinj hfadj)).elim
    rw [hbot, pathwidth_bot]

/-- Compatibility alias for `SimpleGraph.pathwidth_eq_zero_of_not_isMinor_fin_two`. -/
theorem pathwidth_le_zero_of_not_isMinor_fin_two {V : Type u} [Finite V]
    {F : SimpleGraph (Fin 2)} {G : SimpleGraph V} (hmin : ¬ IsMinor F G) : G.pathwidth = 0 :=
  pathwidth_eq_zero_of_not_isMinor_fin_two hmin

/-- Sharpness of the `|V(F)| - 2` bound: for `2 ≤ m`, no `m`-vertex graph `F` on `Fin m` is a
minor of `completeGraph (Fin (m - 1))`, whose pathwidth equals `m - 2`. -/
theorem completeGraph_sub_one_not_isMinor_and_pathwidth_eq {m : ℕ} (hm : 2 ≤ m)
    (F : SimpleGraph (Fin m)) :
    ¬ IsMinor F (completeGraph (Fin (m - 1))) ∧
      (completeGraph (Fin (m - 1))).pathwidth = m - 2 := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin.natCard_le
    simp only [Nat.card_fin] at hle
    omega
  · rw [pathwidth_completeGraph_fin (m - 1)]
    omega

/-- Every acyclic simple graph `G` excludes the triangle `completeGraph (Fin 3)` as a minor. -/
theorem not_isMinor_completeGraph_fin_three_of_isAcyclic {V : Type u} {G : SimpleGraph V}
    (hG : G.IsAcyclic) : ¬ IsMinor (completeGraph (Fin 3)) G :=
  isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hG

/-- Sharpness of the acyclicity hypothesis: dropping acyclicity allows arbitrarily large
pathwidth even when excluding `completeGraph (Fin 3)`, witnessed by `completeTernaryTree k`. -/
theorem not_exists_bound_pathwidth_of_not_isAcyclic (B : ℕ) :
    ∃ k : ℕ, ¬ IsMinor (completeGraph (Fin 3)) (completeTernaryTree k) ∧
      B ≤ (completeTernaryTree k).pathwidth := by
  obtain ⟨k, hk⟩ := exists_le_pathwidth_completeTernaryTree B
  exact ⟨k, not_isMinor_completeGraph_fin_three_of_isAcyclic (isAcyclic_completeTernaryTree k), hk⟩

end BaseCasesAndSharpness

/-! ### Section 2: Tree Minor from Absence of a Vertex Crusade -/

section TreeMinorFromBlockage

private lemma connected_induce_singleton {V : Type v} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  have : Nonempty ({v} : Set V) := ⟨⟨v, Set.mem_singleton v⟩⟩
  refine Connected.mk fun x y ↦ ?_
  have hxy : x = y := Subtype.ext
    ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm)
  exact hxy ▸ Reachable.refl x

private lemma vertexFrontier_insert_eq_of_card_succ {V : Type v} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X : Finset V} {v : V} (hvX : v ∉ X)
    (hcard : (vertexFrontier G (insert v X)).card = (vertexFrontier G X).card + 1) :
    vertexFrontier G (insert v X) = insert v (vertexFrontier G X) := by
  have hvfr : v ∉ vertexFrontier G X := fun h ↦ hvX (vertexFrontier_subset G X h)
  refine Finset.eq_of_subset_of_card_le (vertexFrontier_insert_subset G v X) ?_
  rw [Finset.card_insert_of_notMem hvfr, hcard]

private lemma isMinorModel_prefix_step {W : Type u} {V : Type v} {T : SimpleGraph W}
    {G : SimpleGraph V} {k t : ℕ} (htk : t < k) (e : Fin k ↪ W)
    {X : Finset V} {B : Fin t → Set V} {j' : Fin t} {r₀ v : V}
    (hB : IsMinorModel (T.comap fun i : Fin t ↦ e ⟨i.val, lt_trans i.isLt htk⟩) G B)
    (hsub : ∀ i, B i ⊆ (X : Set V)) (hr₀ : r₀ ∈ B j') (hvX : v ∉ X) (hadj_v : G.Adj r₀ v)
    (huniq : ∀ l : Fin k, l.val < t → T.Adj (e l) (e ⟨t, htk⟩) →
      l = ⟨j'.val, lt_trans j'.isLt htk⟩) :
    IsMinorModel (T.comap fun i : Fin (t + 1) ↦ e ⟨i.val, lt_of_lt_of_le i.isLt htk⟩) G
      (fun i : Fin (t + 1) ↦ if h : i.val < t then B ⟨i.val, h⟩ else {v}) := by
  let B' : Fin (t + 1) → Set V := fun i ↦ if h : i.val < t then B ⟨i.val, h⟩ else {v}
  refine (isMinorModel_iff _ G B').mpr ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [B']
    split_ifs with h
    · exact hB.nonempty ⟨i.val, h⟩
    · exact ⟨v, Set.mem_singleton v⟩
  · intro i
    by_cases h : i.val < t
    · rw [show B' i = B ⟨i.val, h⟩ by simp [B', h]]
      exact hB.connected ⟨i.val, h⟩
    · rw [show B' i = {v} by simp [B', h]]
      exact connected_induce_singleton G v
  · intro i₁ i₂ hne
    by_cases h₁ : i₁.val < t <;> by_cases h₂ : i₂.val < t <;>
      simp only [B', h₁, h₂, ↓reduceDIte]
    · exact hB.disjoint fun heq ↦ hne (Fin.ext (congrArg (fun x : Fin t ↦ x.val) heq))
    · exact Set.disjoint_singleton_right.mpr fun hv ↦ hvX (hsub ⟨i₁.val, h₁⟩ hv)
    · exact Set.disjoint_singleton_left.mpr fun hv ↦ hvX (hsub ⟨i₂.val, h₂⟩ hv)
    · exact (hne (Fin.ext (by omega))).elim
  · intro i₁ i₂ hadj
    change T.Adj (e ⟨i₁.val, lt_of_lt_of_le i₁.isLt htk⟩)
      (e ⟨i₂.val, lt_of_lt_of_le i₂.isLt htk⟩) at hadj
    by_cases h₁ : i₁.val < t <;> by_cases h₂ : i₂.val < t
    · rcases hB.exists_adj (u := ⟨i₁.val, h₁⟩) (v := ⟨i₂.val, h₂⟩) hadj with
        ⟨x, hx, y, hy, hxy⟩
      exact ⟨x, by simp [B', h₁, hx], y, by simp [B', h₂, hy], hxy⟩
    · have hi₂ : i₂.val = t := by omega
      have hadj' : T.Adj (e ⟨i₁.val, lt_trans h₁ htk⟩) (e ⟨t, htk⟩) := by
        convert hadj using 2; exact Fin.ext hi₂.symm
      have heq : (⟨i₁.val, h₁⟩ : Fin t) = j' :=
        Fin.ext (congrArg (fun x : Fin k ↦ x.val) (huniq ⟨i₁.val, lt_trans h₁ htk⟩ h₁ hadj'))
      refine ⟨r₀, ?_, v, by simp [B', h₂], hadj_v⟩
      simp only [B', h₁, dite_true, heq]
      exact hr₀
    · have hi₁ : i₁.val = t := by omega
      have hadj' : T.Adj (e ⟨i₂.val, lt_trans h₂ htk⟩) (e ⟨t, htk⟩) := by
        convert hadj.symm using 2; exact Fin.ext hi₁.symm
      have heq : (⟨i₂.val, h₂⟩ : Fin t) = j' :=
        Fin.ext (congrArg (fun x : Fin k ↦ x.val) (huniq ⟨i₂.val, lt_trans h₂ htk⟩ h₂ hadj'))
      refine ⟨v, by simp [B', h₁], r₀, ?_, hadj_v.symm⟩
      simp only [B', h₂, dite_true, heq]
      exact hr₀
    · exact (hadj.ne (congrArg e (Fin.ext (by dsimp; omega)))).elim

private lemma isMinor_of_penultimate_extension {W : Type u} {V : Type v} [Fintype W]
    {T : SimpleGraph W} {G : SimpleGraph V} {k : ℕ} (hcard : Fintype.card W = k + 2)
    {e : Fin k ↪ W} {a b : W} {j₀ : Fin k} (ha_not : a ∉ Set.range e) (hb_not : b ∉ Set.range e)
    (hab : a ≠ b) {X : Finset V} {B : Fin k → Set V} (hB : IsMinorModel (T.comap e) G B)
    (hsub : ∀ i, B i ⊆ (X : Set V)) {r₀ x_a x_b : V} (hr₀ : r₀ ∈ B j₀)
    (hxa : x_a ∉ X) (hxb : x_b ∉ X) (hxab : x_a ≠ x_b)
    (hadj_a : ∀ w : W, T.Adj w a →
      (w = e j₀ ∧ G.Adj r₀ x_a) ∨ (w = b ∧ G.Adj x_b x_a))
    (hadj_b : ∀ w : W, T.Adj w b →
      (w = e j₀ ∧ G.Adj r₀ x_b) ∨ (w = a ∧ G.Adj x_a x_b)) :
    IsMinor T G := by
  classical
  have hcover : ∀ w : W, (∃ i : Fin k, e i = w) ∨ w = a ∨ w = b := by
    let S : Finset W := insert a (insert b (Finset.univ.image e))
    have hb_img : b ∉ Finset.univ.image e := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact hb_not
    have ha_img : a ∉ insert b (Finset.univ.image e) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
      exact ⟨hab, ha_not⟩
    have hScard : S.card = Fintype.card W := by
      rw [Finset.card_insert_of_notMem ha_img, Finset.card_insert_of_notMem hb_img,
        Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin, hcard]
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hScard
    intro w
    have hw : w ∈ S := hSuniv ▸ Finset.mem_univ w
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hw
    tauto
  let B_T : W → Set V := fun w ↦
    if h : ∃ i : Fin k, e i = w then B h.choose
    else if w = a then {x_a} else {x_b}
  have hBT_e : ∀ i : Fin k, B_T (e i) = B i := fun i ↦ by
    have h : ∃ j : Fin k, e j = e i := ⟨i, rfl⟩
    simp only [B_T, h, dite_true]
    exact congrArg B (e.injective h.choose_spec)
  have hBT_a : B_T a = {x_a} := by
    have h : ¬ ∃ i : Fin k, e i = a := ha_not
    simp [B_T, h]
  have hBT_b : B_T b = {x_b} := by
    have h : ¬ ∃ i : Fin k, e i = b := hb_not
    simp [B_T, h, hab.symm]
  have hstep_a : ∀ w : W, T.Adj w a → ∃ x ∈ B_T w, ∃ y ∈ B_T a, G.Adj x y := by
    intro w hwa
    rcases hadj_a w hwa with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨r₀, hBT_e j₀ ▸ hr₀, x_a, hBT_a ▸ Set.mem_singleton x_a, h⟩
    · exact ⟨x_b, hBT_b ▸ Set.mem_singleton x_b, x_a, hBT_a ▸ Set.mem_singleton x_a, h⟩
  have hstep_b : ∀ w : W, T.Adj w b → ∃ x ∈ B_T w, ∃ y ∈ B_T b, G.Adj x y := by
    intro w hwb
    rcases hadj_b w hwb with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨r₀, hBT_e j₀ ▸ hr₀, x_b, hBT_b ▸ Set.mem_singleton x_b, h⟩
    · exact ⟨x_a, hBT_a ▸ Set.mem_singleton x_a, x_b, hBT_b ▸ Set.mem_singleton x_b, h⟩
  refine ⟨B_T, (isMinorModel_iff T G B_T).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w
    rcases hcover w with ⟨i, rfl⟩ | rfl | rfl
    · exact hBT_e i ▸ hB.nonempty i
    · exact hBT_a ▸ ⟨x_a, Set.mem_singleton x_a⟩
    · exact hBT_b ▸ ⟨x_b, Set.mem_singleton x_b⟩
  · intro w
    rcases hcover w with ⟨i, rfl⟩ | rfl | rfl
    · exact hBT_e i ▸ hB.connected i
    · exact hBT_a ▸ connected_induce_singleton G x_a
    · exact hBT_b ▸ connected_induce_singleton G x_b
  · intro w₁ w₂ hne
    rcases hcover w₁ with ⟨i₁, rfl⟩ | rfl | rfl <;> rcases hcover w₂ with ⟨i₂, rfl⟩ | rfl | rfl
    · rw [hBT_e, hBT_e]; exact hB.disjoint fun h ↦ hne (congrArg e h)
    · rw [hBT_e, hBT_a]; exact Set.disjoint_singleton_right.mpr fun h ↦ hxa (hsub i₁ h)
    · rw [hBT_e, hBT_b]; exact Set.disjoint_singleton_right.mpr fun h ↦ hxb (hsub i₁ h)
    · rw [hBT_a, hBT_e]; exact Set.disjoint_singleton_left.mpr fun h ↦ hxa (hsub i₂ h)
    · exact (hne rfl).elim
    · rw [hBT_a, hBT_b]; exact Set.disjoint_singleton.mpr hxab
    · rw [hBT_b, hBT_e]; exact Set.disjoint_singleton_left.mpr fun h ↦ hxb (hsub i₂ h)
    · rw [hBT_b, hBT_a]; exact Set.disjoint_singleton.mpr hxab.symm
    · exact (hne rfl).elim
  · intro w₁ w₂ hadj
    rcases hcover w₂ with ⟨i₂, rfl⟩ | rfl | rfl
    · rcases hcover w₁ with ⟨i₁, rfl⟩ | rfl | rfl
      · rcases hB.exists_adj (u := i₁) (v := i₂) hadj with ⟨x, hx, y, hy, hxy⟩
        exact ⟨x, hBT_e i₁ ▸ hx, y, hBT_e i₂ ▸ hy, hxy⟩
      · rcases hstep_a (e i₂) hadj.symm with ⟨x, hx, y, hy, hxy⟩
        exact ⟨y, hy, x, hx, hxy.symm⟩
      · rcases hstep_b (e i₂) hadj.symm with ⟨x, hx, y, hy, hxy⟩
        exact ⟨y, hy, x, hx, hxy.symm⟩
    · exact hstep_a w₁ hadj
    · exact hstep_b w₁ hadj

/-- Every finite simple graph `G` without a vertex crusade of width `k` (`1 ≤ k`) contains every
`(k + 2)`-vertex tree `T` as a minor. -/
theorem IsTree.isMinor_of_not_hasVertexCrusade {W : Type u} {V : Type v}
    [Fintype W] [Fintype V] {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card W = k + 2)
    {T : SimpleGraph W} {G : SimpleGraph V} (hT : T.IsTree)
    (hnc : ¬ HasVertexCrusade G k) : IsMinor T G := by
  classical
  obtain ⟨e, a, b, j₀, ha_not, hb_not, hab, hord, htail⟩ :=
    PaperLib.SimpleGraph.IsTree.exists_penultimate_two_removal hk hcard hT
  let T_prefix : ∀ (t : ℕ), t ≤ k → SimpleGraph (Fin t) :=
    fun t ht ↦ T.comap fun i : Fin t ↦ e ⟨i.val, lt_of_lt_of_le i.isLt ht⟩
  let Good : Finset V → Prop := fun X ↦
    ∃ (t : ℕ) (ht : t ≤ k) (B : Fin t → Set V),
      IsTightVertexBlockage G k X ∧ (vertexFrontier G X).card = t ∧
        IsMinorModel (T_prefix t ht) G B ∧ (∀ i, B i ⊆ (X : Set V)) ∧
        ∀ i, (B i ∩ (vertexFrontier G X : Set V)).Nonempty
  have hGood_empty : Good ∅ :=
    ⟨0, Nat.zero_le k, Fin.elim0, isTightVertexBlockage_empty G k, by simp,
      (isMinorModel_iff _ G Fin.elim0).mpr
        ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  let S : Finset (Finset V) := Finset.univ.filter Good
  have hS_ne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGood_empty⟩⟩
  obtain ⟨X, hX_mem, hX_max⟩ := S.exists_max_image Finset.card hS_ne
  have hX_good : Good X := (Finset.mem_filter.mp hX_mem).2
  have hmax : ∀ Y : Finset V, Good Y → Y.card ≤ X.card := fun Y hY ↦
    hX_max Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩)
  rcases hX_good with ⟨t, ht, B, htight, hfr_card, hB, hsub, hfr⟩
  have hX_reach : IsVertexBlockageReachable G k X := (isTightVertexBlockage_iff.mp htight).1
  have hX_ne_univ : X ≠ Finset.univ := fun huniv ↦
    hnc ((isVertexBlockageReachable_univ_iff G k).mp (huniv ▸ hX_reach))
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · obtain ⟨v, hvX⟩ : ∃ v : V, v ∉ X := by
      by_contra hall
      push Not at hall
      exact hX_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
    set X' : Finset V := insert v X
    have hX_lt : X.card < X'.card := by rw [Finset.card_insert_of_notMem hvX]; omega
    have hfrX'_le : (vertexFrontier G X').card ≤ 1 := by
      have h1 : (vertexFrontier G X').card ≤ (vertexFrontier G X).card + 1 :=
        card_vertexFrontier_insert_le G v X
      omega
    have hX'_reach : IsVertexBlockageReachable G k X' := hX_reach.insert v (hfrX'_le.trans hk)
    by_cases hY0 : ∃ Y : Finset V,
        IsVertexBlockageReachable G k Y ∧ X' ⊆ Y ∧ (vertexFrontier G Y).card = 0
    · obtain ⟨Y, hY, hX'Y, hYcard⟩ := hY0
      have hGoodY : Good Y :=
        ⟨0, Nat.zero_le k, Fin.elim0,
          isTightVertexBlockage_of_card_vertexFrontier_eq_zero hY hYcard,
          hYcard, (isMinorModel_iff _ G Fin.elim0).mpr
            ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      have := hmax Y hGoodY
      have := Finset.card_le_card hX'Y
      omega
    · push Not at hY0
      have hge1 : ∀ Y : Finset V, IsVertexBlockageReachable G k Y → X' ⊆ Y →
          1 ≤ (vertexFrontier G Y).card := fun Y hY hX'Y ↦ Nat.pos_of_ne_zero (hY0 Y hY hX'Y)
      have hfrX'_eq : (vertexFrontier G X').card = 1 :=
        le_antisymm hfrX'_le (hge1 X' hX'_reach Finset.Subset.rfl)
      have hX'_tight : IsTightVertexBlockage G k X' :=
        isTightVertexBlockage_iff.mpr ⟨hX'_reach, fun Y hY hX'Y ↦ hfrX'_eq.symm ▸ hge1 Y hY hX'Y⟩
      have hfr_eq : vertexFrontier G X' = insert v (vertexFrontier G X) :=
        vertexFrontier_insert_eq_of_card_succ hvX (by rw [hfrX'_eq, hfr_card])
      have hB' : IsMinorModel (T_prefix 1 hk) G (fun _ : Fin 1 ↦ {v}) :=
        (isMinorModel_iff _ G _).mpr
          ⟨fun _ ↦ ⟨v, Set.mem_singleton v⟩, fun _ ↦ connected_induce_singleton G v,
            fun i j hne ↦ (hne (Subsingleton.elim i j)).elim,
            fun i j hadj ↦ (hadj.ne (Subsingleton.elim i j)).elim⟩
      have hGoodX' : Good X' :=
        ⟨1, hk, fun _ ↦ {v}, hX'_tight, hfrX'_eq, hB',
          fun _ ↦ Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr (Finset.mem_insert_self v X)),
          fun _ ↦ ⟨v, Set.mem_singleton v,
            Finset.mem_coe.mpr (hfr_eq.symm ▸ Finset.mem_insert_self v _)⟩⟩
      exact (not_lt_of_ge (hmax X' hGoodX') hX_lt).elim
  · rcases lt_or_eq_of_le ht with htk | hteq
    · obtain ⟨j, hj_lt, _, huniq⟩ := hord ⟨t, htk⟩ ht_pos
      let j' : Fin t := ⟨j.val, hj_lt⟩
      obtain ⟨r₀, hr₀B, hr₀fr⟩ := hfr j'
      obtain ⟨_, v, hvX, hadj_v⟩ := mem_vertexFrontier_iff.mp (Finset.mem_coe.mp hr₀fr)
      set X' : Finset V := insert v X
      have hX_lt : X.card < X'.card := by rw [Finset.card_insert_of_notMem hvX]; omega
      have hfrX'_le : (vertexFrontier G X').card ≤ t + 1 := by
        have h1 : (vertexFrontier G X').card ≤ (vertexFrontier G X).card + 1 :=
          card_vertexFrontier_insert_le G v X
        omega
      have hX'_reach : IsVertexBlockageReachable G k X' :=
        hX_reach.insert v (hfrX'_le.trans htk)
      by_cases hYt : ∃ Y : Finset V,
          IsVertexBlockageReachable G k Y ∧ X' ⊆ Y ∧ (vertexFrontier G Y).card ≤ t
      · obtain ⟨Y, hY, hX'Y, hYle⟩ := hYt
        have hXY : X ⊆ Y := (Finset.subset_insert v X).trans hX'Y
        obtain ⟨hYtight, hYcard⟩ := htight.of_subset_card_le hY hXY (by omega)
        obtain ⟨B', hB', hB'sub, hB'fr⟩ := htight.exists_minorModel_extension hY hXY hYcard
          (by rw [Fintype.card_fin, hfr_card]) hB hsub hfr
        have hGoodY : Good Y := ⟨t, ht, B', hYtight, hYcard.trans hfr_card, hB', hB'sub, hB'fr⟩
        have := hmax Y hGoodY
        have := Finset.card_le_card hX'Y
        omega
      · push Not at hYt
        have hge : ∀ Y : Finset V, IsVertexBlockageReachable G k Y → X' ⊆ Y →
            t + 1 ≤ (vertexFrontier G Y).card := fun Y hY hX'Y ↦ hYt Y hY hX'Y
        have hfrX'_eq : (vertexFrontier G X').card = t + 1 :=
          le_antisymm hfrX'_le (hge X' hX'_reach Finset.Subset.rfl)
        have hX'_tight : IsTightVertexBlockage G k X' :=
          isTightVertexBlockage_iff.mpr ⟨hX'_reach, fun Y hY hX'Y ↦ hfrX'_eq.symm ▸ hge Y hY hX'Y⟩
        have hfr_eq : vertexFrontier G X' = insert v (vertexFrontier G X) :=
          vertexFrontier_insert_eq_of_card_succ hvX (by rw [hfrX'_eq, hfr_card])
        let B' : Fin (t + 1) → Set V := fun i ↦ if h : i.val < t then B ⟨i.val, h⟩ else {v}
        have hB' : IsMinorModel (T_prefix (t + 1) htk) G B' :=
          isMinorModel_prefix_step htk e hB hsub hr₀B hvX hadj_v fun l hl hadj ↦
            (huniq l hl hadj).trans (Fin.ext rfl)
        have hGoodX' : Good X' := by
          refine ⟨t + 1, htk, B', hX'_tight, hfrX'_eq, hB', ?_, ?_⟩
          · intro i
            dsimp only [B']
            split_ifs with h
            · exact (hsub ⟨i.val, h⟩).trans
                (Finset.coe_subset.mpr (Finset.subset_insert v X))
            · exact Set.singleton_subset_iff.mpr
                (Finset.mem_coe.mpr (Finset.mem_insert_self v X))
          · intro i
            dsimp only [B']
            split_ifs with h
            · obtain ⟨u, huB, hufr⟩ := hfr ⟨i.val, h⟩
              exact ⟨u, huB, Finset.mem_coe.mpr
                (hfr_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_coe.mp hufr))⟩
            · exact ⟨v, Set.mem_singleton v,
                Finset.mem_coe.mpr (hfr_eq.symm ▸ Finset.mem_insert_self v _)⟩
        exact (not_lt_of_ge (hmax X' hGoodX') hX_lt).elim
    · rcases hteq.symm with rfl
      obtain ⟨r₀, hr₀B, hr₀fr⟩ := hfr j₀
      obtain ⟨_, v, hvX, hadj_v⟩ := mem_vertexFrontier_iff.mp (Finset.mem_coe.mp hr₀fr)
      set X' : Finset V := insert v X
      have hX_lt : X.card < X'.card := by rw [Finset.card_insert_of_notMem hvX]; omega
      by_cases hle : (vertexFrontier G X').card ≤ k
      · have hX'_reach : IsVertexBlockageReachable G k X' := hX_reach.insert v hle
        obtain ⟨hX'_tight, hX'_card⟩ :=
          htight.of_subset_card_le hX'_reach (Finset.subset_insert v X) (by omega)
        obtain ⟨B', hB', hB'sub, hB'fr⟩ := htight.exists_minorModel_extension hX'_reach
          (Finset.subset_insert v X) hX'_card (by rw [Fintype.card_fin, hfr_card]) hB hsub hfr
        have hGoodX' : Good X' :=
          ⟨k, le_rfl, B', hX'_tight, hX'_card.trans hfr_card, hB', hB'sub, hB'fr⟩
        exact (not_lt_of_ge (hmax X' hGoodX') hX_lt).elim
      · have hfrX'_le : (vertexFrontier G X').card ≤ (vertexFrontier G X).card + 1 :=
          card_vertexFrontier_insert_le G v X
        have hfrX'_eq : (vertexFrontier G X').card = (vertexFrontier G X).card + 1 := by omega
        have hfr_eq : vertexFrontier G X' = insert v (vertexFrontier G X) :=
          vertexFrontier_insert_eq_of_card_succ hvX hfrX'_eq
        have hr₀_fr' : r₀ ∈ vertexFrontier G X' :=
          hfr_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_coe.mp hr₀fr)
        have hv_fr' : v ∈ vertexFrontier G X' :=
          hfr_eq.symm ▸ Finset.mem_insert_self v _
        obtain ⟨_, v₂, hv₂X', hadj_v₂⟩ := mem_vertexFrontier_iff.mp hr₀_fr'
        obtain ⟨_, w₂, hw₂X', hadj_w₂⟩ := mem_vertexFrontier_iff.mp hv_fr'
        have hv₂X : v₂ ∉ X := fun h ↦ hv₂X' (Finset.mem_insert_of_mem h)
        have hv₂v : v ≠ v₂ := fun h ↦ hv₂X' (h ▸ Finset.mem_insert_self v X)
        have hw₂X : w₂ ∉ X := fun h ↦ hw₂X' (Finset.mem_insert_of_mem h)
        have hw₂v : v ≠ w₂ := fun h ↦ hw₂X' (h ▸ Finset.mem_insert_self v X)
        have hB_e : IsMinorModel (T.comap e) G B := hB
        rcases htail with htwin | ⟨ha_adj, hb_adj⟩
        · exact isMinor_of_penultimate_extension hcard ha_not hb_not hab hB_e hsub hr₀B
            hvX hv₂X hv₂v
            (fun w hwa ↦ Or.inl ⟨(htwin w).1.mp hwa, hadj_v⟩)
            (fun w hwb ↦ Or.inl ⟨(htwin w).2.mp hwb, hadj_v₂⟩)
        · exact isMinor_of_penultimate_extension hcard ha_not hb_not hab hB_e hsub hr₀B
            hvX hw₂X hw₂v
            (fun w hwa ↦ (ha_adj w).mp hwa |>.elim
              (fun h ↦ Or.inl ⟨h, hadj_v⟩) (fun h ↦ Or.inr ⟨h, hadj_w₂.symm⟩))
            (fun w hwb ↦ Or.inr ⟨(hb_adj w).mp hwb, hadj_w₂⟩)

end TreeMinorFromBlockage

/-! ### Section 3: Bienstock–Robertson–Seymour–Thomas Forest Exclusion Theorem -/

section ForestExclusionTheorem

/-- **Bienstock–Robertson–Seymour–Thomas Forest Exclusion Theorem**: every finite simple graph
`G` on `Fin n` excluding a finite forest `F` on `Fin m` as a minor has pathwidth at most
`m - 2`.

Citation: Daniel Bienstock, Neil Robertson, Paul D. Seymour, and Robin Thomas,
*Quickly excluding a forest*, *J. Combin. Theory Ser. B* **52** (1991), no. 2, 274–283,
Theorem (2.1). -/
theorem pathwidth_le_of_not_isMinor_isAcyclic_fin {m n : ℕ}
    {F : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (hF : F.IsAcyclic)
    (hmin : ¬ IsMinor F G) : G.pathwidth ≤ m - 2 := by
  match m with
  | 0 => exact (hmin (isMinor_fin_zero G F)).elim
  | 1 => rw [pathwidth_eq_zero_of_not_isMinor_fin_one hmin]
  | 2 => rw [pathwidth_eq_zero_of_not_isMinor_fin_two hmin]
  | k' + 3 =>
    obtain ⟨T, hFT, hT⟩ := exists_isTree_ge_of_isAcyclic hF
    have hminT : ¬ IsMinor T G := fun h ↦
      hmin ((IsMinor.of_injective_of_adj Function.injective_id fun _ _ hadj ↦ hFT hadj).trans h)
    have hcrus : HasVertexCrusade G (k' + 1) := by
      by_contra hnc
      exact hminT (hT.isMinor_of_not_hasVertexCrusade (Nat.succ_pos k') (Fintype.card_fin _) hnc)
    exact pathwidth_le_iff.mpr hcrus.hasPathwidthLe

/-- Universe-polymorphic excluded-forest pathwidth bound: every finite simple graph `G` on
`V : Type v` excluding a finite forest `F` on `W : Type u` as a minor has pathwidth at most
`Nat.card W - 2`. -/
theorem IsAcyclic.pathwidth_le_of_not_isMinor {W : Type u} {V : Type v} [Finite W] [Finite V]
    {F : SimpleGraph W} {G : SimpleGraph V} (hF : F.IsAcyclic) (hmin : ¬ IsMinor F G) :
    G.pathwidth ≤ Nat.card W - 2 := by
  let eF : F.comap (Finite.equivFin W).symm ≃g F := Iso.comap (Finite.equivFin W).symm F
  let eG : G.comap (Finite.equivFin V).symm ≃g G := Iso.comap (Finite.equivFin V).symm G
  have hF' : (F.comap (Finite.equivFin W).symm).IsAcyclic := eF.isAcyclic_iff.mpr hF
  have hmin' : ¬ IsMinor (F.comap (Finite.equivFin W).symm) (G.comap (Finite.equivFin V).symm) :=
    fun h ↦ hmin ((eF.isMinor_congr_left.trans eG.isMinor_congr_right).mp h)
  rw [← eG.pathwidth_eq]
  exact pathwidth_le_of_not_isMinor_isAcyclic_fin hF' hmin'

/-- Bounded-width path decomposition form of the excluded-forest theorem: every finite simple
graph `G` on `V : Type v` excluding a finite forest `F` on `W : Type u` as a minor satisfies
`G.HasPathwidthLe (Nat.card W - 2)`. -/
theorem IsAcyclic.hasPathwidthLe_of_not_isMinor {W : Type u} {V : Type v} [Finite W] [Finite V]
    {F : SimpleGraph W} {G : SimpleGraph V} (hF : F.IsAcyclic) (hmin : ¬ IsMinor F G) :
    G.HasPathwidthLe (Nat.card W - 2) :=
  pathwidth_le_iff.mp (hF.pathwidth_le_of_not_isMinor hmin)

/-- Non-dot-notation excluded-forest pathwidth bound: every finite simple graph `G` on
`V : Type v` excluding a finite forest `F` on `W : Type u` as a minor has pathwidth at most
`Nat.card W - 2`. -/
theorem pathwidth_le_of_not_isMinor_forest {W : Type u} {V : Type v} [Finite W] [Finite V]
    {F : SimpleGraph W} {G : SimpleGraph V} (hF : F.IsAcyclic) (hmin : ¬ IsMinor F G) :
    G.pathwidth ≤ Nat.card W - 2 :=
  hF.pathwidth_le_of_not_isMinor hmin

/-- Pathwidth bound for excluding a complete ternary tree: every finite simple graph `G` on
`V : Type u` excluding `completeTernaryTree k` as a minor has pathwidth at most
`3 * (2 ^ k - 1) - 1`. -/
theorem pathwidth_le_of_not_isMinor_completeTernaryTree {k : ℕ} {V : Type u}
    [Finite V] {G : SimpleGraph V} (hmin : ¬ IsMinor (completeTernaryTree k) G) :
    G.pathwidth ≤ 3 * (2 ^ k - 1) - 1 := by
  have h := (isAcyclic_completeTernaryTree k).pathwidth_le_of_not_isMinor hmin
  rw [Nat.card_eq_fintype_card, card_completeTernaryTreeVert] at h
  omega

/-- Compatibility alias for `SimpleGraph.pathwidth_le_of_not_isMinor_completeTernaryTree`. -/
theorem IsAcyclic.pathwidth_le_of_not_isMinor_completeTernaryTree {k : ℕ} {V : Type u}
    [Finite V] {G : SimpleGraph V} (hmin : ¬ IsMinor (completeTernaryTree k) G) :
    G.pathwidth ≤ 3 * (2 ^ k - 1) - 1 :=
  SimpleGraph.pathwidth_le_of_not_isMinor_completeTernaryTree hmin

end ForestExclusionTheorem

end SimpleGraph
