module

public import PaperLib.Combinatorics.BoundedExpansion.FraternalAugmentation
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rooted Forest Dichotomy along Transitive Fraternal Augmentations

This module establishes the step-index bound `Digraph.tfaStepBound`, acyclically oriented cliques
(`Digraph.HasAcyclicClique`), and the rooted forest / acyclic-clique dichotomy along `1`-indexed
transitive fraternal augmentation sequences:

1. **Step bound and acyclic cliques (`Digraph.tfaStepBound`, `Digraph.HasAcyclicClique`)**:
   monotonicity, induced lifting, and step recurrence `N(p, t + 1) = N(p, t) + 2 + ⌈log₂ p⌉`.
2. **Rooted forest and rooted tree dichotomy (`lem:pt` & `lem:p`)**:
   at step `N = tfaStepBound p D.toSimpleGraphInclusive.treedepth`, `seq N` either includes an
   acyclically oriented clique of size `p` or includes the directed closure of a spanning rooted
   forest `Y` covering `D.toSimpleGraphInclusive`
   (`Digraph.IsTransFratAugSeq.hasAcyclicClique_or_exists_isRootedForest`, specializing to
   `Y.IsRootedTree` on nonempty connected graphs via
   `Digraph.IsRootedForest.isRootedTree_of_connected`), together with the threshold dichotomy at
   `R(p) = tfaStepBound p p` (`Digraph.IsTransFratAugSeq.hasAcyclicClique_or_treedepth_lt`).

## Main declarations

- `Digraph.tfaStepBound`, `Digraph.HasAcyclicClique`,
  `Digraph.IsRootedForest.isRootedTree_of_connected`
- `Digraph.IsTransFratAugSeq.hasAcyclicClique_or_exists_isRootedForest`,
  `Digraph.IsTransFratAugSeq.hasAcyclicClique_or_exists_isRootedTree`,
  `Digraph.IsTransFratAugSeq.hasAcyclicClique_or_treedepth_lt`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section FraternalForestDichotomy

private lemma toSimpleGraphInclusive_induce_aux {V : Type*} (D : Digraph V) (S : Set V) :
    (D.induce S).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce S := by
  ext x y
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, induce_adj,
    SimpleGraph.induce_adj, ne_eq, Subtype.ext_iff]

/-- The step-index function `N(p, t) = 1 + (t - 1) * (2 + ⌈log₂ p⌉)` governing transitive fraternal
augmentation extraction of $p$-centered colorings. -/
def tfaStepBound (p t : ℕ) : ℕ :=
  1 + (t - 1) * (2 + Nat.clog 2 p)

/-- Definitional unfolding of `Digraph.tfaStepBound`. -/
lemma tfaStepBound_def (p t : ℕ) :
    tfaStepBound p t = 1 + (t - 1) * (2 + Nat.clog 2 p) := rfl

/-- At tree-depth `0`, `tfaStepBound p 0 = 1`. -/
@[simp]
theorem tfaStepBound_zero_right (p : ℕ) : tfaStepBound p 0 = 1 := by
  simp [tfaStepBound]

/-- At tree-depth `1`, `tfaStepBound p 1 = 1`. -/
@[simp]
theorem tfaStepBound_one_right (p : ℕ) : tfaStepBound p 1 = 1 := by
  simp [tfaStepBound]

/-- The step bound `tfaStepBound p t` is always at least `1`. -/
theorem one_le_tfaStepBound (p t : ℕ) : 1 ≤ tfaStepBound p t := by
  rw [tfaStepBound_def]
  omega

/-- Recurrence `tfaStepBound p (t + 1) = tfaStepBound p t + 2 + Nat.clog 2 p` for `1 ≤ t`. -/
theorem tfaStepBound_succ (p : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    tfaStepBound p (t + 1) = tfaStepBound p t + 2 + Nat.clog 2 p := by
  rw [tfaStepBound_def, tfaStepBound_def]
  have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
  rw [hsub, Nat.add_mul, one_mul]
  omega

/-- Monotonicity of `tfaStepBound p t` in the tree-depth parameter `t`. -/
theorem tfaStepBound_mono_right (p : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    tfaStepBound p t₁ ≤ tfaStepBound p t₂ := by
  rw [tfaStepBound_def, tfaStepBound_def]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h 1)) 1

/-- A digraph `D : Digraph V` *includes an acyclically oriented clique of size `p`* if there exist a
`p`-element subset `S : Set V` and an acyclic tournament `T : Digraph S` with `T ≤ D.induce S`. -/
def HasAcyclicClique {V : Type*} (D : Digraph V) (p : ℕ) : Prop :=
  ∃ (S : Set V) (T : Digraph S), S.ncard = p ∧ T ≤ D.induce S ∧ T.IsTournament ∧ T.IsAcyclic

/-- Definitional unfolding of `Digraph.HasAcyclicClique`. -/
lemma hasAcyclicClique_def {V : Type*} (D : Digraph V) (p : ℕ) :
    D.HasAcyclicClique p =
      ∃ (S : Set V) (T : Digraph S),
        S.ncard = p ∧ T ≤ D.induce S ∧ T.IsTournament ∧ T.IsAcyclic :=
  rfl

/-- Every digraph includes an acyclic clique of size `0`. -/
@[simp]
theorem hasAcyclicClique_zero {V : Type*} (D : Digraph V) : D.HasAcyclicClique 0 := by
  refine ⟨∅, ⊥, Set.ncard_empty V, bot_le, ?_, isAcyclic_bot⟩
  rw [isTournament_iff_isLoopless_and_forall_ne]
  exact ⟨fun x ↦ x.2.elim, fun x ↦ x.2.elim⟩

/-- Every digraph on a nonempty vertex type includes an acyclic clique of size `1`. -/
theorem hasAcyclicClique_one_of_nonempty {V : Type*} [Nonempty V] (D : Digraph V) :
    D.HasAcyclicClique 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨{v₀}, ⊥, Set.ncard_singleton v₀, bot_le, ?_, isAcyclic_bot⟩
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun _ h ↦ h.elim, fun x y hne ↦ ?_⟩
  have hx : x.1 = v₀ := x.2
  have hy : y.1 = v₀ := y.2
  exact (hne (Subtype.ext (hx.trans hy.symm))).elim

/-- Monotonicity of `HasAcyclicClique` under spanning subdigraph inclusion. -/
theorem HasAcyclicClique.mono {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {p : ℕ}
    (h : D₁.HasAcyclicClique p) : D₂.HasAcyclicClique p := by
  obtain ⟨S, T, hcard, hT, hTour, hAc⟩ := h
  refine ⟨S, T, hcard, hT.trans fun x y hxy ↦ ?_, hTour, hAc⟩
  exact induce_adj.mpr (hle (induce_adj.mp hxy))

/-- Lifting `HasAcyclicClique` from an induced subdigraph `D.induce U` to `D`. -/
theorem HasAcyclicClique.of_induce {V : Type*} {D : Digraph V} {U : Set V} {p : ℕ}
    (h : (D.induce U).HasAcyclicClique p) : D.HasAcyclicClique p := by
  obtain ⟨S, T, hcard, hT, hTour, hAc⟩ := h
  let S' : Set V := Subtype.val '' S
  have hcard' : S'.ncard = p := by
    rw [Set.ncard_image_of_injective S Subtype.val_injective, hcard]
  let e : S' ≃ S := (Equiv.Set.image Subtype.val S Subtype.val_injective).symm
  let φ : T.Iso ⟨fun x y : S' ↦ T.Adj (e x) (e y)⟩ :=
    { toEquiv := e.symm
      map_rel_iff' := by intro a b; simp [e] }
  let T' : Digraph S' := ⟨fun x y : S' ↦ T.Adj (e x) (e y)⟩
  have hT'_le : T' ≤ D.induce S' := by
    intro x y hxy
    have hadj_U : ((D.induce U).induce S).Adj (e x) (e y) := hT hxy
    have hadj_DU : (D.induce U).Adj (e x).1 (e y).1 := induce_adj.mp hadj_U
    have hadj_D : D.Adj (e x).1.1 (e y).1.1 := induce_adj.mp hadj_DU
    have hx_eq : (e x).1.1 = x.1 := by
      have h1 := Equiv.apply_symm_apply (Equiv.Set.image Subtype.val S Subtype.val_injective) x
      exact congrArg Subtype.val h1
    have hy_eq : (e y).1.1 = y.1 := by
      have h1 := Equiv.apply_symm_apply (Equiv.Set.image Subtype.val S Subtype.val_injective) y
      exact congrArg Subtype.val h1
    rw [hx_eq, hy_eq] at hadj_D
    exact induce_adj.mpr hadj_D
  exact ⟨S', T', hcard', hT'_le, φ.isTournament_iff.mp hTour, φ.isAcyclic_iff.mp hAc⟩

/-- If a spanning rooted forest `Y` covers a connected graph `G` (`G ≤ Y.forestClosure`), then `Y`
is a rooted tree (`Y.IsRootedTree`). -/
theorem IsRootedForest.isRootedTree_of_connected {V : Type*} {G : SimpleGraph V}
    {Y : Digraph V} (hY : Y.IsRootedForest) (hG : G.Connected) (hcov : G ≤ Y.forestClosure) :
    Y.IsRootedTree := by
  have hreach_rtg : ∀ {a b : V}, ReflTransGen Y.Adj a b →
      Y.toSimpleGraphInclusive.Reachable a b := by
    intro a b hab
    induction hab with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x z _ hxz ih =>
      have hadj : Y.toSimpleGraphInclusive.Adj x z :=
        ⟨hY.isOriented.isLoopless.ne_of_adj hxz, .inl hxz⟩
      exact ih.trans hadj.reachable
  have hreach_G : ∀ {u v : V}, G.Adj u v → Y.toSimpleGraphInclusive.Reachable u v := by
    intro u v huv
    rcases (Y.forestClosure_adj.mp (hcov huv)).2 with h1 | h2
    · exact hreach_rtg h1
    · exact (hreach_rtg h2).symm
  have hwalk_G : ∀ {x y : V}, G.Walk x y → Y.toSimpleGraphInclusive.Reachable x y := by
    intro x y w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hreach_G hadj).trans ih
  have hconn_Y : Y.toSimpleGraphInclusive.Connected :=
    { preconnected := fun x y ↦ by obtain ⟨w⟩ := hG x y; exact hwalk_G w
      nonempty := hG.nonempty }
  rw [isRootedTree_def, isOrientedTree_def]
  exact ⟨⟨hY.isOriented, ⟨hconn_Y, hY.isOrientedForest.isAcyclic_toSimpleGraphInclusive⟩⟩, hY.2⟩

/-- Transitivity path-doubling along a `1`-indexed transitive fraternal augmentation sequence: along
any injective sequence `P : Fin (ℓ + 1) → V` whose consecutive arcs lie in `seq K` (`1 ≤ K`), every
pair `a < b` with `b.1 - a.1 ≤ 2 ^ j` satisfies `(seq (K + j)).Adj (P a) (P b)`. -/
private lemma path_doubling_aux {V : Type*} {D : Digraph V} {seq : ℕ → Digraph V}
    (hseq : D.IsTransFratAugSeq seq) {K ℓ : ℕ} (hK : 1 ≤ K) {P : Fin (ℓ + 1) → V}
    (hinj : Function.Injective P)
    (hstep : ∀ m : Fin ℓ, (seq K).Adj (P m.castSucc) (P m.succ)) :
    ∀ (j : ℕ) {a b : Fin (ℓ + 1)}, a < b → b.1 - a.1 ≤ 2 ^ j →
      (seq (K + j)).Adj (P a) (P b) := by
  have hseq_un := (D.isTransFratAugSeq_def seq) ▸ hseq
  intro j
  induction j with
  | zero =>
    intro a b hab hdiff
    have hb_eq : b.1 = a.1 + 1 := by change a.1 < b.1 at hab; simp at hdiff; omega
    let m : Fin ℓ := ⟨a.1, by have := b.isLt; omega⟩
    have ha_m : m.castSucc = a := Fin.ext rfl
    have hb_m : m.succ = b := Fin.ext (by dsimp [m]; omega)
    rw [← ha_m, ← hb_m, Nat.add_zero]
    exact hstep m
  | succ j ih =>
    intro a b hab hdiff
    have hstep_tfa := (seq (K + j)).isOneTransFratAug_def (seq (K + j + 1)) ▸
      hseq_un.2 (K + j) (by omega)
    by_cases hle : b.1 - a.1 ≤ 2 ^ j
    · exact hstep_tfa.1 (ih hab hle)
    · let mid : Fin (ℓ + 1) := ⟨a.1 + 2 ^ j, by have := b.isLt; omega⟩
      have hamid : a < mid := by
        change a.1 < a.1 + 2 ^ j
        have : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
        omega
      have hmidb : mid < b := by change a.1 + 2 ^ j < b.1; omega
      have h1 : (seq (K + j)).Adj (P a) (P mid) := ih hamid (by dsimp [mid]; omega)
      have h2 : (seq (K + j)).Adj (P mid) (P b) :=
        ih hmidb (by dsimp [mid]; rw [pow_succ] at hdiff; omega)
      have hne : P a ≠ P b := fun heq ↦ hab.ne (hinj heq)
      exact hstep_tfa.2.1 hne h1 h2

/-- Root-to-vertex ancestor chain in a finite out-forest `Y`. -/
private lemma outForest_ancestor_chain_aux {V : Type*} [Finite V] {Y : Digraph V}
    (hY : Y.IsOutForest) (v : V) :
    ∃ (ℓ : ℕ) (P : Fin (ℓ + 1) → V),
      Y.IsDirPath P ∧ Y.IsSource (P 0) ∧ P (Fin.last ℓ) = v ∧
        Set.range P = {u : V | ReflTransGen Y.Adj u v} ∧ ℓ + 1 = Y.rootedHeight v := by
  classical
  have hmain : ∀ (h : ℕ) (w : V), Y.rootedHeight w = h →
      ∃ (ℓ : ℕ) (P : Fin (ℓ + 1) → V),
        Y.IsDirPath P ∧ Y.IsSource (P 0) ∧ P (Fin.last ℓ) = w ∧
          Set.range P = {u : V | ReflTransGen Y.Adj u w} ∧ ℓ + 1 = h := by
    intro h
    induction h using Nat.strong_induction_on with
    | ind h ih =>
      intro w hw
      by_cases hsrc : Y.IsSource w
      · have hset : {u : V | ReflTransGen Y.Adj u w} = {w} := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun huw ↦ hsrc.eq_of_reflTransGen huw, fun h_eq ↦ h_eq ▸ ReflTransGen.refl⟩
        have hh1 : h = 1 := by
          rw [← hw, Y.rootedHeight_def, hset, Set.ncard_singleton]
        refine ⟨0, fun _ ↦ w, ?_, hsrc, rfl, ?_, by omega⟩
        · rw [Y.isDirPath_def]
          exact ⟨fun a b _ ↦ Fin.ext (by omega), fun a ↦ a.elim0⟩
        · rw [hset]
          ext u
          simp
      · rw [Y.isSource_def] at hsrc
        push Not at hsrc
        obtain ⟨u, huw⟩ := hsrc
        have hlt : Y.rootedHeight u < h := by
          rw [← hw]
          exact hY.isAcyclic.rootedHeight_lt_of_reflTransGen_ne
            (ReflTransGen.single huw) (hY.isLoopless.ne_of_adj huw)
        obtain ⟨ℓ₀, P₀, hP₀_path, hP₀_src, hP₀_last, hP₀_rng, hP₀_len⟩ :=
          ih (Y.rootedHeight u) hlt u rfl
        have hw_not_mem : ∀ i : Fin (ℓ₀ + 1), P₀ i ≠ w := by
          intro i hi_eq
          have hw_in : w ∈ Set.range P₀ := ⟨i, hi_eq⟩
          rw [hP₀_rng] at hw_in
          exact hY.isAcyclic w (TransGen.tail' hw_in huw)
        let P : Fin (ℓ₀ + 1 + 1) → V := fun i ↦
          if hi : i.1 < ℓ₀ + 1 then P₀ ⟨i.1, hi⟩ else w
        have hP₀_un := (Y.isDirPath_def P₀) ▸ hP₀_path
        have hP_path : Y.IsDirPath P := by
          rw [Y.isDirPath_def]
          refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
          · by_cases h1 : i.1 < ℓ₀ + 1 <;> by_cases h2 : j.1 < ℓ₀ + 1
            · simp only [P, h1, h2, ↓reduceDIte] at hij
              exact Fin.ext (Fin.mk.inj_iff.mp (hP₀_un.1 hij))
            · simp only [P, h1, h2, ↓reduceDIte] at hij
              exact (hw_not_mem ⟨i.1, h1⟩ hij).elim
            · simp only [P, h1, h2, ↓reduceDIte] at hij
              exact (hw_not_mem ⟨j.1, h2⟩ hij.symm).elim
            · exact Fin.ext (by omega)
          · by_cases hi : i.1 < ℓ₀
            · have hc : i.castSucc.1 < ℓ₀ + 1 := by simp only [Fin.val_castSucc]; omega
              have hs : i.succ.1 < ℓ₀ + 1 := by simp only [Fin.val_succ]; omega
              simp only [P, hc, hs, ↓reduceDIte]
              exact hP₀_un.2 ⟨i.1, hi⟩
            · have hi_eq : i.1 = ℓ₀ := by omega
              have hc : i.castSucc.1 < ℓ₀ + 1 := by simp only [Fin.val_castSucc]; omega
              have hs : ¬ (i.succ.1 < ℓ₀ + 1) := by simp only [Fin.val_succ]; omega
              simp only [P, hc, hs, ↓reduceDIte]
              have hl : (⟨i.castSucc.1, hc⟩ : Fin (ℓ₀ + 1)) = Fin.last ℓ₀ := Fin.ext hi_eq
              rw [hl, hP₀_last]
              exact huw
        have hP0 : P 0 = P₀ 0 := by
          have h0 : (0 : Fin (ℓ₀ + 1 + 1)).1 < ℓ₀ + 1 := by simp
          simp only [P, h0, ↓reduceDIte]
          rfl
        have hPlast : P (Fin.last (ℓ₀ + 1)) = w := by
          have hnl : ¬ ((Fin.last (ℓ₀ + 1)).1 < ℓ₀ + 1) := by simp
          simp only [P, hnl, ↓reduceDIte]
        have hrng : Set.range P = {z : V | ReflTransGen Y.Adj z w} := by
          ext z
          simp only [Set.mem_range, Set.mem_ofPred_eq, hY.reflTransGen_iff_of_adj huw]
          refine ⟨?_, ?_⟩
          · rintro ⟨i, rfl⟩
            by_cases hi : i.1 < ℓ₀ + 1
            · simp only [P, hi, ↓reduceDIte]
              have hmem : P₀ ⟨i.1, hi⟩ ∈ Set.range P₀ := ⟨⟨i.1, hi⟩, rfl⟩
              rw [hP₀_rng] at hmem
              exact .inr hmem
            · simp only [P, hi, ↓reduceDIte]
              exact .inl trivial
          · rintro (rfl | hzu)
            · exact ⟨Fin.last (ℓ₀ + 1), hPlast⟩
            · have hmem : z ∈ Set.range P₀ := hP₀_rng.symm ▸ hzu
              obtain ⟨i, rfl⟩ := hmem
              refine ⟨⟨i.1, by omega⟩, ?_⟩
              have hi_lt : i.1 < ℓ₀ + 1 := i.isLt
              simp only [P, hi_lt, ↓reduceDIte]
        have hP_un := (Y.isDirPath_def P) ▸ hP_path
        have hlen_eq : ℓ₀ + 1 + 1 = h := by
          rw [← hw, Y.rootedHeight_def, ← hrng, Set.ncard_range_of_injective hP_un.1,
            Nat.card_fin]
        exact ⟨ℓ₀ + 1, P, hP_path, hP0 ▸ hP₀_src, hPlast, hrng, hlen_eq⟩
  exact hmain (Y.rootedHeight v) v rfl

/-- Given an injective sequence `P₀ : Fin p → V` with `E.Adj (P₀ i) (P₀ j)` for all `i < j`,
`E` includes an acyclic tournament of size `p`. -/
private lemma hasAcyclicClique_of_chain_adj_aux {V : Type*} {E : Digraph V} {p : ℕ}
    {P₀ : Fin p → V} (hinj : Function.Injective P₀)
    (hadj : ∀ {i j : Fin p}, i < j → E.Adj (P₀ i) (P₀ j)) :
    E.HasAcyclicClique p := by
  let S : Set V := Set.range P₀
  have hcard : S.ncard = p := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  let e : S ≃ Fin p := (Equiv.ofInjective P₀ hinj).symm
  let T : Digraph S := ⟨fun x y ↦ e x < e y⟩
  have hT_le : T ≤ E.induce S := by
    intro x y hxy
    have h1 : P₀ (e x) = x.1 :=
      congrArg Subtype.val ((Equiv.ofInjective P₀ hinj).apply_symm_apply x)
    have h2 : P₀ (e y) = y.1 :=
      congrArg Subtype.val ((Equiv.ofInjective P₀ hinj).apply_symm_apply y)
    have hed : E.Adj x.1 y.1 := by rw [← h1, ← h2]; exact hadj hxy
    exact induce_adj.mpr hed
  have hTour : T.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun x hx ↦ lt_irrefl (e x) hx, fun x y hne ↦ ?_⟩
    change e x < e y ↔ ¬ (e y < e x)
    refine ⟨fun hlt hgt ↦ lt_asymm hlt hgt, fun hnot ↦ ?_⟩
    rcases lt_trichotomy (e x) (e y) with hlt | heq | hgt
    · exact hlt
    · exact (hne (e.injective heq)).elim
    · exact (hnot hgt).elim
  have hAc : T.IsAcyclic := by
    intro x htr
    have hlt_tr : ∀ {a b : S}, TransGen T.Adj a b → e a < e b := by
      intro a b h
      induction h with
      | single h1 => exact h1
      | tail _ h2 ih => exact ih.trans h2
    exact lt_irrefl (e x) (hlt_tr htr)
  exact ⟨S, T, hcard, hT_le, hTour, hAc⟩

/-- Closing a rooted forest `Y ≤ seq K` (`1 ≤ K`, `2 ≤ p`) after `Nat.clog 2 p` steps: either
`(seq (K + Nat.clog 2 p)).HasAcyclicClique p` or `Y.directedClosure ≤ seq (K + Nat.clog 2 p)`. -/
private lemma close_forest_or_hasAcyclicClique_aux {V : Type*} [Finite V] {D : Digraph V}
    {seq : ℕ → Digraph V} (hseq : D.IsTransFratAugSeq seq) {K p : ℕ} (hK : 1 ≤ K) (hp : 2 ≤ p)
    {Y : Digraph V} (hY : Y.IsRootedForest) (hY_le : Y ≤ seq K) :
    (seq (K + Nat.clog 2 p)).HasAcyclicClique p ∨
      Y.directedClosure ≤ seq (K + Nat.clog 2 p) := by
  have hp_pow : p ≤ 2 ^ Nat.clog 2 p := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mp le_rfl
  by_cases hht : Y.forestHeight < p
  · right
    intro u v huv
    rw [Y.directedClosure_adj] at huv
    obtain ⟨hne, huv_rtg⟩ := huv
    obtain ⟨ℓ, P, hP_path, -, hP_last, hP_rng, hP_len⟩ :=
      outForest_ancestor_chain_aux hY.isOutForest v
    have hP_un := (Y.isDirPath_def P) ▸ hP_path
    have hu_mem : u ∈ Set.range P := hP_rng.symm ▸ huv_rtg
    obtain ⟨a, rfl⟩ := hu_mem
    have ha_ne : a ≠ Fin.last ℓ := fun h ↦ hne ((congrArg P h).trans hP_last)
    have ha_lt : a < Fin.last ℓ := by
      change a.1 < ℓ
      have := a.isLt
      have : a.1 ≠ ℓ := fun h ↦ ha_ne (Fin.ext h)
      omega
    have hvh_le : Y.rootedHeight v ≤ Y.forestHeight := Y.rootedHeight_le_forestHeight v
    have hdiff_le : (Fin.last ℓ).1 - a.1 ≤ 2 ^ Nat.clog 2 p := by
      simp only [Fin.val_last]
      omega
    rw [← hP_last]
    exact path_doubling_aux hseq hK hP_un.1 (fun m ↦ hY_le (hP_un.2 m))
      (Nat.clog 2 p) ha_lt hdiff_le
  · left
    have hne_V : Nonempty V := by
      by_contra hE
      have hEV : IsEmpty V := not_nonempty_iff.mp hE
      rw [@forestHeight_of_isEmpty V hEV Y] at hht
      omega
    have : Nonempty V := hne_V
    have hex_v : ∃ v : V, p ≤ Y.rootedHeight v := by
      by_contra! hall
      have hle_all : Y.forestHeight ≤ p - 1 :=
        Y.forestHeight_le_iff.mpr fun v ↦ Nat.le_sub_one_of_lt (hall v)
      omega
    obtain ⟨v, hv⟩ := hex_v
    obtain ⟨ℓ, P, hP_path, -, -, -, hP_len⟩ :=
      outForest_ancestor_chain_aux hY.isOutForest v
    have hP_un := (Y.isDirPath_def P) ▸ hP_path
    let P₀ : Fin p → V := fun i ↦ P ⟨i.1, by omega⟩
    have hP₀_inj : Function.Injective P₀ :=
      fun i j hij ↦ Fin.ext (Fin.mk.inj_iff.mp (hP_un.1 hij))
    refine hasAcyclicClique_of_chain_adj_aux hP₀_inj fun {i j} hij ↦ ?_
    have hlt_P : (⟨i.1, by omega⟩ : Fin (ℓ + 1)) < ⟨j.1, by omega⟩ := hij
    have hdiff : j.1 - i.1 ≤ 2 ^ Nat.clog 2 p := by have := j.isLt; omega
    exact path_doubling_aux hseq hK hP_un.1 (fun m ↦ hY_le (hP_un.2 m))
      (Nat.clog 2 p) hlt_P hdiff

/-- Disjoint union of componentwise rooted forests across the connected components of `G`. -/
private lemma lift_component_forests_aux {V : Type*} {G : SimpleGraph V} {E : Digraph V}
    (hcomp : ∀ C : G.ConnectedComponent,
      ∃ YC : Digraph C.supp, YC.IsRootedForest ∧
        G.induce C.supp ≤ YC.forestClosure ∧ YC.directedClosure ≤ E.induce C.supp) :
    ∃ Y : Digraph V, Y.IsRootedForest ∧ G ≤ Y.forestClosure ∧ Y.directedClosure ≤ E := by
  classical
  let YC (C : G.ConnectedComponent) := Classical.choose (hcomp C)
  have hYC (C : G.ConnectedComponent) := Classical.choose_spec (hcomp C)
  let Y : Digraph V :=
    ⟨fun u v ↦ ∃ (C : G.ConnectedComponent) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
      (YC C).Adj ⟨u, hu⟩ ⟨v, hv⟩⟩
  have hrtg_to_YC : ∀ {u v : V}, ReflTransGen Y.Adj u v →
      ∃ (C : G.ConnectedComponent) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
        ReflTransGen (YC C).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | refl => exact ⟨G.connectedComponentMk u, rfl, rfl, .refl⟩
    | @tail x z _ hxz ih =>
      obtain ⟨C₁, hu₁, hx₁, hux⟩ := ih
      obtain ⟨C₂, hx₂, hz₂, hxz'⟩ := hxz
      have hC_eq : C₁ = C₂ := hx₁.symm.trans hx₂
      cases hC_eq
      exact ⟨C₁, hu₁, hz₂, hux.tail hxz'⟩
  have htr_to_YC : ∀ {u v : V}, TransGen Y.Adj u v →
      ∃ (C : G.ConnectedComponent) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
        TransGen (YC C).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    rcases TransGen.head'_iff.mp huv with ⟨z, huz, hzv⟩
    obtain ⟨C₁, hu₁, hz₁, huz'⟩ := huz
    obtain ⟨C₂, hz₂, hv₂, hzv'⟩ := hrtg_to_YC hzv
    have hC_eq : C₁ = C₂ := hz₁.symm.trans hz₂
    cases hC_eq
    exact ⟨C₁, hu₁, hv₂, TransGen.head' huz' hzv'⟩
  have hY_out : Y.IsOutForest := by
    refine ⟨fun v hv ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
    · obtain ⟨C, hv₁, hv₂, htr⟩ := htr_to_YC hv
      have hsub_eq : (⟨v, hv₁⟩ : C.supp) = ⟨v, hv₂⟩ := Subtype.ext rfl
      rw [← hsub_eq] at htr
      exact (hYC C).1.isAcyclic ⟨v, hv₁⟩ htr
    · obtain ⟨C₁, hu₁, hv₁, hadj₁⟩ := h₁
      obtain ⟨C₂, hu₂, hv₂, hadj₂⟩ := h₂
      have hC_eq : C₁ = C₂ := hv₁.symm.trans hv₂
      cases hC_eq
      exact congrArg Subtype.val ((hYC C₁).1.isOutForest.eq_of_adj_right hadj₁ hadj₂)
  refine ⟨Y, hY_out.isRootedForest, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · let C := G.connectedComponentMk u
    have hu : u ∈ C.supp := rfl
    have hv : v ∈ C.supp := SimpleGraph.ConnectedComponent.eq.mpr huv.reachable.symm
    have hadj_ind : (G.induce C.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ := SimpleGraph.induce_adj.mpr huv
    have hfc := (YC C).forestClosure_adj.mp ((hYC C).2.1 hadj_ind)
    have hlift_rtg : ∀ {a b : C.supp},
        ReflTransGen (YC C).Adj a b → ReflTransGen Y.Adj a.1 b.1 := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | @tail x z _ hxz ih => exact ih.tail ⟨C, x.2, z.2, hxz⟩
    exact Y.forestClosure_adj.mpr ⟨G.ne_of_adj huv, hfc.2.imp hlift_rtg hlift_rtg⟩
  · rw [Y.directedClosure_adj] at huv
    obtain ⟨hne, huv_rtg⟩ := huv
    obtain ⟨C, hu, hv, hrtg_C⟩ := hrtg_to_YC huv_rtg
    have hdc_C : (YC C).directedClosure.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
      (YC C).directedClosure_adj.mpr ⟨fun heq ↦ hne (congrArg Subtype.val heq), hrtg_C⟩
    exact induce_adj.mp ((hYC C).2.2 hdc_C)

/-- Every root of a spanning rooted forest `YW` on `{s}ᶜ` covering `GU.induce {s}ᶜ` in a connected
graph `GU` has a `YW`-descendant adjacent to `s` in `GU`. -/
private lemma exists_descendant_adj_apex {U : Type*} {GU : SimpleGraph U} (hGU_conn : GU.Connected)
    (s : U) {YW : Digraph ({s}ᶜ : Set U)} (hYW_out : YW.IsOutForest)
    (hcov_W : GU.induce ({s}ᶜ : Set U) ≤ YW.forestClosure)
    (r : ({s}ᶜ : Set U)) (hr_src : YW.IsSource r) :
    ∃ z : ({s}ᶜ : Set U), ReflTransGen YW.Adj r z ∧ GU.Adj s z.1 := by
  obtain ⟨w_gu⟩ := hGU_conn r.1 s
  let Comp_r : Set U := {u : U | ∃ hu : u ≠ s, ReflTransGen YW.Adj r ⟨u, hu⟩}
  have hr_in : r.1 ∈ Comp_r := ⟨r.2, .refl⟩
  have hs_out : s ∉ Comp_r := fun ⟨hs, _⟩ ↦ hs rfl
  have hwalk_exit : ∀ {a b : U} (pw : GU.Walk a b),
      a ∈ Comp_r → b ∉ Comp_r → ∃ z : ({s}ᶜ : Set U), ReflTransGen YW.Adj r z ∧ GU.Adj s z.1 := by
    intro a b pw
    induction pw with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons x y _ hxy rest ih_w =>
      intro hx h_end
      by_cases hy : y ∈ Comp_r
      · exact ih_w hy h_end
      · by_cases hys : y = s
        · subst y
          obtain ⟨hx_ne, hrx⟩ := hx
          exact ⟨⟨x, hx_ne⟩, hrx, hxy.symm⟩
        · exfalso
          obtain ⟨hx_ne, hrx⟩ := hx
          have hadj_W : (GU.induce ({s}ᶜ : Set U)).Adj ⟨x, hx_ne⟩ ⟨y, hys⟩ :=
            SimpleGraph.induce_adj.mpr hxy
          rcases (YW.forestClosure_adj.mp (hcov_W hadj_W)).2 with h1 | h2
          · exact hy ⟨hys, hrx.trans h1⟩
          · rcases hYW_out.comparable_of_reflTransGen_right hrx h2 with hry | hyr
            · exact hy ⟨hys, hry⟩
            · have heq := hr_src.eq_of_reflTransGen hyr
              exact hy ⟨hys, heq ▸ .refl⟩
  exact hwalk_exit w_gu hr_in hs_out

/-- Empty-`D_set` apex forest gluing: when no vertex of `{s}ᶜ` has all its `YW`-ancestors pointing
to `s` in `D1`, making `s` the unique root yields a spanning rooted forest `YU ≤ D2`
covering `GU`. -/
private lemma empty_D_apex_forest_aux {U : Type*} [Finite U] {GU : SimpleGraph U} {s : U}
    {YW : Digraph ({s}ᶜ : Set U)} (hYW_out : YW.IsOutForest)
    (hcov_W : GU.induce ({s}ᶜ : Set U) ≤ YW.forestClosure)
    {D1 D2 : Digraph U} (hD1_le_D2 : D1 ≤ D2)
    (hdir_D2 : ∀ {a b : ({s}ᶜ : Set U)}, YW.directedClosure.Adj a b → D2.Adj a.1 b.1)
    (hroot_nbr_s : ∀ r : ({s}ᶜ : Set U), YW.IsSource r →
      ∃ z : ({s}ᶜ : Set U), ReflTransGen YW.Adj r z ∧ GU.Adj s z.1)
    (hanc_adj_M1 : ∀ {y z : ({s}ᶜ : Set U)}, ReflTransGen YW.Adj y z → GU.Adj s z.1 →
      D1.Adj y.1 s ∨ D1.Adj s y.1)
    (pyw : ∀ (x : ({s}ᶜ : Set U)), ¬ YW.IsSource x → ({s}ᶜ : Set U))
    (hpyw : ∀ (x : ({s}ᶜ : Set U)) (hnsrc : ¬ YW.IsSource x), YW.Adj (pyw x hnsrc) x)
    (hDW_empty : ∀ x : ({s}ᶜ : Set U),
      ¬ (∀ y : ({s}ᶜ : Set U), ReflTransGen YW.Adj y x → D1.Adj y.1 s)) :
    ∃ YU : Digraph U, YU.IsRootedForest ∧ GU ≤ YU.forestClosure ∧ YU ≤ D2 := by
  classical
  let W : Set U := {s}ᶜ
  let parU (u : U) : U :=
    if hus : u = s then s
    else
      let xu : W := ⟨u, hus⟩
      if hsrc : YW.IsSource xu then s else (pyw xu hsrc).1
  let YU : Digraph U := ⟨fun a b ↦ b ≠ s ∧ parU b = a⟩
  let rkU (u : U) : ℕ := if hus : u = s then 0 else YW.rootedHeight ⟨u, hus⟩
  have hrk_lt_and_M2 : ∀ {a b : U}, YU.Adj a b → rkU a < rkU b ∧ D2.Adj a b := by
    intro a b ⟨hbs, hpar_eq⟩
    subst hpar_eq
    let xb : W := ⟨b, hbs⟩
    have hpar_b : parU b = if hsrc : YW.IsSource xb then s else (pyw xb hsrc).1 := by
      dsimp only [parU]; simp only [hbs, ↓reduceDIte, xb]
    have hrk_b : rkU b = YW.rootedHeight xb := by
      dsimp only [rkU]; simp only [hbs, ↓reduceDIte, xb]
    rw [hpar_b, hrk_b]
    split_ifs with hsrc
    · have hrk_s : rkU s = 0 := by dsimp only [rkU]; simp only [↓reduceDIte]
      have hpos : 1 ≤ YW.rootedHeight xb := YW.one_le_rootedHeight xb
      have hnot_to_s : ¬ D1.Adj xb.1 s := fun h_in ↦
        hDW_empty xb fun y hy ↦ (hsrc.eq_of_reflTransGen hy).symm ▸ h_in
      obtain ⟨z, hxz, hsz⟩ := hroot_nbr_s xb hsrc
      rcases hanc_adj_M1 hxz hsz with h1 | h2
      · exact (hnot_to_s h1).elim
      · exact ⟨by omega, hD1_le_D2 h2⟩
    · let px := pyw xb hsrc
      have hpx_adj : YW.Adj px xb := hpyw xb hsrc
      have hp_ne_s : px.1 ≠ s := px.2
      have hrk_p : rkU px.1 = YW.rootedHeight px := by
        dsimp only [rkU]; simp only [hp_ne_s, ↓reduceDIte]
      have hht_lt : YW.rootedHeight px < YW.rootedHeight xb :=
        hYW_out.isAcyclic.rootedHeight_lt_of_reflTransGen_ne
          (ReflTransGen.single hpx_adj) (hYW_out.isLoopless.ne_of_adj hpx_adj)
      have hdc_px : YW.directedClosure.Adj px xb :=
        YW.directedClosure_adj.mpr ⟨hYW_out.isLoopless.ne_of_adj hpx_adj, .single hpx_adj⟩
      rw [hrk_p]
      exact ⟨hht_lt, hdir_D2 hdc_px⟩
  have hYU_out : YU.IsOutForest := by
    refine ⟨fun u htr ↦ ?_, fun a₁ a₂ b h₁ h₂ ↦ h₁.2.symm.trans h₂.2⟩
    have hlt : ∀ {x y : U}, TransGen YU.Adj x y → rkU x < rkU y := by
      intro x y h
      induction h with
      | single hadj => exact (hrk_lt_and_M2 hadj).1
      | tail _ hadj ih_t => exact ih_t.trans (hrk_lt_and_M2 hadj).1
    exact Nat.lt_irrefl _ (hlt htr)
  have hlift_YW : ∀ {x y : W}, ReflTransGen YW.Adj x y → ReflTransGen YU.Adj x.1 y.1 := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | @tail a b _ hab ih_ab =>
      refine ih_ab.tail ⟨b.2, ?_⟩
      have hbs : b.1 ≠ s := b.2
      have hnsrc_b : ¬ YW.IsSource b := fun hs ↦ hs a hab
      dsimp only [parU]; simp only [hbs, ↓reduceDIte]
      have hb_eq : (⟨b.1, hbs⟩ : W) = b := Subtype.ext rfl
      split_ifs with hsrc_b
      · exact (hnsrc_b (hb_eq ▸ hsrc_b)).elim
      · have hadj_p : YW.Adj (pyw ⟨b.1, hbs⟩ hsrc_b) b := by
          simpa [hb_eq] using hpyw ⟨b.1, hbs⟩ hsrc_b
        exact congrArg Subtype.val (hYW_out.eq_of_adj_right hadj_p hab)
  have hs_anc_all : ∀ u : U, ReflTransGen YU.Adj s u := by
    intro u
    by_cases hus : u = s
    · subst u; exact .refl
    · let xu : W := ⟨u, hus⟩
      obtain ⟨r, ⟨hr_src, hr_xu⟩, -⟩ := hYW_out.existsUnique_root_reflTransGen xu
      have hr_ne_s : r.1 ≠ s := r.2
      have hs_r : YU.Adj s r.1 := by
        refine ⟨hr_ne_s, ?_⟩
        have hr_eq : (⟨r.1, hr_ne_s⟩ : W) = r := Subtype.ext rfl
        dsimp only [parU]; simp only [hr_ne_s, ↓reduceDIte, hr_eq, hr_src]
      exact (ReflTransGen.single hs_r).trans (hlift_YW hr_xu)
  refine ⟨YU, hYU_out.isRootedForest, fun u v huv ↦ ?_, fun a b hab ↦ (hrk_lt_and_M2 hab).2⟩
  rw [YU.forestClosure_adj]
  refine ⟨GU.ne_of_adj huv, ?_⟩
  by_cases hus : u = s
  · subst u; exact .inl (hs_anc_all v)
  · by_cases hvs : v = s
    · subst v; exact .inr (hs_anc_all u)
    · have hadj_W : (GU.induce W).Adj ⟨u, hus⟩ ⟨v, hvs⟩ := SimpleGraph.induce_adj.mpr huv
      exact (YW.forestClosure_adj.mp (hcov_W hadj_W)).2.imp hlift_YW hlift_YW

/-- By fraternity at `s`, any nonempty subset `D_set : Set U` whose vertices all have arcs to `s`
in `D1` induces a tournament in `D2` (when `D1.IsOneTransFratAug D2`) and thus admits a Hamiltonian
ordering `PD : Fin (Fintype.card D_set) ≃ D_set` in `D2`. -/
private lemma exists_hamiltonian_equiv_of_frat {U : Type*} [Finite U] {s : U}
    {D1 D2 : Digraph U} (htfa2 : D1.IsOneTransFratAug D2) {D_set : Set U}
    [Fintype D_set] (hD_ne : D_set.Nonempty) (hD_to_s : ∀ u ∈ D_set, D1.Adj u s) :
    ∃ (hkD_pos : 1 ≤ Fintype.card D_set) (PD : Fin (Fintype.card D_set) ≃ D_set),
      ∀ i : Fin (Fintype.card D_set - 1),
        D2.Adj (PD ⟨i.1, by omega⟩).1 (PD ⟨i.1 + 1, by omega⟩).1 := by
  classical
  let instFT1 : Fintype U := Fintype.ofFinite _
  have : Nonempty D_set := hD_ne.to_subtype
  have htfa2_un := (D1.isOneTransFratAug_def D2) ▸ htfa2
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let TD : Digraph D_set :=
    ⟨fun a b ↦ a ≠ b ∧
      ((D2.Adj a.1 b.1 ∧ ¬ D2.Adj b.1 a.1) ∨
       (D2.Adj a.1 b.1 ∧ D2.Adj b.1 a.1 ∧ eU a.1 < eU b.1))⟩
  have hTD_le : ∀ {a b : D_set}, TD.Adj a b → D2.Adj a.1 b.1 :=
    fun h ↦ h.2.elim And.left And.left
  have hTD_tour : TD.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun a ha ↦ ha.1 rfl, fun a b hne ↦ ?_⟩
    have hne_val : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    have hor : D2.Adj a.1 b.1 ∨ D2.Adj b.1 a.1 :=
      htfa2_un.2.2 hne_val (hD_to_s a.1 a.2) (hD_to_s b.1 b.2)
    refine ⟨fun hab hba ↦ ?_, fun hnot_ba ↦ ?_⟩
    · rcases hab.2 with ⟨_, hnot⟩ | ⟨_, _, hlt1⟩ <;>
        rcases hba.2 with ⟨_, hnot2⟩ | ⟨_, _, hlt2⟩
      · exact hnot (hba.2.elim And.left And.left)
      · exact hnot ‹_›
      · exact hnot2 ‹_›
      · exact lt_asymm hlt1 hlt2
    · rcases hor with hab | hba
      · by_cases hba' : D2.Adj b.1 a.1
        · rcases lt_trichotomy (eU a.1) (eU b.1) with hlt | heq | hgt
          · exact ⟨hne, .inr ⟨hab, hba', hlt⟩⟩
          · exact (hne_val (eU.injective heq)).elim
          · exact (hnot_ba ⟨hne.symm, .inr ⟨hba', hab, hgt⟩⟩).elim
        · exact ⟨hne, .inl ⟨hab, hba'⟩⟩
      · by_cases hab' : D2.Adj a.1 b.1
        · rcases lt_trichotomy (eU a.1) (eU b.1) with hlt | heq | hgt
          · exact ⟨hne, .inr ⟨hab', hba, hlt⟩⟩
          · exact (hne_val (eU.injective heq)).elim
          · exact (hnot_ba ⟨hne.symm, .inr ⟨hba, hab', hgt⟩⟩).elim
        · exact (hnot_ba ⟨hne.symm, .inl ⟨hba, hab'⟩⟩).elim
  obtain ⟨lD, hl_nodup, hl_mem, hl_len, hl_chain⟩ := hTD_tour.exists_hamiltonian_chain
  have hkD_pos : 1 ≤ Fintype.card D_set := Fintype.card_pos
  let PD : Fin (Fintype.card D_set) ≃ D_set :=
    { toFun := fun i ↦ lD[i.1]'(by omega)
      invFun := fun x ↦ ⟨lD.idxOf x, by have := List.idxOf_lt_length_of_mem (hl_mem x); omega⟩
      left_inv := fun i ↦ Fin.ext (hl_nodup.idxOf_getElem i.1 (by omega))
      right_inv := fun x ↦
        List.getElem_idxOf (by have := List.idxOf_lt_length_of_mem (hl_mem x); omega) }
  refine ⟨hkD_pos, PD, fun i ↦ ?_⟩
  exact hTD_le (List.isChain_iff_getElem.mp hl_chain i.1 (by omega))

/-- Comparability lifting for the nonempty-`D_set` apex forest: given a rooted forest `YU` on `U`
satisfying the Hamiltonian-chain and parent-attachment properties over `(YW, PD, s)`, proves
`GU ≤ YU.forestClosure`. -/
private lemma nonempty_D_forestClosure_le_aux {U : Type*} [Finite U] {GU : SimpleGraph U} {s : U}
    {YW : Digraph ({s}ᶜ : Set U)} (hYW_out : YW.IsOutForest)
    (hcov_W : GU.induce ({s}ᶜ : Set U) ≤ YW.forestClosure)
    {DW : Set ({s}ᶜ : Set U)}
    (hDW_up : ∀ {y x : ({s}ᶜ : Set U)}, x ∈ DW → ReflTransGen YW.Adj y x → y ∈ DW)
    {D_set : Set U} (hD_set_iff : ∀ x : ({s}ᶜ : Set U), x.1 ∈ D_set ↔ x ∈ DW)
    {kD : ℕ} (PD : Fin kD ≃ D_set)
    (pyw : ∀ (x : ({s}ᶜ : Set U)), ¬ YW.IsSource x → ({s}ᶜ : Set U))
    (hpyw : ∀ (x : ({s}ᶜ : Set U)) (hnsrc : ¬ YW.IsSource x), YW.Adj (pyw x hnsrc) x)
    {YU : Digraph U}
    (hPD_chain_YU : ∀ {i j : Fin kD}, i ≤ j → ReflTransGen YU.Adj (PD i).1 (PD j).1)
    (hD_anc_s : ∀ u ∈ D_set, ReflTransGen YU.Adj u s)
    (hyu_src : ∀ (x : ({s}ᶜ : Set U)), x ∉ DW → YW.IsSource x → YU.Adj s x.1)
    (hyu_sub_s : ∀ (x : ({s}ᶜ : Set U)) (hsrc : ¬ YW.IsSource x), x ∉ DW → pyw x hsrc ∈ DW →
      (∃ z : ({s}ᶜ : Set U), ReflTransGen YW.Adj x z ∧ GU.Adj s z.1) → YU.Adj s x.1)
    (hyu_max : ∀ (x : ({s}ᶜ : Set U)) (hsrc : ¬ YW.IsSource x), x ∉ DW → pyw x hsrc ∈ DW →
      ¬ (∃ z : ({s}ᶜ : Set U), ReflTransGen YW.Adj x z ∧ GU.Adj s z.1) →
      ∃ idx_max : Fin kD, YU.Adj (PD idx_max).1 x.1 ∧
        ∀ (a : ({s}ᶜ : Set U)) (ha : a ∈ DW), ReflTransGen YW.Adj a (pyw x hsrc) →
          PD.symm ⟨a.1, (hD_set_iff a).mpr ha⟩ ≤ idx_max)
    (hyu_nonD : ∀ (x : ({s}ᶜ : Set U)) (hsrc : ¬ YW.IsSource x), x ∉ DW → pyw x hsrc ∉ DW →
      YU.Adj (pyw x hsrc).1 x.1) :
    GU ≤ YU.forestClosure := by
  let W : Set U := {s}ᶜ
  have hnonD_props : ∀ (h : ℕ) (x : W),
      YW.rootedHeight x = h → x ∉ DW →
      (∀ a : W, a ∈ DW → ReflTransGen YW.Adj a x → ReflTransGen YU.Adj a.1 x.1) ∧
      ((∃ z : W, ReflTransGen YW.Adj x z ∧ GU.Adj s z.1) → ReflTransGen YU.Adj s x.1) ∧
      (∀ y : W, y ∉ DW → ReflTransGen YW.Adj y x → ReflTransGen YU.Adj y.1 x.1) := by
    intro h
    induction h using Nat.strong_induction_on with
    | ind h ih_h =>
      intro x hxh hx_nD
      by_cases hsrc : YW.IsSource x
      · have hyu_sx : YU.Adj s x.1 := hyu_src x hx_nD hsrc
        refine ⟨fun a ha hax ↦ ?_, fun _ ↦ .single hyu_sx, fun y _ hyx ↦ ?_⟩
        · exact (hx_nD ((hsrc.eq_of_reflTransGen hax).symm ▸ ha)).elim
        · rw [hsrc.eq_of_reflTransGen hyx]
      · let px := pyw x hsrc
        have hpx_adj : YW.Adj px x := hpyw x hsrc
        by_cases hp_in : px ∈ DW
        · by_cases hsub_s : ∃ z : W, ReflTransGen YW.Adj x z ∧ GU.Adj s z.1
          · have hyu_sx : YU.Adj s x.1 := hyu_sub_s x hsrc hx_nD hp_in hsub_s
            refine ⟨fun a ha _ ↦ (hD_anc_s a.1 ((hD_set_iff a).mpr ha)).tail hyu_sx,
              fun _ ↦ .single hyu_sx, fun y hy_nD hyx ↦ ?_⟩
            rcases (hYW_out.reflTransGen_iff_of_adj hpx_adj).mp hyx with rfl | hyp
            · exact .refl
            · exact (hy_nD (hDW_up hp_in hyp)).elim
          · obtain ⟨idx_max, hyu_ux, hle_anc⟩ := hyu_max x hsrc hx_nD hp_in hsub_s
            refine ⟨fun a ha hax ↦ ?_, fun h_ex ↦ (hsub_s h_ex).elim, fun y hy_nD hyx ↦ ?_⟩
            · rcases (hYW_out.reflTransGen_iff_of_adj hpx_adj).mp hax with rfl | hap
              · exact (hx_nD ha).elim
              · let idx_a := PD.symm ⟨a.1, (hD_set_iff a).mpr ha⟩
                have ha_eq : (PD idx_a).1 = a.1 :=
                  congrArg Subtype.val (PD.apply_symm_apply _)
                rw [← ha_eq]
                exact (hPD_chain_YU (hle_anc a ha hap)).tail hyu_ux
            · rcases (hYW_out.reflTransGen_iff_of_adj hpx_adj).mp hyx with rfl | hyp
              · exact .refl
              · exact (hy_nD (hDW_up hp_in hyp)).elim
        · have hyu_px : YU.Adj px.1 x.1 := hyu_nonD x hsrc hx_nD hp_in
          have hht_lt : YW.rootedHeight px < h := by
            rw [← hxh]
            exact hYW_out.isAcyclic.rootedHeight_lt_of_reflTransGen_ne
              (.single hpx_adj) (hYW_out.isLoopless.ne_of_adj hpx_adj)
          obtain ⟨ih_anc, ih_s, ih_nonD⟩ := ih_h _ hht_lt px rfl hp_in
          refine ⟨fun a ha hax ↦ ?_, fun ⟨z, hxz, hsz⟩ ↦ ?_, fun y hy_nD hyx ↦ ?_⟩
          · rcases (hYW_out.reflTransGen_iff_of_adj hpx_adj).mp hax with rfl | hap
            · exact (hx_nD ha).elim
            · exact (ih_anc a ha hap).tail hyu_px
          · exact (ih_s ⟨z, (ReflTransGen.single hpx_adj).trans hxz, hsz⟩).tail hyu_px
          · rcases (hYW_out.reflTransGen_iff_of_adj hpx_adj).mp hyx with rfl | hyp
            · exact .refl
            · exact (ih_nonD y hy_nD hyp).tail hyu_px
  intro u v huv
  rw [YU.forestClosure_adj]
  refine ⟨GU.ne_of_adj huv, ?_⟩
  by_cases hus : u = s
  · subst u
    have hv_ne_s : v ≠ s := (GU.ne_of_adj huv).symm
    by_cases hvD : v ∈ D_set
    · exact .inr (hD_anc_s v hvD)
    · let xv : W := ⟨v, hv_ne_s⟩
      have hxv_nD : xv ∉ DW := fun h ↦ hvD ((hD_set_iff xv).mpr h)
      exact .inl ((hnonD_props _ xv rfl hxv_nD).2.1 ⟨xv, .refl, huv⟩)
  · by_cases hvs : v = s
    · subst v
      by_cases huD : u ∈ D_set
      · exact .inl (hD_anc_s u huD)
      · let xu : W := ⟨u, hus⟩
        have hxu_nD : xu ∉ DW := fun h ↦ huD ((hD_set_iff xu).mpr h)
        exact .inr ((hnonD_props _ xu rfl hxu_nD).2.1 ⟨xu, .refl, huv.symm⟩)
    · let xu : W := ⟨u, hus⟩
      let xv : W := ⟨v, hvs⟩
      have hadj_W : (GU.induce W).Adj xu xv := SimpleGraph.induce_adj.mpr huv
      have hfc_W := YW.forestClosure_adj.mp (hcov_W hadj_W)
      have hcomp_YU : ∀ {x y : W}, ReflTransGen YW.Adj x y →
          ReflTransGen YU.Adj x.1 y.1 ∨ ReflTransGen YU.Adj y.1 x.1 := by
        intro x y hxy
        by_cases hyD : y ∈ DW
        · have hxD : x ∈ DW := hDW_up hyD hxy
          let idx_x := PD.symm ⟨x.1, (hD_set_iff x).mpr hxD⟩
          let idx_y := PD.symm ⟨y.1, (hD_set_iff y).mpr hyD⟩
          have hx_eq : (PD idx_x).1 = x.1 := congrArg Subtype.val (PD.apply_symm_apply _)
          have hy_eq : (PD idx_y).1 = y.1 := congrArg Subtype.val (PD.apply_symm_apply _)
          rw [← hx_eq, ← hy_eq]
          rcases le_total idx_x idx_y with hle | hge
          · exact .inl (hPD_chain_YU hle)
          · exact .inr (hPD_chain_YU hge)
        · by_cases hxD : x ∈ DW
          · exact .inl ((hnonD_props _ y rfl hyD).1 x hxD hxy)
          · exact .inl ((hnonD_props _ y rfl hyD).2.2 x hxD hxy)
      rcases hfc_W.2 with hxy | hyx
      · exact hcomp_YU hxy
      · exact (hcomp_YU hyx).symm

private lemma isOutForest_of_parent_rank_lt {U : Type*} {r₀ : U} {parU : U → U}
    (rkU : U → ℕ)
    (hrk : ∀ {a b : U}, (b ≠ r₀ ∧ parU b = a) → rkU a < rkU b) :
    (⟨fun a b ↦ b ≠ r₀ ∧ parU b = a⟩ : Digraph U).IsOutForest := by
  let YU : Digraph U := ⟨fun a b ↦ b ≠ r₀ ∧ parU b = a⟩
  refine ⟨fun u htr ↦ ?_, fun a₁ a₂ b h₁ h₂ ↦ h₁.2.symm.trans h₂.2⟩
  have hlt : ∀ {x y : U}, TransGen YU.Adj x y → rkU x < rkU y := by
    intro x y h; induction h with
    | single hadj => exact hrk hadj
    | tail _ hadj ih_t => exact ih_t.trans (hrk hadj)
  exact Nat.lt_irrefl _ (hlt htr)

private lemma pd_chain_reflTransGen_aux {U : Type*} {D_set : Set U} {kD : ℕ}
    (PD : Fin kD ≃ D_set) {YU : Digraph U}
    (hstep_YU : ∀ (m : ℕ) (i : Fin kD) (hm : i.1 + (m + 1) < kD),
      YU.Adj (PD ⟨i.1 + m, by omega⟩).1 (PD ⟨i.1 + (m + 1), hm⟩).1)
    {i j : Fin kD} (hij : i ≤ j) :
    ReflTransGen YU.Adj (PD i).1 (PD j).1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i.1 ≤ j.1 from hij)
  have hstep_d : ∀ (m : ℕ) (hm : i.1 + m < kD),
      ReflTransGen YU.Adj (PD i).1 (PD ⟨i.1 + m, hm⟩).1 := by
    intro m; induction m with
    | zero => intro hm; rw [show (⟨i.1 + 0, hm⟩ : Fin kD) = i from Fin.ext (Nat.add_zero _)]
    | succ m ih_m => intro hm; exact (ih_m (by omega)).tail (hstep_YU m i hm)
  exact (Fin.ext hd.symm : (⟨i.1 + d, by omega⟩ : Fin kD) = j) ▸ hstep_d d (by omega)

private lemma exists_max_anc_in_pd {U : Type*} {s : U} (YW : Digraph ({s}ᶜ : Set U))
    {DW : Set ({s}ᶜ : Set U)} {D_set : Set U}
    (hD_set_iff : ∀ x : ({s}ᶜ : Set U), x.1 ∈ D_set ↔ x ∈ DW) {kD : ℕ}
    (PD : Fin kD ≃ D_set) (px : ({s}ᶜ : Set U)) (hp_in : px ∈ DW) :
    ∃ idx_max : Fin kD,
      (∃ hne_u : (PD idx_max).1 ≠ s, ReflTransGen YW.Adj ⟨(PD idx_max).1, hne_u⟩ px) ∧
      ∀ (a : ({s}ᶜ : Set U)) (ha : a ∈ DW), ReflTransGen YW.Adj a px →
        PD.symm ⟨a.1, (hD_set_iff a).mpr ha⟩ ≤ idx_max := by
  classical
  let AncSet : Finset (Fin kD) :=
    Finset.univ.filter fun idx : Fin kD ↦
      ∃ hne_s : (PD idx).1 ≠ s, ReflTransGen YW.Adj ⟨(PD idx).1, hne_s⟩ px
  have hmem : ∀ a : ({s}ᶜ : Set U), ∀ (ha : a ∈ DW), ReflTransGen YW.Adj a px →
      PD.symm ⟨a.1, (hD_set_iff a).mpr ha⟩ ∈ AncSet := by
    intro a ha hap
    let idx_a := PD.symm ⟨a.1, (hD_set_iff a).mpr ha⟩
    have ha_eq : (PD idx_a).1 = a.1 := congrArg Subtype.val (PD.apply_symm_apply _)
    have ha_ne : (PD idx_a).1 ≠ s := ha_eq ▸ a.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne, ?_⟩
    have hsub : (⟨(PD idx_a).1, ha_ne⟩ : ({s}ᶜ : Set U)) = a := Subtype.ext ha_eq
    rwa [hsub]
  have hne : AncSet.Nonempty := ⟨_, hmem px hp_in .refl⟩
  exact ⟨AncSet.max' hne, (Finset.mem_filter.mp (Finset.max'_mem AncSet hne)).2,
    fun a ha hap ↦ Finset.le_max' AncSet _ (hmem a ha hap)⟩

private lemma apex_parW_rk_lt_and_adj_aux {U : Type*} [Finite U] {GU : SimpleGraph U} {s : U}
    {YW : Digraph ({s}ᶜ : Set U)} (hYW_out : YW.IsOutForest)
    {D1 D2 : Digraph U} (hD1_le_D2 : D1 ≤ D2)
    (hdir_D2 : ∀ {a b : ({s}ᶜ : Set U)}, YW.directedClosure.Adj a b → D2.Adj a.1 b.1)
    (hroot_nbr_s : ∀ r : ({s}ᶜ : Set U), YW.IsSource r →
      ∃ z : ({s}ᶜ : Set U), ReflTransGen YW.Adj r z ∧ GU.Adj s z.1)
    (hanc_adj_M1 : ∀ {y z : ({s}ᶜ : Set U)}, ReflTransGen YW.Adj y z → GU.Adj s z.1 →
      D1.Adj y.1 s ∨ D1.Adj s y.1)
    {DW : Set ({s}ᶜ : Set U)} (hDW_eq : DW = {x | ∀ y, ReflTransGen YW.Adj y x → D1.Adj y.1 s})
    {D_set : Set U} [Fintype D_set] (hD_set_iff : ∀ x : ({s}ᶜ : Set U), x.1 ∈ D_set ↔ x ∈ DW)
    (pyw : ∀ (x : ({s}ᶜ : Set U)), ¬ YW.IsSource x → ({s}ᶜ : Set U))
    (hpyw : ∀ (x : ({s}ᶜ : Set U)) (hnsrc : ¬ YW.IsSource x), YW.Adj (pyw x hnsrc) x)
    (PD : Fin (Fintype.card D_set) ≃ D_set)
    (idxMax : ∀ (px : ({s}ᶜ : Set U)), px ∈ DW → Fin (Fintype.card D_set))
    (hidxMax_spec : ∀ (px : ({s}ᶜ : Set U)) (hp_in : px ∈ DW),
      ∃ hne : (PD (idxMax px hp_in)).1 ≠ s, ReflTransGen YW.Adj ⟨(PD (idxMax px hp_in)).1, hne⟩ px)
    (parW : ({s}ᶜ : Set U) → U)
    (hparW_src : ∀ x, YW.IsSource x → parW x = s)
    (hparW_sub : ∀ x (hsrc : ¬ YW.IsSource x), pyw x hsrc ∈ DW →
      (∃ z : ({s}ᶜ : Set U), ReflTransGen YW.Adj x z ∧ GU.Adj s z.1) → parW x = s)
    (hparW_max : ∀ x (hsrc : ¬ YW.IsSource x) (hp_in : pyw x hsrc ∈ DW),
      ¬ (∃ z : ({s}ᶜ : Set U), ReflTransGen YW.Adj x z ∧ GU.Adj s z.1) →
        parW x = (PD (idxMax (pyw x hsrc) hp_in)).1)
    (hparW_out : ∀ x (hsrc : ¬ YW.IsSource x), pyw x hsrc ∉ DW → parW x = (pyw x hsrc).1)
    (rkU : U → ℕ) (hrk_D : ∀ idx : Fin (Fintype.card D_set), rkU (PD idx).1 = idx.1)
    (hrk_s : rkU s = Fintype.card D_set)
    (hrk_W : ∀ (x : ({s}ᶜ : Set U)), x.1 ∉ D_set →
      rkU x.1 = Fintype.card D_set + 1 + YW.rootedHeight x)
    (xb : ({s}ᶜ : Set U)) (hbD : xb.1 ∉ D_set) :
    rkU (parW xb) < Fintype.card D_set + 1 + YW.rootedHeight xb ∧ D2.Adj (parW xb) xb.1 := by
  have hxb_nD : xb ∉ DW := fun h ↦ hbD ((hD_set_iff xb).mpr h)
  have hht_pos : 1 ≤ YW.rootedHeight xb := YW.one_le_rootedHeight xb
  by_cases hsrc : YW.IsSource xb
  · rw [hparW_src xb hsrc, hrk_s]
    have hnot_to_s : ¬ D1.Adj xb.1 s := fun h_in ↦
      hxb_nD (hDW_eq ▸ fun y hy ↦ (hsrc.eq_of_reflTransGen hy).symm ▸ h_in)
    obtain ⟨z, hxz, hsz⟩ := hroot_nbr_s xb hsrc
    exact (hanc_adj_M1 hxz hsz).elim (fun h1 ↦ (hnot_to_s h1).elim)
      fun h2 ↦ ⟨by omega, hD1_le_D2 h2⟩
  · let px := pyw xb hsrc
    have hpx_adj : YW.Adj px xb := hpyw xb hsrc
    by_cases hp_in : px ∈ DW
    · by_cases hsub_s : ∃ z : ({s}ᶜ : Set U), ReflTransGen YW.Adj xb z ∧ GU.Adj s z.1
      · rw [hparW_sub xb hsrc hp_in hsub_s, hrk_s]
        have hnot_to_s : ¬ D1.Adj xb.1 s := fun h_in ↦ hxb_nD (hDW_eq ▸ fun y hy ↦
          ((hYW_out.reflTransGen_iff_of_adj hpx_adj).mp hy).elim
            (fun h_eq ↦ h_eq ▸ h_in) (fun hyp ↦ (hDW_eq ▸ hp_in) y hyp))
        obtain ⟨z, hxz, hsz⟩ := hsub_s
        exact (hanc_adj_M1 hxz hsz).elim (fun h1 ↦ (hnot_to_s h1).elim)
          fun h2 ↦ ⟨by omega, hD1_le_D2 h2⟩
      · let idx_max := idxMax px hp_in
        rw [hparW_max xb hsrc hp_in hsub_s, hrk_D idx_max]
        obtain ⟨hne_u, hrtg_u⟩ := hidxMax_spec px hp_in
        let u_star : ({s}ᶜ : Set U) := ⟨(PD idx_max).1, hne_u⟩
        have hu_ne_xb : u_star ≠ xb := fun heq ↦
          hbD (congrArg Subtype.val heq ▸ (PD idx_max).2)
        have hdc_ux : YW.directedClosure.Adj u_star xb :=
          YW.directedClosure_adj.mpr ⟨hu_ne_xb, hrtg_u.tail hpx_adj⟩
        have := idx_max.isLt
        exact ⟨by omega, hdir_D2 hdc_ux⟩
    · rw [hparW_out xb hsrc hp_in, hrk_W px (fun h ↦ hp_in ((hD_set_iff px).mp h))]
      have hht_lt := hYW_out.isAcyclic.rootedHeight_lt_of_reflTransGen_ne
        (.single hpx_adj) (hYW_out.isLoopless.ne_of_adj hpx_adj)
      have hdc_px : YW.directedClosure.Adj px xb :=
        YW.directedClosure_adj.mpr ⟨hYW_out.isLoopless.ne_of_adj hpx_adj, .single hpx_adj⟩
      exact ⟨by omega, hdir_D2 hdc_px⟩

/-- Nonempty-`D_set` apex forest construction: given a Hamiltonian ordering `PD` of `D_set` in `D2`,
builds `YU ≤ D2` as a spanning rooted forest covering `GU`. -/
private lemma nonempty_D_apex_forest_aux {U : Type*} [Finite U] {GU : SimpleGraph U} {s : U}
    {YW : Digraph ({s}ᶜ : Set U)} (hYW_out : YW.IsOutForest)
    (hcov_W : GU.induce ({s}ᶜ : Set U) ≤ YW.forestClosure)
    {D1 D2 : Digraph U} (hD1_le_D2 : D1 ≤ D2)
    (hdir_D2 : ∀ {a b : ({s}ᶜ : Set U)}, YW.directedClosure.Adj a b → D2.Adj a.1 b.1)
    (hroot_nbr_s : ∀ r : ({s}ᶜ : Set U), YW.IsSource r →
      ∃ z : ({s}ᶜ : Set U), ReflTransGen YW.Adj r z ∧ GU.Adj s z.1)
    (hanc_adj_M1 : ∀ {y z : ({s}ᶜ : Set U)}, ReflTransGen YW.Adj y z → GU.Adj s z.1 →
      D1.Adj y.1 s ∨ D1.Adj s y.1)
    {DW : Set ({s}ᶜ : Set U)} (hDW_eq : DW = {x | ∀ y, ReflTransGen YW.Adj y x → D1.Adj y.1 s})
    {D_set : Set U} [Fintype D_set] (hs_not_D : s ∉ D_set)
    (hD_set_iff : ∀ x : ({s}ᶜ : Set U), x.1 ∈ D_set ↔ x ∈ DW)
    (hD_to_s : ∀ u ∈ D_set, D1.Adj u s)
    (pyw : ∀ (x : ({s}ᶜ : Set U)), ¬ YW.IsSource x → ({s}ᶜ : Set U))
    (hpyw : ∀ (x : ({s}ᶜ : Set U)) (hnsrc : ¬ YW.IsSource x), YW.Adj (pyw x hnsrc) x)
    (hkD_pos : 1 ≤ Fintype.card D_set) (PD : Fin (Fintype.card D_set) ≃ D_set)
    (hPD_step : ∀ i : Fin (Fintype.card D_set - 1),
      D2.Adj (PD ⟨i.1, by omega⟩).1 (PD ⟨i.1 + 1, by omega⟩).1) :
    ∃ YU : Digraph U, YU.IsRootedForest ∧ GU ≤ YU.forestClosure ∧ YU ≤ D2 := by
  classical
  let W : Set U := {s}ᶜ
  let kD := Fintype.card D_set
  let r₀ : U := (PD ⟨0, hkD_pos⟩).1
  let idxMax (px : W) (hp_in : px ∈ DW) : Fin kD :=
    Classical.choose (exists_max_anc_in_pd YW hD_set_iff PD px hp_in)
  have hidxMax_spec (px : W) (hp_in : px ∈ DW) :=
    Classical.choose_spec (exists_max_anc_in_pd YW hD_set_iff PD px hp_in)
  let maxAncD (px : W) (hp_in : px ∈ DW) : U := (PD (idxMax px hp_in)).1
  let parW (x : W) : U :=
    if hsrc : YW.IsSource x then s
    else if hp_in : pyw x hsrc ∈ DW then
      if ∃ z : W, ReflTransGen YW.Adj x z ∧ GU.Adj s z.1 then s
      else maxAncD (pyw x hsrc) hp_in
    else (pyw x hsrc).1
  let parU (u : U) : U :=
    if huD : u ∈ D_set then
      let idx := PD.symm ⟨u, huD⟩
      if idx.1 = 0 then u else (PD ⟨idx.1 - 1, by omega⟩).1
    else if hus : u = s then (PD ⟨kD - 1, by omega⟩).1 else parW ⟨u, hus⟩
  let YU : Digraph U := ⟨fun a b ↦ b ≠ r₀ ∧ parU b = a⟩
  let rkU (u : U) : ℕ :=
    if huD : u ∈ D_set then (PD.symm ⟨u, huD⟩).1
    else if hus : u = s then kD else kD + 1 + YW.rootedHeight ⟨u, hus⟩
  have hrk_D : ∀ idx : Fin kD, rkU (PD idx).1 = idx.1 := fun idx ↦ by
    have hmem : (PD idx).1 ∈ D_set := (PD idx).2
    have hsub : (⟨(PD idx).1, hmem⟩ : D_set) = PD idx := Subtype.ext rfl
    dsimp only [rkU]; simp only [hmem, ↓reduceDIte, hsub, PD.symm_apply_apply]
  have hrk_s : rkU s = kD := by dsimp only [rkU]; simp only [hs_not_D, ↓reduceDIte]
  have hrk_W : ∀ (x : W), x.1 ∉ D_set → rkU x.1 = kD + 1 + YW.rootedHeight x := fun x hx_nD ↦ by
    have hxs : x.1 ≠ s := x.2
    dsimp only [rkU]; simp only [hx_nD, hxs, ↓reduceDIte]; rfl
  have hrk_lt_and_M2 : ∀ {a b : U}, YU.Adj a b → rkU a < rkU b ∧ D2.Adj a b := by
    intro a b ⟨hb_ne, hpar_eq⟩
    subst hpar_eq
    by_cases hbD : b ∈ D_set
    · let idx := PD.symm ⟨b, hbD⟩
      have hidx_ne0 : idx.1 ≠ 0 := fun h0 ↦ hb_ne (congrArg Subtype.val
        (PD.symm_apply_eq.mp (Fin.ext h0 : idx = ⟨0, hkD_pos⟩)))
      have hpar_val : parU b = (PD ⟨idx.1 - 1, by omega⟩).1 := by
        dsimp only [parU]; simp only [hbD, ↓reduceDIte, idx, hidx_ne0, ite_false]
      have hb_PD : (PD idx).1 = b := congrArg Subtype.val (PD.apply_symm_apply ⟨b, hbD⟩)
      have hrk_b : rkU b = idx.1 := by rw [← hb_PD]; exact hrk_D idx
      rw [hpar_val, hrk_D ⟨idx.1 - 1, by omega⟩, hrk_b]
      refine ⟨by dsimp; omega, ?_⟩
      have hstep := hPD_step ⟨idx.1 - 1, by omega⟩
      have hsucc : (⟨idx.1 - 1 + 1, by omega⟩ : Fin kD) = idx := Fin.ext (by dsimp; omega)
      dsimp only at hstep; rwa [hsucc, hb_PD] at hstep
    · by_cases hbs : b = s
      · subst b
        have hpar_s : parU s = (PD ⟨kD - 1, by omega⟩).1 := by
          dsimp only [parU]; simp only [hs_not_D, ↓reduceDIte]
        rw [hpar_s, hrk_D ⟨kD - 1, by omega⟩, hrk_s]
        exact ⟨by dsimp; omega, hD1_le_D2 (hD_to_s _ (PD _).2)⟩
      · let xb : W := ⟨b, hbs⟩
        have hpar_b : parU b = parW xb := by
          dsimp only [parU]; simp only [hbD, hbs, ↓reduceDIte, xb]
        rw [hpar_b, hrk_W xb hbD]
        exact apex_parW_rk_lt_and_adj_aux hYW_out hD1_le_D2 hdir_D2 hroot_nbr_s hanc_adj_M1
          hDW_eq hD_set_iff pyw hpyw PD idxMax (fun px hp ↦ (hidxMax_spec px hp).1) parW
          (fun x hsrc ↦ by dsimp only [parW]; simp only [hsrc, ↓reduceDIte])
          (fun x hsrc hp_in hsub_s ↦ by
            dsimp only [parW, W]; simp only [hsrc, hp_in, hsub_s, ↓reduceDIte, ↓reduceIte])
          (fun x hsrc hp_in hsub_s ↦ by
            dsimp only [parW, W, maxAncD]; simp only [hsrc, hp_in, hsub_s, ↓reduceDIte, ↓reduceIte])
          (fun x hsrc hp_in ↦ by dsimp only [parW]; simp only [hsrc, hp_in, ↓reduceDIte])
          rkU hrk_D hrk_s hrk_W xb hbD
  have hYU_out : YU.IsOutForest :=
    isOutForest_of_parent_rank_lt rkU fun hadj ↦ (hrk_lt_and_M2 hadj).1
  have hPD_chain_YU : ∀ {i j : Fin kD}, i ≤ j → ReflTransGen YU.Adj (PD i).1 (PD j).1 := by
    refine pd_chain_reflTransGen_aux PD fun m i hm ↦ ?_
    let next_i : Fin kD := ⟨i.1 + (m + 1), hm⟩
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have hv := congrArg Fin.val (PD.injective (Subtype.ext heq : PD next_i = PD ⟨0, hkD_pos⟩))
      dsimp [next_i] at hv; omega
    · change parU (PD next_i).1 = (PD ⟨i.1 + m, _⟩).1
      have hmem : (PD next_i).1 ∈ D_set := (PD next_i).2
      have hsub : (⟨(PD next_i).1, hmem⟩ : D_set) = PD next_i := Subtype.ext rfl
      have hne0 : next_i.1 ≠ 0 := by dsimp [next_i]; omega
      dsimp only [parU]; simp only [hmem, ↓reduceDIte, hsub, PD.symm_apply_apply, hne0, ite_false]
      congr 1
  have hD_anc_s : ∀ u ∈ D_set, ReflTransGen YU.Adj u s := fun u hu ↦ by
    let idx := PD.symm ⟨u, hu⟩
    have hu_eq : (PD idx).1 = u := congrArg Subtype.val (PD.apply_symm_apply ⟨u, hu⟩)
    rw [← hu_eq]
    refine (hPD_chain_YU (i := idx) (j := ⟨kD - 1, by omega⟩)
      (by change idx.1 ≤ kD - 1; have := idx.isLt; omega)).tail
      ⟨fun hs_r₀ ↦ hs_not_D (hs_r₀ ▸ (PD ⟨0, hkD_pos⟩).2), ?_⟩
    dsimp only [parU]; simp only [hs_not_D, ↓reduceDIte]
  have hDW_up : ∀ {y x : W}, x ∈ DW → ReflTransGen YW.Adj y x → y ∈ DW := by
    rw [hDW_eq]; exact fun hx hyx z hzy ↦ hx z (hzy.trans hyx)
  refine ⟨YU, hYU_out.isRootedForest, ?_, fun a b hab ↦ (hrk_lt_and_M2 hab).2⟩
  have hparU_W : ∀ x : W, x ∉ DW → YU.Adj (parW x) x.1 := fun x hx_nD ↦ by
    have hx_nD_set : x.1 ∉ D_set := fun hd ↦ hx_nD ((hD_set_iff x).mp hd)
    have hxs : x.1 ≠ s := x.2
    refine ⟨fun hr ↦ hx_nD_set (hr ▸ (PD ⟨0, hkD_pos⟩).2), ?_⟩
    dsimp only [parU]; simp only [hx_nD_set, hxs, ↓reduceDIte]
  refine nonempty_D_forestClosure_le_aux hYW_out hcov_W hDW_up hD_set_iff PD pyw hpyw
    hPD_chain_YU hD_anc_s ?_ ?_ ?_ ?_
  · intro x hx_nD hsrc
    have hadj := hparU_W x hx_nD
    have h : parW x = s := by dsimp only [parW]; simp only [hsrc, ↓reduceDIte]
    rwa [h] at hadj
  · intro x hsrc hx_nD hp_in hsub_s
    have hadj := hparU_W x hx_nD
    have h : parW x = s := by
      dsimp only [parW, W]; simp only [hsrc, hp_in, hsub_s, ↓reduceDIte, ↓reduceIte]
    rwa [h] at hadj
  · intro x hsrc hx_nD hp_in hsub_s
    have hadj := hparU_W x hx_nD
    have h : parW x = (PD (idxMax (pyw x hsrc) hp_in)).1 := by
      dsimp only [parW, W, maxAncD]; simp only [hsrc, hp_in, hsub_s, ↓reduceDIte, ↓reduceIte]
    refine ⟨idxMax (pyw x hsrc) hp_in, ?_, (hidxMax_spec (pyw x hsrc) hp_in).2⟩
    rwa [h] at hadj
  · intro x hsrc hx_nD hp_in
    have hadj := hparU_W x hx_nD
    have h : parW x = (pyw x hsrc).1 := by dsimp only [parW]; simp only [hsrc, hp_in, ↓reduceDIte]
    rwa [h] at hadj

/-- Core inductive theorem for `2 ≤ p` at universe `u`: by induction on `t` with `G.treedepth ≤ t`,
`seq (tfaStepBound p t)` either includes an acyclic clique of size `p` or includes the directed
closure of a spanning rooted forest covering `G`. -/
private lemma tfa_dichotomy_le_aux.{u} (p : ℕ) (hp : 2 ≤ p) (t : ℕ) :
    ∀ {V : Type u} [Finite V] {D : Digraph V} {seq : ℕ → Digraph V},
      D.IsLoopless → D.IsTransFratAugSeq seq →
      D.toSimpleGraphInclusive.treedepth ≤ t →
      (seq (tfaStepBound p t)).HasAcyclicClique p ∨
        ∃ Y : Digraph V, Y.IsRootedForest ∧
          D.toSimpleGraphInclusive ≤ Y.forestClosure ∧
          Y.directedClosure ≤ seq (tfaStepBound p t) := by
  induction t with
  | zero =>
    intro V _ D seq _ _ htd
    have hE : IsEmpty V :=
      D.toSimpleGraphInclusive.treedepth_eq_zero_iff_isEmpty.mp (Nat.eq_zero_of_le_zero htd)
    refine .inr ⟨⊥, isOutForest_bot.isRootedForest, ?_, by simp⟩
    intro u
    exact (hE.false u).elim
  | succ t ih =>
    intro V _ D seq hD hseq htd
    classical
    let G := D.toSimpleGraphInclusive
    by_cases ht0 : t = 0
    · subst ht0
      by_cases hE : IsEmpty V
      · refine .inr ⟨⊥, isOutForest_bot.isRootedForest, ?_, by simp⟩
        intro u; exact (hE.false u).elim
      · have : Nonempty V := not_isEmpty_iff.mp hE
        have h1 : 1 ≤ G.treedepth := G.one_le_treedepth
        have htd_le1 : G.treedepth ≤ 1 := htd
        have hbot : G = ⊥ := G.treedepth_eq_one_iff_eq_bot.mp (by omega)
        refine .inr ⟨⊥, isOutForest_bot.isRootedForest, ?_, by simp⟩
        change G ≤ (⊥ : Digraph V).forestClosure
        rw [hbot, forestClosure_bot]
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      let N := tfaStepBound p (t + 1)
      have hconn_case : ∀ {U : Type u} [Finite U] [Nonempty U] {DU : Digraph U}
          {seqU : ℕ → Digraph U},
          DU.IsLoopless → DU.IsTransFratAugSeq seqU →
          DU.toSimpleGraphInclusive.Connected →
          DU.toSimpleGraphInclusive.treedepth ≤ t + 1 →
          (seqU N).HasAcyclicClique p ∨
            ∃ YU : Digraph U, YU.IsRootedForest ∧
              DU.toSimpleGraphInclusive ≤ YU.forestClosure ∧
              YU.directedClosure ≤ seqU N := by
        intro U _ _ DU seqU hDU hseqU hGU_conn hGU_td
        let instFT2 : Fintype U := Fintype.ofFinite _
        let GU := DU.toSimpleGraphInclusive
        by_cases hle_t : GU.treedepth ≤ t
        · have hmono : seqU (tfaStepBound p t) ≤ seqU N :=
            hseqU.mono (one_le_tfaStepBound p t) (tfaStepBound_mono_right p (Nat.le_succ t))
          rcases ih hDU hseqU hle_t with hcl | ⟨YU, hYU, hcov, hdir⟩
          · exact .inl (hcl.mono hmono)
          · exact .inr ⟨YU, hYU, hcov, hdir.trans hmono⟩
        · have hcard_gt1 : 1 < Nat.card U := by
            by_contra hle1
            have hc_pos : 0 < Nat.card U := Nat.card_pos
            have hc_eq1 : Nat.card U = 1 := by omega
            have htd1 : GU.treedepth = 1 := GU.treedepth_eq_one_of_natCard_eq_one hc_eq1
            change ¬ (GU.treedepth ≤ t) at hle_t
            omega
          have hrec := hGU_conn.treedepth_eq_one_add_sInf hcard_gt1
          obtain ⟨s, -, hs_eq⟩ :=
            Nat.sInf_mem (Set.Nonempty.image
              (fun u : U ↦ (GU.induce ({u}ᶜ : Set U)).treedepth) Set.univ_nonempty)
          have htd_compl : (GU.induce ({s}ᶜ : Set U)).treedepth ≤ t := by
            dsimp only [GU] at hs_eq hGU_td ⊢
            rw [hrec] at hGU_td
            omega
          let W : Set U := {s}ᶜ
          let M := tfaStepBound p t
          have hM1 : 1 ≤ M := one_le_tfaStepBound p t
          have hN_eq : N = M + 2 + Nat.clog 2 p := tfaStepBound_succ p ht1
          have hundir_W : (DU.induce W).toSimpleGraphInclusive = GU.induce W :=
            toSimpleGraphInclusive_induce_aux DU W
          -- Apply IH at t directly to W = {s}ᶜ!
          rcases ih (hDU.induce W) (hseqU.induce W) (hundir_W ▸ htd_compl) with
            hcl_W | ⟨YW, hYW, hcov_W, hdir_W⟩
          · exact .inl (hcl_W.of_induce.mono (hseqU.mono hM1 (by omega)))
          · rw [hundir_W] at hcov_W
            have hYW_out : YW.IsOutForest := hYW.isOutForest
            have hroot_nbr_s : ∀ r : W, YW.IsSource r →
                ∃ z : W, ReflTransGen YW.Adj r z ∧ GU.Adj s z.1 :=
              exists_descendant_adj_apex hGU_conn s hYW_out hcov_W
            have hseqU_un := (DU.isTransFratAugSeq_def seqU) ▸ hseqU
            have htfa1 := (seqU M).isOneTransFratAug_def (seqU (M + 1)) ▸ hseqU_un.2 M hM1
            have htfa2_raw : (seqU (M + 1)).IsOneTransFratAug (seqU (M + 2)) :=
              hseqU_un.2 (M + 1) (by omega)
            have htfa2 := (seqU (M + 1)).isOneTransFratAug_def (seqU (M + 2)) ▸ htfa2_raw
            have hDU_le_M : DU ≤ seqU M := hseqU_un.1 ▸ hseqU.mono le_rfl hM1
            have hanc_adj_M1 : ∀ {y z : W}, ReflTransGen YW.Adj y z → GU.Adj s z.1 →
                (seqU (M + 1)).Adj y.1 s ∨ (seqU (M + 1)).Adj s y.1 := by
              intro y z hyz hsz
              have hsz_DU : DU.Adj s z.1 ∨ DU.Adj z.1 s :=
                ((SimpleGraph.fromRel_adj _ _ _).mp hsz).2
              by_cases hyz_eq : y = z
              · subst hyz_eq
                exact hsz_DU.elim (fun h1 ↦ .inr (htfa1.1 (hDU_le_M h1)))
                  (fun h2 ↦ .inl (htfa1.1 (hDU_le_M h2)))
              · have hyz_M : (seqU M).Adj y.1 z.1 :=
                  induce_adj.mp (hdir_W (YW.directedClosure_adj.mpr ⟨hyz_eq, hyz⟩))
                exact hsz_DU.elim (fun h1 ↦ htfa1.2.2 y.2 hyz_M (hDU_le_M h1))
                  (fun h2 ↦ .inl (htfa1.2.1 y.2 hyz_M (hDU_le_M h2)))
            let DW : Set W := {x : W | ∀ y : W, ReflTransGen YW.Adj y x → (seqU (M + 1)).Adj y.1 s}
            let D_set : Set U := Subtype.val '' DW
            have hs_not_D : s ∉ D_set := by rintro ⟨w, -, hws⟩; exact w.2 hws
            have hD_set_iff : ∀ x : W, x.1 ∈ D_set ↔ x ∈ DW := fun x ↦
              ⟨by rintro ⟨w, hw, hwx⟩; exact (Subtype.ext hwx : w = x) ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩
            have hD_to_s : ∀ u ∈ D_set, (seqU (M + 1)).Adj u s := by
              rintro u ⟨x, hx, rfl⟩; exact hx x .refl
            have hex_pyw : ∀ (x : W), ¬ YW.IsSource x → ∃ p_x : W, YW.Adj p_x x := fun x hnsrc ↦ by
              rw [YW.isSource_def] at hnsrc; push Not at hnsrc; exact hnsrc
            let pyw (x : W) (hnsrc : ¬ YW.IsSource x) : W := Classical.choose (hex_pyw x hnsrc)
            have hpyw (x : W) (hnsrc : ¬ YW.IsSource x) : YW.Adj (pyw x hnsrc) x :=
              Classical.choose_spec (hex_pyw x hnsrc)
            have hdir_D2 : ∀ {a b : W}, YW.directedClosure.Adj a b → (seqU (M + 2)).Adj a.1 b.1 :=
              fun hdc ↦ htfa2.1 (htfa1.1 (induce_adj.mp (hdir_W hdc)))
            have hex_YU : ∃ YU : Digraph U, YU.IsRootedForest ∧
                GU ≤ YU.forestClosure ∧ YU ≤ seqU (M + 2) := by
              by_cases hD_ne : D_set.Nonempty
              · cases nonempty_fintype D_set
                obtain ⟨hkD_pos, PD, hPD_step⟩ :=
                  exists_hamiltonian_equiv_of_frat htfa2_raw hD_ne hD_to_s
                exact nonempty_D_apex_forest_aux hYW_out hcov_W htfa2.1 hdir_D2 hroot_nbr_s
                  hanc_adj_M1 rfl hs_not_D hD_set_iff hD_to_s pyw hpyw hkD_pos PD hPD_step
              · exact empty_D_apex_forest_aux hYW_out hcov_W htfa2.1 hdir_D2 hroot_nbr_s
                  hanc_adj_M1 pyw hpyw fun x hx ↦ hD_ne ⟨x.1, (hD_set_iff x).mpr hx⟩
            obtain ⟨YU, hYU, hcov_U, hYU_le⟩ := hex_YU
            rw [hN_eq]
            rcases close_forest_or_hasAcyclicClique_aux hseqU (by omega : 1 ≤ M + 2) hp
              hYU hYU_le with hcl | hdir
            · exact .inl hcl
            · exact .inr ⟨YU, hYU, hcov_U, hdir⟩
      by_cases hcl_V : ∃ C : G.ConnectedComponent, ((seq N).induce C.supp).HasAcyclicClique p
      · obtain ⟨C, hC_cl⟩ := hcl_V
        exact .inl hC_cl.of_induce
      · push Not at hcl_V
        refine .inr (lift_component_forests_aux fun C ↦ ?_)
        have hconn_C : (G.induce C.supp).Connected := C.connected_toSimpleGraph
        have : Nonempty C.supp := hconn_C.nonempty
        have hundir_C : (D.induce C.supp).toSimpleGraphInclusive = G.induce C.supp :=
          toSimpleGraphInclusive_induce_aux D C.supp
        have hconn_DC : (D.induce C.supp).toSimpleGraphInclusive.Connected := by
          rwa [hundir_C]
        have htd_DC : (D.induce C.supp).toSimpleGraphInclusive.treedepth ≤ t + 1 := by
          rw [hundir_C]
          exact (G.treedepth_induce_le C.supp).trans htd
        rcases hconn_case (hD.induce C.supp) (hseq.induce C.supp) hconn_DC htd_DC with
          hcl | ⟨YC, hYC, hcov_C, hdir_C⟩
        · exact (hcl_V C hcl).elim
        · rw [hundir_C] at hcov_C
          exact ⟨YC, hYC, hcov_C, hdir_C⟩

/-- For any finite loopless digraph `D`,
`1`-indexed transitive fraternal augmentation sequence `seq` of `D`, and `p : ℕ`, at step
`N = tfaStepBound p D.toSimpleGraphInclusive.treedepth`, either `(seq N).HasAcyclicClique p` or
there exists a spanning rooted forest `Y` covering `D.toSimpleGraphInclusive` with
`Y.directedClosure ≤ seq N`. -/
theorem IsTransFratAugSeq.hasAcyclicClique_or_exists_isRootedForest {V : Type*} [Finite V]
    {D : Digraph V} {seq : ℕ → Digraph V} (hD : D.IsLoopless) (hseq : D.IsTransFratAugSeq seq)
    (p : ℕ) :
    (seq (tfaStepBound p D.toSimpleGraphInclusive.treedepth)).HasAcyclicClique p ∨
      ∃ Y : Digraph V, Y.IsRootedForest ∧
        D.toSimpleGraphInclusive ≤ Y.forestClosure ∧
        Y.directedClosure ≤ seq (tfaStepBound p D.toSimpleGraphInclusive.treedepth) := by
  rcases p with _ | _ | p'
  · exact .inl (hasAcyclicClique_zero _)
  · by_cases hE : IsEmpty V
    · refine .inr ⟨⊥, isOutForest_bot.isRootedForest, ?_, by simp⟩
      intro u; exact (hE.false u).elim
    · have : Nonempty V := not_isEmpty_iff.mp hE
      exact .inl (hasAcyclicClique_one_of_nonempty _)
  · exact tfa_dichotomy_le_aux (p' + 2) (by omega) _ hD hseq le_rfl

/-- When `D.toSimpleGraphInclusive` is connected, either
`(seq (tfaStepBound p D.toSimpleGraphInclusive.treedepth)).HasAcyclicClique p` or there exists a
spanning rooted tree `Y` covering `D.toSimpleGraphInclusive` whose directed closure lies in
`seq (tfaStepBound p D.toSimpleGraphInclusive.treedepth)`. -/
theorem IsTransFratAugSeq.hasAcyclicClique_or_exists_isRootedTree {V : Type*} [Finite V]
    {D : Digraph V} {seq : ℕ → Digraph V} (hD : D.IsLoopless)
    (hseq : D.IsTransFratAugSeq seq) (hG : D.toSimpleGraphInclusive.Connected) (p : ℕ) :
    (seq (tfaStepBound p D.toSimpleGraphInclusive.treedepth)).HasAcyclicClique p ∨
      ∃ Y : Digraph V, Y.IsRootedTree ∧
        D.toSimpleGraphInclusive ≤ Y.forestClosure ∧
        Y.directedClosure ≤ seq (tfaStepBound p D.toSimpleGraphInclusive.treedepth) := by
  rcases hseq.hasAcyclicClique_or_exists_isRootedForest hD p with hcl | ⟨Y, hY, hcov, hdir⟩
  · exact .inl hcl
  · exact .inr ⟨Y, hY.isRootedTree_of_connected hG hcov, hcov, hdir⟩

/-- For any finite loopless digraph `D`, `1`-indexed transitive
fraternal augmentation sequence `seq` of `D`, and `p : ℕ`, at step `R(p) = tfaStepBound p p`,
either `(seq (tfaStepBound p p)).HasAcyclicClique p` or `D.toSimpleGraphInclusive.treedepth < p`
(hence `≤ p - 1`) and there exists a spanning rooted forest `Y` covering `D.toSimpleGraphInclusive`
with `Y.directedClosure ≤ seq (tfaStepBound p p)`. -/
theorem IsTransFratAugSeq.hasAcyclicClique_or_treedepth_lt {V : Type*} [Finite V]
    {D : Digraph V} {seq : ℕ → Digraph V} (hD : D.IsLoopless) (hseq : D.IsTransFratAugSeq seq)
    (p : ℕ) :
    (seq (tfaStepBound p p)).HasAcyclicClique p ∨
      (D.toSimpleGraphInclusive.treedepth < p ∧
        ∃ Y : Digraph V, Y.IsRootedForest ∧
          D.toSimpleGraphInclusive ≤ Y.forestClosure ∧
          Y.directedClosure ≤ seq (tfaStepBound p p)) := by
  classical
  let G := D.toSimpleGraphInclusive
  rcases p with _ | _ | p_base
  · exact .inl (hasAcyclicClique_zero _)
  · by_cases hE : IsEmpty V
    · have htd0 : G.treedepth = 0 := @SimpleGraph.treedepth_of_isEmpty V hE G
      refine .inr ⟨by change G.treedepth < 1; omega, ⊥, isOutForest_bot.isRootedForest, ?_, by simp⟩
      intro u; exact (hE.false u).elim
    · have : Nonempty V := not_isEmpty_iff.mp hE
      exact .inl (hasAcyclicClique_one_of_nonempty _)
  · let p := p_base + 2
    by_cases hlt : G.treedepth < p
    · have hmono : seq (tfaStepBound p G.treedepth) ≤ seq (tfaStepBound p p) :=
        hseq.mono (one_le_tfaStepBound p _) (tfaStepBound_mono_right p hlt.le)
      rcases hseq.hasAcyclicClique_or_exists_isRootedForest hD p with hcl | ⟨Y, hY, hcov, hdir⟩
      · exact .inl (hcl.mono hmono)
      · exact .inr ⟨hlt, Y, hY, hcov, hdir.trans hmono⟩
    · left
      have hge : p ≤ G.treedepth := by omega
      obtain ⟨U, hU_conn, hU_td⟩ := G.exists_connected_induce_treedepth_eq (by omega) hge
      have : Nonempty U := hU_conn.nonempty
      have hundir_U : (D.induce U).toSimpleGraphInclusive = G.induce U :=
        toSimpleGraphInclusive_induce_aux D U
      have hU_td' : (D.induce U).toSimpleGraphInclusive.treedepth = p := hundir_U ▸ hU_td
      have hdich := (hseq.induce U).hasAcyclicClique_or_exists_isRootedForest (hD.induce U) p
      rw [hU_td'] at hdich
      rcases hdich with hcl | ⟨YU, hYU, hcov_U, hdir_U⟩
      · exact hcl.of_induce
      · rw [hundir_U] at hcov_U
        have hht_ge : p ≤ YU.forestHeight := by
          rw [← hU_td]
          exact (G.induce U).treedepth_le_iff.mpr ⟨YU, hYU, hcov_U, le_rfl⟩
        have hex_v : ∃ v : U, p ≤ YU.rootedHeight v := by
          by_contra! hall
          have hle_all : YU.forestHeight ≤ p - 1 :=
            YU.forestHeight_le_iff.mpr fun v ↦ Nat.le_sub_one_of_lt (hall v)
          omega
        obtain ⟨v, hv⟩ := hex_v
        obtain ⟨ℓ, P, hP_path, -, -, -, hP_len⟩ :=
          outForest_ancestor_chain_aux hYU.isOutForest v
        have hP_un := (YU.isDirPath_def P) ▸ hP_path
        let P₀ : Fin p → U := fun i ↦ P ⟨i.1, by omega⟩
        have hP₀_inj : Function.Injective P₀ :=
          fun i j hij ↦ Fin.ext (Fin.mk.inj_iff.mp (hP_un.1 hij))
        have hcl_U : ((seq (tfaStepBound p p)).induce U).HasAcyclicClique p := by
          refine hasAcyclicClique_of_chain_adj_aux hP₀_inj fun {i j} hij ↦ ?_
          have hrtg_ij : ReflTransGen YU.Adj (P₀ i) (P₀ j) := by
            have hstep : ∀ (d : ℕ) (hd : i.1 + d ≤ ℓ),
                ReflTransGen YU.Adj (P₀ i) (P ⟨i.1 + d, by omega⟩) := by
              intro d
              induction d with
              | zero => intro _; exact .refl
              | succ d ih_d =>
                intro hd
                exact (ih_d (by omega)).tail (hP_un.2 ⟨i.1 + d, by omega⟩)
            have hj_eq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (ℓ + 1)) = ⟨j.1, by omega⟩ :=
              Fin.ext (by dsimp; change i.1 < j.1 at hij; omega)
            simpa [P₀, hj_eq] using hstep (j.1 - i.1) (by omega)
          have hne_ij : P₀ i ≠ P₀ j := fun heq ↦ hij.ne (hP₀_inj heq)
          exact hdir_U (YU.directedClosure_adj.mpr ⟨hne_ij, hrtg_ij⟩)
        exact hcl_U.of_induce

end FraternalForestDichotomy

end Digraph
