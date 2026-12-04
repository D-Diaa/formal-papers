module

public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.MatroidRelaxation.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.WheelMatroid
public import PaperLib.Combinatorics.StructuralDecomposition.TutteExcludedMinor

/-!
# Canonical Wheel and Whirl Matroids

This module defines the canonical wheel matroids $\mathcal{W}_n$ ($n \ge 3$) and canonical whirl
matroids $\mathcal{W}^n$ ($n \ge 2$) on `Fin (2 * n)`, establishes their ground sets, finiteness,
ranks, representability properties, circuit–hyperplane relaxation relationship, and self-duality,
and defines the isomorphism-invariant predicates `Matroid.isWheel` and `Matroid.isWhirl` on
arbitrary universe-polymorphic matroids `M : Matroid α`.

## Main declarations

- **Canonical wheel matroids $\mathcal{W}_n$ (`n ≥ 3`)**: `Matroid.wheelMatroid`,
  `Matroid.wheelRimSet`, `Matroid.wheelMatroid_rank`, `Matroid.wheelMatroid_isGraphic`,
  `Matroid.wheelMatroid_isRegular`, `Matroid.wheelMatroid_isBinary`,
  `Matroid.wheelMatroid_isCircuitHyperplane_rim`, `Matroid.wheelMatroid_dual_isIso`.
- **Canonical whirl matroids $\mathcal{W}^n$ (`n ≥ 2`)**: `Matroid.whirlMatroid`,
  `Matroid.whirlMatroid_rank`, `Matroid.whirlMatroid_not_isBinary`,
  `Matroid.whirlMatroid_dual_isIso`.
- **Isomorphism-invariant predicates & duality**: `Matroid.isWheel`, `Matroid.isWhirl`,
  `Matroid.isWheel_dual_iff`, `Matroid.isWhirl_dual_iff`.
- **Witnesses**: `Matroid.wheelMatroid_three_isWheel`, `Matroid.wheelMatroid_three_not_isWhirl`,
  `Matroid.whirlMatroid_three_isWhirl`, `Matroid.whirlMatroid_three_not_isWheel`.
-/

@[expose] public section

open Set Function
open scoped Graph

namespace Matroid

/-! ### 1. Canonical Wheel Matroids $\mathcal{W}_n$ ($n \ge 3$) -/

section CanonicalWheels

/-- The canonical wheel matroid $\mathcal{W}_n$ ($n \ge 3$) on `Fin (2 * n)`, defined as the cycle
matroid of the wheel graph on hub `none` and `n` rim vertices. -/
noncomputable def wheelMatroid (n : ℕ) (hn : 3 ≤ n) : Matroid (Fin (2 * n)) :=
  (wheelGraph n hn (Function.Embedding.refl _)).cycleMatroid

/-- Unfolded definition of `Matroid.wheelMatroid`. -/
theorem wheelMatroid_def (n : ℕ) (hn : 3 ≤ n) :
    wheelMatroid n hn = (wheelGraph n hn (Function.Embedding.refl _)).cycleMatroid := rfl

/-- The ground set of `wheelMatroid n hn` is `Set.univ : Set (Fin (2 * n))`. -/
@[simp] theorem wheelMatroid_ground (n : ℕ) (hn : 3 ≤ n) :
    (wheelMatroid n hn).E = Set.univ := by
  rw [wheelMatroid_def, Graph.cycleMatroid_ground, wheelGraph_edgeSet]
  exact Set.range_eq_univ.mpr fun x ↦ ⟨x, rfl⟩

/-- The rim edge set of `wheelMatroid n hn`, consisting of the `n` odd-indexed edges `2 * i + 1`
(`i : Fin n`). -/
def wheelRimSet (n : ℕ) : Set (Fin (2 * n)) :=
  Set.range fun i : Fin n ↦ ⟨2 * i.val + 1, by omega⟩

/-- Unfolded definition of `Matroid.wheelRimSet`. -/
theorem wheelRimSet_def (n : ℕ) :
    wheelRimSet n = Set.range fun i : Fin n ↦ ⟨2 * i.val + 1, by omega⟩ := rfl

/-- Membership in `wheelRimSet n` characterizes odd-indexed elements of `Fin (2 * n)`. -/
@[simp] theorem mem_wheelRimSet_iff {n : ℕ} {x : Fin (2 * n)} :
    x ∈ wheelRimSet n ↔ x.val % 2 = 1 := by
  refine ⟨?_, fun hx ↦ ⟨⟨x.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
  rintro ⟨i, rfl⟩
  dsimp
  omega

/-- The rim edge set `wheelRimSet n` has cardinality `n`. -/
@[simp] theorem wheelRimSet_ncard (n : ℕ) : (wheelRimSet n).ncard = n := by
  rw [wheelRimSet_def,
    Set.ncard_range_of_injective (fun i j h ↦ Fin.ext (by simp only [Fin.ext_iff] at h; omega)),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every canonical wheel matroid `wheelMatroid n hn` is finite. -/
instance wheelMatroid_finite (n : ℕ) (hn : 3 ≤ n) : (wheelMatroid n hn).Finite :=
  ⟨by rw [wheelMatroid_ground]; exact Set.finite_univ⟩

/-- The canonical wheel matroid `wheelMatroid n hn` has rank `n`. -/
theorem wheelMatroid_rank (n : ℕ) (hn : 3 ≤ n) : (wheelMatroid n hn).rank = n :=
  wheelGraph_cycleMatroid_rank n hn (Function.Embedding.refl _)

/-- Every canonical wheel matroid `wheelMatroid n hn` is graphic. -/
theorem wheelMatroid_isGraphic (n : ℕ) (hn : 3 ≤ n) : (wheelMatroid n hn).IsGraphic :=
  IsGraphic.of_cycleMatroid _

/-- Every canonical wheel matroid `wheelMatroid n hn` is regular. -/
theorem wheelMatroid_isRegular (n : ℕ) (hn : 3 ≤ n) : (wheelMatroid n hn).IsRegular :=
  cycleMatroid_isRegular _

/-- Every canonical wheel matroid `wheelMatroid n hn` is binary. -/
theorem wheelMatroid_isBinary (n : ℕ) (hn : 3 ≤ n) : (wheelMatroid n hn).IsBinary :=
  (wheelMatroid_isRegular n hn).isBinary

private def rimVertex (n : ℕ) (hn : 3 ≤ n) (k : ℕ) : Option (Fin n) :=
  some ⟨k % n, Nat.mod_lt _ (by omega)⟩

private def rimEdge (n : ℕ) (_hn : 3 ≤ n) (j : ℕ) (hj : j < n) : Fin (2 * n) :=
  ⟨2 * j + 1, by omega⟩

private lemma rimLink (n : ℕ) (hn : 3 ≤ n) (j : ℕ) (hj : j < n) :
    (wheelGraph n hn (Function.Embedding.refl _)).IsLink
      (rimEdge n hn j hj) (rimVertex n hn j) (rimVertex n hn (j + 1)) := by
  refine ⟨rimEdge n hn j hj, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [rimEdge, rimVertex, Nat.mod_eq_of_lt hj, show (2 * j + 1) % 2 = 1 by omega,
      show (2 * j + 1) / 2 = j by omega]
  · simp [rimEdge, rimVertex, show (2 * j + 1) % 2 = 1 by omega,
      show (2 * j + 1) / 2 = j by omega]

private def rimTailWalk (n : ℕ) (hn : 3 ≤ n) :
    ∀ (d k : ℕ), k + d = n →
      (wheelGraph n hn (Function.Embedding.refl _)).Walk (rimVertex n hn k) (rimVertex n hn n)
  | 0, k, h => by
    have hk : k = n := by omega
    subst k; exact Graph.Walk.nil
  | d + 1, k, h =>
    Graph.Walk.cons (rimEdge n hn k (by omega)) (rimLink n hn k (by omega))
      (rimTailWalk n hn d (k + 1) (by omega))

private lemma rimTailWalk_support (n : ℕ) (hn : 3 ≤ n) :
    ∀ (d k : ℕ) (hkd : k + d = n) {v : Option (Fin n)},
      v ∈ (rimTailWalk n hn d k hkd).support → ∃ j, k ≤ j ∧ j ≤ n ∧ v = rimVertex n hn j
  | 0, k, hkd, v, hv => by
    have hk : k = n := by omega
    subst k
    simp only [rimTailWalk, Graph.Walk.support_nil, List.mem_singleton] at hv
    exact ⟨n, le_rfl, le_rfl, hv⟩
  | d + 1, k, hkd, v, hv => by
    simp only [rimTailWalk, Graph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨k, le_rfl, by omega, rfl⟩
    · obtain ⟨j, hkj, hjn, rfl⟩ := rimTailWalk_support n hn d (k + 1) (by omega) hv
      exact ⟨j, by omega, hjn, rfl⟩

private lemma rimTailWalk_isPath (n : ℕ) (hn : 3 ≤ n) :
    ∀ (d k : ℕ) (hkd : k + d = n), 1 ≤ k → (rimTailWalk n hn d k hkd).IsPath
  | 0, k, hkd, _ => by
    have hk : k = n := by omega
    subst k
    simp only [rimTailWalk]
    simp
  | d + 1, k, hkd, hk1 => by
    simp only [rimTailWalk]
    refine (Graph.Walk.isPath_cons _ _ _).mpr
      ⟨rimTailWalk_isPath n hn d (k + 1) (by omega) (by omega), fun hmem ↦ ?_⟩
    obtain ⟨j, hkj, hjn, hv⟩ := rimTailWalk_support n hn d (k + 1) (by omega) hmem
    have hmod : k % n = j % n := by
      have hv' := congr_arg (Option.map Fin.val) hv
      simpa [rimVertex] using hv'
    rw [Nat.mod_eq_of_lt (by omega : k < n)] at hmod
    by_cases hjlt : j < n
    · rw [Nat.mod_eq_of_lt hjlt] at hmod; omega
    · have hjn_eq : j = n := by omega
      subst hjn_eq
      rw [Nat.mod_self] at hmod; omega

private lemma rimTailWalk_edges (n : ℕ) (hn : 3 ≤ n) :
    ∀ (d k : ℕ) (hkd : k + d = n) (e : Fin (2 * n)),
      e ∈ (rimTailWalk n hn d k hkd).edges ↔ ∃ j, k ≤ j ∧ ∃ hj : j < n, e = rimEdge n hn j hj
  | 0, k, hkd, e => by
    have hk : k = n := by omega
    subst k
    simp only [rimTailWalk, Graph.Walk.edges_nil, List.not_mem_nil, false_iff, not_exists]
    intro j ⟨hkj, hj, _⟩; omega
  | d + 1, k, hkd, e => by
    simp only [rimTailWalk, Graph.Walk.edges_cons, List.mem_cons,
      rimTailWalk_edges n hn d (k + 1) (by omega)]
    refine ⟨fun h ↦ h.elim (fun he ↦ ⟨k, le_rfl, by omega, he⟩)
        (fun ⟨j, hkj, hj, he⟩ ↦ ⟨j, by omega, hj, he⟩),
      fun ⟨j, hkj, hj, he⟩ ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; exact Or.inl he
    · exact Or.inr ⟨j, by omega, hj, he⟩

private def walkCastRight {V E : Type*} {G : Graph V E} {u v w : V}
    (h : v = w) (p : G.Walk u v) : G.Walk u w :=
  h ▸ p

private lemma walkCastRight_isPath {V E : Type*} {G : Graph V E} {u v w : V}
    (h : v = w) (p : G.Walk u v) (hp : p.IsPath) :
    (walkCastRight h p).IsPath := by
  cases h; exact hp

private lemma walkCastRight_edges {V E : Type*} {G : Graph V E} {u v w : V}
    (h : v = w) (p : G.Walk u v) :
    (walkCastRight h p).edges = p.edges := by
  cases h; rfl

/-- The rim cycle `wheelRimSet n` is a circuit of `wheelMatroid n hn`. -/
theorem wheelMatroid_isCircuit_rim (n : ℕ) (hn : 3 ≤ n) :
    (wheelMatroid n hn).IsCircuit (wheelRimSet n) := by
  rw [wheelMatroid_def, Graph.cycleMatroid_isCircuit_iff]
  have h0n : rimVertex n hn n = rimVertex n hn 0 := by simp [rimVertex]
  let tail := rimTailWalk n hn (n - 1) 1 (by omega)
  let p := Graph.Walk.cons (rimEdge n hn 0 (by omega)) (rimLink n hn 0 (by omega))
    (walkCastRight h0n tail)
  refine ⟨rimVertex n hn 0, Set.mem_univ _, p, ?_, ?_⟩
  · rw [Graph.Walk.cons_isCycle_iff]
    refine ⟨walkCastRight_isPath h0n tail
      (rimTailWalk_isPath n hn (n - 1) 1 (by omega) le_rfl), fun hmem ↦ ?_⟩
    rw [walkCastRight_edges] at hmem
    obtain ⟨j, hj1, hj, he⟩ := (rimTailWalk_edges n hn (n - 1) 1 (by omega) _).mp hmem
    have hv : (1 : ℕ) = 2 * j + 1 := congr_arg Fin.val he
    omega
  · ext e
    have hcons : Graph.Walk.cons (rimEdge n hn 0 (by omega)) (rimLink n hn 0 (by omega)) tail =
        rimTailWalk n hn ((n - 1) + 1) 0 (by omega) := rfl
    simp only [p, Set.mem_ofPred_eq, Graph.Walk.edges_cons, List.mem_cons, walkCastRight_edges]
    have hedges : (e = rimEdge n hn 0 (by omega) ∨ e ∈ tail.edges) ↔
        e ∈ (rimTailWalk n hn ((n - 1) + 1) 0 (by omega)).edges := by
      rw [← hcons, Graph.Walk.edges_cons, List.mem_cons]
    rw [hedges, rimTailWalk_edges n hn ((n - 1) + 1) 0 (by omega), mem_wheelRimSet_iff]
    refine ⟨fun ⟨j, _, hj, he⟩ ↦ by subst he; dsimp [rimEdge]; omega,
      fun he ↦ ⟨e.val / 2, Nat.zero_le _, by omega, Fin.ext (by dsimp [rimEdge]; omega)⟩⟩

private lemma wheelGraph_isLink_spoke' (n : ℕ) (hn : 3 ≤ n) (j : Fin n) :
    (wheelGraph n hn (Function.Embedding.refl _)).IsLink
      ⟨2 * j.val, by omega⟩ none (some j) :=
  ⟨⟨2 * j.val, by omega⟩, rfl, Or.inl ⟨by simp, by simp⟩⟩

private lemma wheelGraph_isLink_rim' (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (wheelGraph n hn (Function.Embedding.refl _)).IsLink
      ⟨2 * i.val + 1, by omega⟩ (some i)
      (some ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  refine ⟨⟨2 * i.val + 1, by omega⟩, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega]
  · simp [show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega]

private lemma wheelGraph_reachable (n : ℕ) (hn : 3 ≤ n) (x y : Option (Fin n)) :
    (wheelGraph n hn (Function.Embedding.refl _)).Reachable x y := by
  have h0 : ∀ z : Option (Fin n),
      (wheelGraph n hn (Function.Embedding.refl _)).Reachable none z := fun z ↦ by
    cases z with
    | none => exact Graph.Reachable.refl (Set.mem_univ _)
    | some j => exact (wheelGraph_isLink_spoke' n hn j).reachable
  exact (h0 x).symm.trans (h0 y)

private lemma wheelGraph_bondMatroid_isCircuit_of_cut {n : ℕ} {hn : 3 ≤ n}
    {D : Set (Fin (2 * n))} {u v : Option (Fin n)}
    (hcut : ¬ ((wheelGraph n hn (Function.Embedding.refl _)).deleteEdges D).Reachable u v)
    (hconn : ∀ e ∈ D, ∀ z : Option (Fin n),
      ((wheelGraph n hn (Function.Embedding.refl _)).deleteEdges (D \ {e})).Reachable none z) :
    (wheelMatroid n hn).IsCocircuit D := by
  let G := wheelGraph n hn (Function.Embedding.refl _)
  rw [isCocircuit_def, wheelMatroid_def, ← Graph.bondMatroid_def]
  change G.bondMatroid.IsCircuit D
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  have hEG : E(G) = Set.univ := by
    rw [wheelGraph_edgeSet]; exact Set.range_eq_univ.mpr fun x ↦ ⟨x, rfl⟩
  refine ⟨?_, fun e heD ↦ ?_⟩
  · rw [dep_iff, Graph.bondMatroid_indep_iff, Graph.bondMatroid_ground, hEG,
      and_iff_left (Set.subset_univ _)]
    exact fun hreach ↦ hcut ((hreach.2 (x := u) (y := v)).mpr (wheelGraph_reachable n hn u v))
  · rw [Graph.bondMatroid_indep_iff, hEG, and_iff_right (Set.subset_univ _)]
    exact fun x y ↦ iff_of_true ((hconn e heD x).symm.trans (hconn e heD y))
      (wheelGraph_reachable n hn x y)

private lemma wheelGraph_rim_reachable_of_disjoint {n : ℕ} {hn : 3 ≤ n}
    {D : Set (Fin (2 * n))} (hdisj : Disjoint D (wheelRimSet n)) (j : Fin n) :
    ((wheelGraph n hn (Function.Embedding.refl _)).deleteEdges D).Reachable
      (some ⟨0, by omega⟩) (some j) := by
  let G := wheelGraph n hn (Function.Embedding.refl _)
  have hstep : ∀ m : ℕ,
      (G.deleteEdges D).Reachable (some ⟨0, by omega⟩)
        (some ⟨m % n, Nat.mod_lt _ (by omega)⟩) := fun m ↦ by
    induction m with
    | zero => exact Graph.Reachable.refl (Set.mem_univ _)
    | succ m ih =>
      let i : Fin n := ⟨m % n, Nat.mod_lt _ (by omega)⟩
      let r : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
      have hrD : r ∉ D := fun hmem ↦
        disjoint_left.mp hdisj hmem (mem_wheelRimSet_iff.mpr (by dsimp [r]; omega))
      have hlink : (G.deleteEdges D).IsLink r (some i)
          (some ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
        rw [Graph.deleteEdges_isLink]; exact ⟨wheelGraph_isLink_rim' n hn i, hrD⟩
      have hmod : (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp [i]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact ih.trans (hmod ▸ hlink.reachable)
  have hj : (⟨j.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  exact hj ▸ hstep j.val

/-- The set of spokes `Set.univ \ wheelRimSet n` is a cocircuit of `wheelMatroid n hn`. -/
theorem wheelMatroid_isCocircuit_compl_rim (n : ℕ) (hn : 3 ≤ n) :
    (wheelMatroid n hn).IsCocircuit (Set.univ \ wheelRimSet n) := by
  let G := wheelGraph n hn (Function.Embedding.refl _)
  let S : Set (Fin (2 * n)) := Set.univ \ wheelRimSet n
  refine wheelGraph_bondMatroid_isCircuit_of_cut (u := none) (v := some ⟨0, by omega⟩) ?_ ?_
  · intro hreach
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
    cases p with
    | cons e he _ =>
      rw [Graph.deleteEdges_isLink] at he
      have hrim : e ∈ wheelRimSet n := by_contra fun hnot ↦ he.2 ⟨Set.mem_univ _, hnot⟩
      have hodd : e.val % 2 = 1 := mem_wheelRimSet_iff.mp hrim
      rcases he.1 with ⟨k, rfl, hlink⟩
      simp only [Function.Embedding.refl_apply] at hodd hlink
      simp only [hodd, one_ne_zero, ↓reduceIte] at hlink
      rcases hlink with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · intro e heS z
    have he_even : e.val % 2 = 0 := by
      have hnrim : e ∉ wheelRimSet n := heS.2
      rw [mem_wheelRimSet_iff] at hnrim; omega
    let i : Fin n := ⟨e.val / 2, by omega⟩
    have hei : e = ⟨2 * i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
    have hdisj : Disjoint (S \ {e}) (wheelRimSet n) :=
      disjoint_left.mpr fun _ hx hrim ↦ hx.1.2 hrim
    have hlink : (G.deleteEdges (S \ {e})).IsLink e none (some i) := by
      rw [Graph.deleteEdges_isLink]
      exact ⟨hei ▸ wheelGraph_isLink_spoke' n hn i, fun h ↦ h.2 rfl⟩
    cases z with
    | none => exact Graph.Reachable.refl (Set.mem_univ _)
    | some j =>
      exact hlink.reachable.trans
        ((wheelGraph_rim_reachable_of_disjoint hdisj i).symm.trans
          (wheelGraph_rim_reachable_of_disjoint hdisj j))

/-- The rim cycle `wheelRimSet n` is a hyperplane of `wheelMatroid n hn`. -/
theorem wheelMatroid_isHyperplane_rim (n : ℕ) (hn : 3 ≤ n) :
    (wheelMatroid n hn).IsHyperplane (wheelRimSet n) := by
  rw [isHyperplane_iff_compl_isCocircuit, wheelMatroid_ground]
  exact ⟨wheelMatroid_isCocircuit_compl_rim n hn, Set.subset_univ _⟩

/-- The rim cycle `wheelRimSet n` is a circuit–hyperplane of `wheelMatroid n hn`. -/
theorem wheelMatroid_isCircuitHyperplane_rim (n : ℕ) (hn : 3 ≤ n) :
    (wheelMatroid n hn).IsCircuitHyperplane (wheelRimSet n) :=
  ⟨wheelMatroid_isCircuit_rim n hn, wheelMatroid_isHyperplane_rim n hn⟩

private def rimVertexStar (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : Set (Fin (2 * n)) :=
  {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩,
    ⟨2 * ((i.val + n - 1) % n) + 1,
      by have := Nat.mod_lt (i.val + n - 1) (by omega : 0 < n); omega⟩}

private lemma wheelGraph_isLink_rimVertex_mem_star {n : ℕ} {hn : 3 ≤ n} {i : Fin n}
    {e : Fin (2 * n)} {u v : Option (Fin n)}
    (hlink : (wheelGraph n hn (Function.Embedding.refl _)).IsLink e u v)
    (hu : u = some i) : e ∈ rimVertexStar n hn i := by
  rcases hlink with ⟨k, rfl, h⟩
  simp only [Function.Embedding.refl_apply]
  have hor := h.elim (fun h1 ↦ Or.inl (h1.1.symm.trans hu))
    (fun h2 ↦ Or.inr (h2.1.symm.trans hu))
  by_cases hev : k.val % 2 = 0
  · simp only [hev, ↓reduceIte, Option.some.injEq] at hor
    rcases hor with h0 | hi
    · cases h0
    · refine Or.inl (Fin.ext ?_)
      have hval : k.val / 2 = i.val := congr_arg Fin.val hi
      dsimp; omega
  · have hodd : k.val % 2 = 1 := by omega
    simp only [hodd, one_ne_zero, ↓reduceIte, Option.some.injEq] at hor
    rcases hor with hi | hi
    · refine Or.inr (Or.inl (Fin.ext ?_))
      have hval : k.val / 2 = i.val := congr_arg Fin.val hi
      dsimp; omega
    · refine Or.inr (Or.inr (Fin.ext ?_))
      have hval : (k.val / 2 + 1) % n = i.val := congr_arg Fin.val hi
      have hq : k.val / 2 = (i.val + n - 1) % n := by
        by_cases hlt : k.val / 2 + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hval
          rw [show i.val + n - 1 = n + (k.val / 2) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hk_eq : k.val / 2 = n - 1 := by omega
          rw [hk_eq, show n - 1 + 1 = n by omega, Nat.mod_self] at hval
          rw [← hval, hk_eq, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      dsimp; omega

private lemma wheelMatroid_isCocircuit_rimVertexStar (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (wheelMatroid n hn).IsCocircuit (rimVertexStar n hn i) := by
  let G := wheelGraph n hn (Function.Embedding.refl _)
  let D := rimVertexStar n hn i
  refine wheelGraph_bondMatroid_isCircuit_of_cut (u := some i) (v := none) ?_ ?_
  · intro hreach
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
    cases p with
    | cons e he _ =>
      rw [Graph.deleteEdges_isLink] at he
      exact he.2 (wheelGraph_isLink_rimVertex_mem_star he.1 rfl)
  · intro e heD z
    let G' := G.deleteEdges (D \ {e})
    have hother : ∀ j : Fin n, j ≠ i → G'.Reachable none (some j) := fun j hji ↦ by
      have hsD : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ∉ D := by
        simp only [D, rimVertexStar, mem_insert_iff, mem_singleton_iff, Fin.ext_iff]
        rintro (h | h | h) <;> [exact hji (Fin.ext (by omega)); omega; omega]
      have hlink : G'.IsLink ⟨2 * j.val, by omega⟩ none (some j) := by
        rw [Graph.deleteEdges_isLink]
        exact ⟨wheelGraph_isLink_spoke' n hn j, fun h ↦ hsD h.1⟩
      exact hlink.reachable
    have hi_reach : G'.Reachable none (some i) := by
      rcases heD with rfl | rfl | rfl
      · have hlink : G'.IsLink ⟨2 * i.val, by omega⟩ none (some i) := by
          rw [Graph.deleteEdges_isLink]
          exact ⟨wheelGraph_isLink_spoke' n hn i, fun h ↦ h.2 rfl⟩
        exact hlink.reachable
      · let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        have hji : j ≠ i := fun h ↦ by
          have hv := congr_arg Fin.val h; dsimp [j] at hv
          by_cases hlt : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv; omega
        have hlink : G'.IsLink ⟨2 * i.val + 1, by omega⟩ (some i) (some j) := by
          rw [Graph.deleteEdges_isLink]; exact ⟨wheelGraph_isLink_rim' n hn i, fun h ↦ h.2 rfl⟩
        exact (hother j hji).trans hlink.symm.reachable
      · let j : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
        have hji : j ≠ i := fun h ↦ by
          have hv := congr_arg Fin.val h; dsimp [j] at hv
          by_cases hi0 : i.val = 0
          · rw [hi0, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [show i.val + n - 1 = n + (i.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hjsucc : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
          ext; dsimp [j]
          by_cases hi0 : i.val = 0
          · rw [hi0, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n),
              show (n - 1) + 1 = n by omega, Nat.mod_self]
          · rw [show i.val + n - 1 = n + (i.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < n),
              show (i.val - 1) + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        have hlink : G'.IsLink ⟨2 * j.val + 1, by omega⟩ (some j) (some i) := by
          rw [Graph.deleteEdges_isLink]
          refine ⟨?_, fun h ↦ h.2 rfl⟩
          have hlink0 := wheelGraph_isLink_rim' n hn j
          rwa [hjsucc] at hlink0
        exact (hother j hji).trans hlink.reachable
    cases z with
    | none => exact Graph.Reachable.refl (Set.mem_univ _)
    | some j =>
      by_cases hji : j = i
      · rw [hji]; exact hi_reach
      · exact hother j hji

private def wheelDualEquiv (n : ℕ) (hn : 3 ≤ n) : Fin (2 * n) ≃ Fin (2 * n) where
  toFun k := ⟨(k.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.val + (2 * n - 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    ext; dsimp
    by_cases hlt : k.val + 1 < 2 * n
    · rw [Nat.mod_eq_of_lt hlt, show k.val + 1 + (2 * n - 1) = 2 * n + k.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
    · have hk : k.val = 2 * n - 1 := by omega
      rw [hk, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self,
        zero_add, Nat.mod_eq_of_lt (by omega)]
  right_inv k := by
    ext; dsimp
    by_cases hk0 : k.val = 0
    · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : 2 * n - 1 < 2 * n),
        show (2 * n - 1) + 1 = 2 * n by omega, Nat.mod_self]
    · rw [show k.val + (2 * n - 1) = 2 * n + (k.val - 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k.val - 1 < 2 * n),
        show (k.val - 1) + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]

private lemma wheelDualEquiv_image_compl_rim (n : ℕ) (hn : 3 ≤ n) :
    wheelDualEquiv n hn '' (Set.univ \ wheelRimSet n) = wheelRimSet n := by
  ext y
  simp only [mem_image, mem_sdiff, mem_univ, mem_wheelRimSet_iff, true_and]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x.val % 2 = 0 := by omega
    dsimp [wheelDualEquiv]; rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < 2 * n)]; omega
  · refine ⟨(wheelDualEquiv n hn).symm y, ?_, (wheelDualEquiv n hn).apply_symm_apply y⟩
    have hval : ((wheelDualEquiv n hn).symm y).val = y.val - 1 := by
      dsimp [wheelDualEquiv]
      rw [show y.val + (2 * n - 1) = 2 * n + (y.val - 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma wheelDualEquiv_symm_image_sector (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (wheelDualEquiv n hn).symm ''
      {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩,
        ⟨2 * ((i.val + 1) % n), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩} =
      rimVertexStar n hn i := by
  have h1 : (wheelDualEquiv n hn).symm ⟨2 * i.val, by omega⟩ =
      ⟨2 * ((i.val + n - 1) % n) + 1,
        by have := Nat.mod_lt (i.val + n - 1) (by omega : 0 < n); omega⟩ := by
    ext; dsimp [wheelDualEquiv]
    by_cases hi0 : i.val = 0
    · rw [hi0, Nat.mul_zero, zero_add, Nat.mod_eq_of_lt (by omega),
        show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show 2 * i.val + (2 * n - 1) = 2 * n + (2 * i.val - 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
        show i.val + n - 1 = n + (i.val - 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (wheelDualEquiv n hn).symm ⟨2 * i.val + 1, by omega⟩ = ⟨2 * i.val, by omega⟩ := by
    ext; dsimp [wheelDualEquiv]
    rw [show 2 * i.val + 1 + (2 * n - 1) = 2 * n + 2 * i.val by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : (wheelDualEquiv n hn).symm
      ⟨2 * ((i.val + 1) % n), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩ =
      ⟨2 * i.val + 1, by omega⟩ := by
    ext; dsimp [wheelDualEquiv]
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt, show 2 * (i.val + 1) + (2 * n - 1) =
      2 * n + (2 * i.val + 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hi_eq : i.val = n - 1 := by omega
      rw [hi_eq, show n - 1 + 1 = n by omega, Nat.mod_self, Nat.mul_zero, zero_add,
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h1, h2, h3]
  ext z; simp only [rimVertexStar, mem_insert_iff, mem_singleton_iff]; tauto

private lemma ofEquiv_image_of_ground_univ {α β : Type*} {M : Matroid α} {N : Matroid β}
    {f : α ≃ β} (h : M.mapEquiv f = N) (hM : M.E = Set.univ) (X : Set α) :
    (Iso.ofEquiv h).image X = f '' X := by
  have hval : ∀ x : M.E, ((Iso.ofEquiv h).toEquiv x).1 = f x.1 := fun _ ↦ rfl
  ext y; rw [Iso.image_def]
  refine ⟨?_, fun ⟨x, hxX, hy⟩ ↦ ?_⟩
  · rintro ⟨_, ⟨x, hxX, rfl⟩, rfl⟩; exact ⟨x.1, hxX, hval x⟩
  · exact ⟨(Iso.ofEquiv h).toEquiv ⟨x, hM ▸ mem_univ x⟩,
      ⟨⟨x, hM ▸ mem_univ x⟩, hxX, rfl⟩, (hval _).trans hy⟩

private lemma wheelMatroid_dual_mapEquiv (n : ℕ) (hn : 3 ≤ n) :
    (wheelMatroid n hn)✶.mapEquiv (wheelDualEquiv n hn) = wheelMatroid n hn := by
  let M := (wheelMatroid n hn)✶.mapEquiv (wheelDualEquiv n hn)
  have hMfin : M.Finite := ⟨by simp [M]⟩
  have hsymm_eq : M.mapEquiv (wheelDualEquiv n hn).symm = (wheelMatroid n hn)✶ := by
    refine ext_indep (by simp [M]) fun I _ ↦ ?_
    simp [M, mapEquiv_indep_iff]
  let hIso : M.Iso (wheelMatroid n hn)✶ := Iso.ofEquiv hsymm_eq
  have hMbin : M.IsBinary := hIso.isBinary_iff.mpr (wheelMatroid_isBinary n hn).dual
  have hMrank : n ≤ M.rank := by
    have h1 := hIso.rank_eq
    have h2 := (wheelMatroid n hn).rank_add_dual_rank
    rw [wheelMatroid_rank, wheelMatroid_ground, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at h2
    omega
  have hME : M.E = Set.univ := by simp [M]
  refine wheelGraph_cycleMatroid_eq hMbin n hn (Function.Embedding.refl _)
    (hME.trans (Set.range_eq_univ.mpr fun x ↦ ⟨x, rfl⟩).symm) hMrank fun i ↦ ?_
  let T : Set (Fin (2 * n)) :=
    {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩,
      ⟨2 * ((i.val + 1) % n), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩}
  have hT : {(Function.Embedding.refl (Fin (2 * n))) ⟨2 * i.val, by omega⟩,
      (Function.Embedding.refl (Fin (2 * n))) ⟨2 * i.val + 1, by omega⟩,
      (Function.Embedding.refl (Fin (2 * n)))
        ⟨2 * ((i.val + 1) % n), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega⟩} =
      T := by simp [T]
  rw [hT, ← hIso.isCircuit_image_iff (by simp [M]),
    ofEquiv_image_of_ground_univ hsymm_eq (by simp [M]), wheelDualEquiv_symm_image_sector n hn i]
  exact wheelMatroid_isCocircuit_rimVertexStar n hn i

private noncomputable def wheelDualIso (n : ℕ) (hn : 3 ≤ n) :
    (wheelMatroid n hn)✶.Iso (wheelMatroid n hn) :=
  Iso.ofEquiv (wheelMatroid_dual_mapEquiv n hn)

private lemma wheelDualIso_image_compl_rim (n : ℕ) (hn : 3 ≤ n) :
    (wheelDualIso n hn).image (Set.univ \ wheelRimSet n) = wheelRimSet n := by
  rw [wheelDualIso, ofEquiv_image_of_ground_univ _ (by simp), wheelDualEquiv_image_compl_rim]

/-- Every canonical wheel matroid `wheelMatroid n hn` (`n ≥ 3`) is self-dual up to isomorphism. -/
theorem wheelMatroid_dual_isIso (n : ℕ) (hn : 3 ≤ n) :
    (wheelMatroid n hn)✶.IsIso (wheelMatroid n hn) :=
  ⟨wheelDualIso n hn⟩

end CanonicalWheels

/-! ### 2. Canonical Whirl Matroids $\mathcal{W}^n$ ($n \ge 2$) -/

section CanonicalWhirls

/-- The canonical whirl matroid $\mathcal{W}^n$ ($n \ge 2$) on `Fin (2 * n)`, defined as the
circuit–hyperplane relaxation of `wheelMatroid n h` along `wheelRimSet n` for `n ≥ 3`, and as the
four-point line $U_{2,4}$ transported to `Fin (2 * 2)` for `n = 2`. -/
noncomputable def whirlMatroid (n : ℕ) (hn : 2 ≤ n) : Matroid (Fin (2 * n)) :=
  if h : 3 ≤ n then (wheelMatroid n h).relax (wheelRimSet n)
  else (unif 2 4).mapEquiv (finCongr (by omega))

/-- Unfolded definition of `Matroid.whirlMatroid`. -/
theorem whirlMatroid_def (n : ℕ) (hn : 2 ≤ n) :
    whirlMatroid n hn = if h : 3 ≤ n then (wheelMatroid n h).relax (wheelRimSet n)
      else (unif 2 4).mapEquiv (finCongr (by omega)) := rfl

/-- For `n ≥ 3`, `whirlMatroid n` equals `(wheelMatroid n hn).relax (wheelRimSet n)`. -/
@[simp] theorem whirlMatroid_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    whirlMatroid n (by omega) = (wheelMatroid n hn).relax (wheelRimSet n) := by
  simp [whirlMatroid_def, hn]

/-- For `n = 2`, `whirlMatroid 2 le_rfl` is `unif 2 4` transported along `finCongr`. -/
@[simp] theorem whirlMatroid_two :
    whirlMatroid 2 le_rfl = (unif 2 4).mapEquiv (finCongr (by omega)) := by
  simp [whirlMatroid_def]

/-- The ground set of `whirlMatroid n hn` is `Set.univ : Set (Fin (2 * n))`. -/
@[simp] theorem whirlMatroid_ground (n : ℕ) (hn : 2 ≤ n) :
    (whirlMatroid n hn).E = Set.univ := by
  rw [whirlMatroid_def]; split_ifs <;> simp

/-- Every canonical whirl matroid `whirlMatroid n hn` is finite. -/
instance whirlMatroid_finite (n : ℕ) (hn : 2 ≤ n) : (whirlMatroid n hn).Finite :=
  ⟨by rw [whirlMatroid_ground]; exact Set.finite_univ⟩

/-- The canonical whirl matroid `whirlMatroid n hn` has rank `n`. -/
theorem whirlMatroid_rank (n : ℕ) (hn : 2 ≤ n) : (whirlMatroid n hn).rank = n := by
  by_cases h : 3 ≤ n
  · rw [whirlMatroid_of_three_le h, (wheelMatroid_isCircuitHyperplane_rim n h).relax_rank,
      wheelMatroid_rank]
  · obtain rfl : n = 2 := by omega
    rw [whirlMatroid_two,
      ← (Iso.ofEquiv (rfl : (unif 2 4).mapEquiv (finCongr rfl) = _)).rank_eq, unif_rank_eq]
    simp

/-- No canonical whirl matroid `whirlMatroid n hn` ($n \ge 2$) is binary. -/
theorem whirlMatroid_not_isBinary (n : ℕ) (hn : 2 ≤ n) : ¬ (whirlMatroid n hn).IsBinary := by
  by_cases h : 3 ≤ n
  · rw [whirlMatroid_of_three_le h]
    intro hbin
    have hch := wheelMatroid_isCircuitHyperplane_rim n h
    let s₀ : Fin (2 * n) := ⟨0, by omega⟩
    let r₀ : Fin (2 * n) := ⟨1, by omega⟩
    let r₁ : Fin (2 * n) := ⟨2 * ((0 + n - 1) % n) + 1,
      by have := Nat.mod_lt (0 + n - 1) (by omega : 0 < n); omega⟩
    have hC : ((wheelMatroid n h).relax (wheelRimSet n)).IsCircuit (insert s₀ (wheelRimSet n)) :=
      hch.relax_isCircuit_insert (by simp [s₀])
    let D : Set (Fin (2 * n)) := rimVertexStar n h ⟨0, by omega⟩
    have hD_ne : D ≠ (wheelMatroid n h).E \ wheelRimSet n := fun hEq ↦ by
      have hr₀D : r₀ ∈ D := Or.inr (Or.inl rfl)
      rw [hEq, wheelMatroid_ground] at hr₀D
      exact hr₀D.2 (mem_wheelRimSet_iff.mpr (by dsimp [r₀]))
    have hD : ((wheelMatroid n h).relax (wheelRimSet n)).IsCocircuit D := by
      rw [isCocircuit_def, hch.relax_dual]
      exact hch.compl_dual.relax_isCircuit_of_ne
        (wheelMatroid_isCocircuit_rimVertexStar n h ⟨0, by omega⟩) hD_ne
    have hCD : insert s₀ (wheelRimSet n) ∩ D = D :=
      Set.inter_eq_right.mpr (fun x hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (mem_wheelRimSet_iff.mpr (by dsimp [r₀]))
        · exact Set.mem_insert_of_mem _ (mem_wheelRimSet_iff.mpr (by dsimp [r₁]; omega)))
    have hDcard : D.ncard = 3 := by
      have h01 : s₀ ≠ r₀ := Fin.ext_iff.not.mpr (by dsimp [s₀, r₀]; omega)
      have h02 : s₀ ≠ r₁ := Fin.ext_iff.not.mpr (by dsimp [s₀, r₁]; omega)
      have h12 : r₀ ≠ r₁ := Fin.ext_iff.not.mpr (by
        dsimp [r₀, r₁]
        rw [show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        omega)
      change ({s₀, r₀, r₁} : Set (Fin (2 * n))).ncard = 3
      rw [Set.ncard_insert_of_notMem (by simp [h01, h02]), Set.ncard_pair h12]
    have hev := hbin.even_ncard_inter_isCocircuit hC hD
    rw [hCD, hDcard] at hev
    exact (by decide : ¬ Even 3) hev
  · obtain rfl : n = 2 := by omega
    rw [whirlMatroid_two,
      ← (Iso.ofEquiv (rfl : (unif 2 4).mapEquiv (finCongr rfl) = _)).isBinary_iff]
    exact not_isBinary_unif_two_four

/-- Every canonical whirl matroid `whirlMatroid n hn` (`n ≥ 2`) is self-dual up to isomorphism. -/
theorem whirlMatroid_dual_isIso (n : ℕ) (hn : 2 ≤ n) :
    (whirlMatroid n hn)✶.IsIso (whirlMatroid n hn) := by
  by_cases h : 3 ≤ n
  · rw [whirlMatroid_of_three_le h]
    have hch := wheelMatroid_isCircuitHyperplane_rim n h
    rw [hch.relax_dual, wheelMatroid_ground]
    have hcd : (wheelMatroid n h)✶.IsCircuitHyperplane (Set.univ \ wheelRimSet n) := by
      simpa [wheelMatroid_ground] using hch.compl_dual
    have hiso := (wheelDualIso n h).relax hcd
    rw [wheelDualIso_image_compl_rim n h] at hiso
    exact ⟨hiso⟩
  · obtain rfl : n = 2 := by omega
    rw [whirlMatroid_two]
    let hiso : (unif 2 4).Iso ((unif 2 4).mapEquiv (finCongr rfl)) := Iso.ofEquiv rfl
    exact IsIso.trans ⟨hiso.symm.dual⟩ (unif_two_four_dual_isIso.trans ⟨hiso⟩)

end CanonicalWhirls

/-! ### 3. Isomorphism-Invariant Wheel and Whirl Predicates -/

section PredicatesAndWitnesses

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- A matroid `M : Matroid α` is a *wheel* if it is isomorphic to `wheelMatroid n hn` for some
`n ≥ 3`. -/
def isWheel (M : Matroid α) : Prop :=
  ∃ n : ℕ, ∃ hn : 3 ≤ n, M.IsIso (wheelMatroid n hn)

/-- Unfolded definition of `Matroid.isWheel`. -/
theorem isWheel_def (M : Matroid α) :
    M.isWheel = ∃ n : ℕ, ∃ hn : 3 ≤ n, M.IsIso (wheelMatroid n hn) := rfl

/-- Characterization of `Matroid.isWheel`. -/
@[simp] theorem isWheel_iff :
    M.isWheel ↔ ∃ n : ℕ, ∃ hn : 3 ≤ n, M.IsIso (wheelMatroid n hn) := Iff.rfl

/-- A matroid `M : Matroid α` is a *whirl* if it is isomorphic to `whirlMatroid n hn` for some
`n ≥ 2`. -/
def isWhirl (M : Matroid α) : Prop :=
  ∃ n : ℕ, ∃ hn : 2 ≤ n, M.IsIso (whirlMatroid n hn)

/-- Unfolded definition of `Matroid.isWhirl`. -/
theorem isWhirl_def (M : Matroid α) :
    M.isWhirl = ∃ n : ℕ, ∃ hn : 2 ≤ n, M.IsIso (whirlMatroid n hn) := rfl

/-- Characterization of `Matroid.isWhirl`. -/
@[simp] theorem isWhirl_iff :
    M.isWhirl ↔ ∃ n : ℕ, ∃ hn : 2 ≤ n, M.IsIso (whirlMatroid n hn) := Iff.rfl

/-- Bundled matroid isomorphisms preserve `isWheel`. -/
theorem Iso.isWheel_iff (e : M.Iso N) : M.isWheel ↔ N.isWheel :=
  ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, IsIso.trans ⟨e.symm⟩ h⟩,
    fun ⟨n, hn, h⟩ ↦ ⟨n, hn, IsIso.trans ⟨e⟩ h⟩⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves `isWheel`. -/
theorem IsIso.isWheel_iff (h : M.IsIso N) : M.isWheel ↔ N.isWheel :=
  let ⟨e⟩ := h; e.isWheel_iff

/-- Bundled matroid isomorphisms preserve `isWhirl`. -/
theorem Iso.isWhirl_iff (e : M.Iso N) : M.isWhirl ↔ N.isWhirl :=
  ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, IsIso.trans ⟨e.symm⟩ h⟩,
    fun ⟨n, hn, h⟩ ↦ ⟨n, hn, IsIso.trans ⟨e⟩ h⟩⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves `isWhirl`. -/
theorem IsIso.isWhirl_iff (h : M.IsIso N) : M.isWhirl ↔ N.isWhirl :=
  let ⟨e⟩ := h; e.isWhirl_iff

/-- Every wheel matroid is binary. -/
theorem isWheel_isBinary (hM : M.isWheel) : M.IsBinary := by
  obtain ⟨n, hn, hiso⟩ := hM
  exact hiso.isBinary_iff.mpr (wheelMatroid_isBinary n hn)

/-- No whirl matroid is binary. -/
theorem isWhirl_not_isBinary (hM : M.isWhirl) : ¬ M.IsBinary := by
  obtain ⟨n, hn, hiso⟩ := hM
  exact fun hbin ↦ whirlMatroid_not_isBinary n hn (hiso.isBinary_iff.mp hbin)

private theorem isWheel_dual_of_isWheel (hM : M.isWheel) : M✶.isWheel := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hM
  exact ⟨n, hn, IsIso.trans ⟨e.dual⟩ (wheelMatroid_dual_isIso n hn)⟩

/-- A matroid `M` is a wheel if and only if its dual `M✶` is a wheel. -/
theorem isWheel_dual_iff : M✶.isWheel ↔ M.isWheel :=
  ⟨fun h ↦ M.dual_dual ▸ isWheel_dual_of_isWheel h, isWheel_dual_of_isWheel⟩

private theorem isWhirl_dual_of_isWhirl (hM : M.isWhirl) : M✶.isWhirl := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hM
  exact ⟨n, hn, IsIso.trans ⟨e.dual⟩ (whirlMatroid_dual_isIso n hn)⟩

/-- A matroid `M` is a whirl if and only if its dual `M✶` is a whirl. -/
theorem isWhirl_dual_iff : M✶.isWhirl ↔ M.isWhirl :=
  ⟨fun h ↦ M.dual_dual ▸ isWhirl_dual_of_isWhirl h, isWhirl_dual_of_isWhirl⟩

/-- Every canonical wheel matroid `wheelMatroid n hn` (`n ≥ 3`) satisfies `isWheel`. -/
theorem wheelMatroid_isWheel (n : ℕ) (hn : 3 ≤ n) : (wheelMatroid n hn).isWheel :=
  ⟨n, hn, isIso_refl _⟩

/-- No canonical wheel matroid `wheelMatroid n hn` (`n ≥ 3`) satisfies `isWhirl`. -/
theorem wheelMatroid_not_isWhirl (n : ℕ) (hn : 3 ≤ n) : ¬ (wheelMatroid n hn).isWhirl :=
  fun h ↦ isWhirl_not_isBinary h (wheelMatroid_isBinary n hn)

/-- Every canonical whirl matroid `whirlMatroid n hn` (`n ≥ 2`) satisfies `isWhirl`. -/
theorem whirlMatroid_isWhirl (n : ℕ) (hn : 2 ≤ n) : (whirlMatroid n hn).isWhirl :=
  ⟨n, hn, isIso_refl _⟩

/-- No canonical whirl matroid `whirlMatroid n hn` (`n ≥ 2`) satisfies `isWheel`. -/
theorem whirlMatroid_not_isWheel (n : ℕ) (hn : 2 ≤ n) : ¬ (whirlMatroid n hn).isWheel :=
  fun h ↦ whirlMatroid_not_isBinary n hn (isWheel_isBinary h)

/-- Positive witness: `wheelMatroid 3 le_rfl` is a wheel matroid. -/
theorem wheelMatroid_three_isWheel : (wheelMatroid 3 le_rfl).isWheel :=
  wheelMatroid_isWheel 3 le_rfl

/-- Negative sharpness witness: `wheelMatroid 3 le_rfl` is not a whirl matroid. -/
theorem wheelMatroid_three_not_isWhirl : ¬ (wheelMatroid 3 le_rfl).isWhirl :=
  wheelMatroid_not_isWhirl 3 le_rfl

/-- Positive witness: `whirlMatroid 3 (by decide)` is a whirl matroid. -/
theorem whirlMatroid_three_isWhirl : (whirlMatroid 3 (by decide)).isWhirl :=
  whirlMatroid_isWhirl 3 (by decide)

/-- Negative sharpness witness: `whirlMatroid 3 (by decide)` is not a wheel matroid. -/
theorem whirlMatroid_three_not_isWheel : ¬ (whirlMatroid 3 (by decide)).isWheel :=
  whirlMatroid_not_isWheel 3 (by decide)

end PredicatesAndWitnesses

end Matroid
