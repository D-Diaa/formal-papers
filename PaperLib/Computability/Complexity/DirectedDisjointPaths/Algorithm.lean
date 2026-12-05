/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.DirectedDisjointPaths.BFS

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Directed Disjoint Paths: Unit Augmentation, Ford--Fulkerson, and Solvers

This module formalizes unit augmentation along residual paths (`augEdge`, `augmentAlong`),
`n + 1`-step unit-capacity Ford--Fulkerson (`ffStep`, `ffSplit`), list-based separator
extraction (`sepOfCutList`), and the total decision and construction solvers
(`maxDisjointPaths`, `constructDisjointPaths`, `decideDisjointPaths`), together with
Menger's min-max theorem and explicit boundary behaviors.

## Main definitions

- `PaperLib.Computability.DirectedDisjointPaths.augEdge`,
  `PaperLib.Computability.DirectedDisjointPaths.augmentAlong`,
  `PaperLib.Computability.DirectedDisjointPaths.ffStep`,
  `PaperLib.Computability.DirectedDisjointPaths.ffSplit`: unit augmentation and `n + 1`-step
  Ford--Fulkerson solver on `N(I)`.
- `PaperLib.Computability.DirectedDisjointPaths.sepOfCutList`,
  `PaperLib.Computability.DirectedDisjointPaths.maxDisjointPaths`,
  `PaperLib.Computability.DirectedDisjointPaths.constructDisjointPaths`,
  `PaperLib.Computability.DirectedDisjointPaths.decideDisjointPaths`: list-based separator
  extraction and total solvers for `ddpLanguage`.

## Main results

- `PaperLib.Computability.DirectedDisjointPaths.augment_correct`: unit augmentation along a
  duplicate-free residual `s`--`t` path preserves unit-capacity flow feasibility and increases flow
  value by `1`.
- `PaperLib.Computability.DirectedDisjointPaths.ffSplit_correct`: `ffSplit I` produces a maximum
  unit-capacity split flow and a minimum `s`--`t` cut of equal value.
- `PaperLib.Computability.DirectedDisjointPaths.maxDisjointPaths_correct`,
  `PaperLib.Computability.DirectedDisjointPaths.constructDisjointPaths_correct`,
  `PaperLib.Computability.DirectedDisjointPaths.decideDisjointPaths_eq_true_iff`: Menger's theorem
  and soundness/completeness of the constructive and decision solvers.
- `PaperLib.Computability.DirectedDisjointPaths.ddp_boundary_behaviors`: explicit boundary and
  non-vacuity behaviors for `ddpLanguage` and `constructDisjointPaths`.

## References

- Alexander Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*,
  Springer-Verlag, Berlin, 2003, Section 9.1.
- Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms*, 3rd ed., MIT Press, 2009.
-/

public section

namespace PaperLib.Computability.DirectedDisjointPaths

/-! ### 1. Augmentation, Ford--Fulkerson, and Solver Definitions -/

section Definitions

/-- Unit augmentation of flow matrix `f` along a single residual arc `(x, y)`. -/
@[expose] def augEdge (N : ℕ) (f : List (List Bool)) (x y : ℕ) : List (List Bool) :=
  if matGet f y x then matSet N f y x false else matSet N f x y true

/-- Unit augmentation along all consecutive arcs of path `p`. -/
@[expose] def augmentAlong (N : ℕ) (f : List (List Bool)) (p : List ℕ) : List (List Bool) :=
  (p.zip p.tail).foldl (fun acc e => augEdge N acc e.1 e.2) f

@[simp] theorem augmentAlong_nil (N : ℕ) (f : List (List Bool)) :
    augmentAlong N f [] = f := rfl

/-- One iteration of unit-capacity Ford--Fulkerson: augment along BFS path if `t` is reachable,
otherwise freeze `f`. -/
@[expose] def ffStep (cap : List (List Bool)) (N : ℕ)
    (f : List (List Bool)) : List (List Bool) :=
  let parent := (bfsLayers cap f N).1
  if (parent.getD 1 none).isSome then augmentAlong N f (reconstructPath N parent) else f

/-- `n + 1` iterations of unit-capacity Ford--Fulkerson on `N(I)`, returning `(f^*, S^*)` where
`S^*` is the list of reachable split vertices in `N(I)`. -/
@[expose] def ffSplit (I : DDPInstance) : List (List Bool) × List ℕ :=
  let N := splitSize I.n
  let cap := splitCapMat I
  let fStar := (ffStep cap N)^[I.n + 1] (zeroMat N)
  let parentStar := (bfsLayers cap fStar N).1
  let sStar := (List.range N).filter fun x => (parentStar.getD x none).isSome
  (fStar, sStar)

/-- Computable list version of separator extraction `sep(I, S)` from a cut list `S`. -/
@[expose] def sepOfCutList (I : DDPInstance) (S : List ℕ) : List ℕ :=
  (List.range I.n).filter fun v =>
    (I.inA v && !S.contains (vIn v)) ||
    (S.contains (vIn v) && !S.contains (vOut I.n v)) ||
    (S.contains (vOut I.n v) &&
      (I.inB v || (List.range I.n).any fun w => I.adj v w && !S.contains (vIn w)))

/-- Total solver returning a maximum disjoint path family paired with a minimum `A(I)`--`B(I)`
vertex separator when `I` is well-formed. -/
@[expose] def maxDisjointPaths (I : DDPInstance) : Option (List (List ℕ) × List ℕ) :=
  if I.isWellFormedBool then
    let res := ffSplit I
    some (extractPaths I (matGet res.1), sepOfCutList I res.2)
  else
    none

/-- Total constructive solver for `ddpLanguage`. -/
@[expose] def constructDisjointPaths (I : DDPInstance) : Option (List (List ℕ)) :=
  if I.isWellFormedBool then
    if I.target ≤ 0 then some []
    else if (I.n : ℤ) < I.target then none
    else
      let res := ffSplit I
      let paths := extractPaths I (matGet res.1)
      let k := min I.n I.target.toNat
      if k ≤ paths.length then some (paths.take k) else none
  else
    none

/-- Total Boolean decision procedure for `ddpLanguage`. -/
@[expose] def decideDisjointPaths (I : DDPInstance) : Bool :=
  (constructDisjointPaths I).isSome

end Definitions

/-! ### 2. Correctness of Unit Augmentation and Ford--Fulkerson -/

section AugmentationAndFF

private def UnorderedPairDisjoint (edges : List (ℕ × ℕ)) : Prop :=
  edges.Pairwise fun e₁ e₂ => ¬((e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1))

private lemma zip_tail_nodup_properties :
    ∀ {p : List ℕ}, p.Nodup →
      (∀ e ∈ p.zip p.tail, e.1 ≠ e.2 ∧ e.1 ∈ p ∧ e.2 ∈ p) ∧
        UnorderedPairDisjoint (p.zip p.tail)
  | [], _ => ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
  | [_], _ => ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
  | u :: v :: rest, hnodup => by
    have hnd_tail := hnodup.of_cons
    have hu_not : u ∉ v :: rest := (List.nodup_cons.mp hnodup).1
    have hrec := zip_tail_nodup_properties hnd_tail
    have huv : u ≠ v := fun h => hu_not (h ▸ List.mem_cons_self)
    change (∀ e ∈ (u, v) :: (v :: rest).zip (v :: rest).tail,
        e.1 ≠ e.2 ∧ e.1 ∈ u :: v :: rest ∧ e.2 ∈ u :: v :: rest) ∧
      UnorderedPairDisjoint ((u, v) :: (v :: rest).zip (v :: rest).tail)
    refine ⟨?_, ?_⟩
    · intro e he
      rw [List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨huv, List.mem_cons_self, List.mem_cons_of_mem u List.mem_cons_self⟩
      · have h := hrec.1 e he
        exact ⟨h.1, List.mem_cons_of_mem u h.2.1, List.mem_cons_of_mem u h.2.2⟩
    · rw [UnorderedPairDisjoint, List.pairwise_cons]
      refine ⟨fun e he hbad => ?_, hrec.2⟩
      have h := hrec.1 e he
      rcases hbad with ⟨h1, _⟩ | ⟨h1, _⟩
      · change u = e.1 at h1
        exact hu_not (h1 ▸ h.2.1)
      · change u = e.2 at h1
        exact hu_not (h1 ▸ h.2.2)

private lemma augEdge_preserves_other {N : ℕ} {f : List (List Bool)} {x y a b : ℕ}
    (hf_range : ∀ i j, matGet f i j = true → i < N ∧ j < N)
    (hdisj : ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x))) :
    matGet (augEdge N f x y) a b = matGet f a b := by
  unfold augEdge
  split_ifs
  · rw [matGet_matSet]
    split_ifs with h1 h2
    · exact absurd (Or.inr h2) hdisj
    · rfl
    · rw [Bool.false_eq, Bool.eq_false_iff]
      intro ht
      exact h1 (hf_range a b ht)
  · rw [matGet_matSet]
    split_ifs with h1 h2
    · exact absurd (Or.inl h2) hdisj
    · rfl
    · rw [Bool.false_eq, Bool.eq_false_iff]
      intro ht
      exact h1 (hf_range a b ht)

private lemma sum_ite_bool_flip {N : ℕ} {P Q : ℕ → Bool} {z : ℕ} (hz : z < N)
    (hother : ∀ u < N, u ≠ z → Q u = P u) (hPz : P z = true) (hQz : Q z = false) :
    ((∑ u ∈ Finset.range N, if Q u then 1 else 0 : ℕ) : ℤ) =
      (∑ u ∈ Finset.range N, if P u then 1 else 0 : ℕ) - 1 := by
  have hmem : z ∈ Finset.range N := Finset.mem_range.mpr hz
  have h1 := Finset.add_sum_erase (Finset.range N) (fun u => if Q u then 1 else 0) hmem
  have h2 := Finset.add_sum_erase (Finset.range N) (fun u => if P u then 1 else 0) hmem
  have hsum : (∑ u ∈ (Finset.range N).erase z, if Q u then 1 else 0) =
      ∑ u ∈ (Finset.range N).erase z, if P u then 1 else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hu
    rw [hother u hu.2 hu.1]
  simp only [hQz, Bool.false_eq_true, ↓reduceIte, zero_add] at h1
  simp only [hPz, ↓reduceIte] at h2
  omega

private lemma augEdge_step_invariants {I : DDPInstance} {f : List (List Bool)} {x y : ℕ}
    (hx : x < splitSize I.n) (hy : y < splitSize I.n) (hne : x ≠ y)
    (hf_cap : ∀ a b, matGet f a b = true → splitCap I a b = true)
    (hres : resAdj (splitCapMat I) f x y = true) :
    (∀ a b, matGet (augEdge (splitSize I.n) f x y) a b = true → splitCap I a b = true) ∧
    (∀ z < splitSize I.n,
      ((flowOutflow (splitSize I.n) (matGet (augEdge (splitSize I.n) f x y)) z : ℤ) -
          (flowInflow (splitSize I.n) (matGet (augEdge (splitSize I.n) f x y)) z : ℤ)) =
        ((flowOutflow (splitSize I.n) (matGet f) z : ℤ) -
          (flowInflow (splitSize I.n) (matGet f) z : ℤ)) +
          (if z = x then 1 else 0) - (if z = y then 1 else 0)) := by
  set N := splitSize I.n
  rw [resAdj_iff, matGet_splitCapMat] at hres
  constructor
  · intro a b hab
    unfold augEdge at hab
    split_ifs at hab with hrev
    · rw [matGet_matSet] at hab
      by_cases h1 : a < N ∧ b < N
      · simp only [h1] at hab
        by_cases h2 : a = y ∧ b = x
        · simp [h2] at hab
        · simp only [h2] at hab
          exact hf_cap a b hab
      · simp [h1] at hab
    · rw [matGet_matSet] at hab
      by_cases h1 : a < N ∧ b < N
      · simp only [h1] at hab
        by_cases h2 : a = x ∧ b = y
        · rcases hres with ⟨hcap, _⟩ | hrev'
          · exact h2.1 ▸ h2.2 ▸ hcap
          · exact absurd hrev' hrev
        · simp only [h2] at hab
          exact hf_cap a b hab
      · simp [h1] at hab
  · intro z hz
    by_cases hrev : matGet f y x = true
    · have hf' : augEdge N f x y = matSet N f y x false := by simp [augEdge, hrev]
      have hout : (flowOutflow N (matGet (augEdge N f x y)) z : ℤ) =
          (flowOutflow N (matGet f) z : ℤ) - (if z = y then 1 else 0) := by
        rw [flowOutflow_eq, flowOutflow_eq]
        by_cases hzy : z = y
        · subst hzy
          simp only [↓reduceIte]
          refine sum_ite_bool_flip hx (fun w hw hwx => ?_) hrev ?_
          · simp only [hf', matGet_matSet, hz, hw, and_self, ↓reduceIte, true_and, hwx]
          · simp only [hf', matGet_matSet, hz, hx, and_self, ↓reduceIte]
        · simp only [hzy, ↓reduceIte, sub_zero]
          congr 1
          refine Finset.sum_congr rfl fun w hw => ?_
          have hw' : w < N := Finset.mem_range.mp hw
          simp only [hf', matGet_matSet, hz, hw', and_self, ↓reduceIte, hzy, false_and]
      have hin : (flowInflow N (matGet (augEdge N f x y)) z : ℤ) =
          (flowInflow N (matGet f) z : ℤ) - (if z = x then 1 else 0) := by
        rw [flowInflow_eq, flowInflow_eq]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte]
          refine sum_ite_bool_flip hy (fun u hu huy => ?_) hrev ?_
          · simp only [hf', matGet_matSet, hu, hz, and_self, ↓reduceIte, huy, and_true]
          · simp only [hf', matGet_matSet, hy, hz, and_self, ↓reduceIte]
        · simp only [hzx, ↓reduceIte, sub_zero]
          congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu' : u < N := Finset.mem_range.mp hu
          simp only [hf', matGet_matSet, hu', hz, and_self, ↓reduceIte, hzx, and_false]
      rw [hout, hin]
      split_ifs <;> omega
    · have hrev_f : matGet f y x = false := Bool.eq_false_iff.mpr hrev
      have hfxy : matGet f x y = false := by
        rcases hres with ⟨_, h0⟩ | h1
        · exact h0
        · exact absurd h1 hrev
      have hf' : augEdge N f x y = matSet N f x y true := by simp [augEdge, hrev_f]
      have hout : (flowOutflow N (matGet f) z : ℤ) =
          (flowOutflow N (matGet (augEdge N f x y)) z : ℤ) - (if z = x then 1 else 0) := by
        rw [flowOutflow_eq, flowOutflow_eq]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte]
          refine sum_ite_bool_flip hy (fun w hw hwy => ?_) ?_ hfxy
          · simp only [hf', matGet_matSet, hz, hw, and_self, ↓reduceIte, true_and, hwy]
          · simp only [hf', matGet_matSet, hz, hy, and_self, ↓reduceIte]
        · simp only [hzx, ↓reduceIte, sub_zero]
          congr 1
          refine Finset.sum_congr rfl fun w hw => ?_
          have hw' : w < N := Finset.mem_range.mp hw
          simp only [hf', matGet_matSet, hz, hw', and_self, ↓reduceIte, hzx, false_and]
      have hin : (flowInflow N (matGet f) z : ℤ) =
          (flowInflow N (matGet (augEdge N f x y)) z : ℤ) - (if z = y then 1 else 0) := by
        rw [flowInflow_eq, flowInflow_eq]
        by_cases hzy : z = y
        · subst hzy
          simp only [↓reduceIte]
          refine sum_ite_bool_flip hx (fun u hu hux => ?_) ?_ hfxy
          · simp only [hf', matGet_matSet, hu, hz, and_self, ↓reduceIte, hux, and_true]
          · simp only [hf', matGet_matSet, hx, hz, and_self, ↓reduceIte]
        · simp only [hzy, ↓reduceIte, sub_zero]
          congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu' : u < N := Finset.mem_range.mp hu
          simp only [hf', matGet_matSet, hu', hz, and_self, ↓reduceIte, hzy, and_false]
      split_ifs at hout hin ⊢ <;> omega

private def edgeBalance : List (ℕ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | (x, y) :: rest, z =>
      (if z = x then (1 : ℤ) else 0) - (if z = y then 1 else 0) + edgeBalance rest z

private lemma edgeBalance_zip_tail :
    ∀ {p : List ℕ} {s t z : ℕ}, p ≠ [] → p.head? = some s → p.getLast? = some t →
      edgeBalance (p.zip p.tail) z = (if z = s then (1 : ℤ) else 0) - (if z = t then 1 else 0)
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | [_], s, t, _, _, hhead, hlast => by
    simp only [List.head?_singleton, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead hlast
    simp [edgeBalance]
  | a :: b :: rest, s, t, z, _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hrec := edgeBalance_zip_tail (p := b :: rest) (s := b) (t := t) (z := z)
      (List.cons_ne_nil b rest) rfl (by simpa [List.getLast?_cons] using hlast)
    change edgeBalance ((a, b) :: (b :: rest).zip (b :: rest).tail) z = _
    rw [edgeBalance, hrec]
    omega

private lemma foldl_augEdge_invariants (I : DDPInstance) :
    ∀ (edges : List (ℕ × ℕ)) (f : List (List Bool)),
      (∀ a b, matGet f a b = true → splitCap I a b = true) →
      (∀ e ∈ edges, e.1 < splitSize I.n ∧ e.2 < splitSize I.n ∧ e.1 ≠ e.2 ∧
        resAdj (splitCapMat I) f e.1 e.2 = true) →
      UnorderedPairDisjoint edges →
      let f' := edges.foldl (fun acc e => augEdge (splitSize I.n) acc e.1 e.2) f
      (∀ a b, matGet f' a b = true → splitCap I a b = true) ∧
      (∀ z < splitSize I.n,
        ((flowOutflow (splitSize I.n) (matGet f') z : ℤ) -
            (flowInflow (splitSize I.n) (matGet f') z : ℤ)) =
          ((flowOutflow (splitSize I.n) (matGet f) z : ℤ) -
            (flowInflow (splitSize I.n) (matGet f) z : ℤ)) + edgeBalance edges z)
  | [], f, hf_cap, _, _ => ⟨hf_cap, fun _ _ => by simp [edgeBalance]⟩
  | (x, y) :: rest, f, hf_cap, hedges, hdisj => by
    have hxy := hedges (x, y) List.mem_cons_self
    have hstep := augEdge_step_invariants hxy.1 hxy.2.1 hxy.2.2.1 hf_cap hxy.2.2.2
    have hf_range : ∀ a b, matGet f a b = true → a < splitSize I.n ∧ b < splitSize I.n :=
      fun a b h => splitCap_lt_of_eq_true (hf_cap a b h)
    rw [UnorderedPairDisjoint, List.pairwise_cons] at hdisj
    have hrest : ∀ e ∈ rest, e.1 < splitSize I.n ∧ e.2 < splitSize I.n ∧ e.1 ≠ e.2 ∧
        resAdj (splitCapMat I) (augEdge (splitSize I.n) f x y) e.1 e.2 = true := by
      intro e he
      have he0 := hedges e (List.mem_cons_of_mem (x, y) he)
      refine ⟨he0.1, he0.2.1, he0.2.2.1, ?_⟩
      have hdisj_e : ¬((e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)) := fun hbad =>
        hdisj.1 e he (by rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
      have hdisj_rev : ¬((e.2 = x ∧ e.1 = y) ∨ (e.2 = y ∧ e.1 = x)) := fun hbad =>
        hdisj.1 e he (by rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
      have he1 := augEdge_preserves_other hf_range hdisj_e
      have he2 := augEdge_preserves_other hf_range hdisj_rev
      rw [resAdj_iff, he1, he2]
      exact resAdj_iff.mp he0.2.2.2
    have ih := foldl_augEdge_invariants I rest (augEdge (splitSize I.n) f x y)
      hstep.1 hrest hdisj.2
    refine ⟨ih.1, fun z hz => ?_⟩
    change ((flowOutflow (splitSize I.n)
        (matGet (rest.foldl (fun acc e => augEdge (splitSize I.n) acc e.1 e.2)
          (augEdge (splitSize I.n) f x y))) z : ℤ) -
      (flowInflow (splitSize I.n)
        (matGet (rest.foldl (fun acc e => augEdge (splitSize I.n) acc e.1 e.2)
          (augEdge (splitSize I.n) f x y))) z : ℤ)) = _
    rw [ih.2 z hz, hstep.2 z hz, edgeBalance]
    omega

/-- **Correctness of Unit Augmentation**: augmenting a unit-capacity `s`--`t` flow `f` on `N(I)`
along a duplicate-free residual `0`--`1` path `p` produces a unit-capacity `s`--`t` flow on `N(I)`
of value `flowVal I (matGet f) + 1`. -/
theorem augment_correct {I : DDPInstance} {f : List (List Bool)} {p : List ℕ}
    (hf : IsUnitSplitFlow I (matGet f)) (hp_nd : p.Nodup)
    (hp_head : p.head? = some 0) (hp_last : p.getLast? = some 1)
    (hp_mem : ∀ x ∈ p, x < splitSize I.n)
    (hp_res : ∀ i (hi : i + 1 < p.length),
      resAdj (splitCapMat I) f p[i] p[i + 1] = true) :
    let f' := augmentAlong (splitSize I.n) f p
    IsUnitSplitFlow I (matGet f') ∧ flowVal I (matGet f') = flowVal I (matGet f) + 1 := by
  intro f'
  have hp_ne : p ≠ [] := fun h => by simp [h] at hp_head
  have hzip_props := zip_tail_nodup_properties hp_nd
  have hedges : ∀ e ∈ p.zip p.tail, e.1 < splitSize I.n ∧ e.2 < splitSize I.n ∧ e.1 ≠ e.2 ∧
      resAdj (splitCapMat I) f e.1 e.2 = true := by
    intro e he
    have hp_e := hzip_props.1 e he
    refine ⟨hp_mem e.1 hp_e.2.1, hp_mem e.2 hp_e.2.2, hp_e.1, ?_⟩
    rw [List.mem_iff_getElem] at he
    obtain ⟨i, hi, hi_eq⟩ := he
    have hi_len : i + 1 < p.length := by
      simp only [List.length_zip, List.length_tail] at hi
      omega
    have hget : (p.zip p.tail)[i]'hi = (p[i], p[i + 1]) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [hget] at hi_eq
    rw [← hi_eq]
    exact hp_res i hi_len
  have hinv := foldl_augEdge_invariants I (p.zip p.tail) f hf.1 hedges hzip_props.2
  have hbal := fun z => edgeBalance_zip_tail hp_ne hp_head hp_last (z := z)
  have hf'_unit : IsUnitSplitFlow I (matGet f') := by
    refine ⟨hinv.1, fun z hz hz0 hz1 => ?_⟩
    have hdel := hinv.2 z hz
    change ((flowOutflow (splitSize I.n) (matGet f') z : ℤ) -
        (flowInflow (splitSize I.n) (matGet f') z : ℤ)) =
      ((flowOutflow (splitSize I.n) (matGet f) z : ℤ) -
        (flowInflow (splitSize I.n) (matGet f) z : ℤ)) + edgeBalance (p.zip p.tail) z at hdel
    rw [hbal z, ite_eq_right_iff.mpr (fun h => absurd h hz0),
      ite_eq_right_iff.mpr (fun h => absurd h hz1)] at hdel
    have hcons := hf.2 z hz hz0 hz1
    change flowInflow (splitSize I.n) (matGet f) z =
      flowOutflow (splitSize I.n) (matGet f) z at hcons
    omega
  have hval : flowVal I (matGet f') = flowVal I (matGet f) + 1 := by
    have h0 : 0 < splitSize I.n := by rw [splitSize_eq]; omega
    have hdel := hinv.2 0 h0
    change ((flowOutflow (splitSize I.n) (matGet f') 0 : ℤ) -
        (flowInflow (splitSize I.n) (matGet f') 0 : ℤ)) =
      ((flowOutflow (splitSize I.n) (matGet f) 0 : ℤ) -
        (flowInflow (splitSize I.n) (matGet f) 0 : ℤ)) + edgeBalance (p.zip p.tail) 0 at hdel
    have h01 : (0 : ℕ) ≠ 1 := by decide
    rw [hbal 0] at hdel
    simp only [↓reduceIte, h01] at hdel
    rw [flowVal_eq, flowVal_eq]
    omega
  exact ⟨hf'_unit, hval⟩

/-- **Correctness of Unit-Capacity Ford--Fulkerson**: `ffSplit I = (f^*, S^*)` produces a
feasible unit-capacity `s`--`t` flow `f^*` and an `s`--`t` cut `S^*` in `N(I)` satisfying
`flowVal I (matGet f^*) = cutCap I S^*`. -/
theorem ffSplit_correct (I : DDPInstance) :
    let res := ffSplit I
    let S : Finset ℕ := res.2.toFinset
    res.2.Nodup ∧ IsUnitSplitFlow I (matGet res.1) ∧ IsSTCut (splitSize I.n) S ∧
      flowVal I (matGet res.1) = cutCap I S := by
  intro res S
  set N := splitSize I.n
  set cap := splitCapMat I
  have hff_pos : ∀ f, ((bfsLayers cap f N).1.getD 1 none).isSome = true →
      ffStep cap N f = augmentAlong N f (reconstructPath N (bfsLayers cap f N).1) := by
    intro f hf
    dsimp only [ffStep]
    rw [hf]
    rfl
  have hff_none : ∀ f, ((bfsLayers cap f N).1.getD 1 none).isSome = false →
      ffStep cap N f = f := by
    intro f hf
    dsimp only [ffStep]
    rw [hf]
    rfl
  have hstep_inv : ∀ k,
      (IsUnitSplitFlow I (matGet ((ffStep cap N)^[k] (zeroMat N))) ∧
        flowVal I (matGet ((ffStep cap N)^[k] (zeroMat N))) = k) ∨
      (IsUnitSplitFlow I (matGet ((ffStep cap N)^[k] (zeroMat N))) ∧
        ((bfsLayers cap ((ffStep cap N)^[k] (zeroMat N)) N).1.getD 1 none).isSome = false ∧
        ∀ m, k ≤ m → (ffStep cap N)^[m] (zeroMat N) = (ffStep cap N)^[k] (zeroMat N)) := by
    intro k
    induction k with
    | zero =>
      left
      have hz : IsUnitSplitFlow I (matGet (zeroMat N)) := by
        refine ⟨fun x y h => ?_, fun x _ _ _ => ?_⟩
        · simp at h
        · simp [flowInflow_eq, flowOutflow_eq]
      have hzv : flowVal I (matGet (zeroMat N)) = 0 := by
        simp [flowVal_eq, flowInflow_eq, flowOutflow_eq]
      exact ⟨hz, hzv⟩
    | succ k ih =>
      rcases ih with ⟨hfk, hvk⟩ | ⟨hfk, h1k, hfix⟩
      · rcases bfs_correct I ((ffStep cap N)^[k] (zeroMat N)) with
            ⟨p, hpath, hp_nd, hp_head, hp_last, hp_mem, hp_res⟩ |
            ⟨hpath_none, _, _, _, _⟩
        · have h1_some :
              ((bfsLayers cap ((ffStep cap N)^[k] (zeroMat N)) N).1.getD 1 none).isSome =
                true := by
            change (if ((bfsLayers cap ((ffStep cap N)^[k] (zeroMat N)) N).1.getD 1 none).isSome
              then some (reconstructPath N
                (bfsLayers cap ((ffStep cap N)^[k] (zeroMat N)) N).1)
              else none) = some p at hpath
            split_ifs at hpath with hcond
            · exact hcond
          have hp_eq : reconstructPath N
              (bfsLayers cap ((ffStep cap N)^[k] (zeroMat N)) N).1 = p := by
            change (if ((bfsLayers cap ((ffStep cap N)^[k] (zeroMat N)) N).1.getD 1 none).isSome
              then some (reconstructPath N
                (bfsLayers cap ((ffStep cap N)^[k] (zeroMat N)) N).1)
              else none) = some p at hpath
            rw [ite_eq_left_iff.mpr (fun h => absurd h1_some h), Option.some.injEq] at hpath
            exact hpath
          have haug := augment_correct hfk hp_nd hp_head hp_last hp_mem hp_res
          left
          rw [Function.iterate_succ_apply', hff_pos _ h1_some, hp_eq]
          refine ⟨haug.1, ?_⟩
          have hval' := haug.2
          rw [hvk] at hval'
          push_cast; exact hval'
        · have h1_none :
              ((bfsLayers cap ((ffStep cap N)^[k] (zeroMat N)) N).1.getD 1 none).isSome =
                false := by
            change (if ((bfsLayers cap ((ffStep cap N)^[k] (zeroMat N)) N).1.getD 1 none).isSome
              then some (reconstructPath N
                (bfsLayers cap ((ffStep cap N)^[k] (zeroMat N)) N).1)
              else none) = none at hpath_none
            split_ifs at hpath_none with hcond
            · exact Bool.eq_false_iff.mpr hcond
          have hff_fix : ffStep cap N ((ffStep cap N)^[k] (zeroMat N)) =
              (ffStep cap N)^[k] (zeroMat N) := hff_none _ h1_none
          have hfix_k : ∀ m, k ≤ m → (ffStep cap N)^[m] (zeroMat N) =
              (ffStep cap N)^[k] (zeroMat N) := by
            intro m hm
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
            induction d with
            | zero => simp
            | succ d ihd =>
              rw [← add_assoc, Function.iterate_succ_apply', ihd (by omega), hff_fix]
          right
          refine ⟨by rw [hfix_k (k + 1) (by omega)]; exact hfk,
            by rw [hfix_k (k + 1) (by omega)]; exact h1_none,
            fun m hm => (hfix_k m (by omega)).trans (hfix_k (k + 1) (by omega)).symm⟩
      · right
        have hsucc : (ffStep cap N)^[k + 1] (zeroMat N) = (ffStep cap N)^[k] (zeroMat N) :=
          hfix (k + 1) (by omega)
        refine ⟨by rw [hsucc]; exact hfk, by rw [hsucc]; exact h1k,
          fun m hm => (hfix m (by omega)).trans hsucc.symm⟩
  have hdone := hstep_inv (I.n + 1)
  have hfrozen : IsUnitSplitFlow I (matGet res.1) ∧
      ((bfsLayers cap res.1 N).1.getD 1 none).isSome = false := by
    rcases hdone with ⟨hf_n1, hval_n1⟩ | ⟨hf_n1, h1_n1, _⟩
    · have hle := flowVal_nonneg_and_le hf_n1
      omega
    · exact ⟨hf_n1, h1_n1⟩
  have hres2 : res.2 = (List.range N).filter
      fun x => ((bfsLayers cap res.1 N).1.getD x none).isSome := rfl
  have hnodup : res.2.Nodup := by
    rw [hres2]
    exact List.Nodup.filter _ List.nodup_range
  have hS_eq : S = (Finset.range N).filter
      fun x => ((bfsLayers cap res.1 N).1.getD x none).isSome := by
    ext x
    simp [S, hres2, List.mem_toFinset]
  rcases bfs_correct I res.1 with
      ⟨p, hpath, _, _, _, _, _⟩ | ⟨_, hS_lt, h0S, h1S, hno_res⟩
  · change (if ((bfsLayers cap res.1 N).1.getD 1 none).isSome
      then some (reconstructPath N (bfsLayers cap res.1 N).1) else none) = some p at hpath
    rw [hfrozen.2] at hpath
    simp at hpath
  · have hcut : IsSTCut N S := by rw [hS_eq]; exact ⟨hS_lt, h0S, h1S⟩
    have hduality := flow_cut_duality hfrozen.1 hcut
    refine ⟨hnodup, hfrozen.1, hcut, hduality.2.2.mpr ⟨?_, ?_⟩⟩
    · intro x hx y hy
      rw [hS_eq] at hx hy
      rw [Finset.mem_sdiff, Finset.mem_range] at hy
      have hres_f : ¬(resAdj cap res.1 x y = true) := by
        have hfalse := hno_res x hx y (Finset.mem_range.mpr hy.1) hy.2
        change resAdj cap res.1 x y = false at hfalse
        rw [hfalse]
        decide
      rw [resAdj_iff, matGet_splitCapMat] at hres_f
      push Not at hres_f
      cases hcap_xy : splitCap I x y
      · cases hf_xy : matGet res.1 x y
        · rfl
        · have := hfrozen.1.1 x y hf_xy; simp [hcap_xy] at this
      · cases hf_xy : matGet res.1 x y
        · exact absurd hf_xy (hres_f.1 hcap_xy)
        · rfl
    · intro x hx y hy
      rw [hS_eq] at hx hy
      rw [Finset.mem_sdiff, Finset.mem_range] at hx
      have hres_f : ¬(resAdj cap res.1 y x = true) := by
        have hfalse := hno_res y hy x (Finset.mem_range.mpr hx.1) hx.2
        change resAdj cap res.1 y x = false at hfalse
        rw [hfalse]
        decide
      rw [resAdj_iff] at hres_f
      rw [Bool.eq_false_iff]
      intro hrev
      exact hres_f (Or.inr hrev)

end AugmentationAndFF

/-! ### 3. Menger's Theorem, Solvers, and Boundary Behaviors -/

section SolversAndWitnesses

private lemma sepOfCutList_spec (I : DDPInstance) (S : List ℕ) :
    (sepOfCutList I S).Nodup ∧ (sepOfCutList I S).toFinset = sepOfCut I S.toFinset := by
  have hnd : (sepOfCutList I S).Nodup := by
    unfold sepOfCutList
    exact List.Nodup.filter _ List.nodup_range
  have heq : (sepOfCutList I S).toFinset = sepOfCut I S.toFinset := by
    ext v
    have hsep_v : v ∈ sepOfCut I S.toFinset ↔ v < I.n ∧
        ((I.inA v = true ∧ vIn v ∉ S.toFinset) ∨
        (vIn v ∈ S.toFinset ∧ vOut I.n v ∉ S.toFinset) ∨
        (vOut I.n v ∈ S.toFinset ∧
          (I.inB v = true ∨ ∃ w < I.n, I.adj v w = true ∧ vIn w ∉ S.toFinset))) := by
      change v ∈ (Finset.range I.n).filter _ ↔ _
      simp only [Finset.mem_filter, Finset.mem_range]
    simp only [sepOfCutList, hsep_v, List.mem_toFinset, List.mem_filter, List.mem_range,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
    have hmem_S : ∀ x : ℕ, S.contains x = true ↔ x ∈ S := fun x => List.contains_iff_mem
    have hnot_S : ∀ x : ℕ, S.contains x = false ↔ x ∉ S := fun x => by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
    constructor
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      rcases h with (⟨hA, h1⟩ | ⟨h1, h2⟩) | ⟨h1, hB | ⟨w, hw, hadj, hwS⟩⟩
      · exact Or.inl ⟨hA, by simpa [hnot_S] using h1⟩
      · exact Or.inr (Or.inl ⟨by simpa [hmem_S] using h1, by simpa [hnot_S] using h2⟩)
      · exact Or.inr (Or.inr ⟨by simpa [hmem_S] using h1, Or.inl hB⟩)
      · exact Or.inr (Or.inr ⟨by simpa [hmem_S] using h1,
          Or.inr ⟨w, hw, hadj, by simpa [hnot_S] using hwS⟩⟩)
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      rcases h with ⟨hA, h1⟩ | ⟨h1, h2⟩ | ⟨h1, hB | ⟨w, hw, hadj, hwS⟩⟩
      · left; left; exact ⟨hA, (hnot_S _).2 h1⟩
      · left; right; exact ⟨(hmem_S _).2 h1, (hnot_S _).2 h2⟩
      · right; exact ⟨(hmem_S _).2 h1, Or.inl hB⟩
      · right; exact ⟨(hmem_S _).2 h1,
          Or.inr ⟨w, hw, hadj, (hnot_S _).2 hwS⟩⟩
  exact ⟨hnd, heq⟩

/-- **Menger's Theorem (Constructive Min-Max Formulation)**: on any well-formed instance `I`,
`maxDisjointPaths I = some (P^*, Y^*)` produces a valid `|P^*|`-family of pairwise vertex-disjoint
simple directed `A(I)`--`B(I)` paths and a duplicate-free `A(I)`--`B(I)` vertex separator list
`Y^*` of equal cardinality `|P^*| = |Y^*|`, hence maximum among all disjoint path families and
minimum among all separators. -/
theorem maxDisjointPaths_correct {I : DDPInstance} (hwf : I.IsWellFormed) :
    ∃ (P : List (List ℕ)) (Y : List ℕ),
      maxDisjointPaths I = some (P, Y) ∧
      Y.Nodup ∧
      IsDisjointPathFamily I.n I.adj I.srcSet I.tgtSet P.length P ∧
      IsVertexSeparator I.n I.adj I.srcSet I.tgtSet Y.toFinset ∧
      P.length = Y.length ∧
      (∀ k Q, IsDisjointPathFamily I.n I.adj I.srcSet I.tgtSet k Q → k ≤ P.length) ∧
      (∀ Z : Finset ℕ, IsVertexSeparator I.n I.adj I.srcSet I.tgtSet Z → Y.length ≤ Z.card) := by
  have hwf_b : I.isWellFormedBool = true := (I.isWellFormedBool_eq_true_iff).2 hwf
  have hff := ffSplit_correct I
  set res := ffSplit I
  set P := extractPaths I (matGet res.1)
  set Y := sepOfCutList I res.2
  have hP := extractPaths_valid hff.2.1
  have hY_spec := sepOfCutList_spec I res.2
  have hY_sep := cut_to_separator hff.2.2.1
  have hval_nonneg := (flowVal_nonneg_and_le hff.2.1).1
  have hP_len : P.length = (flowVal I (matGet res.1)).toNat := hP.1
  have hY_len : Y.length = Y.toFinset.card := (List.toFinset_card_of_nodup hY_spec.1).symm
  have hle_PY : Y.length ≤ P.length := by
    rw [hY_len, hY_spec.2, hP_len]
    have hc := hY_sep.2
    have hcut := hff.2.2.2
    omega
  have hle_YP : P.length ≤ Y.length := by
    rw [hY_len, hY_spec.2]
    exact weakDuality (hP.1 ▸ hP) hY_sep.1
  have hlen_eq : P.length = Y.length := le_antisymm hle_YP hle_PY
  refine ⟨P, Y, ?_, hY_spec.1, hP.1 ▸ hP, hY_spec.2 ▸ hY_sep.1, hlen_eq, ?_, ?_⟩
  · simp [maxDisjointPaths, hwf_b, res, P, Y]
  · intro k Q hQ
    rw [hlen_eq, hY_len, hY_spec.2]
    exact weakDuality hQ hY_sep.1
  · intro Z hZ
    rw [← hlen_eq]
    exact weakDuality (hP.1 ▸ hP) hZ

/-- **Soundness and Completeness of Construction**: if `constructDisjointPaths I = some P`, then
`I` is well-formed and `P` is a valid `I.target.toNat`-family of pairwise vertex-disjoint simple
directed `A(I)`--`B(I)` paths in `D(I)`; moreover,
`constructDisjointPaths I ≠ none ↔ I ∈ ddpLanguage`. -/
theorem constructDisjointPaths_correct (I : DDPInstance) :
    (∀ P, constructDisjointPaths I = some P →
      I.IsWellFormed ∧
        IsDisjointPathFamily I.n I.adj I.srcSet I.tgtSet I.target.toNat P) ∧
    ((constructDisjointPaths I).isSome = true ↔ I ∈ ddpLanguage) := by
  by_cases hwf : I.IsWellFormed
  · have hwf_b : I.isWellFormedBool = true := (I.isWellFormedBool_eq_true_iff).2 hwf
    by_cases hle0 : I.target ≤ 0
    · have ht0 : I.target.toNat = 0 := by omega
      have hres : constructDisjointPaths I = some [] := by
        simp [constructDisjointPaths, hwf_b, hle0]
      have hfam : IsDisjointPathFamily I.n I.adj I.srcSet I.tgtSet 0 [] :=
        ⟨rfl, fun _ h => by simp at h, List.Pairwise.nil⟩
      refine ⟨fun P hP => ?_, ?_⟩
      · rw [hres, Option.some.injEq] at hP
        subst hP
        rw [ht0]
        exact ⟨hwf, hfam⟩
      · simp only [hres, Option.isSome_some, true_iff]
        refine ⟨hwf, [], ?_⟩
        rw [ht0]
        exact hfam
    · by_cases hgt : (I.n : ℤ) < I.target
      · have hres : constructDisjointPaths I = none := by
          simp [constructDisjointPaths, hwf_b, hle0, hgt]
        refine ⟨fun P hP => by simp [hres] at hP, ?_⟩
        simp only [hres, Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨_, P, hP⟩
        have hbnd := weakDuality_bounds
          (fun _ ha => I.srcSet_lt ha) (fun _ hb => I.tgtSet_lt hb) hP
        omega
      · have hk_eq : min I.n I.target.toNat = I.target.toNat := by
          apply min_eq_right
          omega
        by_cases hk_le : I.target.toNat ≤ (extractPaths I (matGet (ffSplit I).1)).length
        · have hres : constructDisjointPaths I =
              some ((extractPaths I (matGet (ffSplit I).1)).take I.target.toNat) := by
            simp [constructDisjointPaths, hwf_b, hle0, hgt, hk_eq, hk_le]
          have hP_max' : IsDisjointPathFamily I.n I.adj I.srcSet I.tgtSet
              (extractPaths I (matGet (ffSplit I).1)).length
              (extractPaths I (matGet (ffSplit I).1)) := by
            have hff := ffSplit_correct I
            have hv := extractPaths_valid hff.2.1
            exact hv.1 ▸ hv
          have htake := hP_max'.take hk_le
          refine ⟨fun P hP => ?_, ?_⟩
          · rw [hres, Option.some.injEq] at hP
            subst hP
            exact ⟨hwf, htake⟩
          · simp only [hres, Option.isSome_some, true_iff]
            exact ⟨hwf, _, htake⟩
        · have hres : constructDisjointPaths I = none := by
            simp [constructDisjointPaths, hwf_b, hle0, hgt, hk_eq, hk_le]
          refine ⟨fun P hP => by simp [hres] at hP, ?_⟩
          simp only [hres, Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨_, Q, hQ⟩
          have hff := ffSplit_correct I
          have hY_spec := sepOfCutList_spec I (ffSplit I).2
          have hY_sep := cut_to_separator hff.2.2.1
          have hqY := weakDuality hQ (hY_spec.2 ▸ hY_sep.1)
          rw [hY_spec.2] at hqY
          have hP_valid := extractPaths_valid hff.2.1
          have hc := hY_sep.2
          have hcut := hff.2.2.2
          have hval_nonneg := (flowVal_nonneg_and_le hff.2.1).1
          have hplen := hP_valid.1
          omega
  · have hwf_b : I.isWellFormedBool = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact hwf ((I.isWellFormedBool_eq_true_iff).1 h)
    have hres : constructDisjointPaths I = none := by simp [constructDisjointPaths, hwf_b]
    refine ⟨fun P hP => by simp [hres] at hP, ?_⟩
    simp only [hres, Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨hwf', _⟩
    exact hwf hwf'

/-- **Exact Soundness and Completeness of Decision Solver**: `decideDisjointPaths` decides
`ddpLanguage` on every `DDPInstance`. -/
theorem decideDisjointPaths_eq_true_iff (I : DDPInstance) :
    decideDisjointPaths I = true ↔ I ∈ ddpLanguage :=
  (constructDisjointPaths_correct I).2

/-- **Non-Vacuity and Boundary Behaviors**: explicit instances exhibiting overlapping terminals,
vertex-bottleneck separation on arc-disjoint paths, a `2`-family construction, and negative or
oversized targets. -/
theorem ddp_boundary_behaviors :
    let instOverlap : ℤ → DDPInstance := fun t =>
      ⟨2, [[false, false], [false, false]], [true, true], [true, false], t⟩
    let instBottleneck : ℤ → DDPInstance := fun t =>
      ⟨5,
        [ [false, false, true,  false, false],
          [false, false, true,  false, false],
          [false, false, false, true,  true],
          [false, false, false, false, false],
          [false, false, false, false, false] ],
        [true, true, false, false, false],
        [false, false, false, true, true],
        t⟩
    let instTwoPaths : DDPInstance :=
      ⟨4,
        [ [false, false, true,  true],
          [false, false, false, true],
          [false, false, false, false],
          [false, false, false, false] ],
        [true, true, false, false],
        [false, false, true, true],
        2⟩
    (instOverlap 1 ∈ ddpLanguage ∧ instOverlap 2 ∉ ddpLanguage) ∧
    (instBottleneck 1 ∈ ddpLanguage ∧ instBottleneck 2 ∉ ddpLanguage) ∧
    (∃ P, constructDisjointPaths instTwoPaths = some P ∧
      P.length = 2 ∧ P.Pairwise List.Disjoint ∧
      IsDisjointPathFamily instTwoPaths.n instTwoPaths.adj
        instTwoPaths.srcSet instTwoPaths.tgtSet 2 P) ∧
    (∀ I : DDPInstance, I.IsWellFormed →
      (I.target ≤ 0 → I ∈ ddpLanguage ∧ constructDisjointPaths I = some []) ∧
      ((I.n : ℤ) < I.target → I ∉ ddpLanguage ∧ constructDisjointPaths I = none)) := by
  intro instOverlap instBottleneck instTwoPaths
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hwf : (instOverlap 1).IsWellFormed :=
      ((instOverlap 1).isWellFormedBool_eq_true_iff).1 rfl
    refine ⟨hwf, [[0]], ⟨rfl, fun p hp => ?_, by simp⟩⟩
    rw [List.mem_singleton] at hp; subst hp
    exact isSimpleDirPath_singleton (by decide)
      (DDPInstance.mem_srcSet.mpr rfl) (DDPInstance.mem_tgtSet.mpr rfl)
  · rintro ⟨_, P, hP⟩
    have hsep : IsVertexSeparator (instOverlap 2).n (instOverlap 2).adj
        (instOverlap 2).srcSet (instOverlap 2).tgtSet {0} := by
      refine ⟨fun y hy => by
          simp only [Finset.mem_singleton] at hy; subst hy; decide, fun p hp => ?_⟩
      obtain ⟨b, hbB, hlast⟩ := hp.2.2.2.2.1
      have hb_lt : b < 2 := (instOverlap 2).tgtSet_lt hbB
      rw [DDPInstance.mem_tgtSet] at hbB
      have hb_eq : b = 0 := by
        match b with
        | 0 => rfl
        | 1 => change false = true at hbB; cases hbB
        | _ + 2 => omega
      subst hb_eq
      exact ⟨0, List.mem_of_getLast? hlast, Finset.mem_singleton_self 0⟩
    have hcard := weakDuality hP hsep
    simp [instOverlap] at hcard
  · have hwf : (instBottleneck 1).IsWellFormed :=
      ((instBottleneck 1).isWellFormedBool_eq_true_iff).1 rfl
    refine ⟨hwf, [[0, 2, 3]], ⟨rfl, fun p hp => ?_, by simp⟩⟩
    rw [List.mem_singleton] at hp; subst hp
    refine ⟨by decide, by decide, fun v hv => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> decide,
      ⟨0, DDPInstance.mem_srcSet.mpr rfl, rfl⟩,
      ⟨3, DDPInstance.mem_tgtSet.mpr rfl, rfl⟩,
      fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => simp only [List.length_cons, List.length_nil] at hi; omega⟩
  · rintro ⟨_, P, hP⟩
    have hsep : IsVertexSeparator (instBottleneck 2).n (instBottleneck 2).adj
        (instBottleneck 2).srcSet (instBottleneck 2).tgtSet {2} := by
      refine ⟨fun y hy => by
          simp only [Finset.mem_singleton] at hy; subst hy; decide, fun p hp => ?_⟩
      by_contra hno2
      have hp0_lt : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
      obtain ⟨a, haA, hhead⟩ := hp.2.2.2.1
      have ha_lt : a < 5 := (instBottleneck 2).srcSet_lt haA
      rw [DDPInstance.mem_srcSet] at haA
      have ha_eq : a = 0 ∨ a = 1 := by
        match a with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr rfl
        | 2 | 3 | 4 => change false = true at haA; cases haA
        | _ + 5 => omega
      have hp0 : p[0]'hp0_lt = a := by
        rw [List.head?_eq_some_iff] at hhead
        obtain ⟨t, ht⟩ := hhead
        simp [ht]
      rcases Nat.lt_trichotomy 1 p.length with hlt | hlt | hlt
      · have hadj := hp.2.2.2.2.2 0 hlt
        have hp1_lt : p[1] < 5 := hp.2.2.1 p[1] (List.getElem_mem hlt)
        rw [hp0] at hadj
        have hp1_eq2 : p[1] = 2 := by
          rcases ha_eq with rfl | rfl <;>
            match h : p[1], hp1_lt with
            | 0, _ | 1, _ | 3, _ | 4, _ =>
              rw [h] at hadj; change false = true at hadj; cases hadj
            | 2, _ => rfl
            | _ + 5, hl => omega
        exact hno2 ⟨2, hp1_eq2 ▸ List.getElem_mem hlt, Finset.mem_singleton_self 2⟩
      · obtain ⟨b, hbB, hlast⟩ := hp.2.2.2.2.1
        have hp_last : p[0]'hp0_lt = b := by
          rw [List.getLast?_eq_some_iff] at hlast
          obtain ⟨t, ht⟩ := hlast
          have ht0 : t = [] := by
            have := congrArg List.length ht; simp only [List.length_append,
              List.length_singleton] at this; exact List.eq_nil_of_length_eq_zero (by omega)
          subst ht0; simp [ht]
        have hab : a = b := hp0.symm.trans hp_last
        subst hab
        rw [DDPInstance.mem_tgtSet] at hbB
        rcases ha_eq with rfl | rfl <;> (change false = true at hbB; cases hbB)
      · omega
    have hcard := weakDuality hP hsep
    simp [instBottleneck] at hcard
  · have hwf : instTwoPaths.IsWellFormed :=
      (instTwoPaths.isWellFormedBool_eq_true_iff).1 rfl
    have hmem : instTwoPaths ∈ ddpLanguage := by
      refine ⟨hwf, [[0, 2], [1, 3]], ⟨rfl, fun p hp => ?_, by simp⟩⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨by decide, by decide, fun v hv => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl <;> decide,
          ⟨0, DDPInstance.mem_srcSet.mpr rfl, rfl⟩,
          ⟨2, DDPInstance.mem_tgtSet.mpr rfl, rfl⟩,
          fun i hi => by
            match i with
            | 0 => rfl
            | _ + 1 => simp only [List.length_cons, List.length_nil] at hi; omega⟩
      · refine ⟨by decide, by decide, fun v hv => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl <;> decide,
          ⟨1, DDPInstance.mem_srcSet.mpr rfl, rfl⟩,
          ⟨3, DDPInstance.mem_tgtSet.mpr rfl, rfl⟩,
          fun i hi => by
            match i with
            | 0 => rfl
            | _ + 1 => simp only [List.length_cons, List.length_nil] at hi; omega⟩
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp
      ((constructDisjointPaths_correct instTwoPaths).2.2 hmem)
    have hcorr := (constructDisjointPaths_correct instTwoPaths).1 P hP
    have ht : instTwoPaths.target.toNat = 2 := by decide
    have hfam : IsDisjointPathFamily instTwoPaths.n instTwoPaths.adj
        instTwoPaths.srcSet instTwoPaths.tgtSet 2 P := ht ▸ hcorr.2
    exact ⟨P, hP, hfam.1, hfam.2.2, hfam⟩
  · intro I hwf
    have hwf_b : I.isWellFormedBool = true := (I.isWellFormedBool_eq_true_iff).2 hwf
    refine ⟨fun hle0 => ⟨?_, by simp [constructDisjointPaths, hwf_b, hle0]⟩,
      fun hgt => ⟨?_, by simp [constructDisjointPaths, hwf_b, hgt, show ¬I.target ≤ 0 by omega]⟩⟩
    · have ht0 : I.target.toNat = 0 := by omega
      exact ⟨hwf, [], ht0 ▸ ⟨rfl, fun _ h => by simp at h, List.Pairwise.nil⟩⟩
    · rintro ⟨_, P, hP⟩
      have hbnd := weakDuality_bounds
        (fun _ ha => I.srcSet_lt ha) (fun _ hb => I.tgtSet_lt hb) hP
      omega

end SolversAndWitnesses

end PaperLib.Computability.DirectedDisjointPaths
