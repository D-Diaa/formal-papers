/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.DirectedDisjointPaths.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Directed Disjoint Paths: Path Extraction, Flow Lifting, and Cut-to-Separator

This module proves the constructive Menger correspondences on the vertex-splitting network `N(I)`:
- deterministic path extraction `extractPaths` from any unit-capacity `s`--`t` flow on `N(I)`,
- lifting any valid `k`-family of vertex-disjoint `A(I)`--`B(I)` paths to a unit-capacity `s`--`t`
  flow on `N(I)` of value `k`, and
- separator extraction `sepOfCut` from any `s`--`t` cut `S` with `|sepOfCut I S| ≤ cutCap I S`.

## Main definitions

- `PaperLib.Computability.DirectedDisjointPaths.nextFlowVertex`,
  `PaperLib.Computability.DirectedDisjointPaths.traceFlow`,
  `PaperLib.Computability.DirectedDisjointPaths.extractPaths`: greedy path extraction from a
  unit-capacity split flow.
- `PaperLib.Computability.DirectedDisjointPaths.sepOfCut`: vertex separator extracted from an
  `s`--`t` cut `S` in `N(I)`.

## Main results

- `PaperLib.Computability.DirectedDisjointPaths.extractPaths_valid`: `extractPaths I f` is a
  valid `(flowVal I f).toNat`-family of pairwise vertex-disjoint simple `A(I)`--`B(I)` paths.
- `PaperLib.Computability.DirectedDisjointPaths.exists_unitSplitFlow_of_disjointPathFamily`: every
  valid `k`-family lifts to a unit-capacity split flow of value `k`.
- `PaperLib.Computability.DirectedDisjointPaths.cut_to_separator`: `sepOfCut I S` is an
  `A(I)`--`B(I)` vertex separator with cardinality at most `cutCap I S`.

## References

- Alexander Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*,
  Springer-Verlag, Berlin, 2003, Section 9.1.
-/

public section

namespace PaperLib.Computability.DirectedDisjointPaths

section ExtractionAndLifting

/-- Next vertex along a unit-capacity split flow from `v^out`, if any. -/
@[expose] def nextFlowVertex (n : ℕ) (f : ℕ → ℕ → Bool) (v : ℕ) : Option ℕ :=
  (List.range n).find? fun w => f (vOut n v) (vIn w)

/-- Bounded greedy vertex trace along a unit-capacity split flow with fuel `k`. -/
@[expose] def traceFlow (n : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, v => [v]
  | k + 1, v =>
    if f (vOut n v) 1 then [v]
    else
      match nextFlowVertex n f v with
      | none => [v]
      | some w => v :: traceFlow n f k w

@[simp] theorem traceFlow_zero (n : ℕ) (f : ℕ → ℕ → Bool) (v : ℕ) :
    traceFlow n f 0 v = [v] := rfl

/-- Deterministic extraction of a family of `A(I)`--`B(I)` paths from a unit-capacity split
flow `f` on `N(I)`. -/
@[expose] def extractPaths (I : DDPInstance) (f : ℕ → ℕ → Bool) : List (List ℕ) :=
  ((List.range I.n).filter fun a => f 0 (vIn a)).map (traceFlow I.n f I.n)

private lemma sum_ite_one_zero_le_one {N : ℕ} {P : ℕ → Bool} {z : ℕ} (hz : z < N)
    (huniq : ∀ u, P u = true → u = z) :
    (∑ u ∈ Finset.range N, if P u then 1 else 0) = if P z then 1 else 0 := by
  have hsingle : ∀ u ∈ Finset.range N, u ≠ z → (if P u then 1 else 0) = 0 := by
    intro u _ huz
    cases hPu : P u with
    | false => rfl
    | true => exact absurd (huniq u hPu) huz
  rw [Finset.sum_eq_single z hsingle (fun hzN => absurd (Finset.mem_range.mpr hz) hzN)]

private lemma one_le_flowInflow_of_arc {N : ℕ} {f : ℕ → ℕ → Bool} {u x : ℕ}
    (hu : u < N) (hfu : f u x = true) : 1 ≤ flowInflow N f x := by
  rw [flowInflow_eq]
  have hle := Finset.single_le_sum (f := fun z => if f z x then 1 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hu)
  simpa [hfu] using hle

private lemma two_le_flowInflow_of_arcs {N : ℕ} {f : ℕ → ℕ → Bool} {u₁ u₂ x : ℕ}
    (hu₁ : u₁ < N) (hu₂ : u₂ < N) (hne : u₁ ≠ u₂) (hf₁ : f u₁ x = true)
    (hf₂ : f u₂ x = true) : 2 ≤ flowInflow N f x := by
  rw [flowInflow_eq]
  have hmem₁ : u₁ ∈ Finset.range N := Finset.mem_range.mpr hu₁
  have hmem₂ : u₂ ∈ (Finset.range N).erase u₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hu₂⟩
  have h1 := Finset.add_sum_erase (Finset.range N) (fun z => if f z x then 1 else 0) hmem₁
  have h2 := Finset.add_sum_erase ((Finset.range N).erase u₁)
    (fun z => if f z x then 1 else 0) hmem₂
  simp only [hf₁, hf₂, ↓reduceIte] at h1 h2
  omega

private lemma two_le_flowOutflow_of_arcs {N : ℕ} {f : ℕ → ℕ → Bool} {x w₁ w₂ : ℕ}
    (hw₁ : w₁ < N) (hw₂ : w₂ < N) (hne : w₁ ≠ w₂) (hf₁ : f x w₁ = true)
    (hf₂ : f x w₂ = true) : 2 ≤ flowOutflow N f x := by
  rw [flowOutflow_eq]
  have hmem₁ : w₁ ∈ Finset.range N := Finset.mem_range.mpr hw₁
  have hmem₂ : w₂ ∈ (Finset.range N).erase w₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hw₂⟩
  have h1 := Finset.add_sum_erase (Finset.range N) (fun z => if f x z then 1 else 0) hmem₁
  have h2 := Finset.add_sum_erase ((Finset.range N).erase w₁)
    (fun z => if f x z then 1 else 0) hmem₂
  simp only [hf₁, hf₂, ↓reduceIte] at h1 h2
  omega

private lemma nextFlowVertex_eq_some_iff {n : ℕ} {f : ℕ → ℕ → Bool} {v w : ℕ} :
    nextFlowVertex n f v = some w → w < n ∧ f (vOut n v) (vIn w) = true := by
  intro h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [List.mem_range] at hm
  exact ⟨hm, by simpa using hp⟩

private lemma exists_nextFlowVertex_of_outflow_one {I : DDPInstance} {f : ℕ → ℕ → Bool}
    (hf : IsUnitSplitFlow I f) {v : ℕ} (hv : v < I.n)
    (hout : flowOutflow (splitSize I.n) f (vOut I.n v) = 1)
    (hsnk : f (vOut I.n v) 1 = false) :
    ∃ w < I.n, nextFlowVertex I.n f v = some w ∧ f (vOut I.n v) (vIn w) = true ∧
      I.adj v w = true := by
  have hex : ∃ y ∈ Finset.range (splitSize I.n), f (vOut I.n v) y = true := by
    by_contra hnone
    push Not at hnone
    have hzero : flowOutflow (splitSize I.n) f (vOut I.n v) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hfalse : f (vOut I.n v) y = false := Bool.eq_false_iff.mpr (hnone y hy)
      simp [hfalse]
    omega
  obtain ⟨y, _, hfy⟩ := hex
  have hc := hf.1 (vOut I.n v) y hfy
  rw [splitCap_eq_true_iff] at hc
  simp only [vIn_eq, vOut_eq] at hc
  rcases hc with ⟨_, _, _, hx, _⟩ | ⟨_, _, hx, _⟩ |
      ⟨u, hu, w, hw, hadj, hx, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · omega
  · omega
  · have huv : u = v := by omega
    subst u
    have hne : nextFlowVertex I.n f v ≠ none := by
      intro hnone
      have hp := List.find?_eq_none.mp hnone w (List.mem_range.mpr hw)
      simp only [vIn_eq] at hp
      exact absurd hfy (by simpa using hp)
    cases hfind : nextFlowVertex I.n f v with
    | none => exact absurd hfind hne
    | some w' =>
      obtain ⟨hw', hfw'⟩ := nextFlowVertex_eq_some_iff hfind
      have huniq : w' = w := by
        by_contra hne_w
        have hge2 := two_le_flowOutflow_of_arcs (N := splitSize I.n) (x := vOut I.n v)
          (w₁ := vIn w') (w₂ := vIn w)
          (by simp [splitSize_eq, vIn_eq]; omega) (by simp [splitSize_eq, vIn_eq]; omega)
          (by simp only [vIn_eq]; omega) hfw' hfy
        omega
      subst w'
      exact ⟨w, hw, rfl, hfw', hadj⟩
  · simp [hsnk] at hfy

private lemma traceFlow_ne_nil (n : ℕ) (f : ℕ → ℕ → Bool) (k v : ℕ) :
    traceFlow n f k v ≠ [] := by
  cases k with
  | zero => simp [traceFlow]
  | succ k =>
    simp only [traceFlow]
    split_ifs
    · simp
    · cases nextFlowVertex n f v <;> simp

private lemma traceFlow_head? (n : ℕ) (f : ℕ → ℕ → Bool) (k v : ℕ) :
    (traceFlow n f k v).head? = some v := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [traceFlow]
    split_ifs
    · rfl
    · cases nextFlowVertex n f v <;> rfl

private lemma traceFlow_head (n : ℕ) (f : ℕ → ℕ → Bool) (k v : ℕ)
    (h0 : 0 < (traceFlow n f k v).length) : (traceFlow n f k v)[0]'h0 = v := by
  have hh := traceFlow_head? n f k v
  rw [List.head?_eq_some_iff] at hh
  obtain ⟨t, ht⟩ := hh
  simp [ht]

private lemma inflow_vIn_eq_one_of_out {I : DDPInstance} {f : ℕ → ℕ → Bool}
    (hf : IsUnitSplitFlow I f) {u w : ℕ} (hu : u < splitSize I.n) (hw : w < I.n)
    (hfu : f u (vIn w) = true) : flowInflow (splitSize I.n) f (vIn w) = 1 := by
  have hdw := flow_degree_vIn_vOut hf hw
  have hge1 := one_le_flowInflow_of_arc hu hfu
  have hle1 : flowInflow (splitSize I.n) f (vIn w) ≤ 1 := by rw [hdw.1]; split_ifs <;> omega
  omega

private lemma inflow_eq_one_of_mem_traceFlow {I : DDPInstance} {f : ℕ → ℕ → Bool}
    (hf : IsUnitSplitFlow I f) :
    ∀ (k v : ℕ), v < I.n → flowInflow (splitSize I.n) f (vIn v) = 1 →
      ∀ i (hi : i < (traceFlow I.n f k v).length),
        let p := traceFlow I.n f k v
        p[i] < I.n ∧
          flowInflow (splitSize I.n) f (vIn p[i]) = 1 ∧
          (∀ (hi1 : i + 1 < p.length),
            f (vOut I.n p[i]) (vIn p[i + 1]) = true ∧ I.adj p[i] p[i + 1] = true) := by
  intro k
  induction k with
  | zero =>
    intro v hv hin i hi
    simp only [traceFlow, List.length_singleton] at hi ⊢
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨hv, hin, fun hi1 => by simp at hi1⟩
  | succ k ih =>
    intro v hv hin i hi
    have hdeg := flow_degree_vIn_vOut hf hv
    have hout_eq1 : flowOutflow (splitSize I.n) f (vOut I.n v) = 1 := by
      have h1 := hdeg.1; have h2 := hdeg.2.2.2; omega
    by_cases hsnk : f (vOut I.n v) 1 = true
    · simp only [traceFlow, hsnk, ↓reduceIte, List.length_singleton] at hi ⊢
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨hv, hin, fun hi1 => by simp at hi1⟩
    · have hsnk_f : f (vOut I.n v) 1 = false := Bool.eq_false_iff.mpr hsnk
      obtain ⟨w, hw, hnext, hfw, hadj⟩ :=
        exists_nextFlowVertex_of_outflow_one hf hv hout_eq1 hsnk_f
      have hin_w := inflow_vIn_eq_one_of_out hf (by simp [splitSize_eq, vOut_eq]; omega) hw hfw
      simp only [traceFlow, hsnk_f, Bool.false_eq_true, ↓reduceIte, hnext] at hi ⊢
      rcases i with _ | i
      · refine ⟨hv, hin, fun hi1 => ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [traceFlow_head I.n f k w]
        exact ⟨hfw, hadj⟩
      · have hi' : i < (traceFlow I.n f k w).length := by simpa using hi
        have hrec := ih w hw hin_w i hi'
        refine ⟨hrec.1, hrec.2.1, fun hi1 => hrec.2.2 (by simpa using hi1)⟩

private lemma traceFlow_last_snk {I : DDPInstance} {f : ℕ → ℕ → Bool} (hf : IsUnitSplitFlow I f) :
    ∀ (k v : ℕ), v < I.n → flowInflow (splitSize I.n) f (vIn v) = 1 →
      (traceFlow I.n f k v).length ≤ k →
      ∃ b < I.n, (traceFlow I.n f k v).getLast? = some b ∧ f (vOut I.n b) 1 = true := by
  intro k
  induction k with
  | zero =>
    intro v _ _ hlen
    simp [traceFlow] at hlen
  | succ k ih =>
    intro v hv hin hlen
    have hdeg := flow_degree_vIn_vOut hf hv
    have hout_eq1 : flowOutflow (splitSize I.n) f (vOut I.n v) = 1 := by
      have h1 := hdeg.1; have h2 := hdeg.2.2.2; omega
    by_cases hsnk : f (vOut I.n v) 1 = true
    · simp only [traceFlow, hsnk, ↓reduceIte]
      exact ⟨v, hv, rfl, hsnk⟩
    · have hsnk_f : f (vOut I.n v) 1 = false := Bool.eq_false_iff.mpr hsnk
      obtain ⟨w, hw, hnext, hfw, _⟩ :=
        exists_nextFlowVertex_of_outflow_one hf hv hout_eq1 hsnk_f
      have hin_w := inflow_vIn_eq_one_of_out hf (by simp [splitSize_eq, vOut_eq]; omega) hw hfw
      simp only [traceFlow, hsnk_f, Bool.false_eq_true, ↓reduceIte, hnext] at hlen ⊢
      have hlen' : (traceFlow I.n f k w).length ≤ k := by simpa using hlen
      obtain ⟨b, hb, hlast, hfb⟩ := ih w hw hin_w hlen'
      refine ⟨b, hb, ?_, hfb⟩
      rw [List.getLast?_cons, hlast]
      simp

private lemma traceFlow_nodup_of_src {I : DDPInstance} {f : ℕ → ℕ → Bool}
    (hf : IsUnitSplitFlow I f) {a : ℕ} (ha : a < I.n) (hfa : f 0 (vIn a) = true) (k : ℕ) :
    (traceFlow I.n f k a).Nodup := by
  set p := traceFlow I.n f k a
  have hin_a := inflow_vIn_eq_one_of_out hf (by rw [splitSize_eq]; omega) ha hfa
  have hp_info : ∀ i (hi : i < p.length), p[i] < I.n ∧
      flowInflow (splitSize I.n) f (vIn p[i]) = 1 ∧
      (∀ (hi1 : i + 1 < p.length),
        f (vOut I.n p[i]) (vIn p[i + 1]) = true ∧ I.adj p[i] p[i + 1] = true) :=
    inflow_eq_one_of_mem_traceFlow hf k a ha hin_a
  have hne : ∀ j (hj : j < p.length) (i : ℕ) (hi : i < p.length), i < j → p[i] ≠ p[j] := by
    intro j
    induction j with
    | zero => intro _ i _ hi; omega
    | succ j ih =>
      intro hj i hi hij heq
      have hj_lt : j < p.length := by omega
      have hstep_j := (hp_info j hj_lt).2.2 hj
      rcases i with _ | i
      · have hhead : p[0]'hi = a := traceFlow_head I.n f k a hi
        have heq' : p[j + 1] = a := heq.symm.trans hhead
        have hf_step : f (vOut I.n p[j]) (vIn a) = true := by
          simpa [heq'] using hstep_j.1
        have hpj_lt := (hp_info j hj_lt).1
        have hge2 := two_le_flowInflow_of_arcs (N := splitSize I.n)
          (u₁ := 0) (u₂ := vOut I.n p[j]) (x := vIn a)
          (by rw [splitSize_eq]; omega) (by simp only [splitSize_eq, vOut_eq]; omega)
          (by simp only [vOut_eq]; omega) hfa hf_step
        omega
      · have hi_lt : i < p.length := by omega
        have hstep_i := (hp_info i hi_lt).2.2 hi
        have hin_eq : flowInflow (splitSize I.n) f (vIn p[i + 1]) = 1 :=
          (hp_info (i + 1) hi).2.1
        have hp_prev_eq : p[i] = p[j] := by
          by_contra hne_prev
          have hf_step : f (vOut I.n p[j]) (vIn p[i + 1]) = true := by
            simpa [heq] using hstep_j.1
          have hpi_lt := (hp_info i hi_lt).1
          have hpj_lt := (hp_info j hj_lt).1
          have hge2 := two_le_flowInflow_of_arcs (N := splitSize I.n)
            (u₁ := vOut I.n p[i]) (u₂ := vOut I.n p[j]) (x := vIn p[i + 1])
            (by simp only [splitSize_eq, vOut_eq]; omega)
            (by simp only [splitSize_eq, vOut_eq]; omega)
            (by simp only [vOut_eq]; omega) hstep_i.1 hf_step
          omega
        exact ih hj_lt i hi_lt (by omega) hp_prev_eq
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [Fin.mk.injEq]
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd hij (hne j hj i hi h)
  · exact h
  · exact absurd hij.symm (hne i hi j hj h)

private lemma traceFlow_disjoint {I : DDPInstance} {f : ℕ → ℕ → Bool}
    (hf : IsUnitSplitFlow I f) {a₁ a₂ : ℕ} (ha₁ : a₁ < I.n) (ha₂ : a₂ < I.n)
    (hne : a₁ ≠ a₂) (hf₁ : f 0 (vIn a₁) = true) (hf₂ : f 0 (vIn a₂) = true) (k : ℕ) :
    List.Disjoint (traceFlow I.n f k a₁) (traceFlow I.n f k a₂) := by
  set p₁ := traceFlow I.n f k a₁
  set p₂ := traceFlow I.n f k a₂
  have hin1 := inflow_vIn_eq_one_of_out hf (by rw [splitSize_eq]; omega) ha₁ hf₁
  have hin2 := inflow_vIn_eq_one_of_out hf (by rw [splitSize_eq]; omega) ha₂ hf₂
  have hp1 : ∀ i (hi : i < p₁.length), p₁[i] < I.n ∧
      flowInflow (splitSize I.n) f (vIn p₁[i]) = 1 ∧
      (∀ (hi1 : i + 1 < p₁.length),
        f (vOut I.n p₁[i]) (vIn p₁[i + 1]) = true ∧ I.adj p₁[i] p₁[i + 1] = true) :=
    inflow_eq_one_of_mem_traceFlow hf k a₁ ha₁ hin1
  have hp2 : ∀ i (hi : i < p₂.length), p₂[i] < I.n ∧
      flowInflow (splitSize I.n) f (vIn p₂[i]) = 1 ∧
      (∀ (hi1 : i + 1 < p₂.length),
        f (vOut I.n p₂[i]) (vIn p₂[i + 1]) = true ∧ I.adj p₂[i] p₂[i + 1] = true) :=
    inflow_eq_one_of_mem_traceFlow hf k a₂ ha₂ hin2
  have haux : ∀ s i j (hi : i < p₁.length) (hj : j < p₂.length), i + j ≤ s → p₁[i] ≠ p₂[j] := by
    intro s
    induction s with
    | zero =>
      intro i j hi hj hs
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0 hj0
      rw [traceFlow_head I.n f k a₁ hi, traceFlow_head I.n f k a₂ hj]
      exact hne
    | succ s ih =>
      intro i j hi hj hs heq
      rcases i with _ | i <;> rcases j with _ | j
      · have h01 : p₁[0]'hi = a₁ := traceFlow_head I.n f k a₁ hi
        have h02 : p₂[0]'hj = a₂ := traceFlow_head I.n f k a₂ hj
        exact absurd (h01.symm.trans (heq.trans h02)) hne
      · have hj_lt : j < p₂.length := Nat.lt_of_succ_lt hj
        have h0 : p₁[0]'hi = a₁ := traceFlow_head I.n f k a₁ hi
        have hstep := (hp2 j hj_lt).2.2 hj
        have heq' : p₂[j + 1] = a₁ := heq.symm.trans h0
        have hf_step : f (vOut I.n p₂[j]) (vIn a₁) = true := by
          simpa [heq'] using hstep.1
        have hp2j_lt := (hp2 j hj_lt).1
        have hge2 := two_le_flowInflow_of_arcs (N := splitSize I.n)
          (u₁ := 0) (u₂ := vOut I.n p₂[j]) (x := vIn a₁)
          (by rw [splitSize_eq]; omega) (by simp only [splitSize_eq, vOut_eq]; omega)
          (by simp only [vOut_eq]; omega) hf₁ hf_step
        omega
      · have hi_lt : i < p₁.length := Nat.lt_of_succ_lt hi
        have h0 : p₂[0]'hj = a₂ := traceFlow_head I.n f k a₂ hj
        have hstep := (hp1 i hi_lt).2.2 hi
        have heq' : p₁[i + 1] = a₂ := heq.trans h0
        have hf_step : f (vOut I.n p₁[i]) (vIn a₂) = true := by
          simpa [heq'] using hstep.1
        have hp1i_lt := (hp1 i hi_lt).1
        have hge2 := two_le_flowInflow_of_arcs (N := splitSize I.n)
          (u₁ := 0) (u₂ := vOut I.n p₁[i]) (x := vIn a₂)
          (by rw [splitSize_eq]; omega) (by simp only [splitSize_eq, vOut_eq]; omega)
          (by simp only [vOut_eq]; omega) hf₂ hf_step
        omega
      · have hi_lt : i < p₁.length := Nat.lt_of_succ_lt hi
        have hj_lt : j < p₂.length := Nat.lt_of_succ_lt hj
        have hstep1 := (hp1 i hi_lt).2.2 hi
        have hstep2 := (hp2 j hj_lt).2.2 hj
        have hin_eq : flowInflow (splitSize I.n) f (vIn p₁[i + 1]) = 1 :=
          (hp1 (i + 1) hi).2.1
        have hprev_eq : p₁[i] = p₂[j] := by
          by_contra hne_prev
          have hf_step : f (vOut I.n p₂[j]) (vIn p₁[i + 1]) = true := by
            simpa [heq] using hstep2.1
          have hp1i_lt := (hp1 i hi_lt).1
          have hp2j_lt := (hp2 j hj_lt).1
          have hge2 := two_le_flowInflow_of_arcs (N := splitSize I.n)
            (u₁ := vOut I.n p₁[i]) (u₂ := vOut I.n p₂[j]) (x := vIn p₁[i + 1])
            (by simp only [splitSize_eq, vOut_eq]; omega)
            (by simp only [splitSize_eq, vOut_eq]; omega)
            (by simp only [vOut_eq]; omega) hstep1.1 hf_step
          omega
        exact ih i j hi_lt hj_lt (by omega) hprev_eq
  intro x hx1 hx2
  rw [List.mem_iff_getElem] at hx1 hx2
  obtain ⟨i, hi, rfl⟩ := hx1
  obtain ⟨j, hj, hij⟩ := hx2
  exact haux (i + j) i j hi hj (le_refl _) hij.symm

/-- **Soundness and Completeness of Path Extraction**: for any unit-capacity `s`--`t` flow `f` on
`N(I)` of value `m`, `extractPaths I f` is a valid `m`-family of pairwise vertex-disjoint simple
directed `A(I)`--`B(I)` paths in `D(I)`. -/
theorem extractPaths_valid {I : DDPInstance} {f : ℕ → ℕ → Bool}
    (hf : IsUnitSplitFlow I f) :
    IsDisjointPathFamily I.n I.adj I.srcSet I.tgtSet (flowVal I f).toNat (extractPaths I f) := by
  have hval := flowVal_eq_sum_src hf
  have hlen : (extractPaths I f).length = (flowVal I f).toNat := by
    rw [extractPaths, List.length_map, hval, Int.toNat_natCast]
    have hsum : ∀ n : ℕ, (∑ a ∈ Finset.range n, if f 0 (vIn a) then 1 else 0) =
        ((List.range n).filter fun a => f 0 (vIn a)).length := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ih]
        simp only [List.filter_cons, List.filter_nil]
        split_ifs <;> simp
    exact (hsum I.n).symm
  refine ⟨hlen, ?_, ?_⟩
  · intro p hp
    simp only [extractPaths, List.mem_map, List.mem_filter, List.mem_range] at hp
    obtain ⟨a, ⟨ha, hfa⟩, rfl⟩ := hp
    have ha_src : a ∈ I.srcSet := by
      have hc := hf.1 0 (vIn a) hfa
      rw [splitCap_eq_true_iff] at hc
      simp only [vIn_eq, vOut_eq] at hc
      rcases hc with ⟨a', ha', ha'A, _, hy⟩ | ⟨_, _, hx, _⟩ |
          ⟨_, _, _, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩
      · have : a = a' := by omega
        subst this
        exact I.mem_srcSet.mpr ha'A
      · omega
      · omega
      · omega
    have hnodup := traceFlow_nodup_of_src hf ha hfa I.n
    have hin_a := inflow_vIn_eq_one_of_out hf (by rw [splitSize_eq]; omega) ha hfa
    have hp_info := inflow_eq_one_of_mem_traceFlow hf I.n a ha hin_a
    have hmem_lt : ∀ v ∈ traceFlow I.n f I.n a, v < I.n := by
      intro v hv
      rw [List.mem_iff_getElem] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      exact (hp_info i hi).1
    have hlen_le : (traceFlow I.n f I.n a).length ≤ I.n := by
      calc (traceFlow I.n f I.n a).length
          = (traceFlow I.n f I.n a).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ (Finset.range I.n).card := Finset.card_le_card fun v hv =>
            Finset.mem_range.mpr (hmem_lt v (List.mem_toFinset.mp hv))
        _ = I.n := Finset.card_range I.n
    obtain ⟨b, hb, hlast, hfb⟩ := traceFlow_last_snk hf I.n a ha hin_a hlen_le
    have hb_tgt : b ∈ I.tgtSet := by
      have hc := hf.1 (vOut I.n b) 1 hfb
      rw [splitCap_eq_true_iff] at hc
      simp only [vIn_eq, vOut_eq] at hc
      rcases hc with ⟨_, _, _, _, hy⟩ | ⟨_, _, _, hy⟩ |
          ⟨_, _, _, _, _, _, hy⟩ | ⟨b', hb', hb'B, hx, _⟩
      · omega
      · omega
      · omega
      · have : b = b' := by omega
        subst this
        exact I.mem_tgtSet.mpr hb'B
    refine ⟨hnodup, traceFlow_ne_nil I.n f I.n a, hmem_lt, ⟨a, ha_src, traceFlow_head? _ _ _ _⟩,
      ⟨b, hb_tgt, hlast⟩, fun i hi => ((hp_info i (by omega)).2.2 hi).2⟩
  · rw [extractPaths, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ ((List.nodup_range (n := I.n)).filter _)
    intro a₁ a₂ ha₁ ha₂ hne
    simp only [List.mem_filter, List.mem_range] at ha₁ ha₂
    exact traceFlow_disjoint hf ha₁.1 ha₂.1 hne ha₁.2 ha₂.2 I.n

private def pathArcsTail (n : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [v] => [(vIn v, vOut n v), (vOut n v, 1)]
  | u :: v :: rest => (vIn u, vOut n u) :: (vOut n u, vIn v) :: pathArcsTail n (v :: rest)

private def pathArcs (n : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: rest => (0, vIn a) :: pathArcsTail n (a :: rest)

private lemma mem_pathArcsTail_coord {n : ℕ} :
    ∀ {p : List ℕ} {x y : ℕ}, (x, y) ∈ pathArcsTail n p →
      (∃ v ∈ p, x = vIn v ∧ y = vOut n v) ∨
      (∃ u ∈ p, ∃ v ∈ p, x = vOut n u ∧ y = vIn v) ∨
      (∃ b ∈ p, p.getLast? = some b ∧ x = vOut n b ∧ y = 1)
  | [], _, _, h => by simp [pathArcsTail] at h
  | [v], x, y, h => by
    simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨v, by simp, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨v, by simp, rfl, rfl, rfl⟩)
  | u :: v :: rest, x, y, h => by
    simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hrec
    · exact Or.inl ⟨u, by simp, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨u, by simp, v, by simp, rfl, rfl⟩)
    · rcases mem_pathArcsTail_coord hrec with ⟨w, hw, hx, hy⟩ |
          ⟨u', hu', v', hv', hx, hy⟩ | ⟨b, hb, hlast, hx, hy⟩
      · exact Or.inl ⟨w, List.mem_cons_of_mem u hw, hx, hy⟩
      · exact Or.inr (Or.inl ⟨u', List.mem_cons_of_mem u hu',
          v', List.mem_cons_of_mem u hv', hx, hy⟩)
      · refine Or.inr (Or.inr ⟨b, List.mem_cons_of_mem u hb, ?_, hx, hy⟩)
        simpa [List.getLast?_cons] using hlast

private lemma pathArcsTail_cap {I : DDPInstance} :
    ∀ {p : List ℕ}, p.Nodup → (∀ v ∈ p, v < I.n) →
      (∃ b ∈ I.tgtSet, p.getLast? = some b) →
      (∀ i (hi : i + 1 < p.length), I.adj p[i] p[i + 1] = true) →
      ∀ e ∈ pathArcsTail I.n p, splitCap I e.1 e.2 = true
  | [], _, _, ⟨b, _, hlast⟩, _, _, _ => by simp at hlast
  | [v], _, hv, ⟨b, hbB, hlast⟩, _, e, he => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    have hv_lt : v < I.n := hv v (by simp)
    simp only [pathArcsTail, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact (splitCap_eq_true_iff I _ _).2 (Or.inr (Or.inl ⟨v, hv_lt, rfl, rfl⟩))
    · exact (splitCap_eq_true_iff I _ _).2
        (Or.inr (Or.inr (Or.inr ⟨v, hv_lt, I.mem_tgtSet.mp hbB, rfl, rfl⟩)))
  | u :: v :: rest, hnodup, hv, hlast, hchain, e, he => by
    have hu_lt : u < I.n := hv u (by simp)
    have hv_lt : v < I.n := hv v (by simp)
    have hadj : I.adj u v = true := hchain 0 (by simp)
    simp only [pathArcsTail, List.mem_cons] at he
    rcases he with rfl | rfl | he_rec
    · exact (splitCap_eq_true_iff I _ _).2 (Or.inr (Or.inl ⟨u, hu_lt, rfl, rfl⟩))
    · exact (splitCap_eq_true_iff I _ _).2
        (Or.inr (Or.inr (Or.inl ⟨u, hu_lt, v, hv_lt, hadj, rfl, rfl⟩)))
    · refine pathArcsTail_cap hnodup.of_cons (fun w hw => hv w (List.mem_cons_of_mem u hw))
        ?_ (fun i hi => hchain (i + 1) (by simpa using hi)) e he_rec
      simpa [List.getLast?_cons] using hlast

private lemma pathArcsTail_inflow_outflow {n : ℕ} :
    ∀ {p : List ℕ}, p.Nodup → (∀ v ∈ p, v < n) →
      (∀ z ∈ p,
        (∀ u, (u, vIn z) ∈ pathArcsTail n p ↔
          ∃ i, ∃ hi : i + 1 < p.length, p[i + 1] = z ∧ u = vOut n p[i]) ∧
        (∀ w, (vIn z, w) ∈ pathArcsTail n p ↔ w = vOut n z) ∧
        (∀ u, (u, vOut n z) ∈ pathArcsTail n p ↔ u = vIn z) ∧
        (∀ w, (vOut n z, w) ∈ pathArcsTail n p ↔
          (p.getLast? = some z ∧ w = 1) ∨
          (∃ i, ∃ hi : i + 1 < p.length, p[i] = z ∧ w = vIn p[i + 1])))
  | [], _, _ => fun z hz => by simp at hz
  | [v], _, hvn => by
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    have hz_lt : z < n := hvn z (by simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq, List.length_singleton,
        List.mem_nil_iff, or_false, vIn_eq, vOut_eq]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
      · rintro ⟨i, hi, _⟩; omega
    · intro w
      simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h2
        · simp only [vIn_eq, vOut_eq] at h1; omega
      · intro hw; left; simp [hw]
    · intro u
      simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h1
        · simp only [vOut_eq] at h2; omega
      · intro hu; left; simp [hu]
    · intro w
      simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq, List.getLast?_singleton,
        List.length_singleton, List.mem_nil_iff, or_false]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · simp only [vIn_eq, vOut_eq] at h1; omega
        · left; simp [h2]
      · rintro (⟨_, rfl⟩ | ⟨i, hi, _⟩)
        · right; simp
        · omega
  | u :: v :: rest, hnodup, hvn => by
    have hrec := pathArcsTail_inflow_outflow hnodup.of_cons
      (fun w hw => hvn w (List.mem_cons_of_mem u hw))
    have hu_not_mem : u ∉ v :: rest := (List.nodup_cons.mp hnodup).1
    have hu_lt : u < n := hvn u (by simp)
    have hv_lt : v < n := hvn v (by simp)
    intro z hz
    have hz_lt : z < n := hvn z hz
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz_tail
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x
        simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | hmem)
          · simp only [vIn_eq, vOut_eq] at h2; omega
          · simp only [vIn_eq] at h2
            have hvz : v = z := by omega
            exact absurd (hvz ▸ List.mem_cons_self) hu_not_mem
          · rcases mem_pathArcsTail_coord hmem with ⟨w, hw, _, hy⟩ |
                ⟨_, _, w, hw, _, hy⟩ | ⟨_, _, _, _, hy⟩
            · simp only [vIn_eq, vOut_eq] at hy; have := hvn w (List.mem_cons_of_mem z hw); omega
            · simp only [vIn_eq] at hy
              have hwz : w = z := by omega
              exact absurd (hwz ▸ hw) hu_not_mem
            · simp only [vIn_eq] at hy; omega
        · rintro ⟨i, hi, hpi, rfl⟩
          rcases i with _ | i
          · have hpi' : v = z := by simpa using hpi
            exact absurd (hpi' ▸ List.mem_cons_self) hu_not_mem
          · have hmem : (z :: v :: rest)[i + 1 + 1] ∈ v :: rest :=
              List.getElem_mem (l := v :: rest) (n := i + 1) (by simpa using hi)
            rw [hpi] at hmem
            exact absurd hmem hu_not_mem
      · intro w
        simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨_, h2⟩ | ⟨h1, _⟩ | hmem)
          · exact h2
          · simp only [vIn_eq, vOut_eq] at h1; omega
          · rcases mem_pathArcsTail_coord hmem with ⟨w', hw', hx, _⟩ |
                ⟨w', hw', _, _, hx, _⟩ | ⟨w', hw', _, hx, _⟩
            · simp only [vIn_eq] at hx
              have : w' = z := by omega
              exact absurd (this ▸ hw') hu_not_mem
            · simp only [vIn_eq, vOut_eq] at hx
              have := hvn w' (List.mem_cons_of_mem z hw'); omega
            · simp only [vIn_eq, vOut_eq] at hx
              have := hvn w' (List.mem_cons_of_mem z hw'); omega
        · rintro rfl; left; simp
      · intro x
        simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | hmem)
          · exact h1
          · simp only [vIn_eq, vOut_eq] at h2; omega
          · rcases mem_pathArcsTail_coord hmem with ⟨w', hw', _, hy⟩ |
                ⟨_, _, w', hw', _, hy⟩ | ⟨_, _, _, _, hy⟩
            · simp only [vOut_eq] at hy
              have : w' = z := by omega
              exact absurd (this ▸ hw') hu_not_mem
            · simp only [vIn_eq, vOut_eq] at hy
              have := hvn w' (List.mem_cons_of_mem z hw'); omega
            · simp only [vOut_eq] at hy; omega
        · rintro rfl; left; simp
      · intro w
        simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq, List.getLast?_cons]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, h2⟩ | hmem)
          · simp only [vIn_eq, vOut_eq] at h1; omega
          · right; exact ⟨0, by simp, rfl, h2⟩
          · rcases mem_pathArcsTail_coord hmem with ⟨w', hw', hx, _⟩ |
                ⟨w', hw', _, _, hx, _⟩ | ⟨w', hw', _, hx, _⟩
            · simp only [vIn_eq, vOut_eq] at hx
              have := hvn w' (List.mem_cons_of_mem z hw'); omega
            · simp only [vOut_eq] at hx
              have : w' = z := by omega
              exact absurd (this ▸ hw') hu_not_mem
            · simp only [vOut_eq] at hx
              have : w' = z := by omega
              exact absurd (this ▸ hw') hu_not_mem
        · rintro (⟨hlast, rfl⟩ | ⟨i, hi, hpi, rfl⟩)
          · have hmem : z ∈ v :: rest :=
              List.mem_of_getLast? (by simpa [List.getLast?_cons] using hlast)
            exact absurd hmem hu_not_mem
          · rcases i with _ | i
            · right; left; simp
            · have hi' : i + 1 < (v :: rest).length := by
                simp only [List.length_cons] at hi ⊢; omega
              have hmem : (v :: rest)[i] ∈ v :: rest :=
                List.getElem_mem (l := v :: rest) (n := i) (by omega)
              have hpi' : (v :: rest)[i] = z := by
                simpa [List.getElem_cons_succ] using hpi
              rw [hpi'] at hmem
              exact absurd hmem hu_not_mem
    · have hz_mem : z ∈ v :: rest := hz_tail
      obtain ⟨hin_rec, hout_in_rec, hin_out_rec, hout_out_rec⟩ := hrec z hz_mem
      have hne_zu : z ≠ u := fun h => hu_not_mem (h ▸ hz_mem)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x
        simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨_, h2⟩ | ⟨rfl, h2⟩ | hmem)
          · simp only [vIn_eq, vOut_eq] at h2; omega
          · refine ⟨0, by simp, ?_, rfl⟩
            simp only [vIn_eq] at h2
            simp [show v = z by omega]
          · obtain ⟨i, hi, hpi, rfl⟩ := (hin_rec x).1 hmem
            exact ⟨i + 1, by simpa using hi, by simpa using hpi, rfl⟩
        · rintro ⟨i, hi, hpi, rfl⟩
          rcases i with _ | i
          · right; left
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpi
            exact ⟨rfl, by simp [hpi]⟩
          · right; right
            exact (hin_rec _).2 ⟨i, by simpa using hi, by simpa using hpi, rfl⟩
      · intro w
        simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | hmem)
          · simp only [vIn_eq] at h1; exact absurd (by omega) hne_zu
          · simp only [vIn_eq, vOut_eq] at h1; omega
          · exact (hout_in_rec w).1 hmem
        · rintro rfl; right; right; exact (hout_in_rec _).2 rfl
      · intro x
        simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨_, h2⟩ | ⟨_, h2⟩ | hmem)
          · simp only [vOut_eq] at h2; exact absurd (by omega) hne_zu
          · simp only [vIn_eq, vOut_eq] at h2; omega
          · exact (hin_out_rec x).1 hmem
        · rintro rfl; right; right; exact (hin_out_rec _).2 rfl
      · intro w
        simp only [pathArcsTail, List.mem_cons, Prod.mk.injEq, List.getLast?_cons]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | hmem)
          · simp only [vIn_eq, vOut_eq] at h1; omega
          · simp only [vOut_eq] at h1; exact absurd (by omega) hne_zu
          · rcases (hout_out_rec w).1 hmem with ⟨hlast, rfl⟩ | ⟨i, hi, hpi, rfl⟩
            · left; exact ⟨by simpa [List.getLast?_cons] using hlast, rfl⟩
            · right; exact ⟨i + 1, by simpa using hi, by simpa using hpi, rfl⟩
        · rintro (⟨hlast, rfl⟩ | ⟨i, hi, hpi, rfl⟩)
          · right; right
            exact (hout_out_rec 1).2 (Or.inl ⟨by simpa [List.getLast?_cons] using hlast, rfl⟩)
          · rcases i with _ | i
            · simp only [List.getElem_cons_zero] at hpi
              exact absurd hpi.symm hne_zu
            · right; right
              exact (hout_out_rec _).2 (Or.inr ⟨i, by simpa using hi, by simpa using hpi, rfl⟩)

/-- **Lifting Path Families to Unit-Capacity Split Flows**: every valid `k`-family of pairwise
vertex-disjoint simple directed `A(I)`--`B(I)` paths in `D(I)` lifts to a unit-capacity `s`--`t`
flow on `N(I)` of value `k`. -/
theorem exists_unitSplitFlow_of_disjointPathFamily {I : DDPInstance} {k : ℕ} {P : List (List ℕ)}
    (hP : IsDisjointPathFamily I.n I.adj I.srcSet I.tgtSet k P) :
    ∃ f : ℕ → ℕ → Bool, IsUnitSplitFlow I f ∧ flowVal I f = k := by
  let f : ℕ → ℕ → Bool := fun x y => P.any fun p => decide ((x, y) ∈ pathArcs I.n p)
  have hf_cap : ∀ x y, f x y = true → splitCap I x y = true := by
    intro x y hxy
    simp only [f, List.any_eq_true, decide_eq_true_eq] at hxy
    obtain ⟨p, hpP, hmem⟩ := hxy
    have hp := hP.2.1 p hpP
    rcases p with _ | ⟨a, rest⟩
    · exact absurd rfl hp.2.1
    · simp only [pathArcs, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | htail
      · obtain ⟨a', ha'A, hhead⟩ := hp.2.2.2.1
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact (splitCap_eq_true_iff I _ _).2
          (Or.inl ⟨a, I.srcSet_lt ha'A, I.mem_srcSet.mp ha'A, rfl, rfl⟩)
      · exact pathArcsTail_cap hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 (x, y) htail
  have hmem_arcs_range : ∀ {p : List ℕ} {x y : ℕ}, IsSimpleDirPath I.n I.adj I.srcSet I.tgtSet p →
      (x, y) ∈ pathArcs I.n p →
      (x = 0 ∧ ∃ a ∈ p, p.head? = some a ∧ y = vIn a) ∨
      (∃ v ∈ p, x = vIn v ∧ y = vOut I.n v) ∨
      (∃ u ∈ p, ∃ v ∈ p, x = vOut I.n u ∧ y = vIn v) ∨
      (∃ b ∈ p, p.getLast? = some b ∧ x = vOut I.n b ∧ y = 1) := by
    intro p x y hp hmem
    rcases p with _ | ⟨a, rest⟩
    · exact absurd rfl hp.2.1
    · simp only [pathArcs, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | htail
      · exact Or.inl ⟨rfl, a, by simp, rfl, rfl⟩
      · exact Or.inr (mem_pathArcsTail_coord htail)
  have hf_cons : ∀ x, x < splitSize I.n → x ≠ 0 → x ≠ 1 →
      flowInflow (splitSize I.n) f x = flowOutflow (splitSize I.n) f x := by
    intro x hx hx0 hx1
    have hcases : (∃ v < I.n, x = vIn v) ∨ (∃ v < I.n, x = vOut I.n v) := by
      simp only [splitSize_eq, vIn_eq, vOut_eq] at *
      by_cases hlt : x < 2 + I.n
      · exact Or.inl ⟨x - 2, by omega, by omega⟩
      · exact Or.inr ⟨x - (2 + I.n), by omega, by omega⟩
    have hzero_of_not_mem : ∀ v < I.n, (∀ p ∈ P, v ∉ p) →
        (∀ y, f y (vIn v) = false) ∧ (∀ y, f (vIn v) y = false) ∧
        (∀ y, f y (vOut I.n v) = false) ∧ (∀ y, f (vOut I.n v) y = false) := by
      intro v hv_lt hnone
      have hmem_v : ∀ {x y : ℕ}, f x y = true →
          ∀ w, (x = vIn w ∨ y = vIn w ∨ x = vOut I.n w ∨ y = vOut I.n w) →
          w < I.n → ∃ p ∈ P, w ∈ p := by
        intro x y hxy w hw hw_lt
        simp only [f, List.any_eq_true, decide_eq_true_eq] at hxy
        obtain ⟨p, hpP, hmem⟩ := hxy
        have hp_lt := (hP.2.1 p hpP).2.2.1
        rcases hmem_arcs_range (hP.2.1 p hpP) hmem with
            ⟨hx0, a, ha, _, hy⟩ | ⟨u, hu, hx, hy⟩ |
            ⟨u, hu, z, hz, hx, hy⟩ | ⟨b, hb, _, hx, hy⟩
        · have := hp_lt a ha
          simp only [vIn_eq, vOut_eq] at hx0 hy hw
          have : w = a := by omega
          exact ⟨p, hpP, this ▸ ha⟩
        · have := hp_lt u hu
          simp only [vIn_eq, vOut_eq] at hx hy hw
          have : w = u := by omega
          exact ⟨p, hpP, this ▸ hu⟩
        · have := hp_lt u hu; have := hp_lt z hz
          simp only [vIn_eq, vOut_eq] at hx hy hw
          rcases hw with h | h | h | h
          · have : w = u := by omega
            exact ⟨p, hpP, this ▸ hu⟩
          · have : w = z := by omega
            exact ⟨p, hpP, this ▸ hz⟩
          · have : w = u := by omega
            exact ⟨p, hpP, this ▸ hu⟩
          · have : w = z := by omega
            exact ⟨p, hpP, this ▸ hz⟩
        · have := hp_lt b hb
          simp only [vIn_eq, vOut_eq] at hx hy hw
          have : w = b := by omega
          exact ⟨p, hpP, this ▸ hb⟩
      refine ⟨fun y => Bool.eq_false_iff.mpr fun h => ?_,
              fun y => Bool.eq_false_iff.mpr fun h => ?_,
              fun y => Bool.eq_false_iff.mpr fun h => ?_,
              fun y => Bool.eq_false_iff.mpr fun h => ?_⟩
      · obtain ⟨p, hpP, hmem⟩ := hmem_v h v (Or.inr (Or.inl rfl)) hv_lt
        exact hnone p hpP hmem
      · obtain ⟨p, hpP, hmem⟩ := hmem_v h v (Or.inl rfl) hv_lt
        exact hnone p hpP hmem
      · obtain ⟨p, hpP, hmem⟩ := hmem_v h v (Or.inr (Or.inr (Or.inr rfl))) hv_lt
        exact hnone p hpP hmem
      · obtain ⟨p, hpP, hmem⟩ := hmem_v h v (Or.inr (Or.inr (Or.inl rfl))) hv_lt
        exact hnone p hpP hmem
    have hdisj_mem : ∀ {p₁ p₂ : List ℕ} {v : ℕ}, p₁ ∈ P → p₂ ∈ P → v ∈ p₁ → v ∈ p₂ → p₁ = p₂ := by
      intro p₁ p₂ v hp1 hp2 hv1 hv2
      by_contra hne
      rw [List.mem_iff_getElem] at hp1 hp2
      obtain ⟨i, hi, rfl⟩ := hp1
      obtain ⟨j, hj, rfl⟩ := hp2
      have hij : i ≠ j := fun h => hne (by subst h; rfl)
      rcases Nat.lt_trichotomy i j with hlt | hlt | hlt
      · exact (List.pairwise_iff_getElem.mp hP.2.2 i j hi hj hlt) hv1 hv2
      · exact hij hlt
      · exact (List.pairwise_iff_getElem.mp hP.2.2 j i hj hi hlt) hv2 hv1
    rcases hcases with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · by_cases hex : ∃ p ∈ P, v ∈ p
      · obtain ⟨p, hpP, hvp⟩ := hex
        have hp := hP.2.1 p hpP
        have hio := pathArcsTail_inflow_outflow hp.1 hp.2.2.1 v hvp
        have huniq_out : flowOutflow (splitSize I.n) f (vIn v) = 1 := by
          have hout_one : f (vIn v) (vOut I.n v) = true := by
            simp only [f, List.any_eq_true, decide_eq_true_eq]
            refine ⟨p, hpP, ?_⟩
            rcases p with _ | ⟨a, rest⟩
            · exact absurd rfl hp.2.1
            · exact List.mem_cons_of_mem _ ((hio.2.1 (vOut I.n v)).2 rfl)
          rw [flowOutflow_eq]
          rw [sum_ite_one_zero_le_one (z := vOut I.n v)
            (by simp only [splitSize_eq, vOut_eq]; omega)]
          · simp [hout_one]
          · intro w hfw
            have hc := hf_cap (vIn v) w hfw
            rw [splitCap_eq_true_iff] at hc
            simp only [vIn_eq, vOut_eq] at *
            rcases hc with ⟨_, _, _, hx, _⟩ | ⟨v', _, hx, hy⟩ |
                ⟨_, _, _, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩ <;> omega
        have hin_one : flowInflow (splitSize I.n) f (vIn v) = 1 := by
          rcases p with _ | ⟨a, rest⟩
          · exact absurd rfl hp.2.1
          · by_cases hva : v = a
            · subst hva
              rw [flowInflow_eq]
              rw [sum_ite_one_zero_le_one (z := 0) (by rw [splitSize_eq]; omega)]
              · have hf0 : f 0 (vIn v) = true := by
                  simp only [f, List.any_eq_true, decide_eq_true_eq]
                  exact ⟨v :: rest, hpP, List.mem_cons_self⟩
                simp [hf0]
              · intro u hfu
                simp only [f, List.any_eq_true, decide_eq_true_eq] at hfu
                obtain ⟨p', hp'P, hmem'⟩ := hfu
                have hp' := hP.2.1 p' hp'P
                rcases hmem_arcs_range hp' hmem' with
                    ⟨rfl, a', _, _, _⟩ | ⟨w', _, _, hy⟩ |
                    ⟨u', _, w', hw', rfl, hy⟩ | ⟨_, _, _, _, hy⟩
                · rfl
                · simp only [vIn_eq, vOut_eq] at hy; omega
                · simp only [vIn_eq] at hy
                  have : v = w' := by omega
                  subst this
                  have hp_eq := hdisj_mem hpP hp'P hvp hw'
                  subst hp_eq
                  have htail : (vOut I.n u', vIn v) ∈ pathArcsTail I.n (v :: rest) := by
                    rw [pathArcs, List.mem_cons] at hmem'
                    rcases hmem' with h0 | h0
                    · exact absurd (congrArg Prod.fst h0) (by rw [vOut_eq]; omega)
                    · exact h0
                  obtain ⟨i, hi, hpi, _⟩ := (hio.1 (vOut I.n u')).1 htail
                  have hdup : (v :: rest)[0] = (v :: rest)[i + 1] := hpi.symm
                  have := List.nodup_iff_injective_getElem.mp hp.1
                    (a₁ := ⟨0, by simp⟩) (a₂ := ⟨i + 1, hi⟩) (by simpa using hdup)
                  simp at this
                · simp only [vIn_eq] at hy; omega
            · have htail_in := hio.1
              have hex_idx : ∃ i, ∃ hi : i + 1 < (a :: rest).length,
                  (a :: rest)[i + 1] = v := by
                rw [List.mem_iff_getElem] at hvp
                obtain ⟨idx, hidx, hval⟩ := hvp
                rcases idx with _ | i
                · exact absurd hval (Ne.symm hva)
                · exact ⟨i, hidx, hval⟩
              obtain ⟨i, hi, hpi⟩ := hex_idx
              set u_prev := (a :: rest)[i]
              have hf_prev : f (vOut I.n u_prev) (vIn v) = true := by
                simp only [f, List.any_eq_true, decide_eq_true_eq]
                refine ⟨a :: rest, hpP, List.mem_cons_of_mem _ ?_⟩
                exact (htail_in (vOut I.n u_prev)).2 ⟨i, hi, hpi, rfl⟩
              rw [flowInflow_eq]
              rw [sum_ite_one_zero_le_one (z := vOut I.n u_prev)
                  (by
                    have := hp.2.2.1 u_prev (List.getElem_mem _)
                    simp only [splitSize_eq, vOut_eq]; omega)]
              · simp [hf_prev]
              · intro x hfx
                simp only [f, List.any_eq_true, decide_eq_true_eq] at hfx
                obtain ⟨p', hp'P, hmem'⟩ := hfx
                have hp' := hP.2.1 p' hp'P
                rcases hmem_arcs_range hp' hmem' with
                    ⟨rfl, a', ha', hhead', hy⟩ | ⟨w', _, _, hy⟩ |
                    ⟨u', _, w', hw', rfl, hy⟩ | ⟨_, _, _, _, hy⟩
                · simp only [vIn_eq] at hy
                  have : v = a' := by omega
                  subst this
                  have hp_eq := hdisj_mem hpP hp'P hvp ha'
                  subst hp_eq
                  simp only [List.head?_cons, Option.some.injEq] at hhead'
                  exact absurd hhead'.symm hva
                · simp only [vIn_eq, vOut_eq] at hy; omega
                · simp only [vIn_eq] at hy
                  have : v = w' := by omega
                  subst this
                  have hp_eq := hdisj_mem hpP hp'P hvp hw'
                  subst hp_eq
                  have htail : (vOut I.n u', vIn v) ∈ pathArcsTail I.n (a :: rest) := by
                    rw [pathArcs, List.mem_cons] at hmem'
                    rcases hmem' with h0 | h0
                    · exact absurd (congrArg Prod.fst h0) (by rw [vOut_eq]; omega)
                    · exact h0
                  obtain ⟨j, hj, hpj, hu_eq⟩ := (htail_in (vOut I.n u')).1 htail
                  have hjeq : i + 1 = j + 1 := by
                    have hinj := List.nodup_iff_injective_getElem.mp hp.1
                      (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨j + 1, hj⟩) (by simp [hpi, hpj])
                    simpa [Fin.mk.injEq] using hinj
                  have hij : i = j := by omega
                  subst hij
                  exact hu_eq
                · simp only [vIn_eq] at hy; omega
        exact hin_one.trans huniq_out.symm
      · push Not at hex
        have hz := hzero_of_not_mem v hv hex
        rw [flowInflow_eq, flowOutflow_eq]
        simp [hz.1, hz.2.1]
    · by_cases hex : ∃ p ∈ P, v ∈ p
      · obtain ⟨p, hpP, hvp⟩ := hex
        have hp := hP.2.1 p hpP
        have hio := pathArcsTail_inflow_outflow hp.1 hp.2.2.1 v hvp
        have hin_one : flowInflow (splitSize I.n) f (vOut I.n v) = 1 := by
          have hin_true : f (vIn v) (vOut I.n v) = true := by
            simp only [f, List.any_eq_true, decide_eq_true_eq]
            refine ⟨p, hpP, ?_⟩
            rcases p with _ | ⟨a, rest⟩
            · exact absurd rfl hp.2.1
            · exact List.mem_cons_of_mem _ ((hio.2.2.1 (vIn v)).2 rfl)
          rw [flowInflow_eq]
          rw [sum_ite_one_zero_le_one (z := vIn v) (by simp only [splitSize_eq, vIn_eq]; omega)]
          · simp [hin_true]
          · intro u hfu
            have hc := hf_cap u (vOut I.n v) hfu
            rw [splitCap_eq_true_iff] at hc
            simp only [vIn_eq, vOut_eq] at *
            rcases hc with ⟨_, _, _, _, hy⟩ | ⟨v', _, hx, hy⟩ |
                ⟨_, _, _, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ <;> omega
        have hout_one : flowOutflow (splitSize I.n) f (vOut I.n v) = 1 := by
          rcases p with _ | ⟨a, rest⟩
          · exact absurd rfl hp.2.1
          · by_cases hlast : (a :: rest).getLast? = some v
            · rw [flowOutflow_eq]
              rw [sum_ite_one_zero_le_one (z := 1) (by rw [splitSize_eq]; omega)]
              · have hf1 : f (vOut I.n v) 1 = true := by
                  simp only [f, List.any_eq_true, decide_eq_true_eq]
                  exact ⟨a :: rest, hpP, List.mem_cons_of_mem _
                    ((hio.2.2.2 1).2 (Or.inl ⟨hlast, rfl⟩))⟩
                simp [hf1]
              · intro w hfw
                simp only [f, List.any_eq_true, decide_eq_true_eq] at hfw
                obtain ⟨p', hp'P, hmem'⟩ := hfw
                have hp' := hP.2.1 p' hp'P
                rcases hmem_arcs_range hp' hmem' with
                    ⟨hx, _, _, _, _⟩ | ⟨u', hu', h1, _⟩ |
                    ⟨u', hu', w', _, h1, rfl⟩ | ⟨b', hb', hlast', h1, rfl⟩
                · simp [vOut_eq] at hx
                · have := hp'.2.2.1 u' hu'
                  simp only [vIn_eq, vOut_eq] at h1; omega
                · simp only [vOut_eq] at h1
                  have : u' = v := by omega
                  subst this
                  have hp_eq := hdisj_mem hpP hp'P hvp hu'
                  subst hp_eq
                  have htail : (vOut I.n u', vIn w') ∈ pathArcsTail I.n (a :: rest) := by
                    rw [pathArcs, List.mem_cons] at hmem'
                    rcases hmem' with h0 | h0
                    · exact absurd (congrArg Prod.fst h0) (by rw [vOut_eq]; omega)
                    · exact h0
                  rcases (hio.2.2.2 (vIn w')).1 htail with ⟨_, h1⟩ | ⟨i, hi, hpi, _⟩
                  · simp [vIn_eq] at h1; omega
                  · rw [List.getLast?_eq_some_iff] at hlast
                    obtain ⟨t, ht⟩ := hlast
                    have hlen : rest.length = t.length := by
                      simpa using congrArg List.length ht
                    have hlast_idx : (a :: rest)[rest.length]'(by simp) = u' := by
                      simp [ht, hlen]
                    have hinj := List.nodup_iff_injective_getElem.mp hp.1
                      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨rest.length, by simp⟩)
                      (by simp [hpi, hlast_idx])
                    simp only [Fin.mk.injEq] at hinj
                    simp only [List.length_cons] at hi
                    omega
                · rfl
            · have hex_next : ∃ i, ∃ hi : i + 1 < (a :: rest).length,
                  (a :: rest)[i] = v := by
                rw [List.mem_iff_getElem] at hvp
                obtain ⟨i, hi, hval⟩ := hvp
                by_cases hil : i + 1 < (a :: rest).length
                · exact ⟨i, hil, hval⟩
                · have hil_eq : i = (a :: rest).length - 1 := by omega
                  subst hil_eq
                  have hgl : (a :: rest).getLast? = some v := by
                    rw [List.getLast?_eq_getElem?]
                    simpa [List.getElem?_eq_getElem hi] using hval
                  exact absurd hgl hlast
              obtain ⟨i, hi, hpi⟩ := hex_next
              set w_next := (a :: rest)[i + 1]
              have hf_next : f (vOut I.n v) (vIn w_next) = true := by
                simp only [f, List.any_eq_true, decide_eq_true_eq]
                exact ⟨a :: rest, hpP, List.mem_cons_of_mem _
                  ((hio.2.2.2 (vIn w_next)).2 (Or.inr ⟨i, hi, hpi, rfl⟩))⟩
              rw [flowOutflow_eq]
              rw [sum_ite_one_zero_le_one (z := vIn w_next)
                  (by
                    have := hp.2.2.1 w_next (List.getElem_mem _)
                    simp only [splitSize_eq, vIn_eq]; omega)]
              · simp [hf_next]
              · intro w hfw
                simp only [f, List.any_eq_true, decide_eq_true_eq] at hfw
                obtain ⟨p', hp'P, hmem'⟩ := hfw
                have hp' := hP.2.1 p' hp'P
                rcases hmem_arcs_range hp' hmem' with
                    ⟨hx, _, _, _, _⟩ | ⟨u', hu', h1, _⟩ |
                    ⟨u', hu', w', _, h1, rfl⟩ | ⟨b', hb', hlast', h1, rfl⟩
                · simp [vOut_eq] at hx
                · have := hp'.2.2.1 u' hu'
                  simp only [vIn_eq, vOut_eq] at h1; omega
                · simp only [vOut_eq] at h1
                  have : u' = v := by omega
                  subst this
                  have hp_eq := hdisj_mem hpP hp'P hvp hu'
                  subst hp_eq
                  have htail : (vOut I.n u', vIn w') ∈ pathArcsTail I.n (a :: rest) := by
                    rw [pathArcs, List.mem_cons] at hmem'
                    rcases hmem' with h0 | h0
                    · exact absurd (congrArg Prod.fst h0) (by rw [vOut_eq]; omega)
                    · exact h0
                  rcases (hio.2.2.2 (vIn w')).1 htail with ⟨_, h1⟩ | ⟨j, hj, hpj, hw_eq⟩
                  · simp [vIn_eq] at h1; omega
                  · have hije : i = j := by
                      have hinj := List.nodup_iff_injective_getElem.mp hp.1
                        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) (by simp [hpi, hpj])
                      simpa [Fin.mk.injEq] using hinj
                    subst hije
                    exact hw_eq
                · simp only [vOut_eq] at h1
                  have : b' = v := by omega
                  subst this
                  have hp_eq := hdisj_mem hpP hp'P hvp hb'
                  subst hp_eq
                  exact absurd hlast' hlast
        exact hin_one.trans hout_one.symm
      · push Not at hex
        have hz := hzero_of_not_mem v hv hex
        rw [flowInflow_eq, flowOutflow_eq]
        simp [hz.2.2.1, hz.2.2.2]
  have hf_unit : IsUnitSplitFlow I f := ⟨hf_cap, hf_cons⟩
  have hval : flowVal I f = k := by
    rw [flowVal_eq_sum_src hf_unit]
    congr 1
    have hfilter_eq :
        ((Finset.range I.n).filter fun a => f 0 (vIn a)) =
          (P.filterMap List.head?).toFinset := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filterMap, f,
        List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, p, hpP, hmem⟩
        have hp := hP.2.1 p hpP
        rcases hmem_arcs_range hp hmem with
            ⟨_, a', _, hhead, hy⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩
        · simp only [vIn_eq] at hy
          have : a = a' := by omega
          subst this
          exact ⟨p, hpP, hhead⟩
        · simp only [vIn_eq] at h1; omega
        · simp only [vOut_eq] at h1; omega
        · simp only [vOut_eq] at h1; omega
      · rintro ⟨p, hpP, hhead⟩
        have hp := hP.2.1 p hpP
        have ha_mem : a ∈ p := List.mem_of_head? hhead
        refine ⟨hp.2.2.1 a ha_mem, p, hpP, ?_⟩
        rcases p with _ | ⟨x, rest⟩
        · simp at hhead
        · simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          exact List.mem_cons_self
    have hsum_card : (∑ a ∈ Finset.range I.n, if f 0 (vIn a) then 1 else 0) =
        ((Finset.range I.n).filter fun a => f 0 (vIn a)).card := (Finset.card_filter _ _).symm
    rw [hsum_card, hfilter_eq]
    have hnodup_heads : ∀ Q : List (List ℕ), (∀ q ∈ Q, q ≠ []) → Q.Pairwise List.Disjoint →
        (Q.filterMap List.head?).Nodup := by
      intro Q hne hdisj
      induction Q with
      | nil => simp
      | cons p Ps ih =>
        have ih' := ih (fun q hq => hne q (List.mem_cons_of_mem p hq))
          (List.pairwise_cons.mp hdisj).2
        rcases hhead : p.head? with _ | a
        · exact absurd (List.head?_eq_none_iff.mp hhead) (hne p List.mem_cons_self)
        · simp only [List.filterMap_cons, hhead, List.nodup_cons, List.mem_filterMap]
          refine ⟨?_, ih'⟩
          rintro ⟨q, hqPs, hqhead⟩
          exact (List.pairwise_cons.mp hdisj).1 q hqPs
            (List.mem_of_head? hhead) (List.mem_of_head? hqhead)
    have hlen_heads : ∀ Q : List (List ℕ), (∀ q ∈ Q, q ≠ []) →
        (Q.filterMap List.head?).length = Q.length := by
      intro Q hne
      induction Q with
      | nil => simp
      | cons p Ps ih =>
        rcases hhead : p.head? with _ | a
        · exact absurd (List.head?_eq_none_iff.mp hhead) (hne p List.mem_cons_self)
        · simp [hhead, ih (fun q hq => hne q (List.mem_cons_of_mem p hq))]
    rw [List.toFinset_card_of_nodup (hnodup_heads P (fun q hq => (hP.2.1 q hq).2.1) hP.2.2),
      hlen_heads P (fun q hq => (hP.2.1 q hq).2.1), hP.1]
  exact ⟨f, hf_unit, hval⟩

/-- Vertex separator `sep(I, S)` extracted from an `s`--`t` cut `S` in `N(I)`. -/
@[expose] def sepOfCut (I : DDPInstance) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range I.n).filter fun v =>
    (I.inA v = true ∧ vIn v ∉ S) ∨
    (vIn v ∈ S ∧ vOut I.n v ∉ S) ∨
    (vOut I.n v ∈ S ∧ (I.inB v = true ∨ ∃ w ∈ Finset.range I.n, I.adj v w = true ∧ vIn w ∉ S))

/-- **Cut-to-Separator Extraction**: for any `s`--`t` cut `S` in `N(I)`, `sepOfCut I S` is an
`A(I)`--`B(I)` vertex separator in `D(I)` of cardinality at most `cutCap I S`. -/
theorem cut_to_separator {I : DDPInstance} {S : Finset ℕ} (hS : IsSTCut (splitSize I.n) S) :
    IsVertexSeparator I.n I.adj I.srcSet I.tgtSet (sepOfCut I S) ∧
      (sepOfCut I S).card ≤ cutCap I S := by
  constructor
  · refine ⟨fun y hy => Finset.mem_range.mp (Finset.mem_filter.mp hy).1, ?_⟩
    intro p hp
    by_contra hnone
    push Not at hnone
    have hstep : ∀ i (hi : i < p.length), vIn p[i] ∈ S ∧ vOut I.n p[i] ∈ S := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h0_mem : p[0] ∈ p := List.getElem_mem hi
        have h0_lt : p[0] < I.n := hp.2.2.1 p[0] h0_mem
        obtain ⟨a, haA, hhead⟩ := hp.2.2.2.1
        have h0_eq : p[0] = a := by
          rw [List.head?_eq_some_iff] at hhead
          obtain ⟨t, ht⟩ := hhead
          simp [ht]
        have h0_inA : I.inA p[0] = true := h0_eq ▸ I.mem_srcSet.mp haA
        have h0_not_sep : p[0] ∉ sepOfCut I S := hnone p[0] h0_mem
        have hvIn : vIn p[0] ∈ S := by
          by_contra hnotin
          exact h0_not_sep (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr h0_lt, Or.inl ⟨h0_inA, hnotin⟩⟩)
        have hvOut : vOut I.n p[0] ∈ S := by
          by_contra hnotin
          exact h0_not_sep (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr h0_lt, Or.inr (Or.inl ⟨hvIn, hnotin⟩)⟩)
        exact ⟨hvIn, hvOut⟩
      | succ i ih =>
        intro hi
        have ⟨_, hvOut_prev⟩ := ih (by omega)
        have hprev_mem : p[i] ∈ p := List.getElem_mem (by omega)
        have hprev_lt : p[i] < I.n := hp.2.2.1 p[i] hprev_mem
        have hi_mem : p[i + 1] ∈ p := List.getElem_mem hi
        have hi_lt : p[i + 1] < I.n := hp.2.2.1 p[i + 1] hi_mem
        have hadj : I.adj p[i] p[i + 1] = true := hp.2.2.2.2.2 i hi
        have hprev_not_sep : p[i] ∉ sepOfCut I S := hnone p[i] hprev_mem
        have hvIn : vIn p[i + 1] ∈ S := by
          by_contra hnotin
          exact hprev_not_sep (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hprev_lt,
              Or.inr (Or.inr ⟨hvOut_prev, Or.inr ⟨p[i + 1], Finset.mem_range.mpr hi_lt,
                hadj, hnotin⟩⟩)⟩)
        have hi_not_sep : p[i + 1] ∉ sepOfCut I S := hnone p[i + 1] hi_mem
        have hvOut : vOut I.n p[i + 1] ∈ S := by
          by_contra hnotin
          exact hi_not_sep (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hi_lt, Or.inr (Or.inl ⟨hvIn, hnotin⟩)⟩)
        exact ⟨hvIn, hvOut⟩
    obtain ⟨b, hbB, hlast⟩ := hp.2.2.2.2.1
    rw [List.getLast?_eq_some_iff] at hlast
    obtain ⟨pre, hpre⟩ := hlast
    have hlen_pos : 0 < p.length := List.length_pos_of_ne_nil hp.2.1
    have hlast_eq : p[p.length - 1]'(by omega) = b := by simp [hpre]
    have hb_mem : b ∈ p := hlast_eq ▸ List.getElem_mem (by omega)
    have hb_lt : b < I.n := hp.2.2.1 b hb_mem
    have hb_out : vOut I.n b ∈ S := hlast_eq ▸ (hstep (p.length - 1) (by omega)).2
    have hb_not_sep : b ∉ sepOfCut I S := hnone b hb_mem
    exact hb_not_sep (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hb_lt, Or.inr (Or.inr ⟨hb_out, Or.inl (I.mem_tgtSet.mp hbB)⟩)⟩)
  · set V := Finset.range (splitSize I.n)
    set cutArcs : Finset (ℕ × ℕ) :=
      (S ×ˢ (V \ S)).filter fun e => splitCap I e.1 e.2 = true
    have hcard_cut : cutArcs.card = cutCap I S := by
      rw [cutCap_eq]
      rw [Finset.card_filter, Finset.sum_product]
    rw [← hcard_cut]
    have hex_arc : ∀ v ∈ sepOfCut I S,
        ∃ e ∈ cutArcs,
          (e.1 = 0 ∧ e.2 = vIn v) ∨
          (e.1 = vIn v ∧ e.2 = vOut I.n v) ∨
          (e.1 = vOut I.n v) := by
      intro v hv
      simp only [sepOfCut, Finset.mem_filter, Finset.mem_range] at hv
      obtain ⟨hv_lt, hcase⟩ := hv
      rcases hcase with ⟨hvA, hvIn_out⟩ | ⟨hvIn_in, hvOut_out⟩ | ⟨hvOut_in, hcase3⟩
      · refine ⟨(0, vIn v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS.2.1,
            Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by simp [splitSize_eq, vIn_eq]; omega),
              hvIn_out⟩⟩, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
        exact (splitCap_eq_true_iff I _ _).2 (Or.inl ⟨v, hv_lt, hvA, rfl, rfl⟩)
      · refine ⟨(vIn v, vOut I.n v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvIn_in,
            Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by simp [splitSize_eq, vOut_eq]; omega),
              hvOut_out⟩⟩, ?_⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        exact (splitCap_eq_true_iff I _ _).2 (Or.inr (Or.inl ⟨v, hv_lt, rfl, rfl⟩))
      · rcases hcase3 with hvB | ⟨w, hw_lt, hadj, hw_out⟩
        · refine ⟨(vOut I.n v, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvOut_in,
              Finset.mem_sdiff.mpr
                ⟨Finset.mem_range.mpr (by rw [splitSize_eq]; omega), hS.2.2⟩⟩, ?_⟩,
              Or.inr (Or.inr rfl)⟩
          exact (splitCap_eq_true_iff I _ _).2 (Or.inr (Or.inr (Or.inr ⟨v, hv_lt, hvB, rfl, rfl⟩)))
        · refine ⟨(vOut I.n v, vIn w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvOut_in,
              Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by simp [splitSize_eq, vIn_eq]; omega),
                hw_out⟩⟩, ?_⟩, Or.inr (Or.inr rfl)⟩
          exact (splitCap_eq_true_iff I _ _).2
            (Or.inr (Or.inr (Or.inl ⟨v, hv_lt, w, hw_lt, hadj, rfl, rfl⟩)))
    choose e he_mem he_shape using fun v hv => hex_arc v hv
    refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ sepOfCut I S then e v hv else (0, 0))
      (fun v hv => by
        dsimp only
        have hv' : v ∈ sepOfCut I S := Finset.mem_coe.mp hv
        split_ifs
        exact he_mem v hv') ?_
    intro u hu v hv huv
    dsimp only at huv
    have hu' : u ∈ sepOfCut I S := Finset.mem_coe.mp hu
    have hv' : v ∈ sepOfCut I S := Finset.mem_coe.mp hv
    split_ifs at huv
    have hu_sh := he_shape u hu
    have hv_sh := he_shape v hv
    rcases hu_sh with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ | hu1 <;>
        rcases hv_sh with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ | hv1
    · have h2 := congrArg Prod.snd huv
      rw [hu2, hv2] at h2
      simp only [vIn_eq] at h2
      omega
    · have h1 := congrArg Prod.fst huv
      rw [hu1, hv1] at h1
      simp only [vIn_eq] at h1
      omega
    · have h1 := congrArg Prod.fst huv
      rw [hu1, hv1] at h1
      simp only [vOut_eq] at h1
      omega
    · have h1 := congrArg Prod.fst huv
      rw [hu1, hv1] at h1
      simp only [vIn_eq] at h1
      omega
    · have h1 := congrArg Prod.fst huv
      rw [hu1, hv1] at h1
      simp only [vIn_eq] at h1
      omega
    · have h1 := congrArg Prod.fst huv
      rw [hu1, hv1] at h1
      simp only [vIn_eq, vOut_eq] at h1
      have hu_lt : u < I.n := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      omega
    · have h1 := congrArg Prod.fst huv
      rw [hu1, hv1] at h1
      simp only [vOut_eq] at h1
      omega
    · have h1 := congrArg Prod.fst huv
      rw [hu1, hv1] at h1
      simp only [vIn_eq, vOut_eq] at h1
      have hv_lt : v < I.n := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      omega
    · have h1 := congrArg Prod.fst huv
      rw [hu1, hv1] at h1
      simp only [vOut_eq] at h1
      omega

end ExtractionAndLifting

end PaperLib.Computability.DirectedDisjointPaths
