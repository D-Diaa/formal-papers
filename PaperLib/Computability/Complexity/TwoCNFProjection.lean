/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Logics.Propositional.CNF.TwoCNF
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Existential Variable Projection for 2-CNF Formulas

This module proves the existential projection theorem for propositional 2-CNF formulas
(`exists_twoCNF_elim`): eliminating a block `Y` of existential variables from a 2-CNF formula over
`Z ⊕ Y` produces an equivalent 2-CNF formula over `Z` using only the implication-graph semantics
of Aspvall, Plass, and Tarjan (1979). It also proves the two combinatorial lemmas underlying
bounded universal instantiation in quantified 2-SAT:

* `PaperLib.Computability.Complexity.exists_sublist_of_reach`: every reachability path in the
  implication graph of a 2-CNF over variables `< m` is witnessed by at most `2 * m` clauses.
* `PaperLib.Computability.Complexity.satisfiable_append_units`: adding a list of unit clauses `F`
  to a satisfiable 2-CNF `φ₀` preserves satisfiability provided no `p₁, p₂ ∈ F` satisfy
  `p₁ ↝_{φ₀} ¬p₂`.
* `PaperLib.Computability.Complexity.exists_twoCNF_elim`: eliminating one existential block from a
  2-CNF over `Z ⊕ Y` yields an equivalent 2-CNF over `Z` preserving variable occurrences.

## Main results

* `PaperLib.Computability.Complexity.exists_sublist_of_reach`
* `PaperLib.Computability.Complexity.satisfiable_append_units`
* `PaperLib.Computability.Complexity.exists_twoCNF_elim`

## References

* B. Aspvall, M. F. Plass, and R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified boolean formulas*, Information Processing Letters 8 (1979), 121–123.
  DOI: `10.1016/0020-0190(79)90002-4`.
* A. Flögel, M. Karpinski, and H. Kleine Büning, *Subclasses of Quantified 2-SAT*, in:
  *CSL '90: 4th Workshop on Computer Science Logic*, Lecture Notes in Computer Science, vol. 533,
  Springer, 1991, pp. 145–155. DOI: `10.1007/3-540-54487-9_58`.
-/

public section

namespace PaperLib.Computability.Complexity

open Cslib.Logic.PL

/-- Extract a sublist of at most `2 * m` clauses preserving an implication-graph path when all
variable indices in `φ` lie below `m`. -/
theorem exists_sublist_of_reach {φ : CNF ℕ} {m : ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < m) {ℓ₁ ℓ₂ : Literal ℕ}
    (h : Relation.ReflTransGen φ.Implies ℓ₁ ℓ₂) :
    ∃ ψ : CNF ℕ, (∀ c ∈ ψ, c ∈ φ) ∧ ψ.length ≤ 2 * m ∧
      Relation.ReflTransGen ψ.Implies ℓ₁ ℓ₂ := by
  classical
  let IsPath (p : List (Literal ℕ)) : Prop :=
    ∀ (i : ℕ) (hi : i + 1 < p.length), φ.Implies p[i] p[i + 1]
  have hpath : ∃ p : List (Literal ℕ),
      IsPath p ∧ p.head? = some ℓ₁ ∧ p.getLast? = some ℓ₂ := by
    induction h with
    | refl => exact ⟨[ℓ₁], fun _ hi => by simp at hi, rfl, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, hch, hhead, hlast⟩ := ih
      have hne : p ≠ [] := fun hp => by simp [hp] at hhead
      refine ⟨p ++ [c], ?_, ?_, by simp⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hip : i + 1 < p.length
        · simpa [List.getElem_append_left (by omega : i < p.length),
            List.getElem_append_left hip] using hch i hip
        · have hi_eq : i + 1 = p.length := by omega
          have hi_lt : i < p.length := by omega
          have hpi : p[i] = b := by
            rw [List.getLast?_eq_getElem?] at hlast
            have : some p[i] = some b := by
              simpa [show p.length - 1 = i by omega, hi_lt] using hlast
            exact Option.some.inj this
          have hpc : (p ++ [c])[i + 1] = c := by
            rw [List.getElem_append_right (by omega : p.length ≤ i + 1)]
            simp [show i + 1 - p.length = 0 by omega]
          rw [List.getElem_append_left hi_lt, hpi, hpc]
          exact hbc
      · rwa [List.head?_append_of_ne_nil _ hne]
  let P (k : ℕ) : Prop :=
    ∃ p : List (Literal ℕ), p.length = k ∧ IsPath p ∧
      p.head? = some ℓ₁ ∧ p.getLast? = some ℓ₂
  have hex : ∃ k, P k := by
    obtain ⟨p, hch, hh, hl⟩ := hpath
    exact ⟨p.length, p, rfl, hch, hh, hl⟩
  obtain ⟨p, hp_len, hp_ch, hp_head, hp_last⟩ := Nat.find_spec hex
  have hmin : ∀ q : List (Literal ℕ),
      IsPath q → q.head? = some ℓ₁ → q.getLast? = some ℓ₂ → p.length ≤ q.length := by
    intro q hq hh hl
    rw [hp_len]
    exact Nat.find_min' hex ⟨q, rfl, hq, hh, hl⟩
  -- A minimum-length path has no duplicate vertices.
  have hnodup : p.Nodup := by
    by_contra hdup
    rw [List.nodup_iff_injective_get] at hdup
    simp only [Function.Injective, not_forall] at hdup
    obtain ⟨i, j, hij, hne⟩ := hdup
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    let q := p.take (i.1 + 1) ++ p.drop (j.1 + 1)
    have hq_len : q.length < p.length := by
      simp only [q, List.length_append, List.length_take, List.length_drop]
      omega
    have hi_lt : i.1 < p.length := i.isLt
    have hj_lt : j.1 < p.length := j.isLt
    have htake_len : (p.take (i.1 + 1)).length = i.1 + 1 := by
      simp [List.length_take]; omega
    have htake_ne : p.take (i.1 + 1) ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [htake_len] at this; simp at this
    have htake_last : (p.take (i.1 + 1)).getLast? = some (p[i.1]) := by
      rw [List.getLast?_take]
      simp [hi_lt]
    have hq_head : q.head? = some ℓ₁ := by
      rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take]
      simpa using hp_head
    have hq_last : q.getLast? = some ℓ₂ := by
      cases hdrop : p.drop (j.1 + 1) with
      | nil =>
        have hjl : j.1 + 1 = p.length := by
          have := List.drop_eq_nil_iff.mp hdrop
          omega
        have hlast_eq : p.getLast? = some (p[j.1]) := by
          rw [List.getLast?_eq_getElem?]
          simp [show p.length - 1 = j.1 by omega, hj_lt]
        have hpi_eq : p[i.1] = p[j.1] := hij
        simp only [q, hdrop, List.append_nil, htake_last, hpi_eq, ← hlast_eq, hp_last]
      | cons a rest =>
        rw [List.getLast?_append_of_ne_nil _ (by simp [hdrop])]
        have hlast_drop : (p.drop (j.1 + 1)).getLast? = p.getLast? := by
          rw [List.getLast?_drop]
          simp [show ¬ p.length ≤ j.1 + 1 by
            intro hle; rw [List.drop_eq_nil_iff.mpr hle] at hdrop; simp at hdrop]
        exact hlast_drop.trans hp_last
    have hq_ch : IsPath q := by
      intro k hk
      simp only [q, List.length_append, htake_len, List.length_drop] at hk
      by_cases hk1 : k + 1 < i.1 + 1
      · have hk0 : k < (p.take (i.1 + 1)).length := by omega
        have hk1' : k + 1 < (p.take (i.1 + 1)).length := by omega
        simpa [q, List.getElem_append_left hk0, List.getElem_append_left hk1',
          List.getElem_take] using hp_ch k (by omega)
      · by_cases hk2 : k = i.1
        · subst hk2
          have hk0 : i.1 < (p.take (i.1 + 1)).length := by omega
          have hq0 : q[i.1] = p[i.1] := by
            simp [q, List.getElem_append_left hk0, List.getElem_take]
          have hq1 : q[i.1 + 1] = p[j.1 + 1] := by
            rw [List.getElem_append_right (by omega : (p.take (i.1 + 1)).length ≤ i.1 + 1)]
            simp [htake_len, List.getElem_drop]
          have hpi : p[i.1] = p[j.1] := hij
          rw [hq0, hq1, hpi]
          exact hp_ch j.1 (by omega)
        · have hge0 : (p.take (i.1 + 1)).length ≤ k := by omega
          have hge1 : (p.take (i.1 + 1)).length ≤ k + 1 := by omega
          have hq0 : q[k] = p[j.1 + 1 + (k - (i.1 + 1))] := by
            rw [List.getElem_append_right hge0]
            simp [htake_len, List.getElem_drop]
          have hq1 : q[k + 1] = p[j.1 + 1 + (k - (i.1 + 1)) + 1] := by
            rw [List.getElem_append_right hge1]
            simp only [htake_len, List.getElem_drop]
            congr 1; omega
          rw [hq0, hq1]
          exact hp_ch (j.1 + 1 + (k - (i.1 + 1))) (by omega)
    exact absurd (hmin q hq_ch hq_head hq_last) (not_le.mpr hq_len)
  by_cases hlen1 : p.length ≤ 1
  · rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hp_head
    · simp only [List.head?_cons, Option.some.injEq] at hp_head
      simp only [List.getLast?_singleton, Option.some.injEq] at hp_last
      subst hp_head; subst hp_last
      exact ⟨[], fun _ h => absurd h List.not_mem_nil, Nat.zero_le _, .refl⟩
    · simp at hlen1
  · have hmem_phi : ∀ x ∈ p, x.1 < m := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases hlast : idx + 1 < p.length
      · obtain ⟨c, hc, hneg, _, _⟩ := hp_ch idx hlast
        have h1 : (p[idx].negate).1 < m := hvars c hc _ hneg
        simpa [Std.Sat.Literal.negate] using h1
      · obtain ⟨c, hc, _, hmem, _⟩ := hp_ch (idx - 1) (by omega)
        have h1 := hvars c hc _ hmem
        simpa [show idx - 1 + 1 = idx by omega] using h1
    have hplen : p.length ≤ 2 * m := by
      have hcard_half (b : Bool) : (p.toFinset.filter (fun x => x.2 = b)).card ≤ m := by
        have hsub : (p.toFinset.filter (fun x => x.2 = b)).image Prod.fst ⊆ Finset.range m := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          rw [Finset.mem_filter, List.mem_toFinset] at hx
          exact Finset.mem_range.mpr (hmem_phi x hx.1)
        have hinj : Set.InjOn Prod.fst (p.toFinset.filter (fun x => x.2 =
          b) : Set (Literal ℕ)) := by
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          exact Prod.ext hxy (hx.2.trans hy.2.symm)
        calc (p.toFinset.filter (fun x => x.2 = b)).card
            = ((p.toFinset.filter (fun x => x.2 = b)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range m).card := Finset.card_le_card hsub
          _ = m := Finset.card_range m
      have hsplit : p.toFinset.card =
          (p.toFinset.filter (fun x => x.2 = true)).card +
          (p.toFinset.filter (fun x => x.2 = false)).card := by
        have := Finset.card_filter_add_card_filter_not (s := p.toFinset) (p := fun x => x.2 = true)
        simpa [Bool.not_eq_true] using this.symm
      rw [← List.toFinset_card_of_nodup hnodup, hsplit]
      have := hcard_half true
      have := hcard_half false
      omega
    have hedge_list : ∀ (r : List (Literal ℕ)), IsPath r →
        ∀ a b, r.head? = some a → r.getLast? = some b →
        ∃ ψ : CNF ℕ, (∀ c ∈ ψ, c ∈ φ) ∧ ψ.length + 1 ≤ r.length ∧
          Relation.ReflTransGen ψ.Implies a b := by
      intro r
      induction r with
      | nil => intro _ _ _ hh; simp at hh
      | cons u rest ih =>
        cases rest with
        | nil =>
          intro _ a b hh hl
          simp only [List.head?_cons, Option.some.injEq] at hh
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          subst hh; subst hl
          exact ⟨[], fun _ h => absurd h List.not_mem_nil, le_rfl, .refl⟩
        | cons v tail =>
          intro hch a b hh hl
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          obtain ⟨c, hc, hneg, hmem, hall⟩ := hch 0 (by simp)
          have hch' : IsPath (v :: tail) := fun i hi => by
            have hstep := hch (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
            simpa only [List.getElem_cons_succ] using hstep
          have hl' : (v :: tail).getLast? = some b := by simpa using hl
          obtain ⟨ψ, hψφ, hψlen, hψr⟩ := ih hch' v b rfl hl'
          refine ⟨c :: ψ, ?_, by simp only [List.length_cons] at hψlen ⊢; omega, ?_⟩
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · exact hc
            · exact hψφ d hd
          · refine Relation.ReflTransGen.head ⟨c, List.mem_cons_self, hneg, hmem, hall⟩ ?_
            exact Relation.ReflTransGen.mono
              (fun _ _ (he : ψ.Implies _ _) => he.mono fun d hd => List.mem_cons_of_mem c hd)
              _ _ hψr
    obtain ⟨ψ, hψφ, hψlen, hψr⟩ := hedge_list p hp_ch ℓ₁ ℓ₂ hp_head hp_last
    exact ⟨ψ, hψφ, by omega, hψr⟩

/-- **2-CNF unit-addition satisfiability lemma**: if `φ₀` is a satisfiable 2-CNF over `Y` and `F`
is a list of `Y`-literals such that no `p₁, p₂ ∈ F` satisfy `p₁ ↝_{φ₀} ¬p₂`, then adding the
unit clauses `[p]` for `p ∈ F` preserves satisfiability. -/
theorem satisfiable_append_units {V : Type*} {φ₀ : CNF V} {F : List (Literal V)}
    (hw : ∀ c ∈ φ₀, c.length ≤ 2) (hsat : φ₀.Satisfiable)
    (hF : ∀ p₁ ∈ F, ∀ p₂ ∈ F, ¬ Relation.ReflTransGen φ₀.Implies p₁ p₂.negate) :
    (φ₀ ++ F.map fun p => [p]).Satisfiable := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := hsat
  let S : Literal V → Prop := fun m => ∃ p ∈ F, Relation.ReflTransGen φ₀.Implies p m
  have hcons : ∀ m, S m → ¬ S m.negate := by
    rintro m ⟨p₁, hp₁, h₁⟩ ⟨p₂, hp₂, h₂⟩
    exact hF p₁ hp₁ p₂ hp₂ (h₁.trans (by simpa using CNF.reach_negate h₂))
  let σ : V → Bool := fun v => if S (v, true) then true else if S (v, false) then false else σ₀ v
  have hS : ∀ m, S m → σ m.1 = m.2 := by
    rintro ⟨v, b⟩ hm
    cases b
    · have hnt : ¬ S (v, true) := fun ht =>
        hcons (v, false) hm (by simpa [Std.Sat.Literal.negate] using ht)
      simp [σ, hnt, hm]
    · simp [σ, hm]
  refine ⟨σ, (CNF.eval_eq_true_iff σ _).mpr fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc₀ | hcF
  · by_cases htouch : ∃ m ∈ c, S m ∨ S m.negate
    · obtain ⟨m, hm, hSm | hSmn⟩ := htouch
      · exact (Clause.eval_eq_true_iff σ c).mpr ⟨m, hm, hS m hSm⟩
      · have hlen := hw c hc₀
        rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
        · simp at hm
        · simp only [List.mem_singleton] at hm
          subst hm
          have harc : φ₀.Implies m.negate m :=
            ⟨[m], hc₀, by simp, by simp, fun y hy => .inl (by simpa using hy)⟩
          have hnotS : ¬ S m := by
            have h := hcons m.negate hSmn
            simpa [Std.Sat.Literal.negate] using h
          obtain ⟨p, hp, hpa⟩ := hSmn
          exact absurd ⟨p, hp, hpa.tail harc⟩ hnotS
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · have harc : φ₀.Implies m.negate b :=
              ⟨[m, b], hc₀, by simp, by simp, fun y hy => by simpa using hy⟩
            obtain ⟨p, hp, hpa⟩ := hSmn
            exact (Clause.eval_eq_true_iff σ [m, b]).mpr ⟨b, by simp, hS b ⟨p, hp, hpa.tail harc⟩⟩
          · have harc : φ₀.Implies m.negate a :=
              ⟨[a, m], hc₀, by simp, by simp, fun y hy => by simpa [or_comm] using hy⟩
            obtain ⟨p, hp, hpb⟩ := hSmn
            exact (Clause.eval_eq_true_iff σ [a, m]).mpr ⟨a, by simp, hS a ⟨p, hp, hpb.tail harc⟩⟩
        · simp at hlen
    · obtain ⟨m, hm, hmσ⟩ := (Clause.eval_eq_true_iff σ₀ c).mp
        ((CNF.eval_eq_true_iff σ₀ φ₀).mp hσ₀ c hc₀)
      refine (Clause.eval_eq_true_iff σ c).mpr ⟨m, hm, ?_⟩
      obtain ⟨v, b⟩ := m
      have hnt : ¬ S (v, true) ∧ ¬ S (v, false) := by
        have h1 := fun h => htouch ⟨(v, b), hm, h⟩
        cases b
        · exact ⟨fun ht => h1 (.inr (by simpa [Std.Sat.Literal.negate] using ht)),
            fun hf => h1 (.inl hf)⟩
        · exact ⟨fun ht => h1 (.inl ht),
            fun hf => h1 (.inr (by simpa [Std.Sat.Literal.negate] using hf))⟩
      simpa [σ, hnt.1, hnt.2] using hmσ
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcF
    exact (Clause.eval_eq_true_iff σ [p]).mpr ⟨p, List.mem_singleton_self p, hS p ⟨p, hp, .refl⟩⟩

/-- Restrict a 2-CNF over `Z ⊕ Y` by an assignment `z : Z → Bool`, producing a 2-CNF over `Y`. -/
private def restrictZ {Z Y : Type*} (z : Z → Bool) (φ : CNF (Z ⊕ Y)) : CNF Y :=
  φ.filterMap fun c =>
    if c.any fun l => match l.1 with | .inl v => z v == l.2 | .inr _ => false then none
    else some (c.filterMap fun l => match l.1 with | .inl _ => none | .inr v => some (v, l.2))

/-- **Existential 2-CNF projection**: eliminating a block `Y` of existential variables from a 2-CNF
formula over `Z ⊕ Y` yields an equivalent 2-CNF formula over `Z` (with all variable indices in
`Z` preserved). -/
theorem exists_twoCNF_elim {Z Y : Type*} (φ : CNF (Z ⊕ Y)) (hw : ∀ c ∈ φ, c.length ≤ 2) :
    ∃ ψ : CNF Z, (∀ c ∈ ψ, c.length ≤ 2) ∧
      (∀ c ∈ ψ, ∀ l ∈ c, ∃ c' ∈ φ, (Sum.inl l.1, l.2) ∈ c') ∧
      ∀ z : Z → Bool, (∃ y : Y → Bool, φ.eval (Sum.elim z y) = true) ↔ ψ.eval z = true := by
  classical
  let zLits (c : Clause (Z ⊕ Y)) : Clause Z :=
    c.filterMap fun l => match l.1 with | .inl v => some (v, l.2) | .inr _ => none
  let yLits (c : Clause (Z ⊕ Y)) : Clause Y :=
    c.filterMap fun l => match l.1 with | .inl _ => none | .inr v => some (v, l.2)
  have hlen_split (c : Clause (Z ⊕ Y)) : (zLits c).length + (yLits c).length = c.length := by
    induction c with
    | nil => simp [zLits, yLits]
    | cons l t ih =>
      rcases l with ⟨v | v, b⟩ <;> simp only [zLits, yLits, List.filterMap_cons,
        List.length_cons] at ih ⊢ <;> omega
  let φ₀ : CNF Y := φ.filterMap fun c => if (zLits c).isEmpty then some (yLits c) else none
  let φ₁ : List (Literal Z × Literal Y) := φ.filterMap fun c =>
    match zLits c, yLits c with
    | [a], [p] => some (a, p)
    | _, _ => none
  let φ₂ : CNF Z := φ.filterMap fun c => if (yLits c).isEmpty then some (zLits c) else none
  have hw₀ : ∀ c ∈ φ₀, c.length ≤ 2 := by
    intro c hc
    obtain ⟨c', hc', h⟩ := List.mem_filterMap.mp hc
    split_ifs at h with hz
    cases h
    have := hlen_split c'; have := hw c' hc'; omega
  have hφ₂_sub : ∀ c ∈ φ₂, ∀ l ∈ c, ∃ c' ∈ φ, (Sum.inl l.1, l.2) ∈ c' := by
    intro c hc l hl
    obtain ⟨c', hc', h⟩ := List.mem_filterMap.mp hc
    split_ifs at h with hy
    cases h
    obtain ⟨m, hm, hm'⟩ := List.mem_filterMap.mp hl
    rcases m with ⟨v | v, b⟩
    · simp only [Option.some.injEq] at hm'; cases hm'; exact ⟨c', hc', hm⟩
    · cases hm'
  have hφ₁_sub : ∀ a p, (a, p) ∈ φ₁ → ∃ c' ∈ φ, (Sum.inl a.1, a.2) ∈ c' := by
    intro a p hap
    obtain ⟨c', hc', h⟩ := List.mem_filterMap.mp hap
    split at h
    · rename_i heq _
      cases h
      have ha : a ∈ zLits c' := by simp [heq]
      obtain ⟨m, hm, hm'⟩ := List.mem_filterMap.mp ha
      rcases m with ⟨v | v, b⟩
      · simp only [Option.some.injEq] at hm'; cases hm'; exact ⟨c', hc', hm⟩
      · cases hm'
    · cases h
  let pairClauses : CNF Z :=
    φ₁.flatMap fun ap₁ => φ₁.filterMap fun ap₂ =>
      if Relation.ReflTransGen φ₀.Implies ap₁.2 ap₂.2.negate then some [ap₁.1, ap₂.1] else none
  let ψ : CNF Z := (if φ₀.Satisfiable then [] else [[]]) ++ φ₂ ++ pairClauses
  refine ⟨ψ, ?_, ?_, fun z => ?_⟩
  · intro c hc
    simp only [ψ, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · split_ifs at hc
      · cases hc
      · simp only [List.mem_singleton] at hc; subst hc; simp
    · obtain ⟨c', hc', h⟩ := List.mem_filterMap.mp hc
      split_ifs at h
      cases h
      have := hlen_split c'; have := hw c' hc'; omega
    · obtain ⟨ap₁, _, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨ap₂, _, h⟩ := List.mem_filterMap.mp hc
      split_ifs at h; cases h; simp
  · intro c hc l hl
    simp only [ψ, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · split_ifs at hc
      · cases hc
      · simp only [List.mem_singleton] at hc; subst hc; cases hl
    · exact hφ₂_sub c hc l hl
    · obtain ⟨ap₁, hap₁, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨ap₂, hap₂, h⟩ := List.mem_filterMap.mp hc
      split_ifs at h; cases h
      simp only [List.mem_cons] at hl
      rcases hl with rfl | rfl | hl
      · exact hφ₁_sub ap₁.1 ap₁.2 hap₁
      · exact hφ₁_sub ap₂.1 ap₂.2 hap₂
      · cases hl
  · have hEval (y : Y → Bool) :
        φ.eval (Sum.elim z y) = true ↔ (restrictZ z φ).eval y = true := by
      simp only [CNF.eval_eq_true_iff, restrictZ, List.mem_filterMap, forall_exists_index, and_imp]
      constructor
      · intro h c' c hc hcf
        split_ifs at hcf with hzt
        cases hcf
        obtain ⟨m, hm, hmval⟩ := (Clause.eval_eq_true_iff _ c).mp (h c hc)
        rcases m with ⟨v | v, b⟩
        · exact absurd (List.any_eq_true.mpr ⟨(Sum.inl v, b), hm, by simpa using hmval⟩) hzt
        · exact (Clause.eval_eq_true_iff _ _).mpr
            ⟨(v, b), List.mem_filterMap.mpr ⟨(Sum.inr v, b), hm, rfl⟩, hmval⟩
      · intro h c hc
        by_cases hzt : c.any (fun l => match l.1 with | .inl v => z v == l.2 | .inr _ => false)
        · obtain ⟨m, hm, hmval⟩ := List.any_eq_true.mp hzt
          rcases m with ⟨v | v, b⟩
          · exact (Clause.eval_eq_true_iff _ c).mpr ⟨(Sum.inl v, b), hm, by simpa using hmval⟩
          · simp at hmval
        · obtain ⟨m, hm, hmval⟩ := (Clause.eval_eq_true_iff _ _).mp (h _ c hc (by
            simp [hzt]; rfl))
          obtain ⟨m', hm', hm'eq⟩ := List.mem_filterMap.mp hm
          rcases m' with ⟨v | v, b⟩
          · cases hm'eq
          · simp only [Option.some.injEq] at hm'eq; subst hm'eq
            exact (Clause.eval_eq_true_iff _ c).mpr ⟨(Sum.inr v, b), hm', hmval⟩
    have hsat_iff : (∃ y : Y → Bool, φ.eval (Sum.elim z y) = true) ↔
        (restrictZ z φ).Satisfiable := by
      simp only [CNF.Satisfiable, hEval]
    rw [hsat_iff]
    let F : List (Literal Y) :=
      φ₁.filterMap fun ap => if z ap.1.1 == ap.1.2 then none else some ap.2
    constructor
    · rintro ⟨y, hy⟩
      refine (CNF.eval_eq_true_iff z ψ).mpr fun c hc => ?_
      simp only [ψ, List.mem_append] at hc
      have hy0 : φ₀.eval y = true := by
        refine (CNF.eval_eq_true_iff y φ₀).mpr fun c₀ hc₀ => ?_
        obtain ⟨c', hc', h⟩ := List.mem_filterMap.mp hc₀
        split_ifs at h with hz
        cases h
        have hno : ¬ c'.any (fun l => match l.1 with | .inl v => z v == l.2 | .inr _ => false) := by
          intro hya
          obtain ⟨m, hm, hmval⟩ := List.any_eq_true.mp hya
          rcases m with ⟨v | v, b⟩
          · have hmemz : (v, b) ∈ zLits c' := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
            rw [List.isEmpty_iff.mp hz] at hmemz; cases hmemz
          · simp at hmval
        exact (CNF.eval_eq_true_iff y _).mp hy (yLits c')
          (List.mem_filterMap.mpr ⟨c', hc', by simp [hno, yLits]⟩)
      rcases hc with (hc | hc) | hc
      · split_ifs at hc with h0
        · cases hc
        · exact absurd ⟨y, hy0⟩ h0
      · obtain ⟨c', hc', h⟩ := List.mem_filterMap.mp hc
        split_ifs at h with hy_emp
        cases h
        by_contra hzf
        have hno : ¬ c'.any (fun l => match l.1 with | .inl v => z v == l.2 | .inr _ => false) := by
          intro hya
          obtain ⟨m, hm, hmval⟩ := List.any_eq_true.mp hya
          rcases m with ⟨v | v, b⟩
          · exact hzf ((Clause.eval_eq_true_iff z _).mpr
              ⟨(v, b), List.mem_filterMap.mpr ⟨_, hm, rfl⟩, by simpa using hmval⟩)
          · simp at hmval
        have hnil : [] ∈ restrictZ z φ :=
          List.mem_filterMap.mpr ⟨c', hc', by
            change (if _ then none else some (yLits c')) = some []
            simp [hno, List.isEmpty_iff.mp hy_emp]⟩
        simpa [Clause.eval] using (CNF.eval_eq_true_iff y _).mp hy [] hnil
      · obtain ⟨ap₁, hap₁, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨ap₂, hap₂, h⟩ := List.mem_filterMap.mp hc
        split_ifs at h with hreach
        cases h
        by_contra hzf
        have hza : ∀ ap ∈ [ap₁, ap₂], ¬ (z ap.1.1 = ap.1.2) := by
          intro ap hap hz1
          have hmem : ap.1 ∈ [ap₁.1, ap₂.1] := by
            simp only [List.mem_cons] at hap ⊢
            rcases hap with rfl | rfl | hap
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · cases hap
          exact hzf ((Clause.eval_eq_true_iff z _).mpr ⟨ap.1, hmem, hz1⟩)
        have hunit (ap : Literal Z × Literal Y) (hap : ap ∈ φ₁) (hzap : ¬ z ap.1.1 = ap.1.2) :
            y ap.2.1 = ap.2.2 := by
          obtain ⟨c', hc', h'⟩ := List.mem_filterMap.mp hap
          have hcz : zLits c' = [ap.1] ∧ yLits c' = [ap.2] := by
            split at h'
            · rename_i hz1 hy1; cases h'; exact ⟨hz1, hy1⟩
            · cases h'
          have hno : ¬ c'.any (fun l => match l.1 with | .inl v => z v == l.2 | .inr _ => false)
            := by
            intro hya
            obtain ⟨m, hm, hmval⟩ := List.any_eq_true.mp hya
            rcases m with ⟨v | v, b⟩
            · have hm' : (v, b) ∈ zLits c' := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
              rw [hcz.1, List.mem_singleton] at hm'
              have hv : v = ap.1.1 := congrArg Prod.fst hm'
              have hb : b = ap.1.2 := congrArg Prod.snd hm'
              exact hzap (by rw [← hv, ← hb]; simpa using hmval)
            · simp at hmval
          have hmem_r : [ap.2] ∈ restrictZ z φ :=
            List.mem_filterMap.mpr ⟨c', hc', by simp [hno, ← hcz.2, yLits]⟩
          simpa [Clause.eval] using (CNF.eval_eq_true_iff y _).mp hy [ap.2] hmem_r
        have hy1 := hunit ap₁ hap₁ (hza ap₁ (by simp))
        have hy2 := hunit ap₂ hap₂ (hza ap₂ (by simp))
        have hneg := CNF.eval_of_reach hy0 hreach hy1
        exact (holds_negate y ap₂.2).mp hneg hy2
    · intro hz
      have hsat₀ : φ₀.Satisfiable := by
        by_contra hns
        have hnil : [] ∈ ψ := by simp [ψ, hns]
        simpa [Clause.eval] using (CNF.eval_eq_true_iff z ψ).mp hz [] hnil
      have hF : ∀ p₁ ∈ F, ∀ p₂ ∈ F, ¬ Relation.ReflTransGen φ₀.Implies p₁ p₂.negate := by
        intro p₁ hp₁ p₂ hp₂ hreach
        obtain ⟨ap₁, hap₁, h₁⟩ := List.mem_filterMap.mp hp₁
        obtain ⟨ap₂, hap₂, h₂⟩ := List.mem_filterMap.mp hp₂
        split_ifs at h₁ with hz₁; cases h₁
        split_ifs at h₂ with hz₂; cases h₂
        have hmem_pair : [ap₁.1, ap₂.1] ∈ pairClauses :=
          List.mem_flatMap.mpr ⟨ap₁, hap₁,
            List.mem_filterMap.mpr ⟨ap₂, hap₂, by simp [hreach]⟩⟩
        have hmem_ψ : [ap₁.1, ap₂.1] ∈ ψ := by simp [ψ, hmem_pair]
        obtain ⟨m, hm, hmval⟩ :=
          (Clause.eval_eq_true_iff z _).mp ((CNF.eval_eq_true_iff z ψ).mp hz _ hmem_ψ)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact hz₁ (by simpa using hmval)
        · exact hz₂ (by simpa using hmval)
      obtain ⟨y, hy⟩ := satisfiable_append_units hw₀ hsat₀ hF
      refine ⟨y, (CNF.eval_eq_true_iff y _).mpr fun c' hc' => ?_⟩
      obtain ⟨c, hc, hrc⟩ := List.mem_filterMap.mp hc'
      split_ifs at hrc with hzt
      cases hrc
      have hlen := hlen_split c
      have hcw := hw c hc
      rcases hz_eq : zLits c with _ | ⟨a, _ | ⟨b, t⟩⟩
      · have hmem₀ : yLits c ∈ φ₀ :=
          List.mem_filterMap.mpr ⟨c, hc, by simp [hz_eq]⟩
        exact (CNF.eval_eq_true_iff y _).mp hy _ (List.mem_append_left _ hmem₀)
      · rcases hy_eq : yLits c with _ | ⟨p, _ | ⟨q, t'⟩⟩
        · have hmem₂ : [a] ∈ φ₂ :=
            List.mem_filterMap.mpr ⟨c, hc, by simp [hy_eq, hz_eq]⟩
          have hev := (CNF.eval_eq_true_iff z ψ).mp hz [a] (by simp [ψ, hmem₂])
          have hza : z a.1 = a.2 := by simpa [Clause.eval] using hev
          have ha_mem : a ∈ zLits c := by simp [hz_eq]
          obtain ⟨m, hm, hm'⟩ := List.mem_filterMap.mp ha_mem
          rcases m with ⟨v | v, pol⟩
          · simp only [Option.some.injEq] at hm'; cases hm'
            exact absurd (List.any_eq_true.mpr ⟨(Sum.inl v, pol), hm, by simpa using hza⟩) hzt
          · cases hm'
        · have hap : (a, p) ∈ φ₁ :=
            List.mem_filterMap.mpr ⟨c, hc, by simp [hz_eq, hy_eq]⟩
          have hza : ¬ (z a.1 == a.2) = true := by
            intro hza
            have ha_mem : a ∈ zLits c := by simp [hz_eq]
            obtain ⟨m, hm, hm'⟩ := List.mem_filterMap.mp ha_mem
            rcases m with ⟨v | v, pol⟩
            · simp only [Option.some.injEq] at hm'; cases hm'
              exact hzt (List.any_eq_true.mpr ⟨(Sum.inl v, pol), hm, hza⟩)
            · cases hm'
          have hpF : p ∈ F := List.mem_filterMap.mpr ⟨(a, p), hap, by simp [hza]⟩
          have hmem_F : [p] ∈ φ₀ ++ F.map (fun p => [p]) :=
            List.mem_append_right _ (List.mem_map.mpr ⟨p, hpF, rfl⟩)
          change Clause.eval y (yLits c) = true
          rw [hy_eq]
          exact (CNF.eval_eq_true_iff y _).mp hy [p] hmem_F
        · rw [hz_eq, hy_eq] at hlen; simp at hlen; omega
      · have hy_nil : yLits c = [] := by
          rw [hz_eq] at hlen; simp only [List.length_cons] at hlen
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hmem₂ : (a :: b :: t) ∈ φ₂ :=
          List.mem_filterMap.mpr ⟨c, hc, by simp [hy_nil, hz_eq]⟩
        have hev := (CNF.eval_eq_true_iff z ψ).mp hz (a :: b :: t) (by
          simp only [ψ, List.mem_append]; exact Or.inl (Or.inr hmem₂))
        obtain ⟨m, hm, hmval⟩ := (Clause.eval_eq_true_iff z _).mp hev
        have hm_z : m ∈ zLits c := by rwa [hz_eq]
        obtain ⟨m', hm', hmeq⟩ := List.mem_filterMap.mp hm_z
        rcases m' with ⟨v | v, pol⟩
        · simp only [Option.some.injEq] at hmeq; cases hmeq
          exact absurd (List.any_eq_true.mpr ⟨(Sum.inl v, pol), hm', by simpa using hmval⟩) hzt
        · cases hmeq

/-! ### Non-vacuity witness -/

private example :
    let φ : CNF (Unit ⊕ Unit) :=
      [[(.inl (), false), (.inr (), true)], [(.inr (), false)]]
    ∃ ψ : CNF Unit, ∀ z : Unit → Bool,
      (∃ y : Unit → Bool, φ.eval (Sum.elim z y) = true) ↔ ψ.eval z = true :=
  let ⟨ψ, _, _, h⟩ := exists_twoCNF_elim
    [[(.inl (), false), (.inr (), true)], [(.inr (), false)]]
    (by decide)
  ⟨ψ, h⟩

end PaperLib.Computability.Complexity
