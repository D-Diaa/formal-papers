module

public import PaperLib.GroupTheory.SmallCancellation.FreeGroupMetric
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Rips' Explicit $C'(\lambda)$ Small-Cancellation Relator Construction

This module formalizes Eliyahu Rips' explicit small-cancellation relator construction (Rips 1982,
*Bull. London Math. Soc.* 14(1), 45–47; Bridson–Haefliger III.$\Gamma$.5.18) under standard Lean
axioms:

Given any finite alphabet `α` (`[Fintype α]`, `[DecidableEq α]`), any finite relator list
`R : List (FreeGroup α)` representing a finitely presented group
`Q = PresentedGroup (R.toFinset : Set (FreeGroup α))`, and any metric small-cancellation parameter
`λ ∈ (0, 1]`, we construct an explicit finite list `FreeGroup.ripsRelatorList α R lam` of
cyclically reduced words over the enlarged alphabet `α ⊕ Fin 2` such that:

1. `FreeGroup.ripsSingleRun`, `FreeGroup.ripsRunList`, `FreeGroup.ripsPrefixWord`,
   `FreeGroup.ripsRelatorWordList`, `FreeGroup.ripsRelatorList`: explicit cyclically reduced
   Rips relator words over the enlarged alphabet `α ⊕ Fin 2`.
2. `FreeGroup.not_isProperPower_mem_ripsRelatorList`: every relator is non-identity, cyclically
   reduced, and not a proper power.
3. `FreeGroup.isMetricSmallCancellation_ripsRelatorList`: for every `0 < lam` and `lam ≤ 1`,
   `ripsRelatorList α R lam` unconditionally satisfies `FreeGroup.IsMetricSmallCancellation lam`
   (disjoint cyclic symmetrized closures and piece lengths strictly less than
   `lam * min(|u|, |w|)`).

The canonical short exact sequence $1 \to N \to \Gamma \to Q \to 1$ and the $2$-generated normal
kernel theorem are formalized in `PaperLib.GroupTheory.GeometricHyperbolic.HyperbolicDehnRips`.

## Main declarations

- `FreeGroup.ripsSingleRun`, `FreeGroup.ripsRunList`, `FreeGroup.ripsBlockCount`,
  `FreeGroup.ripsMaxPrefixLen`, `FreeGroup.ripsPrefixWord`, `FreeGroup.ripsRelatorStart`,
  `FreeGroup.ripsRelatorWordList`, `FreeGroup.ripsRelatorList`
- `FreeGroup.isCyclicallyReduced_mem_ripsRelatorList`,
  `FreeGroup.not_isProperPower_mem_ripsRelatorList`,
  `FreeGroup.isMetricSmallCancellation_ripsRelatorList`
-/

@[expose] public section

namespace FreeGroup

section RipsConstruction

/-- Single Rips run block `(Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true)` of length
`t + 1`. -/
def ripsSingleRun (α : Type*) (t : ℕ) : List ((α ⊕ Fin 2) × Bool) :=
  (Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true)

/-- Definitional unfolding of `FreeGroup.ripsSingleRun`. -/
theorem ripsSingleRun_def (α : Type*) (t : ℕ) :
    ripsSingleRun α t = (Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true) := rfl

/-- Alternating positive word `b₀ b₁^{s + 1} b₀ b₁^{s + 2} ⋯ b₀ b₁^{s + m}` in
`List ((α ⊕ Fin 2) × Bool)` built from `m` strictly increasing runs of `(Sum.inr 1, true)`
separated by singletons `(Sum.inr 0, true)`. -/
def ripsRunList (α : Type*) (s : ℕ) : ℕ → List ((α ⊕ Fin 2) × Bool)
  | 0 => []
  | m + 1 => ripsRunList α s m ++ ripsSingleRun α (s + m + 1)

/-- Definitional unfolding of `FreeGroup.ripsRunList` at `0`. -/
@[simp, grind =]
theorem ripsRunList_zero (α : Type*) (s : ℕ) : ripsRunList α s 0 = [] := rfl

/-- Definitional unfolding of `FreeGroup.ripsRunList` at `m + 1`. -/
@[simp, grind =]
theorem ripsRunList_succ (α : Type*) (s m : ℕ) :
    ripsRunList α s (m + 1) = ripsRunList α s m ++ ripsSingleRun α (s + m + 1) := rfl

/-- Every letter in `ripsRunList α s m` has positive sign `true` and right-summand generator
`Sum.inr j` (`j : Fin 2`). -/
theorem mem_ripsRunList_snd_and_isRight {α : Type*} {s m : ℕ} {x : (α ⊕ Fin 2) × Bool}
    (hx : x ∈ ripsRunList α s m) :
    x.2 = true ∧ ∃ j : Fin 2, x.1 = Sum.inr j := by
  induction m with
  | zero => simp at hx
  | succ m ih =>
    rw [ripsRunList_succ, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih hx
    · simp only [ripsSingleRun, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩
      · exact ⟨rfl, 0, rfl⟩
      · exact ⟨rfl, 1, rfl⟩

/-- `ripsRunList α s m` is freely reduced (`FreeGroup.IsReduced`). -/
theorem isReduced_ripsRunList (α : Type*) (s m : ℕ) :
    IsReduced (ripsRunList α s m) := by
  rw [FreeGroup.IsReduced]
  refine List.isChain_iff_getElem.mpr fun i hi _ ↦ ?_
  have hi1 : i < (ripsRunList α s m).length := Nat.lt_of_succ_lt hi
  have h1 := (mem_ripsRunList_snd_and_isRight (List.getElem_mem hi1)).1
  have h2 := (mem_ripsRunList_snd_and_isRight (List.getElem_mem hi)).1
  simp [h1, h2]

/-- Exact length lower bound `m * (s + 2) ≤ (ripsRunList α s m).length`. -/
theorem length_ripsRunList_ge (α : Type*) (s m : ℕ) :
    m * (s + 2) ≤ (ripsRunList α s m).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ripsRunList_succ, List.length_append, ripsSingleRun, List.length_cons,
      List.length_replicate, Nat.succ_mul]
    omega

/-- Upper bound `(ripsRunList α s m).length ≤ m * (s + m + 1)`. -/
theorem length_ripsRunList_le (α : Type*) (s m : ℕ) :
    (ripsRunList α s m).length ≤ m * (s + m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ripsRunList_succ, List.length_append, ripsSingleRun, List.length_cons,
      List.length_replicate]
    have h1 : m * (s + m + 1) + (s + m + 1 + 1) ≤ (m + 1) * (s + (m + 1) + 1) := by
      have hle : m * (s + m + 1) ≤ m * (s + (m + 1) + 1) :=
        Nat.mul_le_mul_left m (by omega)
      rw [Nat.succ_mul]
      omega
    omega

/-- When `1 ≤ m`, `ripsRunList α s m` starts with `(Sum.inr 0, true)` and ends with
`(Sum.inr 1, true)`. -/
theorem head_and_getLast_ripsRunList (α : Type*) (s : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (ripsRunList α s m).head? = some (Sum.inr 0, true) ∧
      (ripsRunList α s m).getLast? = some (Sum.inr 1, true) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k]
  induction k with
  | zero =>
    simp only [Nat.zero_add, ripsRunList_succ, ripsRunList_zero, List.nil_append, ripsSingleRun,
      List.head?_cons, true_and]
    have hrep : List.replicate (s + 1) ((Sum.inr 1 : α ⊕ Fin 2), true) =
        List.replicate s (Sum.inr 1, true) ++ [(Sum.inr 1, true)] := by
      rw [← List.replicate_succ']
    rw [hrep, ← List.cons_append, List.getLast?_concat]
  | succ k ih =>
    obtain ⟨hhead, _⟩ := ih (by omega)
    have hne : ripsRunList α s (k + 1) ≠ [] := by
      intro hnil; rw [hnil] at hhead; simp at hhead
    rw [ripsRunList_succ]
    refine ⟨by rw [List.head?_append_of_ne_nil _ hne]; exact hhead, ?_⟩
    simp only [ripsSingleRun]
    have hrep : List.replicate (s + (k + 1) + 1) ((Sum.inr 1 : α ⊕ Fin 2), true) =
        List.replicate (s + (k + 1)) (Sum.inr 1, true) ++ [(Sum.inr 1, true)] := by
      rw [← List.replicate_succ']
    rw [hrep, ← List.cons_append, ← List.append_assoc, List.getLast?_concat]

/-- Key run-uniqueness lemma: any occurrence of `(Sum.inr 0, true) :: replicate t (Sum.inr 1, true)
++ [(Sum.inr 0, true)]` in `ripsRunList α s m ++ [(Sum.inr 0, true)]` must be one of the `m`
canonical blocks `j < m` with `t = s + j + 1` starting at offset `(ripsRunList α s j).length`. -/
private lemma eq_of_bordered_run_in_ripsRunList_snoc {α : Type*} {s m t p : ℕ}
    (hp : p + (t + 2) ≤ (ripsRunList α s m ++ [(Sum.inr 0, true)]).length)
    (hsub : ((ripsRunList α s m ++ [(Sum.inr 0, true)]).drop p).take (t + 2) =
      (Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)]) :
    ∃ j < m, t = s + j + 1 ∧ p = (ripsRunList α s j).length := by
  induction m generalizing p with
  | zero =>
    rw [ripsRunList_zero, List.nil_append, List.length_singleton] at hp
    omega
  | succ m ih =>
    let L_m := ripsRunList α s m
    let B_m := ripsSingleRun α (s + m + 1)
    have hfull : ripsRunList α s (m + 1) ++ [(Sum.inr 0, true)] =
        L_m ++ (B_m ++ [(Sum.inr 0, true)]) := by
      rw [ripsRunList_succ, List.append_assoc]
    have hB_len : B_m.length = s + m + 2 := by simp [B_m, ripsSingleRun]
    rcases lt_trichotomy p L_m.length with hlt | rfl | hgt
    · have hpref : L_m ++ [(Sum.inr 0, true)] <+: L_m ++ (B_m ++ [(Sum.inr 0, true)]) := by
        refine ⟨List.replicate (s + m + 1) (Sum.inr 1, true) ++ [(Sum.inr 0, true)], ?_⟩
        dsimp only [B_m, ripsSingleRun]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hp_fit : p + (t + 2) ≤ (L_m ++ [(Sum.inr 0, true)]).length := by
        by_contra hnot_fit
        push Not at hnot_fit
        rw [List.length_append, List.length_singleton] at hnot_fit
        let idx : ℕ := L_m.length - p
        have hidx_pos : 1 ≤ idx := by omega
        have hidx_le : idx ≤ t := by omega
        let slice := ((ripsRunList α s (m + 1) ++ [(Sum.inr 0, true)]).drop p).take (t + 2)
        have hsl1 : idx < slice.length := by
          dsimp only [slice]; rw [List.length_take, List.length_drop]; omega
        have hsl2 : idx < ((((Sum.inr 0 : α ⊕ Fin 2), true) ::
            List.replicate t (Sum.inr 1, true)) ++ [(Sum.inr 0, true)]).length := by simp; omega
        have helem1 : slice[idx]'hsl1 = (Sum.inr 0, true) := by
          dsimp only [slice]
          rw [List.getElem_take, List.getElem_drop]
          have hp_idx : p + idx = L_m.length := by omega
          simp only [hp_idx, hfull]
          rw [List.getElem_append_right le_rfl]
          simp [B_m, ripsSingleRun]
        have helem2 : (((Sum.inr 0 : α ⊕ Fin 2), true) ::
            List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)])[idx]'hsl2 =
            (Sum.inr 1, true) := by
          have h1 : (((Sum.inr 0 : α ⊕ Fin 2), true) ::
              List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)])[idx]'hsl2 =
              ((Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true))[idx]'(by simp; omega) :=
            List.getElem_append_left (by simp; omega)
          rw [h1]
          rcases Nat.exists_eq_add_of_le hidx_pos with ⟨idx', hidx'⟩
          have hget : (((Sum.inr 0 : α ⊕ Fin 2), true) ::
              List.replicate t (Sum.inr 1, true))[idx]'(by simp; omega) =
              (List.replicate t ((Sum.inr 1 : α ⊕ Fin 2), true))[idx']'(by simp; omega) := by
            have heq_list : (((Sum.inr 0 : α ⊕ Fin 2), true) ::
                List.replicate t (Sum.inr 1, true))[idx]'(by simp; omega) =
                (((Sum.inr 0 : α ⊕ Fin 2), true) ::
                  List.replicate t (Sum.inr 1, true))[idx' + 1]'(by simp; omega) := by
              congr 1
              omega
            rw [heq_list, List.getElem_cons_succ]
          rw [hget, List.getElem_replicate]
        have heq_elem : slice[idx]'hsl1 =
            (((Sum.inr 0 : α ⊕ Fin 2), true) ::
              List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)])[idx]'hsl2 := by
          simp [slice, hsub]
        rw [helem1, helem2] at heq_elem
        simp at heq_elem
      have hsub_m : ((L_m ++ [(Sum.inr 0, true)]).drop p).take (t + 2) =
          (Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)] := by
        rcases hpref with ⟨rest, hrest⟩
        rw [hfull, ← hrest] at hsub
        have hdrop : ((L_m ++ [(Sum.inr 0, true)] ++ rest).drop p).take (t + 2) =
            ((L_m ++ [(Sum.inr 0, true)]).drop p).take (t + 2) := by
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        rwa [← hdrop]
      obtain ⟨j, hj, ht_eq, hp_eq⟩ := ih hp_fit hsub_m
      exact ⟨j, Nat.lt_succ_of_lt hj, ht_eq, hp_eq⟩
    · rw [hfull, List.drop_left] at hsub
      rw [hfull, List.length_append, List.length_append, hB_len, List.length_singleton] at hp
      have ht_le : t ≤ s + m + 1 := by omega
      have ht_eq : t = s + m + 1 := by
        by_contra hne
        have hlt_t : t < s + m + 1 := by omega
        let slice := (B_m ++ [(Sum.inr 0, true)]).take (t + 2)
        have hsl1 : t + 1 < slice.length := by
          dsimp only [slice]; rw [List.length_take, List.length_append, hB_len]; simp; omega
        have hsl2 : t + 1 < ((((Sum.inr 0 : α ⊕ Fin 2), true) ::
            List.replicate t (Sum.inr 1, true)) ++ [(Sum.inr 0, true)]).length := by simp
        have helem1 : slice[t + 1]'hsl1 = (Sum.inr 1, true) := by
          dsimp only [slice]
          rw [List.getElem_take, List.getElem_append_left (by rw [hB_len]; omega)]
          simp [B_m, ripsSingleRun]
        have helem2 : (((Sum.inr 0 : α ⊕ Fin 2), true) ::
            List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)])[t + 1]'hsl2 =
            (Sum.inr 0, true) := by
          have h1 : (((Sum.inr 0 : α ⊕ Fin 2), true) ::
              List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)])[t + 1]'hsl2 =
              ([(Sum.inr 0, true)] : List ((α ⊕ Fin 2) × Bool))[t + 1 -
                (((Sum.inr 0 : α ⊕ Fin 2), true) ::
                  List.replicate t (Sum.inr 1, true)).length]'(by simp) :=
            List.getElem_append_right (by simp)
          rw [h1]; simp
        have heq_elem : slice[t + 1]'hsl1 =
            (((Sum.inr 0 : α ⊕ Fin 2), true) ::
              List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)])[t + 1]'hsl2 := by
          simp [slice, hsub]
        rw [helem1, helem2] at heq_elem
        simp at heq_elem
      exact ⟨m, Nat.lt_succ_self m, ht_eq, rfl⟩
    · exfalso
      let q := p - L_m.length
      have hq_pos : 1 ≤ q := by omega
      rw [hfull, List.length_append, List.length_append, hB_len, List.length_singleton] at hp
      have hq_lt : q ≤ s + m + 1 := by omega
      have hdrop_eq : (ripsRunList α s (m + 1) ++ [(Sum.inr 0, true)]).drop p =
          (B_m ++ [(Sum.inr 0, true)]).drop q := by
        rw [hfull, show p = L_m.length + q by omega, ← List.drop_drop, List.drop_left]
      let slice := ((B_m ++ [(Sum.inr 0, true)]).drop q).take (t + 2)
      have hsl1 : 0 < slice.length := by
        dsimp only [slice]
        rw [List.length_take, List.length_drop, List.length_append, hB_len]; simp; omega
      have hsl2 : 0 < ((((Sum.inr 0 : α ⊕ Fin 2), true) :: List.replicate t (Sum.inr 1, true)) ++
          [(Sum.inr 0, true)]).length := by simp
      have helem1 : slice[0]'hsl1 = (Sum.inr 1, true) := by
        dsimp only [slice]
        rw [List.getElem_take, List.getElem_drop]
        have hlen_lt : q + 0 < B_m.length := by rw [hB_len]; omega
        rw [List.getElem_append_left hlen_lt]
        rcases Nat.exists_eq_add_of_le hq_pos with ⟨q', hq'⟩
        have hget : B_m[q + 0]'hlen_lt = B_m[q' + 1]'(by rw [hB_len]; omega) := by
          congr 1; omega
        rw [hget]
        simp [B_m, ripsSingleRun]
      rw [hdrop_eq] at hsub
      have helem2 : (((Sum.inr 0 : α ⊕ Fin 2), true) ::
          List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)])[0]'hsl2 =
          (Sum.inr 0, true) := rfl
      have heq_elem : slice[0]'hsl1 =
          (((Sum.inr 0 : α ⊕ Fin 2), true) ::
            List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)])[0]'hsl2 := by
        simp [slice, hsub]
      rw [helem1, helem2] at heq_elem
      simp at heq_elem

/-- Natural-number block count `m` chosen from `lam : ℝ` so that `12 / lam` is exceeded by
`m` and `m ≥ 8`. Explicitly: `m = max 8 (Nat.ceil (12 / lam) + 8)`. -/
noncomputable def ripsBlockCount (lam : ℝ) : ℕ :=
  max 8 (Nat.ceil (12 / lam) + 8)

/-- Maximum length of the prefix lists attached to the Rips conjugation and original relators. -/
def ripsMaxPrefixLen {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) : ℕ :=
  max 3 (R.foldr (fun r acc ↦ max r.toWord.length acc) 0)

/-- Canonical prefix word list indexed by `i : Fin (Fintype.card α * 4 + R.length)`. -/
noncomputable def ripsPrefixWord {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α))
    (i : Fin (Fintype.card α * 4 + R.length)) : List ((α ⊕ Fin 2) × Bool) :=
  if h : i.1 < Fintype.card α * 4 then
    let q := i.1 / 4
    let rem := i.1 % 4
    let a : α := (Fintype.equivFin α).symm ⟨q, Nat.div_lt_of_lt_mul (by omega)⟩
    let eps : Bool := rem / 2 = 0
    let d : Fin 2 := ⟨rem % 2, Nat.mod_lt _ (by decide)⟩
    [(Sum.inl a, eps), (Sum.inr d, true), (Sum.inl a, !eps)]
  else
    let j : Fin R.length := ⟨i.1 - Fintype.card α * 4, by omega⟩
    (R[j.1]).toWord.map fun (a, s) ↦ (Sum.inl a, s)

/-- Prefix word formula when `i.1 < Fintype.card α * 4`. -/
theorem ripsPrefixWord_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) {i : Fin (Fintype.card α * 4 + R.length)}
    (hi : i.1 < Fintype.card α * 4) :
    ripsPrefixWord R i =
      [(Sum.inl ((Fintype.equivFin α).symm ⟨i.1 / 4, Nat.div_lt_of_lt_mul (by omega)⟩),
          decide (i.1 % 4 / 2 = 0)),
        (Sum.inr ⟨i.1 % 4 % 2, Nat.mod_lt _ (by decide)⟩, true),
        (Sum.inl ((Fintype.equivFin α).symm ⟨i.1 / 4, Nat.div_lt_of_lt_mul (by omega)⟩),
          !decide (i.1 % 4 / 2 = 0))] :=
  dite_eq_left hi

/-- Prefix word formula when `¬ i.1 < Fintype.card α * 4`. -/
theorem ripsPrefixWord_of_not_lt {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) {i : Fin (Fintype.card α * 4 + R.length)}
    (hi : ¬ i.1 < Fintype.card α * 4) :
    ripsPrefixWord R i =
      (R[i.1 - Fintype.card α * 4]'(by omega)).toWord.map fun (a, s) ↦ (Sum.inl a, s) :=
  dite_eq_right hi

/-- Every word `ripsPrefixWord R i` is freely reduced. -/
theorem isReduced_ripsPrefixWord {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (i : Fin (Fintype.card α * 4 + R.length)) :
    IsReduced (ripsPrefixWord R i) := by
  dsimp only [ripsPrefixWord]
  split_ifs with h
  · simp only [IsReduced, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨by simp, by simp⟩
  · have hred : IsReduced (R[i.1 - Fintype.card α * 4]'(by omega)).toWord := isReduced_toWord
    rw [FreeGroup.IsReduced] at hred ⊢
    refine List.isChain_iff_getElem.mpr fun k hk hfst ↦ ?_
    rw [List.length_map] at hk
    rw [List.getElem_map, List.getElem_map] at hfst ⊢
    simp only [Sum.inl.injEq] at hfst
    have hprev := List.isChain_iff_getElem.mp hred k hk hfst
    simp only [hprev]

/-- Length of `ripsPrefixWord R i` is bounded by `ripsMaxPrefixLen R`. -/
theorem length_ripsPrefixWord_le {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (i : Fin (Fintype.card α * 4 + R.length)) :
    (ripsPrefixWord R i).length ≤ ripsMaxPrefixLen R := by
  dsimp only [ripsPrefixWord, ripsMaxPrefixLen]
  split_ifs with h
  · simp
  · rw [List.length_map]
    have hfold : ∀ (L : List (FreeGroup α)) (x : FreeGroup α),
        x ∈ L → x.toWord.length ≤ L.foldr (fun r acc ↦ max r.toWord.length acc) 0 := by
      intro L x hx
      induction L with
      | nil => simp at hx
      | cons hd tl ih =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact (ih hx').trans (le_max_right _ _)
    exact (hfold R _ (List.getElem_mem (by omega))).trans (le_max_right _ _)

/-- Starting run offset `s_i` for the `i`-th Rips relator. -/
noncomputable def ripsRelatorStart (α : Type*) [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) (i : ℕ) : ℕ :=
  ripsMaxPrefixLen R + 2 + i * ripsBlockCount lam

/-- The `i`-th Rips relator word list over `(α ⊕ Fin 2) × Bool`. -/
noncomputable def ripsRelatorWordList {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) : List ((α ⊕ Fin 2) × Bool) :=
  ripsPrefixWord R i ++
    ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam)

private lemma isReduced_append_of_head_last {β : Type*}
    {l₁ l₂ : List (β × Bool)} (h₁ : IsReduced l₁) (h₂ : IsReduced l₂)
    (hjoin : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, x.1 = y.1 → x.2 = y.2) :
    IsReduced (l₁ ++ l₂) := by
  rw [FreeGroup.IsReduced] at h₁ h₂ ⊢
  refine List.isChain_iff_getElem.mpr fun i hi ↦ ?_
  rw [List.length_append] at hi
  by_cases hi1 : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
    exact List.isChain_iff_getElem.mp h₁ i hi1
  · by_cases hi0 : i < l₁.length
    · have hil : i + 1 = l₁.length := by omega
      rw [List.getElem_append_left hi0, List.getElem_append_right (by omega)]
      have hx : l₁[i]'hi0 ∈ l₁.getLast? := by
        rw [List.getLast?_eq_getElem?]
        have hlt : i = l₁.length - 1 := by omega
        simp [hlt]
      have hy : l₂[i + 1 - l₁.length]'(by omega) ∈ l₂.head? := by
        rw [List.head?_eq_getElem?]
        have h0_pos : i + 1 - l₁.length = 0 := by omega
        have hlt0 : 0 < l₂.length := by omega
        rw [List.getElem?_eq_getElem hlt0]
        simp [h0_pos]
      exact hjoin _ hx _ hy
    · have hi2 : i - l₁.length + 1 < l₂.length := by omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hchain := List.isChain_iff_getElem.mp h₂ (i - l₁.length) hi2
      have hlen_lt : i + 1 - l₁.length < l₂.length := by omega
      have heq_idx : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      have hget : l₂[i + 1 - l₁.length]'hlen_lt = l₂[(i - l₁.length) + 1]'hi2 := by
        congr 1
      rw [hget]
      exact hchain

/-- Every `ripsRelatorWordList R lam i` is cyclically reduced. -/
theorem isCyclicallyReduced_ripsRelatorWordList {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) :
    IsCyclicallyReduced (ripsRelatorWordList R lam i) := by
  have hm : 1 ≤ ripsBlockCount lam := by dsimp [ripsBlockCount]; omega
  obtain ⟨hrun_head, hrun_last⟩ :=
    head_and_getLast_ripsRunList α (ripsRelatorStart α R lam i.1) hm
  have hrun_red := isReduced_ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam)
  have hp_red := isReduced_ripsPrefixWord R i
  have hp_mem_ne : ∀ x ∈ ripsPrefixWord R i, ∀ j : Fin 2, x.1 = Sum.inr j → x.2 = true := by
    intro x hx j hj
    dsimp only [ripsPrefixWord] at hx
    split_ifs at hx with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · simp at hj
      · rfl
      · simp at hj
    · simp only [List.mem_map, Prod.exists] at hx
      rcases hx with ⟨a, s, _, rfl⟩
      simp at hj
  have hred : IsReduced (ripsRelatorWordList R lam i) := by
    rw [ripsRelatorWordList]
    refine isReduced_append_of_head_last hp_red hrun_red ?_
    intro x hx y hy hfst
    rw [hrun_head, Option.mem_some_iff] at hy
    subst hy
    exact (hp_mem_ne x (List.mem_of_getLast? hx) 0 hfst).symm ▸ rfl
  rw [isCyclicallyReduced_iff]
  refine ⟨hred, fun x hx y hy hfst ↦ ?_⟩
  rw [ripsRelatorWordList] at hx hy
  have hrun_ne : ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam) ≠ [] := by
    intro hnil; rw [hnil] at hrun_head; simp at hrun_head
  rw [List.getLast?_append_of_ne_nil _ hrun_ne, hrun_last, Option.mem_some_iff] at hx
  subst hx
  cases hp_eq : ripsPrefixWord R i with
  | nil =>
    rw [hp_eq, List.nil_append, hrun_head, Option.mem_some_iff] at hy
    subst hy
    simp at hfst
  | cons hd tl =>
    rw [hp_eq, List.cons_append, List.head?_cons, Option.mem_some_iff] at hy
    subst hy
    have hhd_mem : hd ∈ ripsPrefixWord R i := by rw [hp_eq]; exact List.mem_cons_self
    exact (hp_mem_ne hd hhd_mem 1 hfst.symm).symm

/-- Rips' explicit finite relator list over `α ⊕ Fin 2` for `(R, λ)`. -/
noncomputable def ripsRelatorList (α : Type*) [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) : List (FreeGroup (α ⊕ Fin 2)) :=
  (List.finRange (Fintype.card α * 4 + R.length)).map fun i ↦
    FreeGroup.mk (ripsRelatorWordList R lam i)

/-- Membership characterization for `FreeGroup.ripsRelatorList`. -/
@[simp, grind =]
theorem mem_ripsRelatorList_iff {α : Type*} [Fintype α] [DecidableEq α]
    {R : List (FreeGroup α)} {lam : ℝ} {w : FreeGroup (α ⊕ Fin 2)} :
    w ∈ ripsRelatorList α R lam ↔
      ∃ i : Fin (Fintype.card α * 4 + R.length),
        FreeGroup.mk (ripsRelatorWordList R lam i) = w := by
  rw [ripsRelatorList, List.mem_map]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, List.mem_finRange i, hi⟩⟩

/-- Every `w ∈ ripsRelatorList α R lam` has `w.toWord = ripsRelatorWordList R lam i` for its
index `i`, and therefore is cyclically reduced. -/
theorem toWord_mk_ripsRelatorWordList {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) :
    (FreeGroup.mk (ripsRelatorWordList R lam i)).toWord = ripsRelatorWordList R lam i := by
  rw [toWord_mk, (isCyclicallyReduced_ripsRelatorWordList R lam i).isReduced.reduce_eq]

/-- Every element in `ripsRelatorList α R lam` is cyclically reduced. -/
theorem isCyclicallyReduced_mem_ripsRelatorList {α : Type*} [Fintype α] [DecidableEq α]
    {R : List (FreeGroup α)} {lam : ℝ} {w : FreeGroup (α ⊕ Fin 2)}
    (hw : w ∈ ripsRelatorList α R lam) :
    IsCyclicallyReduced w.toWord := by
  simp only [ripsRelatorList, List.mem_map, List.mem_finRange, true_and] at hw
  obtain ⟨i, rfl⟩ := hw
  rw [toWord_mk_ripsRelatorWordList]
  exact isCyclicallyReduced_ripsRelatorWordList R lam i

/-- Lower bound on the word length of `ripsRelatorWordList R lam i`. -/
theorem length_ripsRelatorWordList_ge {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) :
    ripsBlockCount lam * (ripsRelatorStart α R lam i.1 + 2) ≤
      (ripsRelatorWordList R lam i).length := by
  rw [ripsRelatorWordList, List.length_append]
  exact Nat.le_trans (length_ripsRunList_ge α _ _) (Nat.le_add_left _ _)

/-- Upper bound on the word length of `ripsRelatorWordList R lam i` in terms of `s_i` and `m`. -/
theorem length_ripsRelatorWordList_le {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) :
    (ripsRelatorWordList R lam i).length ≤
      ripsMaxPrefixLen R + ripsBlockCount lam * (ripsRelatorStart α R lam i.1 +
        ripsBlockCount lam + 1) := by
  rw [ripsRelatorWordList, List.length_append]
  exact Nat.add_le_add (length_ripsPrefixWord_le R i) (length_ripsRunList_le α _ _)

/-- Lower bound `4 * (ripsMaxPrefixLen R + 2) ≤ w.toWord.length`. -/
theorem length_ripsRelatorWordList_ge_four_mul {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) :
    4 * (ripsMaxPrefixLen R + 2) ≤ (FreeGroup.mk (ripsRelatorWordList R lam i)).toWord.length := by
  rw [toWord_mk_ripsRelatorWordList]
  have hm : 4 ≤ ripsBlockCount lam := by dsimp [ripsBlockCount]; omega
  have hge := length_ripsRelatorWordList_ge R lam i
  have hs : ripsMaxPrefixLen R + 2 ≤ ripsRelatorStart α R lam i.1 := by
    dsimp [ripsRelatorStart]; omega
  have hmul : 4 * (ripsMaxPrefixLen R + 2) ≤
      ripsBlockCount lam * (ripsRelatorStart α R lam i.1 + 2) :=
    Nat.mul_le_mul hm (by omega)
  omega

/-- Any bordered `(Sum.inr 1, true)` run of length `t ≥ 2` inside `ripsRelatorWordList R lam i
++ [(Sum.inr 0, true)]` must be one of the canonical run blocks `k < ripsBlockCount lam` with
`t = ripsRelatorStart α R lam i.1 + k + 1`. -/
private lemma eq_of_bordered_run_in_ripsRelator {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) {t p : ℕ}
    (hp : p + (t + 2) ≤ (ripsRelatorWordList R lam i ++ [(Sum.inr 0, true)]).length)
    (hsub : ((ripsRelatorWordList R lam i ++ [(Sum.inr 0, true)]).drop p).take (t + 2) =
      (Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)])
    (ht : 2 ≤ t) :
    ∃ k < ripsBlockCount lam, t = ripsRelatorStart α R lam i.1 + k + 1 ∧
      p = (ripsPrefixWord R i).length +
        (ripsRunList α (ripsRelatorStart α R lam i.1) k).length := by
  rw [ripsRelatorWordList, List.append_assoc] at hp hsub
  let pref := ripsPrefixWord R i
  by_cases hp_le : pref.length ≤ p
  · have hdrop : (pref ++ (ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam) ++
        [(Sum.inr 0, true)])).drop p =
        (ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam) ++
          [(Sum.inr 0, true)]).drop (p - pref.length) := by
      rw [List.drop_append, List.drop_eq_nil_of_le hp_le, List.nil_append]
    rw [hdrop] at hsub
    rw [List.length_append] at hp
    have hp_rem : p - pref.length + (t + 2) ≤
        (ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam) ++
          [(Sum.inr 0, true)]).length := by
      change pref.length ≤ p at hp_le
      change p + (t + 2) ≤ pref.length +
        (ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam) ++
          [(Sum.inr 0, true)]).length at hp
      omega
    obtain ⟨k, hk, ht_eq, hp_sub⟩ := eq_of_bordered_run_in_ripsRunList_snoc hp_rem hsub
    refine ⟨k, hk, ht_eq, ?_⟩
    change pref.length ≤ p at hp_le
    change p - pref.length = (ripsRunList α (ripsRelatorStart α R lam i.1) k).length at hp_sub
    change p = pref.length + (ripsRunList α (ripsRelatorStart α R lam i.1) k).length
    omega
  · exfalso
    have hlt_p : p < pref.length := by omega
    have hlen_full : p + (t + 2) ≤ (pref ++ (ripsRunList α (ripsRelatorStart α R lam i.1)
        (ripsBlockCount lam) ++ [(Sum.inr 0, true)])).length := by
      simpa [pref] using hp
    have hslice_0 : (pref ++ (ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam) ++
        [(Sum.inr 0, true)]))[p]'(by omega) = (Sum.inr 0, true) := by
      have htake := congrArg (fun l ↦ l[0]?) hsub
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero] at htake
      have hmem : p < (pref ++ (ripsRunList α (ripsRelatorStart α R lam i.1)
          (ripsBlockCount lam) ++ [(Sum.inr 0, true)])).length := by omega
      rw [List.getElem?_eq_getElem hmem] at htake
      simpa using htake
    rw [List.getElem_append_left hlt_p] at hslice_0
    have hslice_1 : (pref ++ (ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam) ++
        [(Sum.inr 0, true)]))[p + 1]'(by omega) = (Sum.inr 1, true) := by
      have htake := congrArg (fun l ↦ l[1]?) hsub
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at htake
      have hmem : p + 1 < (pref ++ (ripsRunList α (ripsRelatorStart α R lam i.1)
          (ripsBlockCount lam) ++ [(Sum.inr 0, true)])).length := by omega
      rw [List.getElem?_eq_getElem hmem] at htake
      have h1 : (((Sum.inr 0 : (α ⊕ Fin 2)), true) ::
          List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)])[1]? =
          some (Sum.inr 1, true) := by
        rcases Nat.exists_eq_add_of_le ht with ⟨t', rfl⟩
        simp
      rw [h1, Option.some.injEq] at htake
      exact htake
    dsimp only [pref, ripsPrefixWord] at hlt_p hslice_0 hslice_1
    split_ifs at hlt_p hslice_0 hslice_1 with hi
    · simp only [List.length_cons, List.length_nil] at hlt_p
      have hp1 : p = 1 := by
        rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
        · simp at hslice_0
        · rfl
        · simp at hslice_0
      subst hp1
      rw [List.getElem_append_left (by simp)] at hslice_1
      simp at hslice_1
    · rw [List.getElem_map] at hslice_0
      simp at hslice_0

private lemma ripsPrefixWord_head_and_last_not_inr {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (i : Fin (Fintype.card α * 4 + R.length)) :
    (∀ x ∈ (ripsPrefixWord R i).head?, ∃ a : α, ∃ b : Bool, x = (Sum.inl a, b)) ∧
    (∀ x ∈ (ripsPrefixWord R i).getLast?, ∃ a : α, ∃ b : Bool, x = (Sum.inl a, b)) := by
  dsimp only [ripsPrefixWord]
  split_ifs with hi
  · constructor
    · intro x hx
      simp only [List.head?_cons, Option.mem_some_iff] at hx
      subst hx; exact ⟨_, _, rfl⟩
    · intro x hx
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at hx
      subst hx; exact ⟨_, _, rfl⟩
  · constructor
    · intro x hx
      have hx' := List.mem_of_head? hx
      simp only [List.mem_map, Prod.exists] at hx'
      rcases hx' with ⟨a, b, _, rfl⟩; exact ⟨a, b, rfl⟩
    · intro x hx
      have hx' := List.mem_of_getLast? hx
      simp only [List.mem_map, Prod.exists] at hx'
      rcases hx' with ⟨a, b, _, rfl⟩; exact ⟨a, b, rfl⟩

private lemma eq_of_bordered_run_in_double_ripsRelator {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) {t p : ℕ}
    (ht : 2 ≤ t)
    (hp : p + (t + 2) ≤ (ripsRelatorWordList R lam i ++ ripsRelatorWordList R lam i).length)
    (hsub : ((ripsRelatorWordList R lam i ++ ripsRelatorWordList R lam i).drop p).take (t + 2) =
      (Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)]) :
    ∃ k < ripsBlockCount lam, t = ripsRelatorStart α R lam i.1 + k + 1 ∧
      p % (ripsRelatorWordList R lam i).length =
        (ripsPrefixWord R i).length + (ripsRunList α (ripsRelatorStart α R lam i.1) k).length := by
  let w := ripsRelatorWordList R lam i
  let pref := ripsPrefixWord R i
  let run := ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam)
  have hw_def : w = pref ++ run := rfl
  have hm : 1 ≤ ripsBlockCount lam := by dsimp [ripsBlockCount]; omega
  obtain ⟨hrun_head, _⟩ := head_and_getLast_ripsRunList α (ripsRelatorStart α R lam i.1) hm
  have hrun_ne : run ≠ [] := by
    intro h; dsimp only [run] at h; rw [h] at hrun_head; simp at hrun_head
  by_cases hp_ge : w.length ≤ p
  · have hdrop : (w ++ w).drop p = w.drop (p - w.length) := by
      rw [List.drop_append, List.drop_eq_nil_of_le hp_ge, List.nil_append]
    rw [hdrop] at hsub
    have hp_w : p - w.length + (t + 2) ≤ w.length := by
      change p + (t + 2) ≤ (w ++ w).length at hp; rw [List.length_append] at hp; omega
    have hp' : p - w.length + (t + 2) ≤ (w ++ [(Sum.inr 0, true)]).length := by
      rw [List.length_append]; omega
    have hsub' : ((w ++ [(Sum.inr 0, true)]).drop (p - w.length)).take (t + 2) =
        (Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)] := by
      have htake_w : (w.drop (p - w.length)).take (t + 2) =
          ((w ++ [(Sum.inr 0, true)]).drop (p - w.length)).take (t + 2) := by
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      rw [← htake_w, hsub]
    obtain ⟨k, hk, ht_eq, hq_eq⟩ := eq_of_bordered_run_in_ripsRelator R lam i hp' hsub' ht
    refine ⟨k, hk, ht_eq, ?_⟩
    have hp_lt2 : p < w.length + w.length := by
      change p + (t + 2) ≤ (w ++ w).length at hp; rw [List.length_append] at hp; omega
    have hmod : p % w.length = p - w.length := by
      have hq : p = w.length + (p - w.length) := by omega
      conv_lhs => rw [hq]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; exact hq_eq
  · by_cases hp_in : p + (t + 2) ≤ w.length
    · have hdrop_take : ((w ++ w).drop p).take (t + 2) = (w.drop p).take (t + 2) := by
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      have htake' : ((w ++ [(Sum.inr 0, true)]).drop p).take (t + 2) = (w.drop p).take (t + 2) := by
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      have hsub' : ((w ++ [(Sum.inr 0, true)]).drop p).take (t + 2) =
          (Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)] := by
        rwa [htake', ← hdrop_take]
      have hp' : p + (t + 2) ≤ (w ++ [(Sum.inr 0, true)]).length := by
        rw [List.length_append]; omega
      obtain ⟨k, hk, ht_eq, hq_eq⟩ := eq_of_bordered_run_in_ripsRelator R lam i hp' hsub' ht
      refine ⟨k, hk, ht_eq, ?_⟩
      change p % w.length = _; rw [Nat.mod_eq_of_lt (by omega)]; exact hq_eq
    · have h0_pos : 0 < w.length := by
        rw [hw_def, List.length_append]
        exact Nat.add_pos_right _ (List.length_pos_of_ne_nil hrun_ne)
      have hseam_ge : p + (t + 1) ≤ w.length := by
        by_contra hlt_seam
        push Not at hlt_seam
        have hpos_idx : 1 ≤ w.length - p := by omega
        have hlt_idx : w.length - p ≤ t := by omega
        have h1 : (w ++ w)[w.length]'(by rw [List.length_append]; omega) = (Sum.inr 1, true) := by
          have htake := congrArg (fun l ↦ l[w.length - p]?) hsub
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at htake
          have hidx_eq : p + (w.length - p) = w.length := by omega
          have hww_lt' : w.length < (ripsRelatorWordList R lam i ++
              ripsRelatorWordList R lam i).length := by
            change w.length < (w ++ w).length; rw [List.length_append]; omega
          rw [hidx_eq, List.getElem?_eq_getElem hww_lt'] at htake
          have hrep : ((((Sum.inr 0 : α ⊕ Fin 2), true) :: List.replicate t (Sum.inr 1, true)) ++
              [(Sum.inr 0, true)])[w.length - p]? = some (Sum.inr 1, true) := by
            rw [List.getElem?_eq_getElem (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            rcases Nat.exists_eq_add_of_le hpos_idx with ⟨j, hj⟩
            have heq_l : (((Sum.inr 0 : α ⊕ Fin 2), true) ::
                List.replicate t (Sum.inr 1, true))[w.length - p]'(by simp; omega) =
                (((Sum.inr 0 : α ⊕ Fin 2), true) ::
                  List.replicate t (Sum.inr 1, true))[j + 1]'(by simp; omega) := by
              congr 1; omega
            rw [heq_l, List.getElem_cons_succ, List.getElem_replicate]
          rw [hrep, Option.some.injEq] at htake
          exact htake
        have h1' : w[0]'h0_pos = (Sum.inr 1, true) := by
          have hlen_app : (w ++ w)[w.length]'(by rw [List.length_append]; omega) =
              w[w.length - w.length]'(by omega) := List.getElem_append_right le_rfl
          have hget0 : w[w.length - w.length]'(by omega) = w[0]'h0_pos := by congr 1; omega
          rw [← h1, hlen_app, hget0]
        have hw0 : w[0]'h0_pos ∈ w.head? := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0_pos]; rfl
        rw [h1', hw_def] at hw0
        cases hpref : pref with
        | nil =>
          rw [hpref, List.nil_append, hrun_head, Option.mem_some_iff] at hw0; simp at hw0
        | cons hd tl =>
          rw [hpref, List.cons_append, List.head?_cons, Option.mem_some_iff] at hw0
          obtain ⟨a, b, hab⟩ := (ripsPrefixWord_head_and_last_not_inr R i).1 hd
            (by rw [show ripsPrefixWord R i = pref from rfl, hpref]; simp)
          rw [hw0] at hab; simp at hab
      have hw_eq_pt : w.length = p + (t + 1) := by omega
      have hww_lt : w.length < (w ++ w).length := by rw [List.length_append]; omega
      have hw0_eq : w[0]'h0_pos = (Sum.inr 0, true) := by
        have htake := congrArg (fun l ↦ l[t + 1]?) hsub
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← hw_eq_pt,
          List.getElem?_eq_getElem hww_lt] at htake
        have hget0 : (w ++ w)[w.length]'hww_lt = w[0]'h0_pos := by
          rw [List.getElem_append_right le_rfl]; congr 1; omega
        rw [hget0] at htake
        have hrep : ((((Sum.inr 0 : α ⊕ Fin 2), true) :: List.replicate t (Sum.inr 1, true)) ++
            [(Sum.inr 0, true)])[t + 1]? = some (Sum.inr 0, true) := by
          rw [List.getElem?_eq_getElem (by simp), List.getElem_append_right (by simp)]; simp
        rw [hrep, Option.some.injEq] at htake; exact htake
      have htake_snoc : ((w ++ [(Sum.inr 0, true)]).drop p).take (t + 2) =
          ((w ++ w).drop p).take (t + 2) := by
        rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
        have hlen_drop : (w.drop p).length = t + 1 := by rw [List.length_drop]; omega
        rw [List.take_append, List.take_append, hlen_drop,
          List.take_of_length_le (by omega), show t + 2 - (t + 1) = 1 by omega]
        have h1_w : w.take 1 = [(Sum.inr 0, true)] := by
          cases hw_list : w with
          | nil => exfalso; rw [hw_list] at hw_eq_pt; simp at hw_eq_pt
          | cons hd tl =>
            simp only [List.take_succ_cons, List.take_zero]
            have h0 : w[0]'h0_pos = hd := by simp [hw_list]
            rw [← h0, hw0_eq]
        rw [h1_w, List.take_succ_cons, List.take_zero]
      have hp' : p + (t + 2) ≤ (w ++ [(Sum.inr 0, true)]).length := by
        rw [List.length_append, List.length_singleton]; omega
      obtain ⟨k, hk, ht_eq, hq_eq⟩ :=
        eq_of_bordered_run_in_ripsRelator R lam i hp' (htake_snoc.trans hsub) ht
      refine ⟨k, hk, ht_eq, ?_⟩
      change p % w.length = _; rw [Nat.mod_eq_of_lt (by omega)]; exact hq_eq

private lemma exists_bordered_interval_of_nat_intervals
    {N M L d : ℕ} (hM : 4 * M ≤ L) (hd : d + L ≤ N)
    {K : ℕ} (hK : 0 < K) (a b : Fin K → ℕ)
    (hb0 : b ⟨0, hK⟩ < 4 * M)
    (hstep : ∀ r : ℕ, (hr1 : r + 1 < K) → b ⟨r + 1, hr1⟩ - a ⟨r, by omega⟩ < 4 * M)
    (hlast : N - a ⟨K - 1, by omega⟩ < 4 * M) :
    ∃ r : Fin K, d ≤ a r ∧ b r ≤ d + L := by
  by_cases hall : ∃ r : Fin K, d ≤ a r
  · have hex : ∃ r : ℕ, ∃ hr : r < K, d ≤ a ⟨r, hr⟩ := by
      rcases hall with ⟨r, hr⟩; exact ⟨r.1, r.2, hr⟩
    classical
    let rmin := Nat.find hex
    obtain ⟨hrmin, hd_le⟩ := Nat.find_spec hex
    refine ⟨⟨rmin, hrmin⟩, hd_le, ?_⟩
    rcases Nat.eq_zero_or_pos rmin with hr0 | hrpos
    · have h0 : (⟨rmin, hrmin⟩ : Fin K) = ⟨0, hK⟩ := Fin.ext hr0
      rw [h0]; exact le_trans hb0.le (by omega)
    · have hprev_not : ¬ ∃ hr : rmin - 1 < K, d ≤ a ⟨rmin - 1, hr⟩ :=
        Nat.find_min hex (by omega)
      have hrprev_lt : rmin - 1 < K := by omega
      have hprev_lt : a ⟨rmin - 1, hrprev_lt⟩ < d := by
        by_contra hle; exact hprev_not ⟨hrprev_lt, by omega⟩
      have hgap := hstep (rmin - 1) (by omega)
      have heq_r : (⟨(rmin - 1) + 1, by omega⟩ : Fin K) = ⟨rmin, hrmin⟩ :=
        Fin.ext (Nat.sub_add_cancel hrpos)
      rw [heq_r] at hgap
      have hsub1 : b ⟨rmin, hrmin⟩ < a ⟨rmin - 1, hrprev_lt⟩ + 4 * M := by omega
      exact le_trans hsub1.le (Nat.add_le_add hprev_lt.le hM)
  · exfalso; push Not at hall
    have hlt_last := hall ⟨K - 1, by omega⟩; omega

private lemma length_ripsRunList_mono (α : Type*) (s : ℕ) :
    ∀ {a b : ℕ}, a ≤ b → (ripsRunList α s a).length ≤ (ripsRunList α s b).length
  | a, 0, h => by have h0 : a = 0 := Nat.le_zero.mp h; rw [h0]
  | a, b + 1, h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · rw [ripsRunList_succ, List.length_append]
      exact Nat.le_trans (length_ripsRunList_mono α s (by omega)) (Nat.le_add_right _ _)

private lemma take_drop_ripsRunList_eq (α : Type*) (s : ℕ) :
    ∀ {m k0 : ℕ}, k0 + 1 < m →
      ((ripsRunList α s m).drop (ripsRunList α s k0).length).take (s + k0 + 3) =
        (Sum.inr 0, true) :: List.replicate (s + k0 + 1) (Sum.inr 1, true) ++
          [(Sum.inr 0, true)]
  | 0, k0, hk => by omega
  | m + 1, k0, hk => by
    by_cases hlt : k0 + 1 < m
    · have hle_k0m : (ripsRunList α s k0).length ≤ (ripsRunList α s m).length :=
        length_ripsRunList_mono α s (by omega)
      have hlen_sub : s + k0 + 3 ≤
          ((ripsRunList α s m).drop (ripsRunList α s k0).length).length := by
        rw [List.length_drop]
        have h1 : (ripsRunList α s (k0 + 2)).length ≤ (ripsRunList α s m).length :=
          length_ripsRunList_mono α s (by omega)
        have h2 : (ripsRunList α s (k0 + 2)).length =
            (ripsRunList α s k0).length + (s + k0 + 2) + (s + k0 + 3) := by
          rw [ripsRunList_succ, ripsRunList_succ, List.length_append, List.length_append]
          simp [ripsSingleRun]; omega
        omega
      rw [ripsRunList_succ, List.drop_append_of_le_length hle_k0m,
        List.take_append_of_le_length hlen_sub]
      exact take_drop_ripsRunList_eq α s hlt
    · have heq : k0 + 1 = m := by omega
      subst heq
      rw [ripsRunList_succ, ripsRunList_succ, List.append_assoc, List.drop_left]
      have hB : ripsSingleRun α (s + k0 + 1) =
          (Sum.inr 0, true) :: List.replicate (s + k0 + 1) (Sum.inr 1, true) := rfl
      have hhead : (ripsSingleRun α (s + (k0 + 1) + 1)).take 1 = [(Sum.inr 0, true)] := rfl
      rw [List.take_append, hB]
      have hlen : (((Sum.inr 0 : α ⊕ Fin 2), true) ::
          List.replicate (s + k0 + 1) (Sum.inr 1, true)).length = s + k0 + 2 := by simp
      have htake_l : (((Sum.inr 0 : α ⊕ Fin 2), true) ::
          List.replicate (s + k0 + 1) (Sum.inr 1, true)).take (s + k0 + 3) =
          ((Sum.inr 0, true) :: List.replicate (s + k0 + 1) (Sum.inr 1, true)) :=
        List.take_of_length_le (by simp)
      rw [htake_l, hlen, show s + k0 + 3 - (s + k0 + 2) = 1 by omega, hhead, List.cons_append]

private lemma exists_bordered_run_of_length_ge_four_mul {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) {d L : ℕ}
    (hL : 4 * (ripsRelatorStart α R lam i.1 + ripsBlockCount lam) ≤ L)
    (hd : d + L ≤ (ripsRelatorWordList R lam i ++ ripsRelatorWordList R lam i).length) :
    ∃ k < ripsBlockCount lam - 1, ∃ q,
      q + (ripsRelatorStart α R lam i.1 + k + 3) ≤ L ∧
      ((((ripsRelatorWordList R lam i ++ ripsRelatorWordList R lam i).drop d).take L).drop q).take
          (ripsRelatorStart α R lam i.1 + k + 3) =
        (Sum.inr 0, true) ::
          List.replicate (ripsRelatorStart α R lam i.1 + k + 1) (Sum.inr 1, true) ++
            [(Sum.inr 0, true)] := by
  let w := ripsRelatorWordList R lam i
  let pref := ripsPrefixWord R i
  let s := ripsRelatorStart α R lam i.1
  let m := ripsBlockCount lam
  have hm4 : 4 ≤ m := by dsimp [m, ripsBlockCount]; omega
  have hpref_le : pref.length ≤ s - 2 := by
    have h1 := length_ripsPrefixWord_le R i
    change pref.length ≤ ripsMaxPrefixLen R at h1
    have h2 : ripsMaxPrefixLen R + 2 ≤ s := by dsimp [s, ripsRelatorStart]; omega
    omega
  have hs_pos : 5 ≤ s := by
    have h1 : 3 ≤ ripsMaxPrefixLen R := by dsimp [ripsMaxPrefixLen]; omega
    dsimp [s, ripsRelatorStart]; omega
  let K : ℕ := 2 * (m - 1)
  have hK : 0 < K := by omega
  let a : Fin K → ℕ := fun r ↦
    if r.1 < m - 1 then pref.length + (ripsRunList α s r.1).length
    else w.length + pref.length + (ripsRunList α s (r.1 - (m - 1))).length
  let b : Fin K → ℕ := fun r ↦
    let k := if r.1 < m - 1 then r.1 else r.1 - (m - 1)
    a r + (s + k + 3)
  have hrun_succ : ∀ k, (ripsRunList α s (k + 1)).length =
      (ripsRunList α s k).length + (s + k + 2) := fun k ↦ by
    rw [ripsRunList_succ, List.length_append, ripsSingleRun, List.length_cons,
      List.length_replicate]
  have hrun_last : (ripsRunList α s m).length =
      (ripsRunList α s (m - 1)).length + (s + (m - 1) + 2) := by
    have hm1 : (m - 1) + 1 = m := by omega
    conv_lhs => rw [← hm1]; exact hrun_succ (m - 1)
  have hrun_penult : (ripsRunList α s (m - 1)).length =
      (ripsRunList α s (m - 2)).length + (s + (m - 2) + 2) := by
    have hm2 : (m - 2) + 1 = m - 1 := by omega
    conv_lhs => rw [← hm2]; exact hrun_succ (m - 2)
  have hw_len : w.length = pref.length + (ripsRunList α s m).length := by
    rw [show w = pref ++ ripsRunList α s m from rfl, List.length_append]
  have hb0 : b ⟨0, hK⟩ < 4 * (s + m) := by
    have hz : (0 : ℕ) < m - 1 := by omega
    dsimp only [b, a]
    simp only [hz, ↓reduceIte, ripsRunList_zero, List.length_nil, add_zero]
    omega
  have hstep : ∀ r : ℕ, (hr1 : r + 1 < K) → b ⟨r + 1, hr1⟩ - a ⟨r, by omega⟩ < 4 * (s + m) := by
    intro r hr1
    by_cases hrm : r + 1 < m - 1
    · have hr_lt : r < m - 1 := by omega
      dsimp only [b, a]; simp only [hrm, hr_lt, ↓reduceIte]; rw [hrun_succ r]; omega
    · by_cases hmid : r + 1 = m - 1
      · have hr_lt : r < m - 1 := by omega
        have hr_eq : r = m - 2 := by omega
        have hnot : ¬ r + 1 < m - 1 := hrm
        dsimp only [b, a]; simp only [hr_lt, hnot, ↓reduceIte]
        have hsub0 : r + 1 - (m - 1) = 0 := by omega
        rw [hsub0, ripsRunList_zero, List.length_nil, add_zero, hw_len, hrun_last,
          hrun_penult, hr_eq]
        omega
      · have hnot1 : ¬ r + 1 < m - 1 := hrm
        have hnot2 : ¬ r < m - 1 := by omega
        dsimp only [b, a]; simp only [hnot1, hnot2, ↓reduceIte]
        have hsub1 : r + 1 - (m - 1) = (r - (m - 1)) + 1 := by omega
        rw [hsub1, hrun_succ (r - (m - 1))]; omega
  have hlast : (w ++ w).length - a ⟨K - 1, by omega⟩ < 4 * (s + m) := by
    have hnot : ¬ K - 1 < m - 1 := by omega
    dsimp only [b, a]
    simp only [hnot, ↓reduceIte]
    have hsub_last : K - 1 - (m - 1) = m - 2 := by omega
    rw [hsub_last, List.length_append, hw_len, hrun_last, hrun_penult]
    omega
  obtain ⟨r, hdr, hbr⟩ := exists_bordered_interval_of_nat_intervals hL hd hK a b hb0 hstep hlast
  let k := if r.1 < m - 1 then r.1 else r.1 - (m - 1)
  have hk_lt : k < m - 1 := by dsimp only [k]; split_ifs <;> omega
  refine ⟨k, hk_lt, a r - d, by dsimp only [b] at hbr; omega, ?_⟩
  have hslice_eq : ((((w ++ w).drop d).take L).drop (a r - d)).take (s + k + 3) =
      ((w ++ w).drop (a r)).take (s + k + 3) := by
    rw [List.drop_take, List.drop_drop, List.take_take]
    have heq1 : d + (a r - d) = a r := by omega
    have heq2 : min (s + k + 3) (L - (a r - d)) = s + k + 3 := by
      dsimp only [b] at hbr; omega
    rw [heq1, heq2]
  rw [hslice_eq]
  have hw_drop_run : ∀ k0 < m - 1,
      ((w ++ w).drop (pref.length + (ripsRunList α s k0).length)).take (s + k0 + 3) =
        (Sum.inr 0, true) :: List.replicate (s + k0 + 1) (Sum.inr 1, true) ++
          [(Sum.inr 0, true)] := by
    intro k0 hk0
    have hlen_sub : (ripsRunList α s k0).length + (s + k0 + 3) ≤ (ripsRunList α s m).length := by
      have hsplit := take_drop_ripsRunList_eq α s (show k0 + 1 < m by omega)
      have hlen_l := congrArg List.length hsplit
      simp only [List.length_take, List.length_drop, List.length_append, List.length_cons,
        List.length_replicate, List.length_nil] at hlen_l
      omega
    have hdrop1 : (w ++ w).drop (pref.length + (ripsRunList α s k0).length) =
        ((ripsRunList α s m).drop (ripsRunList α s k0).length) ++ w := by
      rw [show w = pref ++ ripsRunList α s m from rfl, List.append_assoc, ← List.drop_drop,
        List.drop_left, List.drop_append_of_le_length (by omega)]
    rw [hdrop1, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact take_drop_ripsRunList_eq α s (by omega)
  by_cases hr_lt : r.1 < m - 1
  · have hk_eq : k = r.1 := by dsimp only [k]; simp [hr_lt]
    have ha_eq : a r = pref.length + (ripsRunList α s r.1).length := by
      dsimp only [a]; simp [hr_lt]
    rw [ha_eq, ← hk_eq]
    exact hw_drop_run k hk_lt
  · have hk_eq : k = r.1 - (m - 1) := by dsimp only [k]; simp [hr_lt]
    have ha_eq : a r = w.length + (pref.length + (ripsRunList α s k).length) := by
      dsimp only [a]; simp [hr_lt, ← hk_eq, add_assoc]
    rw [ha_eq, ← List.drop_drop, List.drop_left]
    have hdrop1 : w.drop (pref.length + (ripsRunList α s k).length) =
        (ripsRunList α s m).drop (ripsRunList α s k).length := by
      rw [show w = pref ++ ripsRunList α s m from rfl, ← List.drop_drop, List.drop_left]
    rw [hdrop1]
    exact take_drop_ripsRunList_eq α s (by omega)

private lemma two_mul_length_ripsRelator_ge {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) :
    ripsBlockCount lam * (ripsRelatorStart α R lam i.1 + ripsBlockCount lam) ≤
      2 * (ripsRelatorWordList R lam i).length := by
  let s := ripsRelatorStart α R lam i.1
  let m := ripsBlockCount lam
  have hrun_len : ∀ k, 2 * (ripsRunList α s k).length = k * (2 * s + k + 3) := by
    intro k
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [ripsRunList_succ, List.length_append, ripsSingleRun]
      simp only [List.length_cons, List.length_replicate]
      rw [mul_add, ih]
      ring
  have hrun := hrun_len m
  have hw_ge : (ripsRunList α s m).length ≤ (ripsRelatorWordList R lam i).length := by
    rw [ripsRelatorWordList, List.length_append]
    exact Nat.le_add_left _ _
  have hmul : m * (s + m) ≤ m * (2 * s + m + 3) :=
    Nat.mul_le_mul_left m (by omega)
  have hm_eq : m * (s + m) ≤ 2 * (ripsRunList α s m).length := by omega
  change m * (s + m) ≤ 2 * (ripsRelatorWordList R lam i).length
  exact Nat.le_trans hm_eq (Nat.mul_le_mul_left 2 hw_ge)

private lemma mem_invRev_iff {β : Type*} {x : β × Bool} {L : List (β × Bool)} :
    x ∈ FreeGroup.invRev L ↔ (x.1, !x.2) ∈ L := by
  simp only [FreeGroup.invRev, List.mem_map, List.mem_reverse, Prod.exists]
  constructor
  · rintro ⟨a, b, hmem, heq⟩
    have : x = (a, !b) := heq.symm
    subst this
    cases b <;> simpa using hmem
  · intro hmem
    exact ⟨x.1, !x.2, hmem, Prod.ext rfl (by cases x.2 <;> rfl)⟩

private lemma no_inr_true_in_inv_ripsRelator {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (j : Fin (Fintype.card α * 4 + R.length)) :
    ∀ x ∈ (FreeGroup.mk (ripsRelatorWordList R lam j))⁻¹.toWord,
      ∀ d : Fin 2, x ≠ (Sum.inr d, true) := by
  intro x hx d heq
  have hinv : ((FreeGroup.mk (ripsRelatorWordList R lam j))⁻¹).toWord =
      FreeGroup.invRev (ripsRelatorWordList R lam j) := by
    rw [toWord_inv, toWord_mk_ripsRelatorWordList]
  rw [hinv, mem_invRev_iff] at hx
  have hx' : (x.1, !x.2) ∈ ripsPrefixWord R j ++
      ripsRunList α (ripsRelatorStart α R lam j.1) (ripsBlockCount lam) := hx
  rcases List.mem_append.mp hx' with hpref | hrun
  · dsimp only [ripsPrefixWord] at hpref
    split_ifs at hpref with hj
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpref
      rcases hpref with h1 | h1 | h1
      · rw [heq] at h1; simp at h1
      · rw [heq] at h1; simp at h1
      · rw [heq] at h1; simp at h1
    · simp only [List.mem_map, Prod.exists] at hpref
      rcases hpref with ⟨a, s, _, hs⟩
      rw [heq] at hs; simp at hs
  · have hm : ∀ k x', x' ∈ ripsRunList α (ripsRelatorStart α R lam j.1) k → x'.2 = true := by
      intro k x' hx'
      induction k with
      | zero => simp at hx'
      | succ k' ih =>
        rw [ripsRunList_succ, List.mem_append] at hx'
        rcases hx' with h1 | h2
        · exact ih h1
        · dsimp only [ripsSingleRun] at h2
          rcases List.mem_cons.mp h2 with rfl | h2'
          · rfl
          · exact (List.mem_replicate.mp h2').2 ▸ rfl
    have htrue := hm _ _ hrun
    rw [heq] at htrue
    simp at htrue

private lemma take_toWord_cyclicRotate_eq {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    (i : Fin (Fintype.card α * 4 + R.length)) {d L : ℕ}
    (hd : d < (ripsRelatorWordList R lam i).length)
    (hL : L ≤ (ripsRelatorWordList R lam i).length) :
    (cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam i)) d).toWord.take L =
      ((ripsRelatorWordList R lam i ++ ripsRelatorWordList R lam i).drop d).take L := by
  let w := ripsRelatorWordList R lam i
  have hcr : IsCyclicallyReduced (FreeGroup.mk w).toWord := by
    rw [toWord_mk_ripsRelatorWordList]
    exact isCyclicallyReduced_ripsRelatorWordList R lam i
  rw [hcr.toWord_cyclicRotate, toWord_mk_ripsRelatorWordList, List.rotate_eq_drop_append_take hd.le,
    List.drop_append_of_le_length hd.le, List.take_append, List.take_append, List.length_drop]
  congr 1
  rw [List.take_take, min_eq_left (by omega)]

/-- If two cyclic rotations `d₁, d₂` of `w_i` and `w_j` share a common prefix of length
`L ≥ 4 * (s_i + m)` (with `L ≤ min |w_i| |w_j|`), then `i = j` and `d₁ = d₂`. -/
private lemma eq_of_lcp_cyclicRotate_pairs {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    {i j : Fin (Fintype.card α * 4 + R.length)} {d₁ d₂ : ℕ}
    (hd₁ : d₁ < (FreeGroup.mk (ripsRelatorWordList R lam i)).toWord.length)
    (hd₂ : d₂ < (FreeGroup.mk (ripsRelatorWordList R lam j)).toWord.length)
    (hlcp : 4 * (ripsRelatorStart α R lam i.1 + ripsBlockCount lam) ≤
      lcp (cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam i)) d₁)
        (cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam j)) d₂)) :
    i = j ∧ d₁ = d₂ := by
  let wi := ripsRelatorWordList R lam i
  let wj := ripsRelatorWordList R lam j
  let gi := FreeGroup.mk wi
  let gj := FreeGroup.mk wj
  have hcri : IsCyclicallyReduced gi.toWord := by
    rw [toWord_mk_ripsRelatorWordList]; exact isCyclicallyReduced_ripsRelatorWordList R lam i
  have hcrj : IsCyclicallyReduced gj.toWord := by
    rw [toWord_mk_ripsRelatorWordList]; exact isCyclicallyReduced_ripsRelatorWordList R lam j
  have hgi_to : gi.toWord = wi := toWord_mk_ripsRelatorWordList R lam i
  have hgj_to : gj.toWord = wj := toWord_mk_ripsRelatorWordList R lam j
  rw [hgi_to] at hd₁
  rw [hgj_to] at hd₂
  set L := lcp (cyclicRotate gi d₁) (cyclicRotate gj d₂)
  have hL_le_i : L ≤ wi.length := by
    have h1' : L ≤ (cyclicRotate gi d₁).toWord.length := (le_lcp_iff.mp le_rfl).1
    rwa [hcri.length_toWord_cyclicRotate, hgi_to] at h1'
  have hL_le_j : L ≤ wj.length := by
    have h1' : L ≤ (cyclicRotate gj d₂).toWord.length := (le_lcp_iff.mp le_rfl).2.1
    rwa [hcrj.length_toWord_cyclicRotate, hgj_to] at h1'
  have htake_eq : (cyclicRotate gi d₁).toWord.take L = (cyclicRotate gj d₂).toWord.take L :=
    (le_lcp_iff.mp le_rfl).2.2
  rw [take_toWord_cyclicRotate_eq R lam i hd₁ hL_le_i,
    take_toWord_cyclicRotate_eq R lam j hd₂ hL_le_j] at htake_eq
  have hd_le_2i : d₁ + L ≤ (wi ++ wi).length := by rw [List.length_append]; omega
  obtain ⟨k, hk_lt, q, hq_len, hq_eq⟩ :=
    exists_bordered_run_of_length_ge_four_mul R lam i hlcp hd_le_2i
  set t := ripsRelatorStart α R lam i.1 + k + 1
  have ht2 : 2 ≤ t := by
    have h1 : 3 ≤ ripsMaxPrefixLen R := by dsimp [ripsMaxPrefixLen]; omega
    dsimp [t, ripsRelatorStart]; omega
  have hq_eq_j : ((((wj ++ wj).drop d₂).take L).drop q).take (t + 2) =
      (Sum.inr 0, true) :: List.replicate t (Sum.inr 1, true) ++ [(Sum.inr 0, true)] := by
    rw [← htake_eq]; exact hq_eq
  have hmin_qt : min (t + 2) (L - q) = t + 2 := by
    have hq' : q + (ripsRelatorStart α R lam i.1 + k + 3) ≤ L := hq_len
    dsimp only [t]; omega
  have hunfold_i : ((((wi ++ wi).drop d₁).take L).drop q).take (t + 2) =
      ((wi ++ wi).drop (d₁ + q)).take (t + 2) := by
    rw [List.drop_take, List.drop_drop, List.take_take, hmin_qt]
  have hunfold_j : ((((wj ++ wj).drop d₂).take L).drop q).take (t + 2) =
      ((wj ++ wj).drop (d₂ + q)).take (t + 2) := by
    rw [List.drop_take, List.drop_drop, List.take_take, hmin_qt]
  rw [hunfold_i] at hq_eq
  rw [hunfold_j] at hq_eq_j
  have hL_q : q + (t + 2) ≤ L := hq_len
  have hp_i : (d₁ + q) + (t + 2) ≤ (wi ++ wi).length := by rw [List.length_append]; omega
  have hp_j : (d₂ + q) + (t + 2) ≤ (wj ++ wj).length := by rw [List.length_append]; omega
  obtain ⟨ki, _, hti, hmod_i⟩ := eq_of_bordered_run_in_double_ripsRelator R lam i ht2 hp_i hq_eq
  obtain ⟨kj, hkj, htj, hmod_j⟩ := eq_of_bordered_run_in_double_ripsRelator R lam j ht2 hp_j hq_eq_j
  have hij_val : i.1 = j.1 := by
    have ht_eq : ripsRelatorStart α R lam i.1 + k + 1 =
        ripsRelatorStart α R lam j.1 + kj + 1 := htj
    have hk_eq : k < ripsBlockCount lam := by omega
    dsimp only [ripsRelatorStart] at ht_eq; nlinarith
  have hij : i = j := Fin.ext hij_val
  subst hij
  refine ⟨rfl, ?_⟩
  have hki_eq : ki = kj := by omega
  subst hki_eq
  have h2 : d₁ ≡ d₂ [MOD wi.length] := Nat.ModEq.add_right_cancel' q (hmod_i.trans hmod_j.symm)
  change d₁ % wi.length = d₂ % wi.length at h2
  rwa [Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] at h2

private lemma not_lcp_cyclicRotate_inv_ge {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ)
    {i j : Fin (Fintype.card α * 4 + R.length)} {d₁ d₂ : ℕ}
    (hd₁ : d₁ < (FreeGroup.mk (ripsRelatorWordList R lam i)).toWord.length)
    (hd₂ : d₂ < (FreeGroup.mk (ripsRelatorWordList R lam j)).toWord.length)
    (hlcp : 4 * (ripsRelatorStart α R lam i.1 + ripsBlockCount lam) ≤
      lcp (cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam i)) d₁)
        (cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam j)) d₂)⁻¹) :
    False := by
  let wi := ripsRelatorWordList R lam i
  let wj := ripsRelatorWordList R lam j
  let gi := FreeGroup.mk wi
  let gj := FreeGroup.mk wj
  have hcri : IsCyclicallyReduced gi.toWord := by
    rw [toWord_mk_ripsRelatorWordList]; exact isCyclicallyReduced_ripsRelatorWordList R lam i
  have hcrj : IsCyclicallyReduced gj.toWord := by
    rw [toWord_mk_ripsRelatorWordList]; exact isCyclicallyReduced_ripsRelatorWordList R lam j
  have hgi_to : gi.toWord = wi := toWord_mk_ripsRelatorWordList R lam i
  have hgj_to : gj.toWord = wj := toWord_mk_ripsRelatorWordList R lam j
  rw [hgi_to] at hd₁
  rw [hgj_to] at hd₂
  set L := lcp (cyclicRotate gi d₁) (cyclicRotate gj d₂)⁻¹
  have hL_le_i : L ≤ wi.length := by
    have h1' : L ≤ (cyclicRotate gi d₁).toWord.length := (le_lcp_iff.mp le_rfl).1
    rwa [hcri.length_toWord_cyclicRotate, hgi_to] at h1'
  have htake_eq : (cyclicRotate gi d₁).toWord.take L = ((cyclicRotate gj d₂)⁻¹).toWord.take L :=
    (le_lcp_iff.mp le_rfl).2.2
  rw [take_toWord_cyclicRotate_eq R lam i hd₁ hL_le_i] at htake_eq
  have hd_le_2i : d₁ + L ≤ (wi ++ wi).length := by rw [List.length_append]; omega
  obtain ⟨k, _, q, hq_len, hq_eq⟩ :=
    exists_bordered_run_of_length_ge_four_mul R lam i hlcp hd_le_2i
  have hmem_L : (Sum.inr 0, true) ∈ ((wi ++ wi).drop d₁).take L := by
    have htake_mem : (Sum.inr 0, true) ∈
        (((((wi ++ wi).drop d₁).take L).drop q).take
          (ripsRelatorStart α R lam i.1 + k + 3)) := by
      rw [hq_eq]; exact List.mem_cons_self
    exact List.mem_of_mem_drop (List.mem_of_mem_take htake_mem)
  rw [htake_eq] at hmem_L
  have hmem_inv : (Sum.inr 0, true) ∈ ((cyclicRotate gj d₂)⁻¹).toWord :=
    List.mem_of_mem_take hmem_L
  have hmem_gj_inv : (Sum.inr 0, true) ∈ gj⁻¹.toWord := by
    have hrot_inv : ((cyclicRotate gj d₂)⁻¹).toWord =
        invRev (wj.take d₂) ++ invRev (wj.drop d₂) := by
      rw [toWord_inv, hcrj.toWord_cyclicRotate, hgj_to, List.rotate_eq_drop_append_take hd₂.le,
        invRev_append]
    rw [hrot_inv, List.mem_append, mem_invRev_iff, mem_invRev_iff] at hmem_inv
    have hinv_gj : gj⁻¹.toWord = invRev wj := by rw [toWord_inv, hgj_to]
    rw [hinv_gj, mem_invRev_iff]
    rcases hmem_inv with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  exact no_inr_true_in_inv_ripsRelator R lam j (Sum.inr 0, true) hmem_gj_inv 0 rfl

/-- No relator in `ripsRelatorList α R lam` is a proper power (`¬ Group.IsProperPower w`). -/
theorem not_isProperPower_mem_ripsRelatorList {α : Type*} [Fintype α] [DecidableEq α]
    {R : List (FreeGroup α)} {lam : ℝ} {w : FreeGroup (α ⊕ Fin 2)}
    (hw : w ∈ ripsRelatorList α R lam) :
    ¬ Group.IsProperPower w := by
  simp only [ripsRelatorList, List.mem_map, List.mem_finRange, true_and] at hw
  obtain ⟨i, rfl⟩ := hw
  intro hpow
  have hcr' : IsCyclicallyReduced (FreeGroup.mk (ripsRelatorWordList R lam i)).toWord := by
    rw [toWord_mk_ripsRelatorWordList]; exact isCyclicallyReduced_ripsRelatorWordList R lam i
  have hw_len_pos : 0 < (FreeGroup.mk (ripsRelatorWordList R lam i)).toWord.length := by
    have := length_ripsRelatorWordList_ge_four_mul R lam i; omega
  have hw1 : FreeGroup.mk (ripsRelatorWordList R lam i) ≠ 1 := by
    intro h1; rw [h1, toWord_one, List.length_nil] at hw_len_pos; omega
  have hlt := (hcr'.card_cyclicSymmFinset_singleton_lt_iff hw1).mpr hpow
  let f : Fin (FreeGroup.mk (ripsRelatorWordList R lam i)).toWord.length × Bool →
      FreeGroup (α ⊕ Fin 2) := fun ⟨d, s⟩ ↦
    if s then cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam i)) d.1
    else (cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam i)) d.1)⁻¹
  have himg : cyclicSymmFinset [FreeGroup.mk (ripsRelatorWordList R lam i)] =
      Finset.univ.image f := by
    ext u
    simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, rfl | rfl⟩
      · exact ⟨(⟨d, hd⟩, true), rfl⟩
      · exact ⟨(⟨d, hd⟩, false), rfl⟩
    · rintro ⟨⟨⟨d, hd⟩, _ | _⟩, rfl⟩
      · exact ⟨d, hd, Or.inr rfl⟩
      · exact ⟨d, hd, Or.inl rfl⟩
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Finset.card_image_of_injective Finset.univ hinj
    rw [← himg, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      mul_comm] at hcard
    omega
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨⟨⟨d₁, hd₁⟩, s₁⟩, ⟨⟨d₂, hd₂⟩, s₂⟩, hfx, hne⟩ := hnot_inj
  have hrot_eq : ∃ a₁ a₂, a₁ < a₂ ∧
      a₂ < (FreeGroup.mk (ripsRelatorWordList R lam i)).toWord.length ∧
      cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam i)) a₁ =
        cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam i)) a₂ := by
    cases s₁ <;> cases s₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at hfx
    · have hfx' := inv_injective hfx
      have hne_d : d₁ ≠ d₂ := fun hd ↦ hne (Prod.ext (Fin.ext hd) rfl)
      rcases lt_or_gt_of_ne hne_d with hlt | hgt
      · exact ⟨d₁, d₂, hlt, hd₂, hfx'⟩
      · exact ⟨d₂, d₁, hgt, hd₁, hfx'.symm⟩
    · exact False.elim (hcr'.cyclicRotate_ne_inv_cyclicRotate hw1 d₂ d₁ hfx.symm)
    · exact False.elim (hcr'.cyclicRotate_ne_inv_cyclicRotate hw1 d₁ d₂ hfx)
    · have hne_d : d₁ ≠ d₂ := fun hd ↦ hne (Prod.ext (Fin.ext hd) rfl)
      rcases lt_or_gt_of_ne hne_d with hlt | hgt
      · exact ⟨d₁, d₂, hlt, hd₂, hfx⟩
      · exact ⟨d₂, d₁, hgt, hd₁, hfx.symm⟩
  obtain ⟨a₁, a₂, ha₁, ha₂, hrot⟩ := hrot_eq
  have hlcp_ge : 4 * (ripsRelatorStart α R lam i.1 + ripsBlockCount lam) ≤
      lcp (cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam i)) a₁)
        (cyclicRotate (FreeGroup.mk (ripsRelatorWordList R lam i)) a₂) := by
    rw [hrot, lcp_self, hcr'.length_toWord_cyclicRotate, toWord_mk_ripsRelatorWordList]
    have h2 := two_mul_length_ripsRelator_ge R lam i
    have hm : 8 ≤ ripsBlockCount lam := by dsimp [ripsBlockCount]; omega
    have hmul : 8 * (ripsRelatorStart α R lam i.1 + ripsBlockCount lam) ≤
        ripsBlockCount lam * (ripsRelatorStart α R lam i.1 + ripsBlockCount lam) :=
      Nat.mul_le_mul_right _ hm
    omega
  have hd_eq := (eq_of_lcp_cyclicRotate_pairs R lam (ha₁.trans ha₂) ha₂ hlcp_ge).2
  omega

/-- For any `0 < lam` and `lam ≤ 1`, Rips' explicit finite relator list `ripsRelatorList α R lam`
satisfies `FreeGroup.IsMetricSmallCancellation lam`. -/
theorem isMetricSmallCancellation_ripsRelatorList {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1) :
    FreeGroup.IsMetricSmallCancellation lam (ripsRelatorList α R lam) := by
  by_contra hnot
  have hcr : ∀ w ∈ ripsRelatorList α R lam, IsCyclicallyReduced w.toWord := fun _ hw ↦
    isCyclicallyReduced_mem_ripsRelatorList hw
  have hne : ∀ w ∈ ripsRelatorList α R lam, w ≠ 1 := fun w hw hw1 ↦ by
    simp only [ripsRelatorList, List.mem_map, List.mem_finRange, true_and] at hw
    obtain ⟨i, rfl⟩ := hw
    have hlen := length_ripsRelatorWordList_ge_four_mul R lam i
    rw [hw1, toWord_one, List.length_nil] at hlen; omega
  have hlam_bound : ∀ i : Fin (Fintype.card α * 4 + R.length),
      (4 * (ripsRelatorStart α R lam i.1 + ripsBlockCount lam) : ℝ) <
        lam * ((FreeGroup.mk (ripsRelatorWordList R lam i)).toWord.length : ℝ) := by
    intro i; rw [toWord_mk_ripsRelatorWordList]
    have hm_ge : (12 : ℝ) / lam ≤ (ripsBlockCount lam : ℝ) := by
      have hceil : (12 : ℝ) / lam ≤ (Nat.ceil (12 / lam) : ℝ) := Nat.le_ceil _
      have hmax : (Nat.ceil (12 / lam) : ℝ) + 8 ≤ (ripsBlockCount lam : ℝ) := by
        exact_mod_cast le_max_right 8 (Nat.ceil (12 / lam) + 8)
      linarith
    have hmul_m : (12 : ℝ) ≤ lam * (ripsBlockCount lam : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hm_ge hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at h1
    have h2R : (ripsBlockCount lam : ℝ) *
        ((ripsRelatorStart α R lam i.1 : ℝ) + (ripsBlockCount lam : ℝ)) ≤
        2 * ((ripsRelatorWordList R lam i).length : ℝ) := by
      exact_mod_cast two_mul_length_ripsRelator_ge R lam i
    have hs_pos : (0 : ℝ) < (ripsRelatorStart α R lam i.1 : ℝ) + (ripsBlockCount lam : ℝ) := by
      have hm_pos : 0 < ripsBlockCount lam := by dsimp [ripsBlockCount]; omega
      exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.mpr hm_pos)
    have hmul_S : (12 : ℝ) * ((ripsRelatorStart α R lam i.1 : ℝ) + (ripsBlockCount lam : ℝ)) ≤
        lam * ((ripsBlockCount lam : ℝ) *
          ((ripsRelatorStart α R lam i.1 : ℝ) + (ripsBlockCount lam : ℝ))) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul_m hs_pos.le
    have hlam_2w := mul_le_mul_of_nonneg_left h2R hpos.le
    linarith
  have cast_le_of_real_lt : ∀ {a b : ℕ}, (4 * (a : ℝ)) < (b : ℝ) → 4 * a ≤ b := fun {a b} h ↦ by
    have hlt : ((4 * a : ℕ) : ℝ) < (b : ℝ) := by push_cast; exact h
    exact (Nat.cast_lt (α := ℝ)).mp hlt |>.le
  rcases (not_isMetricSmallCancellation_iff hpos hle hcr hne).mp hnot with
    ⟨w, hw, hself⟩ | ⟨ri, rj, hrij, hpair⟩
  · simp only [ripsRelatorList, List.mem_map, List.mem_finRange, true_and] at hw
    obtain ⟨i, rfl⟩ := hw
    have hcri := hcr _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    have hnei := hne _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    rcases (hasSelfOverlap_iff_lcp hpos hcri hnei).mp hself with
      ⟨d₁, d₂, hd₁, hd₂, hlcp⟩ | ⟨d₁, hd₁, d₂, hd₂, hlcp⟩
    · have h4N := cast_le_of_real_lt
        (a := ripsRelatorStart α R lam i.1 + ripsBlockCount lam) (b := _)
        (by have hb := hlam_bound i; push_cast at hb ⊢; exact hb.trans_le hlcp)
      have hd_eq := (eq_of_lcp_cyclicRotate_pairs R lam (hd₁.trans hd₂) hd₂ h4N).2
      omega
    · have h4N := cast_le_of_real_lt
        (a := ripsRelatorStart α R lam i.1 + ripsBlockCount lam) (b := _)
        (by have hb := hlam_bound i; push_cast at hb ⊢; exact hb.trans_le hlcp)
      exact not_lcp_cyclicRotate_inv_ge R lam hd₁ hd₂ h4N
  · have hlen_list : (ripsRelatorList α R lam).length = Fintype.card α * 4 + R.length := by
      simp [ripsRelatorList]
    let i : Fin (Fintype.card α * 4 + R.length) := ⟨ri.1, by omega⟩
    let j : Fin (Fintype.card α * 4 + R.length) := ⟨rj.1, by omega⟩
    have hij_ne : i ≠ j := fun h ↦ hrij (Fin.ext (by
      have hval : i.1 = j.1 := congrArg Fin.val h
      exact hval))
    have hri_eq : (ripsRelatorList α R lam)[ri.1] = FreeGroup.mk (ripsRelatorWordList R lam i) := by
      simp [ripsRelatorList, i]
    have hrj_eq : (ripsRelatorList α R lam)[rj.1] = FreeGroup.mk (ripsRelatorWordList R lam j) := by
      simp [ripsRelatorList, j]
    rw [hri_eq, hrj_eq] at hpair
    have hpair_ordered : ∀ {a b : Fin (Fintype.card α * 4 + R.length)}, a ≠ b →
        HasPairOverlap lam (FreeGroup.mk (ripsRelatorWordList R lam a))
          (FreeGroup.mk (ripsRelatorWordList R lam b)) →
        (FreeGroup.mk (ripsRelatorWordList R lam a)).toWord.length ≤
          (FreeGroup.mk (ripsRelatorWordList R lam b)).toWord.length → False := by
      intro a b hab hpo hle_len
      have hcrb := isCyclicallyReduced_mem_ripsRelatorList (R := R) (lam := lam)
        (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
      have hmin_eq : min ((FreeGroup.mk (ripsRelatorWordList R lam a)).toWord.length : ℝ)
          ((FreeGroup.mk (ripsRelatorWordList R lam b)).toWord.length : ℝ) =
          ((FreeGroup.mk (ripsRelatorWordList R lam a)).toWord.length : ℝ) :=
        min_eq_left (by exact_mod_cast hle_len)
      obtain ⟨d₁, hd₁, d₂, hd₂, hdisj⟩ := (hasPairOverlap_iff_lcp hcrb).mp hpo
      rcases hdisj with hlcp | hlcp
      · rw [hmin_eq] at hlcp
        have h4N := cast_le_of_real_lt
          (a := ripsRelatorStart α R lam a.1 + ripsBlockCount lam) (b := _)
          (by have hb := hlam_bound a; push_cast at hb ⊢; exact hb.trans_le hlcp)
        exact hab (eq_of_lcp_cyclicRotate_pairs R lam hd₁ hd₂ h4N).1
      · rw [hmin_eq] at hlcp
        have h4N := cast_le_of_real_lt
          (a := ripsRelatorStart α R lam a.1 + ripsBlockCount lam) (b := _)
          (by have hb := hlam_bound a; push_cast at hb ⊢; exact hb.trans_le hlcp)
        exact not_lcp_cyclicRotate_inv_ge R lam hd₁ hd₂ h4N
    rcases le_total (FreeGroup.mk (ripsRelatorWordList R lam i)).toWord.length
        (FreeGroup.mk (ripsRelatorWordList R lam j)).toWord.length with hle_ij | hle_ji
    · exact hpair_ordered hij_ne hpair hle_ij
    · exact hpair_ordered hij_ne.symm hpair.symm hle_ji

end RipsConstruction

end FreeGroup
