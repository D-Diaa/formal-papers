module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.BooleanCSPComplexity
public import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.SchaeferHornSolvers

import PaperLib.Computability.Complexity.MiddleStep
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Baker–Pixley Theorem and Bijunctive 2-SAT Solver for Boolean CSPs

This module proves the Baker–Pixley binary-projection theorem for majority-closed Boolean relations
and polynomial-time solvability (`InP (encodeBoolCSP L) (cspLanguage L)`) for bijunctive
(`IsBijunctiveLang L`) Boolean constraint languages under standard Lean axioms, together with
non-vacuity separation examples for all six Schaefer tractable classes.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.mem_of_pair_proj_of_isBijunctive`,
  `PaperLib.Computability.SchaeferHolantKernel.mem_iff_pair_proj_of_isBijunctive`: Baker–Pixley
  binary-projection characterization for majority-closed Boolean relations.
- `PaperLib.Computability.SchaeferHolantKernel.inP_cspLanguage_of_isBijunctive`: polynomial-time
  implication-graph solver for bijunctive constraint languages.

## References

- K. A. Baker and A. F. Pixley, *Polynomial interpolation and the Chinese remainder theorem for
  algebraic systems*, Math. Z. **143** (1975), 165–174, doi:10.1007/BF01187059.
- B. Aspvall, M. F. Plass, and R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified boolean formulas*, Inform. Process. Lett. **8** (1979), 121–123,
  doi:10.1016/0020-0190(79)90002-4.
- T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th ACM STOC (1978), 216–226,
  doi:10.1145/800133.804350.
-/

public section

open Computability Turing

namespace PaperLib.Computability.SchaeferHolantKernel

private def allBoolFuns : (r : ℕ) → List (Fin r → Bool)
  | 0 => [Fin.elim0]
  | r + 1 => (allBoolFuns r).map (Fin.cons false) ++ (allBoolFuns r).map (Fin.cons true)

private lemma mem_allBoolFuns : ∀ {r : ℕ} (f : Fin r → Bool), f ∈ allBoolFuns r
  | 0, f => by
    simp only [allBoolFuns, List.mem_singleton]
    exact funext fun i ↦ Fin.elim0 i
  | r + 1, f => by
    have hcons : f = Fin.cons (f 0) (fun i : Fin r ↦ f i.succ) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hcons]
    simp only [allBoolFuns, List.mem_append, List.mem_map]
    cases f 0
    · exact Or.inl ⟨fun i ↦ f i.succ, mem_allBoolFuns _, rfl⟩
    · exact Or.inr ⟨fun i ↦ f i.succ, mem_allBoolFuns _, rfl⟩

private lemma computableInPolyTime_all_fixed {α αΓ ι : Type} [Finite αΓ]
    {ea : α → List αΓ} (xs : List ι) (P : ι → α → Bool)
    (hP : ∀ i ∈ xs, ComputableInPolyTime ea encodeBool (P i)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xs.all fun i ↦ P i x) := by
  induction xs with
  | nil => exact computableInPolyTime_const ea encodeBool true
  | cons i is ih =>
    have hi := hP i (List.mem_cons_self)
    have his := ih fun j hj ↦ hP j (List.mem_cons_of_mem i hj)
    exact (hi.and his).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_any_fixed {α αΓ ι : Type} [Finite αΓ]
    {ea : α → List αΓ} (xs : List ι) (P : ι → α → Bool)
    (hP : ∀ i ∈ xs, ComputableInPolyTime ea encodeBool (P i)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xs.any fun i ↦ P i x) := by
  induction xs with
  | nil => exact computableInPolyTime_const ea encodeBool false
  | cons i is ih =>
    have hi := hP i (List.mem_cons_self)
    have his := ih fun j hj ↦ hP j (List.mem_cons_of_mem i hj)
    exact (hi.or his).of_eq fun _ ↦ rfl


/-! ### Section 4: Baker–Pixley Theorem and Polynomial-Time Bijunctive Solver -/

private lemma bijunctive_subset_mem {r : ℕ} {g : (Fin r → Bool) → Bool}
    (hmaj : ∀ x y z : Fin r → Bool, g x = true → g y = true → g z = true →
      g (fun t ↦ (x t && y t) || (x t && z t) || (y t && z t)) = true)
    (x : Fin r → Bool) :
    ∀ k : ℕ, ∀ S : Finset (Fin r), S.card = k → S.Nonempty →
      (∀ s ∈ S, ∀ t ∈ S, ∃ y : Fin r → Bool, g y = true ∧ y s = x s ∧ y t = x t) →
      ∃ y : Fin r → Bool, g y = true ∧ ∀ u ∈ S, y u = x u := by
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
  intro S hcard hne hpair
  by_cases hk : k ≤ 2
  · rcases hne with ⟨s₀, hs₀⟩
    have hother : ∃ s₁ ∈ S, ∀ u ∈ S, u = s₀ ∨ u = s₁ := by
      by_cases h1 : (S.erase s₀).Nonempty
      · rcases h1 with ⟨s₁, hs₁⟩
        have hs₁S : s₁ ∈ S := (Finset.mem_erase.mp hs₁).2
        have hne01 : s₁ ≠ s₀ := (Finset.mem_erase.mp hs₁).1
        refine ⟨s₁, hs₁S, fun u hu ↦ ?_⟩
        by_contra hnot; push Not at hnot
        have hsub : {s₀, s₁, u} ⊆ S := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have h3 : ({s₀, s₁, u} : Finset (Fin r)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · exact fun h ↦ hnot.2 h.symm
          · simp [hne01.symm, hnot.1.symm]
        have hle := (h3 ▸ Finset.card_le_card hsub)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h1
        refine ⟨s₀, hs₀, fun u hu ↦ Or.inl ?_⟩
        by_contra hne; exact absurd (Finset.mem_erase.mpr ⟨hne, hu⟩) (by rw [h1]; simp)
    rcases hother with ⟨s₁, hs₁, hcov⟩
    rcases hpair s₀ hs₀ s₁ hs₁ with ⟨y, hy, h0, h1⟩
    exact ⟨y, hy, fun u hu ↦ by rcases hcov u hu with rfl | rfl <;> assumption⟩
  · have h3 : 3 ≤ S.card := by omega
    rcases Finset.two_lt_card_iff.mp (by omega : 2 < S.card) with
      ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    have ih1 := ih (S.card - 1) (by omega) (S.erase a) (Finset.card_erase_of_mem ha)
      ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩⟩
      (fun s hs t ht ↦ hpair s (Finset.mem_erase.mp hs).2 t (Finset.mem_erase.mp ht).2)
    have ih2 := ih (S.card - 1) (by omega) (S.erase b) (Finset.card_erase_of_mem hb)
      ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩⟩
      (fun s hs t ht ↦ hpair s (Finset.mem_erase.mp hs).2 t (Finset.mem_erase.mp ht).2)
    have ih3 := ih (S.card - 1) (by omega) (S.erase c) (Finset.card_erase_of_mem hc)
      ⟨a, Finset.mem_erase.mpr ⟨hac, ha⟩⟩
      (fun s hs t ht ↦ hpair s (Finset.mem_erase.mp hs).2 t (Finset.mem_erase.mp ht).2)
    rcases ih1 with ⟨y₁, hy₁, hy₁_eq⟩
    rcases ih2 with ⟨y₂, hy₂, hy₂_eq⟩
    rcases ih3 with ⟨y₃, hy₃, hy₃_eq⟩
    refine ⟨fun t ↦ (y₁ t && y₂ t) || (y₁ t && y₃ t) || (y₂ t && y₃ t),
      hmaj y₁ y₂ y₃ hy₁ hy₂ hy₃, fun u hu ↦ ?_⟩
    by_cases hua : u = a
    · have h2 := hua ▸ hy₂_eq a (Finset.mem_erase.mpr ⟨hab, ha⟩)
      have h3' := hua ▸ hy₃_eq a (Finset.mem_erase.mpr ⟨hac, ha⟩)
      dsimp only; rw [h2, h3']
      cases x u <;> cases y₁ u <;> rfl
    · have h1 := hy₁_eq u (Finset.mem_erase.mpr ⟨hua, hu⟩)
      by_cases hub : u = b
      · have h3' := hub ▸ hy₃_eq b (Finset.mem_erase.mpr ⟨hbc, hb⟩)
        dsimp only; rw [h1, h3']
        cases x u <;> cases y₂ u <;> rfl
      · have h2 := hy₂_eq u (Finset.mem_erase.mpr ⟨hub, hu⟩)
        dsimp only; rw [h1, h2]
        cases x u <;> cases y₃ u <;> rfl

/-- **Baker–Pixley binary-projection theorem** for majority-closed Boolean relations: a nonempty
majority-closed relation accepts `x : Fin r → Bool` iff every two coordinates of `x` simultaneously
extend to a tuple accepted by `g`. -/
theorem mem_of_pair_proj_of_isBijunctive {r : ℕ} {g : (Fin r → Bool) → Bool}
    (hmaj : ∀ x y z : Fin r → Bool, g x = true → g y = true → g z = true →
      g (fun t ↦ (x t && y t) || (x t && z t) || (y t && z t)) = true)
    (hne : ∃ y : Fin r → Bool, g y = true) (x : Fin r → Bool)
    (hpair : ∀ s t : Fin r, ∃ y : Fin r → Bool, g y = true ∧ y s = x s ∧ y t = x t) :
    g x = true := by
  cases r with
  | zero =>
    rcases hne with ⟨y, hy⟩
    rwa [show x = y from funext fun i ↦ Fin.elim0 i]
  | succ r =>
    rcases bijunctive_subset_mem hmaj x (r + 1) Finset.univ (by simp) ⟨0, Finset.mem_univ 0⟩
      (fun s _ t _ ↦ hpair s t) with ⟨y, hy, hyx⟩
    rwa [show x = y from funext fun t ↦ (hyx t (Finset.mem_univ t)).symm]

/-- Biconditional **Baker–Pixley binary-projection theorem** for majority-closed Boolean relations:
a nonempty majority-closed relation accepts `x : Fin r → Bool` if and only if every pair of
coordinates of `x` extends to an accepted tuple. -/
theorem mem_iff_pair_proj_of_isBijunctive {r : ℕ} {g : (Fin r → Bool) → Bool}
    (hmaj : ∀ x y z : Fin r → Bool, g x = true → g y = true → g z = true →
      g (fun t ↦ (x t && y t) || (x t && z t) || (y t && z t)) = true)
    (hne : ∃ y : Fin r → Bool, g y = true) (x : Fin r → Bool) :
    g x = true ↔ ∀ s t : Fin r, ∃ y : Fin r → Bool, g y = true ∧ y s = x s ∧ y t = x t :=
  ⟨fun hx _ _ ↦ ⟨x, hx, rfl, rfl⟩, mem_of_pair_proj_of_isBijunctive hmaj hne x⟩

private def bijEdgeBool (L : BoolCSPLang) (Φ : BoolCSPInstance L) (x y : ℕ) : Bool :=
  (List.range Φ.clauses.length).any fun j ↦
    (List.finRange L.length).any fun i ↦
      decide (Φ.clauseRelIdx j = i.1) &&
        (List.finRange L[i].1).any fun s ↦
          (List.finRange L[i].1).any fun t ↦
            decide (Φ.clauseArg j s.1 = x / 2) &&
            decide (Φ.clauseArg j t.1 = y / 2) &&
            (allBoolFuns L[i].1).all fun a ↦
              !(L[i].2 a && decide (a s = decide (x % 2 = 1))) || decide (a t = decide (y % 2 = 1))

private lemma bijEdgeBool_eq_true_iff {L : BoolCSPLang} {Φ : BoolCSPInstance L} {x y : ℕ} :
    bijEdgeBool L Φ x y = true ↔
      ∃ (j : ℕ) (hj : j < Φ.clauses.length),
        let c := Φ.clauses[j]'hj
        ∃ s t : Fin L[c.1].1, (c.2 s).1 = x / 2 ∧ (c.2 t).1 = y / 2 ∧
          ∀ a : Fin L[c.1].1 → Bool,
            L[c.1].2 a = true → a s = decide (x % 2 = 1) → a t = decide (y % 2 = 1) := by
  simp only [bijEdgeBool, List.any_eq_true, List.mem_range, List.mem_finRange, true_and,
    List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, not_and]
  constructor
  · rintro ⟨j, hj, i, hrel, s, t, ⟨hs, ht⟩, ha⟩
    rw [BoolCSPInstance.clauseRelIdx_def] at hrel
    simp only [hj, ↓reduceDIte] at hrel
    have hi : i = (Φ.clauses[j]'hj).1 := (Fin.ext hrel).symm
    subst hi
    refine ⟨j, hj, s, t, ?_, ?_, fun a hsat has ↦ ?_⟩
    · rw [BoolCSPInstance.clauseArg_def] at hs; simpa [hj, s.isLt] using hs
    · rw [BoolCSPInstance.clauseArg_def] at ht; simpa [hj, t.isLt] using ht
    · rcases ha a (mem_allBoolFuns a) with hnot | hat
      · exact False.elim (hnot hsat has)
      · exact hat
  · rintro ⟨j, hj, s, t, hs, ht, ha⟩
    refine ⟨j, hj, (Φ.clauses[j]'hj).1, by rw [BoolCSPInstance.clauseRelIdx_def]; simp [hj], s, t,
      ⟨by rw [BoolCSPInstance.clauseArg_def]; simp [hj, hs],
       by rw [BoolCSPInstance.clauseArg_def]; simp [hj, ht]⟩, fun a _ ↦ ?_⟩
    by_cases h1 : L[(Φ.clauses[j]'hj).1].2 a = true
    · by_cases h2 : a s = decide (x % 2 = 1)
      · right; exact ha a h1 h2
      · left; intro _ h2'; exact h2 h2'
    · left; intro h1' _; exact h1 h1'

private def bijInit {L : BoolCSPLang} (Φ : BoolCSPInstance L) : List Bool :=
  (List.range (4 * Φ.numVars * Φ.numVars)).map fun idx ↦
    decide (idx / (2 * Φ.numVars) = idx % (2 * Φ.numVars))

private def bijStep (L : BoolCSPLang) (Φ : BoolCSPInstance L) (M : List Bool) : List Bool :=
  (List.range (4 * Φ.numVars * Φ.numVars)).map fun idx ↦
    let x := idx / (2 * Φ.numVars)
    let y := idx % (2 * Φ.numVars)
    M.getD idx false ||
      (List.range (2 * Φ.numVars)).any fun z ↦
        M.getD (x * (2 * Φ.numVars) + z) false && bijEdgeBool L Φ z y

private lemma bijStep_def (L : BoolCSPLang) (Φ : BoolCSPInstance L) (M : List Bool) :
    bijStep L Φ M =
      (List.range (4 * Φ.numVars * Φ.numVars)).map fun idx ↦
        let x := idx / (2 * Φ.numVars)
        let y := idx % (2 * Φ.numVars)
        M.getD idx false ||
          (List.range (2 * Φ.numVars)).any fun z ↦
            M.getD (x * (2 * Φ.numVars) + z) false && bijEdgeBool L Φ z y :=
  rfl

private def bijReachMat (L : BoolCSPLang) (Φ : BoolCSPInstance L) : List Bool :=
  iterUnary (fun q ↦ bijStep L q.1.1 q.2) (bijInit) Φ (2 * Φ.numVars)

private def bijDecider (L : BoolCSPLang) (Φ : BoolCSPInstance L) : Bool :=
  ((List.range Φ.clauses.length).all fun j ↦
    (List.finRange L.length).any fun i ↦
      decide (Φ.clauseRelIdx j = i.1) && (allBoolFuns L[i].1).any L[i].2) &&
  !((List.range Φ.numVars).any fun v ↦
    (bijReachMat L Φ).getD ((2 * v) * (2 * Φ.numVars) + (2 * v + 1)) false &&
    (bijReachMat L Φ).getD ((2 * v + 1) * (2 * Φ.numVars) + (2 * v)) false)

private lemma length_bijReachMat_aux (L : BoolCSPLang) (Φ : BoolCSPInstance L) :
    ∀ k, (iterUnary (fun q ↦ bijStep L q.1.1 q.2) bijInit Φ k).length =
      4 * Φ.numVars * Φ.numVars
  | 0 => by simp [iterUnary_zero, bijInit]
  | k + 1 => by simp [iterUnary_succ, bijStep]

private lemma bijReachMat_spec (L : BoolCSPLang) (Φ : BoolCSPInstance L) :
    ∀ k (x y : Fin (2 * Φ.numVars)),
      (iterUnary (fun q ↦ bijStep L q.1.1 q.2) bijInit Φ k).getD
        (x.1 * (2 * Φ.numVars) + y.1) false = true ↔
        Relation.ReachesWithin (fun u w : Fin (2 * Φ.numVars) ↦ bijEdgeBool L Φ u.1 w.1 = true)
          k x y := by
  let R : Fin (2 * Φ.numVars) → Fin (2 * Φ.numVars) → Prop :=
    fun u w ↦ bijEdgeBool L Φ u.1 w.1 = true
  have hidx_lt : ∀ u w : Fin (2 * Φ.numVars), u.1 * (2 * Φ.numVars) + w.1 <
      4 * Φ.numVars * Φ.numVars := fun u w ↦ by
    have hu := u.isLt; have hw := w.isLt
    calc u.1 * (2 * Φ.numVars) + w.1 < u.1 * (2 * Φ.numVars) + 2 * Φ.numVars := by omega
      _ = (u.1 + 1) * (2 * Φ.numVars) := by ring
      _ ≤ (2 * Φ.numVars) * (2 * Φ.numVars) := Nat.mul_le_mul_right _ hu
      _ = 4 * Φ.numVars * Φ.numVars := by ring
  have hdiv : ∀ u w : Fin (2 * Φ.numVars),
      (u.1 * (2 * Φ.numVars) + w.1) / (2 * Φ.numVars) = u.1 := fun u w ↦ by
    have hpos : 0 < 2 * Φ.numVars := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt w.isLt, Nat.zero_add]
  have hmod : ∀ u w : Fin (2 * Φ.numVars),
      (u.1 * (2 * Φ.numVars) + w.1) % (2 * Φ.numVars) = w.1 := fun u w ↦ by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.isLt]
  intro k
  induction k with
  | zero =>
    intro x y
    simp only [iterUnary_zero, bijInit, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hidx_lt x y),
      List.getElem_range, Option.map_some, Option.getD_some, hdiv x y, hmod x y,
      decide_eq_true_eq, Relation.reachesWithin_zero, Fin.ext_iff]
  | succ k ih =>
    intro x y
    rw [iterUnary_succ]
    change (bijStep L Φ (iterUnary (fun q ↦ bijStep L q.1.1 q.2) bijInit Φ k)).getD
        (x.1 * (2 * Φ.numVars) + y.1) false = true ↔
      Relation.ReachesWithin R (k + 1) x y
    rw [bijStep_def]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hidx_lt x y),
      List.getElem_range, Option.map_some, Option.getD_some, hdiv x y, hmod x y,
      Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    rw [Relation.reachesWithin_add R k 1 x y]
    constructor
    · rintro (h | ⟨z, hz, hm, he⟩)
      · exact ⟨y, (ih x y).mp (by simpa [List.getD_eq_getElem?_getD] using h),
          (Relation.reachesWithin_one R y y).mpr (Or.inl rfl)⟩
      · exact ⟨⟨z, hz⟩, (ih x ⟨z, hz⟩).mp (by simpa [List.getD_eq_getElem?_getD] using hm),
          (Relation.reachesWithin_one R ⟨z, hz⟩ y).mpr (Or.inr he)⟩
    · rintro ⟨w, hxw, hwy⟩
      rw [Relation.reachesWithin_one] at hwy
      rcases hwy with rfl | hwy
      · left; simpa [List.getD_eq_getElem?_getD] using (ih x w).mpr hxw
      · right
        refine ⟨w.1, w.isLt, ?_, hwy⟩
        simpa [List.getD_eq_getElem?_getD] using (ih x w).mpr hxw

private lemma twoSat_exists_assignment_of_no_cycle {n : ℕ}
    (G : (Fin n × Bool) → (Fin n × Bool) → Prop)
    (hskew : ∀ u a w c, G (u, a) (w, c) → G (w, !c) (u, !a))
    (hnocyc : ∀ v : Fin n,
      ¬ (Relation.ReflTransGen G (v, false) (v, true) ∧
         Relation.ReflTransGen G (v, true) (v, false))) :
    ∃ τ : Fin n → Bool, ∀ u a w c, G (u, a) (w, c) → τ u = a → τ w = c := by
  classical
  let undCount (R : (Fin n × Bool) → (Fin n × Bool) → Prop) : ℕ :=
    (Finset.univ.filter fun v : Fin n ↦
      ¬ Relation.ReflTransGen R (v, false) (v, true) ∧
      ¬ Relation.ReflTransGen R (v, true) (v, false)).card
  suffices h : ∀ k : ℕ, ∀ R : (Fin n × Bool) → (Fin n × Bool) → Prop,
      undCount R = k →
      (∀ u a w c, R (u, a) (w, c) → R (w, !c) (u, !a)) →
      (∀ v : Fin n, ¬ (Relation.ReflTransGen R (v, false) (v, true) ∧
        Relation.ReflTransGen R (v, true) (v, false))) →
      ∃ τ : Fin n → Bool, ∀ u a w c, R (u, a) (w, c) → τ u = a → τ w = c from
    h (undCount G) G rfl hskew hnocyc
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
  intro R hk hRskew hRnocyc
  by_cases h0 : k = 0
  · subst h0
    have hforced : ∀ v : Fin n,
        Relation.ReflTransGen R (v, false) (v, true) ∨
        Relation.ReflTransGen R (v, true) (v, false) := by
      intro v
      by_contra hnot; push Not at hnot
      have hm : v ∈ Finset.univ.filter fun u : Fin n ↦
          ¬ Relation.ReflTransGen R (u, false) (u, true) ∧
          ¬ Relation.ReflTransGen R (u, true) (u, false) := by
        simp [Finset.mem_filter, hnot]
      have hpos : 0 < undCount R := Finset.card_pos.mpr ⟨v, hm⟩
      omega
    have hskewStar : ∀ p q, Relation.ReflTransGen R p q →
        Relation.ReflTransGen R (q.1, !q.2) (p.1, !p.2) := by
      intro p q hpq; induction hpq with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih => exact (Relation.ReflTransGen.single (hRskew _ _ _ _ hbc)).trans ih
    let τ : Fin n → Bool := fun v ↦ decide (Relation.ReflTransGen R (v, false) (v, true))
    refine ⟨τ, fun u a w c huw hua ↦ ?_⟩
    have huaStar : Relation.ReflTransGen R (u, !a) (u, a) := by
      cases a
      · rcases hforced u with hft | htf
        · exfalso; simp [τ, hft] at hua
        · exact htf
      · simpa [τ] using hua
    have hwc : Relation.ReflTransGen R (w, !c) (w, c) :=
      (hskewStar _ _ (Relation.ReflTransGen.single huw)).trans
        (huaStar.trans (Relation.ReflTransGen.single huw))
    cases c
    · by_contra hwt
      have htw : Relation.ReflTransGen R (w, false) (w, true) := by simpa [τ] using hwt
      exact hRnocyc w ⟨htw, hwc⟩
    · simpa [τ] using hwc
  · have hpos : 0 < undCount R := by omega
    rcases Finset.card_pos.mp hpos with ⟨v₀, hv₀⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
    rcases hv₀ with ⟨hnoFT, hnoTF⟩
    let R' : (Fin n × Bool) → (Fin n × Bool) → Prop :=
      fun p q ↦ R p q ∨ (p = (v₀, false) ∧ q = (v₀, true))
    have hR'skew : ∀ u a w c, R' (u, a) (w, c) → R' (w, !c) (u, !a) := by
      intro u a w c hr; rcases hr with hr | ⟨h1, h2⟩
      · exact Or.inl (hRskew u a w c hr)
      · cases h1; cases h2; exact Or.inr ⟨rfl, rfl⟩
    have hsplit : ∀ p q, Relation.ReflTransGen R' p q →
        Relation.ReflTransGen R p q ∨
          (Relation.ReflTransGen R p (v₀, false) ∧ Relation.ReflTransGen R (v₀, true) q) := by
      intro p q hpq; induction hpq with
      | refl => exact Or.inl Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        rcases ih with hbR | ⟨hpv, hvb⟩
        · rcases hbc with hbcR | ⟨rfl, rfl⟩
          · exact Or.inl (hbR.tail hbcR)
          · exact Or.inr ⟨hbR, Relation.ReflTransGen.refl⟩
        · rcases hbc with hbcR | ⟨rfl, rfl⟩
          · exact Or.inr ⟨hpv, hvb.tail hbcR⟩
          · exact False.elim (hnoTF hvb)
    have hR'nocyc : ∀ v : Fin n, ¬ (Relation.ReflTransGen R' (v, false) (v, true) ∧
        Relation.ReflTransGen R' (v, true) (v, false)) := by
      rintro v ⟨hft, htf⟩
      rcases hsplit _ _ hft with hftR | ⟨h1, h2⟩ <;> rcases hsplit _ _ htf with htfR | ⟨h3, h4⟩
      · exact hRnocyc v ⟨hftR, htfR⟩
      · exact hnoTF (h4.trans (hftR.trans h3))
      · exact hnoTF (h2.trans (htfR.trans h1))
      · exact hnoTF (h2.trans h3)
    have hmono : ∀ p q, Relation.ReflTransGen R p q → Relation.ReflTransGen R' p q := by
      intro p q hpq; induction hpq with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail (Or.inl hbc)
    have hsub : (Finset.univ.filter fun v : Fin n ↦
          ¬ Relation.ReflTransGen R' (v, false) (v, true) ∧
          ¬ Relation.ReflTransGen R' (v, true) (v, false)) ⊂
        (Finset.univ.filter fun v : Fin n ↦
          ¬ Relation.ReflTransGen R (v, false) (v, true) ∧
          ¬ Relation.ReflTransGen R (v, true) (v, false)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨fun h ↦ hv.1 (hmono _ _ h), fun h ↦ hv.2 (hmono _ _ h)⟩
      · have hm : v₀ ∈ Finset.univ.filter fun v : Fin n ↦
            ¬ Relation.ReflTransGen R (v, false) (v, true) ∧
            ¬ Relation.ReflTransGen R (v, true) (v, false) := by
          simp [Finset.mem_filter, hnoFT, hnoTF]
        rw [← heq] at hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm.1 (Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
    have hlt : undCount R' < k := hk ▸ Finset.card_lt_card hsub
    rcases ih (undCount R') hlt R' rfl hR'skew hR'nocyc with ⟨τ, hτ⟩
    exact ⟨τ, fun u a w c hr ↦ hτ u a w c (Or.inl hr)⟩

private lemma computableInPolyTime_bijEdgeBool (L : BoolCSPLang) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeBoolCSP L) unaryUnit) unaryUnit) encodeBool
      (fun q ↦ bijEdgeBool L q.1.1 q.1.2 q.2) := by
  let enc0 := encodeProdList (encodeBoolCSP L) unaryUnit
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hΦ : ComputableInPolyTime enc2 (encodeBoolCSP L)
      (fun q : ((BoolCSPInstance L × ℕ) × ℕ) × ℕ ↦ q.1.1.1) :=
    ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      (computableInPolyTime_fst _ _)
  have hx : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((BoolCSPInstance L × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      (computableInPolyTime_snd _ _)
  have hy : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((BoolCSPInstance L × ℕ) × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  have hj : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((BoolCSPInstance L × ℕ) × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd _ _
  have hdiv2 : ∀ f : ((BoolCSPInstance L × ℕ) × ℕ) × ℕ → ℕ,
      ComputableInPolyTime enc2 unaryUnit f →
      ComputableInPolyTime enc2 unaryUnit (fun q ↦ f q / 2) := fun f hf ↦
    (hf.prodMk (computableInPolyTime_const enc2 unaryUnit 2)).comp computableInPolyTime_div_unary
  have hmod1 : ∀ f : ((BoolCSPInstance L × ℕ) × ℕ) × ℕ → ℕ,
      ComputableInPolyTime enc2 unaryUnit f →
      ComputableInPolyTime enc2 encodeBool (fun q ↦ decide (f q % 2 = 1)) := fun f hf ↦
    (((hf.prodMk (computableInPolyTime_const enc2 unaryUnit 2)).comp
      computableInPolyTime_mod_unary).prodMk (computableInPolyTime_const enc2 unaryUnit 1)).comp
      computableInPolyTime_eq_unary
  have hbound : ComputableInPolyTime enc1 unaryUnit
      (fun q : (BoolCSPInstance L × ℕ) × ℕ ↦ q.1.1.clauses.length) :=
    ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      (computableInPolyTime_numClauses_csp L)
  refine (hbound.exists_lt (P := fun q ↦
      (List.finRange L.length).any fun i ↦
        decide (q.1.1.1.clauseRelIdx q.2 = i.1) &&
          (List.finRange L[i].1).any fun s ↦
            (List.finRange L[i].1).any fun t ↦
              decide (q.1.1.1.clauseArg q.2 s.1 = q.1.1.2 / 2) &&
              decide (q.1.1.1.clauseArg q.2 t.1 = q.1.2 / 2) &&
              (allBoolFuns L[i].1).all fun a ↦
                !(L[i].2 a && decide (a s = decide (q.1.1.2 % 2 = 1))) ||
                  decide (a t = decide (q.1.2 % 2 = 1))) ?_).of_eq fun _ ↦ rfl
  refine computableInPolyTime_any_fixed (List.finRange L.length) _ fun i _ ↦ ?_
  have hrel := (hΦ.prodMk hj).comp (computableInPolyTime_clauseRelIdx L)
  have heqi := (hrel.prodMk (computableInPolyTime_const enc2 unaryUnit i.1)).comp
    computableInPolyTime_eq_unary
  refine heqi.and (computableInPolyTime_any_fixed (List.finRange L[i].1) _ fun s _ ↦ ?_)
  refine computableInPolyTime_any_fixed (List.finRange L[i].1) _ fun t _ ↦ ?_
  have hargs := (((hΦ.prodMk hj).comp (computableInPolyTime_clauseArg L s.1)).prodMk
    (hdiv2 _ hx)).comp computableInPolyTime_eq_unary
  have hargt := (((hΦ.prodMk hj).comp (computableInPolyTime_clauseArg L t.1)).prodMk
    (hdiv2 _ hy)).comp computableInPolyTime_eq_unary
  refine (hargs.and hargt).and (computableInPolyTime_all_fixed (allBoolFuns L[i].1) _ fun a _ ↦ ?_)
  have hlhs := (computableInPolyTime_const enc2 encodeBool (L[i].2 a)).and
    (((hmod1 _ hx).beq_bool (computableInPolyTime_const enc2 encodeBool (a s))))
  have hrhs := (hmod1 _ hy).beq_bool (computableInPolyTime_const enc2 encodeBool (a t))
  exact (hlhs.not.or hrhs).of_eq fun q ↦ by simp [Bool.beq_eq_decide_eq, eq_comm]

/-- Polynomial-time solvability for bijunctive constraint languages (`IsBijunctiveLang L`). -/
theorem inP_cspLanguage_of_isBijunctive {L : BoolCSPLang} (hL : IsBijunctiveLang L) :
    InP (encodeBoolCSP L) (cspLanguage L) := by
  let step : (BoolCSPInstance L × ℕ) × List Bool → List Bool := fun q ↦ bijStep L q.1.1 q.2
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeBoolCSP L) unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let enc :=
      encodeProdList (encodeProdList (encodeBoolCSP L) unaryUnit) (id : List Bool → List Bool)
    have hΦ : ComputableInPolyTime enc (encodeBoolCSP L) (fun q ↦ q.1.1) :=
      (computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)
    have h2n : ComputableInPolyTime enc unaryUnit (fun q ↦ 2 * q.1.1.numVars) :=
      ((computableInPolyTime_const enc unaryUnit 2).prodMk
        (hΦ.comp (computableInPolyTime_numVars_csp L))).comp computableInPolyTime_mul_unary
    have h4n2 : ComputableInPolyTime enc unaryUnit (fun q ↦ 4 * q.1.1.numVars * q.1.1.numVars) :=
      (((computableInPolyTime_const enc unaryUnit 4).prodMk
        (hΦ.comp (computableInPolyTime_numVars_csp L))).comp
        computableInPolyTime_mul_unary).prodMk
        (hΦ.comp (computableInPolyTime_numVars_csp L)) |>.comp
        computableInPolyTime_mul_unary
    refine (h4n2.build_bool_list (f := fun p ↦
      let x := p.2 / (2 * p.1.1.1.numVars)
      let y := p.2 % (2 * p.1.1.1.numVars)
      p.1.2.getD p.2 false || (List.range (2 * p.1.1.1.numVars)).any fun z ↦
        p.1.2.getD (x * (2 * p.1.1.1.numVars) + z) false && bijEdgeBool L p.1.1.1 z y) ?_).of_eq
      fun _ ↦ rfl
    let enc' := encodeProdList enc unaryUnit
    have hΦ' := (computableInPolyTime_fst enc unaryUnit).comp hΦ
    have hM' : ComputableInPolyTime enc' (id : List Bool → List Bool) (fun p ↦ p.1.2) :=
      (computableInPolyTime_fst enc unaryUnit).comp (computableInPolyTime_snd _ _)
    have hidx := computableInPolyTime_snd enc unaryUnit
    have h2n' := (computableInPolyTime_fst enc unaryUnit).comp h2n
    have hx := (hidx.prodMk h2n').comp computableInPolyTime_div_unary
    have hy := (hidx.prodMk h2n').comp computableInPolyTime_mod_unary
    have hcur := (hM'.prodMk hidx).comp computableInPolyTime_list_getD
    have hany : ComputableInPolyTime enc' encodeBool (fun p ↦
        (List.range (2 * p.1.1.1.numVars)).any fun z ↦
          p.1.2.getD (p.2 / (2 * p.1.1.1.numVars) * (2 * p.1.1.1.numVars) + z) false &&
            bijEdgeBool L p.1.1.1 z (p.2 % (2 * p.1.1.1.numVars))) := by
      refine (h2n'.exists_lt (P := fun q ↦
          q.1.1.2.getD (q.1.2 / (2 * q.1.1.1.1.numVars) * (2 * q.1.1.1.1.numVars) + q.2) false &&
            bijEdgeBool L q.1.1.1.1 q.2 (q.1.2 % (2 * q.1.1.1.1.numVars))) ?_).of_eq fun _ ↦ rfl
      have hz := computableInPolyTime_snd enc' unaryUnit
      have hm := (computableInPolyTime_fst enc' unaryUnit).comp hM'
      have hpos := (((((computableInPolyTime_fst _ _).comp hx).prodMk
        ((computableInPolyTime_fst _ _).comp h2n')).comp computableInPolyTime_mul_unary).prodMk
        hz).comp computableInPolyTime_add_unary
      have hread := (hm.prodMk hpos).comp computableInPolyTime_list_getD
      have hedge := (((((computableInPolyTime_fst _ _).comp hΦ').prodMk hz).prodMk
        ((computableInPolyTime_fst _ _).comp hy))).comp (computableInPolyTime_bijEdgeBool L)
      exact hread.and hedge
    exact hcur.or hany
  have hinit : ComputableInPolyTime (encodeBoolCSP L) (id : List Bool → List Bool) bijInit := by
    have h2n := ((computableInPolyTime_const (encodeBoolCSP L) unaryUnit 2).prodMk
      (computableInPolyTime_numVars_csp L)).comp computableInPolyTime_mul_unary
    have h4n2 := (((computableInPolyTime_const (encodeBoolCSP L) unaryUnit 4).prodMk
      (computableInPolyTime_numVars_csp L)).comp computableInPolyTime_mul_unary).prodMk
      (computableInPolyTime_numVars_csp L) |>.comp computableInPolyTime_mul_unary
    refine (h4n2.build_bool_list (f := fun p ↦
      decide (p.2 / (2 * p.1.numVars) = p.2 % (2 * p.1.numVars))) ?_).of_eq fun _ ↦ rfl
    have hidx := computableInPolyTime_snd (encodeBoolCSP L) unaryUnit
    have h2n' := (computableInPolyTime_fst (encodeBoolCSP L) unaryUnit).comp h2n
    exact ((hidx.prodMk h2n').comp computableInPolyTime_div_unary |>.prodMk
      ((hidx.prodMk h2n').comp computableInPolyTime_mod_unary)).comp computableInPolyTime_eq_unary
  have h2n_csp := ((computableInPolyTime_const (encodeBoolCSP L) unaryUnit 2).prodMk
    (computableInPolyTime_numVars_csp L)).comp computableInPolyTime_mul_unary
  have hreach : ComputableInPolyTime (encodeBoolCSP L) (id : List Bool → List Bool)
      (bijReachMat L) :=
    h2n_csp.iterate_unary hinit hstep (Polynomial.C 4 * Polynomial.X * Polynomial.X) fun Φ k _ ↦ by
      rw [length_bijReachMat_aux]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hn := length_encodeBoolCSP_ge_vars L Φ
      calc 4 * Φ.numVars * Φ.numVars ≤ 4 * (encodeBoolCSP L Φ).length * Φ.numVars :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hn)
        _ ≤ 4 * (encodeBoolCSP L Φ).length * (encodeBoolCSP L Φ).length :=
            Nat.mul_le_mul_left _ hn
  have hneClauses : ComputableInPolyTime (encodeBoolCSP L) encodeBool (fun Φ ↦
      (List.range Φ.clauses.length).all fun j ↦ (List.finRange L.length).any fun i ↦
        decide (Φ.clauseRelIdx j = i.1) && (allBoolFuns L[i].1).any L[i].2) := by
    refine ((computableInPolyTime_numClauses_csp L).forall_lt (P := fun p ↦
        (List.finRange L.length).any fun i ↦
          decide (p.1.clauseRelIdx p.2 = i.1) && (allBoolFuns L[i].1).any L[i].2) ?_).of_eq
      fun _ ↦ rfl
    refine computableInPolyTime_any_fixed (List.finRange L.length) _ fun i _ ↦ ?_
    have heqi := ((computableInPolyTime_clauseRelIdx L).prodMk
      (computableInPolyTime_const _ unaryUnit i.1)).comp computableInPolyTime_eq_unary
    exact heqi.and (computableInPolyTime_const _ encodeBool ((allBoolFuns L[i].1).any L[i].2))
  have hnoCyc : ComputableInPolyTime (encodeBoolCSP L) encodeBool (fun Φ ↦
      !((List.range Φ.numVars).any fun v ↦
        (bijReachMat L Φ).getD ((2 * v) * (2 * Φ.numVars) + (2 * v + 1)) false &&
        (bijReachMat L Φ).getD ((2 * v + 1) * (2 * Φ.numVars) + (2 * v)) false)) := by
    refine (((computableInPolyTime_numVars_csp L).exists_lt (P := fun p ↦
        (bijReachMat L p.1).getD ((2 * p.2) * (2 * p.1.numVars) + (2 * p.2 + 1)) false &&
        (bijReachMat L p.1).getD ((2 * p.2 + 1) * (2 * p.1.numVars) + (2 * p.2)) false)
        ?_).not).of_eq fun _ ↦ rfl
    let enc' := encodeProdList (encodeBoolCSP L) unaryUnit
    have hM := (computableInPolyTime_fst (encodeBoolCSP L) unaryUnit).comp hreach
    have h2n' := (computableInPolyTime_fst (encodeBoolCSP L) unaryUnit).comp h2n_csp
    have hv := computableInPolyTime_snd (encodeBoolCSP L) unaryUnit
    have h2v := ((computableInPolyTime_const enc' unaryUnit 2).prodMk hv).comp
      computableInPolyTime_mul_unary
    have h2v1 := (h2v.prodMk (computableInPolyTime_const enc' unaryUnit 1)).comp
      computableInPolyTime_add_unary
    have hFT := (hM.prodMk (((h2v.prodMk h2n').comp computableInPolyTime_mul_unary).prodMk
      h2v1 |>.comp computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
    have hTF := (hM.prodMk (((h2v1.prodMk h2n').comp computableInPolyTime_mul_unary).prodMk
      h2v |>.comp computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
    exact hFT.and hTF
  refine inP_iff.mpr ⟨bijDecider L, fun Φ ↦ ?_, hneClauses.and hnoCyc⟩
  simp only [mem_cspLanguage_iff, BoolCSPInstance.isSatisfiable_def,
    BoolCSPInstance.satisfies_def, bijDecider, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', List.any_eq_false, not_and]
  let R : Fin (2 * Φ.numVars) → Fin (2 * Φ.numVars) → Prop :=
    fun u w ↦ bijEdgeBool L Φ u.1 w.1 = true
  have hcard : Fintype.card (Fin (2 * Φ.numVars)) - 1 ≤ 2 * Φ.numVars := by
    simp only [Fintype.card_fin]; omega
  have hreach_iff : ∀ u w : Fin (2 * Φ.numVars),
      (bijReachMat L Φ).getD (u.1 * (2 * Φ.numVars) + w.1) false = true ↔
        Relation.ReflTransGen R u w := fun u w ↦ by
    rw [bijReachMat, bijReachMat_spec]
    exact ⟨fun h ↦ h.reflTransGen, fun h ↦
      ((Relation.reachesWithin_card_sub_one_iff_reflTransGen u w).mpr h).mono_steps hcard⟩
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun j hj ↦ ?_, fun v hv hft htf ↦ ?_⟩
    · simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨(Φ.clauses[j]'hj).1, by rw [BoolCSPInstance.clauseRelIdx_def]; simp [hj],
        τ ∘ (Φ.clauses[j]'hj).2, mem_allBoolFuns _, hτ _ (List.getElem_mem hj)⟩
    · let uF : Fin (2 * Φ.numVars) := ⟨2 * v, by omega⟩
      let uT : Fin (2 * Φ.numVars) := ⟨2 * v + 1, by omega⟩
      have hstepSound : ∀ x y : Fin (2 * Φ.numVars), R x y →
          τ ⟨x.1 / 2, by omega⟩ = decide (x.1 % 2 = 1) →
          τ ⟨y.1 / 2, by omega⟩ = decide (y.1 % 2 = 1) := by
        intro x y hxy hx
        rcases bijEdgeBool_eq_true_iff.mp hxy with ⟨j, hj, s, t, hs, ht, ha⟩
        have hsat := hτ _ (List.getElem_mem hj)
        have h1 : τ ((Φ.clauses[j]'hj).2 s) = decide (x.1 % 2 = 1) := by
          have : (Φ.clauses[j]'hj).2 s = ⟨x.1 / 2, by omega⟩ := Fin.ext hs
          rwa [this]
        have h2 := ha (τ ∘ (Φ.clauses[j]'hj).2) hsat h1
        have : (Φ.clauses[j]'hj).2 t = ⟨y.1 / 2, by omega⟩ := Fin.ext ht
        rwa [← this]
      have hpathSound : ∀ x y : Fin (2 * Φ.numVars), Relation.ReflTransGen R x y →
          τ ⟨x.1 / 2, by omega⟩ = decide (x.1 % 2 = 1) →
          τ ⟨y.1 / 2, by omega⟩ = decide (y.1 % 2 = 1) := by
        intro x y hxy; induction hxy with
        | refl => exact id
        | tail _ hbc ih => exact fun h ↦ hstepSound _ _ hbc (ih h)
      have hFT' : Relation.ReflTransGen R uF uT :=
        (hreach_iff uF uT).mp (by simpa [uF, uT] using hft)
      have hTF' : Relation.ReflTransGen R uT uF :=
        (hreach_iff uT uF).mp (by simpa [uF, uT] using htf)
      have h1 : (2 * v) / 2 = v := by omega
      have h2 : (2 * v + 1) / 2 = v := by omega
      cases hτv : τ ⟨v, hv⟩
      · have := hpathSound uF uT hFT' (by simp [uF, h1, hτv])
        simp [uT, h2, hτv] at this
      · have := hpathSound uT uF hTF' (by simp [uT, h2, hτv])
        simp [uF, h1, hτv] at this
  · rintro ⟨hneC, hnoC⟩
    have hcl_ne : ∀ j (hj : j < Φ.clauses.length),
        ∃ y : Fin L[(Φ.clauses[j]'hj).1].1 → Bool, L[(Φ.clauses[j]'hj).1].2 y = true := by
      intro j hj
      have hj' := hneC j hj
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hj'
      rcases hj' with ⟨i, hi, y, _, hy⟩
      rw [BoolCSPInstance.clauseRelIdx_def] at hi
      simp only [hj, ↓reduceDIte] at hi
      have hi' : (Φ.clauses[j]'hj).1 = i := Fin.ext hi
      let jIdx : Fin L.length := (Φ.clauses[j]'hj).1
      change ∃ y : Fin L[jIdx].1 → Bool, L[jIdx].2 y = true
      have hjIdx : jIdx = i := hi'
      subst hjIdx
      exact ⟨y, hy⟩
    let code (p : Fin Φ.numVars × Bool) : Fin (2 * Φ.numVars) :=
      ⟨2 * p.1.1 + if p.2 then 1 else 0, by
        have := p.1.isLt
        cases p.2
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
        · simp only [↓reduceIte]; omega⟩
    let G : (Fin Φ.numVars × Bool) → (Fin Φ.numVars × Bool) → Prop :=
      fun p q ↦ bijEdgeBool L Φ (code p).1 (code q).1 = true
    have hdiv : ∀ v : Fin Φ.numVars, ∀ b : Bool, (code (v, b)).1 / 2 = v.1 := fun v b ↦ by
      cases b
      · simp [code]
      · simp [code]; omega
    have hmod : ∀ v : Fin Φ.numVars, ∀ b : Bool, decide ((code (v, b)).1 % 2 = 1) = b :=
      fun v b ↦ by
        have hm1 : (2 * v.1 + 1) % 2 = 1 := by omega
        cases b <;> simp [code, hm1]
    have hskew : ∀ u a w c, G (u, a) (w, c) → G (w, !c) (u, !a) := by
      intro u a w c huv
      rcases bijEdgeBool_eq_true_iff.mp huv with ⟨j, hj, s, t, hs, ht, ha⟩
      refine bijEdgeBool_eq_true_iff.mpr ⟨j, hj, t, s, by simpa [hdiv] using ht,
        by simpa [hdiv] using hs, fun y hy hyt ↦ ?_⟩
      rw [hmod] at hyt ⊢
      by_contra hys
      have := ha y hy (by rw [hmod]; cases a <;> cases hys' : y s <;> simp_all)
      rw [hmod] at this
      cases c <;> simp_all
    have hlift : ∀ p q, Relation.ReflTransGen G p q →
        Relation.ReflTransGen R (code p) (code q) := fun p q h ↦ by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail hbc
    have hnocycG : ∀ v : Fin Φ.numVars, ¬ (Relation.ReflTransGen G (v, false) (v, true) ∧
        Relation.ReflTransGen G (v, true) (v, false)) := by
      rintro v ⟨hft, htf⟩
      have h1 := (hreach_iff (code (v, false)) (code (v, true))).mpr (hlift _ _ hft)
      have h2 := (hreach_iff (code (v, true)) (code (v, false))).mpr (hlift _ _ htf)
      exact hnoC v v.isLt (by simpa [code] using h1) (by simpa [code] using h2)
    rcases twoSat_exists_assignment_of_no_cycle G hskew hnocycG with ⟨τ, hτ⟩
    refine ⟨τ, fun c hc ↦ ?_⟩
    rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
    refine mem_of_pair_proj_of_isBijunctive
      ((isBijunctiveLang_iff.mp hL) L[(Φ.clauses[j]'hj).1] (List.getElem_mem _))
      (hcl_ne j hj) (τ ∘ (Φ.clauses[j]'hj).2) fun s t ↦ ?_
    by_contra hnone; push Not at hnone
    let u := (Φ.clauses[j]'hj).2 s
    let w := (Φ.clauses[j]'hj).2 t
    have hedge : G (u, τ u) (w, !(τ w)) := by
      refine bijEdgeBool_eq_true_iff.mpr ⟨j, hj, s, t, by simp [hdiv, u], by simp [hdiv, w],
        fun a ha has ↦ ?_⟩
      rw [hmod] at has ⊢
      by_contra hnot
      have hat : a t = τ w := by cases h1 : a t <;> cases h2 : τ w <;> simp_all
      exact hnone a ha has hat
    have hbad := hτ u (τ u) w (!(τ w)) hedge rfl
    cases h : τ w <;> simp [h] at hbad

/-! ### Section 6: Non-Degenerate Separating Witnesses for the Six Tractable Classes -/

/-- Non-degenerate witness inhabiting `IsZeroValidLang` that is not `1`-valid. -/
private theorem witness_isZeroValidLang :
    ∃ L : BoolCSPLang, L ≠ [] ∧ IsZeroValidLang L ∧ ¬ IsOneValidLang L :=
  ⟨[⟨1, fun x ↦ !(x 0)⟩], by simp,
    isZeroValidLang_iff.mpr
      (fun g hg ↦ by simp only [List.mem_singleton] at hg; subst hg; rfl),
    (fun h ↦ by cases (isOneValidLang_iff.mp h) _ List.mem_cons_self)⟩

/-- Non-degenerate witness inhabiting `IsOneValidLang` that is not `0`-valid. -/
private theorem witness_isOneValidLang :
    ∃ L : BoolCSPLang, L ≠ [] ∧ IsOneValidLang L ∧ ¬ IsZeroValidLang L :=
  ⟨[⟨1, fun x ↦ x 0⟩], by simp,
    isOneValidLang_iff.mpr
      (fun g hg ↦ by simp only [List.mem_singleton] at hg; subst hg; rfl),
    (fun h ↦ by cases (isZeroValidLang_iff.mp h) _ List.mem_cons_self)⟩

/-- Non-degenerate witness inhabiting `IsHornLang` that is neither `0`-valid nor `1`-valid. -/
private theorem witness_isHornLang :
    ∃ L : BoolCSPLang, L ≠ [] ∧ IsHornLang L ∧ ¬ IsZeroValidLang L ∧ ¬ IsOneValidLang L := by
  refine ⟨[⟨1, fun x ↦ x 0⟩, ⟨1, fun x ↦ !(x 0)⟩, ⟨3, fun x ↦ !(x 0 && x 1) || x 2⟩], by simp,
    ?_, (fun h ↦ by cases (isZeroValidLang_iff.mp h) _ List.mem_cons_self),
    (fun h ↦ by cases (isOneValidLang_iff.mp h) _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  rw [isHornLang_iff]
  rintro g hg x y hx hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · cases h1 : x 0 <;> cases h2 : y 0 <;> simp_all
  · cases h1 : x 0 <;> cases h2 : y 0 <;> simp_all
  · dsimp only at hx hy ⊢; revert hx hy; generalize x 0 = a0; generalize x 1 = a1
    generalize x 2 = a2; generalize y 0 = b0; generalize y 1 = b1; generalize y 2 = b2
    decide +revert

/-- Non-degenerate witness inhabiting `IsDualHornLang` that is neither `0`-valid nor `1`-valid. -/
private theorem witness_isDualHornLang :
    ∃ L : BoolCSPLang, L ≠ [] ∧ IsDualHornLang L ∧ ¬ IsZeroValidLang L ∧ ¬ IsOneValidLang L := by
  refine ⟨[⟨1, fun x ↦ x 0⟩, ⟨1, fun x ↦ !(x 0)⟩, ⟨3, fun x ↦ x 0 || x 1 || !(x 2)⟩], by simp,
    ?_, (fun h ↦ by cases (isZeroValidLang_iff.mp h) _ List.mem_cons_self),
    (fun h ↦ by cases (isOneValidLang_iff.mp h) _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  rw [isDualHornLang_iff]
  rintro g hg x y hx hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · cases h1 : x 0 <;> cases h2 : y 0 <;> simp_all
  · cases h1 : x 0 <;> cases h2 : y 0 <;> simp_all
  · dsimp only at hx hy ⊢; revert hx hy; generalize x 0 = a0; generalize x 1 = a1
    generalize x 2 = a2; generalize y 0 = b0; generalize y 1 = b1; generalize y 2 = b2
    decide +revert

/-- Non-degenerate witness inhabiting `IsBijunctiveLang` that is neither `0`-valid nor `1`-valid. -/
private theorem witness_isBijunctiveLang :
    ∃ L : BoolCSPLang, L ≠ [] ∧ IsBijunctiveLang L ∧
      ¬ IsZeroValidLang L ∧ ¬ IsOneValidLang L := by
  refine ⟨[⟨2, fun x ↦ x 0 || x 1⟩, ⟨2, fun x ↦ !(x 0) || !(x 1)⟩], by simp, ?_,
    (fun h ↦ by cases (isZeroValidLang_iff.mp h) _ List.mem_cons_self),
    (fun h ↦ by cases (isOneValidLang_iff.mp h) _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  rw [isBijunctiveLang_iff]
  rintro g hg x y z hx hy hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;>
    (dsimp only at hx hy hz ⊢; revert hx hy hz; generalize x 0 = a0; generalize x 1 = a1;
      generalize y 0 = b0; generalize y 1 = b1; generalize z 0 = c0; generalize z 1 = c1;
      decide +revert)

/-- Non-degenerate witness inhabiting `IsAffineLang` that is neither `0`-valid nor `1`-valid. -/
private theorem witness_isAffineLang :
    ∃ L : BoolCSPLang, L ≠ [] ∧ IsAffineLang L ∧ ¬ IsZeroValidLang L ∧ ¬ IsOneValidLang L := by
  refine ⟨[⟨3, fun x ↦ xor (xor (x 0) (x 1)) (x 2)⟩,
      ⟨3, fun x ↦ !(xor (xor (x 0) (x 1)) (x 2))⟩], by simp, ?_,
    (fun h ↦ by cases (isZeroValidLang_iff.mp h) _ List.mem_cons_self),
    (fun h ↦ by cases (isOneValidLang_iff.mp h) _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  rw [isAffineLang_iff]
  have h1 : ∀ a b c : Bool, xor (xor a b) c = true → c = !(xor a b) := by decide
  have h0 : ∀ a b c : Bool, !(xor (xor a b) c) = true → c = xor a b := by decide
  have hc1 : ∀ a0 a1 b0 b1 c0 c1 : Bool, xor (xor (xor (xor a0 b0) c0) (xor (xor a1 b1) c1))
      (xor (xor (!(xor a0 a1)) (!(xor b0 b1))) (!(xor c0 c1))) = true := by decide
  have hc0 : ∀ a0 a1 b0 b1 c0 c1 : Bool, !(xor (xor (xor (xor a0 b0) c0) (xor (xor a1 b1) c1))
      (xor (xor (xor a0 a1) (xor b0 b1)) (xor c0 c1))) = true := by decide
  rintro g hg x y z hx hy hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · dsimp only at hx hy hz ⊢; rw [h1 _ _ _ hx, h1 _ _ _ hy, h1 _ _ _ hz]; exact hc1 _ _ _ _ _ _
  · dsimp only at hx hy hz ⊢; rw [h0 _ _ _ hx, h0 _ _ _ hy, h0 _ _ _ hz]; exact hc0 _ _ _ _ _ _


end PaperLib.Computability.SchaeferHolantKernel
