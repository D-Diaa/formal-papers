module

public import PaperLib.Computability.ProofComplexity.InstantiationResolution.Refinement
import Mathlib.Data.List.GetD
import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Basic

/-!
# Existential Restriction Closure of `IRM`

This module proves that the `IRM` QBF proof calculus (Beyersdorff, Chew, and Janota, *ACM TOCT*
2019) is closed under existential restrictions, with line-count, clause-length, and metadata bounds
expressed in terms of the encoded derivation length, all under standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.restrict_irmDeriv`: existential restriction closure for `IRM` derivations,
  producing a restricted derivation with line-mapping, strict annotation refinement, and
  line-count/metadata bounds in terms of the encoded bit-length of the input derivation.

## References

* O. Beyersdorff, L. Chew, and M. Janota, "New resolution-based QBF calculi and their proof
  complexity", *ACM Transactions on Computation Theory* 11(4):26:1–26:42, 2019,
  doi:10.1145/3352155.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM


private theorem eraseDupsBy_sublist_ir {α : Type*} (r : α → α → Bool) (l : List α) :
    (l.eraseDupsBy r).Sublist l := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons] at hn
      rw [List.eraseDupsBy_cons]
      have hlt : (t.filter fun b ↦ decide (r b a = false)).length < n :=
        (List.length_filter_le _ _).trans_lt (by omega)
      exact ((ih _ hlt _ rfl).trans List.filter_sublist).cons_cons a

private theorem exists_index_filterMap_le {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length) {b : β}, f l[i] = some b →
      ∃ (j : ℕ) (hj : j < (l.filterMap f).length), j ≤ i ∧ (l.filterMap f)[j] = b
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: t, 0, _, b, hb => by
    simp only [List.getElem_cons_zero] at hb
    rw [List.filterMap_cons_some hb]
    exact ⟨0, Nat.zero_lt_succ _, le_rfl, rfl⟩
  | a :: t, i + 1, hi, b, hb => by
    simp only [List.getElem_cons_succ] at hb
    obtain ⟨j, hj, hji, hjb⟩ := exists_index_filterMap_le f t (Nat.lt_of_succ_lt_succ hi) hb
    cases hfa : f a with
    | none =>
      rw [List.filterMap_cons_none hfa]
      exact ⟨j, hj, Nat.le_succ_of_le hji, hjb⟩
    | some c =>
      rw [List.filterMap_cons_some hfa]
      exact ⟨j + 1, Nat.succ_lt_succ hj, Nat.succ_le_succ hji, hjb⟩

private theorem length_le_encList {α : Type*} (enc : α ↪ List Bool) :
    ∀ l : List α, l.length ≤ (encList enc l).length
  | [] => by simp
  | a :: t => by
    have ih := length_le_encList enc t
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]
    omega

private theorem length_mem_le_encList {α : Type*} (enc : α ↪ List Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → (enc a).length ≤ (encList enc l).length
  | [], _, h => by simp at h
  | x :: t, a, h => by
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | ht
    · omega
    · have ih := length_mem_le_encList enc ht; omega

private theorem length_flatMap_le_encList {α β : Type*} (enc : α ↪ List Bool) (f : α → List β)
    (hf : ∀ a, (f a).length ≤ (enc a).length) :
    ∀ l : List α, (l.flatMap f).length ≤ (encList enc l).length
  | [] => by simp
  | a :: t => by
    have ih := length_flatMap_le_encList enc f hf t
    have ha := hf a
    simp only [List.flatMap_cons, List.length_append, encList_cons, length_frame]
    omega

/-- Existential restriction closure for `IRM` derivations. Given a well-formed prenex CNF `Φ`,
an existential restriction `ρ`, and an `IRM` derivation `ls` of `Φ` with encoded bit-length
`L := (encList encIRMEntry ls).length`, produces an `IRM` derivation `out` of `Φ.restrict ρ`
and a line map `mapIdx` satisfying `out.length ≤ ls.length * (2 * L + 2)`, clause-length and
step-metadata bounds in terms of `L`, and strict annotation refinement (`AnnRefinesStrict`) with
target uniqueness (`AtMostOnePerTarget`) for every line of `ls` not satisfied by `ρ`. -/
theorem restrict_irmDeriv {Φ : PCNF} {ρ : ℕ → Option Bool}
    (hwf : Φ.WellFormed) (hρ : Φ.IsExistRestriction ρ)
    {ls : List (IRMClause × IRMStep)} (hderiv : IsIRMDeriv Φ ls) :
    let L := (encList encIRMEntry ls).length
    ∃ (out : List (IRMClause × IRMStep)) (mapIdx : ℕ → Option ℕ),
      IsIRMDeriv (Φ.restrict ρ) out ∧
      out.length ≤ ls.length * (2 * L + 2) ∧
      (∀ e ∈ out,
        e.1.length ≤ 2 * L ∧
        (∀ q ∈ e.1, (∃ e₀ ∈ ls, ∃ p₀ ∈ e₀.1, q.1 = p₀.1) ∧
          ∀ r ∈ q.2, ∃ e₀ ∈ ls, (∃ p₀ ∈ e₀.1, ∃ v₀, (r.1, v₀) ∈ p₀.2) ∨
            (∃ i₀ τ₀, e₀.2 = .inst i₀ τ₀ ∧ ∃ b₀, (r.1, b₀) ∈ τ₀)) ∧
        (match e.2 with
          | .axiomIdx a => ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ a ≤ a₀
          | .inst i τ => i < out.length ∧ (τ.map Prod.fst).Nodup ∧
              ∀ r ∈ τ, ∃ e₀ ∈ ls, (∃ p₀ ∈ e₀.1, ∃ v₀, (r.1, v₀) ∈ p₀.2) ∨
                (∃ i₀ τ₀, e₀.2 = .inst i₀ τ₀ ∧ ∃ b₀, (r.1, b₀) ∈ τ₀)
          | .merge i j₁ j₂ => i < out.length ∧ j₁ < 2 * L ∧ j₂ < 2 * L
          | .res i₁ i₂ j₁ j₂ => i₁ < out.length ∧ i₂ < out.length ∧ j₁ < 2 * L ∧ j₂ < 2 * L)) ∧
      ∀ (i : ℕ) (hi : i < ls.length),
        let C := (ls[i]).1
        (∃ p ∈ C, ρ p.1.1 = some p.1.2) ∨
        ∃ idx, mapIdx i = some idx ∧ ∃ (hidx : idx < out.length),
          (∀ q ∈ (out[idx]).1, ρ q.1.1 = none) ∧
          (∀ q ∈ (out[idx]).1, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2) ∧
          AtMostOnePerTarget (out[idx]).1 C := by
  intro L
  let Ekeys : Literal ℕ → Prop := fun l ↦ ∃ e₀ ∈ ls, ∃ p₀ ∈ e₀.1, l = p₀.1
  let Ukeys : ℕ → Prop := fun u ↦ ∃ e₀ ∈ ls, (∃ p₀ ∈ e₀.1, ∃ v₀, (u, v₀) ∈ p₀.2) ∨
    (∃ i₀ τ₀, e₀.2 = .inst i₀ τ₀ ∧ ∃ b₀, (u, b₀) ∈ τ₀)
  have hΦ'U : ∀ u, u ∈ (Φ.restrict ρ).univVars ↔ u ∈ Φ.univVars := by
    intro u
    rw [PCNF.univVars_restrict, List.mem_filter]
    refine ⟨And.left, fun hu ↦ ⟨hu, ?_⟩⟩
    cases h : ρ u with
    | none => simp
    | some b => exact absurd (hwf.disjoint_exist_univ (hρ u (by simp [h])) hu) id
  have hΦ'P : ∀ x, x ∈ Φ.existVars → ρ x = none →
      ∀ u, u ∈ Φ.univVars → ((Φ.restrict ρ).Precedes u x ↔ Φ.Precedes u x) := by
    intro x hxE hρx u huU
    have hρu : ρ u = none := by
      cases h : ρ u with
      | none => rfl
      | some b => exact absurd (hwf.disjoint_exist_univ (hρ u (by simp [h])) huU) id
    exact ⟨fun h ↦ (PCNF.precedes_of_precedes_restrict h).1,
      fun h ↦ PCNF.precedes_restrict_of_opposite hρu hρx (Or.inr ⟨huU, hxE⟩) hwf h⟩
  have hlenLs : ls.length ≤ L := length_le_encList encIRMEntry ls
  have hlenClause : ∀ e₀ ∈ ls, e₀.1.length ≤ L := fun e₀ he₀ ↦ by
    have h1 := length_mem_le_encList encIRMEntry he₀
    have h2 := length_le_encIRMClause e₀.1
    have h3 := length_encIRMEntry e₀
    omega
  have hwfΦ' : (Φ.restrict ρ).WellFormed := hwf.restrict ρ
  -- Step-by-step prefix induction
  have hprefix : ∀ (k : ℕ) (hk : k ≤ ls.length),
      ∃ (out : List (IRMClause × IRMStep)) (mapIdx : ℕ → Option ℕ),
        IsIRMDeriv (Φ.restrict ρ) out ∧
        out.length ≤ k * (2 * L + 2) ∧
        (∀ e ∈ out,
          e.1.length ≤ 2 * L ∧
          (∀ q ∈ e.1, Ekeys q.1 ∧ ∀ r ∈ q.2, Ukeys r.1) ∧
          (match e.2 with
            | .axiomIdx a => ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ a ≤ a₀
            | .inst i τ => i < out.length ∧ (τ.map Prod.fst).Nodup ∧ ∀ r ∈ τ, Ukeys r.1
            | .merge i j₁ j₂ => i < out.length ∧ j₁ < 2 * L ∧ j₂ < 2 * L
            | .res i₁ i₂ j₁ j₂ => i₁ < out.length ∧ i₂ < out.length ∧ j₁ < 2 * L ∧ j₂ < 2 * L)) ∧
        ∀ (i : ℕ) (hi : i < k),
          let C := (ls[i]'(hi.trans_le hk)).1
          (∃ p ∈ C, ρ p.1.1 = some p.1.2) ∨
          ∃ idx, mapIdx i = some idx ∧ ∃ (hidx : idx < out.length),
            (∀ q ∈ (out[idx]).1, ρ q.1.1 = none) ∧
            (∀ q ∈ (out[idx]).1, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2) ∧
            AtMostOnePerTarget (out[idx]).1 C := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨[], fun _ ↦ none, fun _ hp ↦ by simp at hp, by simp, fun _ he ↦ by simp at he,
        fun _ hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨out, mapIdx, hout, houtLen, houtMeta, hspec⟩ := ih (Nat.le_of_succ_le hk)
      have hkLt : k < ls.length := hk
      have hmem : (ls[k], k) ∈ ls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkLt]
      have hs := hderiv _ hmem
      have hwfK := hderiv.clauseWfB hkLt
      set C := (ls[k]).1
      have hCLen : C.length ≤ L := hlenClause _ (List.getElem_mem hkLt)
      -- Helper to lift `houtMeta` across an appended suffix of length `s`
      have hmetaExtend : ∀ (out' : List (IRMClause × IRMStep)) (hle : out.length ≤ out'.length),
          (∀ (i : ℕ) (hi : i < out.length), out'[i]'(hi.trans_le hle) = out[i]) →
          ∀ (i : ℕ) (hi : i < out.length),
            let e := out'[i]'(hi.trans_le hle)
            e.1.length ≤ 2 * L ∧
            (∀ q ∈ e.1, Ekeys q.1 ∧ ∀ r ∈ q.2, Ukeys r.1) ∧
            (match e.2 with
              | .axiomIdx a => ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ a ≤ a₀
              | .inst j τ => j < out'.length ∧ (τ.map Prod.fst).Nodup ∧ ∀ r ∈ τ, Ukeys r.1
              | .merge j j₁ j₂ => j < out'.length ∧ j₁ < 2 * L ∧ j₂ < 2 * L
              | .res j₁ j₂ k₁ k₂ => j₁ < out'.length ∧ j₂ < out'.length ∧ k₁ < 2 * L ∧ k₂ < 2 * L)
        := fun out' hle hpre i hi ↦ by
          dsimp only
          rw [hpre i hi]
          obtain ⟨hl, hm, hstep⟩ := houtMeta _ (List.getElem_mem hi)
          refine ⟨hl, hm, ?_⟩
          cases hst : (out[i]).2 with
          | axiomIdx a => rw [hst] at hstep; exact hstep
          | inst j τ => rw [hst] at hstep; exact ⟨hstep.1.trans_le hle, hstep.2⟩
          | merge j j₁ j₂ => rw [hst] at hstep; exact ⟨hstep.1.trans_le hle, hstep.2⟩
          | res j₁ j₂ k₁ k₂ =>
            rw [hst] at hstep; exact ⟨hstep.1.trans_le hle, hstep.2.1.trans_le hle, hstep.2.2⟩
      -- Helper to package `collapseToTarget` output into the induction step
      have hfinish : ∀ (out1 : List (IRMClause × IRMStep)) (startIdx : ℕ),
          IsIRMDeriv (Φ.restrict ρ) out1 →
          ∀ (hle1 : out.length ≤ out1.length),
          out1.length ≤ out.length + 1 →
          ∀ (hst1 : startIdx < out1.length),
          (∀ (i : ℕ) (hi : i < out.length), out1[i]'(hi.trans_le hle1) = out[i]) →
          (∀ (i : ℕ) (hi : i < out1.length), out.length ≤ i →
            (out1[i]).1.length ≤ 2 * L ∧
            (∀ q ∈ (out1[i]).1, Ekeys q.1 ∧ ∀ r ∈ q.2, Ukeys r.1) ∧
            (match (out1[i]).2 with
              | .axiomIdx a => ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ a ≤ a₀
              | .inst j τ => j < out1.length ∧ (τ.map Prod.fst).Nodup ∧ ∀ r ∈ τ, Ukeys r.1
              | .merge j j₁ j₂ => j < out1.length ∧ j₁ < 2 * L ∧ j₂ < 2 * L
              | .res j₁ j₂ k₁ k₂ => j₁ < out1.length ∧ j₂ < out1.length ∧ k₁ < 2 * L ∧
                  k₂ < 2 * L)) →
          (out1[startIdx]).1.length ≤ 2 * L →
          (∀ q ∈ (out1[startIdx]).1, ρ q.1.1 = none) →
          (∀ q ∈ (out1[startIdx]).1, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2) →
          (∀ q ∈ (out1[startIdx]).1, Ekeys q.1) →
          (∀ q ∈ (out1[startIdx]).1, ∀ r ∈ q.2, Ukeys r.1) →
          ∃ (out' : List (IRMClause × IRMStep)) (mapIdx' : ℕ → Option ℕ),
            IsIRMDeriv (Φ.restrict ρ) out' ∧
            out'.length ≤ (k + 1) * (2 * L + 2) ∧
            (∀ e ∈ out',
              e.1.length ≤ 2 * L ∧
              (∀ q ∈ e.1, Ekeys q.1 ∧ ∀ r ∈ q.2, Ukeys r.1) ∧
              (match e.2 with
                | .axiomIdx a => ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ a ≤ a₀
                | .inst j τ => j < out'.length ∧ (τ.map Prod.fst).Nodup ∧ ∀ r ∈ τ, Ukeys r.1
                | .merge j j₁ j₂ => j < out'.length ∧ j₁ < 2 * L ∧ j₂ < 2 * L
                | .res j₁ j₂ k₁ k₂ => j₁ < out'.length ∧ j₂ < out'.length ∧ k₁ < 2 * L ∧
                    k₂ < 2 * L)) ∧
            ∀ (i : ℕ) (hi : i < k + 1),
              let Ci := (ls[i]'(hi.trans_le hk)).1
              (∃ p ∈ Ci, ρ p.1.1 = some p.1.2) ∨
              ∃ idx, mapIdx' i = some idx ∧ ∃ (hidx : idx < out'.length),
                (∀ q ∈ (out'[idx]).1, ρ q.1.1 = none) ∧
                (∀ q ∈ (out'[idx]).1, ∃ p ∈ Ci, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2) ∧
                AtMostOnePerTarget (out'[idx]).1 Ci := by
        intro out1 startIdx hout1 hle1 hlen1 hst1 hpre1 hmeta1 hstLen hstρ hstCov hstE hstU
        obtain ⟨out', resIdx, hout', hle2, hlen2, hres, hpre2, hnew2, hρ', hcov', huniq'⟩ :=
          collapseToTarget ρ Ukeys Ekeys out1 hout1 startIdx hst1 C hstρ hstCov hstE hstU
        refine ⟨out', fun i ↦ if i = k then some resIdx else mapIdx i, hout', ?_, ?_, ?_⟩
        · rw [Nat.succ_mul]; omega
        · intro e he
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          by_cases h1 : i < out.length
          · exact hmetaExtend out' (hle1.trans hle2)
              (fun j hj ↦ (hpre2 j (hj.trans_le hle1)).trans (hpre1 j hj)) i h1
          · by_cases h2 : i < out1.length
            · rw [hpre2 i h2]
              obtain ⟨hl, hm, hst⟩ := hmeta1 i h2 (by omega)
              refine ⟨hl, hm, ?_⟩
              cases hs' : (out1[i]).2 with
              | axiomIdx a => rw [hs'] at hst; exact hst
              | inst j τ => rw [hs'] at hst; exact ⟨hst.1.trans_le hle2, hst.2⟩
              | merge j j₁ j₂ => rw [hs'] at hst; exact ⟨hst.1.trans_le hle2, hst.2⟩
              | res j₁ j₂ k₁ k₂ =>
                rw [hs'] at hst; exact ⟨hst.1.trans_le hle2, hst.2.1.trans_le hle2, hst.2.2⟩
            · obtain ⟨hl, hm, a, b, c, hs', ha, hb, hc⟩ := hnew2 i hi (by omega)
              refine ⟨by omega, hm, ?_⟩
              rw [hs']
              exact ⟨ha.trans hi, by omega, by omega⟩
        · intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · simp only [ite_eq_right (Nat.ne_of_lt hlt)]
            rcases hspec i hlt with hsat | ⟨idx, hmi, hidxO, h1, h2, h3⟩
            · exact Or.inl hsat
            · right
              refine ⟨idx, hmi, hidxO.trans_le (hle1.trans hle2), ?_⟩
              have heq := (hpre2 idx (hidxO.trans_le hle1)).trans (hpre1 idx hidxO)
              rw [heq]; exact ⟨h1, h2, h3⟩
          · right
            exact ⟨resIdx, by simp, hres, hρ', hcov', huniq'⟩
      -- Case-split on the step at index `k`
      by_cases hCsat : ∃ p ∈ C, ρ p.1.1 = some p.1.2
      · refine ⟨out, mapIdx, hout, by rw [Nat.succ_mul]; omega, houtMeta, fun i hi ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact hspec i hlt
        · exact Or.inl hCsat
      · push Not at hCsat
        rcases hlk : ls[k] with ⟨C₀, step⟩
        have hCeq : C₀ = C := congrArg Prod.fst hlk.symm
        subst hCeq
        rw [hlk] at hs
        cases step with
        | axiomIdx aIdx =>
          rw [checkIRMStepB_axiomIdx] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨-, ⟨haLt, hAnt⟩, hCax⟩ := hs
          set A := Φ.matrix[aIdx]
          rw [List.getD_eq_getElem _ _ haLt] at hAnt hCax
          have hAunsat : ∀ l ∈ A, ρ l.1 ≠ some l.2 := by
            intro l hl hρl
            have hlE : l.1 ∈ Φ.existVars := hρ l.1 (by simp [hρl])
            have hmemC : ∃ ξ, (l, ξ) ∈ C := by
              rw [hCax]
              let uMap : Ann := ((A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map fun l' ↦
                (l'.1, AnnVal.const (!l'.2))).eraseDupsBy fun a b ↦ a.1 == b.1
              exact ⟨uMap.filter fun q ↦ Φ.precedesB q.1 l.1,
                mem_axiomIRMClause_iff.2 ⟨hl, hlE, rfl⟩⟩
            obtain ⟨ξ, hξ⟩ := hmemC
            exact hCsat (l, ξ) hξ hρl
          let A' := A.filter fun l ↦ decide (ρ l.1 = none)
          have hA'mem : ∃ (a' : ℕ) (ha' : a' < (Φ.restrict ρ).matrix.length),
              a' ≤ aIdx ∧ (Φ.restrict ρ).matrix[a'] = A' := by
            have hgen : ∀ (m : CNF ℕ) (i : ℕ) (hi : i < m.length),
                (∀ l ∈ m[i], ρ l.1 ≠ some l.2) →
                ∃ (j : ℕ) (hj : j < (CNF.restrictBy m ρ).length), j ≤ i ∧
                  (CNF.restrictBy m ρ)[j] = m[i].filter (fun l ↦ decide (ρ l.1 = none)) := by
              intro m
              induction m with
              | nil => intro _ hi; simp at hi
              | cons c t ih =>
                intro i hi hc
                cases i with
                | zero =>
                  simp only [List.getElem_cons_zero] at hc ⊢
                  have hdec : decide (∀ l ∈ c, ρ l.1 ≠ some l.2) = true := decide_eq_true hc
                  refine ⟨0, by simp [CNF.restrictBy, hdec], le_rfl, by simp [CNF.restrictBy, hdec]⟩
                | succ i =>
                  simp only [List.getElem_cons_succ] at hc ⊢
                  obtain ⟨j, hj, hji, hjeq⟩ := ih i (Nat.lt_of_succ_lt_succ hi) hc
                  by_cases hdec : ∀ l ∈ c, ρ l.1 ≠ some l.2
                  · have hstep : CNF.restrictBy (c :: t) ρ =
                        (c.filter fun l ↦ decide (ρ l.1 = none)) :: CNF.restrictBy t ρ := by
                      simp [CNF.restrictBy, decide_eq_true hdec]
                    exact ⟨j + 1, by rw [hstep, List.length_cons]; exact Nat.succ_lt_succ hj,
                      Nat.succ_le_succ hji, by simp [hstep, hjeq]⟩
                  · have hstep : CNF.restrictBy (c :: t) ρ = CNF.restrictBy t ρ := by
                      simp [CNF.restrictBy, decide_eq_false hdec]
                    exact ⟨j, by rw [hstep]; exact hj, Nat.le_succ_of_le hji, by simp [hstep, hjeq]⟩
            exact hgen Φ.matrix aIdx haLt hAunsat
          obtain ⟨a', ha'Lt, ha'le, ha'Eq⟩ := hA'mem
          set D := axiomIRMClause (Φ.restrict ρ) A'
          have hntA' : irmClauseNonTautB A' = true := by
            rw [irmClauseNonTautB_eq_true_iff] at hAnt ⊢
            intro l hl hneg
            exact hAnt l (List.mem_of_mem_filter hl) (List.mem_of_mem_filter hneg)
          have hDwf : irmClauseWfB (Φ.restrict ρ) D = true := irmClauseWfB_axiomIRMClause _ _
          have hstep : checkIRMStepB (Φ.restrict ρ) (out ++ [(D, .axiomIdx a')]) out.length
              (D, .axiomIdx a') = true := by
            rw [checkIRMStepB_axiomIdx]
            simp only [Bool.and_eq_true, decide_eq_true_eq, hDwf, true_and]
            rw [List.getD_eq_getElem _ _ ha'Lt, ha'Eq]
            exact ⟨⟨ha'Lt, hntA'⟩, rfl⟩
          have hDρ : ∀ q ∈ D, ρ q.1.1 = none := by
            intro q hq
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hq)
            exact of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 hl).1).2
          have hDmemC : ∀ q ∈ D, q ∈ C := by
            intro q hq
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hq)
            have hlA' := (List.mem_filter.1 hl).1
            have hlE' := of_decide_eq_true (List.mem_filter.1 hl).2
            have hlA : l ∈ A := (List.mem_filter.1 hlA').1
            have hρl : ρ l.1 = none := of_decide_eq_true (List.mem_filter.1 hlA').2
            have hlE : l.1 ∈ Φ.existVars := by
              rw [PCNF.existVars_restrict, List.mem_filter] at hlE'; exact hlE'.1
            have hA'uEq : A'.filter (fun l' ↦ decide (l'.1 ∈ (Φ.restrict ρ).univVars)) =
                A.filter (fun l' ↦ decide (l'.1 ∈ Φ.univVars)) := by
              dsimp only [A']; rw [List.filter_filter]
              refine List.filter_congr fun l' _ ↦ ?_
              by_cases hu : l'.1 ∈ Φ.univVars
              · have hρu : ρ l'.1 = none := by
                  cases h : ρ l'.1 with
                  | none => rfl
                  | some b => exact absurd (hwf.disjoint_exist_univ (hρ l'.1 (by simp [h])) hu) id
                simp [hΦ'U, hu, hρu]
              · simp [hΦ'U, hu]
            have hξeq : (((A'.filter fun l' ↦ decide (l'.1 ∈ (Φ.restrict ρ).univVars)).map
                fun l' ↦ (l'.1, AnnVal.const (!l'.2))).eraseDupsBy (fun a b ↦ a.1 == b.1)).filter
                (fun r ↦ (Φ.restrict ρ).precedesB r.1 l.1) =
                (((A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map
                fun l' ↦ (l'.1, AnnVal.const (!l'.2))).eraseDupsBy (fun a b ↦ a.1 == b.1)).filter
                (fun r ↦ Φ.precedesB r.1 l.1) := by
              rw [hA'uEq]
              refine List.filter_congr fun r hr ↦ ?_
              have hsub := eraseDupsBy_sublist_ir (fun a b ↦ a.1 == b.1)
                ((A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map fun l' ↦
                  (l'.1, AnnVal.const (!l'.2)))
              obtain ⟨l', hl', hle⟩ := List.mem_map.1 (hsub.subset hr)
              have hrU : r.1 ∈ Φ.univVars := by
                rw [← hle]; exact of_decide_eq_true (List.mem_filter.1 hl').2
              rw [Bool.eq_iff_iff, PCNF.precedesB_eq_true_iff, PCNF.precedesB_eq_true_iff]
              exact hΦ'P l.1 hlE hρl r.1 hrU
            rw [hCax]
            exact mem_axiomIRMClause_iff.2 ⟨hlA, hlE, hξeq⟩
          have hDcov : ∀ q ∈ D, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2 := fun q hq ↦
            ⟨q, hDmemC q hq, rfl, annRefinesStrict_refl _⟩
          have hDlen : D.length ≤ 2 * L := by
            have hsubC : D.toFinset ⊆ C.toFinset := fun q hq ↦
              List.mem_toFinset.2 (hDmemC q (List.mem_toFinset.1 hq))
            have hcard := Finset.card_le_card hsubC
            have hndD : D.Nodup := nodup_eraseDupsBy_beq _
            rw [List.toFinset_card_of_nodup hndD] at hcard
            have hsub : D.length ≤ C.length := hcard.trans (List.toFinset_card_le C)
            omega
          have hDE : ∀ q ∈ D, Ekeys q.1 := fun q hq ↦ by
            obtain ⟨p, hp, hl, _⟩ := hDcov q hq
            exact ⟨ls[k], List.getElem_mem hkLt, p, hp, hl⟩
          have hDU : ∀ q ∈ D, ∀ r ∈ q.2, Ukeys r.1 := fun q hq r hr ↦ by
            obtain ⟨p, hp, _, ha⟩ := hDcov q hq
            have hwfQ := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
              (List.all_eq_true.1 hDwf q hq)).2).2
            have hwfP := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
              (List.all_eq_true.1 hwfK p hp)).2).2
            have hluQ := (annLookup_eq_some_iff_of_nodup hwfQ).2 hr
            rcases ha r.1 with heq | hs
            · rw [hluQ] at heq
              exact ⟨ls[k], List.getElem_mem hkLt, Or.inl ⟨p, hp, r.2,
                (annLookup_eq_some_iff_of_nodup hwfP).1 heq.symm⟩⟩
            · exact ⟨ls[k], List.getElem_mem hkLt, Or.inl ⟨p, hp, .star,
                (annLookup_eq_some_iff_of_nodup hwfP).1 hs⟩⟩
          refine hfinish (out ++ [(D, .axiomIdx a')]) out.length (hout.append_step hstep)
            (by simp) (by simp) (by simp) (fun i hi ↦ List.getElem_append_left hi)
            (fun i hi hge ↦ ?_) (by simpa using hDlen) (by simpa using hDρ)
            (by simpa using hDcov) (by simpa using hDE) (by simpa using hDU)
          have hieq : i = out.length := by simp at hi; omega
          subst hieq
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          exact ⟨hDlen, fun q hq ↦ ⟨hDE q hq, hDU q hq⟩, ⟨ls[k], List.getElem_mem hkLt, aIdx,
            by simp [hlk], ha'le⟩⟩
        | inst i τ =>
          rw [checkIRMStepB_inst] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨-, ⟨hik, hτwf⟩, hCeq⟩ := hs
          have hiLt : i < ls.length := hik.trans hkLt
          rw [List.getD_eq_getElem _ _ hiLt] at hCeq
          set C₁ := (ls[i]).1
          let τAnn : Ann := τ.map fun q ↦ (q.1, AnnVal.const q.2)
          have hndτ : (τ.map Prod.fst).Nodup :=
            (PCNF.nodupNatB_eq_true_iff _).1 (Eq.mp (Bool.and_eq_true _ _) hτwf).2
          have hndτAnn : (τAnn.map Prod.fst).Nodup := by rw [List.map_map]; exact hndτ
          have hC1unsat : ¬ ∃ p ∈ C₁, ρ p.1.1 = some p.1.2 := by
            rintro ⟨p, hp, hρp⟩
            exact hCsat (p.1, annInstAux Φ p.1.1 p.2 τAnn)
              (hCeq.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_map.2 ⟨p, hp, rfl⟩)) hρp
          rcases hspec i hik with hsat1 | ⟨idx1, hmi1, hidx1, hρ1, hcov1, huniq1⟩
          · exact absurd hsat1 hC1unsat
          · set D₁ := (out[idx1]).1
            set D := (D₁.map fun q ↦ (q.1, annInstAux (Φ.restrict ρ) q.1.1 q.2 τAnn)).eraseDupsBy
              (· == ·)
            have hτwf' : irmTauWfB (Φ.restrict ρ) τ = true := by
              rw [irmTauWfB_eq_true_iff] at hτwf ⊢
              exact ⟨fun q hq ↦ (hΦ'U q.1).2 (hτwf.1 q hq), hτwf.2⟩
            have hwfD1 := hout.clauseWfB hidx1
            have hwfD : irmClauseWfB (Φ.restrict ρ) D = true := by
              rw [irmClauseWfB_eq_true_iff] at hwfD1 ⊢
              intro q hq
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hq)
              exact ⟨(hwfD1 r hr).1, annWfB_annInstAux (hwfD1 r hr).2 hndτAnn⟩
            have hstep : checkIRMStepB (Φ.restrict ρ) (out ++ [(D, .inst idx1 τ)]) out.length
                (D, .inst idx1 τ) = true := by
              rw [checkIRMStepB_inst]
              simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD, true_and]
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx1]
              exact ⟨⟨hidx1, hτwf'⟩, rfl⟩
            have hD1len : D₁.length ≤ L :=
              (length_le_of_atMostOnePerTarget hcov1 huniq1).trans
                (hlenClause _ (List.getElem_mem hiLt))
            have hDlen : D.length ≤ 2 * L := by
              have : D.length ≤ D₁.length := by
                calc D.length ≤ (D₁.map fun q ↦ (q.1, annInstAux (Φ.restrict ρ) q.1.1 q.2
                    τAnn)).length := (eraseDupsBy_sublist_ir _ _).length_le
                  _ = D₁.length := List.length_map _
              omega
            have hDρ : ∀ q ∈ D, ρ q.1.1 = none := fun q hq ↦ by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hq)
              exact hρ1 r hr
            have hDcov : ∀ q ∈ D, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2 := by
              intro q hq
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hq)
              obtain ⟨p, hp, hrl, hra⟩ := hcov1 r hr
              have hrE' : r.1.1 ∈ (Φ.restrict ρ).existVars :=
                of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _) (List.all_eq_true.1 hwfD1 r hr)).1
              have hrE : r.1.1 ∈ Φ.existVars := by
                rw [PCNF.existVars_restrict, List.mem_filter] at hrE'; exact hrE'.1
              have hndR : (r.2.map Prod.fst).Nodup :=
                (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                  (List.all_eq_true.1 hwfD1 r hr)).2).2
              have hwfC1 := hderiv.clauseWfB hiLt
              have hndP : (p.2.map Prod.fst).Nodup :=
                (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                  (List.all_eq_true.1 hwfC1 p hp)).2).2
              refine ⟨(p.1, annInstAux Φ p.1.1 p.2 τAnn),
                hCeq.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_map.2 ⟨p, hp, rfl⟩), hrl, ?_⟩
              rw [← hrl]
              exact annRefinesStrict_annInstAux hndR hndP hndτAnn hndτAnn hΦ'U
                (hΦ'P r.1.1 hrE (hρ1 r hr)) hra (annRefinesStrict_refl _)
            have hDE : ∀ q ∈ D, Ekeys q.1 := fun q hq ↦ by
              obtain ⟨p, hp, hl, _⟩ := hDcov q hq
              exact ⟨ls[k], List.getElem_mem hkLt, p, hp, hl⟩
            have hDU : ∀ q ∈ D, ∀ r ∈ q.2, Ukeys r.1 := fun q hq r hr ↦ by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hq)
              rcases mem_annInstAux_iff.1 hr with h1 | ⟨h2, _, _, _⟩
              · exact (houtMeta _ (List.getElem_mem hidx1)).2.1 s hs |>.2 r h1
              · obtain ⟨t, ht, hte⟩ := List.mem_map.1 h2
                exact ⟨ls[k], List.getElem_mem hkLt, Or.inr ⟨i, τ, by simp [hlk], t.2,
                  (congrArg Prod.fst hte) ▸ ht⟩⟩
            have hτU : ∀ r ∈ τ, Ukeys r.1 := fun r hr ↦
              ⟨ls[k], List.getElem_mem hkLt, Or.inr ⟨i, τ, by simp [hlk], r.2, hr⟩⟩
            refine hfinish (out ++ [(D, .inst idx1 τ)]) out.length (hout.append_step hstep)
              (by simp) (by simp) (by simp) (fun j hj ↦ List.getElem_append_left hj)
              (fun j hj hge ↦ ?_) (by simpa using hDlen) (by simpa using hDρ)
              (by simpa using hDcov) (by simpa using hDE) (by simpa using hDU)
            have hjeq : j = out.length := by simp at hj; omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨hDlen, fun q hq ↦ ⟨hDE q hq, hDU q hq⟩,
              ⟨hidx1.trans_le (by simp), hndτ, hτU⟩⟩
        | merge i j₁ j₂ =>
          rw [checkIRMStepB_merge] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨-, ⟨⟨⟨⟨⟨hik, hj1⟩, hj2⟩, hne12⟩, hl12⟩, hCeq⟩⟩ := hs
          have hiLt : i < ls.length := hik.trans hkLt
          rw [List.getD_eq_getElem _ _ hiLt] at hj1 hj2 hl12 hCeq
          set C₁ := (ls[i]).1
          set p₁ := C₁[j₁]
          set p₂ := C₁[j₂]
          rw [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2] at hl12 hCeq
          have hC1unsat : ¬ ∃ p ∈ C₁, ρ p.1.1 = some p.1.2 := by
            rintro ⟨p, hp, hρp⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
            by_cases hjj : j ≠ j₁ ∧ j ≠ j₂
            · exact hCsat C₁[j] (hCeq.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_left _
                (mem_removeAtTwoIdx_iff.2 ⟨j, hj, hjj.1, hjj.2, rfl⟩))) hρp
            · have hlit : (C₁[j]).1 = p₁.1 := by
                by_cases h1 : j = j₁
                · subst h1; rfl
                · have h2 : j = j₂ := by omega
                  subst h2; exact hl12.symm
              exact hCsat (p₁.1, annMergeAux p₁.2 p₂.2)
                (hCeq.symm ▸ mem_eraseDupsBy_beq.2
                  (List.mem_append_right _ (by simp [p₁, p₂])))
                (by rw [← hlit]; exact hρp)
          rcases hspec i hik with hsat1 | ⟨idx1, hmi1, hidx1, hρ1, hcov1, huniq1⟩
          · exact absurd hsat1 hC1unsat
          · set D₁ := (out[idx1]).1
            have hwfC1 := hderiv.clauseWfB hiLt
            have hwfD1 := hout.clauseWfB hidx1
            have hndP1 : (p₁.2.map Prod.fst).Nodup :=
              (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                (List.all_eq_true.1 hwfC1 _ (List.getElem_mem hj1))).2).2
            have hndP2 : (p₂.2.map Prod.fst).Nodup :=
              (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                (List.all_eq_true.1 hwfC1 _ (List.getElem_mem hj2))).2).2
            have hD1len : D₁.length ≤ L :=
              (length_le_of_atMostOnePerTarget hcov1 huniq1).trans
                (hlenClause _ (List.getElem_mem hiLt))
            by_cases hboth : (∃ (k₁ : ℕ) (hk₁ : k₁ < D₁.length), (D₁[k₁]).1 = p₁.1 ∧
                  AnnRefinesStrict (D₁[k₁]).2 p₁.2) ∧
                (∃ (k₂ : ℕ) (hk₂ : k₂ < D₁.length), (D₁[k₂]).1 = p₂.1 ∧
                  AnnRefinesStrict (D₁[k₂]).2 p₂.2)
            · obtain ⟨⟨k₁, hk₁, hlq1, haq1⟩, ⟨k₂, hk₂, hlq2, haq2⟩⟩ := hboth
              by_cases hk12 : k₁ ≠ k₂
              · -- Merge `k₁` and `k₂` in `D₁`!
                set q₁ := D₁[k₁]
                set q₂ := D₁[k₂]
                set D := (removeAtTwoIdx D₁ k₁ k₂ ++ [(q₁.1, annMergeAux q₁.2 q₂.2)]).eraseDupsBy
                  (· == ·)
                have hwfQ1 : annWfB (Φ.restrict ρ) q₁.1.1 q₁.2 = true :=
                  (Eq.mp (Bool.and_eq_true _ _)
                    (List.all_eq_true.1 hwfD1 _ (List.getElem_mem hk₁))).2
                have hwfQ2 : annWfB (Φ.restrict ρ) q₁.1.1 q₂.2 = true := by
                  rw [hlq1, hl12, ← hlq2]
                  exact (Eq.mp (Bool.and_eq_true _ _)
                    (List.all_eq_true.1 hwfD1 _ (List.getElem_mem hk₂))).2
                have hndQ1 := (annWfB_eq_true_iff.1 hwfQ1).2
                have hndQ2 := (annWfB_eq_true_iff.1 hwfQ2).2
                have hwfD : irmClauseWfB (Φ.restrict ρ) D = true := by
                  rw [irmClauseWfB_eq_true_iff]
                  intro q hq
                  rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hq
                  rcases hq with hrem | rfl
                  · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
                    exact irmClauseWfB_eq_true_iff.1 hwfD1 _ (List.getElem_mem hj)
                  · exact ⟨(irmClauseWfB_eq_true_iff.1 hwfD1 _ (List.getElem_mem hk₁)).1,
                      annWfB_annMergeAux hwfQ1 hwfQ2⟩
                have hstep : checkIRMStepB (Φ.restrict ρ) (out ++ [(D, .merge idx1 k₁ k₂)])
                    out.length (D, .merge idx1 k₁ k₂) = true := by
                  rw [checkIRMStepB_merge]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD, true_and]
                  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx1,
                    List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂]
                  exact ⟨⟨⟨⟨⟨hidx1, hk₁⟩, hk₂⟩, hk12⟩, hlq1.trans (hl12.trans hlq2.symm)⟩, rfl⟩
                have hDlen : D.length ≤ 2 * L := by
                  have h1 : D.length ≤ (removeAtTwoIdx D₁ k₁ k₂ ++
                      [(q₁.1, annMergeAux q₁.2 q₂.2)]).length :=
                    (eraseDupsBy_sublist_ir _ _).length_le
                  have h2 := length_removeAtTwoIdx_le D₁ k₁ k₂
                  simp only [List.length_append, List.length_singleton] at h1
                  have hposL : 0 < L := by
                    have := length_le_encList encIRMEntry ls
                    have : 0 < ls.length := by omega
                    omega
                  omega
                have hDρ : ∀ q ∈ D, ρ q.1.1 = none := fun q hq ↦ by
                  rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hq
                  rcases hq with hrem | rfl
                  · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
                    exact hρ1 _ (List.getElem_mem hj)
                  · exact hρ1 q₁ (List.getElem_mem hk₁)
                have hDcov : ∀ q ∈ D, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2 := by
                  intro q hq
                  rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hq
                  rcases hq with hrem | rfl
                  · obtain ⟨j, hj, hne1, hne2, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
                    obtain ⟨p, hp, hpl, hpa⟩ := hcov1 _ (List.getElem_mem hj)
                    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                    by_cases hmm : m ≠ j₁ ∧ m ≠ j₂
                    · refine ⟨C₁[m], ?_, hpl, hpa⟩
                      rw [hCeq]
                      exact mem_eraseDupsBy_beq.2 (List.mem_append_left _
                        (mem_removeAtTwoIdx_iff.2 ⟨m, hm, hmm.1, hmm.2, rfl⟩))
                    · by_cases hm1 : m = j₁
                      · subst hm1; exact absurd (huniq1 j k₁ hj hk₁ p₁ (List.getElem_mem hj1)
                          hpl hlq1 hpa haq1) hne1
                      · have hm2 : m = j₂ := by omega
                        subst hm2; exact absurd (huniq1 j k₂ hj hk₂ p₂ (List.getElem_mem hj2)
                          hpl hlq2 hpa haq2) hne2
                  · exact ⟨(p₁.1, annMergeAux p₁.2 p₂.2),
                      hCeq.symm ▸ mem_eraseDupsBy_beq.2
                        (List.mem_append_right _ (by simp [p₁, p₂])),
                      hlq1, annRefinesStrict_annMergeAux hndQ1 hndQ2 hndP1 hndP2 haq1 haq2⟩
                have hDE : ∀ q ∈ D, Ekeys q.1 := fun q hq ↦ by
                  obtain ⟨p, hp, hl, _⟩ := hDcov q hq
                  exact ⟨ls[k], List.getElem_mem hkLt, p, hp, hl⟩
                have hDU : ∀ q ∈ D, ∀ r ∈ q.2, Ukeys r.1 := fun q hq r hr ↦ by
                  rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hq
                  rcases hq with hrem | rfl
                  · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
                    exact ((houtMeta _ (List.getElem_mem hidx1)).2.1 _ (List.getElem_mem hj)).2 r hr
                  · rcases (mem_annMergeAux_iff hndQ1 hndQ2).1 hr with ⟨v₁, hv₁, _⟩ | ⟨_, ⟨v₂, hv₂⟩,
                    _⟩
                    · exact ((houtMeta _ (List.getElem_mem hidx1)).2.1 _
                        (List.getElem_mem hk₁)).2 (r.1, v₁) hv₁
                    · exact ((houtMeta _ (List.getElem_mem hidx1)).2.1 _
                        (List.getElem_mem hk₂)).2 (r.1, v₂) hv₂
                refine hfinish (out ++ [(D, .merge idx1 k₁ k₂)]) out.length
                  (hout.append_step hstep) (by simp) (by simp) (by simp)
                  (fun j hj ↦ List.getElem_append_left hj) (fun j hj hge ↦ ?_)
                  (by simpa using hDlen) (by simpa using hDρ) (by simpa using hDcov)
                  (by simpa using hDE) (by simpa using hDU)
                have hjeq : j = out.length := by simp at hj; omega
                subst hjeq
                simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
                exact ⟨hDlen, fun q hq ↦ ⟨hDE q hq, hDU q hq⟩,
                  ⟨hidx1.trans_le (by simp), by omega, by omega⟩⟩
              · -- `k₁ = k₂`: `D₁` ALREADY refines `C` without any new step!
                push Not at hk12; subst k₂
                have hD1covC : ∀ q ∈ D₁, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2 := by
                  intro q hq
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
                  by_cases hjk : j = k₁
                  · subst j
                    have hndQ1 := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                      (List.all_eq_true.1 hwfD1 _ (List.getElem_mem hk₁))).2).2
                    exact ⟨(p₁.1, annMergeAux p₁.2 p₂.2),
                      hCeq.symm ▸ mem_eraseDupsBy_beq.2
                        (List.mem_append_right _ (by simp [p₁, p₂])),
                      hlq1, annRefinesStrict_annMergeAux hndQ1 hndQ1 hndP1 hndP2 haq1 haq2 |>
                        fun h ↦ annRefinesStrict_trans (fun u ↦ by
                          rw [annLookup_annMergeAux hndQ1 hndQ1 u]
                          cases annLookup (D₁[k₁]).2 u with
                          | none => exact Or.inl rfl
                          | some v =>
                            cases v with
                            | const c => exact Or.inl (by simp)
                            | star => exact Or.inr (by simp)) h⟩
                  · obtain ⟨p, hp, hpl, hpa⟩ := hcov1 _ (List.getElem_mem hj)
                    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                    by_cases hmm : m ≠ j₁ ∧ m ≠ j₂
                    · refine ⟨C₁[m], ?_, hpl, hpa⟩
                      rw [hCeq]
                      exact mem_eraseDupsBy_beq.2 (List.mem_append_left _
                        (mem_removeAtTwoIdx_iff.2 ⟨m, hm, hmm.1, hmm.2, rfl⟩))
                    · by_cases hm1 : m = j₁
                      · subst hm1; exact absurd (huniq1 j k₁ hj hk₁ p₁ (List.getElem_mem hj1)
                          hpl hlq1 hpa haq1) hjk
                      · have hm2 : m = j₂ := by omega
                        subst hm2; exact absurd (huniq1 j k₁ hj hk₁ p₂ (List.getElem_mem hj2)
                          hpl hlq2 hpa haq2) hjk
                refine hfinish out idx1 hout le_rfl (by omega) hidx1 (fun _ _ ↦ rfl)
                  (fun _ hi hge ↦ by omega) (hD1len.trans (by omega)) hρ1 hD1covC
                  (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx1)).2.1 q hq).1)
                  (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx1)).2.1 q hq).2)
            · -- At least one of `p₁, p₂` has no refiner in `D₁`: `D₁` ALREADY refines `C`!
              have hD1covC : ∀ q ∈ D₁, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2 := by
                intro q hq
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
                obtain ⟨p, hp, hpl, hpa⟩ := hcov1 _ (List.getElem_mem hj)
                obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                by_cases hmm : m ≠ j₁ ∧ m ≠ j₂
                · exact ⟨C₁[m], hCeq.symm ▸ mem_eraseDupsBy_beq.2
                    (List.mem_append_left _ (mem_removeAtTwoIdx_iff.2 ⟨m, hm, hmm.1, hmm.2,
                      rfl⟩)), hpl, hpa⟩
                · by_cases hm1 : m = j₁
                  · subst hm1
                    -- Any strict refiner of `p₁` also strictly refines `annMergeAux p₁.2 p₂.2`.
                    exact ⟨(p₁.1, annMergeAux p₁.2 p₂.2),
                      hCeq.symm ▸ mem_eraseDupsBy_beq.2
                        (List.mem_append_right _ (by simp [p₁, p₂])),
                      hpl, fun u ↦ by
                        rw [annLookup_annMergeAux hndP1 hndP2 u]
                        rcases hpa u with heq | hs
                        · rw [heq]
                          cases hp1u : annLookup p₁.2 u <;> cases hp2u : annLookup p₂.2 u
                          · exact Or.inl rfl
                          · exact Or.inr rfl
                          · exact Or.inr rfl
                          · rename_i v₁ v₂
                            cases v₁ <;> cases v₂
                            · rename_i b₁ b₂
                              by_cases hbb : b₁ = b₂ <;> simp [hbb]
                            · simp
                            · simp
                            · simp
                        · rw [hs]
                          cases annLookup p₂.2 u with
                          | none => exact Or.inr rfl
                          | some v₂ => cases v₂ <;> exact Or.inr (by simp)⟩
                  · have hm2 : m = j₂ := by omega
                    subst hm2
                    exact ⟨(p₁.1, annMergeAux p₁.2 p₂.2),
                      hCeq.symm ▸ mem_eraseDupsBy_beq.2
                        (List.mem_append_right _ (by simp [p₁, p₂])),
                      hpl.trans hl12.symm, fun u ↦ by
                        rw [annLookup_annMergeAux hndP1 hndP2 u]
                        rcases hpa u with heq | hs
                        · rw [heq]
                          cases hp1u : annLookup p₁.2 u <;> cases hp2u : annLookup p₂.2 u
                          · exact Or.inl rfl
                          · exact Or.inr rfl
                          · exact Or.inr rfl
                          · rename_i v₁ v₂
                            cases v₁ <;> cases v₂
                            · rename_i b₁ b₂
                              by_cases hbb : b₁ = b₂ <;> simp [hbb]
                            · simp
                            · simp
                            · simp
                        · rw [hs]
                          cases annLookup p₁.2 u with
                          | none => exact Or.inr rfl
                          | some v₁ => cases v₁ <;> exact Or.inr (by simp)⟩
              refine hfinish out idx1 hout le_rfl (by omega) hidx1 (fun _ _ ↦ rfl)
                (fun _ hi hge ↦ by omega) (hD1len.trans (by omega)) hρ1 hD1covC
                (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx1)).2.1 q hq).1)
                (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx1)).2.1 q hq).2)
        | res i₁ i₂ j₁ j₂ =>
          rw [checkIRMStepB_res] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨-, ⟨⟨⟨⟨⟨⟨h1k, h2k⟩, hj1⟩, hj2⟩, hvar⟩, ht1⟩, hf2⟩, hite⟩ := hs
          have h1Lt : i₁ < ls.length := h1k.trans hkLt
          have h2Lt : i₂ < ls.length := h2k.trans hkLt
          rw [List.getD_eq_getElem _ _ h1Lt] at hj1 hvar ht1 hite
          rw [List.getD_eq_getElem _ _ h2Lt] at hj2 hvar hf2 hite
          set C₁ := (ls[i₁]).1
          set C₂ := (ls[i₂]).1
          rw [List.getD_eq_getElem _ _ hj1] at hvar ht1 hite
          rw [List.getD_eq_getElem _ _ hj2] at hvar hf2 hite
          set p₁ := C₁[j₁]
          set p₂ := C₂[j₂]
          have hwfC1 := hderiv.clauseWfB h1Lt
          have hwfC2 := hderiv.clauseWfB h2Lt
          have hndP1 : (p₁.2.map Prod.fst).Nodup :=
            (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
              (List.all_eq_true.1 hwfC1 _ (List.getElem_mem hj1))).2).2
          have hndP2 : (p₂.2.map Prod.fst).Nodup :=
            (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
              (List.all_eq_true.1 hwfC2 _ (List.getElem_mem hj2))).2).2
          -- Helper: instantiate `out[idxS]` by `starFreePairs ξ_other` in 1 step
          have hInstStep : ∀ (idxS : ℕ) (hidxS : idxS < out.length) (ξ : Ann),
              (ξ.map Prod.fst).Nodup →
              (∀ r ∈ ξ, r.1 ∈ Φ.univVars) →
              (∀ r ∈ ξ, Ukeys r.1) →
              (out[idxS]).1.length ≤ L →
              (∀ q ∈ (out[idxS]).1, ρ q.1.1 = none) →
              (∀ q ∈ (out[idxS]).1, ∃ p ∈ C, q.1 = p.1 ∧
                AnnRefinesStrict (annInstAux (Φ.restrict ρ) q.1.1 q.2
                  ((starFreePairs ξ).map fun r ↦ (r.1, AnnVal.const r.2))) p.2) →
              ∃ (out' : List (IRMClause × IRMStep)) (mapIdx' : ℕ → Option ℕ),
                IsIRMDeriv (Φ.restrict ρ) out' ∧
                out'.length ≤ (k + 1) * (2 * L + 2) ∧
                (∀ e ∈ out',
                  e.1.length ≤ 2 * L ∧
                  (∀ q ∈ e.1, Ekeys q.1 ∧ ∀ r ∈ q.2, Ukeys r.1) ∧
                  (match e.2 with
                    | .axiomIdx a => ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ a ≤ a₀
                    | .inst j τ => j < out'.length ∧ (τ.map Prod.fst).Nodup ∧ ∀ r ∈ τ, Ukeys r.1
                    | .merge j a b => j < out'.length ∧ a < 2 * L ∧ b < 2 * L
                    | .res a b c d => a < out'.length ∧ b < out'.length ∧ c < 2 * L ∧ d < 2 * L)) ∧
                ∀ (i : ℕ) (hi : i < k + 1),
                  let Ci := (ls[i]'(hi.trans_le hk)).1
                  (∃ p ∈ Ci, ρ p.1.1 = some p.1.2) ∨
                  ∃ idx, mapIdx' i = some idx ∧ ∃ (hidx : idx < out'.length),
                    (∀ q ∈ (out'[idx]).1, ρ q.1.1 = none) ∧
                    (∀ q ∈ (out'[idx]).1, ∃ p ∈ Ci, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2) ∧
                    AtMostOnePerTarget (out'[idx]).1 Ci := by
            intro idxS hidxS ξ hndξ hξU hξUk hDsLen hDsρ hDsCov
            set DS := (out[idxS]).1
            let τ := starFreePairs ξ
            let τAnn := τ.map fun r ↦ (r.1, AnnVal.const r.2)
            set D := (DS.map fun q ↦ (q.1, annInstAux (Φ.restrict ρ) q.1.1 q.2 τAnn)).eraseDupsBy
              (· == ·)
            have hndτ : (τ.map Prod.fst).Nodup := nodup_map_fst_starFreePairs hndξ
            have hndτAnn : (τAnn.map Prod.fst).Nodup := by rw [List.map_map]; exact hndτ
            have hτwf' : irmTauWfB (Φ.restrict ρ) τ = true :=
              irmTauWfB_eq_true_iff.2 ⟨fun r hr ↦ (hΦ'U r.1).2 (hξU _ (mem_starFreePairs_imp hr)),
                hndτ⟩
            have hwfDS := hout.clauseWfB hidxS
            have hwfD : irmClauseWfB (Φ.restrict ρ) D = true := by
              rw [irmClauseWfB_eq_true_iff] at hwfDS ⊢
              intro q hq
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hq)
              exact ⟨(hwfDS r hr).1, annWfB_annInstAux (hwfDS r hr).2 hndτAnn⟩
            have hstep : checkIRMStepB (Φ.restrict ρ) (out ++ [(D, .inst idxS τ)]) out.length
                (D, .inst idxS τ) = true := by
              rw [checkIRMStepB_inst]
              simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD, true_and]
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidxS]
              exact ⟨⟨hidxS, hτwf'⟩, rfl⟩
            have hDlen : D.length ≤ 2 * L := by
              have : D.length ≤ DS.length :=
                (eraseDupsBy_sublist_ir _ _).length_le.trans (by simp)
              omega
            have hDρ : ∀ q ∈ D, ρ q.1.1 = none := fun q hq ↦ by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hq)
              exact hDsρ r hr
            have hDcov : ∀ q ∈ D, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2 := fun q hq ↦ by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hq)
              exact hDsCov r hr
            have hDE : ∀ q ∈ D, Ekeys q.1 := fun q hq ↦ by
              obtain ⟨p, hp, hl, _⟩ := hDcov q hq
              exact ⟨ls[k], List.getElem_mem hkLt, p, hp, hl⟩
            have hDU : ∀ q ∈ D, ∀ r ∈ q.2, Ukeys r.1 := fun q hq r hr ↦ by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (mem_eraseDupsBy_beq.1 hq)
              rcases mem_annInstAux_iff.1 hr with h1 | ⟨h2, _, _, _⟩
              · exact ((houtMeta _ (List.getElem_mem hidxS)).2.1 s hs).2 r h1
              · obtain ⟨t, ht, hte⟩ := List.mem_map.1 h2
                rcases r with ⟨r1, r2⟩
                exact hξUk (r1, r2) (by rw [← hte]; exact mem_starFreePairs_imp ht)
            refine hfinish (out ++ [(D, .inst idxS τ)]) out.length (hout.append_step hstep)
              (by simp) (by simp) (by simp) (fun j hj ↦ List.getElem_append_left hj)
              (fun j hj hge ↦ ?_) (by simpa using hDlen) (by simpa using hDρ)
              (by simpa using hDcov) (by simpa using hDE) (by simpa using hDU)
            have hjeq : j = out.length := by simp at hj; omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨hDlen, fun q hq ↦ ⟨hDE q hq, hDU q hq⟩,
              ⟨by simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
                Order.lt_add_one_iff]; exact hidxS.le,
               hndτ, fun r hr ↦ hξUk _ (mem_starFreePairs_imp hr)⟩⟩
          -- Helper for branch 1 (`p₂.2` `*`-free and `p₂.2 ⊆ p₁.2`) and branch 2 (symmetric)
          have hP1U : ∀ r ∈ p₁.2, r.1 ∈ Φ.univVars := fun r hr ↦
            ((annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
              (List.all_eq_true.1 hwfC1 _ (List.getElem_mem hj1))).2).1 r hr).1
          have hP2U : ∀ r ∈ p₂.2, r.1 ∈ Φ.univVars := fun r hr ↦
            ((annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
              (List.all_eq_true.1 hwfC2 _ (List.getElem_mem hj2))).2).1 r hr).1
          have hP1Uk : ∀ r ∈ p₁.2, Ukeys r.1 := fun r hr ↦
            ⟨ls[i₁], List.getElem_mem h1Lt, Or.inl ⟨p₁, List.getElem_mem hj1, r.2, hr⟩⟩
          have hP2Uk : ∀ r ∈ p₂.2, Ukeys r.1 := fun r hr ↦
            ⟨ls[i₂], List.getElem_mem h2Lt, Or.inl ⟨p₂, List.getElem_mem hj2, r.2, hr⟩⟩
          -- Handle the two `||` branches of `res`
          rcases Eq.mp (Bool.or_eq_true _ _) hite with hbr1 | hbr2
          · -- Branch 1: `C` formed by instantiating `C₂` with `p₁.2`.
            obtain ⟨hc1, hite⟩ := Eq.mp (Bool.and_eq_true _ _) hbr1
            rw [decide_eq_true_eq] at hite
            obtain ⟨hsf2, hsub21⟩ := Eq.mp (Bool.and_eq_true _ _) hc1
            -- First check whether `C₁` or `C₂` is satisfied by `ρ`
            rcases hspec i₁ h1k with hsat1 | ⟨idx1, hmi1, hidx1, hρ1, hcov1, huniq1⟩
            · -- `C₁` satisfied by `ρ`: since `C` is not satisfied,
              -- the satisfying literal must be `p₁`.
              obtain ⟨p, hp, hρp⟩ := hsat1
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
              have hjj1 : j = j₁ := by
                by_contra hne
                exact hCsat C₁[j] (hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_left _
                  (mem_removeAtIdx_iff.2 ⟨j, hj, hne, rfl⟩))) hρp
              subst hjj1
              -- So `ρ p₁.1.1 = some true`, hence `C₂` cannot be satisfied by `p₂` (which has
              -- `false`),
              -- nor by any other literal (which would satisfy `C`), so `C₂` is NOT satisfied by
              -- `ρ`!
              rcases hspec i₂ h2k with hsat2 | ⟨idx2, hmi2, hidx2, hρ2, hcov2, huniq2⟩
              · obtain ⟨q, hq, hρq⟩ := hsat2
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
                by_cases hjj2 : j = j₂
                · subst hjj2; dsimp only [p₁, p₂] at hvar ht1 hf2
                  rw [hvar, ht1] at hρp; rw [hf2] at hρq
                  rw [hρp] at hρq; cases hρq
                · exact absurd (hCsat ((C₂[j]).1, annInstAux Φ (C₂[j]).1.1 (C₂[j]).2 p₁.2)
                    (hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_right _
                      (List.mem_map.2 ⟨C₂[j], mem_removeAtIdx_iff.2 ⟨j, hj, hjj2, rfl⟩, rfl⟩)))
                    hρq) id
              · -- Instantiate `D₂` by `starFreePairs p₁.2`!
                have hD2len : (out[idx2]).1.length ≤ L :=
                  (length_le_of_atMostOnePerTarget hcov2 huniq2).trans
                    (hlenClause _ (List.getElem_mem h2Lt))
                have hwfD2 := hout.clauseWfB hidx2
                refine hInstStep idx2 hidx2 p₁.2 hndP1 hP1U hP1Uk hD2len hρ2 fun q hq ↦ ?_
                obtain ⟨p, hp, hql, hqa⟩ := hcov2 q hq
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
                have hjj2 : j ≠ j₂ := by
                  rintro rfl
                  have := hρ2 q hq; rw [hql] at this; dsimp only [p₁, p₂] at hvar
                  rw [hvar] at hρp; rw [this] at hρp; cases hρp
                have hqE' : q.1.1 ∈ (Φ.restrict ρ).existVars :=
                  of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _) (List.all_eq_true.1 hwfD2 q hq)).1
                have hqE : q.1.1 ∈ Φ.existVars := by
                  rw [PCNF.existVars_restrict, List.mem_filter] at hqE'; exact hqE'.1
                have hndQ := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                  (List.all_eq_true.1 hwfD2 q hq)).2).2
                have hndP := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                  (List.all_eq_true.1 hwfC2 _ (List.getElem_mem hj))).2).2
                refine ⟨((C₂[j]).1, annInstAux Φ (C₂[j]).1.1 (C₂[j]).2 p₁.2),
                  hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_right _
                    (List.mem_map.2 ⟨C₂[j], mem_removeAtIdx_iff.2 ⟨j, hj, hjj2, rfl⟩, rfl⟩)), hql,
                  ?_⟩
                rw [← hql]
                exact annRefinesStrict_annInstAux hndQ hndP
                  (by rw [List.map_map]; exact nodup_map_fst_starFreePairs hndP1) hndP1
                  hΦ'U (hΦ'P q.1.1 hqE (hρ2 q hq)) hqa (annRefinesStrict_starFreePairs p₁.2 hndP1)
            · rcases hspec i₂ h2k with hsat2 | ⟨idx2, hmi2, hidx2, hρ2, hcov2, huniq2⟩
              · -- `C₂` satisfied by `ρ` (must be at `j₂`): `D₁` ALREADY refines `C`!
                obtain ⟨q, hq, hρq⟩ := hsat2
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
                have hjj2 : j = j₂ := by
                  by_contra hne
                  exact hCsat ((C₂[j]).1, annInstAux Φ (C₂[j]).1.1 (C₂[j]).2 p₁.2)
                    (hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_right _
                      (List.mem_map.2 ⟨C₂[j], mem_removeAtIdx_iff.2 ⟨j, hj, hne, rfl⟩, rfl⟩))) hρq
                subst hjj2
                have hD1len : (out[idx1]).1.length ≤ L :=
                  (length_le_of_atMostOnePerTarget hcov1 huniq1).trans
                    (hlenClause _ (List.getElem_mem h1Lt))
                have hD1covC : ∀ q ∈ (out[idx1]).1, ∃ p ∈ C, q.1 = p.1 ∧
                  AnnRefinesStrict q.2 p.2 := by
                  intro q hq
                  obtain ⟨p, hp, hql, hqa⟩ := hcov1 q hq
                  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                  have hmj1 : m ≠ j₁ := by
                    rintro rfl
                    have := hρ1 q hq; rw [hql, hvar] at this; rw [this] at hρq; cases hρq
                  exact ⟨C₁[m], hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_left _
                    (mem_removeAtIdx_iff.2 ⟨m, hm, hmj1, rfl⟩)), hql, hqa⟩
                refine hfinish out idx1 hout le_rfl (by omega) hidx1 (fun _ _ ↦ rfl)
                  (fun _ hi hge ↦ by omega) (hD1len.trans (by omega)) hρ1 hD1covC
                  (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx1)).2.1 q hq).1)
                  (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx1)).2.1 q hq).2)
              · -- Both `D₁` and `D₂` exist!
                set D₁ := (out[idx1]).1
                set D₂ := (out[idx2]).1
                have hD1len : D₁.length ≤ L :=
                  (length_le_of_atMostOnePerTarget hcov1 huniq1).trans
                    (hlenClause _ (List.getElem_mem h1Lt))
                have hD2len : D₂.length ≤ L :=
                  (length_le_of_atMostOnePerTarget hcov2 huniq2).trans
                    (hlenClause _ (List.getElem_mem h2Lt))
                have hwfD1 := hout.clauseWfB hidx1
                have hwfD2 := hout.clauseWfB hidx2
                by_cases h1p : ∃ (k₁ : ℕ) (hk₁ : k₁ < D₁.length), (D₁[k₁]).1 = p₁.1 ∧
                    AnnRefinesStrict (D₁[k₁]).2 p₁.2
                · by_cases h2p : ∃ (k₂ : ℕ) (hk₂ : k₂ < D₂.length), (D₂[k₂]).1 = p₂.1 ∧
                      AnnRefinesStrict (D₂[k₂]).2 p₂.2
                  · -- Both pivot refiners exist: emit ONE `.res` step!
                    obtain ⟨k₁, hk₁, hlq1, haq1⟩ := h1p
                    obtain ⟨k₂, hk₂, hlq2, haq2⟩ := h2p
                    set q₁ := D₁[k₁]
                    set q₂ := D₂[k₂]
                    have hndQ1 := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                      (List.all_eq_true.1 hwfD1 _ (List.getElem_mem hk₁))).2).2
                    have hndQ2 := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                      (List.all_eq_true.1 hwfD2 _ (List.getElem_mem hk₂))).2).2
                    have hsfQ2 : annStarFreeB q₂.2 = true := by
                      refine List.all_eq_true.2 fun r hr ↦ ?_
                      have hlu := (annLookup_eq_some_iff_of_nodup hndQ2).2 hr
                      rcases haq2 r.1 with heq | hs
                      · rw [hlu] at heq
                        exact List.all_eq_true.1 hsf2 r
                          ((annLookup_eq_some_iff_of_nodup hndP2).1 heq.symm)
                      · have := List.all_eq_true.1 hsf2 (r.1, .star)
                          ((annLookup_eq_some_iff_of_nodup hndP2).1 hs)
                        simp at this
                    have hsubQ21 : annSubB q₂.2 q₁.2 = true := by
                      refine List.all_eq_true.2 fun r hr ↦ ?_
                      have hlu := (annLookup_eq_some_iff_of_nodup hndQ2).2 hr
                      have hluP2 : annLookup p₂.2 r.1 = some r.2 := by
                        rcases haq2 r.1 with heq | hs
                        · exact heq.symm.trans hlu
                        · have := List.all_eq_true.1 hsf2 (r.1, .star)
                            ((annLookup_eq_some_iff_of_nodup hndP2).1 hs)
                          simp at this
                      have hmemP2 := (annLookup_eq_some_iff_of_nodup hndP2).1 hluP2
                      have hluP1 : annLookup p₁.2 r.1 = some r.2 :=
                        beq_iff_eq.1 (List.all_eq_true.1 hsub21 r hmemP2)
                      have hneS : r.2 ≠ .star := by
                        have := List.all_eq_true.1 hsf2 r hmemP2; simpa using this
                      rcases haq1 r.1 with heq | hs
                      · rw [heq, hluP1]; simp
                      · rw [hluP1] at hs; exact absurd (Option.some.inj hs) hneS
                    set D := (removeAtIdx D₁ k₁ ++ (removeAtIdx D₂ k₂).map fun q ↦
                      (q.1, annInstAux (Φ.restrict ρ) q.1.1 q.2 q₁.2)).eraseDupsBy (· == ·)
                    have hwfD : irmClauseWfB (Φ.restrict ρ) D = true := by
                      rw [irmClauseWfB_eq_true_iff]
                      intro q hq
                      rw [mem_eraseDupsBy_beq, List.mem_append] at hq
                      rcases hq with hA | hB
                      · obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hA
                        exact irmClauseWfB_eq_true_iff.1 hwfD1 _ (List.getElem_mem hj)
                      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hB
                        obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hr
                        have hrwf := irmClauseWfB_eq_true_iff.1 hwfD2 _ (List.getElem_mem hj)
                        exact ⟨hrwf.1, annWfB_annInstAux hrwf.2 hndQ1⟩
                    have hstep : checkIRMStepB (Φ.restrict ρ)
                        (out ++ [(D, .res idx1 idx2 k₁ k₂)]) out.length
                        (D, .res idx1 idx2 k₁ k₂) = true := by
                      rw [checkIRMStepB_res]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD, true_and]
                      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx1,
                        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx2,
                        List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂]
                      exact ⟨⟨⟨⟨⟨⟨⟨hidx1, hidx2⟩, hk₁⟩, hk₂⟩,
                        by rw [hlq1, hlq2, hvar]⟩, by rw [hlq1, ht1]⟩,
                        by rw [hlq2, hf2]⟩,
                        Eq.mpr (Bool.or_eq_true _ _) (Or.inl (Eq.mpr (Bool.and_eq_true _ _)
                          ⟨Eq.mpr (Bool.and_eq_true _ _) ⟨hsfQ2, hsubQ21⟩, decide_eq_true rfl⟩))⟩
                    have hDlen : D.length ≤ 2 * L := by
                      have h1 : D.length ≤ (removeAtIdx D₁ k₁ ++ (removeAtIdx D₂ k₂).map fun q ↦
                          (q.1, annInstAux (Φ.restrict ρ) q.1.1 q.2 q₁.2)).length :=
                        (eraseDupsBy_sublist_ir _ _).length_le
                      have hr1 := length_removeAtIdx_le D₁ k₁
                      have hr2 := length_removeAtIdx_le D₂ k₂
                      simp only [List.length_append, List.length_map] at h1
                      omega
                    have hDρ : ∀ q ∈ D, ρ q.1.1 = none := fun q hq ↦ by
                      rw [mem_eraseDupsBy_beq, List.mem_append] at hq
                      rcases hq with hA | hB
                      · obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hA
                        exact hρ1 _ (List.getElem_mem hj)
                      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hB
                        obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hr
                        exact hρ2 D₂[j] (List.getElem_mem hj)
                    have hDcov : ∀ q ∈ D, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2 := by
                      intro q hq
                      rw [mem_eraseDupsBy_beq, List.mem_append] at hq
                      rcases hq with hA | hB
                      · obtain ⟨j, hj, hne, rfl⟩ := mem_removeAtIdx_iff.1 hA
                        obtain ⟨p, hp, hpl, hpa⟩ := hcov1 _ (List.getElem_mem hj)
                        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                        have hmj : m ≠ j₁ := by
                          rintro rfl
                          exact hne (huniq1 j k₁ hj hk₁ p₁ (List.getElem_mem hj1) hpl hlq1 hpa haq1)
                        exact ⟨C₁[m], hite.symm ▸ mem_eraseDupsBy_beq.2
                          (List.mem_append_left _ (mem_removeAtIdx_iff.2 ⟨m, hm, hmj, rfl⟩)),
                          hpl, hpa⟩
                      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hB
                        obtain ⟨j, hj, hne, rfl⟩ := mem_removeAtIdx_iff.1 hr
                        obtain ⟨p, hp, hpl, hpa⟩ := hcov2 _ (List.getElem_mem hj)
                        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                        have hmj : m ≠ j₂ := by
                          rintro rfl
                          exact hne (huniq2 j k₂ hj hk₂ p₂ (List.getElem_mem hj2) hpl hlq2 hpa haq2)
                        have hrE' : (D₂[j]).1.1 ∈ (Φ.restrict ρ).existVars :=
                          of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _)
                            (List.all_eq_true.1 hwfD2 _ (List.getElem_mem hj))).1
                        have hrE : (D₂[j]).1.1 ∈ Φ.existVars := by
                          rw [PCNF.existVars_restrict, List.mem_filter] at hrE'; exact hrE'.1
                        have hndR := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                          (List.all_eq_true.1 hwfD2 _ (List.getElem_mem hj))).2).2
                        have hndP := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                          (List.all_eq_true.1 hwfC2 _ (List.getElem_mem hm))).2).2
                        refine ⟨((C₂[m]).1, annInstAux Φ (C₂[m]).1.1 (C₂[m]).2 p₁.2),
                          hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_right _
                            (List.mem_map.2 ⟨C₂[m], mem_removeAtIdx_iff.2 ⟨m, hm, hmj, rfl⟩, rfl⟩)),
                          hpl, ?_⟩
                        rw [← hpl]
                        exact annRefinesStrict_annInstAux hndR hndP hndQ1 hndP1 hΦ'U
                          (hΦ'P _ hrE (hρ2 _ (List.getElem_mem hj))) hpa haq1
                    have hDE : ∀ q ∈ D, Ekeys q.1 := fun q hq ↦ by
                      obtain ⟨p, hp, hl, _⟩ := hDcov q hq
                      exact ⟨ls[k], List.getElem_mem hkLt, p, hp, hl⟩
                    have hDU : ∀ q ∈ D, ∀ r ∈ q.2, Ukeys r.1 := fun q hq r hr ↦ by
                      rw [mem_eraseDupsBy_beq, List.mem_append] at hq
                      rcases hq with hA | hB
                      · obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hA
                        exact ((houtMeta _ (List.getElem_mem hidx1)).2.1 _ (List.getElem_mem hj)).2
                          r hr
                      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hB
                        obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hs
                        rcases mem_annInstAux_iff.1 hr with h1 | ⟨h2, _, _, _⟩
                        · exact ((houtMeta _ (List.getElem_mem hidx2)).2.1 _
                            (List.getElem_mem hj)).2
                            r h1
                        · exact ((houtMeta _ (List.getElem_mem hidx1)).2.1 _
                            (List.getElem_mem hk₁)).2 r h2
                    refine hfinish (out ++ [(D, .res idx1 idx2 k₁ k₂)]) out.length
                      (hout.append_step hstep) (by simp) (by simp) (by simp)
                      (fun j hj ↦ List.getElem_append_left hj) (fun j hj hge ↦ ?_)
                      (by simpa using hDlen) (by simpa using hDρ) (by simpa using hDcov)
                      (by simpa using hDE) (by simpa using hDU)
                    have hjeq : j = out.length := by simp at hj; omega
                    subst hjeq
                    simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                      List.getElem_cons_zero]
                    exact ⟨hDlen, fun q hq ↦ ⟨hDE q hq, hDU q hq⟩, by
                      simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
                        Order.lt_add_one_iff]
                      exact ⟨hidx1.le, hidx2.le, by omega, by omega⟩⟩
                  · -- `D₂` has no refiner of `p₂`: instantiate `D₂` by `starFreePairs p₁.2`!
                    refine hInstStep idx2 hidx2 p₁.2 hndP1 hP1U hP1Uk hD2len hρ2 fun q hq ↦ ?_
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
                    obtain ⟨p, hp, hql, hqa⟩ := hcov2 _ (List.getElem_mem hj)
                    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                    have hmj : m ≠ j₂ := by
                      rintro rfl; exact h2p ⟨j, hj, hql, hqa⟩
                    have hqE' : (D₂[j]).1.1 ∈ (Φ.restrict ρ).existVars :=
                      of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _)
                        (List.all_eq_true.1 hwfD2 _ (List.getElem_mem hj))).1
                    have hqE : (D₂[j]).1.1 ∈ Φ.existVars := by
                      rw [PCNF.existVars_restrict, List.mem_filter] at hqE'; exact hqE'.1
                    have hndQ := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                      (List.all_eq_true.1 hwfD2 _ (List.getElem_mem hj))).2).2
                    have hndP := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                      (List.all_eq_true.1 hwfC2 _ (List.getElem_mem hm))).2).2
                    refine ⟨((C₂[m]).1, annInstAux Φ (C₂[m]).1.1 (C₂[m]).2 p₁.2),
                      hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_right _
                        (List.mem_map.2 ⟨C₂[m], mem_removeAtIdx_iff.2 ⟨m, hm, hmj, rfl⟩, rfl⟩)),
                      hql, ?_⟩
                    rw [← hql]
                    exact annRefinesStrict_annInstAux hndQ hndP
                      (by rw [List.map_map]; exact nodup_map_fst_starFreePairs hndP1) hndP1
                      hΦ'U (hΦ'P _ hqE (hρ2 _ (List.getElem_mem hj))) hqa
                      (annRefinesStrict_starFreePairs p₁.2 hndP1)
                · -- `D₁` has no refiner of `p₁`: `D₁` ALREADY refines `C`!
                  have hD1covC : ∀ q ∈ D₁, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2 := by
                    intro q hq
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
                    obtain ⟨p, hp, hql, hqa⟩ := hcov1 _ (List.getElem_mem hj)
                    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                    have hmj : m ≠ j₁ := by
                      rintro rfl; exact h1p ⟨j, hj, hql, hqa⟩
                    exact ⟨C₁[m], hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_left _
                      (mem_removeAtIdx_iff.2 ⟨m, hm, hmj, rfl⟩)), hql, hqa⟩
                  refine hfinish out idx1 hout le_rfl (by omega) hidx1 (fun _ _ ↦ rfl)
                    (fun _ hi hge ↦ by omega) (hD1len.trans (by omega)) hρ1 hD1covC
                    (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx1)).2.1 q hq).1)
                    (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx1)).2.1 q hq).2)
          · -- Branch 2: `((removeAtIdx C₁ j₁).map (inst p₂.2) ++ removeAtIdx C₂ j₂).eraseDupsBy`
            obtain ⟨hc2, hite⟩ := Eq.mp (Bool.and_eq_true _ _) hbr2
            rw [decide_eq_true_eq] at hite
            obtain ⟨hsf1, hsub12⟩ := Eq.mp (Bool.and_eq_true _ _) hc2
            rcases hspec i₂ h2k with hsat2 | ⟨idx2, hmi2, hidx2, hρ2, hcov2, huniq2⟩
            · obtain ⟨q, hq, hρq⟩ := hsat2
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
              have hjj2 : j = j₂ := by
                by_contra hne
                exact hCsat C₂[j]
                  (hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_right _
                  (mem_removeAtIdx_iff.2 ⟨j, hj, hne, rfl⟩))) hρq
              subst hjj2
              rcases hspec i₁ h1k with hsat1 | ⟨idx1, hmi1, hidx1, hρ1, hcov1, huniq1⟩
              · obtain ⟨p, hp, hρp⟩ := hsat1
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
                by_cases hjj1 : j = j₁
                · subst hjj1; dsimp only [p₁, p₂] at hvar ht1 hf2
                  rw [← hvar, hf2] at hρq; rw [ht1] at hρp
                  rw [hρp] at hρq; cases hρq
                · exact absurd (hCsat ((C₁[j]).1, annInstAux Φ (C₁[j]).1.1 (C₁[j]).2 p₂.2)
                    (hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_left _
                      (List.mem_map.2 ⟨C₁[j], mem_removeAtIdx_iff.2 ⟨j, hj, hjj1, rfl⟩, rfl⟩)))
                    hρp) id
              · have hD1len : (out[idx1]).1.length ≤ L :=
                  (length_le_of_atMostOnePerTarget hcov1 huniq1).trans
                    (hlenClause _ (List.getElem_mem h1Lt))
                have hwfD1 := hout.clauseWfB hidx1
                refine hInstStep idx1 hidx1 p₂.2 hndP2 hP2U hP2Uk hD1len hρ1 fun q hq ↦ ?_
                obtain ⟨p, hp, hql, hqa⟩ := hcov1 q hq
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
                have hjj1 : j ≠ j₁ := by
                  rintro rfl
                  have := hρ1 q hq; rw [hql] at this; dsimp only [p₁, p₂] at hvar
                  rw [← hvar] at hρq; rw [this] at hρq; cases hρq
                have hqE' : q.1.1 ∈ (Φ.restrict ρ).existVars :=
                  of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _) (List.all_eq_true.1 hwfD1 q hq)).1
                have hqE : q.1.1 ∈ Φ.existVars := by
                  rw [PCNF.existVars_restrict, List.mem_filter] at hqE'; exact hqE'.1
                have hndQ := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                  (List.all_eq_true.1 hwfD1 q hq)).2).2
                have hndP := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                  (List.all_eq_true.1 hwfC1 _ (List.getElem_mem hj))).2).2
                refine ⟨((C₁[j]).1, annInstAux Φ (C₁[j]).1.1 (C₁[j]).2 p₂.2),
                  hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_left _
                    (List.mem_map.2 ⟨C₁[j], mem_removeAtIdx_iff.2 ⟨j, hj, hjj1, rfl⟩, rfl⟩)), hql,
                  ?_⟩
                rw [← hql]
                exact annRefinesStrict_annInstAux hndQ hndP
                  (by rw [List.map_map]; exact nodup_map_fst_starFreePairs hndP2) hndP2
                  hΦ'U (hΦ'P q.1.1 hqE (hρ1 q hq)) hqa (annRefinesStrict_starFreePairs p₂.2 hndP2)
            · rcases hspec i₁ h1k with hsat1 | ⟨idx1, hmi1, hidx1, hρ1, hcov1, huniq1⟩
              · obtain ⟨p, hp, hρp⟩ := hsat1
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
                have hjj1 : j = j₁ := by
                  by_contra hne
                  exact hCsat ((C₁[j]).1, annInstAux Φ (C₁[j]).1.1 (C₁[j]).2 p₂.2)
                    (hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_left _
                      (List.mem_map.2 ⟨C₁[j], mem_removeAtIdx_iff.2 ⟨j, hj, hne, rfl⟩, rfl⟩))) hρp
                subst hjj1
                have hD2len : (out[idx2]).1.length ≤ L :=
                  (length_le_of_atMostOnePerTarget hcov2 huniq2).trans
                    (hlenClause _ (List.getElem_mem h2Lt))
                have hD2covC : ∀ q ∈ (out[idx2]).1, ∃ p ∈ C, q.1 = p.1 ∧
                  AnnRefinesStrict q.2 p.2 := by
                  intro q hq
                  obtain ⟨p, hp, hql, hqa⟩ := hcov2 q hq
                  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                  have hmj2 : m ≠ j₂ := by
                    rintro rfl
                    have := hρ2 q hq; rw [hql, ← hvar] at this; rw [this] at hρp; cases hρp
                  exact ⟨C₂[m], hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_right _
                    (mem_removeAtIdx_iff.2 ⟨m, hm, hmj2, rfl⟩)), hql, hqa⟩
                refine hfinish out idx2 hout le_rfl (by omega) hidx2 (fun _ _ ↦ rfl)
                  (fun _ hi hge ↦ by omega) (by omega) hρ2 hD2covC
                  (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx2)).2.1 q hq).1)
                  (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx2)).2.1 q hq).2)
              · set D₁ := (out[idx1]).1
                set D₂ := (out[idx2]).1
                have hD1len : D₁.length ≤ L :=
                  (length_le_of_atMostOnePerTarget hcov1 huniq1).trans
                    (hlenClause _ (List.getElem_mem h1Lt))
                have hD2len : D₂.length ≤ L :=
                  (length_le_of_atMostOnePerTarget hcov2 huniq2).trans
                    (hlenClause _ (List.getElem_mem h2Lt))
                have hwfD1 := hout.clauseWfB hidx1
                have hwfD2 := hout.clauseWfB hidx2
                by_cases h2p : ∃ (k₂ : ℕ) (hk₂ : k₂ < D₂.length), (D₂[k₂]).1 = p₂.1 ∧
                    AnnRefinesStrict (D₂[k₂]).2 p₂.2
                · by_cases h1p : ∃ (k₁ : ℕ) (hk₁ : k₁ < D₁.length), (D₁[k₁]).1 = p₁.1 ∧
                      AnnRefinesStrict (D₁[k₁]).2 p₁.2
                  · obtain ⟨k₁, hk₁, hlq1, haq1⟩ := h1p
                    obtain ⟨k₂, hk₂, hlq2, haq2⟩ := h2p
                    set q₁ := D₁[k₁]
                    set q₂ := D₂[k₂]
                    have hndQ1 := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                      (List.all_eq_true.1 hwfD1 _ (List.getElem_mem hk₁))).2).2
                    have hndQ2 := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                      (List.all_eq_true.1 hwfD2 _ (List.getElem_mem hk₂))).2).2
                    have hsfQ1 : annStarFreeB q₁.2 = true := by
                      refine List.all_eq_true.2 fun r hr ↦ ?_
                      have hlu := (annLookup_eq_some_iff_of_nodup hndQ1).2 hr
                      rcases haq1 r.1 with heq | hs
                      · rw [hlu] at heq
                        exact List.all_eq_true.1 hsf1 r
                          ((annLookup_eq_some_iff_of_nodup hndP1).1 heq.symm)
                      · have := List.all_eq_true.1 hsf1 (r.1, .star)
                          ((annLookup_eq_some_iff_of_nodup hndP1).1 hs)
                        simp at this
                    have hsubQ12 : annSubB q₁.2 q₂.2 = true := by
                      refine List.all_eq_true.2 fun r hr ↦ ?_
                      have hlu := (annLookup_eq_some_iff_of_nodup hndQ1).2 hr
                      have hluP1 : annLookup p₁.2 r.1 = some r.2 := by
                        rcases haq1 r.1 with heq | hs
                        · exact heq.symm.trans hlu
                        · have := List.all_eq_true.1 hsf1 (r.1, .star)
                            ((annLookup_eq_some_iff_of_nodup hndP1).1 hs)
                          simp at this
                      have hmemP1 := (annLookup_eq_some_iff_of_nodup hndP1).1 hluP1
                      have hluP2 : annLookup p₂.2 r.1 = some r.2 :=
                        beq_iff_eq.1 (List.all_eq_true.1 hsub12 r hmemP1)
                      have hneS : r.2 ≠ .star := by
                        have := List.all_eq_true.1 hsf1 r hmemP1; simpa using this
                      rcases haq2 r.1 with heq | hs
                      · rw [heq, hluP2]; simp
                      · rw [hluP2] at hs; exact absurd (Option.some.inj hs) hneS
                    set D := ((removeAtIdx D₁ k₁).map (fun q ↦
                      (q.1, annInstAux (Φ.restrict ρ) q.1.1 q.2 q₂.2)) ++
                        removeAtIdx D₂ k₂).eraseDupsBy
                      (· == ·)
                    have hwfD : irmClauseWfB (Φ.restrict ρ) D = true := by
                      rw [irmClauseWfB_eq_true_iff]
                      intro q hq
                      rw [mem_eraseDupsBy_beq, List.mem_append] at hq
                      rcases hq with hA | hB
                      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hA
                        obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hr
                        have hrwf := irmClauseWfB_eq_true_iff.1 hwfD1 _ (List.getElem_mem hj)
                        exact ⟨hrwf.1, annWfB_annInstAux hrwf.2 hndQ2⟩
                      · obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hB
                        exact irmClauseWfB_eq_true_iff.1 hwfD2 _ (List.getElem_mem hj)
                    have hstep : checkIRMStepB (Φ.restrict ρ)
                        (out ++ [(D, .res idx1 idx2 k₁ k₂)]) out.length
                        (D, .res idx1 idx2 k₁ k₂) = true := by
                      rw [checkIRMStepB_res]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD, true_and]
                      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx1,
                        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx2,
                        List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂]
                      exact ⟨⟨⟨⟨⟨⟨⟨hidx1, hidx2⟩, hk₁⟩, hk₂⟩,
                        by rw [hlq1, hlq2, hvar]⟩, by rw [hlq1, ht1]⟩,
                        by rw [hlq2, hf2]⟩,
                        Eq.mpr (Bool.or_eq_true _ _) (Or.inr (Eq.mpr (Bool.and_eq_true _ _)
                          ⟨Eq.mpr (Bool.and_eq_true _ _) ⟨hsfQ1, hsubQ12⟩, decide_eq_true rfl⟩))⟩
                    have hDlen : D.length ≤ 2 * L := by
                      have h1 : D.length ≤ ((removeAtIdx D₁ k₁).map (fun q ↦
                          (q.1, annInstAux (Φ.restrict ρ) q.1.1 q.2 q₂.2)) ++
                          removeAtIdx D₂ k₂).length := (eraseDupsBy_sublist_ir _ _).length_le
                      have hr1 := length_removeAtIdx_le D₁ k₁
                      have hr2 := length_removeAtIdx_le D₂ k₂
                      simp only [List.length_append, List.length_map] at h1
                      omega
                    have hDρ : ∀ q ∈ D, ρ q.1.1 = none := fun q hq ↦ by
                      rw [mem_eraseDupsBy_beq, List.mem_append] at hq
                      rcases hq with hA | hB
                      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hA
                        obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hr
                        exact hρ1 D₁[j] (List.getElem_mem hj)
                      · obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hB
                        exact hρ2 _ (List.getElem_mem hj)
                    have hDcov : ∀ q ∈ D, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2 := by
                      intro q hq
                      rw [mem_eraseDupsBy_beq, List.mem_append] at hq
                      rcases hq with hA | hB
                      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hA
                        obtain ⟨j, hj, hne, rfl⟩ := mem_removeAtIdx_iff.1 hr
                        obtain ⟨p, hp, hpl, hpa⟩ := hcov1 _ (List.getElem_mem hj)
                        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                        have hmj : m ≠ j₁ := by
                          rintro rfl
                          exact hne (huniq1 j k₁ hj hk₁ p₁ (List.getElem_mem hj1) hpl hlq1 hpa haq1)
                        have hrE' : (D₁[j]).1.1 ∈ (Φ.restrict ρ).existVars :=
                          of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _)
                            (List.all_eq_true.1 hwfD1 _ (List.getElem_mem hj))).1
                        have hrE : (D₁[j]).1.1 ∈ Φ.existVars := by
                          rw [PCNF.existVars_restrict, List.mem_filter] at hrE'; exact hrE'.1
                        have hndR := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                          (List.all_eq_true.1 hwfD1 _ (List.getElem_mem hj))).2).2
                        have hndP := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                          (List.all_eq_true.1 hwfC1 _ (List.getElem_mem hm))).2).2
                        refine ⟨((C₁[m]).1, annInstAux Φ (C₁[m]).1.1 (C₁[m]).2 p₂.2),
                          hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_left _
                            (List.mem_map.2 ⟨C₁[m], mem_removeAtIdx_iff.2 ⟨m, hm, hmj, rfl⟩, rfl⟩)),
                          hpl, ?_⟩
                        rw [← hpl]
                        exact annRefinesStrict_annInstAux hndR hndP hndQ2 hndP2 hΦ'U
                          (hΦ'P _ hrE (hρ1 _ (List.getElem_mem hj))) hpa haq2
                      · obtain ⟨j, hj, hne, rfl⟩ := mem_removeAtIdx_iff.1 hB
                        obtain ⟨p, hp, hpl, hpa⟩ := hcov2 _ (List.getElem_mem hj)
                        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                        have hmj : m ≠ j₂ := by
                          rintro rfl
                          exact hne (huniq2 j k₂ hj hk₂ p₂ (List.getElem_mem hj2) hpl hlq2 hpa haq2)
                        exact ⟨C₂[m], hite.symm ▸ mem_eraseDupsBy_beq.2
                          (List.mem_append_right _ (mem_removeAtIdx_iff.2 ⟨m, hm, hmj, rfl⟩)),
                          hpl, hpa⟩
                    have hDE : ∀ q ∈ D, Ekeys q.1 := fun q hq ↦ by
                      obtain ⟨p, hp, hl, _⟩ := hDcov q hq
                      exact ⟨ls[k], List.getElem_mem hkLt, p, hp, hl⟩
                    have hDU : ∀ q ∈ D, ∀ r ∈ q.2, Ukeys r.1 := fun q hq r hr ↦ by
                      rw [mem_eraseDupsBy_beq, List.mem_append] at hq
                      rcases hq with hA | hB
                      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hA
                        obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hs
                        rcases mem_annInstAux_iff.1 hr with h1 | ⟨h2, _, _, _⟩
                        · exact ((houtMeta _ (List.getElem_mem hidx1)).2.1 _
                            (List.getElem_mem hj)).2
                            r h1
                        · exact ((houtMeta _ (List.getElem_mem hidx2)).2.1 _
                            (List.getElem_mem hk₂)).2 r h2
                      · obtain ⟨j, hj, _, rfl⟩ := mem_removeAtIdx_iff.1 hB
                        exact ((houtMeta _ (List.getElem_mem hidx2)).2.1 _ (List.getElem_mem hj)).2
                          r hr
                    refine hfinish (out ++ [(D, .res idx1 idx2 k₁ k₂)]) out.length
                      (hout.append_step hstep) (by simp) (by simp) (by simp)
                      (fun j hj ↦ List.getElem_append_left hj) (fun j hj hge ↦ ?_)
                      (by simpa using hDlen) (by simpa using hDρ) (by simpa using hDcov)
                      (by simpa using hDE) (by simpa using hDU)
                    have hjeq : j = out.length := by simp at hj; omega
                    subst hjeq
                    simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                      List.getElem_cons_zero]
                    exact ⟨hDlen, fun q hq ↦ ⟨hDE q hq, hDU q hq⟩, by
                      simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
                        Order.lt_add_one_iff]
                      exact ⟨hidx1.le, hidx2.le, by omega, by omega⟩⟩
                  · refine hInstStep idx1 hidx1 p₂.2 hndP2 hP2U hP2Uk hD1len hρ1 fun q hq ↦ ?_
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
                    obtain ⟨p, hp, hql, hqa⟩ := hcov1 _ (List.getElem_mem hj)
                    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                    have hmj : m ≠ j₁ := by rintro rfl; exact h1p ⟨j, hj, hql, hqa⟩
                    have hqE' : (D₁[j]).1.1 ∈ (Φ.restrict ρ).existVars :=
                      of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _)
                        (List.all_eq_true.1 hwfD1 _ (List.getElem_mem hj))).1
                    have hqE : (D₁[j]).1.1 ∈ Φ.existVars := by
                      rw [PCNF.existVars_restrict, List.mem_filter] at hqE'; exact hqE'.1
                    have hndQ := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                      (List.all_eq_true.1 hwfD1 _ (List.getElem_mem hj))).2).2
                    have hndP := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                      (List.all_eq_true.1 hwfC1 _ (List.getElem_mem hm))).2).2
                    refine ⟨((C₁[m]).1, annInstAux Φ (C₁[m]).1.1 (C₁[m]).2 p₂.2),
                      hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_left _
                        (List.mem_map.2 ⟨C₁[m], mem_removeAtIdx_iff.2 ⟨m, hm, hmj, rfl⟩, rfl⟩)),
                      hql, ?_⟩
                    rw [← hql]
                    exact annRefinesStrict_annInstAux hndQ hndP
                      (by rw [List.map_map]; exact nodup_map_fst_starFreePairs hndP2) hndP2
                      hΦ'U (hΦ'P _ hqE (hρ1 _ (List.getElem_mem hj))) hqa
                      (annRefinesStrict_starFreePairs p₂.2 hndP2)
                · have hD2covC : ∀ q ∈ D₂, ∃ p ∈ C, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2 := by
                    intro q hq
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
                    obtain ⟨p, hp, hql, hqa⟩ := hcov2 _ (List.getElem_mem hj)
                    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
                    have hmj : m ≠ j₂ := by rintro rfl; exact h2p ⟨j, hj, hql, hqa⟩
                    exact ⟨C₂[m], hite.symm ▸ mem_eraseDupsBy_beq.2 (List.mem_append_right _
                      (mem_removeAtIdx_iff.2 ⟨m, hm, hmj, rfl⟩)), hql, hqa⟩
                  refine hfinish out idx2 hout le_rfl (by omega) hidx2 (fun _ _ ↦ rfl)
                    (fun _ hi hge ↦ by omega) (hD2len.trans (by omega)) hρ2 hD2covC
                    (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx2)).2.1 q hq).1)
                    (fun q hq ↦ ((houtMeta _ (List.getElem_mem hidx2)).2.1 q hq).2)
  exact hprefix ls.length le_rfl

end PrenexQBF
end PaperLib
