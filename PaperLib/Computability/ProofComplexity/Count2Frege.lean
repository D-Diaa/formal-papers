module

public import PaperLib.Computability.ProofComplexity.CountPrincipleSwitching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sub-Exponential `AC⁰`-Frege Size Lower Bound for `Count₂(n)`

This module proves the classical sub-exponential lower bound on the size of bounded-depth
unbounded-fan-in Frege (`AC⁰`-Frege) refutations of the odd-order perfect matching principle
`Count₂(n)` (`count2CNF n`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Given a depth-`d` refutation `L` of `count2CNF n` of size `s < 2 ^ (n ^ c)` (for
`c = 1 / 6 ^ (d + 2)` and sufficiently large odd `n`), we iterate the Matching Switching Lemma
(`matching_switching_lemma`) across depths `k = 1, ..., d` along the odd unmatched-vertex schedule
`ℓ(k) = 2 * B ^ (6 ^ (d + 1 - k)) + 1` (`B = ⌊n ^ c⌋`) to construct a `k`-evaluation assigning a
shallow matching decision tree (of height at most `2 * (B + 2)`) to every subformula of `L`.
We then prove by induction on `AC0Frege.IsProof` that every derived line evaluates identically to
`true` on all branches extending the final restriction `ρ d`, contradicting `.bot ∈ L`.

## Main results

* `PaperLib.ProofComplexity.count2CNF_ac0Frege_size_lower_bound_proved`: for every depth `d : ℕ`,
  there exist `c > 0` and `N₀ : ℕ` such that every depth-`d` `AC⁰`-Frege refutation of
  `count2CNF n` for odd `n ≥ N₀` has size at least `2 ^ (n ^ c)`.

## References

* P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, and P. Pudlák, *Lower bounds on Hilbert's
  Nullstellensatz and propositional proofs*, FOCS 1994, pp. 794–806, doi:10.1109/SFCS.1994.365714.
* J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge
  University Press, 1995, Theorem 12.6.1, ISBN 978-0-521-45205-2.
-/

public section

namespace PaperLib.ProofComplexity

open Finset

/-! ### Subformula enumeration and depth-indexed matching decision tree evaluation -/

/-- List of all subformulas of a `DepthFormula` (with multiplicity; length equals `φ.size`). -/
private def subformulas {V : Type*} : DepthFormula V → List (DepthFormula V)
  | .bot => [.bot]
  | .var v => [.var v]
  | .neg φ => .neg φ :: subformulas φ
  | .or L => .or L :: L.flatMap subformulas
  | .and L => .and L :: L.flatMap subformulas

private theorem length_subformulas {V : Type*} :
    ∀ φ : DepthFormula V, (subformulas φ).length = φ.size
  | .bot => by simp [subformulas]
  | .var _ => by simp [subformulas]
  | .neg φ => by
      simp only [subformulas, List.length_cons, DepthFormula.size_neg, length_subformulas φ]
      omega
  | .or L => by
      simp only [subformulas, List.length_cons, DepthFormula.size_or, List.length_flatMap]
      have h : L.map (fun ψ => (subformulas ψ).length) = L.map DepthFormula.size :=
        List.map_congr_left fun ψ _ => length_subformulas ψ
      rw [h]; omega
  | .and L => by
      simp only [subformulas, List.length_cons, DepthFormula.size_and, List.length_flatMap]
      have h : L.map (fun ψ => (subformulas ψ).length) = L.map DepthFormula.size :=
        List.map_congr_left fun ψ _ => length_subformulas ψ
      rw [h]; omega
termination_by φ => φ

private theorem self_mem_subformulas {V : Type*} (φ : DepthFormula V) : φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

private theorem subformulas_neg_sub {V : Type*} {φ ψ : DepthFormula V}
    (h : ψ ∈ subformulas φ) : ψ ∈ subformulas (.neg φ) := by
  rw [subformulas]; exact List.mem_cons_of_mem _ h

private theorem subformulas_or_sub {V : Type*} {L : List (DepthFormula V)} {φ ψ : DepthFormula V}
    (hφ : φ ∈ L) (hψ : ψ ∈ subformulas φ) : ψ ∈ subformulas (.or L) := by
  rw [subformulas]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨φ, hφ, hψ⟩)

private theorem subformulas_and_sub {V : Type*} {L : List (DepthFormula V)} {φ ψ : DepthFormula V}
    (hφ : φ ∈ L) (hψ : ψ ∈ subformulas φ) : ψ ∈ subformulas (.and L) := by
  rw [subformulas]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨φ, hφ, hψ⟩)

private theorem depth_lt_or {V : Type*} {L : List (DepthFormula V)} {ψ : DepthFormula V}
    (hψ : ψ ∈ L) : ψ.depth < (DepthFormula.or L).depth := by
  have hle : ψ.depth ≤ (L.map DepthFormula.depth).foldr max 0 := by
    induction L with
    | nil => cases hψ
    | cons a tl ih =>
      rcases List.mem_cons.1 hψ with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)
  simp only [DepthFormula.depth_or]
  omega

private theorem depth_lt_and {V : Type*} {L : List (DepthFormula V)} {ψ : DepthFormula V}
    (hψ : ψ ∈ L) : ψ.depth < (DepthFormula.and L).depth := by
  have hle : ψ.depth ≤ (L.map DepthFormula.depth).foldr max 0 := by
    induction L with
    | nil => cases hψ
    | cons a tl ih =>
      rcases List.mem_cons.1 hψ with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)
  simp only [DepthFormula.depth_and]
  omega

private theorem depth_le_of_mem_subformulas {V : Type*} :
    ∀ {φ ψ : DepthFormula V}, ψ ∈ subformulas φ → ψ.depth ≤ φ.depth
  | .bot, ψ, h => by rw [subformulas, List.mem_singleton] at h; subst h; exact le_rfl
  | .var v, ψ, h => by rw [subformulas, List.mem_singleton] at h; subst h; exact le_rfl
  | .neg φ, ψ, h => by
      rw [subformulas] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact le_rfl
      · simpa [DepthFormula.depth_neg] using depth_le_of_mem_subformulas h
  | .or L, ψ, h => by
      rw [subformulas] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact le_rfl
      · obtain ⟨χ, hχ, hψ⟩ := List.mem_flatMap.1 h
        have h1 := depth_le_of_mem_subformulas hψ
        have h2 := depth_lt_or hχ
        omega
  | .and L, ψ, h => by
      rw [subformulas] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact le_rfl
      · obtain ⟨χ, hχ, hψ⟩ := List.mem_flatMap.1 h
        have h1 := depth_le_of_mem_subformulas hψ
        have h2 := depth_lt_and hχ
        omega
termination_by φ => φ

/-- All subformulas occurring anywhere in a proof `L`. -/
private def allSubformulas {V : Type*} (L : List (DepthFormula V)) : List (DepthFormula V) :=
  L.flatMap subformulas

private theorem length_allSubformulas {V : Type*} (L : List (DepthFormula V)) :
    (allSubformulas L).length = AC0Frege.proofSize L := by
  rw [allSubformulas, List.length_flatMap, AC0Frege.proofSize_eq_sum]
  congr 1
  exact List.map_congr_left fun φ _ => length_subformulas φ

private theorem subformulas_trans {V : Type*} :
    ∀ {a b c : DepthFormula V}, b ∈ subformulas a → c ∈ subformulas b → c ∈ subformulas a
  | .bot, _, _, hb, hc => by rw [subformulas, List.mem_singleton] at hb; subst hb; exact hc
  | .var _, _, _, hb, hc => by rw [subformulas, List.mem_singleton] at hb; subst hb; exact hc
  | .neg a, _, _, hb, hc => by
      rw [subformulas] at hb ⊢
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [subformulas] at hc; exact hc
      · exact List.mem_cons_of_mem _ (subformulas_trans hb hc)
  | .or S, _, _, hb, hc => by
      rw [subformulas] at hb ⊢
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [subformulas] at hc; exact hc
      · obtain ⟨x, hxS, hbx⟩ := List.mem_flatMap.1 hb
        exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hxS, subformulas_trans hbx hc⟩)
  | .and S, _, _, hb, hc => by
      rw [subformulas] at hb ⊢
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [subformulas] at hc; exact hc
      · obtain ⟨x, hxS, hbx⟩ := List.mem_flatMap.1 hb
        exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hxS, subformulas_trans hbx hc⟩)
termination_by a => a

private theorem subformulas_subset_allSubformulas {V : Type*} {L : List (DepthFormula V)}
    {φ ψ : DepthFormula V} (hφ : φ ∈ allSubformulas L) (hψ : ψ ∈ subformulas φ) :
    ψ ∈ allSubformulas L := by
  obtain ⟨χ, hχL, hφχ⟩ := List.mem_flatMap.1 hφ
  exact List.mem_flatMap.2 ⟨χ, hχL, subformulas_trans hφχ hψ⟩

private theorem isProof_depth_le {V : Type*} {Γ L : List (DepthFormula V)} {d : ℕ}
    (h : AC0Frege.IsProof Γ d L) : ∀ φ ∈ L, φ.depth ≤ d := by
  induction h with
  | nil => intro _ h; cases h
  | hyp _ _ hd ih => exact List.forall_mem_cons.2 ⟨hd, ih⟩
  | ax _ _ hd ih => exact List.forall_mem_cons.2 ⟨hd, ih⟩
  | mp _ _ _ hd ih => exact List.forall_mem_cons.2 ⟨hd, ih⟩
  | andIntro _ _ hd ih => exact List.forall_mem_cons.2 ⟨hd, ih⟩
  | orWeak _ _ _ hd ih => exact List.forall_mem_cons.2 ⟨hd, ih⟩

/-- Depth-indexed `k`-evaluation assigning a matching decision tree to every `DepthFormula`,
using the chain of restrictions `ρ : ℕ → PM n` and switching budget `s_sw`. -/
private def evalTree {n : ℕ} (s_sw : ℕ) (ρ : ℕ → PM n) : DepthFormula (Edge n) → MDT n
  | .bot => .leaf false
  | .var e => MDT.ofEdge e
  | .neg φ => (evalTree s_sw ρ φ).neg
  | .or L =>
    let k := (DepthFormula.or L).depth
    let F := L.flatMap fun ψ =>
      ((evalTree s_sw ρ ψ).branchesDelta (ρ (k - 1))).filterMap fun p =>
        if p.2 then some p.1 else none
    (cdtAux F s_sw (ρ k)).getD (.leaf false)
  | .and L =>
    let k := (DepthFormula.and L).depth
    let F := L.flatMap fun ψ =>
      ((evalTree s_sw ρ ψ).branchesDelta (ρ (k - 1))).filterMap fun p =>
        if !p.2 then some p.1 else none
    ((cdtAux F s_sw (ρ k)).getD (.leaf false)).neg
termination_by φ => φ

/-- Matching DNF for an `.or L` node built at depth `k - 1`. -/
private def orDNF {n : ℕ} (s_sw : ℕ) (ρ : ℕ → PM n) (L : List (DepthFormula (Edge n))) :
    List (PM n) :=
  let k := (DepthFormula.or L).depth
  L.flatMap fun ψ =>
    ((evalTree s_sw ρ ψ).branchesDelta (ρ (k - 1))).filterMap fun p =>
      if p.2 then some p.1 else none

/-- Matching DNF for the negation of an `.and L` node built at depth `k - 1`. -/
private def andDNF {n : ℕ} (s_sw : ℕ) (ρ : ℕ → PM n) (L : List (DepthFormula (Edge n))) :
    List (PM n) :=
  let k := (DepthFormula.and L).depth
  L.flatMap fun ψ =>
    ((evalTree s_sw ρ ψ).branchesDelta (ρ (k - 1))).filterMap fun p =>
      if !p.2 then some p.1 else none

private theorem evalTree_or_eq {n : ℕ} (s_sw : ℕ) (ρ : ℕ → PM n)
    (L : List (DepthFormula (Edge n))) :
    evalTree s_sw ρ (.or L) = (cdtAux (orDNF s_sw ρ L) s_sw (ρ (DepthFormula.or L).depth)).getD
      (.leaf false) := by
  rw [evalTree]; rfl

private theorem evalTree_and_eq {n : ℕ} (s_sw : ℕ) (ρ : ℕ → PM n)
    (L : List (DepthFormula (Edge n))) :
    evalTree s_sw ρ (.and L) =
      ((cdtAux (andDNF s_sw ρ L) s_sw (ρ (DepthFormula.and L).depth)).getD (.leaf false)).neg := by
  rw [evalTree]; rfl

private theorem evalTree_congr {n : ℕ} (s_sw : ℕ) {ρ₁ ρ₂ : ℕ → PM n} :
    ∀ φ : DepthFormula (Edge n), (∀ j ≤ φ.depth, ρ₁ j = ρ₂ j) →
      evalTree s_sw ρ₁ φ = evalTree s_sw ρ₂ φ
  | .bot, _ => by rw [evalTree, evalTree]
  | .var _, _ => by rw [evalTree, evalTree]
  | .neg φ, h => by
      simp only [evalTree]
      congr 1
      exact evalTree_congr s_sw φ fun j hj => h j (by simpa using hj)
  | .or L, h => by
      rw [evalTree_or_eq, evalTree_or_eq]
      have hρk : ρ₁ (DepthFormula.or L).depth = ρ₂ (DepthFormula.or L).depth := h _ le_rfl
      have hρkm1 : ρ₁ ((DepthFormula.or L).depth - 1) = ρ₂ ((DepthFormula.or L).depth - 1) :=
        h _ (Nat.sub_le _ 1)
      have hF : orDNF s_sw ρ₁ L = orDNF s_sw ρ₂ L := by
        unfold orDNF
        refine List.flatMap_congr fun ψ hψ => ?_
        have hlt := depth_lt_or hψ
        rw [evalTree_congr s_sw ψ (fun j hj => h j (by omega)), hρkm1]
      rw [hF, hρk]
  | .and L, h => by
      rw [evalTree_and_eq, evalTree_and_eq]
      have hρk : ρ₁ (DepthFormula.and L).depth = ρ₂ (DepthFormula.and L).depth := h _ le_rfl
      have hρkm1 : ρ₁ ((DepthFormula.and L).depth - 1) = ρ₂ ((DepthFormula.and L).depth - 1) :=
        h _ (Nat.sub_le _ 1)
      have hF : andDNF s_sw ρ₁ L = andDNF s_sw ρ₂ L := by
        unfold andDNF
        refine List.flatMap_congr fun ψ hψ => ?_
        have hlt := depth_lt_and hψ
        rw [evalTree_congr s_sw ψ (fun j hj => h j (by omega)), hρkm1]
      rw [hF, hρk]
termination_by φ => φ

private theorem orDNF_congr {n : ℕ} (s_sw : ℕ) {ρ₁ ρ₂ : ℕ → PM n}
    (L : List (DepthFormula (Edge n)))
    (h : ∀ j < (DepthFormula.or L).depth, ρ₁ j = ρ₂ j) :
    orDNF s_sw ρ₁ L = orDNF s_sw ρ₂ L := by
  unfold orDNF
  have hpos : 0 < (DepthFormula.or L).depth := by simp
  have hkm1 : ρ₁ ((DepthFormula.or L).depth - 1) = ρ₂ ((DepthFormula.or L).depth - 1) :=
    h _ (by omega)
  refine List.flatMap_congr fun ψ hψ => ?_
  have hlt := depth_lt_or hψ
  rw [evalTree_congr s_sw ψ (fun j hj => h j (by omega)), hkm1]

private theorem andDNF_congr {n : ℕ} (s_sw : ℕ) {ρ₁ ρ₂ : ℕ → PM n}
    (L : List (DepthFormula (Edge n)))
    (h : ∀ j < (DepthFormula.and L).depth, ρ₁ j = ρ₂ j) :
    andDNF s_sw ρ₁ L = andDNF s_sw ρ₂ L := by
  unfold andDNF
  have hpos : 0 < (DepthFormula.and L).depth := by simp
  have hkm1 : ρ₁ ((DepthFormula.and L).depth - 1) = ρ₂ ((DepthFormula.and L).depth - 1) :=
    h _ (by omega)
  refine List.flatMap_congr fun ψ hψ => ?_
  have hlt := depth_lt_and hψ
  rw [evalTree_congr s_sw ψ (fun j hj => h j (by omega)), hkm1]

/-! ### Simultaneous evaluation of bounded lists of shallow trees -/

private theorem extendEvalMany {n H : ℕ} (T : DepthFormula (Edge n) → MDT n)
    (fs : List (DepthFormula (Edge n))) (hH : ∀ φ ∈ fs, (T φ).height ≤ H)
    (σ : PM n) (hunm : 2 * fs.length * H ≤ #(σ.unmatched)) :
    ∃ τ : PM n, σ.edges ⊆ τ.edges ∧ #(σ.unmatched) - 2 * fs.length * H ≤ #(τ.unmatched) ∧
      ∀ φ ∈ fs, ∃ b : Bool, (T φ).evalPartial τ = some b := by
  induction fs generalizing σ with
  | nil =>
    exact ⟨σ, Subset.rfl, by simp, fun _ h => by cases h⟩
  | cons φ rest ih =>
    have hφH : (T φ).height ≤ H := hH φ List.mem_cons_self
    have hrestH : ∀ ψ ∈ rest, (T ψ).height ≤ H :=
      fun ψ hψ => hH ψ (List.mem_cons_of_mem _ hψ)
    have hlen : (φ :: rest).length = rest.length + 1 := List.length_cons
    have h2φ : 2 * (T φ).height ≤ #(σ.unmatched) := by
      have : 2 * H ≤ 2 * (rest.length + 1) * H := by
        calc 2 * H = 2 * 1 * H := by ring
          _ ≤ 2 * (rest.length + 1) * H :=
            Nat.mul_le_mul_right H (Nat.mul_le_mul_left 2 (by omega))
      rw [hlen] at hunm
      omega
    obtain ⟨σ₁, bφ, hsub₁, hcard₁, heval₁⟩ := MDT.exists_extend_evalPartial (T φ) σ h2φ
    have hunm₁ : #(σ.unmatched) - 2 * H ≤ #(σ₁.unmatched) := by
      have ha := PM.card_unmatched_add σ
      have hb := PM.card_unmatched_add σ₁
      have hc := Finset.card_sdiff_add_card_eq_card hsub₁
      omega
    have h2rest : 2 * rest.length * H ≤ #(σ₁.unmatched) := by
      rw [hlen] at hunm
      have hmul : 2 * (rest.length + 1) * H = 2 * rest.length * H + 2 * H := by ring
      omega
    obtain ⟨τ, hsub₂, hunm₂, heval₂⟩ := ih hrestH σ₁ h2rest
    refine ⟨τ, hsub₁.trans hsub₂, ?_, ?_⟩
    · rw [hlen]
      have hmul : 2 * (rest.length + 1) * H = 2 * rest.length * H + 2 * H := by ring
      omega
    · intro ψ hψ
      rcases List.mem_cons.1 hψ with rfl | hψ
      · exact ⟨bφ, MDT.evalPartial_mono hsub₂ heval₁⟩
      · exact heval₂ ψ hψ

/-! ### `k`-evaluation soundness for `AC0Frege.IsProof` -/

/-- A `k`-evaluation on a subformula-closed list `Subs` at final restriction `ρ_fin`:
every `φ ∈ Subs` has a shallow tree of height `≤ H` whose `.or`/`.and` evaluations satisfy
matching-DNF soundness on all extensions of `ρ_fin`. -/
private structure GoodKEval (n H : ℕ) (Subs : List (DepthFormula (Edge n))) (ρ_fin : PM n) where
  tree : DepthFormula (Edge n) → MDT n
  height_le : ∀ φ ∈ Subs, (tree φ).height ≤ H
  bot_eq : tree .bot = .leaf false
  var_eq : ∀ e, tree (.var e) = MDT.ofEdge e
  neg_eq : ∀ φ, tree (.neg φ) = (tree φ).neg
  or_true : ∀ S, DepthFormula.or S ∈ Subs → ∀ σ : PM n, ρ_fin.edges ⊆ σ.edges →
    (tree (.or S)).evalPartial σ = some true → ∃ ψ ∈ S, (tree ψ).evalPartial σ = some true
  or_false : ∀ S, DepthFormula.or S ∈ Subs → ∀ σ : PM n, ρ_fin.edges ⊆ σ.edges →
    (tree (.or S)).evalPartial σ = some false → ∀ ψ ∈ S, (tree ψ).evalPartial σ ≠ some true
  and_false : ∀ S, DepthFormula.and S ∈ Subs → ∀ σ : PM n, ρ_fin.edges ⊆ σ.edges →
    (tree (.and S)).evalPartial σ = some false → ∃ ψ ∈ S, (tree ψ).evalPartial σ = some false
  and_true : ∀ S, DepthFormula.and S ∈ Subs → ∀ σ : PM n, ρ_fin.edges ⊆ σ.edges →
    (tree (.and S)).evalPartial σ = some true → ∀ ψ ∈ S, (tree ψ).evalPartial σ ≠ some false

/-- A formula `φ` is valid under a `k`-evaluation if no extension `σ ⊇ ρ_fin` evaluates `tree φ`
to `some false`. -/
private def GoodKEval.Valid {n H : ℕ} {Subs : List (DepthFormula (Edge n))} {ρ_fin : PM n}
    (E : GoodKEval n H Subs ρ_fin) (φ : DepthFormula (Edge n)) : Prop :=
  ∀ σ : PM n, ρ_fin.edges ⊆ σ.edges → (E.tree φ).evalPartial σ ≠ some false

/-- If `E.Valid φ` fails on some extension of `ρ_fin`, it already fails on an extension using at
most `H` extra edges beyond `ρ_fin`. -/
private theorem GoodKEval.exists_small_false {n H : ℕ} {Subs : List (DepthFormula (Edge n))}
    {ρ_fin : PM n} (E : GoodKEval n H Subs ρ_fin) {φ : DepthFormula (Edge n)} (hφ : φ ∈ Subs)
    (hnot : ¬ E.Valid φ) :
    ∃ σ₀ : PM n, ρ_fin.edges ⊆ σ₀.edges ∧ #(ρ_fin.unmatched) - 2 * H ≤ #(σ₀.unmatched) ∧
      (E.tree φ).evalPartial σ₀ = some false := by
  unfold GoodKEval.Valid at hnot
  push Not at hnot
  obtain ⟨σ, hsub, hfalse⟩ := hnot
  obtain ⟨δ, hmem, hδsub⟩ := MDT.branchesDelta_complete (E.tree φ) ρ_fin σ hsub hfalse
  obtain ⟨hdisj, hcard, heval⟩ := MDT.branchesDelta_spec (E.tree φ) ρ_fin hmem
  have hc : PM.Compat ρ_fin δ := PM.compat_of_disjoint_matched hdisj
  let σ₀ := ρ_fin.union δ hc
  have hH := E.height_le φ hφ
  have hdisj_ed : Disjoint ρ_fin.edges δ.edges := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hm1 : e.fst ∈ ρ_fin.matched :=
      PM.mem_matched_iff.2 ⟨e, h1, by simp [Edge.incident_eq_true_iff]⟩
    have hm2 : e.fst ∈ δ.matched :=
      PM.mem_matched_iff.2 ⟨e, h2, by simp [Edge.incident_eq_true_iff]⟩
    exact Finset.disjoint_left.1 hdisj hm1 hm2
  have hunm : #(ρ_fin.unmatched) - 2 * H ≤ #(σ₀.unmatched) := by
    have h1 := PM.card_unmatched_add ρ_fin
    have h2 := PM.card_unmatched_add σ₀
    have h3 : #(σ₀.edges) = #(ρ_fin.edges) + #(δ.edges) := by
      rw [PM.edges_union, Finset.card_union_of_disjoint hdisj_ed]
    omega
  exact ⟨σ₀, by rw [PM.edges_union]; exact Finset.subset_union_left, hunm, heval hc⟩

private theorem GoodKEval.eval_neg_eq {n H : ℕ} {Subs : List (DepthFormula (Edge n))}
    {ρ_fin : PM n} (E : GoodKEval n H Subs ρ_fin) (φ : DepthFormula (Edge n)) (σ : PM n) :
    (E.tree (.neg φ)).evalPartial σ = ((E.tree φ).evalPartial σ).map (!·) := by
  rw [E.neg_eq, MDT.evalPartial_neg]

private theorem GoodKEval.imp_false_elim {n H : ℕ} {Subs : List (DepthFormula (Edge n))}
    {ρ_fin : PM n} (E : GoodKEval n H Subs ρ_fin) {A B : DepthFormula (Edge n)}
    (himp : DepthFormula.imp A B ∈ Subs) {σ : PM n} (hsub : ρ_fin.edges ⊆ σ.edges)
    (hf : (E.tree (DepthFormula.imp A B)).evalPartial σ = some false)
    {bA bB : Bool} (hA : (E.tree A).evalPartial σ = some bA)
    (hB : (E.tree B).evalPartial σ = some bB) : bA = true ∧ bB = false := by
  have hno := E.or_false [.neg A, B] himp σ hsub hf
  have h1 := hno (.neg A) List.mem_cons_self
  have h2 := hno B (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [E.eval_neg_eq, hA] at h1
  rw [hB] at h2
  cases bA <;> cases bB <;> simp at h1 h2 ⊢

private theorem GoodKEval.imp_true_elim {n H : ℕ} {Subs : List (DepthFormula (Edge n))}
    {ρ_fin : PM n} (E : GoodKEval n H Subs ρ_fin) {A B : DepthFormula (Edge n)}
    (himp : DepthFormula.imp A B ∈ Subs) {σ : PM n} (hsub : ρ_fin.edges ⊆ σ.edges)
    (ht : (E.tree (DepthFormula.imp A B)).evalPartial σ = some true)
    {bA bB : Bool} (hA : (E.tree A).evalPartial σ = some bA)
    (hB : (E.tree B).evalPartial σ = some bB) : bA = false ∨ bB = true := by
  obtain ⟨ψ, hψ, hψt⟩ := E.or_true [.neg A, B] himp σ hsub ht
  rcases List.mem_cons.1 hψ with rfl | hψ
  · rw [E.eval_neg_eq, hA] at hψt
    cases bA <;> simp at hψt ⊢
  · rcases List.mem_cons.1 hψ with rfl | hψ
    · rw [hB] at hψt; exact Or.inr (Option.some.inj hψt)
    · cases hψ

/-- Every `AC0Frege` axiom schema is valid under any `GoodKEval` with
`18 * H + 4 ≤ #(ρ_fin.unmatched)`. -/
private theorem GoodKEval.valid_of_isAxiom {n H : ℕ} {L : List (DepthFormula (Edge n))}
    {ρ_fin : PM n} (E : GoodKEval n H (allSubformulas L) ρ_fin)
    (hroom : 18 * H + 4 ≤ #(ρ_fin.unmatched)) {φ : DepthFormula (Edge n)}
    (hmem : φ ∈ allSubformulas L) (hax : AC0Frege.IsAxiom φ) : E.Valid φ := by
  by_contra hnot
  obtain ⟨σ₀, hsub₀, hunm₀, hf₀⟩ := E.exists_small_false hmem hnot
  have hsub_in : ∀ ψ ∈ subformulas φ, ψ ∈ allSubformulas L :=
    fun ψ hψ => subformulas_subset_allSubformulas hmem hψ
  cases hax with
  | em A =>
    have hA : A ∈ allSubformulas L :=
      hsub_in A (subformulas_or_sub (List.mem_cons_of_mem _ List.mem_cons_self)
        (self_mem_subformulas A))
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree [A]
      (fun ψ hψ => E.height_le ψ (by
        rw [List.mem_singleton] at hψ; subst hψ; exact hA)) σ₀ (by simp; omega)
    obtain ⟨bA, hbA⟩ := heval A List.mem_cons_self
    have hft := MDT.evalPartial_mono hsub₁ hf₀
    have hno := E.or_false [.neg A, A] hmem τ (hsub₀.trans hsub₁) hft
    have h1 := hno (.neg A) List.mem_cons_self
    have h2 := hno A (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [E.eval_neg_eq, hbA] at h1
    rw [hbA] at h2
    cases bA <;> simp at h1 h2
  | dne A =>
    have hA : A ∈ allSubformulas L :=
      hsub_in A (subformulas_or_sub (List.mem_cons_of_mem _ List.mem_cons_self)
        (self_mem_subformulas A))
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree [A]
      (fun ψ hψ => E.height_le ψ (by
        rw [List.mem_singleton] at hψ; subst hψ; exact hA)) σ₀ (by simp; omega)
    obtain ⟨bA, hbA⟩ := heval A List.mem_cons_self
    have hno := E.or_false _ hmem τ (hsub₀.trans hsub₁) (MDT.evalPartial_mono hsub₁ hf₀)
    have h1 := hno (.neg (.neg (.neg A))) List.mem_cons_self
    have h2 := hno A (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [E.eval_neg_eq, E.eval_neg_eq, E.eval_neg_eq, hbA] at h1
    rw [hbA] at h2
    cases bA <;> simp at h1 h2
  | dni A =>
    have hA : A ∈ allSubformulas L :=
      hsub_in A (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (self_mem_subformulas A)))
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree [A]
      (fun ψ hψ => E.height_le ψ (by
        rw [List.mem_singleton] at hψ; subst hψ; exact hA)) σ₀ (by simp; omega)
    obtain ⟨bA, hbA⟩ := heval A List.mem_cons_self
    have hno := E.or_false _ hmem τ (hsub₀.trans hsub₁) (MDT.evalPartial_mono hsub₁ hf₀)
    have h1 := hno (.neg A) List.mem_cons_self
    have h2 := hno (.neg (.neg A)) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [E.eval_neg_eq, hbA] at h1
    rw [E.eval_neg_eq, E.eval_neg_eq, hbA] at h2
    cases bA <;> simp at h1 h2
  | exfalso A =>
    have hno := E.or_false _ hmem σ₀ hsub₀ hf₀
    have h1 := hno (.neg .bot) List.mem_cons_self
    rw [E.eval_neg_eq, E.bot_eq] at h1
    simp at h1
  | orIntro A S hAS =>
    have hA : A ∈ allSubformulas L :=
      hsub_in A (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (self_mem_subformulas A)))
    have hS : DepthFormula.or S ∈ allSubformulas L :=
      hsub_in (.or S) (subformulas_or_sub (List.mem_cons_of_mem _ List.mem_cons_self)
        (self_mem_subformulas (.or S)))
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree [A, .or S]
      (fun ψ hψ => by
        simp only [List.mem_cons, List.mem_nil_iff] at hψ
        rcases hψ with rfl | rfl | h
        · exact E.height_le _ hA
        · exact E.height_le _ hS
        · exact False.elim h) σ₀ (by simp; omega)
    obtain ⟨bA, hbA⟩ := heval A List.mem_cons_self
    obtain ⟨bS, hbS⟩ := heval (.or S) (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨rfl, rfl⟩ := E.imp_false_elim hmem (hsub₀.trans hsub₁) (MDT.evalPartial_mono hsub₁ hf₀)
      hbA hbS
    exact E.or_false S hS τ (hsub₀.trans hsub₁) hbS A hAS hbA
  | notOrToAnd S =>
    have hOr : DepthFormula.or S ∈ allSubformulas L :=
      hsub_in (.or S) (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (subformulas_neg_sub (self_mem_subformulas (.or S)))))
    have hAnd : DepthFormula.and (S.map .neg) ∈ allSubformulas L :=
      hsub_in (.and (S.map .neg)) (subformulas_or_sub (List.mem_cons_of_mem _ List.mem_cons_self)
        (self_mem_subformulas _))
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree [.or S, .and (S.map .neg)]
      (fun ψ hψ => by
        simp only [List.mem_cons, List.mem_nil_iff] at hψ
        rcases hψ with rfl | rfl | h
        · exact E.height_le _ hOr
        · exact E.height_le _ hAnd
        · exact False.elim h) σ₀ (by simp; omega)
    obtain ⟨bOr, hbOr⟩ := heval (.or S) List.mem_cons_self
    obtain ⟨bAnd, hbAnd⟩ := heval (.and (S.map .neg)) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hno := E.or_false _ hmem τ (hsub₀.trans hsub₁) (MDT.evalPartial_mono hsub₁ hf₀)
    have h1 := hno (.neg (.neg (.or S))) List.mem_cons_self
    have h2 := hno (.and (S.map .neg)) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [E.eval_neg_eq, E.eval_neg_eq, hbOr] at h1
    rw [hbAnd] at h2
    have hbOr_f : bOr = false := by cases bOr <;> simp at h1 ⊢
    have hbAnd_f : bAnd = false := by cases bAnd <;> simp at h2 ⊢
    subst hbOr_f; subst hbAnd_f
    obtain ⟨χ, hχmem, hχf⟩ := E.and_false (S.map .neg) hAnd τ (hsub₀.trans hsub₁) hbAnd
    obtain ⟨ψ, hψS, rfl⟩ := List.mem_map.1 hχmem
    rw [E.eval_neg_eq] at hχf
    have hψt : (E.tree ψ).evalPartial τ = some true := by
      cases hval : (E.tree ψ).evalPartial τ with
      | none => rw [hval] at hχf; cases hχf
      | some b => rw [hval] at hχf; cases b <;> simp at hχf ⊢
    exact E.or_false S hOr τ (hsub₀.trans hsub₁) hbOr ψ hψS hψt
  | andToNotOr S =>
    have hAnd : DepthFormula.and (S.map .neg) ∈ allSubformulas L :=
      hsub_in (.and (S.map .neg)) (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (self_mem_subformulas _)))
    have hOr : DepthFormula.or S ∈ allSubformulas L :=
      hsub_in (.or S) (subformulas_or_sub (List.mem_cons_of_mem _ List.mem_cons_self)
        (subformulas_neg_sub (self_mem_subformulas _)))
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree [.and (S.map .neg), .or S]
      (fun ψ hψ => by
        simp only [List.mem_cons, List.mem_nil_iff] at hψ
        rcases hψ with rfl | rfl | h
        · exact E.height_le _ hAnd
        · exact E.height_le _ hOr
        · exact False.elim h) σ₀ (by simp; omega)
    obtain ⟨bAnd, hbAnd⟩ := heval (.and (S.map .neg)) List.mem_cons_self
    obtain ⟨bOr, hbOr⟩ := heval (.or S) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hno := E.or_false _ hmem τ (hsub₀.trans hsub₁) (MDT.evalPartial_mono hsub₁ hf₀)
    have h1 := hno (.neg (.and (S.map .neg))) List.mem_cons_self
    have h2 := hno (.neg (.or S)) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [E.eval_neg_eq, hbAnd] at h1
    rw [E.eval_neg_eq, hbOr] at h2
    have hbAnd_t : bAnd = true := by cases bAnd <;> simp at h1 ⊢
    have hbOr_t : bOr = true := by cases bOr <;> simp at h2 ⊢
    subst hbAnd_t; subst hbOr_t
    obtain ⟨ψ, hψS, hψt⟩ := E.or_true S hOr τ (hsub₀.trans hsub₁) hbOr
    have hneg_f : (E.tree (.neg ψ)).evalPartial τ = some false := by
      rw [E.eval_neg_eq, hψt]; rfl
    exact E.and_true (S.map .neg) hAnd τ (hsub₀.trans hsub₁) hbAnd (.neg ψ)
      (List.mem_map.2 ⟨ψ, hψS, rfl⟩) hneg_f
  | andElim A S hAS =>
    have hAnd : DepthFormula.and S ∈ allSubformulas L :=
      hsub_in (.and S) (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (self_mem_subformulas _)))
    have hA : A ∈ allSubformulas L :=
      hsub_in A (subformulas_or_sub (List.mem_cons_of_mem _ List.mem_cons_self)
        (self_mem_subformulas A))
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree [.and S, A]
      (fun ψ hψ => by
        simp only [List.mem_cons, List.mem_nil_iff] at hψ
        rcases hψ with rfl | rfl | h
        · exact E.height_le _ hAnd
        · exact E.height_le _ hA
        · exact False.elim h) σ₀ (by simp; omega)
    obtain ⟨bAnd, hbAnd⟩ := heval (.and S) List.mem_cons_self
    obtain ⟨bA, hbA⟩ := heval A (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨rfl, rfl⟩ := E.imp_false_elim hmem (hsub₀.trans hsub₁) (MDT.evalPartial_mono hsub₁ hf₀)
      hbAnd hbA
    exact E.and_true S hAnd τ (hsub₀.trans hsub₁) hbAnd A hAS hbA
  | k A B =>
    have hA : A ∈ allSubformulas L :=
      hsub_in A (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (self_mem_subformulas A)))
    have hBA : DepthFormula.imp B A ∈ allSubformulas L :=
      hsub_in (DepthFormula.imp B A) (subformulas_or_sub (List.mem_cons_of_mem _ List.mem_cons_self)
        (self_mem_subformulas _))
    have hB : B ∈ allSubformulas L :=
      subformulas_subset_allSubformulas hBA (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (self_mem_subformulas B)))
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree [A, B, DepthFormula.imp B A]
      (fun ψ hψ => by
        simp only [List.mem_cons, List.mem_nil_iff] at hψ
        rcases hψ with rfl | rfl | rfl | h
        · exact E.height_le _ hA
        · exact E.height_le _ hB
        · exact E.height_le _ hBA
        · exact False.elim h) σ₀ (by simp; omega)
    obtain ⟨bA, hbA⟩ := heval A List.mem_cons_self
    obtain ⟨bB, hbB⟩ := heval B (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨bBA, hbBA⟩ := heval (DepthFormula.imp B A)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨rfl, rfl⟩ := E.imp_false_elim hmem (hsub₀.trans hsub₁) (MDT.evalPartial_mono hsub₁ hf₀)
      hbA hbBA
    obtain ⟨_, hcontra⟩ := E.imp_false_elim hBA (hsub₀.trans hsub₁) hbBA hbB hbA
    cases hcontra
  | s A B C =>
    let I1 := DepthFormula.imp B C
    let I2 := DepthFormula.imp A I1
    let I3 := DepthFormula.imp A B
    let I4 := DepthFormula.imp A C
    let I5 := DepthFormula.imp I3 I4
    have hI2 : I2 ∈ allSubformulas L :=
      hsub_in I2 (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (self_mem_subformulas _)))
    have hI5 : I5 ∈ allSubformulas L :=
      hsub_in I5 (subformulas_or_sub (List.mem_cons_of_mem _ List.mem_cons_self)
        (self_mem_subformulas _))
    have hA : A ∈ allSubformulas L :=
      subformulas_subset_allSubformulas hI2 (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (self_mem_subformulas A)))
    have hI1 : I1 ∈ allSubformulas L :=
      subformulas_subset_allSubformulas hI2 (subformulas_or_sub
        (List.mem_cons_of_mem _ List.mem_cons_self) (self_mem_subformulas I1))
    have hB : B ∈ allSubformulas L :=
      subformulas_subset_allSubformulas hI1 (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (self_mem_subformulas B)))
    have hC : C ∈ allSubformulas L :=
      subformulas_subset_allSubformulas hI1 (subformulas_or_sub
        (List.mem_cons_of_mem _ List.mem_cons_self) (self_mem_subformulas C))
    have hI3 : I3 ∈ allSubformulas L :=
      subformulas_subset_allSubformulas hI5 (subformulas_or_sub List.mem_cons_self
        (subformulas_neg_sub (self_mem_subformulas I3)))
    have hI4 : I4 ∈ allSubformulas L :=
      subformulas_subset_allSubformulas hI5 (subformulas_or_sub
        (List.mem_cons_of_mem _ List.mem_cons_self) (self_mem_subformulas I4))
    let fs := [A, B, C, I1, I2, I3, I4, I5]
    have hfsH : ∀ ψ ∈ fs, (E.tree ψ).height ≤ H := by
      intro ψ hψ
      simp only [fs, List.mem_cons, List.mem_nil_iff] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
      · exact E.height_le _ hA
      · exact E.height_le _ hB
      · exact E.height_le _ hC
      · exact E.height_le _ hI1
      · exact E.height_le _ hI2
      · exact E.height_le _ hI3
      · exact E.height_le _ hI4
      · exact E.height_le _ hI5
      · exact False.elim h
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree fs hfsH σ₀ (by simp [fs]; omega)
    obtain ⟨bA, hbA⟩ := heval A (by simp [fs])
    obtain ⟨bB, hbB⟩ := heval B (by simp [fs])
    obtain ⟨bC, hbC⟩ := heval C (by simp [fs])
    obtain ⟨b1, hb1⟩ := heval I1 (by simp [fs])
    obtain ⟨b2, hb2⟩ := heval I2 (by simp [fs])
    obtain ⟨b3, hb3⟩ := heval I3 (by simp [fs])
    obtain ⟨b4, hb4⟩ := heval I4 (by simp [fs])
    obtain ⟨b5, hb5⟩ := heval I5 (by simp [fs])
    have hsub := hsub₀.trans hsub₁
    obtain ⟨rfl, rfl⟩ := E.imp_false_elim hmem hsub (MDT.evalPartial_mono hsub₁ hf₀) hb2 hb5
    obtain ⟨rfl, rfl⟩ := E.imp_false_elim hI5 hsub hb5 hb3 hb4
    obtain ⟨rfl, rfl⟩ := E.imp_false_elim hI4 hsub hb4 hbA hbC
    have h3 := E.imp_true_elim hI3 hsub hb3 hbA hbB
    have hbB_t : bB = true := h3.resolve_left (by decide)
    subst hbB_t
    have h2 := E.imp_true_elim hI2 hsub hb2 hbA hb1
    have hb1_t : b1 = true := h2.resolve_left (by decide)
    subst hb1_t
    have h1 := E.imp_true_elim hI1 hsub hb1 hbB hbC
    rcases h1 with h | h <;> cases h

/-- Every translated clause of `count2CNF n` is valid under any `GoodKEval` with
`18 * H + 4 ≤ #(ρ_fin.unmatched)`. -/
private theorem GoodKEval.valid_of_count2CNF {n H : ℕ} {L : List (DepthFormula (Edge n))}
    {ρ_fin : PM n} (E : GoodKEval n H (allSubformulas L) ρ_fin)
    (hroom : 18 * H + 4 ≤ #(ρ_fin.unmatched)) {φ : DepthFormula (Edge n)}
    (hmem : φ ∈ allSubformulas L) (hΓ : φ ∈ (count2CNF n).map DepthFormula.ofClause) :
    E.Valid φ := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hΓ
  by_contra hnot
  obtain ⟨σ₀, hsub₀, hunm₀, hf₀⟩ := E.exists_small_false hmem hnot
  rw [count2CNF_eq_append, List.mem_append] at hc
  rcases hc with hcov | hdisj
  · -- Coverage clause for vertex `k`: match `k` if unmatched (using `#(σ₀.unmatched) ≥ 2`).
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hcov
    have hclause_eq : DepthFormula.ofClause (count2CoverClause k) =
        DepthFormula.or ((incidentEdges k).map DepthFormula.var) := by
      simp [DepthFormula.ofClause_eq_or, count2CoverClause_eq_map, List.map_map, Function.comp_def]
    rw [hclause_eq] at hmem hf₀
    by_cases hk : k ∈ σ₀.matched
    · obtain ⟨e, he, hi⟩ := PM.mem_matched_iff.1 hk
      have hvar_in : DepthFormula.var e ∈ (incidentEdges k).map DepthFormula.var :=
        List.mem_map.2 ⟨e, mem_incidentEdges_iff.2 hi, rfl⟩
      have hvt : (E.tree (.var e)).evalPartial σ₀ = some true := by
        rw [E.var_eq, MDT.evalPartial_ofEdge_eq_true_iff]; exact he
      exact E.or_false _ hmem σ₀ hsub₀ hf₀ (.var e) hvar_in hvt
    · have hku : k ∈ σ₀.unmatched := PM.mem_unmatched_iff.2 hk
      have her : (σ₀.unmatched.erase k).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hku]; omega
      obtain ⟨u, hu_er⟩ := her
      have hne : u ≠ k := (Finset.mem_erase.1 hu_er).1
      have hu : u ∈ σ₀.unmatched := (Finset.mem_erase.1 hu_er).2
      let e := Edge.mkPair hne.symm
      let σ₁ := σ₀.insertEdge e (PM.mkPair_fst_unmatched hku hu hne.symm)
        (PM.mkPair_snd_unmatched hku hu hne.symm)
      have hsub₁ : σ₀.edges ⊆ σ₁.edges := by
        rw [PM.edges_insertEdge]; exact Finset.subset_insert e σ₀.edges
      have hi : e.incident k = true := Edge.incident_mkPair_left hne.symm
      have hvar_in : DepthFormula.var e ∈ (incidentEdges k).map DepthFormula.var :=
        List.mem_map.2 ⟨e, mem_incidentEdges_iff.2 hi, rfl⟩
      have hvt : (E.tree (.var e)).evalPartial σ₁ = some true := by
        rw [E.var_eq, MDT.evalPartial_ofEdge_eq_true_iff, PM.edges_insertEdge]
        exact mem_insert_self e σ₀.edges
      exact E.or_false _ hmem σ₁ (hsub₀.trans hsub₁) (MDT.evalPartial_mono hsub₁ hf₀)
        (.var e) hvar_in hvt
  · -- Disjointness clause `[(e₁, false), (e₂, false)]` at vertex `k`.
    obtain ⟨k, _, hc_k⟩ := List.mem_flatMap.1 hdisj
    obtain ⟨e₁, hi₁, e₂, hi₂, hne, rfl⟩ := mem_count2DisjointClauses_iff.1 hc_k
    have hclause_eq : DepthFormula.ofClause [(e₁, false), (e₂, false)] =
        DepthFormula.or [.neg (.var e₁), .neg (.var e₂)] := rfl
    rw [hclause_eq] at hmem hf₀
    have hH1 : (E.tree (.var e₁)).height ≤ 1 := by rw [E.var_eq, MDT.height_ofEdge]
    have hH2 : (E.tree (.var e₂)).height ≤ 1 := by rw [E.var_eq, MDT.height_ofEdge]
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany (H := 1) E.tree [.var e₁, .var e₂]
      (fun ψ hψ => by
        simp only [List.mem_cons, List.mem_nil_iff] at hψ
        rcases hψ with rfl | rfl | h
        · exact hH1
        · exact hH2
        · exact False.elim h) σ₀ (by simp; omega)
    obtain ⟨b₁, hb₁⟩ := heval (.var e₁) List.mem_cons_self
    obtain ⟨b₂, hb₂⟩ := heval (.var e₂) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hno := E.or_false _ hmem τ (hsub₀.trans hsub₁) (MDT.evalPartial_mono hsub₁ hf₀)
    have h1 := hno (.neg (.var e₁)) List.mem_cons_self
    have h2 := hno (.neg (.var e₂)) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [E.eval_neg_eq, hb₁] at h1
    rw [E.eval_neg_eq, hb₂] at h2
    have hb₁t : b₁ = true := by cases b₁ <;> simp at h1 ⊢
    have hb₂t : b₂ = true := by cases b₂ <;> simp at h2 ⊢
    subst hb₁t; subst hb₂t
    rw [E.var_eq, MDT.evalPartial_ofEdge_eq_true_iff] at hb₁ hb₂
    exact τ.disj e₁ hb₁ e₂ hb₂ hne k ⟨hi₁, hi₂⟩

/-- Soundness of `AC0Frege.IsProof` under any `GoodKEval` with enough unmatched room:
every line in the proof is valid. -/
private theorem GoodKEval.valid_of_isProof {n H d : ℕ} {L : List (DepthFormula (Edge n))}
    {ρ_fin : PM n} (E : GoodKEval n H (allSubformulas L) ρ_fin)
    (hroom : 18 * H + 4 ≤ #(ρ_fin.unmatched))
    (hproof : AC0Frege.IsProof ((count2CNF n).map DepthFormula.ofClause) d L) :
    ∀ φ ∈ L, E.Valid φ := by
  suffices hgen : ∀ P : List (DepthFormula (Edge n)),
      (∀ χ ∈ P, χ ∈ allSubformulas L) →
      AC0Frege.IsProof ((count2CNF n).map DepthFormula.ofClause) d P →
      ∀ φ ∈ P, E.Valid φ by
    exact hgen L (fun χ hχ => List.mem_flatMap.2 ⟨χ, hχ, self_mem_subformulas χ⟩) hproof
  intro P hPsub hP
  induction hP with
  | nil => intro _ h; cases h
  | @hyp P φ _ hΓ _ ih =>
    have hPsub' : ∀ χ ∈ P, χ ∈ allSubformulas L := fun χ hχ => hPsub χ (List.mem_cons_of_mem _ hχ)
    refine List.forall_mem_cons.2 ⟨?_, ih hPsub'⟩
    exact E.valid_of_count2CNF hroom (hPsub φ List.mem_cons_self) hΓ
  | @ax P φ _ hax _ ih =>
    have hPsub' : ∀ χ ∈ P, χ ∈ allSubformulas L := fun χ hχ => hPsub χ (List.mem_cons_of_mem _ hχ)
    refine List.forall_mem_cons.2 ⟨?_, ih hPsub'⟩
    exact E.valid_of_isAxiom hroom (hPsub φ List.mem_cons_self) hax
  | @mp P A B _ hA hAB _ ih =>
    have hPsub' : ∀ χ ∈ P, χ ∈ allSubformulas L := fun χ hχ => hPsub χ (List.mem_cons_of_mem _ hχ)
    have ih' := ih hPsub'
    refine List.forall_mem_cons.2 ⟨?_, ih'⟩
    have hB_in : B ∈ allSubformulas L := hPsub B List.mem_cons_self
    have hA_in : A ∈ allSubformulas L := hPsub' A hA
    have hAB_in : DepthFormula.imp A B ∈ allSubformulas L := hPsub' _ hAB
    by_contra hnot
    obtain ⟨σ₀, hsub₀, hunm₀, hf₀⟩ := E.exists_small_false hB_in hnot
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree [A, DepthFormula.imp A B]
      (fun ψ hψ => by
        simp only [List.mem_cons, List.mem_nil_iff] at hψ
        rcases hψ with rfl | rfl | h
        · exact E.height_le _ hA_in
        · exact E.height_le _ hAB_in
        · exact False.elim h) σ₀ (by simp; omega)
    obtain ⟨bA, hbA⟩ := heval A List.mem_cons_self
    obtain ⟨bAB, hbAB⟩ := heval (DepthFormula.imp A B) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hsub := hsub₀.trans hsub₁
    have hAt : bA = true := by
      cases bA
      · exact absurd hbA (ih' A hA τ hsub)
      · rfl
    have hABt : bAB = true := by
      cases bAB
      · exact absurd hbAB (ih' (DepthFormula.imp A B) hAB τ hsub)
      · rfl
    subst hAt; subst hABt
    have hBf := MDT.evalPartial_mono hsub₁ hf₀
    rcases E.imp_true_elim hAB_in hsub hbAB hbA hBf with h | h <;> cases h
  | @andIntro P S _ hS _ ih =>
    have hPsub' : ∀ χ ∈ P, χ ∈ allSubformulas L := fun χ hχ => hPsub χ (List.mem_cons_of_mem _ hχ)
    have ih' := ih hPsub'
    refine List.forall_mem_cons.2 ⟨?_, ih'⟩
    intro σ hsub hf
    obtain ⟨ψ, hψS, hψf⟩ := E.and_false S (hPsub _ List.mem_cons_self) σ hsub hf
    exact ih' ψ (hS ψ hψS) σ hsub hψf
  | @orWeak P S T _ hS hST _ ih =>
    have hPsub' : ∀ χ ∈ P, χ ∈ allSubformulas L := fun χ hχ => hPsub χ (List.mem_cons_of_mem _ hχ)
    have ih' := ih hPsub'
    refine List.forall_mem_cons.2 ⟨?_, ih'⟩
    have hT_in : DepthFormula.or T ∈ allSubformulas L := hPsub _ List.mem_cons_self
    have hS_in : DepthFormula.or S ∈ allSubformulas L := hPsub' _ hS
    by_contra hnot
    obtain ⟨σ₀, hsub₀, hunm₀, hf₀⟩ := E.exists_small_false hT_in hnot
    obtain ⟨τ, hsub₁, _, heval⟩ := extendEvalMany E.tree [.or S]
      (fun ψ hψ => by
        rw [List.mem_singleton] at hψ; subst hψ; exact E.height_le _ hS_in) σ₀ (by simp; omega)
    obtain ⟨bS, hbS⟩ := heval (.or S) List.mem_cons_self
    have hsub := hsub₀.trans hsub₁
    have hSt : bS = true := by
      cases bS
      · exact absurd hbS (ih' (.or S) hS τ hsub)
      · rfl
    subst hSt
    obtain ⟨ψ, hψS, hψt⟩ := E.or_true S hS_in τ hsub hbS
    exact E.or_false T hT_in τ hsub (MDT.evalPartial_mono hsub₁ hf₀) ψ (hST ψ hψS) hψt

/-! ### Depth-by-depth restriction schedule and main lower bound -/

private theorem two_mul_le_two_pow (m : ℕ) (hm : 2 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h2 : 2 ≤ m
    · have ih' := ih h2
      rw [pow_succ']
      omega
    · have hm1 : m = 1 := by omega
      subst hm1; decide

private theorem list_union_card_le {α β : Type*} [DecidableEq β]
    (L : List α) (f : α → Finset β) (M : ℕ) (hf : ∀ a ∈ L, #(f a) ≤ M) :
    #(L.foldr (fun a acc => f a ∪ acc) ∅) ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldr_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := Finset.card_union_le (f a) (tl.foldr (fun x acc => f x ∪ acc) ∅)
    have h2 := hf a List.mem_cons_self
    have h3 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    omega

private theorem mem_list_union_of_mem {α β : Type*} [DecidableEq β]
    {L : List α} {f : α → Finset β} {a : α} {b : β} (ha : a ∈ L) (hb : b ∈ f a) :
    b ∈ L.foldr (fun x acc => f x ∪ acc) ∅ := by
  induction L with
  | nil => cases ha
  | cons x tl ih =>
    simp only [List.foldr_cons, mem_union]
    rcases List.mem_cons.1 ha with rfl | htl
    · exact Or.inl hb
    · exact Or.inr (ih htl)

/-- **Sub-exponential `AC⁰`-Frege size lower bound for `Count₂(n)`** (proved unconditionally under
standard Lean axioms via the Matching Switching Lemma and `k`-evaluation soundness).

For every constant depth `d : ℕ`, there exist constants `c > 0` and `N₀ : ℕ` such that for every
odd `n ≥ N₀` and every depth-`d` `AC⁰`-Frege refutation of `count2CNF n` of size `s`,
`2 ^ (n ^ c) ≤ s`. -/
theorem count2CNF_ac0Frege_size_lower_bound_proved :
    ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → Odd n → ∀ s : ℕ,
      AC0FregeRefutableInDepthSize (count2CNF n) d s →
        (2 : ℝ) ^ ((n : ℝ) ^ c) ≤ (s : ℝ) := by
  intro d
  let expNat : ℕ := 6 ^ (d + 2)
  have hexp_pos : 0 < expNat := pow_pos (by omega) _
  let c : ℝ := 1 / (expNat : ℝ)
  have hc_pos : 0 < c := by positivity
  let N₀ : ℕ := 2000 ^ expNat
  refine ⟨c, hc_pos, N₀, fun n hn hodd s href => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨L, hproof, hbot, hsize⟩ := href
  let B : ℕ := Nat.floor ((n : ℝ) ^ c)
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hB_ge : 2000 ≤ B := by
    refine Nat.le_floor ?_
    have h1 : ((2000 : ℝ) ^ expNat) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : ((2000 : ℝ) ^ expNat) ^ c ≤ (n : ℝ) ^ c :=
      Real.rpow_le_rpow (by positivity) h1 hc_pos.le
    rw [← Real.rpow_natCast (2000 : ℝ) expNat, ← Real.rpow_mul (by positivity)] at h2
    have hmul : (expNat : ℝ) * c = 1 := by
      dsimp only [c]
      have hne : (expNat : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hne]
    rw [hmul, Real.rpow_one] at h2
    exact h2
  have hB_pow_le : B ^ expNat ≤ n := by
    have h1 : (B : ℝ) ≤ (n : ℝ) ^ c := Nat.floor_le (Real.rpow_nonneg hn_pos c)
    have h2 : (B : ℝ) ^ expNat ≤ ((n : ℝ) ^ c) ^ expNat :=
      pow_le_pow_left₀ (Nat.cast_nonneg B) h1 expNat
    rw [← Real.rpow_natCast ((n : ℝ) ^ c) expNat, ← Real.rpow_mul hn_pos] at h2
    have hmul : c * (expNat : ℝ) = 1 := by
      dsimp only [c]
      have hne : (expNat : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hne]
    rw [hmul, Real.rpow_one] at h2
    exact_mod_cast h2
  have hs_lt : s < 2 ^ (B + 1) := by
    have h1 : (n : ℝ) ^ c < (B : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) ^ c)
    have h2 : (2 : ℝ) ^ ((n : ℝ) ^ c) < (2 : ℝ) ^ ((B + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    have h3 : (s : ℝ) < ((2 ^ (B + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact hlt.trans h2
    exact_mod_cast h3
  -- Schedule parameters:
  let s_sw : ℕ := B + 2
  let H : ℕ := 2 * (B + 2)
  have hs_sw_pos : 1 ≤ s_sw := by omega
  have hH_pos : 1 ≤ H := by omega
  let ℓ : ℕ → ℕ := fun k => if k = 0 then n else 2 * B ^ (6 ^ (d + 1 - k)) + 1
  have hℓ_odd : ∀ k ≤ d, Odd (ℓ k) := by
    intro k _
    dsimp only [ℓ]
    split_ifs
    · exact hodd
    · exact ⟨B ^ (6 ^ (d + 1 - k)), rfl⟩
  have hℓ_gap : ∀ k < d, ℓ (k + 1) ≤ ℓ k ∧ 8 * H * (ℓ (k + 1)) ^ 4 ≤ ℓ k - ℓ (k + 1) := by
    intro k hk
    let E : ℕ := 6 ^ (d - k)
    have hE_ge : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
    have hℓ_next : ℓ (k + 1) = 2 * B ^ E + 1 := by
      dsimp only [ℓ, E]
      have hsub : d + 1 - (k + 1) = d - k := by omega
      simp [hsub]
    have hB6E_le : B ^ (6 * E) ≤ ℓ k := by
      by_cases hk0 : k = 0
      · subst hk0
        have hℓ0 : ℓ 0 = n := by simp [ℓ]
        rw [hℓ0]
        have hexp_le : 6 * E ≤ expNat := by
          have hE0 : E = 6 ^ d := by simp [E]
          rw [hE0]
          dsimp only [expNat]
          have h1 : 6 * 6 ^ d = 6 ^ (d + 1) := (pow_succ' 6 d).symm
          have h2 : 6 ^ (d + 1) ≤ 6 ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact (Nat.pow_le_pow_right (by omega) hexp_le).trans hB_pow_le
      · have hℓk : ℓ k = 2 * B ^ (6 ^ (d + 1 - k)) + 1 := by simp [ℓ, hk0]
        rw [hℓk]
        have hpow_eq : 6 ^ (d + 1 - k) = 6 * E := by
          dsimp only [E]
          have hsub : d + 1 - k = (d - k) + 1 := by omega
          rw [hsub, pow_succ']
        rw [hpow_eq]
        omega
    have hBE_pos : 1 ≤ B ^ E := Nat.one_le_pow _ _ (by omega)
    have hℓn_le : ℓ (k + 1) ≤ 3 * B ^ E := by rw [hℓ_next]; omega
    have hℓn4_le : (ℓ (k + 1)) ^ 4 ≤ 81 * B ^ (4 * E) := by
      calc
        (ℓ (k + 1)) ^ 4 ≤ (3 * B ^ E) ^ 4 := Nat.pow_le_pow_left hℓn_le 4
        _ = 81 * (B ^ E) ^ 4 := by ring
        _ = 81 * B ^ (4 * E) := by rw [← pow_mul, mul_comm E 4]
    have hH_le : H ≤ 3 * B := by dsimp only [H]; omega
    have hsum_le : 8 * H * (ℓ (k + 1)) ^ 4 + ℓ (k + 1) ≤ B ^ (6 * E) := by
      have hterm1 : 8 * H * (ℓ (k + 1)) ^ 4 ≤ 1944 * B * B ^ (4 * E) := by
        calc
          8 * H * (ℓ (k + 1)) ^ 4 ≤ 8 * (3 * B) * (81 * B ^ (4 * E)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 8 hH_le) hℓn4_le
          _ = 1944 * B * B ^ (4 * E) := by ring
      have hterm2 : ℓ (k + 1) ≤ 3 * B * B ^ (4 * E) := by
        have h1 : B ^ E ≤ B * B ^ (4 * E) := by
          calc B ^ E ≤ B ^ (4 * E) := Nat.pow_le_pow_right (by omega) (by omega)
            _ = 1 * B ^ (4 * E) := (one_mul _).symm
            _ ≤ B * B ^ (4 * E) := Nat.mul_le_mul_right _ (by omega)
        calc
          ℓ (k + 1) ≤ 3 * B ^ E := hℓn_le
          _ ≤ 3 * (B * B ^ (4 * E)) := Nat.mul_le_mul_left 3 h1
          _ = 3 * B * B ^ (4 * E) := by ring
      have hcomb : 1944 * B * B ^ (4 * E) + 3 * B * B ^ (4 * E) ≤ B ^ (4 * E + 2) := by
        calc
          1944 * B * B ^ (4 * E) + 3 * B * B ^ (4 * E)
            = 1947 * (B * B ^ (4 * E)) := by ring
          _ ≤ B * (B * B ^ (4 * E)) := Nat.mul_le_mul_right _ (by omega)
          _ = B ^ (4 * E + 2) := by rw [pow_add, pow_two]; ring
      have hexp_ok : B ^ (4 * E + 2) ≤ B ^ (6 * E) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ⟨by omega, by omega⟩
  have hroom_d : 18 * H + 4 ≤ ℓ d := by
    have hB2 : 18 * H + 4 ≤ B ^ 2 := by
      have h1 : 18 * H + 4 ≤ 37 * B := by dsimp only [H]; omega
      have h2 : 37 * B ≤ B * B := Nat.mul_le_mul_right B (by omega)
      rw [pow_two]; omega
    by_cases hd0 : d = 0
    · subst hd0
      have hℓ0 : ℓ 0 = n := by simp [ℓ]
      rw [hℓ0]
      have h1 : B ^ 2 ≤ B ^ expNat := Nat.pow_le_pow_right (by omega) (by dsimp [expNat]; omega)
      exact hB2.trans (h1.trans hB_pow_le)
    · have hℓd : ℓ d = 2 * B ^ 6 + 1 := by
        have hsub : d + 1 - d = 1 := by omega
        simp [ℓ, hd0, hsub]
      rw [hℓd]
      have h1 : B ^ 2 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hsH_lt : s * H < 4 ^ s_sw := by
    have hH2 : H ≤ 2 ^ (B + 2) := two_mul_le_two_pow (B + 2) (by omega)
    have h1 : s * H < 2 ^ (B + 1) * H := Nat.mul_lt_mul_of_pos_right hs_lt hH_pos
    have h2 : 2 ^ (B + 1) * H ≤ 2 ^ (B + 1) * 2 ^ (B + 2) := Nat.mul_le_mul_left _ hH2
    have h3 : 2 ^ (B + 1) * 2 ^ (B + 2) < 4 ^ s_sw := by
      rw [← pow_add]
      have h4 : 4 ^ s_sw = 2 ^ (2 * s_sw) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
      rw [h4]
      exact Nat.pow_lt_pow_right (by omega) (by dsimp only [s_sw]; omega)
    exact (h1.trans_le h2).trans h3
  -- Build the restriction chain `ρ : ℕ → PM n` inductively for `k = 0, ..., d`:
  let Subs := allSubformulas L
  have hSubs_len : Subs.length ≤ s := by
    rw [show Subs = allSubformulas L from rfl, length_allSubformulas]
    exact hsize
  have hbuild : ∀ k ≤ d, ∃ ρ : ℕ → PM n,
      (∀ j < k, (ρ j).edges ⊆ (ρ (j + 1)).edges) ∧
      (∀ j ≤ k, #((ρ j).unmatched) = ℓ j) ∧
      (∀ φ ∈ Subs, φ.depth ≤ k → (evalTree s_sw ρ φ).height ≤ H) ∧
      (∀ S, DepthFormula.or S ∈ Subs → (DepthFormula.or S).depth ≤ k →
        (cdtAux (orDNF s_sw ρ S) s_sw (ρ (DepthFormula.or S).depth)).isSome = true) ∧
      (∀ S, DepthFormula.and S ∈ Subs → (DepthFormula.and S).depth ≤ k →
        (cdtAux (andDNF s_sw ρ S) s_sw (ρ (DepthFormula.and S).depth)).isSome = true) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => PM.empty n, fun _ hj => by omega, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp [ℓ, PM.unmatched_empty]
      · intro φ _ hd0
        have hdepth0 : ∀ (sz : ℕ) (ψ : DepthFormula (Edge n)), ψ.size ≤ sz → ψ.depth = 0 →
            (evalTree s_sw (fun _ => PM.empty n) ψ).height ≤ H := by
          intro sz
          induction sz with
          | zero => intro ψ hsz; have := ψ.one_le_size; omega
          | succ sz ihsz =>
            intro ψ hsz h0
            cases ψ with
            | bot => simp [evalTree]
            | var e => simp [evalTree, MDT.height_ofEdge]; omega
            | neg ψ =>
              simp only [evalTree, MDT.height_neg]
              simp only [DepthFormula.size_neg, DepthFormula.depth_neg] at hsz h0
              exact ihsz ψ (by omega) h0
            | or S => simp at h0
            | and S => simp at h0
        exact hdepth0 φ.size φ le_rfl (Nat.le_zero.1 hd0)
      · intro S _ h0; simp at h0
      · intro S _ h0; simp at h0
    | succ k ih =>
      intro hkd
      obtain ⟨ρ, hmono, hunm, hH_k, hor_k, hand_k⟩ := ih (by omega)
      have hgap := hℓ_gap k (by omega)
      have hunm_k : #((ρ k).unmatched) = ℓ k := hunm k le_rfl
      have hℓ_le_k : ℓ (k + 1) ≤ #((ρ k).unmatched) := by omega
      have heven_diff : Even (#((ρ k).unmatched) - ℓ (k + 1)) := by
        obtain ⟨a, ha⟩ := hℓ_odd k (by omega)
        obtain ⟨b, hb⟩ := hℓ_odd (k + 1) hkd
        refine ⟨a - b, ?_⟩
        omega
      have hExt_pos : 0 < #(PMExt (ρ k) (ℓ (k + 1))) := card_pmExt_pos (ρ k) hℓ_le_k heven_diff
      -- Define bad restrictions for each formula `φ ∈ Subs` of depth `k + 1`:
      let badFor (φ : DepthFormula (Edge n)) : Finset (PM n) :=
        if φ.depth = k + 1 then
          match φ with
          | .or S => (PMExt (ρ k) (ℓ (k + 1))).filter fun τ =>
              (cdtAux (orDNF s_sw ρ S) s_sw τ).isNone
          | .and S => (PMExt (ρ k) (ℓ (k + 1))).filter fun τ =>
              (cdtAux (andDNF s_sw ρ S) s_sw τ).isNone
          | _ => ∅
        else ∅
      have hbad_bound : ∀ φ ∈ Subs, #(badFor φ) * 4 ^ s_sw ≤ H * #(PMExt (ρ k) (ℓ (k + 1))) := by
        intro φ hφ
        dsimp only [badFor]
        split_ifs with hdep
        · cases φ with
          | or S =>
            have hF_size : ∀ P ∈ orDNF s_sw ρ S, #(P.edges) ≤ H := by
              intro P hP
              unfold orDNF at hP
              obtain ⟨ψ, hψS, hPψ⟩ := List.mem_flatMap.1 hP
              obtain ⟨⟨δ, b⟩, hmem, hopt⟩ := List.mem_filterMap.1 hPψ
              split_ifs at hopt
              simp only [Option.some.injEq] at hopt
              subst hopt
              have hψ_in : ψ ∈ Subs := subformulas_subset_allSubformulas hφ
                (subformulas_or_sub hψS (self_mem_subformulas ψ))
              have hψ_dep : ψ.depth ≤ k := by have := depth_lt_or hψS; omega
              exact (MDT.branchesDelta_spec _ _ hmem).2.1.trans (hH_k ψ hψ_in hψ_dep)
            exact matching_switching_lemma (ρ k) (orDNF s_sw ρ S) hH_pos hs_sw_pos hℓ_le_k
              hF_size (by omega)
          | and S =>
            have hF_size : ∀ P ∈ andDNF s_sw ρ S, #(P.edges) ≤ H := by
              intro P hP
              unfold andDNF at hP
              obtain ⟨ψ, hψS, hPψ⟩ := List.mem_flatMap.1 hP
              obtain ⟨⟨δ, b⟩, hmem, hopt⟩ := List.mem_filterMap.1 hPψ
              split_ifs at hopt
              simp only [Option.some.injEq] at hopt
              subst hopt
              have hψ_in : ψ ∈ Subs := subformulas_subset_allSubformulas hφ
                (subformulas_and_sub hψS (self_mem_subformulas ψ))
              have hψ_dep : ψ.depth ≤ k := by have := depth_lt_and hψS; omega
              exact (MDT.branchesDelta_spec _ _ hmem).2.1.trans (hH_k ψ hψ_in hψ_dep)
            exact matching_switching_lemma (ρ k) (andDNF s_sw ρ S) hH_pos hs_sw_pos hℓ_le_k
              hF_size (by omega)
          | bot => simp
          | var _ => simp
          | neg _ => simp
        · simp
      let allBad : Finset (PM n) := Subs.foldr (fun φ acc => badFor φ ∪ acc) ∅
      have hallBad_lt : #allBad < #(PMExt (ρ k) (ℓ (k + 1))) := by
        have h4pos : 0 < 4 ^ s_sw := pow_pos (by omega) _
        have hsum_le : #allBad * 4 ^ s_sw ≤ Subs.length * (H * #(PMExt (ρ k) (ℓ (k + 1)))) := by
          have hgen : ∀ M : List (DepthFormula (Edge n)),
              (∀ φ ∈ M, #(badFor φ) * 4 ^ s_sw ≤ H * #(PMExt (ρ k) (ℓ (k + 1)))) →
              #(M.foldr (fun φ acc => badFor φ ∪ acc) ∅) * 4 ^ s_sw ≤
                M.length * (H * #(PMExt (ρ k) (ℓ (k + 1)))) := by
            intro M hM
            induction M with
            | nil => simp
            | cons a tl ihM =>
              simp only [List.foldr_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              have h1 := Nat.mul_le_mul_right (4 ^ s_sw)
                (Finset.card_union_le (badFor a) (tl.foldr (fun φ acc => badFor φ ∪ acc) ∅))
              rw [Nat.add_mul] at h1
              have h2 := hM a List.mem_cons_self
              have h3 := ihM fun x hx => hM x (List.mem_cons_of_mem _ hx)
              omega
          exact hgen Subs hbad_bound
        have hstrict : #allBad * 4 ^ s_sw < #(PMExt (ρ k) (ℓ (k + 1))) * 4 ^ s_sw := by
          calc
            #allBad * 4 ^ s_sw ≤ Subs.length * (H * #(PMExt (ρ k) (ℓ (k + 1)))) := hsum_le
            _ = (Subs.length * H) * #(PMExt (ρ k) (ℓ (k + 1))) := by ring
            _ ≤ (s * H) * #(PMExt (ρ k) (ℓ (k + 1))) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right H hSubs_len)
            _ < 4 ^ s_sw * #(PMExt (ρ k) (ℓ (k + 1))) :=
                Nat.mul_lt_mul_of_pos_right hsH_lt hExt_pos
            _ = #(PMExt (ρ k) (ℓ (k + 1))) * 4 ^ s_sw := Nat.mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_right hstrict
      have hdiff_ne : (PMExt (ρ k) (ℓ (k + 1)) \ allBad).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : #(PMExt (ρ k) (ℓ (k + 1)) \ allBad) + #(PMExt (ρ k) (ℓ (k + 1)) ∩ allBad) =
            #(PMExt (ρ k) (ℓ (k + 1))) := Finset.card_sdiff_add_card_inter _ _
        have h2 : #(PMExt (ρ k) (ℓ (k + 1)) ∩ allBad) ≤ #allBad :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨τ, hτ_mem⟩ := hdiff_ne
      obtain ⟨hτ_ext, hτ_notBad⟩ := mem_sdiff.1 hτ_mem
      obtain ⟨hτ_sub, hτ_unm⟩ := mem_pmExt_iff.1 hτ_ext
      let ρ' : ℕ → PM n := fun j => if j = k + 1 then τ else ρ j
      have hagree : ∀ j ≤ k, ρ' j = ρ j := fun j hj => by
        dsimp only [ρ']
        have hne : j ≠ k + 1 := by omega
        simp [hne]
      have hτ_good_or : ∀ S, DepthFormula.or S ∈ Subs → (DepthFormula.or S).depth = k + 1 →
          (cdtAux (orDNF s_sw ρ' S) s_sw τ).isSome = true := by
        intro S hS hdep
        have hdnf : orDNF s_sw ρ' S = orDNF s_sw ρ S :=
          orDNF_congr s_sw S fun j hj => hagree j (by omega)
        rw [hdnf]
        by_contra hnone
        have hnone' : (cdtAux (orDNF s_sw ρ S) s_sw τ).isNone = true := by
          cases hopt : cdtAux (orDNF s_sw ρ S) s_sw τ <;> simp [hopt] at hnone ⊢
        have hmem_bad : τ ∈ badFor (.or S) := by
          simp only [badFor, hdep, ↓reduceIte, mem_filter]
          exact ⟨hτ_ext, hnone'⟩
        exact hτ_notBad (mem_list_union_of_mem hS hmem_bad)
      have hτ_good_and : ∀ S, DepthFormula.and S ∈ Subs → (DepthFormula.and S).depth = k + 1 →
          (cdtAux (andDNF s_sw ρ' S) s_sw τ).isSome = true := by
        intro S hS hdep
        have hdnf : andDNF s_sw ρ' S = andDNF s_sw ρ S :=
          andDNF_congr s_sw S fun j hj => hagree j (by omega)
        rw [hdnf]
        by_contra hnone
        have hnone' : (cdtAux (andDNF s_sw ρ S) s_sw τ).isNone = true := by
          cases hopt : cdtAux (andDNF s_sw ρ S) s_sw τ <;> simp [hopt] at hnone ⊢
        have hmem_bad : τ ∈ badFor (.and S) := by
          simp only [badFor, hdep, ↓reduceIte, mem_filter]
          exact ⟨hτ_ext, hnone'⟩
        exact hτ_notBad (mem_list_union_of_mem hS hmem_bad)
      have hor_k1 : ∀ S, DepthFormula.or S ∈ Subs → (DepthFormula.or S).depth ≤ k + 1 →
          (cdtAux (orDNF s_sw ρ' S) s_sw (ρ' (DepthFormula.or S).depth)).isSome = true := by
        intro S hS hdep
        by_cases heq : (DepthFormula.or S).depth = k + 1
        · rw [heq]; simp only [ρ', ↓reduceIte]; exact hτ_good_or S hS heq
        · have hle : (DepthFormula.or S).depth ≤ k := by omega
          rw [orDNF_congr s_sw S (fun j hj => hagree j (by omega)), hagree _ hle]
          exact hor_k S hS hle
      have hand_k1 : ∀ S, DepthFormula.and S ∈ Subs → (DepthFormula.and S).depth ≤ k + 1 →
          (cdtAux (andDNF s_sw ρ' S) s_sw (ρ' (DepthFormula.and S).depth)).isSome = true := by
        intro S hS hdep
        by_cases heq : (DepthFormula.and S).depth = k + 1
        · rw [heq]; simp only [ρ', ↓reduceIte]; exact hτ_good_and S hS heq
        · have hle : (DepthFormula.and S).depth ≤ k := by omega
          rw [andDNF_congr s_sw S (fun j hj => hagree j (by omega)), hagree _ hle]
          exact hand_k S hS hle
      refine ⟨ρ', ?_, ?_, ?_, hor_k1, hand_k1⟩
      · intro j hj
        by_cases hjk : j = k
        · subst j
          rw [hagree k le_rfl]
          simpa [ρ'] using hτ_sub
        · rw [hagree j (by omega), hagree (j + 1) (by omega)]
          exact hmono j (by omega)
      · intro j hj
        by_cases hjk : j = k + 1
        · subst j; simpa [ρ'] using hτ_unm
        · rw [hagree j (by omega)]; exact hunm j (by omega)
      · intro φ hφ hdep
        have hH_rec : ∀ (sz : ℕ) (ψ : DepthFormula (Edge n)), ψ.size ≤ sz → ψ ∈ Subs →
            ψ.depth ≤ k + 1 → (evalTree s_sw ρ' ψ).height ≤ H := by
          intro sz
          induction sz with
          | zero => intro ψ hsz; have := ψ.one_le_size; omega
          | succ sz ihsz =>
            intro ψ hsz hψ hψd
            cases ψ with
            | bot => simp [evalTree]
            | var e => simp [evalTree, MDT.height_ofEdge]; omega
            | neg ψ =>
              simp only [evalTree, MDT.height_neg]
              simp only [DepthFormula.size_neg, DepthFormula.depth_neg] at hsz hψd
              exact ihsz ψ (by omega) (subformulas_subset_allSubformulas hψ
                (subformulas_neg_sub (self_mem_subformulas ψ))) hψd
            | or S =>
              rw [evalTree_or_eq]
              have hsome := hor_k1 S hψ hψd
              cases hres : cdtAux (orDNF s_sw ρ' S) s_sw (ρ' (DepthFormula.or S).depth) with
              | none => rw [hres] at hsome; simp at hsome
              | some T =>
                simp only [Option.getD_some]
                have := cdtAux_height_le _ _ _ T hres
                omega
            | and S =>
              rw [evalTree_and_eq, MDT.height_neg]
              have hsome := hand_k1 S hψ hψd
              cases hres : cdtAux (andDNF s_sw ρ' S) s_sw (ρ' (DepthFormula.and S).depth) with
              | none => rw [hres] at hsome; simp at hsome
              | some T =>
                simp only [Option.getD_some]
                have := cdtAux_height_le _ _ _ T hres
                omega
        exact hH_rec φ.size φ le_rfl hφ hdep
  -- Extract the final `k`-evaluation at depth `d`:
  obtain ⟨ρ, hmono, hunm, hH_d, hor_d, hand_d⟩ := hbuild d le_rfl
  have hmono_le : ∀ {i j : ℕ}, i ≤ j → j ≤ d → (ρ i).edges ⊆ (ρ j).edges := by
    intro i j hij hjd
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact Subset.rfl
    | succ j ih =>
      by_cases h : i = j + 1
      · subst h; exact Subset.rfl
      · exact (ih (by omega) (by omega)).trans (hmono j (by omega))
  have hSubs_dep : ∀ φ ∈ Subs, φ.depth ≤ d := by
    intro φ hφ
    obtain ⟨χ, hχL, hφχ⟩ := List.mem_flatMap.1 hφ
    exact (depth_le_of_mem_subformulas hφχ).trans (isProof_depth_le hproof χ hχL)
  let E : GoodKEval n H Subs (ρ d) :=
    { tree := evalTree s_sw ρ
      height_le := fun φ hφ => hH_d φ hφ (hSubs_dep φ hφ)
      bot_eq := by rw [evalTree]
      var_eq := fun _ => by rw [evalTree]
      neg_eq := fun _ => by rw [evalTree]
      or_true := fun S hS σ hsub ht => by
        have hdep := hSubs_dep _ hS
        have hsome := hor_d S hS hdep
        cases hres : cdtAux (orDNF s_sw ρ S) s_sw (ρ (DepthFormula.or S).depth) with
        | none => rw [hres] at hsome; simp at hsome
        | some T =>
          rw [evalTree_or_eq, hres, Option.getD_some] at ht
          have hsub_k : (ρ (DepthFormula.or S).depth).edges ⊆ σ.edges :=
            (hmono_le hdep le_rfl).trans hsub
          obtain ⟨δ, hδ_in, hδ_sub⟩ := cdtAux_evalPartial_true _ _ _ _ T hres hsub_k ht
          unfold orDNF at hδ_in
          obtain ⟨ψ, hψS, hδψ⟩ := List.mem_flatMap.1 hδ_in
          obtain ⟨⟨δ', b⟩, hmem, hopt⟩ := List.mem_filterMap.1 hδψ
          split_ifs at hopt with hb
          simp only [Option.some.injEq] at hopt
          subst hopt; subst hb
          obtain ⟨hdisj, _, heval⟩ := MDT.branchesDelta_spec _ _ hmem
          have hc := PM.compat_of_disjoint_matched hdisj
          have hsub_km1 : (ρ ((DepthFormula.or S).depth - 1)).edges ⊆ σ.edges :=
            (hmono_le (by omega) le_rfl).trans hsub
          have hu_sub : ((ρ ((DepthFormula.or S).depth - 1)).union δ' hc).edges ⊆ σ.edges := by
            rw [PM.edges_union]; exact Finset.union_subset hsub_km1 hδ_sub
          exact ⟨ψ, hψS, MDT.evalPartial_mono hu_sub (heval hc)⟩
      or_false := fun S hS σ hsub hf ψ hψS hψt => by
        have hdep := hSubs_dep _ hS
        have hsome := hor_d S hS hdep
        cases hres : cdtAux (orDNF s_sw ρ S) s_sw (ρ (DepthFormula.or S).depth) with
        | none => rw [hres] at hsome; simp at hsome
        | some T =>
          rw [evalTree_or_eq, hres, Option.getD_some] at hf
          have hsub_k : (ρ (DepthFormula.or S).depth).edges ⊆ σ.edges :=
            (hmono_le hdep le_rfl).trans hsub
          have hno := cdtAux_evalPartial_false _ _ _ _ T hres hsub_k hf
          have hsub_km1 : (ρ ((DepthFormula.or S).depth - 1)).edges ⊆ σ.edges :=
            (hmono_le (by omega) le_rfl).trans hsub
          obtain ⟨δ, hmem, hδsub⟩ := MDT.branchesDelta_complete _ _ σ hsub_km1 hψt
          have hδ_in : δ ∈ orDNF s_sw ρ S := by
            unfold orDNF
            refine List.mem_flatMap.2 ⟨ψ, hψS, List.mem_filterMap.2 ⟨(δ, true), hmem, by simp⟩⟩
          exact hno δ hδ_in (PM.compat_of_subset_common Subset.rfl hδsub)
      and_false := fun S hS σ hsub hf => by
        have hdep := hSubs_dep _ hS
        have hsome := hand_d S hS hdep
        cases hres : cdtAux (andDNF s_sw ρ S) s_sw (ρ (DepthFormula.and S).depth) with
        | none => rw [hres] at hsome; simp at hsome
        | some T =>
          rw [evalTree_and_eq, hres, Option.getD_some, MDT.evalPartial_neg] at hf
          have hTt : T.evalPartial σ = some true := by
            cases hv : T.evalPartial σ with
            | none => rw [hv] at hf; cases hf
            | some b => rw [hv] at hf; cases b <;> simp at hf ⊢
          have hsub_k : (ρ (DepthFormula.and S).depth).edges ⊆ σ.edges :=
            (hmono_le hdep le_rfl).trans hsub
          obtain ⟨δ, hδ_in, hδ_sub⟩ := cdtAux_evalPartial_true _ _ _ _ T hres hsub_k hTt
          unfold andDNF at hδ_in
          obtain ⟨ψ, hψS, hδψ⟩ := List.mem_flatMap.1 hδ_in
          obtain ⟨⟨δ', b⟩, hmem, hopt⟩ := List.mem_filterMap.1 hδψ
          split_ifs at hopt with hb
          simp only [Option.some.injEq] at hopt
          subst hopt
          have hbf : b = false := by cases b <;> simp at hb ⊢
          subst hbf
          obtain ⟨hdisj, _, heval⟩ := MDT.branchesDelta_spec _ _ hmem
          have hc := PM.compat_of_disjoint_matched hdisj
          have hsub_km1 : (ρ ((DepthFormula.and S).depth - 1)).edges ⊆ σ.edges :=
            (hmono_le (by omega) le_rfl).trans hsub
          have hu_sub : ((ρ ((DepthFormula.and S).depth - 1)).union δ' hc).edges ⊆ σ.edges := by
            rw [PM.edges_union]; exact Finset.union_subset hsub_km1 hδ_sub
          exact ⟨ψ, hψS, MDT.evalPartial_mono hu_sub (heval hc)⟩
      and_true := fun S hS σ hsub ht ψ hψS hψf => by
        have hdep := hSubs_dep _ hS
        have hsome := hand_d S hS hdep
        cases hres : cdtAux (andDNF s_sw ρ S) s_sw (ρ (DepthFormula.and S).depth) with
        | none => rw [hres] at hsome; simp at hsome
        | some T =>
          rw [evalTree_and_eq, hres, Option.getD_some, MDT.evalPartial_neg] at ht
          have hTf : T.evalPartial σ = some false := by
            cases hv : T.evalPartial σ with
            | none => rw [hv] at ht; cases ht
            | some b => rw [hv] at ht; cases b <;> simp at ht ⊢
          have hsub_k : (ρ (DepthFormula.and S).depth).edges ⊆ σ.edges :=
            (hmono_le hdep le_rfl).trans hsub
          have hno := cdtAux_evalPartial_false _ _ _ _ T hres hsub_k hTf
          have hsub_km1 : (ρ ((DepthFormula.and S).depth - 1)).edges ⊆ σ.edges :=
            (hmono_le (by omega) le_rfl).trans hsub
          obtain ⟨δ, hmem, hδsub⟩ := MDT.branchesDelta_complete _ _ σ hsub_km1 hψf
          have hδ_in : δ ∈ andDNF s_sw ρ S := by
            unfold andDNF
            refine List.mem_flatMap.2 ⟨ψ, hψS, List.mem_filterMap.2 ⟨(δ, false), hmem, by simp⟩⟩
          exact hno δ hδ_in (PM.compat_of_subset_common Subset.rfl hδsub) }
  have hvalid_bot : E.Valid .bot :=
    E.valid_of_isProof (by rw [hunm d le_rfl]; exact hroom_d) hproof .bot hbot
  exact hvalid_bot (ρ d) Subset.rfl (by rw [E.bot_eq, MDT.evalPartial_leaf])

end PaperLib.ProofComplexity
