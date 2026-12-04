module

public import PaperLib.Computability.Complexity.CSPReduction

import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import PaperLib.Combinatorics.SimpleGraph.LoopLemma
import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Hell–Nešetřil $H$-Coloring Dichotomy Theorem

This module proves the full **Hell–Nešetřil graph homomorphism dichotomy theorem (1990)**
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
for every finite simple graph `H`, `$H$-Coloring` is in `P` if `H` is bipartite, and
`NP`-complete otherwise.

The proof combines:
1. Polynomial-time reduction from `NAEEUThreeSAT` to `CSP(NAE_3)` on `Bool`.
2. Reduction from any finite non-bipartite graph `H` (of odd girth `2k + 1`) to a
   triangle-containing graph `H*` on the same vertex set via `(2k - 1)`-step walk powers.
3. Strong induction on vertex count and edge count reducing a minimal triangle-containing core
   to a connected core in which every edge lies in a triangle and every proper subalgebra of
   `(V, IdemPol(H))` induces a bipartite subgraph.
4. `PaperLib.SimpleGraph.hasTwoProjFactor_of_minimal_triangle` (Taylor's theorem + Barto–Kozik
   absorption + shifted odd walks) yielding a two-element projection factor `2 ∈ HS(V, IdemPol(H))`.
5. `PaperLib.Complexity.CSPRel.polyTimeReducible_edgeRel_of_idemPolSubset_core` transferring
   `NP`-hardness from `CSP(NAE_3)` to `HColoring H`.

## Main definitions

No new public carriers are defined; this module reuses `PaperLib.Complexity.HColoring`,
`PaperLib.Complexity.CSPRel`, `Cslib.Complexity.Graph`, `Cslib.Complexity.encGraph`,
`Cslib.Complexity.P`, `Cslib.Complexity.NPHard`, and `Cslib.Complexity.NPComplete`.

## Main results

* `PaperLib.Complexity.HColoring.npComplete_completeGraph_base`: `$K_k$-Coloring` is
  `NP`-complete for $k \ge 3$.
* `PaperLib.Complexity.HColoring.mem_P_bipartite_sharpness`: `$K_2$-Coloring` is in `P`.
* `PaperLib.Complexity.HColoring.npHard_of_not_isBipartite`: Hell–Nešetřil (1990) `NP`-hardness
  for every finite non-bipartite simple graph `H`.
* `PaperLib.Complexity.HColoring.npComplete_of_not_isBipartite`,
  `PaperLib.Complexity.HColoring.dichotomy`: full Hell–Nešetřil dichotomy under standard Lean
  axioms.

## References

* P. Hell, J. Nešetřil, *On the complexity of $H$-coloring*, J. Combin. Theory Ser. B **48**(1)
  (1990), 92–110. DOI: `10.1016/0095-8956(90)90132-J`.
* A. Bulatov, P. Jeavons, A. Krokhin, *Classifying the complexity of constraints using finite
  algebras*, SIAM J. Comput. **34**(3) (2005), 720–742. DOI: `10.1137/S0097539700376676`.
* L. Barto, M. Kozik, *Absorbing subalgebras, cyclic terms, and the constraint satisfaction
  problem*, Log. Methods Comput. Sci. **8**(1:07) (2012), 1–27.
  DOI: `10.2168/LMCS-8(1:7)2012`.
-/

public section

namespace PaperLib

namespace Complexity

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open PaperLib.Rel PaperLib.SimpleGraph

/-! ### Base cases and bipartite sharpness -/

/-- For every `k ≥ 3`, `$K_k$-Coloring` is `NP`-complete. -/
theorem HColoring.npComplete_completeGraph_base {k : ℕ} (hk : 3 ≤ k) :
    NPComplete encGraph (HColoring (⊤ : _root_.SimpleGraph (Fin k))) :=
  HColoring.npComplete_top (by simpa using hk)

/-- When the non-bipartiteness hypothesis is dropped, `$H$-Coloring` lies in `P`, witnessed
specifically on $K_2$. -/
theorem HColoring.mem_P_bipartite_sharpness :
    HColoring (⊤ : _root_.SimpleGraph (Fin 2)) ∈ P encGraph :=
  HColoring.mem_P_of_isBipartite ⟨_root_.SimpleGraph.Coloring.mk id (fun h => h)⟩

/-! ### NP-hardness of Boolean `CSP(NAE_3)` -/

section NAE3

/-- The Boolean ternary not-all-equal relation `NAE_3 ⊆ Bool^3`. -/
private def nae3Rel : Set (Fin 3 → Bool) :=
  {t | ¬ (t 0 = t 1 ∧ t 1 = t 2)}

/-- Encode a signed literal `(v, pol)` as `2 * v` (positive) or `2 * v + 1` (negative). -/
private def litEnc (l : Literal ℕ) : ℕ :=
  if l.2 then 2 * l.1 else 2 * l.1 + 1

private theorem computableInPolyTime_litEnc :
    ComputableInPolyTime litEnc (encPair encNat encBool) encNat := by
  have h2 : ComputableInPolyTime (fun l : Literal ℕ => 2 * l.1)
      (encPair encNat encBool) encNat :=
    binary_mul' (const 2) (fst encNat encBool)
  have h21 : ComputableInPolyTime (fun l : Literal ℕ => 2 * l.1 + 1)
      (encPair encNat encBool) encNat :=
    binary_add' h2 (const 1)
  exact (snd encNat encBool).ite h2 h21

private def naeClauseRows (c : Clause ℕ) : List (List ℕ) :=
  let l0 := c.getD 0 (0, false)
  let l1 := c.getD 1 (0, false)
  let l2 := c.getD 2 (0, false)
  [ [litEnc l0, litEnc l1, litEnc l2],
    [2 * l0.1, 2 * l0.1, 2 * l0.1 + 1],
    [2 * l1.1, 2 * l1.1, 2 * l1.1 + 1],
    [2 * l2.1, 2 * l2.1, 2 * l2.1 + 1] ]

private theorem computableInPolyTime_naeClauseRows :
    ComputableInPolyTime naeClauseRows (encList (encPair encNat encBool))
      (encList (encList encNat)) := by
  have h0 := EUThreeSAT.computableInPolyTime_literalAt 0
  have h1 := EUThreeSAT.computableInPolyTime_literalAt 1
  have h2 := EUThreeSAT.computableInPolyTime_literalAt 2
  have hl0 := computableInPolyTime_litEnc.comp h0
  have hl1 := computableInPolyTime_litEnc.comp h1
  have hl2 := computableInPolyTime_litEnc.comp h2
  have hv0 : ComputableInPolyTime (fun c : Clause ℕ => 2 * (c.getD 0 (0, false)).1)
      (encList (encPair encNat encBool)) encNat :=
    binary_mul' (const 2) ((fst encNat encBool).comp h0)
  have hv1 : ComputableInPolyTime (fun c : Clause ℕ => 2 * (c.getD 1 (0, false)).1)
      (encList (encPair encNat encBool)) encNat :=
    binary_mul' (const 2) ((fst encNat encBool).comp h1)
  have hv2 : ComputableInPolyTime (fun c : Clause ℕ => 2 * (c.getD 2 (0, false)).1)
      (encList (encPair encNat encBool)) encNat :=
    binary_mul' (const 2) ((fst encNat encBool).comp h2)
  have row0 := cons' hl0 (cons' hl1 (cons' hl2 (const [])))
  have row1 := cons' hv0 (cons' hv0 (cons' (binary_add' hv0 (const 1)) (const [])))
  have row2 := cons' hv1 (cons' hv1 (cons' (binary_add' hv1 (const 1)) (const [])))
  have row3 := cons' hv2 (cons' hv2 (cons' (binary_add' hv2 (const 1)) (const [])))
  exact cons' row0 (cons' row1 (cons' row2 (cons' row3 (const []))))

private def toNAE3Raw (φ : CNF ℕ) : List (List ℕ) :=
  if EUThreeSAT.syntaxCheck φ then φ.flatMap naeClauseRows else [[0, 0, 0]]

private theorem evalNAE_triple_iff (τ : ℕ → Bool) (l0 l1 l2 : Literal ℕ) :
    (Clause.eval τ [l0, l1, l2] = true ∧ Clause.eval (fun v => !τ v) [l0, l1, l2] = true) ↔
      ¬ (Literal.eval τ l0 = Literal.eval τ l1 ∧ Literal.eval τ l1 = Literal.eval τ l2) := by
  have h : ∀ a b c d e f : Bool,
      ((a = b ∨ c = d ∨ e = f) ∧ (a = !b ∨ c = !d ∨ e = !f)) ↔
      ¬ ((a == b) = (c == d) ∧ (c == d) = (e == f)) := by decide
  simpa [Clause.eval_eq_true_iff, Literal.eval] using h (τ l0.1) l0.2 (τ l1.1) l1.2 (τ l2.1) l2.2

private theorem nae3Rel_npHard : NPHard (encCSPInstance 3) (CSPRel nae3Rel) := by
  have hlen : ∀ φ : CNF ℕ, ∀ l ∈ toNAE3Raw φ, l.length = 3 := by
    intro φ l hl
    unfold toNAE3Raw at hl
    split_ifs at hl
    · simp only [List.mem_flatMap, naeClauseRows, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with ⟨_, _, rfl | rfl | rfl | rfl⟩ <;> rfl
    · simp only [List.mem_singleton] at hl
      subst hl; rfl
  have hpoly_raw : ComputableInPolyTime toNAE3Raw encCNF (encList (encList encNat)) := by
    unfold toNAE3Raw
    have hflat : ComputableInPolyTime (fun φ : CNF ℕ => φ.flatMap naeClauseRows)
        encCNF (encList (encList encNat)) :=
      flatMapWithInput (id' (encIn := encCNF))
        (computableInPolyTime_naeClauseRows.comp (snd encCNF (encList (encPair encNat encBool))))
    exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite hflat (const [[0, 0, 0]])
  have hred : PolyTimeReducible encCNF (encCSPInstance 3) NAEEUThreeSAT (CSPRel nae3Rel) := by
    refine ⟨fun φ => CSPInstance.ofRaw 3 (toNAE3Raw φ),
      computableInPolyTime_ofRaw_comp 3 hpoly_raw hlen, fun φ => ?_⟩
    unfold NAEEUThreeSAT
    by_cases hsyn : EUThreeSAT.syntaxCheck φ = true
    · have hexact : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
      simp only [Set.mem_ofPred_eq, hexact, true_and, toNAE3Raw, hsyn, ↓reduceIte]
      constructor
      · rintro ⟨τ, hτ⟩
        have hall1 : ∀ c ∈ φ, Clause.eval τ c = true :=
          (CNF.eval_eq_true_iff _ _).mp (Bool.and_eq_true_iff.mp hτ).1
        have hall2 : ∀ c ∈ φ, Clause.eval (fun v => !τ v) c = true :=
          (CNF.eval_eq_true_iff _ _).mp (Bool.and_eq_true_iff.mp hτ).2
        let σ : ℕ → Bool := fun n => if n % 2 = 0 then τ (n / 2) else !τ (n / 2)
        have hσ_lit : ∀ l : Literal ℕ, σ (litEnc l) = Literal.eval τ l := by
          rintro ⟨v, b⟩
          cases b
          · have hd : (2 * v + 1) / 2 = v := by omega
            simp [σ, litEnc, Literal.eval, hd]
          · have hd : (2 * v) / 2 = v := by omega
            simp [σ, litEnc, Literal.eval, hd]
        have hpair_nae : ∀ v : ℕ,
            (fun i : Fin 3 => σ ([2 * v, 2 * v, 2 * v + 1].getD i.val 0)) ∈ nae3Rel := by
          intro v
          have hd1 : (2 * v) / 2 = v := by omega
          have hd2 : (2 * v + 1) / 2 = v := by omega
          simp [nae3Rel, σ, hd1, hd2]
        refine ⟨σ, fun t ht => ?_⟩
        rw [CSPInstance.mem_ofRaw_iff] at ht
        simp only [List.mem_flatMap, naeClauseRows, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ⟨l, ⟨c, hc, rfl | rfl | rfl | rfl⟩, rfl⟩
        · obtain ⟨l0, l1, l2, rfl, _, _, _⟩ := Clause.isExactThreeDistinct_iff.mp (hexact c hc)
          have hnae := (evalNAE_triple_iff τ l0 l1 l2).mp ⟨hall1 _ hc, hall2 _ hc⟩
          simpa [nae3Rel, List.getD, hσ_lit] using hnae
        · exact hpair_nae _
        · exact hpair_nae _
        · exact hpair_nae _
      · rintro ⟨σ, hσ⟩
        let τ : ℕ → Bool := fun v => σ (2 * v)
        refine ⟨τ, Bool.and_eq_true_iff.mpr ⟨(CNF.eval_eq_true_iff _ _).mpr ?_,
          (CNF.eval_eq_true_iff _ _).mpr ?_⟩⟩
        all_goals
          intro c hc
          obtain ⟨l0, l1, l2, rfl, _, _, _⟩ := Clause.isExactThreeDistinct_iff.mp (hexact c hc)
          have hmem_row : ∀ r ∈ naeClauseRows [l0, l1, l2],
              (fun i : Fin 3 => σ (r.getD i.val 0)) ∈ nae3Rel := fun r hr =>
            hσ _ (List.mem_map.mpr ⟨r, List.mem_flatMap.mpr ⟨[l0, l1, l2], hc, hr⟩, rfl⟩)
          have h0 := hmem_row [litEnc l0, litEnc l1, litEnc l2] (by simp [naeClauseRows])
          have hneg : ∀ l ∈ [l0, l1, l2], σ (2 * l.1 + 1) = !σ (2 * l.1) := by
            intro l hl
            have hpair : (fun i : Fin 3 => σ ([2 * l.1, 2 * l.1, 2 * l.1 + 1].getD i.val 0)) ∈
                nae3Rel := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl
              · exact hmem_row _ (by simp [naeClauseRows])
              · exact hmem_row _ (by simp [naeClauseRows])
              · exact hmem_row _ (by simp [naeClauseRows])
            simp only [nae3Rel, Set.mem_ofPred_eq, Fin.val_zero, Fin.val_one, Fin.val_two,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              true_and] at hpair
            cases hb : σ (2 * l.1) <;> cases hb' : σ (2 * l.1 + 1) <;> simp [hb, hb'] at hpair ⊢
          have hlit : ∀ l ∈ [l0, l1, l2], σ (litEnc l) = Literal.eval τ l := by
            intro l hl
            rcases l with ⟨v, b⟩
            cases b
            · simpa [litEnc, Literal.eval, τ] using hneg (v, false) hl
            · simp [litEnc, Literal.eval, τ]
          have htriple : ¬ (Literal.eval τ l0 = Literal.eval τ l1 ∧
              Literal.eval τ l1 = Literal.eval τ l2) := by
            simpa [nae3Rel, List.getD, hlit l0 (by simp), hlit l1 (by simp),
              hlit l2 (by simp)] using h0
          have hboth := (evalNAE_triple_iff τ l0 l1 l2).mpr htriple
          first | exact hboth.1 | exact hboth.2
    · have hnot : ¬ φ.IsExactThreeDistinct := fun h => hsyn ((EUThreeSAT.syntaxCheck_iff φ).mpr h)
      simp only [Set.mem_ofPred_eq, hnot, false_and, toNAE3Raw, hsyn, Bool.false_eq_true,
        ↓reduceIte, false_iff]
      rintro ⟨σ, hσ⟩
      have h0 := hσ (fun i : Fin 3 => ([0, 0, 0] : List ℕ).getD i.val 0)
        (List.mem_map.mpr ⟨[0, 0, 0], List.mem_singleton_self _, rfl⟩)
      simp [nae3Rel] at h0
  exact NAEEUThreeSAT_npHard.trans hred

end NAE3

/-! ### Graph reductions and unconditional Hell–Nešetřil NP-hardness -/

section DichotomyProof

private theorem hColoring_eq_of_homEquiv {V W : Type*}
    {H₁ : _root_.SimpleGraph V} {H₂ : _root_.SimpleGraph W}
    (h12 : Nonempty (H₁ →g H₂)) (h21 : Nonempty (H₂ →g H₁)) :
    HColoring H₁ = HColoring H₂ := by
  ext G
  rcases h12 with ⟨f⟩
  rcases h21 with ⟨g⟩
  exact ⟨fun ⟨φ⟩ => ⟨f.comp φ⟩, fun ⟨φ⟩ => ⟨g.comp φ⟩⟩

private theorem hColoring_eq_of_iso {V W : Type*}
    {H₁ : _root_.SimpleGraph V} {H₂ : _root_.SimpleGraph W} (e : H₁ ≃g H₂) :
    HColoring H₁ = HColoring H₂ :=
  hColoring_eq_of_homEquiv ⟨e.toHom⟩ ⟨e.symm.toHom⟩

private def isoMapEquiv {V W : Type*} (H : _root_.SimpleGraph V) (e : V ≃ W) :
    H ≃g H.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := fun {x y} => by
    constructor
    · rintro ⟨_, x', y', h, hx, hy⟩
      rw [← e.injective hx, ← e.injective hy]
      exact h
    · intro h
      exact ⟨e.injective.ne (H.ne_of_adj h), x, y, h, rfl, rfl⟩

private theorem hColoring_polyTimeReducible_of_subalgebra {V : Type*} [Finite V]
    {H : _root_.SimpleGraph V} (hcore : IsGraphCore H)
    {S : Set V} (hS : IsSubalgebra H S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : H.Adj u v) :
    PolyTimeReducible encGraph encGraph (HColoring (H.induce S)) (HColoring H) := by
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty V := ⟨u⟩
  let RS : Set (Fin 2 → V) := {t | t 0 ∈ S ∧ t 1 ∈ S ∧ H.Adj (t 0) (t 1)}
  have hRS_ne : RS.Nonempty := ⟨![u, v], hu, hv, huv⟩
  have hRS_idem : ∀ (m : ℕ), 0 < m → ∀ (f : (Fin m → V) → V),
      Cslib.Logic.IsPolymorphism f (edgeRel H) → IsIdempotent f →
      Cslib.Logic.IsPolymorphism f RS := by
    intro m hm f hf hidem a ha
    exact ⟨hS m hm f hf hidem (fun j => a j 0) (fun j => (ha j).1),
      hS m hm f hf hidem (fun j => a j 1) (fun j => (ha j).2.1),
      (isPolymorphism_edgeRel_iff H f).mp hf _ _ (fun j => (ha j).2.2)⟩
  have hCSP_eq : CSPRel (edgeRel (H.induce S)) = CSPRel RS := by
    ext I
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨fun x => (σ x).1, fun t ht => ?_⟩
      exact ⟨(σ (t 0)).2, (σ (t 1)).2, hσ t ht⟩
    · rintro ⟨σ, hσ⟩
      classical
      refine ⟨fun x => if hx : σ x ∈ S then ⟨σ x, hx⟩ else ⟨u, hu⟩, fun t ht => ?_⟩
      have hmem := hσ t ht
      have h0 : σ (t 0) ∈ S := hmem.1
      have h1 : σ (t 1) ∈ S := hmem.2.1
      change H.Adj (if hx : σ (t 0) ∈ S then (⟨σ (t 0), hx⟩ : S) else ⟨u, hu⟩).1
        (if hx : σ (t 1) ∈ S then (⟨σ (t 1), hx⟩ : S) else ⟨u, hu⟩).1
      rw [dite_eq_left h0, dite_eq_left h1]
      exact hmem.2.2
  have h1 := HColoring.polyTimeReducible_cspRel_edgeRel (H.induce S)
  rw [hCSP_eq] at h1
  have h2 := CSPRel.polyTimeReducible_edgeRel_of_idemPolSubset_core hcore hRS_ne hRS_idem
  have h3 := CSPRel.polyTimeReducible_edgeRel_hColoring H
  exact (h1.trans h2).trans h3

private theorem hColoring_npHard_of_hasTwoProjFactor {V : Type*} [Finite V]
    {H : _root_.SimpleGraph V} (hcore : IsGraphCore H) (hfac : HasTwoProjFactor H) :
    NPHard encGraph (HColoring H) := by
  rcases hfac with ⟨B, φ, hB, ⟨b₀, hb₀B, hb₀φ⟩, ⟨b₁, hb₁B, hb₁φ⟩, hproj⟩
  have : Nonempty V := ⟨b₀⟩
  let RNAE : Set (Fin 3 → V) :=
    {t | (∀ i, t i ∈ B) ∧ ¬ (φ (t 0) = φ (t 1) ∧ φ (t 1) = φ (t 2))}
  have hRNAE_ne : RNAE.Nonempty := by
    refine ⟨![b₀, b₀, b₁], fun i => by fin_cases i <;> assumption, ?_⟩
    simp [hb₀φ, hb₁φ]
  have hRNAE_idem : ∀ (m : ℕ), 0 < m → ∀ (f : (Fin m → V) → V),
      Cslib.Logic.IsPolymorphism f (edgeRel H) → IsIdempotent f →
      Cslib.Logic.IsPolymorphism f RNAE := by
    intro m hm f hf hidem a ha
    obtain ⟨i₀, hi₀⟩ := hproj m hm f hf hidem
    refine ⟨fun k => hB m hm f hf hidem (fun j => a j k) (fun j => (ha j).1 k), ?_⟩
    have h0 := hi₀ (fun j => a j 0) (fun j => (ha j).1 0)
    have h1 := hi₀ (fun j => a j 1) (fun j => (ha j).1 1)
    have h2 := hi₀ (fun j => a j 2) (fun j => (ha j).1 2)
    change ¬ (φ (f fun j => a j 0) = φ (f fun j => a j 1) ∧
      φ (f fun j => a j 1) = φ (f fun j => a j 2))
    rw [h0, h1, h2]
    exact (ha i₀).2
  have hCSP_eq : CSPRel nae3Rel = CSPRel RNAE := by
    ext I
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨fun x => if σ x then b₁ else b₀, fun t ht => ?_⟩
      have hφ : ∀ b : Bool, φ (if b then b₁ else b₀) = b := by
        intro b; cases b <;> simp [hb₀φ, hb₁φ]
      refine ⟨fun i => by dsimp; split_ifs <;> assumption, ?_⟩
      simpa [nae3Rel, hφ] using hσ t ht
    · rintro ⟨σ, hσ⟩
      refine ⟨fun x => φ (σ x), fun t ht => (hσ t ht).2⟩
  have h1 : NPHard (encCSPInstance 3) (CSPRel RNAE) := hCSP_eq ▸ nae3Rel_npHard
  have h2 := CSPRel.polyTimeReducible_edgeRel_of_idemPolSubset_core hcore hRNAE_ne hRNAE_idem
  have h3 := CSPRel.polyTimeReducible_edgeRel_hColoring H
  exact (h1.trans h2).trans h3

private lemma walk_len_bounce {V : Type*} {H : _root_.SimpleGraph V} {u v : V}
    (huv : H.Adj u v) : ∀ k : ℕ, ∃ p : H.Walk u v, p.length = 2 * k + 1
  | 0 => ⟨.cons huv .nil, rfl⟩
  | k + 1 => by
    obtain ⟨p, hp⟩ := walk_len_bounce huv k
    exact ⟨.cons huv (.cons huv.symm p), by simp [hp]; omega⟩

private lemma walk_len_preserved {V : Type*} {H : _root_.SimpleGraph V} (d : ℕ) {m : ℕ}
    (f : (Fin m → V) → V) (hf : Cslib.Logic.IsPolymorphism f (edgeRel H)) :
    ∀ (u v : Fin m → V), (∀ i, ∃ p : H.Walk (u i) (v i), p.length = d) →
      ∃ p : H.Walk (f u) (f v), p.length = d := by
  induction d with
  | zero =>
    intro u v huv
    have hEq : u = v := funext fun i =>
      let ⟨_, hp⟩ := huv i; _root_.SimpleGraph.Walk.eq_of_length_eq_zero hp
    rw [hEq]; exact ⟨.nil, rfl⟩
  | succ d ih =>
    intro u v huv
    have hstep : ∀ i : Fin m, ∃ z : V, H.Adj (u i) z ∧ ∃ p : H.Walk z (v i), p.length = d := by
      intro i
      obtain ⟨p, hp⟩ := huv i
      have hsucc : ∀ {x y : V} (q : H.Walk x y), q.length = d + 1 →
          ∃ z : V, H.Adj x z ∧ ∃ r : H.Walk z y, r.length = d := by
        intro x y q hq
        cases q with
        | nil => simp at hq
        | cons hadj rest => exact ⟨_, hadj, rest, by simpa using hq⟩
      exact hsucc p hp
    choose z hz_adj hz_walk using hstep
    obtain ⟨p, hp⟩ := ih z v hz_walk
    exact ⟨.cons ((isPolymorphism_edgeRel_iff H f).mp hf u z hz_adj) p, by simp [hp]⟩

/-- **Odd-girth walk-power reduction**: every finite non-bipartite simple graph `H` on `V`
admits a triangle-containing simple graph `H*` on the same vertex type `V` with
`HColoring H* ≤_P HColoring H`. -/
private theorem exists_triangle_graph_reducible_of_not_isBipartite {V : Type*} [Finite V]
    (H : _root_.SimpleGraph V) (hnb : ¬ H.IsBipartite) :
    ∃ H' : _root_.SimpleGraph V,
      (∃ a b c : V, H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj c a) ∧
      PolyTimeReducible encGraph encGraph (HColoring H') (HColoring H) := by
  classical
  have hex : ∃ n : ℕ, Odd n ∧ ∃ (u : V) (w : H.Walk u u), w.length = n := by
    by_contra hno
    apply hnb
    rw [_root_.SimpleGraph.isBipartite_iff_forall_walk_even]
    intro u w
    by_contra hnot
    exact hno ⟨w.length, Nat.not_even_iff_odd.mp hnot, u, w, rfl⟩
  let g : ℕ := Nat.find hex
  obtain ⟨hg_odd, v₀, w, hw_len⟩ := Nat.find_spec hex
  have hg_min : ∀ n < g, Odd n → ¬ ∃ (u : V) (p : H.Walk u u), p.length = n :=
    fun n hn hodd h => Nat.find_min hex hn ⟨hodd, h⟩
  obtain ⟨k, hk⟩ := hg_odd
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have hw1 : w.length = 1 := by omega
    cases w with
    | nil => simp at hw1
    | cons hadj rest =>
      have h0' : rest.length = 0 := by simpa using hw1
      have hEq := _root_.SimpleGraph.Walk.eq_of_length_eq_zero h0'
      rw [hEq] at hadj
      exact H.loopless.irrefl _ hadj
  let d : ℕ := 2 * (k - 1) + 1
  have hd_eq : d + 2 = g := by omega
  have hd_lt : d < g := by omega
  have hd_odd : Odd d := ⟨k - 1, rfl⟩
  let H' : _root_.SimpleGraph V :=
    { Adj := fun u v => ∃ p : H.Walk u v, p.length = d
      symm := ⟨fun _ _ ⟨p, hp⟩ => ⟨p.reverse, by simp [hp]⟩⟩
      loopless := ⟨fun u ⟨p, hp⟩ => hg_min d hd_lt hd_odd ⟨u, p, hp⟩⟩ }
  -- Extract a triangle `{v₀, v₁, v₂}` in `H'` from the odd closed walk `w` of length `d + 2`.
  have htri : ∃ a b c : V, H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj c a := by
    cases w with
    | nil =>
      simp only [_root_.SimpleGraph.Walk.length_nil] at hw_len
      omega
    | @cons _ v₁ _ h01 rest₁ =>
      cases rest₁ with
      | nil =>
        simp only [_root_.SimpleGraph.Walk.length_cons,
          _root_.SimpleGraph.Walk.length_nil] at hw_len
        omega
      | @cons _ v₂ _ h12 rest₂ =>
        have hlen₂ : rest₂.length = d := by
          simp only [_root_.SimpleGraph.Walk.length_cons] at hw_len
          omega
        exact ⟨v₀, v₁, v₂, walk_len_bounce h01 (k - 1), walk_len_bounce h12 (k - 1), rest₂, hlen₂⟩
  have : Nonempty V := ⟨v₀⟩
  have hpol : PolSubset (edgeRel H) (edgeRel H') := fun m _ f hf => by
    rw [isPolymorphism_edgeRel_iff] at hf ⊢
    exact walk_len_preserved d f ((isPolymorphism_edgeRel_iff H f).mpr hf)
  have hne' : (edgeRel H').Nonempty := by
    rcases htri with ⟨a, b, _, hab, _, _⟩
    exact ⟨![a, b], hab⟩
  have hred : PolyTimeReducible encGraph encGraph (HColoring H') (HColoring H) :=
    ((HColoring.polyTimeReducible_cspRel_edgeRel H').trans
      (CSPRel.polyTimeReducible_of_polSubset (Or.inl hne') hpol)).trans
      (CSPRel.polyTimeReducible_edgeRel_hColoring H)
  exact ⟨H', htri, hred⟩

/-- Connected component of a vertex lying in a triangle is a subalgebra of `(V, IdemPol(H))`. -/
private theorem isSubalgebra_connectedComponent_of_triangle {V : Type*} [Finite V]
    {H : _root_.SimpleGraph V} {a b c : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    IsSubalgebra H {v : V | H.Reachable a v} := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let L : ℕ := 2 * Fintype.card V + 3
  have hreach_len : ∀ v : V, H.Reachable a v → ∃ p : H.Walk a v, p.length = L := by
    intro v ⟨p⟩
    let q := p.toPath
    have hq_lt : q.1.length < Fintype.card V := q.2.length_lt
    have hadd2 : ∀ {d : ℕ} (w : H.Walk a v), w.length = d →
        ∀ t : ℕ, ∃ w' : H.Walk a v, w'.length = d + 2 * t := by
      intro d w hw t
      induction t with
      | zero => exact ⟨w, by simpa using hw⟩
      | succ t ih =>
        obtain ⟨w', hw'⟩ := ih
        exact ⟨.cons hab (.cons hab.symm w'), by simp [hw']; omega⟩
    by_cases hpar : (L - q.1.length) % 2 = 0
    · obtain ⟨w', hw'⟩ := hadd2 q.1 rfl ((L - q.1.length) / 2)
      exact ⟨w', by omega⟩
    · let q' : H.Walk a v := .cons hab (.cons hbc (.cons hca q.1))
      have hq'_len : q'.length = q.1.length + 3 := by simp [q']
      obtain ⟨w', hw'⟩ := hadd2 q' hq'_len ((L - (q.1.length + 3)) / 2)
      exact ⟨w', by omega⟩
  intro m _ f hf hidem x hx
  obtain ⟨p, _⟩ := walk_len_preserved L f hf (fun _ => a) x (fun i => hreach_len (x i) (hx i))
  rw [hidem a] at p
  exact ⟨p⟩

/-- Strong induction on `n = |V|` proving Hell–Nešetřil's NP-hardness for graphs on `Fin n`. -/
private theorem npHard_fin_of_not_isBipartite :
    ∀ (n : ℕ) (H : _root_.SimpleGraph (Fin n)),
      ¬ H.IsBipartite → NPHard encGraph (HColoring H) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    -- First handle all triangle-containing graphs on `Fin n` by inner induction on edge count.
    let eCount (H : _root_.SimpleGraph (Fin n)) : ℕ :=
      (Finset.univ.filter fun p : Fin n × Fin n => H.Adj p.1 p.2).card
    have hTri : ∀ (e : ℕ) (H : _root_.SimpleGraph (Fin n)), eCount H = e →
        (∃ a b c : Fin n, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
        NPHard encGraph (HColoring H) := by
      intro e
      induction e using Nat.strong_induction_on with
      | ind e ihE =>
        intro H heCount ⟨a, b, c, hab, hbc, hca⟩
        -- Step 1: If `H` is not a core, retract to a strictly smaller induced core subgraph.
        by_cases hcore : IsGraphCore H
        · -- Step 2: If some edge does not lie in a triangle, pass to the triangle-edge subgraph.
          by_cases hallTri : ∀ u v : Fin n, H.Adj u v → ∃ w : Fin n, H.Adj u w ∧ H.Adj v w
          · -- Step 3: If some proper subalgebra induces a non-bipartite subgraph, reduce to it.
            by_cases hallBip : ∀ S : Set (Fin n), S ⊂ Set.univ → IsSubalgebra H S →
                (H.induce S).IsBipartite
            · -- Step 4: Connectedness follows because the component of `a` is a non-bipartite
              -- subalgebra, hence must equal `Set.univ`.
              let C : Set (Fin n) := {v | H.Reachable a v}
              have hC_alg : IsSubalgebra H C :=
                isSubalgebra_connectedComponent_of_triangle hab hbc hca
              have hC_nb : ¬ (H.induce C).IsBipartite := by
                intro hbipC
                have haC : a ∈ C := _root_.SimpleGraph.Reachable.refl a
                have hbC : b ∈ C := ⟨.cons hab .nil⟩
                have hcC : c ∈ C := ⟨.cons hca.symm .nil⟩
                have habC : (H.induce C).Adj ⟨a, haC⟩ ⟨b, hbC⟩ := hab
                have hbcC : (H.induce C).Adj ⟨b, hbC⟩ ⟨c, hcC⟩ := hbc
                have hcaC : (H.induce C).Adj ⟨c, hcC⟩ ⟨a, haC⟩ := hca
                let w3 : (H.induce C).Walk ⟨a, haC⟩ ⟨a, haC⟩ :=
                  .cons habC (.cons hbcC (.cons hcaC .nil))
                have heven : Even 3 := by
                  simpa [w3] using
                    (_root_.SimpleGraph.isBipartite_iff_forall_walk_even.mp hbipC) _ w3
                exact (by decide : ¬ Even 3) heven
              have hC_univ : C = Set.univ := by
                by_contra hne
                exact hC_nb (hallBip C ⟨Set.subset_univ _, fun h =>
                  hne (Set.Subset.antisymm (Set.subset_univ _) h)⟩ hC_alg)
              have : Nonempty (Fin n) := ⟨a⟩
              have hconn : H.Connected := ⟨fun u v => by
                have hu : H.Reachable a u := by change u ∈ C; rw [hC_univ]; trivial
                have hv : H.Reachable a v := by change v ∈ C; rw [hC_univ]; trivial
                exact hu.symm.trans hv⟩
              -- Step 5: Minimal-triangle factor theorem gives `2 ∈ HS(V, IdemPol(H))`.
              have hfac : HasTwoProjFactor H :=
                hasTwoProjFactor_of_minimal_triangle hconn hab hbc hca hallTri hallBip
              exact hColoring_npHard_of_hasTwoProjFactor hcore hfac
            · push Not at hallBip
              rcases hallBip with ⟨S, hS_ssub, hS_alg, hS_nb⟩
              -- `H.induce S` is non-bipartite, so it contains an edge.
              have hedge : ∃ u v : Fin n, u ∈ S ∧ v ∈ S ∧ H.Adj u v := by
                by_contra hno
                push Not at hno
                apply hS_nb
                refine ⟨_root_.SimpleGraph.Coloring.mk (fun _ => 0) fun {x y} hxy => ?_⟩
                exact (hno x.1 y.1 x.2 y.2 hxy).elim
              rcases hedge with ⟨u, v, huS, hvS, huv⟩
              have hcard_lt : Fintype.card S < n := by
                have hlt : S.toFinset.card < (Finset.univ : Finset (Fin n)).card :=
                  Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub =>
                    hS_ssub.2 fun x hx => Set.mem_toFinset.mp (hsub (Finset.mem_univ x))⟩
                simpa [Fintype.card_coe] using hlt
              let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
              let HS : _root_.SimpleGraph (Fin (Fintype.card S)) :=
                (H.induce S).map eS.toEmbedding
              have hiso : H.induce S ≃g HS := isoMapEquiv (H.induce S) eS
              have hHS_nb : ¬ HS.IsBipartite := fun ⟨col⟩ =>
                hS_nb ⟨col.comp hiso.toHom⟩
              have hHS_hard : NPHard encGraph (HColoring HS) := ih _ hcard_lt HS hHS_nb
              rw [← hColoring_eq_of_iso hiso] at hHS_hard
              exact hHS_hard.trans
                (hColoring_polyTimeReducible_of_subalgebra hcore hS_alg huS hvS huv)
          · push Not at hallTri
            rcases hallTri with ⟨u₀, v₀, huv₀, hnoTri⟩
            let Htri : _root_.SimpleGraph (Fin n) :=
              { Adj := fun x y => H.Adj x y ∧ ∃ z : Fin n, H.Adj x z ∧ H.Adj y z
                symm := ⟨fun _ _ ⟨hxy, z, hxz, hyz⟩ => ⟨hxy.symm, z, hyz, hxz⟩⟩
                loopless := ⟨fun x ⟨hxx, _⟩ => H.loopless.irrefl x hxx⟩ }
            have hHtri_tri : ∃ a' b' c' : Fin n,
                Htri.Adj a' b' ∧ Htri.Adj b' c' ∧ Htri.Adj c' a' :=
              ⟨a, b, c, ⟨hab, c, hca.symm, hbc⟩, ⟨hbc, a, hab.symm, hca⟩,
                ⟨hca, b, hbc.symm, hab⟩⟩
            have hlt_e : eCount Htri < e := by
              rw [← heCount]
              refine Finset.card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
                exact hp.1
              · have hmem :
                    (u₀, v₀) ∈ Finset.univ.filter fun p : Fin n × Fin n => H.Adj p.1 p.2 := by
                  simp [huv₀]
                have hmem' := hsub hmem
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Htri] at hmem'
                rcases hmem'.2 with ⟨z, huz, hvz⟩
                exact hnoTri z huz hvz
            have : Nonempty (Fin n) := ⟨a⟩
            have hpol : PolSubset (edgeRel H) (edgeRel Htri) := by
              intro m _ f hf
              rw [isPolymorphism_edgeRel_iff] at hf ⊢
              intro x y hxy
              choose zs hxz hyz using fun i => (hxy i).2
              exact ⟨hf x y (fun i => (hxy i).1), f zs, hf x zs hxz, hf y zs hyz⟩
            have hne_tri : (edgeRel Htri).Nonempty := ⟨![a, b], hab, c, hca.symm, hbc⟩
            have hred : PolyTimeReducible encGraph encGraph (HColoring Htri) (HColoring H) :=
              ((HColoring.polyTimeReducible_cspRel_edgeRel Htri).trans
                (CSPRel.polyTimeReducible_of_polSubset (Or.inl hne_tri) hpol)).trans
                (CSPRel.polyTimeReducible_edgeRel_hColoring H)
            exact (ihE _ hlt_e Htri rfl hHtri_tri).trans hred
        · -- `H` is not a core: map `H` into the proper induced subgraph on the range of a
          -- non-surjective endomorphism, which has strictly fewer than `n` vertices.
          have hnotSurj : ¬ ∀ f : H →g H, Function.Surjective f := fun hall =>
            hcore (isGraphCore_iff_forall_surjective.mpr hall)
          push Not at hnotSurj
          obtain ⟨f, hf_nsurj⟩ := hnotSurj
          let S : Set (Fin n) := Set.range f
          have hS_ne_univ : S ≠ Set.univ := fun hEq =>
            hf_nsurj fun y => by change y ∈ S; rw [hEq]; trivial
          let fRet : H →g H.induce S :=
            { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
              map_rel' := fun h => f.map_rel h }
          have hcard_lt : Fintype.card S < n := by
            have hlt : S.toFinset.card < (Finset.univ : Finset (Fin n)).card :=
              Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub => hS_ne_univ
                (Set.Subset.antisymm (Set.subset_univ _) fun x _ =>
                  Set.mem_toFinset.mp (hsub (Finset.mem_univ x)))⟩
            simpa [Fintype.card_coe] using hlt
          let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
          let HS : _root_.SimpleGraph (Fin (Fintype.card S)) := (H.induce S).map eS.toEmbedding
          have hiso : H.induce S ≃g HS := isoMapEquiv (H.induce S) eS
          have hH_nb : ¬ H.IsBipartite := fun hbipH => by
            let w3 : H.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
            have heven : Even 3 := by
              simpa [w3] using (_root_.SimpleGraph.isBipartite_iff_forall_walk_even.mp hbipH) a w3
            exact (by decide : ¬ Even 3) heven
          have hHS_nb : ¬ HS.IsBipartite := fun ⟨col⟩ =>
            hH_nb ⟨col.comp (hiso.toHom.comp fRet)⟩
          have hHS_hard : NPHard encGraph (HColoring HS) := ih _ hcard_lt HS hHS_nb
          have hEqLang : HColoring HS = HColoring H :=
            (hColoring_eq_of_iso hiso).symm.trans
              (hColoring_eq_of_homEquiv ⟨_root_.SimpleGraph.Embedding.induce S |>.toHom⟩ ⟨fRet⟩)
          rwa [hEqLang] at hHS_hard
    -- General non-bipartite `H` on `Fin n`: pass to a triangle-containing walk-power graph.
    intro H hnb
    obtain ⟨H', htri', hred'⟩ := exists_triangle_graph_reducible_of_not_isBipartite H hnb
    exact (hTri (eCount H') H' rfl htri').trans hred'

end DichotomyProof

/-! ### Hell–Nešetřil (1990) Dichotomy Theorem under standard Lean axioms -/

/-- **Hell–Nešetřil Theorem (1990, NP-hardness direction)**: for every finite non-bipartite simple
graph `H`, the graph homomorphism problem `$H$-Coloring` is `NP`-hard under polynomial-time
many-one reductions.

Citation: P. Hell and J. Nešetřil, "On the complexity of $H$-coloring", *Journal of Combinatorial
Theory, Series B* **48**(1) (1990), 92–110, Theorem 1. DOI: `10.1016/0095-8956(90)90132-J`. -/
theorem HColoring.npHard_of_not_isBipartite
    {V : Type*} [Finite V] (H : _root_.SimpleGraph V) (hH : ¬ H.IsBipartite) :
    NPHard encGraph (HColoring H) := by
  have : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Hfin : _root_.SimpleGraph (Fin (Fintype.card V)) := H.map e.toEmbedding
  have hiso : H ≃g Hfin := isoMapEquiv H e
  have hnb : ¬ Hfin.IsBipartite := fun ⟨col⟩ => hH ⟨col.comp hiso.toHom⟩
  have hhard := npHard_fin_of_not_isBipartite (Fintype.card V) Hfin hnb
  rwa [← hColoring_eq_of_iso hiso] at hhard

/-- For every finite non-bipartite simple graph `H`, `$H$-Coloring` is `NP`-complete. -/
theorem HColoring.npComplete_of_not_isBipartite {V : Type*} [Finite V]
    (H : _root_.SimpleGraph V) (hH : ¬ H.IsBipartite) :
    NPComplete encGraph (HColoring H) :=
  ⟨HColoring.mem_NP H, HColoring.npHard_of_not_isBipartite H hH⟩

/-- **Hell–Nešetřil Dichotomy Theorem (1990)**: for every finite simple graph `H`, `$H$-Coloring`
is in `P` if `H` is bipartite, and `NP`-complete otherwise. -/
theorem HColoring.dichotomy {V : Type*} [Finite V] (H : _root_.SimpleGraph V) :
    (H.IsBipartite → HColoring H ∈ P encGraph) ∧
    (¬ H.IsBipartite → NPComplete encGraph (HColoring H)) :=
  ⟨HColoring.mem_P_of_isBipartite, HColoring.npComplete_of_not_isBipartite H⟩

end Complexity

end PaperLib
