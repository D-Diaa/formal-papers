module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import PaperLib.Combinatorics.SimpleGraph.Contractibility

import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Data.List.GetD

/-!
# Fixed-Pattern Graph Contractibility in NP and Restricted Graph Classes

This module formulates the fixed-pattern `H`-contractibility decision problem
(`graphContractibility H`) and its restrictions to bipartite graphs and to `K_r`-free graphs of
diameter `d` on `Cslib.Complexity.Graph` under the canonical binary vertex-and-edge-list encoding
`Cslib.Complexity.encGraph`, proving polynomial-time verification (`NP` membership), polynomial-time
recognition (`P` membership) of `K_4`-free graphs and diameter-`2` graphs, and simultaneous
decision-language and promise-problem `NP`-completeness transfer under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.graphContractibility`: encoded finite simple graphs whose induced graph
  on declared vertices is contractible to a fixed pattern graph `H`.
* `PaperLib.Computability.bipartiteGraphContractibility`: restriction of `graphContractibility H`
  to bipartite graphs.
* `PaperLib.Computability.cliqueFreeDiamGraphContractibility`: restriction of
  `graphContractibility H` to `K_r`-free graphs of extended diameter `d`.
* `PaperLib.Computability.cliqueFreeFourBool`, `PaperLib.Computability.diamTwoBool`:
  polynomial-time decision procedures for `CliqueFree 4` and diameter `2` on `Graph`.

## Main results

* `PaperLib.Computability.graphContractibility_mem_NP`: for every finite simple graph `H`,
  `graphContractibility H ∈ NP encGraph`, verified via fiber labels and spanning-tree depths.
* `PaperLib.Computability.bipartiteGraphContractibility_mem_NP`: for every finite simple graph `H`,
  `bipartiteGraphContractibility H ∈ NP encGraph`.
* `PaperLib.Computability.cliqueFreeFour_mem_P`, `PaperLib.Computability.diamTwo_mem_P`,
  `PaperLib.Computability.cliqueFreeFourDiamTwoContractibility_mem_NP`: `CliqueFree 4` and diameter
  `2` lie in `P encGraph`, and `cliqueFreeDiamGraphContractibility 4 2 H ∈ NP encGraph`.
* `PaperLib.Computability.npComplete_restricted_graphContractibility`,
  `PaperLib.Computability.promiseNPHard_restricted_graphContractibility`: a class-preserving
  polynomial-time reduction proves `NP`-completeness of both the restricted and unrestricted
  `H`-contractibility languages, as well as `PromiseNP` membership and `PromiseProblem.NPHard` of
  the restricted promise problem.

## References

* A. E. Brouwer and H. J. Veldman, *Contractibility and NP-completeness*, J. Graph Theory **11**
  (1987), no. 1, 71–79, doi:10.1002/jgt.3190110111.
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, 1979, ISBN 0-7167-1045-5 (problem GT51).
-/

public section

namespace PaperLib.Computability

open PaperLib.SimpleGraph _root_.SimpleGraph Cslib.Complexity Turing.MultiTapeTM
  ComputableInPolyTime

/-! ### 1. Fixed-Pattern Graph Contractibility Languages -/

/-- The fixed-pattern `H`-contractibility problem on encoded graphs: `G` belongs to
`graphContractibility H` when the simple graph `G.induced` on its declared vertices is contractible
to `H`. -/
@[expose] def graphContractibility {W : Type*} (H : _root_.SimpleGraph W) : Set Graph :=
  {G | IsContractibleTo G.induced H}

/-- The `H`-contractibility problem restricted to bipartite graphs. -/
@[expose] def bipartiteGraphContractibility {W : Type*} (H : _root_.SimpleGraph W) : Set Graph :=
  {G | G.induced.IsBipartite ∧ IsContractibleTo G.induced H}

/-- The `H`-contractibility problem restricted to `K_r`-free graphs of extended diameter `d`
(`ediam = d`, avoiding totalized disconnected defaults). -/
@[expose] def cliqueFreeDiamGraphContractibility {W : Type*} (r d : ℕ) (H : _root_.SimpleGraph W) :
    Set Graph :=
  {G | G.induced.CliqueFree r ∧ G.induced.ediam = d ∧ IsContractibleTo G.induced H}

/-- For `d ≠ 0`, `cliqueFreeDiamGraphContractibility r d H` agrees with the `SimpleGraph.diam = d`
formulation (`G.diam = d ↔ G.ediam = d`, avoiding totalized disconnected defaults). -/
theorem mem_cliqueFreeDiamGraphContractibility_iff_diam {W : Type*} {r d : ℕ} (hd : d ≠ 0)
    {H : _root_.SimpleGraph W} {G : Graph} :
    G ∈ cliqueFreeDiamGraphContractibility r d H ↔
      G.induced.CliqueFree r ∧ G.induced.diam = d ∧ IsContractibleTo G.induced H := by
  rw [show G.induced.diam = d ↔ G.induced.ediam = d from ENat.toNat_eq_iff hd]
  rfl

/-- Isomorphic pattern graphs define the exact same `H`-contractibility language. -/
theorem graphContractibility_congr {W₁ W₂ : Type*} {H₁ : _root_.SimpleGraph W₁}
    {H₂ : _root_.SimpleGraph W₂} (e : H₁ ≃g H₂) :
    graphContractibility H₁ = graphContractibility H₂ :=
  Set.ext fun _ ↦ isContractibleTo_congr_right e

/-! ### 2. Polynomial-Time Certificate Verification for `H`-Contractibility -/

private def fiberLabel (k : ℕ) (V : List ℕ) (w : List Bool) (v : ℕ) : ℕ :=
  (List.range k).countP fun c ↦ w.getD (k * V.idxOf v + c) false

private def fiberDepth (k : ℕ) (V : List ℕ) (w : List Bool) (v : ℕ) : ℕ :=
  let m := V.length
  (List.range m).countP fun c ↦ w.getD (k * m + m * V.idxOf v + c) false

private def contractVerifier {k : ℕ} (H : _root_.SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (x : Graph × List Bool) : Bool :=
  let G := x.1
  let V := G.vertices
  let w := x.2
  (V.all fun u ↦ decide (fiberLabel k V w u < k)) &&
  ((List.finRange k).all fun h ↦
    V.any fun r ↦
      decide (fiberLabel k V w r = h.val) && decide (fiberDepth k V w r = 0) &&
      V.all fun r' ↦
        !(decide (fiberLabel k V w r' = h.val) && decide (fiberDepth k V w r' = 0)) ||
          decide (r' = r)) &&
  (V.all fun u ↦
    decide (fiberDepth k V w u = 0) ||
      V.any fun v ↦
        decide (fiberLabel k V w v = fiberLabel k V w u) &&
          G.adjBool u v && decide (fiberDepth k V w v < fiberDepth k V w u)) &&
  ((List.finRange k).all fun h₁ ↦
    (List.finRange k).all fun h₂ ↦
      decide (h₁ = h₂) ||
        (decide (H.Adj h₁ h₂) ==
          V.any fun u ↦ decide (fiberLabel k V w u = h₁.val) &&
            V.any fun v ↦ decide (fiberLabel k V w v = h₂.val) && G.adjBool u v))

private lemma computableInPolyTime_contractVerifier {k : ℕ} (H : _root_.SimpleGraph (Fin k))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (contractVerifier H) (encPair encGraph encBits) encBool := by
  let E0 := encPair encGraph encBits
  let E1 := encPair E0 encNat
  let E2 := encPair E1 encNat
  have hV : ComputableInPolyTime (fun x : Graph × List Bool ↦ x.1.vertices) E0 (encList encNat) :=
    by fun_prop
  have hlbl : ComputableInPolyTime
      (fun p : (Graph × List Bool) × ℕ ↦ fiberLabel k p.1.1.vertices p.1.2 p.2) E1 encUnary :=
    (KColoring.computableInPolyTime_colorOf k).comp
      (g := fun p : (Graph × List Bool) × ℕ ↦ ((p.1.1.vertices, p.1.2), p.2)) (by fun_prop)
  have hdep : ComputableInPolyTime
      (fun p : (Graph × List Bool) × ℕ ↦ fiberDepth k p.1.1.vertices p.1.2 p.2) E1 encUnary := by
    have hrange : ComputableInPolyTime
        (fun p : (Graph × List Bool) × ℕ ↦ List.range p.1.1.vertices.length)
        E1 (encList encUnary) := by fun_prop
    have hm : ComputableInPolyTime
        (fun p : ((Graph × List Bool) × ℕ) × ℕ ↦ p.1.1.1.vertices.length)
        (encPair E1 encUnary) encUnary := by fun_prop
    have hi : ComputableInPolyTime
        (fun p : ((Graph × List Bool) × ℕ) × ℕ ↦ p.1.1.1.vertices.idxOf p.1.2)
        (encPair E1 encUnary) encUnary := by fun_prop
    have hidx : ComputableInPolyTime
        (fun p : ((Graph × List Bool) × ℕ) × ℕ ↦
          k * p.1.1.1.vertices.length +
            p.1.1.1.vertices.length * p.1.1.1.vertices.idxOf p.1.2 + p.2)
        (encPair E1 encUnary) encUnary :=
      (((const k).unary_mul' hm).unary_add' (hm.unary_mul' hi)).unary_add' (snd _ _)
    have hw : ComputableInPolyTime
        (fun p : ((Graph × List Bool) × ℕ) × ℕ ↦ p.1.1.2)
        (encPair E1 encUnary) encBits := by fun_prop
    have hget : ComputableInPolyTime
        (fun p : List Bool × ℕ ↦ p.1.getD p.2 false)
        (encPair encBits encUnary) encBool := by fun_prop
    exact countPWithInput hrange (hget.comp (hw.pair hidx))
  have hp1 : ComputableInPolyTime (fun p : ((Graph × List Bool) × ℕ) × ℕ ↦ p.1) E2 E1 := fst _ _
  have hp2 : ComputableInPolyTime (fun p : ((Graph × List Bool) × ℕ) × ℕ ↦ (p.1.1, p.2)) E2 E1 :=
    (fst _ _).comp (fst _ _) |>.pair (snd _ _)
  have hadj : ComputableInPolyTime
      (fun p : ((Graph × List Bool) × ℕ) × ℕ ↦ p.1.1.1.adjBool p.1.2 p.2) E2 encBool :=
    Graph.computableInPolyTime_adjBool.comp
      (g := fun p : ((Graph × List Bool) × ℕ) × ℕ ↦ ((p.1.1.1, p.1.2), p.2)) (by fun_prop)
  have hc1 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.vertices.all fun u ↦ decide (fiberLabel k x.1.vertices x.2 u < k)) E0 encBool :=
    allWithInput hV (unary_lt' hlbl (const k))
  have hc2 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        (List.finRange k).all fun h ↦
          x.1.vertices.any fun r ↦
            decide (fiberLabel k x.1.vertices x.2 r = h.val) &&
              decide (fiberDepth k x.1.vertices x.2 r = 0) &&
            x.1.vertices.all fun r' ↦
              !(decide (fiberLabel k x.1.vertices x.2 r' = h.val) &&
                decide (fiberDepth k x.1.vertices x.2 r' = 0)) || decide (r' = r)) E0 encBool :=
    allConst _ fun h _ ↦
      anyWithInput hV <|
        bool_and'
          (bool_and' (hlbl.decide_eq' (const h.val)) (hdep.decide_eq' (const 0)))
          (allWithInput (hV.comp (fst _ _)) <|
            bool_or'
              (bool_not.comp <| bool_and'
                ((hlbl.comp hp2).decide_eq' (const h.val))
                ((hdep.comp hp2).decide_eq' (const 0)))
              ((snd _ _).decide_eq' ((snd _ _).comp (fst _ _))))
  have hc3 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.vertices.all fun u ↦
          decide (fiberDepth k x.1.vertices x.2 u = 0) ||
            x.1.vertices.any fun v ↦
              decide (fiberLabel k x.1.vertices x.2 v = fiberLabel k x.1.vertices x.2 u) &&
                x.1.adjBool u v &&
                decide (fiberDepth k x.1.vertices x.2 v < fiberDepth k x.1.vertices x.2 u))
      E0 encBool :=
    allWithInput hV <|
      bool_or' (hdep.decide_eq' (const 0)) <|
        anyWithInput (hV.comp (fst _ _)) <|
          bool_and'
            (bool_and' ((hlbl.comp hp2).decide_eq' (hlbl.comp hp1)) hadj)
            (unary_lt' (hdep.comp hp2) (hdep.comp hp1))
  have hc4 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        (List.finRange k).all fun h₁ ↦
          (List.finRange k).all fun h₂ ↦
            decide (h₁ = h₂) ||
              (decide (H.Adj h₁ h₂) ==
                x.1.vertices.any fun u ↦ decide (fiberLabel k x.1.vertices x.2 u = h₁.val) &&
                  x.1.vertices.any fun v ↦
                    decide (fiberLabel k x.1.vertices x.2 v = h₂.val) && x.1.adjBool u v))
      E0 encBool :=
    allConst _ fun h₁ _ ↦ allConst _ fun h₂ _ ↦
      bool_or' (const (decide (h₁ = h₂))) <|
        (show ComputableInPolyTime (fun b : Bool ↦ decide (H.Adj h₁ h₂) == b) encBool encBool by
          cases decide (H.Adj h₁ h₂)
          · simpa using bool_not
          · simpa using ComputableInPolyTime.id').comp <|
          anyWithInput hV <|
            bool_and' (hlbl.decide_eq' (const h₁.val)) <|
              anyWithInput (hV.comp (fst _ _)) <|
                bool_and' ((hlbl.comp hp2).decide_eq' (const h₂.val)) hadj
  exact ((hc1.bool_and' hc2).bool_and' hc3).bool_and' hc4

private lemma contractVerifier_sound {k : ℕ} {H : _root_.SimpleGraph (Fin k)}
    [DecidableRel H.Adj] {G : Graph} {w : List Bool} (hacc : contractVerifier H (G, w) = true) :
    G ∈ graphContractibility H := by
  set V := G.vertices
  simp only [contractVerifier, Bool.and_eq_true] at hacc
  rcases hacc with ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩
  have hlt : ∀ u ∈ V, fiberLabel k V w u < k := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hc1
  let ψ : {v // v ∈ V} → Fin k := fun u ↦ ⟨fiberLabel k V w u.1, hlt u.1 u.2⟩
  have hroot : ∀ h : Fin k, ∃ r : {v // v ∈ V}, ψ r = h ∧ fiberDepth k V w r.1 = 0 ∧
      ∀ r' : {v // v ∈ V}, ψ r' = h → fiberDepth k V w r'.1 = 0 → r' = r := by
    intro h
    have hh := (List.all_eq_true.mp hc2) h (List.mem_finRange h)
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hh
    obtain ⟨r, hrV, ⟨hrl, hrd⟩, huniq⟩ := hh
    refine ⟨⟨r, hrV⟩, Fin.ext hrl, hrd, fun r' hr'l hr'd ↦ Subtype.ext ?_⟩
    rcases huniq r'.1 r'.2 with h1 | h2
    · exact (h1.elim (fun f ↦ f (congrArg Fin.val hr'l)) (fun f ↦ f hr'd)).elim
    · exact h2
  have hstep : ∀ u : {v // v ∈ V}, fiberDepth k V w u.1 = 0 ∨
      ∃ v : {v // v ∈ V}, ψ v = ψ u ∧ G.induced.Adj u v ∧
        fiberDepth k V w v.1 < fiberDepth k V w u.1 := by
    intro u
    have hu := (List.all_eq_true.mp hc3) u.1 u.2
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      Graph.adjBool_eq_true_iff] at hu
    refine hu.imp_right fun ⟨v, hvV, ⟨hvl, hadj⟩, hvd⟩ ↦
      ⟨⟨v, hvV⟩, Fin.ext hvl, hadj, hvd⟩
  refine (isContractibleTo_iff G.induced H).mpr
    ⟨ψ, (isContractionMap_iff_forall_ne G.induced H ψ).mpr ⟨?_, ?_, ?_⟩⟩
  · intro h
    obtain ⟨r, hr, _, _⟩ := hroot h
    exact ⟨r, hr⟩
  · intro h
    obtain ⟨r, hrh, _, huniq⟩ := hroot h
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨r, hrh⟩⟩⟩
    have hto_r : ∀ (n : ℕ) (u : ↥(ψ ⁻¹' {h})), fiberDepth k V w u.1.1 ≤ n →
        (G.induced.induce (ψ ⁻¹' {h})).Reachable u ⟨r, hrh⟩ := by
      intro n
      induction n with
      | zero =>
        intro u hle
        have hur : u.1 = r := huniq u.1 u.2 (Nat.eq_zero_of_le_zero hle)
        exact (Subtype.ext hur : u = ⟨r, hrh⟩) ▸ .refl _
      | succ n ih =>
        intro u hle
        rcases hstep u.1 with hu0 | ⟨v, hvu, hadj, hvlt⟩
        · have hur : u.1 = r := huniq u.1 u.2 hu0
          exact (Subtype.ext hur : u = ⟨r, hrh⟩) ▸ .refl _
        · have hvh : ψ v = h := hvu.trans u.2
          have hadj' : (G.induced.induce (ψ ⁻¹' {h})).Adj u ⟨v, hvh⟩ := hadj
          exact hadj'.reachable.trans (ih ⟨v, hvh⟩ (Nat.le_of_lt_succ (lt_of_lt_of_le hvlt hle)))
    exact (hto_r _ a le_rfl).trans (hto_r _ b le_rfl).symm
  · intro h₁ h₂ hne
    have hh := (List.all_eq_true.mp ((List.all_eq_true.mp hc4) h₁ (List.mem_finRange h₁)))
      h₂ (List.mem_finRange h₂)
    simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or, beq_iff_eq] at hh
    have hiff : H.Adj h₁ h₂ ↔
        (V.any fun u ↦ decide (fiberLabel k V w u = h₁.val) &&
          V.any fun v ↦ decide (fiberLabel k V w v = h₂.val) && G.adjBool u v) = true := by
      rw [← hh, decide_eq_true_eq]
    rw [hiff]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨u, huV, hul, v, hvV, hvl, hadj⟩
      exact ⟨⟨u, huV⟩, Fin.ext hul, ⟨v, hvV⟩, Fin.ext hvl, hadj⟩
    · rintro ⟨u, hul, v, hvl, hadj⟩
      exact ⟨u.1, u.2, congrArg Fin.val hul, v.1, v.2, congrArg Fin.val hvl, hadj⟩

private lemma isVerifier_contractVerifier {k : ℕ} (H : _root_.SimpleGraph (Fin k))
    [DecidableRel H.Adj] :
    IsVerifier encGraph (Polynomial.C k * Polynomial.X + Polynomial.X ^ 2)
      (contractVerifier H) (graphContractibility H) := by
  classical
  intro G
  set V := G.vertices
  set m := V.length
  set L := (encGraph G).length
  have hmL : m ≤ L := G.length_vertices_le_encGraph
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  refine ⟨fun hG ↦ ?_, fun ⟨w, _, hw⟩ ↦ contractVerifier_sound hw⟩
  obtain ⟨ψ, hψ⟩ := (isContractibleTo_iff G.induced H).mp hG
  have hnonempty : ∀ h : Fin k, Nonempty ↥(ψ ⁻¹' {h}) := fun h ↦ (hψ.connected_preimage h).nonempty
  let root : ∀ h : Fin k, ↥(ψ ⁻¹' {h}) := fun h ↦ Classical.choice (hnonempty h)
  let lbl : ℕ → ℕ := fun u ↦ if hu : u ∈ V then (ψ ⟨u, hu⟩).val else 0
  let dep : ℕ → ℕ := fun u ↦
    if hu : u ∈ V then
      let u' : {v // v ∈ V} := ⟨u, hu⟩
      (G.induced.induce (ψ ⁻¹' {ψ u'})).dist ⟨u', rfl⟩ (root (ψ u'))
    else 0
  have hdep_lt : ∀ u : {v // v ∈ V}, dep u.1 < m := by
    intro u
    have hconn := hψ.connected_preimage (ψ u)
    obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist ⟨u, rfl⟩ (root (ψ u))
    have hlt_sub : p.length < Fintype.card ↥(ψ ⁻¹' {ψ u}) := hp_path.length_lt
    have hle_V : Fintype.card ↥(ψ ⁻¹' {ψ u}) ≤ Fintype.card {v // v ∈ V} :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hle_m : Fintype.card {v // v ∈ V} ≤ m := by
      rw [G.card_vertexSubtype]; exact V.toFinset_card_le
    have hdu : dep u.1 = p.length := by simp only [dep, u.2, ↓reduceDIte, hp_len]
    omega
  let w₁ := unaryBlocks k (k * m) (fun i ↦ lbl (V.getD i 0))
  let w₂ := unaryBlocks m (m * m) (fun i ↦ dep (V.getD i 0))
  let pad := List.replicate (k * L + L ^ 2 - (k * m + m * m)) false
  let w := w₁ ++ w₂ ++ pad
  have htotal : k * m + m * m ≤ k * L + L ^ 2 := by
    rw [sq]
    exact Nat.add_le_add (Nat.mul_le_mul_left k hmL) (Nat.mul_le_mul hmL hmL)
  have hwlen : w.length = k * L + L ^ 2 := by
    simp only [w, w₁, w₂, pad, List.length_append, length_unaryBlocks, List.length_replicate]
    omega
  have hread_lbl : ∀ u : {v // v ∈ V}, fiberLabel k V w u.1 = (ψ u).val := by
    intro u
    have hidx : V.idxOf u.1 < m := List.idxOf_lt_length_iff.mpr u.2
    have hget : V.getD (V.idxOf u.1) 0 = u.1 := by
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
    have hbound : k * (V.idxOf u.1 + 1) ≤ k * m := Nat.mul_le_mul_left k hidx
    have hcongr : fiberLabel k V w u.1 =
        (List.range k).countP (fun c ↦ w₁.getD (k * V.idxOf u.1 + c) false) := by
      refine List.countP_congr fun c hc ↦ ?_
      rw [List.mem_range] at hc
      have hpos : k * V.idxOf u.1 + c < w₁.length := by
        rw [length_unaryBlocks]
        have hlt : k * V.idxOf u.1 + c < k * (V.idxOf u.1 + 1) := by rw [Nat.mul_succ]; omega
        exact lt_of_lt_of_le hlt hbound
      simp only [w, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hpos]
    rw [hcongr, countP_unaryBlocks (f := fun i ↦ lbl (V.getD i 0))
      (by rw [hget]; simp only [lbl, u.2, ↓reduceDIte]; exact (ψ u).2.le) hbound, hget]
    simp [lbl, u.2]
  have hread_dep : ∀ u : {v // v ∈ V}, fiberDepth k V w u.1 = dep u.1 := by
    intro u
    have hidx : V.idxOf u.1 < m := List.idxOf_lt_length_iff.mpr u.2
    have hget : V.getD (V.idxOf u.1) 0 = u.1 := by
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
    have hbound : m * (V.idxOf u.1 + 1) ≤ m * m := Nat.mul_le_mul_left m hidx
    have hcongr : fiberDepth k V w u.1 =
        (List.range m).countP (fun c ↦ w₂.getD (m * V.idxOf u.1 + c) false) := by
      refine List.countP_congr fun c hc ↦ ?_
      rw [List.mem_range] at hc
      have hpos₂ : m * V.idxOf u.1 + c < w₂.length := by
        rw [length_unaryBlocks]
        have hlt : m * V.idxOf u.1 + c < m * (V.idxOf u.1 + 1) := by rw [Nat.mul_succ]; omega
        exact lt_of_lt_of_le hlt hbound
      have hw₁len : w₁.length = k * m := length_unaryBlocks ..
      have hpos₁₂ : k * m + (m * V.idxOf u.1 + c) < (w₁ ++ w₂).length := by
        rw [List.length_append, hw₁len]; omega
      simp only [w, List.getD_eq_getElem?_getD]
      rw [show k * m + m * V.idxOf u.1 + c = k * m + (m * V.idxOf u.1 + c) by omega,
        List.getElem?_append_left hpos₁₂,
        List.getElem?_append_right (by rw [hw₁len]; omega)]
      simp [hw₁len]
    rw [hcongr, countP_unaryBlocks (f := fun i ↦ dep (V.getD i 0))
      (by rw [hget]; exact (hdep_lt u).le) hbound, hget]
  refine ⟨w, hwlen, ?_⟩
  simp only [contractVerifier, Bool.and_eq_true]
  have hdep_eq : ∀ u : {v // v ∈ V},
      dep u.1 = (G.induced.induce (ψ ⁻¹' {ψ u})).dist ⟨u, rfl⟩ (root (ψ u)) :=
    fun u ↦ dite_eq_left u.2
  have hdep_fiber : ∀ {h : Fin k} (u : {v // v ∈ V}) (hu : ψ u = h),
      dep u.1 = (G.induced.induce (ψ ⁻¹' {h})).dist ⟨u, hu⟩ (root h) := by
    intro h u hu
    rw [hdep_eq u]
    subst hu
    rfl
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro u hu
    rw [decide_eq_true_eq, hread_lbl ⟨u, hu⟩]
    exact (ψ ⟨u, hu⟩).2
  · rw [List.all_eq_true]
    intro h _
    rw [List.any_eq_true]
    refine ⟨(root h).1.1, (root h).1.2, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    have hrd : dep (root h).1.1 = 0 := by
      rw [hdep_fiber (root h).1 (root h).2]
      exact dist_self
    refine ⟨⟨by rw [hread_lbl (root h).1, (root h).2],
      by rw [hread_dep (root h).1, hrd]⟩, fun r' hr'V ↦ ?_⟩
    by_cases hcond : ψ ⟨r', hr'V⟩ = h ∧ dep r' = 0
    · right
      rcases hcond with ⟨hr'l, hr'd⟩
      rw [hdep_fiber ⟨r', hr'V⟩ hr'l] at hr'd
      have heq := (hψ.connected_preimage h).dist_eq_zero_iff.mp hr'd
      exact congrArg (fun z : ↥(ψ ⁻¹' {h}) ↦ z.1.1) heq
    · left
      rw [hread_lbl ⟨r', hr'V⟩, hread_dep ⟨r', hr'V⟩]
      by_cases hl' : (ψ ⟨r', hr'V⟩).val = h.val
      · exact Or.inr fun hd' ↦ hcond ⟨Fin.ext hl', hd'⟩
      · exact Or.inl hl'
  · rw [List.all_eq_true]
    intro u huV
    let u' : {v // v ∈ V} := ⟨u, huV⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      Graph.adjBool_eq_true_iff]
    rw [hread_dep u']
    by_cases hd0 : dep u = 0
    · exact Or.inl hd0
    · right
      have hconn := hψ.connected_preimage (ψ u')
      obtain ⟨p, hp_len⟩ := hconn.exists_walk_length_eq_dist ⟨u', rfl⟩ (root (ψ u'))
      have hdu : dep u = p.length := (hdep_eq u').trans hp_len.symm
      have hstep_walk : ∀ {a b : ↥(ψ ⁻¹' {ψ u'})} (q : (G.induced.induce (ψ ⁻¹' {ψ u'})).Walk a b),
          q.length ≠ 0 → ∃ z : ↥(ψ ⁻¹' {ψ u'}), (G.induced.induce (ψ ⁻¹' {ψ u'})).Adj a z ∧
            (G.induced.induce (ψ ⁻¹' {ψ u'})).dist z b < q.length := by
        intro a b q hq
        cases q with
        | nil => exact (hq rfl).elim
        | @cons _ z _ haz q' =>
          exact ⟨z, haz, Nat.lt_succ_of_le (dist_le q')⟩
      obtain ⟨z, huz, hzlt⟩ := hstep_walk p (hdu ▸ hd0)
      refine ⟨z.1.1, z.1.2, ⟨?_, huz⟩, ?_⟩
      · rw [hread_lbl z.1, hread_lbl u', (z.2 : ψ z.1 = ψ u')]
      · rw [hread_dep z.1, hdep_fiber z.1 z.2, hdu]
        exact hzlt
  · rw [List.all_eq_true]
    intro h₁ _
    rw [List.all_eq_true]
    intro h₂ _
    by_cases hne : h₁ = h₂
    · simp [hne]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or, beq_iff_eq]
      have hiff := hψ.adj_iff_of_ne hne
      have hany : (V.any fun u ↦ decide (fiberLabel k V w u = h₁.val) &&
          V.any fun v ↦ decide (fiberLabel k V w v = h₂.val) && G.adjBool u v) = true ↔
          ∃ x ∈ ψ ⁻¹' {h₁}, ∃ y ∈ ψ ⁻¹' {h₂}, G.induced.Adj x y := by
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          Graph.adjBool_eq_true_iff]
        constructor
        · rintro ⟨u, huV, hul, v, hvV, hvl, hadj⟩
          rw [hread_lbl ⟨u, huV⟩] at hul
          rw [hread_lbl ⟨v, hvV⟩] at hvl
          exact ⟨⟨u, huV⟩, Fin.ext hul, ⟨v, hvV⟩, Fin.ext hvl, hadj⟩
        · rintro ⟨u, hul, v, hvl, hadj⟩
          exact ⟨u.1, u.2, by rw [hread_lbl u, hul], v.1, v.2, by rw [hread_lbl v, hvl], hadj⟩
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hiff.trans hany.symm))

/-- For every finite simple graph `H`, the fixed-pattern contractibility problem
`graphContractibility H` belongs to `NP encGraph`. -/
theorem graphContractibility_mem_NP {W : Type*} [Finite W] (H : _root_.SimpleGraph W) :
    graphContractibility H ∈ NP encGraph := by
  classical
  cases nonempty_fintype W
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : _root_.SimpleGraph (Fin (Fintype.card W)) := H.map e.toEmbedding
  have hiso : H ≃g H' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change (H.map e.toEmbedding).Adj (e a) (e b) ↔ H.Adj a b
        rw [map_adj]
        exact ⟨fun ⟨a', b', hab, ha, hb⟩ ↦ e.injective ha ▸ e.injective hb ▸ hab,
          fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩ }
  rw [graphContractibility_congr hiso]
  exact ⟨Polynomial.C (Fintype.card W) * Polynomial.X + Polynomial.X ^ 2,
    contractVerifier H', computableInPolyTime_contractVerifier H',
    isVerifier_contractVerifier H'⟩

/-- For every finite simple graph `H`, bipartite `H`-contractibility belongs to `NP encGraph`. -/
theorem bipartiteGraphContractibility_mem_NP {W : Type*} [Finite W] (H : _root_.SimpleGraph W) :
    bipartiteGraphContractibility H ∈ NP encGraph :=
  inter_mem_NP (KColoring.mem_NP 2) (graphContractibility_mem_NP H)

/-! ### 3. Polynomial-Time Recognition of `CliqueFree 4` and Diameter `2` -/

/-- Executable polynomial-time test for `G.induced.CliqueFree 4`. -/
@[expose] def cliqueFreeFourBool (G : Graph) : Bool :=
  G.vertices.all fun a ↦ G.vertices.all fun b ↦ G.vertices.all fun c ↦ G.vertices.all fun d ↦
    !(G.adjBool a b && G.adjBool a c && G.adjBool a d &&
      G.adjBool b c && G.adjBool b d && G.adjBool c d)

/-- `cliqueFreeFourBool` decides `G.induced.CliqueFree 4`. -/
theorem cliqueFreeFourBool_eq_true_iff (G : Graph) :
    cliqueFreeFourBool G = true ↔ G.induced.CliqueFree 4 := by
  simp only [cliqueFreeFourBool, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Graph.adjBool_eq_false_iff]
  rw [cliqueFree_iff_isEmpty_copy_top_fin, isEmpty_iff]
  constructor
  · intro h f
    let v : Fin 4 → {x // x ∈ G.vertices} := f
    have h4 := h (v 0).1 (v 0).2 (v 1).1 (v 1).2 (v 2).1 (v 2).2 (v 3).1 (v 3).2
    have hadj : ∀ i j : Fin 4, i ≠ j → G.toSimpleGraph.Adj (v i).1 (v j).1 :=
      fun i j hij ↦ f.toHom.map_adj hij
    rcases h4 with ((((h01 | h02) | h03) | h12) | h13) | h23
    · exact h01 (hadj 0 1 (by decide))
    · exact h02 (hadj 0 2 (by decide))
    · exact h03 (hadj 0 3 (by decide))
    · exact h12 (hadj 1 2 (by decide))
    · exact h13 (hadj 1 3 (by decide))
    · exact h23 (hadj 2 3 (by decide))
  · intro hfree a ha b hb c hc d hd
    by_contra! hall
    rcases hall with ⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩
    let f : Fin 4 → {x // x ∈ G.vertices}
      | 0 => ⟨a, ha⟩
      | 1 => ⟨b, hb⟩
      | 2 => ⟨c, hc⟩
      | 3 => ⟨d, hd⟩
    have hrel : ∀ i j : Fin 4, (⊤ : _root_.SimpleGraph (Fin 4)).Adj i j →
        G.induced.Adj (f i) (f j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim |
          simpa [f] using hab | simpa [f] using hab.symm |
          simpa [f] using hac | simpa [f] using hac.symm |
          simpa [f] using had | simpa [f] using had.symm |
          simpa [f] using hbc | simpa [f] using hbc.symm |
          simpa [f] using hbd | simpa [f] using hbd.symm |
          simpa [f] using hcd | simpa [f] using hcd.symm
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact G.induced.irrefl (hij ▸ hrel i j hne)
    exact hfree ⟨⟨f, fun hxy ↦ hrel _ _ hxy⟩, hinj⟩

/-- `cliqueFreeFourBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_cliqueFreeFourBool :
    ComputableInPolyTime cliqueFreeFourBool encGraph encBool := by
  unfold cliqueFreeFourBool
  fun_prop

/-- Recognizing `K_4`-free graphs lies in `P encGraph`. -/
theorem cliqueFreeFour_mem_P : {G : Graph | G.induced.CliqueFree 4} ∈ P encGraph :=
  ⟨cliqueFreeFourBool, computableInPolyTime_cliqueFreeFourBool,
    fun G ↦ (cliqueFreeFourBool_eq_true_iff G).symm⟩

/-- Executable polynomial-time test for `G.induced.ediam = 2` (equivalently `G.induced.diam = 2`):
some two distinct declared vertices are non-adjacent, and every two distinct non-adjacent declared
vertices share a declared common neighbor. -/
@[expose] def diamTwoBool (G : Graph) : Bool :=
  (G.vertices.any fun u ↦ G.vertices.any fun v ↦ decide (u ≠ v) && !G.adjBool u v) &&
  (G.vertices.all fun u ↦ G.vertices.all fun v ↦
    decide (u = v) || G.adjBool u v ||
      G.vertices.any fun w ↦ G.adjBool u w && G.adjBool w v)

/-- `diamTwoBool` decides `G.induced.ediam = 2`. -/
theorem diamTwoBool_eq_true_iff (G : Graph) :
    diamTwoBool G = true ↔ G.induced.ediam = 2 := by
  simp only [diamTwoBool, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Graph.adjBool_eq_false_iff, List.all_eq_true, Bool.or_eq_true,
    Graph.adjBool_eq_true_iff]
  have hle2 : ∀ u v : {x // x ∈ G.vertices},
      G.induced.edist u v ≤ 2 ↔
        u.1 = v.1 ∨ G.toSimpleGraph.Adj u.1 v.1 ∨
          ∃ w ∈ G.vertices, G.toSimpleGraph.Adj u.1 w ∧ G.toSimpleGraph.Adj w v.1 := by
    intro u v
    constructor
    · intro hle
      by_cases heq : u = v
      · exact Or.inl (congrArg Subtype.val heq)
      · by_cases hadj : G.induced.Adj u v
        · exact Or.inr (Or.inl hadj)
        · right; right
          have hne0 : G.induced.edist u v ≠ 0 := G.induced.edist_eq_zero_iff.not.mpr heq
          have hne1 : G.induced.edist u v ≠ 1 := G.induced.edist_eq_one_iff_adj.not.mpr hadj
          have heq2 : G.induced.edist u v = 2 := by
            cases hed : G.induced.edist u v with
            | top =>
              rw [hed] at hle
              exact absurd hle (by decide)
            | coe n =>
              rw [hed] at hle hne0 hne1
              have hn2 : n ≤ 2 := Nat.cast_le.mp hle
              have hn0 : n ≠ 0 := fun hn ↦ hne0 (by subst hn; rfl)
              have hn1 : n ≠ 1 := fun hn ↦ hne1 (by subst hn; rfl)
              have hn : n = 2 := by omega
              subst hn
              rfl
          obtain ⟨_, _, ⟨w, hwu, hvw⟩⟩ := G.induced.edist_eq_two_iff.mp heq2
          exact ⟨w.1, w.2, hwu, hvw.symm⟩
    · rintro (heq | hadj | ⟨w, hw, huw, hwv⟩)
      · rw [Subtype.ext heq, _root_.SimpleGraph.edist_self]; exact zero_le
      · rw [G.induced.edist_eq_one_iff_adj.mpr hadj]; decide
      · have huw' : G.induced.Adj u ⟨w, hw⟩ := huw
        have hwv' : G.induced.Adj ⟨w, hw⟩ v := hwv
        exact G.induced.edist_le (Walk.cons huw' (Walk.cons hwv' Walk.nil))
  constructor
  · rintro ⟨⟨u, hu, v, hv, hne, hnadj⟩, hall⟩
    refine le_antisymm (ediam_le_iff.mpr fun a b ↦ (hle2 a b).mpr ?_) ?_
    · rcases hall a.1 a.2 b.1 b.2 with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rcases hall u hu v hv with (h1 | h2) | ⟨w, hw, huw, hwv⟩
      · exact (hne h1).elim
      · exact (hnadj h2).elim
      · have hed2 : G.induced.edist ⟨u, hu⟩ ⟨v, hv⟩ = 2 :=
          G.induced.edist_eq_two_iff.mpr
            ⟨fun h ↦ hne (congrArg Subtype.val h), hnadj, ⟨⟨w, hw⟩, huw, hwv.symm⟩⟩
        rw [← hed2]
        exact edist_le_ediam
  · intro hed
    have hall : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices,
        (u = v ∨ G.toSimpleGraph.Adj u v) ∨
          ∃ w ∈ G.vertices, G.toSimpleGraph.Adj u w ∧ G.toSimpleGraph.Adj w v := by
      intro u hu v hv
      have hle : G.induced.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ 2 := hed ▸ edist_le_ediam
      rcases (hle2 ⟨u, hu⟩ ⟨v, hv⟩).mp hle with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    have hne0 : G.induced.ediam ≠ 0 := by rw [hed]; decide
    have hnetop : G.induced.ediam ≠ ⊤ := by rw [hed]; decide
    have hnt : Nontrivial {x // x ∈ G.vertices} := nontrivial_of_ediam_ne_zero hne0
    have : Nonempty {x // x ∈ G.vertices} := hnt.to_nonempty
    obtain ⟨u, v, huv⟩ := G.induced.exists_edist_eq_ediam_of_ne_top hnetop
    rw [hed] at huv
    obtain ⟨hne, hnadj, _⟩ := G.induced.edist_eq_two_iff.mp huv
    exact ⟨⟨u.1, u.2, v.1, v.2, Subtype.coe_ne_coe.mpr hne, hnadj⟩, hall⟩

/-- `diamTwoBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_diamTwoBool :
    ComputableInPolyTime diamTwoBool encGraph encBool := by
  unfold diamTwoBool
  fun_prop

/-- Recognizing graphs of diameter `2` lies in `P encGraph`. -/
theorem diamTwo_mem_P : {G : Graph | G.induced.ediam = 2} ∈ P encGraph :=
  ⟨diamTwoBool, computableInPolyTime_diamTwoBool, fun G ↦ (diamTwoBool_eq_true_iff G).symm⟩

/-- For every finite simple graph `H`, `H`-contractibility restricted to `K_4`-free graphs of
diameter `2` belongs to `NP encGraph`. -/
theorem cliqueFreeFourDiamTwoContractibility_mem_NP {W : Type*} [Finite W]
    (H : _root_.SimpleGraph W) :
    cliqueFreeDiamGraphContractibility 4 2 H ∈ NP encGraph :=
  mem_NP_of_guard
    (computableInPolyTime_cliqueFreeFourBool.bool_and' computableInPolyTime_diamTwoBool)
    (graphContractibility_mem_NP H) fun G ↦ by
      change (G.induced.CliqueFree 4 ∧ G.induced.ediam = 2 ∧ IsContractibleTo G.induced H) ↔
        ((cliqueFreeFourBool G && diamTwoBool G) = true ∧ IsContractibleTo G.induced H)
      rw [Bool.and_eq_true, cliqueFreeFourBool_eq_true_iff, diamTwoBool_eq_true_iff, and_assoc]

/-! ### 4. Restricted-Class and Promise-Problem NP-Completeness Transfer -/

/-- A polynomial-time reduction `f : α → Graph` from an `NP`-hard problem `A` that always lands in a
graph class `S ∈ NP encGraph` and preserves contractibility to a finite pattern graph `H` proves
`NP`-completeness of the restricted language `{G ∈ S | IsContractibleTo G.induced H}`. -/
theorem npComplete_restricted_graphContractibility {α W : Type*} [Finite W]
    {encA : α ↪ List Bool} {A : Set α} {S : Set Graph} {H : _root_.SimpleGraph W}
    (hSN : S ∈ NP encGraph) (hA : NPHard encA A) {f : α → Graph}
    (hf : ComputableInPolyTime f encA encGraph) (hS : ∀ a, f a ∈ S)
    (hiff : ∀ a, a ∈ A ↔ IsContractibleTo (f a).induced H) :
    NPComplete encGraph {G | G ∈ S ∧ IsContractibleTo G.induced H} :=
  ⟨inter_mem_NP hSN (graphContractibility_mem_NP H),
   hA.trans ⟨f, hf, fun a ↦ ⟨fun ha ↦ ⟨hS a, (hiff a).mp ha⟩, fun h ↦ (hiff a).mpr h.2⟩⟩⟩

/-- Under the same hypotheses, unrestricted `graphContractibility H` is also `NP`-complete. -/
theorem npComplete_graphContractibility_of_restricted {α W : Type*} [Finite W]
    {encA : α ↪ List Bool} {A : Set α} {H : _root_.SimpleGraph W}
    (hA : NPHard encA A) {f : α → Graph}
    (hf : ComputableInPolyTime f encA encGraph)
    (hiff : ∀ a, a ∈ A ↔ IsContractibleTo (f a).induced H) :
    NPComplete encGraph (graphContractibility H) :=
  ⟨graphContractibility_mem_NP H, hA.trans ⟨f, hf, hiff⟩⟩

/-- For every finite simple graph `H` and any graph class `S`, the promise problem deciding
`H`-contractibility under the promise `G ∈ S` belongs to `PromiseNP encGraph`. -/
theorem restricted_graphContractibility_mem_PromiseNP {W : Type*} [Finite W]
    (S : Set Graph) (H : _root_.SimpleGraph W) :
    (PromiseProblem.ofSet (graphContractibility H)).restrict S ∈ PromiseNP encGraph :=
  ⟨graphContractibility H, graphContractibility_mem_NP H,
    Set.inter_subset_left,
    Set.disjoint_left.mpr fun _ hyes hno ↦ hno.1 hyes⟩

/-- A class-preserving polynomial-time reduction `f : α → Graph` from an `NP`-hard problem `A`
proves promise-problem `NP`-hardness of `H`-contractibility under the promise `G ∈ S`. -/
theorem promiseNPHard_restricted_graphContractibility {α W : Type*} {encA : α ↪ List Bool}
    {A : Set α} {S : Set Graph} {H : _root_.SimpleGraph W}
    (hA : NPHard encA A) {f : α → Graph}
    (hf : ComputableInPolyTime f encA encGraph) (hS : ∀ a, f a ∈ S)
    (hiff : ∀ a, a ∈ A ↔ IsContractibleTo (f a).induced H) :
    PromiseProblem.NPHard encGraph ((PromiseProblem.ofSet (graphContractibility H)).restrict S) :=
  (PromiseProblem.npHard_ofSet_iff.mpr hA).trans
    ⟨f, hf, fun a ha ↦ ⟨(hiff a).mp ha, hS a⟩,
      fun a ha ↦ ⟨fun hc ↦ ha ((hiff a).mpr hc), hS a⟩⟩

private theorem diamTwoBool_cycle4_and_not_cycle3 :
    let c4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩
    let c3 : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩
    c4.induced.CliqueFree 4 ∧ c4.induced.ediam = 2 ∧ ¬ (c3.induced.ediam = 2) := by
  refine ⟨(cliqueFreeFourBool_eq_true_iff _).mp (by decide),
    (diamTwoBool_eq_true_iff _).mp (by decide),
    fun h ↦ Bool.false_ne_true ((by decide : diamTwoBool ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩ =
      false).symm.trans ((diamTwoBool_eq_true_iff _).mpr h))⟩

end PaperLib.Computability
