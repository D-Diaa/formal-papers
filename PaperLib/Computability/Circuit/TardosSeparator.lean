/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.LovaszTheta
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.MatrixPower
import CslibFrontier.Computability.PolyTime.Int.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Circuit.SpectralThetaApprox

/-!
# Monotone Polynomial-Time Separation of Clique and Chromatic Number

Collects the Lovász theta monotonicity and sandwich separation properties for clique versus
colouring, the unconditional `k = 2` base case in `P`, sharpness at `c = k`, and an unconditional
proof of Tardos's (1988) theorem that a monotone polynomial-time computable function separates
`k`-clique from `(k - 1)`-colourable graphs under standard Lean axioms.

The polynomial-time separator evaluates the bounded spectral relaxation `PaperLib.Circuit.phiTheta`
to additive accuracy `1 / (8 (N² + 1))` using integer-grid projected subgradient descent driven by
exact shifted integer matrix-power iteration (`Cslib.IntTable.powerColumn`), then adds Tardos's
edge-count monotonicity bonus `e₂(G) / (2 (N² + 1))` and compares against `k - 1 / 4` using exact
integer arithmetic.

## Main results

* `PaperLib.Circuit.lovaszTheta_compl_embedding_le`: monotonicity of `Gᶜ.lovaszTheta` under induced
  subgraph embeddings.
* `PaperLib.Circuit.lovaszTheta_compl_separates_clique_colorable`: `ω(G) ≤ ϑ(Gᶜ) ≤ χ(G)` in
  clique/colouring form.
* `PaperLib.Circuit.exists_monotone_twoClique_oneColorable_in_P`: unconditional base case `k = 2`
  in `Cslib.Complexity.P Cslib.Complexity.encGraph`.
* `PaperLib.Circuit.not_exists_clique_color_separator_eq`: sharpness showing no separator exists for
  `c = k`.
* `PaperLib.Circuit.tardos_monotone_clique_coloring_in_P`: Tardos (1988) monotone polynomial-time
  clique-colouring separator in `Cslib.Complexity.P Cslib.Complexity.encCliqueInstance`.

## References

* É. Tardos, *The gap between monotone and non-monotone circuit complexity is exponential*,
  Combinatorica **8**(1) (1988), 141–142, `doi:10.1007/BF02122563`.
* M. Grötschel, L. Lovász, and A. Schrijver, *The ellipsoid method and its consequences in
  combinatorial optimization*, Combinatorica **1**(2) (1981), 169–197, `doi:10.1007/BF02579273`.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory **25**(1) (1979),
  1–7, `doi:10.1109/TIT.1979.1055985`.
-/

public section

namespace PaperLib.Circuit

open Cslib Cslib.Complexity Mathlib.Tactic.Matrix Turing.MultiTapeTM
open scoped Matrix

/-! ### 1. Monotonicity and Separation Properties of `ϑ(Gᶜ)` -/

/-- Induced subgraph embeddings preserve the order on `ϑ(Gᶜ)`: if `f : G₁ ↪g G₂`, then
`ϑ(G₁ᶜ) ≤ ϑ(G₂ᶜ)`. -/
theorem lovaszTheta_compl_embedding_le {V W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : G₁ ↪g G₂) :
    G₁ᶜ.lovaszTheta ≤ G₂ᶜ.lovaszTheta := by
  let fc : G₁ᶜ ↪g G₂ᶜ :=
    { toEmbedding := f.toEmbedding
      map_rel_iff' := by
        intro u v
        simp [SimpleGraph.compl_adj, f.injective.ne_iff, f.map_rel_iff] }
  exact SimpleGraph.Embedding.lovaszTheta_le fc

/-- Sandwich separation for `ϑ(Gᶜ)`: every `k`-clique forces `k ≤ ϑ(Gᶜ)`, while every `c`-colouring
forces `ϑ(Gᶜ) ≤ c`. -/
theorem lovaszTheta_compl_separates_clique_colorable {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    ((∃ S : Finset V, G.IsNClique k S) → (k : ℝ) ≤ Gᶜ.lovaszTheta) ∧
    (G.Colorable k → Gᶜ.lovaszTheta ≤ (k : ℝ)) := by
  constructor
  · rintro ⟨S, hS⟩
    have hind : Gᶜ.IsNIndepSet k S := by rwa [SimpleGraph.isNIndepSet_compl]
    have hle : k ≤ Gᶜ.indepNum := by
      rw [← hind.card_eq]
      exact hind.isIndepSet.card_le_indepNum
    exact (Nat.cast_le.mpr hle).trans SimpleGraph.indepNum_le_lovaszTheta
  · intro hcol
    refine SimpleGraph.lovaszTheta_le_of_colorable_compl ?_
    rwa [compl_compl]

/-! ### 2. Unconditional Base Case (`k = 2`) and Sharpness (`c = k`) -/

/-- Unconditional `k = 2` base case: deciding whether a graph contains an edge (a `2`-clique vs.
a `1`-colourable graph) is monotone and lies in `Cslib.Complexity.P Cslib.Complexity.encGraph`. -/
theorem exists_monotone_twoClique_oneColorable_in_P :
    ∃ T : Set Cslib.Complexity.Graph,
      T ∈ Cslib.Complexity.P Cslib.Complexity.encGraph ∧
      (∀ G₁ G₂ : Cslib.Complexity.Graph,
        G₁.vertices = G₂.vertices →
        (∀ u ∈ G₁.vertices, ∀ v ∈ G₁.vertices,
          G₁.toSimpleGraph.Adj u v → G₂.toSimpleGraph.Adj u v) →
        G₁ ∈ T → G₂ ∈ T) ∧
      (∀ G : Cslib.Complexity.Graph, (⟨G, 2⟩ : CliqueInstance) ∈ Clique → G ∈ T) ∧
      (∀ G : Cslib.Complexity.Graph, G.induced.Colorable 1 → G ∉ T) := by
  let hasEdgeBool : Cslib.Complexity.Graph → Bool := fun G ↦
    G.vertices.any fun u ↦ G.vertices.any fun v ↦ G.adjBool u v
  let T : Set Cslib.Complexity.Graph := {G | hasEdgeBool G = true}
  have hmem_iff : ∀ G : Cslib.Complexity.Graph,
      G ∈ T ↔ ∃ u ∈ G.vertices, ∃ v ∈ G.vertices, G.toSimpleGraph.Adj u v := by
    intro G
    simp only [T, Set.mem_ofPred_eq, hasEdgeBool, List.any_eq_true, Graph.adjBool_eq_true_iff]
  have hpoly : ComputableInPolyTime hasEdgeBool encGraph encBool := by
    unfold hasEdgeBool
    fun_prop
  refine ⟨T, ⟨hasEdgeBool, hpoly, fun _ ↦ Iff.rfl⟩, ?_, ?_, ?_⟩
  · intro G₁ G₂ hV hE hG₁
    rw [hmem_iff] at hG₁ ⊢
    obtain ⟨u, hu, v, hv, hadj⟩ := hG₁
    exact ⟨u, hV ▸ hu, v, hV ▸ hv, hE u hu v hv hadj⟩
  · intro G hC
    rw [mem_Clique_iff_mk] at hC
    obtain ⟨S, hSsub, hScliq, hScard⟩ := hC
    have hgt : 1 < S.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
    rw [hmem_iff]
    exact ⟨u, hSsub u hu, v, hSsub v hv, hScliq hu hv huv⟩
  · intro G ⟨χ⟩ hT
    rw [hmem_iff] at hT
    obtain ⟨u, hu, v, hv, hadj⟩ := hT
    have hcol : χ ⟨u, hu⟩ = χ ⟨v, hv⟩ := Subsingleton.elim _ _
    exact χ.valid (Graph.induced_adj.mpr hadj) hcol

/-- Sharpness at `c = k`: for every `k`, no predicate on `SimpleGraph (Fin k)` can simultaneously
accept all graphs containing a `k`-clique and reject all `k`-colourable graphs. -/
theorem not_exists_clique_color_separator_eq (k : ℕ) :
    ¬ ∃ P : SimpleGraph (Fin k) → Prop,
      (∀ G, (∃ S : Finset (Fin k), G.IsNClique k S) → P G) ∧
      (∀ G, G.Colorable k → ¬ P G) := by
  rintro ⟨P, hcliq, hcol⟩
  have hK_cliq : ∃ S : Finset (Fin k), (⊤ : SimpleGraph (Fin k)).IsNClique k S :=
    ⟨Finset.univ, fun _ _ _ _ hne ↦ hne, Finset.card_fin k⟩
  have hK_col : (⊤ : SimpleGraph (Fin k)).Colorable k :=
    ⟨SimpleGraph.Coloring.mk id fun h ↦ h⟩
  exact hcol ⊤ hK_col (hcliq ⊤ hK_cliq)

/-! ### 3. Executable Integer-Table Projected Subgradient Algorithm -/

private def execTruncDiv (z : ℤ) (d : ℕ) : ℤ :=
  if z < 0 then -((z.natAbs / d : ℕ) : ℤ) else ((z.natAbs / d : ℕ) : ℤ)

private def execClampInt (lo hi z : ℤ) : ℤ :=
  if z < lo then lo else if hi < z then hi else z

private def execMod (N : ℕ) : ℕ := N * N + 1

private def execS (N : ℕ) : ℕ := 64 * execMod N

private def execQ (N : ℕ) : ℕ := 64 * N ^ 3 * (execS N) ^ 2

private def execT (N : ℕ) : ℕ := 16 * N ^ 4 * (execS N) ^ 2

private def execP (N : ℕ) : ℕ := 384 * N ^ 4 * (5 * Nat.clog 2 N + 10)

private def execMu (N : ℕ) : ℕ := N * N + 1

private def rayNum (N : ℕ) (B_tab : List (List ℤ)) (v : List ℤ) : ℤ :=
  ListMatrix.dotProduct N v (IntTable.mulVec B_tab v)

private def rayDen (N : ℕ) (v : List ℤ) : ℤ :=
  ListMatrix.dotProduct N v v

private def pickBetterCol (parB : ℕ × List (List ℤ)) (best cand : List ℤ) : List ℤ :=
  if rayNum parB.1 parB.2 best * rayDen parB.1 cand <
      rayNum parB.1 parB.2 cand * rayDen parB.1 best then
    cand
  else
    best

private def powerCols (N : ℕ) (B_tab : List (List ℤ)) (p : ℕ) : List (List ℤ) :=
  (List.range N).map fun r ↦ IntTable.powerColumn B_tab p r

private def bestPowerCol (N : ℕ) (B_tab : List (List ℤ)) (p : ℕ) : List ℤ :=
  let cols := powerCols N B_tab p
  cols.foldl (pickBetterCol (N, B_tab)) (cols.headD [])

private def subgradStep (par : ℕ × List (List ℤ)) (st : List (List ℤ) × ℤ) :
    List (List ℤ) × ℤ :=
  let N := par.1
  let pinTab := par.2
  let A_tab := st.1
  let bestEst := st.2
  let S := execS N
  let Q := execQ N
  let p := execP N
  let shift : ℤ := ((Q * execMu N : ℕ) : ℤ)
  let B_tab := tabulateTable N N fun i j ↦
    rowEntry A_tab i j + if i = j then shift else 0
  let w := bestPowerCol N B_tab p
  let num := rayNum N B_tab w
  let den := (rayDen N w).toNat
  let rRaw := execTruncDiv num den - shift
  let rClamped := execClampInt 0 ((Q * (N * N) : ℕ) : ℤ) rRaw
  let bestEst' := if rClamped < bestEst then rClamped else bestEst
  let bound : ℤ := ((Q * N : ℕ) : ℤ)
  let A_tab' := tabulateTable N N fun i j ↦
    if rowEntry pinTab i j = 1 then
      (Q : ℤ)
    else
      execClampInt (-bound) bound
        (rowEntry A_tab i j - execTruncDiv ((Q : ℤ) * w.getD i 0 * w.getD j 0) (S * den))
  (A_tab', bestEst')

private def pinTable (G : Graph) : List (List ℤ) :=
  let V := G.distinctVertices
  let N := V.length
  tabulateTable N N fun i j ↦
    if decide (i = j) || G.adjBool (V.getD i 0) (V.getD j 0) then 1 else 0

private def initSubgradState (G : Graph) : List (List ℤ) × ℤ :=
  let N := G.distinctVertices.length
  let Q := execQ N
  (tabulateTable N N fun _ _ ↦ (Q : ℤ), ((Q * (N * N) : ℕ) : ℤ))

private def runSubgrad (G : Graph) : List (List ℤ) × ℤ :=
  let N := G.distinctVertices.length
  (subgradStep (N, pinTable G))^[execT N] (initSubgradState G)

private def edgeCount2 (G : Graph) : ℕ :=
  let V := G.distinctVertices
  let N := V.length
  ((List.range N).flatMap fun i ↦
    (List.range N).filter fun j ↦
      decide (i ≠ j) && G.adjBool (V.getD i 0) (V.getD j 0)).length

private def tardosDecider (x : CliqueInstance) : Bool :=
  let G := x.graph
  let k := x.m
  let N := G.distinctVertices.length
  if k = 0 then
    true
  else if N < k then
    false
  else
    let bestEst := (runSubgrad G).2
    let M : ℤ := (execMod N : ℤ)
    let Q : ℤ := (execQ N : ℤ)
    let e2 : ℤ := (edgeCount2 G : ℤ)
    decide ((4 * (k : ℤ) - 1) * Q * M ≤ (4 * M) * bestEst + (2 * Q) * e2)

/-! ### 4. Polynomial-Time Certificates for `tardosDecider` -/

private lemma polytime_congr_fun {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (h : ComputableInPolyTime f encA encB) (heq : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  have : f = g := funext heq
  exact this ▸ h

private lemma execTruncDiv_eq (z : ℤ) (d : ℕ) : execTruncDiv z d = truncDiv z d := rfl

private lemma execClampInt_eq (lo hi z : ℤ) : execClampInt lo hi z = clampInt lo hi z := rfl

private lemma execMod_eq (N : ℕ) : execMod N = tardosMod N := rfl

private lemma execS_eq (N : ℕ) : execS N = subgradParamS N := rfl

private lemma execQ_eq (N : ℕ) : execQ N = subgradParamQ N := rfl

private lemma execT_eq (N : ℕ) : execT N = subgradSteps N := rfl

private lemma execP_eq (N : ℕ) : execP N = powerSteps N := rfl

private lemma execMu_eq (N : ℕ) : execMu N = spectralShift N := rfl

private lemma polytime_execTruncDiv' {α : Type} {encIn : α ↪ List Bool}
    {z : α → ℤ} {d : α → ℕ}
    (hz : ComputableInPolyTime z encIn encIntBin)
    (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun a ↦ execTruncDiv (z a) (d a)) encIn encIntBin := by
  have h1 := ComputableInPolyTime.intBin_signMagnitude'
    (ComputableInPolyTime.intBin_isNeg.comp hz)
    (ComputableInPolyTime.binary_div' (ComputableInPolyTime.intBin_natAbs.comp hz) hd)
  refine polytime_congr_fun h1 fun a ↦ ?_
  simp only [execTruncDiv, Function.comp_apply, decide_eq_true_eq]

private lemma polytime_execClampInt' {α : Type} {encIn : α ↪ List Bool}
    {lo hi z : α → ℤ}
    (hlo : ComputableInPolyTime lo encIn encIntBin)
    (hhi : ComputableInPolyTime hi encIn encIntBin)
    (hz : ComputableInPolyTime z encIn encIntBin) :
    ComputableInPolyTime (fun a ↦ execClampInt (lo a) (hi a) (z a)) encIn encIntBin := by
  have h := (ComputableInPolyTime.intBin_lt' hz hlo).ite' hlo
    ((ComputableInPolyTime.intBin_lt' hhi hz).ite' hhi hz)
  refine polytime_congr_fun h fun a ↦ ?_
  simp only [execClampInt, decide_eq_true_eq]

private lemma polytime_execMod : ComputableInPolyTime execMod encUnary encUnary := by
  have hid : ComputableInPolyTime (fun N : ℕ ↦ N) encUnary encUnary := ComputableInPolyTime.id'
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hid hid)
    (ComputableInPolyTime.const 1)

private lemma polytime_execS : ComputableInPolyTime execS encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64) polytime_execMod

private lemma polytime_execQ : ComputableInPolyTime execQ encUnary encUnary :=
  ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64)
      (ComputableInPolyTime.unary_pow 3))
    ((ComputableInPolyTime.unary_pow 2).comp polytime_execS)

private lemma polytime_execT : ComputableInPolyTime execT encUnary encUnary :=
  ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 16)
      (ComputableInPolyTime.unary_pow 4))
    ((ComputableInPolyTime.unary_pow 2).comp polytime_execS)

private lemma polytime_execP : ComputableInPolyTime execP encUnary encUnary := by
  have hclog : ComputableInPolyTime (fun N : ℕ ↦ Nat.clog 2 N) encUnary encUnary :=
    ComputableInPolyTime.binary_clog_two.comp ComputableInPolyTime.unary_to_binary
  have hlin : ComputableInPolyTime (fun N : ℕ ↦ 5 * Nat.clog 2 N + 10) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) hclog)
      (ComputableInPolyTime.const 10)
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 384)
      (ComputableInPolyTime.unary_pow 4))
    hlin

private lemma polytime_execMu : ComputableInPolyTime execMu encUnary encUnary :=
  polytime_execMod

private lemma polytime_rayNum {α : Type} {encIn : α ↪ List Bool}
    {N : α → ℕ} {B : α → List (List ℤ)} {v : α → List ℤ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hB : ComputableInPolyTime B encIn encIntTable)
    (hv : ComputableInPolyTime v encIn (encList encIntBin)) :
    ComputableInPolyTime (fun a ↦ rayNum (N a) (B a) (v a)) encIn encIntBin :=
  ComputableInPolyTime.listDotProduct.comp
    (hN.prod (hv.prod (IntTable.computableInPolyTime_mulVec hB hv)))

private lemma polytime_rayDen {α : Type} {encIn : α ↪ List Bool}
    {N : α → ℕ} {v : α → List ℤ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hv : ComputableInPolyTime v encIn (encList encIntBin)) :
    ComputableInPolyTime (fun a ↦ rayDen (N a) (v a)) encIn encIntBin :=
  ComputableInPolyTime.listDotProduct.comp (hN.prod (hv.prod hv))

private lemma polytime_pickBetterCol :
    ComputableInPolyTime
      (fun q : ((ℕ × List (List ℤ)) × List ℤ) × List ℤ ↦
        pickBetterCol q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encIntTable) (encList encIntBin)) (encList encIntBin))
      (encList encIntBin) := by
  let encP := encPair encUnary encIntTable
  let encV := encList encIntBin
  let encOuter := encPair encP encV
  have houter := ComputableInPolyTime.fst encOuter encV
  have hcand := ComputableInPolyTime.snd encOuter encV
  have hbest := houter.snd'
  have hN := houter.fst'.fst'
  have hB := houter.fst'.snd'
  have hlhs := ComputableInPolyTime.intBin_mul'
    (polytime_rayNum hN hB hbest) (polytime_rayDen hN hcand)
  have hrhs := ComputableInPolyTime.intBin_mul'
    (polytime_rayNum hN hB hcand) (polytime_rayDen hN hbest)
  have hcond := ComputableInPolyTime.intBin_lt' hlhs hrhs
  refine polytime_congr_fun (hcond.ite' hcand hbest) fun q ↦ ?_
  simp only [pickBetterCol, decide_eq_true_eq]

private lemma polytime_bestPowerCol :
    ComputableInPolyTime (fun q : (ℕ × List (List ℤ)) × ℕ ↦ bestPowerCol q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encIntTable) encUnary) (encList encIntBin) := by
  let encP := encPair encUnary encIntTable
  let encIn := encPair encP encUnary
  have hpar : ComputableInPolyTime (fun q : (ℕ × List (List ℤ)) × ℕ ↦ q.1) encIn encP :=
    ComputableInPolyTime.fst encP encUnary
  have hN : ComputableInPolyTime (fun q : (ℕ × List (List ℤ)) × ℕ ↦ q.1.1) encIn encUnary :=
    hpar.fst'
  have hB : ComputableInPolyTime (fun q : (ℕ × List (List ℤ)) × ℕ ↦ q.1.2) encIn encIntTable :=
    hpar.snd'
  have hp : ComputableInPolyTime (fun q : (ℕ × List (List ℤ)) × ℕ ↦ q.2) encIn encUnary :=
    ComputableInPolyTime.snd encP encUnary
  have hcols : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ)) × ℕ ↦ powerCols q.1.1 q.1.2 q.2) encIn encIntTable := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
    have hq := ComputableInPolyTime.fst encIn encUnary
    have hr := ComputableInPolyTime.snd encIn encUnary
    exact IntTable.computableInPolyTime_powerColumn (hB.comp hq) (hp.comp hq) hr
  have hinit : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ)) × ℕ ↦ (powerCols q.1.1 q.1.2 q.2).headD [])
      encIn (encList encIntBin) :=
    ComputableInPolyTime.listHeadDWithInput hcols (ComputableInPolyTime.const [])
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encA := encList encIntBin) (encB := encList encIntBin) (encL := encIntTable) (encP := encP)
    hpar hcols hinit polytime_pickBetterCol
    (fun q _ acc ↦ acc = [] ∨ acc ∈ powerCols q.1.1 q.1.2 q.2)
    (fun q ↦ by
      cases h : powerCols q.1.1 q.1.2 q.2 with
      | nil => left; simp
      | cons hd tl => right; simp)
    (fun q consumed state val hpref hinv ↦ by
      unfold pickBetterCol
      split_ifs
      · right; exact hpref.subset (by simp)
      · exact hinv)
    (size := fun q ↦ (encIntTable (powerCols q.1.1 q.1.2 q.2)).length +
      (encList encIntBin []).length)
    (hcols.polyBounded_length.add (.const _))
    (fun q _ state _ hinv ↦ by
      rcases hinv with rfl | hmem
      · omega
      · have hle := SizedListEncoding.length_elem_le (encA := encList encIntBin)
          (encL := encIntTable) (powerCols q.1.1 q.1.2 q.2) state hmem
        omega)
  exact hfold.1

private lemma polytime_subgradStep :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦ subgradStep p.1 p.2)
      (encPair (encPair encUnary encIntTable) (encPair encIntTable encIntBin))
      (encPair encIntTable encIntBin) := by
  let encPar := encPair encUnary encIntTable
  let encSt := encPair encIntTable encIntBin
  let encIn := encPair encPar encSt
  have hpar := ComputableInPolyTime.fst encPar encSt
  have hst := ComputableInPolyTime.snd encPar encSt
  have hN := hpar.fst'
  have hpin := hpar.snd'
  have hA := hst.fst'
  have hbest := hst.snd'
  have hS_u := polytime_execS.comp hN
  have hQ_u := polytime_execQ.comp hN
  have hp_u := polytime_execP.comp hN
  have hMu_u := polytime_execMu.comp hN
  have hQ_z : ComputableInPolyTime (fun x : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦
      (execQ x.1.1 : ℤ)) encIn encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp hQ_u
  have hShift_z : ComputableInPolyTime (fun x : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦
      ((execQ x.1.1 * execMu x.1.1 : ℕ) : ℤ)) encIn encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp
      (ComputableInPolyTime.unary_mul' hQ_u hMu_u)
  have hB : ComputableInPolyTime
      (fun x : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦
        tabulateTable x.1.1 x.1.1 fun i j ↦
          rowEntry x.2.1 i j + if i = j then ((execQ x.1.1 * execMu x.1.1 : ℕ) : ℤ) else 0)
      encIn encIntTable := by
    refine computableInPolyTime_tabulateTable hN hN ?_
    let encT1 := encPair encIn encUnary
    have hctx := (ComputableInPolyTime.fst encT1 encUnary).fst'
    have hi := (ComputableInPolyTime.fst encT1 encUnary).snd'
    have hj := ComputableInPolyTime.snd encT1 encUnary
    have hentry := computableInPolyTime_rowEntry (hA.comp hctx) hi hj
    have heq : ComputableInPolyTime
        (fun p : TableIndex ((ℕ × List (List ℤ)) × (List (List ℤ) × ℤ)) ↦
          decide (p.row = p.col)) (encPair encT1 encUnary) encBool :=
      ComputableInPolyTime.unary_beq hi hj |>.of_enc_eq fun p ↦ congrArg encBool (by
        rw [Bool.eq_iff_iff]
        simp [TableIndex.row, TableIndex.rowCtx, TableIndex.col])
    have hdiag := heq.ite' (hShift_z.comp hctx) (ComputableInPolyTime.const (0 : ℤ))
    refine polytime_congr_fun (ComputableInPolyTime.intBin_add' hentry hdiag) fun p ↦ ?_
    simp only [Function.comp_apply, TableIndex.ctx, TableIndex.rowCtx, TableIndex.row,
      TableIndex.col, decide_eq_true_eq]
  have hw : ComputableInPolyTime
      (fun x : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦
        bestPowerCol x.1.1
          (tabulateTable x.1.1 x.1.1 fun i j ↦
            rowEntry x.2.1 i j + if i = j then ((execQ x.1.1 * execMu x.1.1 : ℕ) : ℤ) else 0)
          (execP x.1.1))
      encIn (encList encIntBin) :=
    polytime_bestPowerCol.comp ((hN.prod hB).prod hp_u)
  have hnum := polytime_rayNum hN hB hw
  have hden_z := polytime_rayDen hN hw
  have hden : ComputableInPolyTime
      (fun x : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦
        (rayDen x.1.1 (bestPowerCol x.1.1
          (tabulateTable x.1.1 x.1.1 fun i j ↦
            rowEntry x.2.1 i j + if i = j then ((execQ x.1.1 * execMu x.1.1 : ℕ) : ℤ) else 0)
          (execP x.1.1))).toNat) encIn encNat :=
    ComputableInPolyTime.intBin_toNat.comp hden_z
  have hrRaw := ComputableInPolyTime.intBin_sub' (polytime_execTruncDiv' hnum hden) hShift_z
  have hhi_r : ComputableInPolyTime
      (fun x : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦
        ((execQ x.1.1 * (x.1.1 * x.1.1) : ℕ) : ℤ)) encIn encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp
      (ComputableInPolyTime.unary_mul' hQ_u (ComputableInPolyTime.unary_mul' hN hN))
  have hrClamped := polytime_execClampInt' (ComputableInPolyTime.const (0 : ℤ)) hhi_r hrRaw
  have hbest' := (ComputableInPolyTime.intBin_lt' hrClamped hbest).ite' hrClamped hbest
  have hbound_z : ComputableInPolyTime
      (fun x : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦
        ((execQ x.1.1 * x.1.1 : ℕ) : ℤ)) encIn encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp (ComputableInPolyTime.unary_mul' hQ_u hN)
  have hS_bin : ComputableInPolyTime
      (fun x : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦ execS x.1.1) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hS_u
  have hSden : ComputableInPolyTime
      (fun x : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦
        execS x.1.1 * (rayDen x.1.1 (bestPowerCol x.1.1
          (tabulateTable x.1.1 x.1.1 fun i j ↦
            rowEntry x.2.1 i j + if i = j then ((execQ x.1.1 * execMu x.1.1 : ℕ) : ℤ) else 0)
          (execP x.1.1))).toNat) encIn encNat :=
    ComputableInPolyTime.binary_mul' hS_bin hden
  have hA' : ComputableInPolyTime
      (fun x : (ℕ × List (List ℤ)) × (List (List ℤ) × ℤ) ↦ (subgradStep x.1 x.2).1)
      encIn encIntTable := by
    dsimp only [subgradStep]
    refine computableInPolyTime_tabulateTable hN hN ?_
    let encT1 := encPair encIn encUnary
    have hctx := (ComputableInPolyTime.fst encT1 encUnary).fst'
    have hi := (ComputableInPolyTime.fst encT1 encUnary).snd'
    have hj := ComputableInPolyTime.snd encT1 encUnary
    have hpin_ij := computableInPolyTime_rowEntry (hpin.comp hctx) hi hj
    have his1 : ComputableInPolyTime
        (fun p : TableIndex ((ℕ × List (List ℤ)) × (List (List ℤ) × ℤ)) ↦
          decide (rowEntry p.ctx.1.2 p.row p.col = 1)) (encPair encT1 encUnary) encBool :=
      ComputableInPolyTime.intBin_isZero.comp
        (ComputableInPolyTime.intBin_sub' hpin_ij (ComputableInPolyTime.const (1 : ℤ)))
        |>.of_enc_eq fun p ↦ congrArg encBool (by simp [sub_eq_zero])
    have hA_ij := computableInPolyTime_rowEntry (hA.comp hctx) hi hj
    have hwi := ComputableInPolyTime.listGetDWithInput (hw.comp hctx) hi (0 : ℤ)
    have hwj := ComputableInPolyTime.listGetDWithInput (hw.comp hctx) hj (0 : ℤ)
    have hstep_ij := polytime_execTruncDiv'
      (ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.intBin_mul' (hQ_z.comp hctx) hwi) hwj)
      (hSden.comp hctx)
    have hupd := polytime_execClampInt'
      (ComputableInPolyTime.intBin_neg.comp (hbound_z.comp hctx))
      (hbound_z.comp hctx)
      (ComputableInPolyTime.intBin_sub' hA_ij hstep_ij)
    refine polytime_congr_fun (his1.ite' (hQ_z.comp hctx) hupd) fun p ↦ ?_
    simp only [Function.comp_apply, TableIndex.ctx, TableIndex.rowCtx, TableIndex.row,
      TableIndex.col, decide_eq_true_eq]
  refine polytime_congr_fun (hA'.prod hbest') fun x ↦ ?_
  simp only [subgradStep, decide_eq_true_eq]

private lemma polytime_pinTable :
    ComputableInPolyTime pinTable encGraph encIntTable := by
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hN : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  refine computableInPolyTime_tabulateTable hN hN ?_
  let encT1 := encPair encGraph encUnary
  have hG := (ComputableInPolyTime.fst encT1 encUnary).fst'
  have hi := (ComputableInPolyTime.fst encT1 encUnary).snd'
  have hj := ComputableInPolyTime.snd encT1 encUnary
  have hVi := ComputableInPolyTime.listGetDWithInput (hV.comp hG) hi 0
  have hVj := ComputableInPolyTime.listGetDWithInput (hV.comp hG) hj 0
  have heq : ComputableInPolyTime (fun p : TableIndex Graph ↦ decide (p.row = p.col))
      (encPair encT1 encUnary) encBool :=
    (ComputableInPolyTime.unary_beq hi hj).of_enc_eq fun p ↦ congrArg encBool (by
      rw [Bool.eq_iff_iff]
      simp [TableIndex.row, TableIndex.rowCtx, TableIndex.col])
  have hadj := Graph.computableInPolyTime_adjBool_comp hG hVi hVj
  have hcond := ComputableInPolyTime.bool_or.comp (heq.prod hadj)
  exact hcond.ite' (ComputableInPolyTime.const (1 : ℤ)) (ComputableInPolyTime.const (0 : ℤ))

private lemma polytime_initSubgradState :
    ComputableInPolyTime initSubgradState encGraph (encPair encIntTable encIntBin) := by
  have hN : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hQ_u := polytime_execQ.comp hN
  have hQ_z := ComputableInPolyTime.intBin_natCast_unary.comp hQ_u
  have hA0 : ComputableInPolyTime
      (fun G : Graph ↦
        tabulateTable G.distinctVertices.length G.distinctVertices.length
          fun _ _ ↦ (execQ G.distinctVertices.length : ℤ)) encGraph encIntTable :=
    computableInPolyTime_tabulateTable hN hN
      (hQ_z.comp (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary).fst')
  have hB0 : ComputableInPolyTime
      (fun G : Graph ↦
        ((execQ G.distinctVertices.length *
          (G.distinctVertices.length * G.distinctVertices.length) : ℕ) : ℤ))
      encGraph encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp
      (ComputableInPolyTime.unary_mul' hQ_u (ComputableInPolyTime.unary_mul' hN hN))
  exact hA0.prod hB0

private lemma polytime_runSubgrad :
    ComputableInPolyTime runSubgrad encGraph (encPair encIntTable encIntBin) := by
  have hN : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hpar := hN.prod polytime_pinTable
  have hcount := polytime_execT.comp hN
  let sizeFn : Graph → ℕ := fun G ↦
    let N := G.distinctVertices.length
    let Q := execQ N
    2 * (N * (2 * (N * (2 * (Q * N + 1) + 1)) + 1)) + 1 + (Q * (N * N) + 1)
  have hN_pb : PolyBounded (fun G : Graph ↦ (encGraph G).length)
      (fun G : Graph ↦ G.distinctVertices.length) := hN.polyBounded
  have hQ_pb : PolyBounded (fun G : Graph ↦ (encGraph G).length)
      (fun G : Graph ↦ execQ G.distinctVertices.length) := (polytime_execQ.comp hN).polyBounded
  have hsize : PolyBounded (fun G : Graph ↦ (encGraph G).length) sizeFn := by
    dsimp only [sizeFn]
    have hQN := hQ_pb.mul hN_pb
    have hQNN := hQ_pb.mul (hN_pb.mul hN_pb)
    have hrow := hN_pb.mul (((PolyBounded.const 2).mul (hQN.add (.const 1))).add (.const 1))
    have htab := hN_pb.mul (((PolyBounded.const 2).mul hrow).add (.const 1))
    exact (((PolyBounded.const 2).mul htab).add (.const 1)).add (hQNN.add (.const 1))
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := encGraph) (encState := encPair encIntTable encIntBin)
    (encPar := encPair encUnary encIntTable)
    hpar hcount polytime_initSubgradState polytime_subgradStep
    (fun G _ st ↦
      let N := G.distinctVertices.length
      let Q := execQ N
      IsTableShape N N st.1 ∧
      (∀ row ∈ st.1, ∀ z ∈ row, z.natAbs ≤ Q * N) ∧
      0 ≤ st.2 ∧ st.2 ≤ ((Q * (N * N) : ℕ) : ℤ))
    (fun G ↦ by
      refine ⟨isTableShape_tabulateTable _ _ _, ?_, Int.natCast_nonneg _, le_rfl⟩
      intro row hrow z hz
      dsimp only [initSubgradState] at hrow
      obtain ⟨i, j, hi, _, hij⟩ := exists_rowEntry_eq_of_mem hrow hz
      rw [length_tabulateTable] at hi
      have hNpos : 1 ≤ G.distinctVertices.length := by omega
      have hlen : row.length = G.distinctVertices.length := length_of_mem_tabulateTable hrow
      have hrow_eq : rowEntry (tabulateTable G.distinctVertices.length G.distinctVertices.length
          fun _ _ ↦ (execQ G.distinctVertices.length : ℤ)) i j =
          (execQ G.distinctVertices.length : ℤ) :=
        rowEntry_tabulateTable_of_lt _ hi (by omega)
      rw [← hij, hrow_eq, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ hNpos)
    (fun G _ st _ ⟨_, _, hst0, hsthi⟩ ↦ by
      refine ⟨isTableShape_tabulateTable _ _ _, ?_, ?_, ?_⟩
      · intro row hrow z hz
        dsimp only [subgradStep] at hrow
        obtain ⟨i, j, hi, hj, hij⟩ := exists_rowEntry_eq_of_mem hrow hz
        rw [length_tabulateTable] at hi
        have hlen : row.length = G.distinctVertices.length := length_of_mem_tabulateTable hrow
        have hNpos : 1 ≤ G.distinctVertices.length := by omega
        rw [← hij, rowEntry_tabulateTable_of_lt _ hi (by omega)]
        split_ifs
        · rw [Int.natAbs_natCast]; exact Nat.le_mul_of_pos_right _ hNpos
        · set bnd : ℤ := ((execQ G.distinctVertices.length * G.distinctVertices.length : ℕ) : ℤ)
          have hb : -bnd ≤ bnd := by omega
          have hna : ∀ z : ℤ,
              (execClampInt (-bnd) bnd z).natAbs ≤
                execQ G.distinctVertices.length * G.distinctVertices.length := by
            intro z
            have hcl : -bnd ≤ execClampInt (-bnd) bnd z ∧ execClampInt (-bnd) bnd z ≤ bnd :=
              clampInt_bounds hb z
            omega
          exact hna _
      · simp only [subgradStep]
        set hi : ℤ := ((execQ G.distinctVertices.length *
          (G.distinctVertices.length * G.distinctVertices.length) : ℕ) : ℤ)
        have hb : (0 : ℤ) ≤ hi := Int.natCast_nonneg _
        split_ifs
        · exact (clampInt_bounds hb _).1
        · exact hst0
      · simp only [subgradStep]
        set hi : ℤ := ((execQ G.distinctVertices.length *
          (G.distinctVertices.length * G.distinctVertices.length) : ℕ) : ℤ)
        have hb : (0 : ℤ) ≤ hi := Int.natCast_nonneg _
        split_ifs
        · exact (clampInt_bounds hb _).2
        · exact hsthi)
    hsize
    (fun G _ st _ ⟨hshape, hentry, hst0, hsthi⟩ ↦ by
      dsimp only [sizeFn]
      set N := G.distinctVertices.length
      set Q := execQ N
      have htab_len : (encIntTable st.1).length ≤ N * (2 * (N * (2 * (Q * N + 1) + 1)) + 1) := by
        have hrows : ∀ row ∈ st.1,
            (encList encIntBin row).length ≤ N * (2 * (Q * N + 1) + 1) := by
          intro row hrow
          have h1 := length_encList_le encIntBin row (b := Q * N + 1) fun z hz ↦ by
            rw [length_encIntBin]
            exact Nat.add_le_add_right ((Nat.size_le_self _).trans (hentry row hrow z hz)) 1
          rwa [hshape.2 row hrow] at h1
        have h2 := length_encList_le (encList encIntBin) st.1
          (b := N * (2 * (Q * N + 1) + 1)) hrows
        rwa [hshape.1] at h2
      have hst2_len : (encIntBin st.2).length ≤ Q * (N * N) + 1 := by
        rw [length_encIntBin]
        have hna : st.2.natAbs ≤ Q * (N * N) := by omega
        exact Nat.add_le_add_right ((Nat.size_le_self _).trans hna) 1
      rw [length_encPair]
      omega)
  exact hiter.1

private lemma polytime_edgeCount2 :
    ComputableInPolyTime edgeCount2 encGraph encUnary := by
  have hV := Graph.computableInPolyTime_distinctVertices
  have hN : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hflat : ComputableInPolyTime
      (fun G : Graph ↦
        (List.range G.distinctVertices.length).flatMap fun i ↦
          (List.range G.distinctVertices.length).filter fun j ↦
            decide (i ≠ j) && G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0))
      encGraph (encList encUnary) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN) ?_
    have hG1 := ComputableInPolyTime.fst encGraph encUnary
    have hN1 := hN.comp hG1
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hN1) ?_
    have houter := ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary
    have hG2 := houter.fst'
    have hi := houter.snd'
    have hj := ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary
    have hne : ComputableInPolyTime
        (fun p : (Graph × ℕ) × ℕ ↦ decide (p.1.2 ≠ p.2))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hi hj)).of_enc_eq
        fun p ↦ congrArg encBool (by
          rw [Bool.eq_iff_iff]
          simp [beq_eq_false_iff_ne])
    have hVi := ComputableInPolyTime.listGetDWithInput (hV.comp hG2) hi 0
    have hVj := ComputableInPolyTime.listGetDWithInput (hV.comp hG2) hj 0
    have hadj := Graph.computableInPolyTime_adjBool_comp hG2 hVi hVj
    exact ComputableInPolyTime.bool_and.comp (hne.prod hadj)
  exact (ComputableInPolyTime.length_list encUnary).comp hflat

private lemma polytime_tardosDecider :
    ComputableInPolyTime tardosDecider encCliqueInstance encBool := by
  have hG : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph) encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime ComputableInPolyTime.id'
  have hk : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m) encCliqueInstance encNat :=
    encCliqueInstance_m_polyTime ComputableInPolyTime.id'
  have hN_u : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    ((ComputableInPolyTime.length_list encNat).comp
      Graph.computableInPolyTime_distinctVertices).comp hG
  have hN_bin := ComputableInPolyTime.unary_to_binary.comp hN_u
  have hk0 : ComputableInPolyTime (fun x : CliqueInstance ↦ decide (x.m = 0))
      encCliqueInstance encBool :=
    ComputableInPolyTime.intBin_isZero.comp (ComputableInPolyTime.intBin_natCast.comp hk)
      |>.of_enc_eq fun x ↦ congrArg encBool (by simp)
  have hNltk := ComputableInPolyTime.binary_lt' hN_bin hk
  have hbest : ComputableInPolyTime (fun x : CliqueInstance ↦ (runSubgrad x.graph).2)
      encCliqueInstance encIntBin :=
    (polytime_runSubgrad.comp hG).snd'
  have hM : ComputableInPolyTime
      (fun x : CliqueInstance ↦ (execMod x.graph.distinctVertices.length : ℤ))
      encCliqueInstance encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp (polytime_execMod.comp hN_u)
  have hQ : ComputableInPolyTime
      (fun x : CliqueInstance ↦ (execQ x.graph.distinctVertices.length : ℤ))
      encCliqueInstance encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp (polytime_execQ.comp hN_u)
  have he2 : ComputableInPolyTime (fun x : CliqueInstance ↦ (edgeCount2 x.graph : ℤ))
      encCliqueInstance encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp (polytime_edgeCount2.comp hG)
  have hk_z := ComputableInPolyTime.intBin_natCast.comp hk
  have hlhs := ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_sub'
        (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (4 : ℤ)) hk_z)
        (ComputableInPolyTime.const (1 : ℤ)))
      hQ)
    hM
  have hrhs := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (4 : ℤ)) hM)
      hbest)
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ)) hQ)
      he2)
  have hcmp := ComputableInPolyTime.intBin_le' hlhs hrhs
  have hall := hk0.ite' (ComputableInPolyTime.const true)
    (hNltk.ite' (ComputableInPolyTime.const false) hcmp)
  refine polytime_congr_fun hall fun x ↦ ?_
  simp only [tardosDecider, Function.comp_apply, decide_eq_true_eq]

/-! ### 5. Connecting `runSubgrad` to `phiTheta` and Proving Tardos's Theorem -/

private def finGraph (G : Graph) : SimpleGraph (Fin G.distinctVertices.length) :=
  G.toSimpleGraph.comap fun i ↦ G.distinctVertices.getD i.val 0

private instance instDecidableRelFinGraph (G : Graph) : DecidableRel (finGraph G).Adj :=
  fun i j ↦ decidable_of_iff
    (G.adjBool (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0) = true)
    (G.adjBool_eq_true_iff _ _)

private def finGraphIsoInduced (G : Graph) : finGraph G ≃g G.induced where
  toEquiv := G.vertexEquiv
  map_rel_iff' := by
    intro i j
    simp only [Graph.induced_adj, finGraph, SimpleGraph.comap_adj, Graph.vertexEquiv_apply]

private lemma getD_ofFn_eq {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma map_range_eq_ofFn {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n ↦ f i.val) :=
  List.ext_getElem (by simp) (fun i hi _ ↦ by simp)

private lemma tabulateTable_eq_ofFn {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (g : ℕ → ℕ → ℤ) (hg : ∀ i : Fin N, ∀ j : Fin N, g i.val j.val = M i j) :
    tabulateTable N N g = List.ofFn fun i : Fin N ↦ List.ofFn (M i) := by
  refine eq_of_isTableShape_of_rowEntry_eq (isTableShape_tabulateTable N N g)
    ⟨by simp, fun row hrow ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      simp⟩ fun i hi j hj ↦ ?_
  rw [rowEntry_tabulateTable_of_lt g hi hj, hg ⟨i, hi⟩ ⟨j, hj⟩]
  simp only [rowEntry, getD_ofFn_eq _ _ i hi, getD_ofFn_eq _ _ j hj]

private lemma foldl_pickBetterCol_spec {N : ℕ} {B_tab : List (List ℤ)}
    (cols : List (List ℤ)) (init : List ℤ)
    (hinit_pos : 0 < rayDen N init)
    (hcols_pos : ∀ v ∈ cols, 0 < rayDen N v) :
    let best := cols.foldl (pickBetterCol (N, B_tab)) init
    (best = init ∨ best ∈ cols) ∧
    0 < rayDen N best ∧
    rayNum N B_tab init * rayDen N best ≤ rayNum N B_tab best * rayDen N init ∧
    ∀ v ∈ cols, rayNum N B_tab v * rayDen N best ≤ rayNum N B_tab best * rayDen N v := by
  induction cols generalizing init with
  | nil =>
    exact ⟨Or.inl rfl, hinit_pos, le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons hd tl ih =>
    dsimp only [List.foldl_cons]
    have hhd_pos : 0 < rayDen N hd := hcols_pos hd List.mem_cons_self
    have htl_pos : ∀ v ∈ tl, 0 < rayDen N v := fun v hv ↦ hcols_pos v (List.mem_cons_of_mem hd hv)
    let next := pickBetterCol (N, B_tab) init hd
    have hnext_pos : 0 < rayDen N next := by
      dsimp only [next, pickBetterCol]
      split_ifs <;> assumption
    have hnext_init :
        rayNum N B_tab init * rayDen N next ≤ rayNum N B_tab next * rayDen N init := by
      dsimp only [next, pickBetterCol]
      split_ifs with hlt
      · exact le_of_lt hlt
      · exact le_rfl
    have hnext_hd : rayNum N B_tab hd * rayDen N next ≤ rayNum N B_tab next * rayDen N hd := by
      dsimp only [next, pickBetterCol]
      split_ifs with hlt
      · exact le_rfl
      · exact not_lt.mp hlt
    have hrec := ih next hnext_pos htl_pos
    set res := tl.foldl (pickBetterCol (N, B_tab)) next
    rcases hrec with ⟨hmem, hbest_pos, hge_next, hge_tl⟩
    refine ⟨?_, hbest_pos, ?_, ?_⟩
    · rcases hmem with hEq | hIn
      · rw [hEq]
        dsimp only [next, pickBetterCol]
        split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem hd hIn)
    · have h1 : (rayNum N B_tab init * rayDen N next) * rayDen N res ≤
          (rayNum N B_tab next * rayDen N init) * rayDen N res :=
        mul_le_mul_of_nonneg_right hnext_init hbest_pos.le
      have h2 : (rayNum N B_tab next * rayDen N res) * rayDen N init ≤
          (rayNum N B_tab res * rayDen N next) * rayDen N init :=
        mul_le_mul_of_nonneg_right hge_next hinit_pos.le
      have hmul : rayNum N B_tab init * rayDen N res * rayDen N next ≤
          rayNum N B_tab res * rayDen N init * rayDen N next := by linarith
      exact le_of_mul_le_mul_right hmul hnext_pos
    · intro v hv
      rcases List.mem_cons.mp hv with hv_eq | hv_tl
      · subst hv_eq
        have h1 : (rayNum N B_tab v * rayDen N next) * rayDen N res ≤
            (rayNum N B_tab next * rayDen N v) * rayDen N res :=
          mul_le_mul_of_nonneg_right hnext_hd hbest_pos.le
        have h2 : (rayNum N B_tab next * rayDen N res) * rayDen N v ≤
            (rayNum N B_tab res * rayDen N next) * rayDen N v :=
          mul_le_mul_of_nonneg_right hge_next hhd_pos.le
        have hmul : rayNum N B_tab v * rayDen N res * rayDen N next ≤
            rayNum N B_tab res * rayDen N v * rayDen N next := by linarith
        exact le_of_mul_le_mul_right hmul hnext_pos
      · exact hge_tl v hv_tl

private lemma runSubgrad_approx_phiTheta (G : Graph) (hN : 0 < G.distinctVertices.length) :
    let N := G.distinctVertices.length
    |((runSubgrad G).2 : ℝ) / (subgradParamQ N : ℝ) - phiTheta hN (finGraph G)| ≤
      1 / (8 * (tardosMod N : ℝ)) := by
  set N := G.distinctVertices.length
  set H := finGraph G
  set Q := subgradParamQ N
  set S := subgradParamS N
  set T := subgradSteps N
  let st : ℕ → List (List ℤ) × ℤ := fun t ↦ (subgradStep (N, pinTable G))^[t] (initSubgradState G)
  let Aint : ℕ → Matrix (Fin N) (Fin N) ℤ := fun t ↦
    Matrix.of fun i j ↦ rowEntry (st t).1 i.val j.val
  let bestEst : ℕ → ℤ := fun t ↦ (st t).2
  have hshape : ∀ t, IsTableShape N N (st t).1 := by
    intro t
    induction t with
    | zero => exact isTableShape_tabulateTable N N _
    | succ t _ =>
      rw [show st (t + 1) = subgradStep (N, pinTable G) (st t) from Function.iterate_succ_apply' ..]
      exact isTableShape_tabulateTable N N _
  have hofFn : ∀ t, (st t).1 = List.ofFn fun i : Fin N ↦ List.ofFn (Aint t i) := by
    intro t
    rw [← tabulateTable_rowEntry (hshape t)]
    exact tabulateTable_eq_ofFn (Aint t) (rowEntry (st t).1) fun _ _ ↦ rfl
  have hA0 : Aint 0 = Matrix.of fun _ _ ↦ (Q : ℤ) := by
    ext i j
    simp only [Aint, st, Function.iterate_zero, id_eq, initSubgradState, Matrix.of_apply]
    exact rowEntry_tabulateTable_of_lt _ i.isLt j.isLt
  have hB0 : bestEst 0 = ((Q * (N * N) : ℕ) : ℤ) := rfl
  have hconv := subgradIter_approx_phiTheta hN (H := H) Aint bestEst hA0 hB0 (by
    intro t _ hAt
    let Bint : Matrix (Fin N) (Fin N) ℤ :=
      Aint t + ((Q * spectralShift N : ℕ) : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ)
    let B_tab : List (List ℤ) := tabulateTable N N fun i j ↦
      rowEntry (st t).1 i j + if i = j then ((execQ N * execMu N : ℕ) : ℤ) else 0
    have hB_tab_eq : B_tab = List.ofFn fun i : Fin N ↦ List.ofFn (Bint i) := by
      refine tabulateTable_eq_ofFn Bint _ fun i j ↦ ?_
      simp only [Bint, Aint, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.ext_iff, execQ_eq, execMu_eq]
      split_ifs <;> ring
    have hpow := powerIter_rayleigh_ge hN (subgradParamQ_pos hN) hAt
    let wCol : Fin N → (Fin N → ℤ) := fun r ↦ (Bint ^ powerSteps N) *ᵥ Pi.single r (1 : ℤ)
    have hcol_eq : ∀ r : Fin N,
        IntTable.powerColumn B_tab (execP N) r.val = List.ofFn (wCol r) := by
      intro r
      rw [execP_eq, hB_tab_eq, IntTable.powerColumn_ofFn]
      refine congrArg List.ofFn (funext fun i ↦ ?_)
      simp only [wCol, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
    have hray_vec : ∀ v : Fin N → ℤ,
        rayDen N (List.ofFn v) = dotProduct v v ∧
        rayNum N B_tab (List.ofFn v) = dotProduct v (Bint *ᵥ v) := by
      intro v
      constructor
      · simp only [rayDen, ListMatrix.dotProduct_ofFn, dotProduct]
      · rw [rayNum, hB_tab_eq, IntTable.mulVec_ofFn, ListMatrix.dotProduct_ofFn]
        rfl
    let cols := powerCols N B_tab (execP N)
    have hcols_eq : cols = List.ofFn fun r : Fin N ↦ List.ofFn (wCol r) := by
      dsimp only [cols, powerCols]
      rw [map_range_eq_ofFn]
      exact congrArg List.ofFn (funext hcol_eq)
    have hcols_pos : ∀ v ∈ cols, 0 < rayDen N v := by
      intro v hv
      rw [hcols_eq] at hv
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv
      rw [(hray_vec (wCol r)).1]
      exact hpow.1 r
    have hhead_mem : cols.headD [] ∈ cols := by
      cases h : cols with
      | nil =>
        have hlen : cols.length = N := by simp [cols, powerCols]
        rw [h] at hlen; simp at hlen; omega
      | cons hd tl => simp
    have hfold := foldl_pickBetterCol_spec (N := N) (B_tab := B_tab) cols (cols.headD [])
      (hcols_pos _ hhead_mem) hcols_pos
    have hbest_mem : bestPowerCol N B_tab (execP N) ∈ cols := by
      dsimp only [bestPowerCol]
      rcases hfold.1 with hEq | hIn
      · exact hEq.symm ▸ hhead_mem
      · exact hIn
    rw [hcols_eq] at hbest_mem
    obtain ⟨rBest, hrBest⟩ := List.mem_ofFn.mp hbest_mem
    let w : Fin N → ℤ := wCol rBest
    have hw_eq : bestPowerCol N B_tab (execP N) = List.ofFn w := hrBest.symm
    have hw_pos : 0 < dotProduct w w := hpow.1 rBest
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (subgradParamQ_pos hN)
    have hray_hi : ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) -
        (spectralShift N : ℝ) ≤ lambdaMax hN _ hAt.1 := hpow.2.1 rBest
    have hray_lo : lambdaMax hN _ hAt.1 - 1 / (S : ℝ) ≤
        ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) -
          (spectralShift N : ℝ) := by
      obtain ⟨r0, hr0⟩ := hpow.2.2
      have hmem0 : List.ofFn (wCol r0) ∈ cols := by
        rw [hcols_eq]; exact List.mem_ofFn.mpr ⟨r0, rfl⟩
      have hcmp := hfold.2.2.2 (List.ofFn (wCol r0)) hmem0
      change rayNum N B_tab (List.ofFn (wCol r0)) * rayDen N (bestPowerCol N B_tab (execP N)) ≤
        rayNum N B_tab (bestPowerCol N B_tab (execP N)) * rayDen N (List.ofFn (wCol r0)) at hcmp
      rw [hw_eq, (hray_vec (wCol r0)).1, (hray_vec (wCol r0)).2,
        (hray_vec w).1, (hray_vec w).2] at hcmp
      have hcmp_r :
          ((dotProduct (wCol r0) (Bint *ᵥ wCol r0) : ℤ) : ℝ) * ((dotProduct w w : ℤ) : ℝ) ≤
          ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) * ((dotProduct (wCol r0) (wCol r0) : ℤ) : ℝ) := by
        exact_mod_cast hcmp
      have hd0_pos : (0 : ℝ) < ((dotProduct (wCol r0) (wCol r0) : ℤ) : ℝ) := by
        exact_mod_cast hpow.1 r0
      have hd_pos : (0 : ℝ) < ((dotProduct w w : ℤ) : ℝ) := by exact_mod_cast hw_pos
      have hquot : ((dotProduct (wCol r0) (Bint *ᵥ wCol r0) : ℤ) : ℝ) /
            ((Q : ℝ) * ((dotProduct (wCol r0) (wCol r0) : ℤ) : ℝ)) ≤
          ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos hQpos hd0_pos) (mul_pos hQpos hd_pos)]
        nlinarith
      linarith
    have hprog := subgrad_step_progress hN (Aint t) w hAt hw_pos hray_lo hray_hi
    refine ⟨w, hw_pos, hray_lo, hray_hi, ?_, ?_⟩
    · ext i j
      have hst_next : st (t + 1) = subgradStep (N, pinTable G) (st t) :=
        Function.iterate_succ_apply' ..
      simp only [Aint, hst_next, subgradStep, Matrix.of_apply]
      rw [rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
      have hpin_eq : rowEntry (pinTable G) i.val j.val = 1 ↔ i = j ∨ H.Adj i j := by
        dsimp only [pinTable]
        rw [rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
        by_cases hc : (decide (i.val = j.val) ||
            G.adjBool (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0)) = true
        · simp only [hc, ↓reduceIte, true_iff]
          simp only [Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hc
          simpa only [H, finGraph, SimpleGraph.comap_adj, Fin.ext_iff] using hc
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, zero_ne_one,
            false_iff]
          simp only [Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hc
          simpa only [H, finGraph, SimpleGraph.comap_adj, Fin.ext_iff] using hc
      have hB_eq' : (tabulateTable N N fun a b ↦
          rowEntry (st t).1 a b + if a = b then ((execQ N * execMu N : ℕ) : ℤ) else 0) = B_tab :=
        rfl
      rw [hB_eq', hw_eq, (hray_vec w).1, getD_ofFn_eq w 0 i.val i.isLt,
        getD_ofFn_eq w 0 j.val j.isLt]
      simp only [execQ_eq, execS_eq, execTruncDiv_eq, execClampInt_eq]
      by_cases hpin : i = j ∨ H.Adj i j
      · simp only [hpin, ↓reduceIte, hpin_eq.mpr hpin]
      · have hnot1 : ¬ (rowEntry (pinTable G) i.val j.val = 1) := mt hpin_eq.mp hpin
        simp only [hpin, hnot1, ↓reduceIte]
    · have hst_next : st (t + 1) = subgradStep (N, pinTable G) (st t) :=
        Function.iterate_succ_apply' ..
      dsimp only [bestEst]
      rw [hst_next]
      simp only [subgradStep]
      have hB_eq' : (tabulateTable N N fun a b ↦
          rowEntry (st t).1 a b + if a = b then ((execQ N * execMu N : ℕ) : ℤ) else 0) = B_tab :=
        rfl
      rw [hB_eq', hw_eq, (hray_vec w).1, (hray_vec w).2]
      have hite_min : ∀ {a b c : ℤ}, a = c → (if a < b then a else b) = min b c := by
        intro a b c h
        subst h
        split_ifs with hlt
        · exact (min_eq_right hlt.le).symm
        · exact (min_eq_left (not_lt.mp hlt)).symm
      refine hite_min ?_
      simp only [execQ_eq, execMu_eq, execTruncDiv_eq, execClampInt_eq]
      exact clampInt_eq_self hprog.2.1.1 hprog.2.1.2)
  exact hconv

private lemma edgeCount2_eq_card (G : Graph) :
    edgeCount2 G =
      (Finset.univ.filter fun p : Fin G.distinctVertices.length × Fin G.distinctVertices.length ↦
        (finGraph G).Adj p.1 p.2).card := by
  set V := G.distinctVertices
  set N := V.length
  have hflat_len : ∀ (L : List ℕ),
      (L.flatMap fun i ↦ (List.range N).filter fun j ↦
        decide (i ≠ j) && G.adjBool (V.getD i 0) (V.getD j 0)).length =
      (L.map fun i ↦ ((List.range N).filter fun j ↦
        decide (i ≠ j) && G.adjBool (V.getD i 0) (V.getD j 0)).length).sum := by
    intro L
    simp [List.length_flatMap]
  have hsum_range : ∀ (n : ℕ) (f : ℕ → ℕ),
      ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
    intro n f
    rw [map_range_eq_ofFn, List.sum_ofFn]
  have hinner : ∀ i : Fin N,
      ((List.range N).filter fun j ↦
        decide (i.val ≠ j) && G.adjBool (V.getD i.val 0) (V.getD j 0)).length =
      (Finset.univ.filter fun j : Fin N ↦ (finGraph G).Adj i j).card := by
    intro i
    have h1 : ((List.range N).filter fun j ↦
        decide (i.val ≠ j) && G.adjBool (V.getD i.val 0) (V.getD j 0)).length =
        ((List.range N).map fun j ↦
          if decide (i.val ≠ j) && G.adjBool (V.getD i.val 0) (V.getD j 0) then 1 else 0).sum := by
      have hgen : ∀ (L : List ℕ) (p : ℕ → Bool),
          (L.filter p).length = (L.map fun j ↦ if p j then 1 else 0).sum := by
        intro L p
        induction L with
        | nil => simp
        | cons a t ih => cases hp : p a <;> simp [hp, ih, Nat.add_comm]
      exact hgen _ _
    rw [h1, hsum_range]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (decide (i.val ≠ j.val) && G.adjBool (V.getD i.val 0) (V.getD j.val 0)) = true ↔
        (finGraph G).Adj i j := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, finGraph,
        SimpleGraph.comap_adj]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ h.ne (congrArg (fun t ↦ V.getD t 0) heq), h⟩⟩
    by_cases h : (finGraph G).Adj i j
    · simp only [hiff.mpr h, h, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr (mt hiff.mp h), h, Bool.false_eq_true, ↓reduceIte]
  dsimp only [edgeCount2]
  rw [hflat_len, hsum_range]
  simp_rw [hinner]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_filter]

private lemma edgeCount2_le_sq (G : Graph) :
    edgeCount2 G ≤ G.distinctVertices.length * G.distinctVertices.length := by
  rw [edgeCount2_eq_card]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-! ### 6. Tardos's Theorem (1988) Under Standard Lean Axioms -/

/-- **Tardos's Theorem (1988)** — É. Tardos, *"The gap between monotone and non-monotone circuit
complexity is exponential"*, *Combinatorica* **8**(1) (1988), 141–142 (`doi:10.1007/BF02122563`),
proved unconditionally under standard Lean axioms via integer-grid projected subgradient descent on
`PaperLib.Circuit.phiTheta` with exact shifted integer matrix-power iteration.

There exists a decision problem `T ⊆ CliqueInstance` in `P` (with respect to the canonical binary
encoding `encCliqueInstance`) that is monotone under edge addition on any fixed declared vertex
list, accepts every instance `(G, k)` whose induced graph contains a `k`-clique, and rejects every
instance `(G, k)` (`k ≥ 1`) whose induced graph is `(k - 1)`-colourable. -/
theorem tardos_monotone_clique_coloring_in_P :
    ∃ T : Set Cslib.Complexity.CliqueInstance,
      T ∈ Cslib.Complexity.P Cslib.Complexity.encCliqueInstance ∧
      (∀ G₁ G₂ : Cslib.Complexity.Graph, ∀ k : ℕ,
        G₁.vertices = G₂.vertices →
        (∀ u ∈ G₁.vertices, ∀ v ∈ G₁.vertices,
          G₁.toSimpleGraph.Adj u v → G₂.toSimpleGraph.Adj u v) →
        (⟨G₁, k⟩ : Cslib.Complexity.CliqueInstance) ∈ T →
        (⟨G₂, k⟩ : Cslib.Complexity.CliqueInstance) ∈ T) ∧
      (∀ G : Cslib.Complexity.Graph, ∀ k : ℕ,
        (⟨G, k⟩ : Cslib.Complexity.CliqueInstance) ∈ Cslib.Complexity.Clique →
        (⟨G, k⟩ : Cslib.Complexity.CliqueInstance) ∈ T) ∧
      (∀ G : Cslib.Complexity.Graph, ∀ k : ℕ, 1 ≤ k →
        G.induced.Colorable (k - 1) →
        (⟨G, k⟩ : Cslib.Complexity.CliqueInstance) ∉ T) := by
  let T : Set CliqueInstance := {x | tardosDecider x = true}
  have hmem_iff : ∀ x : CliqueInstance, x ∈ T ↔ tardosDecider x = true := fun _ ↦ Iff.rfl
  refine ⟨T, ⟨tardosDecider, polytime_tardosDecider, fun _ ↦ Iff.rfl⟩, ?_, ?_, ?_⟩
  · -- 1. Monotonicity under edge addition on a fixed declared vertex list.
    intro G₁ G₂ k hV hE hT₁
    rw [hmem_iff] at hT₁ ⊢
    have hdist : G₁.distinctVertices = G₂.distinctVertices := by
      simp only [Graph.distinctVertices, hV]
    have hN_eq : G₁.distinctVertices.length = G₂.distinctVertices.length :=
      congrArg List.length hdist
    by_cases hk0 : k = 0
    · simp [tardosDecider, hk0]
    by_cases hNlt : G₁.distinctVertices.length < k
    · simp [tardosDecider, hk0, hNlt] at hT₁
    have hNpos : 0 < G₁.distinctVertices.length := by omega
    have hN2pos : 0 < G₂.distinctVertices.length := hN_eq ▸ hNpos
    have hN2_nlt : ¬ G₂.distinctVertices.length < k := by omega
    simp only [tardosDecider, hk0, hNlt, hN2_nlt, ↓reduceIte, decide_eq_true_eq] at hT₁ ⊢
    set N := G₁.distinctVertices.length
    -- Transport `finGraph G₂` onto `Fin N` via `hN_eq`.
    let H₁ : SimpleGraph (Fin N) := finGraph G₁
    let H₂ : SimpleGraph (Fin N) := SimpleGraph.comap (Fin.cast hN_eq) (finGraph G₂)
    have hH_le : H₁ ≤ H₂ := by
      intro i j hij
      have hi_mem : G₁.distinctVertices.getD i.val 0 ∈ G₁.vertices := by
        rw [← Graph.vertexEquiv_apply]; exact (G₁.vertexEquiv i).2
      have hj_mem : G₁.distinctVertices.getD j.val 0 ∈ G₁.vertices := by
        rw [← Graph.vertexEquiv_apply]; exact (G₁.vertexEquiv j).2
      have h1 : G₂.toSimpleGraph.Adj (G₁.distinctVertices.getD i.val 0)
          (G₁.distinctVertices.getD j.val 0) := hE _ hi_mem _ hj_mem hij
      simpa only [H₂, SimpleGraph.comap_adj, finGraph, Fin.val_cast, hdist] using h1
    by_cases hEq : H₁ = H₂
    · -- Identical induced adjacency on `distinctVertices` ⇒ identical `pinTable` and `edgeCount2`.
      have hadj_eq : ∀ i j : ℕ, i < N → j < N →
          G₁.adjBool (G₁.distinctVertices.getD i 0) (G₁.distinctVertices.getD j 0) =
          G₂.adjBool (G₂.distinctVertices.getD i 0) (G₂.distinctVertices.getD j 0) := by
        intro i j hi hj
        rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff]
        have h := congrArg (fun H : SimpleGraph (Fin N) ↦ H.Adj ⟨i, hi⟩ ⟨j, hj⟩) hEq
        simp only [H₁, H₂, SimpleGraph.comap_adj, finGraph, Fin.val_cast, hdist] at h
        exact iff_of_eq (by simpa only [hdist] using h)
      have hpin_eq : pinTable G₁ = pinTable G₂ := by
        refine eq_of_isTableShape_of_rowEntry_eq (isTableShape_tabulateTable N N _)
          (hN_eq ▸ isTableShape_tabulateTable _ _ _) fun i hi j hj ↦ ?_
        dsimp only [pinTable]
        rw [rowEntry_tabulateTable_of_lt _ hi hj,
          rowEntry_tabulateTable_of_lt _ (hN_eq ▸ hi) (hN_eq ▸ hj), hadj_eq i j hi hj]
      have hrun_eq : runSubgrad G₁ = runSubgrad G₂ := by
        have hlen : G₁.distinctVertices.length = G₂.distinctVertices.length := hN_eq
        dsimp only [runSubgrad, initSubgradState]
        rw [hlen, hpin_eq]
      have he2_eq : edgeCount2 G₁ = edgeCount2 G₂ := by
        dsimp only [edgeCount2]
        rw [← hN_eq]
        congr 1
        refine List.flatMap_congr fun i hi ↦ ?_
        rw [List.mem_range] at hi
        refine List.filter_congr fun j hj ↦ ?_
        rw [List.mem_range] at hj
        rw [hadj_eq i j hi hj]
      simpa only [hrun_eq, he2_eq, hN_eq] using hT₁
    · -- Strictly more edges: `edgeCount2 G₁ + 1 ≤ edgeCount2 G₂`.
      have hex : ∃ i j : Fin N, H₂.Adj i j ∧ ¬ H₁.Adj i j := by
        by_contra hnone
        push Not at hnone
        apply hEq
        ext i j
        exact ⟨fun h ↦ hH_le h, fun h ↦ hnone i j h⟩
      obtain ⟨i₀, j₀, h2_adj, h1_nadj⟩ := hex
      have hcard_lt : edgeCount2 G₁ < edgeCount2 G₂ := by
        rw [edgeCount2_eq_card G₁, edgeCount2_eq_card G₂]
        let S₁ := Finset.univ.filter fun p : Fin N × Fin N ↦ H₁.Adj p.1 p.2
        let S₂ := Finset.univ.filter fun p : Fin N × Fin N ↦ H₂.Adj p.1 p.2
        have hS₂_card : S₂.card = (Finset.univ.filter fun
            p : Fin G₂.distinctVertices.length × Fin G₂.distinctVertices.length ↦
            (finGraph G₂).Adj p.1 p.2).card := by
          refine Finset.card_bij (fun p _ ↦ (Fin.cast hN_eq p.1, Fin.cast hN_eq p.2)) ?_ ?_ ?_
          · intro p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
          · intro p₁ _ p₂ _ h
            exact Prod.ext (Fin.cast_injective hN_eq (congrArg Prod.fst h))
              (Fin.cast_injective hN_eq (congrArg Prod.snd h))
          · intro q hq
            have hc1 : Fin.cast hN_eq (Fin.cast hN_eq.symm q.1) = q.1 := by ext; simp
            have hc2 : Fin.cast hN_eq (Fin.cast hN_eq.symm q.2) = q.2 := by ext; simp
            refine ⟨(Fin.cast hN_eq.symm q.1, Fin.cast hN_eq.symm q.2), ?_, Prod.ext hc1 hc2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa only [H₂, SimpleGraph.comap_adj, hc1, hc2] using (Finset.mem_filter.mp hq).2
        rw [← hS₂_card]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_le (Finset.mem_filter.mp hp).2⟩
        · exact ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2_adj⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h1_nadj⟩
      have hphi_eq : phiTheta hN2pos (finGraph G₂) = phiTheta hNpos H₂ := by
        refine le_antisymm ?_ ?_
        · refine le_csInf ⟨_, _, allOnes_mem_feasibleMatrixSet hNpos H₂, rfl⟩ ?_
          rintro t ⟨A, hA, rfl⟩
          let e : Fin G₂.distinctVertices.length ≃ Fin N := finCongr hN_eq.symm
          let A' : Matrix (Fin G₂.distinctVertices.length) (Fin G₂.distinctVertices.length) ℝ :=
            A.submatrix e e
          have hA'_mem : A' ∈ feasibleMatrixSet (finGraph G₂) := by
            refine ⟨?_, fun i ↦ hA.2.1 (e i), fun i j hij ↦ hA.2.2.1 (e i) (e j) ?_,
              fun i j ↦ ?_⟩
            · ext i j
              have h := congrFun (congrFun hA.1 (e i)) (e j)
              simpa [A', Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h
            · simpa [H₂, SimpleGraph.comap_adj, e, finCongr] using hij
            · rw [← hN_eq]; exact hA.2.2.2 (e i) (e j)
          refine (phiTheta_le_lambdaMax hN2pos hA'_mem).trans ?_
          refine Finset.sup'_le _ _ fun j _ ↦ ?_
          let u : Fin G₂.distinctVertices.length → ℝ := ⇑(hA'_mem.1.eigenvectorBasis j)
          let v : Fin N → ℝ := fun i ↦ u (e.symm i)
          have hu_norm : dotProduct u u = 1 := by
            have h := hA'_mem.1.eigenvectorBasis.orthonormal.1 j
            have hsq : ‖hA'_mem.1.eigenvectorBasis j‖ ^ 2 = 1 := by rw [h, one_pow]
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
              star_trivial] at hsq
            exact hsq
          have hv_norm : dotProduct v v = 1 := by
            rw [← hu_norm]
            exact Equiv.sum_comp e.symm fun i ↦ u i * u i
          have hquad : dotProduct v (A *ᵥ v) = dotProduct u (A' *ᵥ u) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, A', Matrix.submatrix_apply, v]
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun l _ ↦ by simp
          have heig : hA'_mem.1.eigenvalues j = dotProduct u (A' *ᵥ u) := by
            simpa only [RCLike.re_to_real, star_trivial] using hA'_mem.1.eigenvalues_eq j
          have hray := rayleigh_le_lambdaMax hNpos hA.1 v
          rw [hv_norm, mul_one, hquad, ← heig] at hray
          exact hray
        · refine le_csInf ⟨_, _, allOnes_mem_feasibleMatrixSet hN2pos (finGraph G₂), rfl⟩ ?_
          rintro t ⟨A, hA, rfl⟩
          let e : Fin N ≃ Fin G₂.distinctVertices.length := finCongr hN_eq
          let A' : Matrix (Fin N) (Fin N) ℝ := A.submatrix e e
          have hA'_mem : A' ∈ feasibleMatrixSet H₂ := by
            refine ⟨?_, fun i ↦ hA.2.1 (e i), fun i j hij ↦ hA.2.2.1 (e i) (e j) ?_,
              fun i j ↦ ?_⟩
            · ext i j
              have h := congrFun (congrFun hA.1 (e i)) (e j)
              simpa [A', Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h
            · simpa [H₂, SimpleGraph.comap_adj, e, finCongr] using hij
            · rw [hN_eq]; exact hA.2.2.2 (e i) (e j)
          refine (phiTheta_le_lambdaMax hNpos hA'_mem).trans ?_
          refine Finset.sup'_le _ _ fun j _ ↦ ?_
          let u : Fin N → ℝ := ⇑(hA'_mem.1.eigenvectorBasis j)
          let v : Fin G₂.distinctVertices.length → ℝ := fun i ↦ u (e.symm i)
          have hu_norm : dotProduct u u = 1 := by
            have h := hA'_mem.1.eigenvectorBasis.orthonormal.1 j
            have hsq : ‖hA'_mem.1.eigenvectorBasis j‖ ^ 2 = 1 := by rw [h, one_pow]
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
              star_trivial] at hsq
            exact hsq
          have hv_norm : dotProduct v v = 1 := by
            rw [← hu_norm]
            exact Equiv.sum_comp e.symm fun i ↦ u i * u i
          have hquad : dotProduct v (A *ᵥ v) = dotProduct u (A' *ᵥ u) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, A', Matrix.submatrix_apply, v]
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun l _ ↦ by simp
          have heig : hA'_mem.1.eigenvalues j = dotProduct u (A' *ᵥ u) := by
            simpa only [RCLike.re_to_real, star_trivial] using hA'_mem.1.eigenvalues_eq j
          have hray := rayleigh_le_lambdaMax hN2pos hA.1 v
          rw [hv_norm, mul_one, hquad, ← heig] at hray
          exact hray
      have happrox1 := abs_le.mp (runSubgrad_approx_phiTheta G₁ hNpos)
      have happrox2 := abs_le.mp (runSubgrad_approx_phiTheta G₂ hN2pos)
      have hphi_le : phiTheta hNpos H₁ ≤ phiTheta hNpos H₂ := phiTheta_mono hNpos hH_le
      rw [hphi_eq] at happrox2
      have hMpos : (0 : ℝ) < (tardosMod N : ℝ) := Nat.cast_pos.mpr (tardosMod_pos N)
      have hQpos : (0 : ℝ) < (subgradParamQ N : ℝ) := Nat.cast_pos.mpr (subgradParamQ_pos hNpos)
      have he2_step : (edgeCount2 G₁ : ℝ) + 1 ≤ (edgeCount2 G₂ : ℝ) := by exact_mod_cast hcard_lt
      have hN_cast : G₂.distinctVertices.length = N := hN_eq.symm
      rw [hN_cast] at happrox2 ⊢
      have hdiff : ((runSubgrad G₁).2 : ℝ) / (subgradParamQ N : ℝ) +
            (edgeCount2 G₁ : ℝ) / (2 * (tardosMod N : ℝ)) ≤
          ((runSubgrad G₂).2 : ℝ) / (subgradParamQ N : ℝ) +
            (edgeCount2 G₂ : ℝ) / (2 * (tardosMod N : ℝ)) := by
        have hstep_div : (1 : ℝ) / (2 * (tardosMod N : ℝ)) = 4 * (1 / (8 * (tardosMod N : ℝ))) := by
          field_simp [hMpos.ne']; ring
        have hdiv_le : (edgeCount2 G₁ : ℝ) / (2 * (tardosMod N : ℝ)) +
            1 / (2 * (tardosMod N : ℝ)) ≤ (edgeCount2 G₂ : ℝ) / (2 * (tardosMod N : ℝ)) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right he2_step (by positivity)
        have h18_pos : (0 : ℝ) < 1 / (8 * (tardosMod N : ℝ)) := by positivity
        linarith
      have hmul_pos : (0 : ℝ) < 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdiff hmul_pos.le
      have hL : 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) *
          (((runSubgrad G₁).2 : ℝ) / (subgradParamQ N : ℝ) +
            (edgeCount2 G₁ : ℝ) / (2 * (tardosMod N : ℝ))) =
          4 * (tardosMod N : ℝ) * ((runSubgrad G₁).2 : ℝ) +
            2 * (subgradParamQ N : ℝ) * (edgeCount2 G₁ : ℝ) := by
        field_simp [hQpos.ne', hMpos.ne']; ring
      have hR : 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) *
          (((runSubgrad G₂).2 : ℝ) / (subgradParamQ N : ℝ) +
            (edgeCount2 G₂ : ℝ) / (2 * (tardosMod N : ℝ))) =
          4 * (tardosMod N : ℝ) * ((runSubgrad G₂).2 : ℝ) +
            2 * (subgradParamQ N : ℝ) * (edgeCount2 G₂ : ℝ) := by
        field_simp [hQpos.ne', hMpos.ne']; ring
      rw [hL, hR] at hmul
      have hT1_r : (4 * (k : ℝ) - 1) * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) ≤
          4 * (tardosMod N : ℝ) * ((runSubgrad G₁).2 : ℝ) +
            2 * (subgradParamQ N : ℝ) * (edgeCount2 G₁ : ℝ) := by
        have h := hT₁
        have hcast : ((4 * (k : ℤ) - 1) * (execQ N : ℤ) * (execMod N : ℤ) : ℤ) ≤
            (4 * (execMod N : ℤ)) * (runSubgrad G₁).2 + (2 * (execQ N : ℤ)) * (edgeCount2 G₁ : ℤ) :=
          h
        have hreal : (((4 * (k : ℤ) - 1) * (execQ N : ℤ) * (execMod N : ℤ) : ℤ) : ℝ) ≤
            (((4 * (execMod N : ℤ)) * (runSubgrad G₁).2 +
              (2 * (execQ N : ℤ)) * (edgeCount2 G₁ : ℤ) : ℤ) : ℝ) := by exact_mod_cast hcast
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
          Int.cast_one, execQ_eq, execMod_eq] using hreal
      have hT2_r : (4 * (k : ℝ) - 1) * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) ≤
          4 * (tardosMod N : ℝ) * ((runSubgrad G₂).2 : ℝ) +
            2 * (subgradParamQ N : ℝ) * (edgeCount2 G₂ : ℝ) := le_trans hT1_r hmul
      have hT2_z : (((4 * (k : ℤ) - 1) * (execQ N : ℤ) * (execMod N : ℤ) : ℤ) : ℝ) ≤
          (((4 * (execMod N : ℤ)) * (runSubgrad G₂).2 +
            (2 * (execQ N : ℤ)) * (edgeCount2 G₂ : ℤ) : ℤ) : ℝ) := by
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
          Int.cast_one, execQ_eq, execMod_eq] using hT2_r
      exact_mod_cast hT2_z
  · -- 2. Completeness: every `(G, k) ∈ Clique` is accepted.
    intro G k hC
    rw [hmem_iff]
    by_cases hk0 : k = 0
    · simp [tardosDecider, hk0]
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hk_le_N : k ≤ G.distinctVertices.length := by
      rw [Graph.length_distinctVertices]
      exact Graph.le_card_of_mem_Clique hC
    have hNpos : 0 < G.distinctVertices.length := lt_of_lt_of_le hk1 hk_le_N
    have hN_nlt : ¬ G.distinctVertices.length < k := by omega
    simp only [tardosDecider, hk0, hN_nlt, ↓reduceIte, decide_eq_true_eq]
    set N := G.distinctVertices.length
    obtain ⟨S, hS⟩ := hC
    let S' : Finset (Fin N) := S.map (finGraphIsoInduced G).symm.toEquiv.toEmbedding
    have hS'_cliq : (finGraph G).IsNClique k S' := by
      refine ⟨?_, by simp [S', hS.card_eq]⟩
      intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
      have hab : a ≠ b := fun h ↦ huv (congrArg _ h)
      exact (finGraphIsoInduced G).symm.map_rel_iff.mpr (hS.1 ha hb hab)
    have hphi_ge : (k : ℝ) ≤ phiTheta hNpos (finGraph G) :=
      le_phiTheta_of_isNClique hNpos hk1 hS'_cliq
    have happrox := (abs_le.mp (runSubgrad_approx_phiTheta G hNpos)).1
    have hMpos : (0 : ℝ) < (tardosMod N : ℝ) := Nat.cast_pos.mpr (tardosMod_pos N)
    have hQpos : (0 : ℝ) < (subgradParamQ N : ℝ) := Nat.cast_pos.mpr (subgradParamQ_pos hNpos)
    have hMge2 : (2 : ℝ) ≤ (tardosMod N : ℝ) := by
      have : 2 ≤ tardosMod N := by
        have : 1 ≤ N * N := Nat.mul_pos hNpos hNpos
        change 2 ≤ N * N + 1; omega
      exact_mod_cast this
    have h18_le : 1 / (8 * (tardosMod N : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have he2_nn : (0 : ℝ) ≤ (edgeCount2 G : ℝ) / (2 * (tardosMod N : ℝ)) := by positivity
    have hval : (k : ℝ) - 1 / 4 ≤
        ((runSubgrad G).2 : ℝ) / (subgradParamQ N : ℝ) +
          (edgeCount2 G : ℝ) / (2 * (tardosMod N : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hval
      (by positivity : (0 : ℝ) ≤ 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ))
    have hL : 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) * ((k : ℝ) - 1 / 4) =
        (4 * (k : ℝ) - 1) * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) := by ring
    have hR : 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) *
        (((runSubgrad G).2 : ℝ) / (subgradParamQ N : ℝ) +
          (edgeCount2 G : ℝ) / (2 * (tardosMod N : ℝ))) =
        4 * (tardosMod N : ℝ) * ((runSubgrad G).2 : ℝ) +
          2 * (subgradParamQ N : ℝ) * (edgeCount2 G : ℝ) := by
      field_simp [hQpos.ne', hMpos.ne']; ring
    rw [hL, hR] at hmul
    have hreal : (((4 * (k : ℤ) - 1) * (execQ N : ℤ) * (execMod N : ℤ) : ℤ) : ℝ) ≤
        (((4 * (execMod N : ℤ)) * (runSubgrad G).2 +
          (2 * (execQ N : ℤ)) * (edgeCount2 G : ℤ) : ℤ) : ℝ) := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_one, execQ_eq, execMod_eq] using hmul
    exact_mod_cast hreal
  · -- 3. Soundness: every `(k - 1)`-colourable graph (`k ≥ 1`) is rejected.
    intro G k hk1 hcol hT
    rw [hmem_iff] at hT
    have hk0 : k ≠ 0 := by omega
    by_cases hNlt : G.distinctVertices.length < k
    · simp [tardosDecider, hk0, hNlt] at hT
    have hNpos : 0 < G.distinctVertices.length := by omega
    simp only [tardosDecider, hk0, hNlt, ↓reduceIte, decide_eq_true_eq] at hT
    set N := G.distinctVertices.length
    obtain ⟨χ⟩ := hcol
    let χ' : (finGraph G).Coloring (Fin (k - 1)) :=
      SimpleGraph.Coloring.mk (fun i ↦ χ (finGraphIsoInduced G i)) fun h ↦
        χ.valid ((finGraphIsoInduced G).map_rel_iff.mpr h)
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      exact Fin.elim0 (χ' ⟨0, hNpos⟩)
    have hc1 : 1 ≤ k - 1 := by omega
    have hcN : k - 1 ≤ N := by omega
    have hphi_le : phiTheta hNpos (finGraph G) ≤ ((k - 1 : ℕ) : ℝ) :=
      phiTheta_le_of_colorable hNpos hc1 hcN ⟨χ'⟩
    have happrox := (abs_le.mp (runSubgrad_approx_phiTheta G hNpos)).2
    have hMpos : (0 : ℝ) < (tardosMod N : ℝ) := Nat.cast_pos.mpr (tardosMod_pos N)
    have hQpos : (0 : ℝ) < (subgradParamQ N : ℝ) := Nat.cast_pos.mpr (subgradParamQ_pos hNpos)
    have he2_le : (edgeCount2 G : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h : (edgeCount2 G : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast edgeCount2_le_sq G
      linarith [sq (N : ℝ)]
    have hM_eq : (tardosMod N : ℝ) = (N : ℝ) ^ 2 + 1 := by
      change ((N * N + 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 + 1
      push_cast; ring
    have hgap_lt : 1 / (8 * (tardosMod N : ℝ)) + (edgeCount2 G : ℝ) / (2 * (tardosMod N : ℝ)) <
        3 / 4 := by
      have h1 : 1 / (8 * (tardosMod N : ℝ)) + (edgeCount2 G : ℝ) / (2 * (tardosMod N : ℝ)) =
          (1 + 4 * (edgeCount2 G : ℝ)) / (8 * (tardosMod N : ℝ)) := by
        field_simp [hMpos.ne']; ring
      rw [h1, div_lt_iff₀ (by positivity)]
      nlinarith [sq_nonneg (N : ℝ)]
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    have hval_lt : ((runSubgrad G).2 : ℝ) / (subgradParamQ N : ℝ) +
          (edgeCount2 G : ℝ) / (2 * (tardosMod N : ℝ)) < (k : ℝ) - 1 / 4 := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hval_lt
      (by positivity : (0 : ℝ) < 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ))
    have hL : 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) *
        (((runSubgrad G).2 : ℝ) / (subgradParamQ N : ℝ) +
          (edgeCount2 G : ℝ) / (2 * (tardosMod N : ℝ))) =
        4 * (tardosMod N : ℝ) * ((runSubgrad G).2 : ℝ) +
          2 * (subgradParamQ N : ℝ) * (edgeCount2 G : ℝ) := by
      field_simp [hQpos.ne', hMpos.ne']; ring
    have hR : 4 * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) * ((k : ℝ) - 1 / 4) =
        (4 * (k : ℝ) - 1) * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) := by ring
    rw [hL, hR] at hmul
    have hT_r : (4 * (k : ℝ) - 1) * (subgradParamQ N : ℝ) * (tardosMod N : ℝ) ≤
        4 * (tardosMod N : ℝ) * ((runSubgrad G).2 : ℝ) +
          2 * (subgradParamQ N : ℝ) * (edgeCount2 G : ℝ) := by
      have hreal : (((4 * (k : ℤ) - 1) * (execQ N : ℤ) * (execMod N : ℤ) : ℤ) : ℝ) ≤
          (((4 * (execMod N : ℤ)) * (runSubgrad G).2 +
            (2 * (execQ N : ℤ)) * (edgeCount2 G : ℤ) : ℤ) : ℝ) := by exact_mod_cast hT
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_one, execQ_eq, execMod_eq] using hreal
    linarith

end PaperLib.Circuit
