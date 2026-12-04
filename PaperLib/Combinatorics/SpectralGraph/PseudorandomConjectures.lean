/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SpectralGraph.PseudorandomGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Hamiltonicity and Spanning-Tree Conjectures for Pseudorandom Graphs

This module formulates two canonical open conjectures on spanning substructures of pseudorandom
`(n, d, λ)`-graphs (`PaperLib.SimpleGraph.IsNDLambdaGraph`) under standard Lean axioms, together
with their universe-polymorphic characterizations, distance-power Hamiltonicity consequence, and
the unconditional `Δ ≤ 1` base case:

1. **Krivelevich–Sudakov Hamiltonicity Conjecture**
   (`PaperLib.SimpleGraph.KrivelevichSudakovConjecture`): existence of an absolute constant `C > 0`
   such that every `(n, d, λ)`-graph `G` with `C ≤ d / λ` is Hamiltonian, together with its
   universe-polymorphic equivalence and the implied Hamiltonicity of all positive distance powers
   `G.graphPower k` (`1 ≤ k`).
2. **Bounded-Degree Spanning Trees in Squares of Pseudorandom Graphs**
   (`PaperLib.SimpleGraph.PseudorandomSquareSpanningTreeConjecture`): for every maximum-degree
   bound `Δ : ℕ`, existence of `C > 0` such that for every `(n, d, λ)`-graph `G` with `C < d / λ`
   and every `n`-vertex tree `T` of maximum degree at most `Δ`, the graph square `G.graphPower 2`
   contains a copy of `T`, together with its universe-polymorphic equivalence and the unconditional
   base case `Δ ≤ 1` realized with `C = 2`.

## Main declarations

- **Krivelevich–Sudakov Hamiltonicity conjecture**:
  `PaperLib.SimpleGraph.KrivelevichSudakovConjecture`,
  `PaperLib.SimpleGraph.krivelevichSudakovConjecture_iff`,
  `PaperLib.SimpleGraph.krivelevichSudakovConjecture_iff_forall_fintype`,
  `PaperLib.SimpleGraph.KrivelevichSudakovConjecture.exists_isHamiltonian_graphPower`.
- **Bounded-degree spanning trees in squares**:
  `PaperLib.SimpleGraph.PseudorandomSquareSpanningTreeConjecture`,
  `PaperLib.SimpleGraph.pseudorandomSquareSpanningTreeConjecture_iff`,
  `PaperLib.SimpleGraph.pseudorandomSquareSpanningTreeConjecture_iff_forall_fintype`,
  `PaperLib.SimpleGraph.not_isTree_of_forall_degree_le_one`,
  `PaperLib.SimpleGraph.isContained_graphPower_two_of_le_one`,
  `PaperLib.SimpleGraph.exists_isContained_graphPower_two_of_le_one`.

## References

- M. Krivelevich and B. Sudakov, *Sparse pseudo-random graphs are Hamiltonian*,
  Journal of Graph Theory **42** (2003), 17–33, Conjecture 1.1.
- M. Krivelevich and B. Sudakov, *Pseudo-random graphs*, in *More Sets, Graphs and Numbers*,
  Bolyai Soc. Math. Stud. **15**, Springer (2006), 199–262.
- M. Krivelevich, *Crowns in pseudo-random graphs and Hamilton cycles in their squares*,
  arXiv:2305.08442 (2023).
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Private Transport Helpers -/

section PrivateHelpers

private lemma degree_congr {V : Type*} {G : SimpleGraph V} (v : V)
    (f₁ f₂ : Fintype (G.neighborSet v)) :
    @degree V G v f₁ = @degree V G v f₂ := by
  rw [Subsingleton.elim f₁ f₂]

private def isoComapEquiv {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) :
    G.comap e ≃g G where
  toEquiv := e
  map_rel_iff' := Iff.rfl

private lemma isHamiltonian_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (hG : G.IsHamiltonian) : H.IsHamiltonian := by
  intro hcard
  have hcard' : Fintype.card V ≠ 1 := by rwa [Fintype.card_congr iso.toEquiv]
  obtain ⟨a, p, hp⟩ := hG hcard'
  exact ⟨iso a, p.map iso.toHom, hp.map iso.bijective⟩

end PrivateHelpers

/-! ### 2. Krivelevich–Sudakov Hamiltonicity Conjecture -/

section KrivelevichSudakov

/-- **Krivelevich–Sudakov Hamiltonicity Conjecture** (Krivelevich and Sudakov, *J. Graph Theory*
42 (2003), 17–33, Conjecture 1.1): there exists an absolute constant `C > 0` such that every
`(n, d, λ)`-graph `G` with `C ≤ d / λ` is Hamiltonian. -/
@[expose] def KrivelevichSudakovConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (lam : ℝ) (G : SimpleGraph (Fin n)),
    IsNDLambdaGraph G n d lam → C ≤ (d : ℝ) / lam → G.IsHamiltonian

/-- Explicit expansion of `PaperLib.SimpleGraph.KrivelevichSudakovConjecture`. -/
theorem krivelevichSudakovConjecture_iff :
    KrivelevichSudakovConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (lam : ℝ) (G : SimpleGraph (Fin n)),
        IsNDLambdaGraph G n d lam → C ≤ (d : ℝ) / lam → G.IsHamiltonian :=
  Iff.rfl

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.KrivelevichSudakovConjecture`
over arbitrary finite vertex types. -/
theorem krivelevichSudakovConjecture_iff_forall_fintype.{u} :
    KrivelevichSudakovConjecture ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ (V : Type u) [Fintype V] [DecidableEq V] (n d : ℕ) (lam : ℝ) (G : SimpleGraph V),
          IsNDLambdaGraph G n d lam → C ≤ (d : ℝ) / lam → G.IsHamiltonian := by
  constructor
  · rintro ⟨C, hC, hKS⟩
    refine ⟨C, hC, fun V _ _ n d lam G hG hratio ↦ ?_⟩
    classical
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hG.card_eq).symm
    let iso : G.comap e ≃g G := isoComapEquiv G e
    have hG' : IsNDLambdaGraph (G.comap e) n d lam := (Iso.isNDLambdaGraph_iff iso).mpr hG
    exact isHamiltonian_of_iso iso (hKS n d lam (G.comap e) hG' hratio)
  · rintro ⟨C, hC, hKS⟩
    refine ⟨C, hC, fun n d lam G hG hratio ↦ ?_⟩
    classical
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let iso : G.comap e ≃g G := isoComapEquiv G e
    have hG' : IsNDLambdaGraph (G.comap e) n d lam := (Iso.isNDLambdaGraph_iff iso).mpr hG
    exact isHamiltonian_of_iso iso (hKS (ULift.{u} (Fin n)) n d lam (G.comap e) hG' hratio)

/-- Assuming `PaperLib.SimpleGraph.KrivelevichSudakovConjecture`, there exists an absolute constant
`C > 0` such that for every `k ≥ 1` and every `(n, d, λ)`-graph `G` with `C ≤ d / λ`, the `k`-th
distance power `G.graphPower k` is Hamiltonian. -/
theorem KrivelevichSudakovConjecture.exists_isHamiltonian_graphPower.{u}
    (h : KrivelevichSudakovConjecture) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (n d k : ℕ) (lam : ℝ) (G : SimpleGraph V),
        1 ≤ k → IsNDLambdaGraph G n d lam → C ≤ (d : ℝ) / lam →
          (G.graphPower k).IsHamiltonian := by
  obtain ⟨C, hC, hKS⟩ := krivelevichSudakovConjecture_iff_forall_fintype.{u}.mp h
  refine ⟨C, hC, fun V _ _ n d k lam G hk hG hratio ↦ ?_⟩
  have hHam : G.IsHamiltonian := hKS V n d lam G hG hratio
  have hle : G ≤ G.graphPower k := by
    simpa only [graphPower_one] using graphPower_mono (G := G) (H := G) le_rfl hk
  exact hHam.mono hle

end KrivelevichSudakov

/-! ### 3. Bounded-Degree Spanning Trees in Squares of Pseudorandom Graphs -/

section SquareSpanningTree

/-- **Bounded-Degree Spanning-Tree Conjecture for Squares of Pseudorandom Graphs**
(Krivelevich, 2023): for every maximum-degree bound `Δ : ℕ`, there exists `C > 0` such that for
every `(n, d, λ)`-graph `G` with `C < d / λ` and every `n`-vertex tree `T` with maximum degree at
most `Δ`, the graph square `G.graphPower 2` contains a copy of `T`. -/
@[expose] def PseudorandomSquareSpanningTreeConjecture : Prop :=
  ∀ Δ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (lam : ℝ) (G T : SimpleGraph (Fin n))
    [DecidableRel T.Adj], IsNDLambdaGraph G n d lam → C < (d : ℝ) / lam → T.IsTree →
      (∀ v : Fin n, T.degree v ≤ Δ) → T ⊑ G.graphPower 2

/-- Explicit expansion of `PaperLib.SimpleGraph.PseudorandomSquareSpanningTreeConjecture`. -/
theorem pseudorandomSquareSpanningTreeConjecture_iff :
    PseudorandomSquareSpanningTreeConjecture ↔
      ∀ Δ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (lam : ℝ) (G T : SimpleGraph (Fin n))
        [DecidableRel T.Adj], IsNDLambdaGraph G n d lam → C < (d : ℝ) / lam → T.IsTree →
          (∀ v : Fin n, T.degree v ≤ Δ) → T ⊑ G.graphPower 2 :=
  Iff.rfl

/-- Universe-polymorphic characterization of
`PaperLib.SimpleGraph.PseudorandomSquareSpanningTreeConjecture` over arbitrary finite vertex
types. -/
theorem pseudorandomSquareSpanningTreeConjecture_iff_forall_fintype.{u} :
    PseudorandomSquareSpanningTreeConjecture ↔
      ∀ Δ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) [Fintype V] (n d : ℕ) (lam : ℝ)
        (G T : SimpleGraph V) [DecidableRel T.Adj], IsNDLambdaGraph G n d lam →
          C < (d : ℝ) / lam → T.IsTree → (∀ v : V, T.degree v ≤ Δ) → T ⊑ G.graphPower 2 := by
  constructor
  · intro hConj Δ
    obtain ⟨C, hC, hTree⟩ := hConj Δ
    refine ⟨C, hC, fun V _ n d lam G T _ hG hratio hT hdeg ↦ ?_⟩
    classical
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hG.card_eq).symm
    let isoG : G.comap e ≃g G := isoComapEquiv G e
    let isoT : T.comap e ≃g T := isoComapEquiv T e
    have hG' : IsNDLambdaGraph (G.comap e) n d lam := (Iso.isNDLambdaGraph_iff isoG).mpr hG
    have hT' : (T.comap e).IsTree := isoT.isTree_iff.mpr hT
    have hdeg' : ∀ v : Fin n, (T.comap e).degree v ≤ Δ := by
      intro v
      have heq : (T.comap e).degree v = T.degree (isoT v) :=
        (degree_congr v _ _).trans (isoT.degree_eq v).symm
      rw [heq]
      exact hdeg (isoT v)
    obtain ⟨f⟩ := hTree n d lam (G.comap e) (T.comap e) hG' hratio hT' hdeg'
    exact ⟨((isoG.graphPower 2).toCopy.comp f).comp isoT.symm.toCopy⟩
  · intro hConj Δ
    obtain ⟨C, hC, hTree⟩ := hConj Δ
    refine ⟨C, hC, fun n d lam G T _ hG hratio hT hdeg ↦ ?_⟩
    classical
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let isoG : G.comap e ≃g G := isoComapEquiv G e
    let isoT : T.comap e ≃g T := isoComapEquiv T e
    have hG' : IsNDLambdaGraph (G.comap e) n d lam := (Iso.isNDLambdaGraph_iff isoG).mpr hG
    have hT' : (T.comap e).IsTree := isoT.isTree_iff.mpr hT
    have hdeg' : ∀ v : ULift.{u} (Fin n), (T.comap e).degree v ≤ Δ := by
      intro v
      have heq : (T.comap e).degree v = T.degree (isoT v) :=
        (degree_congr v _ _).trans (isoT.degree_eq v).symm
      rw [heq]
      exact hdeg (isoT v)
    obtain ⟨f⟩ := hTree (ULift.{u} (Fin n)) n d lam (G.comap e) (T.comap e) hG' hratio hT' hdeg'
    exact ⟨((isoG.graphPower 2).toCopy.comp f).comp isoT.symm.toCopy⟩

/-- No finite tree on `n ≥ 3` vertices has maximum degree at most `1`. -/
theorem not_isTree_of_forall_degree_le_one {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hV : 3 ≤ Fintype.card V) (hdeg : ∀ v : V, T.degree v ≤ 1) :
    ¬ T.IsTree := by
  intro hT
  have hsum_le : ∑ v : V, T.degree v ≤ Fintype.card V := by
    calc ∑ v : V, T.degree v
        ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = Fintype.card V := by simp
  have hhandshake : ∑ v : V, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hedges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  omega

/-- Unconditional `Δ ≤ 1` base case over arbitrary finite vertex types: for every `(n, d, λ)`-graph
`G` on `V` with `2 < d / λ` and every tree `T` on `V` of maximum degree at most `Δ ≤ 1`,
`T ⊑ G.graphPower 2`. -/
theorem isContained_graphPower_two_of_le_one {V : Type*} [Fintype V] {Δ n d : ℕ} {lam : ℝ}
    (hΔ : Δ ≤ 1) (G T : SimpleGraph V) [DecidableRel T.Adj] (hG : IsNDLambdaGraph G n d lam)
    (hratio : 2 < (d : ℝ) / lam) (hT : T.IsTree) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    T ⊑ G.graphPower 2 := by
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    simp only [Nat.cast_zero, zero_div] at hratio
    linarith
  have hlam_ge : 1 ≤ lam := hG.one_le_lam hd_pos
  have hlam_pos : 0 < lam := by linarith
  have h2lam_lt : 2 * lam < (d : ℝ) := (lt_div_iff₀ hlam_pos).mp hratio
  have hd_gt_two : (2 : ℝ) < (d : ℝ) := by linarith
  have hd_ge_three : 3 ≤ d := by
    have : 2 < d := by exact_mod_cast hd_gt_two
    omega
  have hn_ge_three : 3 ≤ n := le_trans hd_ge_three (le_of_lt hG.d_lt_n)
  have hcard : 3 ≤ Fintype.card V := hG.card_eq.symm ▸ hn_ge_three
  exact False.elim (not_isTree_of_forall_degree_le_one T hcard
    (fun v ↦ le_trans (hdeg v) hΔ) hT)

/-- Unconditional base case `Δ ≤ 1` of
`PaperLib.SimpleGraph.PseudorandomSquareSpanningTreeConjecture`, realized with `C = 2`. -/
theorem exists_isContained_graphPower_two_of_le_one {Δ : ℕ} (hΔ : Δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (lam : ℝ) (G T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
      IsNDLambdaGraph G n d lam → C < (d : ℝ) / lam → T.IsTree →
        (∀ v : Fin n, T.degree v ≤ Δ) → T ⊑ G.graphPower 2 :=
  ⟨2, by norm_num, fun _ _ _ G T _ hG hratio hT hdeg ↦
    isContained_graphPower_two_of_le_one hΔ G T hG hratio hT hdeg⟩

end SquareSpanningTree

end PaperLib.SimpleGraph
