/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.Computability.ProofComplexity.AffineLinearResolution

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree-Like $\mathrm{Res}(\mathrm{lin}_K)$, Affine Prover–Delayer Games, and Width–Size Tradeoffs

This module develops tree-like syntactic and semantic `Res(lin_K)` over an arbitrary field `K`,
affine-subspace falsification, the general splitting-potential leaf-count lower bound, the
Itsykson–Sokolov affine Prover–Delayer game, and the finite-field tree-like affine width–size
lower bound `2 ^ (w - w₀) ≤ t.leafCount`, all under standard Lean axioms.

## Main definitions

* `PaperLib.ProofComplexity.TreeResLin`, `PaperLib.ProofComplexity.SyntacticTreeResLin`:
  tree-like semantic and syntactic `Res(lin_K)` derivation trees with `.leafCount`, `.size`, and
  `.toSemantic`.
* `PaperLib.ProofComplexity.AffineSubspaceFalsifies`, `PaperLib.ProofComplexity.affineSliceEq`,
  `PaperLib.ProofComplexity.IsNonConstantOn`: subspace falsification, slicing, and non-constancy.
* `PaperLib.ProofComplexity.AffineDelayerResponse`,
  `PaperLib.ProofComplexity.AffineDelayerStrategy`, `PaperLib.ProofComplexity.DelayerWins`:
  the Itsykson–Sokolov affine Prover–Delayer game.

## Main results

* `PaperLib.ProofComplexity.nonempty_syntacticTreeResLin_iff_not_satisfiableSet`,
  `PaperLib.ProofComplexity.nonempty_treeResLin_iff_not_satisfiableSet`: soundness and completeness.
* `PaperLib.ProofComplexity.TreeResLin.potential_le_leafCount`,
  `PaperLib.ProofComplexity.TreeResLin.two_pow_le_leafCount_of_delayerWins`: splitting-potential
  and Prover–Delayer exponential leaf-count lower bounds `2 ^ r ≤ t.leafCount`.
* `PaperLib.ProofComplexity.exists_semanticResLinRefutableInWidth_of_treeResLin_leafCount_lt`,
  `PaperLib.ProofComplexity.two_pow_sub_le_treeResLin_leafCount`,
  `PaperLib.ProofComplexity.two_pow_sub_le_treeResLin_leafCount_zmod`: finite-field affine
  width–size lower bounds for tree-like `Res(lin_K)`.

## References

* D. Itsykson and D. Sokolov, *Resolution over linear equations modulo two*, Ann. Pure Appl. Logic
  **171** (2020), no. 1, 102722, `doi:10.1016/j.apal.2019.102722`, Zbl 1467.03039.
* O. Beyersdorff, N. Galesi, and M. Lauria, *A lower bound for the pigeonhole principle in
  tree-like resolution by asymmetric prover-delayer games*, Inf. Process. Lett. **110** (2010),
  no. 23, 1074–1077, `doi:10.1016/j.ipl.2010.09.007`, Zbl 1294.03067.
* E. Ben-Sasson and A. Wigderson, *Short proofs are narrow—resolution made simple*, J. ACM **48**
  (2001), no. 2, 149–169, `doi:10.1145/375827.375835`, Zbl 1089.03507.
* J. Krajíček, *Proof Complexity*, Cambridge Univ. Press, 2019, `doi:10.1017/9781108242066`,
  ISBN 978-1-108-41684-9, Zbl 1532.03002.

## Tags

resolution over linear equations, tree-like resolution, prover-delayer game, affine width
-/

public section

namespace PaperLib
namespace ProofComplexity

universe u v

section TreeResLinSystems

variable {K : Type u} {V : Type v} [Field K]

/-- Tree-like semantic `Res(lin_K)` derivation of a clause `C` from hypothesis set `Γ`. -/
inductive TreeResLin (Γ : Set (AffineClause K V)) : AffineClause K V → Type (max u v)
  | axiomClause {C : AffineClause K V} (hC : C ∈ Γ) : TreeResLin Γ C
  | taut {C : AffineClause K V} (hC : C.IsTautology) : TreeResLin Γ C
  | semWeaken {C D : AffineClause K V} (himp : C.SemImplies D) (t : TreeResLin Γ C) :
      TreeResLin Γ D
  | resolve {C₁ C₂ D₁ D₂ : AffineClause K V} (e₁ e₂ : AffineLinearEq K V) (α β : K)
      (h₁ : ∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁) (h₂ : ∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂)
      (t₁ : TreeResLin Γ C₁) (t₂ : TreeResLin Γ C₂) :
      TreeResLin Γ (e₁.linComb α β e₂ :: (D₁ ++ D₂))

/-- Tree-like syntactic `Res(lin_K)` derivation of a clause `C` from hypothesis set `Γ`. -/
inductive SyntacticTreeResLin (Γ : Set (AffineClause K V)) : AffineClause K V → Type (max u v)
  | axiomClause {C : AffineClause K V} (hC : C ∈ Γ) : SyntacticTreeResLin Γ C
  | domain (S : Finset K) (hS : ∀ c : K, c ∈ S) (v : V) :
      SyntacticTreeResLin Γ (S.toList.map (AffineLinearEq.ofVar v))
  | weaken {C D : AffineClause K V} (hsub : ∀ e ∈ C, e ∈ D)
      (t : SyntacticTreeResLin Γ C) : SyntacticTreeResLin Γ D
  | simplify {C D : AffineClause K V} (c : K) (hc : c ≠ 0)
      (hsub : ∀ e ∈ C, e = AffineLinearEq.const c ∨ e ∈ D)
      (t : SyntacticTreeResLin Γ C) : SyntacticTreeResLin Γ D
  | resolve {C₁ C₂ D₁ D₂ : AffineClause K V} (e₁ e₂ : AffineLinearEq K V) (α β : K)
      (h₁ : ∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁) (h₂ : ∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂)
      (t₁ : SyntacticTreeResLin Γ C₁) (t₂ : SyntacticTreeResLin Γ C₂) :
      SyntacticTreeResLin Γ (e₁.linComb α β e₂ :: (D₁ ++ D₂))

/-- Leaf count of a tree-like semantic `Res(lin_K)` derivation. -/
@[expose] def TreeResLin.leafCount {Γ : Set (AffineClause K V)} :
    {C : AffineClause K V} → TreeResLin Γ C → ℕ
  | _, .axiomClause _ | _, .taut _ => 1
  | _, .semWeaken _ t => t.leafCount
  | _, .resolve _ _ _ _ _ _ t₁ t₂ => t₁.leafCount + t₂.leafCount

/-- Total node count (tree size) of a tree-like semantic `Res(lin_K)` derivation. -/
@[expose] def TreeResLin.size {Γ : Set (AffineClause K V)} :
    {C : AffineClause K V} → TreeResLin Γ C → ℕ
  | _, .axiomClause _ | _, .taut _ => 1
  | _, .semWeaken _ t => t.size + 1
  | _, .resolve _ _ _ _ _ _ t₁ t₂ => t₁.size + t₂.size + 1

/-- Leaf count of a tree-like syntactic `Res(lin_K)` derivation. -/
@[expose] def SyntacticTreeResLin.leafCount {Γ : Set (AffineClause K V)} :
    {C : AffineClause K V} → SyntacticTreeResLin Γ C → ℕ
  | _, .axiomClause _ | _, .domain _ _ _ => 1
  | _, .weaken _ t | _, .simplify _ _ _ t => t.leafCount
  | _, .resolve _ _ _ _ _ _ t₁ t₂ => t₁.leafCount + t₂.leafCount

/-- Total node count (tree size) of a tree-like syntactic `Res(lin_K)` derivation. -/
@[expose] def SyntacticTreeResLin.size {Γ : Set (AffineClause K V)} :
    {C : AffineClause K V} → SyntacticTreeResLin Γ C → ℕ
  | _, .axiomClause _ | _, .domain _ _ _ => 1
  | _, .weaken _ t | _, .simplify _ _ _ t => t.size + 1
  | _, .resolve _ _ _ _ _ _ t₁ t₂ => t₁.size + t₂.size + 1

section TreeMetrics
variable {Γ : Set (AffineClause K V)}
@[simp] theorem TreeResLin.leafCount_axiomClause {C : AffineClause K V} (hC : C ∈ Γ) :
    (TreeResLin.axiomClause hC).leafCount = 1 := rfl

@[simp] theorem TreeResLin.leafCount_taut {C : AffineClause K V} (hC : C.IsTautology) :
    (TreeResLin.taut (Γ := Γ) hC).leafCount = 1 := rfl

@[simp] theorem TreeResLin.leafCount_semWeaken {C D : AffineClause K V} (himp : C.SemImplies D)
    (t : TreeResLin Γ C) : (TreeResLin.semWeaken himp t).leafCount = t.leafCount := rfl

@[simp] theorem TreeResLin.leafCount_resolve {C₁ C₂ D₁ D₂ : AffineClause K V}
    (e₁ e₂ : AffineLinearEq K V) (α β : K) (h₁ : ∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁)
    (h₂ : ∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂) (t₁ : TreeResLin Γ C₁) (t₂ : TreeResLin Γ C₂) :
    (TreeResLin.resolve e₁ e₂ α β h₁ h₂ t₁ t₂).leafCount = t₁.leafCount + t₂.leafCount := rfl

@[simp] theorem TreeResLin.size_axiomClause {C : AffineClause K V} (hC : C ∈ Γ) :
    (TreeResLin.axiomClause hC).size = 1 := rfl

@[simp] theorem TreeResLin.size_taut {C : AffineClause K V} (hC : C.IsTautology) :
    (TreeResLin.taut (Γ := Γ) hC).size = 1 := rfl

@[simp] theorem TreeResLin.size_semWeaken {C D : AffineClause K V} (himp : C.SemImplies D)
    (t : TreeResLin Γ C) : (TreeResLin.semWeaken himp t).size = t.size + 1 := rfl

@[simp] theorem TreeResLin.size_resolve {C₁ C₂ D₁ D₂ : AffineClause K V}
    (e₁ e₂ : AffineLinearEq K V) (α β : K) (h₁ : ∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁)
    (h₂ : ∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂) (t₁ : TreeResLin Γ C₁) (t₂ : TreeResLin Γ C₂) :
    (TreeResLin.resolve e₁ e₂ α β h₁ h₂ t₁ t₂).size = t₁.size + t₂.size + 1 := rfl

theorem TreeResLin.one_le_leafCount {C : AffineClause K V} (t : TreeResLin Γ C) :
    1 ≤ t.leafCount := by induction t <;> simp <;> omega

theorem TreeResLin.leafCount_le_size {C : AffineClause K V} (t : TreeResLin Γ C) :
    t.leafCount ≤ t.size := by induction t <;> simp <;> omega

theorem TreeResLin.one_le_size {C : AffineClause K V} (t : TreeResLin Γ C) : 1 ≤ t.size :=
  t.one_le_leafCount.trans t.leafCount_le_size

@[simp] theorem SyntacticTreeResLin.leafCount_axiomClause {C : AffineClause K V} (hC : C ∈ Γ) :
    (SyntacticTreeResLin.axiomClause hC).leafCount = 1 := rfl

@[simp] theorem SyntacticTreeResLin.leafCount_domain (S : Finset K) (hS : ∀ c : K, c ∈ S)
    (v : V) : (SyntacticTreeResLin.domain (Γ := Γ) S hS v).leafCount = 1 := rfl

@[simp] theorem SyntacticTreeResLin.leafCount_weaken {C D : AffineClause K V}
    (hsub : ∀ e ∈ C, e ∈ D) (t : SyntacticTreeResLin Γ C) :
    (SyntacticTreeResLin.weaken hsub t).leafCount = t.leafCount := rfl

@[simp] theorem SyntacticTreeResLin.leafCount_simplify {C D : AffineClause K V} (c : K)
    (hc : c ≠ 0) (hsub : ∀ e ∈ C, e = AffineLinearEq.const c ∨ e ∈ D)
    (t : SyntacticTreeResLin Γ C) :
    (SyntacticTreeResLin.simplify c hc hsub t).leafCount = t.leafCount := rfl

@[simp] theorem SyntacticTreeResLin.leafCount_resolve {C₁ C₂ D₁ D₂ : AffineClause K V}
    (e₁ e₂ : AffineLinearEq K V) (α β : K) (h₁ : ∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁)
    (h₂ : ∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂) (t₁ : SyntacticTreeResLin Γ C₁)
    (t₂ : SyntacticTreeResLin Γ C₂) :
    (SyntacticTreeResLin.resolve e₁ e₂ α β h₁ h₂ t₁ t₂).leafCount =
      t₁.leafCount + t₂.leafCount := rfl

@[simp] theorem SyntacticTreeResLin.size_axiomClause {C : AffineClause K V} (hC : C ∈ Γ) :
    (SyntacticTreeResLin.axiomClause hC).size = 1 := rfl

@[simp] theorem SyntacticTreeResLin.size_domain (S : Finset K) (hS : ∀ c : K, c ∈ S) (v : V) :
    (SyntacticTreeResLin.domain (Γ := Γ) S hS v).size = 1 := rfl

@[simp] theorem SyntacticTreeResLin.size_weaken {C D : AffineClause K V}
    (hsub : ∀ e ∈ C, e ∈ D) (t : SyntacticTreeResLin Γ C) :
    (SyntacticTreeResLin.weaken hsub t).size = t.size + 1 := rfl

@[simp] theorem SyntacticTreeResLin.size_simplify {C D : AffineClause K V} (c : K) (hc : c ≠ 0)
    (hsub : ∀ e ∈ C, e = AffineLinearEq.const c ∨ e ∈ D) (t : SyntacticTreeResLin Γ C) :
    (SyntacticTreeResLin.simplify c hc hsub t).size = t.size + 1 := rfl

@[simp] theorem SyntacticTreeResLin.size_resolve {C₁ C₂ D₁ D₂ : AffineClause K V}
    (e₁ e₂ : AffineLinearEq K V) (α β : K) (h₁ : ∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁)
    (h₂ : ∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂) (t₁ : SyntacticTreeResLin Γ C₁)
    (t₂ : SyntacticTreeResLin Γ C₂) :
    (SyntacticTreeResLin.resolve e₁ e₂ α β h₁ h₂ t₁ t₂).size = t₁.size + t₂.size + 1 := rfl

theorem SyntacticTreeResLin.one_le_leafCount {C : AffineClause K V}
    (t : SyntacticTreeResLin Γ C) : 1 ≤ t.leafCount := by induction t <;> simp <;> omega

theorem SyntacticTreeResLin.leafCount_le_size {C : AffineClause K V}
    (t : SyntacticTreeResLin Γ C) : t.leafCount ≤ t.size := by induction t <;> simp <;> omega

theorem SyntacticTreeResLin.one_le_size {C : AffineClause K V}
    (t : SyntacticTreeResLin Γ C) : 1 ≤ t.size := t.one_le_leafCount.trans t.leafCount_le_size
end TreeMetrics

/-- Embeds a syntactic tree derivation into a semantic tree derivation of the same clause. -/
@[expose] noncomputable def SyntacticTreeResLin.toSemantic {Γ : Set (AffineClause K V)} :
    {C : AffineClause K V} → SyntacticTreeResLin Γ C → TreeResLin Γ C
  | _, .axiomClause hC => .axiomClause hC
  | _, .domain S hS v => .taut fun x ↦
      ⟨AffineLinearEq.ofVar v (x v), List.mem_map.mpr ⟨x v, Finset.mem_toList.mpr (hS _), rfl⟩,
        by simp⟩
  | _, .weaken hsub t => .semWeaken (fun _ hx ↦ AffineClause.Sat.mono hsub hx) t.toSemantic
  | _, .simplify _ hc hsub t => .semWeaken (fun x ⟨e, heC, he⟩ ↦
      (hsub e heC).elim (fun h ↦ absurd ((AffineLinearEq.sat_const_iff _ x).mp (h ▸ he)) hc.symm)
        fun h ↦ ⟨e, h, he⟩) t.toSemantic
  | _, .resolve e₁ e₂ α β h₁ h₂ t₁ t₂ => .resolve e₁ e₂ α β h₁ h₂ t₁.toSemantic t₂.toSemantic

@[simp] theorem SyntacticTreeResLin.leafCount_toSemantic {Γ : Set (AffineClause K V)}
    {C : AffineClause K V} (t : SyntacticTreeResLin Γ C) :
    t.toSemantic.leafCount = t.leafCount := by
  induction t <;> first | rfl | exact ‹_› | exact congrArg₂ (· + ·) ‹_› ‹_›

@[simp] theorem SyntacticTreeResLin.size_toSemantic {Γ : Set (AffineClause K V)}
    {C : AffineClause K V} (t : SyntacticTreeResLin Γ C) : t.toSemantic.size = t.size := by
  induction t <;> first | rfl | exact congrArg (· + 1) ‹_› |
    exact congrArg (· + 1) (congrArg₂ (· + ·) ‹_› ‹_›)

/-- Monotonicity of semantic tree derivations under enlarging the hypothesis set. -/
@[expose] def TreeResLin.mono {Γ Δ : Set (AffineClause K V)} (hsub : Γ ⊆ Δ) :
    {C : AffineClause K V} → TreeResLin Γ C → TreeResLin Δ C
  | _, .axiomClause hC => .axiomClause (hsub hC) | _, .taut hC => .taut hC
  | _, .semWeaken himp t => .semWeaken himp (t.mono hsub)
  | _, .resolve e₁ e₂ α β h₁ h₂ t₁ t₂ => .resolve e₁ e₂ α β h₁ h₂ (t₁.mono hsub) (t₂.mono hsub)

/-- Monotonicity of syntactic tree derivations under enlarging the hypothesis set. -/
@[expose] def SyntacticTreeResLin.mono {Γ Δ : Set (AffineClause K V)} (hsub : Γ ⊆ Δ) :
    {C : AffineClause K V} → SyntacticTreeResLin Γ C → SyntacticTreeResLin Δ C
  | _, .axiomClause hC => .axiomClause (hsub hC) | _, .domain S hS v => .domain S hS v
  | _, .weaken hw t => .weaken hw (t.mono hsub)
  | _, .simplify c hc hs t => .simplify c hc hs (t.mono hsub)
  | _, .resolve e₁ e₂ α β h₁ h₂ t₁ t₂ => .resolve e₁ e₂ α β h₁ h₂ (t₁.mono hsub) (t₂.mono hsub)

@[simp] theorem TreeResLin.leafCount_mono {Γ Δ : Set (AffineClause K V)} (hsub : Γ ⊆ Δ)
    {C : AffineClause K V} (t : TreeResLin Γ C) : (t.mono hsub).leafCount = t.leafCount := by
  induction t <;> first | rfl | exact ‹_› | exact congrArg₂ (· + ·) ‹_› ‹_›

@[simp] theorem TreeResLin.size_mono {Γ Δ : Set (AffineClause K V)} (hsub : Γ ⊆ Δ)
    {C : AffineClause K V} (t : TreeResLin Γ C) : (t.mono hsub).size = t.size := by
  induction t <;> first | rfl | exact congrArg (· + 1) ‹_› |
    exact congrArg (· + 1) (congrArg₂ (· + ·) ‹_› ‹_›)

@[simp] theorem SyntacticTreeResLin.leafCount_mono {Γ Δ : Set (AffineClause K V)} (hsub : Γ ⊆ Δ)
    {C : AffineClause K V} (t : SyntacticTreeResLin Γ C) :
    (t.mono hsub).leafCount = t.leafCount := by
  induction t <;> first | rfl | exact ‹_› | exact congrArg₂ (· + ·) ‹_› ‹_›

@[simp] theorem SyntacticTreeResLin.size_mono {Γ Δ : Set (AffineClause K V)} (hsub : Γ ⊆ Δ)
    {C : AffineClause K V} (t : SyntacticTreeResLin Γ C) : (t.mono hsub).size = t.size := by
  induction t <;> first | rfl | exact congrArg (· + 1) ‹_› |
    exact congrArg (· + 1) (congrArg₂ (· + ·) ‹_› ‹_›)

/-- Unfolds a semantic tree derivation into a list-based semantic `Res(lin_K)` derivation. -/
theorem TreeResLin.toSemanticDeriv {Γ : Set (AffineClause K V)} {C : AffineClause K V}
    (t : TreeResLin Γ C) : ∃ steps : List (AffineClause K V),
      SemanticResLinDeriv Γ steps ∧ C ∈ Γ ∪ {A | A ∈ steps} := by
  induction t with
  | axiomClause hC => exact ⟨[], .nil, Or.inl hC⟩
  | taut hC => exact ⟨[_], .step .nil (.taut hC), Or.inr List.mem_cons_self⟩
  | semWeaken himp _ ih =>
    let ⟨st, hd, hC⟩ := ih
    exact ⟨_ :: st, .step hd (.semWeaken hC himp), Or.inr List.mem_cons_self⟩
  | @resolve _ _ D₁ D₂ e₁ e₂ α β h₁ h₂ _ _ ih₁ ih₂ =>
    let ⟨st₁, hd₁, hC₁⟩ := ih₁; let ⟨st₂, hd₂, hC₂⟩ := ih₂
    exact ⟨(e₁.linComb α β e₂ :: (D₁ ++ D₂)) :: (st₂ ++ st₁),
      .step (hd₁.trans (hd₂.mono Set.subset_union_left))
        (.resolve e₁ e₂ α β (hC₁.elim Or.inl fun h ↦ Or.inr (List.mem_append_right _ h))
          (hC₂.elim Or.inl fun h ↦ Or.inr (List.mem_append_left _ h)) h₁ h₂),
      Or.inr List.mem_cons_self⟩

theorem TreeResLin.toSemanticRefutable {Γ : Set (AffineClause K V)} (t : TreeResLin Γ []) :
    SemanticResLinRefutable Γ :=
  let ⟨steps, hd, hmem⟩ := t.toSemanticDeriv; ⟨steps, hd, by simpa using hmem⟩

/-- Unfolds a syntactic tree derivation into a list-based syntactic `Res(lin_K)` derivation. -/
theorem SyntacticTreeResLin.toSyntacticDeriv {Γ : Set (AffineClause K V)} {C : AffineClause K V}
    (t : SyntacticTreeResLin Γ C) : ∃ steps : List (AffineClause K V),
      SyntacticResLinDeriv Γ steps ∧ C ∈ Γ ∪ {A | A ∈ steps} := by
  induction t with
  | axiomClause hC => exact ⟨[], .nil, Or.inl hC⟩
  | domain S hS v => exact ⟨[_], .step .nil (.domain S hS v), Or.inr List.mem_cons_self⟩
  | weaken hsub _ ih =>
    let ⟨st, hd, hC⟩ := ih; exact ⟨_ :: st, .step hd (.weaken hC hsub), Or.inr List.mem_cons_self⟩
  | simplify c hc hsub _ ih =>
    let ⟨st, hd, hC⟩ := ih
    exact ⟨_ :: st, .step hd (.simplify c hc hC hsub), Or.inr List.mem_cons_self⟩
  | @resolve _ _ D₁ D₂ e₁ e₂ α β h₁ h₂ _ _ ih₁ ih₂ =>
    let ⟨st₁, hd₁, hC₁⟩ := ih₁; let ⟨st₂, hd₂, hC₂⟩ := ih₂
    exact ⟨(e₁.linComb α β e₂ :: (D₁ ++ D₂)) :: (st₂ ++ st₁),
      .step (hd₁.trans (hd₂.mono Set.subset_union_left))
        (.resolve e₁ e₂ α β (hC₁.elim Or.inl fun h ↦ Or.inr (List.mem_append_right _ h))
          (hC₂.elim Or.inl fun h ↦ Or.inr (List.mem_append_left _ h)) h₁ h₂),
      Or.inr List.mem_cons_self⟩

theorem SyntacticTreeResLin.toSyntacticRefutable {Γ : Set (AffineClause K V)}
    (t : SyntacticTreeResLin Γ []) : SyntacticResLinRefutable Γ :=
  let ⟨steps, hd, hmem⟩ := t.toSyntacticDeriv; ⟨steps, hd, by simpa using hmem⟩

/-- **Soundness of tree-like semantic `Res(lin_K)`** over any field `K`. -/
theorem TreeResLin.sound {Γ : Set (AffineClause K V)} {C : AffineClause K V}
    (t : TreeResLin Γ C) {x : V → K} (hΓ : ∀ A ∈ Γ, A.Sat x) : C.Sat x := by
  induction t with
  | axiomClause hC => exact hΓ _ hC | taut hC => exact hC x | semWeaken himp _ ih => exact himp x ih
  | resolve _ _ α β h₁ h₂ _ _ ih₁ ih₂ =>
    exact let ⟨e, heC₁, he₁⟩ := ih₁; (h₁ e heC₁).elim (fun heq ↦
      let ⟨f, hfC₂, hf₂⟩ := ih₂; (h₂ f hfC₂).elim
        (fun hfq ↦ ⟨_, List.mem_cons_self, (heq ▸ he₁).linComb (hfq ▸ hf₂) α β⟩)
        fun hfD₂ ↦ ⟨f, List.mem_cons_of_mem _ (List.mem_append_right _ hfD₂), hf₂⟩)
      fun heD₁ ↦ ⟨e, List.mem_cons_of_mem _ (List.mem_append_left _ heD₁), he₁⟩

theorem SyntacticTreeResLin.sound {Γ : Set (AffineClause K V)} {C : AffineClause K V}
    (t : SyntacticTreeResLin Γ C) {x : V → K} (hΓ : ∀ A ∈ Γ, A.Sat x) : C.Sat x :=
  t.toSemantic.sound hΓ

theorem not_satisfiableSet_of_treeResLin {Γ : Set (AffineClause K V)} (t : TreeResLin Γ []) :
    ¬ AffineClause.SatisfiableSet Γ := fun ⟨x, hx⟩ ↦ AffineClause.sat_nil x (t.sound hx)

theorem not_satisfiableSet_of_syntacticTreeResLin {Γ : Set (AffineClause K V)}
    (t : SyntacticTreeResLin Γ []) : ¬ AffineClause.SatisfiableSet Γ :=
  not_satisfiableSet_of_treeResLin t.toSemantic

private theorem nonempty_treeResLin_of_semanticDeriv {Γ : Set (AffineClause K V)}
    {steps : List (AffineClause K V)} (hd : SemanticResLinDeriv Γ steps) :
    ∀ C ∈ Γ ∪ {A | A ∈ steps}, Nonempty (TreeResLin Γ C) := by
  induction hd with
  | nil => intro C hC; exact hC.elim (fun h ↦ ⟨.axiomClause h⟩) fun h ↦ absurd h List.not_mem_nil
  | step _ hst ih =>
    intro C hC; refine hC.elim (fun h ↦ ih C (Or.inl h)) fun h ↦ ?_
    rcases List.mem_cons.mp h with rfl | h'
    · cases hst with
      | taut ht => exact ⟨.taut ht⟩
      | semWeaken hA himp => exact (ih _ hA).elim fun t ↦ ⟨.semWeaken himp t⟩
      | resolve e₁ e₂ α β hA₁ hA₂ h₁ h₂ =>
        exact (ih _ hA₁).elim fun t₁ ↦ (ih _ hA₂).elim fun t₂ ↦ ⟨.resolve e₁ e₂ α β h₁ h₂ t₁ t₂⟩
    · exact ih C (Or.inr h')

private theorem nonempty_syntacticTreeResLin_of_syntacticDeriv {Γ : Set (AffineClause K V)}
    {steps : List (AffineClause K V)} (hd : SyntacticResLinDeriv Γ steps) :
    ∀ C ∈ Γ ∪ {A | A ∈ steps}, Nonempty (SyntacticTreeResLin Γ C) := by
  induction hd with
  | nil => intro C hC; exact hC.elim (fun h ↦ ⟨.axiomClause h⟩) fun h ↦ absurd h List.not_mem_nil
  | step _ hst ih =>
    intro C hC; refine hC.elim (fun h ↦ ih C (Or.inl h)) fun h ↦ ?_
    rcases List.mem_cons.mp h with rfl | h'
    · cases hst with
      | domain S hS v => exact ⟨.domain S hS v⟩
      | weaken hA hsub => exact (ih _ hA).elim fun t ↦ ⟨.weaken hsub t⟩
      | simplify c hc hA hsub => exact (ih _ hA).elim fun t ↦ ⟨.simplify c hc hsub t⟩
      | resolve e₁ e₂ α β hA₁ hA₂ h₁ h₂ =>
        exact (ih _ hA₁).elim fun t₁ ↦ (ih _ hA₂).elim fun t₂ ↦ ⟨.resolve e₁ e₂ α β h₁ h₂ t₁ t₂⟩
    · exact ih C (Or.inr h')

theorem SemanticResLinRefutable.nonempty_treeResLin {Γ : Set (AffineClause K V)}
    (href : SemanticResLinRefutable Γ) : Nonempty (TreeResLin Γ []) :=
  let ⟨_, hd, hmem⟩ := href; nonempty_treeResLin_of_semanticDeriv hd [] (by simpa using hmem)

theorem SyntacticResLinRefutable.nonempty_syntacticTreeResLin {Γ : Set (AffineClause K V)}
    (href : SyntacticResLinRefutable Γ) : Nonempty (SyntacticTreeResLin Γ []) :=
  let ⟨_, hd, hmem⟩ := href
  nonempty_syntacticTreeResLin_of_syntacticDeriv hd [] (by simpa using hmem)

/-- **Completeness of tree-like syntactic `Res(lin_K)`** over finite fields and variables. -/
theorem nonempty_syntacticTreeResLin_of_not_satisfiableSet [Finite K] [Finite V]
    {Γ : Set (AffineClause K V)} (hunsat : ¬ AffineClause.SatisfiableSet Γ) :
    Nonempty (SyntacticTreeResLin Γ []) :=
  (syntacticResLinRefutable_of_not_satisfiableSet hunsat).nonempty_syntacticTreeResLin

/-- **Completeness of tree-like semantic `Res(lin_K)`** over finite fields and variables. -/
theorem nonempty_treeResLin_of_not_satisfiableSet [Finite K] [Finite V]
    {Γ : Set (AffineClause K V)} (hunsat : ¬ AffineClause.SatisfiableSet Γ) :
    Nonempty (TreeResLin Γ []) :=
  let ⟨t⟩ := nonempty_syntacticTreeResLin_of_not_satisfiableSet hunsat; ⟨t.toSemantic⟩

theorem nonempty_syntacticTreeResLin_iff_not_satisfiableSet [Finite K] [Finite V]
    (Γ : Set (AffineClause K V)) :
    Nonempty (SyntacticTreeResLin Γ []) ↔ ¬ AffineClause.SatisfiableSet Γ :=
  ⟨fun ⟨t⟩ ↦ not_satisfiableSet_of_syntacticTreeResLin t,
    nonempty_syntacticTreeResLin_of_not_satisfiableSet⟩

theorem nonempty_treeResLin_iff_not_satisfiableSet [Finite K] [Finite V]
    (Γ : Set (AffineClause K V)) : Nonempty (TreeResLin Γ []) ↔ ¬ AffineClause.SatisfiableSet Γ :=
  ⟨fun ⟨t⟩ ↦ not_satisfiableSet_of_treeResLin t, nonempty_treeResLin_of_not_satisfiableSet⟩

theorem nonempty_syntacticTreeResLin_zmod_iff_not_satisfiableSet (p : ℕ) [Fact p.Prime] [Finite V]
    (Γ : Set (AffineClause (ZMod p) V)) :
    Nonempty (SyntacticTreeResLin Γ []) ↔ ¬ AffineClause.SatisfiableSet Γ :=
  nonempty_syntacticTreeResLin_iff_not_satisfiableSet Γ

theorem nonempty_treeResLin_zmod_iff_not_satisfiableSet (p : ℕ) [Fact p.Prime] [Finite V]
    (Γ : Set (AffineClause (ZMod p) V)) :
    Nonempty (TreeResLin Γ []) ↔ ¬ AffineClause.SatisfiableSet Γ :=
  nonempty_treeResLin_iff_not_satisfiableSet Γ

end TreeResLinSystems

section ProverDelayerGame

/-- Response of Delayer to Prover's query `L · x = b` in the affine Prover–Delayer game. -/
inductive AffineDelayerResponse (K : Type u) (b : K) : Type u
  | force (c : K) : AffineDelayerResponse K b
  | branch (c : K) (hcb : c ≠ b) : AffineDelayerResponse K b

/-- Strategy of Delayer in the Itsykson–Sokolov affine Prover–Delayer game. -/
@[ext] structure AffineDelayerStrategy (K : Type u) (V : Type v) [Field K] : Type (max u v) where
  /-- Chooses whether to force `c` or branch between `b` and `c ≠ b` on query `L · x = b`. -/
  respond : AffineSubspace K (V → K) → (V →₀ K) → (b : K) → AffineDelayerResponse K b

variable {K : Type u} {V : Type v} [Field K]

/-- An affine subspace `A` falsifies clause `C` when no point `x ∈ A` satisfies `C`. -/
@[expose] def AffineSubspaceFalsifies (A : AffineSubspace K (V → K))
    (C : AffineClause K V) : Prop := ∀ x ∈ A, ¬ C.Sat x

/-- Hyperplane slice `A ⊓ {x | L · x = c}` of an affine subspace `A`. -/
@[expose] noncomputable def affineSliceEq (A : AffineSubspace K (V → K))
    (L : V →₀ K) (c : K) : AffineSubspace K (V → K) := A ⊓ affineSubspaceOfEq ⟨L, c⟩

/-- A linear form `L` is non-constant on `A` when `evalLinear ⟨L, 0⟩` takes two distinct values
on `A`. -/
@[expose] def IsNonConstantOn (A : AffineSubspace K (V → K)) (L : V →₀ K) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A,
    (⟨L, 0⟩ : AffineLinearEq K V).evalLinear x ≠ (⟨L, 0⟩ : AffineLinearEq K V).evalLinear y

@[simp] theorem affineSubspaceFalsifies_nil (A : AffineSubspace K (V → K)) :
    AffineSubspaceFalsifies A ([] : AffineClause K V) := fun x _ ↦ AffineClause.sat_nil x

@[simp] theorem affineSubspaceFalsifies_bot (C : AffineClause K V) :
    AffineSubspaceFalsifies (⊥ : AffineSubspace K (V → K)) C :=
  fun x hx ↦ False.elim (AffineSubspace.notMem_bot K (V → K) x hx)

theorem affineSubspaceFalsifies_cons_iff (A : AffineSubspace K (V → K))
    (e : AffineLinearEq K V) (C : AffineClause K V) :
    AffineSubspaceFalsifies A (e :: C) ↔ (∀ x ∈ A, ¬ e.Sat x) ∧ AffineSubspaceFalsifies A C :=
  ⟨fun h ↦ ⟨fun x hx he ↦ h x hx ((AffineClause.sat_cons e C x).mpr (Or.inl he)),
      fun x hx hC ↦ h x hx ((AffineClause.sat_cons e C x).mpr (Or.inr hC))⟩,
    fun ⟨h₁, h₂⟩ x hx heC ↦ ((AffineClause.sat_cons e C x).mp heC).elim (h₁ x hx) (h₂ x hx)⟩

theorem affineSubspaceFalsifies_append_iff (A : AffineSubspace K (V → K))
    (C₁ C₂ : AffineClause K V) : AffineSubspaceFalsifies A (C₁ ++ C₂) ↔
      AffineSubspaceFalsifies A C₁ ∧ AffineSubspaceFalsifies A C₂ :=
  ⟨fun h ↦ ⟨fun x hx h1 ↦ h x hx ((AffineClause.sat_append C₁ C₂ x).mpr (Or.inl h1)),
      fun x hx h2 ↦ h x hx ((AffineClause.sat_append C₁ C₂ x).mpr (Or.inr h2))⟩,
    fun ⟨h₁, h₂⟩ x hx hC ↦ ((AffineClause.sat_append C₁ C₂ x).mp hC).elim (h₁ x hx) (h₂ x hx)⟩

theorem AffineSubspaceFalsifies.mono_clause {A : AffineSubspace K (V → K)}
    {C D : AffineClause K V} (hsub : ∀ e ∈ C, e ∈ D)
    (hf : AffineSubspaceFalsifies A D) : AffineSubspaceFalsifies A C :=
  fun x hx hC ↦ hf x hx (AffineClause.Sat.mono hsub hC)

theorem AffineSubspaceFalsifies.mono_subspace {A B : AffineSubspace K (V → K)}
    {C : AffineClause K V} (hle : A ≤ B) (hf : AffineSubspaceFalsifies B C) :
    AffineSubspaceFalsifies A C := fun x hx ↦ hf x (hle hx)

theorem AffineSubspaceFalsifies.semImplies {A : AffineSubspace K (V → K)}
    {C D : AffineClause K V} (himp : C.SemImplies D)
    (hf : AffineSubspaceFalsifies A D) : AffineSubspaceFalsifies A C :=
  fun x hx hC ↦ hf x hx (himp x hC)

theorem AffineSubspaceFalsifies.not_isTautology {A : AffineSubspace K (V → K)}
    {C : AffineClause K V} (hA : (A : Set (V → K)).Nonempty)
    (hf : AffineSubspaceFalsifies A C) : ¬ C.IsTautology :=
  let ⟨x, hx⟩ := hA; fun ht ↦ hf x hx (ht x)

theorem mem_affineSliceEq_iff (A : AffineSubspace K (V → K)) (L : V →₀ K) (c : K) (x : V → K) :
    x ∈ affineSliceEq A L c ↔ x ∈ A ∧ (⟨L, c⟩ : AffineLinearEq K V).Sat x := by
  rw [affineSliceEq, ← SetLike.mem_coe, AffineSubspace.coe_inf, Set.mem_inter_iff,
    SetLike.mem_coe, SetLike.mem_coe, mem_affineSubspaceOfEq_iff]

theorem affineSliceEq_le (A : AffineSubspace K (V → K)) (L : V →₀ K) (c : K) :
    affineSliceEq A L c ≤ A := inf_le_left

theorem affineSliceEq_disjoint_of_ne (A : AffineSubspace K (V → K)) (L : V →₀ K)
    {b c : K} (hbc : b ≠ c) :
    Disjoint (affineSliceEq A L b : Set (V → K)) (affineSliceEq A L c : Set (V → K)) := by
  rw [Set.disjoint_left]; intro x hxb hxc
  rw [SetLike.mem_coe, mem_affineSliceEq_iff] at hxb hxc; exact hbc (hxb.2.symm.trans hxc.2)

theorem eq_const_on_of_not_isNonConstantOn {A : AffineSubspace K (V → K)} {L : V →₀ K}
    (hnc : ¬ IsNonConstantOn A L) {x y : V → K} (hx : x ∈ A) (hy : y ∈ A) :
    (⟨L, 0⟩ : AffineLinearEq K V).evalLinear x = (⟨L, 0⟩ : AffineLinearEq K V).evalLinear y := by
  by_contra hne; exact hnc ⟨x, hx, y, hy, hne⟩

theorem all_sat_or_all_not_sat_of_not_isNonConstantOn {A : AffineSubspace K (V → K)}
    {L : V →₀ K} (hnc : ¬ IsNonConstantOn A L) (b : K) :
    (∀ x ∈ A, (⟨L, b⟩ : AffineLinearEq K V).Sat x) ∨
      (∀ x ∈ A, ¬ (⟨L, b⟩ : AffineLinearEq K V).Sat x) := by
  by_cases hex : ∃ x₀ ∈ A, (⟨L, b⟩ : AffineLinearEq K V).Sat x₀
  · exact Or.inl fun x hx ↦ let ⟨_, hx₀, hs⟩ := hex
      (eq_const_on_of_not_isNonConstantOn hnc hx hx₀).trans hs
  · push Not at hex; exact Or.inr hex

private theorem evalLinear_add (L : V →₀ K) (u v : V → K) :
    (⟨L, 0⟩ : AffineLinearEq K V).evalLinear (u + v) =
      (⟨L, 0⟩ : AffineLinearEq K V).evalLinear u + (⟨L, 0⟩ : AffineLinearEq K V).evalLinear v := by
  change L.sum (fun w d ↦ d * (u w + v w)) = _; simp only [mul_add]; exact Finsupp.sum_add

private theorem evalLinear_smul (L : V →₀ K) (r : K) (u : V → K) :
    (⟨L, 0⟩ : AffineLinearEq K V).evalLinear (r • u) =
      r * (⟨L, 0⟩ : AffineLinearEq K V).evalLinear u := by
  change L.sum (fun w d ↦ d * (r * u w)) = _
  rw [show (fun w d ↦ d * (r * u w)) = (fun w d ↦ r * (d * u w)) by ext w d; ring,
    ← Finsupp.mul_sum]; rfl

/-- Every hyperplane slice `A ⊓ {L · x = c}` of a subspace where `L` is non-constant is
nonempty. -/
theorem affineSliceEq_nonempty_of_isNonConstantOn {A : AffineSubspace K (V → K)} {L : V →₀ K}
    (hnc : IsNonConstantOn A L) (c : K) : (affineSliceEq A L c : Set (V → K)).Nonempty := by
  rcases hnc with ⟨x, hx, y, hy, hne⟩
  set α : K := (⟨L, 0⟩ : AffineLinearEq K V).evalLinear x
  set β : K := (⟨L, 0⟩ : AffineLinearEq K V).evalLinear y
  refine ⟨AffineMap.lineMap x y ((c - α) * (β - α)⁻¹),
    (mem_affineSliceEq_iff A L c _).mpr ⟨AffineMap.lineMap_mem _ hx hy, ?_⟩⟩
  change (⟨L, 0⟩ : AffineLinearEq K V).evalLinear (((c - α) * (β - α)⁻¹) • (y - x) + x) = c
  rw [evalLinear_add, evalLinear_smul, show y - x = y + -x by rw [sub_eq_add_neg],
    evalLinear_add, show -x = (-1 : K) • x by simp, evalLinear_smul]
  change ((c - α) * (β - α)⁻¹) * (β + -1 * α) + α = c
  rw [show ((c - α) * (β - α)⁻¹) * (β + -1 * α) + α =
    ((c - α) * (β - α)⁻¹) * (β - α) + α by ring,
    mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), mul_one]; ring

theorem affineSliceEq_lt_of_isNonConstantOn {A : AffineSubspace K (V → K)} {L : V →₀ K}
    (hnc : IsNonConstantOn A L) (c : K) : affineSliceEq A L c < A :=
  lt_of_le_of_ne (affineSliceEq_le A L c) fun heq ↦ let ⟨x, hx, y, hy, hne⟩ := hnc
    hne (((mem_affineSliceEq_iff A L c x).mp (by simpa [heq] using hx)).2.trans
      ((mem_affineSliceEq_iff A L c y).mp (by simpa [heq] using hy)).2.symm)

/-- Slicing along a non-constant linear form strictly lowers direction dimension. -/
theorem affineSliceEq_finrank_direction_lt_of_isNonConstantOn {A : AffineSubspace K (V → K)}
    [FiniteDimensional K A.direction] {L : V →₀ K} (hnc : IsNonConstantOn A L) (c : K) :
    Module.finrank K (affineSliceEq A L c).direction < Module.finrank K A.direction := by
  have hlt := affineSliceEq_lt_of_isNonConstantOn hnc c
  have hdir_le := AffineSubspace.direction_le hlt.le
  have hdir_lt : (affineSliceEq A L c).direction < A.direction := lt_of_le_of_ne hdir_le fun hdeq ↦
    let ⟨x₀, hx₀⟩ := affineSliceEq_nonempty_of_isNonConstantOn hnc c
    hlt.ne ((AffineSubspace.mk'_eq (s := affineSliceEq A L c) hx₀).symm.trans
      (by rw [hdeq, AffineSubspace.mk'_eq (s := A) (hlt.le hx₀)]))
  have hsub_lt : (affineSliceEq A L c).direction.comap A.direction.subtype < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop; apply hdir_lt.ne; refine le_antisymm hdir_le fun v hv ↦ ?_
    have hmem : (⟨v, hv⟩ : A.direction) ∈ (⊤ : Submodule K A.direction) := Submodule.mem_top
    rw [← htop, Submodule.mem_comap] at hmem; exact hmem
  have hfin_lt := Submodule.finrank_strictMono hsub_lt; dsimp only at hfin_lt
  have heq_sub : Module.finrank K ((affineSliceEq A L c).direction.comap A.direction.subtype) =
      Module.finrank K (affineSliceEq A L c).direction := LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun y ↦ ⟨⟨y.1, hdir_le y.2⟩, y.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl }
  rw [heq_sub, finrank_top] at hfin_lt; exact hfin_lt

private theorem resolve_falsifies_nonconst {A : AffineSubspace K (V → K)}
    {C₁ C₂ D₁ D₂ : AffineClause K V} {e₁ e₂ : AffineLinearEq K V} {α β : K}
    (h₁ : ∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁) (h₂ : ∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂)
    (hf : AffineSubspaceFalsifies A (e₁.linComb α β e₂ :: (D₁ ++ D₂))) :
    (∀ c : K, c ≠ e₁.rhs → AffineSubspaceFalsifies (affineSliceEq A e₁.coeffs c) C₁) ∧
      AffineSubspaceFalsifies (affineSliceEq A e₁.coeffs e₁.rhs) C₂ ∧
      (¬ IsNonConstantOn A e₁.coeffs →
        AffineSubspaceFalsifies A C₁ ∨ AffineSubspaceFalsifies A C₂) := by
  have ⟨hf_lin, hf_D⟩ := (affineSubspaceFalsifies_cons_iff A _ _).mp hf
  have ⟨hf_D₁, hf_D₂⟩ := (affineSubspaceFalsifies_append_iff A _ _).mp hf_D
  have hnb : ∀ x ∈ A, ¬ (e₁.Sat x ∧ e₂.Sat x) :=
    fun x hx ⟨hs₁, hs₂⟩ ↦ hf_lin x hx (hs₁.linComb hs₂ α β)
  refine ⟨fun c hcb x hx ⟨e, heC₁, hs⟩ ↦
    let ⟨hxA, hxc⟩ := (mem_affineSliceEq_iff A e₁.coeffs c x).mp hx
    (h₁ e heC₁).elim (fun h ↦ hcb (hxc.symm.trans (h ▸ hs))) fun h ↦ hf_D₁ x hxA ⟨e, h, hs⟩,
    fun x hx ⟨e, heC₂, hs⟩ ↦ let ⟨hxA, hxe₁⟩ := (mem_affineSliceEq_iff A e₁.coeffs e₁.rhs x).mp hx
      (h₂ e heC₂).elim (fun h ↦ hnb x hxA ⟨hxe₁, h ▸ hs⟩) fun h ↦ hf_D₂ x hxA ⟨e, h, hs⟩,
    fun hnc ↦ (all_sat_or_all_not_sat_of_not_isNonConstantOn hnc e₁.rhs).elim
      (fun hsat ↦ Or.inr fun x hx ⟨e, heC₂, hs⟩ ↦ (h₂ e heC₂).elim
        (fun h ↦ hnb x hx ⟨hsat x hx, h ▸ hs⟩) fun h ↦ hf_D₂ x hx ⟨e, h, hs⟩)
      fun hnsat ↦ Or.inl fun x hx ⟨e, heC₁, hs⟩ ↦ (h₁ e heC₁).elim
        (fun h ↦ hnsat x hx (h ▸ hs)) fun h ↦ hf_D₁ x hx ⟨e, h, hs⟩⟩

section SplittingPotential
variable {Γ : Set (AffineClause K V)} (μ : AffineSubspace K (V → K) → ℕ)
  (hsplit : ∀ A : AffineSubspace K (V → K), (A : Set (V → K)).Nonempty → ∀ L : V →₀ K,
    IsNonConstantOn A L → ∀ b : K, ∃ c : K, c ≠ b ∧
      μ A ≤ μ (affineSliceEq A L b) + μ (affineSliceEq A L c))
  (hax : ∀ A : AffineSubspace K (V → K), (A : Set (V → K)).Nonempty →
    (∃ C ∈ Γ, AffineSubspaceFalsifies A C) → μ A ≤ 1)
include hsplit hax

/-- **Prover–Delayer splitting potential theorem**: any potential `μ` bounded by `1` on
nonempty subspaces falsifying an axiom of `Γ` and subadditive across some non-trivial split on
every non-constant linear form lower-bounds `t.leafCount`. -/
theorem TreeResLin.potential_le_leafCount {C : AffineClause K V} (t : TreeResLin Γ C) :
    ∀ {A : AffineSubspace K (V → K)}, (A : Set (V → K)).Nonempty →
      AffineSubspaceFalsifies A C → μ A ≤ t.leafCount := by induction t with
  | axiomClause hC => intro A hA hf; exact hax A hA ⟨_, hC, hf⟩
  | taut hC => intro A hA hf; exact False.elim (hf.not_isTautology hA hC)
  | semWeaken himp _ ih => intro A hA hf; exact ih hA (hf.semImplies himp)
  | resolve e₁ _ _ _ h₁ h₂ _ _ ih₁ ih₂ =>
    intro A hA hf; obtain ⟨hC₁, hC₂, hconst⟩ := resolve_falsifies_nonconst h₁ h₂ hf
    by_cases hnc : IsNonConstantOn A e₁.coeffs
    · rcases hsplit A hA e₁.coeffs hnc e₁.rhs with ⟨c, hcb, _⟩
      have := ih₁ (affineSliceEq_nonempty_of_isNonConstantOn hnc c) (hC₁ c hcb)
      have := ih₂ (affineSliceEq_nonempty_of_isNonConstantOn hnc e₁.rhs) hC₂
      simp only [TreeResLin.leafCount_resolve]; omega
    · exact (hconst hnc).elim (fun hf₁ ↦ (ih₁ hA hf₁).trans (by simp))
        fun hf₂ ↦ (ih₂ hA hf₂).trans (by simp)

theorem TreeResLin.potential_top_le_leafCount (t : TreeResLin Γ []) : μ ⊤ ≤ t.leafCount :=
  t.potential_le_leafCount μ hsplit hax ⟨0, AffineSubspace.mem_top K (V → K) 0⟩
    (affineSubspaceFalsifies_nil ⊤)

theorem SyntacticTreeResLin.potential_le_leafCount {C : AffineClause K V}
    (t : SyntacticTreeResLin Γ C) {A : AffineSubspace K (V → K)} (hA : (A : Set (V → K)).Nonempty)
    (hf : AffineSubspaceFalsifies A C) : μ A ≤ t.leafCount := by
  rw [← t.leafCount_toSemantic]; exact t.toSemantic.potential_le_leafCount μ hsplit hax hA hf

theorem SyntacticTreeResLin.potential_top_le_leafCount (t : SyntacticTreeResLin Γ []) :
    μ ⊤ ≤ t.leafCount :=
  t.potential_le_leafCount μ hsplit hax ⟨0, AffineSubspace.mem_top K (V → K) 0⟩
    (affineSubspaceFalsifies_nil ⊤)

end SplittingPotential

/-- Inductive predicate asserting that Delayer strategy `strat` guarantees at least `r` points
starting from affine subspace `A` against clause set `Γ`. -/
inductive DelayerWins (strat : AffineDelayerStrategy K V) (Γ : Set (AffineClause K V)) :
    AffineSubspace K (V → K) → ℕ → Prop
  | zero {A : AffineSubspace K (V → K)} (hA : (A : Set (V → K)).Nonempty) :
      DelayerWins strat Γ A 0
  | succ {A : AffineSubspace K (V → K)} {r : ℕ} (hA : (A : Set (V → K)).Nonempty)
      (hnf : ∀ C ∈ Γ, ¬ AffineSubspaceFalsifies A C)
      (hforce : ∀ L : V →₀ K, IsNonConstantOn A L → ∀ b c : K,
        strat.respond A L b = .force c → DelayerWins strat Γ (affineSliceEq A L c) (r + 1))
      (hbranchL : ∀ L : V →₀ K, IsNonConstantOn A L → ∀ b c : K, ∀ hcb : c ≠ b,
        strat.respond A L b = .branch c hcb → DelayerWins strat Γ (affineSliceEq A L b) r)
      (hbranchR : ∀ L : V →₀ K, IsNonConstantOn A L → ∀ b c : K, ∀ hcb : c ≠ b,
        strat.respond A L b = .branch c hcb → DelayerWins strat Γ (affineSliceEq A L c) r) :
      DelayerWins strat Γ A (r + 1)

/-- Over finite variable spaces, any score potential `score` satisfying the local force/branch
step inequalities guarantees `DelayerWins strat Γ A r` for all `r ≤ score A`. -/
theorem delayerWins_of_score [Finite V] (strat : AffineDelayerStrategy K V)
    (Γ : Set (AffineClause K V)) (score : AffineSubspace K (V → K) → ℕ)
    (hnf : ∀ A : AffineSubspace K (V → K), (A : Set (V → K)).Nonempty → 0 < score A →
      ∀ C ∈ Γ, ¬ AffineSubspaceFalsifies A C)
    (hforce : ∀ A : AffineSubspace K (V → K), (A : Set (V → K)).Nonempty → 0 < score A →
      ∀ L : V →₀ K, IsNonConstantOn A L → ∀ b c : K,
        strat.respond A L b = .force c → score A ≤ score (affineSliceEq A L c))
    (hbranch : ∀ A : AffineSubspace K (V → K), (A : Set (V → K)).Nonempty → 0 < score A →
      ∀ L : V →₀ K, IsNonConstantOn A L → ∀ b c : K, ∀ hcb : c ≠ b,
        strat.respond A L b = .branch c hcb →
        score A ≤ score (affineSliceEq A L b) + 1 ∧
          score A ≤ score (affineSliceEq A L c) + 1) :
    ∀ (d : ℕ) (A : AffineSubspace K (V → K)), Module.finrank K A.direction = d →
      (A : Set (V → K)).Nonempty → ∀ r : ℕ, r ≤ score A → DelayerWins strat Γ A r := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih => intro A hd hA r hr; induction r with
    | zero => exact .zero hA
    | succ r _ =>
      have hpos : 0 < score A := lt_of_lt_of_le (Nat.succ_pos r) hr
      refine .succ hA (hnf A hA hpos)
        (fun L hnc b c hresp ↦ ih _ (hd ▸ affineSliceEq_finrank_direction_lt_of_isNonConstantOn
          hnc c) _ rfl (affineSliceEq_nonempty_of_isNonConstantOn hnc c) (r + 1)
          (hr.trans (hforce A hA hpos L hnc b c hresp)))
        (fun L hnc b c hcb hresp ↦ have := (hbranch A hA hpos L hnc b c hcb hresp).1;
          ih _ (hd ▸ affineSliceEq_finrank_direction_lt_of_isNonConstantOn hnc b) _ rfl
            (affineSliceEq_nonempty_of_isNonConstantOn hnc b) r (by omega))
        (fun L hnc b c hcb hresp ↦ have := (hbranch A hA hpos L hnc b c hcb hresp).2;
          ih _ (hd ▸ affineSliceEq_finrank_direction_lt_of_isNonConstantOn hnc c) _ rfl
            (affineSliceEq_nonempty_of_isNonConstantOn hnc c) r (by omega))

/-- **Itsykson–Sokolov Prover–Delayer lower bound**: if Delayer achieves score `r` from `A`
falsifying `C`, then any semantic tree derivation of `C` from `Γ` has at least `2 ^ r` leaves. -/
theorem TreeResLin.two_pow_le_leafCount_of_delayerWins {strat : AffineDelayerStrategy K V}
    {Γ : Set (AffineClause K V)} {C : AffineClause K V} (t : TreeResLin Γ C) :
    ∀ {A : AffineSubspace K (V → K)} {r : ℕ},
      DelayerWins strat Γ A r → AffineSubspaceFalsifies A C → 2 ^ r ≤ t.leafCount := by
  induction t with
  | axiomClause hC => intro _ _ hw hf; cases hw with
    | zero _ => simp | succ _ hnf _ _ _ => exact False.elim (hnf _ hC hf)
  | taut hC => intro _ _ hw hf; cases hw with
    | zero _ => simp | succ hA _ _ _ _ => exact False.elim (hf.not_isTautology hA hC)
  | semWeaken himp _ ih => intro _ _ hw hf; exact ih hw (hf.semImplies himp)
  | resolve e₁ _ _ _ h₁ h₂ _ _ ih₁ ih₂ => intro A r hw hf; cases r with
    | zero => simp only [Nat.pow_zero]; exact TreeResLin.one_le_leafCount _
    | succ r =>
      cases hw with
      | succ hA hnf hforce hbranchL hbranchR =>
        obtain ⟨hC₁, hC₂, hconst⟩ := resolve_falsifies_nonconst h₁ h₂ hf
        by_cases hnc : IsNonConstantOn A e₁.coeffs
        · cases hresp : strat.respond A e₁.coeffs e₁.rhs with
          | force c =>
            have hwc := hforce e₁.coeffs hnc e₁.rhs c hresp
            by_cases hcb : c = e₁.rhs
            · exact (ih₂ (hcb ▸ hwc) hC₂).trans (by simp)
            · exact (ih₁ hwc (hC₁ c hcb)).trans (by simp)
          | branch c hcb =>
            have := ih₁ (hbranchR e₁.coeffs hnc e₁.rhs c hcb hresp) (hC₁ c hcb)
            have := ih₂ (hbranchL e₁.coeffs hnc e₁.rhs c hcb hresp) hC₂
            simp only [TreeResLin.leafCount_resolve, pow_succ]; omega
        · have hw' : DelayerWins strat Γ A (r + 1) := .succ hA hnf hforce hbranchL hbranchR
          exact (hconst hnc).elim (fun hf₁ ↦ (ih₁ hw' hf₁).trans (by simp))
            fun hf₂ ↦ (ih₂ hw' hf₂).trans (by simp)

theorem TreeResLin.two_pow_le_leafCount_of_delayerWins_top {strat : AffineDelayerStrategy K V}
    {Γ : Set (AffineClause K V)} {r : ℕ} (hw : DelayerWins strat Γ ⊤ r) (t : TreeResLin Γ []) :
    2 ^ r ≤ t.leafCount := t.two_pow_le_leafCount_of_delayerWins hw (affineSubspaceFalsifies_nil ⊤)

theorem TreeResLin.two_pow_le_size_of_delayerWins_top {strat : AffineDelayerStrategy K V}
    {Γ : Set (AffineClause K V)} {r : ℕ} (hw : DelayerWins strat Γ ⊤ r) (t : TreeResLin Γ []) :
    2 ^ r ≤ t.size := (t.two_pow_le_leafCount_of_delayerWins_top hw).trans t.leafCount_le_size

theorem SyntacticTreeResLin.two_pow_le_leafCount_of_delayerWins_top
    {strat : AffineDelayerStrategy K V} {Γ : Set (AffineClause K V)} {r : ℕ}
    (hw : DelayerWins strat Γ ⊤ r) (t : SyntacticTreeResLin Γ []) : 2 ^ r ≤ t.leafCount := by
  rw [← t.leafCount_toSemantic]; exact t.toSemantic.two_pow_le_leafCount_of_delayerWins_top hw

theorem SyntacticTreeResLin.two_pow_le_size_of_delayerWins_top
    {strat : AffineDelayerStrategy K V} {Γ : Set (AffineClause K V)} {r : ℕ}
    (hw : DelayerWins strat Γ ⊤ r) (t : SyntacticTreeResLin Γ []) : 2 ^ r ≤ t.size :=
  (t.two_pow_le_leafCount_of_delayerWins_top hw).trans t.leafCount_le_size

end ProverDelayerGame

section WidthSizeTradeoff

variable {K : Type u} {V : Type v} [Field K]

/-- Hyperplane restriction of a semantic tree derivation along `L · x = c`, eliminating `v₀`. -/
@[expose] noncomputable def TreeResLin.restrictByEq {Γ : Set (AffineClause K V)} :
    {C : AffineClause K V} → TreeResLin Γ C → (L : V →₀ K) → (c : K) → (v₀ : V) →
      L v₀ ≠ 0 → TreeResLin ((fun A ↦ A.restrictByEq L c v₀) '' Γ) (C.restrictByEq L c v₀)
  | _, .axiomClause hC, L, c, v₀, _ => .axiomClause ⟨_, hC, rfl⟩
  | _, .taut hC, L, c, v₀, hv₀ => .taut (hC.restrictByEq L c v₀ hv₀)
  | _, .semWeaken himp t, L, c, v₀, hv₀ =>
      .semWeaken (himp.restrictByEq L c v₀ hv₀) (t.restrictByEq L c v₀ hv₀)
  | _, @TreeResLin.resolve _ _ _ _ _ _ D₁ D₂ e₁ e₂ α β h₁ h₂ t₁ t₂, L, c, v₀, hv₀ =>
      (by dsimp only [AffineClause.restrictByEq]; rw [List.map_cons, List.map_append,
        AffineLinearEq.restrictByEq_linComb α β e₁ e₂ L c v₀ hv₀] :
        ((e₁.restrictByEq L c v₀).linComb α β (e₂.restrictByEq L c v₀) ::
          (AffineClause.restrictByEq D₁ L c v₀ ++ AffineClause.restrictByEq D₂ L c v₀)) =
          AffineClause.restrictByEq (e₁.linComb α β e₂ :: (D₁ ++ D₂)) L c v₀) ▸
        @TreeResLin.resolve K V _ _ _ _
          (AffineClause.restrictByEq D₁ L c v₀) (AffineClause.restrictByEq D₂ L c v₀)
          (e₁.restrictByEq L c v₀) (e₂.restrictByEq L c v₀) α β
          (fun e he ↦ (List.mem_map.mp he).elim fun e' ⟨he', h⟩ ↦ h ▸ (h₁ e' he').elim
            (fun h' ↦ Or.inl (h' ▸ rfl)) (fun h' ↦ Or.inr (List.mem_map.mpr ⟨e', h', rfl⟩)))
          (fun e he ↦ (List.mem_map.mp he).elim fun e' ⟨he', h⟩ ↦ h ▸ (h₂ e' he').elim
            (fun h' ↦ Or.inl (h' ▸ rfl)) (fun h' ↦ Or.inr (List.mem_map.mpr ⟨e', h', rfl⟩)))
          (t₁.restrictByEq L c v₀ hv₀) (t₂.restrictByEq L c v₀ hv₀)

private theorem TreeResLin.leafCount_eq_rec {Γ : Set (AffineClause K V)} {C D : AffineClause K V}
    (h : C = D) (t : TreeResLin Γ C) : (h ▸ t).leafCount = t.leafCount := by subst h; rfl

private theorem TreeResLin.size_eq_rec {Γ : Set (AffineClause K V)} {C D : AffineClause K V}
    (h : C = D) (t : TreeResLin Γ C) : (h ▸ t).size = t.size := by subst h; rfl

@[simp] theorem TreeResLin.leafCount_restrictByEq {Γ : Set (AffineClause K V)}
    {C : AffineClause K V} (t : TreeResLin Γ C) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    (t.restrictByEq L c v₀ hv₀).leafCount = t.leafCount := by induction t with
  | axiomClause _ | taut _ => rfl | semWeaken _ _ ih => exact ih
  | resolve _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    dsimp only [restrictByEq]; rw [TreeResLin.leafCount_eq_rec (K := K) (V := V)]
    exact congrArg₂ (· + ·) ih₁ ih₂

@[simp] theorem TreeResLin.size_restrictByEq {Γ : Set (AffineClause K V)}
    {C : AffineClause K V} (t : TreeResLin Γ C) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0) :
    (t.restrictByEq L c v₀ hv₀).size = t.size := by induction t with
  | axiomClause _ | taut _ => rfl | semWeaken _ _ ih => exact congrArg (· + 1) ih
  | resolve _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    dsimp only [restrictByEq]; rw [TreeResLin.size_eq_rec (K := K) (V := V)]
    exact congrArg (· + 1) (congrArg₂ (· + ·) ih₁ ih₂)

private def TreeResLin.UsesVarsIn {Γ : Set (AffineClause K V)} :
    {C : AffineClause K V} → TreeResLin Γ C → Finset V → Prop
  | C, .axiomClause _, U | C, .taut _, U => ∀ e ∈ C, e.coeffs.support ⊆ U
  | D, .semWeaken _ t, U => (∀ e ∈ D, e.coeffs.support ⊆ U) ∧ t.UsesVarsIn U
  | _, @TreeResLin.resolve _ _ _ _ _ _ D₁ D₂ e₁ e₂ _ _ _ _ t₁ t₂, U =>
      e₁.coeffs.support ⊆ U ∧ e₂.coeffs.support ⊆ U ∧
      (∀ e ∈ D₁, e.coeffs.support ⊆ U) ∧ (∀ e ∈ D₂, e.coeffs.support ⊆ U) ∧
      t₁.UsesVarsIn U ∧ t₂.UsesVarsIn U

private theorem TreeResLin.usesVarsIn_eq_rec {Γ : Set (AffineClause K V)} {C D : AffineClause K V}
    (h : C = D) (t : TreeResLin Γ C) (U : Finset V) :
    (h ▸ t).UsesVarsIn U ↔ t.UsesVarsIn U := by subst h; rfl

private theorem TreeResLin.usesVarsIn_univ [Fintype V] {Γ : Set (AffineClause K V)}
    {C : AffineClause K V} (t : TreeResLin Γ C) : t.UsesVarsIn Finset.univ := by induction t with
  | axiomClause _ | taut _ => exact fun _ _ ↦ Finset.subset_univ _
  | semWeaken _ _ ih => exact ⟨fun _ _ ↦ Finset.subset_univ _, ih⟩
  | resolve _ _ _ _ _ _ _ _ ih₁ ih₂ => exact ⟨Finset.subset_univ _, Finset.subset_univ _,
      fun _ _ ↦ Finset.subset_univ _, fun _ _ ↦ Finset.subset_univ _, ih₁, ih₂⟩

private theorem restrictByEq_coeffs_support_subset_erase [DecidableEq V]
    (e : AffineLinearEq K V) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0)
    {U : Finset V} (he : e.coeffs.support ⊆ U) (hL : L.support ⊆ U) :
    (e.restrictByEq L c v₀).coeffs.support ⊆ U.erase v₀ := by
  intro v hv; have hmem := Finsupp.mem_support_iff.mp hv
  refine Finset.mem_erase.mpr ⟨fun hveq ↦ hmem (hveq ▸ e.restrictByEq_coeffs_self L c v₀ hv₀), ?_⟩
  change (e.coeffs - (e.coeffs v₀ * (L v₀)⁻¹) • L) v ≠ 0 at hmem
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply] at hmem
  by_cases h1 : e.coeffs v = 0
  · exact hL (Finsupp.mem_support_iff.mpr fun hL0 ↦ hmem (by simp [h1, hL0]))
  · exact he (Finsupp.mem_support_iff.mpr h1)

private theorem TreeResLin.usesVarsIn_restrictByEq [DecidableEq V] {Γ : Set (AffineClause K V)}
    {C : AffineClause K V} (t : TreeResLin Γ C) (L : V →₀ K) (c : K) (v₀ : V) (hv₀ : L v₀ ≠ 0)
    {U : Finset V} (ht : t.UsesVarsIn U) (hL : L.support ⊆ U) :
    (t.restrictByEq L c v₀ hv₀).UsesVarsIn (U.erase v₀) := by induction t with
  | axiomClause _ | taut _ => exact fun e he ↦ (List.mem_map.mp he).elim fun e' ⟨he', h⟩ ↦
      h ▸ restrictByEq_coeffs_support_subset_erase e' L c v₀ hv₀ (ht e' he') hL
  | semWeaken _ _ ih => exact ⟨fun e he ↦ (List.mem_map.mp he).elim fun e' ⟨he', h⟩ ↦
      h ▸ restrictByEq_coeffs_support_subset_erase e' L c v₀ hv₀ (ht.1 e' he') hL, ih ht.2⟩
  | resolve e₁ e₂ _ _ _ _ _ _ ih₁ ih₂ =>
    rcases ht with ⟨he₁, he₂, hD₁, hD₂, ht₁, ht₂⟩
    dsimp only [restrictByEq]; rw [TreeResLin.usesVarsIn_eq_rec (K := K) (V := V)]
    exact ⟨restrictByEq_coeffs_support_subset_erase e₁ L c v₀ hv₀ he₁ hL,
      restrictByEq_coeffs_support_subset_erase e₂ L c v₀ hv₀ he₂ hL,
      fun _ he ↦ (List.mem_map.mp he).elim fun e' ⟨he', h⟩ ↦
        h ▸ restrictByEq_coeffs_support_subset_erase e' L c v₀ hv₀ (hD₁ e' he') hL,
      fun _ he ↦ (List.mem_map.mp he).elim fun e' ⟨he', h⟩ ↦
        h ▸ restrictByEq_coeffs_support_subset_erase e' L c v₀ hv₀ (hD₂ e' he') hL,
      ih₁ ht₁, ih₂ ht₂⟩

private theorem TreeResLin.peelSemWeaken {Γ : Set (AffineClause K V)} {U : Finset V} :
    ∀ {C : AffineClause K V} (t : TreeResLin Γ C), t.UsesVarsIn U → AffineClause.SemImplies C [] →
      (∃ A ∈ Γ, AffineClause.SemImplies A []) ∨
      ∃ C₁ C₂ D₁ D₂ : AffineClause K V, ∃ (e₁ e₂ : AffineLinearEq K V) (α β : K),
        (∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁) ∧ (∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂) ∧
        ∃ (t₁ : TreeResLin Γ C₁) (t₂ : TreeResLin Γ C₂),
          AffineClause.SemImplies (e₁.linComb α β e₂ :: (D₁ ++ D₂)) [] ∧
          t₁.leafCount + t₂.leafCount ≤ t.leafCount ∧
          t₁.UsesVarsIn U ∧ t₂.UsesVarsIn U ∧ e₁.coeffs.support ⊆ U ∧ e₂.coeffs.support ⊆ U
  | _, .axiomClause hC, _, hC_imp => Or.inl ⟨_, hC, hC_imp⟩
  | _, .taut hC, _, hC_imp => False.elim (AffineClause.sat_nil 0 (hC_imp 0 (hC 0)))
  | _, .semWeaken himp t, htU, hD_imp => peelSemWeaken t htU.2 (himp.trans hD_imp)
  | _, .resolve e₁ e₂ α β h₁ h₂ t₁ t₂, htU, hC_imp => let ⟨he₁, he₂, _, _, ht₁, ht₂⟩ := htU
      Or.inr ⟨_, _, _, _, e₁, e₂, α, β, h₁, h₂, t₁, t₂, hC_imp, le_rfl, ht₁, ht₂, he₁, he₂⟩

private theorem eq_zero_of_unsat_eq {e : AffineLinearEq K V} (hunsat : ∀ x : V → K, ¬ e.Sat x) :
    e.coeffs = 0 ∧ e.rhs ≠ 0 := by
  classical
  have hL : e.coeffs = 0 := by
    by_contra hne
    obtain ⟨v, hv⟩ : ∃ v : V, e.coeffs v ≠ 0 := by
      by_contra h0; push Not at h0; exact hne (Finsupp.ext h0)
    apply hunsat (fun w ↦ if w = v then e.rhs * (e.coeffs v)⁻¹ else 0)
    change e.coeffs.sum (fun w c ↦ c * (if w = v then e.rhs * (e.coeffs v)⁻¹ else 0)) = e.rhs
    rw [Finsupp.sum_eq_single v (fun w _ hw ↦ by simp [hw]) (fun _ ↦ by simp)]
    simp [mul_left_comm, mul_inv_cancel₀ hv]
  exact ⟨hL, fun hr ↦ hunsat 0 (by
    change e.coeffs.sum (fun _ c ↦ c * (0 : K)) = e.rhs; rw [hL, Finsupp.sum_zero_index]
    exact hr.symm)⟩

private theorem affineWidth_cons_const_le (r : K) (C : AffineClause K V) :
    AffineClause.affineWidth (AffineLinearEq.const r :: C) ≤ C.affineWidth := by
  rw [AffineClause.affineWidth_def, AffineClause.affineWidth_def]
  have := C.affineSpan_finiteDimensional; refine Submodule.finrank_mono ?_
  rw [AffineClause.affineSpan_def, AffineClause.affineSpan_def, Submodule.span_le]
  intro a ⟨e, he, ha⟩; exact (List.mem_cons.mp he).elim (fun h ↦ ha ▸ h ▸ Submodule.zero_mem _)
    fun h ↦ Submodule.subset_span ⟨e, h, ha⟩

private theorem affineWidth_le_of_subset_restrictByEq {L : V →₀ K} {c : K} {v₀ : V} {w : ℕ}
    (A C : AffineClause K V) (hAw : A.affineWidth + 1 ≤ w)
    (hC : ∀ f ∈ C, f ∈ A.map (·.restrictByEq L c v₀) ++ A) : C.affineWidth ≤ w := by
  let eqLc : AffineLinearEq K V := ⟨L, c⟩
  have hle : C.affineSpan ≤ (A ++ [eqLc]).affineSpan := by
    rw [AffineClause.affineSpan_def, AffineClause.affineSpan_def, Submodule.span_le]
    intro a ⟨f, hfC, ha⟩; exact (List.mem_append.mp (hC f hfC)).elim
      (fun hf ↦ let ⟨g, hgA, hgf⟩ := List.mem_map.mp hf; ha ▸ hgf ▸ Submodule.sub_mem _
        (Submodule.subset_span ⟨g, List.mem_append_left _ hgA, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨eqLc, List.mem_append_right _ List.mem_cons_self, rfl⟩)))
      fun hf ↦ Submodule.subset_span ⟨f, List.mem_append_left _ hf, ha⟩
  have hfin : (A ++ [eqLc]).affineWidth ≤ A.affineWidth + 1 := A.affineWidth_append_same_coeffs_le
    [eqLc] L fun f hf ↦ (List.mem_singleton.mp hf) ▸ rfl
  have := (A ++ [eqLc]).affineSpan_finiteDimensional
  rw [AffineClause.affineWidth_def]; rw [AffineClause.affineWidth_def] at hfin
  exact (Submodule.finrank_mono hle).trans (hfin.trans hAw)

private inductive SemDerivInWidth (Γ : Set (AffineClause K V)) (w : ℕ)
    (C : AffineClause K V) : Prop
  | mk (steps : List (AffineClause K V)) (deriv : SemanticResLinDeriv Γ steps)
      (mem : C ∈ Γ ∪ {X | X ∈ steps}) (width_le : ∀ X ∈ steps, AffineClause.affineWidth X ≤ w) :
      SemDerivInWidth Γ w C

private theorem SemDerivInWidth.of_mem {Γ : Set (AffineClause K V)} {w : ℕ} {C : AffineClause K V}
    (hC : C ∈ Γ) : SemDerivInWidth Γ w C :=
  ⟨[], .nil, Or.inl hC, fun _ h ↦ absurd h List.not_mem_nil⟩

private theorem SemDerivInWidth.semWeaken {Γ : Set (AffineClause K V)} {w : ℕ}
    {C D : AffineClause K V} (hC : SemDerivInWidth Γ w C) (himp : AffineClause.SemImplies C D)
    (hDw : AffineClause.affineWidth D ≤ w) : SemDerivInWidth Γ w D :=
  let ⟨st, hd, hm, hw⟩ := hC; ⟨D :: st, .step hd (.semWeaken hm himp),
    Or.inr List.mem_cons_self, fun X hX ↦ (List.mem_cons.mp hX).elim (fun h ↦ h ▸ hDw) (hw X)⟩

private theorem SemDerivInWidth.resolve {Γ : Set (AffineClause K V)} {w : ℕ}
    {C₁ C₂ : AffineClause K V} (D₁ D₂ : AffineClause K V) (e₁ e₂ : AffineLinearEq K V)
    (α β : K) (hC₁ : SemDerivInWidth Γ w C₁) (hC₂ : SemDerivInWidth Γ w C₂)
    (h₁ : ∀ e ∈ C₁, e = e₁ ∨ e ∈ D₁) (h₂ : ∀ e ∈ C₂, e = e₂ ∨ e ∈ D₂)
    (hRw : AffineClause.affineWidth (e₁.linComb α β e₂ :: (D₁ ++ D₂)) ≤ w) :
    SemDerivInWidth Γ w (e₁.linComb α β e₂ :: (D₁ ++ D₂)) :=
  let ⟨st₁, hd₁, hm₁, hw₁⟩ := hC₁; let ⟨st₂, hd₂, hm₂, hw₂⟩ := hC₂
  ⟨_ :: (st₂ ++ st₁), .step (hd₁.trans (hd₂.mono Set.subset_union_left))
    (.resolve e₁ e₂ α β (hm₁.elim Or.inl fun h ↦ Or.inr (List.mem_append_right _ h))
      (hm₂.elim Or.inl fun h ↦ Or.inr (List.mem_append_left _ h)) h₁ h₂),
    Or.inr List.mem_cons_self, fun X hX ↦ (List.mem_cons.mp hX).elim (fun h ↦ h ▸ hRw)
      fun h ↦ (List.mem_append.mp h).elim (hw₂ X) (hw₁ X)⟩

private theorem semDerivInWidth_of_deriv {Γ Δ : Set (AffineClause K V)} {w : ℕ}
    (hΔ : ∀ C ∈ Δ, SemDerivInWidth Γ w C) {steps : List (AffineClause K V)}
    (hd : SemanticResLinDeriv Δ steps) (hw : ∀ C ∈ steps, AffineClause.affineWidth C ≤ w) :
    ∀ C ∈ Δ ∪ {X | X ∈ steps}, SemDerivInWidth Γ w C := by induction hd with
  | nil => intro C hC; exact hC.elim (hΔ C) fun h ↦ absurd h List.not_mem_nil
  | @step _ D _ hst ih =>
    have ih' := ih fun C hC ↦ hw C (List.mem_cons_of_mem _ hC)
    have hDw := hw D List.mem_cons_self
    have hD : SemDerivInWidth Γ w D := by cases hst with
      | taut ht => exact ⟨[D], .step .nil (.taut ht), Or.inr List.mem_cons_self,
          fun _ hX ↦ (List.mem_singleton.mp hX) ▸ hDw⟩
      | semWeaken hA himp => exact (ih' _ hA).semWeaken himp hDw
      | @resolve _ _ D₁ D₂ e₁ e₂ α β hA₁ hA₂ h₁ h₂ =>
        exact (ih' _ hA₁).resolve D₁ D₂ e₁ e₂ α β (ih' _ hA₂) h₁ h₂ hDw
    intro C hC; exact hC.elim (fun h ↦ ih' C (Or.inl h))
      fun h ↦ (List.mem_cons.mp h).elim (fun h' ↦ h' ▸ hD) (fun h' ↦ ih' C (Or.inr h'))

private theorem semDerivInWidth_append_clause {Γ' : Set (AffineClause K V)} (L : V →₀ K)
    (Δ : AffineClause K V) (hΔ_same : ∀ e ∈ Δ, e.coeffs = L) {w : ℕ}
    {steps : List (AffineClause K V)} (hd : SemanticResLinDeriv Γ' steps)
    (hw : ∀ C ∈ steps, AffineClause.affineWidth C ≤ w) :
    ∀ C ∈ Γ' ∪ {X | X ∈ steps}, SemDerivInWidth ((fun A ↦ A ++ Δ) '' Γ') (w + 1) (C ++ Δ) := by
  induction hd with
  | nil => intro C hC; exact hC.elim (fun h ↦ .of_mem ⟨C, h, rfl⟩) fun h ↦ absurd h List.not_mem_nil
  | @step _ D _ hst ih =>
    have ih' := ih fun C hC ↦ hw C (List.mem_cons_of_mem _ hC)
    have hDΔ_w : AffineClause.affineWidth (D ++ Δ) ≤ w + 1 :=
      (AffineClause.affineWidth_append_same_coeffs_le D Δ L hΔ_same).trans
        (Nat.add_le_add_right (hw D List.mem_cons_self) 1)
    have hD_der : SemDerivInWidth ((fun A ↦ A ++ Δ) '' Γ') (w + 1) (D ++ Δ) := by
      cases hst with
      | taut ht => exact ⟨[D ++ Δ], .step .nil (.taut fun x ↦ (AffineClause.sat_append D Δ x).mpr
          (Or.inl (ht x))), Or.inr List.mem_cons_self,
          fun _ hX ↦ (List.mem_singleton.mp hX) ▸ hDΔ_w⟩
      | semWeaken hA himp => exact (ih' _ hA).semWeaken (fun x hx ↦
          (AffineClause.sat_append D Δ x).mpr (((AffineClause.sat_append _ Δ x).mp hx).elim
            (fun h ↦ Or.inl (himp x h)) Or.inr)) hDΔ_w
      | @resolve C₁ C₂ D₁ D₂ e₁ e₂ α β hA₁ hA₂ h₁ h₂ =>
        have hsub : ∀ {C₀ D₀} {e₀ : AffineLinearEq K V}, (∀ e ∈ C₀, e = e₀ ∨ e ∈ D₀) →
            ∀ e ∈ C₀ ++ Δ, e = e₀ ∨ e ∈ D₀ ++ Δ := fun h₀ e he ↦ (List.mem_append.mp he).elim
          (fun h ↦ (h₀ e h).elim Or.inl fun h' ↦ Or.inr (List.mem_append_left _ h'))
          fun h ↦ Or.inr (List.mem_append_right _ h)
        exact ((ih' _ hA₁).resolve (D₁ ++ Δ) (D₂ ++ Δ) e₁ e₂ α β (ih' _ hA₂) (hsub h₁) (hsub h₂)
          ((AffineClause.affineWidth_mono_subset fun _ he ↦ (List.mem_cons.mp he).elim
            (fun h ↦ h ▸ List.mem_append_left _ List.mem_cons_self) fun h ↦
              (List.mem_append.mp h).elim (fun h' ↦ (List.mem_append.mp h').elim (fun ha ↦
                List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ ha)))
                fun ha ↦ List.mem_append_right _ ha) fun h' ↦ (List.mem_append.mp h').elim
                (fun ha ↦ List.mem_append_left _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ ha))) fun ha ↦ List.mem_append_right _ ha).trans
            hDΔ_w)).semWeaken (fun x hx ↦ (AffineClause.sat_append _ Δ x).mpr
              (((AffineClause.sat_cons _ _ x).mp hx).elim
                (fun h ↦ Or.inl ⟨_, List.mem_cons_self, h⟩)
                fun h ↦ ((AffineClause.sat_append _ _ x).mp h).elim
                  (fun h' ↦ ((AffineClause.sat_append _ _ x).mp h').elim (fun ha ↦ Or.inl
                    (AffineClause.Sat.mono (fun _ he ↦ List.mem_cons_of_mem _
                      (List.mem_append_left _ he)) ha)) Or.inr)
                  fun h' ↦ ((AffineClause.sat_append _ _ x).mp h').elim (fun ha ↦ Or.inl
                    (AffineClause.Sat.mono (fun _ he ↦ List.mem_cons_of_mem _
                      (List.mem_append_right _ he)) ha)) Or.inr)) hDΔ_w
    exact fun C hC ↦ hC.elim (fun h ↦ ih' C (Or.inl h))
      fun h ↦ (List.mem_cons.mp h).elim (fun h' ↦ h' ▸ hD_der) (fun h' ↦ ih' C (Or.inr h'))

private theorem semDerivInWidth_elim_set [Fintype K] [DecidableEq K]
    {Γ : Set (AffineClause K V)} (L : V →₀ K) (c : K) {w : ℕ} (hw1 : 1 ≤ w)
    (hΔ : ∀ s : K, s ≠ c → SemDerivInWidth Γ w
      ((Finset.univ.erase s).toList.map fun t ↦ (⟨L, t⟩ : AffineLinearEq K V))) :
    ∀ (k : ℕ) (R : Finset K), R.card = k → R.Nonempty → R ⊆ Finset.univ.erase c →
      SemDerivInWidth Γ w ([⟨L, c⟩] ++
        (Finset.univ.erase c \ R).toList.map fun t ↦ (⟨L, t⟩ : AffineLinearEq K V)) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R hk hR_ne hR_sub
    let Goal : AffineClause K V :=
      [⟨L, c⟩] ++ (Finset.univ.erase c \ R).toList.map fun t ↦ (⟨L, t⟩ : AffineLinearEq K V)
    have hGw : Goal.affineWidth ≤ w := (AffineClause.affineWidth_same_coeffs_le_one Goal L
      fun _ he ↦ (List.mem_append.mp he).elim (fun h ↦ (List.mem_singleton.mp h) ▸ rfl)
        fun h ↦ (List.mem_map.mp h).elim fun _ ⟨_, ht⟩ ↦ ht ▸ rfl).trans hw1
    by_cases h1 : R.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨s, rfl⟩
      refine (hΔ s (Finset.mem_erase.mp (hR_sub (Finset.mem_singleton_self s))).1).semWeaken
        (fun x ⟨_, he, hsat⟩ ↦ let ⟨t, ht, hte⟩ := List.mem_map.mp he
          have hts : t ≠ s := (Finset.mem_erase.mp (Finset.mem_toList.mp ht)).1
          if htc : t = c then ⟨_, List.mem_append_left _ (htc ▸ List.mem_cons_self), hte ▸ hsat⟩
          else ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, Finset.mem_toList.mpr
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨htc, Finset.mem_univ _⟩,
              by simp [hts]⟩), rfl⟩), hte ▸ hsat⟩) hGw
    · have h2 : 2 ≤ R.card := by have := hR_ne.card_pos; omega
      rcases Finset.one_lt_card.mp h2 with ⟨s₁, hs₁, s₂, hs₂, hne⟩
      have hD₁ := ih _ (hk ▸ Finset.card_erase_lt_of_mem hs₁) (R.erase s₁) rfl
        ⟨s₂, Finset.mem_erase.mpr ⟨hne.symm, hs₂⟩⟩ ((Finset.erase_subset s₁ R).trans hR_sub)
      have hD₂ := ih _ (hk ▸ Finset.card_erase_lt_of_mem hs₂) (R.erase s₂) rfl
        ⟨s₁, Finset.mem_erase.mpr ⟨hne, hs₁⟩⟩ ((Finset.erase_subset s₂ R).trans hR_sub)
      have hsub_fn : ∀ s₀ : K, ∀ e ∈ [⟨L, c⟩] ++ (Finset.univ.erase c \ R.erase s₀).toList.map
          (fun t ↦ (⟨L, t⟩ : AffineLinearEq K V)), e = ⟨L, s₀⟩ ∨ e ∈ Goal := fun s₀ e he ↦
        (List.mem_append.mp he).elim (fun h ↦ Or.inr (List.mem_append_left _ h)) fun h ↦
          let ⟨t, ht, hte⟩ := List.mem_map.mp h
          have hsd := Finset.mem_sdiff.mp (Finset.mem_toList.mp ht)
          if hts : t = s₀ then Or.inl (hte ▸ hts ▸ rfl)
          else Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨t, Finset.mem_toList.mpr
            (Finset.mem_sdiff.mpr ⟨hsd.1, fun hR ↦ hsd.2 (Finset.mem_erase.mpr ⟨hts, hR⟩)⟩),
            hte⟩))
      have hres_eq : (⟨L, s₁⟩ : AffineLinearEq K V).linComb 1 (-1) ⟨L, s₂⟩ =
          AffineLinearEq.const (s₁ - s₂) := by
        ext <;> [rw [AffineLinearEq.linComb_coeffs, AffineLinearEq.const_coeffs];
          rw [AffineLinearEq.linComb_rhs, AffineLinearEq.const_rhs]] <;> simp [sub_eq_add_neg]
      have hres_w : AffineClause.affineWidth
          ((⟨L, s₁⟩ : AffineLinearEq K V).linComb 1 (-1) ⟨L, s₂⟩ :: (Goal ++ Goal)) ≤ w := by
        rw [hres_eq]; exact (affineWidth_cons_const_le (s₁ - s₂) (Goal ++ Goal)).trans
          ((AffineClause.affineWidth_mono_subset fun _ he ↦
            (List.mem_append.mp he).elim id id).trans hGw)
      exact (hD₁.resolve Goal Goal ⟨L, s₁⟩ ⟨L, s₂⟩ 1 (-1) hD₂ (hsub_fn s₁) (hsub_fn s₂)
        hres_w).semWeaken (fun x hx ↦ ((AffineClause.sat_cons _ _ x).mp hx).elim
          (fun h ↦ absurd ((AffineLinearEq.sat_const_iff (s₁ - s₂) x).mp (hres_eq ▸ h)).symm
            (sub_ne_zero.mpr hne))
          fun h ↦ ((AffineClause.sat_append Goal Goal x).mp h).elim id id) hGw

private theorem semDerivInWidth_derive_restrictByEq_of_unit {Γ : Set (AffineClause K V)}
    (L : V →₀ K) (c : K) (v₀ : V) {w : ℕ}
    (hunit : SemDerivInWidth Γ w [⟨L, c⟩]) (A : AffineClause K V) (hAw : A.affineWidth + 1 ≤ w) :
    ∀ (A₁ A₂ : AffineClause K V),
      SemDerivInWidth Γ w (A₁.map (·.restrictByEq L c v₀) ++ A₂) →
      (∀ g ∈ A₁, g ∈ A) → (∀ g ∈ A₂, g ∈ A) →
      SemDerivInWidth Γ w ((A₁ ++ A₂).map (·.restrictByEq L c v₀)) := by
  intro A₁ A₂; induction A₂ generalizing A₁ with
  | nil => intro hd _ _; simpa using hd
  | cons e A₂ ih =>
    intro hd hsub₁A hsub₂A; have heA := hsub₂A e List.mem_cons_self
    let eqLc : AffineLinearEq K V := ⟨L, c⟩; let lam : K := -(e.coeffs v₀ * (L v₀)⁻¹)
    let D₁ : AffineClause K V := A₁.map (·.restrictByEq L c v₀) ++ A₂
    have hlin : e.linComb 1 lam eqLc = e.restrictByEq L c v₀ := by
      ext
      · change (1 • e.coeffs + lam • L) _ = (e.coeffs - (e.coeffs v₀ * (L v₀)⁻¹) • L) _
        simp [lam, sub_eq_add_neg]
      · rw [AffineLinearEq.linComb_rhs]; change 1 * e.rhs + lam * c = e.rhs - _
        simp [lam, sub_eq_add_neg]
    let target : AffineClause K V := (A₁ ++ [e]).map (·.restrictByEq L c v₀) ++ A₂
    have hres := hd.resolve D₁ [] e eqLc 1 lam hunit
      (fun _ hf ↦ (List.mem_append.mp hf).elim (fun h ↦ Or.inr (List.mem_append_left _ h))
        (fun h ↦ (List.mem_cons.mp h).elim Or.inl fun h' ↦ Or.inr (List.mem_append_right _ h')))
      (fun _ hf ↦ Or.inl (List.mem_singleton.mp hf)) (by
        rw [List.append_nil, hlin]; exact affineWidth_le_of_subset_restrictByEq A _ hAw fun f hf ↦
          (List.mem_cons.mp hf).elim
            (fun h ↦ h ▸ List.mem_append_left _ (List.mem_map.mpr ⟨e, heA, rfl⟩))
            fun hf' ↦ (List.mem_append.mp hf').elim (fun h ↦ (List.mem_map.mp h).elim
              fun g ⟨hg, h'⟩ ↦ List.mem_append_left _ (List.mem_map.mpr ⟨g, hsub₁A g hg, h'⟩))
              fun h ↦ List.mem_append_right _ (hsub₂A f (List.mem_cons_of_mem _ h)))
    have hstep : SemDerivInWidth Γ w target := hres.semWeaken (fun x ⟨_, hf, hsat⟩ ↦ by
      rw [List.append_nil] at hf; exact (List.mem_cons.mp hf).elim
        (fun hfe ↦ ⟨_, List.mem_append.mpr (Or.inl (List.mem_map.mpr
          ⟨e, List.mem_append.mpr (Or.inr List.mem_cons_self), rfl⟩)), hlin ▸ hfe ▸ hsat⟩)
        fun hf' ↦ (List.mem_append.mp hf').elim (fun h ↦ (List.mem_map.mp h).elim fun g ⟨hg, h'⟩ ↦
          ⟨_, List.mem_append.mpr (Or.inl (List.mem_map.mpr
            ⟨g, List.mem_append.mpr (Or.inl hg), h'⟩)), hsat⟩)
          fun h ↦ ⟨_, List.mem_append.mpr (Or.inr h), hsat⟩)
      (affineWidth_le_of_subset_restrictByEq A target hAw fun f hf ↦
        (List.mem_append.mp hf).elim (fun h ↦ (List.mem_map.mp h).elim fun g ⟨hg, h'⟩ ↦
          (List.mem_append.mp hg).elim (fun h1 ↦ List.mem_append_left _
            (List.mem_map.mpr ⟨g, hsub₁A g h1, h'⟩))
            fun h2 ↦ List.mem_append_left _
              (List.mem_map.mpr ⟨e, heA, (List.mem_singleton.mp h2) ▸ h'⟩))
          fun h ↦ List.mem_append_right _ (hsub₂A f (List.mem_cons_of_mem _ h)))
    simpa only [List.append_assoc, List.singleton_append] using ih (A₁ ++ [e]) hstep
      (fun g hg ↦ (List.mem_append.mp hg).elim (hsub₁A g) fun h ↦ (List.mem_singleton.mp h) ▸ heA)
      fun g hg ↦ hsub₂A g (List.mem_cons_of_mem _ hg)

private theorem bsw_split_step [Finite K] [DecidableEq V]
    {Γ : Set (AffineClause K V)} {U : Finset V} {w₀ b' : ℕ} (hΓ : ∀ C ∈ Γ, C.affineWidth ≤ w₀)
    (L : V →₀ K) (c d : K) (hcd : c ≠ d) (hL_ne : L ≠ 0) (hL_supp : L.support ⊆ U)
    (t_small : TreeResLin Γ [⟨L, c⟩]) (t_other : TreeResLin Γ [⟨L, d⟩])
    (ht_small : t_small.UsesVarsIn U) (ht_other : t_other.UsesVarsIn U)
    (hle_small : t_small.leafCount < 2 ^ (b' + 1)) (hle_other : t_other.leafCount < 2 ^ (b' + 2))
    (ihU : ∀ v₀ ∈ U, ∀ (b_sub : ℕ) (Γ_sub : Set (AffineClause K V)) (t_sub : TreeResLin Γ_sub []),
      (∀ C ∈ Γ_sub, C.affineWidth ≤ w₀) → t_sub.UsesVarsIn (U.erase v₀) →
      t_sub.leafCount < 2 ^ (b_sub + 1) → SemanticResLinRefutableInWidth Γ_sub (w₀ + b_sub)) :
    SemanticResLinRefutableInWidth Γ (w₀ + (b' + 1)) := by
  classical
  have := Fintype.ofFinite K
  rcases Finsupp.support_nonempty_iff.mpr hL_ne with ⟨v₀, hv₀_mem⟩
  have hv₀U := hL_supp hv₀_mem; have hv₀ : L v₀ ≠ 0 := Finsupp.mem_support_iff.mp hv₀_mem
  have hrestrict_imp : ∀ s a : K, s ≠ a →
      AffineClause.SemImplies (AffineClause.restrictByEq [⟨L, a⟩] L s v₀) [] := by
    intro s a hsa x ⟨_, he, hsat⟩
    have he'' : _ ∈ ([⟨L, a⟩] : AffineClause K V).map (·.restrictByEq L s v₀) := he
    rcases List.mem_map.mp he'' with ⟨e', he', rfl⟩; rcases List.mem_singleton.mp he' with rfl
    have heq : (⟨L, a⟩ : AffineLinearEq K V).restrictByEq L s v₀ =
        AffineLinearEq.const (a - s) := by
      ext
      · change (L - (L v₀ * (L v₀)⁻¹) • L) _ = 0
        rw [mul_inv_cancel₀ hv₀, one_smul, sub_self, Finsupp.coe_zero, Pi.zero_apply]
      · rw [AffineLinearEq.const_rhs]; change a - (L v₀ * (L v₀)⁻¹) * s = a - s
        rw [mul_inv_cancel₀ hv₀, one_mul]
    exact False.elim (sub_ne_zero.mpr hsa.symm
      ((AffineLinearEq.sat_const_iff (a - s) x).mp (heq ▸ hsat)).symm)
  have ih_restrict : ∀ s a : K, s ≠ a → ∀ (t_a : TreeResLin Γ [⟨L, a⟩]) (b_s : ℕ),
      t_a.UsesVarsIn U → t_a.leafCount < 2 ^ (b_s + 1) →
      SemanticResLinRefutableInWidth ((fun A ↦ A.restrictByEq L s v₀) '' Γ) (w₀ + b_s) :=
    fun s a hsa t_a b_s ht_a hle_a ↦ ihU v₀ hv₀U b_s _
      (.semWeaken (hrestrict_imp s a hsa) (t_a.restrictByEq L s v₀ hv₀))
      (fun _ ⟨A, hA, h⟩ ↦ h ▸ (A.affineWidth_restrictByEq_le L s v₀).trans (hΓ A hA))
      ⟨fun _ h ↦ absurd h List.not_mem_nil,
        t_a.usesVarsIn_restrictByEq L s v₀ hv₀ ht_a hL_supp⟩ (by simpa using hle_a)
  have hΔ_derivable : ∀ s : K, s ≠ c → SemDerivInWidth Γ (w₀ + (b' + 1))
      ((Finset.univ.erase s).toList.map fun t ↦ (⟨L, t⟩ : AffineLinearEq K V)) := by
    intro s hsc
    rcases ih_restrict s c hsc t_small b' ht_small hle_small with ⟨_, hd_s, hmem_s, hw_s⟩
    let Δ_s : AffineClause K V :=
      (Finset.univ.erase s).toList.map fun t ↦ (⟨L, t⟩ : AffineLinearEq K V)
    have hΔ_same : ∀ e ∈ Δ_s, e.coeffs = L := fun _ he ↦
      (List.mem_map.mp he).elim fun _ ⟨_, h⟩ ↦ h ▸ rfl
    have h_app := semDerivInWidth_append_clause L Δ_s hΔ_same hd_s hw_s [] (by simpa using hmem_s)
    rw [List.nil_append] at h_app; rcases h_app with ⟨_, hd_c, hm_c, hw_c⟩
    exact semDerivInWidth_of_deriv (by
      rintro C' ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      have hAw : AffineClause.affineWidth (A.restrictByEq L s v₀ ++ Δ_s) ≤ w₀ + (b' + 1) := by
        have := A.affineWidth_restrictByEq_le L s v₀; have := hΓ A hA
        have := (A.restrictByEq L s v₀).affineWidth_append_same_coeffs_le Δ_s L hΔ_same; omega
      exact (SemDerivInWidth.of_mem hA).semWeaken (fun x hxA ↦ (AffineClause.sat_append _ Δ_s x).mpr
        (by by_cases hxs : (⟨L, s⟩ : AffineLinearEq K V).Sat x
            · exact Or.inl ((AffineClause.sat_restrictByEq_iff_of_sat A L s v₀ hxs).mpr hxA)
            · exact Or.inr ⟨⟨L, (⟨L, 0⟩ : AffineLinearEq K V).evalLinear x⟩, List.mem_map.mpr
                ⟨_, Finset.mem_toList.mpr (Finset.mem_erase.mpr
                  ⟨fun heq ↦ hxs heq, Finset.mem_univ _⟩), rfl⟩, rfl⟩)) hAw)
      hd_c (fun X hX ↦ (hw_c X hX).trans (by omega)) Δ_s hm_c
  have hunit : SemDerivInWidth Γ (w₀ + (b' + 1)) [⟨L, c⟩] := by
    obtain ⟨s, hs⟩ := exists_ne c
    simpa [sdiff_self, Finset.bot_eq_empty] using semDerivInWidth_elim_set L c (by omega)
      hΔ_derivable (Finset.univ.erase c).card (Finset.univ.erase c) rfl
      ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩⟩ Finset.Subset.rfl
  rcases ih_restrict c d hcd t_other (b' + 1) ht_other hle_other with ⟨_, hd_c, hmem_c, hw_c⟩
  rcases semDerivInWidth_of_deriv (by
      rintro C' ⟨A, hA, rfl⟩
      have h_der := semDerivInWidth_derive_restrictByEq_of_unit L c v₀ hunit A
        (by have := hΓ A hA; omega) [] A (SemDerivInWidth.of_mem hA)
        (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ h
      rwa [List.nil_append] at h_der)
    hd_c hw_c [] (by simpa using hmem_c) with ⟨st, hd, hm, hw⟩
  exact ⟨st, hd, by simpa using hm, hw⟩

private theorem linComb_unsat_equiv {e₁ e₂ : AffineLinearEq K V} {α β : K}
    (hlc0 : α • e₁.coeffs + β • e₂.coeffs = 0) (hlc_rhs : α * e₁.rhs + β * e₂.rhs ≠ 0)
    (hL₁ : e₁.coeffs ≠ 0) (hL₂ : e₂.coeffs ≠ 0) :
    let b₂' := -(β * α⁻¹ * e₂.rhs)
    e₁.rhs ≠ b₂' ∧ AffineClause.SemImplies [e₂] [⟨e₁.coeffs, b₂'⟩] := by
  have hα0 : α ≠ 0 := fun h ↦ by
    have hβL : β • e₂.coeffs = 0 := by simpa [h] using hlc0
    have hβr : β * e₂.rhs ≠ 0 := by simpa [h] using hlc_rhs
    exact hL₂ ((smul_eq_zero.mp hβL).resolve_left fun h' ↦ hβr (by simp [h']))
  have hβ0 : β ≠ 0 := fun h ↦ hL₁ ((smul_eq_zero.mp (by simpa [h] using hlc0)).resolve_left hα0)
  have hL₂_eq : e₂.coeffs = -(α * β⁻¹) • e₁.coeffs := by
    have h1 : β • e₂.coeffs = -(α • e₁.coeffs) :=
      eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hlc0)
    calc e₂.coeffs = β⁻¹ • (β • e₂.coeffs) := by simp [inv_smul_smul₀ hβ0]
      _ = -(α * β⁻¹) • e₁.coeffs := by rw [h1, smul_neg, smul_smul]; simp [mul_comm]
  refine ⟨fun heq ↦ hlc_rhs (by rw [show α * e₁.rhs = -(β * e₂.rhs) by
    rw [heq]; field_simp [hα0]]; ring), fun x ⟨_, he, hsat⟩ ↦ ?_⟩
  rw [List.mem_singleton.mp he] at hsat; refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  have hev : e₂.evalLinear x = -(α * β⁻¹) * (⟨e₁.coeffs, 0⟩ : AffineLinearEq K V).evalLinear x := by
    change e₂.coeffs.sum (fun v c ↦ c * x v) = _
    rw [hL₂_eq, show -(α * β⁻¹) • e₁.coeffs = (-(α * β⁻¹)) • e₁.coeffs from rfl,
      Finsupp.sum_smul_index' (h := fun v c ↦ c * x v) (fun _ ↦ zero_mul _)]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]; rfl
  have hsat' : e₂.evalLinear x = e₂.rhs := hsat; rw [hev] at hsat'
  change (⟨e₁.coeffs, 0⟩ : AffineLinearEq K V).evalLinear x = -(β * α⁻¹ * e₂.rhs)
  rw [← hsat']; field_simp [hα0, hβ0]

private theorem semanticResLinRefutableInWidth_of_activeVars_leafCount_lt [Finite K] :
    ∀ (n m : ℕ) (U : Finset V), U.card = n →
      ∀ (b w₀ : ℕ) (Γ : Set (AffineClause K V)) (t : TreeResLin Γ []),
        t.leafCount = m → (∀ C ∈ Γ, C.affineWidth ≤ w₀) → t.UsesVarsIn U →
        t.leafCount < 2 ^ (b + 1) → SemanticResLinRefutableInWidth Γ (w₀ + b) := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro m; induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro U hU b w₀ Γ t _ hΓ htU ht_leaf
      rcases t.peelSemWeaken htU (AffineClause.SemImplies.refl []) with
        ⟨A, hA, hA_imp⟩ | ⟨C₁, C₂, D₁, D₂, e₁, e₂, α, β, h₁, h₂, t₁, t₂,
          hC_imp, hleaf, ht₁, ht₂, he₁, he₂⟩
      · exact ⟨[[]], .step .nil (.semWeaken (Or.inl hA) hA_imp), Or.inr List.mem_cons_self,
          fun _ hX ↦ (List.mem_singleton.mp hX) ▸ by simp⟩
      · have hb_ne : b ≠ 0 := fun hb0 ↦ by
          subst hb0; have := t₁.one_le_leafCount; have := t₂.one_le_leafCount
          simp only [Nat.zero_add, pow_one] at ht_leaf; omega
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb_ne
        have hC₁_imp : C₁.SemImplies [e₁] := fun x ⟨e, heC₁, hs⟩ ↦ (h₁ e heC₁).elim
          (fun h ↦ ⟨e, List.mem_singleton.mpr h, hs⟩) fun h ↦ False.elim (AffineClause.sat_nil x
            (hC_imp x ⟨e, List.mem_cons_of_mem _ (List.mem_append_left _ h), hs⟩))
        have hC₂_imp : C₂.SemImplies [e₂] := fun x ⟨e, heC₂, hs⟩ ↦ (h₂ e heC₂).elim
          (fun h ↦ ⟨e, List.mem_singleton.mpr h, hs⟩) fun h ↦ False.elim (AffineClause.sat_nil x
            (hC_imp x ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ h), hs⟩))
        obtain ⟨hlc0, hlc_rhs⟩ := eq_zero_of_unsat_eq (e := e₁.linComb α β e₂)
          fun x hx ↦ AffineClause.sat_nil x (hC_imp x ⟨_, List.mem_cons_self, hx⟩)
        simp only [AffineLinearEq.linComb_coeffs, AffineLinearEq.linComb_rhs] at hlc0 hlc_rhs
        have ht₁_lt : t₁.leafCount < m := by have := t₂.one_le_leafCount; omega
        have ht₂_lt : t₂.leafCount < m := by have := t₁.one_le_leafCount; omega
        have h_unsat_step : ∀ {C : AffineClause K V} (e : AffineLinearEq K V),
            e.coeffs = 0 → e.rhs ≠ 0 → C.SemImplies [e] → (t' : TreeResLin Γ C) →
            t'.leafCount < m → t'.UsesVarsIn U → e.coeffs.support ⊆ U →
            SemanticResLinRefutableInWidth Γ (w₀ + (b' + 1)) :=
          fun {C} e hec her hCe t' lt' u' heU ↦
            let t_bot : TreeResLin Γ [] := .semWeaken (fun x ⟨_, hf, hs⟩ ↦ False.elim (her (by
              rw [List.mem_singleton.mp hf] at hs
              change e.coeffs.sum (fun v c ↦ c * x v) = e.rhs at hs
              rw [hec, Finsupp.sum_zero_index] at hs; exact hs.symm))) (.semWeaken hCe t')
            ihm t_bot.leafCount lt' U hU (b' + 1) w₀ Γ t_bot rfl hΓ
              ⟨fun _ h ↦ absurd h List.not_mem_nil,
                ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ heU, u'⟩⟩ (lt_of_lt_of_le lt' (by omega))
        by_cases hL₁ : e₁.coeffs = 0
        · by_cases hb₁ : e₁.rhs = 0
          · have hβL : β • e₂.coeffs = 0 := by simpa [hL₁] using hlc0
            have hβr : β * e₂.rhs ≠ 0 := by simpa [hb₁] using hlc_rhs
            exact h_unsat_step e₂ ((smul_eq_zero.mp hβL).resolve_left fun h ↦ hβr (by simp [h]))
              (fun h ↦ hβr (by simp [h])) hC₂_imp t₂ ht₂_lt ht₂ he₂
          · exact h_unsat_step e₁ hL₁ hb₁ hC₁_imp t₁ ht₁_lt ht₁ he₁
        · by_cases hL₂ : e₂.coeffs = 0
          · by_cases hb₂ : e₂.rhs = 0
            · have hαL : α • e₁.coeffs = 0 := by simpa [hL₂] using hlc0
              have hαr : α * e₁.rhs ≠ 0 := by simpa [hb₂] using hlc_rhs
              exact absurd ((smul_eq_zero.mp hαL).resolve_left fun h ↦ hαr (by simp [h])) hL₁
            · exact h_unsat_step e₂ hL₂ hb₂ hC₂_imp t₂ ht₂_lt ht₂ he₂
          · obtain ⟨hb_ne, he₂_imp⟩ := linComb_unsat_equiv hlc0 hlc_rhs hL₁ hL₂
            let L := e₁.coeffs; let b₁ := e₁.rhs; let b₂' := -(β * α⁻¹ * e₂.rhs)
            let t₁' : TreeResLin Γ [⟨L, b₁⟩] := .semWeaken hC₁_imp t₁
            let t₂' : TreeResLin Γ [⟨L, b₂'⟩] := .semWeaken (hC₂_imp.trans he₂_imp) t₂
            have hsum_lt : t₁'.leafCount + t₂'.leafCount < 2 ^ (b' + 2) :=
              lt_of_le_of_lt (by simpa [t₁', t₂'] using hleaf) ht_leaf
            have hpow : 2 ^ (b' + 2) = 2 ^ (b' + 1) + 2 ^ (b' + 1) := by ring
            have ihU' : ∀ v₀ ∈ U, ∀ (b_sub : ℕ) (Γ_sub : Set (AffineClause K V))
                (t_sub : TreeResLin Γ_sub []), (∀ C ∈ Γ_sub, C.affineWidth ≤ w₀) →
                t_sub.UsesVarsIn (U.erase v₀) → t_sub.leafCount < 2 ^ (b_sub + 1) →
                SemanticResLinRefutableInWidth Γ_sub (w₀ + b_sub) := fun v₀ hv₀U _ _ t_s ↦
              ihn (U.erase v₀).card (hU ▸ Finset.card_erase_lt_of_mem hv₀U) t_s.leafCount
                (U.erase v₀) rfl _ w₀ _ t_s rfl
            by_cases hsmall : t₁'.leafCount < 2 ^ (b' + 1)
            · exact bsw_split_step hΓ L b₁ b₂' hb_ne hL₁ he₁ t₁' t₂'
                ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ he₁, ht₁⟩
                ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ he₁, ht₂⟩ hsmall (by omega) ihU'
            · exact bsw_split_step hΓ L b₂' b₁ hb_ne.symm hL₁ he₁ t₂' t₁'
                ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ he₁, ht₂⟩
                ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ he₁, ht₁⟩ (by omega) (by omega) ihU'

/-- **Finite-field tree-like affine width–size upper bound**. -/
theorem exists_semanticResLinRefutableInWidth_of_treeResLin_leafCount_lt [Finite K] [Finite V]
    {Γ : Set (AffineClause K V)} {w₀ b : ℕ} (hΓ : ∀ C ∈ Γ, C.affineWidth ≤ w₀)
    (t : TreeResLin Γ []) (ht : t.leafCount < 2 ^ (b + 1)) :
    SemanticResLinRefutableInWidth Γ (w₀ + b) := by
  classical
  have := Fintype.ofFinite V
  exact semanticResLinRefutableInWidth_of_activeVars_leafCount_lt
    (Finset.univ : Finset V).card t.leafCount Finset.univ rfl b w₀ Γ t rfl hΓ
    t.usesVarsIn_univ ht

/-- **Finite-field tree-like affine width–size lower bound (leaf count)**. -/
theorem two_pow_sub_le_treeResLin_leafCount [Finite K] [Finite V]
    {Γ : Set (AffineClause K V)} {w₀ w : ℕ} (hΓ : ∀ C ∈ Γ, C.affineWidth ≤ w₀)
    (hnref : ¬ SemanticResLinRefutableInWidth Γ w) (t : TreeResLin Γ []) :
    2 ^ (w - w₀) ≤ t.leafCount := by
  by_cases hle : w₀ ≤ w
  · have hnotlt : ¬ t.leafCount < 2 ^ ((w - w₀) + 1) := fun hlt ↦ hnref (by
      simpa [Nat.add_sub_of_le hle] using
        exists_semanticResLinRefutableInWidth_of_treeResLin_leafCount_lt hΓ t hlt)
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)).trans (Nat.le_of_not_lt hnotlt)
  · rw [show w - w₀ = 0 by omega, pow_zero]; exact t.one_le_leafCount

theorem two_pow_sub_le_treeResLin_size [Finite K] [Finite V]
    {Γ : Set (AffineClause K V)} {w₀ w : ℕ} (hΓ : ∀ C ∈ Γ, C.affineWidth ≤ w₀)
    (hnref : ¬ SemanticResLinRefutableInWidth Γ w) (t : TreeResLin Γ []) :
    2 ^ (w - w₀) ≤ t.size :=
      (two_pow_sub_le_treeResLin_leafCount hΓ hnref t).trans t.leafCount_le_size

theorem two_pow_sub_le_syntacticTreeResLin_leafCount [Finite K] [Finite V]
    {Γ : Set (AffineClause K V)} {w₀ w : ℕ} (hΓ : ∀ C ∈ Γ, C.affineWidth ≤ w₀)
    (hnref : ¬ SemanticResLinRefutableInWidth Γ w) (t : SyntacticTreeResLin Γ []) :
    2 ^ (w - w₀) ≤ t.leafCount := by
  rw [← t.leafCount_toSemantic]; exact two_pow_sub_le_treeResLin_leafCount hΓ hnref t.toSemantic

theorem two_pow_sub_le_syntacticTreeResLin_size [Finite K] [Finite V]
    {Γ : Set (AffineClause K V)} {w₀ w : ℕ} (hΓ : ∀ C ∈ Γ, C.affineWidth ≤ w₀)
    (hnref : ¬ SemanticResLinRefutableInWidth Γ w) (t : SyntacticTreeResLin Γ []) :
    2 ^ (w - w₀) ≤ t.size :=
  (two_pow_sub_le_syntacticTreeResLin_leafCount hΓ hnref t).trans t.leafCount_le_size

theorem two_pow_sub_le_treeResLin_leafCount_zmod (p : ℕ) [Fact p.Prime] [Finite V]
    {Γ : Set (AffineClause (ZMod p) V)} {w₀ w : ℕ} (hΓ : ∀ C ∈ Γ, C.affineWidth ≤ w₀)
    (hnref : ¬ SemanticResLinRefutableInWidth Γ w) (t : TreeResLin Γ []) :
    2 ^ (w - w₀) ≤ t.leafCount := two_pow_sub_le_treeResLin_leafCount hΓ hnref t
end WidthSizeTradeoff

section Examples
private theorem zmod3_treeResLin_and_delayer_witness :
    let c1 : AffineClause (ZMod 3) (Fin 1) := [AffineLinearEq.ofVar 0 0, AffineLinearEq.ofVar 0 1]
    let c2 : AffineClause (ZMod 3) (Fin 1) := [AffineLinearEq.ofVar 0 1, AffineLinearEq.ofVar 0 2]
    let c3 : AffineClause (ZMod 3) (Fin 1) := [AffineLinearEq.ofVar 0 2, AffineLinearEq.ofVar 0 0]
    let Γ : Set (AffineClause (ZMod 3) (Fin 1)) := {c1, c2, c3}
    Nonempty (SyntacticTreeResLin Γ []) ∧
      AffineSubspaceFalsifies (affineSliceEq ⊤ (Finsupp.single 0 1) (2 : ZMod 3)) c1 ∧
      ∀ t : SyntacticTreeResLin Γ [], 2 ≤ t.leafCount := by
  intro c1 c2 c3 Γ
  refine ⟨nonempty_syntacticTreeResLin_of_not_satisfiableSet fun ⟨x, hx⟩ ↦ by
    have hs : ∀ a b : ZMod 3, AffineClause.Sat
        [AffineLinearEq.ofVar (0 : Fin 1) a, AffineLinearEq.ofVar 0 b] x → x 0 = a ∨ x 0 = b :=
      fun a b ⟨_, he, hes⟩ ↦ (List.mem_cons.mp he).elim
        (fun h ↦ Or.inl (by rw [h] at hes; simpa [AffineLinearEq.sat_ofVar_iff] using hes))
        fun h ↦ Or.inr (by
          rw [List.mem_singleton.mp h] at hes; simpa [AffineLinearEq.sat_ofVar_iff] using hes)
    have h1 := hs 0 1 (hx c1 (Or.inl rfl)); have h2 := hs 1 2 (hx c2 (Or.inr (Or.inl rfl)))
    have h3 := hs 2 0 (hx c3 (Or.inr (Or.inr rfl)))
    have hv : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by generalize x 0 = a; fin_cases a <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    rcases hv with h0 | h0 | h0
    · rcases h2 with h2 | h2 <;> simp only [h0] at h2 <;> exact absurd h2 (by decide)
    · rcases h3 with h3 | h3 <;> simp only [h0] at h3 <;> exact absurd h3 (by decide)
    · rcases h1 with h1 | h1 <;> simp only [h0] at h1 <;> exact absurd h1 (by decide),
    fun x hx ⟨_, he, hes⟩ ↦ by
      have hx0 : x 0 = 2 := (AffineLinearEq.sat_ofVar_iff (0 : Fin 1) (2 : ZMod 3) x).mp
        ((mem_affineSliceEq_iff ⊤ (Finsupp.single 0 1) 2 x).mp hx).2
      rcases List.mem_cons.mp he with rfl | he
      · simp only [AffineLinearEq.sat_ofVar_iff, hx0] at hes; exact absurd hes (by decide)
      · simp only [List.mem_singleton.mp he, AffineLinearEq.sat_ofVar_iff, hx0] at hes
        exact absurd hes (by decide),
    fun t ↦ by
      let strat : AffineDelayerStrategy (ZMod 3) (Fin 1) := ⟨fun _ _ b ↦ .branch (b + 1)
        fun h ↦ (one_ne_zero : (1 : ZMod 3) ≠ 0) (by linear_combination h)⟩
      have hnf : ∀ C ∈ Γ, ¬ AffineSubspaceFalsifies
          (⊤ : AffineSubspace (ZMod 3) (Fin 1 → ZMod 3)) C := fun C hC hf ↦ by
        rcases hC with rfl | rfl | rfl
        · exact hf (fun _ ↦ 0) (AffineSubspace.mem_top _ _ _) ⟨_, List.mem_cons_self, by simp⟩
        · exact hf (fun _ ↦ 1) (AffineSubspace.mem_top _ _ _) ⟨_, List.mem_cons_self, by simp⟩
        · exact hf (fun _ ↦ 2) (AffineSubspace.mem_top _ _ _) ⟨_, List.mem_cons_self, by simp⟩
      have hw : DelayerWins strat Γ ⊤ 1 :=
        .succ ⟨0, AffineSubspace.mem_top _ _ 0⟩ hnf (fun _ _ _ _ h ↦ by cases h)
          (fun _ hnc b _ _ _ ↦ .zero (affineSliceEq_nonempty_of_isNonConstantOn hnc b))
          (fun _ hnc _ c _ _ ↦ .zero (affineSliceEq_nonempty_of_isNonConstantOn hnc c))
      simpa using t.two_pow_le_leafCount_of_delayerWins_top hw⟩
end Examples
end ProofComplexity
end PaperLib
