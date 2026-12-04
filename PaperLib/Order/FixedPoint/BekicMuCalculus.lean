module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
public import PaperLib.Computability.Automata.ParityGame.Defs

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Order.SuccPred.Limit
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Bekić Simultaneous Fixed Points, Rolling Rules, Modal μ-Calculus, and Emerson–Jutla Evaluation

This module develops fixed-point calculus on complete lattices and complete Boolean algebras
together with Kozen's modal μ-calculus and Emerson–Jutla's parity-game evaluation theorem,
all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Order.FixedPoint.bekicInnerLfp`,
  `PaperLib.Order.FixedPoint.bekicReducedLfp`,
  `PaperLib.Order.FixedPoint.bekicInnerLfpFst`,
  `PaperLib.Order.FixedPoint.bekicReducedLfpSnd`,
  `PaperLib.Order.FixedPoint.bekicInnerGfp`,
  `PaperLib.Order.FixedPoint.bekicReducedGfp`: inner and reduced unary operators for
  simultaneous least and greatest fixed-point elimination on product complete lattices.
* `PaperLib.Order.FixedPoint.diagHom`,
  `PaperLib.Order.FixedPoint.curryLfp`,
  `PaperLib.Order.FixedPoint.curryGfp`: diagonal and curried fixed-point operators.
* `PaperLib.Order.FixedPoint.complDualOp`: complement-dual monotone operator
  `x ↦ (f xᶜ)ᶜ` on a complete Boolean algebra.
* `PaperLib.Order.FixedPoint.KripkeFrame`,
  `PaperLib.Order.FixedPoint.MuFormula`,
  `PaperLib.Order.FixedPoint.envUpdate`,
  `PaperLib.Order.FixedPoint.evalFormulaHom`,
  `PaperLib.Order.FixedPoint.evalFormula`,
  `PaperLib.Order.FixedPoint.dualFormula`,
  `PaperLib.Order.FixedPoint.alternationDepthAux`,
  `PaperLib.Order.FixedPoint.alternationDepth`: Kripke frames, positive-normal-form
  modal μ-calculus formulas, denotational semantics, syntactic De Morgan duality, and alternation
  depth.
* `PaperLib.Order.FixedPoint.cpreEve`,
  `PaperLib.Order.FixedPoint.cpreAdam`,
  `PaperLib.Order.FixedPoint.parityMuBody`,
  `PaperLib.Order.FixedPoint.parityMuEvalAuxHom`,
  `PaperLib.Order.FixedPoint.parityMuEvalAux`,
  `PaperLib.Order.FixedPoint.parityMuEval`: controllable predecessors and alternating
  `ν`/`μ` parity-game evaluation.

## Main results

* `PaperLib.Order.FixedPoint.bekicLemma_simultaneousLfp_nestedElimination`,
  `PaperLib.Order.FixedPoint.bekicLemma_simultaneousLfp_symm`,
  `PaperLib.Order.FixedPoint.bekicLemma_simultaneousGfp_nestedElimination`: Bekić
  elimination reducing simultaneous least and greatest fixed points on `L × M` to nested unary
  fixed points via Park induction and coinduction.
* `PaperLib.Order.FixedPoint.rollingRule_lfp`,
  `PaperLib.Order.FixedPoint.rollingRule_gfp`,
  `PaperLib.Order.FixedPoint.diagonalRule_lfp`,
  `PaperLib.Order.FixedPoint.diagonalRule_gfp`,
  `PaperLib.Order.FixedPoint.unfoldRule_lfp`,
  `PaperLib.Order.FixedPoint.unfoldRule_gfp`,
  `PaperLib.Order.FixedPoint.squareRule_lfp`,
  `PaperLib.Order.FixedPoint.squareRule_gfp`,
  `PaperLib.Order.FixedPoint.iterateRule_lfp`,
  `PaperLib.Order.FixedPoint.galoisFusion_lfp`,
  `PaperLib.Order.FixedPoint.galoisFusion_gfp`,
  `PaperLib.Order.FixedPoint.rollingDiagonalRule_muComposition_shift_simp`: rolling,
  diagonal, unfolding/shift, squaring, positive-iterate, and Galois fusion laws.
* `PaperLib.Order.FixedPoint.complDualOp_lfp`,
  `PaperLib.Order.FixedPoint.complDualOp_gfp`,
  `PaperLib.Order.FixedPoint.lfpApprox_complDualOp_compl`,
  `PaperLib.Order.FixedPoint.gfpApprox_complDualOp_compl`,
  `PaperLib.Order.FixedPoint.iterate_card_bot_eq_lfp`,
  `PaperLib.Order.FixedPoint.iterate_card_top_eq_gfp`: De Morgan duality for fixed
  points and transfinite ordinal approximants, and finite-lattice stabilization bounds.
* `PaperLib.Order.FixedPoint.evalFormula_dualFormula`,
  `PaperLib.Order.FixedPoint.alternationDepth_dualFormula`: semantic De Morgan duality
  and alternation-depth invariance for Kozen's modal μ-calculus.
* `PaperLib.Order.FixedPoint.emersonJutla_parityMuEval_iff_eveWinsFrom`,
  `PaperLib.Order.FixedPoint.emersonJutla_positionalDeterminacy`,
  `PaperLib.Order.FixedPoint.alternatingMuNu_deMorganDual_parityApproximants`:
  Emerson–Jutla evaluation equivalence `v ∈ parityMuEval G d ↔ G.EveWinsFrom v`, uniform
  positional determinacy for sink-free parity games, and unified alternating `μ`/`ν` duality.

## References

* Hans Bekić (1984), *Definable operations in general algebras, and the theory of automata and
  flowcharts*, in *Programming Languages and Their Definition*, Lecture Notes in Computer Science,
  Springer Berlin Heidelberg, `doi:10.1007/BFb0048939` (Zbl 0548.68004).
* Stephen L. Bloom and Zoltán Ésik (1993), *Iteration Theories*, Springer Berlin Heidelberg,
  `doi:10.1007/978-3-642-78034-9`.
* Dexter Kozen (1983), *Results on the propositional μ-calculus*, Theoretical Computer Science,
  `doi:10.1016/0304-3975(82)90125-6` (MR0703358, Zbl 0553.03007).
* Thomas Wilke (2001), *Alternating tree automata, parity games, and modal μ-calculus*, Bulletin of
  the Belgian Mathematical Society - Simon Stevin, `doi:10.36045/bbms/1102714178`.
* André Arnold and Damian Niwiński (2001), *Rudiments of μ-Calculus*, Studies in Logic and the
  Foundations of Mathematics, Elsevier, `doi:10.1016/s0049-237x(01)x8001-4`.
-/

namespace PaperLib.Order.FixedPoint

universe u v

open scoped Cardinal

public section

/-! ## Section 1: Bekić Simultaneous Fixed-Point Elimination -/

section BekicPark

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

private def fixFst (G : L × M →o M) (x : L) : M →o M :=
  ⟨fun y ↦ G (x, y), fun _ _ h ↦ G.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩)⟩

private def fixSnd (F : L × M →o L) (y : M) : L →o L :=
  ⟨fun x ↦ F (x, y), fun _ _ h ↦ F.monotone (Prod.mk_le_mk.mpr ⟨h, le_rfl⟩)⟩

/-- Inner least fixed-point operator `x ↦ μ y. G (x, y)` in Bekić elimination. -/
def bekicInnerLfp (G : L × M →o M) : L →o M where
  toFun x := (fixFst G x).lfp
  monotone' _ x₂ hx := OrderHom.lfp_le _
    ((G.monotone (Prod.mk_le_mk.mpr ⟨hx, le_rfl⟩)).trans (le_of_eq (fixFst G x₂).map_lfp))

/-- Evaluation of `bekicInnerLfp` at `x : L`. -/
theorem bekicInnerLfp_apply (G : L × M →o M) (x : L) :
    bekicInnerLfp G x =
      (OrderHom.mk (fun y ↦ G (x, y))
        (fun _ _ h ↦ G.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩))).lfp := by rfl

/-- Reduced unary operator `x ↦ F (x, μ y. G (x, y))` for least fixed-point Bekić elimination. -/
def bekicReducedLfp (F : L × M →o L) (G : L × M →o M) : L →o L :=
  ⟨fun x ↦ F (x, bekicInnerLfp G x),
    fun _ _ hx ↦ F.monotone (Prod.mk_le_mk.mpr ⟨hx, (bekicInnerLfp G).monotone hx⟩)⟩

/-- Evaluation of `bekicReducedLfp` at `x : L`. -/
@[simp] theorem bekicReducedLfp_apply (F : L × M →o L) (G : L × M →o M) (x : L) :
    bekicReducedLfp F G x = F (x, bekicInnerLfp G x) := by rfl

/-- Symmetric inner least fixed-point operator `y ↦ μ x. F (x, y)`. -/
def bekicInnerLfpFst (F : L × M →o L) : M →o L where
  toFun y := (fixSnd F y).lfp
  monotone' _ y₂ hy := OrderHom.lfp_le _
    ((F.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hy⟩)).trans (le_of_eq (fixSnd F y₂).map_lfp))

/-- Evaluation of `bekicInnerLfpFst` at `y : M`. -/
theorem bekicInnerLfpFst_apply (F : L × M →o L) (y : M) :
    bekicInnerLfpFst F y =
      (OrderHom.mk (fun x ↦ F (x, y))
        (fun _ _ h ↦ F.monotone (Prod.mk_le_mk.mpr ⟨h, le_rfl⟩))).lfp := by rfl

/-- Symmetric reduced unary operator `y ↦ G (μ x. F (x, y), y)`. -/
def bekicReducedLfpSnd (F : L × M →o L) (G : L × M →o M) : M →o M :=
  ⟨fun y ↦ G (bekicInnerLfpFst F y, y),
    fun _ _ hy ↦ G.monotone (Prod.mk_le_mk.mpr ⟨(bekicInnerLfpFst F).monotone hy, hy⟩)⟩

/-- Evaluation of `bekicReducedLfpSnd` at `y : M`. -/
@[simp] theorem bekicReducedLfpSnd_apply (F : L × M →o L) (G : L × M →o M) (y : M) :
    bekicReducedLfpSnd F G y = G (bekicInnerLfpFst F y, y) := by rfl

/-- Inner greatest fixed-point operator `x ↦ ν y. G (x, y)` in dual Bekić elimination. -/
def bekicInnerGfp (G : L × M →o M) : L →o M where
  toFun x := (fixFst G x).gfp
  monotone' x₁ _ hx := OrderHom.le_gfp _
    ((le_of_eq (fixFst G x₁).map_gfp.symm).trans (G.monotone (Prod.mk_le_mk.mpr ⟨hx, le_rfl⟩)))

/-- Evaluation of `bekicInnerGfp` at `x : L`. -/
theorem bekicInnerGfp_apply (G : L × M →o M) (x : L) :
    bekicInnerGfp G x =
      (OrderHom.mk (fun y ↦ G (x, y))
        (fun _ _ h ↦ G.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩))).gfp := by rfl

/-- Reduced unary operator `x ↦ F (x, ν y. G (x, y))` for greatest fixed-point Bekić elimination. -/
def bekicReducedGfp (F : L × M →o L) (G : L × M →o M) : L →o L :=
  ⟨fun x ↦ F (x, bekicInnerGfp G x),
    fun _ _ hx ↦ F.monotone (Prod.mk_le_mk.mpr ⟨hx, (bekicInnerGfp G).monotone hx⟩)⟩

/-- Evaluation of `bekicReducedGfp` at `x : L`. -/
@[simp] theorem bekicReducedGfp_apply (F : L × M →o L) (G : L × M →o M) (x : L) :
    bekicReducedGfp F G x = F (x, bekicInnerGfp G x) := by rfl

/-- **Bekić's Lemma (Least Fixed Points)**: a simultaneous least fixed point on `L × M` equals
the nested elimination `((μ x. F (x, μ y. G (x, y))), μ y. G (x₀, y))`. -/
theorem bekicLemma_simultaneousLfp_nestedElimination (F : L × M →o L) (G : L × M →o M) :
    (F.prod G).lfp = ((bekicReducedLfp F G).lfp, bekicInnerLfp G (bekicReducedLfp F G).lfp) := by
  set x₀ : L := (bekicReducedLfp F G).lfp
  refine le_antisymm (OrderHom.lfp_le (F.prod G) (Prod.mk_le_mk.mpr
      ⟨le_of_eq (bekicReducedLfp F G).map_lfp, le_of_eq (fixFst G x₀).map_lfp⟩)) ?_
  set p : L × M := (F.prod G).lfp
  have hy : bekicInnerLfp G p.1 ≤ p.2 :=
    OrderHom.lfp_le (fixFst G p.1) (le_of_eq (congrArg Prod.snd (F.prod G).map_lfp))
  have hx : x₀ ≤ p.1 := OrderHom.lfp_le (bekicReducedLfp F G)
    ((F.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hy⟩)).trans
      (le_of_eq (congrArg Prod.fst (F.prod G).map_lfp)))
  exact Prod.mk_le_mk.mpr ⟨hx, ((bekicInnerLfp G).monotone hx).trans hy⟩

/-- **Symmetric Bekić's Lemma (Least Fixed Points)**: eliminating the first coordinate first yields
the same simultaneous least fixed point on `L × M`. -/
theorem bekicLemma_simultaneousLfp_symm (F : L × M →o L) (G : L × M →o M) :
    (F.prod G).lfp =
      (bekicInnerLfpFst F (bekicReducedLfpSnd F G).lfp, (bekicReducedLfpSnd F G).lfp) := by
  set y₀ : M := (bekicReducedLfpSnd F G).lfp
  refine le_antisymm (OrderHom.lfp_le (F.prod G) (Prod.mk_le_mk.mpr
      ⟨le_of_eq (fixSnd F y₀).map_lfp, le_of_eq (bekicReducedLfpSnd F G).map_lfp⟩)) ?_
  set p : L × M := (F.prod G).lfp
  have hx : bekicInnerLfpFst F p.2 ≤ p.1 :=
    OrderHom.lfp_le (fixSnd F p.2) (le_of_eq (congrArg Prod.fst (F.prod G).map_lfp))
  have hy : y₀ ≤ p.2 := OrderHom.lfp_le (bekicReducedLfpSnd F G)
    ((G.monotone (Prod.mk_le_mk.mpr ⟨hx, le_rfl⟩)).trans
      (le_of_eq (congrArg Prod.snd (F.prod G).map_lfp)))
  exact Prod.mk_le_mk.mpr ⟨((bekicInnerLfpFst F).monotone hy).trans hx, hy⟩

/-- **Dual Bekić's Lemma (Greatest Fixed Points)**: a simultaneous greatest fixed point on `L × M`
equals the nested elimination `((ν x. F (x, ν y. G (x, y))), ν y. G (x₀, y))`. -/
theorem bekicLemma_simultaneousGfp_nestedElimination (F : L × M →o L) (G : L × M →o M) :
    (F.prod G).gfp = ((bekicReducedGfp F G).gfp, bekicInnerGfp G (bekicReducedGfp F G).gfp) := by
  set x₀ : L := (bekicReducedGfp F G).gfp
  refine le_antisymm ?_ (OrderHom.le_gfp (F.prod G) (Prod.mk_le_mk.mpr
      ⟨le_of_eq (bekicReducedGfp F G).map_gfp.symm, le_of_eq (fixFst G x₀).map_gfp.symm⟩))
  set p : L × M := (F.prod G).gfp
  have hy : p.2 ≤ bekicInnerGfp G p.1 :=
    OrderHom.le_gfp (fixFst G p.1) (le_of_eq (congrArg Prod.snd (F.prod G).map_gfp).symm)
  have hx : p.1 ≤ x₀ := OrderHom.le_gfp (bekicReducedGfp F G)
    ((le_of_eq (congrArg Prod.fst (F.prod G).map_gfp).symm).trans
      (F.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hy⟩)))
  exact Prod.mk_le_mk.mpr ⟨hx, hy.trans ((bekicInnerGfp G).monotone hx)⟩

end BekicPark

/-! ## Section 2: Rolling, Diagonal, Shift, Iterate, and Galois Fusion Rules -/

section RollingDiagonal

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-- Diagonal unary specialization `x ↦ H (x, x)` of a monotone binary map `H : L × L →o L`. -/
def diagHom (H : L × L →o L) : L →o L :=
  ⟨fun x ↦ H (x, x), fun _ _ h ↦ H.monotone (Prod.mk_le_mk.mpr ⟨h, h⟩)⟩

/-- Evaluation of `diagHom` at `x : L`. -/
@[simp] theorem diagHom_apply (H : L × L →o L) (x : L) : diagHom H x = H (x, x) := by rfl

/-- Curried inner least fixed-point map `x ↦ μ y. H (x, y)` for a binary monotone map `H`. -/
def curryLfp (H : L × L →o L) : L →o L := bekicInnerLfp H

/-- Evaluation of `curryLfp` at `x : L`. -/
theorem curryLfp_apply (H : L × L →o L) (x : L) :
    curryLfp H x =
      (OrderHom.mk (fun y ↦ H (x, y))
        (fun _ _ h ↦ H.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩))).lfp := by rfl

/-- Curried inner greatest fixed-point map `x ↦ ν y. H (x, y)` for a binary monotone map `H`. -/
def curryGfp (H : L × L →o L) : L →o L := bekicInnerGfp H

/-- Evaluation of `curryGfp` at `x : L`. -/
theorem curryGfp_apply (H : L × L →o L) (x : L) :
    curryGfp H x =
      (OrderHom.mk (fun y ↦ H (x, y))
        (fun _ _ h ↦ H.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩))).gfp := by rfl

/-- Rolling rule for least fixed points: `μ (f ∘ g) = f (μ (g ∘ f))`. -/
theorem rollingRule_lfp (f : M →o L) (g : L →o M) : (f.comp g).lfp = f (g.comp f).lfp :=
  (OrderHom.map_lfp_comp f g).symm

/-- Rolling rule for greatest fixed points: `ν (f ∘ g) = f (ν (g ∘ f))`. -/
theorem rollingRule_gfp (f : M →o L) (g : L →o M) : (f.comp g).gfp = f (g.comp f).gfp :=
  (OrderHom.map_gfp_comp f g).symm

/-- Diagonal rule for least fixed points: `μ x. H (x, x) = μ x. μ y. H (x, y)`. -/
theorem diagonalRule_lfp (H : L × L →o L) : (diagHom H).lfp = (curryLfp H).lfp := by
  refine le_antisymm (OrderHom.lfp_le (diagHom H) ?_)
    (OrderHom.lfp_le (curryLfp H)
      (OrderHom.lfp_le (fixFst H (diagHom H).lfp) (le_of_eq (diagHom H).map_lfp)))
  set c : L := (curryLfp H).lfp
  have hc : curryLfp H c = c := (curryLfp H).map_lfp
  have hfix : H (c, curryLfp H c) = curryLfp H c := (fixFst H c).map_lfp
  simpa [diagHom_apply, hc] using le_of_eq hfix

/-- Diagonal rule for greatest fixed points: `ν x. H (x, x) = ν x. ν y. H (x, y)`. -/
theorem diagonalRule_gfp (H : L × L →o L) : (diagHom H).gfp = (curryGfp H).gfp := by
  refine le_antisymm
    (OrderHom.le_gfp (curryGfp H)
      (OrderHom.le_gfp (fixFst H (diagHom H).gfp) (le_of_eq (diagHom H).map_gfp.symm)))
    (OrderHom.le_gfp (diagHom H) ?_)
  set c : L := (curryGfp H).gfp
  have hc : curryGfp H c = c := (curryGfp H).map_gfp
  have hfix : H (c, curryGfp H c) = curryGfp H c := (fixFst H c).map_gfp
  simpa [diagHom_apply, hc] using le_of_eq hfix.symm

/-- Unfolding / shift rule for least fixed points: `f f.lfp = f.lfp`. -/
theorem unfoldRule_lfp (f : L →o L) : f f.lfp = f.lfp := f.map_lfp

/-- Unfolding / shift rule for greatest fixed points: `f f.gfp = f.gfp`. -/
theorem unfoldRule_gfp (f : L →o L) : f f.gfp = f.gfp := f.map_gfp

/-- Squaring rule for least fixed points: `(f ∘ f).lfp = f.lfp`. -/
theorem squareRule_lfp (f : L →o L) : (f.comp f).lfp = f.lfp :=
  le_antisymm (OrderHom.lfp_le (f.comp f) (by simp [f.map_lfp]))
    (OrderHom.lfp_le f (le_of_eq (rollingRule_lfp f f).symm))

/-- Squaring rule for greatest fixed points: `(f ∘ f).gfp = f.gfp`. -/
theorem squareRule_gfp (f : L →o L) : (f.comp f).gfp = f.gfp :=
  le_antisymm (OrderHom.le_gfp f (le_of_eq (rollingRule_gfp f f)))
    (OrderHom.le_gfp (f.comp f) (by simp [f.map_gfp]))

private theorem iterate_fixedPt {α : Type*} {f : α → α} {x : α} (h : f x = x) (n : ℕ) :
    f^[n] x = x := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]

/-- Positive-iterate rule for least fixed points: `(f^[n]).lfp = f.lfp` for `n > 0`. -/
theorem iterateRule_lfp (f : L →o L) {n : ℕ} (hn : 0 < n) :
    (OrderHom.mk (f^[n]) (f.monotone.iterate n)).lfp = f.lfp := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    let fm : L →o L := ⟨f^[m], f.monotone.iterate m⟩
    let fn : L →o L := ⟨f^[m + 1], f.monotone.iterate (m + 1)⟩
    have hL : f.comp fm = fn := by ext x; exact (Function.iterate_succ_apply' f m x).symm
    have hR : fm.comp f = fn := by ext x; exact (Function.iterate_succ_apply f m x).symm
    have hfix : f fn.lfp = fn.lfp := by
      have h := rollingRule_lfp f fm; rw [hL, hR] at h; exact h.symm
    exact le_antisymm (OrderHom.lfp_le fn (le_of_eq (iterate_fixedPt f.map_lfp (m + 1))))
      (OrderHom.lfp_le f (le_of_eq hfix))

/-- Galois fusion (left-adjoint fusion) for least fixed points. -/
theorem galoisFusion_lfp {l : L → M} {u : M → L} (hgc : GaloisConnection l u)
    (f : L →o L) (g : M →o M) (hcomm : ∀ x, l (f x) = g (l x)) : l f.lfp = g.lfp :=
  le_antisymm
    (hgc.le_iff_le.mpr (OrderHom.lfp_le f (hgc.le_iff_le.mp (by
      rw [hcomm]; exact (g.monotone (hgc.l_u_le g.lfp)).trans (le_of_eq g.map_lfp)))))
    (OrderHom.lfp_le g (by rw [← hcomm, f.map_lfp]))

/-- Dual Galois fusion (right-adjoint fusion) for greatest fixed points. -/
theorem galoisFusion_gfp {l : L → M} {u : M → L} (hgc : GaloisConnection l u)
    (f : L →o L) (g : M →o M) (hcomm : ∀ y, u (g y) = f (u y)) : u g.gfp = f.gfp :=
  le_antisymm (OrderHom.le_gfp f (by rw [← hcomm, g.map_gfp]))
    (hgc.le_iff_le.mp (OrderHom.le_gfp g (hgc.le_iff_le.mpr (by
      rw [hcomm]; exact (le_of_eq f.map_gfp.symm).trans (f.monotone (hgc.le_u_l f.gfp))))))

/-- **Rolling, Diagonal, and Shift Rules for `lfp` and `gfp`**: packages the composition rolling
rule, diagonal-currying equivalence, unfolding/shift identity, and squaring rule for both least
and greatest fixed points. -/
theorem rollingDiagonalRule_muComposition_shift_simp
    (f : M →o L) (g : L →o M) (H : L × L →o L) (k : L →o L) :
    (f.comp g).lfp = f (g.comp f).lfp ∧ (f.comp g).gfp = f (g.comp f).gfp ∧
    (diagHom H).lfp = (curryLfp H).lfp ∧ (diagHom H).gfp = (curryGfp H).gfp ∧
    k k.lfp = k.lfp ∧ k k.gfp = k.gfp ∧ (k.comp k).lfp = k.lfp ∧ (k.comp k).gfp = k.gfp :=
  ⟨rollingRule_lfp f g, rollingRule_gfp f g, diagonalRule_lfp H, diagonalRule_gfp H,
    unfoldRule_lfp k, unfoldRule_gfp k, squareRule_lfp k, squareRule_gfp k⟩

end RollingDiagonal

/-! ## Section 3: De Morgan Operator Duality, Ordinal Approximants, and Kozen's Modal μ-Calculus -/

section ComplDualityAndApprox

/-- Complement-dual monotone operator `x ↦ (f xᶜ)ᶜ` on a complete Boolean algebra. -/
def complDualOp {L : Type*} [CompleteBooleanAlgebra L] (f : L →o L) : L →o L :=
  ⟨fun x ↦ (f xᶜ)ᶜ, fun _ _ h ↦ compl_le_compl (f.monotone (compl_le_compl h))⟩

/-- Evaluation of `complDualOp` at `x : L`. -/
@[simp] theorem complDualOp_apply {L : Type*} [CompleteBooleanAlgebra L]
    (f : L →o L) (x : L) : complDualOp f x = (f xᶜ)ᶜ := by rfl

/-- Applying `complDualOp` twice recovers the original monotone operator. -/
@[simp] theorem complDualOp_involutive {L : Type*} [CompleteBooleanAlgebra L]
    (f : L →o L) : complDualOp (complDualOp f) = f := by ext x; simp

/-- De Morgan duality for least fixed points: `μ (complDualOp f) = (ν f)ᶜ`. -/
theorem complDualOp_lfp {L : Type*} [CompleteBooleanAlgebra L] (f : L →o L) :
    (complDualOp f).lfp = (f.gfp)ᶜ := by
  refine le_antisymm (OrderHom.lfp_le (complDualOp f) (by simp [f.map_gfp])) ?_
  rw [compl_le_iff_compl_le]
  have hfix : (f ((complDualOp f).lfp)ᶜ)ᶜ = (complDualOp f).lfp := (complDualOp f).map_lfp
  exact OrderHom.le_gfp f (le_of_eq (by simpa using (congrArg compl hfix).symm))

/-- De Morgan duality for greatest fixed points: `ν (complDualOp f) = (μ f)ᶜ`. -/
theorem complDualOp_gfp {L : Type*} [CompleteBooleanAlgebra L] (f : L →o L) :
    (complDualOp f).gfp = (f.lfp)ᶜ := by
  have h := complDualOp_lfp (complDualOp f)
  rw [complDualOp_involutive] at h; simpa using (congrArg compl h).symm

/-- **Transfinite De Morgan Duality for Ordinal Approximants**: for every ordinal `α`,
`(lfpApprox (complDualOp f) ⊥ α)ᶜ = gfpApprox f ⊤ α`. -/
theorem lfpApprox_complDualOp_compl {L : Type u} [CompleteBooleanAlgebra L]
    (f : L →o L) (α : Ordinal.{u}) :
    (OrdinalApprox.lfpApprox (complDualOp f) ⊥ α)ᶜ = OrdinalApprox.gfpApprox f ⊤ α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [OrdinalApprox.lfpApprox_zero, OrdinalApprox.gfpApprox_zero]
  | add_one β ih =>
    rw [OrdinalApprox.lfpApprox_add_one (complDualOp f) bot_le β,
      OrdinalApprox.gfpApprox_add_one f le_top β, complDualOp_apply, compl_compl, ih]
  | limit α hα ih =>
    rw [OrdinalApprox.lfpApprox_of_isSuccLimit (complDualOp f) hα,
      OrdinalApprox.gfpApprox_of_isSuccLimit f hα, compl_iSup]
    exact iInf_congr fun b ↦ ih b.1 b.2

/-- Symmetric transfinite De Morgan duality:
`(gfpApprox (complDualOp f) ⊤ α)ᶜ = lfpApprox f ⊥ α`. -/
theorem gfpApprox_complDualOp_compl {L : Type u} [CompleteBooleanAlgebra L]
    (f : L →o L) (α : Ordinal.{u}) :
    (OrdinalApprox.gfpApprox (complDualOp f) ⊤ α)ᶜ = OrdinalApprox.lfpApprox f ⊥ α := by
  have h := lfpApprox_complDualOp_compl (complDualOp f) α
  rw [complDualOp_involutive] at h; simpa using (congrArg compl h).symm

private theorem iterate_bot_mono {L : Type*} [CompleteLattice L] (f : L →o L) :
    Monotone (fun n : ℕ ↦ f^[n] ⊥) := monotone_nat_of_le_succ fun n ↦ by
  induction n with
  | zero => exact bot_le
  | succ _ ih => simpa only [Function.iterate_succ_apply'] using f.monotone ih

private theorem iterate_top_anti {L : Type*} [CompleteLattice L] (f : L →o L) :
    Antitone (fun n : ℕ ↦ f^[n] ⊤) := antitone_nat_of_succ_le fun n ↦ by
  induction n with
  | zero => exact le_top
  | succ _ ih => simpa only [Function.iterate_succ_apply'] using f.monotone ih

private theorem iterate_bot_le_lfp {L : Type*} [CompleteLattice L] (f : L →o L) :
    ∀ n : ℕ, f^[n] ⊥ ≤ f.lfp
  | 0 => bot_le
  | k + 1 => (Function.iterate_succ_apply' f k ⊥).symm ▸
      (f.monotone (iterate_bot_le_lfp f k)).trans (le_of_eq f.map_lfp)

private theorem gfp_le_iterate_top {L : Type*} [CompleteLattice L] (f : L →o L) :
    ∀ n : ℕ, f.gfp ≤ f^[n] ⊤
  | 0 => le_top
  | k + 1 => (Function.iterate_succ_apply' f k ⊤).symm ▸
      (le_of_eq f.map_gfp.symm).trans (f.monotone (gfp_le_iterate_top f k))

private theorem exists_eq_succ_of_mono {α : Type*} [PartialOrder α] [Fintype α]
    {s : ℕ → α} (hmono : Monotone s) : ∃ m < Fintype.card α, s m = s (m + 1) := by
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card α + 1) ↦ s k.val) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact ⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt),
      le_antisymm (hmono (Nat.le_succ _)) ((hmono h).trans (le_of_eq heq.symm))⟩
  · exact ⟨j.val, lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt),
      le_antisymm (hmono (Nat.le_succ _)) ((hmono h).trans (le_of_eq heq))⟩

/-- **Finite-Lattice Stabilization (Least Fixed Point)**: on any finite complete lattice `L`,
iterating `f` from `⊥` reaches `f.lfp` in at most `Fintype.card L` steps. -/
theorem iterate_card_bot_eq_lfp {L : Type*} [CompleteLattice L] [Fintype L] (f : L →o L) :
    f^[Fintype.card L] ⊥ = f.lfp := by
  obtain ⟨m, hm, hfix⟩ := exists_eq_succ_of_mono (iterate_bot_mono f)
  have hfm : f (f^[m] ⊥) = f^[m] ⊥ := by rw [← Function.iterate_succ_apply' f m ⊥]; exact hfix.symm
  have hcard : f^[Fintype.card L] ⊥ = f^[m] ⊥ := by
    rw [← Nat.sub_add_cancel (le_of_lt hm), Function.iterate_add_apply, iterate_fixedPt hfm]
  exact le_antisymm (iterate_bot_le_lfp f _) (hcard ▸ OrderHom.lfp_le f (le_of_eq hfm))

/-- **Finite-Lattice Stabilization (Greatest Fixed Point)**: on any finite complete lattice `L`,
iterating `f` from `⊤` reaches `f.gfp` in at most `Fintype.card L` steps. -/
theorem iterate_card_top_eq_gfp {L : Type*} [CompleteLattice L] [Fintype L] (f : L →o L) :
    f^[Fintype.card L] ⊤ = f.gfp := by
  obtain ⟨m, hm, hfix⟩ :=
    exists_eq_succ_of_mono (s := fun n ↦ OrderDual.toDual (f^[n] ⊤)) (iterate_top_anti f)
  rw [Fintype.card_orderDual] at hm
  have hfm : f (f^[m] ⊤) = f^[m] ⊤ := by
    rw [← Function.iterate_succ_apply' f m ⊤]; exact (OrderDual.toDual.injective hfix).symm
  have hcard : f^[Fintype.card L] ⊤ = f^[m] ⊤ := by
    rw [← Nat.sub_add_cancel (le_of_lt hm), Function.iterate_add_apply, iterate_fixedPt hfm]
  exact le_antisymm (hcard ▸ OrderHom.le_gfp f (le_of_eq hfm.symm)) (gfp_le_iterate_top f _)

end ComplDualityAndApprox

section ModalMuCalculus

/-- A labeled Kripke frame (transition system) with state space `S`, action alphabet `Act`,
and atomic propositions `PropVar`. -/
@[ext]
structure KripkeFrame (S Act PropVar : Type*) where
  /-- Labeled transition relation `step a s ⊆ S`. -/
  step : Act → S → Set S
  /-- Valuation of atomic propositions `val p ⊆ S`. -/
  val : PropVar → Set S

/-- Positive-normal-form syntax for Kozen's modal μ-calculus. -/
inductive MuFormula (PropVar Act Var : Type*) : Type _
  | tt : MuFormula PropVar Act Var
  | ff : MuFormula PropVar Act Var
  | atom (p : PropVar) : MuFormula PropVar Act Var
  | negAtom (p : PropVar) : MuFormula PropVar Act Var
  | var (x : Var) : MuFormula PropVar Act Var
  | conj (φ ψ : MuFormula PropVar Act Var) : MuFormula PropVar Act Var
  | disj (φ ψ : MuFormula PropVar Act Var) : MuFormula PropVar Act Var
  | box (a : Act) (φ : MuFormula PropVar Act Var) : MuFormula PropVar Act Var
  | diamond (a : Act) (φ : MuFormula PropVar Act Var) : MuFormula PropVar Act Var
  | mu (x : Var) (φ : MuFormula PropVar Act Var) : MuFormula PropVar Act Var
  | nu (x : Var) (φ : MuFormula PropVar Act Var) : MuFormula PropVar Act Var

/-- Pointwise environment update `ρ[x ↦ X]`, using classical equality so no `DecidableEq`
argument is required in signatures. -/
noncomputable def envUpdate {Var α : Type*} (ρ : Var → α) (x : Var) (X : α) : Var → α :=
  fun y ↦ by classical exact if y = x then X else ρ y

/-- Evaluating `envUpdate ρ x X` at `x` returns `X`. -/
@[simp] theorem envUpdate_self {Var α : Type*} (ρ : Var → α) (x : Var) (X : α) :
    envUpdate ρ x X x = X := by classical simp [envUpdate]

/-- Evaluating `envUpdate ρ x X` at `y ≠ x` returns `ρ y`. -/
@[simp] theorem envUpdate_ne {Var α : Type*} (ρ : Var → α) {x y : Var} (h : y ≠ x) (X : α) :
    envUpdate ρ x X y = ρ y := by classical simp [envUpdate, h]

/-- Monotonicity of `envUpdate` in both the base environment and the updated value. -/
theorem envUpdate_mono {Var α : Type*} [Preorder α] {ρ₁ ρ₂ : Var → α} {X₁ X₂ : α}
    (hρ : ρ₁ ≤ ρ₂) (hX : X₁ ≤ X₂) (x : Var) :
    envUpdate ρ₁ x X₁ ≤ envUpdate ρ₂ x X₂ := fun y ↦ by
  classical by_cases hy : y = x
  · subst hy; simpa using hX
  · simpa [hy] using hρ y

private theorem compl_envUpdate {Var S : Type*} (ρ : Var → Set S) (x : Var) (X : Set S) :
    (fun y ↦ (envUpdate ρ x X y)ᶜ) = envUpdate (fun y ↦ (ρ y)ᶜ) x Xᶜ := by
  funext y; classical by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

/-- Monotone denotational semantics `evalFormulaHom K φ : (Var → Set S) →o Set S` of a
positive-normal-form modal μ-calculus formula. -/
noncomputable def evalFormulaHom {S Act PropVar Var : Type*}
    (K : KripkeFrame S Act PropVar) :
    MuFormula PropVar Act Var → ((Var → Set S) →o Set S)
  | .tt => OrderHom.const _ Set.univ
  | .ff => OrderHom.const _ ∅
  | .atom p => OrderHom.const _ (K.val p)
  | .negAtom p => OrderHom.const _ (K.val p)ᶜ
  | .var x => ⟨fun ρ ↦ ρ x, fun _ _ h ↦ h x⟩
  | .conj φ ψ => evalFormulaHom K φ ⊓ evalFormulaHom K ψ
  | .disj φ ψ => evalFormulaHom K φ ⊔ evalFormulaHom K ψ
  | .box a φ =>
    let F := evalFormulaHom K φ
    ⟨fun ρ ↦ {s | K.step a s ⊆ F ρ}, fun _ _ h _ hs _ hstep ↦ F.monotone h (hs hstep)⟩
  | .diamond a φ =>
    let F := evalFormulaHom K φ
    ⟨fun ρ ↦ {s | (K.step a s ∩ F ρ).Nonempty},
      fun _ _ h _ ⟨t, ht₁, ht₂⟩ ↦ ⟨t, ht₁, F.monotone h ht₂⟩⟩
  | .mu x φ =>
    let F := evalFormulaHom K φ
    let step (ρ : Var → Set S) : Set S →o Set S :=
      ⟨fun X ↦ F (envUpdate ρ x X), fun _ _ hX ↦ F.monotone (envUpdate_mono le_rfl hX x)⟩
    ⟨fun ρ ↦ (step ρ).lfp, fun ρ₁ ρ₂ hρ ↦ OrderHom.lfp_le (step ρ₁)
      ((F.monotone (envUpdate_mono hρ le_rfl x)).trans (le_of_eq (step ρ₂).map_lfp))⟩
  | .nu x φ =>
    let F := evalFormulaHom K φ
    let step (ρ : Var → Set S) : Set S →o Set S :=
      ⟨fun X ↦ F (envUpdate ρ x X), fun _ _ hX ↦ F.monotone (envUpdate_mono le_rfl hX x)⟩
    ⟨fun ρ ↦ (step ρ).gfp, fun ρ₁ ρ₂ hρ ↦ OrderHom.le_gfp (step ρ₂)
      ((le_of_eq (step ρ₁).map_gfp.symm).trans (F.monotone (envUpdate_mono hρ le_rfl x)))⟩

/-- Denotational semantics of a modal μ-calculus formula `φ` in Kripke frame `K` under variable
assignment `ρ : Var → Set S`. -/
noncomputable def evalFormula {S Act PropVar Var : Type*}
    (K : KripkeFrame S Act PropVar) (ρ : Var → Set S) (φ : MuFormula PropVar Act Var) : Set S :=
  evalFormulaHom K φ ρ

/-- Monotonicity of `evalFormula` in the variable assignment `ρ`. -/
theorem evalFormula_mono {S Act PropVar Var : Type*}
    (K : KripkeFrame S Act PropVar) (φ : MuFormula PropVar Act Var) :
    Monotone (fun ρ ↦ evalFormula K ρ φ) := (evalFormulaHom K φ).monotone

section EvalSimp
variable {S Act PropVar Var : Type*} (K : KripkeFrame S Act PropVar) (ρ : Var → Set S)

/-- Evaluation of `MuFormula.tt`. -/
@[simp] theorem evalFormula_tt :
    evalFormula K ρ (.tt : MuFormula PropVar Act Var) = Set.univ := by rfl

/-- Evaluation of `MuFormula.ff`. -/
@[simp] theorem evalFormula_ff :
    evalFormula K ρ (.ff : MuFormula PropVar Act Var) = ∅ := by rfl

/-- Evaluation of an atomic proposition `MuFormula.atom p`. -/
@[simp] theorem evalFormula_atom (p : PropVar) :
    evalFormula K ρ (.atom p : MuFormula PropVar Act Var) = K.val p := by rfl

/-- Evaluation of a negated atomic proposition `MuFormula.negAtom p`. -/
@[simp] theorem evalFormula_negAtom (p : PropVar) :
    evalFormula K ρ (.negAtom p : MuFormula PropVar Act Var) = (K.val p)ᶜ := by rfl

/-- Evaluation of a fixpoint variable `MuFormula.var x`. -/
@[simp] theorem evalFormula_var (x : Var) :
    evalFormula K ρ (.var x : MuFormula PropVar Act Var) = ρ x := by rfl

/-- Evaluation of conjunction `MuFormula.conj φ ψ`. -/
@[simp] theorem evalFormula_conj (φ ψ : MuFormula PropVar Act Var) :
    evalFormula K ρ (.conj φ ψ) = evalFormula K ρ φ ∩ evalFormula K ρ ψ := by rfl

/-- Evaluation of disjunction `MuFormula.disj φ ψ`. -/
@[simp] theorem evalFormula_disj (φ ψ : MuFormula PropVar Act Var) :
    evalFormula K ρ (.disj φ ψ) = evalFormula K ρ φ ∪ evalFormula K ρ ψ := by rfl

/-- Evaluation of necessity modality `MuFormula.box a φ`. -/
@[simp] theorem evalFormula_box (a : Act) (φ : MuFormula PropVar Act Var) :
    evalFormula K ρ (.box a φ) = {s | K.step a s ⊆ evalFormula K ρ φ} := by rfl

/-- Evaluation of possibility modality `MuFormula.diamond a φ`. -/
@[simp] theorem evalFormula_diamond (a : Act) (φ : MuFormula PropVar Act Var) :
    evalFormula K ρ (.diamond a φ) = {s | (K.step a s ∩ evalFormula K ρ φ).Nonempty} := by rfl

/-- Evaluation of least fixed point `MuFormula.mu x φ`. -/
theorem evalFormula_mu (x : Var) (φ : MuFormula PropVar Act Var) :
    evalFormula K ρ (.mu x φ) =
      (OrderHom.mk (fun X ↦ evalFormula K (envUpdate ρ x X) φ)
        (fun _ _ hX ↦ evalFormula_mono K φ (envUpdate_mono le_rfl hX x))).lfp := by rfl

/-- Evaluation of greatest fixed point `MuFormula.nu x φ`. -/
theorem evalFormula_nu (x : Var) (φ : MuFormula PropVar Act Var) :
    evalFormula K ρ (.nu x φ) =
      (OrderHom.mk (fun X ↦ evalFormula K (envUpdate ρ x X) φ)
        (fun _ _ hX ↦ evalFormula_mono K φ (envUpdate_mono le_rfl hX x))).gfp := by rfl

end EvalSimp

/-- Syntactic De Morgan dual of a positive-normal-form modal μ-calculus formula. -/
def dualFormula {PropVar Act Var : Type*} :
    MuFormula PropVar Act Var → MuFormula PropVar Act Var
  | .tt => .ff
  | .ff => .tt
  | .atom p => .negAtom p
  | .negAtom p => .atom p
  | .var x => .var x
  | .conj φ ψ => .disj (dualFormula φ) (dualFormula ψ)
  | .disj φ ψ => .conj (dualFormula φ) (dualFormula ψ)
  | .box a φ => .diamond a (dualFormula φ)
  | .diamond a φ => .box a (dualFormula φ)
  | .mu x φ => .nu x (dualFormula φ)
  | .nu x φ => .mu x (dualFormula φ)

/-- Syntactic De Morgan duality is involutive. -/
@[simp] theorem dualFormula_involutive {PropVar Act Var : Type*}
    (φ : MuFormula PropVar Act Var) : dualFormula (dualFormula φ) = φ := by
  induction φ with
  | tt | ff | atom _ | negAtom _ | var _ => rfl
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ => simp [dualFormula, ih₁, ih₂]
  | box _ _ ih | diamond _ _ ih | mu _ _ ih | nu _ _ ih => simp [dualFormula, ih]

private theorem evalFormula_dual_step {S Act PropVar Var : Type*}
    (K : KripkeFrame S Act PropVar) (ρ : Var → Set S) (x : Var) (φ : MuFormula PropVar Act Var)
    (ih : ∀ ρ', evalFormula K ρ' (dualFormula φ) = (evalFormula K (fun y ↦ (ρ' y)ᶜ) φ)ᶜ) :
    OrderHom.mk (fun X ↦ evalFormula K (envUpdate ρ x X) (dualFormula φ))
      (fun _ _ hX ↦ evalFormula_mono K (dualFormula φ) (envUpdate_mono le_rfl hX x)) =
      complDualOp ⟨fun X ↦ evalFormula K (envUpdate (fun y ↦ (ρ y)ᶜ) x X) φ,
        fun _ _ hX ↦ evalFormula_mono K φ (envUpdate_mono le_rfl hX x)⟩ := by
  ext X s; change s ∈ evalFormula K (envUpdate ρ x X) (dualFormula φ) ↔
    s ∈ (evalFormula K (envUpdate (fun y ↦ (ρ y)ᶜ) x Xᶜ) φ)ᶜ; rw [ih, compl_envUpdate]

/-- **Semantic De Morgan Duality for Kozen's Modal μ-Calculus**: evaluating `dualFormula φ`
under `ρ` yields the complement of evaluating `φ` under the complemented assignment `x ↦ (ρ x)ᶜ`. -/
theorem evalFormula_dualFormula {S Act PropVar Var : Type*}
    (K : KripkeFrame S Act PropVar) (ρ : Var → Set S) (φ : MuFormula PropVar Act Var) :
    evalFormula K ρ (dualFormula φ) = (evalFormula K (fun x ↦ (ρ x)ᶜ) φ)ᶜ := by
  induction φ generalizing ρ with
  | tt | ff | atom _ | negAtom _ | var _ => simp [dualFormula]
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ => simp [dualFormula, ih₁, ih₂]
  | box _ _ ih | diamond _ _ ih => ext s; simp [dualFormula, ih, Set.Nonempty, Set.subset_def]
  | mu x φ ih =>
    simp only [dualFormula, evalFormula_nu, evalFormula_mu, evalFormula_dual_step K ρ x φ ih,
      complDualOp_gfp]
  | nu x φ ih =>
    simp only [dualFormula, evalFormula_mu, evalFormula_nu, evalFormula_dual_step K ρ x φ ih,
      complDualOp_lfp]

/-- Polarity-indexed syntactic alternation depth (`false` for μ-headed chains, `true` for
ν-headed chains). -/
def alternationDepthAux {PropVar Act Var : Type*} (pol : Bool) :
    MuFormula PropVar Act Var → ℕ
  | .tt | .ff | .atom _ | .negAtom _ | .var _ => 0
  | .conj φ ψ | .disj φ ψ => max (alternationDepthAux pol φ) (alternationDepthAux pol ψ)
  | .box _ φ | .diamond _ φ => alternationDepthAux pol φ
  | .mu _ φ =>
    if !pol then max (alternationDepthAux false φ) (1 + alternationDepthAux true φ)
    else alternationDepthAux true φ
  | .nu _ φ =>
    if pol then max (alternationDepthAux true φ) (1 + alternationDepthAux false φ)
    else alternationDepthAux false φ

/-- Syntactic alternation depth of a modal μ-calculus formula. -/
def alternationDepth {PropVar Act Var : Type*} (φ : MuFormula PropVar Act Var) : ℕ :=
  max (alternationDepthAux false φ) (alternationDepthAux true φ)

private theorem alternationDepthAux_dualFormula {PropVar Act Var : Type*}
    (pol : Bool) (φ : MuFormula PropVar Act Var) :
    alternationDepthAux pol (dualFormula φ) = alternationDepthAux (!pol) φ := by
  induction φ generalizing pol with
  | tt | ff | atom _ | negAtom _ | var _ => rfl
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ => simp [dualFormula, alternationDepthAux, ih₁, ih₂]
  | box _ _ ih | diamond _ _ ih => simp [dualFormula, alternationDepthAux, ih]
  | mu _ _ ih | nu _ _ ih => cases pol <;> simp [dualFormula, alternationDepthAux, ih]

/-- Syntactic De Morgan duality preserves alternation depth. -/
@[simp] theorem alternationDepth_dualFormula {PropVar Act Var : Type*}
    (φ : MuFormula PropVar Act Var) : alternationDepth (dualFormula φ) = alternationDepth φ := by
  simp [alternationDepth, alternationDepthAux_dualFormula, max_comm]

end ModalMuCalculus

/-! ## Section 4: Emerson–Jutla Parity-Game Evaluation via Alternating μ/ν Fixed Points -/

section EmersonJutla

variable {V : Type u}

/-- Eve's controllable predecessor operator on a parity game `G`: vertices from which Eve can
force the next vertex into `X` in one move. -/
def cpreEve (G : ParityGame V) : Set V →o Set V :=
  ⟨fun X ↦ {v : V | (G.owner v = .eve ∧ ∃ w ∈ G.succs v, w ∈ X) ∨
      (G.owner v = .adam ∧ ∀ w ∈ G.succs v, w ∈ X)},
   fun _ _ hXY _ hv ↦ hv.elim (fun ⟨h, w, h₁, h₂⟩ ↦ Or.inl ⟨h, w, h₁, hXY h₂⟩)
     (fun ⟨h, hall⟩ ↦ Or.inr ⟨h, fun w hw ↦ hXY (hall w hw)⟩)⟩

/-- Membership characterization of `cpreEve`. -/
theorem mem_cpreEve_iff (G : ParityGame V) (X : Set V) (v : V) :
    v ∈ cpreEve G X ↔
      (G.owner v = .eve ∧ ∃ w ∈ G.succs v, w ∈ X) ∨
      (G.owner v = .adam ∧ ∀ w ∈ G.succs v, w ∈ X) := by rfl

/-- Adam's controllable predecessor operator on a parity game `G`: vertices from which Adam can
force the next vertex into `X` in one move. -/
def cpreAdam (G : ParityGame V) : Set V →o Set V :=
  ⟨fun X ↦ {v : V | (G.owner v = .adam ∧ ∃ w ∈ G.succs v, w ∈ X) ∨
      (G.owner v = .eve ∧ ∀ w ∈ G.succs v, w ∈ X)},
   fun _ _ hXY _ hv ↦ hv.elim (fun ⟨h, w, h₁, h₂⟩ ↦ Or.inl ⟨h, w, h₁, hXY h₂⟩)
     (fun ⟨h, hall⟩ ↦ Or.inr ⟨h, fun w hw ↦ hXY (hall w hw)⟩)⟩

/-- Membership characterization of `cpreAdam`. -/
theorem mem_cpreAdam_iff (G : ParityGame V) (X : Set V) (v : V) :
    v ∈ cpreAdam G X ↔
      (G.owner v = .adam ∧ ∃ w ∈ G.succs v, w ∈ X) ∨
      (G.owner v = .eve ∧ ∀ w ∈ G.succs v, w ∈ X) := by rfl

/-- De Morgan duality of controllable predecessors: `complDualOp (cpreEve G) = cpreAdam G`. -/
@[simp] theorem complDualOp_cpreEve (G : ParityGame V) : complDualOp (cpreEve G) = cpreAdam G := by
  ext X v; cases hown : G.owner v <;> simp [complDualOp_apply, mem_cpreEve_iff, mem_cpreAdam_iff,
    hown]

/-- Body of the Emerson–Jutla modal μ-calculus formula for a parity game `G`, selecting vertices
from which Eve can force one step into `env (G.priority v)`. -/
def parityMuBody (G : ParityGame V) : (ℕ → Set V) →o Set V :=
  ⟨fun env ↦ {v : V | v ∈ cpreEve G (env (G.priority v))},
    fun _ _ h _ hv ↦ (cpreEve G).monotone (h _) hv⟩

/-- Membership characterization of `parityMuBody`. -/
@[simp] theorem mem_parityMuBody_iff (G : ParityGame V) (env : ℕ → Set V) (v : V) :
    v ∈ parityMuBody G env ↔ v ∈ cpreEve G (env (G.priority v)) := by rfl

/-- Monotone helper evaluating `k` alternating `ν`/`μ` fixpoint blocks starting at priority `c`
(using `gfp` for even priorities and `lfp` for odd priorities). -/
noncomputable def parityMuEvalAuxHom (G : ParityGame V) : ℕ → ℕ → ((ℕ → Set V) →o Set V)
  | _, 0 => parityMuBody G
  | c, k + 1 =>
    let F := parityMuEvalAuxHom G (c + 1) k
    let step (env : ℕ → Set V) : Set V →o Set V :=
      ⟨fun X ↦ F (envUpdate env c X), fun _ _ hX ↦ F.monotone (envUpdate_mono le_rfl hX c)⟩
    if Even c then
      ⟨fun env ↦ (step env).gfp, fun env₁ env₂ h ↦ OrderHom.le_gfp (step env₂)
        ((le_of_eq (step env₁).map_gfp.symm).trans (F.monotone (envUpdate_mono h le_rfl c)))⟩
    else
      ⟨fun env ↦ (step env).lfp, fun env₁ env₂ h ↦ OrderHom.lfp_le (step env₁)
        ((F.monotone (envUpdate_mono h le_rfl c)).trans (le_of_eq (step env₂).map_lfp))⟩

/-- Nested alternating `ν`/`μ` evaluation `parityMuEvalAux G c k env` over priorities
`c, c + 1, …, c + k - 1`. -/
noncomputable def parityMuEvalAux (G : ParityGame V) (c k : ℕ) (env : ℕ → Set V) : Set V :=
  parityMuEvalAuxHom G c k env

/-- Monotonicity of `parityMuEvalAux` in the priority environment `env`. -/
theorem parityMuEvalAux_mono (G : ParityGame V) (c k : ℕ) :
    Monotone (fun env ↦ parityMuEvalAux G c k env) := (parityMuEvalAuxHom G c k).monotone

/-- Base case (`k = 0`) of `parityMuEvalAux`. -/
@[simp] theorem parityMuEvalAux_zero (G : ParityGame V) (c : ℕ) (env : ℕ → Set V) :
    parityMuEvalAux G c 0 env = parityMuBody G env := by rfl

/-- Step equation of `parityMuEvalAux` at an even priority `c` (greatest fixed point). -/
theorem parityMuEvalAux_succ_even (G : ParityGame V) {c : ℕ} (hc : Even c) (k : ℕ)
    (env : ℕ → Set V) :
    parityMuEvalAux G c (k + 1) env =
      (OrderHom.mk (fun X ↦ parityMuEvalAux G (c + 1) k (envUpdate env c X))
        (fun _ _ hX ↦ parityMuEvalAux_mono G (c + 1) k (envUpdate_mono le_rfl hX c))).gfp := by
  change (parityMuEvalAuxHom G c (k + 1)) env = _
  simp only [parityMuEvalAuxHom, ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]; rfl

/-- Step equation of `parityMuEvalAux` at an odd priority `c` (least fixed point). -/
theorem parityMuEvalAux_succ_odd (G : ParityGame V) {c : ℕ} (hc : Odd c) (k : ℕ)
    (env : ℕ → Set V) :
    parityMuEvalAux G c (k + 1) env =
      (OrderHom.mk (fun X ↦ parityMuEvalAux G (c + 1) k (envUpdate env c X))
        (fun _ _ hX ↦ parityMuEvalAux_mono G (c + 1) k (envUpdate_mono le_rfl hX c))).lfp := by
  have hne : ¬ Even c := Nat.not_even_iff_odd.mpr hc
  change (parityMuEvalAuxHom G c (k + 1)) env = _
  simp only [parityMuEvalAuxHom, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; rfl

/-- The Emerson–Jutla modal μ-calculus evaluation set for a parity game `G` with
priorities `< d`. -/
noncomputable def parityMuEval (G : ParityGame V) (d : ℕ) : Set V :=
  parityMuEvalAux G 0 d (fun _ ↦ ∅)

/-! ### Private Game-Theoretic Duality & Uniform Positional-Strategy Helpers -/

private def shiftCompl (env : ℕ → Set V) : ℕ → Set V
  | 0 => ∅
  | i + 1 => (env i)ᶜ

private theorem shiftCompl_envUpdate (env : ℕ → Set V) (c : ℕ) (X : Set V) :
    envUpdate (shiftCompl env) (c + 1) X = shiftCompl (envUpdate env c Xᶜ) := by
  funext i; cases i with
  | zero => simp [shiftCompl]
  | succ j => by_cases hj : j = c <;> simp [shiftCompl, hj]

/-- Game-complement De Morgan duality for `parityMuEvalAux`. -/
private theorem parityMuEvalAux_complement (G : ParityGame V) (k : ℕ) :
    ∀ (c : ℕ) (env : ℕ → Set V),
      parityMuEvalAux G.complement (c + 1) k (shiftCompl env) = (parityMuEvalAux G c k env)ᶜ := by
  induction k with
  | zero =>
    intro c env; ext v
    simp only [parityMuEvalAux_zero, mem_parityMuBody_iff, Set.mem_compl_iff,
      ParityGame.complement_priority, shiftCompl]
    have hdu := congrArg (fun op : Set V →o Set V ↦ op (env (G.priority v))ᶜ)
      (complDualOp_cpreEve G)
    have hmem : v ∈ cpreAdam G (env (G.priority v))ᶜ ↔ v ∉ cpreEve G (env (G.priority v)) := by
      rw [← hdu, complDualOp_apply, compl_compl]; rfl
    rw [← hmem]; cases hown : G.owner v <;> simp [mem_cpreEve_iff, mem_cpreAdam_iff, hown]
  | succ m ihm =>
    intro c env
    let Φ : Set V →o Set V := ⟨fun X ↦ parityMuEvalAux G (c + 1) m (envUpdate env c X),
      fun _ _ hX ↦ parityMuEvalAux_mono G (c + 1) m (envUpdate_mono le_rfl hX c)⟩
    let Ψ : Set V →o Set V :=
      ⟨fun X ↦ parityMuEvalAux G.complement (c + 2) m (envUpdate (shiftCompl env) (c + 1) X),
       fun _ _ hX ↦ parityMuEvalAux_mono G.complement (c + 2) m (envUpdate_mono le_rfl hX (c + 1))⟩
    have hΨ_eq : Ψ = complDualOp Φ := by
      ext X v; change v ∈ parityMuEvalAux G.complement (c + 2) m
          (envUpdate (shiftCompl env) (c + 1) X) ↔
        v ∈ (parityMuEvalAux G (c + 1) m (envUpdate env c Xᶜ))ᶜ
      rw [shiftCompl_envUpdate, ihm (c + 1) (envUpdate env c Xᶜ)]
    rcases Nat.even_or_odd c with hc | hc
    · rw [parityMuEvalAux_succ_odd G.complement hc.add_one m (shiftCompl env),
        parityMuEvalAux_succ_even G hc m env]; change Ψ.lfp = (Φ.gfp)ᶜ; rw [hΨ_eq, complDualOp_lfp]
    · rw [parityMuEvalAux_succ_even G.complement hc.add_one m (shiftCompl env),
        parityMuEvalAux_succ_odd G hc m env]; change Ψ.gfp = (Φ.lfp)ᶜ; rw [hΨ_eq, complDualOp_gfp]

/-- Escape-or-parity winning condition for Eve relative to threshold `c` and targets `env`. -/
private def EscapeWin (G : ParityGame V) (c : ℕ) (env : ℕ → Set V) (play : ℕ → V) : Prop :=
  (∃ n : ℕ, (∀ j < n, c ≤ G.priority (play j)) ∧ G.priority (play n) < c ∧
    play (n + 1) ∈ env (G.priority (play n))) ∨
  ((∀ n : ℕ, c ≤ G.priority (play n)) ∧ G.EveWinsPlay play)

private theorem finite_range_priority_of_lt {G : ParityGame V} {d : ℕ}
    (hbd : ∀ v, G.priority v < d) : (Set.range G.priority).Finite :=
  (Set.finite_lt_nat d).subset (by rintro _ ⟨v, rfl⟩; exact hbd v)

private theorem escapeWin_complement_iff {G : ParityGame V}
    (hfin : (Set.range G.priority).Finite) (c : ℕ) (env : ℕ → Set V) (play : ℕ → V) :
    EscapeWin G.complement (c + 1) (shiftCompl env) play ↔ ¬ EscapeWin G c env play := by
  by_cases hex : ∃ n : ℕ, G.priority (play n) < c
  · classical
    set n₀ := Nat.find hex
    have hn₀_lt : G.priority (play n₀) < c := Nat.find_spec hex
    have hn₀_ge : ∀ j < n₀, c ≤ G.priority (play j) := fun j hj ↦ not_lt.mp (Nat.find_min hex hj)
    have huniq : ∀ n, (∀ j < n, c ≤ G.priority (play j)) → G.priority (play n) < c → n = n₀ :=
      fun n hge hlt ↦ le_antisymm (not_lt.mp fun h ↦ not_lt.mpr (hge n₀ h) hn₀_lt)
        (not_lt.mp fun h ↦ not_lt.mpr (hn₀_ge n h) hlt)
    have hL : EscapeWin G c env play ↔ play (n₀ + 1) ∈ env (G.priority (play n₀)) :=
      ⟨by rintro (⟨n, hge, hlt, hmem⟩ | ⟨hall, _⟩)
          exacts [huniq n hge hlt ▸ hmem, absurd hn₀_lt (not_lt.mpr (hall n₀))],
       fun hmem ↦ Or.inl ⟨n₀, hn₀_ge, hn₀_lt, hmem⟩⟩
    have hR : EscapeWin G.complement (c + 1) (shiftCompl env) play ↔
        play (n₀ + 1) ∉ env (G.priority (play n₀)) :=
      ⟨by rintro (⟨n, hge, hlt, hmem⟩ | ⟨hall, _⟩)
          · have heq := huniq n (fun j hj ↦ Nat.le_of_succ_le_succ (hge j hj))
              (Nat.lt_of_succ_lt_succ hlt)
            simpa [heq, shiftCompl] using hmem
          · exact absurd hn₀_lt (not_lt.mpr (Nat.le_of_succ_le_succ (hall n₀))),
       fun hnot ↦ Or.inl ⟨n₀, fun j hj ↦ Nat.succ_le_succ (hn₀_ge j hj),
          Nat.succ_lt_succ hn₀_lt, by simpa [shiftCompl] using hnot⟩⟩
    rw [hL, hR]
  · push Not at hex
    have hL : EscapeWin G c env play ↔ G.EveWinsPlay play :=
      ⟨by rintro (⟨n, _, hlt, _⟩ | ⟨_, hwin⟩); exacts [absurd hlt (not_lt.mpr (hex n)), hwin],
       fun hwin ↦ Or.inr ⟨hex, hwin⟩⟩
    have hR : EscapeWin G.complement (c + 1) (shiftCompl env) play ↔
        G.complement.EveWinsPlay play :=
      ⟨by rintro (⟨n, _, hlt, _⟩ | ⟨_, hwin⟩)
          exacts [absurd (Nat.lt_of_succ_lt_succ hlt) (not_lt.mpr (hex n)), hwin],
       fun hwin ↦ Or.inr ⟨fun n ↦ Nat.succ_le_succ (hex n), hwin⟩⟩
    rw [hL, hR, G.eveWinsPlay_complement_iff hfin play]

private theorem escapeWin_zero_iff (G : ParityGame V) (env : ℕ → Set V) (play : ℕ → V) :
    EscapeWin G 0 env play ↔ G.EveWinsPlay play :=
  ⟨by rintro (⟨_, _, hlt, _⟩ | ⟨_, hwin⟩); exacts [absurd hlt (Nat.not_lt_zero _), hwin],
   fun hwin ↦ Or.inr ⟨fun _ ↦ Nat.zero_le _, hwin⟩⟩

private theorem escapeWin_cons_iff (G : ParityGame V) (c : ℕ) (env : ℕ → Set V)
    (play : ℕ → V) (h0 : c ≤ G.priority (play 0)) :
    EscapeWin G c env play ↔ EscapeWin G c env (fun n ↦ play (n + 1)) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨n, hge, hlt, hmem⟩ | ⟨hall, hwin⟩)
    · cases n with
      | zero => exact absurd hlt (not_lt.mpr h0)
      | succ m => exact Or.inl ⟨m, fun j hj ↦ hge (j + 1) (Nat.succ_lt_succ hj), hlt, hmem⟩
    · exact Or.inr ⟨fun n ↦ hall (n + 1),
        by simpa [Nat.add_comm] using (G.eveWinsPlay_shift_iff play 1).mpr hwin⟩
  · rintro (⟨m, hge, hlt, hmem⟩ | ⟨hall, hwin⟩)
    · exact Or.inl ⟨m + 1, fun j hj ↦ by cases j with
        | zero => exact h0 | succ r => exact hge r (Nat.lt_of_succ_lt_succ hj), hlt, hmem⟩
    · exact Or.inr ⟨fun n ↦ by cases n with | zero => exact h0 | succ m => exact hall m,
        (G.eveWinsPlay_shift_iff play 1).mp (by simpa [Nat.add_comm] using hwin)⟩

private def consPlay (u : V) (tail : ℕ → V) : ℕ → V
  | 0 => u
  | n + 1 => tail n

private theorem isPlay_consPlay {G : ParityGame V} {u : V} {tail : ℕ → V}
    (hstep : tail 0 ∈ G.succs u) (htail : G.IsPlay tail) : G.IsPlay (consPlay u tail)
  | 0 => hstep
  | m + 1 => htail m

private theorem followsPositional_consPlay {G : ParityGame V} {p : ParityPlayer}
    {f : TurnArena.PositionalStrategy V} {u : V} {tail : ℕ → V}
    (h0 : G.owner u = p → tail 0 = f u) (htail : G.FollowsPositionalStrategy p f tail) :
    G.FollowsPositionalStrategy p f (consPlay u tail)
  | 0, hn => h0 hn
  | m + 1, hn => htail m hn

private theorem eveWinsPlay_of_infOften_eq_min {G : ParityGame V} {play : ℕ → V} {c : ℕ}
    (hge : ∀ n : ℕ, c ≤ G.priority (play n)) (hinf : c ∈ G.infOftenPriorities play)
    (hc : Even c) : G.EveWinsPlay play :=
  G.eveWinsPlay_iff_exists_even_infOften.mpr ⟨c, hinf, hc, fun d hd hdin ↦ by
    obtain ⟨n, hn⟩ := ((G.mem_infOftenPriorities_iff play d).mp hdin).exists
    exact (not_le_of_gt hd) (hn ▸ hge n)⟩

private theorem exists_succ_of_lfpApprox_mem {Φ : Set V →o Set V} {v : V} (hv : v ∈ Φ.lfp) :
    ∃ β : Ordinal.{u}, v ∈ Φ (OrdinalApprox.lfpApprox Φ ⊥ β) ∧
      v ∉ OrdinalApprox.lfpApprox Φ ⊥ β ∧
      ∀ γ : Ordinal.{u}, v ∈ OrdinalApprox.lfpApprox Φ ⊥ γ → β + 1 ≤ γ := by
  set S : Set Ordinal.{u} := {α : Ordinal.{u} | v ∈ OrdinalApprox.lfpApprox Φ ⊥ α}
  have hne : S.Nonempty := ⟨Cardinal.ord (Order.succ #(Set V)), by
    change v ∈ OrdinalApprox.lfpApprox Φ ⊥ _; rw [OrdinalApprox.lfpApprox_ord_eq_lfp]; exact hv⟩
  set α : Ordinal.{u} := sInf S
  have hα_mem : α ∈ S := csInf_mem hne
  have hα_ne_zero : α ≠ 0 := fun h0 ↦ by
    have : v ∈ OrdinalApprox.lfpApprox Φ ⊥ 0 := h0 ▸ hα_mem
    simp [OrdinalApprox.lfpApprox_zero] at this
  have hnot_pre : ¬ Order.IsSuccPrelimit α := fun hpre ↦ by
    have hmem : v ∈ OrdinalApprox.lfpApprox Φ ⊥ α := hα_mem
    rw [OrdinalApprox.lfpApprox_of_isSuccLimit Φ (Ordinal.isSuccLimit_iff.mpr ⟨hα_ne_zero, hpre⟩),
      Set.iSup_eq_iUnion, Set.mem_iUnion] at hmem
    obtain ⟨⟨b, hb⟩, hvb⟩ := hmem; exact (not_le_of_gt hb) (csInf_le (OrderBot.bddBelow S) hvb)
  rw [Order.isSuccPrelimit_iff_succ_lt] at hnot_pre; push Not at hnot_pre
  obtain ⟨β, hβα, hle⟩ := hnot_pre
  have hα_eq : α = β + 1 := by
    rw [Order.succ_eq_add_one] at hle; exact le_antisymm hle (Order.add_one_le_of_lt hβα)
  have hmem_succ : v ∈ Φ (OrdinalApprox.lfpApprox Φ ⊥ β) := by
    have h1 : v ∈ OrdinalApprox.lfpApprox Φ ⊥ (β + 1) := hα_eq ▸ hα_mem
    rwa [OrdinalApprox.lfpApprox_add_one Φ bot_le β] at h1
  exact ⟨β, hmem_succ, fun hvb ↦ (not_le_of_gt hβα) (csInf_le (OrderBot.bddBelow S) hvb),
    fun γ hγ ↦ hα_eq ▸ csInf_le (OrderBot.bddBelow S) hγ⟩

private theorem antitone_ordinal_stabilizes (s : ℕ → Ordinal.{u}) (hanti : ∀ n, s (n + 1) ≤ s n) :
    ∃ N : ℕ, ∀ n ≥ N, s n = s N := by
  obtain ⟨N, hN⟩ := csInf_mem (show (Set.range s).Nonempty from ⟨s 0, 0, rfl⟩)
  exact ⟨N, fun n hn ↦ le_antisymm (antitone_nat_of_succ_le hanti hn)
    (hN ▸ csInf_le (OrderBot.bddBelow (Set.range s)) ⟨n, rfl⟩)⟩

/-- Uniform positional-strategy statement for Eve on `parityMuEvalAux G c k env`. -/
private def EveEscapeInv (G : ParityGame V) (c k : ℕ) (env : ℕ → Set V) : Prop :=
  ∃ f : TurnArena.PositionalStrategy V, G.IsLegalPositionalStrategy .eve f ∧
    ∀ v₀ ∈ parityMuEvalAux G c k env, ∀ play : ℕ → V,
      play 0 = v₀ → G.IsPlay play → G.FollowsPositionalStrategy .eve f play →
      EscapeWin G c env play

/-- Adam's uniform positional strategy on `(parityMuEvalAux G c k env)ᶜ`, obtained by duality. -/
private theorem adamEscape_of_complement {G : ParityGame V} {c k : ℕ}
    (hbd : ∀ v, G.priority v < c + k) (env : ℕ → Set V)
    (hcomp : EveEscapeInv G.complement (c + 1) k (shiftCompl env)) :
    ∃ g : TurnArena.PositionalStrategy V, G.IsLegalPositionalStrategy .adam g ∧
      ∀ v₀ ∉ parityMuEvalAux G c k env, ∀ play : ℕ → V,
        play 0 = v₀ → G.IsPlay play → G.FollowsPositionalStrategy .adam g play →
        ¬ EscapeWin G c env play := by
  obtain ⟨g, hg, hg_win⟩ := hcomp
  refine ⟨g, fun v hown ↦ hg v (by simp [hown]), fun v₀ hv₀ play h0 hplay hfol ↦ ?_⟩
  exact (escapeWin_complement_iff (finite_range_priority_of_lt hbd) c env play).mp
    (hg_win v₀ (by rw [parityMuEvalAux_complement]; exact hv₀) play h0 hplay
      fun n hown ↦ hfol n (by cases h : G.owner (play n) <;> simp [h] at hown ⊢))

/-- One-step positional trap property for Eve's uniform winning strategy. -/
private theorem eve_step_trap {G : ParityGame V} {c k : ℕ}
    (hbd : ∀ v, G.priority v < c + k) {env : ℕ → Set V}
    (hcomp : EveEscapeInv G.complement (c + 1) k (shiftCompl env))
    {f : TurnArena.PositionalStrategy V} (hf : G.IsLegalPositionalStrategy .eve f)
    (hf_win : ∀ v₀ ∈ parityMuEvalAux G c k env, ∀ play : ℕ → V,
      play 0 = v₀ → G.IsPlay play → G.FollowsPositionalStrategy .eve f play →
      EscapeWin G c env play)
    {u v : V} (hu : u ∈ parityMuEvalAux G c k env) (hstep : v ∈ G.succs u)
    (hf_step : G.owner u = .eve → v = f u) :
    (c ≤ G.priority u → v ∈ parityMuEvalAux G c k env) ∧
    (G.priority u < c → v ∈ env (G.priority u)) := by
  obtain ⟨g, hg, hg_win⟩ := adamEscape_of_complement hbd env hcomp
  let tail := G.jointPlay f.toStrategy g.toStrategy v; let play := consPlay u tail
  have htail : G.IsPlay tail := G.isPlay_jointPlay hf.isLegalStrategy hg.isLegalStrategy v
  have hesc : EscapeWin G c env play := hf_win u hu play rfl
    (isPlay_consPlay (by simpa [tail] using hstep) htail)
    (followsPositional_consPlay (by simpa [tail] using hf_step)
      ((G.followsStrategy_toStrategy_iff .eve f tail).mp
        (G.followsStrategy_eve_jointPlay f.toStrategy g.toStrategy v)))
  refine ⟨fun hge ↦ by_contra fun hv ↦ hg_win v hv tail rfl htail
      ((G.followsStrategy_toStrategy_iff .adam g tail).mp
        (G.followsStrategy_adam_jointPlay f.toStrategy g.toStrategy v))
      ((escapeWin_cons_iff G c env play hge).mp hesc), fun hlt ↦ ?_⟩
  rcases hesc with ⟨n, hge, _, hmem⟩ | ⟨hall, _⟩
  · cases n with
    | zero => simpa [play, consPlay, tail] using hmem
    | succ m => exact absurd hlt (not_lt.mpr (hge 0 (Nat.zero_lt_succ m)))
  · exact absurd hlt (not_lt.mpr (hall 0))

/-- Base case (`k = 0`) of Eve's uniform positional-strategy induction. -/
private theorem eveEscapeInv_zero {G : ParityGame V} (hSF : G.IsSinkFree)
    {c : ℕ} (hbd : ∀ v, G.priority v < c) (env : ℕ → Set V) : EveEscapeInv G c 0 env := by
  classical
  let f : TurnArena.PositionalStrategy V := fun v ↦
    if h : G.owner v = .eve ∧ ∃ w ∈ G.succs v, w ∈ env (G.priority v) then
      h.2.choose
    else G.defaultPositionalStrategy v
  refine ⟨f, fun v hown ↦ by
      dsimp only [f]; split_ifs with h
      exacts [h.2.choose_spec.1, hSF.isLegalPositionalStrategy_default .eve v hown],
    fun v₀ hv₀ play h0 hplay hfol ↦ Or.inl ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      hbd (play 0), ?_⟩⟩
  rw [h0]
  rcases hv₀ with ⟨hown, hex⟩ | ⟨_, hall⟩
  · have hcond : G.owner v₀ = .eve ∧ ∃ w ∈ G.succs v₀, w ∈ env (G.priority v₀) := ⟨hown, hex⟩
    rw [show play 1 = f v₀ by simpa [h0] using hfol 0 (by simpa [h0] using hown)]
    dsimp only [f]; split_ifs; exact hcond.2.choose_spec.2
  · exact hall (play 1) (by simpa [h0] using hplay 0)

/-- Inductive step for Eve at an even priority `c` (`gfp` block). -/
private theorem eveEscapeInv_even {G : ParityGame V} {c k : ℕ} (hc : Even c) (env : ℕ → Set V)
    (ih : ∀ env' : ℕ → Set V, EveEscapeInv G (c + 1) k env') : EveEscapeInv G c (k + 1) env := by
  let Φ : Set V →o Set V :=
    ⟨fun X ↦ parityMuEvalAux G (c + 1) k (envUpdate env c X),
      fun _ _ hX ↦ parityMuEvalAux_mono G (c + 1) k (envUpdate_mono le_rfl hX c)⟩
  set W : Set V := parityMuEvalAux G c (k + 1) env
  have hW_fix : parityMuEvalAux G (c + 1) k (envUpdate env c W) = W := by
    change Φ W = W; rw [show W = Φ.gfp from parityMuEvalAux_succ_even G hc k env, Φ.map_gfp]
  obtain ⟨f, hf, hf_win⟩ := ih (envUpdate env c W)
  refine ⟨f, hf, fun v₀ hv₀ play h0 hplay hfol ↦ ?_⟩
  by_cases hex : ∃ n : ℕ, G.priority (play n) < c
  · classical
    set n₀ := Nat.find hex
    have hn₀_lt : G.priority (play n₀) < c := Nat.find_spec hex
    have hn₀_ge : ∀ j < n₀, c ≤ G.priority (play j) := fun j hj ↦ not_lt.mp (Nat.find_min hex hj)
    have hreach : ∀ t ≤ n₀, play t ∈ W → play (n₀ + 1) ∈ env (G.priority (play n₀)) := by
      intro t
      induction hrem : n₀ - t using Nat.strong_induction_on generalizing t with
      | _ d ihd =>
        intro ht hpt
        rcases hf_win (play t) (hW_fix.symm ▸ hpt) (fun i ↦ play (t + i)) rfl
            (hplay.shift t) (hfol.shift t) with ⟨r, hr_ge, hr_lt, hr_mem⟩ | ⟨hall, _⟩
        · dsimp only at hr_ge hr_lt hr_mem
          have htr_le : t + r ≤ n₀ := by_contra fun hgt ↦ by
            have hge' := hr_ge (n₀ - t) (by omega); rw [Nat.add_sub_of_le ht] at hge'; omega
          rcases eq_or_lt_of_le htr_le with heq | hlt
          · rw [← Nat.add_assoc, heq] at hr_mem; simpa [ne_of_lt hn₀_lt] using hr_mem
          · have hprio : G.priority (play (t + r)) = c :=
              le_antisymm (Nat.lt_succ_iff.mp hr_lt) (hn₀_ge (t + r) hlt)
            have hnext : play (t + r + 1) ∈ W := by
              rw [hprio, envUpdate_self] at hr_mem; simpa [Nat.add_assoc] using hr_mem
            exact ihd (n₀ - (t + r + 1)) (by omega) (t + r + 1) rfl (Nat.succ_le_of_lt hlt) hnext
        · dsimp only at hall; have hge' := hall (n₀ - t); rw [Nat.add_sub_of_le ht] at hge'; omega
    exact Or.inl ⟨n₀, hn₀_ge, hn₀_lt, hreach 0 (Nat.zero_le n₀) (h0.symm ▸ hv₀)⟩
  · push Not at hex; refine Or.inr ⟨hex, ?_⟩
    by_cases hinf : c ∈ G.infOftenPriorities play
    · exact eveWinsPlay_of_infOften_eq_min hex hinf hc
    · rw [G.mem_infOftenPriorities_iff, Filter.not_frequently, Filter.eventually_atTop] at hinf
      obtain ⟨N, hN⟩ := hinf; classical
      let S : Finset ℕ := (Finset.range (N + 1)).filter (fun t ↦ play t ∈ W)
      have hSne : S.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), h0.symm ▸ hv₀⟩⟩
      set t₀ := S.max' hSne
      rcases hf_win (play t₀) (hW_fix.symm ▸ (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2)
          (fun i ↦ play (t₀ + i)) rfl (hplay.shift t₀) (hfol.shift t₀) with
        ⟨r, _, hr_lt, hr_mem⟩ | ⟨_, hwin⟩
      · dsimp only at hr_lt hr_mem
        have hprio : G.priority (play (t₀ + r)) = c :=
          le_antisymm (Nat.lt_succ_iff.mp hr_lt) (hex (t₀ + r))
        have hltN : t₀ + r < N := by_contra fun hgeN ↦ hN (t₀ + r) (not_lt.mp hgeN) hprio
        have hnext : play (t₀ + r + 1) ∈ W := by
          rw [hprio, envUpdate_self] at hr_mem; simpa [Nat.add_assoc] using hr_mem
        have hle_max := Finset.le_max' S _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnext⟩)
        omega
      · exact (G.eveWinsPlay_shift_iff play t₀).mp hwin

/-- Inductive step for Eve at an odd priority `c` (`lfp` block) via transfinite ordinal ranks. -/
private theorem eveEscapeInv_odd {G : ParityGame V} (hSF : G.IsSinkFree)
    {c k : ℕ} (hc : Odd c) (hbd : ∀ v, G.priority v < c + (k + 1)) (env : ℕ → Set V)
    (ihG : ∀ env' : ℕ → Set V, EveEscapeInv G (c + 1) k env')
    (ihComp : ∀ env' : ℕ → Set V, EveEscapeInv G.complement (c + 2) k env') :
    EveEscapeInv G c (k + 1) env := by
  classical
  let Φ : Set V →o Set V :=
    ⟨fun X ↦ parityMuEvalAux G (c + 1) k (envUpdate env c X),
      fun _ _ hX ↦ parityMuEvalAux_mono G (c + 1) k (envUpdate_mono le_rfl hX c)⟩
  set W : Set V := parityMuEvalAux G c (k + 1) env
  have hW_eq : W = Φ.lfp := parityMuEvalAux_succ_odd G hc k env
  let B : Ordinal.{u} → Set V := OrdinalApprox.lfpApprox Φ ⊥
  let fSub (β : Ordinal.{u}) := (ihG (envUpdate env c (B β))).choose
  have hfSub_legal (β : Ordinal.{u}) := (ihG (envUpdate env c (B β))).choose_spec.1
  have hfSub_win (β : Ordinal.{u}) := (ihG (envUpdate env c (B β))).choose_spec.2
  let rk (v : V) : Ordinal.{u} :=
    if hv : v ∈ W then (exists_succ_of_lfpApprox_mem (hW_eq ▸ hv)).choose else 0
  have hrk_eq {v : V} (hv : v ∈ W) :
      rk v = (exists_succ_of_lfpApprox_mem (hW_eq ▸ hv)).choose := by
        dsimp only [rk]; split_ifs; rfl
  have hrk_mem {v : V} (hv : v ∈ W) : v ∈ Φ (B (rk v)) :=
    hrk_eq hv ▸ (exists_succ_of_lfpApprox_mem (hW_eq ▸ hv)).choose_spec.1
  have hrk_min {v : V} (hv : v ∈ W) (γ : Ordinal.{u}) (hγ : v ∈ B γ) : rk v + 1 ≤ γ :=
    hrk_eq hv ▸ (exists_succ_of_lfpApprox_mem (hW_eq ▸ hv)).choose_spec.2.2 γ hγ
  have hB_sub_W (β : Ordinal.{u}) : B β ⊆ W :=
    hW_eq.symm ▸ OrdinalApprox.lfpApprox_le_of_mem_fixedPoints Φ Φ.isFixedPt_lfp bot_le β
  have hbd' (v : V) : G.priority v < (c + 1) + k := by have := hbd v; omega
  let f : TurnArena.PositionalStrategy V := fun v ↦
    if v ∈ W then fSub (rk v) v else G.defaultPositionalStrategy v
  refine ⟨f, fun v hown ↦ by
      dsimp only [f]; split_ifs with hv
      exacts [hfSub_legal (rk v) v hown, hSF.isLegalPositionalStrategy_default .eve v hown],
    fun v₀ hv₀ play h0 hplay hfol ↦ ?_⟩
  have hstep : ∀ n, play n ∈ W →
      (c + 1 ≤ G.priority (play n) → play (n + 1) ∈ W ∧ rk (play (n + 1)) ≤ rk (play n)) ∧
      (G.priority (play n) = c → play (n + 1) ∈ W ∧ rk (play (n + 1)) < rk (play n)) ∧
      (G.priority (play n) < c → play (n + 1) ∈ env (G.priority (play n))) := fun n hnW ↦ by
    have htrap := eve_step_trap hbd' (ihComp (shiftCompl (envUpdate env c (B (rk (play n))))))
      (hfSub_legal (rk (play n))) (hfSub_win (rk (play n))) (hrk_mem hnW) (hplay n)
      (fun hown ↦ by simpa [f, ite_eq_left_iff.mpr (fun hn ↦ absurd hnW hn)] using hfol n hown)
    refine ⟨fun hge ↦ ?_, fun heq ↦ ?_,
      fun hlt ↦ by simpa [ne_of_lt hlt] using htrap.2 (by omega)⟩
    · have hmemB : play (n + 1) ∈ B (rk (play n) + 1) := by
        rw [show B (rk (play n) + 1) = Φ (B (rk (play n))) from
          OrdinalApprox.lfpApprox_add_one Φ bot_le _]
        exact htrap.1 hge
      exact ⟨hB_sub_W _ hmemB, Order.succ_le_succ_iff.mp
        (by simpa only [Order.succ_eq_add_one] using hrk_min (hB_sub_W _ hmemB) _ hmemB)⟩
    · have hmemB : play (n + 1) ∈ B (rk (play n)) := by simpa [heq] using htrap.2 (by omega)
      exact ⟨hB_sub_W _ hmemB, Order.add_one_le_iff.mp (hrk_min (hB_sub_W _ hmemB) _ hmemB)⟩
  have hstay_of : ∀ m, (∀ j < m, c ≤ G.priority (play j)) → play m ∈ W := fun m ↦ by
    induction m with
    | zero => intro _; exact h0.symm ▸ hv₀
    | succ r ihr =>
      intro hge; have hrW := ihr fun j hj ↦ hge j (Nat.lt_succ_of_lt hj)
      rcases eq_or_lt_of_le (hge r (Nat.lt_succ_self r)) with heq | hgt
      exacts [((hstep r hrW).2.1 heq.symm).1, ((hstep r hrW).1 hgt).1]
  by_cases hex : ∃ n : ℕ, G.priority (play n) < c
  · set n₀ := Nat.find hex
    have hn₀_lt : G.priority (play n₀) < c := Nat.find_spec hex
    have hn₀_ge : ∀ j < n₀, c ≤ G.priority (play j) := fun j hj ↦ not_lt.mp (Nat.find_min hex hj)
    exact Or.inl ⟨n₀, hn₀_ge, hn₀_lt, (hstep n₀ (hstay_of n₀ hn₀_ge)).2.2 hn₀_lt⟩
  · push Not at hex
    have hstay (n : ℕ) : play n ∈ W := hstay_of n fun j _ ↦ hex j
    have hanti (n : ℕ) : rk (play (n + 1)) ≤ rk (play n) :=
      (eq_or_lt_of_le (hex n)).elim (fun h ↦ le_of_lt ((hstep n (hstay n)).2.1 h.symm).2)
        (fun h ↦ ((hstep n (hstay n)).1 h).2)
    obtain ⟨N, hN⟩ := antitone_ordinal_stabilizes (fun n ↦ rk (play n)) hanti
    set β : Ordinal.{u} := rk (play N)
    have hge1 (i : ℕ) : c + 1 ≤ G.priority (play (N + i)) :=
      (eq_or_lt_of_le (hex (N + i))).elim (fun heq ↦ by
        have hlt' := ((hstep (N + i) (hstay (N + i))).2.1 heq.symm).2
        rw [hN (N + i + 1) (by omega), hN (N + i) (by omega)] at hlt'
        exact absurd hlt' (lt_irrefl β)) id
    have hfol_sub : G.FollowsPositionalStrategy .eve (fSub β) (fun i ↦ play (N + i)) := fun i h ↦ by
      have hmemW := hstay (N + i); have hrkeq : rk (play (N + i)) = β := hN (N + i) (by omega)
      simpa [Nat.add_assoc, f, ite_eq_left_iff.mpr (fun hn ↦ absurd hmemW hn), hrkeq] using
        hfol (N + i) h
    rcases hfSub_win β (play N) (hrk_mem (hstay N)) (fun i ↦ play (N + i)) rfl
        (hplay.shift N) hfol_sub with ⟨r, _, hr_lt, _⟩ | ⟨_, hwin⟩
    exacts [absurd hr_lt (not_lt.mpr (hge1 r)), Or.inr ⟨hex,
      (G.eveWinsPlay_shift_iff play N).mp hwin⟩]

private theorem eveEscapeInv_all (k : ℕ) :
    ∀ (G : ParityGame V), G.IsSinkFree → ∀ (c : ℕ), (∀ v, G.priority v < c + k) →
      ∀ env : ℕ → Set V, EveEscapeInv G c k env := by
  induction k with
  | zero => intro G hSF c hbd env; exact eveEscapeInv_zero hSF (by simpa using hbd) env
  | succ m ihm =>
    intro G hSF c hbd env
    have ihG := ihm G hSF (c + 1) (fun v ↦ by have := hbd v; omega)
    have ihComp := ihm G.complement hSF (c + 2) (fun v ↦ by have := hbd v; simp; omega)
    exact (Nat.even_or_odd c).elim (fun hc ↦ eveEscapeInv_even hc env ihG)
      (fun hc ↦ eveEscapeInv_odd hSF hc hbd env ihG ihComp)

private theorem uniform_strategies_parityMuEval {G : ParityGame V} (hSF : G.IsSinkFree)
    {d : ℕ} (hbd : ∀ v, G.priority v < d) :
    (∃ f : TurnArena.PositionalStrategy V, G.IsLegalPositionalStrategy .eve f ∧
      ∀ v₀ ∈ parityMuEval G d, ∀ play : ℕ → V, play 0 = v₀ → G.IsPlay play →
        G.FollowsPositionalStrategy .eve f play → G.EveWinsPlay play) ∧
    (∃ g : TurnArena.PositionalStrategy V, G.IsLegalPositionalStrategy .adam g ∧
      ∀ v₀ ∉ parityMuEval G d, ∀ play : ℕ → V, play 0 = v₀ → G.IsPlay play →
        G.FollowsPositionalStrategy .adam g play → ¬ G.EveWinsPlay play) := by
  obtain ⟨f, hf, hf_win⟩ := eveEscapeInv_all d G hSF 0 (by simpa using hbd) (fun _ ↦ ∅)
  obtain ⟨g, hg, hg_win⟩ := adamEscape_of_complement (c := 0) (k := d) (by simpa using hbd)
    (fun _ ↦ ∅) (eveEscapeInv_all d G.complement hSF 1
      (fun v ↦ by have := hbd v; simp; omega) (shiftCompl (fun _ ↦ ∅)))
  exact ⟨⟨f, hf, fun v₀ hv₀ play h0 hplay hfol ↦
      (escapeWin_zero_iff G _ play).mp (hf_win v₀ hv₀ play h0 hplay hfol)⟩,
    ⟨g, hg, fun v₀ hv₀ play h0 hplay hfol ↦
      mt (escapeWin_zero_iff G _ play).mpr (hg_win v₀ hv₀ play h0 hplay hfol)⟩⟩

/-- **Emerson–Jutla Parity-Game Evaluation Theorem**: for every sink-free parity game `G` on an
arbitrary vertex type `V` with priorities strictly below `d`, a vertex `v` belongs to the nested
alternating `ν`/`μ` evaluation `parityMuEval G d` if and only if Eve has a winning strategy from
`v`. -/
theorem emersonJutla_parityMuEval_iff_eveWinsFrom
    (G : ParityGame V) (hSF : G.IsSinkFree) {d : ℕ} (hbd : ∀ v, G.priority v < d) :
    ∀ v : V, v ∈ parityMuEval G d ↔ G.EveWinsFrom v := by
  obtain ⟨⟨f, hf, hf_win⟩, ⟨g, hg, hg_win⟩⟩ := uniform_strategies_parityMuEval hSF hbd
  intro v
  refine ⟨fun hv ↦ ⟨f.toStrategy, hf.isLegalStrategy, fun play h0 hplay hfol ↦
      hf_win v hv play h0 hplay ((G.followsStrategy_toStrategy_iff .eve f play).mp hfol)⟩,
    fun ⟨σ, hσ, hσ_win⟩ ↦ by_contra fun hv ↦ ?_⟩
  let play := G.jointPlay σ g.toStrategy v
  have hplay := G.isPlay_jointPlay hσ hg.isLegalStrategy v
  exact hg_win v hv play rfl hplay
    ((G.followsStrategy_toStrategy_iff .adam g play).mp
      (G.followsStrategy_adam_jointPlay σ g.toStrategy v))
    (hσ_win play rfl hplay (G.followsStrategy_eve_jointPlay σ g.toStrategy v))

/-- **Emerson–Jutla Positional Determinacy Corollary**: every sink-free parity game with bounded
priorities is uniformly positionally determined on arbitrary vertex sets. -/
theorem emersonJutla_positionalDeterminacy
    (G : ParityGame V) (hSF : G.IsSinkFree) {d : ℕ} (hbd : ∀ v, G.priority v < d) :
    G.IsPositionallyDetermined := by
  obtain ⟨⟨f, hf, hf_win⟩, ⟨g, hg, hg_win⟩⟩ := uniform_strategies_parityMuEval hSF hbd
  refine ⟨f, g, hf, hg, fun v ↦ ?_⟩
  by_cases hv : v ∈ parityMuEval G d
  exacts [Or.inl ⟨hf, hf_win v hv⟩, Or.inr ⟨hg, hg_win v hv⟩]

/-- **Alternating μ/ν De Morgan Duality, Ordinal Approximants, and Parity-Game Evaluation**:
unifies semantic De Morgan duality of Kozen's modal μ-calculus, transfinite De Morgan duality and
cardinal stabilization of `OrdinalApprox.lfpApprox` / `gfpApprox`, and Emerson–Jutla's parity-game
evaluation theorem. -/
theorem alternatingMuNu_deMorganDual_parityApproximants
    {S Act PropVar Var : Type*}
    (K : KripkeFrame S Act PropVar) (ρ : Var → Set S) (φ : MuFormula PropVar Act Var)
    {L : Type v} [CompleteBooleanAlgebra L] (op : L →o L) (α : Ordinal.{v})
    (G : ParityGame V) (hSF : G.IsSinkFree) {d : ℕ} (hbd : ∀ v, G.priority v < d) :
    evalFormula K ρ (dualFormula φ) = (evalFormula K (fun x ↦ (ρ x)ᶜ) φ)ᶜ ∧
    (OrdinalApprox.lfpApprox (complDualOp op) ⊥ α)ᶜ = OrdinalApprox.gfpApprox op ⊤ α ∧
    OrdinalApprox.lfpApprox op ⊥ (Cardinal.ord (Order.succ #L)) = op.lfp ∧
    (∀ v : V, v ∈ parityMuEval G d ↔ G.EveWinsFrom v) :=
  ⟨evalFormula_dualFormula K ρ φ, lfpApprox_complDualOp_compl op α,
    OrdinalApprox.lfpApprox_ord_eq_lfp op, emersonJutla_parityMuEval_iff_eveWinsFrom G hSF hbd⟩

end EmersonJutla

/-! ## Section 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

/- Mutual even/odd system on `Set ℕ`: Bekić simultaneous elimination computes
`({n | Even n}, {n | Odd n})`. -/
example :
    let F : Set ℕ × Set ℕ →o Set ℕ :=
      ⟨fun p ↦ {n : ℕ | n = 0 ∨ ∃ m ∈ p.2, n = m + 1}, fun _ _ h _ hx ↦
        hx.elim Or.inl fun ⟨m, hm, hm'⟩ ↦ Or.inr ⟨m, h.2 hm, hm'⟩⟩
    let G : Set ℕ × Set ℕ →o Set ℕ :=
      ⟨fun p ↦ {n : ℕ | ∃ m ∈ p.1, n = m + 1}, fun _ _ h _ ⟨m, hm, hm'⟩ ↦ ⟨m, h.1 hm, hm'⟩⟩
    (F.prod G).lfp = ({n : ℕ | Even n}, {n : ℕ | Odd n}) ∧
    ((bekicReducedLfp F G).lfp, bekicInnerLfp G (bekicReducedLfp F G).lfp) =
      ({n : ℕ | Even n}, {n : ℕ | Odd n}) := by
  intro F G
  have hlfp : (F.prod G).lfp = ({n : ℕ | Even n}, {n : ℕ | Odd n}) := by
    refine le_antisymm (OrderHom.lfp_le (F.prod G) (Prod.mk_le_mk.mpr ⟨?_, ?_⟩)) ?_
    · rintro n (rfl | ⟨m, ⟨k, rfl⟩, rfl⟩); exacts [⟨0, rfl⟩, ⟨k + 1, by omega⟩]
    · rintro n ⟨m, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by omega⟩
    · set p := (F.prod G).lfp
      have hF : F p = p.1 := congrArg Prod.fst (F.prod G).map_lfp
      have hG : G p = p.2 := congrArg Prod.snd (F.prod G).map_lfp
      have hboth : ∀ n : ℕ, (Even n → n ∈ p.1) ∧ (Odd n → n ∈ p.2) := fun n ↦ by
        induction n with
        | zero => exact ⟨fun _ ↦ hF ▸ Or.inl rfl, fun hodd ↦ absurd hodd (by decide)⟩
        | succ m ihm =>
          exact ⟨fun hev ↦ hF ▸ Or.inr ⟨m, ihm.2 (Nat.not_even_iff_odd.mp
              (Nat.even_add_one.mp hev)), rfl⟩,
            fun hodd ↦ hG ▸ ⟨m, ihm.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)), rfl⟩⟩
      exact Prod.mk_le_mk.mpr ⟨fun n hn ↦ (hboth n).1 hn, fun n hn ↦ (hboth n).2 hn⟩
  exact ⟨hlfp, (bekicLemma_simultaneousLfp_nestedElimination F G).symm.trans hlfp⟩

/- Concrete 2-state Kripke frame and Büchi alternating `ν X. μ Y. ...` formula of alternation
depth `2` witnessing nontrivial modal μ-calculus evaluation and De Morgan duality. -/
example :
    let K : KripkeFrame (Fin 2) Unit Unit :=
      { step := fun _ s ↦ if s = 0 then {0, 1} else {1}, val := fun _ ↦ {0} }
    let φ : MuFormula Unit Unit Bool :=
      .nu true (.mu false
        (.disj (.conj (.atom ()) (.diamond () (.var true))) (.diamond () (.var false))))
    alternationDepth φ = 2 ∧
    evalFormula K (fun _ ↦ ∅) φ = {0} ∧
    evalFormula K (fun _ ↦ Set.univ) (dualFormula φ) = {1} := by
  intro K φ
  have heval : evalFormula K (fun _ ↦ ∅) φ = {0} := by
    let Φ : Set (Fin 2) →o Set (Fin 2) :=
      ⟨fun X ↦ evalFormula K (envUpdate (fun _ : Bool ↦ (∅ : Set (Fin 2))) true X)
          (.mu false (.disj (.conj (.atom ()) (.diamond () (.var true)))
            (.diamond () (.var false)))),
        fun _ _ hX ↦ evalFormula_mono K _ (envUpdate_mono le_rfl hX true)⟩
    change Φ.gfp = {0}
    refine le_antisymm (OrderHom.gfp_le Φ fun X hX s hs ↦ ?_) (OrderHom.le_gfp Φ fun s hs ↦ ?_)
    · fin_cases s
      · simp
      · exfalso
        let Ψ : Set (Fin 2) →o Set (Fin 2) :=
          ⟨fun Y ↦ evalFormula K
              (envUpdate (envUpdate (fun _ : Bool ↦ (∅ : Set (Fin 2))) true X) false Y)
              (.disj (.conj (.atom ()) (.diamond () (.var true))) (.diamond () (.var false))),
            fun _ _ hY ↦ evalFormula_mono K _ (envUpdate_mono le_rfl hY false)⟩
        have hsub : Ψ.lfp ⊆ {0} := OrderHom.lfp_le Ψ fun t ht ↦ by
          fin_cases t
          · simp
          · rcases ht with ⟨ht0, _⟩ | ⟨w, hw, hw0⟩
            · simp [K, evalFormulaHom] at ht0
            · have hw' : w = 1 := by simpa [K] using hw
              subst hw'
              change (1 : Fin 2) ∈
                envUpdate (envUpdate (fun _ : Bool ↦ ∅) true X) false {0} false at hw0
              simp at hw0
        have h10 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hsub (hX hs)
        simp at h10
    · simp only [Set.mem_singleton_iff] at hs; subst hs
      change (0 : Fin 2) ∈ evalFormula K (envUpdate (fun _ : Bool ↦ (∅ : Set (Fin 2))) true {0})
        (.mu false (.disj (.conj (.atom ()) (.diamond () (.var true))) (.diamond () (.var false))))
      rw [evalFormula_mu, ← OrderHom.map_lfp]
      refine Or.inl ⟨by simp [K, evalFormulaHom], ⟨0, by simp [K], ?_⟩⟩
      change (0 : Fin 2) ∈ envUpdate (envUpdate _ true {0}) false _ true; simp
  have hdual : evalFormula K (fun _ ↦ Set.univ) (dualFormula φ) = {1} := by
    have h1 := evalFormula_dualFormula K (fun _ ↦ Set.univ) φ
    have hcompl : (fun _ : Bool ↦ (Set.univ : Set (Fin 2))ᶜ) = fun _ ↦ ∅ := by funext _; simp
    rw [hcompl, heval] at h1; rw [h1]; ext s; fin_cases s <;> simp
  exact ⟨rfl, heval, hdual⟩

/- Concrete 2-vertex sink-free parity game on `Fin 2` with priorities `< 2` witnessing
Emerson–Jutla's theorem on both a winning vertex (`0`) and a losing vertex (`1`). -/
example :
    let G : ParityGame (Fin 2) :=
      { owner := fun v ↦ if v = 0 then .eve else .adam
        succs := fun v ↦ if v = 0 then {0, 1} else {1}
        priority := fun v ↦ v.val }
    G.IsSinkFree ∧ (∀ v, G.priority v < 2) ∧
    (0 ∈ parityMuEval G 2 ∧ G.EveWinsFrom 0) ∧
    (1 ∉ parityMuEval G 2 ∧ ¬ G.EveWinsFrom 1) := by
  intro G
  have hSF : G.IsSinkFree := fun v ↦ by fin_cases v; exacts [⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩]
  have hbd : ∀ v, G.priority v < 2 := fun v ↦ v.isLt
  have hwin0 : G.EveWinsFrom 0 := by
    let f : TurnArena.PositionalStrategy (Fin 2) := fun v ↦ if v = 0 then 0 else 1
    refine ⟨f.toStrategy, fun _ v _ hown ↦ by fin_cases v <;> simp [f, G] at hown ⊢,
      fun play h0 _ hfol ↦ ?_⟩
    have hplay0 : ∀ n, play n = 0 := fun n ↦ by
      induction n with
      | zero => exact h0
      | succ k ih =>
        simpa [ih, f, TurnArena.PositionalStrategy.toStrategy_apply] using hfol k (by simp [ih, G])
    exact eveWinsPlay_of_infOften_eq_min (fun _ ↦ Nat.zero_le _)
      ((G.mem_infOftenPriorities_iff play 0).mpr
        (Filter.frequently_atTop.mpr fun N ↦ ⟨N, le_rfl, by simp [hplay0 N, G]⟩)) (by decide)
  have hnotwin1 : ¬ G.EveWinsFrom 1 := by
    rintro ⟨σ, _, hσ_win⟩; let play : ℕ → Fin 2 := fun _ ↦ 1
    have hinf1 : 1 ∈ G.infOftenPriorities play := (G.mem_infOftenPriorities_iff play 1).mpr
      (Filter.frequently_atTop.mpr fun N ↦ ⟨N, le_rfl, by simp [play, G]⟩)
    exact (G.eveWinsPlay_complement_iff (finite_range_priority_of_lt hbd) play).mp
      (eveWinsPlay_of_infOften_eq_min (c := 2) (fun _ ↦ by simp [play, G])
        ((G.mem_infOftenPriorities_complement_add_one_iff play 1).mpr hinf1) (by decide))
      (hσ_win play rfl (fun _ ↦ by simp [play, G]) (fun _ hown ↦ by simp [play, G] at hown))
  have hiff := emersonJutla_parityMuEval_iff_eveWinsFrom G hSF hbd
  exact ⟨hSF, hbd, ⟨(hiff 0).mpr hwin0, hwin0⟩, ⟨mt (hiff 1).mp hnotwin1, hnotwin1⟩⟩

end Witnesses

end

end PaperLib.Order.FixedPoint
