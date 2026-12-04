module

public import PaperLib.Order.Closure.MooreAlgebraic.MooreAlgebraicClosure
public import PaperLib.Order.FixedPoint.BourbakiWittPataraia

import PaperLib.Order.Domain.ChainComplete
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Directed
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.OrderDual
import Mathlib.Tactic.FinCases

/-!
# Generated Moore Systems, Knaster–Tarski Formulas, Park μ-Calculus, and Dual Bekić Theory

Building on the canonical Moore-family (`PaperLib.OrderTheory.ClosureModular`) and Bourbaki–Witt /
Pataraia (`PaperLib.Order.FixedPoint`) foundations, this module develops generated
Moore families, the order isomorphism `c.Closeds ≃o Function.fixedPoints c`, Knaster–Tarski
complete-lattice formulas on fixed points, Park's μ-calculus rolling, diagonal, and fusion
rules, the dual greatest-fixed-point Bekić decomposition on product co-dcpos, and concrete
non-vacuity and separation witnesses on `Set (Fin 3)` and `Set ℕ`. All proofs use standard
Lean axioms.

## Main definitions

* `PaperLib.Order.FixedPoint.mooreSystemGenerated`: smallest Moore family containing
  a subset `S : Set α`.
* `PaperLib.Order.FixedPoint.closedsEquivFixedPoints`: order isomorphism
  `c.Closeds ≃o Function.fixedPoints c` for a closure operator `c`.
* `PaperLib.Order.FixedPoint.diagMap`,
  `PaperLib.Order.FixedPoint.innerSlice`,
  `PaperLib.Order.FixedPoint.curryPataraiaLfp`,
  `PaperLib.Order.FixedPoint.curryPataraiaGfp`: diagonal restriction, inner slice,
  and curried least and greatest fixed-point maps for Park's μ-calculus.
* `PaperLib.Order.FixedPoint.instIsDirectedCompleteProdDual`,
  `PaperLib.Order.FixedPoint.bekicSndGfp`,
  `PaperLib.Order.FixedPoint.bekicReducedFstGfp`: scoped co-directed completeness on
  `(P × Q)ᵒᵈ` and dual parameterized / reduced operators for greatest-fixed-point Bekić
  decomposition.

## Main results

* `PaperLib.Order.FixedPoint.isMooreFamily_mooreSystemGenerated`,
  `PaperLib.Order.FixedPoint.subset_mooreSystemGenerated`,
  `PaperLib.Order.FixedPoint.mooreSystemGenerated_minimal`,
  `PaperLib.Order.FixedPoint.mooreSystemGenerated_eq_self`,
  `PaperLib.Order.FixedPoint.mooreSystemGenerated_mono`: closure, minimality,
  idempotence, and monotonicity of `mooreSystemGenerated`.
* `PaperLib.Order.FixedPoint.pataraia_dcpo_monotone_leastFixedPoint`,
  `PaperLib.Order.FixedPoint.bourbakiWitt_chainComplete_inflationaryFix`: recalls of
  Pataraia's dcpo fixed-point theorem and the Bourbaki–Witt fixed-point theorem.
* `PaperLib.Order.FixedPoint.coe_bot_fixedPoints_eq_pataraiaLfp`,
  `PaperLib.Order.FixedPoint.coe_top_fixedPoints_eq_pataraiaGfp`,
  `PaperLib.Order.FixedPoint.isLeast_coe_sSup_fixedPoints`,
  `PaperLib.Order.FixedPoint.coe_sSup_fixedPoints_eq_pataraiaLfp`,
  `PaperLib.Order.FixedPoint.isGreatest_coe_sInf_fixedPoints`,
  `PaperLib.Order.FixedPoint.coe_sInf_fixedPoints_eq_pataraiaGfp`,
  `PaperLib.Order.FixedPoint.coe_sup_fixedPoints_eq_pataraiaLfp`,
  `PaperLib.Order.FixedPoint.coe_inf_fixedPoints_eq_pataraiaGfp`: Knaster–Tarski
  extrema, `sSup`, `sInf`, `⊔`, and `⊓` formulas in `Function.fixedPoints f`.
* `PaperLib.Order.FixedPoint.park_rolling_rule`,
  `PaperLib.Order.FixedPoint.park_rolling_rule_gfp`,
  `PaperLib.Order.FixedPoint.park_diagonal_rule`,
  `PaperLib.Order.FixedPoint.park_diagonal_rule_gfp`: Park's μ-calculus rolling and
  diagonal identities for least and greatest fixed points.
* `PaperLib.Order.FixedPoint.park_fusion_le`,
  `PaperLib.Order.FixedPoint.park_fusion_ge`,
  `PaperLib.Order.FixedPoint.park_fusion_eq_of_scottContinuous`,
  `PaperLib.Order.FixedPoint.park_fusion_eq_of_galoisConnection`: Park's fusion
  inequalities and Scott-continuous / Galois-adjoint fusion rules.
* `PaperLib.Order.FixedPoint.bekic_mutualLeastFixedPoint_decomposition`,
  `PaperLib.Order.FixedPoint.bekic_mutualGreatestFixedPoint_decomposition`: Bekić
  mutual least and greatest fixed-point decompositions.

## References

* M. H. Escardó, *Joins in the Frame of Nuclei*, Applied Categorical Structures (2003),
  doi:10.1023/a:1023555514029.
* N. Bourbaki, *Sur le théorème de Zorn*, Archiv der Mathematik (1949), doi:10.1007/bf02036949.
* A. Tarski, *A lattice-theoretical fixpoint theorem and its applications*, Pacific Journal of
  Mathematics (1955), doi:10.2140/pjm.1955.5.285.
* S. L. Bloom and Z. Ésik, *Iteration Theories*, Springer Berlin Heidelberg, 1993,
  doi:10.1007/978-3-642-78034-9.
* H. Bekić, *Definable operations in general algebras, and the theory of automata and
  flowcharts*, in *Programming Languages and Their Definition*, Lecture Notes in Computer
  Science, Springer Berlin Heidelberg, 1984, doi:10.1007/BFb0048939, Zbl 0548.68004.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley]
  (2002), Cambridge University Press, doi:10.1017/cbo9780511809088.

## Tags

Moore family, Knaster–Tarski theorem, Park μ-calculus, Bekić lemma, fixed-point induction
-/

public section

namespace PaperLib.Order.FixedPoint

open PaperLib.OrderTheory.ClosureModular Function Set

/-! ## Section 1: Generated Moore Systems and `Closeds ≃o FixedPoints` -/

section GeneratedMoore

variable {α : Type*} [CompleteLattice α]

/-- The smallest Moore family containing a given subset `S : Set α`. -/
def mooreSystemGenerated (S : Set α) : Set α :=
  ⋂₀ {F : Set α | IsMooreFamily F ∧ S ⊆ F}

/-- Definitional unfolding of `mooreSystemGenerated`. -/
theorem mooreSystemGenerated_def (S : Set α) :
    mooreSystemGenerated S = ⋂₀ {F : Set α | IsMooreFamily F ∧ S ⊆ F} := by rfl

/-- Membership characterization for the generated Moore family. -/
theorem mem_mooreSystemGenerated_iff {S : Set α} {x : α} :
    x ∈ mooreSystemGenerated S ↔ ∀ F : Set α, IsMooreFamily F → S ⊆ F → x ∈ F := by
  simp [mooreSystemGenerated]

/-- `mooreSystemGenerated S` is a Moore family. -/
theorem isMooreFamily_mooreSystemGenerated (S : Set α) :
    IsMooreFamily (mooreSystemGenerated S) :=
  IsMooreFamily.sInter fun _ hF ↦ hF.1

/-- Every subset `S` is contained in its generated Moore family. -/
theorem subset_mooreSystemGenerated (S : Set α) : S ⊆ mooreSystemGenerated S :=
  fun _ hx _ hF ↦ hF.2 hx

/-- Minimality of `mooreSystemGenerated S` among Moore families containing `S`. -/
theorem mooreSystemGenerated_minimal {S F : Set α} (hF : IsMooreFamily F) (hSF : S ⊆ F) :
    mooreSystemGenerated S ⊆ F :=
  fun _ hx ↦ (mem_mooreSystemGenerated_iff.mp hx) F hF hSF

/-- A Moore family equals its own generated Moore family. -/
theorem mooreSystemGenerated_eq_self {F : Set α} (hF : IsMooreFamily F) :
    mooreSystemGenerated F = F :=
  Set.Subset.antisymm (mooreSystemGenerated_minimal hF Set.Subset.rfl)
    (subset_mooreSystemGenerated F)

/-- Generation of Moore families is monotone in the generating set. -/
theorem mooreSystemGenerated_mono : Monotone (mooreSystemGenerated : Set α → Set α) :=
  fun _ _ hsub ↦ mooreSystemGenerated_minimal (isMooreFamily_mooreSystemGenerated _)
    (hsub.trans (subset_mooreSystemGenerated _))

end GeneratedMoore

/-- Order isomorphism identifying `c.Closeds` with `Function.fixedPoints c`. -/
def closedsEquivFixedPoints {α : Type*} [Preorder α] (c : ClosureOperator α) :
    c.Closeds ≃o Function.fixedPoints c where
  toFun x := ⟨x.1, c.isClosed_iff.mp x.2⟩
  invFun x := ⟨x.1, c.isClosed_iff.mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Coercion of `closedsEquivFixedPoints` is the identity on underlying elements. -/
@[simp]
theorem coe_closedsEquivFixedPoints {α : Type*} [Preorder α] (c : ClosureOperator α)
    (x : c.Closeds) :
    ((closedsEquivFixedPoints c x : Function.fixedPoints c) : α) = x := by rfl

/-- Coercion of `(closedsEquivFixedPoints c).symm` is the identity on underlying elements. -/
@[simp]
theorem coe_closedsEquivFixedPoints_symm {α : Type*} [Preorder α] (c : ClosureOperator α)
    (x : Function.fixedPoints c) :
    (((closedsEquivFixedPoints c).symm x : c.Closeds) : α) = x := by rfl

/-! ## Section 2: Pataraia and Bourbaki–Witt Fixed-Point Recalls -/

/-- **Pataraia's Fixed-Point Theorem on Pointed DCPOs**: every monotone endomap `f : D →o D`
admits a least fixed point, which is simultaneously its least pre-fixed point. -/
theorem pataraia_dcpo_monotone_leastFixedPoint {D : Type*} [PartialOrder D] [OrderBot D]
    [Order.IsDirectedComplete D] (f : D →o D) :
    ∃ μ : D, Function.IsFixedPt f μ ∧ (∀ x : D, f x ≤ x → μ ≤ x) ∧
      IsLeast (Function.fixedPoints f) μ :=
  PaperLib.Order.FixedPoint.pataraia_monotone_dcpo_leastFixedPoint f

/-- **Bourbaki–Witt Fixed-Point Theorem**: every inflationary self-map `f : P → P` (not
assuming monotonicity) on a chain-complete partial order admits a fixed point above any base
element `a : P`. -/
theorem bourbakiWitt_chainComplete_inflationaryFix {P : Type*} [PartialOrder P]
    [Order.IsChainComplete P] {f : P → P} (hf : IsInflationary f) (a : P) :
    ∃ x : P, a ≤ x ∧ Function.IsFixedPt f x :=
  PaperLib.Order.FixedPoint.bourbakiWitt_inflationary_fixedPoint_of_isChainComplete a hf

/-! ## Section 3: Knaster–Tarski Complete Lattice of Fixed Points -/

section KnasterTarski

variable {L : Type*} [CompleteLattice L]

/-- The bottom element of `Function.fixedPoints f` is `pataraiaLfp f`. -/
theorem coe_bot_fixedPoints_eq_pataraiaLfp (f : L →o L) :
    ((⊥ : Function.fixedPoints f) : L) = pataraiaLfp f :=
  (pataraiaLfp_eq_orderHom_lfp f).symm

/-- The top element of `Function.fixedPoints f` is `pataraiaGfp f`. -/
theorem coe_top_fixedPoints_eq_pataraiaGfp (f : L →o L) :
    ((⊤ : Function.fixedPoints f) : L) = pataraiaGfp f :=
  (pataraiaGfp_eq_orderHom_gfp f).symm

/-- Knaster–Tarski characterization of `sSup` in `Function.fixedPoints f`. -/
theorem isLeast_coe_sSup_fixedPoints (f : L →o L) (S : Set (Function.fixedPoints f)) :
    IsLeast {x : L | Function.IsFixedPt f x ∧ ∀ y ∈ S, (y : L) ≤ x}
      ((sSup S : Function.fixedPoints f) : L) :=
  ⟨⟨(sSup S : Function.fixedPoints f).2, fun _ hy ↦ le_sSup hy⟩,
    fun x hx ↦ sSup_le (a := (⟨x, hx.1⟩ : Function.fixedPoints f)) fun y hy ↦ hx.2 y hy⟩

/-- Explicit least-fixed-point-above formula for `sSup` in `Function.fixedPoints f`. -/
theorem coe_sSup_fixedPoints_eq_pataraiaLfp (f : L →o L) (S : Set (Function.fixedPoints f)) :
    ((sSup S : Function.fixedPoints f) : L) =
      pataraiaLfp (OrderHom.const L (sSup ((↑) '' S)) ⊔ f) := by
  set a : L := sSup ((↑) '' S)
  set g : L →o L := OrderHom.const L a ⊔ f
  have ha_le : a ≤ f a := sSup_le <| by
    rintro _ ⟨y, hy, rfl⟩
    exact y.2.symm.le.trans (f.monotone (le_sSup (Set.mem_image_of_mem Subtype.val hy)))
  have hg : a ⊔ f (pataraiaLfp g) = pataraiaLfp g := map_pataraiaLfp g
  have hfix : Function.IsFixedPt f (pataraiaLfp g) := by
    have ha_fmu : a ≤ f (pataraiaLfp g) := ha_le.trans (f.monotone (le_sup_left.trans hg.le))
    change f (pataraiaLfp g) = pataraiaLfp g
    simpa [sup_eq_right.mpr ha_fmu] using hg
  have hupper : ∀ y ∈ S, (y : L) ≤ pataraiaLfp g := fun y hy ↦
    (le_sSup (Set.mem_image_of_mem Subtype.val hy)).trans (le_sup_left.trans hg.le)
  refine le_antisymm ((isLeast_coe_sSup_fixedPoints f S).2 ⟨hfix, hupper⟩) (pataraiaLfp_le ?_)
  have hs := (isLeast_coe_sSup_fixedPoints f S).1
  refine sup_le (sSup_le ?_) hs.1.le
  rintro _ ⟨y, hy, rfl⟩
  exact hs.2 y hy

/-- Knaster–Tarski characterization of `sInf` in `Function.fixedPoints f`. -/
theorem isGreatest_coe_sInf_fixedPoints (f : L →o L) (S : Set (Function.fixedPoints f)) :
    IsGreatest {x : L | Function.IsFixedPt f x ∧ ∀ y ∈ S, x ≤ (y : L)}
      ((sInf S : Function.fixedPoints f) : L) :=
  ⟨⟨(sInf S : Function.fixedPoints f).2, fun _ hy ↦ sInf_le hy⟩,
    fun x hx ↦ le_sInf (a := (⟨x, hx.1⟩ : Function.fixedPoints f)) fun y hy ↦ hx.2 y hy⟩

/-- Explicit greatest-fixed-point-below formula for `sInf` in `Function.fixedPoints f`. -/
theorem coe_sInf_fixedPoints_eq_pataraiaGfp (f : L →o L) (S : Set (Function.fixedPoints f)) :
    ((sInf S : Function.fixedPoints f) : L) =
      pataraiaGfp (OrderHom.const L (sInf ((↑) '' S)) ⊓ f) := by
  set b : L := sInf ((↑) '' S)
  set g : L →o L := OrderHom.const L b ⊓ f
  have hb_ge : f b ≤ b := le_sInf <| by
    rintro _ ⟨y, hy, rfl⟩
    exact (f.monotone (sInf_le (Set.mem_image_of_mem Subtype.val hy))).trans y.2.le
  have hg : b ⊓ f (pataraiaGfp g) = pataraiaGfp g := map_pataraiaGfp g
  have hfix : Function.IsFixedPt f (pataraiaGfp g) := by
    have hfnu_b : f (pataraiaGfp g) ≤ b := (f.monotone (hg.ge.trans inf_le_left)).trans hb_ge
    change f (pataraiaGfp g) = pataraiaGfp g
    simpa [inf_eq_right.mpr hfnu_b] using hg
  have hlower : ∀ y ∈ S, pataraiaGfp g ≤ (y : L) := fun y hy ↦
    (hg.ge.trans inf_le_left).trans (sInf_le (Set.mem_image_of_mem Subtype.val hy))
  refine le_antisymm (le_pataraiaGfp ?_) ((isGreatest_coe_sInf_fixedPoints f S).2 ⟨hfix, hlower⟩)
  have hs := (isGreatest_coe_sInf_fixedPoints f S).1
  refine le_inf (le_sInf ?_) hs.1.ge
  rintro _ ⟨y, hy, rfl⟩
  exact hs.2 y hy

/-- Explicit binary join formula in `Function.fixedPoints f`. -/
theorem coe_sup_fixedPoints_eq_pataraiaLfp (f : L →o L) (a b : Function.fixedPoints f) :
    ((a ⊔ b : Function.fixedPoints f) : L) =
      pataraiaLfp (OrderHom.const L ((a : L) ⊔ (b : L)) ⊔ f) := by
  simpa [sSup_pair, Set.image_pair] using
    coe_sSup_fixedPoints_eq_pataraiaLfp f ({a, b} : Set (Function.fixedPoints f))

/-- Explicit binary meet formula in `Function.fixedPoints f`. -/
theorem coe_inf_fixedPoints_eq_pataraiaGfp (f : L →o L) (a b : Function.fixedPoints f) :
    ((a ⊓ b : Function.fixedPoints f) : L) =
      pataraiaGfp (OrderHom.const L ((a : L) ⊓ (b : L)) ⊓ f) := by
  simpa [sInf_pair, Set.image_pair] using
    coe_sInf_fixedPoints_eq_pataraiaGfp f ({a, b} : Set (Function.fixedPoints f))

end KnasterTarski

/-! ## Section 4: Park's μ-Calculus Rolling, Diagonal, and Fusion Rules -/

/-- Diagonal restriction `x ↦ F (x, x)` of a monotone binary map `F : P × P →o P`. -/
def diagMap {P : Type*} [Preorder P] (F : P × P →o P) : P →o P :=
  ⟨fun x ↦ F (x, x), fun _ _ h ↦ F.monotone (Prod.mk_le_mk.mpr ⟨h, h⟩)⟩

/-- Pointwise evaluation formula for `diagMap`. -/
@[simp]
theorem diagMap_apply {P : Type*} [Preorder P] (F : P × P →o P) (x : P) :
    diagMap F x = F (x, x) := by rfl

/-- Second-coordinate slice `y ↦ F (x, y)` of a monotone map `F : P × Q →o R`. -/
def innerSlice {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    (F : P × Q →o R) (x : P) : Q →o R :=
  ⟨fun y ↦ F (x, y), fun _ _ h ↦ F.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩)⟩

/-- Pointwise evaluation formula for `innerSlice`. -/
@[simp]
theorem innerSlice_apply {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    (F : P × Q →o R) (x : P) (y : Q) : innerSlice F x y = F (x, y) := by rfl

/-- Inner least fixed-point map `x ↦ μ y. F (x, y)` on a pointed dcpo. -/
noncomputable def curryPataraiaLfp {P : Type*} [PartialOrder P] [OrderBot P]
    [Order.IsDirectedComplete P] (F : P × P →o P) : P →o P :=
  ⟨fun x ↦ pataraiaLfp (innerSlice F x),
    fun _ _ h ↦ pataraiaLfp_mono fun _ ↦ F.monotone ⟨h, le_rfl⟩⟩

/-- Pointwise evaluation formula for `curryPataraiaLfp`. -/
@[simp]
theorem curryPataraiaLfp_apply {P : Type*} [PartialOrder P] [OrderBot P]
    [Order.IsDirectedComplete P] (F : P × P →o P) (x : P) :
    curryPataraiaLfp F x = pataraiaLfp (innerSlice F x) := by rfl

/-- Inner greatest fixed-point map `x ↦ ν y. F (x, y)` on a co-pointed co-dcpo. -/
noncomputable def curryPataraiaGfp {P : Type*} [PartialOrder P] [OrderTop P]
    [Order.IsDirectedComplete Pᵒᵈ] (F : P × P →o P) : P →o P :=
  ⟨fun x ↦ pataraiaGfp (innerSlice F x),
    fun _ _ h ↦ pataraiaGfp_mono fun _ ↦ F.monotone ⟨h, le_rfl⟩⟩

/-- Pointwise evaluation formula for `curryPataraiaGfp`. -/
@[simp]
theorem curryPataraiaGfp_apply {P : Type*} [PartialOrder P] [OrderTop P]
    [Order.IsDirectedComplete Pᵒᵈ] (F : P × P →o P) (x : P) :
    curryPataraiaGfp F x = pataraiaGfp (innerSlice F x) := by rfl

section ParkLfp

variable {P Q : Type*} [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]
  [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]

/-- **Park's Rolling Rule** for least fixed points on pointed dcpos. -/
theorem park_rolling_rule (f : P →o Q) (g : Q →o P) :
    pataraiaLfp (f.comp g) = f (pataraiaLfp (g.comp f)) :=
  (pataraiaLfp_comp f g).symm

/-- **Park's Diagonal Rule** for least fixed points:
`μ x. F (x, x) = μ x. μ y. F (x, y)` on any pointed dcpo. -/
theorem park_diagonal_rule (F : P × P →o P) :
    pataraiaLfp (diagMap F) = pataraiaLfp (curryPataraiaLfp F) := by
  refine le_antisymm (pataraiaLfp_le ?_) (pataraiaLfp_le ?_)
  · have houter :
        pataraiaLfp (innerSlice F (pataraiaLfp (curryPataraiaLfp F))) =
          pataraiaLfp (curryPataraiaLfp F) :=
      map_pataraiaLfp (curryPataraiaLfp F)
    have hinner := map_pataraiaLfp (innerSlice F (pataraiaLfp (curryPataraiaLfp F)))
    rw [innerSlice_apply, houter] at hinner
    exact hinner.le
  · rw [curryPataraiaLfp_apply]
    exact pataraiaLfp_le (map_pataraiaLfp (diagMap F)).le

/-- **Park's Fusion / Uniformity Inequality (Upper Bound)**: for strict Scott-continuous `h`,
`h ∘ f ≤ g ∘ h` implies `h (pataraiaLfp f) ≤ pataraiaLfp g`. -/
theorem park_fusion_le {f : P →o P} {g : Q →o Q} {h : P →o Q}
    (hcomm : h.comp f ≤ g.comp h) (hbot : h ⊥ = ⊥) (hcont : ScottContinuous h) :
    h (pataraiaLfp f) ≤ pataraiaLfp g :=
  PaperLib.Order.FixedPoint.pataraiaLfp_induction f (p := fun x ↦ h x ≤ pataraiaLfp g)
    (by rw [hbot]; exact bot_le)
    (fun x hx _ ↦ (hcomm x).trans ((g.monotone hx).trans (map_pataraiaLfp g).le))
    (fun _ hne hdir hS _ hu ↦ (hcont hne hdir hu).2 <| by rintro _ ⟨x, hx, rfl⟩; exact hS x hx)

/-- **Park's Fusion Inequality (Lower Bound)**: requiring only monotonicity, `g ∘ h ≤ h ∘ f`
implies `pataraiaLfp g ≤ h (pataraiaLfp f)`. -/
theorem park_fusion_ge {f : P →o P} {g : Q →o Q} {h : P →o Q}
    (hcomm : g.comp h ≤ h.comp f) : pataraiaLfp g ≤ h (pataraiaLfp f) :=
  pataraiaLfp_le ((hcomm (pataraiaLfp f)).trans (congrArg h (map_pataraiaLfp f)).le)

/-- **Park's Fusion Rule** for strict Scott-continuous maps. -/
theorem park_fusion_eq_of_scottContinuous {f : P →o P} {g : Q →o Q} {h : P →o Q}
    (hcomm : h.comp f = g.comp h) (hbot : h ⊥ = ⊥) (hcont : ScottContinuous h) :
    h (pataraiaLfp f) = pataraiaLfp g :=
  le_antisymm (park_fusion_le hcomm.le hbot hcont) (park_fusion_ge hcomm.ge)

/-- **Galois-Connection (Lower Adjoint) Fusion Rule**: if `l ⊣ u` is a Galois connection between
pointed dcpos (in particular, complete lattices) and `l ∘ f = g ∘ l`, then
`l (pataraiaLfp f) = pataraiaLfp g`. -/
theorem park_fusion_eq_of_galoisConnection {l : P → Q} {u : Q → P} (gc : GaloisConnection l u)
    {f : P →o P} {g : Q →o Q} (hcomm : ∀ x : P, l (f x) = g (l x)) :
    l (pataraiaLfp f) = pataraiaLfp g := by
  refine le_antisymm ?_ (pataraiaLfp_le (by rw [← hcomm, map_pataraiaLfp]))
  rw [gc]
  refine pataraiaLfp_le ?_
  rw [← gc, hcomm]
  exact (g.monotone (gc.l_u_le _)).trans (map_pataraiaLfp g).le

end ParkLfp

section ParkGfp

variable {P Q : Type*} [PartialOrder P] [OrderTop P] [Order.IsDirectedComplete Pᵒᵈ]
  [PartialOrder Q] [OrderTop Q] [Order.IsDirectedComplete Qᵒᵈ]

/-- **Park's Rolling Rule** for greatest fixed points on co-pointed co-dcpos. -/
theorem park_rolling_rule_gfp (f : P →o Q) (g : Q →o P) :
    pataraiaGfp (f.comp g) = f (pataraiaGfp (g.comp f)) :=
  (pataraiaGfp_comp f g).symm

/-- **Park's Diagonal Rule** for greatest fixed points:
`ν x. F (x, x) = ν x. ν y. F (x, y)` on any co-pointed co-dcpo. -/
theorem park_diagonal_rule_gfp (F : P × P →o P) :
    pataraiaGfp (diagMap F) = pataraiaGfp (curryPataraiaGfp F) := by
  refine le_antisymm (le_pataraiaGfp ?_) (le_pataraiaGfp ?_)
  · rw [curryPataraiaGfp_apply]
    exact le_pataraiaGfp (map_pataraiaGfp (diagMap F)).ge
  · have houter :
        pataraiaGfp (innerSlice F (pataraiaGfp (curryPataraiaGfp F))) =
          pataraiaGfp (curryPataraiaGfp F) :=
      map_pataraiaGfp (curryPataraiaGfp F)
    have hinner := map_pataraiaGfp (innerSlice F (pataraiaGfp (curryPataraiaGfp F)))
    rw [innerSlice_apply, houter] at hinner
    exact hinner.ge

end ParkGfp

/-! ## Section 5: Dual GFP Bekić Decomposition -/

/-- **Bekić's Simultaneous Fixed-Point Decomposition Lemma** (recall of
`bekic_simultaneous_leastFixedPoint`): on a product of pointed dcpos `P × Q`, `pataraiaLfp F`
decouples into nested single-variable least fixed points. -/
theorem bekic_mutualLeastFixedPoint_decomposition {P Q : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]
    [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    (F : P × Q →o P × Q) :
    let x₀ : P := pataraiaLfp (bekicReducedFst F)
    let y₀ : Q := bekicSndLfp F x₀
    pataraiaLfp F = (x₀, y₀) ∧
      IsLeast {p : P × Q | F p ≤ p} (x₀, y₀) ∧
      IsLeast (Function.fixedPoints F) (x₀, y₀) :=
  bekic_simultaneous_leastFixedPoint F

/-- Scoped co-directed completeness on product duals `(P × Q)ᵒᵈ`. -/
scoped instance instIsDirectedCompleteProdDual {P Q : Type*} [Preorder P] [Preorder Q]
    [Order.IsDirectedComplete Pᵒᵈ] [Order.IsDirectedComplete Qᵒᵈ] :
    Order.IsDirectedComplete (P × Q)ᵒᵈ :=
  Order.IsDirectedComplete.of_orderIso
    { toFun := fun p : Pᵒᵈ × Qᵒᵈ ↦
        OrderDual.toDual (OrderDual.ofDual p.1, OrderDual.ofDual p.2)
      invFun := fun p : (P × Q)ᵒᵈ ↦
        (OrderDual.toDual (OrderDual.ofDual p).1, OrderDual.toDual (OrderDual.ofDual p).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

/-- Parameterized inner greatest fixed point `x ↦ ν y. (F (x, y)).2`. -/
noncomputable def bekicSndGfp {P Q : Type*} [Preorder P]
    [PartialOrder Q] [OrderTop Q] [Order.IsDirectedComplete Qᵒᵈ]
    (F : P × Q →o P × Q) : P →o Q :=
  ⟨fun x ↦ pataraiaGfp (bekicParamSnd F x), fun _ _ h ↦
    pataraiaGfp_mono fun _ ↦ by
      simp only [bekicParamSnd_apply]
      exact (F.monotone (Prod.mk_le_mk.mpr ⟨h, le_rfl⟩)).2⟩

/-- Pointwise evaluation formula for `bekicSndGfp`. -/
@[simp]
theorem bekicSndGfp_apply {P Q : Type*} [Preorder P]
    [PartialOrder Q] [OrderTop Q] [Order.IsDirectedComplete Qᵒᵈ]
    (F : P × Q →o P × Q) (x : P) :
    bekicSndGfp F x = pataraiaGfp (bekicParamSnd F x) := by rfl

/-- Reduced first-coordinate endomap `x ↦ (F (x, ν y. (F (x, y)).2)).1`. -/
noncomputable def bekicReducedFstGfp {P Q : Type*} [Preorder P]
    [PartialOrder Q] [OrderTop Q] [Order.IsDirectedComplete Qᵒᵈ]
    (F : P × Q →o P × Q) : P →o P :=
  ⟨fun x ↦ (F (x, bekicSndGfp F x)).1,
    fun _ _ h ↦ (F.monotone (Prod.mk_le_mk.mpr ⟨h, (bekicSndGfp F).monotone h⟩)).1⟩

/-- Pointwise evaluation formula for `bekicReducedFstGfp`. -/
@[simp]
theorem bekicReducedFstGfp_apply {P Q : Type*} [Preorder P]
    [PartialOrder Q] [OrderTop Q] [Order.IsDirectedComplete Qᵒᵈ]
    (F : P × Q →o P × Q) (x : P) :
    bekicReducedFstGfp F x = (F (x, bekicSndGfp F x)).1 := by rfl

/-- Dual **Bekić Simultaneous Greatest Fixed-Point Decomposition Lemma** on co-pointed
co-dcpos. -/
theorem bekic_mutualGreatestFixedPoint_decomposition {P Q : Type*}
    [PartialOrder P] [OrderTop P] [Order.IsDirectedComplete Pᵒᵈ]
    [PartialOrder Q] [OrderTop Q] [Order.IsDirectedComplete Qᵒᵈ]
    (F : P × Q →o P × Q) :
    let x₀ : P := pataraiaGfp (bekicReducedFstGfp F)
    let y₀ : Q := bekicSndGfp F x₀
    pataraiaGfp F = (x₀, y₀) ∧
      IsGreatest {p : P × Q | p ≤ F p} (x₀, y₀) ∧
      IsGreatest (Function.fixedPoints F) (x₀, y₀) := by
  intro x₀ y₀
  have hfix : Function.IsFixedPt F (x₀, y₀) := Prod.ext
    (by rw [← bekicReducedFstGfp_apply]; exact map_pataraiaGfp (bekicReducedFstGfp F))
    (by rw [← bekicParamSnd_apply]; exact map_pataraiaGfp (bekicParamSnd F x₀))
  have hpost : ∀ p : P × Q, p ≤ F p → p ≤ (x₀, y₀) := fun p hp ↦ by
    have hy_le : p.2 ≤ bekicSndGfp F p.1 := by
      rw [bekicSndGfp_apply]
      exact le_pataraiaGfp (by rw [bekicParamSnd_apply]; exact hp.2)
    have hx_le : p.1 ≤ x₀ := le_pataraiaGfp <| by
      rw [bekicReducedFstGfp_apply]
      exact hp.1.trans (F.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hy_le⟩)).1
    exact ⟨hx_le, hy_le.trans ((bekicSndGfp F).monotone hx_le)⟩
  have hgreatFix : IsGreatest (Function.fixedPoints F) (x₀, y₀) :=
    ⟨hfix, fun p hp ↦ hpost p hp.ge⟩
  exact ⟨(isGreatest_pataraiaGfp F).unique hgreatFix, ⟨hfix.ge, hpost⟩, hgreatFix⟩

/-! ## Section 6: Concrete Non-Vacuity and Separation Witnesses -/

/- Concrete non-sublattice witness on `Set (Fin 3)` reusing `fin3ImplicationFamily`: both
`c.Closeds` and `Function.fixedPoints c.toOrderHom` are complete lattices that are not sublattices
of `Set (Fin 3)`. -/
example :
    let c := isMooreFamily_fin3ImplicationFamily.closureOperator
    ∃ (h0 : c.IsClosed ({(0 : Fin 3)} : Set (Fin 3)))
      (h1 : c.IsClosed ({(1 : Fin 3)} : Set (Fin 3))),
      ¬ c.IsClosed (({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)}) ∧
      (((⟨{(0 : Fin 3)}, h0⟩ ⊔ ⟨{(1 : Fin 3)}, h1⟩ : c.Closeds) : Set (Fin 3)) = Set.univ) ∧
      (((⟨{(0 : Fin 3)}, h0.closure_eq⟩ ⊔ ⟨{(1 : Fin 3)}, h1.closure_eq⟩ :
        Function.fixedPoints c.toOrderHom) : Set (Fin 3)) = Set.univ) ∧
      (({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)}) ⊂ Set.univ := by
  intro c
  have h0 : c.IsClosed ({(0 : Fin 3)} : Set (Fin 3)) := by
    rw [isMooreFamily_fin3ImplicationFamily.isClosed_closureOperator_iff, fin3ImplicationFamily_def]
    intro _ h
    simp at h
  have h1 : c.IsClosed ({(1 : Fin 3)} : Set (Fin 3)) := by
    rw [isMooreFamily_fin3ImplicationFamily.isClosed_closureOperator_iff, fin3ImplicationFamily_def]
    intro h _
    simp at h
  have hnot : ¬ c.IsClosed (({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)}) := by
    rw [isMooreFamily_fin3ImplicationFamily.isClosed_closureOperator_iff, fin3ImplicationFamily_def]
    intro hcl
    have h2 : (2 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)} :=
      hcl (Or.inl rfl) (Or.inr rfl)
    simp at h2
  have hcl_union : c (({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)}) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hsub := c.le_closure (({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)})
    have hmem0 : (0 : Fin 3) ∈ c (({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)}) :=
      hsub (Or.inl rfl)
    have hmem1 : (1 : Fin 3) ∈ c (({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)}) :=
      hsub (Or.inr rfl)
    have hcl :=
      isMooreFamily_fin3ImplicationFamily.isClosed_closureOperator_iff.mp
        (c.isClosed_closure (({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)}))
    rw [fin3ImplicationFamily_def] at hcl
    have hmem2 := hcl hmem0 hmem1
    fin_cases x <;> assumption
  have hfp_sup :
      ((⟨{(0 : Fin 3)}, h0.closure_eq⟩ ⊔ ⟨{(1 : Fin 3)}, h1.closure_eq⟩ :
        Function.fixedPoints c.toOrderHom) : Set (Fin 3)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    set u : Function.fixedPoints c.toOrderHom :=
      ⟨{(0 : Fin 3)}, h0.closure_eq⟩ ⊔ ⟨{(1 : Fin 3)}, h1.closure_eq⟩
    have hcu := c.closure_min (Set.union_subset
      (le_sup_left : (⟨{(0 : Fin 3)}, h0.closure_eq⟩ : Function.fixedPoints c.toOrderHom) ≤ u)
      (le_sup_right : (⟨{(1 : Fin 3)}, h1.closure_eq⟩ : Function.fixedPoints c.toOrderHom) ≤ u))
      (c.isClosed_iff.mpr u.2)
    rw [hcl_union] at hcu
    exact hcu (Set.mem_univ x)
  refine ⟨h0, h1, hnot, hcl_union, hfp_sup, Set.subset_univ _, fun h ↦ ?_⟩
  have h2 : (2 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)} := h (Set.mem_univ 2)
  simp at h2

/- Binary monotone operator for witnessing Park's diagonal rule on `Set ℕ`. -/
private def evenDiagOp : Set ℕ × Set ℕ →o Set ℕ :=
  ⟨fun p ↦ insert 0 ((· + 2) '' p.1) ∪ (· + 4) '' p.2, fun _ _ h ↦
    Set.union_subset_union (Set.insert_subset_insert (Set.image_mono h.1)) (Set.image_mono h.2)⟩

/- Pointwise evaluation formula for `evenDiagOp`. -/
private theorem evenDiagOp_apply (p : Set ℕ × Set ℕ) :
    evenDiagOp p = insert 0 ((· + 2) '' p.1) ∪ (· + 4) '' p.2 := by rfl

/- Concrete witness for Park's diagonal rule on `Set ℕ`, computing the even naturals and
identifying them with the least fixed point of `S ↦ insert 0 ((· + 2) '' S)`. -/
example :
    let evenStep : Set ℕ →o Set ℕ :=
      ⟨fun S ↦ insert 0 ((· + 2) '' S),
        fun _ _ h ↦ Set.insert_subset_insert (Set.image_mono h)⟩
    pataraiaLfp (diagMap evenDiagOp) = {n : ℕ | Even n} ∧
      pataraiaLfp (curryPataraiaLfp evenDiagOp) = {n : ℕ | Even n} ∧
      pataraiaLfp (diagMap evenDiagOp) = pataraiaLfp evenStep := by
  intro evenStep
  have hdiag : pataraiaLfp (diagMap evenDiagOp) = {n : ℕ | Even n} := by
    refine le_antisymm (pataraiaLfp_le fun n hn ↦ ?_) ?_
    · simp only [diagMap_apply, evenDiagOp_apply, Set.mem_union, Set.mem_insert_iff,
        Set.mem_image] at hn
      rcases hn with (rfl | ⟨m, ⟨k, rfl⟩, rfl⟩) | ⟨m, ⟨k, rfl⟩, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨k + 1, by omega⟩
      · exact ⟨k + 2, by omega⟩
    · rintro _ ⟨k, rfl⟩
      induction k with
      | zero =>
        rw [← map_pataraiaLfp (diagMap evenDiagOp)]
        simp only [diagMap_apply, evenDiagOp_apply, Set.mem_union, Set.mem_insert_iff]
        exact Or.inl (Or.inl trivial)
      | succ k ih =>
        rw [← map_pataraiaLfp (diagMap evenDiagOp)]
        simp only [diagMap_apply, evenDiagOp_apply, Set.mem_union, Set.mem_insert_iff,
          Set.mem_image]
        exact Or.inl (Or.inr ⟨k + k, ih, by omega⟩)
  have heven : pataraiaLfp evenStep = {n : ℕ | Even n} := by
    refine le_antisymm (pataraiaLfp_le fun n hn ↦ ?_) ?_
    · rcases hn with rfl | ⟨m, hm, rfl⟩
      · exact ⟨0, rfl⟩
      · exact hm.add (by decide : Even 2)
    · rintro _ ⟨k, rfl⟩
      induction k with
      | zero =>
        rw [← map_pataraiaLfp evenStep]
        exact Or.inl rfl
      | succ k ih =>
        rw [← map_pataraiaLfp evenStep]
        refine Or.inr ⟨k + k, ih, ?_⟩
        dsimp only
        omega
  exact ⟨hdiag, by rw [← park_diagonal_rule evenDiagOp, hdiag], hdiag.trans heven.symm⟩

/- Concrete witness for Park's Galois-connection fusion rule on `Set ℕ`, fusing the successor
operator via doubling `Set.image (2 * ·) ⊣ Set.preimage (2 * ·)` into the even-step operator,
together with the dual Bekić greatest-fixed-point decomposition of the mutual even/odd
operator. -/
example :
    let step : Set ℕ →o Set ℕ :=
      ⟨fun S ↦ insert 0 (Nat.succ '' S), fun _ _ h ↦ Set.insert_subset_insert (Set.image_mono h)⟩
    let evenStep : Set ℕ →o Set ℕ :=
      ⟨fun S ↦ insert 0 ((· + 2) '' S),
        fun _ _ h ↦ Set.insert_subset_insert (Set.image_mono h)⟩
    let evenOddMutual : Set ℕ × Set ℕ →o Set ℕ × Set ℕ :=
      ⟨fun p ↦ (insert 0 (Nat.succ '' p.2), Nat.succ '' p.1 ∪ (· + 2) '' p.2),
        fun _ _ h ↦ ⟨Set.insert_subset_insert (Set.image_mono h.2),
          Set.union_subset_union (Set.image_mono h.1) (Set.image_mono h.2)⟩⟩
    GaloisConnection (Set.image (2 * ·)) (Set.preimage (2 * ·)) ∧
      (∀ S : Set ℕ, (2 * ·) '' step S = evenStep ((2 * ·) '' S)) ∧
      pataraiaLfp step = Set.univ ∧
      (2 * ·) '' pataraiaLfp step = pataraiaLfp evenStep ∧
      pataraiaGfp evenOddMutual = ({n : ℕ | Even n}, {n : ℕ | Odd n}) ∧
      pataraiaGfp (bekicReducedFstGfp evenOddMutual) = {n : ℕ | Even n} ∧
      bekicSndGfp evenOddMutual {n : ℕ | Even n} = {n : ℕ | Odd n} := by
  intro step evenStep evenOddMutual
  have hgc : GaloisConnection (Set.image (2 * ·)) (Set.preimage (2 * ·)) :=
    fun _ _ ↦ Set.image_subset_iff
  have hcomm : ∀ S : Set ℕ, (2 * ·) '' step S = evenStep ((2 * ·) '' S) := by
    intro S
    ext n
    simp only [step, evenStep, Set.mem_image]
    constructor
    · rintro ⟨m, rfl | ⟨k, hk, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨2 * k, ⟨k, hk, rfl⟩, by dsimp only; omega⟩
    · rintro (rfl | ⟨_, ⟨k, hk, rfl⟩, rfl⟩)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨k + 1, Or.inr ⟨k, hk, rfl⟩, by dsimp only; omega⟩
  have hstep : pataraiaLfp step = Set.univ := by
    refine Set.eq_univ_of_forall fun n ↦ ?_
    induction n with
    | zero =>
      rw [← map_pataraiaLfp step]
      exact Or.inl rfl
    | succ k ih =>
      rw [← map_pataraiaLfp step]
      exact Or.inr ⟨k, ih, rfl⟩
  have hfusion : (2 * ·) '' pataraiaLfp step = pataraiaLfp evenStep :=
    park_fusion_eq_of_galoisConnection hgc hcomm
  have hgfp : pataraiaGfp evenOddMutual = ({n : ℕ | Even n}, {n : ℕ | Odd n}) := by
    refine le_antisymm ?_ ?_
    · have hboth : ∀ n : ℕ,
          (n ∈ (pataraiaGfp evenOddMutual).1 → Even n) ∧
            (n ∈ (pataraiaGfp evenOddMutual).2 → Odd n) := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          have hfix := map_pataraiaGfp evenOddMutual
          have h1 := congrArg Prod.fst hfix
          have h2 := congrArg Prod.snd hfix
          refine ⟨fun hn1 ↦ ?_, fun hn2 ↦ ?_⟩
          · rw [← h1] at hn1
            rcases hn1 with rfl | ⟨m, hm, rfl⟩
            · exact ⟨0, rfl⟩
            · rcases (ih m (Nat.lt_succ_self m)).2 hm with ⟨k, rfl⟩
              exact ⟨k + 1, by omega⟩
          · rw [← h2] at hn2
            rcases hn2 with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
            · rcases (ih m (Nat.lt_succ_self m)).1 hm with ⟨k, rfl⟩
              exact ⟨k, by omega⟩
            · rcases (ih m (by dsimp only; omega)).2 hm with ⟨k, rfl⟩
              exact ⟨k + 1, by dsimp only; omega⟩
      exact ⟨fun n hn ↦ (hboth n).1 hn, fun n hn ↦ (hboth n).2 hn⟩
    · refine le_pataraiaGfp ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · rcases n with _ | m
        · exact Or.inl rfl
        · exact Or.inr ⟨m, Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hn), rfl⟩
      · rcases n with _ | m
        · exact False.elim (by simp at hn)
        · exact Or.inl ⟨m, Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hn), rfl⟩
  have hbekic := (bekic_mutualGreatestFixedPoint_decomposition evenOddMutual).1
  rw [hgfp] at hbekic
  have hfst : {n : ℕ | Even n} = pataraiaGfp (bekicReducedFstGfp evenOddMutual) :=
    congrArg Prod.fst hbekic
  have hsnd :
      {n : ℕ | Odd n} =
        bekicSndGfp evenOddMutual (pataraiaGfp (bekicReducedFstGfp evenOddMutual)) :=
    congrArg Prod.snd hbekic
  rw [← hfst] at hsnd
  exact ⟨hgc, hcomm, hstep, hfusion, hgfp, hfst.symm, hsnd.symm⟩

end PaperLib.Order.FixedPoint
