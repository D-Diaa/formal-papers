/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.ProvabilityCompleteness
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Chain
import Mathlib.Order.WellFounded

/-!
# Gödel–Löb Frame Correspondence, Finite Tree FMP, Decidability, and de Jongh–Sambin Fixed Points

This module develops the Kripke semantics, finite model property, decision procedure, and explicit
modalized fixed-point theory of Gödel–Löb provability logic $\mathbf{GL}$ over
`UnimodalFormula` and `UnimodalFormula.DerivesGL`. All results use standard Lean axioms.

## Main definitions

* `PaperLib.Logic.ParsonsGLDialectica.loebSchema`: Löb's axiom schema
  $\Box(\Box\varphi \to \varphi) \to \Box\varphi$ for an arbitrary formula $\varphi$.
* `PaperLib.Logic.ParsonsGLDialectica.IsFiniteIrreflTransTree`: finite irreflexive transitive
  rooted Kripke trees with linearly ordered predecessor chains.
* `PaperLib.Logic.ParsonsGLDialectica.decideGL`: computable decision procedure for $\mathbf{GL}$
  via bounded finite transitive irreflexive frames.
* `PaperLib.Logic.ParsonsGLDialectica.IsModalizedIn`: predicate stating that a propositional
  variable occurs only within the scope of $\Box$.
* `PaperLib.Logic.ParsonsGLDialectica.substMixed`: heterogeneous simultaneous variable
  substitution.
* `PaperLib.Logic.ParsonsGLDialectica.fixedPointFormula`: Sambin's explicit constructive
  fixed-point synthesis for formulas modalized in a variable.

## Main results

* `PaperLib.Logic.ParsonsGLDialectica.frameValid_loebSchema_of_transitiveConvWF`,
  `PaperLib.Logic.ParsonsGLDialectica.modalGL_lobAxiom_iff_transitiveConvWF`,
  `PaperLib.Logic.ParsonsGLDialectica.modalGL_lobSchema_iff_transitiveConvWF`,
  `PaperLib.Logic.ParsonsGLDialectica.finite_trans_convWF_iff_finite_trans_irrefl`: frame
  correspondence for Löb's axiom and finite equivalence between transitive converse
  well-foundedness and transitive irreflexivity.
* `PaperLib.Logic.ParsonsGLDialectica.exists_segerberg_fin_trans_irrefl_countermodel_card_le`,
  `PaperLib.Logic.ParsonsGLDialectica.modalGL_finiteIrreflexiveTree_complete_fmp`,
  `PaperLib.Logic.ParsonsGLDialectica.decideGL_eq_true_iff`: Segerberg bounded completeness,
  finite irreflexive transitive tree completeness, strong finite model property, and decidability
  of $\mathbf{GL}$.
* `PaperLib.Logic.ParsonsGLDialectica.derivesGL_boxdot_iff_imp_subst_iff`,
  `PaperLib.Logic.ParsonsGLDialectica.derivesGL_box_iff_imp_subst_iff_of_modalized`,
  `PaperLib.Logic.ParsonsGLDialectica.uniqueness_of_modalized_fixedPoint`,
  `PaperLib.Logic.ParsonsGLDialectica.deJonghSambin_explicitModalized_fixedPoint`: Bernardi–Sambin
  substitution congruence, uniqueness of fixed points, and the de Jongh–Sambin explicit
  fixed-point theorem.
* `PaperLib.Logic.ParsonsGLDialectica.fixedPoint_godelSentence`,
  `PaperLib.Logic.ParsonsGLDialectica.fixedPoint_henkinSentence`,
  `PaperLib.Logic.ParsonsGLDialectica.fixedPoint_boxNeg`,
  `PaperLib.Logic.ParsonsGLDialectica.fixedPoint_twoBoxExample`,
  `PaperLib.Logic.ParsonsGLDialectica.no_fixedPoint_of_neg_var`: concrete computed fixed points
  and non-existence of a fixed point for $\neg p$.

## References

* George Boolos, *The Unprovability of Consistency: An Essay in Modal Logic*, Cambridge University
  Press, 1979.
* George Boolos, *The Logic of Provability*, Cambridge University Press, 1993
  (doi:10.1017/cbo9780511625183).
* Craig Smoryński, *Self-Reference and Modal Logic*, Universitext, Springer, 1985
  (doi:10.1007/978-1-4613-8601-8).
* M. H. Löb, *Solution of a problem of Leon Henkin*, Journal of Symbolic Logic 20 (1955),
  115–118 (doi:10.2307/2266895).
* Robert M. Solovay, *Provability interpretations of modal logic*, Israel Journal of Mathematics
  25 (1976), 287–304 (doi:10.1007/bf02757006).
* Roberto Magari, *The fixed-point theorem for diagonalizable algebras*, Studia Logica 34 (1975),
  305–313 (doi:10.1007/bf02125226).
* Claudio Bernardi, *The uniqueness of the fixed-point in every diagonalizable algebra*, Studia
  Logica 35 (1976), 335–343 (doi:10.1007/bf02123401).
-/

public section

namespace PaperLib.Logic.ParsonsGLDialectica

open UnimodalFormula

/-! ### Section 1: Frame correspondence for Löb's axiom -/

section LoebCorrespondence

/-- Löb's axiom schema $\Box(\Box\varphi \to \varphi) \to \Box\varphi$ for an arbitrary formula
`φ`. -/
@[expose] def loebSchema {P : Type*} (φ : UnimodalFormula P) : UnimodalFormula P :=
  (box ((box φ).imp φ)).imp (box φ)

/-- Definitional unfolding of `loebSchema`. -/
lemma loebSchema_def {P : Type*} (φ : UnimodalFormula P) :
    loebSchema φ = (box ((box φ).imp φ)).imp (box φ) := rfl

/-- Instantiating `loebSchema` at a variable `var p` yields `UnimodalFormula.loebFormula p`. -/
@[simp, grind =] lemma loebSchema_var {P : Type*} (p : P) :
    loebSchema (var p) = loebFormula p := rfl

/-- Soundness of the full Löb schema `loebSchema φ` on every transitive converse well-founded
Kripke frame. -/
theorem frameValid_loebSchema_of_transitiveConvWF {P : Type*} {W : Type*} (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    (hWf : WellFounded (fun u w : W ↦ R w u)) (φ : UnimodalFormula P) :
    FrameValid R (loebSchema φ) := by
  rw [loebSchema_def]
  intro V w hPrem u hwu
  rw [satisfies_box] at hPrem
  have hInd : ∀ x : W, R w x → satisfies R V x φ := fun x ↦
    WellFounded.induction (C := fun y ↦ R w y → satisfies R V y φ) hWf x fun y ih hwy ↦
      hPrem y hwy fun z hyz ↦ ih z hyz (hTrans w y z hwy hyz)
  exact hInd u hwu

/-- Frame correspondence for Löb's axiom `loebFormula p`: a Kripke frame `(W, R)` validates
`loebFormula p` if and only if `R` is transitive and `fun u w ↦ R w u` is well-founded. -/
theorem modalGL_lobAxiom_iff_transitiveConvWF {P : Type*} {W : Type*}
    (R : W → W → Prop) (p : P) :
    FrameValid R (loebFormula p) ↔
      (∀ x y z : W, R x y → R y z → R x z) ∧ WellFounded (fun u w : W ↦ R w u) := by
  refine ⟨fun hValid ↦ ⟨fun x y z hxy hyz ↦ ?_, ?_⟩, fun ⟨hTrans, hWf⟩ ↦ ?_⟩
  · by_contra hnxz
    let V : P → Set W := fun _ ↦ {w | w ≠ y ∧ w ≠ z}
    have hPrem : satisfies R V x (box ((box (var p)).imp (var p))) := by
      intro u hxu huBox
      refine ⟨fun huy ↦ ?_, fun huz ↦ ?_⟩
      · subst huy
        exact (huBox z hyz).2 rfl
      · subst huz
        exact hnxz hxu
    have hyMem : y ∈ V p := by
      simpa [loebFormula_def] using hValid V x hPrem y hxy
    exact hyMem.1 rfl
  · rw [WellFounded.wellFounded_iff_has_min]
    intro S ⟨w₀, hw₀⟩
    by_contra hNoMax
    push Not at hNoMax
    let V : P → Set W := fun _ ↦ Sᶜ
    have hPrem : satisfies R V w₀ (box ((box (var p)).imp (var p))) := by
      intro u _ huBox huS
      obtain ⟨z, hzS, huz⟩ := hNoMax u huS
      exact huBox z huz hzS
    obtain ⟨z₀, hz₀S, hw₀z₀⟩ := hNoMax w₀ hw₀
    have hz₀V : z₀ ∈ V p := by
      simpa [loebFormula_def] using hValid V w₀ hPrem z₀ hw₀z₀
    exact hz₀V hz₀S
  · exact loebSchema_var p ▸ frameValid_loebSchema_of_transitiveConvWF R hTrans hWf (var p)

/-- Full schema correspondence for Löb's axiom over any nonempty signature of variables. -/
theorem modalGL_lobSchema_iff_transitiveConvWF {P : Type*} [Nonempty P] {W : Type*}
    (R : W → W → Prop) :
    (∀ φ : UnimodalFormula P, FrameValid R (loebSchema φ)) ↔
      (∀ x y z : W, R x y → R y z → R x z) ∧ WellFounded (fun u w : W ↦ R w u) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨fun h ↦ (modalGL_lobAxiom_iff_transitiveConvWF R p).mp (loebSchema_var p ▸ h (var p)),
    fun ⟨hTrans, hWf⟩ φ ↦ frameValid_loebSchema_of_transitiveConvWF R hTrans hWf φ⟩

/-- On any finite carrier `W`, transitivity plus converse well-foundedness is equivalent to
transitivity plus irreflexivity. -/
theorem finite_trans_convWF_iff_finite_trans_irrefl {W : Type*} [Finite W] (R : W → W → Prop) :
    ((∀ x y z : W, R x y → R y z → R x z) ∧ WellFounded (fun u w : W ↦ R w u)) ↔
      ((∀ x y z : W, R x y → R y z → R x z) ∧ (∀ x : W, ¬ R x x)) := by
  refine ⟨fun ⟨hTrans, hWf⟩ ↦ ⟨hTrans, fun x hxx ↦ ?_⟩, fun ⟨hTrans, hIrrefl⟩ ↦ ⟨hTrans, ?_⟩⟩
  · exact (WellFounded.induction (C := fun y ↦ ¬ R y y) hWf x fun y ih hyy ↦
      ih y hyy hyy) hxx
  · let _ : IsTrans W (fun u v : W ↦ R v u) := ⟨fun u v z huv hvz ↦ hTrans z v u hvz huv⟩
    let _ : Std.Irrefl (fun u v : W ↦ R v u) := ⟨hIrrefl⟩
    exact Finite.wellFounded_of_trans_of_irrefl (fun u v : W ↦ R v u)

end LoebCorrespondence

/-! ### Section 2: Finite irreflexive transitive trees, FMP, and decidability -/

section FiniteTreeFMP

/-- A Kripke frame `(W, R)` is a finite irreflexive transitive tree if `W` is finite and nonempty,
`R` is transitive and irreflexive, `R` has linear predecessor chains, and some root reaches every
other world. -/
structure IsFiniteIrreflTransTree {W : Type*} (R : W → W → Prop) : Prop where
  /-- The world set is finite. -/
  finite : Finite W
  /-- The world set is nonempty. -/
  nonempty : Nonempty W
  /-- The accessibility relation is transitive. -/
  trans : ∀ x y z : W, R x y → R y z → R x z
  /-- The accessibility relation is irreflexive. -/
  irrefl : ∀ x : W, ¬ R x x
  /-- Ancestors of any world are totally ordered. -/
  tree : ∀ u v z : W, R u z → R v z → u = v ∨ R u v ∨ R v u
  /-- There exists a root reaching every other world. -/
  rooted : ∃ r : W, ∀ x : W, x = r ∨ R r x

/-- Definitional characterization of `IsFiniteIrreflTransTree`. -/
lemma isFiniteIrreflTransTree_iff {W : Type*} (R : W → W → Prop) :
    IsFiniteIrreflTransTree R ↔
      Finite W ∧ Nonempty W ∧ (∀ x y z : W, R x y → R y z → R x z) ∧
        (∀ x : W, ¬ R x x) ∧ (∀ u v z : W, R u z → R v z → u = v ∨ R u v ∨ R v u) ∧
        ∃ r : W, ∀ x : W, x = r ∨ R r x :=
  ⟨fun h ↦ ⟨h.finite, h.nonempty, h.trans, h.irrefl, h.tree, h.rooted⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- Converse well-foundedness of any finite irreflexive transitive tree. -/
theorem IsFiniteIrreflTransTree.wellFounded_inv {W : Type*} {R : W → W → Prop}
    (hTree : IsFiniteIrreflTransTree R) : WellFounded (fun u w : W ↦ R w u) := by
  let _ : Finite W := hTree.finite
  exact ((finite_trans_convWF_iff_finite_trans_irrefl R).mpr ⟨hTree.trans, hTree.irrefl⟩).2

/-- Any `R`-chain in a finite irreflexive transitive tree has length at most `Fintype.card W`. -/
theorem IsFiniteIrreflTransTree.chain_length_le_card {W : Type*} [Fintype W] {R : W → W → Prop}
    (hTree : IsFiniteIrreflTransTree R) {l : List W} (hl : l.IsChain R) :
    l.length ≤ Fintype.card W :=
  (KripkeFrame.isChain_nodup hTree.trans hTree.irrefl hl).length_le_card

private lemma exists_isChain_of_relIter' {W : Type*} {R : W → W → Prop} :
    ∀ {k : ℕ} {x y : W}, KripkeFrame.relIter R k x y →
      ∃ l : List W, ∃ hne : l ≠ [], l.head hne = x ∧ l.length = k + 1 ∧ l.IsChain R
  | 0, x, _, hxy => by
    rw [KripkeFrame.relIter_zero] at hxy
    exact ⟨[x], List.cons_ne_nil x [], rfl, rfl, List.isChain_singleton x⟩
  | k + 1, x, _, hxy => by
    rw [KripkeFrame.relIter_succ] at hxy
    rcases hxy with ⟨t, hxt, hty⟩
    obtain ⟨l, hne, hhead, hlen, hchain⟩ := exists_isChain_of_relIter' hty
    refine ⟨x :: l, List.cons_ne_nil x l, rfl, by simp [hlen], ?_⟩
    cases l with
    | nil => exact (hne rfl).elim
    | cons b l' =>
      simp only [List.head_cons] at hhead; subst hhead
      exact List.isChain_cons_cons.mpr ⟨hxt, hchain⟩

/-- Every `k`-step `R`-path in a finite irreflexive transitive tree has edge length
`k < Fintype.card W`. -/
theorem IsFiniteIrreflTransTree.relIter_lt_card {W : Type*} [Fintype W] {R : W → W → Prop}
    (hTree : IsFiniteIrreflTransTree R) {k : ℕ} {x y : W} (hxy : KripkeFrame.relIter R k x y) :
    k < Fintype.card W := by
  obtain ⟨l, _, _, hlen, hchain⟩ := exists_isChain_of_relIter' hxy
  have hle := hTree.chain_length_le_card hchain
  omega

/-- The iterated falsum formula `boxIter (Fintype.card W) bot` is valid on every finite irreflexive
transitive tree `(W, R)`. -/
theorem IsFiniteIrreflTransTree.frameValid_boxIter_card_bot {P W : Type*} [Fintype W]
    {R : W → W → Prop} (hTree : IsFiniteIrreflTransTree R) :
    FrameValid (P := P) R (boxIter (Fintype.card W) bot) :=
  fun V w ↦ satisfies_boxIter_card_bot R hTree.trans hTree.irrefl V w

private noncomputable def glWorldProfile' {P : Type*} [DecidableEq P] (φ : UnimodalFormula P) :
    GLWorld φ → ({ψ // ψ ∈ subformulas φ} → Bool) :=
  Quotient.lift (s := glSetoid φ)
    (fun w (ψ : {ψ // ψ ∈ subformulas φ}) ↦ by classical exact decide (ψ.1 ∈ w.1))
    (fun _ _ h ↦ by funext ψ; classical exact decide_eq_decide.mpr (h ψ.1 ψ.2))

private lemma glWorldProfile'_injective {P : Type*} [DecidableEq P] (φ : UnimodalFormula P) :
    Function.Injective (glWorldProfile' φ) := by
  refine Quotient.ind₂ fun _ _ hEq ↦ toGLWorld_eq_iff.mpr fun ψ hψ ↦ ?_
  have hψEq := congrFun hEq ⟨ψ, hψ⟩
  classical simpa [glWorldProfile', decide_eq_decide] using hψEq

/-- Explicit Segerberg cardinality bound: `Fintype.card (GLWorld φ) ≤ 2 ^ (subformulas φ).card`. -/
theorem glWorld_card_le {P : Type*} [DecidableEq P] (φ : UnimodalFormula P)
    [Fintype (GLWorld φ)] :
    Fintype.card (GLWorld φ) ≤ 2 ^ (subformulas φ).card := by
  classical
  calc
    Fintype.card (GLWorld φ) ≤ Fintype.card ({ψ // ψ ∈ subformulas φ} → Bool) :=
      Fintype.card_le_of_injective (glWorldProfile' φ) (glWorldProfile'_injective φ)
    _ = 2 ^ (subformulas φ).card := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]

/-- Bounded Segerberg countermodel completeness: if `¬ DerivesGL ∅ φ`, there exists a transitive
irreflexive countermodel on `Fin (n + 1)` with `n + 1 ≤ 2 ^ (subformulas φ).card`. -/
theorem exists_segerberg_fin_trans_irrefl_countermodel_card_le {P : Type*} [DecidableEq P]
    {φ : UnimodalFormula P} (hnot : ¬ DerivesGL ∅ φ) :
    ∃ (n : ℕ) (R : Fin (n + 1) → Fin (n + 1) → Prop)
      (V : P → Set (Fin (n + 1))) (w : Fin (n + 1)),
      n + 1 ≤ 2 ^ (subformulas φ).card ∧
      (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, ¬ R x x) ∧ ¬ satisfies R V w φ := by
  classical
  obtain ⟨w₀, hφw₀⟩ := exists_canonicalWorld_not_mem isNormalLogic_derivesGL hnot
  let x₀ : GLWorld φ := toGLWorld φ w₀
  have hnsat : ¬ satisfies (segerbergRel φ) (segerbergVal φ) x₀ φ :=
    fun hsat ↦ hφw₀ ((satisfies_segerbergRel_iff (self_mem_subformulas φ) w₀).mp hsat)
  let _ : Fintype (GLWorld φ) := Fintype.ofFinite (GLWorld φ)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨x₀⟩).ne'
  rw [Nat.succ_eq_add_one] at hn
  have hbound : n + 1 ≤ 2 ^ (subformulas φ).card := by
    rw [← hn]; exact glWorld_card_le φ
  let e : GLWorld φ ≃ Fin (n + 1) := (Fintype.equivFin (GLWorld φ)).trans (finCongr hn)
  exact ⟨n, fun x y ↦ segerbergRel φ (e.symm x) (e.symm y),
    fun p ↦ e.symm ⁻¹' segerbergVal φ p, e x₀, hbound,
    fun _ _ _ hxy hyz ↦ segerbergRel_trans φ _ _ _ hxy hyz,
    fun x ↦ segerbergRel_irrefl φ (e.symm x),
    fun hsat ↦ hnsat ((satisfies_equiv_iff e (segerbergRel φ) (segerbergVal φ) x₀ φ).mp hsat)⟩

/-- Segerberg finite irreflexive tree completeness and strong finite model property for
$\mathbf{GL}$: provability in `DerivesGL ∅`, validity on all transitive converse well-founded
frames, validity on all finite irreflexive transitive frames, validity on finite irreflexive
transitive frames of cardinality at most `2 ^ (subformulas φ).card`, and validity on all finite
irreflexive transitive trees are all equivalent. -/
theorem modalGL_finiteIrreflexiveTree_complete_fmp.{u, v} {P : Type u} [DecidableEq P]
    (φ : UnimodalFormula P) :
    (DerivesGL ∅ φ ↔
      ∀ (W : Type v) (R : W → W → Prop),
        (∀ x y z : W, R x y → R y z → R x z) → WellFounded (fun u w : W ↦ R w u) →
        FrameValid R φ) ∧
    (DerivesGL ∅ φ ↔
      ∀ (W : Type v) [Finite W] [Nonempty W] (R : W → W → Prop),
        (∀ x y z : W, R x y → R y z → R x z) → (∀ x : W, ¬ R x x) → FrameValid R φ) ∧
    (DerivesGL ∅ φ ↔
      ∀ (W : Type v) [Fintype W] [Nonempty W] (R : W → W → Prop),
        (∀ x y z : W, R x y → R y z → R x z) → (∀ x : W, ¬ R x x) →
        Fintype.card W ≤ 2 ^ (subformulas φ).card → FrameValid R φ) ∧
    (DerivesGL ∅ φ ↔
      ∀ (W : Type v) (R : W → W → Prop), IsFiniteIrreflTransTree R → FrameValid R φ) := by
  refine ⟨⟨fun h _ R hTrans hWf ↦ h.frameValid R hTrans hWf, fun h ↦ ?_⟩,
    ⟨fun h _ _ _ R hTrans hIrrefl ↦ h.frameValid_of_finite_trans_irrefl R hTrans hIrrefl,
      fun h ↦ complete_GL_finite_trans_irrefl h⟩,
    ⟨fun h _ _ _ R hTrans hIrrefl _ ↦ h.frameValid_of_finite_trans_irrefl R hTrans hIrrefl,
      fun h ↦ ?_⟩,
    ⟨fun h _ R hTree ↦ h.frameValid R hTree.trans hTree.wellFounded_inv, fun h ↦ ?_⟩⟩
  · refine complete_GL_finite_trans_irrefl fun W _ _ R hTrans hIrrefl V w ↦ ?_
    have hWf := ((finite_trans_convWF_iff_finite_trans_irrefl R).mpr ⟨hTrans, hIrrefl⟩).2
    exact h W R hTrans hWf V w
  · by_contra hnot
    obtain ⟨n, R, V, w, hbound, hTrans, hIrrefl, hnsat⟩ :=
      exists_segerberg_fin_trans_irrefl_countermodel_card_le hnot
    let e : Fin (n + 1) ≃ ULift.{v} (Fin (n + 1)) := Equiv.ulift.symm
    have hcard : Fintype.card (ULift.{v} (Fin (n + 1))) ≤ 2 ^ (subformulas φ).card := by
      simpa [Fintype.card_ulift, Fintype.card_fin] using hbound
    exact hnsat ((satisfies_equiv_iff e R V w φ).mp (h (ULift.{v} (Fin (n + 1)))
      (fun x y ↦ R (e.symm x) (e.symm y)) (fun _ _ _ hxy hyz ↦ hTrans _ _ _ hxy hyz)
      (fun x ↦ hIrrefl (e.symm x)) hcard (fun p ↦ e.symm ⁻¹' V p) (e w)))
  · refine complete_GL_finite_trans_irrefl_tree.{u, 0} fun W _ _ R hTrans hIrrefl hTree V w ↦ ?_
    by_contra hnsat
    have _ : Nonempty W := ⟨w⟩
    obtain ⟨n, R', V', r', hTrans', hIrrefl', hTree', hRoot', hnsat'⟩ :=
      exists_fin_trans_irrefl_tree_countermodel_of_not_derivesGL (fun hd ↦
        hnsat (hd.frameValid_of_finite_trans_irrefl R hTrans hIrrefl V w))
    let e : Fin (n + 1) ≃ ULift.{v} (Fin (n + 1)) := Equiv.ulift.symm
    have hIsTree : IsFiniteIrreflTransTree (fun x y : ULift.{v} (Fin (n + 1)) ↦
        R' (e.symm x) (e.symm y)) := by
      refine ⟨inferInstance, inferInstance, fun _ _ _ hxy hyz ↦ hTrans' _ _ _ hxy hyz,
        fun x ↦ hIrrefl' (e.symm x), fun u v z huz hvz ↦ ?_, ⟨e r', fun x ↦ ?_⟩⟩
      · rcases hTree' (e.symm u) (e.symm v) (e.symm z) huz hvz with heq | huv | hvu
        · exact Or.inl (e.symm.injective heq)
        · exact Or.inr (Or.inl huv)
        · exact Or.inr (Or.inr hvu)
      · rcases hRoot' (e.symm x) with heq | hrel
        · exact Or.inl (by rw [← e.apply_symm_apply x, heq])
        · exact Or.inr (by simpa using hrel)
    exact hnsat' ((satisfies_equiv_iff e R' V' r' φ).mp
      (h (ULift.{v} (Fin (n + 1))) _ hIsTree (fun p ↦ e.symm ⁻¹' V' p) (e r')))

private def varList {P : Type*} : UnimodalFormula P → List P
  | var p => [p]
  | bot => []
  | imp α β => varList α ++ varList β
  | box α => varList α

private def allFinMaps {β : Type*} : (k : ℕ) → List β → List (Fin k → β)
  | 0, _ => [Fin.elim0]
  | k + 1, bs => bs.flatMap fun b ↦ (allFinMaps k bs).map (Fin.cons b)

private lemma mem_allFinMaps {β : Type*} {bs : List β} :
    ∀ {k : ℕ} (f : Fin k → β), f ∈ allFinMaps k bs ↔ ∀ i : Fin k, f i ∈ bs
  | 0, f => by
    simp only [allFinMaps, List.mem_singleton]
    exact ⟨fun _ i ↦ i.elim0, fun _ ↦ funext fun i ↦ i.elim0⟩
  | k + 1, f => by
    simp only [allFinMaps, List.mem_flatMap, List.mem_map]
    refine ⟨?_, fun hf ↦ ⟨f 0, hf 0, Fin.tail f, (mem_allFinMaps (Fin.tail f)).mpr
        (fun i ↦ hf i.succ), Fin.cons_self_tail f⟩⟩
    rintro ⟨b, hb, g, hg, rfl⟩ i
    refine Fin.cases hb (fun j ↦ ?_) i
    exact (mem_allFinMaps g).mp hg j

private def allBoolRel (m : ℕ) : List (Fin m → Fin m → Bool) :=
  allFinMaps m (allFinMaps m [false, true])

private lemma mem_allBoolRel {m : ℕ} (R : Fin m → Fin m → Bool) : R ∈ allBoolRel m := by
  refine (mem_allFinMaps R).mpr fun x ↦ (mem_allFinMaps (R x)).mpr fun y ↦ ?_
  cases R x y <;> simp

private def allValsOn {P : Type*} [DecidableEq P] (m : ℕ) : List P → List (P → Fin m → Bool)
  | [] => [fun _ _ ↦ false]
  | p :: ps =>
    (allFinMaps m [false, true]).flatMap fun col ↦
      (allValsOn m ps).map fun v q ↦ if q = p then col else v q

private lemma exists_mem_allValsOn_agree {P : Type*} [DecidableEq P] (m : ℕ)
    (V : P → Fin m → Bool) :
    ∀ l : List P, ∃ v ∈ allValsOn m l, ∀ p ∈ l, v p = V p
  | [] => ⟨fun _ _ ↦ false, by simp [allValsOn], fun _ h ↦ by simp at h⟩
  | p :: ps => by
    obtain ⟨v, hvMem, hvEq⟩ := exists_mem_allValsOn_agree m V ps
    have hcol : V p ∈ allFinMaps m [false, true] :=
      (mem_allFinMaps (V p)).mpr fun i ↦ by cases V p i <;> simp
    refine ⟨fun q ↦ if q = p then V p else v q, ?_, fun q hq ↦ ?_⟩
    · simp only [allValsOn, List.mem_flatMap, List.mem_map]
      exact ⟨V p, hcol, v, hvMem, rfl⟩
    · rcases List.mem_cons.mp hq with rfl | hqps
      · simp
      · by_cases hqp : q = p
        · subst hqp; simp
        · simp [hqp, hvEq q hqps]

private def evalKripkeBool {P : Type*} (m : ℕ) (R : Fin m → Fin m → Bool)
    (V : P → Fin m → Bool) (w : Fin m) : UnimodalFormula P → Bool
  | var p => V p w
  | bot => false
  | imp α β => !(evalKripkeBool m R V w α) || evalKripkeBool m R V w β
  | box α => (List.finRange m).all fun u ↦ !(R w u) || evalKripkeBool m R V u α

private lemma evalKripkeBool_eq_true_iff {P : Type*} (m : ℕ) (R : Fin m → Fin m → Bool)
    (V : P → Fin m → Bool) (w : Fin m) (φ : UnimodalFormula P) :
    evalKripkeBool m R V w φ = true ↔
      satisfies (fun x y ↦ R x y = true) (fun p ↦ {x | V p x = true}) w φ := by
  induction φ generalizing w with
  | var p => simp [evalKripkeBool]
  | bot => simp [evalKripkeBool]
  | imp α β ihα ihβ =>
    simp [evalKripkeBool, ihα w, ihβ w, or_iff_not_imp_left]
  | box α ih =>
    simp only [evalKripkeBool, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, forall_true_left, satisfies_box, ih]
    refine ⟨fun h u hwu ↦ (h u).resolve_left (by simp [hwu]), fun h u ↦ ?_⟩
    by_cases hwu : R w u = true
    · exact Or.inr (h u hwu)
    · exact Or.inl hwu

private lemma evalKripkeBool_congr_varList {P : Type*} (m : ℕ)
    (R : Fin m → Fin m → Bool) (V₁ V₂ : P → Fin m → Bool) (w : Fin m)
    (φ : UnimodalFormula P) (hEq : ∀ p ∈ varList φ, V₁ p = V₂ p) :
    evalKripkeBool m R V₁ w φ = evalKripkeBool m R V₂ w φ := by
  induction φ generalizing w with
  | var p => simp [evalKripkeBool, hEq p (by simp [varList])]
  | bot => rfl
  | imp α β ihα ihβ =>
    simp only [evalKripkeBool]
    rw [ihα w (fun p hp ↦ hEq p (by simp [varList, hp])),
      ihβ w (fun p hp ↦ hEq p (by simp [varList, hp]))]
  | box α ih =>
    simp only [evalKripkeBool]
    congr 1; funext u
    rw [ih u (fun p hp ↦ hEq p (by simp [varList, hp]))]

private def isTransIrreflBool (m : ℕ) (R : Fin m → Fin m → Bool) : Bool :=
  ((List.finRange m).all fun x ↦ !(R x x)) &&
  ((List.finRange m).all fun x ↦
    (List.finRange m).all fun y ↦
      (List.finRange m).all fun z ↦ !(R x y) || !(R y z) || R x z)

private lemma isTransIrreflBool_eq_true_iff {m : ℕ} {R : Fin m → Fin m → Bool} :
    isTransIrreflBool m R = true ↔
      (∀ x y z : Fin m, R x y = true → R y z = true → R x z = true) ∧
        (∀ x : Fin m, ¬ R x x = true) := by
  simp only [isTransIrreflBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    Bool.not_eq_true', Bool.or_eq_true, Bool.eq_false_iff, ne_eq, forall_true_left]
  refine ⟨fun ⟨hIrr, hTr⟩ ↦ ⟨fun x y z hxy hyz ↦ ?_, fun x hxx ↦ ?_⟩,
    fun ⟨hTr, hIrr⟩ ↦ ⟨fun x ↦ by simp [hIrr x], fun x y z ↦ ?_⟩⟩
  · rcases hTr x y z with (hxy' | hyz') | hxz
    · exact absurd hxy hxy'
    · exact absurd hyz hyz'
    · exact hxz
  · exact absurd hxx (hIrr x)
  · by_cases hxy : R x y = true
    · by_cases hyz : R y z = true
      · exact Or.inr (hTr x y z hxy hyz)
      · exact Or.inl (Or.inr hyz)
    · exact Or.inl (Or.inl hxy)

/-- Explicit computable decision procedure for $\mathbf{GL}$-theoremhood, enumerating finite
transitive irreflexive frames up to the Segerberg bound `2 ^ (subformulas φ).card` and valuations
on the variables occurring in `φ`. -/
def decideGL {P : Type*} [DecidableEq P] (φ : UnimodalFormula P) : Bool :=
  let bound := 2 ^ (subformulas φ).card
  let ps := (varList φ).dedup
  (List.range bound).all fun k ↦
    let m := k + 1
    (allBoolRel m).all fun R ↦
      if isTransIrreflBool m R then
        (allValsOn m ps).all fun V ↦
          (List.finRange m).all fun w ↦ evalKripkeBool m R V w φ
      else true

/-- Correctness and completeness of the decision procedure `decideGL` for `DerivesGL ∅`. -/
theorem decideGL_eq_true_iff {P : Type*} [DecidableEq P] (φ : UnimodalFormula P) :
    decideGL φ = true ↔ DerivesGL ∅ φ := by
  refine ⟨fun hdec ↦ ?_, fun hder ↦ ?_⟩
  · by_contra hnot
    obtain ⟨n, R', V', w, hbound, hTrans, hIrrefl, hnsat⟩ :=
      exists_segerberg_fin_trans_irrefl_countermodel_card_le hnot
    classical
    let R : Fin (n + 1) → Fin (n + 1) → Bool := fun x y ↦ decide (R' x y)
    let V₀ : P → Fin (n + 1) → Bool := fun p x ↦ decide (x ∈ V' p)
    have hRIrr : isTransIrreflBool (n + 1) R = true := by
      refine isTransIrreflBool_eq_true_iff.mpr ⟨fun x y z hxy hyz ↦ ?_, fun x hxx ↦ ?_⟩
      · have h₁ : R' x y := by simpa [R] using hxy
        have h₂ : R' y z := by simpa [R] using hyz
        simpa [R] using hTrans x y z h₁ h₂
      · exact hIrrefl x (by simpa [R] using hxx)
    obtain ⟨V, hVmem, hVeq⟩ := exists_mem_allValsOn_agree (n + 1) V₀ (varList φ).dedup
    simp only [decideGL, List.all_eq_true, List.mem_range] at hdec
    have hAtN := hdec n hbound R (mem_allBoolRel R)
    simp only [hRIrr, ↓reduceIte, List.all_eq_true, List.mem_finRange, forall_true_left] at hAtN
    have hEval : evalKripkeBool (n + 1) R V w φ = true := hAtN V hVmem w
    have hEval₀ : evalKripkeBool (n + 1) R V₀ w φ = true := by
      rw [← evalKripkeBool_congr_varList (n + 1) R V V₀ w φ
        (fun p hp ↦ hVeq p (List.mem_dedup.mpr hp))]
      exact hEval
    have hSat := (evalKripkeBool_eq_true_iff (n + 1) R V₀ w φ).mp hEval₀
    have hR' : (fun x y ↦ R x y = true) = R' := by
      funext x y; exact propext (by simp [R])
    have hV' : (fun p ↦ {x | V₀ p x = true}) = V' := by
      funext p; ext x; simp [V₀]
    rw [hR', hV'] at hSat
    exact hnsat hSat
  · simp only [decideGL, List.all_eq_true, List.mem_range]
    intro k _ R _
    split_ifs with hRIrr
    · obtain ⟨hTrans, hIrrefl⟩ := isTransIrreflBool_eq_true_iff.mp hRIrr
      simp only [List.all_eq_true, List.mem_finRange, forall_true_left]
      intro V _ w
      exact (evalKripkeBool_eq_true_iff (k + 1) R V w φ).mpr
        (hder.frameValid_of_finite_trans_irrefl (fun x y ↦ R x y = true) hTrans hIrrefl
          (fun p ↦ {x | V p x = true}) w)
    · rfl

end FiniteTreeFMP

/-! ### Section 3: Modalized formulas, Bernardi–Sambin congruence, and uniqueness -/

section CongruenceAndUniqueness

/-- A formula `A` is modalized in variable `p` if every occurrence of `p` lies inside the scope of
at least one `box` modality (`p ∉ A.unboxedVars`). -/
@[expose] def IsModalizedIn {P : Type*} [DecidableEq P] (p : P) (A : UnimodalFormula P) : Prop :=
  p ∉ A.unboxedVars

/-- Definitional unfolding of `IsModalizedIn`. -/
lemma isModalizedIn_def {P : Type*} [DecidableEq P] (p : P) (A : UnimodalFormula P) :
    IsModalizedIn p A = (p ∉ A.unboxedVars) := rfl

/-- Characterization of `IsModalizedIn`. -/
@[grind =] lemma isModalizedIn_iff {P : Type*} [DecidableEq P] (p : P)
    (A : UnimodalFormula P) : IsModalizedIn p A ↔ p ∉ A.unboxedVars := Iff.rfl

@[simp] lemma isModalizedIn_var {P : Type*} [DecidableEq P] (p q : P) :
    IsModalizedIn p (var q) ↔ p ≠ q := by simp [isModalizedIn_def]

@[simp] lemma isModalizedIn_bot {P : Type*} [DecidableEq P] (p : P) :
    IsModalizedIn p (bot : UnimodalFormula P) := by simp [isModalizedIn_def]

@[simp] lemma isModalizedIn_imp {P : Type*} [DecidableEq P] (p : P) (α β : UnimodalFormula P) :
    IsModalizedIn p (imp α β) ↔ IsModalizedIn p α ∧ IsModalizedIn p β := by
  simp [isModalizedIn_def, not_or]

@[simp] lemma isModalizedIn_box {P : Type*} [DecidableEq P] (p : P) (α : UnimodalFormula P) :
    IsModalizedIn p (box α) := by simp [isModalizedIn_def]

@[simp] lemma isModalizedIn_neg {P : Type*} [DecidableEq P] (p : P) (α : UnimodalFormula P) :
    IsModalizedIn p α.neg ↔ IsModalizedIn p α := by simp [isModalizedIn_def]

@[simp] lemma isModalizedIn_top {P : Type*} [DecidableEq P] (p : P) :
    IsModalizedIn p (top : UnimodalFormula P) := by simp [isModalizedIn_def]

@[simp] lemma isModalizedIn_or {P : Type*} [DecidableEq P] (p : P) (α β : UnimodalFormula P) :
    IsModalizedIn p (α.or β) ↔ IsModalizedIn p α ∧ IsModalizedIn p β := by
  simp [isModalizedIn_def, not_or]

@[simp] lemma isModalizedIn_and {P : Type*} [DecidableEq P] (p : P) (α β : UnimodalFormula P) :
    IsModalizedIn p (α.and β) ↔ IsModalizedIn p α ∧ IsModalizedIn p β := by
  simp [isModalizedIn_def, not_or]

@[simp] lemma isModalizedIn_diamond {P : Type*} [DecidableEq P] (p : P) (α : UnimodalFormula P) :
    IsModalizedIn p α.diamond := by simp [isModalizedIn_def]

@[simp] lemma isModalizedIn_bimp {P : Type*} [DecidableEq P] (p : P) (α β : UnimodalFormula P) :
    IsModalizedIn p (α.iff β) ↔ IsModalizedIn p α ∧ IsModalizedIn p β := by
  simp [isModalizedIn_def, not_or]

@[simp] lemma isModalizedIn_boxdot {P : Type*} [DecidableEq P] (p : P) (α : UnimodalFormula P) :
    IsModalizedIn p α.boxdot ↔ IsModalizedIn p α := by simp [isModalizedIn_def]

/-- Any formula in which `p` does not occur at all is automatically modalized in `p`. -/
lemma isModalizedIn_of_not_mem_vars {P : Type*} [DecidableEq P] {p : P} {A : UnimodalFormula P}
    (hp : p ∉ A.vars) : IsModalizedIn p A :=
  fun h ↦ hp (A.unboxedVars_subset_vars h)

private lemma derivesGL_of_taut {P : Type*} {φ : UnimodalFormula P} (h : IsTautology φ) :
    DerivesGL ∅ φ := .ofK4 (.ofK (.taut 0 h))

private lemma derivesGL_imp_trans {P : Type*} {φ ψ χ : UnimodalFormula P}
    (h₁ : DerivesGL ∅ (φ.imp ψ)) (h₂ : DerivesGL ∅ (ψ.imp χ)) : DerivesGL ∅ (φ.imp χ) := by
  have ht : IsTautology ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) :=
    isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp]
      cases propEval v b φ <;> cases propEval v b ψ <;> cases propEval v b χ <;> rfl
  exact .mp (.mp (derivesGL_of_taut ht) h₁) h₂

private lemma derivesGL_iff_symm {P : Type*} {φ ψ : UnimodalFormula P}
    (h : DerivesGL ∅ (φ.iff ψ)) : DerivesGL ∅ (ψ.iff φ) := by
  have ht : IsTautology ((φ.iff ψ).imp (ψ.iff φ)) :=
    isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp, propEval_iff]
      cases propEval v b φ <;> cases propEval v b ψ <;> rfl
  exact .mp (derivesGL_of_taut ht) h

private lemma derivesGL_iff_trans {P : Type*} {φ ψ χ : UnimodalFormula P}
    (h₁ : DerivesGL ∅ (φ.iff ψ)) (h₂ : DerivesGL ∅ (ψ.iff χ)) : DerivesGL ∅ (φ.iff χ) := by
  have ht : IsTautology ((φ.iff ψ).imp ((ψ.iff χ).imp (φ.iff χ))) :=
    isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp, propEval_iff]
      cases propEval v b φ <;> cases propEval v b ψ <;> cases propEval v b χ <;> rfl
  exact .mp (.mp (derivesGL_of_taut ht) h₁) h₂

private lemma derivesGL_imp_iff_refl {P : Type*} (θ α : UnimodalFormula P) :
    DerivesGL ∅ (θ.imp (α.iff α)) :=
  derivesGL_of_taut (isTautology_iff_forall_propEval.mpr fun v b ↦ by
    simp only [propEval_imp, propEval_iff]
    cases propEval v b θ <;> cases propEval v b α <;> rfl)

private lemma derivesGL_imp_imp_congr {P : Type*} {θ α₁ α₂ β₁ β₂ : UnimodalFormula P}
    (hα : DerivesGL ∅ (θ.imp (α₁.iff α₂))) (hβ : DerivesGL ∅ (θ.imp (β₁.iff β₂))) :
    DerivesGL ∅ (θ.imp ((α₁.imp β₁).iff (α₂.imp β₂))) := by
  have ht : IsTautology ((θ.imp (α₁.iff α₂)).imp
      ((θ.imp (β₁.iff β₂)).imp (θ.imp ((α₁.imp β₁).iff (α₂.imp β₂))))) :=
    isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp, propEval_iff]
      cases propEval v b θ <;> cases propEval v b α₁ <;> cases propEval v b α₂ <;>
        cases propEval v b β₁ <;> cases propEval v b β₂ <;> rfl
  exact .mp (.mp (derivesGL_of_taut ht) hα) hβ

private lemma derivesGL_box_imp_box_boxdot {P : Type*} (E : UnimodalFormula P) :
    DerivesGL ∅ ((box E).imp (box E.boxdot)) := by
  have h2 : DerivesGL ∅ ((box E).imp ((box E).and (box (box E)))) := by
    have ht : IsTautology (((box E).imp (box (box E))).imp
        ((box E).imp ((box E).and (box (box E))))) :=
      isTautology_iff_forall_propEval.mpr fun _ b ↦ by
        simp only [propEval_imp, propEval_and, propEval_box]
        cases b E <;> cases b (box E) <;> rfl
    exact .mp (derivesGL_of_taut ht) (.ofK4 (.ax4 E))
  have h3 : DerivesGL ∅ (((box E).and (box (box E))).imp (box E.boxdot)) := by
    rw [boxdot_def]; exact .box_and_intro E (box E)
  exact derivesGL_imp_trans h2 h3

private lemma derivesGL_boxdot_imp_box_boxdot {P : Type*} (E : UnimodalFormula P) :
    DerivesGL ∅ (E.boxdot.imp (box E.boxdot)) := by
  have h1 : DerivesGL ∅ (E.boxdot.imp (box E)) := derivesGL_of_taut
    (isTautology_iff_forall_propEval.mpr fun v b ↦ by
      rw [boxdot_def]; simp only [propEval_imp, propEval_and, propEval_box]
      cases propEval v b E <;> cases b E <;> rfl)
  exact derivesGL_imp_trans h1 (derivesGL_box_imp_box_boxdot E)

private lemma derivesGL_box_iff_imp_box_iff {P : Type*} (α₁ α₂ : UnimodalFormula P) :
    DerivesGL ∅ ((box (α₁.iff α₂)).imp ((box α₁).iff (box α₂))) := by
  have h1 : DerivesGL ∅ ((box (α₁.iff α₂)).imp (box (α₁.imp α₂))) :=
    .box_mono (derivesGL_of_taut (isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp,
        propEval_iff]; cases propEval v b α₁ <;> cases propEval v b α₂ <;> rfl))
  have h2 : DerivesGL ∅ ((box (α₁.iff α₂)).imp (box (α₂.imp α₁))) :=
    .box_mono (derivesGL_of_taut (isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp,
        propEval_iff]; cases propEval v b α₁ <;> cases propEval v b α₂ <;> rfl))
  have ht : IsTautology (((box (α₁.iff α₂)).imp ((box α₁).imp (box α₂))).imp
      (((box (α₁.iff α₂)).imp ((box α₂).imp (box α₁))).imp
        ((box (α₁.iff α₂)).imp ((box α₁).iff (box α₂))))) :=
    isTautology_iff_forall_propEval.mpr fun _ b ↦ by
      simp only [propEval_imp, propEval_iff, propEval_box]
      cases b (α₁.iff α₂) <;> cases b α₁ <;> cases b α₂ <;> rfl
  exact .mp (.mp (derivesGL_of_taut ht) (derivesGL_imp_trans h1 (.ofK4 (.ofK (.axK 0 α₁ α₂)))))
    (derivesGL_imp_trans h2 (.ofK4 (.ofK (.axK 0 α₂ α₁))))

/-- Heterogeneous simultaneous variable substitution from `Q` to formulas over `P`. -/
@[expose] def substMixed {Q P : Type*} (σ : Q → UnimodalFormula P) :
    UnimodalFormula Q → UnimodalFormula P
  | var q => σ q
  | bot => bot
  | imp α β => imp (substMixed σ α) (substMixed σ β)
  | box α => box (substMixed σ α)

@[simp, grind =] lemma substMixed_var {Q P : Type*} (σ : Q → UnimodalFormula P) (q : Q) :
    substMixed σ (var q) = σ q := rfl

@[simp, grind =] lemma substMixed_bot {Q P : Type*} (σ : Q → UnimodalFormula P) :
    substMixed σ (bot : UnimodalFormula Q) = bot := rfl

@[simp, grind =] lemma substMixed_imp {Q P : Type*} (σ : Q → UnimodalFormula P)
    (α β : UnimodalFormula Q) :
    substMixed σ (imp α β) = imp (substMixed σ α) (substMixed σ β) := rfl

@[simp, grind =] lemma substMixed_box {Q P : Type*} (σ : Q → UnimodalFormula P)
    (α : UnimodalFormula Q) : substMixed σ (box α) = box (substMixed σ α) := rfl

@[simp] lemma substMixed_neg {Q P : Type*} (σ : Q → UnimodalFormula P) (α : UnimodalFormula Q) :
    substMixed σ α.neg = (substMixed σ α).neg := by rw [neg_def, neg_def]; rfl

@[simp] lemma substMixed_top {Q P : Type*} (σ : Q → UnimodalFormula P) :
    substMixed σ (top : UnimodalFormula Q) = top := by rw [top_def, top_def]; simp

@[simp] lemma substMixed_and {Q P : Type*} (σ : Q → UnimodalFormula P)
    (α β : UnimodalFormula Q) :
    substMixed σ (α.and β) = (substMixed σ α).and (substMixed σ β) := by
  rw [and_def, and_def]; simp

@[simp] lemma substMixed_iff {Q P : Type*} (σ : Q → UnimodalFormula P)
    (α β : UnimodalFormula Q) :
    substMixed σ (α.iff β) = (substMixed σ α).iff (substMixed σ β) := by
  rw [UnimodalFormula.iff_def, UnimodalFormula.iff_def]; simp

private lemma substMixed_eq_subst {P : Type*} (σ : P → UnimodalFormula P)
    (φ : UnimodalFormula P) : substMixed σ φ = subst σ φ := by
  induction φ <;> simp [*]

private lemma substMixed_subst {Q P : Type*} (τ : Q → UnimodalFormula P)
    (σ : Q → UnimodalFormula Q) (φ : UnimodalFormula Q) :
    substMixed τ (subst σ φ) = substMixed (fun q ↦ substMixed τ (σ q)) φ := by
  induction φ <;> simp [*]

private lemma subst_substMixed {Q P : Type*} (τ : P → UnimodalFormula P)
    (σ : Q → UnimodalFormula P) (φ : UnimodalFormula Q) :
    subst τ (substMixed σ φ) = substMixed (fun q ↦ subst τ (σ q)) φ := by
  induction φ <;> simp [*]

private lemma mem_vars_substMixed {Q P : Type*} [DecidableEq Q] [DecidableEq P]
    (σ : Q → UnimodalFormula P) (φ : UnimodalFormula Q) (r : P) :
    r ∈ (substMixed σ φ).vars ↔ ∃ q ∈ φ.vars, r ∈ (σ q).vars := by
  induction φ with
  | var q => simp
  | bot => simp
  | imp α β ihα ihβ =>
    simp only [substMixed_imp, vars_imp, Finset.mem_union, ihα, ihβ]
    refine ⟨fun h ↦ ?_, fun ⟨q, hq, hr⟩ ↦ ?_⟩
    · rcases h with ⟨q, hq, hr⟩ | ⟨q, hq, hr⟩ <;> exact ⟨q, by simp [hq], hr⟩
    · rcases hq with hq | hq <;> [exact Or.inl ⟨q, hq, hr⟩; exact Or.inr ⟨q, hq, hr⟩]
  | box α ih => simp [ih]

private lemma derivesGL_substMixed {Q P : Type*} {Γ : Set (UnimodalFormula Q)}
    {φ : UnimodalFormula Q} (σ : Q → UnimodalFormula P) (h : DerivesGL Γ φ) :
    DerivesGL (substMixed σ '' Γ) (substMixed σ φ) := by
  induction h with
  | hyp hφ => exact .hyp ⟨_, hφ, rfl⟩
  | ofK4 hK4 =>
    have hK : ∀ {Δ : Set (UnimodalFormula Q)} {ψ : UnimodalFormula Q},
        DerivesK Δ ψ → DerivesK (substMixed σ '' Δ) (substMixed σ ψ) := by
      intro Δ ψ hK
      induction hK with
      | hyp hψ => exact .hyp ⟨_, hψ, rfl⟩
      | @taut n α ht =>
        have hct : IsTautology (substMixed σ α) := by
          rw [isTautology_iff_forall_propEval]; intro v b
          have hcl := isTautology_iff_forall_propEval.mp ht
            (fun q ↦ propEval v b (σ q)) (fun θ ↦ b (substMixed σ θ))
          have hprop : ∀ χ : UnimodalFormula Q,
              propEval (fun q ↦ propEval v b (σ q)) (fun θ ↦ b (substMixed σ θ)) χ =
                propEval v b (substMixed σ χ) := by
            intro χ; induction χ with
            | var _ | bot => simp
            | imp _ _ ihα ihβ => simp [ihα, ihβ]
            | box _ => simp
          rw [hprop] at hcl; exact hcl
        have hbox : substMixed σ (boxIter n α) = boxIter n (substMixed σ α) := by
          clear hct; induction n with | zero => rfl | succ n ih => simp [ih]
        rw [hbox]; exact .taut n hct
      | axK n α β =>
        have hbox : ∀ ψ : UnimodalFormula Q,
            substMixed σ (boxIter n ψ) = boxIter n (substMixed σ ψ) := by
          intro ψ; induction n with | zero => rfl | succ n ih => simp [ih]
        simpa [hbox] using .axK n (substMixed σ α) (substMixed σ β)
      | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    have hK4' : ∀ {Δ : Set (UnimodalFormula Q)} {ψ : UnimodalFormula Q},
        DerivesK4 Δ ψ → DerivesK4 (substMixed σ '' Δ) (substMixed σ ψ) := by
      intro Δ ψ hK4
      induction hK4 with
      | hyp hψ => exact .hyp ⟨_, hψ, rfl⟩
      | ofK hK0 => have := hK hK0; rw [Set.image_empty] at this; exact .ofK this
      | ax4 α => exact .ax4 (substMixed σ α)
      | axBox4 α => exact .axBox4 (substMixed σ α)
      | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    have hres := hK4' hK4; rw [Set.image_empty] at hres; exact .ofK4 hres
  | axLoeb α => exact .axLoeb (substMixed σ α)
  | axBoxLoeb α => exact .axBoxLoeb (substMixed σ α)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- General Bernardi–Sambin boxdot congruence for mixed substitutions differing at a single
variable `q₀`. -/
theorem derivesGL_boxdot_iff_imp_substMixed_iff {Q P : Type*}
    (σ₁ σ₂ : Q → UnimodalFormula P) (q₀ : Q) (hAgree : ∀ q : Q, q ≠ q₀ → σ₁ q = σ₂ q)
    (A : UnimodalFormula Q) :
    DerivesGL ∅ (((σ₁ q₀).iff (σ₂ q₀)).boxdot.imp ((substMixed σ₁ A).iff (substMixed σ₂ A))) := by
  classical
  let E := (σ₁ q₀).iff (σ₂ q₀)
  induction A with
  | var q =>
    by_cases hq : q = q₀
    · subst hq
      exact derivesGL_of_taut (isTautology_iff_forall_propEval.mpr fun v b ↦ by
        rw [boxdot_def]
        simp only [substMixed_var, propEval_imp, propEval_and, propEval_iff, propEval_box]
        cases propEval v b (σ₁ q) <;> cases propEval v b (σ₂ q) <;>
          cases b ((σ₁ q).iff (σ₂ q)) <;> rfl)
    · rw [substMixed_var, substMixed_var, hAgree q hq]
      exact derivesGL_imp_iff_refl E.boxdot (σ₂ q)
  | bot => exact derivesGL_imp_iff_refl E.boxdot bot
  | imp _ _ ihα ihβ => exact derivesGL_imp_imp_congr ihα ihβ
  | box α ih =>
    exact derivesGL_imp_trans (derivesGL_imp_trans (derivesGL_boxdot_imp_box_boxdot E) ih.box_mono)
      (derivesGL_box_iff_imp_box_iff (substMixed σ₁ α) (substMixed σ₂ α))

/-- Bernardi–Sambin boxdot substitution congruence in $\mathbf{GL}$:
`⊢ ⊡(H₁ ↔ H₂) → (A[p := H₁] ↔ A[p := H₂])`. -/
theorem derivesGL_boxdot_iff_imp_subst_iff {P : Type*} [DecidableEq P]
    (p : P) (H₁ H₂ A : UnimodalFormula P) :
    DerivesGL ∅ ((H₁.iff H₂).boxdot.imp
      ((subst (Function.update var p H₁) A).iff (subst (Function.update var p H₂) A))) := by
  rw [← substMixed_eq_subst, ← substMixed_eq_subst]
  simpa using derivesGL_boxdot_iff_imp_substMixed_iff (Function.update var p H₁)
    (Function.update var p H₂) p (fun q hq ↦ by simp [Function.update, hq]) A

/-- Bernardi–Sambin boxed substitution congruence for modalized formulas in $\mathbf{GL}$:
if `IsModalizedIn p A`, then `⊢ □(H₁ ↔ H₂) → (A[p := H₁] ↔ A[p := H₂])`. -/
theorem derivesGL_box_iff_imp_subst_iff_of_modalized {P : Type*} [DecidableEq P]
    {p : P} {A : UnimodalFormula P} (hMod : IsModalizedIn p A) (H₁ H₂ : UnimodalFormula P) :
    DerivesGL ∅ ((box (H₁.iff H₂)).imp
      ((subst (Function.update var p H₁) A).iff (subst (Function.update var p H₂) A))) := by
  induction A with
  | var q =>
    have hne : p ≠ q := (isModalizedIn_var p q).mp hMod
    simp only [subst_var, Function.update_of_ne hne.symm]
    exact derivesGL_imp_iff_refl (box (H₁.iff H₂)) (var q)
  | bot => exact derivesGL_imp_iff_refl (box (H₁.iff H₂)) bot
  | imp α β ihα ihβ =>
    obtain ⟨hα, hβ⟩ := (isModalizedIn_imp p α β).mp hMod
    exact derivesGL_imp_imp_congr (ihα hα) (ihβ hβ)
  | box α _ =>
    exact derivesGL_imp_trans
      (derivesGL_imp_trans (derivesGL_box_imp_box_boxdot (H₁.iff H₂))
        (derivesGL_boxdot_iff_imp_subst_iff p H₁ H₂ α).box_mono)
      (derivesGL_box_iff_imp_box_iff
        (subst (Function.update var p H₁) α) (subst (Function.update var p H₂) α))

private lemma derivesGL_boxdot_of_derivesGL {P : Type*} {E : UnimodalFormula P}
    (h : DerivesGL ∅ E) : DerivesGL ∅ E.boxdot := by
  have ht : IsTautology (E.imp ((box E).imp E.boxdot)) :=
    isTautology_iff_forall_propEval.mpr fun v b ↦ by
      rw [boxdot_def]; simp only [propEval_imp, propEval_and, propEval_box]
      cases propEval v b E <;> cases b E <;> rfl
  exact .mp (.mp (derivesGL_of_taut ht) h) h.nec

private lemma derivesGL_subst_iff_of_iff {P : Type*} [DecidableEq P]
    {p : P} {H₁ H₂ : UnimodalFormula P} (h : DerivesGL ∅ (H₁.iff H₂))
    (A : UnimodalFormula P) :
    DerivesGL ∅ ((subst (Function.update var p H₁) A).iff
      (subst (Function.update var p H₂) A)) :=
  .mp (derivesGL_boxdot_iff_imp_subst_iff p H₁ H₂ A) (derivesGL_boxdot_of_derivesGL h)

/-- Bernardi–Sambin uniqueness of fixed points in $\mathbf{GL}$: if `A` is modalized in `p`, then
any two provable fixed points `H₁` and `H₂` of `A` are provably equivalent in `DerivesGL ∅`. -/
theorem uniqueness_of_modalized_fixedPoint {P : Type*} [DecidableEq P]
    {p : P} {A : UnimodalFormula P} (hMod : IsModalizedIn p A)
    {H₁ H₂ : UnimodalFormula P}
    (h₁ : DerivesGL ∅ (H₁.iff (subst (Function.update var p H₁) A)))
    (h₂ : DerivesGL ∅ (H₂.iff (subst (Function.update var p H₂) A))) :
    DerivesGL ∅ (H₁.iff H₂) := by
  have hCong := derivesGL_box_iff_imp_subst_iff_of_modalized hMod H₁ H₂
  have ht : IsTautology ((H₁.iff (subst (Function.update var p H₁) A)).imp
      ((H₂.iff (subst (Function.update var p H₂) A)).imp
        ((((box (H₁.iff H₂)).imp
            ((subst (Function.update var p H₁) A).iff
              (subst (Function.update var p H₂) A)))).imp
          ((box (H₁.iff H₂)).imp (H₁.iff H₂))))) :=
    isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp, propEval_iff, propEval_box]
      cases propEval v b H₁ <;> cases propEval v b H₂ <;>
        cases propEval v b (subst (Function.update var p H₁) A) <;>
        cases propEval v b (subst (Function.update var p H₂) A) <;>
        cases b (H₁.iff H₂) <;> rfl
  exact DerivesGL.loeb_rule (.mp (.mp (.mp (derivesGL_of_taut ht) h₁) h₂) hCong)

end CongruenceAndUniqueness

/-! ### Section 4: Explicit Sambin fixed-point construction and main theorem -/

section ExplicitFixedPoint

private def optionSubst {P : Type*} (x : UnimodalFormula P) : Option P → UnimodalFormula P
  | none => x
  | some q => var q

private def renameVars {Q P : Type*} (f : Q → P) : UnimodalFormula Q → UnimodalFormula P
  | var q => var (f q)
  | bot => bot
  | imp α β => imp (renameVars f α) (renameVars f β)
  | box α => box (renameVars f α)

private lemma substMixed_renameVars {Q R P : Type*} (σ : R → UnimodalFormula P) (f : Q → R)
    (φ : UnimodalFormula Q) :
    substMixed σ (renameVars f φ) = substMixed (fun q ↦ σ (f q)) φ := by
  induction φ <;> simp [renameVars, *]

private lemma mem_vars_renameVars {Q P : Type*} [DecidableEq Q] [DecidableEq P]
    {f : Q → P} (hf : Function.Injective f) (φ : UnimodalFormula Q) (q : Q) :
    f q ∈ (renameVars f φ).vars ↔ q ∈ φ.vars := by
  induction φ with
  | var r => simp [renameVars, hf.eq_iff]
  | bot => simp [renameVars]
  | imp α β ihα ihβ => simp [renameVars, ihα, ihβ]
  | box α ih => simp [renameVars, ih]

private def topBoxArgs {P : Type*} [DecidableEq P] (p : P) :
    UnimodalFormula P → List (UnimodalFormula P)
  | var _ | bot => []
  | imp α β => topBoxArgs p α ++ topBoxArgs p β
  | box θ => if p ∈ θ.vars then [θ] else []

private lemma topBoxArgs_subset_vars {P : Type*} [DecidableEq P] (p : P)
    {A D : UnimodalFormula P} (hD : D ∈ topBoxArgs p A) : D.vars ⊆ A.vars := by
  induction A with
  | var _ | bot => simp [topBoxArgs] at hD
  | imp α β ihα ihβ =>
    simp only [topBoxArgs, List.mem_append] at hD
    rcases hD with h | h
    · exact (ihα h).trans Finset.subset_union_left
    · exact (ihβ h).trans Finset.subset_union_right
  | box η =>
    simp only [topBoxArgs] at hD
    split_ifs at hD with hp
    · simp only [List.mem_singleton] at hD; subst hD; simp
    · simp at hD

private lemma not_mem_vars_of_isModalizedIn_of_topBoxArgs_nil {P : Type*} [DecidableEq P]
    {p : P} {A : UnimodalFormula P} (hMod : IsModalizedIn p A) (hNil : topBoxArgs p A = []) :
    p ∉ A.vars := by
  induction A with
  | var q => exact fun hp ↦ (isModalizedIn_var p q).mp hMod (by simpa using hp)
  | bot => simp
  | imp α β ihα ihβ =>
    obtain ⟨hα, hβ⟩ := (isModalizedIn_imp p α β).mp hMod
    simp only [topBoxArgs, List.append_eq_nil_iff] at hNil
    simp [ihα hα hNil.1, ihβ hβ hNil.2]
  | box θ =>
    by_cases hp : p ∈ θ.vars <;> simp [topBoxArgs, hp] at hNil ⊢

private def replaceTopBox {P : Type*} [DecidableEq P] (D : UnimodalFormula P) :
    UnimodalFormula P → UnimodalFormula (Option P)
  | var q => var (some q)
  | bot => bot
  | imp α β => imp (replaceTopBox D α) (replaceTopBox D β)
  | box θ => if θ = D then var none else box (renameVars Option.some θ)

private lemma replaceTopBox_isModalizedIn {P : Type*} [DecidableEq P] {p : P}
    {A : UnimodalFormula P} (D : UnimodalFormula P) (hMod : IsModalizedIn p A) :
    IsModalizedIn (some p) (replaceTopBox D A) := by
  induction A with
  | var q =>
    have hne := (isModalizedIn_var p q).mp hMod
    simp [replaceTopBox, hne]
  | bot => simp [replaceTopBox]
  | imp α β ihα ihβ =>
    obtain ⟨hα, hβ⟩ := (isModalizedIn_imp p α β).mp hMod
    simp only [replaceTopBox, isModalizedIn_imp]
    exact ⟨ihα hα, ihβ hβ⟩
  | box θ =>
    simp only [replaceTopBox]
    split_ifs <;> simp

private lemma substMixed_optionSubst_renameVars_some {P : Type*} (x θ : UnimodalFormula P) :
    substMixed (optionSubst x) (renameVars Option.some θ) = θ := by
  induction θ with
  | var _ | bot => simp [renameVars, optionSubst]
  | imp _ _ ih₁ ih₂ => simp [renameVars, ih₁, ih₂]
  | box _ ih => simp [renameVars, ih]

private lemma substMixed_replaceTopBox {P : Type*} [DecidableEq P] (D A : UnimodalFormula P) :
    substMixed (optionSubst (box D)) (replaceTopBox D A) = A := by
  induction A with
  | var _ | bot => simp [replaceTopBox, optionSubst]
  | imp α β ihα ihβ => simp [replaceTopBox, ihα, ihβ]
  | box θ =>
    simp only [replaceTopBox]
    split_ifs with h
    · subst h; simp [optionSubst]
    · simp [substMixed_optionSubst_renameVars_some]

private lemma mem_vars_replaceTopBox_some {P : Type*} [DecidableEq P]
    (D A : UnimodalFormula P) {r : P} (hr : some r ∈ (replaceTopBox D A).vars) :
    r ∈ A.vars := by
  induction A with
  | var q => simp [replaceTopBox] at hr; simp [hr]
  | bot => simp [replaceTopBox] at hr
  | imp α β ihα ihβ =>
    simp only [replaceTopBox, vars_imp, Finset.mem_union] at hr ⊢
    exact hr.elim (fun h ↦ Or.inl (ihα h)) (fun h ↦ Or.inr (ihβ h))
  | box θ =>
    simp only [replaceTopBox] at hr
    split_ifs at hr with h
    · simp at hr
    · exact (mem_vars_renameVars (Option.some_injective P) θ r).mp (by simpa using hr)

private lemma length_topBoxArgs_replaceTopBox_le {P : Type*} [DecidableEq P] (p : P)
    (D A : UnimodalFormula P) :
    (topBoxArgs (some p) (replaceTopBox D A)).length ≤ (topBoxArgs p A).length := by
  induction A with
  | var _ | bot => simp [replaceTopBox, topBoxArgs]
  | imp α β ihα ihβ =>
    simp only [replaceTopBox, topBoxArgs, List.length_append]
    omega
  | box θ =>
    simp only [replaceTopBox]
    by_cases hθ : θ = D
    · simp [hθ, topBoxArgs]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hθ), topBoxArgs,
        mem_vars_renameVars (Option.some_injective P)]
      split_ifs <;> simp

private lemma length_topBoxArgs_replaceTopBox_lt {P : Type*} [DecidableEq P] {p : P}
    {A D : UnimodalFormula P} (hD : D ∈ topBoxArgs p A) :
    (topBoxArgs (some p) (replaceTopBox D A)).length < (topBoxArgs p A).length := by
  induction A with
  | var _ | bot => simp [topBoxArgs] at hD
  | imp α β ihα ihβ =>
    simp only [topBoxArgs, replaceTopBox, List.length_append, List.mem_append] at hD ⊢
    rcases hD with h | h
    · have hlt := ihα h
      have hle := length_topBoxArgs_replaceTopBox_le p D β
      omega
    · have hlt := ihβ h
      have hle := length_topBoxArgs_replaceTopBox_le p D α
      omega
  | box θ =>
    simp only [topBoxArgs] at hD
    split_ifs at hD with hp
    · simp only [List.mem_singleton] at hD; subst hD
      simp [replaceTopBox, topBoxArgs, hp]
    · simp at hD

private def fixedPointAux :
    ℕ → ∀ {P : Type*} [DecidableEq P], P → UnimodalFormula P → UnimodalFormula P
  | 0, _, _, _, A => A
  | k + 1, _, _, p, A =>
    match topBoxArgs p A with
    | [] => A
    | D :: _ =>
      let A' := replaceTopBox D A
      let H' := fixedPointAux k (some p) A'
      let B_top := substMixed (optionSubst top) H'
      let G := box (D.subst (Function.update var p B_top))
      substMixed (optionSubst G) H'

/-- Explicit Sambin fixed-point formula for `A` with respect to propositional variable `p`. -/
def fixedPointFormula {P : Type*} [DecidableEq P] (p : P) (A : UnimodalFormula P) :
    UnimodalFormula P :=
  fixedPointAux (topBoxArgs p A).length p A

private lemma subst_update_eq_self_of_not_mem_vars {P : Type*} [DecidableEq P]
    {p : P} {A : UnimodalFormula P} (hp : p ∉ A.vars) (H : UnimodalFormula P) :
    subst (Function.update var p H) A = A := by
  induction A with
  | var q =>
    have hne : q ≠ p := fun h ↦ hp (by simp [h])
    simp [Function.update_of_ne hne]
  | bot => rfl
  | imp α β ihα ihβ =>
    simp only [vars_imp, Finset.mem_union, not_or] at hp
    simp [ihα hp.1, ihβ hp.2]
  | box α ih => simp [ih (by simpa using hp)]

private lemma vars_subst_update_subset {P : Type*} [DecidableEq P]
    (p : P) (H A : UnimodalFormula P) :
    (subst (Function.update var p H) A).vars ⊆ A.vars.erase p ∪ H.vars := by
  induction A with
  | var q =>
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq]
  | bot => simp
  | imp α β ihα ihβ =>
    intro r hr
    simp only [subst_imp, vars_imp, Finset.mem_union] at hr
    rcases hr with hr | hr
    · have h1 := ihα hr
      simp only [Finset.mem_union, Finset.mem_erase] at h1 ⊢
      rcases h1 with ⟨hne, hmem⟩ | hH
      · exact Or.inl ⟨hne, Finset.mem_union_left _ hmem⟩
      · exact Or.inr hH
    · have h2 := ihβ hr
      simp only [Finset.mem_union, Finset.mem_erase] at h2 ⊢
      rcases h2 with ⟨hne, hmem⟩ | hH
      · exact Or.inl ⟨hne, Finset.mem_union_right _ hmem⟩
      · exact Or.inr hH
  | box α ih => simpa using ih

private lemma derivesGL_self_iff {P : Type*} (φ : UnimodalFormula P) :
    DerivesGL ∅ (φ.iff φ) :=
  derivesGL_of_taut (isTautology_iff_forall_propEval.mpr fun v b ↦ by
    simp only [propEval_iff]; cases propEval v b φ <;> rfl)

private lemma one_box_close_step {P : Type*} [DecidableEq P]
    (p : P) (D A : UnimodalFormula P) (A' : UnimodalFormula (Option P))
    (hA : substMixed (optionSubst (box D)) A' = A)
    (H' : UnimodalFormula (Option P))
    (hFP' : DerivesGL ∅ (H'.iff (subst (Function.update var (some p) H') A'))) :
    let B : UnimodalFormula P → UnimodalFormula P := fun Y ↦ substMixed (optionSubst Y) H'
    let G : UnimodalFormula P := box (D.subst (Function.update var p (B top)))
    let F : UnimodalFormula P := B G
    DerivesGL ∅ (F.iff (A.subst (Function.update var p F))) := by
  intro B G F
  let G' : UnimodalFormula P := box (D.subst (Function.update var p F))
  have hG_dot : DerivesGL ∅ (G.imp ((G.iff top).boxdot)) := by
    have h4 : DerivesGL ∅ (G.imp (box G)) := .ofK4 (.ax4 _)
    have ht1 : IsTautology (G.imp (G.iff top)) :=
      isTautology_iff_forall_propEval.mpr fun v b ↦ by
        simp only [propEval_imp, propEval_iff, propEval_top]
        cases propEval v b G <;> rfl
    have hbox_gt : DerivesGL ∅ ((box G).imp (box (G.iff top))) := .box_mono (derivesGL_of_taut ht1)
    have hbox_gt2 : DerivesGL ∅ (G.imp (box (G.iff top))) := derivesGL_imp_trans h4 hbox_gt
    have ht2 : IsTautology ((G.imp (G.iff top)).imp
        ((G.imp (box (G.iff top))).imp (G.imp (G.iff top).boxdot))) :=
      isTautology_iff_forall_propEval.mpr fun v b ↦ by
        rw [boxdot_def]
        simp only [propEval_imp, propEval_and, propEval_box]
        cases propEval v b G <;> cases propEval v b (G.iff top) <;>
          cases b (G.iff top) <;> rfl
    exact .mp (.mp (derivesGL_of_taut ht2) (derivesGL_of_taut ht1)) hbox_gt2
  have hB_dot : DerivesGL ∅ (((G.iff top).boxdot).imp (F.iff (B top))) := by
    simpa [F, B, optionSubst] using derivesGL_boxdot_iff_imp_substMixed_iff
      (optionSubst G) (optionSubst top) none
      (fun q hq ↦ by cases q with | none => exact (hq rfl).elim | some _ => rfl) H'
  have hG_B : DerivesGL ∅ (G.imp (F.iff (B top))) := derivesGL_imp_trans hG_dot hB_dot
  have hBoxG_iff : DerivesGL ∅ ((box G).imp (G'.iff G)) := by
    have h1 := hG_B.box_mono
    have h2 := derivesGL_box_imp_box_boxdot (F.iff (B top))
    have h3 := (derivesGL_boxdot_iff_imp_subst_iff p F (B top) D).box_mono
    have h4 := derivesGL_box_iff_imp_box_iff
      (D.subst (Function.update var p F)) (D.subst (Function.update var p (B top)))
    exact derivesGL_imp_trans h1 (derivesGL_imp_trans h2 (derivesGL_imp_trans h3 h4))
  have hGG' : DerivesGL ∅ (G.imp G') := by
    have h4 : DerivesGL ∅ (G.imp (box G)) := .ofK4 (.ax4 _)
    have hG_iff : DerivesGL ∅ (G.imp (G'.iff G)) := derivesGL_imp_trans h4 hBoxG_iff
    have ht : IsTautology ((G.imp (G'.iff G)).imp (G.imp G')) :=
      isTautology_iff_forall_propEval.mpr fun v b ↦ by
        simp only [propEval_imp, propEval_iff]
        cases propEval v b G <;> cases propEval v b G' <;> rfl
    exact .mp (derivesGL_of_taut ht) hG_iff
  have hG'G : DerivesGL ∅ (G'.imp G) := by
    have h4 : DerivesGL ∅ (G'.imp (box G')) := .ofK4 (.ax4 _)
    have hK : DerivesGL ∅ ((box (G'.imp G)).imp ((box G').imp (box G))) :=
      .ofK4 (.ofK (.axK 0 G' G))
    have ht : IsTautology ((G'.imp (box G')).imp
        (((box (G'.imp G)).imp ((box G').imp (box G))).imp
          (((box G).imp (G'.iff G)).imp
            ((box (G'.imp G)).imp (G'.imp G))))) :=
      isTautology_iff_forall_propEval.mpr fun v b ↦ by
        simp only [propEval_imp, propEval_iff, propEval_box]
        cases propEval v b G' <;> cases propEval v b G <;> cases b G' <;>
          cases b (G'.imp G) <;> cases b G <;> rfl
    exact DerivesGL.loeb_rule (.mp (.mp (.mp (derivesGL_of_taut ht) h4) hK) hBoxG_iff)
  have hGG'_iff : DerivesGL ∅ (G.iff G') := by
    have ht : IsTautology ((G.imp G').imp ((G'.imp G).imp (G.iff G'))) :=
      isTautology_iff_forall_propEval.mpr fun v b ↦ by
        simp only [propEval_imp, propEval_iff]
        cases propEval v b G <;> cases propEval v b G' <;> rfl
    exact .mp (.mp (derivesGL_of_taut ht) hGG') hG'G
  have hF_BG' : DerivesGL ∅ (F.iff (B G')) := by
    have hDot := derivesGL_boxdot_iff_imp_substMixed_iff
      (optionSubst G) (optionSubst G') none
      (fun q hq ↦ by cases q with | none => exact (hq rfl).elim | some _ => rfl) H'
    simp only [optionSubst] at hDot
    exact .mp hDot (derivesGL_boxdot_of_derivesGL hGG'_iff)
  have hSubstFP := derivesGL_substMixed (optionSubst G') hFP'
  rw [Set.image_empty, substMixed_iff, substMixed_subst] at hSubstFP
  let σ₁ : Option P → UnimodalFormula P :=
    fun q ↦ substMixed (optionSubst G') (Function.update var (some p) H' q)
  let σ₂ : Option P → UnimodalFormula P :=
    fun q ↦ subst (Function.update var p F) (optionSubst (box D) q)
  have hAgree : ∀ q : Option P, q ≠ some p → σ₁ q = σ₂ q := by
    intro q hq
    cases q with
    | none => simp [σ₁, σ₂, G', optionSubst]
    | some r =>
      have hrp : r ≠ p := fun h ↦ hq (by simp [h])
      simp [σ₁, σ₂, optionSubst, Function.update_of_ne hq, Function.update_of_ne hrp]
  have hσ₁p : σ₁ (some p) = B G' := by simp [σ₁, B]
  have hσ₂p : σ₂ (some p) = F := by simp [σ₂, optionSubst]
  have hCongA' := derivesGL_boxdot_iff_imp_substMixed_iff σ₁ σ₂ (some p) hAgree A'
  rw [hσ₁p, hσ₂p] at hCongA'
  have hA'Eq : DerivesGL ∅ ((substMixed σ₁ A').iff (substMixed σ₂ A')) :=
    .mp hCongA' (derivesGL_boxdot_of_derivesGL (derivesGL_iff_symm hF_BG'))
  have hσ₂_A : substMixed σ₂ A' = A.subst (Function.update var p F) := by
    rw [← hA, subst_substMixed]
  rw [hσ₂_A] at hA'Eq
  exact derivesGL_iff_trans hF_BG' (derivesGL_iff_trans hSubstFP hA'Eq)

private lemma vars_substMixed_optionSubst_sub {P : Type*} [DecidableEq P]
    {p : P} {D A Y : UnimodalFormula P} {H' : UnimodalFormula (Option P)}
    (hY : Y.vars ⊆ A.vars.erase p)
    (hH' : H'.vars ⊆ (replaceTopBox D A).vars.erase (some p)) :
    (substMixed (optionSubst Y) H').vars ⊆ A.vars.erase p := by
  intro r hr
  obtain ⟨q, hqH', hrq⟩ := (mem_vars_substMixed (optionSubst Y) H' r).mp hr
  obtain ⟨hqne, hqMem⟩ := Finset.mem_erase.mp (hH' hqH')
  cases q with
  | none => exact hY (by simpa [optionSubst] using hrq)
  | some r' =>
    have hr'p : r' ≠ p := fun h ↦ hqne (by simp [h])
    simp only [optionSubst, vars_var, Finset.mem_singleton] at hrq
    subst hrq
    exact Finset.mem_erase.mpr ⟨hr'p, mem_vars_replaceTopBox_some D A hqMem⟩

private lemma fixedPointAux_spec :
    ∀ (k : ℕ) {P : Type*} [DecidableEq P] (p : P) (A : UnimodalFormula P),
      IsModalizedIn p A → (topBoxArgs p A).length ≤ k →
      p ∉ (fixedPointAux k p A).vars ∧
      (fixedPointAux k p A).vars ⊆ A.vars.erase p ∧
      DerivesGL ∅ ((fixedPointAux k p A).iff
        (subst (Function.update var p (fixedPointAux k p A)) A))
  | 0, _, _, p, A, hMod, hlen => by
    have hNil : topBoxArgs p A = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    have hpNot : p ∉ A.vars := not_mem_vars_of_isModalizedIn_of_topBoxArgs_nil hMod hNil
    rw [fixedPointAux]
    refine ⟨hpNot, fun r hr ↦ Finset.mem_erase.mpr ⟨fun h ↦ hpNot (h ▸ hr), hr⟩, ?_⟩
    rw [subst_update_eq_self_of_not_mem_vars hpNot]
    exact derivesGL_self_iff A
  | k + 1, P, _, p, A, hMod, hlen => by
    dsimp only [fixedPointAux]
    cases hList : topBoxArgs p A with
    | nil =>
      have hpNot : p ∉ A.vars := not_mem_vars_of_isModalizedIn_of_topBoxArgs_nil hMod hList
      refine ⟨hpNot, fun r hr ↦ Finset.mem_erase.mpr ⟨fun h ↦ hpNot (h ▸ hr), hr⟩, ?_⟩
      rw [subst_update_eq_self_of_not_mem_vars hpNot]
      exact derivesGL_self_iff A
    | cons D Ds =>
      have hD : D ∈ topBoxArgs p A := by simp [hList]
      let A' := replaceTopBox D A
      have hMod' : IsModalizedIn (some p) A' := replaceTopBox_isModalizedIn D hMod
      have hlen' : (topBoxArgs (some p) A').length ≤ k :=
        Nat.lt_succ_iff.mp ((length_topBoxArgs_replaceTopBox_lt hD).trans_le hlen)
      obtain ⟨_, hVars', hFP'⟩ := fixedPointAux_spec k (some p) A' hMod' hlen'
      let H' := fixedPointAux k (some p) A'
      let B_top := substMixed (optionSubst top) H'
      let G := box (D.subst (Function.update var p B_top))
      let F := substMixed (optionSubst G) H'
      have hBtop_sub : B_top.vars ⊆ A.vars.erase p :=
        vars_substMixed_optionSubst_sub (by simp) hVars'
      have hG_sub : G.vars ⊆ A.vars.erase p := by
        have hDsub := topBoxArgs_subset_vars p hD
        intro r hr
        rcases Finset.mem_union.mp (vars_subst_update_subset p B_top D (by simpa [G] using hr))
          with hrD | hrB
        · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hrD
          exact Finset.mem_erase.mpr ⟨hne, hDsub hmem⟩
        · exact hBtop_sub hrB
      have hF_sub : F.vars ⊆ A.vars.erase p := vars_substMixed_optionSubst_sub hG_sub hVars'
      refine ⟨fun hpF ↦ (Finset.mem_erase.mp (hF_sub hpF)).1 rfl, hF_sub, ?_⟩
      exact one_box_close_step p D A A' (substMixed_replaceTopBox D A) H' hFP'

/-- **de Jongh–Sambin Explicit Fixed Point Theorem**: for any formula `A` modalized in `p`,
the explicitly constructed `fixedPointFormula p A` eliminates `p`, uses only variables in
`A.vars.erase p`, is a provable fixed point of `A` in $\mathbf{GL}$, and is unique up to
$\mathbf{GL}$-equivalence among all provable fixed points of `A`. -/
theorem deJonghSambin_explicitModalized_fixedPoint {P : Type*} [DecidableEq P]
    {p : P} {A : UnimodalFormula P} (hMod : IsModalizedIn p A) :
    p ∉ (fixedPointFormula p A).vars ∧
    (fixedPointFormula p A).vars ⊆ A.vars.erase p ∧
    DerivesGL ∅ ((fixedPointFormula p A).iff
      (subst (Function.update var p (fixedPointFormula p A)) A)) ∧
    ∀ H : UnimodalFormula P,
      DerivesGL ∅ (H.iff (subst (Function.update var p H) A)) →
      DerivesGL ∅ (H.iff (fixedPointFormula p A)) := by
  dsimp only [fixedPointFormula]
  obtain ⟨hNot, hSub, hFP⟩ :=
    fixedPointAux_spec (topBoxArgs p A).length p A hMod (le_refl _)
  refine ⟨hNot, hSub, hFP, fun H hH ↦ uniqueness_of_modalized_fixedPoint hMod hH hFP⟩

/-! ### Concrete fixed-point examples and non-modalized counterexample -/

/-- Concrete computed fixed point for the Gödel formula `¬ □ p`: `fixedPointFormula p (¬ □ p)`
equals `¬ □ (¬ ⊤)`, which is $\mathbf{GL}$-equivalent to `¬ □ ⊥` and satisfies Gödel's
second incompleteness fixed-point equivalence `¬ □ ⊥ ↔ ¬ □ ¬ □ ⊥`. -/
theorem fixedPoint_godelSentence (p : ℕ) :
    fixedPointFormula p (box (var p)).neg = (box (top : UnimodalFormula ℕ).neg).neg ∧
    DerivesGL ∅ ((fixedPointFormula p (box (var p)).neg).iff (box bot).neg) ∧
    DerivesGL ∅ (((box bot).neg : UnimodalFormula ℕ).iff
      (subst (Function.update var p (box bot).neg) (box (var p)).neg)) := by
  have hComp : fixedPointFormula p (box (var p)).neg = (box (top : UnimodalFormula ℕ).neg).neg := by
    simp only [fixedPointFormula, neg_def, topBoxArgs, vars_var, Finset.mem_singleton, ↓reduceIte,
      List.append_nil, List.length_singleton, fixedPointAux, replaceTopBox, substMixed,
      optionSubst, subst_var, Function.update_self]
  have hTopBot : DerivesGL ∅ ((top : UnimodalFormula ℕ).neg.iff bot) :=
    derivesGL_of_taut (isTautology_iff_forall_propEval.mpr fun _ _ ↦ by simp)
  have hBoxEq := hTopBot.box_congr
  have hNegEq : DerivesGL ∅ ((box (top : UnimodalFormula ℕ).neg).neg.iff (box bot).neg) := by
    have ht : IsTautology
        (((box (top : UnimodalFormula ℕ).neg).iff (box bot)).imp
          ((box (top : UnimodalFormula ℕ).neg).neg.iff (box bot).neg)) :=
      isTautology_iff_forall_propEval.mpr fun v b ↦ by
        simp only [propEval_imp, propEval_iff, propEval_neg]
        cases propEval v b (box (top : UnimodalFormula ℕ).neg) <;>
          cases propEval v b (box bot) <;> rfl
    exact .mp (derivesGL_of_taut ht) hBoxEq
  have hFP := (deJonghSambin_explicitModalized_fixedPoint (p := p)
    (A := (box (var p)).neg) (by simp)).2.2.1
  rw [hComp] at hFP
  have hSub := derivesGL_subst_iff_of_iff (p := p) hNegEq (box (var p)).neg
  exact ⟨hComp, hComp ▸ hNegEq, derivesGL_iff_trans (derivesGL_iff_symm hNegEq)
    (derivesGL_iff_trans hFP hSub)⟩

/-- Concrete computed fixed point for the Henkin formula `□ p`: `fixedPointFormula p (□ p)`
equals `□ ⊤`, which is $\mathbf{GL}$-equivalent to `⊤` (Henkin's theorem). -/
theorem fixedPoint_henkinSentence (p : ℕ) :
    fixedPointFormula p (box (var p)) = box (top : UnimodalFormula ℕ) ∧
    DerivesGL ∅ ((fixedPointFormula p (box (var p))).iff top) := by
  have hComp : fixedPointFormula p (box (var p)) = box (top : UnimodalFormula ℕ) := by
    simp only [fixedPointFormula, topBoxArgs, vars_var, Finset.mem_singleton, ↓reduceIte,
      List.length_singleton, fixedPointAux, replaceTopBox, substMixed, optionSubst, subst_var,
      Function.update_self]
  have hTop : DerivesGL ∅ (top : UnimodalFormula ℕ) :=
    derivesGL_of_taut (isTautology_iff_forall_propEval.mpr fun _ _ ↦ by simp)
  have hBoxTop : DerivesGL ∅ (box (top : UnimodalFormula ℕ)) := hTop.nec
  have ht : IsTautology ((box (top : UnimodalFormula ℕ)).imp
      ((top : UnimodalFormula ℕ).imp ((box (top : UnimodalFormula ℕ)).iff top))) :=
    isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp, propEval_iff, propEval_top]
      cases propEval v b (box (top : UnimodalFormula ℕ)) <;> rfl
  exact ⟨hComp, hComp ▸ .mp (.mp (derivesGL_of_taut ht) hBoxTop) hTop⟩

/-- Concrete computed fixed point for `□ ¬ p`: `fixedPointFormula p (□ ¬ p)` equals
`□ ¬ ⊤`, which is $\mathbf{GL}$-equivalent to `□ ⊥`. -/
theorem fixedPoint_boxNeg (p : ℕ) :
    fixedPointFormula p (box (var p).neg) = box (top : UnimodalFormula ℕ).neg ∧
    DerivesGL ∅ ((fixedPointFormula p (box (var p).neg)).iff (box bot)) := by
  have hComp : fixedPointFormula p (box (var p).neg) = box (top : UnimodalFormula ℕ).neg := by
    simp only [fixedPointFormula, topBoxArgs, vars_neg, vars_var, Finset.mem_singleton, ↓reduceIte,
      List.length_singleton, fixedPointAux, replaceTopBox, substMixed, optionSubst, subst_neg,
      subst_var, Function.update_self]
  have hTopBot : DerivesGL ∅ ((top : UnimodalFormula ℕ).neg.iff bot) :=
    derivesGL_of_taut (isTautology_iff_forall_propEval.mpr fun _ _ ↦ by simp)
  exact ⟨hComp, hComp ▸ hTopBot.box_congr⟩

/-- Concrete two-box formula example `A = □ p → □ ¬ p`: explicit computation of
`fixedPointFormula p A`, elimination of `p`, and verification of its $\mathbf{GL}$ fixed-point
equation. -/
theorem fixedPoint_twoBoxExample (p : ℕ) :
    let A : UnimodalFormula ℕ := (box (var p)).imp (box (var p).neg)
    let G0 : UnimodalFormula ℕ := box (top.imp (box ((top.imp top).neg)))
    fixedPointFormula p A = G0.imp (box ((G0.imp top).neg)) ∧
    p ∉ (fixedPointFormula p A).vars ∧
    DerivesGL ∅ ((fixedPointFormula p A).iff
      (subst (Function.update var p (fixedPointFormula p A)) A)) := by
  intro A G0
  have hNe : (var p).imp bot ≠ var p := by simp
  have hComp : fixedPointFormula p A = G0.imp (box ((G0.imp top).neg)) := by
    simp only [A, G0, fixedPointFormula, neg_def, topBoxArgs, vars_var, vars_imp, vars_bot,
      Finset.union_empty, Finset.mem_singleton, ↓reduceIte, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil, Nat.reduceAdd, fixedPointAux, replaceTopBox,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hNe), renameVars, subst_imp, subst_bot, subst_var,
      Function.update_self, substMixed, substMixed_top, optionSubst]
  have hMod : IsModalizedIn p A := by simp [A]
  have hMain := deJonghSambin_explicitModalized_fixedPoint hMod
  exact ⟨hComp, hMain.1, hMain.2.2.1⟩

/-- Negative fixed-point witness: the non-modalized formula `¬ p` has no fixed point in
$\mathbf{GL}$. -/
theorem no_fixedPoint_of_neg_var (p : ℕ) :
    ¬ ∃ H : UnimodalFormula ℕ,
      DerivesGL ∅ (H.iff (subst (Function.update var p H) (var p).neg)) := by
  rintro ⟨H, hH⟩
  simp only [subst_neg, subst_var, Function.update_self] at hH
  have ht : IsTautology ((H.iff H.neg).imp bot) :=
    isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp, propEval_iff, propEval_neg, propEval_bot]
      cases propEval v b H <;> rfl
  exact not_derivesGL_bot (.mp (derivesGL_of_taut ht) hH)

end ExplicitFixedPoint

end PaperLib.Logic.ParsonsGLDialectica

