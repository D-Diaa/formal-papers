/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Path

/-!
# Spatial Logic for Closure Spaces with Reachability

Syntax and topological semantics of Spatial Logic for Closure Spaces ($\mathrm{SLCS}$) with binary
path reachability $\varphi\,\mathcal{U}\,\psi$ and right-open path reachability
$\rho\,\psi\,[\varphi]$, together with their topological interdefinability over arbitrary
topological spaces. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `ModalLogic.SLCSFormula`, `ModalLogic.SLCSFormula.bot`, `ModalLogic.SLCSFormula.or`,
  `ModalLogic.SLCSFormula.imp`, `ModalLogic.SLCSFormula.dia`, `ModalLogic.SLCSFormula.conjList`:
  syntax and derived connectives of $\mathrm{SLCS}$ formulas.
- `ModalLogic.SLCSFormula.truthSet`, `ModalLogic.SLCSFormula.Satisfies`: topological truth sets
  and pointwise satisfaction.
- `ModalLogic.SLCSFormula.LogicalEquiv`: pointwise logical equivalence on a topological model.
- `ModalLogic.SLCSFormula.SatisfiesRho`, `ModalLogic.SLCSFormula.rhoSet`: right-open path
  reachability semantics on $[0, \infty)$.

## Main results

- `ModalLogic.SLCSFormula.truthSet_dia_eq_closure`,
  `ModalLogic.SLCSFormula.satisfies_dia_iff_mem_closure`: closure characterization of $\Diamond$.
- `ModalLogic.SLCSFormula.LogicalEquiv.refl`, `ModalLogic.SLCSFormula.LogicalEquiv.symm`,
  `ModalLogic.SLCSFormula.LogicalEquiv.trans`,
  `ModalLogic.SLCSFormula.LogicalEquiv.truthSet_eq_of_forall`: equivalence relation properties and
  truth-set preimage invariance.
- `ModalLogic.SLCSFormula.rhoSet_iff_union_reach`,
  `ModalLogic.SLCSFormula.satisfiesRho_iff_or_reach`: decomposition of right-open reachability
  as $\psi \lor (\varphi\,\mathcal{U}\,\psi)$.
- `ModalLogic.SLCSFormula.satisfies_reach_iff_mem_rhoSet`: mutual definability of binary path
  reachability from right-open path reachability.
- `ModalLogic.SLCSFormula.exists_real_reach_witness`: non-degenerate witness on $\mathbb{R}$.

## References

- V. Ciancia, D. Latella, M. Loreti, and M. Massink, "Model Checking Spatial Logics for Closure
  Spaces," *Logical Methods in Computer Science*, vol. 12, no. 4, 2017
  (`doi:10.2168/lmcs-12(4:2)2016`).
- M. Aiello, I. Pratt-Hartmann, and J. van Benthem (eds.), *Handbook of Spatial Logics*,
  Springer, 2007 (`doi:10.1007/978-1-4020-5587-4`).
- J. C. C. McKinsey and A. Tarski, "The Algebra of Topology," *Annals of Mathematics*, vol. 45,
  no. 1, pp. 141--191, 1944 (`doi:10.2307/1969080`).

## Tags

spatial logic, closure spaces, reachability, topological semantics, modal logic
-/

public section

namespace ModalLogic

section Syntax

universe u

/-- Formulas of Spatial Logic for Closure Spaces ($\mathrm{SLCS}$) with binary reachability,
parameterized by a type `AP` of atomic propositions. -/
inductive SLCSFormula (AP : Type u) : Type u
  | top
  | atom (p : AP)
  | neg (φ : SLCSFormula AP)
  | and (φ ψ : SLCSFormula AP)
  | box (φ : SLCSFormula AP)
  | reach (φ ψ : SLCSFormula AP)
  deriving DecidableEq

/-- Propositional falsum $\bot \equiv \neg \top$. -/
@[expose] def SLCSFormula.bot {AP : Type u} : SLCSFormula AP :=
  .neg .top

/-- Propositional disjunction $\varphi \lor \psi \equiv \neg(\neg \varphi \land \neg \psi)$. -/
@[expose] def SLCSFormula.or {AP : Type u} (φ ψ : SLCSFormula AP) : SLCSFormula AP :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Propositional implication $\varphi \to \psi \equiv \neg \varphi \lor \psi$. -/
@[expose] def SLCSFormula.imp {AP : Type u} (φ ψ : SLCSFormula AP) : SLCSFormula AP :=
  .or (.neg φ) ψ

/-- Dual interior modality $\Diamond \varphi \equiv \neg \Box \neg \varphi$, interpreted
topologically as closure. -/
@[expose] def SLCSFormula.dia {AP : Type u} (φ : SLCSFormula AP) : SLCSFormula AP :=
  .neg (.box (.neg φ))

/-- Finite conjunction $\bigwedge [\varphi_1, \dots, \varphi_n]$ of a list of formulas. -/
@[expose] def SLCSFormula.conjList {AP : Type u} : List (SLCSFormula AP) → SLCSFormula AP
  | [] => .top
  | φ :: l => .and φ (conjList l)

end Syntax

section Semantics

/-- Topological truth set $\llbracket \varphi \rrbracket_V \subseteq X$ of an $\mathrm{SLCS}$
formula $\varphi$ in a topological space $X$ under valuation
$V : \mathrm{AP} \to \mathcal{P}(X)$. -/
@[expose] def SLCSFormula.truthSet {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) : SLCSFormula AP → Set X
  | .top => Set.univ
  | .atom p => V p
  | .neg φ => (φ.truthSet V)ᶜ
  | .and φ ψ => φ.truthSet V ∩ ψ.truthSet V
  | .box φ => interior (φ.truthSet V)
  | .reach φ ψ => {x : X | ∃ (y : X) (γ : Path x y),
      (∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 → γ t ∈ φ.truthSet V) ∧
        y ∈ ψ.truthSet V}

/-- Pointwise satisfaction $X, V, x \models \varphi$, defined as
$x \in \llbracket \varphi \rrbracket_V$. -/
@[expose] def SLCSFormula.Satisfies {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ : SLCSFormula AP) : Prop :=
  x ∈ φ.truthSet V

/-- Defining equation for `SLCSFormula.truthSet`. -/
theorem SLCSFormula.truthSet_def {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) :
    (SLCSFormula.truthSet V : SLCSFormula AP → Set X) = fun
      | .top => Set.univ
      | .atom p => V p
      | .neg φ => (φ.truthSet V)ᶜ
      | .and φ ψ => φ.truthSet V ∩ ψ.truthSet V
      | .box φ => interior (φ.truthSet V)
      | .reach φ ψ => {x : X | ∃ (y : X) (γ : Path x y),
          (∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 → γ t ∈ φ.truthSet V) ∧
            y ∈ ψ.truthSet V} := by
  funext φ
  cases φ <;> rfl

/-- Defining equation for `SLCSFormula.Satisfies`. -/
theorem SLCSFormula.satisfies_def {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) :
    (SLCSFormula.Satisfies V : X → SLCSFormula AP → Prop) = fun x φ ↦ x ∈ φ.truthSet V :=
  rfl

/-- Characterization of pointwise satisfaction via membership in `truthSet`. -/
theorem SLCSFormula.satisfies_iff {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ : SLCSFormula AP) :
    φ.Satisfies V x ↔ x ∈ φ.truthSet V :=
  Iff.rfl

/-- Top is satisfied at every point. -/
@[simp] theorem SLCSFormula.satisfies_top {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) :
    (SLCSFormula.top : SLCSFormula AP).Satisfies V x ↔ True := by
  simp [Satisfies, truthSet]

/-- An atomic proposition $p$ is satisfied at $x$ iff $x \in V(p)$. -/
@[simp] theorem SLCSFormula.satisfies_atom {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (p : AP) :
    (SLCSFormula.atom p).Satisfies V x ↔ x ∈ V p :=
  Iff.rfl

/-- Negation $\neg \varphi$ is satisfied at $x$ iff $\varphi$ is not satisfied at $x$. -/
@[simp] theorem SLCSFormula.satisfies_neg {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ : SLCSFormula AP) :
    φ.neg.Satisfies V x ↔ ¬φ.Satisfies V x :=
  Iff.rfl

/-- Conjunction $\varphi \land \psi$ is satisfied at $x$ iff both $\varphi$ and $\psi$ hold
at $x$. -/
@[simp] theorem SLCSFormula.satisfies_and {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ ψ : SLCSFormula AP) :
    (φ.and ψ).Satisfies V x ↔ φ.Satisfies V x ∧ ψ.Satisfies V x :=
  Iff.rfl

/-- Interior modality $\Box \varphi$ is satisfied at $x$ iff
$x \in \mathrm{int}(\llbracket \varphi \rrbracket_V)$. -/
@[simp] theorem SLCSFormula.satisfies_box {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ : SLCSFormula AP) :
    φ.box.Satisfies V x ↔ x ∈ interior (φ.truthSet V) :=
  Iff.rfl

/-- Binary reachability $\varphi\,\mathcal{U}\,\psi$ is satisfied at $x$ iff there exists a
continuous path $\gamma : [0, 1] \to X$ from $x$ to some $y \in \llbracket \psi \rrbracket_V$
with $\gamma(t) \in \llbracket \varphi \rrbracket_V$ for all $t \in (0, 1)$. -/
@[simp] theorem SLCSFormula.satisfies_reach {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ ψ : SLCSFormula AP) :
    (φ.reach ψ).Satisfies V x ↔
      ∃ (y : X) (γ : Path x y),
        (∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 → φ.Satisfies V (γ t)) ∧
          ψ.Satisfies V y :=
  Iff.rfl

/-- Falsum $\bot$ is never satisfied. -/
@[simp] theorem SLCSFormula.satisfies_bot {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) :
    (SLCSFormula.bot : SLCSFormula AP).Satisfies V x ↔ False := by
  rw [SLCSFormula.bot, satisfies_neg, satisfies_top]
  exact not_true

/-- Disjunction $\varphi \lor \psi$ is satisfied at $x$ iff $\varphi$ or $\psi$ holds at $x$. -/
@[simp] theorem SLCSFormula.satisfies_or {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ ψ : SLCSFormula AP) :
    (φ.or ψ).Satisfies V x ↔ φ.Satisfies V x ∨ ψ.Satisfies V x := by
  simp only [SLCSFormula.or, satisfies_neg, satisfies_and]
  tauto

/-- Implication $\varphi \to \psi$ is satisfied at $x$ iff satisfaction of $\varphi$ implies
satisfaction of $\psi$. -/
@[simp] theorem SLCSFormula.satisfies_imp {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ ψ : SLCSFormula AP) :
    (φ.imp ψ).Satisfies V x ↔ (φ.Satisfies V x → ψ.Satisfies V x) := by
  simp only [SLCSFormula.imp, satisfies_or, satisfies_neg]
  tauto

/-- The truth set of $\Diamond \varphi$ equals the topological closure of
$\llbracket \varphi \rrbracket_V$. -/
theorem SLCSFormula.truthSet_dia_eq_closure {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (φ : SLCSFormula AP) :
    φ.dia.truthSet V = closure (φ.truthSet V) := by
  simp only [SLCSFormula.dia, truthSet, interior_compl, compl_compl]

/-- Closure modality $\Diamond \varphi$ is satisfied at $x$ iff
$x \in \overline{\llbracket \varphi \rrbracket_V}$. -/
@[simp] theorem SLCSFormula.satisfies_dia {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ : SLCSFormula AP) :
    φ.dia.Satisfies V x ↔ x ∈ closure (φ.truthSet V) := by
  rw [satisfies_iff, truthSet_dia_eq_closure]

/-- Pointwise satisfaction of $\Diamond \varphi$ is equivalent to membership in the topological
closure of $\llbracket \varphi \rrbracket_V$. -/
theorem SLCSFormula.satisfies_dia_iff_mem_closure {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ : SLCSFormula AP) :
    φ.dia.Satisfies V x ↔ x ∈ closure (φ.truthSet V) :=
  satisfies_dia V x φ

/-- Finite list conjunction is satisfied at $x$ iff every formula in the list is satisfied
at $x$. -/
@[simp] theorem SLCSFormula.satisfies_conjList {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (l : List (SLCSFormula AP)) :
    (SLCSFormula.conjList l).Satisfies V x ↔ ∀ φ ∈ l, φ.Satisfies V x := by
  induction l with
  | nil =>
    rw [SLCSFormula.conjList, satisfies_top]
    simp
  | cons φ tl ih =>
    rw [SLCSFormula.conjList, satisfies_and, ih]
    simp

/-- Two points $x, y \in X$ are logically equivalent under valuation $V$ if they satisfy the same
$\mathrm{SLCS}$ formulas. -/
@[expose] def SLCSFormula.LogicalEquiv {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x y : X) : Prop :=
  ∀ φ : SLCSFormula AP, φ.Satisfies V x ↔ φ.Satisfies V y

/-- Defining equation for `SLCSFormula.LogicalEquiv`. -/
theorem SLCSFormula.logicalEquiv_def {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) :
    (SLCSFormula.LogicalEquiv V : X → X → Prop) =
      fun x y ↦ ∀ φ : SLCSFormula AP, φ.Satisfies V x ↔ φ.Satisfies V y :=
  rfl

/-- Logical equivalence of two points unfolds to pointwise equivalence on all formulas. -/
@[simp] theorem SLCSFormula.logicalEquiv_iff {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x y : X) :
    SLCSFormula.LogicalEquiv V x y ↔ ∀ φ : SLCSFormula AP, φ.Satisfies V x ↔ φ.Satisfies V y :=
  Iff.rfl

/-- Reflexivity of logical equivalence. -/
theorem SLCSFormula.LogicalEquiv.refl {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) :
    SLCSFormula.LogicalEquiv V x x :=
  fun _ ↦ Iff.rfl

/-- Symmetry of logical equivalence. -/
theorem SLCSFormula.LogicalEquiv.symm {X : Type*} [TopologicalSpace X] {AP : Type*}
    {V : AP → Set X} {x y : X} (h : SLCSFormula.LogicalEquiv V x y) :
    SLCSFormula.LogicalEquiv V y x :=
  fun φ ↦ (h φ).symm

/-- Transitivity of logical equivalence. -/
theorem SLCSFormula.LogicalEquiv.trans {X : Type*} [TopologicalSpace X] {AP : Type*}
    {V : AP → Set X} {x y z : X}
    (hxy : SLCSFormula.LogicalEquiv V x y) (hyz : SLCSFormula.LogicalEquiv V y z) :
    SLCSFormula.LogicalEquiv V x z :=
  fun φ ↦ (hxy φ).trans (hyz φ)

/-- Any self-map preserving logical equivalence leaves every formula's truth set invariant under
preimage. -/
theorem SLCSFormula.LogicalEquiv.truthSet_eq_of_forall {X : Type*} [TopologicalSpace X]
    {AP : Type*} (V : AP → Set X) (f : X → X)
    (hf : ∀ x : X, SLCSFormula.LogicalEquiv V (f x) x) (φ : SLCSFormula AP) :
    f ⁻¹' (φ.truthSet V) = φ.truthSet V := by
  ext x
  exact hf x φ

end Semantics

section RightOpenReachability

/-- Right-open path reachability satisfaction $X, V, x \models \rho\,\psi\,[\varphi]$: there
exists a continuous right-open path $\gamma : [0, \infty) \to X$ starting at $x$ and a time
$\ell \ge 0$ such that $\varphi$ holds along $\gamma((0, \ell))$ and $\psi$ holds at
$\gamma(\ell)$. -/
@[expose] def SLCSFormula.SatisfiesRho {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (ψ φ : SLCSFormula AP) : Prop :=
  ∃ (γ : C(Set.Ici (0 : ℝ), X)) (ℓ : Set.Ici (0 : ℝ)),
    γ ⟨0, le_rfl⟩ = x ∧
      (∀ r : Set.Ici (0 : ℝ), (0 : ℝ) < r → (r : ℝ) < ℓ → φ.Satisfies V (γ r)) ∧
      ψ.Satisfies V (γ ℓ)

/-- Semantic right-open path reachability operator $\rho(S_2)[S_1]$ on subsets
$S_2, S_1 \subseteq X$. -/
@[expose] def SLCSFormula.rhoSet {X : Type*} [TopologicalSpace X] (S₂ S₁ : Set X) : Set X :=
  {x : X | ∃ (γ : C(Set.Ici (0 : ℝ), X)) (ℓ : Set.Ici (0 : ℝ)),
    γ ⟨0, le_rfl⟩ = x ∧
      (∀ r : Set.Ici (0 : ℝ), (0 : ℝ) < r → (r : ℝ) < ℓ → γ r ∈ S₁) ∧
      γ ℓ ∈ S₂}

/-- Defining equation for `SLCSFormula.SatisfiesRho`. -/
theorem SLCSFormula.satisfiesRho_def {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) :
    (SLCSFormula.SatisfiesRho V : X → SLCSFormula AP → SLCSFormula AP → Prop) =
      fun x ψ φ ↦ ∃ (γ : C(Set.Ici (0 : ℝ), X)) (ℓ : Set.Ici (0 : ℝ)),
        γ ⟨0, le_rfl⟩ = x ∧
          (∀ r : Set.Ici (0 : ℝ), (0 : ℝ) < r → (r : ℝ) < ℓ → φ.Satisfies V (γ r)) ∧
          ψ.Satisfies V (γ ℓ) :=
  rfl

/-- Defining equation for `SLCSFormula.rhoSet`. -/
theorem SLCSFormula.rhoSet_def {X : Type*} [TopologicalSpace X] :
    (SLCSFormula.rhoSet : Set X → Set X → Set X) =
      fun S₂ S₁ ↦ {x : X | ∃ (γ : C(Set.Ici (0 : ℝ), X)) (ℓ : Set.Ici (0 : ℝ)),
        γ ⟨0, le_rfl⟩ = x ∧
          (∀ r : Set.Ici (0 : ℝ), (0 : ℝ) < r → (r : ℝ) < ℓ → γ r ∈ S₁) ∧
          γ ℓ ∈ S₂} :=
  rfl

/-- Membership characterization for `SLCSFormula.rhoSet`. -/
@[simp] theorem SLCSFormula.mem_rhoSet_iff {X : Type*} [TopologicalSpace X]
    (S₂ S₁ : Set X) (x : X) :
    x ∈ SLCSFormula.rhoSet S₂ S₁ ↔
      ∃ (γ : C(Set.Ici (0 : ℝ), X)) (ℓ : Set.Ici (0 : ℝ)),
        γ ⟨0, le_rfl⟩ = x ∧
          (∀ r : Set.Ici (0 : ℝ), (0 : ℝ) < r → (r : ℝ) < ℓ → γ r ∈ S₁) ∧
          γ ℓ ∈ S₂ :=
  Iff.rfl

/-- Pointwise satisfaction of $\rho\,\psi\,[\varphi]$ is equivalent to membership in
`SLCSFormula.rhoSet (ψ.truthSet V) (φ.truthSet V)`. -/
theorem SLCSFormula.satisfiesRho_iff_mem_rhoSet {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (ψ φ : SLCSFormula AP) :
    SLCSFormula.SatisfiesRho V x ψ φ ↔
      x ∈ SLCSFormula.rhoSet (ψ.truthSet V) (φ.truthSet V) :=
  Iff.rfl

private def reachSet {X : Type*} [TopologicalSpace X] (A B : Set X) : Set X :=
  {x : X | ∃ (y : X) (γ : Path x y),
    (∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 → γ t ∈ A) ∧ y ∈ B}

private def scaleToIci {X : Type*} [TopologicalSpace X] {x : X}
    (γ : C(Set.Ici (0 : ℝ), X)) (hγ0 : γ ⟨0, le_rfl⟩ = x) (ℓ : Set.Ici (0 : ℝ)) :
    Path x (γ ℓ) where
  toFun t := γ ⟨(t : ℝ) * (ℓ : ℝ), mul_nonneg t.2.1 ℓ.2⟩
  continuous_toFun :=
    γ.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
  source' := by simp [hγ0]
  target' := by simp

private def extendPathToIci {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    C(Set.Ici (0 : ℝ), X) where
  toFun r := γ ⟨min (r : ℝ) 1, le_min r.2 zero_le_one, min_le_right _ _⟩
  continuous_toFun :=
    γ.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _)

private theorem mem_rhoSet_iff_mem_or_mem_reachSet {X : Type*} [TopologicalSpace X]
    (B A : Set X) (x : X) :
    x ∈ SLCSFormula.rhoSet B A ↔ x ∈ B ∨ x ∈ reachSet A B := by
  constructor
  · -- Step 1: Split right-open witness at `ℓ = 0` vs `ℓ > 0` via affine rescaling.
    rintro ⟨γ, ℓ, hγ0, hφ, hψ⟩
    rcases eq_or_lt_of_le ℓ.2 with hℓ0 | hℓpos
    · left
      have hℓeq : ℓ = ⟨0, le_rfl⟩ := Subtype.ext hℓ0.symm
      rw [hℓeq, hγ0] at hψ
      exact hψ
    · right
      refine ⟨γ ℓ, scaleToIci γ hγ0 ℓ, ?_, hψ⟩
      intro t ht0 ht1
      exact hφ _ (mul_pos ht0 hℓpos) (by simpa using mul_lt_mul_of_pos_right ht1 hℓpos)
  · -- Step 2: Extend a constant or `[0, 1]`-path witness to `[0, ∞)` by clamping at `1`.
    rintro (hxB | ⟨y, γ, hA, hyB⟩)
    · refine ⟨ContinuousMap.const (Set.Ici (0 : ℝ)) x, ⟨0, le_rfl⟩, rfl, ?_, hxB⟩
      intro r hr0 hr1
      linarith
    · refine ⟨extendPathToIci γ, ⟨1, zero_le_one⟩, ?_, ?_, ?_⟩
      · simp [extendPathToIci]
      · intro r hr0 hr1
        have hmin : min (r : ℝ) 1 = (r : ℝ) := min_eq_left (le_of_lt hr1)
        exact hA ⟨min (r : ℝ) 1, le_min r.2 zero_le_one, min_le_right _ _⟩
          (by simpa [hmin] using hr0) (by simpa [hmin] using hr1)
      · simp [extendPathToIci, hyB]

private def affineSubpath {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (a b : unitInterval) : Path (γ a) (γ b) where
  toFun t := γ ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    have ha0 : (0 : ℝ) ≤ a := a.2.1
    have ha1 : (a : ℝ) ≤ 1 := a.2.2
    have hb0 : (0 : ℝ) ≤ b := b.2.1
    have hb1 : (b : ℝ) ≤ 1 := b.2.2
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    constructor <;> nlinarith⟩
  continuous_toFun := by
    refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  source' := by simp
  target' := by simp

private theorem reachSet_trans {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}
    (hxz : x ∈ reachSet A (A ∩ reachSet A B)) : x ∈ reachSet A B := by
  rcases hxz with ⟨z', γ₁, hγ₁, hz'A, y, γ₂, hγ₂, hyB⟩
  refine ⟨y, γ₁.trans γ₂, ?_, hyB⟩
  intro t ht0 ht1
  rw [Path.trans_apply]
  split_ifs with hle
  · rcases lt_or_eq_of_le hle with hlt | heq
    · exact hγ₁ _ (by dsimp; linarith) (by dsimp; linarith)
    · have h1 : (⟨2 * (t : ℝ), by constructor <;> linarith⟩ : unitInterval) = 1 := by
        ext; dsimp; linarith
      rw [h1, γ₁.target]
      exact hz'A
  · exact hγ₂ _ (by dsimp; linarith) (by dsimp; linarith)

/-- Right-open path reachability $\rho\,\psi\,[\varphi]$ is topologically equivalent to
$\psi \lor (\varphi\,\mathcal{U}\,\psi)$. -/
theorem SLCSFormula.rhoSet_iff_union_reach {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (ψ φ : SLCSFormula AP) :
    x ∈ SLCSFormula.rhoSet (ψ.truthSet V) (φ.truthSet V) ↔
      ψ.Satisfies V x ∨ (φ.reach ψ).Satisfies V x :=
  mem_rhoSet_iff_mem_or_mem_reachSet (ψ.truthSet V) (φ.truthSet V) x

/-- Pointwise satisfaction of $\rho\,\psi\,[\varphi]$ is equivalent to
$X, V, x \models \psi \lor (\varphi\,\mathcal{U}\,\psi)$. -/
theorem SLCSFormula.satisfiesRho_iff_or_reach {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (ψ φ : SLCSFormula AP) :
    SLCSFormula.SatisfiesRho V x ψ φ ↔ ψ.Satisfies V x ∨ (φ.reach ψ).Satisfies V x :=
  SLCSFormula.rhoSet_iff_union_reach V x ψ φ

/-- Binary reachability $\varphi\,\mathcal{U}\,\psi$ is definable from right-open path
reachability via $\rho(\varphi \land \rho\,\psi\,[\varphi])[\varphi]$. -/
theorem SLCSFormula.satisfies_reach_iff_mem_rhoSet {X : Type*} [TopologicalSpace X] {AP : Type*}
    (V : AP → Set X) (x : X) (φ ψ : SLCSFormula AP) :
    (φ.reach ψ).Satisfies V x ↔
      x ∈ SLCSFormula.rhoSet
        (φ.truthSet V ∩ SLCSFormula.rhoSet (ψ.truthSet V) (φ.truthSet V))
        (φ.truthSet V) := by
  let A := φ.truthSet V
  let B := ψ.truthSet V
  change x ∈ reachSet A B ↔ x ∈ SLCSFormula.rhoSet (A ∩ SLCSFormula.rhoSet B A) A
  rw [mem_rhoSet_iff_mem_or_mem_reachSet]
  constructor
  · -- Step 1: Bisect a binary reachability path at `t = 1 / 2` via `affineSubpath`.
    rintro ⟨y, γ, hA, hyB⟩
    right
    let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hmidA : γ mid ∈ A := hA mid (by dsimp [mid]; norm_num) (by dsimp [mid]; norm_num)
    have hmidReach : γ mid ∈ reachSet A B := by
      refine ⟨y, (affineSubpath γ mid 1).cast rfl γ.target.symm, ?_, hyB⟩
      intro t ht0 ht1
      exact hA _ (by dsimp [affineSubpath, mid]; linarith) (by dsimp [affineSubpath, mid]; linarith)
    have hmidMem : γ mid ∈ A ∩ SLCSFormula.rhoSet B A :=
      ⟨hmidA, (mem_rhoSet_iff_mem_or_mem_reachSet B A (γ mid)).2 (Or.inr hmidReach)⟩
    refine ⟨γ mid, (affineSubpath γ 0 mid).cast γ.source.symm rfl, ?_, hmidMem⟩
    intro t ht0 ht1
    exact hA _ (by dsimp [affineSubpath, mid]; linarith) (by dsimp [affineSubpath, mid]; linarith)
  · -- Step 2: Reconstruct binary reachability via `Path.refl` or `reachSet_trans`.
    rintro (⟨hxA, hxRho⟩ | hxReach)
    · rw [mem_rhoSet_iff_mem_or_mem_reachSet] at hxRho
      rcases hxRho with hxB | hxReach'
      · exact ⟨x, Path.refl x, fun _ _ _ ↦ by simpa using hxA, hxB⟩
      · exact hxReach'
    · rcases hxReach with ⟨z, γ₁, hγ₁, hzA, hzRho⟩
      rw [mem_rhoSet_iff_mem_or_mem_reachSet] at hzRho
      rcases hzRho with hzB | hzReach'
      · exact ⟨z, γ₁, hγ₁, hzB⟩
      · exact reachSet_trans ⟨z, γ₁, hγ₁, hzA, hzReach'⟩

/-- Non-degenerate witness on $\mathbb{R}$ exhibiting interior, closure, binary reachability, and
right-open path reachability between open and half-closed intervals. -/
theorem SLCSFormula.exists_real_reach_witness :
    ∃ (V : Bool → Set ℝ),
      (SLCSFormula.atom false).box.Satisfies V (1 : ℝ) ∧
        (SLCSFormula.atom false).dia.Satisfies V (2 : ℝ) ∧
        ((SLCSFormula.atom false).reach (SLCSFormula.atom true)).Satisfies V (1 : ℝ) ∧
        SLCSFormula.SatisfiesRho V (1 : ℝ) (SLCSFormula.atom true) (SLCSFormula.atom false) := by
  let V : Bool → Set ℝ := fun b ↦ bif b then Set.Ici (2 : ℝ) else Set.Ioo (0 : ℝ) 2
  have hReach : ((SLCSFormula.atom false).reach (SLCSFormula.atom true)).Satisfies V (1 : ℝ) := by
    rw [SLCSFormula.satisfies_reach]
    let γ : Path (1 : ℝ) 2 :=
      { toFun := fun t ↦ 1 + (t : ℝ)
        continuous_toFun := continuous_const.add continuous_subtype_val
        source' := by simp
        target' := by norm_num }
    refine ⟨2, γ, ?_, le_rfl⟩
    intro t ht0 ht1
    change 1 + (t : ℝ) ∈ Set.Ioo (0 : ℝ) 2
    constructor <;> linarith
  refine ⟨V, ?_, ?_, hReach, (SLCSFormula.satisfiesRho_iff_or_reach V 1 _ _).2 (Or.inr hReach)⟩
  · rw [SLCSFormula.satisfies_box]
    have hV : (SLCSFormula.atom false).truthSet V = Set.Ioo (0 : ℝ) 2 := rfl
    rw [hV, isOpen_Ioo.interior_eq]
    norm_num
  · rw [SLCSFormula.satisfies_dia]
    have hV : (SLCSFormula.atom false).truthSet V = Set.Ioo (0 : ℝ) 2 := rfl
    rw [hV, closure_Ioo (by norm_num : (0 : ℝ) ≠ 2)]
    norm_num

end RightOpenReachability

end ModalLogic

end
