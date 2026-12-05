/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.FatShattering

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closure of Finite Fat-Shattering Dimension Under Dualization

This module develops dual hypothesis classes $\mathcal{F}^* \coloneqq \{\mathrm{ev}_x :
x \in \alpha\}$, bivariate pairings $K : \alpha \times \beta \to \mathbb{R}$, biduality invariance
of the scale-sensitive fat-shattering dimensions at all positive scales $\gamma > 0$, Kleer and
Simon's (2023) quantitative primal-to-dual fat-shattering bound for uniformly $[a, b]$-bounded
classes, the four-way closure equivalence for finite fat-shattering dimensions under dualization,
and an explicit unbounded strictly ordered counterexample on $\mathbb{N}$ separating primal
$\mathrm{fat}_\gamma(\mathcal{F}) \le 1$ from dual $\mathrm{fat}_1(\mathcal{F}^*) = \infty$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.evalFun`, `PaperLib.ProbabilityTheory.dualClass` — point evaluation
  functional $\mathrm{ev}_x(f) = f(x)$ and dual hypothesis class $\mathcal{F}^* \subseteq
  \mathbb{R}^{\mathcal{F}}$.
* `PaperLib.ProbabilityTheory.pairingPrimalClass`, `PaperLib.ProbabilityTheory.pairingDualClass` —
  primal and dual function classes induced by a real-valued pairing $K : \alpha \times \beta \to
  \mathbb{R}$.
* `PaperLib.ProbabilityTheory.sepDualCounterexampleFun`,
  `PaperLib.ProbabilityTheory.sepDualCounterexampleClass` — unbounded binary-encoded class on
  $\mathbb{N}$ with $\mathrm{Pdim}(\mathcal{F}_{\mathrm{sep}}) \le 1$ and
  $\mathrm{fat}_1(\mathcal{F}_{\mathrm{sep}}^*) = \infty$.

## Main results

* `PaperLib.ProbabilityTheory.fatShatteringDim_dualClass_dualClass_eq`,
  `PaperLib.ProbabilityTheory.supFatShatteringDim_dualClass_dualClass_eq`: biduality invariance for
  witness and supremum fat-shattering dimensions at positive scales $\gamma > 0$.
* `PaperLib.ProbabilityTheory.dualClass_fatShatters_witness_mem_Icc`,
  `PaperLib.ProbabilityTheory.fatShatteringDim_eq_zero_of_width_lt`: threshold containment in
  $[a + \gamma, b - \gamma]$ and dimension collapse when $2\gamma > b - a$.
* `PaperLib.ProbabilityTheory.fatShatteringDim_dualClass_le`,
  `PaperLib.ProbabilityTheory.supFatShatteringDim_dualClass_le`,
  `PaperLib.ProbabilityTheory.fatShatteringDim_pairingDualClass_le`: Kleer–Simon quantitative
  primal-to-dual fat-shattering bounds via threshold quantization and binary coordinate encoding.
* `PaperLib.ProbabilityTheory.fatShatteringDim_dualClass_lt_top_iff`,
  `PaperLib.ProbabilityTheory.supFatShatteringDim_lt_top_iff_fatShatteringDim_lt_top`,
  `PaperLib.ProbabilityTheory.supFatShatteringDim_dualClass_lt_top_iff`: four-way closure of
  finite scale-sensitive fat-shattering dimension under dualization for bounded classes.
* `PaperLib.ProbabilityTheory.fatShatteringDim_sepDualCounterexampleClass_le_one`,
  `PaperLib.ProbabilityTheory.fatShatteringDim_dualClass_sepDualCounterexampleClass`: failure of
  dualization closure for unbounded function classes.

## References

* M. Kearns and R. Schapire, *Efficient distribution-free learning of probabilistic concepts*,
  J. Comput. System Sci. **48** (1994), no. 3, 464–497.
* M. Anthony and P. L. Bartlett, *Neural Network Learning: Theoretical Foundations*, Cambridge
  University Press, 1999 (`doi:10.1017/cbo9780511624216`).
* P. Kleer and H. U. Simon, *Primal and dual combinatorial dimensions*, Discrete Applied
  Mathematics **327** (2023).
-/

public section

noncomputable section

open Real Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Dual Hypothesis Classes, Pairings, and Biduality Invariance -/

section DualClassAndBidual

/-- Point evaluation functional $\mathrm{ev}_x : \mathcal{F} \to \mathbb{R}$ sending $f \in
\mathcal{F}$ to $f(x)$. -/
@[expose] def evalFun {α : Type*} (ℱ : Set (α → ℝ)) (x : α) (f : ℱ) : ℝ := f.val x

/-- Definitional expansion of `evalFun`. -/
lemma evalFun_def {α : Type*} (ℱ : Set (α → ℝ)) (x : α) (f : ℱ) :
    evalFun ℱ x f = f.val x := rfl

/-- Dual hypothesis class $\mathcal{F}^* \coloneqq \{\mathrm{ev}_x : x \in \alpha\} \subseteq
\mathbb{R}^{\mathcal{F}}$. -/
@[expose] def dualClass {α : Type*} (ℱ : Set (α → ℝ)) : Set (ℱ → ℝ) :=
  Set.range (evalFun ℱ)

/-- Definitional expansion of `dualClass`. -/
lemma dualClass_def {α : Type*} (ℱ : Set (α → ℝ)) :
    dualClass ℱ = Set.range (evalFun ℱ) := rfl

/-- Membership characterization for `dualClass ℱ`. -/
theorem mem_dualClass_iff {α : Type*} {ℱ : Set (α → ℝ)} {g : ℱ → ℝ} :
    g ∈ dualClass ℱ ↔ ∃ x : α, evalFun ℱ x = g := Iff.rfl

/-- Primal function class $\mathcal{P}_K \coloneqq \{x \mapsto K(x, y) : y \in \beta\}$ induced
by a bivariate pairing $K : \alpha \times \beta \to \mathbb{R}$. -/
@[expose] def pairingPrimalClass {α β : Type*} (K : α → β → ℝ) : Set (α → ℝ) :=
  Set.range (fun y x ↦ K x y)

/-- Definitional expansion of `pairingPrimalClass`. -/
lemma pairingPrimalClass_def {α β : Type*} (K : α → β → ℝ) :
    pairingPrimalClass K = Set.range (fun y x ↦ K x y) := rfl

/-- Membership characterization for `pairingPrimalClass`. -/
theorem mem_pairingPrimalClass_iff {α β : Type*} {K : α → β → ℝ} {f : α → ℝ} :
    f ∈ pairingPrimalClass K ↔ ∃ y : β, (fun x ↦ K x y) = f := Iff.rfl

/-- Dual function class $\mathcal{D}_K \coloneqq \{y \mapsto K(x, y) : x \in \alpha\}$ induced by
a bivariate pairing $K : \alpha \times \beta \to \mathbb{R}$. -/
@[expose] def pairingDualClass {α β : Type*} (K : α → β → ℝ) : Set (β → ℝ) :=
  Set.range (fun x y ↦ K x y)

/-- Definitional expansion of `pairingDualClass`. -/
lemma pairingDualClass_def {α β : Type*} (K : α → β → ℝ) :
    pairingDualClass K = Set.range (fun x y ↦ K x y) := rfl

/-- Membership characterization for `pairingDualClass`. -/
theorem mem_pairingDualClass_iff {α β : Type*} {K : α → β → ℝ} {g : β → ℝ} :
    g ∈ pairingDualClass K ↔ ∃ x : α, (fun y ↦ K x y) = g := Iff.rfl

/-- Transposing a pairing interchanges its primal and dual classes:
$\mathcal{P}_{K^\top} = \mathcal{D}_K$. -/
@[simp] theorem pairingPrimalClass_flip {α β : Type*} (K : α → β → ℝ) :
    pairingPrimalClass (flip K) = pairingDualClass K := rfl

/-- Transposing a pairing interchanges its dual and primal classes:
$\mathcal{D}_{K^\top} = \mathcal{P}_K$. -/
@[simp] theorem pairingDualClass_flip {α β : Type*} (K : α → β → ℝ) :
    pairingDualClass (flip K) = pairingPrimalClass K := rfl

/-- For the canonical evaluation pairing $K(x, f) = f(x)$ on $\alpha \times \mathcal{F}$, the
primal class recovers $\mathcal{F}$. -/
theorem pairingPrimalClass_eval {α : Type*} (ℱ : Set (α → ℝ)) :
    pairingPrimalClass (fun (x : α) (f : ℱ) ↦ f.val x) = ℱ := by
  ext f
  simp only [mem_pairingPrimalClass_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact hg
  · intro hf
    exact ⟨⟨f, hf⟩, rfl⟩

/-- For the canonical evaluation pairing $K(x, f) = f(x)$ on $\alpha \times \mathcal{F}$, the dual
class equals $\mathcal{F}^*$. -/
theorem pairingDualClass_eval {α : Type*} (ℱ : Set (α → ℝ)) :
    pairingDualClass (fun (x : α) (f : ℱ) ↦ f.val x) = dualClass ℱ := rfl

/-- Lifting a finite set witness-$\gamma$-fat-shattered by $\mathcal{F}^{**}$ back to a subset of
$\alpha$ of equal cardinality witness-$\gamma$-fat-shattered by $\mathcal{F}$. -/
theorem bidual_fatShatters_lift {α : Type*} {ℱ : Set (α → ℝ)} {γ : ℝ}
    {T : Finset (dualClass ℱ)} (hT : FatShatters (dualClass (dualClass ℱ)) γ T) :
    ∃ S : Finset α, S.card = T.card ∧ FatShatters ℱ γ S := by
  classical
  rcases hT with ⟨rStar, hrStar⟩
  choose xOf hxOf using fun g : dualClass ℱ ↦ mem_dualClass_iff.mp g.property
  have hInj : (T : Set (dualClass ℱ)).InjOn xOf := by
    intro g₁ _ g₂ _ hEq
    exact Subtype.ext ((hxOf g₁).symm.trans (congrArg (evalFun ℱ) hEq |>.trans (hxOf g₂)))
  let S : Finset α := T.image xOf
  refine ⟨S, Finset.card_image_of_injOn hInj, ?_⟩
  have hxS : ∀ x : S, ∃ g : T, xOf g.val = x.val := by
    intro x
    rcases Finset.mem_image.mp (show x.val ∈ T.image xOf from x.property) with ⟨g, hgT, hxg⟩
    exact ⟨⟨g, hgT⟩, hxg⟩
  let gOf : S → T := fun x ↦ (hxS x).choose
  have hgOf : ∀ x : S, xOf (gOf x).val = x.val := fun x ↦ (hxS x).choose_spec
  refine ⟨fun x ↦ rStar (gOf x), ?_⟩
  intro y
  let yStar : T → ℤˣ := fun g ↦ y ⟨xOf g.val, Finset.mem_image_of_mem xOf g.property⟩
  rcases hrStar yStar with ⟨F, hF, hFy⟩
  rcases mem_dualClass_iff.mp hF with ⟨f, rfl⟩
  refine ⟨f.val, f.property, fun x ↦ ?_⟩
  have hSub : ⟨xOf (gOf x).val, Finset.mem_image_of_mem xOf (gOf x).property⟩ = x :=
    Subtype.ext (hgOf x)
  have hEval : evalFun (dualClass ℱ) f (gOf x).val = f.val x.val := by
    rw [evalFun_def, ← hxOf (gOf x).val, evalFun_def, hgOf x]
  have hLine := hFy (gOf x)
  rw [hEval] at hLine
  simpa only [yStar, hSub] using hLine

/-- For every $\gamma \in \mathbb{R}$, $\mathrm{fat}_\gamma(\mathcal{F}^{**}) \le
\mathrm{fat}_\gamma(\mathcal{F})$. -/
theorem fatShatteringDim_dualClass_dualClass_le {α : Type*} (γ : ℝ) (ℱ : Set (α → ℝ)) :
    fatShatteringDim γ (dualClass (dualClass ℱ)) ≤ fatShatteringDim γ ℱ := by
  refine fatShatteringDim_le_iff.mpr fun T hT ↦ ?_
  rcases bidual_fatShatters_lift hT with ⟨S, hCard, hS⟩
  rw [← hCard]
  exact le_fatShatteringDim_of_fatShatters hS

/-- For every $\gamma \in \mathbb{R}$, $\overline{\mathrm{fat}}_\gamma(\mathcal{F}^{**}) \le
\overline{\mathrm{fat}}_\gamma(\mathcal{F})$. -/
theorem supFatShatteringDim_dualClass_dualClass_le {α : Type*} (γ : ℝ) (ℱ : Set (α → ℝ)) :
    supFatShatteringDim γ (dualClass (dualClass ℱ)) ≤ supFatShatteringDim γ ℱ := by
  classical
  refine supFatShatteringDim_le_iff.mpr fun T hT ↦ ?_
  choose xOf hxOf using fun g : dualClass ℱ ↦ mem_dualClass_iff.mp g.property
  have hInj : (T : Set (dualClass ℱ)).InjOn xOf := by
    intro g₁ _ g₂ _ hEq
    exact Subtype.ext ((hxOf g₁).symm.trans ((congrArg (evalFun ℱ) hEq).trans (hxOf g₂)))
  let S : Finset α := T.image xOf
  rw [← Finset.card_image_of_injOn hInj]
  refine le_supFatShatteringDim_of_supFatShatters ?_
  rw [supFatShatters_iff_forall_lt] at hT ⊢
  intro γ' hγ'
  have hLift := hT γ' hγ'
  rcases hLift with ⟨rStar, hrStar⟩
  have hxS : ∀ x : S, ∃ g : T, xOf g.val = x.val := by
    intro x
    rcases Finset.mem_image.mp (show x.val ∈ T.image xOf from x.property) with ⟨g, hgT, hxg⟩
    exact ⟨⟨g, hgT⟩, hxg⟩
  let gOf : S → T := fun x ↦ (hxS x).choose
  have hgOf : ∀ x : S, xOf (gOf x).val = x.val := fun x ↦ (hxS x).choose_spec
  refine ⟨fun x ↦ rStar (gOf x), ?_⟩
  intro y
  let yStar : T → ℤˣ := fun g ↦ y ⟨xOf g.val, Finset.mem_image_of_mem xOf g.property⟩
  rcases hrStar yStar with ⟨F, hF, hFy⟩
  rcases mem_dualClass_iff.mp hF with ⟨f, rfl⟩
  refine ⟨f.val, f.property, fun x ↦ ?_⟩
  have hSub : ⟨xOf (gOf x).val, Finset.mem_image_of_mem xOf (gOf x).property⟩ = x :=
    Subtype.ext (hgOf x)
  have hEval : evalFun (dualClass ℱ) f (gOf x).val = f.val x.val := by
    rw [evalFun_def, ← hxOf (gOf x).val, evalFun_def, hgOf x]
  have hLine := hFy (gOf x)
  rw [hEval] at hLine
  simpa only [yStar, hSub] using hLine

/-- For $\gamma > 0$, evaluation $x \mapsto \mathrm{ev}_x$ is injective on any finite set
$S \subseteq \alpha$ witness-$\gamma$-fat-shattered by $\mathcal{F}$ and pushes $S$ forward to
a finite set $S^* \subseteq \mathcal{F}^*$ of equal cardinality witness-$\gamma$-fat-shattered
by $\mathcal{F}^{**}$. -/
theorem fatShatters_image_evalFun {α : Type*} {ℱ : Set (α → ℝ)} [DecidableEq (dualClass ℱ)]
    {γ : ℝ} (hγ : 0 < γ) {S : Finset α} (hS : FatShatters ℱ γ S) :
    (S : Set α).InjOn (fun x ↦ (⟨evalFun ℱ x, mem_dualClass_iff.mpr ⟨x, rfl⟩⟩ : dualClass ℱ)) ∧
      FatShatters (dualClass (dualClass ℱ)) γ
        (S.image (fun x ↦ (⟨evalFun ℱ x, mem_dualClass_iff.mpr ⟨x, rfl⟩⟩ : dualClass ℱ))) := by
  let φ : α → dualClass ℱ := fun x ↦ ⟨evalFun ℱ x, mem_dualClass_iff.mpr ⟨x, rfl⟩⟩
  rcases hS with ⟨r, hr⟩
  have hInj : (S : Set α).InjOn φ := by
    classical
    intro x₁ hx₁ x₂ hx₂ hEq
    by_contra hNe
    let s₁ : S := ⟨x₁, hx₁⟩
    let s₂ : S := ⟨x₂, hx₂⟩
    have hsNe : s₁ ≠ s₂ := fun h ↦ hNe (congrArg Subtype.val h)
    have hEvalEq : ∀ f ∈ ℱ, f x₁ = f x₂ := by
      intro f hf
      have := congrArg (fun g : dualClass ℱ ↦ g.val ⟨f, hf⟩) hEq
      simpa only [φ, evalFun_def] using this
    rcases le_total (r s₁) (r s₂) with hrle | hrle
    · let y : S → ℤˣ := fun s ↦ if s = s₁ then -1 else 1
      rcases hr y with ⟨f, hf, hfy⟩
      have h1 := hfy s₁
      have h2 := hfy s₂
      simp only [y, ↓reduceIte, hsNe.symm, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul] at h1 h2
      rw [hEvalEq f hf] at h1
      linarith
    · let y : S → ℤˣ := fun s ↦ if s = s₂ then -1 else 1
      rcases hr y with ⟨f, hf, hfy⟩
      have h1 := hfy s₁
      have h2 := hfy s₂
      simp only [y, ↓reduceIte, hsNe, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul] at h1 h2
      rw [hEvalEq f hf] at h1
      linarith
  refine ⟨hInj, ?_⟩
  let SStar : Finset (dualClass ℱ) := S.image φ
  have hxPre : ∀ g : SStar, ∃ x : S, φ x.val = g.val := by
    intro g
    rcases Finset.mem_image.mp g.property with ⟨x, hxS, hxg⟩
    exact ⟨⟨x, hxS⟩, hxg⟩
  let xOf : SStar → S := fun g ↦ Classical.choose (hxPre g)
  have hxOf : ∀ g : SStar, φ (xOf g).val = g.val := fun g ↦ Classical.choose_spec (hxPre g)
  refine ⟨fun g ↦ r (xOf g), ?_⟩
  intro yStar
  let y : S → ℤˣ := fun x ↦ yStar ⟨φ x.val, Finset.mem_image_of_mem _ x.property⟩
  rcases hr y with ⟨f, hf, hfy⟩
  refine ⟨evalFun (dualClass ℱ) ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, fun g ↦ ?_⟩
  have hSub : ⟨φ (xOf g).val,
      Finset.mem_image_of_mem _ (xOf g).property⟩ = g := Subtype.ext (hxOf g)
  have hEval : evalFun (dualClass ℱ) ⟨f, hf⟩ g.val = f (xOf g).val := by
    rw [evalFun_def, ← hxOf g]
    rfl
  have hLine := hfy (xOf g)
  rw [hEval]
  simpa only [y, hSub] using hLine

/-- Biduality invariance for witness fat-shattering dimension at every positive scale $\gamma > 0$:
$\mathrm{fat}_\gamma(\mathcal{F}^{**}) = \mathrm{fat}_\gamma(\mathcal{F})$. -/
theorem fatShatteringDim_dualClass_dualClass_eq {α : Type*} {γ : ℝ} (hγ : 0 < γ)
    (ℱ : Set (α → ℝ)) :
    fatShatteringDim γ (dualClass (dualClass ℱ)) = fatShatteringDim γ ℱ := by
  classical
  refine le_antisymm (fatShatteringDim_dualClass_dualClass_le γ ℱ) ?_
  refine fatShatteringDim_le_iff.mpr fun S hS ↦ ?_
  rcases fatShatters_image_evalFun hγ hS with ⟨hInj, hSStar⟩
  rw [← Finset.card_image_of_injOn hInj]
  exact le_fatShatteringDim_of_fatShatters hSStar

/-- Biduality invariance for supremum fat-shattering dimension at every positive scale
$\gamma > 0$: $\overline{\mathrm{fat}}_\gamma(\mathcal{F}^{**}) =
\overline{\mathrm{fat}}_\gamma(\mathcal{F})$. -/
theorem supFatShatteringDim_dualClass_dualClass_eq {α : Type*} {γ : ℝ} (hγ : 0 < γ)
    (ℱ : Set (α → ℝ)) :
    supFatShatteringDim γ (dualClass (dualClass ℱ)) = supFatShatteringDim γ ℱ := by
  classical
  refine le_antisymm (supFatShatteringDim_dualClass_dualClass_le γ ℱ) ?_
  refine supFatShatteringDim_le_iff.mpr fun S hS ↦ ?_
  rcases eq_or_ne S ∅ with rfl | hSne
  · simp
  · have hSpos : SupFatShatters ℱ γ S := hS
    rw [supFatShatters_iff_forall_lt] at hSpos
    have hγhalf : 0 < γ / 2 := half_pos hγ
    have hShalf : FatShatters ℱ (γ / 2) S := hSpos (γ / 2) (half_lt_self hγ)
    rcases fatShatters_image_evalFun hγhalf hShalf with ⟨hInj, _⟩
    rw [← Finset.card_image_of_injOn hInj]
    refine le_supFatShatteringDim_of_supFatShatters ?_
    rw [supFatShatters_iff_forall_lt]
    intro γ' hγ'
    rcases le_or_gt γ' 0 with hγ'le | hγ'pos
    · exact (fatShatters_image_evalFun hγhalf hShalf).right.anti_margin (hγ'le.trans hγhalf.le)
    · have hSγ' : FatShatters ℱ γ' S := hSpos γ' hγ'
      exact (fatShatters_image_evalFun hγ'pos hSγ').right

end DualClassAndBidual

/-! ### 2. Threshold Range Bounds and Kleer–Simon Dualization -/

section KleerSimonDualization

/-- If $T \subseteq \mathcal{F}$ is witness-$\gamma$-fat-shattered by $\mathcal{F}^*$ via threshold
$r : T \to \mathbb{R}$ and $\mathcal{F} \subseteq [a, b]^\alpha$, then every witness threshold
$r(f)$ lies in $[a + \gamma, b - \gamma]$. -/
theorem dualClass_fatShatters_witness_mem_Icc {α : Type*} {ℱ : Set (α → ℝ)} {a b γ : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ x, f x ∈ Set.Icc a b) {T : Finset ℱ} {r : T → ℝ}
    (hr : ∀ y : T → ℤˣ, ∃ g ∈ dualClass ℱ, ∀ f : T, γ ≤ ((y f : ℤ) : ℝ) * (g f.val - r f))
    (f : T) : r f ∈ Set.Icc (a + γ) (b - γ) := by
  rcases hr (fun _ ↦ 1) with ⟨gPlus, hgPlus, hPlus⟩
  rcases mem_dualClass_iff.mp hgPlus with ⟨xPlus, rfl⟩
  have hp := hPlus f
  simp only [evalFun_def, Units.val_one, Int.cast_one, one_mul] at hp
  have hfbPlus := hbdd f.val.val f.val.property xPlus
  rcases hr (fun _ ↦ -1) with ⟨gMinus, hgMinus, hMinus⟩
  rcases mem_dualClass_iff.mp hgMinus with ⟨xMinus, rfl⟩
  have hm := hMinus f
  simp only [evalFun_def, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul] at hm
  have hfbMinus := hbdd f.val.val f.val.property xMinus
  exact ⟨by linarith [hfbMinus.left], by linarith [hfbPlus.right]⟩

/-- If a nonempty finite set $T \subseteq \mathcal{F}$ is witness-$\gamma$-fat-shattered by
$\mathcal{F}^*$ and $\mathcal{F} \subseteq [a, b]^\alpha$, then $2\gamma \le b - a$. -/
theorem two_mul_le_sub_of_dualClass_fatShatters {α : Type*} {ℱ : Set (α → ℝ)} {a b γ : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ x, f x ∈ Set.Icc a b) {T : Finset ℱ} (hTne : T.Nonempty)
    (hT : FatShatters (dualClass ℱ) γ T) : 2 * γ ≤ b - a := by
  rcases hT with ⟨r, hr⟩
  rcases hTne with ⟨f, hfT⟩
  have hMem := dualClass_fatShatters_witness_mem_Icc hbdd hr ⟨f, hfT⟩
  linarith [hMem.left, hMem.right]

/-- If $S \subseteq \alpha$ is witness-$\gamma$-fat-shattered by $\mathcal{F} \subseteq
[a, b]^\alpha$ via threshold $r : S \to \mathbb{R}$, then every $r(x)$ lies in
$[a + \gamma, b - \gamma]$. -/
theorem fatShatters_witness_mem_Icc {α : Type*} {ℱ : Set (α → ℝ)} {a b γ : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ x, f x ∈ Set.Icc a b) {S : Finset α} {r : S → ℝ}
    (hr : ∀ y : S → ℤˣ, ∃ f ∈ ℱ, ∀ x : S, γ ≤ ((y x : ℤ) : ℝ) * (f x.val - r x))
    (x : S) : r x ∈ Set.Icc (a + γ) (b - γ) := by
  rcases hr (fun _ ↦ 1) with ⟨fPlus, hfPlus, hPlus⟩
  have hp := hPlus x
  simp only [Units.val_one, Int.cast_one, one_mul] at hp
  have hfbPlus := hbdd fPlus hfPlus x.val
  rcases hr (fun _ ↦ -1) with ⟨fMinus, hfMinus, hMinus⟩
  have hm := hMinus x
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul] at hm
  have hfbMinus := hbdd fMinus hfMinus x.val
  exact ⟨by linarith [hfbMinus.left], by linarith [hfbPlus.right]⟩

/-- When $\mathcal{F} \subseteq [a, b]^\alpha$ and $2\gamma > b - a$, all primal and dual witness
and supremum $\gamma$-fat-shattering dimensions collapse to $0$. -/
theorem fatShatteringDim_eq_zero_of_width_lt {α : Type*} {ℱ : Set (α → ℝ)} {a b γ : ℝ}
    (hwidth : b - a < 2 * γ) (hbdd : ∀ f ∈ ℱ, ∀ x, f x ∈ Set.Icc a b) :
    fatShatteringDim γ ℱ = 0 ∧
      supFatShatteringDim γ ℱ = 0 ∧
      fatShatteringDim γ (dualClass ℱ) = 0 ∧
      supFatShatteringDim γ (dualClass ℱ) = 0 := by
  have hPrimalZero : ∀ {γ₀ : ℝ}, (b - a) / 2 < γ₀ → fatShatteringDim γ₀ ℱ = 0 := by
    intro γ₀ hγ₀
    rw [← le_zero_iff]
    refine fatShatteringDim_le_iff.mpr fun S hS ↦ ?_
    by_cases hSne : S.Nonempty
    · exfalso
      rcases hS with ⟨r, hr⟩
      rcases hSne with ⟨x, hxS⟩
      have hMem := fatShatters_witness_mem_Icc hbdd hr ⟨x, hxS⟩
      linarith [hMem.left, hMem.right]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      simp
  have hDualZero : ∀ {γ₀ : ℝ}, (b - a) / 2 < γ₀ → fatShatteringDim γ₀ (dualClass ℱ) = 0 := by
    intro γ₀ hγ₀
    rw [← le_zero_iff]
    refine fatShatteringDim_le_iff.mpr fun T hT ↦ ?_
    by_cases hTne : T.Nonempty
    · exfalso
      have h2 := two_mul_le_sub_of_dualClass_fatShatters hbdd hTne hT
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTne]
      simp
  let γ' : ℝ := (γ + (b - a) / 2) / 2
  have hγ'gt : (b - a) / 2 < γ' := by dsimp [γ']; linarith
  have hγ'lt : γ' < γ := by dsimp [γ']; linarith
  have hSupPrimal : supFatShatteringDim γ ℱ = 0 := by
    rw [← le_zero_iff]
    refine supFatShatteringDim_le_iff.mpr fun S hS ↦ ?_
    rw [supFatShatters_iff_forall_lt] at hS
    have hS' : FatShatters ℱ γ' S := hS γ' hγ'lt
    have := (le_fatShatteringDim_of_fatShatters hS').trans (le_of_eq (hPrimalZero hγ'gt))
    exact this
  have hSupDual : supFatShatteringDim γ (dualClass ℱ) = 0 := by
    rw [← le_zero_iff]
    refine supFatShatteringDim_le_iff.mpr fun T hT ↦ ?_
    rw [supFatShatters_iff_forall_lt] at hT
    have hT' : FatShatters (dualClass ℱ) γ' T := hT γ' hγ'lt
    exact (le_fatShatteringDim_of_fatShatters hT').trans (le_of_eq (hDualZero hγ'gt))
  exact ⟨hPrimalZero (by linarith), hSupPrimal, hDualZero (by linarith), hSupDual⟩

private def bitSign (m : ℕ) (i : Fin (2 ^ m)) (k : Fin m) : ℤˣ :=
  if Nat.testBit i.val k.val then 1 else -1

private lemma bitSign_bijective (m : ℕ) : Function.Bijective (bitSign m) := by
  refine (Fintype.bijective_iff_injective_and_card (bitSign m)).mpr ⟨?_, ?_⟩
  · intro i₁ i₂ hEq
    refine Fin.ext (Nat.eq_of_testBit_eq fun k ↦ ?_)
    by_cases hk : k < m
    · have hkEq := congrFun hEq ⟨k, hk⟩
      dsimp only [bitSign] at hkEq
      by_cases b₁ : Nat.testBit i₁.val k = true <;> by_cases b₂ : Nat.testBit i₂.val k = true <;>
        simp_all
    · have hmle : m ≤ k := Nat.le_of_not_lt hk
      have h1 := Nat.testBit_lt_two_pow (i₁.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hmle))
      have h2 := Nat.testBit_lt_two_pow (i₂.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hmle))
      rw [h1, h2]
  · simp

/-- **Kleer–Simon quantitative primal-to-dual fat-shattering bound** (witness version): for
$\mathcal{F} \subseteq [a, b]^\alpha$, $0 < \gamma' < \gamma$ with $2\gamma \le b - a$, if
$\mathrm{fat}_{\gamma'}(\mathcal{F}) \le d$, then
$\mathrm{fat}_\gamma(\mathcal{F}^*) \le \bigl(1 + \lfloor (b - a - 2\gamma) / (2(\gamma -
\gamma')) \rfloor\bigr)(2^{d+1} - 1)$. -/
theorem fatShatteringDim_dualClass_le {α : Type*} {ℱ : Set (α → ℝ)} {a b γ' γ : ℝ} {d : ℕ}
    (hγ' : 0 < γ') (hγ'γ : γ' < γ) (_hwidth : 2 * γ ≤ b - a)
    (hbdd : ∀ f ∈ ℱ, ∀ x, f x ∈ Set.Icc a b) (hdim : fatShatteringDim γ' ℱ ≤ (d : ℕ∞)) :
    fatShatteringDim γ (dualClass ℱ) ≤
      (((1 + Nat.floor ((b - a - 2 * γ) / (2 * (γ - γ')))) * (2 ^ (d + 1) - 1) : ℕ) : ℕ∞) := by
  classical
  refine fatShatteringDim_le_iff.mpr fun T hT ↦ ?_
  rw [Nat.cast_le]
  let δ : ℝ := γ - γ'
  have hδpos : 0 < δ := sub_pos.mpr hγ'γ
  let M : ℕ := 1 + Nat.floor ((b - a - 2 * γ) / (2 * δ))
  by_cases hTEmpty : T = ∅
  · subst hTEmpty
    simp
  rcases hT with ⟨r, hr⟩
  let binIdx : T → ℕ := fun f ↦ Nat.floor ((r f - (a + γ)) / (2 * δ))
  have hBinLt : ∀ f : T, binIdx f < M := by
    intro f
    have hMem := dualClass_fatShatters_witness_mem_Icc hbdd hr f
    have hLe : (r f - (a + γ)) / (2 * δ) ≤ (b - a - 2 * γ) / (2 * δ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hMem.right]
    have hFloorLe : binIdx f ≤ Nat.floor ((b - a - 2 * γ) / (2 * δ)) :=
      Nat.floor_mono hLe
    dsimp only [M]
    omega
  have hBinDist : ∀ (j : ℕ) (f : T), binIdx f = j →
      |r f - (a + γ + ((2 * (j : ℝ) + 1) * δ))| ≤ δ := by
    intro j f hj
    have hMem := dualClass_fatShatters_witness_mem_Icc hbdd hr f
    have hNonneg : 0 ≤ (r f - (a + γ)) / (2 * δ) :=
      div_nonneg (by linarith [hMem.left]) (by positivity)
    have hFloorLower : (j : ℝ) ≤ (r f - (a + γ)) / (2 * δ) := by
      rw [← hj]
      exact Nat.floor_le hNonneg
    have hFloorUpper : (r f - (a + γ)) / (2 * δ) < (j : ℝ) + 1 := by
      rw [← hj]
      exact Nat.lt_floor_add_one _
    have h2δpos : 0 < 2 * δ := by positivity
    have hLow : 2 * (j : ℝ) * δ ≤ r f - (a + γ) := by
      have := (le_div_iff₀ h2δpos).mp hFloorLower
      linarith
    have hHigh : r f - (a + γ) < (2 * (j : ℝ) + 2) * δ := by
      have := (div_lt_iff₀ h2δpos).mp hFloorUpper
      linarith
    rw [abs_le]
    constructor <;> linarith
  let binFilter : ℕ → Finset ℱ := fun j ↦
    T.filter fun f ↦ ∃ hf : f ∈ T, binIdx ⟨f, hf⟩ = j
  have hBinCardLe : ∀ j < M, (binFilter j).card ≤ 2 ^ (d + 1) - 1 := by
    intro j _
    by_contra hBig
    have hGePow : 2 ^ (d + 1) ≤ (binFilter j).card := by omega
    rcases Finset.exists_subset_card_eq hGePow with ⟨P, hPsub, hPcard⟩
    have hPcard' : Fintype.card P = 2 ^ (d + 1) := by simpa using hPcard
    let enumP : Fin (2 ^ (d + 1)) ≃ P := (Fintype.equivFinOfCardEq hPcard').symm
    let gFun : Fin (2 ^ (d + 1)) → T := fun i ↦
      ⟨(enumP i).val, (Finset.mem_filter.mp (hPsub (enumP i).property)).left⟩
    have hgFunInj : Function.Injective gFun := by
      intro i₁ i₂ hEq
      apply enumP.injective
      exact Subtype.ext (congrArg (fun t : T ↦ t.val) hEq)
    have hgBin : ∀ i : Fin (2 ^ (d + 1)), binIdx (gFun i) = j := by
      intro i
      rcases (Finset.mem_filter.mp (hPsub (enumP i).property)).right with ⟨_, hidx⟩
      exact hidx
    let yCol : Fin (d + 1) → T → ℤˣ := fun k f ↦
      if h : ∃ i, gFun i = f then bitSign (d + 1) h.choose k else 1
    have hyCol : ∀ k i, yCol k (gFun i) = bitSign (d + 1) i k := by
      intro k i
      have hex : ∃ i', gFun i' = gFun i := ⟨i, rfl⟩
      dsimp only [yCol]
      rw [dite_eq_left_of_eq_true (eq_true hex), hgFunInj hex.choose_spec]
    have hxWitness : ∀ k : Fin (d + 1), ∃ x : α, ∀ f : T,
        γ ≤ ((yCol k f : ℤ) : ℝ) * (f.val.val x - r f) := by
      intro k
      rcases hr (yCol k) with ⟨g, hg, hgy⟩
      rcases mem_dualClass_iff.mp hg with ⟨x, rfl⟩
      exact ⟨x, fun f ↦ by simpa only [evalFun_def] using hgy f⟩
    choose xVec hxVec using hxWitness
    let cMid : ℝ := a + γ + (2 * (j : ℝ) + 1) * δ
    have hTupleShatters : ∀ z : Fin (d + 1) → ℤˣ, ∃ f ∈ ℱ, ∀ k : Fin (d + 1),
        γ' ≤ ((z k : ℤ) : ℝ) * (f (xVec k) - cMid) := by
      intro z
      rcases (bitSign_bijective (d + 1)).surjective z with ⟨i, rfl⟩
      refine ⟨(gFun i).val.val, (gFun i).val.property, fun k ↦ ?_⟩
      have hLine := hxVec k (gFun i)
      rw [hyCol k i] at hLine
      have hDist := hBinDist j (gFun i) (hgBin i)
      have hAbsSign : |((bitSign (d + 1) i k : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (bitSign (d + 1) i k) with h1 | h1 <;> simp [h1]
      have hSignMul : -|r (gFun i) - cMid| ≤
          ((bitSign (d + 1) i k : ℤ) : ℝ) * (r (gFun i) - cMid) := by
        have hNeg := neg_abs_le (((bitSign (d + 1) i k : ℤ) : ℝ) * (r (gFun i) - cMid))
        rw [abs_mul, hAbsSign, one_mul] at hNeg
        exact hNeg
      have hSplit : ((bitSign (d + 1) i k : ℤ) : ℝ) * ((gFun i).val.val (xVec k) - cMid) =
          ((bitSign (d + 1) i k : ℤ) : ℝ) * ((gFun i).val.val (xVec k) - r (gFun i)) +
            ((bitSign (d + 1) i k : ℤ) : ℝ) * (r (gFun i) - cMid) := by ring
      rw [hSplit]
      dsimp only [δ] at hDist
      linarith
    have hShattersD1 : ∃ S : Finset α, S.card = d + 1 ∧ FatShatters ℱ γ' S :=
      (fatShatters_fin_iff hγ').mpr ⟨xVec, fun _ ↦ cMid, hTupleShatters⟩
    rcases hShattersD1 with ⟨S, hSCard, hS⟩
    have hLeD := (le_fatShatteringDim_of_fatShatters hS).trans hdim
    rw [hSCard, Nat.cast_le] at hLeD
    omega
  have hTCover : T = (Finset.range M).biUnion binFilter := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_range, binFilter, Finset.mem_filter]
    constructor
    · intro hfT
      exact ⟨binIdx ⟨f, hfT⟩, hBinLt ⟨f, hfT⟩, hfT, hfT, rfl⟩
    · rintro ⟨_, _, hfT, _⟩
      exact hfT
  calc
    T.card = ((Finset.range M).biUnion binFilter).card := congrArg Finset.card hTCover
    _ ≤ ∑ j ∈ Finset.range M, (binFilter j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range M, (2 ^ (d + 1) - 1) := by
      refine Finset.sum_le_sum fun j hj ↦ hBinCardLe j (Finset.mem_range.mp hj)
    _ = M * (2 ^ (d + 1) - 1) := by simp

/-- **Kleer–Simon quantitative primal-to-dual fat-shattering bound** (supremum version): for
$\mathcal{F} \subseteq [a, b]^\alpha$, $0 < \gamma' < \gamma$ with $2\gamma \le b - a$, if
$\mathrm{fat}_{\gamma'}(\mathcal{F}) \le d$, then
$\overline{\mathrm{fat}}_\gamma(\mathcal{F}^*) \le \bigl(1 + \lfloor (b - a - (\gamma + \gamma'))
/ (\gamma - \gamma') \rfloor\bigr)(2^{d+1} - 1)$. -/
theorem supFatShatteringDim_dualClass_le {α : Type*} {ℱ : Set (α → ℝ)} {a b γ' γ : ℝ} {d : ℕ}
    (hγ' : 0 < γ') (hγ'γ : γ' < γ) (hwidth : 2 * γ ≤ b - a)
    (hbdd : ∀ f ∈ ℱ, ∀ x, f x ∈ Set.Icc a b) (hdim : fatShatteringDim γ' ℱ ≤ (d : ℕ∞)) :
    supFatShatteringDim γ (dualClass ℱ) ≤
      (((1 + Nat.floor ((b - a - (γ + γ')) / (γ - γ'))) * (2 ^ (d + 1) - 1) : ℕ) : ℕ∞) := by
  let γMid : ℝ := (γ + γ') / 2
  have hγ'Mid : γ' < γMid := by dsimp [γMid]; linarith
  have hMidγ : γMid < γ := by dsimp [γMid]; linarith
  have hWidthMid : 2 * γMid ≤ b - a := by dsimp [γMid]; linarith
  have hDimMid := fatShatteringDim_dualClass_le hγ' hγ'Mid hWidthMid hbdd hdim
  have hEqExpr : (b - a - 2 * γMid) / (2 * (γMid - γ')) = (b - a - (γ + γ')) / (γ - γ') := by
    dsimp [γMid]
    ring
  rw [hEqExpr] at hDimMid
  refine (supFatShatteringDim_le_iff.mpr fun T hT ↦ ?_).trans hDimMid
  rw [supFatShatters_iff_forall_lt] at hT
  exact le_fatShatteringDim_of_fatShatters (hT γMid hMidγ)

/-- Pairing formulation of the Kleer–Simon bound: for any bivariate pairing $K : \alpha \times
\beta \to [a, b]$ with $0 < \gamma' < \gamma$ and $2\gamma \le b - a$,
$\mathrm{fat}_{\gamma'}(\mathcal{P}_K) \le d$ implies
$\mathrm{fat}_\gamma(\mathcal{D}_K) \le \bigl(1 + \lfloor (b - a - 2\gamma) / (2(\gamma -
\gamma')) \rfloor\bigr)(2^{d+1} - 1)$. -/
theorem fatShatteringDim_pairingDualClass_le {α β : Type*} {K : α → β → ℝ} {a b γ' γ : ℝ}
    {d : ℕ} (hγ' : 0 < γ') (hγ'γ : γ' < γ) (hwidth : 2 * γ ≤ b - a)
    (hbdd : ∀ x y, K x y ∈ Set.Icc a b)
    (hdim : fatShatteringDim γ' (pairingPrimalClass K) ≤ (d : ℕ∞)) :
    fatShatteringDim γ (pairingDualClass K) ≤
      (((1 + Nat.floor ((b - a - 2 * γ) / (2 * (γ - γ')))) * (2 ^ (d + 1) - 1) : ℕ) : ℕ∞) := by
  classical
  have hPkbdd : ∀ f ∈ pairingPrimalClass K, ∀ x, f x ∈ Set.Icc a b := by
    rintro f ⟨y, rfl⟩ x
    exact hbdd x y
  have hDualBound := fatShatteringDim_dualClass_le hγ' hγ'γ hwidth hPkbdd hdim
  refine (fatShatteringDim_le_iff.mpr fun S hS ↦ ?_).trans hDualBound
  by_cases hSEmpty : S = ∅
  · subst hSEmpty
    simp
  let ψ : β → pairingPrimalClass K := fun y ↦ ⟨fun x ↦ K x y, y, rfl⟩
  have hInj : (S : Set β).InjOn ψ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    by_contra hNe
    rcases hS with ⟨r, hr⟩
    let s₁ : S := ⟨y₁, hy₁⟩
    let s₂ : S := ⟨y₂, hy₂⟩
    have hsNe : s₁ ≠ s₂ := fun h ↦ hNe (congrArg Subtype.val h)
    have hKEq : ∀ x, K x y₁ = K x y₂ := fun x ↦
      congrFun (congrArg Subtype.val hEq) x
    rcases le_total (r s₁) (r s₂) with hrle | hrle
    · let z : S → ℤˣ := fun s ↦ if s = s₁ then -1 else 1
      rcases hr z with ⟨g, ⟨x, rfl⟩, hgz⟩
      have h1 := hgz s₁
      have h2 := hgz s₂
      simp only [z, ↓reduceIte, hsNe.symm, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul] at h1 h2
      rw [hKEq x] at h1
      linarith
    · let z : S → ℤˣ := fun s ↦ if s = s₂ then -1 else 1
      rcases hr z with ⟨g, ⟨x, rfl⟩, hgz⟩
      have h1 := hgz s₁
      have h2 := hgz s₂
      simp only [z, ↓reduceIte, hsNe, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul] at h1 h2
      rw [hKEq x] at h1
      linarith
  rw [← Finset.card_image_of_injOn hInj]
  refine le_fatShatteringDim_of_fatShatters ?_
  let SImg : Finset (pairingPrimalClass K) := S.image ψ
  have hyPre : ∀ f : SImg, ∃ y : S, ψ y.val = f.val := by
    intro f
    rcases Finset.mem_image.mp f.property with ⟨y, hyS, hyf⟩
    exact ⟨⟨y, hyS⟩, hyf⟩
  let yOf : SImg → S := fun f ↦ (hyPre f).choose
  have hyOf : ∀ f : SImg, ψ (yOf f).val = f.val := fun f ↦ (hyPre f).choose_spec
  rcases hS with ⟨r, hr⟩
  refine ⟨fun f ↦ r (yOf f), ?_⟩
  intro zImg
  let z : S → ℤˣ := fun y ↦ zImg ⟨ψ y.val, Finset.mem_image_of_mem ψ y.property⟩
  rcases hr z with ⟨g, ⟨x, rfl⟩, hgz⟩
  refine ⟨evalFun (pairingPrimalClass K) x, ⟨x, rfl⟩, fun f ↦ ?_⟩
  have hSub : ⟨ψ (yOf f).val, Finset.mem_image_of_mem ψ (yOf f).property⟩ = f :=
    Subtype.ext (hyOf f)
  have hEval : evalFun (pairingPrimalClass K) x f.val = K x (yOf f).val := by
    rw [evalFun_def, ← hyOf f]
  rw [hEval]
  have hLine := hgz (yOf f)
  simpa only [z, hSub] using hLine

universe u in
/-- For uniformly $[a, b]$-bounded classes $\mathcal{F}$, finiteness of witness
$\gamma$-fat-shattering dimension at all positive scales is closed under dualization. -/
theorem fatShatteringDim_dualClass_lt_top_iff {α : Type u} {ℱ : Set (α → ℝ)} {a b : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ x, f x ∈ Set.Icc a b) :
    (∀ γ > 0, fatShatteringDim γ ℱ < ⊤) ↔ (∀ γ > 0, fatShatteringDim γ (dualClass ℱ) < ⊤) := by
  have hForward : ∀ {β : Type u} {𝒢 : Set (β → ℝ)},
      (∀ f ∈ 𝒢, ∀ x, f x ∈ Set.Icc a b) →
      (∀ γ > 0, fatShatteringDim γ 𝒢 < ⊤) →
      (∀ γ > 0, fatShatteringDim γ (dualClass 𝒢) < ⊤) := by
    intro β 𝒢 hGbdd hFin γ hγ
    rcases lt_or_ge (b - a) (2 * γ) with hwidth | hwidth
    · obtain ⟨_, _, hDual, _⟩ := fatShatteringDim_eq_zero_of_width_lt hwidth hGbdd
      rw [hDual]
      exact bot_lt_top
    · have hγhalf : 0 < γ / 2 := half_pos hγ
      have hHalfLt := hFin (γ / 2) hγhalf
      lift fatShatteringDim (γ / 2) 𝒢 to ℕ using hHalfLt.ne with d hd
      have hLe := fatShatteringDim_dualClass_le hγhalf (half_lt_self hγ) hwidth hGbdd hd.symm.le
      exact lt_of_le_of_lt hLe (WithTop.natCast_lt_top _)
  constructor
  · exact hForward hbdd
  · intro hDualFin γ hγ
    have hDualBdd : ∀ g ∈ dualClass ℱ, ∀ f : ℱ, g f ∈ Set.Icc a b := by
      rintro g ⟨x, rfl⟩ f
      exact hbdd f.val f.property x
    have hBidual := hForward hDualBdd hDualFin γ hγ
    rwa [fatShatteringDim_dualClass_dualClass_eq hγ ℱ] at hBidual

/-- For any function class $\mathcal{F}$, finiteness of
$\overline{\mathrm{fat}}_\gamma(\mathcal{F})$ at all positive scales is equivalent to finiteness of
$\mathrm{fat}_\gamma(\mathcal{F})$ at all positive scales. -/
theorem supFatShatteringDim_lt_top_iff_fatShatteringDim_lt_top {α : Type*} (ℱ : Set (α → ℝ)) :
    (∀ γ > 0, supFatShatteringDim γ ℱ < ⊤) ↔ (∀ γ > 0, fatShatteringDim γ ℱ < ⊤) := by
  constructor
  · intro hSup γ hγ
    exact lt_of_le_of_lt (fatShatteringDim_le_supFatShatteringDim γ ℱ) (hSup γ hγ)
  · intro hWit γ hγ
    have hHalf : fatShatteringDim (γ / 2) ℱ < ⊤ := hWit (γ / 2) (half_pos hγ)
    have hLe : supFatShatteringDim γ ℱ ≤ fatShatteringDim (γ / 2) ℱ := by
      refine supFatShatteringDim_le_iff.mpr fun S hS ↦ ?_
      rw [supFatShatters_iff_forall_lt] at hS
      exact le_fatShatteringDim_of_fatShatters (hS (γ / 2) (half_lt_self hγ))
    exact lt_of_le_of_lt hLe hHalf

/-- For uniformly $[a, b]$-bounded classes $\mathcal{F}$, finiteness of supremum
$\gamma$-fat-shattering dimension at all positive scales is closed under dualization. -/
theorem supFatShatteringDim_dualClass_lt_top_iff {α : Type*} {ℱ : Set (α → ℝ)} {a b : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ x, f x ∈ Set.Icc a b) :
    (∀ γ > 0, supFatShatteringDim γ ℱ < ⊤) ↔
      (∀ γ > 0, supFatShatteringDim γ (dualClass ℱ) < ⊤) := by
  rw [supFatShatteringDim_lt_top_iff_fatShatteringDim_lt_top,
    supFatShatteringDim_lt_top_iff_fatShatteringDim_lt_top]
  exact fatShatteringDim_dualClass_lt_top_iff hbdd

end KleerSimonDualization

/-! ### 3. Unbounded Counterexample Separating Primal and Dual Fat-Shattering -/

section UnboundedCounterexample

/-- Binary-bit separating function $f_n(x) = 4n + \beta(x, n)$ on $\mathbb{N}$, where $\beta(x, n)
\in \{-1, 1\}$ encodes the $n$-th binary digit of $x$. -/
@[expose] def sepDualCounterexampleFun (n x : ℕ) : ℝ :=
  4 * (n : ℝ) + if Nat.testBit x n then 1 else -1

/-- Definitional expansion of `sepDualCounterexampleFun`. -/
lemma sepDualCounterexampleFun_def (n x : ℕ) :
    sepDualCounterexampleFun n x = 4 * (n : ℝ) + if Nat.testBit x n then 1 else -1 := rfl

/-- Unbounded strictly ordered family $\mathcal{F}_{\mathrm{sep}} \coloneqq \{f_n : n \in
\mathbb{N}\} \subseteq \mathbb{R}^{\mathbb{N}}$. -/
@[expose] def sepDualCounterexampleClass : Set (ℕ → ℝ) :=
  Set.range sepDualCounterexampleFun

/-- Definitional expansion of `sepDualCounterexampleClass`. -/
lemma sepDualCounterexampleClass_def :
    sepDualCounterexampleClass = Set.range sepDualCounterexampleFun := rfl

/-- Functions in $\mathcal{F}_{\mathrm{sep}}$ are pointwise strictly ordered by index: $m < n
\implies f_m(x) < f_n(x)$ for all $x \in \mathbb{N}$. -/
theorem sepDualCounterexampleFun_strictMono_index {m n : ℕ} (hmn : m < n) (x : ℕ) :
    sepDualCounterexampleFun m x < sepDualCounterexampleFun n x := by
  have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  dsimp only [sepDualCounterexampleFun]
  split_ifs <;> push_cast at hm1 <;> linarith

/-- The unbounded family $\mathcal{F}_{\mathrm{sep}}$ has pseudo-dimension at most $1$. -/
theorem hasPseudoDimLe_sepDualCounterexampleClass :
    HasPseudoDimLe sepDualCounterexampleClass 1 := by
  rw [hasPseudoDimLe_iff]
  intro x y hShat
  rcases hShat (fun i ↦ i == (0 : Fin 2)) with ⟨f₁, ⟨m, rfl⟩, hf₁⟩
  rcases hShat (fun i ↦ i == (1 : Fin 2)) with ⟨f₂, ⟨n, rfl⟩, hf₂⟩
  have h0m : y 0 < sepDualCounterexampleFun m (x 0) := (hf₁ 0).mpr rfl
  have h1m : ¬ y 1 < sepDualCounterexampleFun m (x 1) := by
    have := (hf₁ 1).mp
    intro hlt
    have := this hlt
    contradiction
  have h0n : ¬ y 0 < sepDualCounterexampleFun n (x 0) := by
    have := (hf₂ 0).mp
    intro hlt
    have := this hlt
    contradiction
  have h1n : y 1 < sepDualCounterexampleFun n (x 1) := (hf₂ 1).mpr rfl
  have hnm : n < m := by
    by_contra hmle
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hmle) with rfl | hmn
    · exact h0n h0m
    · exact h0n (h0m.trans (sepDualCounterexampleFun_strictMono_index hmn (x 0)))
  have hmn : m < n := by
    by_contra hnle
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hnle) with rfl | hnm'
    · exact h1m h1n
    · exact h1m (h1n.trans (sepDualCounterexampleFun_strictMono_index hnm' (x 1)))
  omega

/-- For every $\gamma > 0$, $\mathrm{fat}_\gamma(\mathcal{F}_{\mathrm{sep}}) \le 1$. -/
theorem fatShatteringDim_sepDualCounterexampleClass_le_one {γ : ℝ} (hγ : 0 < γ) :
    fatShatteringDim γ sepDualCounterexampleClass ≤ 1 := by
  have hPdim : pseudoDim sepDualCounterexampleClass ≤ 1 :=
    pseudoDim_le_iff_hasPseudoDimLe.mpr hasPseudoDimLe_sepDualCounterexampleClass
  exact (fatShatteringDim_le_pseudoDim hγ).trans hPdim

/-- For every $\gamma > 0$, $\overline{\mathrm{fat}}_\gamma(\mathcal{F}_{\mathrm{sep}}) \le 1$. -/
theorem supFatShatteringDim_sepDualCounterexampleClass_le_one {γ : ℝ} (hγ : 0 < γ) :
    supFatShatteringDim γ sepDualCounterexampleClass ≤ 1 := by
  have hPdim : pseudoDim sepDualCounterexampleClass ≤ 1 :=
    pseudoDim_le_iff_hasPseudoDimLe.mpr hasPseudoDimLe_sepDualCounterexampleClass
  exact (supFatShatteringDim_le_pseudoDim hγ).trans hPdim

/-- Every finite subset $T \subseteq \mathcal{F}_{\mathrm{sep}}$ is witness-$1$-fat-shattered by
the dual class $(\mathcal{F}_{\mathrm{sep}})^*$. -/
theorem dualClass_sepDualCounterexampleClass_fatShatters (T : Finset sepDualCounterexampleClass) :
    FatShatters (dualClass sepDualCounterexampleClass) 1 T := by
  classical
  have hFunInj : Function.Injective sepDualCounterexampleFun := by
    intro m n hEq
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hmn | hnm
    · exact (sepDualCounterexampleFun_strictMono_index hmn 0).ne (congrFun hEq 0)
    · exact (sepDualCounterexampleFun_strictMono_index hnm 0).ne (congrFun hEq 0).symm
  let idxOf : sepDualCounterexampleClass → ℕ := fun f ↦ f.property.choose
  have hidxOf : ∀ f, sepDualCounterexampleFun (idxOf f) = f.val := fun f ↦ f.property.choose_spec
  have hIdxInj : Function.Injective idxOf := by
    intro f₁ f₂ hEq
    exact Subtype.ext ((hidxOf f₁).symm.trans (congrArg sepDualCounterexampleFun hEq |>.trans
      (hidxOf f₂)))
  refine ⟨fun f ↦ 4 * (idxOf f.val : ℝ), ?_⟩
  intro y
  let TPos : Finset T := Finset.univ.filter fun f ↦ y f = 1
  let SIdx : Finset ℕ := TPos.image fun f ↦ idxOf f.val
  let x : ℕ := ∑ k ∈ SIdx, 2 ^ k
  have hTestBitSum : ∀ (A : Finset ℕ) (m : ℕ),
      Nat.testBit (∑ k ∈ A, 2 ^ k) m = decide (m ∈ A) := by
    intro A m
    have hLowLt : ∑ k ∈ A.filter (· < m), 2 ^ k < 2 ^ m := by
      have hSub : A.filter (· < m) ⊆ Finset.range m := fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hk).right
      refine (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ ↦ Nat.zero_le _)).trans_lt ?_
      clear hSub A
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.pow_succ, mul_two]
        exact Nat.add_lt_add_right ih (2 ^ m)
    have hHighDvd : 2 ^ (m + 1) ∣ ∑ k ∈ A.filter (m < ·), 2 ^ k := by
      have hGeneral : ∀ B : Finset ℕ, (∀ k ∈ B, m < k) → 2 ^ (m + 1) ∣ ∑ k ∈ B, 2 ^ k := by
        intro B hB
        induction B using Finset.induction_on with
        | empty => simp
        | @insert k B hkNotMem ih =>
          rw [Finset.sum_insert hkNotMem]
          exact Nat.dvd_add (Nat.pow_dvd_pow 2 (hB k (Finset.mem_insert_self _ _)))
            (ih fun j hj ↦ hB j (Finset.mem_insert_of_mem hj))
      exact hGeneral _ fun k hk ↦ (Finset.mem_filter.mp hk).right
    rcases hHighDvd with ⟨Q, hQ⟩
    let bLow : ℕ := ∑ k ∈ A.filter (· < m), 2 ^ k
    let cBit : ℕ := if m ∈ A then 1 else 0
    have hSplit : ∑ k ∈ A, 2 ^ k = 2 ^ m * (cBit + 2 * Q) + bLow := by
      have hPart : A = (A.filter (· ≤ m)) ∪ (A.filter (m < ·)) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hk ↦ (le_or_gt k m).imp (fun h ↦ ⟨hk, h⟩) (fun h ↦ ⟨hk, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      have hPartDisj : Disjoint (A.filter (· ≤ m)) (A.filter (m < ·)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        exact Nat.not_lt_of_ge (Finset.mem_filter.mp hk1).right (Finset.mem_filter.mp hk2).right
      have hPart2 : A.filter (· ≤ m) = (A.filter (· < m)) ∪ (A.filter (· = m)) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun ⟨hk, hle⟩ ↦ (lt_or_eq_of_le hle).imp (fun h ↦ ⟨hk, h⟩) (fun h ↦ ⟨hk, h⟩),
          fun h ↦ h.elim (fun ⟨hk, hlt⟩ ↦ ⟨hk, hlt.le⟩) (fun ⟨hk, heq⟩ ↦ ⟨hk, heq.le⟩)⟩
      have hPart2Disj : Disjoint (A.filter (· < m)) (A.filter (· = m)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        exact (Nat.ne_of_lt (Finset.mem_filter.mp hk1).right) (Finset.mem_filter.mp hk2).right
      have hMid : ∑ k ∈ A.filter (· = m), 2 ^ k = 2 ^ m * cBit := by
        by_cases hm : m ∈ A
        · have hEq : A.filter (· = m) = {m} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ h.right, fun h ↦ ⟨h ▸ hm, h⟩⟩
          rw [hEq, Finset.sum_singleton]
          simp [cBit, hm]
        · have hEq : A.filter (· = m) = ∅ := by
            ext k
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hk hkm
            exact hm (hkm ▸ hk)
          rw [hEq, Finset.sum_empty]
          simp [cBit, hm]
      conv_lhs => rw [hPart, Finset.sum_union hPartDisj, hPart2, Finset.sum_union hPart2Disj]
      rw [hQ, hMid, Nat.pow_succ]
      dsimp only [bLow]
      ring
    rw [hSplit, Nat.testBit_two_pow_mul_add _ hLowLt]
    simp only [lt_irrefl m, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
    by_cases hm : m ∈ A <;> simp [cBit, hm, Nat.add_mul_mod_self_left]
  refine ⟨evalFun sepDualCounterexampleClass x, ⟨x, rfl⟩, fun f ↦ ?_⟩
  have hmMem : idxOf f.val ∈ SIdx ↔ y f = 1 := by
    simp only [SIdx, TPos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, hgy, hgEq⟩
      have : g = f := Subtype.ext (hIdxInj hgEq)
      exact this ▸ hgy
    · intro hfy
      exact ⟨f, hfy, rfl⟩
  have hEval : evalFun sepDualCounterexampleClass x f.val =
      sepDualCounterexampleFun (idxOf f.val) x := by
    rw [evalFun_def, hidxOf f.val]
  rw [hEval, sepDualCounterexampleFun_def, hTestBitSum SIdx (idxOf f.val)]
  rcases Int.units_eq_one_or (y f) with hy | hy
  · have hm : idxOf f.val ∈ SIdx := hmMem.mpr hy
    simp [hy, hm]
  · have hm : idxOf f.val ∉ SIdx := fun h ↦ by
      have := hmMem.mp h
      rw [hy] at this
      exact absurd this (by decide)
    simp [hy, hm]

/-- The dual class $(\mathcal{F}_{\mathrm{sep}})^*$ has infinite $1$-fat-shattering dimension:
$\mathrm{fat}_1((\mathcal{F}_{\mathrm{sep}})^*) = \infty$. -/
theorem fatShatteringDim_dualClass_sepDualCounterexampleClass :
    fatShatteringDim 1 (dualClass sepDualCounterexampleClass) = ⊤ := by
  classical
  by_contra hNeTop
  lift fatShatteringDim 1 (dualClass sepDualCounterexampleClass) to ℕ using hNeTop with d hd
  let mkFun : ℕ → sepDualCounterexampleClass := fun n ↦ ⟨sepDualCounterexampleFun n, n, rfl⟩
  have hMkInj : Function.Injective mkFun := by
    intro m n hEq
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hmn | hnm
    · exact (sepDualCounterexampleFun_strictMono_index hmn 0).ne
        (congrFun (congrArg Subtype.val hEq) 0)
    · exact (sepDualCounterexampleFun_strictMono_index hnm 0).ne
        (congrFun (congrArg Subtype.val hEq) 0).symm
  let T : Finset sepDualCounterexampleClass := (Finset.range (d + 1)).image mkFun
  have hLe := le_fatShatteringDim_of_fatShatters
    (dualClass_sepDualCounterexampleClass_fatShatters T)
  rw [Finset.card_image_of_injective _ hMkInj, Finset.card_range, ← hd, Nat.cast_le] at hLe
  omega

example :
    ∃ (ℱ : Set (ℕ → ℝ)),
      (∃ f ∈ ℱ, ∃ g ∈ ℱ, f ≠ g) ∧
      (∀ f ∈ ℱ, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ γ > 0, fatShatteringDim γ ℱ < ⊤) ∧
      (∀ γ > 0, fatShatteringDim γ (dualClass ℱ) < ⊤) := by
  let ℱ : Set (ℕ → ℝ) := {fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)}
  have hNe : ∃ f ∈ ℱ, ∃ g ∈ ℱ, f ≠ g :=
    ⟨fun _ ↦ 0, Or.inl rfl, fun _ ↦ 1, Or.inr rfl, fun h ↦ by
      have := congrFun h 0; norm_num at this⟩
  have hBdd : ∀ f ∈ ℱ, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro f (rfl | rfl) _ <;> simp
  have hFin : ∀ γ > 0, fatShatteringDim γ ℱ < ⊤ := fun γ hγ ↦ by
    have hLe : fatShatteringDim γ ℱ ≤ (1 : ℕ∞) := by
      refine fatShatteringDim_le_iff.mpr fun S hS ↦ ?_
      by_contra hGt
      have hCard2 : 2 ≤ S.card := by
        rw [← Nat.cast_one, Nat.cast_le] at hGt; omega
      rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨x₁, hx₁, x₂, hx₂, hne⟩
      rcases hS with ⟨r, hr⟩
      have hAux : ∀ a b : S, a ≠ b → r a ≤ r b → False := fun a b hab hrle ↦ by
        rcases hr (fun s ↦ if s = a then -1 else 1) with ⟨f, hf, hfy⟩
        have h1 := hfy a; have h2 := hfy b
        simp only [↓reduceIte, hab.symm, Units.val_neg, Units.val_one, Int.cast_neg,
          Int.cast_one, neg_mul, one_mul] at h1 h2
        rcases hf with rfl | rfl <;> linarith
      have hsNe : (⟨x₁, hx₁⟩ : S) ≠ ⟨x₂, hx₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
      rcases le_total (r ⟨x₁, hx₁⟩) (r ⟨x₂, hx₂⟩) with hrle | hrle
      · exact hAux ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hsNe hrle
      · exact hAux ⟨x₂, hx₂⟩ ⟨x₁, hx₁⟩ hsNe.symm hrle
    exact lt_of_le_of_lt hLe (WithTop.natCast_lt_top 1)
  exact ⟨ℱ, hNe, hBdd, hFin, (fatShatteringDim_dualClass_lt_top_iff hBdd).mp hFin⟩

end UnboundedCounterexample

end PaperLib.ProbabilityTheory
