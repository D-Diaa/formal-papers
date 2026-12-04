/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.LambdaD.Substitution
public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Logic.Relation

import Mathlib.Data.Nat.Notation

/-!
# $\beta\delta$-Reduction, Conversion, and Church–Rosser Theorem in $\lambda D$

This module formalizes one-step $\beta$-reduction (`BetaStep`), one-step $\delta$-expansion
(`DeltaStep`), combined $\beta\delta$-reduction (`BetaDeltaStep`), $\beta\delta$-conversion modulo
$\alpha$-equivalence (`BetaDeltaConv`), and parallel $\beta$-reduction (`ParRed`) with Takahashi's
complete development (`completeDev`), the Church–Rosser theorem for $\beta$-conversion modulo
$\alpha$-equivalence, and syntactic consistency ($* \ne_{\beta} \square$) in $\lambda D$. All
declarations live in `namespace PaperLib.LambdaD` and are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.LambdaD.BetaStep`, `PaperLib.LambdaD.DeltaStep`,
  `PaperLib.LambdaD.BetaDeltaStep`, `PaperLib.LambdaD.BetaDeltaConv`:
  single-step $\beta$- and $\delta$-reduction and $\beta\delta$-conversion modulo
  $\alpha$-equivalence.
- `PaperLib.LambdaD.ParRed`, `PaperLib.LambdaD.completeDev`,
  `PaperLib.LambdaD.ParRed.isSemiConfluent`, `PaperLib.LambdaD.betaAlpha_isConfluent`,
  `PaperLib.LambdaD.betaAlpha_isChurchRosser`, `PaperLib.LambdaD.not_betaDeltaConv_nil_star_box`:
  parallel $\beta$-reduction, Takahashi complete development, Church–Rosser for $\beta$-conversion
  modulo $\alpha$-equivalence, and syntactic consistency ($* \ne_{\beta} \square$).

## References

* Rob Nederpelt and Herman Geuvers, *Type Theory and Formal Proof: An Introduction*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139567725, ISBN 978-1-107-03650-5,
  Zbl 1317.03001.
* Henk P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, rev. ed.,
  Studies in Logic and the Foundations of Mathematics 103, North-Holland Publishing Co.,
  Amsterdam, 1984, ISBN 0-444-87508-5, Zbl 0551.03007.
* Masako Takahashi, *Parallel reductions in $\lambda$-calculus*, Information and Computation,
  1995, doi:10.1006/inco.1995.1057, Zbl 0827.68060.
-/

public section

namespace PaperLib.LambdaD

section ReductionAndConversion

/-- One-step $\beta$-reduction $M \to_\beta N$ on $\lambda D$ expressions, reducing a redex
$(\lambda x : A.\, M)\,N$ to $M[x := N]$ inside arbitrary syntactic contexts. -/
inductive BetaStep : Expr → Expr → Prop
  | beta {x : ℕ} {A M N : Expr} : BetaStep (.app (.lam x A M) N) (subst x N M)
  | appLeft {M₁ M₂ N : Expr} : BetaStep M₁ M₂ → BetaStep (.app M₁ N) (.app M₂ N)
  | appRight {M N₁ N₂ : Expr} : BetaStep N₁ N₂ → BetaStep (.app M N₁) (.app M N₂)
  | lamDom {x : ℕ} {A₁ A₂ B : Expr} : BetaStep A₁ A₂ → BetaStep (.lam x A₁ B) (.lam x A₂ B)
  | lamBody {x : ℕ} {A B₁ B₂ : Expr} : BetaStep B₁ B₂ → BetaStep (.lam x A B₁) (.lam x A B₂)
  | piDom {x : ℕ} {A₁ A₂ B : Expr} : BetaStep A₁ A₂ → BetaStep (.pi x A₁ B) (.pi x A₂ B)
  | piBody {x : ℕ} {A B₁ B₂ : Expr} : BetaStep B₁ B₂ → BetaStep (.pi x A B₁) (.pi x A B₂)
  | constApp {c : ℕ} {pre post : List Expr} {a₁ a₂ : Expr} :
      BetaStep a₁ a₂ → BetaStep (.constApp c (pre ++ a₁ :: post)) (.constApp c (pre ++ a₂ :: post))

/-- Positive non-vacuity witness for `PaperLib.LambdaD.BetaStep`. -/
lemma exists_betaStep : ∃ M N : Expr, BetaStep M N :=
  ⟨.app (.lam 0 .star (.var 0)) .box, subst 0 .box (.var 0), .beta⟩

/-- Negative non-tautology witness: `*` admits no one-step $\beta$-reduction. -/
lemma exists_not_betaStep : ∃ M : Expr, ∀ N : Expr, ¬ BetaStep M N :=
  ⟨.star, fun _ h ↦ by cases h⟩

/-- One-step $\delta$-expansion $M \to_\delta N$ relative to an environment $\Delta$, unfolding
a descriptive constant application $c(A_1, \dots, A_n)$ to its simultaneously instantiated
definiens inside arbitrary syntactic contexts. -/
inductive DeltaStep (Δ : List Def) : Expr → Expr → Prop
  | delta {d : DescriptiveDef} {args : List Expr} :
      Def.descriptive d ∈ Δ →
      d.params.length = args.length →
      DeltaStep Δ (.constApp d.const args) (substEnv ((d.params.map Decl.var).zip args) d.definiens)
  | appLeft {M₁ M₂ N : Expr} : DeltaStep Δ M₁ M₂ → DeltaStep Δ (.app M₁ N) (.app M₂ N)
  | appRight {M N₁ N₂ : Expr} : DeltaStep Δ N₁ N₂ → DeltaStep Δ (.app M N₁) (.app M N₂)
  | lamDom {x : ℕ} {A₁ A₂ B : Expr} : DeltaStep Δ A₁ A₂ → DeltaStep Δ (.lam x A₁ B) (.lam x A₂ B)
  | lamBody {x : ℕ} {A B₁ B₂ : Expr} : DeltaStep Δ B₁ B₂ → DeltaStep Δ (.lam x A B₁) (.lam x A B₂)
  | piDom {x : ℕ} {A₁ A₂ B : Expr} : DeltaStep Δ A₁ A₂ → DeltaStep Δ (.pi x A₁ B) (.pi x A₂ B)
  | piBody {x : ℕ} {A B₁ B₂ : Expr} : DeltaStep Δ B₁ B₂ → DeltaStep Δ (.pi x A B₁) (.pi x A B₂)
  | constApp {c : ℕ} {pre post : List Expr} {a₁ a₂ : Expr} :
      DeltaStep Δ a₁ a₂ →
      DeltaStep Δ (.constApp c (pre ++ a₁ :: post)) (.constApp c (pre ++ a₂ :: post))

/-- Monotonicity of `DeltaStep` under environment inclusion. -/
theorem DeltaStep.mono {Δ₁ Δ₂ : List Def} (hsub : ∀ d ∈ Δ₁, d ∈ Δ₂) {M N : Expr}
    (h : DeltaStep Δ₁ M N) : DeltaStep Δ₂ M N := by
  induction h with
  | delta hmem hlen => exact .delta (hsub _ hmem) hlen
  | appLeft _ ih => exact .appLeft ih
  | appRight _ ih => exact .appRight ih
  | lamDom _ ih => exact .lamDom ih
  | lamBody _ ih => exact .lamBody ih
  | piDom _ ih => exact .piDom ih
  | piBody _ ih => exact .piBody ih
  | constApp _ ih => exact .constApp ih

/-- In an empty environment, no expression takes a `DeltaStep`. -/
lemma not_deltaStep_nil (M N : Expr) : ¬ DeltaStep [] M N := by
  intro h
  induction h with
  | delta hmem _ => cases hmem
  | appLeft _ ih | appRight _ ih | lamDom _ ih | lamBody _ ih
  | piDom _ ih | piBody _ ih | constApp _ ih => exact ih

/-- Positive non-vacuity witness for `PaperLib.LambdaD.DeltaStep`. -/
lemma exists_deltaStep : ∃ (Δ : List Def) (M N : Expr), DeltaStep Δ M N := by
  refine ⟨[.descriptive ⟨[], 0, .star, .box⟩], .constApp 0 [], .star, ?_⟩
  simpa using DeltaStep.delta (Δ := [.descriptive ⟨[], 0, .star, .box⟩])
    (d := ⟨[], 0, .star, .box⟩) (args := []) (by simp) rfl

/-- Combined one-step $\beta\delta$-reduction $M \to_{\beta\delta} N$ relative to $\Delta$. -/
@[expose]
def BetaDeltaStep (Δ : List Def) (M N : Expr) : Prop :=
  BetaStep M N ∨ DeltaStep Δ M N

/-- Definitional unfolding of `PaperLib.LambdaD.BetaDeltaStep`. -/
lemma betaDeltaStep_def (Δ : List Def) (M N : Expr) :
    BetaDeltaStep Δ M N = (BetaStep M N ∨ DeltaStep Δ M N) := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.BetaDeltaStep`. -/
@[simp, grind =]
lemma betaDeltaStep_iff {Δ : List Def} {M N : Expr} :
    BetaDeltaStep Δ M N ↔ BetaStep M N ∨ DeltaStep Δ M N := Iff.rfl

/-- Monotonicity of `BetaDeltaStep` under environment inclusion. -/
theorem BetaDeltaStep.mono {Δ₁ Δ₂ : List Def} (hsub : ∀ d ∈ Δ₁, d ∈ Δ₂) {M N : Expr}
    (h : BetaDeltaStep Δ₁ M N) : BetaDeltaStep Δ₂ M N :=
  h.elim Or.inl fun hd ↦ Or.inr (hd.mono hsub)

/-- Definitional $\beta\delta$-conversion $M =_{\beta\delta} N$ relative to an environment
$\Delta$, generated as the equivalence closure of $\beta$-reduction, $\delta$-expansion, and
$\alpha$-equivalence. -/
@[expose]
def BetaDeltaConv (Δ : List Def) (M N : Expr) : Prop :=
  Relation.EqvGen (fun A B ↦ BetaStep A B ∨ DeltaStep Δ A B ∨ AlphaEq A B) M N

/-- Definitional unfolding of `PaperLib.LambdaD.BetaDeltaConv`. -/
lemma betaDeltaConv_def (Δ : List Def) (M N : Expr) :
    BetaDeltaConv Δ M N =
      Relation.EqvGen (fun A B ↦ BetaStep A B ∨ DeltaStep Δ A B ∨ AlphaEq A B) M N := rfl

namespace BetaDeltaConv

/-- $\beta\delta$-conversion is reflexive. -/
@[refl]
theorem refl (Δ : List Def) (M : Expr) : BetaDeltaConv Δ M M :=
  Relation.EqvGen.refl M

/-- $\beta\delta$-conversion is symmetric. -/
@[symm]
theorem symm {Δ : List Def} {M N : Expr} (h : BetaDeltaConv Δ M N) : BetaDeltaConv Δ N M :=
  Relation.EqvGen.symm M N h

/-- $\beta\delta$-conversion is transitive. -/
@[trans]
theorem trans {Δ : List Def} {M N P : Expr} (h₁ : BetaDeltaConv Δ M N)
    (h₂ : BetaDeltaConv Δ N P) : BetaDeltaConv Δ M P :=
  Relation.EqvGen.trans M N P h₁ h₂

/-- $\beta\delta$-conversion is an equivalence relation on `Expr`. -/
theorem equivalence (Δ : List Def) : Equivalence (BetaDeltaConv Δ) :=
  ⟨refl Δ, symm, trans⟩

/-- Every $\beta$-step witnesses $\beta\delta$-conversion. -/
theorem of_betaStep {Δ : List Def} {M N : Expr} (h : BetaStep M N) : BetaDeltaConv Δ M N :=
  Relation.EqvGen.rel M N (Or.inl h)

/-- Every $\delta$-step witnesses $\beta\delta$-conversion. -/
theorem of_deltaStep {Δ : List Def} {M N : Expr} (h : DeltaStep Δ M N) : BetaDeltaConv Δ M N :=
  Relation.EqvGen.rel M N (Or.inr (Or.inl h))

/-- Every combined $\beta\delta$-step witnesses $\beta\delta$-conversion. -/
theorem of_betaDeltaStep {Δ : List Def} {M N : Expr} (h : BetaDeltaStep Δ M N) :
    BetaDeltaConv Δ M N :=
  h.elim of_betaStep of_deltaStep

/-- Every $\alpha$-equivalence witnesses $\beta\delta$-conversion. -/
theorem of_alphaEq {Δ : List Def} {M N : Expr} (h : AlphaEq M N) : BetaDeltaConv Δ M N :=
  Relation.EqvGen.rel M N (Or.inr (Or.inr h))

/-- Monotonicity of $\beta\delta$-conversion under environment inclusion. -/
theorem mono {Δ₁ Δ₂ : List Def} (hsub : ∀ d ∈ Δ₁, d ∈ Δ₂) {M N : Expr}
    (h : BetaDeltaConv Δ₁ M N) : BetaDeltaConv Δ₂ M N := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact of_betaStep hb
    · exact of_deltaStep (hd.mono hsub)
    · exact of_alphaEq ha
  | refl _ => exact refl _ _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

private lemma alphaEq_constApp_replace {c : ℕ} {pre post : List Expr} {a₁ a₂ : Expr}
    (h : AlphaEq a₁ a₂) :
    AlphaEq (.constApp c (pre ++ a₁ :: post)) (.constApp c (pre ++ a₂ :: post)) := by
  refine .constApp (by simp) fun i h₁ h₂ ↦ ?_
  by_cases hlt : i < pre.length
  · simp [List.getElem_append_left hlt, AlphaEq.refl]
  · by_cases heq : i = pre.length
    · subst heq; simp [h]
    · have hgt : pre.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      simp only [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      obtain ⟨k, hk⟩ : ∃ k, i - pre.length = k + 1 :=
        ⟨i - pre.length - 1, by omega⟩
      simp only [hk, List.getElem_cons_succ]
      exact AlphaEq.refl _

/-- Left congruence of $\beta\delta$-conversion for application. -/
theorem appLeft {Δ : List Def} {M₁ M₂ N : Expr} (h : BetaDeltaConv Δ M₁ M₂) :
    BetaDeltaConv Δ (.app M₁ N) (.app M₂ N) := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact of_betaStep (.appLeft hb)
    · exact of_deltaStep (.appLeft hd)
    · exact of_alphaEq (.app ha (.refl N))
  | refl _ => exact refl _ _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Right congruence of $\beta\delta$-conversion for application. -/
theorem appRight {Δ : List Def} {M N₁ N₂ : Expr} (h : BetaDeltaConv Δ N₁ N₂) :
    BetaDeltaConv Δ (.app M N₁) (.app M N₂) := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact of_betaStep (.appRight hb)
    · exact of_deltaStep (.appRight hd)
    · exact of_alphaEq (.app (.refl M) ha)
  | refl _ => exact refl _ _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Full congruence of $\beta\delta$-conversion for application. -/
theorem app {Δ : List Def} {M₁ M₂ N₁ N₂ : Expr}
    (hM : BetaDeltaConv Δ M₁ M₂) (hN : BetaDeltaConv Δ N₁ N₂) :
    BetaDeltaConv Δ (.app M₁ N₁) (.app M₂ N₂) :=
  trans (appLeft hM) (appRight hN)

/-- Domain congruence of $\beta\delta$-conversion for $\lambda$-abstraction. -/
theorem lamDom {Δ : List Def} {x : ℕ} {A₁ A₂ B : Expr} (h : BetaDeltaConv Δ A₁ A₂) :
    BetaDeltaConv Δ (.lam x A₁ B) (.lam x A₂ B) := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact of_betaStep (.lamDom hb)
    · exact of_deltaStep (.lamDom hd)
    · exact of_alphaEq (.lam [] ha fun z _ ↦ .refl _)
  | refl _ => exact refl _ _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Body congruence of $\beta\delta$-conversion for $\lambda$-abstraction. -/
theorem lamBody {Δ : List Def} {x : ℕ} {A B₁ B₂ : Expr} (h : BetaDeltaConv Δ B₁ B₂) :
    BetaDeltaConv Δ (.lam x A B₁) (.lam x A B₂) := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact of_betaStep (.lamBody hb)
    · exact of_deltaStep (.lamBody hd)
    · exact of_alphaEq (.lam [] (.refl A) fun z _ ↦ AlphaEq.swapVar_congr x z ha)
  | refl _ => exact refl _ _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Full congruence of $\beta\delta$-conversion for $\lambda$-abstraction. -/
theorem lam {Δ : List Def} {x : ℕ} {A₁ A₂ B₁ B₂ : Expr}
    (hA : BetaDeltaConv Δ A₁ A₂) (hB : BetaDeltaConv Δ B₁ B₂) :
    BetaDeltaConv Δ (.lam x A₁ B₁) (.lam x A₂ B₂) :=
  trans (lamDom hA) (lamBody hB)

/-- Domain congruence of $\beta\delta$-conversion for $\Pi$-types. -/
theorem piDom {Δ : List Def} {x : ℕ} {A₁ A₂ B : Expr} (h : BetaDeltaConv Δ A₁ A₂) :
    BetaDeltaConv Δ (.pi x A₁ B) (.pi x A₂ B) := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact of_betaStep (.piDom hb)
    · exact of_deltaStep (.piDom hd)
    · exact of_alphaEq (.pi [] ha fun z _ ↦ .refl _)
  | refl _ => exact refl _ _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Body congruence of $\beta\delta$-conversion for $\Pi$-types. -/
theorem piBody {Δ : List Def} {x : ℕ} {A B₁ B₂ : Expr} (h : BetaDeltaConv Δ B₁ B₂) :
    BetaDeltaConv Δ (.pi x A B₁) (.pi x A B₂) := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact of_betaStep (.piBody hb)
    · exact of_deltaStep (.piBody hd)
    · exact of_alphaEq (.pi [] (.refl A) fun z _ ↦ AlphaEq.swapVar_congr x z ha)
  | refl _ => exact refl _ _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Full congruence of $\beta\delta$-conversion for $\Pi$-types. -/
theorem pi {Δ : List Def} {x : ℕ} {A₁ A₂ B₁ B₂ : Expr}
    (hA : BetaDeltaConv Δ A₁ A₂) (hB : BetaDeltaConv Δ B₁ B₂) :
    BetaDeltaConv Δ (.pi x A₁ B₁) (.pi x A₂ B₂) :=
  trans (piDom hA) (piBody hB)

/-- Single-argument congruence of $\beta\delta$-conversion for parameterized constants. -/
theorem constApp_elem {Δ : List Def} {c : ℕ} (pre post : List Expr) {a₁ a₂ : Expr}
    (h : BetaDeltaConv Δ a₁ a₂) :
    BetaDeltaConv Δ (.constApp c (pre ++ a₁ :: post)) (.constApp c (pre ++ a₂ :: post)) := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact of_betaStep (.constApp hb)
    · exact of_deltaStep (.constApp hd)
    · exact of_alphaEq (alphaEq_constApp_replace ha)
  | refl _ => exact refl _ _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

private lemma constApp_append_congr {Δ : List Def} {c : ℕ}
    (args₁ : List Expr) : ∀ (pre args₂ : List Expr), args₁.length = args₂.length →
    (∀ (i : ℕ) (h₁ : i < args₁.length) (h₂ : i < args₂.length),
      BetaDeltaConv Δ (args₁[i]'h₁) (args₂[i]'h₂)) →
    BetaDeltaConv Δ (.constApp c (pre ++ args₁)) (.constApp c (pre ++ args₂)) := by
  induction args₁ with
  | nil =>
    intro pre args₂ hlen _
    cases args₂ with
    | nil => exact refl _ _
    | cons _ _ => simp at hlen
  | cons a₁ as₁ ih =>
    intro pre args₂ hlen hargs
    cases args₂ with
    | nil => simp at hlen
    | cons a₂ as₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h0 : BetaDeltaConv Δ a₁ a₂ := hargs 0 (by simp) (by simp)
      have hstep1 : BetaDeltaConv Δ (.constApp c (pre ++ a₁ :: as₁))
          (.constApp c (pre ++ a₂ :: as₁)) := constApp_elem pre as₁ h0
      have hstep2 : BetaDeltaConv Δ (.constApp c ((pre ++ [a₂]) ++ as₁))
          (.constApp c ((pre ++ [a₂]) ++ as₂)) :=
        ih (pre ++ [a₂]) as₂ hlen fun i h₁ h₂ ↦ hargs (i + 1) (by simp; omega) (by simp; omega)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hstep2
      exact trans hstep1 hstep2

/-- Full pointwise congruence of $\beta\delta$-conversion for parameterized constants. -/
theorem constApp {Δ : List Def} {c : ℕ} {args₁ args₂ : List Expr}
    (hlen : args₁.length = args₂.length)
    (hargs : ∀ (i : ℕ) (h₁ : i < args₁.length) (h₂ : i < args₂.length),
      BetaDeltaConv Δ (args₁[i]'h₁) (args₂[i]'h₂)) :
    BetaDeltaConv Δ (.constApp c args₁) (.constApp c args₂) := by
  simpa using constApp_append_congr args₁ [] args₂ hlen hargs

end BetaDeltaConv

end ReductionAndConversion

section ChurchRosserBeta

private lemma foldr_max_le' (L : List ℕ) : ∀ x ∈ L, x ≤ L.foldr max 0 := by
  induction L with
  | nil => intro _ hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih x hmem) (Nat.le_max_right _ _)

private lemma exists_fresh_var (L : List ℕ) : ∃ z : ℕ, z ∉ L :=
  ⟨L.foldr max 0 + 1, fun hmem ↦ by have := foldr_max_le' L _ hmem; omega⟩

/-- Parallel $\beta$-reduction modulo cofinite $\alpha$-equivalence on $\lambda D$ expressions. -/
inductive ParRed : Expr → Expr → Prop
  | var (x : ℕ) : ParRed (.var x) (.var x)
  | const (c : ℕ) : ParRed (.const c) (.const c)
  | star : ParRed .star .star
  | box : ParRed .box .box
  | app {M₁ M₂ N₁ N₂ : Expr} : ParRed M₁ M₂ → ParRed N₁ N₂ → ParRed (.app M₁ N₁) (.app M₂ N₂)
  | lam {x₁ x₂ : ℕ} {A₁ A₂ B₁ B₂ : Expr} (L : List ℕ) :
      ParRed A₁ A₂ →
      (∀ z, z ∉ L → ParRed (swapVar x₁ z B₁) (swapVar x₂ z B₂)) →
      ParRed (.lam x₁ A₁ B₁) (.lam x₂ A₂ B₂)
  | pi {x₁ x₂ : ℕ} {A₁ A₂ B₁ B₂ : Expr} (L : List ℕ) :
      ParRed A₁ A₂ →
      (∀ z, z ∉ L → ParRed (swapVar x₁ z B₁) (swapVar x₂ z B₂)) →
      ParRed (.pi x₁ A₁ B₁) (.pi x₂ A₂ B₂)
  | constApp {c : ℕ} {args₁ args₂ : List Expr} :
      args₁.length = args₂.length →
      (∀ (i : ℕ) (h₁ : i < args₁.length) (h₂ : i < args₂.length),
        ParRed (args₁[i]'h₁) (args₂[i]'h₂)) →
      ParRed (.constApp c args₁) (.constApp c args₂)
  | beta {x₁ x₂ : ℕ} {A₁ M₁ M₂ N₁ N₂ R : Expr} (L : List ℕ) :
      (∀ z, z ∉ L → ParRed (swapVar x₁ z M₁) (swapVar x₂ z M₂)) →
      ParRed N₁ N₂ →
      AlphaEq (subst x₂ N₂ M₂) R →
      ParRed (.app (.lam x₁ A₁ M₁) N₁) R

private theorem parRed_perm_aux (n : ℕ) :
    ∀ M N : Expr, M.size ≤ n → ParRed M N → ∀ π : Equiv.Perm ℕ, ParRed (M.perm π) (N.perm π) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h π
    cases h with
    | var x => simp only [Expr.perm_var]; exact .var (π x)
    | const c => simp only [Expr.perm_const]; exact .const c
    | star => simp only [Expr.perm_star]; exact .star
    | box => simp only [Expr.perm_box]; exact .box
    | app hM hN =>
      simp only [Expr.size_app] at hsz
      simp only [Expr.perm_app]
      exact .app (ih _ (by omega) _ _ (Nat.le_refl _) hM π)
        (ih _ (by omega) _ _ (Nat.le_refl _) hN π)
    | @lam x₁ x₂ A₁ A₂ B₁ B₂ L hA hB =>
      simp only [Expr.size_lam] at hsz
      simp only [Expr.perm_lam]
      refine .lam (L.map π) (ih _ (by omega) _ _ (Nat.le_refl _) hA π) fun z hz ↦ ?_
      have hz' : π⁻¹ z ∉ L := fun hm ↦ hz (List.mem_map.mpr ⟨π⁻¹ z, hm, by simp⟩)
      have hst := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB (π⁻¹ z) hz') π
      have hL : swapVar (π x₁) z (B₁.perm π) = (swapVar x₁ (π⁻¹ z) B₁).perm π := by
        simpa using swapVar_perm π x₁ (π⁻¹ z) B₁
      have hR : swapVar (π x₂) z (B₂.perm π) = (swapVar x₂ (π⁻¹ z) B₂).perm π := by
        simpa using swapVar_perm π x₂ (π⁻¹ z) B₂
      rwa [hL, hR]
    | @pi x₁ x₂ A₁ A₂ B₁ B₂ L hA hB =>
      simp only [Expr.size_pi] at hsz
      simp only [Expr.perm_pi]
      refine .pi (L.map π) (ih _ (by omega) _ _ (Nat.le_refl _) hA π) fun z hz ↦ ?_
      have hz' : π⁻¹ z ∉ L := fun hm ↦ hz (List.mem_map.mpr ⟨π⁻¹ z, hm, by simp⟩)
      have hst := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB (π⁻¹ z) hz') π
      have hL : swapVar (π x₁) z (B₁.perm π) = (swapVar x₁ (π⁻¹ z) B₁).perm π := by
        simpa using swapVar_perm π x₁ (π⁻¹ z) B₁
      have hR : swapVar (π x₂) z (B₂.perm π) = (swapVar x₂ (π⁻¹ z) B₂).perm π := by
        simpa using swapVar_perm π x₂ (π⁻¹ z) B₂
      rwa [hL, hR]
    | @constApp c args₁ args₂ hlen hargs =>
      simp only [Expr.perm_constApp]
      refine .constApp (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map]
      have ha_mem : args₁[i]'(by simpa using hi₁) ∈ args₁ := List.getElem_mem _
      have hlt : (args₁[i]'(by simpa using hi₁)).size < n :=
        lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha_mem) hsz
      exact ih _ hlt _ _ (Nat.le_refl _) (hargs i (by simpa using hi₁) (by simpa using hi₂)) π
    | @beta x₁ x₂ A₁ M₁ M₂ N₁ N₂ R L hM hN hR =>
      simp only [Expr.size_app, Expr.size_lam] at hsz
      simp only [Expr.perm_app, Expr.perm_lam]
      refine .beta (L.map π) (fun z hz ↦ ?_) (ih _ (by omega) _ _ (Nat.le_refl _) hN π)
        (AlphaEq.trans (alphaEq_perm_subst π x₂ N₂ M₂).symm (AlphaEq.perm π hR))
      have hz' : π⁻¹ z ∉ L := fun hm ↦ hz (List.mem_map.mpr ⟨π⁻¹ z, hm, by simp⟩)
      have hst := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hM (π⁻¹ z) hz') π
      have hL : swapVar (π x₁) z (M₁.perm π) = (swapVar x₁ (π⁻¹ z) M₁).perm π := by
        simpa using swapVar_perm π x₁ (π⁻¹ z) M₁
      have hR' : swapVar (π x₂) z (M₂.perm π) = (swapVar x₂ (π⁻¹ z) M₂).perm π := by
        simpa using swapVar_perm π x₂ (π⁻¹ z) M₂
      rwa [hL, hR']

/-- Parallel $\beta$-reduction is equivariant under variable permutations. -/
theorem ParRed.perm {M N : Expr} (π : Equiv.Perm ℕ) (h : ParRed M N) :
    ParRed (M.perm π) (N.perm π) :=
  parRed_perm_aux M.size M N (Nat.le_refl _) h π

/-- Parallel $\beta$-reduction is preserved by `swapVar`. -/
theorem ParRed.swapVar_congr {M N : Expr} (x y : ℕ) (h : ParRed M N) :
    ParRed (swapVar x y M) (swapVar x y N) :=
  ParRed.perm (Equiv.swap x y) h

private theorem parRed_of_alphaEq_aux (n : ℕ) :
    ∀ M N : Expr, M.size ≤ n → AlphaEq M N → ParRed M N := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h
    cases h with
    | var x => exact .var x
    | const c => exact .const c
    | star => exact .star
    | box => exact .box
    | app hM hN =>
      simp only [Expr.size_app] at hsz
      exact .app (ih _ (by omega) _ _ (Nat.le_refl _) hM)
        (ih _ (by omega) _ _ (Nat.le_refl _) hN)
    | lam L hA hB =>
      simp only [Expr.size_lam] at hsz
      exact .lam L (ih _ (by omega) _ _ (Nat.le_refl _) hA) fun z hz ↦
        ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hz)
    | pi L hA hB =>
      simp only [Expr.size_pi] at hsz
      exact .pi L (ih _ (by omega) _ _ (Nat.le_refl _) hA) fun z hz ↦
        ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hz)
    | @constApp c args₁ args₂ hlen hargs =>
      refine .constApp hlen fun i hi₁ hi₂ ↦ ?_
      have hlt : (args₁[i]'hi₁).size < n :=
        lt_of_lt_of_le (Expr.size_lt_constApp_of_mem (List.getElem_mem hi₁)) hsz
      exact ih _ hlt _ _ (Nat.le_refl _) (hargs i hi₁ hi₂)

/-- Every $\alpha$-equivalence is a valid `ParRed` step. -/
theorem ParRed.of_alphaEq {M N : Expr} (h : AlphaEq M N) : ParRed M N :=
  parRed_of_alphaEq_aux M.size M N (Nat.le_refl _) h

/-- `ParRed` is reflexive on all expressions. -/
@[refl]
theorem ParRed.refl (M : Expr) : ParRed M M :=
  ParRed.of_alphaEq (AlphaEq.refl M)

/-- Every one-step $\beta$-reduction is a valid `ParRed` step. -/
theorem ParRed.of_betaStep {M N : Expr} (h : BetaStep M N) : ParRed M N := by
  induction h with
  | beta => exact .beta [] (fun z _ ↦ .refl _) (.refl _) (AlphaEq.refl _)
  | appLeft _ ih => exact .app ih (.refl _)
  | appRight _ ih => exact .app (.refl _) ih
  | lamDom _ ih => exact .lam [] ih fun z _ ↦ .refl _
  | lamBody _ ih => exact .lam [] (.refl _) fun z _ ↦ ParRed.swapVar_congr _ z ih
  | piDom _ ih => exact .pi [] ih fun z _ ↦ .refl _
  | piBody _ ih => exact .pi [] (.refl _) fun z _ ↦ ParRed.swapVar_congr _ z ih
  | @constApp c pre post a₁ a₂ _ ih =>
    refine .constApp (by simp) fun i h₁ _ ↦ ?_
    by_cases hlt : i < pre.length
    · simp [List.getElem_append_left hlt, ParRed.refl]
    · by_cases heq : i = pre.length
      · subst heq; simp [ih]
      · simp only [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        obtain ⟨k, hk⟩ : ∃ k, i - pre.length = k + 1 := ⟨i - pre.length - 1, by omega⟩
        simp only [hk, List.getElem_cons_succ]
        exact ParRed.refl _

private theorem parRed_alpha_left_aux (n : ℕ) :
    ∀ M₁ M₂ N : Expr, M₁.size ≤ n → AlphaEq M₁ M₂ → ParRed M₂ N → ParRed M₁ N := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M₁ M₂ N hsz hα hp
    cases hp with
    | var x => cases hα; exact .var x
    | const c => cases hα; exact .const c
    | star => cases hα; exact .star
    | box => cases hα; exact .box
    | @app _ M₂' _ N₂' hM hN =>
      cases hα with
      | app hMα hNα =>
        simp only [Expr.size_app] at hsz
        exact .app (ih _ (by omega) _ _ _ (Nat.le_refl _) hMα hM)
          (ih _ (by omega) _ _ _ (Nat.le_refl _) hNα hN)
    | @lam _ x₂ _ A₂ _ B₂ L hA hB =>
      cases hα with
      | @lam x₁ _ A₁ _ B₁ _ L' hAα hBα =>
        simp only [Expr.size_lam] at hsz
        refine .lam (L ++ L') (ih _ (by omega) _ _ _ (Nat.le_refl _) hAα hA) fun z hz ↦ ?_
        exact ih _ (by simp [size_swapVar]; omega) _ _ _ (Nat.le_refl _)
          (hBα z fun hm ↦ hz (List.mem_append_right L hm))
          (hB z fun hm ↦ hz (List.mem_append_left L' hm))
    | @pi _ x₂ _ A₂ _ B₂ L hA hB =>
      cases hα with
      | @pi x₁ _ A₁ _ B₁ _ L' hAα hBα =>
        simp only [Expr.size_pi] at hsz
        refine .pi (L ++ L') (ih _ (by omega) _ _ _ (Nat.le_refl _) hAα hA) fun z hz ↦ ?_
        exact ih _ (by simp [size_swapVar]; omega) _ _ _ (Nat.le_refl _)
          (hBα z fun hm ↦ hz (List.mem_append_right L hm))
          (hB z fun hm ↦ hz (List.mem_append_left L' hm))
    | @constApp c args_mid args₂ hlen hargs =>
      cases hα with
      | @constApp _ args₁ _ hlen' hargs' =>
        refine .constApp (hlen'.trans hlen) fun i h₁ h₃ ↦ ?_
        have h₂ : i < args_mid.length := hlen' ▸ h₁
        have ha_mem : args₁[i]'h₁ ∈ args₁ := List.getElem_mem h₁
        have hlt : (args₁[i]'h₁).size < n :=
          lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha_mem) hsz
        exact ih _ hlt _ _ _ (Nat.le_refl _) (hargs' i h₁ h₂) (hargs i h₂ h₃)
    | @beta _ x₂ _ M₁' M₂' N₁' N₂' R L hM hN hR =>
      cases hα with
      | app hlam hNα =>
        cases hlam with
        | @lam x₁ _ A₁ _ B₁ _ L' _ hBα =>
          simp only [Expr.size_app, Expr.size_lam] at hsz
          refine .beta (L ++ L') (fun z hz ↦ ?_)
            (ih _ (by omega) _ _ _ (Nat.le_refl _) hNα hN) hR
          exact ih _ (by simp [size_swapVar]; omega) _ _ _ (Nat.le_refl _)
            (hBα z fun hm ↦ hz (List.mem_append_right L hm))
            (hM z fun hm ↦ hz (List.mem_append_left L' hm))

private theorem parRed_alpha_right_aux (n : ℕ) :
    ∀ M N₁ N₂ : Expr, M.size ≤ n → ParRed M N₁ → AlphaEq N₁ N₂ → ParRed M N₂ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N₁ N₂ hsz hp hα
    cases hp with
    | var x => cases hα; exact .var x
    | const c => cases hα; exact .const c
    | star => cases hα; exact .star
    | box => cases hα; exact .box
    | app hM hN =>
      cases hα with
      | app hMα hNα =>
        simp only [Expr.size_app] at hsz
        exact .app (ih _ (by omega) _ _ _ (Nat.le_refl _) hM hMα)
          (ih _ (by omega) _ _ _ (Nat.le_refl _) hN hNα)
    | @lam x₁ x₂ A₁ A₂ B₁ B₂ L hA hB =>
      cases hα with
      | @lam _ x₃ _ A₃ _ B₃ L' hAα hBα =>
        simp only [Expr.size_lam] at hsz
        refine .lam (L ++ L') (ih _ (by omega) _ _ _ (Nat.le_refl _) hA hAα) fun z hz ↦ ?_
        exact ih _ (by simp [size_swapVar]; omega) _ _ _ (Nat.le_refl _)
          (hB z fun hm ↦ hz (List.mem_append_left L' hm))
          (hBα z fun hm ↦ hz (List.mem_append_right L hm))
    | @pi x₁ x₂ A₁ A₂ B₁ B₂ L hA hB =>
      cases hα with
      | @pi _ x₃ _ A₃ _ B₃ L' hAα hBα =>
        simp only [Expr.size_pi] at hsz
        refine .pi (L ++ L') (ih _ (by omega) _ _ _ (Nat.le_refl _) hA hAα) fun z hz ↦ ?_
        exact ih _ (by simp [size_swapVar]; omega) _ _ _ (Nat.le_refl _)
          (hB z fun hm ↦ hz (List.mem_append_left L' hm))
          (hBα z fun hm ↦ hz (List.mem_append_right L hm))
    | @constApp c args₁ args₂ hlen hargs =>
      cases hα with
      | @constApp _ _ args₃ hlen' hargs' =>
        refine .constApp (hlen.trans hlen') fun i h₁ h₃ ↦ ?_
        have h₂ : i < args₂.length := hlen ▸ h₁
        have ha_mem : args₁[i]'h₁ ∈ args₁ := List.getElem_mem h₁
        have hlt : (args₁[i]'h₁).size < n :=
          lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha_mem) hsz
        exact ih _ hlt _ _ _ (Nat.le_refl _) (hargs i h₁ h₂) (hargs' i h₂ h₃)
    | @beta x₁ x₂ A₁ M₁ M₂ N₁' N₂' R L hM hN hR =>
      exact .beta L hM hN (AlphaEq.trans hR hα)

/-- `ParRed` respects $\alpha$-equivalence on the left. -/
theorem ParRed.of_alphaEq_left {M₁ M₂ N : Expr} (hα : AlphaEq M₁ M₂) (hp : ParRed M₂ N) :
    ParRed M₁ N :=
  parRed_alpha_left_aux M₁.size M₁ M₂ N (Nat.le_refl _) hα hp

/-- `ParRed` respects $\alpha$-equivalence on the right. -/
theorem ParRed.of_alphaEq_right {M N₁ N₂ : Expr} (hp : ParRed M N₁) (hα : AlphaEq N₁ N₂) :
    ParRed M N₂ :=
  parRed_alpha_right_aux M.size M N₁ N₂ (Nat.le_refl _) hp hα

private lemma alphaEq_swapVar_subst_cancel {x y w z : ℕ} {B N : Expr}
    (hwx : w ≠ x) (hzx : z ≠ x) (hwy : w ≠ y) (hwB : ¬ B.FreeVar w) (hzB : ¬ B.FreeVar z)
    (hwN : ¬ N.FreeVar w) (hzN : ¬ N.FreeVar z) :
    AlphaEq (swapVar w z (subst x N (swapVar y w B))) (subst x N (swapVar y z B)) := by
  refine AlphaEq.trans (alphaEq_perm_subst (Equiv.swap w z) x N (swapVar y w B)) ?_
  have hswx : Equiv.swap w z x = x := Equiv.swap_apply_of_ne_of_ne hwx.symm hzx.symm
  rw [hswx]
  refine alphaEq_subst_congr ?_ ?_
  · refine alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_
    have huw : u ≠ w := fun heq ↦ hwN (heq ▸ hu)
    have huz : u ≠ z := fun heq ↦ hzN (heq ▸ hu)
    exact Equiv.swap_apply_of_ne_of_ne huw huz
  · simp only [swapVar_def, ← Expr.perm_mul]
    refine alphaEq_perm_of_eqOn_freeVars fun u hu ↦ ?_
    have huw : u ≠ w := fun heq ↦ hwB (heq ▸ hu)
    have huz : u ≠ z := fun heq ↦ hzB (heq ▸ hu)
    simp only [Equiv.Perm.mul_apply]
    by_cases huy : u = y
    · subst huy
      have hne_wu : w ≠ u := huw.symm
      have hsw_uw : Equiv.swap u w u = w := Equiv.swap_apply_left u w
      have hsw_wz : Equiv.swap w z w = z := Equiv.swap_apply_left w z
      have hsw_uz : Equiv.swap u z u = z := Equiv.swap_apply_left u z
      rw [hsw_uw, hsw_wz, hsw_uz]
    · simp [Equiv.swap_apply_of_ne_of_ne huy huw, Equiv.swap_apply_of_ne_of_ne huw huz,
        Equiv.swap_apply_of_ne_of_ne huy huz]

private theorem parRed_subst_aux (n : ℕ) :
    ∀ M₁ M₂ : Expr, M₁.size ≤ n → ParRed M₁ M₂ →
      ∀ x : ℕ, ∀ N₁ N₂ : Expr, ParRed N₁ N₂ → ParRed (subst x N₁ M₁) (subst x N₂ M₂) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M₁ M₂ hsz hM x N₁ N₂ hN
    cases hM with
    | var y =>
      by_cases hyx : y = x
      · subst hyx; simpa [subst_var_self] using hN
      · rw [subst_var_ne hyx, subst_var_ne hyx]
    | const c => simp only [subst_const]; exact .const c
    | star => simp only [subst_star]; exact .star
    | box => simp only [subst_box]; exact .box
    | app hA hB =>
      simp only [Expr.size_app] at hsz
      simp only [subst_app]
      exact .app (ih _ (by omega) _ _ (Nat.le_refl _) hA x N₁ N₂ hN)
        (ih _ (by omega) _ _ (Nat.le_refl _) hB x N₁ N₂ hN)
    | @lam y₁ y₂ A₁ A₂ B₁ B₂ L hA hB =>
      simp only [Expr.size_lam] at hsz
      obtain ⟨w, hw⟩ := exists_fresh_var
        (x :: y₁ :: y₂ :: (L ++ B₁.freeVars ++ B₂.freeVars ++ N₁.freeVars ++ N₂.freeVars))
      have hwx : w ≠ x := fun heq ↦ hw (by simp [heq])
      have hwy₁ : w ≠ y₁ := fun heq ↦ hw (by simp [heq])
      have hwy₂ : w ≠ y₂ := fun heq ↦ hw (by simp [heq])
      have hwB₁ : ¬ B₁.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwB₂ : ¬ B₂.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwN₁ : ¬ N₁.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwN₂ : ¬ N₂.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hLα : AlphaEq (subst x N₁ (.lam y₁ A₁ B₁))
          (.lam w (subst x N₁ A₁) (subst x N₁ (swapVar y₁ w B₁))) := by
        rw [← subst_lam_of_fresh hwx hwN₁]
        exact alphaEq_subst_congr (AlphaEq.refl N₁) (AlphaEq.lam_swap y₁ w A₁ B₁ (Or.inr hwB₁))
      have hRα : AlphaEq (.lam w (subst x N₂ A₂) (subst x N₂ (swapVar y₂ w B₂)))
          (subst x N₂ (.lam y₂ A₂ B₂)) := by
        rw [← subst_lam_of_fresh hwx hwN₂]
        exact alphaEq_subst_congr (AlphaEq.refl N₂)
          (AlphaEq.lam_swap y₂ w A₂ B₂ (Or.inr hwB₂)).symm
      refine ParRed.of_alphaEq_left hLα (ParRed.of_alphaEq_right ?_ hRα)
      refine .lam (x :: w :: y₁ :: y₂ :: (L ++ B₁.freeVars ++ B₂.freeVars ++ N₁.freeVars ++
          N₂.freeVars)) (ih _ (by omega) _ _ (Nat.le_refl _) hA x N₁ N₂ hN) fun z hz ↦ ?_
      have hzx : z ≠ x := fun heq ↦ hz (by simp [heq])
      have hzL : z ∉ L := fun hm ↦ hz (by simp [hm])
      have hzB₁ : ¬ B₁.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hzB₂ : ¬ B₂.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hzN₁ : ¬ N₁.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hzN₂ : ¬ N₂.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hstep := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hzL) x N₁ N₂ hN
      exact ParRed.of_alphaEq_left
        (alphaEq_swapVar_subst_cancel hwx hzx hwy₁ hwB₁ hzB₁ hwN₁ hzN₁)
        (ParRed.of_alphaEq_right hstep
          (alphaEq_swapVar_subst_cancel hwx hzx hwy₂ hwB₂ hzB₂ hwN₂ hzN₂).symm)
    | @pi y₁ y₂ A₁ A₂ B₁ B₂ L hA hB =>
      simp only [Expr.size_pi] at hsz
      obtain ⟨w, hw⟩ := exists_fresh_var
        (x :: y₁ :: y₂ :: (L ++ B₁.freeVars ++ B₂.freeVars ++ N₁.freeVars ++ N₂.freeVars))
      have hwx : w ≠ x := fun heq ↦ hw (by simp [heq])
      have hwy₁ : w ≠ y₁ := fun heq ↦ hw (by simp [heq])
      have hwy₂ : w ≠ y₂ := fun heq ↦ hw (by simp [heq])
      have hwB₁ : ¬ B₁.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwB₂ : ¬ B₂.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwN₁ : ¬ N₁.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwN₂ : ¬ N₂.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hLα : AlphaEq (subst x N₁ (.pi y₁ A₁ B₁))
          (.pi w (subst x N₁ A₁) (subst x N₁ (swapVar y₁ w B₁))) := by
        rw [← subst_pi_of_fresh hwx hwN₁]
        exact alphaEq_subst_congr (AlphaEq.refl N₁) (AlphaEq.pi_swap y₁ w A₁ B₁ (Or.inr hwB₁))
      have hRα : AlphaEq (.pi w (subst x N₂ A₂) (subst x N₂ (swapVar y₂ w B₂)))
          (subst x N₂ (.pi y₂ A₂ B₂)) := by
        rw [← subst_pi_of_fresh hwx hwN₂]
        exact alphaEq_subst_congr (AlphaEq.refl N₂)
          (AlphaEq.pi_swap y₂ w A₂ B₂ (Or.inr hwB₂)).symm
      refine ParRed.of_alphaEq_left hLα (ParRed.of_alphaEq_right ?_ hRα)
      refine .pi (x :: w :: y₁ :: y₂ :: (L ++ B₁.freeVars ++ B₂.freeVars ++ N₁.freeVars ++
          N₂.freeVars)) (ih _ (by omega) _ _ (Nat.le_refl _) hA x N₁ N₂ hN) fun z hz ↦ ?_
      have hzx : z ≠ x := fun heq ↦ hz (by simp [heq])
      have hzL : z ∉ L := fun hm ↦ hz (by simp [hm])
      have hzB₁ : ¬ B₁.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hzB₂ : ¬ B₂.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hzN₁ : ¬ N₁.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hzN₂ : ¬ N₂.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hstep := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hzL) x N₁ N₂ hN
      exact ParRed.of_alphaEq_left
        (alphaEq_swapVar_subst_cancel hwx hzx hwy₁ hwB₁ hzB₁ hwN₁ hzN₁)
        (ParRed.of_alphaEq_right hstep
          (alphaEq_swapVar_subst_cancel hwx hzx hwy₂ hwB₂ hzB₂ hwN₂ hzN₂).symm)
    | @constApp c args₁ args₂ hlen hargs =>
      simp only [subst_constApp]
      refine .constApp (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map]
      have hi₁' : i < args₁.length := by simpa using hi₁
      have hi₂' : i < args₂.length := by simpa using hi₂
      have hlt : (args₁[i]'hi₁').size < n :=
        lt_of_lt_of_le (Expr.size_lt_constApp_of_mem (List.getElem_mem hi₁')) hsz
      exact ih _ hlt _ _ (Nat.le_refl _) (hargs i hi₁' hi₂') x N₁ N₂ hN
    | beta L hB hP hR =>
      rename_i y₁ y₂ A₁ B₁ B₂ P₁ P₂
      simp only [Expr.size_app, Expr.size_lam] at hsz
      obtain ⟨w, hw⟩ := exists_fresh_var
        (x :: y₁ :: y₂ :: (L ++ B₁.freeVars ++ B₂.freeVars ++ N₁.freeVars ++ N₂.freeVars))
      have hwx : w ≠ x := fun heq ↦ hw (by simp [heq])
      have hwy₁ : w ≠ y₁ := fun heq ↦ hw (by simp [heq])
      have hwy₂ : w ≠ y₂ := fun heq ↦ hw (by simp [heq])
      have hwB₁ : ¬ B₁.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwB₂ : ¬ B₂.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwN₁ : ¬ N₁.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwN₂ : ¬ N₂.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hLα : AlphaEq (subst x N₁ (.app (.lam y₁ A₁ B₁) P₁))
          (.app (.lam w (subst x N₁ A₁) (subst x N₁ (swapVar y₁ w B₁))) (subst x N₁ P₁)) := by
        simp only [subst_app]
        refine .app ?_ (AlphaEq.refl _)
        rw [← subst_lam_of_fresh hwx hwN₁]
        exact alphaEq_subst_congr (AlphaEq.refl N₁) (AlphaEq.lam_swap y₁ w A₁ B₁ (Or.inr hwB₁))
      have hRα : AlphaEq (subst w (subst x N₂ P₂) (subst x N₂ (swapVar y₂ w B₂)))
          (subst x N₂ M₂) := by
        refine AlphaEq.trans (subst_comm hwx hwN₂).symm ?_
        refine AlphaEq.trans (alphaEq_subst_congr (AlphaEq.refl N₂)
          (alphaEq_subst_swapVar (Or.inr hwB₂))) ?_
        exact alphaEq_subst_congr (AlphaEq.refl N₂) hR
      refine ParRed.of_alphaEq_left hLα ?_
      refine .beta (x :: w :: y₁ :: y₂ :: (L ++ B₁.freeVars ++ B₂.freeVars ++ N₁.freeVars ++
          N₂.freeVars)) (fun z hz ↦ ?_) (ih _ (by omega) _ _ (Nat.le_refl _) hP x N₁ N₂ hN) hRα
      have hzx : z ≠ x := fun heq ↦ hz (by simp [heq])
      have hzL : z ∉ L := fun hm ↦ hz (by simp [hm])
      have hzB₁ : ¬ B₁.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hzB₂ : ¬ B₂.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hzN₁ : ¬ N₁.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hzN₂ : ¬ N₂.FreeVar z := fun hm ↦ hz (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hstep := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hzL) x N₁ N₂ hN
      exact ParRed.of_alphaEq_left
        (alphaEq_swapVar_subst_cancel hwx hzx hwy₁ hwB₁ hzB₁ hwN₁ hzN₁)
        (ParRed.of_alphaEq_right hstep
          (alphaEq_swapVar_subst_cancel hwx hzx hwy₂ hwB₂ hzB₂ hwN₂ hzN₂).symm)

/-- Substitution congruence for parallel $\beta$-reduction. -/
theorem ParRed.subst {M₁ M₂ N₁ N₂ : Expr} {x : ℕ}
    (hM : ParRed M₁ M₂) (hN : ParRed N₁ N₂) :
    ParRed (subst x N₁ M₁) (subst x N₂ M₂) :=
  parRed_subst_aux M₁.size M₁ M₂ (Nat.le_refl _) hM x N₁ N₂ hN

/-- Takahashi's complete development `completeDev M`, simultaneously contracting all top-level
and nested $\beta$-redexes in `M`. -/
@[expose]
def completeDev : Expr → Expr
  | .var x => .var x
  | .const c => .const c
  | .star => .star
  | .box => .box
  | .app (.lam x _ M) N => subst x (completeDev N) (completeDev M)
  | .app (.var v) N => .app (.var v) (completeDev N)
  | .app (.const c) N => .app (.const c) (completeDev N)
  | .app .star N => .app .star (completeDev N)
  | .app .box N => .app .box (completeDev N)
  | .app (.app P Q) N => .app (completeDev (.app P Q)) (completeDev N)
  | .app (.pi y A B) N => .app (completeDev (.pi y A B)) (completeDev N)
  | .app (.constApp c args) N => .app (completeDev (.constApp c args)) (completeDev N)
  | .lam x A B => .lam x (completeDev A) (completeDev B)
  | .pi x A B => .pi x (completeDev A) (completeDev B)
  | .constApp c args => .constApp c (args.attach.map fun ⟨a, _⟩ ↦ completeDev a)
termination_by e => e.size
decreasing_by
  all_goals first
    | exact Expr.size_lt_constApp_of_mem ‹_›
    | (simp; done)
    | (simp; omega)

/-- Definitional unfolding of `PaperLib.LambdaD.completeDev` on `.var x`. -/
@[simp, grind =]
lemma completeDev_var (x : ℕ) : completeDev (.var x) = .var x := by rw [completeDev]

/-- Definitional unfolding of `PaperLib.LambdaD.completeDev` on `.const c`. -/
@[simp, grind =]
lemma completeDev_const (c : ℕ) : completeDev (.const c) = .const c := by rw [completeDev]

/-- Definitional unfolding of `PaperLib.LambdaD.completeDev` on `*`. -/
@[simp, grind =]
lemma completeDev_star : completeDev .star = .star := by rw [completeDev]

/-- Definitional unfolding of `PaperLib.LambdaD.completeDev` on `□`. -/
@[simp, grind =]
lemma completeDev_box : completeDev .box = .box := by rw [completeDev]

/-- Definitional unfolding of `PaperLib.LambdaD.completeDev` on `.lam x A B`. -/
@[simp, grind =]
lemma completeDev_lam (x : ℕ) (A B : Expr) :
    completeDev (.lam x A B) = .lam x (completeDev A) (completeDev B) := by rw [completeDev]

/-- Definitional unfolding of `PaperLib.LambdaD.completeDev` on `.pi x A B`. -/
@[simp, grind =]
lemma completeDev_pi (x : ℕ) (A B : Expr) :
    completeDev (.pi x A B) = .pi x (completeDev A) (completeDev B) := by rw [completeDev]

/-- Definitional unfolding of `PaperLib.LambdaD.completeDev` on `.constApp c args`. -/
@[simp, grind =]
lemma completeDev_constApp (c : ℕ) (args : List Expr) :
    completeDev (.constApp c args) = .constApp c (args.map completeDev) := by
  rw [completeDev]
  congr 1
  induction args with
  | nil => rfl
  | cons a as _ => simp [List.attach]

private lemma completeDev_app_var (v : ℕ) (N : Expr) :
    completeDev (.app (.var v) N) = .app (.var v) (completeDev N) := by rw [completeDev]

private lemma completeDev_app_const (c : ℕ) (N : Expr) :
    completeDev (.app (.const c) N) = .app (.const c) (completeDev N) := by rw [completeDev]

private lemma completeDev_app_star (N : Expr) :
    completeDev (.app .star N) = .app .star (completeDev N) := by rw [completeDev]

private lemma completeDev_app_box (N : Expr) :
    completeDev (.app .box N) = .app .box (completeDev N) := by rw [completeDev]

private lemma completeDev_app_app (P Q N : Expr) :
    completeDev (.app (.app P Q) N) = .app (completeDev (.app P Q)) (completeDev N) := by
  rw [completeDev]

private lemma completeDev_app_pi (y : ℕ) (A B N : Expr) :
    completeDev (.app (.pi y A B) N) = .app (completeDev (.pi y A B)) (completeDev N) := by
  rw [completeDev]

private lemma completeDev_app_constApp (c : ℕ) (args : List Expr) (N : Expr) :
    completeDev (.app (.constApp c args) N) =
      .app (completeDev (.constApp c args)) (completeDev N) := by
  rw [completeDev]

private theorem alphaEq_perm_completeDev_aux (n : ℕ) :
    ∀ e : Expr, e.size ≤ n → ∀ π : Equiv.Perm ℕ,
      AlphaEq ((completeDev e).perm π) (completeDev (e.perm π)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e hsz π
    cases e with
    | var x => simp only [completeDev_var, Expr.perm_var]; exact .var (π x)
    | const c => simp only [completeDev_const, Expr.perm_const]; exact .const c
    | star => simp only [completeDev_star, Expr.perm_star]; exact .star
    | box => simp only [completeDev_box, Expr.perm_box]; exact .box
    | app M N =>
      cases M with
      | lam x A body =>
        simp only [Expr.size_app, Expr.size_lam] at hsz
        simp only [completeDev, Expr.perm_app, Expr.perm_lam]
        have hN := ih _ (by omega) N (Nat.le_refl _) π
        have hB := ih _ (by omega) body (Nat.le_refl _) π
        exact AlphaEq.trans (alphaEq_perm_subst π x (completeDev N) (completeDev body))
          (alphaEq_subst_congr hN hB)
      | var v =>
        simp only [Expr.size_app] at hsz
        simp only [completeDev_app_var, Expr.perm_app, Expr.perm_var]
        exact .app (.var (π v)) (ih _ (by omega) N (Nat.le_refl _) π)
      | const c =>
        simp only [Expr.size_app] at hsz
        simp only [completeDev_app_const, Expr.perm_app, Expr.perm_const]
        exact .app (.const c) (ih _ (by omega) N (Nat.le_refl _) π)
      | star =>
        simp only [Expr.size_app] at hsz
        simp only [completeDev_app_star, Expr.perm_app, Expr.perm_star]
        exact .app .star (ih _ (by omega) N (Nat.le_refl _) π)
      | box =>
        simp only [Expr.size_app] at hsz
        simp only [completeDev_app_box, Expr.perm_app, Expr.perm_box]
        exact .app .box (ih _ (by omega) N (Nat.le_refl _) π)
      | app P Q =>
        simp only [Expr.size_app] at hsz
        simp only [completeDev_app_app, Expr.perm_app]
        have h1 : AlphaEq ((completeDev (P.app Q)).perm π)
            (completeDev ((P.app Q).perm π)) :=
          ih (P.app Q).size (by simp at hsz ⊢; omega) (P.app Q) (Nat.le_refl _) π
        rw [Expr.perm_app] at h1
        exact .app h1 (ih N.size (by omega) N (Nat.le_refl _) π)
      | pi y A B =>
        simp only [Expr.size_app] at hsz
        simp only [completeDev_app_pi, Expr.perm_app, Expr.perm_pi]
        have h1 : AlphaEq ((completeDev (.pi y A B)).perm π)
            (completeDev ((Expr.pi y A B).perm π)) :=
          ih (Expr.pi y A B).size (by simp at hsz ⊢; omega) (.pi y A B) (Nat.le_refl _) π
        rw [Expr.perm_pi] at h1
        exact .app h1 (ih N.size (by omega) N (Nat.le_refl _) π)
      | constApp c args =>
        simp only [Expr.size_app] at hsz
        simp only [completeDev_app_constApp, Expr.perm_app, Expr.perm_constApp]
        have h1 : AlphaEq ((completeDev (.constApp c args)).perm π)
            (completeDev ((Expr.constApp c args).perm π)) :=
          ih (Expr.constApp c args).size (by simp at hsz ⊢; omega)
            (.constApp c args) (Nat.le_refl _) π
        rw [Expr.perm_constApp] at h1
        exact .app h1 (ih N.size (by omega) N (Nat.le_refl _) π)
    | lam x A B =>
      simp only [Expr.size_lam] at hsz
      simp only [completeDev_lam, Expr.perm_lam]
      exact .lam [] (ih _ (by omega) A (Nat.le_refl _) π) fun z _ ↦
        AlphaEq.swapVar_congr (π x) z (ih _ (by omega) B (Nat.le_refl _) π)
    | pi x A B =>
      simp only [Expr.size_pi] at hsz
      simp only [completeDev_pi, Expr.perm_pi]
      exact .pi [] (ih _ (by omega) A (Nat.le_refl _) π) fun z _ ↦
        AlphaEq.swapVar_congr (π x) z (ih _ (by omega) B (Nat.le_refl _) π)
    | constApp c args =>
      simp only [completeDev_constApp, Expr.perm_constApp]
      refine .constApp (by simp) fun i hi₁ _ ↦ ?_
      simp only [List.getElem_map]
      have ha_mem := List.getElem_mem (by simpa using hi₁)
      have hlt : (args[i]'(by simpa using hi₁)).size < n :=
        lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha_mem) hsz
      exact ih _ hlt _ (Nat.le_refl _) π

/-- Permutation equivariance of complete development modulo $\alpha$-equivalence. -/
theorem completeDev_perm {π : Equiv.Perm ℕ} (e : Expr) :
    AlphaEq ((completeDev e).perm π) (completeDev (e.perm π)) :=
  alphaEq_perm_completeDev_aux e.size e le_rfl π

private lemma alphaEq_swapVar_completeDev (x z : ℕ) (B : Expr) :
    AlphaEq (completeDev (swapVar x z B)) (swapVar x z (completeDev B)) :=
  (alphaEq_perm_completeDev_aux B.size B (Nat.le_refl _) (Equiv.swap x z)).symm

private theorem parRed_takahashi_aux (n : ℕ) :
    ∀ M N : Expr, M.size ≤ n → ParRed M N → ParRed N (completeDev M) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h
    cases h with
    | var x => simp only [completeDev_var]; exact .var x
    | const c => simp only [completeDev_const]; exact .const c
    | star => simp only [completeDev_star]; exact .star
    | box => simp only [completeDev_box]; exact .box
    | @lam x₁ x₂ A₁ A₂ B₁ B₂ L hA hB =>
      simp only [Expr.size_lam] at hsz
      simp only [completeDev_lam]
      refine .lam L (ih _ (by omega) _ _ (Nat.le_refl _) hA) fun z hz ↦ ?_
      have hst := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hz)
      exact ParRed.of_alphaEq_right hst (alphaEq_swapVar_completeDev x₁ z B₁)
    | @pi x₁ x₂ A₁ A₂ B₁ B₂ L hA hB =>
      simp only [Expr.size_pi] at hsz
      simp only [completeDev_pi]
      refine .pi L (ih _ (by omega) _ _ (Nat.le_refl _) hA) fun z hz ↦ ?_
      have hst := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hz)
      exact ParRed.of_alphaEq_right hst (alphaEq_swapVar_completeDev x₁ z B₁)
    | @constApp c args₁ args₂ hlen hargs =>
      simp only [completeDev_constApp]
      refine .constApp (by simp [hlen]) fun i hi₁ _ ↦ ?_
      simp only [List.getElem_map]
      have hi₁' : i < args₁.length := hlen ▸ hi₁
      have hlt : (args₁[i]'hi₁').size < n :=
        lt_of_lt_of_le (Expr.size_lt_constApp_of_mem (List.getElem_mem hi₁')) hsz
      exact ih _ hlt _ _ (Nat.le_refl _) (hargs i hi₁' hi₁)
    | @beta x₁ x₂ A₁ B₁ B₂ N₁ N₂ R L hB hN hR =>
      simp only [Expr.size_app, Expr.size_lam] at hsz
      simp only [completeDev]
      obtain ⟨w, hw⟩ := exists_fresh_var
        (x₁ :: x₂ :: (L ++ B₁.freeVars ++ B₂.freeVars ++ (completeDev B₁).freeVars))
      have hwL : w ∉ L := fun hm ↦ hw (by simp [hm])
      have hwB₂ : ¬ B₂.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwDB₁ : ¬ (completeDev B₁).FreeVar w := fun hm ↦
        hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hbody := ParRed.of_alphaEq_right
        (ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB w hwL))
        (alphaEq_swapVar_completeDev x₁ w B₁)
      have harg := ih _ (by omega) _ _ (Nat.le_refl _) hN
      have hsub := ParRed.subst (x := w) hbody harg
      exact ParRed.of_alphaEq_left
        (AlphaEq.trans hR.symm (alphaEq_subst_swapVar (Or.inr hwB₂)).symm)
        (ParRed.of_alphaEq_right hsub (alphaEq_subst_swapVar (Or.inr hwDB₁)))
    | @app M₁ M₂ N₁ N₂ hM hN =>
      cases M₁ with
      | lam x₁ A₁ B₁ =>
        cases hM with
        | @lam _ x₂ _ A₂ _ B₂ L _ hB =>
          simp only [Expr.size_app, Expr.size_lam] at hsz
          simp only [completeDev]
          refine .beta L (fun z hz ↦ ?_) (ih _ (by omega) _ _ (Nat.le_refl _) hN)
            (AlphaEq.refl _)
          have hst := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hz)
          exact ParRed.of_alphaEq_right hst (alphaEq_swapVar_completeDev x₁ z B₁)
      | var v =>
        simp only [Expr.size_app] at hsz
        rw [completeDev_app_var]
        exact .app (by simpa only [completeDev_var] using ih _ (by omega) _ _ (Nat.le_refl _) hM)
          (ih _ (by omega) _ _ (Nat.le_refl _) hN)
      | const c =>
        simp only [Expr.size_app] at hsz
        rw [completeDev_app_const]
        exact .app (by simpa only [completeDev_const] using ih _ (by omega) _ _ (Nat.le_refl _) hM)
          (ih _ (by omega) _ _ (Nat.le_refl _) hN)
      | star =>
        simp only [Expr.size_app] at hsz
        rw [completeDev_app_star]
        exact .app (by simpa only [completeDev_star] using ih _ (by omega) _ _ (Nat.le_refl _) hM)
          (ih _ (by omega) _ _ (Nat.le_refl _) hN)
      | box =>
        simp only [Expr.size_app] at hsz
        rw [completeDev_app_box]
        exact .app (by simpa only [completeDev_box] using ih _ (by omega) _ _ (Nat.le_refl _) hM)
          (ih _ (by omega) _ _ (Nat.le_refl _) hN)
      | app P Q =>
        simp only [Expr.size_app] at hsz
        rw [completeDev_app_app]
        exact .app (ih (P.app Q).size (by simp; omega) (P.app Q) M₂ (Nat.le_refl _) hM)
          (ih N₁.size (by omega) N₁ N₂ (Nat.le_refl _) hN)
      | pi y A B =>
        simp only [Expr.size_app] at hsz
        rw [completeDev_app_pi]
        exact .app (by simpa only [completeDev_pi] using ih _ (by omega) _ _ (Nat.le_refl _) hM)
          (ih _ (by omega) _ _ (Nat.le_refl _) hN)
      | constApp c args =>
        simp only [Expr.size_app] at hsz
        rw [completeDev_app_constApp]
        exact .app
          (by simpa only [completeDev_constApp] using ih _ (by omega) _ _ (Nat.le_refl _) hM)
          (ih _ (by omega) _ _ (Nat.le_refl _) hN)

/-- Takahashi's triangle property: every parallel reduct `N` of `M` reduces in one parallel step
to the complete development `completeDev M`. -/
theorem ParRed.takahashi {M N : Expr} (h : ParRed M N) : ParRed N (completeDev M) :=
  parRed_takahashi_aux M.size M N (Nat.le_refl _) h

/-- Diamond property of parallel $\beta$-reduction. -/
theorem ParRed.diamond {M N₁ N₂ : Expr} (h₁ : ParRed M N₁) (h₂ : ParRed M N₂) :
    ∃ P : Expr, ParRed N₁ P ∧ ParRed N₂ P :=
  ⟨completeDev M, h₁.takahashi, h₂.takahashi⟩

/-- Semi-confluence of parallel $\beta$-reduction. -/
theorem ParRed.isSemiConfluent : Relation.IsSemiConfluent ParRed := by
  intro a b c hab hac
  induction hac using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact ⟨b, .refl, .single hab⟩
  | head h_aa₁ _ ih =>
    rcases ParRed.diamond hab h_aa₁ with ⟨b₁, hbb₁, ha₁b₁⟩
    rcases ih b₁ ha₁b₁ with ⟨d, hb₁d, hcd⟩
    exact ⟨d, .head hbb₁ hb₁d, hcd⟩

/-- Confluence of parallel $\beta$-reduction on $\lambda D$ expressions. -/
theorem betaAlpha_isConfluent : Relation.IsConfluent ParRed :=
  Relation.strip_lemma ParRed.isSemiConfluent

/-- Church–Rosser theorem for parallel $\beta$-reduction modulo $\alpha$-equivalence. -/
theorem betaAlpha_isChurchRosser : Relation.IsChurchRosser ParRed :=
  betaAlpha_isConfluent.isChurchRosser

private lemma eqvGen_parRed_of_betaDeltaConv_nil {M N : Expr} (h : BetaDeltaConv [] M N) :
    Relation.EqvGen ParRed M N := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact .rel _ _ (ParRed.of_betaStep hb)
    · exact absurd hd (not_deltaStep_nil _ _)
    · exact .rel _ _ (ParRed.of_alphaEq ha)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private lemma eq_star_of_parRed_star {d : Expr} (h : Relation.ReflTransGen ParRed .star d) :
    d = .star := by
  have aux : ∀ a d : Expr, Relation.ReflTransGen ParRed a d → a = .star → d = .star := by
    intro a d had ha
    induction had with
    | refl => exact ha
    | @tail b c _ hbc ih =>
      subst ih
      cases hbc
      rfl
  exact aux .star d h rfl

private lemma eq_box_of_parRed_box {d : Expr} (h : Relation.ReflTransGen ParRed .box d) :
    d = .box := by
  have aux : ∀ a d : Expr, Relation.ReflTransGen ParRed a d → a = .box → d = .box := by
    intro a d had ha
    induction had with
    | refl => exact ha
    | @tail b c _ hbc ih =>
      subst ih
      cases hbc
      rfl
  exact aux .box d h rfl

/-- Syntactic consistency of pure $\beta$-conversion: `*` and `□` are not convertible in the
empty environment. -/
theorem not_betaDeltaConv_nil_star_box : ¬ BetaDeltaConv [] .star .box := by
  intro h
  rcases betaAlpha_isChurchRosser .star .box (eqvGen_parRed_of_betaDeltaConv_nil h) with
    ⟨d, hsd, hbd⟩
  have h1 := eq_star_of_parRed_star hsd
  have h2 := eq_box_of_parRed_box hbd
  rw [h1] at h2
  cases h2

/-- Positive non-vacuity witness for `PaperLib.LambdaD.BetaDeltaConv`: distinct convertible
expressions. -/
lemma exists_betaDeltaConv_distinct :
    ∃ (Δ : List Def) (M N : Expr), M ≠ N ∧ BetaDeltaConv Δ M N := by
  refine ⟨[], .app (.lam 0 .star (.var 0)) .box, subst 0 .box (.var 0), ?_,
    BetaDeltaConv.of_betaStep .beta⟩
  intro h
  simp only [subst_var_self] at h
  cases h

end ChurchRosserBeta

end PaperLib.LambdaD
