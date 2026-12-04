/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.LambdaD.Syntax
public import PaperLib.Computability.TypeTheory.LambdaD.Metatheory

import Mathlib.Data.Nat.Notation

/-!
# Full Derivability, Flag-Style Derivations, and Leibniz Equality in $\lambda D$

`PaperLib.Computability.TypeTheory.LambdaD.FlagDerivation` continues
`PaperLib.Computability.TypeTheory.LambdaD.Metatheory` to expose the faithful dependent typing
derivability relation `PaperLib.LambdaD.Derivable` (defined as `PaperLib.LambdaD.FullDerivable`
from `PaperLib.Computability.TypeTheory.LambdaD.FullTyping`), bundled judgement derivability
(`PaperLib.LambdaD.Judgement.IsDerivable`), repaired flag-style linear derivations enforcing
context legality and variable freshness (`PaperLib.LambdaD.FlagStep`,
`PaperLib.LambdaD.FlagDeriv`), and object-level impredicative Leibniz equality introduction,
reflexivity, and elimination rules in $\lambda D$.

All declarations live in `namespace PaperLib.LambdaD` and are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.LambdaD.Derivable`: faithful full $\lambda D$ derivability $\Delta; \Gamma \vdash M :
  N$, defined as `PaperLib.LambdaD.FullDerivable` and enforcing legal environments, legal contexts
  with variable freshness, sequential argument type-checking and simultaneous parameter
  substitution, full dependent $\Pi$-application, and $\beta\delta\alpha$-conversion.
- `PaperLib.LambdaD.Judgement.IsDerivable`: derivability predicate on bundled typing judgements
  `J = (Δ, Γ, M, N)`.
- `PaperLib.LambdaD.FlagStep`, `PaperLib.LambdaD.FlagDeriv`: linear flag steps and valid flag-style
  derivations in full $\lambda D$, enforcing context legality in every rule and variable freshness
  when opening declaration flags.

## Main results

- `PaperLib.LambdaD.Derivable.var_start`, `PaperLib.LambdaD.Derivable.not_derivable_empty_var`:
  fresh variable introduction and non-derivability of variable expressions in an empty context.
- `PaperLib.LambdaD.FlagDeriv.isLegalCtx`, `PaperLib.LambdaD.FlagDeriv.derivable`,
  `PaperLib.LambdaD.FlagDeriv.weaken_env_subset`, `PaperLib.LambdaD.FlagDeriv.weaken_env`,
  `PaperLib.LambdaD.FlagDeriv.weaken_env_append`,
  `PaperLib.LambdaD.FlagDeriv.lam_intro_of_open_step`: context legality, soundness, environment
  weakening into legal super-environments, and single-flag $\lambda$-deduction for flag
  derivations.
- `PaperLib.LambdaD.Derivable.leibnizEq_intro`, `PaperLib.LambdaD.Derivable.leibnizRefl_intro`,
  `PaperLib.LambdaD.Derivable.leibnizEq_elim`: object-level impredicative Leibniz equality
  formation, reflexivity, and elimination rules in full $\lambda D$.

## References

* Rob Nederpelt and Herman Geuvers, *Type Theory and Formal Proof: An Introduction*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139567725, ISBN 978-1-107-03650-5,
  Zbl 1317.03001.
* Morten Heine Sørensen and Paweł Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
  Elsevier, 2006, ISBN 978-0-444-52077-7, Zbl 1183.03004.
* Thierry Coquand and Gérard Huet, *The calculus of constructions*, Information and Computation,
  1988, doi:10.1016/0890-5401(88)90005-3, Zbl 0654.03045.

## Tags

lambda D, dependent type theory, calculus of constructions, flag derivation, Leibniz equality
-/

public section

namespace PaperLib.LambdaD

section Derivability

/-- Faithful full $\lambda D$ derivability relation $\Delta; \Gamma \vdash M : N$, defined as
`PaperLib.LambdaD.FullDerivable` and enforcing legal environments, legal contexts with variable
freshness, constant freshness and definiens typing, sequential argument type-checking and parameter
substitution, full dependent $\Pi$-application, and $\beta\delta\alpha$-conversion. -/
abbrev Derivable (Δ : List Def) (Γ : List Decl) (M N : Expr) : Prop :=
  FullDerivable Δ Γ M N

namespace Derivable

/-- Fresh variable start rule in full $\lambda D$: a well-sorted declaration $x : A$ whose index
`x` is fresh for `Γ` derives $\mathrm{var}(x) : A$ in `(⟨x, A⟩ :: Γ)`. -/
theorem var_start {Δ : List Def} {Γ : List Decl} {x : ℕ} {A s : Expr}
    (hs : IsSort s) (hA : Derivable Δ Γ A s) (hfresh : x ∉ Γ.map Decl.var) :
    Derivable Δ (⟨x, A⟩ :: Γ) (.var x) A :=
  .var (.cons hs hA hfresh) List.mem_cons_self

/-- No variable expression $\mathrm{var}(x)$ is derivable in an empty context $(\Delta,
\varnothing)$, for any environment $\Delta$. -/
theorem not_derivable_empty_var (Δ : List Def) (x : ℕ) (N : Expr) :
    ¬ Derivable Δ [] (.var x) N :=
  not_fullDerivable_var_of_not_mem (by simp)

end Derivable

namespace Judgement

/-- Predicate asserting that a bundled judgement `J = (Δ, Γ, M, N)` is derivable in full
$\lambda D$. -/
@[expose]
def IsDerivable (J : Judgement) : Prop :=
  Derivable J.env J.ctx J.term J.ty

/-- Definitional unfolding of `PaperLib.LambdaD.Judgement.IsDerivable`. -/
lemma isDerivable_def (J : Judgement) :
    J.IsDerivable = Derivable J.env J.ctx J.term J.ty := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.Judgement.IsDerivable`. -/
@[simp, grind =]
lemma isDerivable_iff {J : Judgement} :
    J.IsDerivable ↔ Derivable J.env J.ctx J.term J.ty := Iff.rfl

end Judgement

end Derivability

section FlagDerivations

/-- A single step in a flag-style linear derivation in $\lambda D$: opening a context flag with a
declaration $x : A$, closing the innermost open flag, or recording a derived statement $M : N$ in
the active context. -/
inductive FlagStep : Type
  /-- Opens a context flag introducing a declaration $x : A$. -/
  | openFlag : Decl → FlagStep
  /-- Closes the innermost open declaration flag. -/
  | closeFlag : FlagStep
  /-- Records a statement step $M : N$ in the active context. -/
  | step : Stmt → FlagStep
  deriving Repr, Inhabited

/-- Validity of a flag-style linear derivation in full $\lambda D$ from environment $\Delta$ and
context $\Gamma$: every state enforces context legality `IsLegalCtx`, opening a flag checks sort
well-typedness and variable freshness `d.var ∉ Γ.map Decl.var`, closing a flag pops the head of
a legal context `(d :: Γ)`, and every statement step $M : N$ is derivable in $(\Delta, \Gamma)$. -/
inductive FlagDeriv : List Def → List Decl → List FlagStep → Prop
  /-- The empty step list is valid over any legal context `IsLegalCtx Δ Γ`. -/
  | nil {Δ : List Def} {Γ : List Decl} :
      IsLegalCtx Δ Γ → FlagDeriv Δ Γ []
  /-- Opens a fresh declaration flag `d` whose type is well-sorted in `(Δ, Γ)`. -/
  | openFlag {Δ : List Def} {Γ : List Decl} {d : Decl} {s : Expr} {steps : List FlagStep} :
      IsSort s → Derivable Δ Γ d.ty s → d.var ∉ Γ.map Decl.var →
      FlagDeriv Δ (d :: Γ) steps → FlagDeriv Δ Γ (.openFlag d :: steps)
  /-- Closes the head declaration flag `d` of a legal context `(d :: Γ)`. -/
  | closeFlag {Δ : List Def} {d : Decl} {Γ : List Decl} {steps : List FlagStep} :
      IsLegalCtx Δ (d :: Γ) → FlagDeriv Δ Γ steps →
      FlagDeriv Δ (d :: Γ) (.closeFlag :: steps)
  /-- Records a derivable statement step $M : N$ in `(Δ, Γ)`. -/
  | step {Δ : List Def} {Γ : List Decl} {st : Stmt} {steps : List FlagStep} :
      Derivable Δ Γ st.term st.ty → FlagDeriv Δ Γ steps →
      FlagDeriv Δ Γ (.step st :: steps)

namespace FlagDeriv

/-- Every valid flag derivation operates over a legal context `IsLegalCtx Δ Γ`. -/
theorem isLegalCtx {Δ : List Def} {Γ : List Decl} {steps : List FlagStep}
    (h : FlagDeriv Δ Γ steps) : IsLegalCtx Δ Γ := by
  cases h with
  | nil hctx => exact hctx
  | openFlag _ hd _ _ => exact hd.isLegalCtx
  | closeFlag hctx _ => exact hctx
  | step hst _ => exact hst.isLegalCtx

/-- Soundness of flag-style derivations: the leading statement step in a valid flag derivation is
derivable in full $\lambda D$ under the active environment and context. -/
theorem derivable {Δ : List Def} {Γ : List Decl} {st : Stmt} {steps : List FlagStep}
    (h : FlagDeriv Δ Γ (.step st :: steps)) : Derivable Δ Γ st.term st.ty := by
  cases h with
  | step hst _ => exact hst

/-- Environment subset weakening for flag derivations into any legal super-environment `Δ₂`. -/
theorem weaken_env_subset {Δ₁ Δ₂ : List Def} {Γ : List Decl} {steps : List FlagStep}
    (h : FlagDeriv Δ₁ Γ steps) (hΔ₂ : IsLegalEnv Δ₂) (hsub : ∀ d ∈ Δ₁, d ∈ Δ₂) :
    FlagDeriv Δ₂ Γ steps := by
  induction h with
  | nil hctx => exact .nil (hctx.weaken_env_subset hΔ₂ hsub)
  | openFlag hs hd hfresh _ ih =>
    exact .openFlag hs (hd.weaken_env_subset hΔ₂ hsub) hfresh ih
  | closeFlag hctx _ ih =>
    exact .closeFlag (hctx.weaken_env_subset hΔ₂ hsub) ih
  | step hst _ ih =>
    exact .step (hst.weaken_env_subset hΔ₂ hsub) ih

/-- Single-entry environment weakening for flag derivations: prepending `d` preserves validity
whenever `(d :: Δ)` is a legal environment. -/
theorem weaken_env {Δ : List Def} {Γ : List Decl} {steps : List FlagStep} {d : Def}
    (h : FlagDeriv Δ Γ steps) (hΔ : IsLegalEnv (d :: Δ)) :
    FlagDeriv (d :: Δ) Γ steps :=
  h.weaken_env_subset hΔ fun _ hm ↦ List.mem_cons_of_mem _ hm

/-- Iterated environment weakening for flag derivations: prepending `Δ'` preserves validity whenever
`(Δ' ++ Δ)` is a legal environment. -/
theorem weaken_env_append {Δ' Δ : List Def} {Γ : List Decl} {steps : List FlagStep}
    (h : FlagDeriv Δ Γ steps) (hΔ : IsLegalEnv (Δ' ++ Δ)) :
    FlagDeriv (Δ' ++ Δ) Γ steps :=
  h.weaken_env_subset hΔ fun _ hm ↦ List.mem_append_right Δ' hm

/-- Single-flag deduction rule: if $[\mathrm{open}\,(x : A), \mathrm{step}\,(M : B),
\mathrm{close}]$ is a valid flag derivation from $(\Delta, \Gamma)$ and
$\Delta; (x : A), \Gamma \vdash B : s_2$ for a sort $s_2$, then
$\Delta; \Gamma \vdash (\lambda x : A.\, M) : (\Pi x : A.\, B)$. -/
theorem lam_intro_of_open_step {Δ : List Def} {Γ : List Decl} {x : ℕ} {A M B s₂ : Expr}
    (hflag : FlagDeriv Δ Γ [.openFlag ⟨x, A⟩, .step ⟨M, B⟩, .closeFlag])
    (hs₂ : IsSort s₂) (hB : Derivable Δ (⟨x, A⟩ :: Γ) B s₂) :
    Derivable Δ Γ (.lam x A M) (.pi x A B) := by
  cases hflag with
  | openFlag hs₁ hA _ hrest =>
    exact .abst hs₁ hs₂ hA hB hrest.derivable

end FlagDeriv

end FlagDerivations

section LeibnizEquality

private lemma foldr_max_le (L : List ℕ) : ∀ x ∈ L, x ≤ L.foldr max 0 := by
  intro x hx
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hmem
    · exact Nat.le_max_left x _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right y _)

private lemma exists_fresh_var (L : List ℕ) : ∃ z : ℕ, z ∉ L :=
  ⟨L.foldr max 0 + 1, fun hmem ↦ Nat.not_succ_le_self _ (foldr_max_le L _ hmem)⟩

private lemma alphaEq_arrow_congr {U₁ U₂ V₁ V₂ : Expr}
    (hU : AlphaEq U₁ U₂) (hV : AlphaEq V₁ V₂) :
    AlphaEq (U₁.arrow V₁) (U₂.arrow V₂) := by
  rw [Expr.arrow_def, Expr.arrow_def]
  obtain ⟨w, hw⟩ :=
    exists_fresh_var (V₁.freshVar :: V₂.freshVar :: (V₁.freeVars ++ V₂.freeVars))
  have hw₁ : w ∉ V₁.freeVars := fun hm ↦ hw (by simp [hm])
  have hw₂ : w ∉ V₂.freeVars := fun hm ↦ hw (by simp [hm])
  refine alphaEq_pi_of_fresh hU hw ?_
  have hL : AlphaEq (swapVar V₁.freshVar w V₁) V₁ := by
    refine alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_
    have huf : u ≠ V₁.freshVar := fun heq ↦ V₁.not_mem_freeVars_freshVar (heq ▸ hu)
    have huw : u ≠ w := fun heq ↦ hw₁ (heq ▸ hu)
    exact Equiv.swap_apply_of_ne_of_ne huf huw
  have hR : AlphaEq (swapVar V₂.freshVar w V₂) V₂ := by
    refine alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_
    have huf : u ≠ V₂.freshVar := fun heq ↦ V₂.not_mem_freeVars_freshVar (heq ▸ hu)
    have huw : u ≠ w := fun heq ↦ hw₂ (heq ▸ hu)
    exact Equiv.swap_apply_of_ne_of_ne huf huw
  exact AlphaEq.trans hL (hV.trans hR.symm)

private lemma perm_arrow_alphaEq (π : Equiv.Perm ℕ) (U V : Expr) :
    AlphaEq ((U.arrow V).perm π) ((U.perm π).arrow (V.perm π)) := by
  rw [Expr.arrow_def, Expr.perm_pi, Expr.arrow_def]
  obtain ⟨w, hw⟩ := exists_fresh_var
    (π V.freshVar :: (V.perm π).freshVar :: ((V.perm π).freeVars ++ (V.perm π).freeVars))
  have hw_free : w ∉ (V.perm π).freeVars := fun hm ↦ hw (by simp [hm])
  have hπ_free : π V.freshVar ∉ (V.perm π).freeVars := by
    rw [Expr.freeVars_perm, List.mem_map]
    rintro ⟨y, hy, hyEq⟩
    exact V.not_mem_freeVars_freshVar ((π.injective hyEq) ▸ hy)
  refine alphaEq_pi_of_fresh (AlphaEq.refl (U.perm π)) hw ?_
  have hL : AlphaEq (swapVar (π V.freshVar) w (V.perm π)) (V.perm π) := by
    refine alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_
    have hu₁ : u ≠ π V.freshVar := fun heq ↦ hπ_free (heq ▸ hu)
    have hu₂ : u ≠ w := fun heq ↦ hw_free (heq ▸ hu)
    exact Equiv.swap_apply_of_ne_of_ne hu₁ hu₂
  have hR : AlphaEq (swapVar (V.perm π).freshVar w (V.perm π)) (V.perm π) := by
    refine alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_
    have hu₁ : u ≠ (V.perm π).freshVar :=
      fun heq ↦ (V.perm π).not_mem_freeVars_freshVar (heq ▸ hu)
    have hu₂ : u ≠ w := fun heq ↦ hw_free (heq ▸ hu)
    exact Equiv.swap_apply_of_ne_of_ne hu₁ hu₂
  exact AlphaEq.trans hL hR.symm

private lemma alphaEq_swapVar_of_fresh {q w : ℕ} {e : Expr}
    (hq : q ∉ e.freeVars) (hw : w ∉ e.freeVars) : AlphaEq (swapVar q w e) e := by
  refine alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_
  have huq : u ≠ q := fun heq ↦ hq (heq ▸ hu)
  have huw : u ≠ w := fun heq ↦ hw (heq ▸ hu)
  exact Equiv.swap_apply_of_ne_of_ne huq huw

private lemma alphaEq_predArrow_swap {q w : ℕ} {x y : Expr}
    (hqx : q ∉ x.freeVars) (hqy : q ∉ y.freeVars)
    (hwx : w ∉ x.freeVars) (hwy : w ∉ y.freeVars) :
    AlphaEq (swapVar q w (((Expr.var q).app x).arrow ((Expr.var q).app y)))
      (((Expr.var w).app x).arrow ((Expr.var w).app y)) := by
  have hperm := perm_arrow_alphaEq (Equiv.swap q w) ((Expr.var q).app x) ((Expr.var q).app y)
  simp only [swapVar_def]
  refine AlphaEq.trans hperm ?_
  simp only [Expr.perm_app, Expr.perm_var, Equiv.swap_apply_left]
  exact alphaEq_arrow_congr
    (.app (.var w) (alphaEq_swapVar_of_fresh hqx hwx))
    (.app (.var w) (alphaEq_swapVar_of_fresh hqy hwy))

private lemma alphaEq_subst_arrow (p : ℕ) (P U V : Expr) :
    AlphaEq (subst p P (U.arrow V)) ((subst p P U).arrow (subst p P V)) := by
  rw [Expr.arrow_def]
  obtain ⟨w, hw⟩ := exists_fresh_var (V.freshVar :: p :: (V.freeVars ++ P.freeVars))
  have hwp : w ≠ p := fun heq ↦ hw (by simp [heq])
  have hwV : ¬ V.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
  have hwP : ¬ P.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
  have hArrowPi : AlphaEq (.pi V.freshVar U V) (.pi w U V) := by
    obtain ⟨z, hz⟩ := exists_fresh_var (V.freshVar :: w :: (V.freeVars ++ V.freeVars))
    have hzV : z ∉ V.freeVars := fun hm ↦ hz (by simp [hm])
    refine alphaEq_pi_of_fresh (AlphaEq.refl U) hz ?_
    exact AlphaEq.trans
      (alphaEq_swapVar_of_fresh V.not_mem_freeVars_freshVar hzV)
      (alphaEq_swapVar_of_fresh (by simpa [Expr.freeVar_iff] using hwV) hzV).symm
  have hSubstCon := alphaEq_subst_congr (x := p) (AlphaEq.refl P) hArrowPi
  rw [subst_pi_of_fresh hwp hwP] at hSubstCon
  have hw_substV : w ∉ (subst p P V).freeVars := by
    rw [← Expr.freeVar_iff, subst_def, freeVar_substEnv_iff]
    rintro ⟨z, hzV, hzw⟩
    by_cases hzp : z = p
    · subst hzp
      rw [substLookup_cons_eq] at hzw
      exact hwP hzw
    · simp only [substLookup_cons_ne hzp, substLookup_nil] at hzw
      rw [Expr.freeVar_var_iff] at hzw
      subst hzw
      exact hwV hzV
  obtain ⟨z, hz⟩ := exists_fresh_var
    (w :: (subst p P V).freshVar :: ((subst p P V).freeVars ++ (subst p P V).freeVars))
  have hz_sub : z ∉ (subst p P V).freeVars := fun hm ↦ hz (by simp [hm])
  have hPiArrow :
      AlphaEq (.pi w (subst p P U) (subst p P V)) ((subst p P U).arrow (subst p P V)) := by
    rw [Expr.arrow_def]
    refine alphaEq_pi_of_fresh (AlphaEq.refl _) hz ?_
    exact AlphaEq.trans
      (alphaEq_swapVar_of_fresh hw_substV hz_sub)
      (alphaEq_swapVar_of_fresh (subst p P V).not_mem_freeVars_freshVar hz_sub).symm
  exact AlphaEq.trans hSubstCon hPiArrow

private lemma alphaEq_leibnizEq_fresh {q : ℕ} {S x y : Expr}
    (hqx : q ∉ x.freeVars) (hqy : q ∉ y.freeVars) :
    AlphaEq
      (.pi q (S.arrow .star) (((Expr.var q).app x).arrow ((Expr.var q).app y)))
      (S.leibnizEq x y) := by
  let p := ((S.app x).app y).freshVar
  have hp_x : p ∉ x.freeVars := fun hm ↦
    ((S.app x).app y).not_mem_freeVars_freshVar (by simp [p, hm])
  have hp_y : p ∉ y.freeVars := fun hm ↦
    ((S.app x).app y).not_mem_freeVars_freshVar (by simp [p, hm])
  obtain ⟨w, hw⟩ := exists_fresh_var (q :: p :: (x.freeVars ++ y.freeVars ++
    ((((Expr.var q).app x).arrow ((Expr.var q).app y)).freeVars ++
     (((Expr.var p).app x).arrow ((Expr.var p).app y)).freeVars)))
  have hwx : w ∉ x.freeVars := fun hm ↦ hw (by simp [hm])
  have hwy : w ∉ y.freeVars := fun hm ↦ hw (by simp [hm])
  have hw_pi :
      w ∉ q :: p ::
        ((((Expr.var q).app x).arrow ((Expr.var q).app y)).freeVars ++
         (((Expr.var p).app x).arrow ((Expr.var p).app y)).freeVars) := by
    intro hm
    apply hw
    simp only [List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | rfl | hm | hm
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
  rw [Expr.leibnizEq_def]
  refine alphaEq_pi_of_fresh (AlphaEq.refl _) hw_pi ?_
  exact AlphaEq.trans
    (alphaEq_predArrow_swap hqx hqy hwx hwy)
    (alphaEq_predArrow_swap hp_x hp_y hwx hwy).symm

/-- Object-level Leibniz equality formation in full $\lambda D$: if $\Delta; \Gamma \vdash S : *$,
$\Delta; \Gamma \vdash x : S$, and $\Delta; \Gamma \vdash y : S$, then
$\Delta; \Gamma \vdash \mathrm{Eq}_{\lambda D}(S, x, y) : *$. -/
theorem Derivable.leibnizEq_intro {Δ : List Def} {Γ : List Decl} {S x y : Expr}
    (hS : Derivable Δ Γ S .star) (hx : Derivable Δ Γ x S) (hy : Derivable Δ Γ y S) :
    Derivable Δ Γ (S.leibnizEq x y) .star := by
  have hstar : Derivable Δ Γ .star .box := .sort hS.isLegalCtx
  have hPred : Derivable Δ Γ (S.arrow .star) .box :=
    .arrow_intro isSort_star isSort_box hS hstar
  obtain ⟨q, hq_fresh⟩ := exists_fresh_var (Γ.map Decl.var)
  have hq_x : q ∉ x.freeVars := fun hm ↦ hq_fresh (hx.freeVars_subset.1 q hm)
  have hq_y : q ∉ y.freeVars := fun hm ↦ hq_fresh (hy.freeVars_subset.1 q hm)
  have hq : Derivable Δ (⟨q, S.arrow .star⟩ :: Γ) (.var q) (S.arrow .star) :=
    .var_start isSort_box hPred hq_fresh
  have hx₁ : Derivable Δ (⟨q, S.arrow .star⟩ :: Γ) x S :=
    hx.weaken_ctx isSort_box hPred hq_fresh
  have hy₁ : Derivable Δ (⟨q, S.arrow .star⟩ :: Γ) y S :=
    hy.weaken_ctx isSort_box hPred hq_fresh
  have hqx : Derivable Δ (⟨q, S.arrow .star⟩ :: Γ) ((Expr.var q).app x) .star :=
    .arrow_elim hq hx₁
  have hqy : Derivable Δ (⟨q, S.arrow .star⟩ :: Γ) ((Expr.var q).app y) .star :=
    .arrow_elim hq hy₁
  have hpi :
      Derivable Δ Γ
        (.pi q (S.arrow .star) (((Expr.var q).app x).arrow ((Expr.var q).app y))) .star :=
    .form isSort_box isSort_star hPred (.arrow_intro isSort_star isSort_star hqx hqy)
  exact .alpha hpi (alphaEq_leibnizEq_fresh hq_x hq_y) (AlphaEq.refl .star)

/-- Object-level Leibniz reflexivity derivability in full $\lambda D$: if $\Delta; \Gamma \vdash S
: *$ and $\Delta; \Gamma \vdash x : S$, then
$\Delta; \Gamma \vdash \mathrm{refl}_{\lambda D}(S, x) : \mathrm{Eq}_{\lambda D}(S, x, x)$. -/
theorem Derivable.leibnizRefl_intro {Δ : List Def} {Γ : List Decl} {S x : Expr}
    (hS : Derivable Δ Γ S .star) (hx : Derivable Δ Γ x S) :
    Derivable Δ Γ (S.leibnizRefl x) (S.leibnizEq x x) := by
  have hstar : Derivable Δ Γ .star .box := .sort hS.isLegalCtx
  have hPred : Derivable Δ Γ (S.arrow .star) .box :=
    .arrow_intro isSort_star isSort_box hS hstar
  obtain ⟨q, hq_fresh⟩ := exists_fresh_var (Γ.map Decl.var)
  obtain ⟨v, hv_fresh⟩ := exists_fresh_var (q :: Γ.map Decl.var)
  have hvq : v ≠ q := fun hm ↦ hv_fresh (by simp [hm])
  have hv_Γ : v ∉ Γ.map Decl.var := fun hm ↦ hv_fresh (by simp [hm])
  have hq_x : q ∉ x.freeVars := fun hm ↦ hq_fresh (hx.freeVars_subset.1 q hm)
  have hv_x : v ∉ x.freeVars := fun hm ↦ hv_Γ (hx.freeVars_subset.1 v hm)
  have hq : Derivable Δ (⟨q, S.arrow .star⟩ :: Γ) (.var q) (S.arrow .star) :=
    .var_start isSort_box hPred hq_fresh
  have hx₁ : Derivable Δ (⟨q, S.arrow .star⟩ :: Γ) x S :=
    hx.weaken_ctx isSort_box hPred hq_fresh
  have hqx : Derivable Δ (⟨q, S.arrow .star⟩ :: Γ) ((Expr.var q).app x) .star :=
    .arrow_elim hq hx₁
  have hv_notin : v ∉ (⟨q, S.arrow .star⟩ :: Γ).map Decl.var := by simp [hvq, hv_Γ]
  have hv :
      Derivable Δ (⟨v, (Expr.var q).app x⟩ :: ⟨q, S.arrow .star⟩ :: Γ)
        (.var v) ((Expr.var q).app x) :=
    .var_start isSort_star hqx hv_notin
  have hqx₂ :
      Derivable Δ (⟨v, (Expr.var q).app x⟩ :: ⟨q, S.arrow .star⟩ :: Γ)
        ((Expr.var q).app x) .star :=
    hqx.weaken_ctx isSort_star hqx hv_notin
  have hinner :
      Derivable Δ (⟨q, S.arrow .star⟩ :: Γ)
        (.lam v ((Expr.var q).app x) (.var v))
        (.pi v ((Expr.var q).app x) ((Expr.var q).app x)) :=
    .abst isSort_star isSort_star hqx hqx₂ hv
  have hinner_ty :
      Derivable Δ (⟨q, S.arrow .star⟩ :: Γ)
        (.pi v ((Expr.var q).app x) ((Expr.var q).app x)) .star :=
    .form isSort_star isSort_star hqx hqx₂
  have houter :
      Derivable Δ Γ
        (.lam q (S.arrow .star) (.lam v ((Expr.var q).app x) (.var v)))
        (.pi q (S.arrow .star) (.pi v ((Expr.var q).app x) ((Expr.var q).app x))) :=
    .abst isSort_box isSort_star hPred hinner_ty hinner
  let p := ((S.app x).app x).freshVar
  let u := ((Expr.var p).app x).freshVar
  have hp_x : p ∉ x.freeVars := fun hm ↦
    ((S.app x).app x).not_mem_freeVars_freshVar (by simp [p, hm])
  have hup : u ≠ p := by
    have hp_mem : p ∈ ((Expr.var p).app x).freeVars := by simp
    have hle : p ≤ ((Expr.var p).app x).maxFreeVar := Expr.le_maxFreeVar_of_mem_freeVars hp_mem
    exact Nat.ne_of_gt (Nat.lt_succ_of_le hle)
  have hα_term :
      AlphaEq
        (.lam q (S.arrow .star) (.lam v ((Expr.var q).app x) (.var v)))
        (.lam p (S.arrow .star) (.lam u ((Expr.var p).app x) (.var u))) := by
    obtain ⟨w, hw⟩ := exists_fresh_var (q :: p :: v :: u :: (x.freeVars ++
      ((Expr.lam v ((Expr.var q).app x) (.var v)).freeVars ++
       (Expr.lam u ((Expr.var p).app x) (.var u)).freeVars)))
    have hw_lam :
        w ∉ q :: p ::
          ((Expr.lam v ((Expr.var q).app x) (.var v)).freeVars ++
           (Expr.lam u ((Expr.var p).app x) (.var u)).freeVars) := by
      intro hm
      apply hw
      simp only [List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | rfl | hm | hm
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm)))))
    have hwx : w ∉ x.freeVars := fun hm ↦ hw (by simp [hm])
    have hwv : w ≠ v := fun heq ↦ hw (by simp [heq])
    have hwu : w ≠ u := fun heq ↦ hw (by simp [heq])
    refine alphaEq_lam_of_fresh (AlphaEq.refl _) hw_lam ?_
    simp only [swapVar_def, Expr.perm_lam, Expr.perm_app, Expr.perm_var,
      Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hvq hwv.symm,
      Equiv.swap_apply_of_ne_of_ne hup hwu.symm]
    have hdom :
        AlphaEq ((Expr.var w).app (x.perm (Equiv.swap q w)))
          ((Expr.var w).app (x.perm (Equiv.swap p w))) :=
      .app (.var w) (AlphaEq.trans (alphaEq_swapVar_of_fresh hq_x hwx)
        (alphaEq_swapVar_of_fresh hp_x hwx).symm)
    obtain ⟨z, hz⟩ := exists_fresh_var (v :: u :: ((Expr.var v).freeVars ++ (Expr.var u).freeVars))
    refine alphaEq_lam_of_fresh hdom hz ?_
    simp only [swapVar_def, Expr.perm_var, Equiv.swap_apply_left]
    exact .var z
  have hα_inner :
      AlphaEq
        (.pi v ((Expr.var q).app x) ((Expr.var q).app x))
        (((Expr.var q).app x).arrow ((Expr.var q).app x)) := by
    rw [Expr.arrow_def]
    set k := ((Expr.var q).app x).freshVar
    obtain ⟨z, hz⟩ := exists_fresh_var
      (v :: k :: (((Expr.var q).app x).freeVars ++ ((Expr.var q).app x).freeVars))
    have hzqx : z ∉ ((Expr.var q).app x).freeVars := fun hm ↦
      hz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))
    have hvqx : v ∉ ((Expr.var q).app x).freeVars := by
      simp [hvq, hv_x]
    have hkqx : k ∉ ((Expr.var q).app x).freeVars :=
      ((Expr.var q).app x).not_mem_freeVars_freshVar
    refine alphaEq_pi_of_fresh (AlphaEq.refl _) hz ?_
    exact AlphaEq.trans
      (alphaEq_swapVar_of_fresh hvqx hzqx)
      (alphaEq_swapVar_of_fresh hkqx hzqx).symm
  have hα_pi_arrow :
      AlphaEq
        (.pi q (S.arrow .star) (.pi v ((Expr.var q).app x) ((Expr.var q).app x)))
        (.pi q (S.arrow .star) (((Expr.var q).app x).arrow ((Expr.var q).app x))) := by
    obtain ⟨w, hw⟩ := exists_fresh_var (q :: q ::
      ((Expr.pi v ((Expr.var q).app x) ((Expr.var q).app x)).freeVars ++
       (((Expr.var q).app x).arrow ((Expr.var q).app x)).freeVars))
    refine alphaEq_pi_of_fresh (AlphaEq.refl _) hw ?_
    exact AlphaEq.swapVar_congr q w hα_inner
  have hα_ty :
      AlphaEq
        (.pi q (S.arrow .star) (.pi v ((Expr.var q).app x) ((Expr.var q).app x)))
        (S.leibnizEq x x) :=
    AlphaEq.trans hα_pi_arrow (alphaEq_leibnizEq_fresh hq_x hq_x)
  exact .alpha houter (by rw [Expr.leibnizRefl_def]; exact hα_term) hα_ty

/-- Object-level Leibniz equality elimination (substitutivity) in full $\lambda D$: from
$\Delta; \Gamma \vdash M : \mathrm{Eq}_{\lambda D}(S, x, y)$,
$\Delta; \Gamma \vdash P : (S \to *)$, and $\Delta; \Gamma \vdash N : P\,x$, derive
$\Delta; \Gamma \vdash (M\,P)\,N : P\,y$. -/
theorem Derivable.leibnizEq_elim {Δ : List Def} {Γ : List Decl} {S x y P M N : Expr}
    (heq : Derivable Δ Γ M (S.leibnizEq x y))
    (hP : Derivable Δ Γ P (S.arrow .star))
    (hN : Derivable Δ Γ N (.app P x)) :
    Derivable Δ Γ (.app (.app M P) N) (.app P y) := by
  let p := ((S.app x).app y).freshVar
  have happ :
      Derivable Δ Γ (.app M P)
        (subst p P (((Expr.var p).app x).arrow ((Expr.var p).app y))) :=
    FullDerivable.appl heq hP
  have hp_x : ¬ x.FreeVar p := fun hm ↦
    ((S.app x).app y).not_mem_freeVars_freshVar (by
      rw [Expr.freeVar_iff] at hm
      simp [p, hm])
  have hp_y : ¬ y.FreeVar p := fun hm ↦
    ((S.app x).app y).not_mem_freeVars_freshVar (by
      rw [Expr.freeVar_iff] at hm
      simp [p, hm])
  have hα_sub :
      AlphaEq
        (subst p P (((Expr.var p).app x).arrow ((Expr.var p).app y)))
        ((Expr.app P x).arrow (Expr.app P y)) := by
    refine AlphaEq.trans (alphaEq_subst_arrow p P ((Expr.var p).app x) ((Expr.var p).app y)) ?_
    simp only [subst_app, subst_var_self]
    exact alphaEq_arrow_congr
      (.app (AlphaEq.refl P) (subst_of_not_freeVar hp_x))
      (.app (AlphaEq.refl P) (subst_of_not_freeVar hp_y))
  have happ' : Derivable Δ Γ (.app M P) ((Expr.app P x).arrow (Expr.app P y)) :=
    .alpha happ (AlphaEq.refl _) hα_sub
  exact FullDerivable.arrow_elim happ' hN

end LeibnizEquality

section BoundaryChecks

example : Derivable [] [] .star .box :=
  .sort (.nil .nil)

example : Derivable [] [⟨0, .star⟩] (.var 0) .star :=
  Derivable.var_start isSort_box (.sort (.nil .nil)) (by simp)

example : ¬ Derivable [] [] (.var 0) .star :=
  Derivable.not_derivable_empty_var [] 0 .star

example : ¬ Derivable [] [] .star .star :=
  not_fullDerivable_star_star []

example : (⟨[], [], .star, .box⟩ : Judgement).IsDerivable :=
  FullDerivable.sort (.nil .nil)

example : ¬ (⟨[], [], .var 0, .star⟩ : Judgement).IsDerivable :=
  Derivable.not_derivable_empty_var [] 0 .star

example : FlagDeriv [] [] [.openFlag ⟨0, .star⟩, .step ⟨.var 0, .star⟩, .closeFlag] := by
  have hstar : Derivable [] [] .star .box := .sort (.nil .nil)
  have hx : Derivable [] [⟨0, .star⟩] (.var 0) .star :=
    Derivable.var_start isSort_box hstar (by simp)
  exact .openFlag isSort_box hstar (by simp)
    (.step hx (.closeFlag hx.isLegalCtx (.nil (.nil .nil))))

example : ¬ FlagDeriv [] [] [.step ⟨.var 0, .star⟩] :=
  fun h ↦ Derivable.not_derivable_empty_var [] 0 .star h.derivable

example : ¬ FlagDeriv [] [⟨0, .star⟩] [.openFlag ⟨0, .star⟩] := by
  intro h
  cases h with
  | openFlag _ _ hfresh _ => exact hfresh (by simp)

example : ¬ FlagDeriv [] [⟨0, .var 99⟩] [.closeFlag] := by
  intro h
  obtain ⟨_, ⟨_, _, hvar⟩, _⟩ := h.isLegalCtx.cons_inv
  exact Derivable.not_derivable_empty_var [] 99 _ hvar

example : ¬ FlagDeriv [] [⟨0, .var 99⟩] [] := by
  intro h
  obtain ⟨_, ⟨_, _, hvar⟩, _⟩ := h.isLegalCtx.cons_inv
  exact Derivable.not_derivable_empty_var [] 99 _ hvar

example :
    let Γ : List Decl := [⟨2, .var 0⟩, ⟨1, .var 0⟩, ⟨0, .star⟩]
    Derivable [] Γ ((Expr.var 0).leibnizEq (.var 1) (.var 2)) .star := by
  intro Γ
  have hstar : Derivable [] [] .star .box := .sort (.nil .nil)
  have hctx0 : IsLegalCtx [] [⟨0, .star⟩] := .cons isSort_box hstar (by simp)
  have hS0 : Derivable [] [⟨0, .star⟩] (.var 0) .star := .var hctx0 List.mem_cons_self
  have hctx1 : IsLegalCtx [] [⟨1, .var 0⟩, ⟨0, .star⟩] := .cons isSort_star hS0 (by simp)
  have hctx2 : IsLegalCtx [] Γ := by
    refine .cons isSort_star ?_ (by simp)
    exact hS0.weaken_ctx isSort_star hS0 (by simp)
  have hS : Derivable [] Γ (.var 0) .star := .var hctx2 (by simp [Γ])
  have hx : Derivable [] Γ (.var 1) (.var 0) := .var hctx2 (by simp [Γ])
  have hy : Derivable [] Γ (.var 2) (.var 0) := .var hctx2 (by simp [Γ])
  exact Derivable.leibnizEq_intro hS hx hy

example :
    let Γ : List Decl := [⟨2, .star⟩, ⟨1, .var 0⟩, ⟨0, .star⟩]
    Derivable [] Γ ((Expr.var 0).leibnizRefl (.var 1))
      ((Expr.var 0).leibnizEq (.var 1) (.var 1)) := by
  intro Γ
  have hstar : Derivable [] [] .star .box := .sort (.nil .nil)
  have hctx0 : IsLegalCtx [] [⟨0, .star⟩] := .cons isSort_box hstar (by simp)
  have hS0 : Derivable [] [⟨0, .star⟩] (.var 0) .star := .var hctx0 List.mem_cons_self
  have hctx1 : IsLegalCtx [] [⟨1, .var 0⟩, ⟨0, .star⟩] := .cons isSort_star hS0 (by simp)
  have hctx2 : IsLegalCtx [] Γ := .cons isSort_box (.sort hctx1) (by simp)
  have hS : Derivable [] Γ (.var 0) .star := .var hctx2 (by simp [Γ])
  have hx : Derivable [] Γ (.var 1) (.var 0) := .var hctx2 (by simp [Γ])
  exact Derivable.leibnizRefl_intro hS hx

example :
    let eqTy := (Expr.var 0).leibnizEq (.var 1) (.var 2)
    let predTy := (Expr.var 0).arrow .star
    let Γ : List Decl :=
      [⟨5, .app (.var 4) (.var 1)⟩, ⟨4, predTy⟩, ⟨3, eqTy⟩,
       ⟨2, .var 0⟩, ⟨1, .var 0⟩, ⟨0, .star⟩]
    Derivable [] Γ (.app (.app (.var 3) (.var 4)) (.var 5)) (.app (.var 4) (.var 2)) := by
  intro eqTy predTy Γ
  let Γ₂ : List Decl := [⟨2, .var 0⟩, ⟨1, .var 0⟩, ⟨0, .star⟩]
  have hstar : Derivable [] [] .star .box := .sort (.nil .nil)
  have hctx0 : IsLegalCtx [] [⟨0, .star⟩] := .cons isSort_box hstar (by simp)
  have hS0 : Derivable [] [⟨0, .star⟩] (.var 0) .star := .var hctx0 List.mem_cons_self
  have hctx2 : IsLegalCtx [] Γ₂ :=
    .cons isSort_star (hS0.weaken_ctx isSort_star hS0 (by simp)) (by simp)
  have hS2 : Derivable [] Γ₂ (.var 0) .star := .var hctx2 (by simp [Γ₂])
  have hx2 : Derivable [] Γ₂ (.var 1) (.var 0) := .var hctx2 (by simp [Γ₂])
  have hy2 : Derivable [] Γ₂ (.var 2) (.var 0) := .var hctx2 (by simp [Γ₂])
  have heqTy2 : Derivable [] Γ₂ eqTy .star := Derivable.leibnizEq_intro hS2 hx2 hy2
  have hctx3 : IsLegalCtx [] (⟨3, eqTy⟩ :: Γ₂) := .cons isSort_star heqTy2 (by simp [Γ₂])
  have hS3 : Derivable [] (⟨3, eqTy⟩ :: Γ₂) (.var 0) .star := .var hctx3 (by simp [Γ₂])
  have hpredTy3 : Derivable [] (⟨3, eqTy⟩ :: Γ₂) predTy .box :=
    FullDerivable.arrow_intro isSort_star isSort_box hS3 (.sort hctx3)
  have hctx4 : IsLegalCtx [] (⟨4, predTy⟩ :: ⟨3, eqTy⟩ :: Γ₂) :=
    .cons isSort_box hpredTy3 (by simp [Γ₂])
  have hx4 : Derivable [] (⟨4, predTy⟩ :: ⟨3, eqTy⟩ :: Γ₂) (.var 1) (.var 0) :=
    .var hctx4 (by simp [Γ₂])
  have hP4 : Derivable [] (⟨4, predTy⟩ :: ⟨3, eqTy⟩ :: Γ₂) (.var 4) predTy :=
    .var hctx4 (by simp)
  have hPx4 : Derivable [] (⟨4, predTy⟩ :: ⟨3, eqTy⟩ :: Γ₂) (.app (.var 4) (.var 1)) .star :=
    FullDerivable.arrow_elim hP4 hx4
  have hctx5 : IsLegalCtx [] Γ := .cons isSort_star hPx4 (by simp)
  have heq : Derivable [] Γ (.var 3) eqTy := .var hctx5 (by simp [Γ])
  have hP : Derivable [] Γ (.var 4) predTy := .var hctx5 (by simp [Γ])
  have hN : Derivable [] Γ (.var 5) (.app (.var 4) (.var 1)) := .var hctx5 (by simp [Γ])
  exact Derivable.leibnizEq_elim heq hP hN

end BoundaryChecks

end PaperLib.LambdaD
