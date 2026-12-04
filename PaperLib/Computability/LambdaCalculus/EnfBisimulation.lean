/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.Order.Bounds.Defs
public import PaperLib.Computability.LambdaCalculus.CallByValue.Reduction

/-!
# Eager Normal-Form Bisimulation for Call-by-Value Lambda Calculus

This module formalizes Lassen's eager normal-form ($\mathrm{enf}$) bisimulation and
$\mathrm{enf}$-bisimilarity on the untyped call-by-value $\lambda$-calculus over an arbitrary
infinite variable type `Var : Type u` with decidable equality. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

It establishes closure laws, the greatest-bisimulation characterization, permutation equivariance,
$\alpha$-invariance, equivalence of existential and universal freshness, equivalence relation
properties, invariance under CBV reduction, inversion on values and stuck terms, and non-trivial
positive and negative separation witnesses.

## Main definitions

* `LambdaCalculus.CBV.IsEnfBisimulation`: predicate asserting that a triple `(R_M, R_V, R_K)` of
  binary relations on terms, values, and evaluation contexts is an eager normal-form bisimulation.
* `LambdaCalculus.CBV.EnfBisimM`, `LambdaCalculus.CBV.EnfBisimV`, `LambdaCalculus.CBV.EnfBisimK`:
  coinductive eager normal-form bisimilarity on terms, values, and evaluation contexts.
* `LambdaCalculus.CBV.enfBisimRelM`, `LambdaCalculus.CBV.enfBisimRelV`,
  `LambdaCalculus.CBV.enfBisimRelK`: eager normal-form bisimilarity packaged as `SetRel`s.

## Main results

* `LambdaCalculus.CBV.isEnfBisimulation_id`, `LambdaCalculus.CBV.IsEnfBisimulation.inv`,
  `LambdaCalculus.CBV.IsEnfBisimulation.union`, `LambdaCalculus.CBV.isEnfBisimulation_iUnion`,
  `LambdaCalculus.CBV.IsEnfBisimulation.permAlphaClosure`: closure of `IsEnfBisimulation` under
  identity, inversion, binary and indexed unions, and simultaneous permutation and
  $\alpha$-equivalence closure.
* `LambdaCalculus.CBV.isEnfBisimulation_enfBisim`,
  `LambdaCalculus.CBV.IsEnfBisimulation.subset_enfBisim`,
  `LambdaCalculus.CBV.isGreatest_isEnfBisimulation`: coinduction principle and greatest
  $\mathrm{enf}$-bisimulation characterization.
* `LambdaCalculus.CBV.EnfBisimM.perm`, `LambdaCalculus.CBV.EnfBisimM.alpha_congr`,
  `LambdaCalculus.CBV.EnfBisimV.iff_forall_fresh`, `LambdaCalculus.CBV.EnfBisimK.iff_forall_fresh`:
  permutation equivariance, $\alpha$-compatibility, and equivalence of existential and universal
  freshness.
* `LambdaCalculus.CBV.equivalence_enfBisimM`, `LambdaCalculus.CBV.equivalence_enfBisimV`,
  `LambdaCalculus.CBV.equivalence_enfBisimK`, `LambdaCalculus.CBV.Term.EquivAlpha.enfBisimM`:
  equivalence-relation structure and inclusion of cofinite $\alpha$-equivalence.
* `LambdaCalculus.CBV.EnfBisimM.diverges_iff`, `LambdaCalculus.CBV.EnfBisimM.of_steps_left`,
  `LambdaCalculus.CBV.EnfBisimM.val_iff`, `LambdaCalculus.CBV.EnfBisimM.stuck_iff`,
  `LambdaCalculus.CBV.omega_enfBisimM`, `LambdaCalculus.CBV.idTerm_enfBisimM_etaBeta`,
  `LambdaCalculus.CBV.not_enfBisimM_idTerm_omega`: semantic invariance, inversion laws, and
  canonical positive and negative witnesses.

## References

* S. B. Lassen, *Eager Normal Form Bisimulation*, Proceedings of the 20th Annual IEEE Symposium
  on Logic in Computer Science (LICS 2005), pp. 345–354, `doi:10.1109/LICS.2005.15`.
* S. B. Lassen and P. B. Levy, *Typed Normal Form Bisimulation*, Computer Science Logic
  (CSL 2007), LNCS vol. 4646, Springer, 2007, pp. 283–297,
  `doi:10.1007/978-3-540-74915-8_23`.
* D. Sangiorgi, N. Kobayashi, and E. Sumii, *Logical Bisimulations and Functional Languages*,
  Fundamentals of Software Engineering (FSEN 2007), LNCS vol. 4767, Springer, 2007, pp. 364–379,
  `doi:10.1007/978-3-540-75698-9_24`.

## Tags

lambda calculus, call-by-value, normal-form bisimulation, coinduction, operational semantics
-/

public section

namespace LambdaCalculus.CBV

universe u

variable {Var : Type u} [DecidableEq Var] [Infinite Var]

/-! ### 1. Definition of Eager Normal-Form Bisimulation -/

/-- A triple `(R_M, R_V, R_K)` of binary relations on terms, values, and evaluation contexts is an
*eager normal-form (enf) bisimulation* (Lassen) if:
1. every `(M₁, M₂) ∈ R_M` either diverges on both sides, converges to stuck calls
   $E_1[x\,V_1], E_2[x\,V_2]$ with `(V₁, V₂) ∈ R_V` and `(E₁, E₂) ∈ R_K`, or converges to values
   $V_1, V_2$ with `(V₁, V₂) ∈ R_V`;
2. every `(V₁, V₂) ∈ R_V` satisfies `(V₁ x, V₂ x) ∈ R_M` for some fresh variable $x$;
3. every `(E₁, E₂) ∈ R_K` satisfies `(E₁[x], E₂[x]) ∈ R_M` for some fresh variable $x$. -/
def IsEnfBisimulation (R_M : SetRel (Term Var) (Term Var)) (R_V : SetRel (Val Var) (Val Var))
    (R_K : SetRel (EvalCtx Var) (EvalCtx Var)) : Prop :=
  (∀ M₁ M₂, (M₁, M₂) ∈ R_M →
    (Diverges M₁ ∧ Diverges M₂) ∨
    (∃ (x : Var) (V₁ V₂ : Val Var) (E₁ E₂ : EvalCtx Var),
      ConvergesTo M₁ (E₁.plug (.app (.var x) V₁.toTerm)) ∧
      ConvergesTo M₂ (E₂.plug (.app (.var x) V₂.toTerm)) ∧
      (V₁, V₂) ∈ R_V ∧ (E₁, E₂) ∈ R_K) ∨
    (∃ V₁ V₂ : Val Var,
      ConvergesTo M₁ V₁.toTerm ∧ ConvergesTo M₂ V₂.toTerm ∧ (V₁, V₂) ∈ R_V)) ∧
  (∀ V₁ V₂, (V₁, V₂) ∈ R_V →
    ∃ x : Var, x ∉ V₁.fv ∧ x ∉ V₂.fv ∧
      (.app V₁.toTerm (.var x), .app V₂.toTerm (.var x)) ∈ R_M) ∧
  (∀ E₁ E₂, (E₁, E₂) ∈ R_K →
    ∃ x : Var, x ∉ E₁.fv ∧ x ∉ E₂.fv ∧
      (E₁.plug (.var x), E₂.plug (.var x)) ∈ R_M)

/-- Definitional expansion of `IsEnfBisimulation`. -/
lemma isEnfBisimulation_def (R_M : SetRel (Term Var) (Term Var))
    (R_V : SetRel (Val Var) (Val Var)) (R_K : SetRel (EvalCtx Var) (EvalCtx Var)) :
    IsEnfBisimulation R_M R_V R_K =
      ((∀ M₁ M₂, (M₁, M₂) ∈ R_M →
        (Diverges M₁ ∧ Diverges M₂) ∨
        (∃ (x : Var) (V₁ V₂ : Val Var) (E₁ E₂ : EvalCtx Var),
          ConvergesTo M₁ (E₁.plug (.app (.var x) V₁.toTerm)) ∧
          ConvergesTo M₂ (E₂.plug (.app (.var x) V₂.toTerm)) ∧
          (V₁, V₂) ∈ R_V ∧ (E₁, E₂) ∈ R_K) ∨
        (∃ V₁ V₂ : Val Var,
          ConvergesTo M₁ V₁.toTerm ∧ ConvergesTo M₂ V₂.toTerm ∧ (V₁, V₂) ∈ R_V)) ∧
      (∀ V₁ V₂, (V₁, V₂) ∈ R_V →
        ∃ x : Var, x ∉ V₁.fv ∧ x ∉ V₂.fv ∧
          (.app V₁.toTerm (.var x), .app V₂.toTerm (.var x)) ∈ R_M) ∧
      (∀ E₁ E₂, (E₁, E₂) ∈ R_K →
        ∃ x : Var, x ∉ E₁.fv ∧ x ∉ E₂.fv ∧
          (E₁.plug (.var x), E₂.plug (.var x)) ∈ R_M)) := by rfl

/-- Unfolding characterization of `IsEnfBisimulation`. -/
theorem isEnfBisimulation_iff {R_M : SetRel (Term Var) (Term Var)}
    {R_V : SetRel (Val Var) (Val Var)} {R_K : SetRel (EvalCtx Var) (EvalCtx Var)} :
    IsEnfBisimulation R_M R_V R_K ↔
      (∀ M₁ M₂, (M₁, M₂) ∈ R_M →
        (Diverges M₁ ∧ Diverges M₂) ∨
        (∃ (x : Var) (V₁ V₂ : Val Var) (E₁ E₂ : EvalCtx Var),
          ConvergesTo M₁ (E₁.plug (.app (.var x) V₁.toTerm)) ∧
          ConvergesTo M₂ (E₂.plug (.app (.var x) V₂.toTerm)) ∧
          (V₁, V₂) ∈ R_V ∧ (E₁, E₂) ∈ R_K) ∨
        (∃ V₁ V₂ : Val Var,
          ConvergesTo M₁ V₁.toTerm ∧ ConvergesTo M₂ V₂.toTerm ∧ (V₁, V₂) ∈ R_V)) ∧
      (∀ V₁ V₂, (V₁, V₂) ∈ R_V →
        ∃ x : Var, x ∉ V₁.fv ∧ x ∉ V₂.fv ∧
          (.app V₁.toTerm (.var x), .app V₂.toTerm (.var x)) ∈ R_M) ∧
      (∀ E₁ E₂, (E₁, E₂) ∈ R_K →
        ∃ x : Var, x ∉ E₁.fv ∧ x ∉ E₂.fv ∧
          (E₁.plug (.var x), E₂.plug (.var x)) ∈ R_M) := Iff.rfl

/-- Eager normal-form bisimilarity on terms. -/
def EnfBisimM (M₁ M₂ : Term Var) : Prop :=
  ∃ R_M R_V R_K, IsEnfBisimulation R_M R_V R_K ∧ (M₁, M₂) ∈ R_M

/-- Eager normal-form bisimilarity on values. -/
def EnfBisimV (V₁ V₂ : Val Var) : Prop :=
  ∃ R_M R_V R_K, IsEnfBisimulation R_M R_V R_K ∧ (V₁, V₂) ∈ R_V

/-- Eager normal-form bisimilarity on evaluation contexts. -/
def EnfBisimK (E₁ E₂ : EvalCtx Var) : Prop :=
  ∃ R_M R_V R_K, IsEnfBisimulation R_M R_V R_K ∧ (E₁, E₂) ∈ R_K

/-- Eager normal-form bisimilarity on terms as a `SetRel`. -/
def enfBisimRelM : SetRel (Term Var) (Term Var) := {p | EnfBisimM p.1 p.2}

/-- Eager normal-form bisimilarity on values as a `SetRel`. -/
def enfBisimRelV : SetRel (Val Var) (Val Var) := {p | EnfBisimV p.1 p.2}

/-- Eager normal-form bisimilarity on evaluation contexts as a `SetRel`. -/
def enfBisimRelK : SetRel (EvalCtx Var) (EvalCtx Var) := {p | EnfBisimK p.1 p.2}

/-- Definitional expansion of `EnfBisimM`. -/
lemma enfBisimM_def (M₁ M₂ : Term Var) :
    EnfBisimM M₁ M₂ = (∃ R_M R_V R_K, IsEnfBisimulation R_M R_V R_K ∧ (M₁, M₂) ∈ R_M) := by rfl

/-- Unfolding characterization of `EnfBisimM`. -/
theorem enfBisimM_iff {M₁ M₂ : Term Var} :
    EnfBisimM M₁ M₂ ↔ ∃ R_M R_V R_K, IsEnfBisimulation R_M R_V R_K ∧ (M₁, M₂) ∈ R_M := Iff.rfl

/-- Definitional expansion of `EnfBisimV`. -/
lemma enfBisimV_def (V₁ V₂ : Val Var) :
    EnfBisimV V₁ V₂ = (∃ R_M R_V R_K, IsEnfBisimulation R_M R_V R_K ∧ (V₁, V₂) ∈ R_V) := by rfl

/-- Unfolding characterization of `EnfBisimV`. -/
theorem enfBisimV_iff {V₁ V₂ : Val Var} :
    EnfBisimV V₁ V₂ ↔ ∃ R_M R_V R_K, IsEnfBisimulation R_M R_V R_K ∧ (V₁, V₂) ∈ R_V := Iff.rfl

/-- Definitional expansion of `EnfBisimK`. -/
lemma enfBisimK_def (E₁ E₂ : EvalCtx Var) :
    EnfBisimK E₁ E₂ = (∃ R_M R_V R_K, IsEnfBisimulation R_M R_V R_K ∧ (E₁, E₂) ∈ R_K) := by rfl

/-- Unfolding characterization of `EnfBisimK`. -/
theorem enfBisimK_iff {E₁ E₂ : EvalCtx Var} :
    EnfBisimK E₁ E₂ ↔ ∃ R_M R_V R_K, IsEnfBisimulation R_M R_V R_K ∧ (E₁, E₂) ∈ R_K := Iff.rfl

/-- Definitional expansion of `enfBisimRelM`. -/
lemma enfBisimRelM_def :
    (enfBisimRelM : SetRel (Term Var) (Term Var)) = {p | EnfBisimM p.1 p.2} := by rfl

/-- Membership characterization of `enfBisimRelM`. -/
@[simp]
theorem mem_enfBisimRelM_iff {M₁ M₂ : Term Var} :
    (M₁, M₂) ∈ enfBisimRelM ↔ EnfBisimM M₁ M₂ := Iff.rfl

/-- Definitional expansion of `enfBisimRelV`. -/
lemma enfBisimRelV_def :
    (enfBisimRelV : SetRel (Val Var) (Val Var)) = {p | EnfBisimV p.1 p.2} := by rfl

/-- Membership characterization of `enfBisimRelV`. -/
@[simp]
theorem mem_enfBisimRelV_iff {V₁ V₂ : Val Var} :
    (V₁, V₂) ∈ enfBisimRelV ↔ EnfBisimV V₁ V₂ := Iff.rfl

/-- Definitional expansion of `enfBisimRelK`. -/
lemma enfBisimRelK_def :
    (enfBisimRelK : SetRel (EvalCtx Var) (EvalCtx Var)) = {p | EnfBisimK p.1 p.2} := by rfl

/-- Membership characterization of `enfBisimRelK`. -/
@[simp]
theorem mem_enfBisimRelK_iff {E₁ E₂ : EvalCtx Var} :
    (E₁, E₂) ∈ enfBisimRelK ↔ EnfBisimK E₁ E₂ := Iff.rfl

private theorem not_convergesTo_of_diverges {M N : Term Var}
    (hdiv : Diverges M) (hconv : ConvergesTo M N) : False :=
  (diverges_iff_not_exists_convergesTo M).mp hdiv ⟨N, hconv⟩

omit [DecidableEq Var] [Infinite Var] in
private theorem val_ne_stuck {V W : Val Var} {E : EvalCtx Var} {x : Var}
    (h : V.toTerm = E.plug (.app (.var x) W.toTerm)) : False :=
  Term.not_isStuck_of_isVal (Term.isVal_toTerm V) ((Term.isStuck_def _).mpr ⟨E, x, W, h⟩)

/-! ### 2. Closure Properties and Greatest Enf-Bisimulation -/

/-- The identity triple is an eager normal-form bisimulation. -/
theorem isEnfBisimulation_id :
    IsEnfBisimulation (SetRel.id : SetRel (Term Var) (Term Var)) SetRel.id SetRel.id := by
  refine ⟨?_, ?_, ?_⟩
  · rintro M _ rfl
    by_cases hdiv : Diverges M
    · exact Or.inl ⟨hdiv, hdiv⟩
    · have hex : ∃ M', ConvergesTo M M' := by
        by_contra hnot; exact hdiv ((diverges_iff_not_exists_convergesTo M).mpr hnot)
      rcases hex with ⟨M', hconv⟩
      rcases (Term.isEnf_def M').mp ((convergesTo_def M M').mp hconv).2 with hval | hstuck
      · rcases (Term.isVal_def M').mp hval with ⟨V, rfl⟩
        exact Or.inr (Or.inr ⟨V, V, hconv, hconv, rfl⟩)
      · rcases (Term.isStuck_def M').mp hstuck with ⟨E, x, V, rfl⟩
        exact Or.inr (Or.inl ⟨x, V, V, E, E, hconv, hconv, rfl, rfl⟩)
  · rintro V _ rfl; obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset V.fv; exact ⟨x, hx, hx, rfl⟩
  · rintro E _ rfl; obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset E.fv; exact ⟨x, hx, hx, rfl⟩

/-- Reversing all three relations preserves `IsEnfBisimulation`. -/
theorem IsEnfBisimulation.inv {R_M : SetRel (Term Var) (Term Var)}
    {R_V : SetRel (Val Var) (Val Var)} {R_K : SetRel (EvalCtx Var) (EvalCtx Var)}
    (hR : IsEnfBisimulation R_M R_V R_K) :
    IsEnfBisimulation R_M.inv R_V.inv R_K.inv := by
  refine ⟨?_, ?_, ?_⟩
  · intro M₁ M₂ hM
    rcases hR.1 M₂ M₁ hM with ⟨h₁, h₂⟩ | ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂, hV, hE⟩ |
      ⟨V₁, V₂, hc₁, hc₂, hV⟩
    · exact Or.inl ⟨h₂, h₁⟩
    · exact Or.inr (Or.inl ⟨x, V₂, V₁, E₂, E₁, hc₂, hc₁, hV, hE⟩)
    · exact Or.inr (Or.inr ⟨V₂, V₁, hc₂, hc₁, hV⟩)
  · intro V₁ V₂ hV
    rcases hR.2.1 V₂ V₁ hV with ⟨x, hx₂, hx₁, hM⟩; exact ⟨x, hx₁, hx₂, hM⟩
  · intro E₁ E₂ hE
    rcases hR.2.2 E₂ E₁ hE with ⟨x, hx₂, hx₁, hM⟩; exact ⟨x, hx₁, hx₂, hM⟩

/-- Componentwise binary union preserves `IsEnfBisimulation`. -/
theorem IsEnfBisimulation.union {R_M₁ R_M₂ : SetRel (Term Var) (Term Var)}
    {R_V₁ R_V₂ : SetRel (Val Var) (Val Var)} {R_K₁ R_K₂ : SetRel (EvalCtx Var) (EvalCtx Var)}
    (h₁ : IsEnfBisimulation R_M₁ R_V₁ R_K₁) (h₂ : IsEnfBisimulation R_M₂ R_V₂ R_K₂) :
    IsEnfBisimulation (R_M₁ ∪ R_M₂) (R_V₁ ∪ R_V₂) (R_K₁ ∪ R_K₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro M₁ M₂ (hM | hM)
    · rcases h₁.1 M₁ M₂ hM with hd | ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂, hV, hE⟩ |
        ⟨V₁, V₂, hc₁, hc₂, hV⟩
      · exact Or.inl hd
      · exact Or.inr (Or.inl ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂, Or.inl hV, Or.inl hE⟩)
      · exact Or.inr (Or.inr ⟨V₁, V₂, hc₁, hc₂, Or.inl hV⟩)
    · rcases h₂.1 M₁ M₂ hM with hd | ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂, hV, hE⟩ |
        ⟨V₁, V₂, hc₁, hc₂, hV⟩
      · exact Or.inl hd
      · exact Or.inr (Or.inl ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂, Or.inr hV, Or.inr hE⟩)
      · exact Or.inr (Or.inr ⟨V₁, V₂, hc₁, hc₂, Or.inr hV⟩)
  · rintro V₁ V₂ (hV | hV)
    · rcases h₁.2.1 V₁ V₂ hV with ⟨x, hx₁, hx₂, hM⟩; exact ⟨x, hx₁, hx₂, Or.inl hM⟩
    · rcases h₂.2.1 V₁ V₂ hV with ⟨x, hx₁, hx₂, hM⟩; exact ⟨x, hx₁, hx₂, Or.inr hM⟩
  · rintro E₁ E₂ (hE | hE)
    · rcases h₁.2.2 E₁ E₂ hE with ⟨x, hx₁, hx₂, hM⟩; exact ⟨x, hx₁, hx₂, Or.inl hM⟩
    · rcases h₂.2.2 E₁ E₂ hE with ⟨x, hx₁, hx₂, hM⟩; exact ⟨x, hx₁, hx₂, Or.inr hM⟩

/-- Componentwise arbitrary indexed union preserves `IsEnfBisimulation`. -/
theorem isEnfBisimulation_iUnion {ι : Type*} {R_M : ι → SetRel (Term Var) (Term Var)}
    {R_V : ι → SetRel (Val Var) (Val Var)} {R_K : ι → SetRel (EvalCtx Var) (EvalCtx Var)}
    (h : ∀ i, IsEnfBisimulation (R_M i) (R_V i) (R_K i)) :
    IsEnfBisimulation (⋃ i, R_M i) (⋃ i, R_V i) (⋃ i, R_K i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M₁ M₂ hM
    rcases Set.mem_iUnion.mp hM with ⟨i, hMi⟩
    rcases (h i).1 M₁ M₂ hMi with hd | ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂, hV, hE⟩ |
      ⟨V₁, V₂, hc₁, hc₂, hV⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂,
        Set.mem_iUnion.mpr ⟨i, hV⟩, Set.mem_iUnion.mpr ⟨i, hE⟩⟩)
    · exact Or.inr (Or.inr ⟨V₁, V₂, hc₁, hc₂, Set.mem_iUnion.mpr ⟨i, hV⟩⟩)
  · intro V₁ V₂ hV
    rcases Set.mem_iUnion.mp hV with ⟨i, hVi⟩
    rcases (h i).2.1 V₁ V₂ hVi with ⟨x, hx₁, hx₂, hM⟩
    exact ⟨x, hx₁, hx₂, Set.mem_iUnion.mpr ⟨i, hM⟩⟩
  · intro E₁ E₂ hE
    rcases Set.mem_iUnion.mp hE with ⟨i, hEi⟩
    rcases (h i).2.2 E₁ E₂ hEi with ⟨x, hx₁, hx₂, hM⟩
    exact ⟨x, hx₁, hx₂, Set.mem_iUnion.mpr ⟨i, hM⟩⟩

private theorem convergesTo_stuck_perm_alpha (π : Equiv.Perm Var) {M M' : Term Var} {x : Var}
    {V : Val Var} {E : EvalCtx Var} (hα : (M.perm π).EquivAlpha M')
    (hc : ConvergesTo M (E.plug (.app (.var x) V.toTerm))) :
    ∃ (V' : Val Var) (E' : EvalCtx Var),
      ConvergesTo M' (E'.plug (.app (.var (π x)) V'.toTerm)) ∧
      (V.perm π).EquivAlpha V' ∧ (E.perm π).EquivAlpha E' := by
  rcases hc.perm π with ⟨N₁, hc₁, hN₁α⟩
  rcases hc₁.alpha hα with ⟨N₂, hc₂, hN₂α⟩
  have htot : ((E.perm π).plug (.app (.var (π x)) (V.perm π).toTerm)).EquivAlpha N₂ := by
    have hrew : (E.plug (.app (.var x) V.toTerm)).perm π =
        (E.perm π).plug (.app (.var (π x)) (V.perm π).toTerm) := by
      rw [← EvalCtx.plug_perm, Term.perm_app, Term.perm_var, Val.toTerm_perm]
    rw [← hrew]
    exact hN₁α.trans hN₂α
  rcases EvalCtx.equivAlpha_plug_inv htot with ⟨E', R', rfl, hEα, hRα⟩
  cases hRα with
  | app hvar hVα =>
    rw [Term.equivAlpha_var_left_iff] at hvar
    subst hvar
    rcases (Term.isVal_def _).mp (hVα.isVal_iff.mp (Term.isVal_toTerm _)) with ⟨V', rfl⟩
    exact ⟨V', E', hc₂, (Val.equivAlpha_def _ _).mpr hVα, hEα⟩

private theorem convergesTo_val_perm_alpha (π : Equiv.Perm Var) {M M' : Term Var} {V : Val Var}
    (hα : (M.perm π).EquivAlpha M') (hc : ConvergesTo M V.toTerm) :
    ∃ V' : Val Var, ConvergesTo M' V'.toTerm ∧ (V.perm π).EquivAlpha V' := by
  rcases hc.perm π with ⟨N₁, hc₁, hN₁α⟩
  rcases hc₁.alpha hα with ⟨N₂, hc₂, hN₂α⟩
  have htot : (V.perm π).toTerm.EquivAlpha N₂ := by
    rw [Val.toTerm_perm]
    exact hN₁α.trans hN₂α
  rcases (Term.isVal_def _).mp (htot.isVal_iff.mp (Term.isVal_toTerm _)) with ⟨V', rfl⟩
  exact ⟨V', hc₂, (Val.equivAlpha_def _ _).mpr htot⟩

/-- Closing any eager normal-form bisimulation simultaneously under bijective variable permutations
and cofinite $\alpha$-equivalence on both sides yields an eager normal-form bisimulation. -/
theorem IsEnfBisimulation.permAlphaClosure {R_M : SetRel (Term Var) (Term Var)}
    {R_V : SetRel (Val Var) (Val Var)} {R_K : SetRel (EvalCtx Var) (EvalCtx Var)}
    (hR : IsEnfBisimulation R_M R_V R_K) :
    IsEnfBisimulation
      {p | ∃ (π : Equiv.Perm Var) (M₁ M₂ : Term Var),
        (M₁, M₂) ∈ R_M ∧ (M₁.perm π).EquivAlpha p.1 ∧ (M₂.perm π).EquivAlpha p.2}
      {p | ∃ (π : Equiv.Perm Var) (V₁ V₂ : Val Var),
        (V₁, V₂) ∈ R_V ∧ (V₁.perm π).EquivAlpha p.1 ∧ (V₂.perm π).EquivAlpha p.2}
      {p | ∃ (π : Equiv.Perm Var) (E₁ E₂ : EvalCtx Var),
        (E₁, E₂) ∈ R_K ∧ (E₁.perm π).EquivAlpha p.1 ∧ (E₂.perm π).EquivAlpha p.2} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro M₁' M₂' ⟨π, M₁, M₂, hM, hα₁, hα₂⟩
    rcases hR.1 M₁ M₂ hM with ⟨hd₁, hd₂⟩ | ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂, hV, hE⟩ |
      ⟨V₁, V₂, hc₁, hc₂, hV⟩
    · exact Or.inl ⟨(hd₁.perm π).alpha hα₁, (hd₂.perm π).alpha hα₂⟩
    · rcases convergesTo_stuck_perm_alpha π hα₁ hc₁ with ⟨V₁', E₁', hc₁', hV₁α, hE₁α⟩
      rcases convergesTo_stuck_perm_alpha π hα₂ hc₂ with ⟨V₂', E₂', hc₂', hV₂α, hE₂α⟩
      exact Or.inr (Or.inl ⟨π x, V₁', V₂', E₁', E₂', hc₁', hc₂',
        ⟨π, V₁, V₂, hV, hV₁α, hV₂α⟩, ⟨π, E₁, E₂, hE, hE₁α, hE₂α⟩⟩)
    · rcases convergesTo_val_perm_alpha π hα₁ hc₁ with ⟨V₁', hc₁', hV₁α⟩
      rcases convergesTo_val_perm_alpha π hα₂ hc₂ with ⟨V₂', hc₂', hV₂α⟩
      exact Or.inr (Or.inr ⟨V₁', V₂', hc₁', hc₂', ⟨π, V₁, V₂, hV, hV₁α, hV₂α⟩⟩)
  · rintro V₁' V₂' ⟨π, V₁, V₂, hV, hα₁, hα₂⟩
    rcases hR.2.1 V₁ V₂ hV with ⟨x, hx₁, hx₂, hM⟩
    refine ⟨π x, ?_, ?_, π, .app V₁.toTerm (.var x), .app V₂.toTerm (.var x), hM, ?_, ?_⟩
    · rw [← hα₁.fv_eq, Val.mem_fv_perm_apply]; exact hx₁
    · rw [← hα₂.fv_eq, Val.mem_fv_perm_apply]; exact hx₂
    · rw [Term.perm_app, Term.perm_var, ← Val.toTerm_perm]
      exact .app ((Val.equivAlpha_def _ _).mp hα₁) (.var (π x))
    · rw [Term.perm_app, Term.perm_var, ← Val.toTerm_perm]
      exact .app ((Val.equivAlpha_def _ _).mp hα₂) (.var (π x))
  · rintro E₁' E₂' ⟨π, E₁, E₂, hE, hα₁, hα₂⟩
    rcases hR.2.2 E₁ E₂ hE with ⟨x, hx₁, hx₂, hM⟩
    refine ⟨π x, ?_, ?_, π, E₁.plug (.var x), E₂.plug (.var x), hM, ?_, ?_⟩
    · rw [← hα₁.fv_eq, EvalCtx.mem_fv_perm_apply]; exact hx₁
    · rw [← hα₂.fv_eq, EvalCtx.mem_fv_perm_apply]; exact hx₂
    · rw [← EvalCtx.plug_perm, Term.perm_var]; exact hα₁.plug (.var (π x))
    · rw [← EvalCtx.plug_perm, Term.perm_var]; exact hα₂.plug (.var (π x))

/-- The triple `(enfBisimRelM, enfBisimRelV, enfBisimRelK)` is itself an eager normal-form
bisimulation. -/
theorem isEnfBisimulation_enfBisim :
    IsEnfBisimulation (enfBisimRelM : SetRel (Term Var) (Term Var)) enfBisimRelV enfBisimRelK := by
  let ι := {T : SetRel (Term Var) (Term Var) × SetRel (Val Var) (Val Var) ×
    SetRel (EvalCtx Var) (EvalCtx Var) // IsEnfBisimulation T.1 T.2.1 T.2.2}
  have hM : (enfBisimRelM : SetRel (Term Var) (Term Var)) = ⋃ i : ι, i.1.1 := by
    ext ⟨_, _⟩; simp [enfBisimM_iff, Set.mem_iUnion, ι]
  have hV : (enfBisimRelV : SetRel (Val Var) (Val Var)) = ⋃ i : ι, i.1.2.1 := by
    ext ⟨_, _⟩; simp [enfBisimV_iff, Set.mem_iUnion, ι]
  have hK : (enfBisimRelK : SetRel (EvalCtx Var) (EvalCtx Var)) = ⋃ i : ι, i.1.2.2 := by
    ext ⟨_, _⟩; simp [enfBisimK_iff, Set.mem_iUnion, ι]
  rw [hM, hV, hK]
  exact isEnfBisimulation_iUnion fun i ↦ i.2

/-- Coinduction principle: every eager normal-form bisimulation is contained componentwise in
`(enfBisimRelM, enfBisimRelV, enfBisimRelK)`. -/
theorem IsEnfBisimulation.subset_enfBisim {R_M : SetRel (Term Var) (Term Var)}
    {R_V : SetRel (Val Var) (Val Var)} {R_K : SetRel (EvalCtx Var) (EvalCtx Var)}
    (hR : IsEnfBisimulation R_M R_V R_K) :
    R_M ⊆ enfBisimRelM ∧ R_V ⊆ enfBisimRelV ∧ R_K ⊆ enfBisimRelK :=
  ⟨fun ⟨_, _⟩ h ↦ ⟨R_M, R_V, R_K, hR, h⟩,
   fun ⟨_, _⟩ h ↦ ⟨R_M, R_V, R_K, hR, h⟩,
   fun ⟨_, _⟩ h ↦ ⟨R_M, R_V, R_K, hR, h⟩⟩

/-- `(enfBisimRelM, enfBisimRelV, enfBisimRelK)` is the greatest eager normal-form bisimulation
under componentwise inclusion. -/
theorem isGreatest_isEnfBisimulation :
    IsGreatest
      {T : SetRel (Term Var) (Term Var) × SetRel (Val Var) (Val Var) ×
        SetRel (EvalCtx Var) (EvalCtx Var) | IsEnfBisimulation T.1 T.2.1 T.2.2}
      (enfBisimRelM, enfBisimRelV, enfBisimRelK) :=
  ⟨isEnfBisimulation_enfBisim, fun _ hR ↦ hR.subset_enfBisim⟩

/-! ### 3. Equivariance, Alpha-Compatibility, and Universal Freshness -/

/-- Eager normal-form bisimilarity on terms is equivariant under variable permutations. -/
theorem EnfBisimM.perm (π : Equiv.Perm Var) {M₁ M₂ : Term Var} (h : EnfBisimM M₁ M₂) :
    EnfBisimM (M₁.perm π) (M₂.perm π) := by
  rcases h with ⟨_, _, _, hR, hM⟩
  exact ⟨_, _, _, hR.permAlphaClosure, π, M₁, M₂, hM, .refl _, .refl _⟩

/-- Eager normal-form bisimilarity on values is equivariant under variable permutations. -/
theorem EnfBisimV.perm (π : Equiv.Perm Var) {V₁ V₂ : Val Var} (h : EnfBisimV V₁ V₂) :
    EnfBisimV (V₁.perm π) (V₂.perm π) := by
  rcases h with ⟨_, _, _, hR, hV⟩
  exact ⟨_, _, _, hR.permAlphaClosure, π, V₁, V₂, hV, .refl _, .refl _⟩

/-- Eager normal-form bisimilarity on evaluation contexts is equivariant under permutations. -/
theorem EnfBisimK.perm (π : Equiv.Perm Var) {E₁ E₂ : EvalCtx Var} (h : EnfBisimK E₁ E₂) :
    EnfBisimK (E₁.perm π) (E₂.perm π) := by
  rcases h with ⟨_, _, _, hR, hE⟩
  exact ⟨_, _, _, hR.permAlphaClosure, π, E₁, E₂, hE, .refl _, .refl _⟩

/-- Eager normal-form bisimilarity on terms respects $\alpha$-equivalence on both sides. -/
theorem EnfBisimM.alpha_congr {M₁ M₂ M₁' M₂' : Term Var} (h : EnfBisimM M₁ M₂)
    (hα₁ : M₁.EquivAlpha M₁') (hα₂ : M₂.EquivAlpha M₂') : EnfBisimM M₁' M₂' := by
  rcases h with ⟨_, _, _, hR, hM⟩
  exact ⟨_, _, _, hR.permAlphaClosure, 1, M₁, M₂, hM, by simpa using hα₁, by simpa using hα₂⟩

/-- Eager normal-form bisimilarity on values respects $\alpha$-equivalence on both sides. -/
theorem EnfBisimV.alpha_congr {V₁ V₂ V₁' V₂' : Val Var} (h : EnfBisimV V₁ V₂)
    (hα₁ : V₁.EquivAlpha V₁') (hα₂ : V₂.EquivAlpha V₂') : EnfBisimV V₁' V₂' := by
  rcases h with ⟨_, _, _, hR, hV⟩
  exact ⟨_, _, _, hR.permAlphaClosure, 1, V₁, V₂, hV, by simpa using hα₁, by simpa using hα₂⟩

/-- Eager normal-form bisimilarity on evaluation contexts respects $\alpha$-equivalence. -/
theorem EnfBisimK.alpha_congr {E₁ E₂ E₁' E₂' : EvalCtx Var} (h : EnfBisimK E₁ E₂)
    (hα₁ : E₁.EquivAlpha E₁') (hα₂ : E₂.EquivAlpha E₂') : EnfBisimK E₁' E₂' := by
  rcases h with ⟨_, _, _, hR, hE⟩
  exact ⟨_, _, _, hR.permAlphaClosure, 1, E₁, E₂, hE, by simpa using hα₁, by simpa using hα₂⟩

/-- Applying two $\mathrm{enf}$-bisimilar values to *any* variable fresh for both yields
$\mathrm{enf}$-bisimilar terms. -/
theorem EnfBisimV.forall_fresh {V₁ V₂ : Val Var} (h : EnfBisimV V₁ V₂) {y : Var}
    (hy₁ : y ∉ V₁.fv) (hy₂ : y ∉ V₂.fv) :
    EnfBisimM (.app V₁.toTerm (.var y)) (.app V₂.toTerm (.var y)) := by
  rcases isEnfBisimulation_enfBisim.2.1 V₁ V₂ h with ⟨x, hx₁, hx₂, hM⟩
  have hperm := hM.perm (Equiv.swap x y)
  simp only [Term.perm_app, Term.perm_var, Equiv.swap_apply_left] at hperm
  have hα₁ : (V₁.toTerm.perm (Equiv.swap x y)).EquivAlpha V₁.toTerm :=
    Term.equivAlpha_perm_of_eqOn_fv V₁.toTerm (Equiv.swap x y) fun z hz ↦ by
      rw [Val.fv_toTerm] at hz
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx₁ (h ▸ hz)) (fun h ↦ hy₁ (h ▸ hz))
  have hα₂ : (V₂.toTerm.perm (Equiv.swap x y)).EquivAlpha V₂.toTerm :=
    Term.equivAlpha_perm_of_eqOn_fv V₂.toTerm (Equiv.swap x y) fun z hz ↦ by
      rw [Val.fv_toTerm] at hz
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx₂ (h ▸ hz)) (fun h ↦ hy₂ (h ▸ hz))
  exact hperm.alpha_congr (.app hα₁ (.var y)) (.app hα₂ (.var y))

/-- Plugging *any* variable fresh for two $\mathrm{enf}$-bisimilar evaluation contexts yields
$\mathrm{enf}$-bisimilar terms. -/
theorem EnfBisimK.forall_fresh {E₁ E₂ : EvalCtx Var} (h : EnfBisimK E₁ E₂) {y : Var}
    (hy₁ : y ∉ E₁.fv) (hy₂ : y ∉ E₂.fv) :
    EnfBisimM (E₁.plug (.var y)) (E₂.plug (.var y)) := by
  rcases isEnfBisimulation_enfBisim.2.2 E₁ E₂ h with ⟨x, hx₁, hx₂, hM⟩
  have hperm := hM.perm (Equiv.swap x y)
  rw [← EvalCtx.plug_perm, ← EvalCtx.plug_perm, Term.perm_var, Equiv.swap_apply_left] at hperm
  have hα₁ : (E₁.perm (Equiv.swap x y)).EquivAlpha E₁ :=
    EvalCtx.equivAlpha_perm_of_eqOn_fv E₁ (Equiv.swap x y) fun z hz ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx₁ (h ▸ hz)) (fun h ↦ hy₁ (h ▸ hz))
  have hα₂ : (E₂.perm (Equiv.swap x y)).EquivAlpha E₂ :=
    EvalCtx.equivAlpha_perm_of_eqOn_fv E₂ (Equiv.swap x y) fun z hz ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx₂ (h ▸ hz)) (fun h ↦ hy₂ (h ▸ hz))
  exact hperm.alpha_congr (hα₁.plug (.var y)) (hα₂.plug (.var y))

/-- Existential-freshness characterization of `EnfBisimV`. -/
theorem EnfBisimV.iff_exists_fresh {V₁ V₂ : Val Var} :
    EnfBisimV V₁ V₂ ↔
      ∃ x : Var, x ∉ V₁.fv ∧ x ∉ V₂.fv ∧
        EnfBisimM (.app V₁.toTerm (.var x)) (.app V₂.toTerm (.var x)) := by
  refine ⟨isEnfBisimulation_enfBisim.2.1 V₁ V₂, fun ⟨x, hx₁, hx₂, hM⟩ ↦ ?_⟩
  refine ⟨enfBisimRelM, {(V₁, V₂)} ∪ enfBisimRelV, enfBisimRelK, ⟨?_, ?_, ?_⟩, Or.inl rfl⟩
  · intro M₁ M₂ hM'
    rcases isEnfBisimulation_enfBisim.1 M₁ M₂ hM' with hd |
      ⟨y, W₁, W₂, E₁, E₂, hc₁, hc₂, hW, hE⟩ | ⟨W₁, W₂, hc₁, hc₂, hW⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl ⟨y, W₁, W₂, E₁, E₂, hc₁, hc₂, Or.inr hW, hE⟩)
    · exact Or.inr (Or.inr ⟨W₁, W₂, hc₁, hc₂, Or.inr hW⟩)
  · rintro W₁ W₂ (⟨rfl, rfl⟩ | hW)
    · exact ⟨x, hx₁, hx₂, hM⟩
    · exact isEnfBisimulation_enfBisim.2.1 W₁ W₂ hW
  · exact isEnfBisimulation_enfBisim.2.2

/-- Universal-freshness characterization of `EnfBisimV`. -/
theorem EnfBisimV.iff_forall_fresh {V₁ V₂ : Val Var} :
    EnfBisimV V₁ V₂ ↔
      ∀ x : Var, x ∉ V₁.fv → x ∉ V₂.fv →
        EnfBisimM (.app V₁.toTerm (.var x)) (.app V₂.toTerm (.var x)) := by
  refine ⟨fun h _ hx₁ hx₂ ↦ h.forall_fresh hx₁ hx₂, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (V₁.fv ∪ V₂.fv)
  simp only [Finset.mem_union, not_or] at hx
  exact EnfBisimV.iff_exists_fresh.mpr ⟨x, hx.1, hx.2, h x hx.1 hx.2⟩

/-- Existential-freshness characterization of `EnfBisimK`. -/
theorem EnfBisimK.iff_exists_fresh {E₁ E₂ : EvalCtx Var} :
    EnfBisimK E₁ E₂ ↔
      ∃ x : Var, x ∉ E₁.fv ∧ x ∉ E₂.fv ∧ EnfBisimM (E₁.plug (.var x)) (E₂.plug (.var x)) := by
  refine ⟨isEnfBisimulation_enfBisim.2.2 E₁ E₂, fun ⟨x, hx₁, hx₂, hM⟩ ↦ ?_⟩
  refine ⟨enfBisimRelM, enfBisimRelV, {(E₁, E₂)} ∪ enfBisimRelK, ⟨?_, ?_, ?_⟩, Or.inl rfl⟩
  · intro M₁ M₂ hM'
    rcases isEnfBisimulation_enfBisim.1 M₁ M₂ hM' with hd |
      ⟨y, W₁, W₂, K₁, K₂, hc₁, hc₂, hW, hK⟩ | ⟨W₁, W₂, hc₁, hc₂, hW⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl ⟨y, W₁, W₂, K₁, K₂, hc₁, hc₂, hW, Or.inr hK⟩)
    · exact Or.inr (Or.inr ⟨W₁, W₂, hc₁, hc₂, hW⟩)
  · exact isEnfBisimulation_enfBisim.2.1
  · rintro K₁ K₂ (⟨rfl, rfl⟩ | hK)
    · exact ⟨x, hx₁, hx₂, hM⟩
    · exact isEnfBisimulation_enfBisim.2.2 K₁ K₂ hK

/-- Universal-freshness characterization of `EnfBisimK`. -/
theorem EnfBisimK.iff_forall_fresh {E₁ E₂ : EvalCtx Var} :
    EnfBisimK E₁ E₂ ↔
      ∀ x : Var, x ∉ E₁.fv → x ∉ E₂.fv → EnfBisimM (E₁.plug (.var x)) (E₂.plug (.var x)) := by
  refine ⟨fun h _ hx₁ hx₂ ↦ h.forall_fresh hx₁ hx₂, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (E₁.fv ∪ E₂.fv)
  simp only [Finset.mem_union, not_or] at hx
  exact EnfBisimK.iff_exists_fresh.mpr ⟨x, hx.1, hx.2, h x hx.1 hx.2⟩

/-! ### 4. Equivalence Relations and Inclusion of Alpha-Equivalence -/

private theorem isEnfBisimulation_comp_enfBisim :
    IsEnfBisimulation
      ((enfBisimRelM : SetRel (Term Var) (Term Var)).comp enfBisimRelM)
      (enfBisimRelV.comp enfBisimRelV)
      (enfBisimRelK.comp enfBisimRelK) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro M₁ M₃ ⟨M₂, h₁₂, h₂₃⟩
    have h1 := isEnfBisimulation_enfBisim.1 M₁ M₂ h₁₂
    have h2 := isEnfBisimulation_enfBisim.1 M₂ M₃ h₂₃
    rcases h1 with ⟨hd₁, hd₂⟩ | ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂, hV₁, hE₁⟩ |
      ⟨V₁, V₂, hc₁, hc₂, hV₁⟩
    · rcases h2 with ⟨_, hd₃⟩ | ⟨_, _, _, _, _, hc₂', _, _, _⟩ | ⟨_, _, hc₂', _, _⟩
      · exact Or.inl ⟨hd₁, hd₃⟩
      · exact (not_convergesTo_of_diverges hd₂ hc₂').elim
      · exact (not_convergesTo_of_diverges hd₂ hc₂').elim
    · rcases h2 with ⟨hd₂, _⟩ | ⟨y, V₂', V₃, E₂', E₃, hc₂', hc₃, hV₂, hE₂⟩ |
        ⟨V₂', _, hc₂', _, _⟩
      · exact (not_convergesTo_of_diverges hd₂ hc₂).elim
      · rcases EvalCtx.plug_stuck_unique (ConvergesTo.deterministic hc₂ hc₂') with ⟨rfl, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨x, V₁, V₃, E₁, E₃, hc₁, hc₃, ⟨V₂, hV₁, hV₂⟩, ⟨E₂, hE₁, hE₂⟩⟩)
      · exact (val_ne_stuck (ConvergesTo.deterministic hc₂' hc₂)).elim
    · rcases h2 with ⟨hd₂, _⟩ | ⟨y, V₂', _, E₂', _, hc₂', _, _, _⟩ | ⟨V₂', V₃, hc₂', hc₃, hV₂⟩
      · exact (not_convergesTo_of_diverges hd₂ hc₂).elim
      · exact (val_ne_stuck (ConvergesTo.deterministic hc₂ hc₂')).elim
      · have heq := Val.toTerm_inj.mp (ConvergesTo.deterministic hc₂ hc₂')
        subst heq
        exact Or.inr (Or.inr ⟨V₁, V₃, hc₁, hc₃, ⟨V₂, hV₁, hV₂⟩⟩)
  · rintro V₁ V₃ ⟨V₂, h₁₂, h₂₃⟩
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (V₁.fv ∪ V₂.fv ∪ V₃.fv)
    simp only [Finset.mem_union, not_or] at hx
    rcases hx with ⟨⟨hx₁, hx₂⟩, hx₃⟩
    exact ⟨x, hx₁, hx₃, .app V₂.toTerm (.var x),
      h₁₂.forall_fresh hx₁ hx₂, h₂₃.forall_fresh hx₂ hx₃⟩
  · rintro E₁ E₃ ⟨E₂, h₁₂, h₂₃⟩
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (E₁.fv ∪ E₂.fv ∪ E₃.fv)
    simp only [Finset.mem_union, not_or] at hx
    rcases hx with ⟨⟨hx₁, hx₂⟩, hx₃⟩
    exact ⟨x, hx₁, hx₃, E₂.plug (.var x),
      h₁₂.forall_fresh hx₁ hx₂, h₂₃.forall_fresh hx₂ hx₃⟩

/-- Reflexivity of `EnfBisimM`. -/
@[refl]
theorem EnfBisimM.refl (M : Term Var) : EnfBisimM M M := ⟨_, _, _, isEnfBisimulation_id, rfl⟩

/-- Symmetry of `EnfBisimM`. -/
@[symm]
theorem EnfBisimM.symm {M₁ M₂ : Term Var} (h : EnfBisimM M₁ M₂) : EnfBisimM M₂ M₁ := by
  rcases h with ⟨R_M, R_V, R_K, hR, hM⟩; exact ⟨_, _, _, hR.inv, hM⟩

/-- Transitivity of `EnfBisimM`. -/
@[trans]
theorem EnfBisimM.trans {M₁ M₂ M₃ : Term Var} (h₁₂ : EnfBisimM M₁ M₂) (h₂₃ : EnfBisimM M₂ M₃) :
    EnfBisimM M₁ M₃ := ⟨_, _, _, isEnfBisimulation_comp_enfBisim, M₂, h₁₂, h₂₃⟩

/-- `EnfBisimM` is an equivalence relation on terms. -/
theorem equivalence_enfBisimM : Equivalence (@EnfBisimM Var _ _) :=
  ⟨EnfBisimM.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Reflexivity of `EnfBisimV`. -/
@[refl]
theorem EnfBisimV.refl (V : Val Var) : EnfBisimV V V := ⟨_, _, _, isEnfBisimulation_id, rfl⟩

/-- Symmetry of `EnfBisimV`. -/
@[symm]
theorem EnfBisimV.symm {V₁ V₂ : Val Var} (h : EnfBisimV V₁ V₂) : EnfBisimV V₂ V₁ := by
  rcases h with ⟨R_M, R_V, R_K, hR, hV⟩; exact ⟨_, _, _, hR.inv, hV⟩

/-- Transitivity of `EnfBisimV`. -/
@[trans]
theorem EnfBisimV.trans {V₁ V₂ V₃ : Val Var} (h₁₂ : EnfBisimV V₁ V₂) (h₂₃ : EnfBisimV V₂ V₃) :
    EnfBisimV V₁ V₃ := ⟨_, _, _, isEnfBisimulation_comp_enfBisim, V₂, h₁₂, h₂₃⟩

/-- `EnfBisimV` is an equivalence relation on values. -/
theorem equivalence_enfBisimV : Equivalence (@EnfBisimV Var _ _) :=
  ⟨EnfBisimV.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Reflexivity of `EnfBisimK`. -/
@[refl]
theorem EnfBisimK.refl (E : EvalCtx Var) : EnfBisimK E E := ⟨_, _, _, isEnfBisimulation_id, rfl⟩

/-- Symmetry of `EnfBisimK`. -/
@[symm]
theorem EnfBisimK.symm {E₁ E₂ : EvalCtx Var} (h : EnfBisimK E₁ E₂) : EnfBisimK E₂ E₁ := by
  rcases h with ⟨R_M, R_V, R_K, hR, hE⟩; exact ⟨_, _, _, hR.inv, hE⟩

/-- Transitivity of `EnfBisimK`. -/
@[trans]
theorem EnfBisimK.trans {E₁ E₂ E₃ : EvalCtx Var} (h₁₂ : EnfBisimK E₁ E₂)
    (h₂₃ : EnfBisimK E₂ E₃) : EnfBisimK E₁ E₃ :=
  ⟨_, _, _, isEnfBisimulation_comp_enfBisim, E₂, h₁₂, h₂₃⟩

/-- `EnfBisimK` is an equivalence relation on evaluation contexts. -/
theorem equivalence_enfBisimK : Equivalence (@EnfBisimK Var _ _) :=
  ⟨EnfBisimK.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Cofinite $\alpha$-equivalence on terms implies eager normal-form bisimilarity. -/
theorem Term.EquivAlpha.enfBisimM {M₁ M₂ : Term Var} (h : M₁.EquivAlpha M₂) : EnfBisimM M₁ M₂ :=
  (EnfBisimM.refl M₁).alpha_congr (.refl M₁) h

/-- Cofinite $\alpha$-equivalence on values implies eager normal-form bisimilarity. -/
theorem Val.EquivAlpha.enfBisimV {V₁ V₂ : Val Var} (h : V₁.EquivAlpha V₂) : EnfBisimV V₁ V₂ :=
  (EnfBisimV.refl V₁).alpha_congr (.refl V₁) h

/-- Cofinite $\alpha$-equivalence on evaluation contexts implies eager normal-form bisimilarity. -/
theorem EvalCtx.EquivAlpha.enfBisimK {E₁ E₂ : EvalCtx Var} (h : E₁.EquivAlpha E₂) :
    EnfBisimK E₁ E₂ := (EnfBisimK.refl E₁).alpha_congr (.refl E₁) h

/-! ### 5. Semantic Laws and Canonical Witnesses -/

private theorem enfBisimM_adjoin {M₁ M₂ : Term Var}
    (h : (Diverges M₁ ∧ Diverges M₂) ∨
      (∃ (x : Var) (V₁ V₂ : Val Var) (E₁ E₂ : EvalCtx Var),
        ConvergesTo M₁ (E₁.plug (.app (.var x) V₁.toTerm)) ∧
        ConvergesTo M₂ (E₂.plug (.app (.var x) V₂.toTerm)) ∧
        EnfBisimV V₁ V₂ ∧ EnfBisimK E₁ E₂) ∨
      (∃ V₁ V₂ : Val Var, ConvergesTo M₁ V₁.toTerm ∧ ConvergesTo M₂ V₂.toTerm ∧
        EnfBisimV V₁ V₂)) : EnfBisimM M₁ M₂ := by
  refine ⟨{(M₁, M₂)} ∪ enfBisimRelM, enfBisimRelV, enfBisimRelK, ⟨?_, ?_, ?_⟩, Or.inl rfl⟩
  · rintro A B (⟨rfl, rfl⟩ | hAB)
    · exact h
    · exact isEnfBisimulation_enfBisim.1 A B hAB
  · intro V₁ V₂ hV
    rcases isEnfBisimulation_enfBisim.2.1 V₁ V₂ hV with ⟨x, hx₁, hx₂, hM⟩
    exact ⟨x, hx₁, hx₂, Or.inr hM⟩
  · intro E₁ E₂ hE
    rcases isEnfBisimulation_enfBisim.2.2 E₁ E₂ hE with ⟨x, hx₁, hx₂, hM⟩
    exact ⟨x, hx₁, hx₂, Or.inr hM⟩

/-- Eager normal-form bisimilar terms agree on divergence. -/
theorem EnfBisimM.diverges_iff {M₁ M₂ : Term Var} (h : EnfBisimM M₁ M₂) :
    Diverges M₁ ↔ Diverges M₂ := by
  rcases isEnfBisimulation_enfBisim.1 M₁ M₂ h with ⟨hd₁, hd₂⟩ |
    ⟨_, _, _, _, _, hc₁, hc₂, _, _⟩ | ⟨_, _, hc₁, hc₂, _⟩
  · exact ⟨fun _ ↦ hd₂, fun _ ↦ hd₁⟩
  · exact ⟨fun hd₁ ↦ (not_convergesTo_of_diverges hd₁ hc₁).elim,
      fun hd₂ ↦ (not_convergesTo_of_diverges hd₂ hc₂).elim⟩
  · exact ⟨fun hd₁ ↦ (not_convergesTo_of_diverges hd₁ hc₁).elim,
      fun hd₂ ↦ (not_convergesTo_of_diverges hd₂ hc₂).elim⟩

/-- Any two diverging terms are eager normal-form bisimilar. -/
theorem EnfBisimM.of_diverges {M₁ M₂ : Term Var} (h₁ : Diverges M₁) (h₂ : Diverges M₂) :
    EnfBisimM M₁ M₂ := enfBisimM_adjoin (Or.inl ⟨h₁, h₂⟩)

/-- Eager normal-form bisimilarity is closed backward along multi-step CBV reduction on the left. -/
theorem EnfBisimM.of_steps_left {M₁ M₁' M₂ : Term Var} (hsteps : Steps M₁ M₁')
    (he : EnfBisimM M₁' M₂) : EnfBisimM M₁ M₂ := by
  refine enfBisimM_adjoin ?_
  rcases isEnfBisimulation_enfBisim.1 M₁' M₂ he with ⟨hd₁, hd₂⟩ |
    ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂, hV, hE⟩ | ⟨V₁, V₂, hc₁, hc₂, hV⟩
  · exact Or.inl ⟨(diverges_iff_of_steps hsteps).mpr hd₁, hd₂⟩
  · exact Or.inr (Or.inl ⟨x, V₁, V₂, E₁, E₂, hc₁.prepend hsteps, hc₂, hV, hE⟩)
  · exact Or.inr (Or.inr ⟨V₁, V₂, hc₁.prepend hsteps, hc₂, hV⟩)

/-- Eager normal-form bisimilarity is closed backward along multi-step CBV reduction on the
right. -/
theorem EnfBisimM.of_steps_right {M₁ M₂ M₂' : Term Var} (hsteps : Steps M₂ M₂')
    (he : EnfBisimM M₁ M₂') : EnfBisimM M₁ M₂ := (he.symm.of_steps_left hsteps).symm

/-- One-step CBV reduction on the left preserves `EnfBisimM`. -/
theorem EnfBisimM.of_step_left {M₁ M₁' M₂ : Term Var} (hstep : Step M₁ M₁')
    (he : EnfBisimM M₁' M₂) : EnfBisimM M₁ M₂ := he.of_steps_left (Steps.single hstep)

/-- One-step CBV reduction on the right preserves `EnfBisimM`. -/
theorem EnfBisimM.of_step_right {M₁ M₂ M₂' : Term Var} (hstep : Step M₂ M₂')
    (he : EnfBisimM M₁ M₂') : EnfBisimM M₁ M₂ := he.of_steps_right (Steps.single hstep)

/-- Two values are eager normal-form bisimilar as terms iff they are bisimilar as values. -/
theorem EnfBisimM.val_iff {V₁ V₂ : Val Var} :
    EnfBisimM V₁.toTerm V₂.toTerm ↔ EnfBisimV V₁ V₂ := by
  have hc₁ : ConvergesTo V₁.toTerm V₁.toTerm := ConvergesTo.of_isEnf (Term.isVal_toTerm V₁).isEnf
  have hc₂ : ConvergesTo V₂.toTerm V₂.toTerm := ConvergesTo.of_isEnf (Term.isVal_toTerm V₂).isEnf
  constructor
  · intro h
    rcases isEnfBisimulation_enfBisim.1 V₁.toTerm V₂.toTerm h with ⟨hd₁, _⟩ |
      ⟨x, W₁, _, E₁, _, hc₁', _, _, _⟩ | ⟨W₁, W₂, hc₁', hc₂', hW⟩
    · exact (not_convergesTo_of_diverges hd₁ hc₁).elim
    · exact (val_ne_stuck (ConvergesTo.deterministic hc₁ hc₁')).elim
    · have h1 := Val.toTerm_inj.mp (ConvergesTo.deterministic hc₁ hc₁')
      have h2 := Val.toTerm_inj.mp (ConvergesTo.deterministic hc₂ hc₂')
      subst h1; subst h2; exact hW
  · intro hV; exact enfBisimM_adjoin (Or.inr (Or.inr ⟨V₁, V₂, hc₁, hc₂, hV⟩))

/-- Two stuck terms $E_1[x\,V_1]$ and $E_2[y\,V_2]$ are eager normal-form bisimilar iff they share
the same head variable $x = y$, have bisimilar argument values, and have bisimilar evaluation
contexts. -/
theorem EnfBisimM.stuck_iff {E₁ E₂ : EvalCtx Var} {x y : Var} {V₁ V₂ : Val Var} :
    EnfBisimM (E₁.plug (.app (.var x) V₁.toTerm)) (E₂.plug (.app (.var y) V₂.toTerm)) ↔
      x = y ∧ EnfBisimV V₁ V₂ ∧ EnfBisimK E₁ E₂ := by
  have hs₁ : (E₁.plug (.app (.var x) V₁.toTerm)).IsStuck :=
    (Term.isStuck_def _).mpr ⟨E₁, x, V₁, rfl⟩
  have hs₂ : (E₂.plug (.app (.var y) V₂.toTerm)).IsStuck :=
    (Term.isStuck_def _).mpr ⟨E₂, y, V₂, rfl⟩
  have hc₁ : ConvergesTo (E₁.plug (.app (.var x) V₁.toTerm))
      (E₁.plug (.app (.var x) V₁.toTerm)) := ConvergesTo.of_isEnf hs₁.isEnf
  have hc₂ : ConvergesTo (E₂.plug (.app (.var y) V₂.toTerm))
      (E₂.plug (.app (.var y) V₂.toTerm)) := ConvergesTo.of_isEnf hs₂.isEnf
  constructor
  · intro h
    rcases isEnfBisimulation_enfBisim.1 _ _ h with ⟨hd₁, _⟩ |
      ⟨z, W₁, W₂, K₁, K₂, hc₁', hc₂', hW, hK⟩ | ⟨W₁, _, hc₁', _, _⟩
    · exact (not_convergesTo_of_diverges hd₁ hc₁).elim
    · rcases EvalCtx.plug_stuck_unique (ConvergesTo.deterministic hc₁ hc₁') with ⟨rfl, rfl, rfl⟩
      rcases EvalCtx.plug_stuck_unique (ConvergesTo.deterministic hc₂ hc₂') with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hW, hK⟩
    · exact (val_ne_stuck (ConvergesTo.deterministic hc₁' hc₁)).elim
  · rintro ⟨rfl, hV, hE⟩
    exact enfBisimM_adjoin (Or.inr (Or.inl ⟨x, V₁, V₂, E₁, E₂, hc₁, hc₂, hV, hE⟩))

/-- The divergent term $\Omega_x$ is eager normal-form bisimilar to itself. -/
theorem omega_enfBisimM (x : Var) : EnfBisimM (omega x) (omega x) :=
  EnfBisimM.of_diverges (omega_diverges x) (omega_diverges x)

/-- Non-trivial positive witness: $\lambda x.\,x$ and $\lambda x.\,(\lambda y.\,y)\,x$ are eager
normal-form bisimilar even though they have different sizes and are not $\alpha$-equivalent. -/
theorem idTerm_enfBisimM_etaBeta (x y : Var) :
    EnfBisimM (idTerm x) (.lam x (.app (idTerm y) (.var x))) := by
  let V₁ : Val Var := .lam x (.var x)
  let V₂ : Val Var := .lam x (.app (idTerm y) (.var x))
  have hV : EnfBisimV V₁ V₂ := by
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({x, y} : Finset Var)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    refine EnfBisimV.iff_exists_fresh.mpr ⟨z, by simp [V₁], by simp [V₂, idTerm_def], ?_⟩
    have h1 : Step (.app V₁.toTerm (.var z)) (.var z) := by
      simpa [V₁] using Step.beta x (.var x) (.var z)
    have hsub : (idTerm y).subst x (.var z) = idTerm y := by
      rw [idTerm_def]
      by_cases hxy : y = x
      · subst hxy; exact Term.subst_lam_self y (.var z) (.var y)
      · rw [Term.subst_lam_notMem_fv hxy (by simp [Ne.symm hz.2]), Term.subst_var_ne hxy]
    have h2 : Step (.app V₂.toTerm (.var z)) (.app (idTerm y) (.var z)) := by
      simpa [V₂, hsub] using Step.beta x (.app (idTerm y) (.var x)) (.var z)
    have h3 : Step (.app (idTerm y) (.var z)) (.var z) := by
      simpa [idTerm_def] using Step.beta y (.var y) (.var z)
    exact (((EnfBisimM.refl (.var z)).of_step_left h1).of_step_right h3).of_step_right h2
  simpa [V₁, V₂, idTerm_def] using EnfBisimM.val_iff.mpr hV

/-- Negative separation witness: the identity value $\lambda x.\,x$ is not eager normal-form
bisimilar to the divergent term $\Omega_x$. -/
theorem not_enfBisimM_idTerm_omega (x : Var) : ¬ EnfBisimM (idTerm x) (omega x) := by
  intro h
  have hdiv : Diverges (idTerm x) := h.diverges_iff.mpr (omega_diverges x)
  have hconv : ConvergesTo (idTerm x) (idTerm x) := by
    rw [idTerm_def]; exact ConvergesTo.of_isEnf (Term.isVal_lam x (.var x)).isEnf
  exact not_convergesTo_of_diverges hdiv hconv

end LambdaCalculus.CBV

end
