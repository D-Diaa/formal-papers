module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic

import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One

/-!
# Moschovakis $\Sigma$-Pointclasses, $\Gamma$-Recursive Functions, and the Type-$0$ Graph Theorem

This module formalizes Moschovakis's axiomatic theory of $\Sigma$-pointclasses and
$\Gamma$-recursive functions over product spaces $X$ and $\mathbb{N}$, the type-$0$ graph theorem
characterizing $\Gamma$-recursive maps $f : X \to \mathbb{N}$ by membership of `Function.graph` in
$\Gamma_2$, algebraic and piecewise closure of $\Gamma$-recursive maps, and concrete instantiations
from the full powerset, the relativized arithmetical hierarchy $\Sigma^{0, Z}_{n+1}$
(`TauCeti.ArithmeticalHierarchy.IsSigma`), and lightface recursively enumerable predicates
(`REPred`), together with a negative witness separating the halting jump indicator on $\mathbb{N}$
from $\Gamma$-recursiveness.

## Main declarations

- `PaperLib.Descriptive.existsUnique_mem_graph`,
  `PaperLib.Descriptive.setOf_mem_comp_eq_setOf_exists_inter_graph`: uniqueness of vertical fibers
  of
  `Function.graph` and relational substitution via existential projection against `Function.graph`.
- `PaperLib.Descriptive.IsSigmaPointclass`, `PaperLib.Descriptive.isSigmaPointclass_iff`:
  Moschovakis's 11-axiom
  $\Sigma$-pointclass predicate on a pair $(\Gamma_1, \Gamma_2)$ over $X$ and
  $X \times \mathbb{N}$.
- `PaperLib.Descriptive.IsSigmaPointclass.empty_mem_one`,
  `PaperLib.Descriptive.IsSigmaPointclass.univ_mem_one`,
  `PaperLib.Descriptive.IsSigmaPointclass.computable_snd_mem`,
  `PaperLib.Descriptive.IsSigmaPointclass.slice_mem`,
  `PaperLib.Descriptive.IsSigmaPointclass.fst_preimage_mem`,
  `PaperLib.Descriptive.IsSigmaPointclass.inter_mem_one`,
  `PaperLib.Descriptive.IsSigmaPointclass.union_mem_one`,
  `PaperLib.Descriptive.IsSigmaPointclass.inter_mem_two`,
  `PaperLib.Descriptive.IsSigmaPointclass.union_mem_two`,
  `PaperLib.Descriptive.IsSigmaPointclass.exists_nat_mem_one`,
  `PaperLib.Descriptive.IsSigmaPointclass.exists_nat_computable_mem_two`,
  `PaperLib.Descriptive.IsSigmaPointclass.empty_mem_two`,
  `PaperLib.Descriptive.IsSigmaPointclass.univ_mem_two`,
  `PaperLib.Descriptive.IsSigmaPointclass.snd_eq_mem`,
  `PaperLib.Descriptive.IsSigmaPointclass.computable_nat_pullback_mem_two`,
  `PaperLib.Descriptive.IsSigmaPointclass.exists_lt_mem_one`,
  `PaperLib.Descriptive.IsSigmaPointclass.forall_lt_mem_one`,
  `PaperLib.Descriptive.IsSigmaPointclass.inter`:
  projection API, computable $\mathbb{N}$-coordinate pullback, bounded number quantifiers, and
  intersection of $\Sigma$-pointclasses.
- `PaperLib.Descriptive.IsGammaRecursive`, `PaperLib.Descriptive.isGammaRecursive_iff`,
  `PaperLib.Descriptive.IsGammaRecursive.subst_mem_one`,
  `PaperLib.Descriptive.IsGammaRecursive.subst_computable_mem_two`,
  `PaperLib.Descriptive.IsGammaSubstitutive`,
  `PaperLib.Descriptive.isGammaSubstitutive_iff`,
  `PaperLib.Descriptive.IsGammaRecursive.isGammaSubstitutive`:
  $\Gamma$-recursive maps $f : X \to \mathbb{N}$ and $\Gamma$-substitutive maps $g : X \to Y$.
- `PaperLib.Descriptive.IsGammaRecursive.graph_mem`,
  `PaperLib.Descriptive.isGammaRecursive_of_graph_mem`,
  `PaperLib.Descriptive.isGammaRecursive_iff_graph_mem`,
  `PaperLib.Descriptive.isGammaSubstitutive_of_graph_mem_of_exists_proj`,
  `PaperLib.Descriptive.IsGammaRecursive.preimage_computable_mem_one`,
  `PaperLib.Descriptive.IsGammaRecursive.fiber_mem_one`,
  `PaperLib.Descriptive.isGammaRecursive_const`,
  `PaperLib.Descriptive.IsGammaRecursive.graph_mem_of_subset`,
  `PaperLib.Descriptive.IsGammaRecursive.of_subset`,
  `PaperLib.Descriptive.IsGammaRecursive.comp_computable`,
  `PaperLib.Descriptive.IsGammaRecursive.natPair`,
  `PaperLib.Descriptive.IsGammaRecursive.comp₂_computable`,
  `PaperLib.Descriptive.IsGammaRecursive.piecewise_of_mem_of_compl_mem`: Moschovakis's type-$0$
  graph theorem
  and closure under computable postcomposition, `Nat.pair`, binary computable combination, and
  $\Delta$-piecewise definition.
- `PaperLib.Descriptive.isSigmaPointclass_univ`, `PaperLib.Descriptive.exists_isSigmaPointclass`,
  `PaperLib.Descriptive.not_isSigmaPointclass_empty_univ`,
  `PaperLib.Descriptive.exists_not_isSigmaPointclass`,
  `PaperLib.Descriptive.isSigmaPointclass_arithmeticalSigma_succ`,
  `PaperLib.Descriptive.isGammaRecursive_arithmeticalSigma_succ_of_computableIn`,
  `PaperLib.Descriptive.isSigmaPointclass_rePred`,
  `PaperLib.Descriptive.computablePred_graph_of_computable`,
  `PaperLib.Descriptive.isGammaRecursive_rePred_of_computable`,
  `PaperLib.Descriptive.isGammaSubstitutive_rePred_of_computable`,
  `PaperLib.Descriptive.isGammaRecursive_succ_rePred`,
  `PaperLib.Descriptive.isGammaSubstitutive_succ_rePred`,
  `PaperLib.Descriptive.not_isGammaSubstitutive_empty_jump_indicator_rePred`,
  `PaperLib.Descriptive.exists_not_isGammaSubstitutive_rePred_nat`,
  `PaperLib.Descriptive.not_isGammaRecursive_empty_jump_indicator_rePred`,
  `PaperLib.Descriptive.exists_not_isGammaRecursive_rePred_nat`: concrete powerset, relativized
  arithmetical $\Sigma^{0, Z}_{n+1}$, and lightface $\Sigma^0_1$ (`REPred`) pointclasses and
  non-vacuity witnesses.
-/

public section

namespace PaperLib.Descriptive

section FunctionGraph

variable {X Y : Type*}

/-- For every $x \in X$, there exists a unique $y \in Y$ such that $(x, y)$ belongs to the graph
(`Function.graph`) of $f : X \to Y$, namely $y = f(x)$. -/
theorem existsUnique_mem_graph (f : X → Y) (x : X) :
    ∃! y : Y, (x, y) ∈ Function.graph f :=
  ⟨f x, rfl, fun _ hy ↦ hy.symm⟩

/-- For any function $g : X \to Y$ and relation $R \subseteq X \times Y$, the substituted unary set
$\{x \in X \mid (x, g(x)) \in R\}$ coincides with the existential projection
$\{x \in X \mid \exists y \in Y,\; (x, y) \in R \cap \mathrm{Graph}(g)\}$. -/
lemma setOf_mem_comp_eq_setOf_exists_inter_graph (g : X → Y) (R : Set (X × Y)) :
    {x : X | (x, g x) ∈ R} = {x : X | ∃ y : Y, (x, y) ∈ R ∩ Function.graph g} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Function.mem_graph]
  exact ⟨fun hx ↦ ⟨g x, hx, rfl⟩, fun ⟨y, hx, hy⟩ ↦ hy.symm ▸ hx⟩

end FunctionGraph

private lemma computablePred_nat_prod_eq :
    ComputablePred (fun q : ℕ × ℕ ↦ q.1 = q.2) :=
  (Primrec.eq.comp Primrec.fst Primrec.snd :
    PrimrecPred (fun q : ℕ × ℕ ↦ q.1 = q.2)).computablePred

private lemma computablePred_nat_eq_const (k : ℕ) :
    ComputablePred (fun n : ℕ ↦ n = k) :=
  (Primrec.eq.comp Primrec.id (Primrec.const k)).computablePred

section SigmaPointclass

variable {X : Type*}

/-- Moschovakis's closure axioms for a $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$ on a domain $X$
and $\mathbb{N}$:
1. $\emptyset \in \Gamma_1$, $X \in \Gamma_1$, and for every computable subset
   $E \subseteq \mathbb{N}$ (`ComputablePred`), the cylinder
   $\{(x, n) \in X \times \mathbb{N} \mid n \in E\}$ belongs to $\Gamma_2$;
2. vertical sectioning ($R \in \Gamma_2 \implies \{x \mid (x, k) \in R\} \in \Gamma_1$) and
   horizontal cylinder lifting ($A \in \Gamma_1 \implies \{(x, n) \mid x \in A\} \in \Gamma_2$);
3. closure of $\Gamma_1$ and $\Gamma_2$ under binary intersection and binary union;
4. closure under existential number quantification ($\exists m \in \mathbb{N}$), both for unary
   projection from $\Gamma_2$ to $\Gamma_1$ and for binary relational composition with any
   computable binary relation $E \subseteq \mathbb{N} \times \mathbb{N}$. -/
@[expose] def IsSigmaPointclass (Γ₁ : Set (Set X)) (Γ₂ : Set (Set (X × ℕ))) : Prop :=
  ∅ ∈ Γ₁ ∧
  Set.univ ∈ Γ₁ ∧
  (∀ E : Set ℕ, ComputablePred (· ∈ E) → {p : X × ℕ | p.2 ∈ E} ∈ Γ₂) ∧
  (∀ R ∈ Γ₂, ∀ k : ℕ, {x : X | (x, k) ∈ R} ∈ Γ₁) ∧
  (∀ A ∈ Γ₁, {p : X × ℕ | p.1 ∈ A} ∈ Γ₂) ∧
  (∀ A ∈ Γ₁, ∀ B ∈ Γ₁, A ∩ B ∈ Γ₁) ∧
  (∀ A ∈ Γ₁, ∀ B ∈ Γ₁, A ∪ B ∈ Γ₁) ∧
  (∀ R ∈ Γ₂, ∀ S ∈ Γ₂, R ∩ S ∈ Γ₂) ∧
  (∀ R ∈ Γ₂, ∀ S ∈ Γ₂, R ∪ S ∈ Γ₂) ∧
  (∀ R ∈ Γ₂, {x : X | ∃ m : ℕ, (x, m) ∈ R} ∈ Γ₁) ∧
  (∀ R ∈ Γ₂, ∀ E : Set (ℕ × ℕ), ComputablePred (· ∈ E) →
    {p : X × ℕ | ∃ m : ℕ, (p.1, m) ∈ R ∧ (m, p.2) ∈ E} ∈ Γ₂)

/-- Equivalence characterization of `IsSigmaPointclass`. -/
@[grind =]
lemma isSigmaPointclass_iff {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))} :
    IsSigmaPointclass Γ₁ Γ₂ ↔
      ∅ ∈ Γ₁ ∧
      Set.univ ∈ Γ₁ ∧
      (∀ E : Set ℕ, ComputablePred (· ∈ E) → {p : X × ℕ | p.2 ∈ E} ∈ Γ₂) ∧
      (∀ R ∈ Γ₂, ∀ k : ℕ, {x : X | (x, k) ∈ R} ∈ Γ₁) ∧
      (∀ A ∈ Γ₁, {p : X × ℕ | p.1 ∈ A} ∈ Γ₂) ∧
      (∀ A ∈ Γ₁, ∀ B ∈ Γ₁, A ∩ B ∈ Γ₁) ∧
      (∀ A ∈ Γ₁, ∀ B ∈ Γ₁, A ∪ B ∈ Γ₁) ∧
      (∀ R ∈ Γ₂, ∀ S ∈ Γ₂, R ∩ S ∈ Γ₂) ∧
      (∀ R ∈ Γ₂, ∀ S ∈ Γ₂, R ∪ S ∈ Γ₂) ∧
      (∀ R ∈ Γ₂, {x : X | ∃ m : ℕ, (x, m) ∈ R} ∈ Γ₁) ∧
      (∀ R ∈ Γ₂, ∀ E : Set (ℕ × ℕ), ComputablePred (· ∈ E) →
        {p : X × ℕ | ∃ m : ℕ, (p.1, m) ∈ R ∧ (m, p.2) ∈ E} ∈ Γ₂) :=
  Iff.rfl

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, the empty set $\emptyset$ belongs to
$\Gamma_1$. -/
theorem IsSigmaPointclass.empty_mem_one {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) : ∅ ∈ Γ₁ :=
  hΓ.1

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, the full space $X$ belongs to $\Gamma_1$. -/
theorem IsSigmaPointclass.univ_mem_one {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) : Set.univ ∈ Γ₁ :=
  hΓ.2.1

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, the coordinate cylinder of any computable
subset $E \subseteq \mathbb{N}$ belongs to $\Gamma_2$. -/
theorem IsSigmaPointclass.computable_snd_mem {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {E : Set ℕ} (hE : ComputablePred (· ∈ E)) :
    {p : X × ℕ | p.2 ∈ E} ∈ Γ₂ :=
  hΓ.2.2.1 E hE

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, every vertical slice
$\{x \mid (x, k) \in R\}$ ($k \in \mathbb{N}$) of a relation $R \in \Gamma_2$ belongs to
$\Gamma_1$. -/
theorem IsSigmaPointclass.slice_mem {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {R : Set (X × ℕ)} (hR : R ∈ Γ₂) (k : ℕ) :
    {x : X | (x, k) ∈ R} ∈ Γ₁ :=
  hΓ.2.2.2.1 R hR k

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, the horizontal cylinder
$\{(x, n) \mid x \in A\}$ of any set $A \in \Gamma_1$ belongs to $\Gamma_2$. -/
theorem IsSigmaPointclass.fst_preimage_mem {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {A : Set X} (hA : A ∈ Γ₁) :
    {p : X × ℕ | p.1 ∈ A} ∈ Γ₂ :=
  hΓ.2.2.2.2.1 A hA

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, $\Gamma_1$ is closed under binary
intersection. -/
theorem IsSigmaPointclass.inter_mem_one {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {A B : Set X} (hA : A ∈ Γ₁) (hB : B ∈ Γ₁) :
    A ∩ B ∈ Γ₁ :=
  hΓ.2.2.2.2.2.1 A hA B hB

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, $\Gamma_1$ is closed under binary union. -/
theorem IsSigmaPointclass.union_mem_one {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {A B : Set X} (hA : A ∈ Γ₁) (hB : B ∈ Γ₁) :
    A ∪ B ∈ Γ₁ :=
  hΓ.2.2.2.2.2.2.1 A hA B hB

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, $\Gamma_2$ is closed under binary
intersection. -/
theorem IsSigmaPointclass.inter_mem_two {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {R S : Set (X × ℕ)} (hR : R ∈ Γ₂) (hS : S ∈ Γ₂) :
    R ∩ S ∈ Γ₂ :=
  hΓ.2.2.2.2.2.2.2.1 R hR S hS

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, $\Gamma_2$ is closed under binary union. -/
theorem IsSigmaPointclass.union_mem_two {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {R S : Set (X × ℕ)} (hR : R ∈ Γ₂) (hS : S ∈ Γ₂) :
    R ∪ S ∈ Γ₂ :=
  hΓ.2.2.2.2.2.2.2.2.1 R hR S hS

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, existential number projection maps every
relation $R \in \Gamma_2$ into $\Gamma_1$. -/
theorem IsSigmaPointclass.exists_nat_mem_one {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {R : Set (X × ℕ)} (hR : R ∈ Γ₂) :
    {x : X | ∃ m : ℕ, (x, m) ∈ R} ∈ Γ₁ :=
  hΓ.2.2.2.2.2.2.2.2.2.1 R hR

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, $\Gamma_2$ is closed under existential
number relational composition with any computable binary relation
$E \subseteq \mathbb{N} \times \mathbb{N}$. -/
theorem IsSigmaPointclass.exists_nat_computable_mem_two {Γ₁ : Set (Set X)}
    {Γ₂ : Set (Set (X × ℕ))} (hΓ : IsSigmaPointclass Γ₁ Γ₂) {R : Set (X × ℕ)} (hR : R ∈ Γ₂)
    {E : Set (ℕ × ℕ)} (hE : ComputablePred (· ∈ E)) :
    {p : X × ℕ | ∃ m : ℕ, (p.1, m) ∈ R ∧ (m, p.2) ∈ E} ∈ Γ₂ :=
  hΓ.2.2.2.2.2.2.2.2.2.2 R hR E hE

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, the empty relation $\emptyset$ belongs to
$\Gamma_2$. -/
theorem IsSigmaPointclass.empty_mem_two {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) : ∅ ∈ Γ₂ := by
  simpa using hΓ.fst_preimage_mem hΓ.empty_mem_one

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, the full relation $X \times \mathbb{N}$
belongs to $\Gamma_2$. -/
theorem IsSigmaPointclass.univ_mem_two {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) : Set.univ ∈ Γ₂ := by
  simpa using hΓ.fst_preimage_mem hΓ.univ_mem_one

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, for every $k \in \mathbb{N}$, the horizontal
coordinate hyperplane $\{(x, n) \in X \times \mathbb{N} \mid n = k\}$ belongs to $\Gamma_2$. -/
theorem IsSigmaPointclass.snd_eq_mem {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) (k : ℕ) :
    {p : X × ℕ | p.2 = k} ∈ Γ₂ :=
  hΓ.computable_snd_mem (E := {n : ℕ | n = k}) (computablePred_nat_eq_const k)

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, pulling back the $\mathbb{N}$-coordinate of a
relation $R \in \Gamma_2$ along a computable function $u : \mathbb{N} \to \mathbb{N}$ preserves
membership in $\Gamma_2$. -/
theorem IsSigmaPointclass.computable_nat_pullback_mem_two
    {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {u : ℕ → ℕ} (hu : Computable u)
    {R : Set (X × ℕ)} (hR : R ∈ Γ₂) :
    {p : X × ℕ | (p.1, u p.2) ∈ R} ∈ Γ₂ := by
  have hE : ComputablePred (· ∈ {q : ℕ × ℕ | q.1 = u q.2}) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun q : ℕ × ℕ ↦ (q.1, u q.2), Computable.fst.pair (hu.comp Computable.snd),
        fun _ ↦ Iff.rfl⟩ computablePred_nat_prod_eq
  have hEq :
      {p : X × ℕ | (p.1, u p.2) ∈ R} =
        {p : X × ℕ | ∃ m : ℕ, (p.1, m) ∈ R ∧ (m, p.2) ∈ {q : ℕ × ℕ | q.1 = u q.2}} := by
    ext ⟨x, n⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨u n, h, rfl⟩, fun ⟨_, hm, heq⟩ ↦ heq ▸ hm⟩
  rw [hEq]
  exact hΓ.exists_nat_computable_mem_two hR hE

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, $\Gamma_1$ is closed under bounded
existential number quantification $\exists m < k$. -/
theorem IsSigmaPointclass.exists_lt_mem_one {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {R : Set (X × ℕ)} (hR : R ∈ Γ₂) (k : ℕ) :
    {x : X | ∃ m < k, (x, m) ∈ R} ∈ Γ₁ := by
  induction k with
  | zero =>
    have hEq : {x : X | ∃ m < 0, (x, m) ∈ R} = ∅ := by ext x; simp
    rw [hEq]
    exact hΓ.empty_mem_one
  | succ k ih =>
    have hEq :
        {x : X | ∃ m < k + 1, (x, m) ∈ R} =
          {x : X | ∃ m < k, (x, m) ∈ R} ∪ {x : X | (x, k) ∈ R} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun ⟨m, hm, hxm⟩ ↦ hm.elim (fun h ↦ Or.inl ⟨m, h, hxm⟩) (fun h ↦ Or.inr (h ▸ hxm)),
        fun h ↦ h.elim (fun ⟨m, hm, hxm⟩ ↦ ⟨m, Or.inl hm, hxm⟩) (fun hxk ↦ ⟨k, Or.inr rfl, hxk⟩)⟩
    rw [hEq]
    exact hΓ.union_mem_one ih (hΓ.slice_mem hR k)

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$, $\Gamma_1$ is closed under bounded universal
number quantification $\forall m < k$. -/
theorem IsSigmaPointclass.forall_lt_mem_one {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {R : Set (X × ℕ)} (hR : R ∈ Γ₂) (k : ℕ) :
    {x : X | ∀ m < k, (x, m) ∈ R} ∈ Γ₁ := by
  induction k with
  | zero =>
    have hEq : {x : X | ∀ m < 0, (x, m) ∈ R} = Set.univ := by ext x; simp
    rw [hEq]
    exact hΓ.univ_mem_one
  | succ k ih =>
    have hEq :
        {x : X | ∀ m < k + 1, (x, m) ∈ R} =
          {x : X | ∀ m < k, (x, m) ∈ R} ∩ {x : X | (x, k) ∈ R} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun hx ↦ ⟨fun m hm ↦ hx m (Or.inl hm), hx k (Or.inr rfl)⟩,
        fun ⟨h1, h2⟩ m hm ↦ hm.elim (h1 m) (fun h ↦ h ▸ h2)⟩
    rw [hEq]
    exact hΓ.inter_mem_one ih (hΓ.slice_mem hR k)

/-- Componentwise binary intersection of two $\Sigma$-pointclasses on $X$ and $\mathbb{N}$ is again
a $\Sigma$-pointclass. -/
theorem IsSigmaPointclass.inter {Γ₁ Γ₁' : Set (Set X)} {Γ₂ Γ₂' : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) (hΓ' : IsSigmaPointclass Γ₁' Γ₂') :
    IsSigmaPointclass (Γ₁ ∩ Γ₁') (Γ₂ ∩ Γ₂') :=
  ⟨⟨hΓ.empty_mem_one, hΓ'.empty_mem_one⟩,
    ⟨hΓ.univ_mem_one, hΓ'.univ_mem_one⟩,
    fun _ hE ↦ ⟨hΓ.computable_snd_mem hE, hΓ'.computable_snd_mem hE⟩,
    fun _ hR k ↦ ⟨hΓ.slice_mem hR.1 k, hΓ'.slice_mem hR.2 k⟩,
    fun _ hA ↦ ⟨hΓ.fst_preimage_mem hA.1, hΓ'.fst_preimage_mem hA.2⟩,
    fun _ hA _ hB ↦ ⟨hΓ.inter_mem_one hA.1 hB.1, hΓ'.inter_mem_one hA.2 hB.2⟩,
    fun _ hA _ hB ↦ ⟨hΓ.union_mem_one hA.1 hB.1, hΓ'.union_mem_one hA.2 hB.2⟩,
    fun _ hR _ hS ↦ ⟨hΓ.inter_mem_two hR.1 hS.1, hΓ'.inter_mem_two hR.2 hS.2⟩,
    fun _ hR _ hS ↦ ⟨hΓ.union_mem_two hR.1 hS.1, hΓ'.union_mem_two hR.2 hS.2⟩,
    fun _ hR ↦ ⟨hΓ.exists_nat_mem_one hR.1, hΓ'.exists_nat_mem_one hR.2⟩,
    fun _ hR _ hE ↦
      ⟨hΓ.exists_nat_computable_mem_two hR.1 hE,
        hΓ'.exists_nat_computable_mem_two hR.2 hE⟩⟩

end SigmaPointclass

section GammaRecursive

variable {X Y : Type*}

/-- A function $f : X \to \mathbb{N}$ is $\Gamma$-recursive with respect to $(\Gamma_1, \Gamma_2)$
if relational substitution of $f$ preserves $(\Gamma_1, \Gamma_2)$:
1. for every $R \in \Gamma_2$, the substituted unary set $\{x \in X \mid (x, f(x)) \in R\}$ belongs
   to $\Gamma_1$; and
2. for every $R \in \Gamma_2$ and every computable binary relation
   $E \subseteq \mathbb{N} \times \mathbb{N}$, the binary pullback
   $\{(x, k) \in X \times \mathbb{N} \mid (x, f(x)) \in R \wedge (f(x), k) \in E\}$ belongs to
   $\Gamma_2$. -/
@[expose] def IsGammaRecursive (Γ₁ : Set (Set X)) (Γ₂ : Set (Set (X × ℕ))) (f : X → ℕ) : Prop :=
  (∀ R ∈ Γ₂, {x : X | (x, f x) ∈ R} ∈ Γ₁) ∧
  (∀ R ∈ Γ₂, ∀ E : Set (ℕ × ℕ), ComputablePred (· ∈ E) →
    {p : X × ℕ | (p.1, f p.1) ∈ R ∧ (f p.1, p.2) ∈ E} ∈ Γ₂)

/-- Equivalence characterization of `IsGammaRecursive`. -/
@[grind =]
lemma isGammaRecursive_iff {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))} {f : X → ℕ} :
    IsGammaRecursive Γ₁ Γ₂ f ↔
      (∀ R ∈ Γ₂, {x : X | (x, f x) ∈ R} ∈ Γ₁) ∧
      (∀ R ∈ Γ₂, ∀ E : Set (ℕ × ℕ), ComputablePred (· ∈ E) →
        {p : X × ℕ | (p.1, f p.1) ∈ R ∧ (f p.1, p.2) ∈ E} ∈ Γ₂) :=
  Iff.rfl

/-- If $f : X \to \mathbb{N}$ is $\Gamma$-recursive with respect to $(\Gamma_1, \Gamma_2)$, then
unary substitution along $f$ maps every relation $R \in \Gamma_2$ into $\Gamma_1$. -/
theorem IsGammaRecursive.subst_mem_one {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))} {f : X → ℕ}
    (hf : IsGammaRecursive Γ₁ Γ₂ f) {R : Set (X × ℕ)} (hR : R ∈ Γ₂) :
    {x : X | (x, f x) ∈ R} ∈ Γ₁ :=
  hf.1 R hR

/-- If $f : X \to \mathbb{N}$ is $\Gamma$-recursive with respect to $(\Gamma_1, \Gamma_2)$, then
for every $R \in \Gamma_2$ and every computable binary relation
$E \subseteq \mathbb{N} \times \mathbb{N}$, the binary pullback
$\{(x, k) \mid (x, f(x)) \in R \wedge (f(x), k) \in E\}$ belongs to $\Gamma_2$. -/
theorem IsGammaRecursive.subst_computable_mem_two {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    {f : X → ℕ} (hf : IsGammaRecursive Γ₁ Γ₂ f) {R : Set (X × ℕ)} (hR : R ∈ Γ₂)
    {E : Set (ℕ × ℕ)} (hE : ComputablePred (· ∈ E)) :
    {p : X × ℕ | (p.1, f p.1) ∈ R ∧ (f p.1, p.2) ∈ E} ∈ Γ₂ :=
  hf.2 R hR E hE

/-- For an arbitrary codomain $Y$, a function $g : X \to Y$ is $\Gamma$-substitutive with respect
to $(\Gamma_1, \Gamma_Y)$ if for every relation $R \in \Gamma_Y$, the substituted unary set
$\{x \in X \mid (x, g(x)) \in R\}$ belongs to $\Gamma_1$. -/
@[expose] def IsGammaSubstitutive (Γ₁ : Set (Set X)) (ΓY : Set (Set (X × Y))) (g : X → Y) : Prop :=
  ∀ R ∈ ΓY, {x : X | (x, g x) ∈ R} ∈ Γ₁

/-- Equivalence characterization of `IsGammaSubstitutive`. -/
@[grind =]
lemma isGammaSubstitutive_iff {Γ₁ : Set (Set X)} {ΓY : Set (Set (X × Y))} {g : X → Y} :
    IsGammaSubstitutive Γ₁ ΓY g ↔ ∀ R ∈ ΓY, {x : X | (x, g x) ∈ R} ∈ Γ₁ :=
  Iff.rfl

/-- Every $\Gamma$-recursive function $f : X \to \mathbb{N}$ is $\Gamma$-substitutive. -/
theorem IsGammaRecursive.isGammaSubstitutive {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    {f : X → ℕ} (hf : IsGammaRecursive Γ₁ Γ₂ f) :
    IsGammaSubstitutive Γ₁ Γ₂ f :=
  hf.1

/-- If $(\Gamma_1, \Gamma_2)$ is a $\Sigma$-pointclass on $X$ and $\mathbb{N}$ and
$f : X \to \mathbb{N}$ is $\Gamma$-recursive, then the graph (`Function.graph`) of $f$ belongs to
$\Gamma_2$. -/
theorem IsGammaRecursive.graph_mem {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {f : X → ℕ} (hf : IsGammaRecursive Γ₁ Γ₂ f) :
    Function.graph f ∈ Γ₂ := by
  have h :=
    hf.subst_computable_mem_two hΓ.univ_mem_two (E := {q : ℕ × ℕ | q.1 = q.2})
      computablePred_nat_prod_eq
  have hEq :
      {p : X × ℕ | (p.1, f p.1) ∈ (Set.univ : Set (X × ℕ)) ∧
        (f p.1, p.2) ∈ {q : ℕ × ℕ | q.1 = q.2}} = Function.graph f := by
    ext ⟨x, k⟩
    simp [Function.mem_graph]
  rwa [hEq] at h

/-- If $(\Gamma_1, \Gamma_2)$ is a $\Sigma$-pointclass on $X$ and $\mathbb{N}$ and the graph
(`Function.graph`) of $f : X \to \mathbb{N}$ belongs to $\Gamma_2$, then $f$ is
$\Gamma$-recursive. -/
theorem isGammaRecursive_of_graph_mem {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {f : X → ℕ} (hgraph : Function.graph f ∈ Γ₂) :
    IsGammaRecursive Γ₁ Γ₂ f := by
  refine ⟨fun R hR ↦ ?_, fun R hR E hE ↦ ?_⟩
  · rw [setOf_mem_comp_eq_setOf_exists_inter_graph]
    exact hΓ.exists_nat_mem_one (hΓ.inter_mem_two hR hgraph)
  · have hEq :
        {p : X × ℕ | (p.1, f p.1) ∈ R ∧ (f p.1, p.2) ∈ E} =
          {p : X × ℕ | ∃ m : ℕ, (p.1, m) ∈ R ∩ Function.graph f ∧ (m, p.2) ∈ E} := by
      ext ⟨x, k⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Function.mem_graph]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨f x, ⟨h1, rfl⟩, h2⟩,
        fun ⟨m, ⟨h1, hm⟩, h2⟩ ↦ ⟨hm.symm ▸ h1, hm.symm ▸ h2⟩⟩
    rw [hEq]
    exact hΓ.exists_nat_computable_mem_two (hΓ.inter_mem_two hR hgraph) hE

/-- Let $(\Gamma_1, \Gamma_2)$ be a $\Sigma$-pointclass on $X$ and $\mathbb{N}$. A function
$f : X \to \mathbb{N}$ is $\Gamma$-recursive if and only if its graph (`Function.graph`) belongs to
$\Gamma_2$. -/
theorem isGammaRecursive_iff_graph_mem {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {f : X → ℕ} :
    IsGammaRecursive Γ₁ Γ₂ f ↔ Function.graph f ∈ Γ₂ :=
  ⟨IsGammaRecursive.graph_mem hΓ, isGammaRecursive_of_graph_mem hΓ⟩

/-- For any codomain $Y$, if $\Gamma_Y \subseteq \mathcal{P}(X \times Y)$ is closed under binary
intersections and existential projection $\exists y \in Y$ into $\Gamma_1$, then every function
$g : X \to Y$ whose graph (`Function.graph`) belongs to $\Gamma_Y$ is $\Gamma$-substitutive. -/
theorem isGammaSubstitutive_of_graph_mem_of_exists_proj
    {Γ₁ : Set (Set X)} {ΓY : Set (Set (X × Y))}
    (hinter : ∀ R ∈ ΓY, ∀ S ∈ ΓY, R ∩ S ∈ ΓY)
    (hexists : ∀ R ∈ ΓY, {x : X | ∃ y : Y, (x, y) ∈ R} ∈ Γ₁)
    {g : X → Y} (hgraph : Function.graph g ∈ ΓY) :
    IsGammaSubstitutive Γ₁ ΓY g := by
  intro R hR
  rw [setOf_mem_comp_eq_setOf_exists_inter_graph]
  exact hexists (R ∩ Function.graph g) (hinter R hR (Function.graph g) hgraph)

/-- If $(\Gamma_1, \Gamma_2)$ is a $\Sigma$-pointclass and $f : X \to \mathbb{N}$ is
$\Gamma$-recursive, then the preimage $f^{-1}(E)$ of any computable subset $E \subseteq \mathbb{N}$
belongs to $\Gamma_1$. -/
theorem IsGammaRecursive.preimage_computable_mem_one {Γ₁ : Set (Set X)}
    {Γ₂ : Set (Set (X × ℕ))} (hΓ : IsSigmaPointclass Γ₁ Γ₂) {f : X → ℕ}
    (hf : IsGammaRecursive Γ₁ Γ₂ f) {E : Set ℕ} (hE : ComputablePred (· ∈ E)) :
    f ⁻¹' E ∈ Γ₁ := by
  simpa [Set.preimage] using hf.subst_mem_one (hΓ.computable_snd_mem hE)

/-- If $(\Gamma_1, \Gamma_2)$ is a $\Sigma$-pointclass and $f : X \to \mathbb{N}$ is
$\Gamma$-recursive, then for every $k \in \mathbb{N}$ the fiber $\{x \in X \mid f(x) = k\}$ belongs
to $\Gamma_1$. -/
theorem IsGammaRecursive.fiber_mem_one {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {f : X → ℕ} (hf : IsGammaRecursive Γ₁ Γ₂ f) (k : ℕ) :
    {x : X | f x = k} ∈ Γ₁ :=
  hf.preimage_computable_mem_one hΓ (E := {n : ℕ | n = k}) (computablePred_nat_eq_const k)

/-- In any $\Sigma$-pointclass $(\Gamma_1, \Gamma_2)$ on $X$ and $\mathbb{N}$, every constant
function $x \mapsto c$ ($c \in \mathbb{N}$) is $\Gamma$-recursive. -/
theorem isGammaRecursive_const {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) (c : ℕ) :
    IsGammaRecursive Γ₁ Γ₂ (fun _ : X ↦ c) := by
  rw [isGammaRecursive_iff_graph_mem hΓ]
  have hEq : Function.graph (fun _ : X ↦ c) = {p : X × ℕ | p.2 = c} := by
    ext ⟨x, k⟩
    simp [Function.mem_graph, eq_comm]
  rw [hEq]
  exact hΓ.snd_eq_mem c

/-- If $(\Gamma_1, \Gamma_2)$ is a $\Sigma$-pointclass, $\Gamma_2 \subseteq \Gamma'_2$, and
$f : X \to \mathbb{N}$ is $(\Gamma_1, \Gamma_2)$-recursive, then the graph (`Function.graph`) of $f$
belongs to $\Gamma'_2$. -/
theorem IsGammaRecursive.graph_mem_of_subset {Γ₁ : Set (Set X)}
    {Γ₂ Γ₂' : Set (Set (X × ℕ))} (hΓ : IsSigmaPointclass Γ₁ Γ₂) (hsub : Γ₂ ⊆ Γ₂')
    {f : X → ℕ} (hf : IsGammaRecursive Γ₁ Γ₂ f) :
    Function.graph f ∈ Γ₂' :=
  hsub (hf.graph_mem hΓ)

/-- Monotonicity of $\Gamma$-recursiveness across $\Sigma$-pointclasses: if $(\Gamma_1, \Gamma_2)$
and $(\Gamma'_1, \Gamma'_2)$ are $\Sigma$-pointclasses with $\Gamma_2 \subseteq \Gamma'_2$, then
every $(\Gamma_1, \Gamma_2)$-recursive function $f : X \to \mathbb{N}$ is also
$(\Gamma'_1, \Gamma'_2)$-recursive. -/
theorem IsGammaRecursive.of_subset {Γ₁ Γ₁' : Set (Set X)} {Γ₂ Γ₂' : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) (hΓ' : IsSigmaPointclass Γ₁' Γ₂') (hsub : Γ₂ ⊆ Γ₂')
    {f : X → ℕ} (hf : IsGammaRecursive Γ₁ Γ₂ f) :
    IsGammaRecursive Γ₁' Γ₂' f :=
  isGammaRecursive_of_graph_mem hΓ' (hf.graph_mem_of_subset hΓ hsub)

/-- Postcomposing a $\Gamma$-recursive map $f : X \to \mathbb{N}$ with any computable function
$h : \mathbb{N} \to \mathbb{N}$ yields a $\Gamma$-recursive map $h \circ f$. -/
theorem IsGammaRecursive.comp_computable {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {f : X → ℕ} (hf : IsGammaRecursive Γ₁ Γ₂ f)
    {h : ℕ → ℕ} (hh : Computable h) :
    IsGammaRecursive Γ₁ Γ₂ (h ∘ f) := by
  rw [isGammaRecursive_iff_graph_mem hΓ]
  have hE : ComputablePred (· ∈ {q : ℕ × ℕ | h q.1 = q.2}) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun q : ℕ × ℕ ↦ (h q.1, q.2), (hh.comp Computable.fst).pair Computable.snd,
        fun _ ↦ Iff.rfl⟩ computablePred_nat_prod_eq
  have hEq :
      Function.graph (h ∘ f) =
        {p : X × ℕ | ∃ m : ℕ, (p.1, m) ∈ Function.graph f ∧
          (m, p.2) ∈ {q : ℕ × ℕ | h q.1 = q.2}} := by
    ext ⟨x, k⟩
    simp only [Function.mem_graph, Function.comp_apply, Set.mem_ofPred_eq]
    exact ⟨fun hfk ↦ ⟨f x, rfl, hfk⟩, fun ⟨m, hm, hmk⟩ ↦ hm.symm ▸ hmk⟩
  rw [hEq]
  exact hΓ.exists_nat_computable_mem_two (hf.graph_mem hΓ) hE

/-- Pairing two $\Gamma$-recursive maps $f, g : X \to \mathbb{N}$ via `Nat.pair` yields a
$\Gamma$-recursive map. -/
theorem IsGammaRecursive.natPair {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {f g : X → ℕ}
    (hf : IsGammaRecursive Γ₁ Γ₂ f) (hg : IsGammaRecursive Γ₁ Γ₂ g) :
    IsGammaRecursive Γ₁ Γ₂ (fun x ↦ Nat.pair (f x) (g x)) := by
  rw [isGammaRecursive_iff_graph_mem hΓ]
  have hEq :
      Function.graph (fun x ↦ Nat.pair (f x) (g x)) =
        {p : X × ℕ | (p.1, (Nat.unpair p.2).1) ∈ Function.graph f} ∩
          {p : X × ℕ | (p.1, (Nat.unpair p.2).2) ∈ Function.graph g} := by
    ext ⟨x, k⟩
    simp only [Function.mem_graph, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      simp [Nat.unpair_pair]
    · rintro ⟨hf1, hg2⟩
      rw [hf1, hg2, Nat.pair_unpair]
  rw [hEq]
  exact hΓ.inter_mem_two
    (hΓ.computable_nat_pullback_mem_two (Computable.fst.comp Computable.unpair) (hf.graph_mem hΓ))
    (hΓ.computable_nat_pullback_mem_two (Computable.snd.comp Computable.unpair) (hg.graph_mem hΓ))

/-- Combining two $\Gamma$-recursive maps $f, g : X \to \mathbb{N}$ through any binary computable
operation $H : \mathbb{N} \times \mathbb{N} \to \mathbb{N}$ yields a $\Gamma$-recursive map. -/
theorem IsGammaRecursive.comp₂_computable {Γ₁ : Set (Set X)} {Γ₂ : Set (Set (X × ℕ))}
    (hΓ : IsSigmaPointclass Γ₁ Γ₂) {f g : X → ℕ}
    (hf : IsGammaRecursive Γ₁ Γ₂ f) (hg : IsGammaRecursive Γ₁ Γ₂ g)
    {H : ℕ × ℕ → ℕ} (hH : Computable H) :
    IsGammaRecursive Γ₁ Γ₂ (fun x ↦ H (f x, g x)) := by
  have hHu : Computable (H ∘ Nat.unpair) := hH.comp Computable.unpair
  have hcomp := (hf.natPair hΓ hg).comp_computable hΓ hHu
  have hEq : ((H ∘ Nat.unpair) ∘ fun x ↦ Nat.pair (f x) (g x)) = fun x ↦ H (f x, g x) := by
    ext x
    simp [Nat.unpair_pair]
  rwa [hEq] at hcomp

/-- Piecewise combination of two $\Gamma$-recursive maps $f, g : X \to \mathbb{N}$ along a set
$A \subseteq X$ with $A \in \Gamma_1$ and $A^c \in \Gamma_1$ is $\Gamma$-recursive. -/
theorem IsGammaRecursive.piecewise_of_mem_of_compl_mem {Γ₁ : Set (Set X)}
    {Γ₂ : Set (Set (X × ℕ))} (hΓ : IsSigmaPointclass Γ₁ Γ₂)
    {A : Set X} [DecidablePred (· ∈ A)] (hA : A ∈ Γ₁) (hAc : Aᶜ ∈ Γ₁)
    {f g : X → ℕ} (hf : IsGammaRecursive Γ₁ Γ₂ f) (hg : IsGammaRecursive Γ₁ Γ₂ g) :
    IsGammaRecursive Γ₁ Γ₂ (A.piecewise f g) := by
  rw [isGammaRecursive_iff_graph_mem hΓ]
  have hA2 : A ×ˢ (Set.univ : Set ℕ) ∈ Γ₂ := by
    have hEqA : A ×ˢ (Set.univ : Set ℕ) = {p : X × ℕ | p.1 ∈ A} := by ext ⟨x, k⟩; simp
    rw [hEqA]
    exact hΓ.fst_preimage_mem hA
  have hAc2 : Aᶜ ×ˢ (Set.univ : Set ℕ) ∈ Γ₂ := by
    have hEqAc : Aᶜ ×ˢ (Set.univ : Set ℕ) = {p : X × ℕ | p.1 ∈ Aᶜ} := by ext ⟨x, k⟩; simp
    rw [hEqAc]
    exact hΓ.fst_preimage_mem hAc
  have hEq :
      Function.graph (A.piecewise f g) =
        (A ×ˢ Set.univ ∩ Function.graph f) ∪ (Aᶜ ×ˢ Set.univ ∩ Function.graph g) := by
    ext ⟨x, k⟩
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hEq]
  exact hΓ.union_mem_two (hΓ.inter_mem_two hA2 (hf.graph_mem hΓ))
    (hΓ.inter_mem_two hAc2 (hg.graph_mem hΓ))

end GammaRecursive

section ArithmeticalAndREPointclasses

/-- On any type $X$, the full powerset pair $(\mathcal{P}(X), \mathcal{P}(X \times \mathbb{N}))$
is a Moschovakis $\Sigma$-pointclass. -/
theorem isSigmaPointclass_univ (X : Type*) :
    IsSigmaPointclass (Set.univ : Set (Set X)) (Set.univ : Set (Set (X × ℕ))) :=
  ⟨trivial, trivial, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
    fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- For every type $X$, there exist pointclasses $\Gamma_1 \subseteq \mathcal{P}(X)$ and
$\Gamma_2 \subseteq \mathcal{P}(X \times \mathbb{N})$ forming a $\Sigma$-pointclass. -/
theorem exists_isSigmaPointclass (X : Type*) :
    ∃ (Γ₁ : Set (Set X)) (Γ₂ : Set (Set (X × ℕ))), IsSigmaPointclass Γ₁ Γ₂ :=
  ⟨Set.univ, Set.univ, isSigmaPointclass_univ X⟩

/-- The degenerate pair $(\{\emptyset\}, \mathcal{P}(X \times \mathbb{N}))$ on a nonempty type $X$
is not a $\Sigma$-pointclass, since $X \notin \{\emptyset\}$. -/
theorem not_isSigmaPointclass_empty_univ {X : Type*} [Nonempty X] :
    ¬ IsSigmaPointclass ({∅} : Set (Set X)) (Set.univ : Set (Set (X × ℕ))) := by
  intro hΓ
  exact Set.univ_nonempty.ne_empty (Set.mem_singleton_iff.mp hΓ.univ_mem_one)

/-- On any type $X$, the predicate `IsSigmaPointclass` is non-tautological. -/
theorem exists_not_isSigmaPointclass (X : Type*) :
    ∃ (Γ₁ : Set (Set X)) (Γ₂ : Set (Set (X × ℕ))), ¬ IsSigmaPointclass Γ₁ Γ₂ :=
  ⟨∅, ∅, fun hΓ ↦ hΓ.empty_mem_one⟩

private lemma isSigma_of_computablePred {α : Type*} [Primcodable α] (Z : Set ℕ) (m : ℕ)
    {p : α → Prop} (hp : ComputablePred p) :
    TauCeti.ArithmeticalHierarchy.IsSigma Z m p := by
  classical
  exact (TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2
    ⟨fun x ↦ decide (p x), hp.decide.computableIn, fun _ ↦ decide_eq_true_iff⟩).of_le
    (Nat.zero_le m)

/-- On any primcodable type $X$, for every oracle $Z \subseteq \mathbb{N}$ and every
$n \in \mathbb{N}$, the relativized arithmetical pointclass pair $\Sigma^{0, Z}_{n+1}$ on $X$ and
$X \times \mathbb{N}$ forms a Moschovakis $\Sigma$-pointclass. -/
theorem isSigmaPointclass_arithmeticalSigma_succ (X : Type*) [Primcodable X] (Z : Set ℕ)
    (n : ℕ) :
    IsSigmaPointclass
      {A : Set X | TauCeti.ArithmeticalHierarchy.IsSigma Z (n + 1) (· ∈ A)}
      {R : Set (X × ℕ) | TauCeti.ArithmeticalHierarchy.IsSigma Z (n + 1) (· ∈ R)} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2
      ⟨fun _ ↦ false, ComputableIn.const false, fun _ ↦ by simp⟩).of_le (Nat.zero_le (n + 1))
  · exact (TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2
      ⟨fun _ ↦ true, ComputableIn.const true, fun _ ↦ by simp⟩).of_le (Nat.zero_le (n + 1))
  · intro E hE
    exact ((isSigma_of_computablePred Z (n + 1) hE).preimage ComputableIn.snd).of_eq
      (fun _ ↦ Iff.rfl)
  · intro R hR k
    exact (hR.preimage (ComputableIn.id.pair (ComputableIn.const k))).of_eq (fun _ ↦ Iff.rfl)
  · intro A hA
    exact (hA.preimage ComputableIn.fst).of_eq (fun _ ↦ Iff.rfl)
  · exact fun _ hA _ hB ↦ (hA.and hB).of_eq (fun _ ↦ Iff.rfl)
  · exact fun _ hA _ hB ↦ (hA.or hB).of_eq (fun _ ↦ Iff.rfl)
  · exact fun _ hR _ hS ↦ (hR.and hS).of_eq (fun _ ↦ Iff.rfl)
  · exact fun _ hR _ hS ↦ (hR.or hS).of_eq (fun _ ↦ Iff.rfl)
  · exact fun _ hR ↦ hR.exists_nat.of_eq (fun _ ↦ Iff.rfl)
  · intro R hR E hE
    have h1 := hR.preimage (β := (X × ℕ) × ℕ)
      ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd)
    have h2 := (isSigma_of_computablePred Z (n + 1) hE).preimage (β := (X × ℕ) × ℕ)
      (ComputableIn.snd.pair (ComputableIn.snd.comp ComputableIn.fst))
    exact (h1.and h2).exists_nat.of_eq (fun _ ↦ Iff.rfl)

/-- Every function $f : X \to \mathbb{N}$ on a primcodable type $X$ that is computable relative to
`Z.oracle` (`ComputableIn {Z.oracle} f`) is $\Gamma$-recursive with respect to the relativized
arithmetical pointclass $\Sigma^{0, Z}_{n+1}$. -/
theorem isGammaRecursive_arithmeticalSigma_succ_of_computableIn {X : Type*} [Primcodable X]
    {Z : Set ℕ} (n : ℕ) {f : X → ℕ} (hf : ComputableIn {Z.oracle} f) :
    IsGammaRecursive
      {A : Set X | TauCeti.ArithmeticalHierarchy.IsSigma Z (n + 1) (· ∈ A)}
      {R : Set (X × ℕ) | TauCeti.ArithmeticalHierarchy.IsSigma Z (n + 1) (· ∈ R)} f := by
  refine isGammaRecursive_of_graph_mem (isSigmaPointclass_arithmeticalSigma_succ X Z n) ?_
  have hEq := isSigma_of_computablePred Z (n + 1) computablePred_nat_prod_eq
  exact (hEq.preimage ((hf.comp ComputableIn.fst).pair ComputableIn.snd)).of_eq
    (fun _ ↦ Iff.rfl)

/-- On any primcodable type $X$, the lightface $\Sigma^0_1$ pointclass pair consisting of all
recursively enumerable (`REPred`) subsets of $X$ and of $X \times \mathbb{N}$ forms a Moschovakis
$\Sigma$-pointclass. -/
theorem isSigmaPointclass_rePred (X : Type*) [Primcodable X] :
    IsSigmaPointclass {A : Set X | REPred (· ∈ A)} {R : Set (X × ℕ) | REPred (· ∈ R)} := by
  have h1 :
      {A : Set X | REPred (· ∈ A)} =
        {A : Set X | TauCeti.ArithmeticalHierarchy.IsSigma ∅ 1 (· ∈ A)} := by
    ext A
    simp [TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred]
  have h2 :
      {R : Set (X × ℕ) | REPred (· ∈ R)} =
        {R : Set (X × ℕ) | TauCeti.ArithmeticalHierarchy.IsSigma ∅ 1 (· ∈ R)} := by
    ext R
    simp [TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred]
  rw [h1, h2]
  exact isSigmaPointclass_arithmeticalSigma_succ X ∅ 0

/-- For any computable function $f : X \to \mathbb{N}$ on a primcodable type $X$, its graph
(`Function.graph`) is a computable binary predicate on $X \times \mathbb{N}$. -/
theorem computablePred_graph_of_computable {X : Type*} [Primcodable X] {f : X → ℕ}
    (hf : Computable f) :
    ComputablePred (· ∈ Function.graph f) :=
  ComputablePred.computable_of_manyOneReducible
    ⟨fun p : X × ℕ ↦ (f p.1, p.2), (hf.comp Computable.fst).pair Computable.snd,
      fun _ ↦ Iff.rfl⟩ computablePred_nat_prod_eq

/-- Every computable function $f : X \to \mathbb{N}$ on a primcodable type $X$ is
$\Gamma$-recursive with respect to the lightface $\Sigma^0_1$ (`REPred`) pointclass. -/
theorem isGammaRecursive_rePred_of_computable {X : Type*} [Primcodable X] {f : X → ℕ}
    (hf : Computable f) :
    IsGammaRecursive {A : Set X | REPred (· ∈ A)} {R : Set (X × ℕ) | REPred (· ∈ R)} f :=
  isGammaRecursive_of_graph_mem (isSigmaPointclass_rePred X)
    (computablePred_graph_of_computable hf).to_re

/-- Every computable function $g : X \to Y$ between primcodable types $X$ and $Y$ is
$\Gamma$-substitutive with respect to the lightface $\Sigma^0_1$ (`REPred`) pointclass. -/
theorem isGammaSubstitutive_rePred_of_computable {X Y : Type*} [Primcodable X] [Primcodable Y]
    {g : X → Y} (hg : Computable g) :
    IsGammaSubstitutive {A : Set X | REPred (· ∈ A)} {R : Set (X × Y) | REPred (· ∈ R)} g := by
  intro R hR
  have hR' : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 1 (· ∈ R) :=
    TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred.2 hR
  have hsub := (hR'.preimage (ComputableIn.id.pair hg.computableIn)).of_eq
    (q := (· ∈ {x : X | (x, g x) ∈ R})) (fun _ ↦ Iff.rfl)
  exact TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred.1 hsub

/-- The successor function `Nat.succ` is $\Gamma$-recursive on $\mathbb{N}$ with respect to the
lightface $\Sigma^0_1$ (`REPred`) pointclass. -/
theorem isGammaRecursive_succ_rePred :
    IsGammaRecursive {A : Set ℕ | REPred (· ∈ A)} {R : Set (ℕ × ℕ) | REPred (· ∈ R)} Nat.succ :=
  isGammaRecursive_rePred_of_computable Computable.succ

/-- The successor function `Nat.succ` is $\Gamma$-substitutive on $\mathbb{N}$ with respect to the
lightface $\Sigma^0_1$ (`REPred`) pointclass. -/
theorem isGammaSubstitutive_succ_rePred :
    IsGammaSubstitutive {A : Set ℕ | REPred (· ∈ A)} {R : Set (ℕ × ℕ) | REPred (· ∈ R)}
      Nat.succ :=
  isGammaSubstitutive_rePred_of_computable Computable.succ

/-- The characteristic indicator `(∅ : Set ℕ).jump.indicator 1 : ℕ → ℕ` of the halting jump is not
$\Gamma$-substitutive with respect to the lightface $\Sigma^0_1$ (`REPred`) pointclass on
$\mathbb{N}$. -/
theorem not_isGammaSubstitutive_empty_jump_indicator_rePred :
    ¬ IsGammaSubstitutive {A : Set ℕ | REPred (· ∈ A)} {R : Set (ℕ × ℕ) | REPred (· ∈ R)}
        ((∅ : Set ℕ).jump.indicator 1) := by
  intro hsub
  have h0 : REPred (· ∈ {n : ℕ | ((∅ : Set ℕ).jump.indicator (1 : ℕ → ℕ)) n = 0}) :=
    hsub _ ((isSigmaPointclass_rePred ℕ).snd_eq_mem 0)
  have hcompl : REPred (fun n : ℕ ↦ ¬ n ∈ (∅ : Set ℕ).jump) :=
    h0.of_eq fun n ↦ by
      change (∅ : Set ℕ).jump.indicator (1 : ℕ → ℕ) n = 0 ↔ n ∉ (∅ : Set ℕ).jump
      by_cases hn : n ∈ (∅ : Set ℕ).jump
      · rw [Set.indicator_of_mem hn]
        exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ absurd hn h⟩
      · rw [Set.indicator_of_notMem hn]
        exact ⟨fun _ ↦ hn, fun _ ↦ rfl⟩
  have hre : REPred (· ∈ (∅ : Set ℕ).jump) :=
    TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred.1
      TauCeti.ArithmeticalHierarchy.isSigma_one_jump
  have hcomp : ComputablePred (· ∈ (∅ : Set ℕ).jump) :=
    ComputablePred.computable_iff_re_compl_re'.2 ⟨hre, hcompl⟩
  exact Set.not_jump_turingReducible (∅ : Set ℕ)
    ((Set.turingReducible_empty_iff (∅ : Set ℕ).jump).2 hcomp)

/-- There exists a function $f : \mathbb{N} \to \mathbb{N}$ that is not $\Gamma$-substitutive with
respect to the lightface $\Sigma^0_1$ (`REPred`) pointclass on $\mathbb{N}$. -/
theorem exists_not_isGammaSubstitutive_rePred_nat :
    ∃ f : ℕ → ℕ,
      ¬ IsGammaSubstitutive {A : Set ℕ | REPred (· ∈ A)} {R : Set (ℕ × ℕ) | REPred (· ∈ R)} f :=
  ⟨(∅ : Set ℕ).jump.indicator 1, not_isGammaSubstitutive_empty_jump_indicator_rePred⟩

/-- The characteristic indicator `(∅ : Set ℕ).jump.indicator 1 : ℕ → ℕ` of the halting jump is not
$\Gamma$-recursive with respect to the lightface $\Sigma^0_1$ (`REPred`) pointclass on
$\mathbb{N}$. -/
theorem not_isGammaRecursive_empty_jump_indicator_rePred :
    ¬ IsGammaRecursive {A : Set ℕ | REPred (· ∈ A)} {R : Set (ℕ × ℕ) | REPred (· ∈ R)}
        ((∅ : Set ℕ).jump.indicator 1) :=
  fun hrec ↦ not_isGammaSubstitutive_empty_jump_indicator_rePred hrec.isGammaSubstitutive

/-- There exists a function $f : \mathbb{N} \to \mathbb{N}$ that is not $\Gamma$-recursive with
respect to the lightface $\Sigma^0_1$ (`REPred`) pointclass on $\mathbb{N}$. -/
theorem exists_not_isGammaRecursive_rePred_nat :
    ∃ f : ℕ → ℕ,
      ¬ IsGammaRecursive {A : Set ℕ | REPred (· ∈ A)} {R : Set (ℕ × ℕ) | REPred (· ∈ R)} f :=
  ⟨(∅ : Set ℕ).jump.indicator 1, not_isGammaRecursive_empty_jump_indicator_rePred⟩

end ArithmeticalAndREPointclasses

end PaperLib.Descriptive
