module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
public import TauCeti.SetTheory.Descriptive.Tree

import PaperLib.Computability.TuringDegree.Basic
import Mathlib.Data.Fin.Tuple.Take
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Kleene Normal Form, Tree Representations, and Lightface $\Pi^1_1$ Sets

This module develops the effective descriptive theory of lightface coanalytic ($\Pi^1_1$),
lightface analytic ($\Sigma^1_1$), and lightface bi-analytic / hyperarithmetical ($\Delta^1_1$)
subsets of arbitrary primitive-codable spaces $X$ (`[Primcodable X]`), directly on top of
`Mathlib` computability and `TauCeti`'s descriptive trees, arithmetical hierarchy, and Turing
jump, under standard Lean axioms.

## Main definitions

* `PaperLib.Descriptive.IsLightfacePi11`: Kleene normal form for lightface $\Pi^1_1$ subsets
  of a primitive-codable space $X$ via universal Baire-sequence quantification over finite
  initial segments `List.ofFn (fun i : Fin m ↦ α i)`.
* `PaperLib.Descriptive.IsLightfaceSigma11` and `PaperLib.Descriptive.IsLightfaceDelta11`: the
  dual lightface analytic ($\Sigma^1_1$) and bi-analytic ($\Delta^1_1$) pointclasses.
* `PaperLib.Descriptive.kleeneTree`: the unsecured-sequence tree attached to a Boolean relation
  `R : X × List ℕ → Bool` and parameter `x : X`.
* `PaperLib.Descriptive.IsPi11Hard` and `PaperLib.Descriptive.IsPi11Complete`: many-one
  $\Pi^1_1$-hardness and $\Pi^1_1$-completeness on primitive-codable spaces.

## Main results

* `PaperLib.Descriptive.isLightfaceSigma11_iff_exists_computable`,
  `PaperLib.Descriptive.IsLightfacePi11.of_eq`, `PaperLib.Descriptive.IsLightfaceSigma11.of_eq`,
  and `PaperLib.Descriptive.IsLightfaceDelta11.of_eq`: dual existential normal form and pointwise
  extensionality of the lightface pointclasses.
* `PaperLib.Descriptive.computablePred_mem_kleeneTree`,
  `PaperLib.Descriptive.isWellFounded_kleeneTree_iff`,
  `PaperLib.Descriptive.isLightfacePi11_iff_exists_computable_tree`, and
  `PaperLib.Descriptive.exists_computable_tree_and_rank_lt_omega_one_of_isLightfacePi11`:
  effectivity of node membership, Kleene's tree representation theorem, and countable ordinal
  rank below $\omega_1$.
* Closure of `IsLightfacePi11`, `IsLightfaceSigma11`, and `IsLightfaceDelta11` under computable
  predicates, computable preimages, many-one and one-one reducibility, finite intersections and
  unions, and universal and existential natural-number quantification (`forall_nat`, `exists_nat`
  via Cantor pairing of Baire sequences).
* `PaperLib.Descriptive.IsPi11Hard.of_manyOneReducible`,
  `PaperLib.Descriptive.IsPi11Hard.of_oneOneReducible`,
  `PaperLib.Descriptive.IsPi11Complete.of_manyOneReducible`, and
  `PaperLib.Descriptive.IsPi11Complete.of_oneOneReducible`: upward transfer of
  $\Pi^1_1$-hardness and $\Pi^1_1$-completeness along many-one and one-one reductions.
* Inclusion of the full arithmetical hierarchy `TauCeti.ArithmeticalHierarchy.IsSigma ∅ n` and
  `IsPi ∅ n` inside `IsLightfaceDelta11`
  (`PaperLib.Descriptive.isLightfaceDelta11_of_arithmeticalSigma`,
  `PaperLib.Descriptive.isLightfaceDelta11_of_arithmeticalPi`,
  `PaperLib.Descriptive.isLightfaceDelta11_of_rePred`), closure of `IsLightfaceDelta11` on `ℕ`
  under the Turing jump (`PaperLib.Descriptive.IsLightfaceDelta11.jump`,
  `PaperLib.Descriptive.isLightfaceDelta11_iterate_jump`), strict separation from `ComputablePred`
  and `REPred` via `(∅ : Set ℕ).jump` and its complement
  (`PaperLib.Descriptive.exists_isLightfaceDelta11_and_not_rePred_nat`), discrete boldface
  collapse on `ℕ` (`PaperLib.Descriptive.analyticSet_subset_nat`,
  `PaperLib.Descriptive.analyticSet_compl_subset_nat`), and countability and Cantor
  non-membership (`PaperLib.Descriptive.countable_setOf_isLightfacePi11`,
  `PaperLib.Descriptive.exists_not_isLightfacePi11_and_not_isLightfaceSigma11`,
  `PaperLib.Descriptive.exists_not_isLightfaceDelta11`,
  `PaperLib.Descriptive.exists_not_isLightfaceDelta11_nat`).

## References

* S. C. Kleene, *On the forms of the predicates in the theory of constructive ordinals (second
  paper)*, Amer. J. Math. **77** (1955), 405–428.
* S. C. Kleene, *Arithmetical predicates and function quantifiers*, Trans. Amer. Math. Soc. **79**
  (1955), 312–340.
* S. C. Kleene, *Hierarchies of number-theoretic predicates*, Bull. Amer. Math. Soc. **61** (1955),
  193–213.
* H. Rogers, Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967,
  Chapter 16.
* P. Odifreddi, *Classical Recursion Theory*, Stud. Logic Found. Math. **125**, Elsevier, 1989.
* G. E. Sacks, *Higher Recursion Theory*, Perspect. Math. Logic, Springer, 1990.
* A. S. Kechris, *Classical Descriptive Set Theory*, Grad. Texts in Math. **156**, Springer, 1995.
* Y. N. Moschovakis, *Descriptive Set Theory* (2nd ed.), Math. Surveys Monogr. **155**, Amer. Math.
  Soc., 2009.

## Tags

descriptive set theory, effective descriptive set theory, lightface coanalytic, pi11, delta11,
kleene normal form, kleene tree, pi11-hardness, pi11-completeness
-/

public section

open scoped Ordinal

namespace PaperLib.Descriptive

/-! ### Internal computability and finite-prefix helpers -/

private lemma computablePred_eq_true {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : ComputablePred (fun a ↦ f a = true) :=
  Computable.computablePred (hf.of_eq fun a ↦ by cases f a <;> rfl)

private lemma computablePred_forall_lt {α : Type*} [Primcodable α] {p : α → ℕ → Prop}
    (hp : ComputablePred (fun x : α × ℕ ↦ p x.1 x.2)) :
    ComputablePred (fun x : α × ℕ ↦ ∀ y < x.2, p x.1 y) :=
  ((ComputablePred.exists_lt (p := fun a y ↦ ¬ p a y) hp.not).not).of_eq fun _ ↦
    ⟨fun h y hy ↦ Classical.byContradiction fun hny ↦ h ⟨y, hy, hny⟩,
      fun h ⟨y, hy, hny⟩ ↦ hny (h y hy)⟩

private lemma computablePred_exists_le {α : Type*} [Primcodable α] {p : α → ℕ → Prop}
    (hp : ComputablePred (fun x : α × ℕ ↦ p x.1 x.2)) {b : α → ℕ} (hb : Computable b) :
    ComputablePred (fun a : α ↦ ∃ y ≤ b a, p a y) := by
  refine (ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk _ (Computable.id.pair (Computable.succ.comp hb)))
    (ComputablePred.exists_lt (p := p) hp)).of_eq fun a ↦ ?_
  dsimp only [id_eq, Nat.succ_eq_add_one]
  simp only [Nat.lt_succ_iff]

private lemma computablePred_exists_take_true {X : Type*} [Primcodable X]
    {R : X × List ℕ → Bool} (hR : Computable R) :
    ComputablePred (fun p : X × List ℕ ↦ ∃ k ≤ p.2.length, R (p.1, p.2.take k) = true) := by
  have hstep : Computable (fun z : (X × List ℕ) × ℕ ↦ R (z.1.1, z.1.2.take z.2)) :=
    hR.comp ((Computable.fst.comp Computable.fst).pair
      (Primrec.list_take.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst)))
  exact computablePred_exists_le
    (p := fun (q : X × List ℕ) (k : ℕ) ↦ R (q.1, q.2.take k) = true)
    (computablePred_eq_true hstep)
    (Computable.list_length.comp Computable.snd)

private lemma take_ofFn_nat {A : Type*} (f : ℕ → A) {k m : ℕ} (hkm : k ≤ m) :
    (List.ofFn (fun i : Fin m ↦ f i)).take k = List.ofFn (fun i : Fin k ↦ f i) := by
  rw [← Fin.ofFn_take_eq_take_ofFn hkm]
  rfl

private lemma map_range_getD_ofFn {γ : ℕ → ℕ} {k m L : ℕ}
    (hki : ∀ i < m, Nat.pair k i < L) :
    (List.range m).map (fun i ↦ (List.ofFn (fun j : Fin L ↦ γ j)).getD (Nat.pair k i) 0) =
      List.ofFn (fun i : Fin m ↦ γ (Nat.pair k i)) := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have him : i < m := by simpa using hi₁
  have hlen : Nat.pair k i < (List.ofFn (fun j : Fin L ↦ γ j)).length := by
    simpa using hki i him
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn]

/-! ### 1. Kleene Normal Form on General Primcodable Spaces -/

section NormalForm

variable {X : Type*} [Primcodable X]

/-- Kleene normal form for a lightface coanalytic ($\Pi^1_1$) subset $A \subseteq X$ of a
primitive-codable space $X$: there exists a computable Boolean relation
$R : X \times \mathrm{List}\;\mathbb{N} \to \mathrm{Bool}$ such that for every $x \in X$,
$x \in A \iff \forall \alpha : \mathbb{N} \to \mathbb{N},\; \exists m : \mathbb{N},\;
R(x, \mathrm{List.ofFn}(i \mapsto \alpha(i))) = \mathrm{true}$. -/
@[expose] def IsLightfacePi11 (A : Set X) : Prop :=
  ∃ R : X × List ℕ → Bool, Computable R ∧
    ∀ x : X, x ∈ A ↔ ∀ α : ℕ → ℕ, ∃ m : ℕ, R (x, List.ofFn (fun i : Fin m ↦ α i)) = true

/-- A subset $A \subseteq X$ of a primitive-codable space $X$ is lightface analytic ($\Sigma^1_1$)
when its complement $A^c$ is lightface coanalytic ($\Pi^1_1$). -/
@[expose] def IsLightfaceSigma11 (A : Set X) : Prop :=
  IsLightfacePi11 Aᶜ

/-- A subset $A \subseteq X$ of a primitive-codable space $X$ is lightface bi-analytic /
hyperarithmetical ($\Delta^1_1$) when it is both lightface $\Pi^1_1$ and lightface $\Sigma^1_1$. -/
@[expose] def IsLightfaceDelta11 (A : Set X) : Prop :=
  IsLightfacePi11 A ∧ IsLightfaceSigma11 A

/-- Definitional unfolding of `IsLightfacePi11`. -/
theorem isLightfacePi11_def (A : Set X) :
    IsLightfacePi11 A =
      (∃ R : X × List ℕ → Bool, Computable R ∧
        ∀ x : X, x ∈ A ↔ ∀ α : ℕ → ℕ, ∃ m : ℕ, R (x, List.ofFn (fun i : Fin m ↦ α i)) = true) :=
  rfl

/-- Equivalence characterization of `IsLightfacePi11` via Kleene's normal form. -/
theorem isLightfacePi11_iff {A : Set X} :
    IsLightfacePi11 A ↔
      ∃ R : X × List ℕ → Bool, Computable R ∧
        ∀ x : X, x ∈ A ↔ ∀ α : ℕ → ℕ, ∃ m : ℕ, R (x, List.ofFn (fun i : Fin m ↦ α i)) = true :=
  Iff.rfl

/-- Definitional unfolding of `IsLightfaceSigma11`. -/
theorem isLightfaceSigma11_def (A : Set X) :
    IsLightfaceSigma11 A = IsLightfacePi11 Aᶜ :=
  rfl

/-- Characterization of lightface $\Sigma^1_1$ subsets via complementation into lightface
$\Pi^1_1$. -/
theorem isLightfaceSigma11_iff {A : Set X} :
    IsLightfaceSigma11 A ↔ IsLightfacePi11 Aᶜ :=
  Iff.rfl

/-- Definitional unfolding of `IsLightfaceDelta11`. -/
theorem isLightfaceDelta11_def (A : Set X) :
    IsLightfaceDelta11 A = (IsLightfacePi11 A ∧ IsLightfaceSigma11 A) :=
  rfl

/-- Characterization of lightface $\Delta^1_1$ subsets as $\Pi^1_1 \cap \Sigma^1_1$. -/
theorem isLightfaceDelta11_iff {A : Set X} :
    IsLightfaceDelta11 A ↔ IsLightfacePi11 A ∧ IsLightfaceSigma11 A :=
  Iff.rfl

/-- A complement $A^c$ is lightface $\Pi^1_1$ if and only if $A$ is lightface $\Sigma^1_1$. -/
@[simp, grind =]
theorem isLightfacePi11_compl_iff {A : Set X} :
    IsLightfacePi11 Aᶜ ↔ IsLightfaceSigma11 A :=
  Iff.rfl

/-- A complement $A^c$ is lightface $\Sigma^1_1$ if and only if $A$ is lightface $\Pi^1_1$. -/
@[simp, grind =]
theorem isLightfaceSigma11_compl_iff {A : Set X} :
    IsLightfaceSigma11 Aᶜ ↔ IsLightfacePi11 A := by
  rw [isLightfaceSigma11_iff, compl_compl]

/-- The lightface ambiguous pointclass $\Delta^1_1$ is closed under complementation. -/
@[simp, grind =]
theorem isLightfaceDelta11_compl_iff {A : Set X} :
    IsLightfaceDelta11 Aᶜ ↔ IsLightfaceDelta11 A := by
  rw [isLightfaceDelta11_iff, isLightfaceDelta11_iff, isLightfacePi11_compl_iff,
    isLightfaceSigma11_compl_iff, and_comm]

/-- Dual existential-sequence normal form for lightface $\Sigma^1_1$ subsets of a primitive-codable
space $X$: $A \subseteq X$ is lightface $\Sigma^1_1$ if and only if there exists a computable
Boolean relation $R : X \times \mathrm{List}\;\mathbb{N} \to \mathrm{Bool}$ such that
$x \in A \iff \exists \alpha : \mathbb{N} \to \mathbb{N},\; \forall m : \mathbb{N},\;
R(x, \mathrm{List.ofFn}(i \mapsto \alpha(i))) = \mathrm{true}$. -/
theorem isLightfaceSigma11_iff_exists_computable {A : Set X} :
    IsLightfaceSigma11 A ↔
      ∃ R : X × List ℕ → Bool, Computable R ∧
        ∀ x : X, x ∈ A ↔
          ∃ α : ℕ → ℕ, ∀ m : ℕ, R (x, List.ofFn (fun i : Fin m ↦ α i)) = true := by
  constructor
  · rintro ⟨R, hR, hA⟩
    refine ⟨fun p ↦ !(R p), Primrec.not.to_comp.comp hR, fun x ↦ ?_⟩
    have hx := (hA x).not
    simp only [Set.mem_compl_iff, Classical.not_not, not_forall, not_exists,
      Bool.not_eq_true] at hx
    simpa only [Bool.not_eq_true'] using hx
  · rintro ⟨R, hR, hA⟩
    refine ⟨fun p ↦ !(R p), Primrec.not.to_comp.comp hR, fun x ↦ ?_⟩
    rw [Set.mem_compl_iff, hA x]
    simp only [not_exists, not_forall, Bool.not_eq_true, Bool.not_eq_true']

/-- Extensionality transfer for `IsLightfacePi11`. -/
theorem IsLightfacePi11.of_eq {A B : Set X} (hA : IsLightfacePi11 A)
    (h : ∀ x : X, x ∈ A ↔ x ∈ B) : IsLightfacePi11 B :=
  (Set.ext h : A = B) ▸ hA

/-- Extensionality transfer for `IsLightfaceSigma11`. -/
theorem IsLightfaceSigma11.of_eq {A B : Set X} (hA : IsLightfaceSigma11 A)
    (h : ∀ x : X, x ∈ A ↔ x ∈ B) : IsLightfaceSigma11 B :=
  (Set.ext h : A = B) ▸ hA

/-- Extensionality transfer for `IsLightfaceDelta11`. -/
theorem IsLightfaceDelta11.of_eq {A B : Set X} (hA : IsLightfaceDelta11 A)
    (h : ∀ x : X, x ∈ A ↔ x ∈ B) : IsLightfaceDelta11 B :=
  (Set.ext h : A = B) ▸ hA

end NormalForm

/-! ### 2. Kleene Unsecured-Sequence Tree & Tree Representation Theorem -/

section KleeneTree

/-- The **Kleene tree** of unsecured finite sequences associated with a Boolean relation
$R : X \times \mathrm{List}\;\mathbb{N} \to \mathrm{Bool}$ at parameter $x \in X$: a finite
sequence $u \in \mathrm{List}\;\mathbb{N}$ belongs to `kleeneTree R x` precisely when
$R(x, u.\mathrm{take}\;k) = \mathrm{false}$ for every prefix length $k \le |u|$. -/
@[expose] def kleeneTree {X : Type*} (R : X × List ℕ → Bool) (x : X) :
    _root_.Descriptive.tree ℕ :=
  ⟨{u : List ℕ | ∀ k ≤ u.length, R (x, u.take k) = false}, fun u a hu k hk ↦ by
    have hka : k ≤ (u ++ [a]).length := hk.trans (by simp)
    have htake : (u ++ [a]).take k = u.take k := List.take_eq_left_iff.mpr (Or.inr hk)
    simpa only [htake] using hu k hka⟩

/-- Definitional unfolding of the underlying node set of `kleeneTree R x`. -/
theorem kleeneTree_def {X : Type*} (R : X × List ℕ → Bool) (x : X) :
    (kleeneTree R x : Set (List ℕ)) =
      {u : List ℕ | ∀ k ≤ u.length, R (x, u.take k) = false} :=
  rfl

/-- Membership characterization for nodes of the Kleene unsecured-sequence tree
`kleeneTree R x`. -/
@[grind =]
theorem mem_kleeneTree_iff {X : Type*} {R : X × List ℕ → Bool} {x : X} {u : List ℕ} :
    u ∈ kleeneTree R x ↔ ∀ k ≤ u.length, R (x, u.take k) = false :=
  Iff.rfl

/-- Node membership `(x, u) ↦ u ∈ kleeneTree R x` is a computable predicate uniformly in the
parameter $x \in X$ and finite sequence $u \in \mathrm{List}\;\mathbb{N}$ whenever $R$ is
computable. -/
theorem computablePred_mem_kleeneTree {X : Type*} [Primcodable X] {R : X × List ℕ → Bool}
    (hR : Computable R) :
    ComputablePred (fun p : X × List ℕ ↦ p.2 ∈ kleeneTree R p.1) := by
  refine ((computablePred_exists_take_true hR).not).of_eq fun p ↦ ?_
  simp only [mem_kleeneTree_iff, not_exists, not_and, Bool.not_eq_true]

/-- The Kleene tree `kleeneTree R x` is well-founded if and only if every infinite sequence
$\alpha : \mathbb{N} \to \mathbb{N}$ has a finite initial segment secured by $R$ at $x$. -/
theorem isWellFounded_kleeneTree_iff {X : Type*} {R : X × List ℕ → Bool} {x : X} :
    _root_.Descriptive.Tree.IsWellFounded (kleeneTree R x) ↔
      ∀ α : ℕ → ℕ, ∃ m : ℕ, R (x, List.ofFn (fun i : Fin m ↦ α i)) = true := by
  rw [_root_.Descriptive.Tree.isWellFounded_iff_forall_exists_notMem]
  refine forall_congr' fun α ↦ ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    rw [mem_kleeneTree_iff] at hn
    simp only [List.length_ofFn, not_forall, Bool.not_eq_false] at hn
    obtain ⟨k, hkn, hk⟩ := hn
    exact ⟨k, by simpa only [take_ofFn_nat α hkn] using hk⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, fun hmem ↦ ?_⟩
    have hfalse := (mem_kleeneTree_iff.mp hmem) m (by simp)
    rw [take_ofFn_nat α le_rfl] at hfalse
    exact Bool.false_ne_true (hfalse.symm.trans hm)

/-- **Kleene's Tree Representation Theorem.** A subset $A \subseteq X$ of a primitive-codable space
$X$ is lightface $\Pi^1_1$ if and only if there exists a uniformly computable family of descriptive
trees $T : X \to \mathrm{Descriptive.tree}\;\mathbb{N}$ such that $x \in A$ holds precisely when
$T(x)$ is well-founded. -/
theorem isLightfacePi11_iff_exists_computable_tree {X : Type*} [Primcodable X] {A : Set X} :
    IsLightfacePi11 A ↔
      ∃ T : X → _root_.Descriptive.tree ℕ,
        ComputablePred (fun p : X × List ℕ ↦ p.2 ∈ T p.1) ∧
        ∀ x : X, x ∈ A ↔ _root_.Descriptive.Tree.IsWellFounded (T x) := by
  constructor
  · rintro ⟨R, hR, hA⟩
    exact ⟨kleeneTree R, computablePred_mem_kleeneTree hR,
      fun x ↦ (hA x).trans isWellFounded_kleeneTree_iff.symm⟩
  · rintro ⟨T, hT_comp, hT_wf⟩
    obtain ⟨R, hR, hR_eq⟩ := ComputablePred.computable_iff.mp hT_comp.not
    refine ⟨R, hR, fun x ↦ ?_⟩
    rw [hT_wf x, _root_.Descriptive.Tree.isWellFounded_iff_forall_exists_notMem]
    refine forall_congr' fun α ↦ exists_congr fun m ↦ ?_
    exact Iff.of_eq (congrFun hR_eq (x, List.ofFn (fun i : Fin m ↦ α i)))

/-- Every lightface $\Pi^1_1$ subset $A \subseteq X$ of a primitive-codable space $X$ is
represented by a uniformly computable family of trees
$T : X \to \mathrm{Descriptive.tree}\;\mathbb{N}$ whose ordinal rank satisfies
$\mathrm{rank}(T(x)) < \omega_1$ for every $x \in A$. -/
theorem exists_computable_tree_and_rank_lt_omega_one_of_isLightfacePi11
    {X : Type*} [Primcodable X] {A : Set X} (hA : IsLightfacePi11 A) :
    ∃ T : X → _root_.Descriptive.tree ℕ,
      ComputablePred (fun p : X × List ℕ ↦ p.2 ∈ T p.1) ∧
      (∀ x : X, x ∈ A ↔ _root_.Descriptive.Tree.IsWellFounded (T x)) ∧
      ∀ x ∈ A, _root_.Descriptive.Tree.rank (T x) < ω₁ := by
  obtain ⟨T, hT_comp, hT_wf⟩ := isLightfacePi11_iff_exists_computable_tree.mp hA
  exact ⟨T, hT_comp, hT_wf, fun x hx ↦ ((hT_wf x).mp hx).rank_lt_omega_one⟩

end KleeneTree

/-! ### 3. Number-Quantifier Absorption & Lattice Closure -/

section Closure

variable {X Y : Type*} [Primcodable X] [Primcodable Y]

/-- Every computable subset $A \subseteq X$ of a primitive-codable space $X$ is lightface
$\Pi^1_1$. -/
theorem IsLightfacePi11.of_computablePred {A : Set X} (hA : ComputablePred (· ∈ A)) :
    IsLightfacePi11 A := by
  obtain ⟨f, hf, hEq⟩ := ComputablePred.computable_iff.mp hA
  refine ⟨fun p : X × List ℕ ↦ f p.1, hf.comp Computable.fst, fun x ↦ ?_⟩
  have hx : (x ∈ A) = (f x = true) := congrFun hEq x
  rw [hx]
  exact ⟨fun h _ ↦ ⟨0, h⟩, fun h ↦ (h (fun _ ↦ 0)).choose_spec⟩

/-- Every computable subset $A \subseteq X$ of a primitive-codable space $X$ is lightface
$\Sigma^1_1$. -/
theorem IsLightfaceSigma11.of_computablePred {A : Set X} (hA : ComputablePred (· ∈ A)) :
    IsLightfaceSigma11 A :=
  IsLightfacePi11.of_computablePred (hA.not.of_eq fun x ↦ (Set.mem_compl_iff A x).symm)

/-- Every computable subset $A \subseteq X$ of a primitive-codable space $X$ is lightface
$\Delta^1_1$. -/
theorem IsLightfaceDelta11.of_computablePred {A : Set X} (hA : ComputablePred (· ∈ A)) :
    IsLightfaceDelta11 A :=
  ⟨IsLightfacePi11.of_computablePred hA, IsLightfaceSigma11.of_computablePred hA⟩

/-- The empty subset $\emptyset \subseteq X$ of a primitive-codable space $X$ is lightface
$\Delta^1_1$. -/
theorem isLightfaceDelta11_empty : IsLightfaceDelta11 (∅ : Set X) :=
  IsLightfaceDelta11.of_computablePred
    (Computable.computablePred ((Computable.const false).of_eq fun _ ↦ by simp))

/-- The empty subset $\emptyset \subseteq X$ of a primitive-codable space $X$ is lightface
$\Pi^1_1$. -/
theorem isLightfacePi11_empty : IsLightfacePi11 (∅ : Set X) :=
  isLightfaceDelta11_empty.1

/-- The empty subset $\emptyset \subseteq X$ of a primitive-codable space $X$ is lightface
$\Sigma^1_1$. -/
theorem isLightfaceSigma11_empty : IsLightfaceSigma11 (∅ : Set X) :=
  isLightfaceDelta11_empty.2

/-- The full subset $X$ of a primitive-codable space $X$ is lightface $\Delta^1_1$. -/
theorem isLightfaceDelta11_univ : IsLightfaceDelta11 (Set.univ : Set X) :=
  IsLightfaceDelta11.of_computablePred
    (Computable.computablePred ((Computable.const true).of_eq fun _ ↦ by simp))

/-- The full subset $X$ of a primitive-codable space $X$ is lightface $\Pi^1_1$. -/
theorem isLightfacePi11_univ : IsLightfacePi11 (Set.univ : Set X) :=
  isLightfaceDelta11_univ.1

/-- The full subset $X$ of a primitive-codable space $X$ is lightface $\Sigma^1_1$. -/
theorem isLightfaceSigma11_univ : IsLightfaceSigma11 (Set.univ : Set X) :=
  isLightfaceDelta11_univ.2

/-- Every singleton $\{x_0\} \subseteq X$ in a primitive-codable space $X$ is lightface
$\Delta^1_1$. -/
theorem isLightfaceDelta11_singleton (x₀ : X) : IsLightfaceDelta11 ({x₀} : Set X) :=
  IsLightfaceDelta11.of_computablePred
    ((Primrec.eq.comp Primrec.id (Primrec.const x₀)).computablePred.of_eq
      fun _ ↦ Set.mem_singleton_iff.symm)

/-- Every singleton $\{x_0\} \subseteq X$ in a primitive-codable space $X$ is lightface
$\Pi^1_1$. -/
theorem isLightfacePi11_singleton (x₀ : X) : IsLightfacePi11 ({x₀} : Set X) :=
  (isLightfaceDelta11_singleton x₀).1

/-- Every singleton $\{x_0\} \subseteq X$ in a primitive-codable space $X$ is lightface
$\Sigma^1_1$. -/
theorem isLightfaceSigma11_singleton (x₀ : X) : IsLightfaceSigma11 ({x₀} : Set X) :=
  (isLightfaceDelta11_singleton x₀).2

/-- Lightface $\Pi^1_1$ sets are closed under preimages by computable maps between
primitive-codable spaces. -/
theorem IsLightfacePi11.preimage_of_computable {A : Set Y} (hA : IsLightfacePi11 A)
    {f : X → Y} (hf : Computable f) :
    IsLightfacePi11 (f ⁻¹' A) := by
  rcases hA with ⟨R, hR, hRA⟩
  exact ⟨fun p : X × List ℕ ↦ R (f p.1, p.2),
    hR.comp ((hf.comp Computable.fst).pair Computable.snd), fun x ↦ hRA (f x)⟩

/-- Lightface $\Sigma^1_1$ sets are closed under preimages by computable maps between
primitive-codable spaces. -/
theorem IsLightfaceSigma11.preimage_of_computable {A : Set Y} (hA : IsLightfaceSigma11 A)
    {f : X → Y} (hf : Computable f) :
    IsLightfaceSigma11 (f ⁻¹' A) := by
  rw [isLightfaceSigma11_iff, ← Set.preimage_compl]
  exact IsLightfacePi11.preimage_of_computable hA hf

/-- Lightface $\Delta^1_1$ sets are closed under preimages by computable maps between
primitive-codable spaces. -/
theorem IsLightfaceDelta11.preimage_of_computable {A : Set Y} (hA : IsLightfaceDelta11 A)
    {f : X → Y} (hf : Computable f) :
    IsLightfaceDelta11 (f ⁻¹' A) :=
  ⟨hA.1.preimage_of_computable hf, hA.2.preimage_of_computable hf⟩

/-- Lightface $\Pi^1_1$ sets are downward closed under many-one reducibility. -/
theorem IsLightfacePi11.of_manyOneReducible {A : Set Y} {B : Set X}
    (hred : ManyOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfacePi11 A) :
    IsLightfacePi11 B := by
  rcases hred with ⟨f, hf, hiff⟩
  exact (Set.ext hiff : B = f ⁻¹' A) ▸ hA.preimage_of_computable hf

/-- Lightface $\Sigma^1_1$ sets are downward closed under many-one reducibility. -/
theorem IsLightfaceSigma11.of_manyOneReducible {A : Set Y} {B : Set X}
    (hred : ManyOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfaceSigma11 A) :
    IsLightfaceSigma11 B := by
  rcases hred with ⟨f, hf, hiff⟩
  exact (Set.ext hiff : B = f ⁻¹' A) ▸ hA.preimage_of_computable hf

/-- Lightface $\Delta^1_1$ sets are downward closed under many-one reducibility. -/
theorem IsLightfaceDelta11.of_manyOneReducible {A : Set Y} {B : Set X}
    (hred : ManyOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfaceDelta11 A) :
    IsLightfaceDelta11 B :=
  ⟨hA.1.of_manyOneReducible hred, hA.2.of_manyOneReducible hred⟩

/-- Lightface $\Pi^1_1$ sets are downward closed under one-one reducibility. -/
theorem IsLightfacePi11.of_oneOneReducible {A : Set Y} {B : Set X}
    (hred : OneOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfacePi11 A) :
    IsLightfacePi11 B :=
  hA.of_manyOneReducible hred.to_many_one

/-- Lightface $\Sigma^1_1$ sets are downward closed under one-one reducibility. -/
theorem IsLightfaceSigma11.of_oneOneReducible {A : Set Y} {B : Set X}
    (hred : OneOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfaceSigma11 A) :
    IsLightfaceSigma11 B :=
  hA.of_manyOneReducible hred.to_many_one

/-- Lightface $\Delta^1_1$ sets are downward closed under one-one reducibility. -/
theorem IsLightfaceDelta11.of_oneOneReducible {A : Set Y} {B : Set X}
    (hred : OneOneReducible (· ∈ B) (· ∈ A)) (hA : IsLightfaceDelta11 A) :
    IsLightfaceDelta11 B :=
  hA.of_manyOneReducible hred.to_many_one

/-- Lightface $\Pi^1_1$ subsets of a primitive-codable space $X$ are closed under binary
intersection: a prefix is secured for $A \cap B$ once it contains secured prefixes for both $A$
and $B$. -/
theorem IsLightfacePi11.inter {A B : Set X} (hA : IsLightfacePi11 A) (hB : IsLightfacePi11 B) :
    IsLightfacePi11 (A ∩ B) := by
  rcases hA with ⟨RA, hRA, hA_iff⟩
  rcases hB with ⟨RB, hRB, hB_iff⟩
  have hcomp := (computablePred_exists_take_true hRA).and (computablePred_exists_take_true hRB)
  obtain ⟨R, hR, hR_eq⟩ := ComputablePred.computable_iff.mp hcomp
  refine ⟨R, hR, fun x ↦ ?_⟩
  have hR_iff (u : List ℕ) : R (x, u) = true ↔
      (∃ m₁ ≤ u.length, RA (x, u.take m₁) = true) ∧
      (∃ m₂ ≤ u.length, RB (x, u.take m₂) = true) :=
    Iff.of_eq (congrFun hR_eq (x, u)).symm
  rw [Set.mem_inter_iff, hA_iff x, hB_iff x]
  constructor
  · rintro ⟨hxA, hxB⟩ α
    obtain ⟨m₁, hm₁⟩ := hxA α
    obtain ⟨m₂, hm₂⟩ := hxB α
    refine ⟨max m₁ m₂, (hR_iff _).mpr ⟨⟨m₁, ?_, ?_⟩, ⟨m₂, ?_, ?_⟩⟩⟩
    · simp only [List.length_ofFn, le_max_left]
    · simpa only [take_ofFn_nat α (le_max_left m₁ m₂)] using hm₁
    · simp only [List.length_ofFn, le_max_right]
    · simpa only [take_ofFn_nat α (le_max_right m₁ m₂)] using hm₂
  · intro h
    refine ⟨fun α ↦ ?_, fun α ↦ ?_⟩
    · obtain ⟨m, hm⟩ := h α
      obtain ⟨⟨m₁, hm₁, hRA₁⟩, -⟩ := (hR_iff _).mp hm
      have hm₁' : m₁ ≤ m := by simpa using hm₁
      exact ⟨m₁, by simpa only [take_ofFn_nat α hm₁'] using hRA₁⟩
    · obtain ⟨m, hm⟩ := h α
      obtain ⟨-, ⟨m₂, hm₂, hRB₂⟩⟩ := (hR_iff _).mp hm
      have hm₂' : m₂ ≤ m := by simpa using hm₂
      exact ⟨m₂, by simpa only [take_ofFn_nat α hm₂'] using hRB₂⟩

/-- Lightface $\Pi^1_1$ relations on $X \times \mathbb{N}$ are closed under universal
natural-number quantification: absorbing $\forall k : \mathbb{N}$ into the head of the quantified
Baire sequence. -/
theorem IsLightfacePi11.forall_nat {P : Set (X × ℕ)} (hP : IsLightfacePi11 P) :
    IsLightfacePi11 {x : X | ∀ k : ℕ, (x, k) ∈ P} := by
  rcases hP with ⟨R, hR, hP_iff⟩
  let R' : X × List ℕ → Bool :=
    fun p ↦ Option.casesOn p.2.head? false (fun k ↦ R ((p.1, k), p.2.tail))
  have hR' : Computable R' :=
    Computable.option_casesOn (Primrec.list_head?.to_comp.comp Computable.snd)
      (Computable.const false)
      (hR.comp (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
        (Primrec.list_tail.to_comp.comp (Computable.snd.comp Computable.fst)))).to₂
  refine ⟨R', hR', fun x ↦ ?_⟩
  simp only [Set.mem_ofPred]
  constructor
  · intro hx α
    obtain ⟨m, hm⟩ := (hP_iff (x, α 0)).mp (hx (α 0)) (fun j ↦ α (j + 1))
    refine ⟨m + 1, ?_⟩
    simpa only [R', List.ofFn_succ, Fin.val_zero, Fin.val_succ, List.head?_cons, List.tail_cons]
      using hm
  · intro h k
    rw [hP_iff (x, k)]
    intro β
    let α : ℕ → ℕ := fun n ↦ Nat.casesOn n k β
    have hα0 : α 0 = k := rfl
    have hαs (j : ℕ) : α (j + 1) = β j := rfl
    obtain ⟨m, hm⟩ := h α
    cases m with
    | zero =>
      simp only [R', List.ofFn_zero, List.head?_nil] at hm
      exact False.elim (Bool.false_ne_true hm)
    | succ m =>
      simp only [R', List.ofFn_succ, Fin.val_zero, Fin.val_succ, hα0, hαs, List.head?_cons,
        List.tail_cons] at hm
      exact ⟨m, hm⟩

/-- Lightface $\Pi^1_1$ relations on $X \times \mathbb{N}$ are closed under existential
natural-number quantification: absorbing $\exists k : \mathbb{N}$ into a single universal Baire
sequence quantifier via Cantor pairing `Nat.pair`. -/
theorem IsLightfacePi11.exists_nat {P : Set (X × ℕ)} (hP : IsLightfacePi11 P) :
    IsLightfacePi11 {x : X | ∃ k : ℕ, (x, k) ∈ P} := by
  rcases hP with ⟨R, hR, hP_iff⟩
  let seg : List ℕ × (ℕ × ℕ) → List ℕ :=
    fun a ↦ (List.range a.2.2).map (fun i ↦ List.getD a.1 (Nat.pair a.2.1 i) 0)
  have hseg : Primrec seg :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
        (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂
  have hw_k : Primrec (fun w : ((X × List ℕ) × ℕ) × ℕ ↦ w.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hw_len : Primrec (fun w : ((X × List ℕ) × ℕ) × ℕ ↦ w.1.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hpair_lt : ComputablePred (fun w : ((X × List ℕ) × ℕ) × ℕ ↦
      Nat.pair w.1.2 w.2 < w.1.1.2.length) :=
    (Primrec.nat_lt.comp (Primrec₂.natPair.comp hw_k Primrec.snd) hw_len).computablePred
  have hbound : ComputablePred (fun z : ((X × List ℕ) × ℕ) × ℕ ↦
      ∀ i < z.2, Nat.pair z.1.2 i < z.1.1.2.length) :=
    computablePred_forall_lt
      (p := fun (q : (X × List ℕ) × ℕ) (i : ℕ) ↦ Nat.pair q.2 i < q.1.2.length) hpair_lt
  have hz_x : Computable (fun z : ((X × List ℕ) × ℕ) × ℕ ↦ z.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hz_u : Computable (fun z : ((X × List ℕ) × ℕ) × ℕ ↦ z.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hz_k : Computable (fun z : ((X × List ℕ) × ℕ) × ℕ ↦ z.1.2) :=
    Computable.snd.comp Computable.fst
  have hz_m : Computable (fun z : ((X × List ℕ) × ℕ) × ℕ ↦ z.2) :=
    Computable.snd
  have heval : ComputablePred (fun z : ((X × List ℕ) × ℕ) × ℕ ↦
      R ((z.1.1.1, z.1.2), seg (z.1.1.2, (z.1.2, z.2))) = true) :=
    computablePred_eq_true
      (hR.comp ((hz_x.pair hz_k).pair (hseg.to_comp.comp (hz_u.pair (hz_k.pair hz_m)))))
  have hex_m : ComputablePred (fun q : (X × List ℕ) × ℕ ↦
      ∃ m ≤ q.1.2.length, (∀ i < m, Nat.pair q.2 i < q.1.2.length) ∧
        R ((q.1.1, q.2), seg (q.1.2, (q.2, m))) = true) :=
    computablePred_exists_le
      (p := fun (q : (X × List ℕ) × ℕ) (m : ℕ) ↦
        (∀ i < m, Nat.pair q.2 i < q.1.2.length) ∧
          R ((q.1.1, q.2), seg (q.1.2, (q.2, m))) = true)
      (hbound.and heval)
      (Computable.list_length.comp (Computable.snd.comp Computable.fst))
  have hex_km : ComputablePred (fun p : X × List ℕ ↦
      ∃ k ≤ p.2.length, ∃ m ≤ p.2.length, (∀ i < m, Nat.pair k i < p.2.length) ∧
        R ((p.1, k), seg (p.2, (k, m))) = true) :=
    computablePred_exists_le
      (p := fun (p : X × List ℕ) (k : ℕ) ↦
        ∃ m ≤ p.2.length, (∀ i < m, Nat.pair k i < p.2.length) ∧
          R ((p.1, k), seg (p.2, (k, m))) = true)
      hex_m
      (Computable.list_length.comp Computable.snd)
  obtain ⟨R', hR', hR'_eq⟩ := ComputablePred.computable_iff.mp hex_km
  refine ⟨R', hR', fun x ↦ ?_⟩
  have hR'_iff (u : List ℕ) : R' (x, u) = true ↔
      ∃ k ≤ u.length, ∃ m ≤ u.length, (∀ i < m, Nat.pair k i < u.length) ∧
        R ((x, k), seg (u, (k, m))) = true :=
    Iff.of_eq (congrFun hR'_eq (x, u)).symm
  simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨k, hxk⟩ γ
    obtain ⟨m, hm⟩ := (hP_iff (x, k)).mp hxk (fun i ↦ γ (Nat.pair k i))
    let L : ℕ := Nat.pair k m + 1
    have hkL : k ≤ L := (Nat.left_le_pair k m).trans (Nat.le_succ _)
    have hmL : m ≤ L := (Nat.right_le_pair k m).trans (Nat.le_succ _)
    have hki : ∀ i < m, Nat.pair k i < L :=
      fun i hi ↦ Nat.lt_succ_of_le (Nat.le_of_lt (Nat.pair_lt_pair_right k hi))
    refine ⟨L, (hR'_iff _).mpr ⟨k, by simpa using hkL, m, by simpa using hmL, ?_, ?_⟩⟩
    · intro i hi
      simpa only [List.length_ofFn] using hki i hi
    · dsimp only [seg]
      rwa [map_range_getD_ofFn hki]
  · intro h
    by_contra hnot
    push Not at hnot
    have hfalse : ∀ k : ℕ, ∃ α : ℕ → ℕ, ∀ m : ℕ,
        R ((x, k), List.ofFn (fun i : Fin m ↦ α i)) = false := by
      intro k
      have hk := (hP_iff (x, k)).not.mp (hnot k)
      simpa only [not_forall, not_exists, Bool.not_eq_true] using hk
    choose α_seq hα_seq using hfalse
    let γ : ℕ → ℕ := fun n ↦ α_seq (Nat.unpair n).1 (Nat.unpair n).2
    obtain ⟨L, hL⟩ := h γ
    obtain ⟨k, -, m, -, hki, htrue⟩ := (hR'_iff _).mp hL
    have hki' : ∀ i < m, Nat.pair k i < L := fun i hi ↦ by simpa using hki i hi
    dsimp only [seg] at htrue
    rw [map_range_getD_ofFn hki'] at htrue
    have hγ : (fun i : Fin m ↦ γ (Nat.pair k i)) = (fun i : Fin m ↦ α_seq k i) := by
      ext i
      simp [γ]
    rw [hγ] at htrue
    exact Bool.false_ne_true ((hα_seq k m).symm.trans htrue)

/-- Lightface $\Pi^1_1$ subsets of a primitive-codable space $X$ are closed under binary union,
obtained by existential natural-number quantification over a two-branch selector. -/
theorem IsLightfacePi11.union {A B : Set X} (hA : IsLightfacePi11 A) (hB : IsLightfacePi11 B) :
    IsLightfacePi11 (A ∪ B) := by
  rcases hA with ⟨RA, hRA, hA_iff⟩
  rcases hB with ⟨RB, hRB, hB_iff⟩
  let P : Set (X × ℕ) := {q | if q.2 = 0 then q.1 ∈ A else q.1 ∈ B}
  have hP : IsLightfacePi11 P := by
    refine ⟨fun q ↦ cond (q.1.2 == 0) (RA (q.1.1, q.2)) (RB (q.1.1, q.2)),
      Computable.cond
        (Primrec.beq.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 0))
        (hRA.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (hRB.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)), ?_⟩
    rintro ⟨x, k⟩
    cases k with
    | zero => simpa [P] using hA_iff x
    | succ k => simpa [P] using hB_iff x
  have hEq : A ∪ B = {x : X | ∃ k : ℕ, (x, k) ∈ P} := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred, P]
    exact ⟨fun h ↦ h.elim (fun hxA ↦ ⟨0, by simpa using hxA⟩)
      (fun hxB ↦ ⟨1, by simpa using hxB⟩),
      fun ⟨k, hk⟩ ↦ by by_cases hk0 : k = 0 <;> simp_all⟩
  exact hEq ▸ hP.exists_nat

/-- Lightface $\Sigma^1_1$ subsets of a primitive-codable space $X$ are closed under binary
union. -/
theorem IsLightfaceSigma11.union {A B : Set X} (hA : IsLightfaceSigma11 A)
    (hB : IsLightfaceSigma11 B) :
    IsLightfaceSigma11 (A ∪ B) := by
  rw [isLightfaceSigma11_iff, Set.compl_union]
  exact IsLightfacePi11.inter hA hB

/-- Lightface $\Sigma^1_1$ subsets of a primitive-codable space $X$ are closed under binary
intersection. -/
theorem IsLightfaceSigma11.inter {A B : Set X} (hA : IsLightfaceSigma11 A)
    (hB : IsLightfaceSigma11 B) :
    IsLightfaceSigma11 (A ∩ B) := by
  rw [isLightfaceSigma11_iff, Set.compl_inter]
  exact IsLightfacePi11.union hA hB

/-- Lightface $\Sigma^1_1$ relations on $X \times \mathbb{N}$ are closed under existential
natural-number quantification. -/
theorem IsLightfaceSigma11.exists_nat {P : Set (X × ℕ)} (hP : IsLightfaceSigma11 P) :
    IsLightfaceSigma11 {x : X | ∃ k : ℕ, (x, k) ∈ P} := by
  rw [isLightfaceSigma11_iff]
  have hEq : {x : X | ∃ k : ℕ, (x, k) ∈ P}ᶜ = {x : X | ∀ k : ℕ, (x, k) ∈ Pᶜ} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred, not_exists]
  exact hEq ▸ IsLightfacePi11.forall_nat hP

/-- Lightface $\Sigma^1_1$ relations on $X \times \mathbb{N}$ are closed under universal
natural-number quantification. -/
theorem IsLightfaceSigma11.forall_nat {P : Set (X × ℕ)} (hP : IsLightfaceSigma11 P) :
    IsLightfaceSigma11 {x : X | ∀ k : ℕ, (x, k) ∈ P} := by
  rw [isLightfaceSigma11_iff]
  have hEq : {x : X | ∀ k : ℕ, (x, k) ∈ P}ᶜ = {x : X | ∃ k : ℕ, (x, k) ∈ Pᶜ} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred, not_forall]
  exact hEq ▸ IsLightfacePi11.exists_nat hP

/-- Lightface $\Delta^1_1$ subsets of a primitive-codable space $X$ are closed under
complementation. -/
theorem IsLightfaceDelta11.compl {A : Set X} (hA : IsLightfaceDelta11 A) :
    IsLightfaceDelta11 Aᶜ :=
  isLightfaceDelta11_compl_iff.mpr hA

/-- Lightface $\Delta^1_1$ subsets of a primitive-codable space $X$ are closed under binary
intersection. -/
theorem IsLightfaceDelta11.inter {A B : Set X} (hA : IsLightfaceDelta11 A)
    (hB : IsLightfaceDelta11 B) :
    IsLightfaceDelta11 (A ∩ B) :=
  ⟨hA.1.inter hB.1, hA.2.inter hB.2⟩

/-- Lightface $\Delta^1_1$ subsets of a primitive-codable space $X$ are closed under binary
union. -/
theorem IsLightfaceDelta11.union {A B : Set X} (hA : IsLightfaceDelta11 A)
    (hB : IsLightfaceDelta11 B) :
    IsLightfaceDelta11 (A ∪ B) :=
  ⟨hA.1.union hB.1, hA.2.union hB.2⟩

/-- Lightface $\Delta^1_1$ relations on $X \times \mathbb{N}$ are closed under universal
natural-number quantification. -/
theorem IsLightfaceDelta11.forall_nat {P : Set (X × ℕ)} (hP : IsLightfaceDelta11 P) :
    IsLightfaceDelta11 {x : X | ∀ k : ℕ, (x, k) ∈ P} :=
  ⟨hP.1.forall_nat, hP.2.forall_nat⟩

/-- Lightface $\Delta^1_1$ relations on $X \times \mathbb{N}$ are closed under existential
natural-number quantification. -/
theorem IsLightfaceDelta11.exists_nat {P : Set (X × ℕ)} (hP : IsLightfaceDelta11 P) :
    IsLightfaceDelta11 {x : X | ∃ k : ℕ, (x, k) ∈ P} :=
  ⟨hP.1.exists_nat, hP.2.exists_nat⟩

end Closure

/-! ### 4. Many-One $\Pi^1_1$-Hardness and $\Pi^1_1$-Completeness -/

section Completeness

variable {X Y : Type*} [Primcodable X] [Primcodable Y]

/-- A subset $A \subseteq X$ of a primitive-codable space $X$ is **$\Pi^1_1$-hard** if every
lightface $\Pi^1_1$ subset $B \subseteq \mathbb{N}$ is many-one reducible to $A$. -/
@[expose] def IsPi11Hard (A : Set X) : Prop :=
  ∀ B : Set ℕ, IsLightfacePi11 B → ManyOneReducible (· ∈ B) (· ∈ A)

/-- Characterization of `IsPi11Hard` via universal many-one reducibility from lightface
$\Pi^1_1$ subsets of $\mathbb{N}$. -/
theorem isPi11Hard_iff {A : Set X} :
    IsPi11Hard A ↔ ∀ B : Set ℕ, IsLightfacePi11 B → ManyOneReducible (· ∈ B) (· ∈ A) :=
  Iff.rfl

/-- $\Pi^1_1$-hardness transfers upward along many-one reductions between primitive-codable
spaces. -/
theorem IsPi11Hard.of_manyOneReducible {A : Set X} {C : Set Y}
    (hred : ManyOneReducible (· ∈ A) (· ∈ C)) (hA : IsPi11Hard A) :
    IsPi11Hard C :=
  fun B hB ↦ (hA B hB).trans hred

/-- $\Pi^1_1$-hardness transfers upward along one-one reductions between primitive-codable
spaces. -/
theorem IsPi11Hard.of_oneOneReducible {A : Set X} {C : Set Y}
    (hred : OneOneReducible (· ∈ A) (· ∈ C)) (hA : IsPi11Hard A) :
    IsPi11Hard C :=
  hA.of_manyOneReducible hred.to_many_one

/-- A subset $A \subseteq X$ of a primitive-codable space $X$ is **$\Pi^1_1$-complete** if it is
both lightface $\Pi^1_1$ and $\Pi^1_1$-hard. -/
@[expose] def IsPi11Complete (A : Set X) : Prop :=
  IsLightfacePi11 A ∧ IsPi11Hard A

/-- Characterization of `IsPi11Complete` as the conjunction of `IsLightfacePi11` and
`IsPi11Hard`. -/
theorem isPi11Complete_iff {A : Set X} :
    IsPi11Complete A ↔ IsLightfacePi11 A ∧ IsPi11Hard A :=
  Iff.rfl

/-- Every $\Pi^1_1$-complete set is lightface $\Pi^1_1$. -/
theorem IsPi11Complete.isLightfacePi11 {A : Set X} (hA : IsPi11Complete A) :
    IsLightfacePi11 A :=
  hA.1

/-- Every $\Pi^1_1$-complete set is $\Pi^1_1$-hard. -/
theorem IsPi11Complete.isPi11Hard {A : Set X} (hA : IsPi11Complete A) :
    IsPi11Hard A :=
  hA.2

/-- Any lightface $\Pi^1_1$ set receiving a many-one reduction from a $\Pi^1_1$-complete set is
$\Pi^1_1$-complete. -/
theorem IsPi11Complete.of_manyOneReducible {A : Set X} {C : Set Y}
    (hred : ManyOneReducible (· ∈ A) (· ∈ C)) (hA : IsPi11Complete A)
    (hC : IsLightfacePi11 C) :
    IsPi11Complete C :=
  ⟨hC, hA.isPi11Hard.of_manyOneReducible hred⟩

/-- Any lightface $\Pi^1_1$ set receiving a one-one reduction from a $\Pi^1_1$-complete set is
$\Pi^1_1$-complete. -/
theorem IsPi11Complete.of_oneOneReducible {A : Set X} {C : Set Y}
    (hred : OneOneReducible (· ∈ A) (· ∈ C)) (hA : IsPi11Complete A)
    (hC : IsLightfacePi11 C) :
    IsPi11Complete C :=
  ⟨hC, hA.isPi11Hard.of_oneOneReducible hred⟩

end Completeness

/-! ### 5. Arithmetical Inclusion, Halting-Jump Separation, Discrete Collapse, and Countability -/

section ArithmeticalInclusion

/-- Every lightface arithmetical $\Sigma^0_n$ subset ($n \in \mathbb{N}$, relative to the empty
oracle) of a primitive-codable space $X$ is lightface $\Delta^1_1$. -/
theorem isLightfaceDelta11_of_arithmeticalSigma {X : Type*} [Primcodable X] {n : ℕ} {A : Set X}
    (hA : TauCeti.ArithmeticalHierarchy.IsSigma ∅ n (· ∈ A)) :
    IsLightfaceDelta11 A := by
  induction n generalizing X with
  | zero =>
    obtain ⟨b, hb, heq⟩ := TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.mp hA
    have hb_rec : RecursiveIn {fun _ : ℕ ↦ Part.some 0} (fun x ↦ Part.some (b x)) :=
      Set.oracle_empty ▸ hb.recursiveIn
    have hb_comp : Computable b :=
      hb_rec.partrec_of_const.of_eq_tot fun _ ↦ Part.mem_some _
    exact IsLightfaceDelta11.of_computablePred ((computablePred_eq_true hb_comp).of_eq heq)
  | succ n ih =>
    obtain ⟨q, hq, heq⟩ := TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.mp hA
    have hq_not : TauCeti.ArithmeticalHierarchy.IsSigma ∅ n
        (· ∈ ({a : X × ℕ | q a}ᶜ : Set (X × ℕ))) :=
      TauCeti.ArithmeticalHierarchy.isSigma_not_iff.mpr hq
    have hq_delta : IsLightfaceDelta11 {a : X × ℕ | q a} :=
      isLightfaceDelta11_compl_iff.mp (ih hq_not)
    exact (Set.ext heq : A = {x : X | ∃ y : ℕ, (x, y) ∈ {a : X × ℕ | q a}}).symm ▸
      hq_delta.exists_nat

/-- Every lightface arithmetical $\Pi^0_n$ subset ($n \in \mathbb{N}$, relative to the empty
oracle) of a primitive-codable space $X$ is lightface $\Delta^1_1$. -/
theorem isLightfaceDelta11_of_arithmeticalPi {X : Type*} [Primcodable X] {n : ℕ} {A : Set X}
    (hA : TauCeti.ArithmeticalHierarchy.IsPi ∅ n (· ∈ A)) :
    IsLightfaceDelta11 A :=
  isLightfaceDelta11_compl_iff.mp
    (isLightfaceDelta11_of_arithmeticalSigma
      (TauCeti.ArithmeticalHierarchy.isSigma_not_iff.mpr hA))

/-- Every lightface arithmetical $\Delta^0_n$ subset ($n \in \mathbb{N}$, relative to the empty
oracle) of a primitive-codable space $X$ is lightface $\Delta^1_1$. -/
theorem isLightfaceDelta11_of_arithmeticalDelta {X : Type*} [Primcodable X] {n : ℕ} {A : Set X}
    (hA : TauCeti.ArithmeticalHierarchy.IsDelta ∅ n (· ∈ A)) :
    IsLightfaceDelta11 A :=
  isLightfaceDelta11_of_arithmeticalSigma (TauCeti.ArithmeticalHierarchy.isDelta_iff.mp hA).1

/-- Every computably enumerable (`REPred`) subset of a primitive-codable space $X$ is lightface
$\Delta^1_1$. -/
theorem isLightfaceDelta11_of_rePred {X : Type*} [Primcodable X] {A : Set X}
    (hA : REPred (· ∈ A)) :
    IsLightfaceDelta11 A :=
  isLightfaceDelta11_of_arithmeticalSigma
    (TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred.mpr hA)

/-- Every computably enumerable (`REPred`) subset of a primitive-codable space $X$ is lightface
$\Pi^1_1$. -/
theorem isLightfacePi11_of_rePred {X : Type*} [Primcodable X] {A : Set X}
    (hA : REPred (· ∈ A)) :
    IsLightfacePi11 A :=
  (isLightfaceDelta11_of_rePred hA).1

/-- Every computably enumerable (`REPred`) subset of a primitive-codable space $X$ is lightface
$\Sigma^1_1$. -/
theorem isLightfaceSigma11_of_rePred {X : Type*} [Primcodable X] {A : Set X}
    (hA : REPred (· ∈ A)) :
    IsLightfaceSigma11 A :=
  (isLightfaceDelta11_of_rePred hA).2

end ArithmeticalInclusion

section JumpSeparation

/-- The Turing jump `(∅ : Set ℕ).jump` is lightface $\Delta^1_1$. -/
theorem isLightfaceDelta11_empty_jump : IsLightfaceDelta11 (∅ : Set ℕ).jump :=
  isLightfaceDelta11_of_rePred Set.rePred_jump_empty

/-- The Turing jump `(∅ : Set ℕ).jump` is lightface $\Pi^1_1$. -/
theorem isLightfacePi11_empty_jump : IsLightfacePi11 (∅ : Set ℕ).jump :=
  isLightfaceDelta11_empty_jump.1

/-- The Turing jump `(∅ : Set ℕ).jump` is lightface $\Sigma^1_1$. -/
theorem isLightfaceSigma11_empty_jump : IsLightfaceSigma11 (∅ : Set ℕ).jump :=
  isLightfaceDelta11_empty_jump.2

/-- The complement `(∅ : Set ℕ).jumpᶜ` of the halting jump is lightface $\Delta^1_1$. -/
theorem isLightfaceDelta11_compl_empty_jump : IsLightfaceDelta11 (∅ : Set ℕ).jumpᶜ :=
  isLightfaceDelta11_empty_jump.compl

/-- The complement `(∅ : Set ℕ).jumpᶜ` of the halting jump is lightface $\Pi^1_1$. -/
theorem isLightfacePi11_compl_empty_jump : IsLightfacePi11 (∅ : Set ℕ).jumpᶜ :=
  isLightfaceDelta11_compl_empty_jump.1

/-- The complement `(∅ : Set ℕ).jumpᶜ` of the halting jump is lightface $\Sigma^1_1$. -/
theorem isLightfaceSigma11_compl_empty_jump : IsLightfaceSigma11 (∅ : Set ℕ).jumpᶜ :=
  isLightfaceDelta11_compl_empty_jump.2

/-- Lightface $\Delta^1_1$ subsets of $\mathbb{N}$ are closed under the Turing jump: finite
oracle simulations with bounded use express membership in $A'$ via number quantification over
$A$ and $A^c$. -/
theorem IsLightfaceDelta11.jump {A : Set ℕ} (hA : IsLightfaceDelta11 A) :
    IsLightfaceDelta11 A.jump := by
  let haltPred : Set ((ℕ × ℕ) × ℕ) :=
    {p | (TauCeti.Oracle.Single.Code.evaln
      (TauCeti.Oracle.Single.Code.setAnswers (Finset.equivBitIndices p.2 : Set ℕ))
      p.1.2 (Denumerable.ofNat TauCeti.Oracle.Single.Code p.1.1) p.1.1).isSome = true}
  have hEvaln_prim : Primrec (fun q : ℕ × ℕ × TauCeti.Oracle.Single.Code × ℕ ↦
      TauCeti.Oracle.Single.Code.evaln
        (TauCeti.Oracle.Single.Code.setAnswers (Finset.equivBitIndices q.1 : Set ℕ))
        q.2.1 q.2.2.1 q.2.2.2) :=
    TauCeti.Oracle.Single.Code.primrec_evaln
      TauCeti.Oracle.Single.Code.primrec₂_setAnswers_equivBitIndices
  have hArgs_prim : Primrec (fun p : (ℕ × ℕ) × ℕ ↦
      (p.2, p.1.2, Denumerable.ofNat TauCeti.Oracle.Single.Code p.1.1, p.1.1)) :=
    Primrec.snd.pair ((Primrec.snd.comp Primrec.fst).pair
      (((Primrec.ofNat TauCeti.Oracle.Single.Code).comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.fst.comp Primrec.fst)))
  have hHalt_prim : Primrec (fun p : (ℕ × ℕ) × ℕ ↦
      (TauCeti.Oracle.Single.Code.evaln
        (TauCeti.Oracle.Single.Code.setAnswers (Finset.equivBitIndices p.2 : Set ℕ))
        p.1.2 (Denumerable.ofNat TauCeti.Oracle.Single.Code p.1.1) p.1.1).isSome) :=
    Primrec.option_isSome.comp (hEvaln_prim.comp hArgs_prim)
  have hHalt : IsLightfaceDelta11 haltPred :=
    IsLightfaceDelta11.of_computablePred (computablePred_eq_true hHalt_prim.to_comp)
  let ltSet : Set (((ℕ × ℕ) × ℕ) × ℕ) := {w | w.2 < w.1.1.2}
  have hLt : IsLightfaceDelta11 ltSet :=
    IsLightfaceDelta11.of_computablePred
      (Primrec.nat_lt.comp Primrec.snd
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).computablePred
  let bitSet : Set (((ℕ × ℕ) × ℕ) × ℕ) := {w | w.2 ∈ Finset.equivBitIndices w.1.2}
  have hBit : IsLightfaceDelta11 bitSet :=
    IsLightfaceDelta11.of_computablePred
      (Primrec.mem_equivBitIndices.comp
        (Primrec.snd.comp Primrec.fst) Primrec.snd).computablePred
  let memASet : Set (((ℕ × ℕ) × ℕ) × ℕ) := Prod.snd ⁻¹' A
  have hMemA : IsLightfaceDelta11 memASet := hA.preimage_of_computable Computable.snd
  let agreeStep : Set (((ℕ × ℕ) × ℕ) × ℕ) :=
    ltSetᶜ ∪ ((bitSetᶜ ∪ memASet) ∩ (memASetᶜ ∪ bitSet))
  have hAgreeStep : IsLightfaceDelta11 agreeStep :=
    hLt.compl.union ((hBit.compl.union hMemA).inter (hMemA.compl.union hBit))
  have hCombined : IsLightfaceDelta11
      {e : ℕ | ∃ k : ℕ, ∃ m : ℕ,
        ((e, k), m) ∈ haltPred ∩ {p : (ℕ × ℕ) × ℕ | ∀ z : ℕ, (p, z) ∈ agreeStep}} :=
    (hHalt.inter hAgreeStep.forall_nat).exists_nat.exists_nat
  have hEq : A.jump =
      {e : ℕ | ∃ k : ℕ, ∃ m : ℕ,
        ((e, k), m) ∈ haltPred ∩ {p : (ℕ × ℕ) × ℕ | ∀ z : ℕ, (p, z) ∈ agreeStep}} := by
    classical
    ext e
    simp only [Set.mem_jump, Part.dom_iff_mem, Set.mem_ofPred, Set.mem_inter_iff]
    have hans : ∀ z u, TauCeti.Oracle.Single.Code.setAnswers A z = some u ↔ u ∈ A.oracle z :=
      fun _ _ ↦ by simp [eq_comm]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, d, hd, -⟩ :=
        (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hans).mp hy
      let S : Finset ℕ := (Finset.range k).filter (· ∈ A)
      let m : ℕ := Finset.equivBitIndices.symm S
      have hmS : Finset.equivBitIndices m = S := Finset.equivBitIndices.apply_symm_apply S
      have hag : ∀ z < k, (z ∈ Finset.equivBitIndices m ↔ z ∈ A) := by
        intro z hz
        simp only [hmS, S, Finset.mem_filter, Finset.mem_range, hz, true_and]
      have heqOn : Set.EqOn (TauCeti.Oracle.Single.Code.setAnswers A)
          (TauCeti.Oracle.Single.Code.setAnswers (Finset.equivBitIndices m : Set ℕ))
          (Set.Iio d.use) :=
        TauCeti.Oracle.Single.Code.eqOn_setAnswers_iff.mpr fun z hz ↦ by
          have hzk : z < k :=
            (Set.mem_Iio.mp hz).trans_le (TauCeti.Oracle.Single.Code.evaln_use_le hd)
          simpa using (hag z hzk).symm
      have hd' := TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn hd heqOn
      refine ⟨k, m, Option.isSome_iff_exists.mpr ⟨d, hd'⟩, fun z ↦ ?_⟩
      by_cases hzk : z < k
      · refine Or.inr ⟨?_, ?_⟩
        · by_cases hzA : z ∈ A
          · exact Or.inr hzA
          · exact Or.inl (mt (hag z hzk).mp hzA)
        · by_cases hzA : z ∈ A
          · exact Or.inr ((hag z hzk).mpr hzA)
          · exact Or.inl hzA
      · exact Or.inl hzk
    · rintro ⟨k, m, hhalt, hag_set⟩
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hhalt
      have hag : ∀ z < k, (z ∈ Finset.equivBitIndices m ↔ z ∈ A) := by
        intro z hzk
        rcases hag_set z with hnotlt | ⟨h₁, h₂⟩
        · exact False.elim (hnotlt hzk)
        · exact ⟨fun hbm ↦ h₁.elim (fun hnb ↦ False.elim (hnb hbm)) id,
            fun hzA ↦ h₂.elim (fun hna ↦ False.elim (hna hzA)) id⟩
      have heqOn : Set.EqOn
          (TauCeti.Oracle.Single.Code.setAnswers (Finset.equivBitIndices m : Set ℕ))
          (TauCeti.Oracle.Single.Code.setAnswers A) (Set.Iio k) :=
        TauCeti.Oracle.Single.Code.eqOn_setAnswers_iff.mpr fun z hz ↦ by
          simpa using hag z (Set.mem_Iio.mp hz)
      refine ⟨d.output, TauCeti.Oracle.Single.Code.evaln_sound hd fun z hz u hu ↦ ?_⟩
      have hzk : z ∈ Set.Iio k :=
        Set.mem_Iio.mpr (hz.trans_le (TauCeti.Oracle.Single.Code.evaln_use_le hd))
      exact (hans z u).mp ((heqOn hzk).symm.trans hu)
  exact hEq ▸ hCombined

/-- Every finite iterate `Set.jump^[n] (∅ : Set ℕ)` ($n \in \mathbb{N}$) of the Turing jump of the
empty set is lightface $\Delta^1_1$. -/
theorem isLightfaceDelta11_iterate_jump (n : ℕ) :
    IsLightfaceDelta11 (Set.jump^[n] (∅ : Set ℕ)) := by
  induction n with
  | zero => exact isLightfaceDelta11_empty
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.jump

/-- The complement `(∅ : Set ℕ).jumpᶜ` of the halting jump is not a computable subset of
$\mathbb{N}$. -/
theorem not_computablePred_compl_empty_jump : ¬ ComputablePred (· ∈ (∅ : Set ℕ).jumpᶜ) :=
  fun h ↦ Set.not_computablePred_jump_empty (h.not.of_eq fun _ ↦ by simp)

/-- The halting jump `(∅ : Set ℕ).jump` is nonempty. -/
theorem empty_jump_nonempty : (∅ : Set ℕ).jump.Nonempty := by
  refine Set.nonempty_iff_ne_empty.mpr fun h ↦ Set.not_computablePred_jump_empty ?_
  rw [h]
  exact Computable.computablePred ((Computable.const false).of_eq fun _ ↦ by simp)

/-- The complement `(∅ : Set ℕ).jumpᶜ` of the halting jump is nonempty. -/
theorem compl_empty_jump_nonempty : (∅ : Set ℕ).jumpᶜ.Nonempty := by
  refine Set.nonempty_iff_ne_empty.mpr fun h ↦ not_computablePred_compl_empty_jump ?_
  rw [h]
  exact Computable.computablePred ((Computable.const false).of_eq fun _ ↦ by simp)

/-- The halting jump `(∅ : Set ℕ).jump` is a proper subset of $\mathbb{N}$. -/
theorem empty_jump_ne_univ : (∅ : Set ℕ).jump ≠ Set.univ :=
  Set.nonempty_compl.mp compl_empty_jump_nonempty

/-- The complement `(∅ : Set ℕ).jumpᶜ` of the halting jump is a proper subset of $\mathbb{N}$. -/
theorem compl_empty_jump_ne_univ : (∅ : Set ℕ).jumpᶜ ≠ Set.univ :=
  Set.nonempty_compl.mp (by simpa only [compl_compl] using empty_jump_nonempty)

/-- Strict separation of `IsLightfaceDelta11` from `REPred` on $\mathbb{N}$: there exists a
lightface $\Delta^1_1$ subset of $\mathbb{N}$ that is not computably enumerable. -/
theorem exists_isLightfaceDelta11_and_not_rePred_nat :
    ∃ A : Set ℕ, IsLightfaceDelta11 A ∧ ¬ REPred (· ∈ A) :=
  ⟨(∅ : Set ℕ).jumpᶜ, isLightfaceDelta11_compl_empty_jump, Set.not_rePred_compl_jump_empty⟩

end JumpSeparation

section DiscreteAndCountability

/-- On $\mathbb{N}$ equipped with its discrete Polish topology, every subset
$A \subseteq \mathbb{N}$ is boldface analytic (`MeasureTheory.AnalyticSet A`). -/
theorem analyticSet_subset_nat (A : Set ℕ) : MeasureTheory.AnalyticSet A :=
  (isClosed_discrete A).analyticSet

/-- On $\mathbb{N}$ equipped with its discrete Polish topology, the complement of every subset
$A \subseteq \mathbb{N}$ is boldface analytic (`MeasureTheory.AnalyticSet Aᶜ`), so every subset of
$\mathbb{N}$ is boldface coanalytic and boldface $\boldsymbol{\Delta}^1_1$. -/
theorem analyticSet_compl_subset_nat (A : Set ℕ) : MeasureTheory.AnalyticSet Aᶜ :=
  analyticSet_subset_nat Aᶜ

/-- For any primitive-codable space $X$, the pointclass of lightface $\Pi^1_1$ subsets of $X$ is
countable, as each member is determined by a partial recursive code in `Nat.Partrec.Code`. -/
theorem countable_setOf_isLightfacePi11 (X : Type*) [Primcodable X] :
    {A : Set X | IsLightfacePi11 A}.Countable := by
  let F : Nat.Partrec.Code → Set X := fun c ↦
    {x : X | ∀ α : ℕ → ℕ, ∃ m : ℕ,
      c.eval (Encodable.encode (x, List.ofFn (fun i : Fin m ↦ α i))) =
        Part.some (Encodable.encode true)}
  refine (Set.countable_range F).mono ?_
  rintro A ⟨R, hR, hRA⟩
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  refine ⟨c, ?_⟩
  ext x
  simp only [F, Set.mem_ofPred, hRA x]
  refine forall_congr' fun α ↦ exists_congr fun m ↦ ?_
  have hceval := congrFun hc (Encodable.encode (x, List.ofFn (fun i : Fin m ↦ α i)))
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val,
    Part.map_some] at hceval
  rw [hceval, Part.some_inj, Encodable.encode_inj]

/-- For any primitive-codable space $X$, the pointclass of lightface $\Sigma^1_1$ subsets of $X$
is countable. -/
theorem countable_setOf_isLightfaceSigma11 (X : Type*) [Primcodable X] :
    {A : Set X | IsLightfaceSigma11 A}.Countable := by
  have hEq : {A : Set X | IsLightfaceSigma11 A} = compl '' {A : Set X | IsLightfacePi11 A} := by
    ext A
    simp only [Set.mem_ofPred, Set.mem_image, isLightfaceSigma11_iff]
    exact ⟨fun h ↦ ⟨Aᶜ, h, compl_compl A⟩,
      fun ⟨B, hB, hBA⟩ ↦ hBA ▸ by simpa only [compl_compl] using hB⟩
  exact hEq ▸ (countable_setOf_isLightfacePi11 X).image compl

/-- For any primitive-codable space $X$, the pointclass of lightface $\Delta^1_1$ subsets of $X$
is countable. -/
theorem countable_setOf_isLightfaceDelta11 (X : Type*) [Primcodable X] :
    {A : Set X | IsLightfaceDelta11 A}.Countable :=
  (countable_setOf_isLightfacePi11 X).mono fun _ hA ↦ hA.1

/-- On any infinite primitive-codable space $X$, Cantor's theorem yields a subset $A \subseteq X$
that is neither lightface $\Pi^1_1$ nor lightface $\Sigma^1_1$. -/
theorem exists_not_isLightfacePi11_and_not_isLightfaceSigma11 (X : Type*) [Primcodable X]
    [Infinite X] :
    ∃ A : Set X, ¬ IsLightfacePi11 A ∧ ¬ IsLightfaceSigma11 A := by
  by_contra h
  push Not at h
  have huniv :
      {A : Set X | IsLightfacePi11 A} ∪ {A : Set X | IsLightfaceSigma11 A} = Set.univ := by
    ext A
    simp only [Set.mem_union, Set.mem_ofPred, Set.mem_univ, iff_true]
    by_cases hpi : IsLightfacePi11 A
    · exact Or.inl hpi
    · exact Or.inr (h A hpi)
  have hcntX : Countable (Set X) :=
    Set.countable_univ_iff.mp
      (huniv ▸ (countable_setOf_isLightfacePi11 X).union (countable_setOf_isLightfaceSigma11 X))
  let e : ℕ ↪ X := Infinite.natEmbedding X
  have hinj : Function.Injective (fun S : Set ℕ ↦ e '' S) := by
    intro S₁ S₂ hS
    ext n
    have hn := Set.ext_iff.mp hS (e n)
    simpa only [Set.mem_image, e.injective.eq_iff, exists_eq_right] using hn
  have hcntNat : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-- On any infinite primitive-codable space $X$, there exists a subset $A \subseteq X$ that is not
lightface $\Pi^1_1$. -/
theorem exists_not_isLightfacePi11 (X : Type*) [Primcodable X] [Infinite X] :
    ∃ A : Set X, ¬ IsLightfacePi11 A :=
  let ⟨A, hA, _⟩ := exists_not_isLightfacePi11_and_not_isLightfaceSigma11 X
  ⟨A, hA⟩

/-- On any infinite primitive-codable space $X$, there exists a subset $A \subseteq X$ that is not
lightface $\Sigma^1_1$. -/
theorem exists_not_isLightfaceSigma11 (X : Type*) [Primcodable X] [Infinite X] :
    ∃ A : Set X, ¬ IsLightfaceSigma11 A :=
  let ⟨A, _, hA⟩ := exists_not_isLightfacePi11_and_not_isLightfaceSigma11 X
  ⟨A, hA⟩

/-- On any infinite primitive-codable space $X$, there exists a subset $A \subseteq X$ that is not
lightface $\Delta^1_1$. -/
theorem exists_not_isLightfaceDelta11 (X : Type*) [Primcodable X] [Infinite X] :
    ∃ A : Set X, ¬ IsLightfaceDelta11 A :=
  let ⟨A, hA, _⟩ := exists_not_isLightfacePi11_and_not_isLightfaceSigma11 X
  ⟨A, fun h ↦ hA h.1⟩

/-- There exists a subset $A \subseteq \mathbb{N}$ that is neither lightface $\Pi^1_1$ nor
lightface $\Sigma^1_1$. -/
theorem exists_not_isLightfacePi11_and_not_isLightfaceSigma11_nat :
    ∃ A : Set ℕ, ¬ IsLightfacePi11 A ∧ ¬ IsLightfaceSigma11 A :=
  exists_not_isLightfacePi11_and_not_isLightfaceSigma11 ℕ

/-- There exists a subset $A \subseteq \mathbb{N}$ that is not lightface $\Pi^1_1$. -/
theorem exists_not_isLightfacePi11_nat : ∃ A : Set ℕ, ¬ IsLightfacePi11 A :=
  exists_not_isLightfacePi11 ℕ

/-- There exists a subset $A \subseteq \mathbb{N}$ that is not lightface $\Sigma^1_1$. -/
theorem exists_not_isLightfaceSigma11_nat : ∃ A : Set ℕ, ¬ IsLightfaceSigma11 A :=
  exists_not_isLightfaceSigma11 ℕ

/-- There exists a subset $A \subseteq \mathbb{N}$ that is not lightface $\Delta^1_1$. -/
theorem exists_not_isLightfaceDelta11_nat : ∃ A : Set ℕ, ¬ IsLightfaceDelta11 A :=
  exists_not_isLightfaceDelta11 ℕ

/-- Sharp separation between the boldface and lightface projective classes on discrete
$\mathbb{N}$: there exists $A \subseteq \mathbb{N}$ such that both $A$ and $A^c$ are boldface
analytic (`MeasureTheory.AnalyticSet`), yet $A$ is neither lightface $\Pi^1_1$ nor lightface
$\Sigma^1_1$. -/
theorem exists_analyticSet_and_compl_analyticSet_and_not_isLightfacePi11_nat :
    ∃ A : Set ℕ, MeasureTheory.AnalyticSet A ∧ MeasureTheory.AnalyticSet Aᶜ ∧
      ¬ IsLightfacePi11 A ∧ ¬ IsLightfaceSigma11 A := by
  obtain ⟨A, hPi, hSigma⟩ := exists_not_isLightfacePi11_and_not_isLightfaceSigma11_nat
  exact ⟨A, analyticSet_subset_nat A, analyticSet_compl_subset_nat A, hPi, hSigma⟩

end DiscreteAndCountability

end PaperLib.Descriptive
