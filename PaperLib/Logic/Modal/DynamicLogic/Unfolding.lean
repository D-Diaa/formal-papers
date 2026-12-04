module

public import PaperLib.Logic.Modal.DynamicLogic.Semantics
public import Mathlib.Data.Finset.Powerset

/-!
# Propositional Dynamic Logic: Local Unfolding of Box and Diamond Modalities

This module formalizes the local program-unfolding operations for Propositional Dynamic Logic
($\mathrm{PDL}$) used in cyclic tableau calculi under standard Lean axioms:

- **Test assignments and box unfolding** (`PaperLib.PDL.failedTests`, `PaperLib.PDL.boxPaths`,
  `PaperLib.PDL.boxBranch`, `PaperLib.PDL.unfoldBox`): given a program $\alpha$, a subset $l$ of its
  shallow tests, and a target formula $\psi$, $P^l(\alpha)$ collects the one-step program-list
  executions of $\alpha$ under test assignment $l$, $F^l(\alpha) = \{\neg \tau \mid \tau \in
  \mathrm{Tests}(\alpha) \setminus l\}$, and $\mathrm{unfold}_{\square}(\alpha, \psi)$ ranges
  over all $l \subseteq \mathrm{Tests}(\alpha)$.
- **Diamond unfolding** (`PaperLib.PDL.diaPairs`, `PaperLib.PDL.unfoldDiamond`): $H_\alpha$ collects
  pairs $(X, \vec{\delta})$ of test conditions $X \subseteq \mathrm{Tests}(\alpha)$ and program
  lists $\vec{\delta}$ such that $\neg[\alpha]\psi$ is equivalent to
  $\bigvee_{(X, \vec{\delta}) \in H_\alpha} (\bigwedge X \land \neg\Box(\vec{\delta}, \psi))$.
- **Semantic equivalence and execution correspondence**:
  - `PaperLib.PDL.existsBoxFP`: every $\alpha$-transition whose source satisfies $F^l(\alpha)$
    factors through some $\vec{\delta} \in P^l(\alpha)$.
  - `PaperLib.PDL.localBoxTruth`: $[\alpha]\psi \equiv
    \bigvee_{\Gamma \in \mathrm{unfold}_\square(\alpha, \psi)} \bigwedge \Gamma$.
  - `PaperLib.PDL.existsDiamondH`: every $\alpha$-transition factors through some
    $(X, \vec{\delta}) \in H_\alpha$ whose tests $X$ hold at the source.
  - `PaperLib.PDL.localDiamondTruth`: $\neg[\alpha]\psi \equiv \bigvee_{\Gamma \in
    \mathrm{unfold}_\lozenge(\alpha, \psi)} \bigwedge \Gamma$.
  - `PaperLib.PDL.guardToStar` and `PaperLib.PDL.guardToStarDiamond`: guarded fixpoint induction
    rules for $\alpha^\ast$.
- **Syntactic bounds**: shallow subprogram containment, head atomicity of non-empty execution lists,
  vocabulary bounds, and membership in the single-negation-extended Fischer–Ladner closure
  `PaperLib.PDL.negClosure (PaperLib.PDL.fischerLadner _)`.

## Main definitions

- `PaperLib.PDL.negClosure`, `PaperLib.PDL.failedTests`, `PaperLib.PDL.boxPaths`,
  `PaperLib.PDL.boxBranch`, `PaperLib.PDL.unfoldBox`: box unfolding and negation closure.
- `PaperLib.PDL.diaPairs`, `PaperLib.PDL.unfoldDiamond`: test-path pairs and diamond unfolding.

## Main results

- `PaperLib.PDL.unfoldBox_nonempty`, `PaperLib.PDL.existsBoxFP`, `PaperLib.PDL.localBoxTruth`,
  `PaperLib.PDL.localBoxTruth_equiv`, `PaperLib.PDL.unfoldBox_subset_negClosure_fl`,
  `PaperLib.PDL.guardToStar`: box unfolding truth, execution factorization, closure bounds, and
  fixpoint induction.
- `PaperLib.PDL.unfoldDiamond_nonempty`, `PaperLib.PDL.existsDiamondH`,
  `PaperLib.PDL.localDiamondTruth`, `PaperLib.PDL.localDiamondTruth_equiv`,
  `PaperLib.PDL.unfoldDiamond_subset_negClosure_fl`, `PaperLib.PDL.guardToStarDiamond`: diamond
  unfolding truth, execution factorization, closure bounds, and fixpoint induction.

## References

* R. Goré and F. Widmann, *Optimal and cut-free tableaux for propositional dynamic logic with
  converse*, Automated Reasoning (IJCAR 2010), Lecture Notes in Computer Science 6173, Springer
  (2010), 225–239, doi:10.1007/978-3-642-14203-1_19, arXiv:1002.0172.
* R. A. Bull, *Cut elimination for propositional dynamic logic without*, Zeitschrift für
  mathematische Logik und Grundlagen der Mathematik (Mathematical Logic Quarterly) 38 (1992),
  doi:10.1002/malq.19920380107.
* S. Frittella, G. Greco, A. Kurz, and A. Palmigiano, *Multi-type display calculus for propositional
  dynamic logic*, Journal of Logic and Computation 26 (2016), 2067–2104,
  doi:10.1093/logcom/exu064, arXiv:1805.09144.
-/

public section

namespace PaperLib.PDL

universe u v w

section Unfolding

variable {Atom : Type u} {Prog : Type v} [DecidableEq Atom] [DecidableEq Prog]

/-! ### Negation-Extended Fischer–Ladner Closure -/

/-- Closure of a finite formula set under one additional outer negation `Formula.neg`. -/
@[expose] def negClosure (S : Finset (Formula Atom Prog)) : Finset (Formula Atom Prog) :=
  S ∪ S.image Formula.neg

@[simp]
theorem subset_negClosure (S : Finset (Formula Atom Prog)) : S ⊆ negClosure S :=
  Finset.subset_union_left

theorem neg_mem_negClosure {S : Finset (Formula Atom Prog)} {φ : Formula Atom Prog} (h : φ ∈ S) :
    Formula.neg φ ∈ negClosure S :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem Formula.neg h)

theorem negClosure_mono {S T : Finset (Formula Atom Prog)} (h : S ⊆ T) :
    negClosure S ⊆ negClosure T :=
  Finset.union_subset_union h (Finset.image_subset_image h)

/-- `negClosure (fischerLadner Γ)` is closed under every local unfolding step. -/
theorem neg_mem_negClosure_fl_of_mem_fl {Γ : Finset (Formula Atom Prog)} {φ : Formula Atom Prog}
    (h : φ ∈ fischerLadner Γ) : Formula.neg φ ∈ negClosure (fischerLadner Γ) :=
  neg_mem_negClosure h

/-! ### Box Unfolding: Failed Tests and Execution Paths -/

/-- Set $F^l(\alpha) = \{\neg \tau \mid \tau \in \mathrm{Tests}(\alpha) \setminus l\}$ of negated
failed tests under test assignment $l$. -/
@[expose] def failedTests (α : Program Atom Prog) (l : Finset (Formula Atom Prog)) :
    Finset (Formula Atom Prog) :=
  (α.tests \ l).image Formula.neg

@[simp]
theorem mem_failedTests {α : Program Atom Prog} {l : Finset (Formula Atom Prog)}
    {χ : Formula Atom Prog} :
    χ ∈ failedTests α l ↔ ∃ τ ∈ α.tests, τ ∉ l ∧ χ = .neg τ := by
  simp only [failedTests, Finset.mem_image, Finset.mem_sdiff]
  tauto

theorem failedTests_atom (a : Prog) (l : Finset (Formula Atom Prog)) :
    failedTests (.atom a) l = ∅ := by
  simp [failedTests]

theorem failedTests_test (τ : Formula Atom Prog) (l : Finset (Formula Atom Prog)) :
    failedTests (.test τ) l = if τ ∈ l then ∅ else {.neg τ} := by
  ext χ
  simp only [mem_failedTests, Program.tests_test, Finset.mem_singleton]
  split_ifs with h
  · simp [h]
  · constructor
    · rintro ⟨_, rfl, _, rfl⟩; exact Finset.mem_singleton_self _
    · intro hχ; rw [Finset.mem_singleton.mp hχ]; exact ⟨τ, rfl, h, rfl⟩

theorem failedTests_choice (α β : Program Atom Prog) (l : Finset (Formula Atom Prog)) :
    failedTests (.choice α β) l = failedTests α l ∪ failedTests β l := by
  simp [failedTests, Finset.union_sdiff_distrib, Finset.image_union]

theorem failedTests_seq (α β : Program Atom Prog) (l : Finset (Formula Atom Prog)) :
    failedTests (.seq α β) l = failedTests α l ∪ failedTests β l := by
  simp [failedTests, Finset.union_sdiff_distrib, Finset.image_union]

theorem failedTests_star (α : Program Atom Prog) (l : Finset (Formula Atom Prog)) :
    failedTests (.star α) l = failedTests α l := by
  simp [failedTests]

/-- One-step box execution lists $P^l(\alpha)$ of a program $\alpha$ under test assignment $l$. -/
@[expose] def boxPaths (l : Finset (Formula Atom Prog)) :
    Program Atom Prog → Finset (List (Program Atom Prog))
  | .atom a => {[.atom a]}
  | .test τ => if τ ∈ l then {[]} else ∅
  | .choice α β => boxPaths l α ∪ boxPaths l β
  | .seq α β =>
      ((boxPaths l α).erase [] |>.image (· ++ [β])) ∪
        (if [] ∈ boxPaths l α then boxPaths l β else ∅)
  | .star α =>
      insert [] ((boxPaths l α).erase [] |>.image (· ++ [.star α]))

@[simp]
theorem boxPaths_atom (l : Finset (Formula Atom Prog)) (a : Prog) :
    boxPaths l (.atom a) = {[.atom a]} := rfl

@[simp]
theorem boxPaths_test (l : Finset (Formula Atom Prog)) (τ : Formula Atom Prog) :
    boxPaths l (.test τ) = if τ ∈ l then {[]} else ∅ := rfl

@[simp]
theorem boxPaths_choice (l : Finset (Formula Atom Prog)) (α β : Program Atom Prog) :
    boxPaths l (.choice α β) = boxPaths l α ∪ boxPaths l β := rfl

@[simp]
theorem boxPaths_seq (l : Finset (Formula Atom Prog)) (α β : Program Atom Prog) :
    boxPaths l (.seq α β) =
      ((boxPaths l α).erase [] |>.image (· ++ [β])) ∪
        (if [] ∈ boxPaths l α then boxPaths l β else ∅) := rfl

@[simp]
theorem boxPaths_star (l : Finset (Formula Atom Prog)) (α : Program Atom Prog) :
    boxPaths l (.star α) =
      insert [] ((boxPaths l α).erase [] |>.image (· ++ [.star α])) := rfl

/-- Monotonicity of `boxPaths l α` with respect to test assignment `l`. -/
theorem boxPaths_mono {l₁ l₂ : Finset (Formula Atom Prog)} (h : l₁ ⊆ l₂)
    (α : Program Atom Prog) : boxPaths l₁ α ⊆ boxPaths l₂ α := by
  induction α using Program.shallowRec with
  | atom a => exact Finset.Subset.refl _
  | test τ =>
    by_cases h₁ : τ ∈ l₁
    · simp [h₁, h h₁]
    · simp [h₁]
  | choice α β ihα ihβ =>
    exact Finset.union_subset_union ihα ihβ
  | seq α β ihα ihβ =>
    refine Finset.union_subset_union
      (Finset.image_subset_image (Finset.erase_subset_erase _ ihα)) ?_
    by_cases hem : [] ∈ boxPaths l₁ α
    · simp [hem, ihα hem, ihβ]
    · simp [hem]
  | star α ihα =>
    exact Finset.insert_subset_insert _
      (Finset.image_subset_image (Finset.erase_subset_erase _ ihα))

/-- Every program appearing in a list `δs ∈ boxPaths l α` is a shallow subprogram of `α`. -/
theorem boxPaths_subprograms (l : Finset (Formula Atom Prog)) (α : Program Atom Prog) :
    ∀ δs ∈ boxPaths l α, ∀ β ∈ δs, β ∈ α.subprograms := by
  induction α using Program.shallowRec with
  | atom a =>
    intro δs hδs β hβ
    simp only [boxPaths_atom, Finset.mem_singleton] at hδs
    subst hδs
    simp only [List.mem_singleton] at hβ
    subst hβ
    exact Program.self_mem_subprograms _
  | test τ =>
    intro δs hδs β hβ
    rw [boxPaths_test] at hδs
    split_ifs at hδs with hτ
    · rw [Finset.mem_singleton] at hδs
      subst hδs
      simp at hβ
    · exact absurd hδs (Finset.notMem_empty _)
  | choice α₁ α₂ ih₁ ih₂ =>
    intro δs hδs β hβ
    simp only [boxPaths_choice, Finset.mem_union] at hδs
    rcases hδs with hδs | hδs
    · exact Program.subprograms_subset_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Program.self_mem_subprograms α₁)))
        (ih₁ δs hδs β hβ)
    · exact Program.subprograms_subset_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Program.self_mem_subprograms α₂)))
        (ih₂ δs hδs β hβ)
  | seq α₁ α₂ ih₁ ih₂ =>
    intro δs hδs β hβ
    simp only [boxPaths_seq, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hδs
    rcases hδs with ⟨ηs, ⟨_, hηs⟩, rfl⟩ | hδs
    · rw [List.mem_append, List.mem_singleton] at hβ
      rcases hβ with hβ | rfl
      · exact Program.subprograms_subset_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Program.self_mem_subprograms α₁)))
          (ih₁ ηs hηs β hβ)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Program.self_mem_subprograms β))
    · split_ifs at hδs with hem
      · exact Program.subprograms_subset_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Program.self_mem_subprograms α₂)))
          (ih₂ δs hδs β hβ)
      · exact absurd hδs (Finset.notMem_empty _)
  | star α₁ ih₁ =>
    intro δs hδs β hβ
    simp only [boxPaths_star, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hδs
    rcases hδs with rfl | ⟨ηs, ⟨_, hηs⟩, rfl⟩
    · simp at hβ
    · rw [List.mem_append, List.mem_singleton] at hβ
      rcases hβ with hβ | rfl
      · exact Finset.mem_insert_of_mem (ih₁ ηs hηs β hβ)
      · exact Program.self_mem_subprograms _

/-- Every non-empty list `δs ∈ boxPaths l α` starts with an atomic program `.atom a`. -/
theorem boxPaths_head_atomic (l : Finset (Formula Atom Prog)) (α : Program Atom Prog) :
    ∀ δs ∈ boxPaths l α, δs ≠ [] → ∃ a ηs, δs = .atom a :: ηs := by
  induction α using Program.shallowRec with
  | atom a =>
    intro δs hδs _
    simp only [boxPaths_atom, Finset.mem_singleton] at hδs
    exact ⟨a, [], hδs⟩
  | test τ =>
    intro δs hδs hne
    rw [boxPaths_test] at hδs
    split_ifs at hδs with hτ
    · exact absurd (Finset.mem_singleton.mp hδs) hne
    · exact absurd hδs (Finset.notMem_empty _)
  | choice α₁ α₂ ih₁ ih₂ =>
    intro δs hδs hne
    simp only [boxPaths_choice, Finset.mem_union] at hδs
    rcases hδs with hδs | hδs
    · exact ih₁ δs hδs hne
    · exact ih₂ δs hδs hne
  | seq α₁ α₂ ih₁ ih₂ =>
    intro δs hδs hne
    simp only [boxPaths_seq, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hδs
    rcases hδs with ⟨ηs, ⟨hηne, hηs⟩, rfl⟩ | hδs
    · rcases ih₁ ηs hηs hηne with ⟨a, ζs, rfl⟩
      exact ⟨a, ζs ++ [α₂], rfl⟩
    · split_ifs at hδs with hem
      · exact ih₂ δs hδs hne
      · exact absurd hδs (Finset.notMem_empty _)
  | star α₁ ih₁ =>
    intro δs hδs hne
    simp only [boxPaths_star, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hδs
    rcases hδs with rfl | ⟨ηs, ⟨hηne, hηs⟩, rfl⟩
    · exact absurd rfl hne
    · rcases ih₁ ηs hηs hηne with ⟨a, ζs, rfl⟩
      exact ⟨a, ζs ++ [.star α₁], rfl⟩

/-- Sequent $X^l_{\alpha, \psi} = F^l(\alpha) \cup \{\Box(\vec{\delta}, \psi) \mid
\vec{\delta} \in P^l(\alpha)\}$ associated to a box formula $[\alpha]\psi$ and test set $l$. -/
@[expose] def boxBranch (α : Program Atom Prog) (l : Finset (Formula Atom Prog))
    (ψ : Formula Atom Prog) : Finset (Formula Atom Prog) :=
  failedTests α l ∪ (boxPaths l α).image (fun δs ↦ Formula.boxes δs ψ)

/-- Local box unfolding $\mathrm{unfold}_{\square}(\alpha, \psi)$ ranging over all test subsets
$l \subseteq \mathrm{Tests}(\alpha)$. -/
@[expose] def unfoldBox (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    Finset (Finset (Formula Atom Prog)) :=
  α.tests.powerset.image (fun l ↦ boxBranch α l ψ)

/-- `unfoldBox α ψ` is always nonempty. -/
theorem unfoldBox_nonempty (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    (unfoldBox α ψ).Nonempty :=
  ⟨boxBranch α ∅ ψ, Finset.mem_image_of_mem _ (Finset.empty_mem_powerset _)⟩

/-- Syntactic characterization of formulas occurring in `unfoldBox α ψ`. -/
theorem mem_unfoldBox_content {α : Program Atom Prog} {ψ : Formula Atom Prog}
    {Γ : Finset (Formula Atom Prog)} (hΓ : Γ ∈ unfoldBox α ψ) {χ : Formula Atom Prog}
    (hχ : χ ∈ Γ) :
    χ = ψ ∨
    (∃ τ ∈ α.tests, χ = .neg τ) ∨
    (∃ a δs, χ = .box (.atom a) (Formula.boxes δs ψ) ∧
      .atom a ∈ α.subprograms ∧ ∀ β ∈ δs, β ∈ α.subprograms) := by
  simp only [unfoldBox, Finset.mem_image] at hΓ
  rcases hΓ with ⟨l, _, rfl⟩
  simp only [boxBranch, Finset.mem_union, mem_failedTests, Finset.mem_image] at hχ
  rcases hχ with ⟨τ, hτ, _, rfl⟩ | ⟨δs, hδs, rfl⟩
  · exact Or.inr (Or.inl ⟨τ, hτ, rfl⟩)
  · cases δs with
    | nil => exact Or.inl rfl
    | cons β ηs =>
      rcases boxPaths_head_atomic l α (β :: ηs) hδs (List.cons_ne_nil _ _) with ⟨a, ζs, hEq⟩
      injection hEq with hβ hη
      subst hβ hη
      refine Or.inr (Or.inr ⟨a, ηs, rfl, ?_, fun γ hγ ↦ ?_⟩)
      · exact boxPaths_subprograms l α (.atom a :: ηs) hδs (.atom a) (List.mem_cons_self)
      · exact boxPaths_subprograms l α (.atom a :: ηs) hδs γ (List.mem_cons_of_mem (.atom a) hγ)

private theorem boxes_mem_fischerLadner_of_box {X : Set (Formula Atom Prog)}
    (hX : IsFischerLadnerClosed X) :
    ∀ (α : Program Atom Prog) (l : Finset (Formula Atom Prog)) (ψ : Formula Atom Prog),
      .box α ψ ∈ X → ∀ δs ∈ boxPaths l α, Formula.boxes δs ψ ∈ X := by
  intro α
  induction α using Program.shallowRec with
  | atom a =>
    intro l ψ hbox δs hδs
    simp only [boxPaths_atom, Finset.mem_singleton] at hδs
    subst hδs
    exact hbox
  | test τ =>
    intro l ψ hbox δs hδs
    rw [boxPaths_test] at hδs
    split_ifs at hδs with hτ
    · rw [Finset.mem_singleton] at hδs
      subst hδs
      exact (hX.of_box_mem (.test τ) ψ hbox).1
    · exact absurd hδs (Finset.notMem_empty _)
  | choice α₁ α₂ ih₁ ih₂ =>
    intro l ψ hbox δs hδs
    have ⟨h₁, h₂⟩ := hX.of_box_choice α₁ α₂ ψ hbox
    simp only [boxPaths_choice, Finset.mem_union] at hδs
    rcases hδs with hδs | hδs
    · exact ih₁ l ψ h₁ δs hδs
    · exact ih₂ l ψ h₂ δs hδs
  | seq α₁ α₂ ih₁ ih₂ =>
    intro l ψ hbox δs hδs
    have h₁₂ := hX.of_box_seq α₁ α₂ ψ hbox
    have h₂ := (hX.of_box_mem α₁ (.box α₂ ψ) h₁₂).1
    simp only [boxPaths_seq, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hδs
    rcases hδs with ⟨ηs, ⟨_, hηs⟩, rfl⟩ | hδs
    · rw [Formula.boxes_append]
      exact ih₁ l (.box α₂ ψ) h₁₂ ηs hηs
    · split_ifs at hδs with hem
      · exact ih₂ l ψ h₂ δs hδs
      · exact absurd hδs (Finset.notMem_empty _)
  | star α₁ ih₁ =>
    intro l ψ hbox δs hδs
    have h₁ := hX.of_box_star α₁ ψ hbox
    simp only [boxPaths_star, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hδs
    rcases hδs with rfl | ⟨ηs, ⟨_, hηs⟩, rfl⟩
    · exact (hX.of_box_mem (.star α₁) ψ hbox).1
    · rw [Formula.boxes_append]
      exact ih₁ l (.box (.star α₁) ψ) h₁ ηs hηs

/-- Every formula in `unfoldBox α ψ` lies in `negClosure (fischerLadner {.box α ψ})`. -/
theorem unfoldBox_subset_negClosure_fl (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    ∀ Γ ∈ unfoldBox α ψ, Γ ⊆ negClosure (fischerLadner {.box α ψ}) := by
  intro Γ hΓ χ hχ
  simp only [unfoldBox, Finset.mem_image] at hΓ
  rcases hΓ with ⟨l, _, rfl⟩
  simp only [boxBranch, Finset.mem_union, mem_failedTests, Finset.mem_image] at hχ
  have hfl := isFischerLadnerClosed_fischerLadner ({.box α ψ} : Finset (Formula Atom Prog))
  have hbox : Formula.box α ψ ∈ fischerLadner {.box α ψ} :=
    subset_fischerLadner _ (Finset.mem_singleton_self _)
  rcases hχ with ⟨τ, hτ, _, rfl⟩ | ⟨δs, hδs, rfl⟩
  · exact neg_mem_negClosure ((hfl.of_box_mem α ψ hbox).2 τ hτ)
  · exact subset_negClosure _ (boxes_mem_fischerLadner_of_box hfl α l ψ hbox δs hδs)

/-- Execution lemma `existsBoxFP`: if $(s, t) \in R_\alpha$ and $s \Vdash \bigwedge F^l(\alpha)$,
then $(s, t) \in R_{\vec{\delta}}$ for some $\vec{\delta} \in P^l(\alpha)$. -/
theorem existsBoxFP {State : Type w} (M : KripkeSemantics State Atom Prog)
    (α : Program Atom Prog) (l : Finset (Formula Atom Prog)) (s t : State)
    (hst : M.Rel α s t) (hfail : M.SatFinset s (failedTests α l)) :
    ∃ δs ∈ boxPaths l α, M.RelSeq δs s t := by
  induction α using Program.shallowRec generalizing s t with
  | atom a =>
    exact ⟨[.atom a], Finset.mem_singleton_self _, (relSeq_singleton M (.atom a) s t).mpr hst⟩
  | test τ =>
    rw [rel_test] at hst
    rcases hst with ⟨rfl, hτ⟩
    have hmem : τ ∈ l := by
      by_contra hn
      have hneg := hfail (.neg τ) (mem_failedTests.mpr ⟨τ, Finset.mem_singleton_self τ, hn, rfl⟩)
      exact hneg hτ
    exact ⟨[], by simp [hmem], rfl⟩
  | choice α β ihα ihβ =>
    rw [failedTests_choice, satFinset_union] at hfail
    rw [rel_choice] at hst
    rcases hst with hst | hst
    · rcases ihα s t hst hfail.1 with ⟨δs, hδs, hrel⟩
      exact ⟨δs, Finset.mem_union_left _ hδs, hrel⟩
    · rcases ihβ s t hst hfail.2 with ⟨δs, hδs, hrel⟩
      exact ⟨δs, Finset.mem_union_right _ hδs, hrel⟩
  | seq α β ihα ihβ =>
    rw [failedTests_seq, satFinset_union] at hfail
    rw [rel_seq] at hst
    rcases hst with ⟨u, hsu, hut⟩
    rcases ihα s u hsu hfail.1 with ⟨δs, hδs, hrel₁⟩
    by_cases hem : δs = []
    · subst hem
      rw [relSeq_nil] at hrel₁
      subst hrel₁
      rcases ihβ s t hut hfail.2 with ⟨ηs, hηs, hrel₂⟩
      refine ⟨ηs, Finset.mem_union_right _ ?_, hrel₂⟩
      simp [hδs, hηs]
    · refine ⟨δs ++ [β], Finset.mem_union_left _ ?_, ?_⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hem, hδs⟩)
      · exact (relSeq_append M δs [β] s t).mpr ⟨u, hrel₁, (relSeq_singleton M β u t).mpr hut⟩
  | star α ihα =>
    rw [failedTests_star] at hfail
    rw [rel_star] at hst
    induction hst using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨[], Finset.mem_insert_self _ _, rfl⟩
    | @head a b hab hbt _ =>
      by_cases habEq : a = b
      · subst habEq
        exact ‹M.SatFinset a (failedTests α l) → ∃ δs ∈ boxPaths l (.star α), M.RelSeq δs a t›
          hfail
      · rcases ihα a b hab hfail with ⟨δs, hδs, hrel₁⟩
        have hne : δs ≠ [] := fun hnil ↦ habEq ((relSeq_nil M a b).mp (hnil ▸ hrel₁))
        refine ⟨δs ++ [.star α], Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hδs⟩)), ?_⟩
        exact (relSeq_append M δs [.star α] a t).mpr ⟨b, hrel₁,
          (relSeq_singleton M (.star α) b t).mpr ((rel_star M α b t).mpr hbt)⟩

private theorem boxPaths_eval_of_agree {State : Type w} (M : KripkeSemantics State Atom Prog)
    (α : Program Atom Prog) (l : Finset (Formula Atom Prog)) (s : State)
    (hagree : ∀ τ ∈ α.tests, τ ∈ l ↔ M.Eval s τ) :
    ∀ (ψ : Formula Atom Prog), M.Eval s (.box α ψ) →
      ∀ δs ∈ boxPaths l α, M.Eval s (Formula.boxes δs ψ) := by
  induction α using Program.shallowRec generalizing l s with
  | atom a =>
    intro ψ hbox δs hδs
    simp only [boxPaths_atom, Finset.mem_singleton] at hδs
    subst hδs
    exact hbox
  | test τ =>
    intro ψ hbox δs hδs
    rw [boxPaths_test] at hδs
    split_ifs at hδs with hτ
    · rw [Finset.mem_singleton] at hδs
      subst hδs
      exact hbox s ⟨rfl, (hagree τ (Finset.mem_singleton_self τ)).mp hτ⟩
    · exact absurd hδs (Finset.notMem_empty _)
  | choice α β ihα ihβ =>
    intro ψ hbox δs hδs
    simp only [Program.tests_choice, Finset.mem_union] at hagree
    simp only [boxPaths_choice, Finset.mem_union] at hδs
    rcases hδs with hδs | hδs
    · exact ihα l s (fun τ h ↦ hagree τ (Or.inl h)) ψ
        (fun t ht ↦ hbox t (Or.inl ht)) δs hδs
    · exact ihβ l s (fun τ h ↦ hagree τ (Or.inr h)) ψ
        (fun t ht ↦ hbox t (Or.inr ht)) δs hδs
  | seq α β ihα ihβ =>
    intro ψ hbox δs hδs
    simp only [Program.tests_seq, Finset.mem_union] at hagree
    have hαβ : M.Eval s (.box α (.box β ψ)) := fun u hsu t hut ↦ hbox t ⟨u, hsu, hut⟩
    have ih₁ := ihα l s (fun τ h ↦ hagree τ (Or.inl h)) (.box β ψ) hαβ
    simp only [boxPaths_seq, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hδs
    rcases hδs with ⟨ηs, ⟨_, hηs⟩, rfl⟩ | hδs
    · rw [Formula.boxes_append]
      exact ih₁ ηs hηs
    · split_ifs at hδs with hem
      · exact ihβ l s (fun τ h ↦ hagree τ (Or.inr h)) ψ (ih₁ [] hem) δs hδs
      · exact absurd hδs (Finset.notMem_empty _)
  | star α ihα =>
    intro ψ hbox δs hδs
    simp only [boxPaths_star, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hδs
    rcases hδs with rfl | ⟨ηs, ⟨_, hηs⟩, rfl⟩
    · exact hbox s Relation.ReflTransGen.refl
    · rw [Formula.boxes_append]
      exact ihα l s hagree (.box (.star α) ψ)
        (fun u hsu t hut ↦ hbox t (Relation.ReflTransGen.head hsu hut)) ηs hηs

private theorem eval_box_of_boxBranch {State : Type w} (M : KripkeSemantics State Atom Prog) :
    ∀ (α : Program Atom Prog) (l : Finset (Formula Atom Prog)) (ψ : Formula Atom Prog) (s : State),
      M.SatFinset s (boxBranch α l ψ) → M.Eval s (.box α ψ) := by
  intro α
  induction α using Program.shallowRec with
  | atom a =>
    intro l ψ s hs
    exact hs (.box (.atom a) ψ) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨[.atom a], Finset.mem_singleton_self _, rfl⟩))
  | test τ =>
    intro l ψ s hs t hst
    rw [rel_test] at hst
    rcases hst with ⟨rfl, hτ⟩
    have hmem : τ ∈ l := by
      by_contra hn
      exact hs (.neg τ) (Finset.mem_union_left _
        (mem_failedTests.mpr ⟨τ, Finset.mem_singleton_self τ, hn, rfl⟩)) hτ
    exact hs ψ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨[], by simp [hmem], rfl⟩))
  | choice α β ihα ihβ =>
    intro l ψ s hs t hst
    rw [boxBranch, failedTests_choice, boxPaths_choice, Finset.image_union, satFinset_union,
      satFinset_union, satFinset_union] at hs
    rcases hst with hst | hst
    · refine ihα l ψ s ?_ t hst
      rw [boxBranch, satFinset_union]
      exact ⟨hs.1.1, hs.2.1⟩
    · refine ihβ l ψ s ?_ t hst
      rw [boxBranch, satFinset_union]
      exact ⟨hs.1.2, hs.2.2⟩
  | seq α β ihα ihβ =>
    intro l ψ s hs
    rw [boxBranch, failedTests_seq, boxPaths_seq, Finset.image_union, satFinset_union,
      satFinset_union, satFinset_union] at hs
    have hfailα : M.SatFinset s (failedTests α l) := hs.1.1
    have hfailβ : M.SatFinset s (failedTests β l) := hs.1.2
    have hαβ : M.Eval s (.box α (.box β ψ)) := by
      refine ihα l (.box β ψ) s ?_
      rw [boxBranch, satFinset_union]
      refine ⟨hfailα, fun χ hχ ↦ ?_⟩
      simp only [Finset.mem_image] at hχ
      rcases hχ with ⟨δs, hδs, rfl⟩
      by_cases hem : δs = []
      · subst hem
        refine ihβ l ψ s ?_
        rw [boxBranch, satFinset_union]
        refine ⟨hfailβ, fun χ hχ ↦ ?_⟩
        simp only [Finset.mem_image] at hχ
        rcases hχ with ⟨ηs, hηs, rfl⟩
        exact hs.2.2 _ (Finset.mem_image_of_mem _ (by simp [hδs, hηs]))
      · change M.Eval s (Formula.boxes δs (Formula.boxes [β] ψ))
        rw [← Formula.boxes_append]
        exact hs.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hem, hδs⟩)))
    intro t ⟨u, hsu, hut⟩
    exact hαβ u hsu t hut
  | star α _ =>
    intro l ψ s hs t hstar
    let S : State → Prop := fun u ↦ ∃ l' ⊆ α.tests, M.SatFinset u (boxBranch (.star α) l' ψ)
    have hsS : S s := ⟨l ∩ α.tests, Finset.inter_subset_right, by
      rw [boxBranch, satFinset_union]
      rw [boxBranch, satFinset_union] at hs
      refine ⟨fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
      · rw [mem_failedTests] at hχ
        rcases hχ with ⟨τ, hτ, hn, rfl⟩
        have hn' : τ ∉ l := fun hl ↦ hn (Finset.mem_inter.mpr ⟨hl, hτ⟩)
        exact hs.1 (.neg τ) (mem_failedTests.mpr ⟨τ, hτ, hn', rfl⟩)
      · rw [Finset.mem_image] at hχ
        rcases hχ with ⟨δs, hδs, rfl⟩
        exact hs.2 _ (Finset.mem_image_of_mem _ (boxPaths_mono Finset.inter_subset_left _ hδs))⟩
    have hstep : ∀ u v, M.Rel α u v → S u → S v := by
      rintro u v huv ⟨l', hl'sub, hu⟩
      rw [boxBranch, satFinset_union] at hu
      rcases existsBoxFP M α l' u v huv hu.1 with ⟨δs, hδs, hrel⟩
      by_cases hem : δs = []
      · subst hem
        rw [relSeq_nil] at hrel
        subst hrel
        refine ⟨l', hl'sub, ?_⟩
        rw [boxBranch, satFinset_union]
        exact hu
      · have hvbox : M.Eval v (.box (.star α) ψ) := by
          have hmem : δs ++ [.star α] ∈ boxPaths l' (.star α) :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hem, hδs⟩))
          have hev := hu.2 _ (Finset.mem_image_of_mem _ hmem)
          rw [Formula.boxes_append, eval_boxes] at hev
          exact hev v hrel
        classical
        let l'' := α.tests.filter (fun τ ↦ M.Eval v τ)
        refine ⟨l'', Finset.filter_subset _ _, ?_⟩
        rw [boxBranch, satFinset_union]
        refine ⟨fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
        · rw [mem_failedTests] at hχ
          rcases hχ with ⟨τ, hτ, hn, rfl⟩
          simp only [l'', Finset.mem_filter, not_and] at hn
          exact hn hτ
        · rw [Finset.mem_image] at hχ
          rcases hχ with ⟨ηs, hηs, rfl⟩
          exact boxPaths_eval_of_agree M (.star α) l'' v
            (fun τ hτ ↦ by rw [Program.tests_star] at hτ; simp [l'', hτ]) ψ hvbox ηs hηs
    have htS : S t := by
      rw [rel_star] at hstar
      induction hstar with
      | refl => exact hsS
      | @tail b c _ hbc ih => exact hstep b c hbc ih
    rcases htS with ⟨l', _, ht⟩
    rw [boxBranch, satFinset_union] at ht
    exact ht.2 ψ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))

/-- Local Box Truth (`localBoxTruth`): $[\alpha]\psi \equiv
\bigvee \{\bigwedge \Gamma \mid \Gamma \in \mathrm{unfold}_{\square}(\alpha, \psi)\}$. -/
theorem localBoxTruth {State : Type w} (M : KripkeSemantics State Atom Prog)
    (s : State) (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    M.Eval s (.box α ψ) ↔ ∃ Γ ∈ unfoldBox α ψ, M.SatFinset s Γ := by
  constructor
  · intro hbox
    classical
    let l := α.tests.filter (fun τ ↦ M.Eval s τ)
    refine ⟨boxBranch α l ψ, Finset.mem_image_of_mem _
      (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
    rw [boxBranch, satFinset_union]
    refine ⟨fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
    · rw [mem_failedTests] at hχ
      rcases hχ with ⟨τ, hτ, hn, rfl⟩
      simp only [l, Finset.mem_filter, not_and] at hn
      exact hn hτ
    · rw [Finset.mem_image] at hχ
      rcases hχ with ⟨δs, hδs, rfl⟩
      exact boxPaths_eval_of_agree M α l s (fun τ hτ ↦ by simp [l, hτ]) ψ hbox δs hδs
  · rintro ⟨Γ, hΓ, hsΓ⟩
    simp only [unfoldBox, Finset.mem_image] at hΓ
    rcases hΓ with ⟨l, _, rfl⟩
    exact eval_box_of_boxBranch M α l ψ s hsΓ

/-- Semantic equivalence form of `localBoxTruth`. -/
theorem localBoxTruth_equiv (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    SemEquiv (.box α ψ) (Formula.disjFinset ((unfoldBox α ψ).image Formula.conjFinset)) := by
  intro State M s
  rw [localBoxTruth, eval_disjFinset]
  simp [satFinset_iff_eval_conjFinset]

end Unfolding

section GuardedStar

variable {Atom : Type u} {Prog : Type v} [DecidableEq Atom]

/-- Guarded fixpoint induction rule for box iteration (`guardToStar`): if
$[\beta] x \equiv (x \land \chi_0) \lor \chi_1$ with
$x \notin \mathrm{Voc}_{\mathrm{prop}}(\beta)$, and $\rho \models (\chi_0 \lor \chi_1)[\rho/x]$
and $\rho \models \psi$, then $\rho \models [\beta^\ast]\psi$. -/
theorem guardToStar {χ₀ χ₁ ρ ψ : Formula Atom Prog} {β : Program Atom Prog} {x : Atom}
    (hx : x ∉ β.atomVoc)
    (heq : SemEquiv (.box β (.atom x)) (((Formula.atom x).and χ₀).or χ₁))
    (hstep : SemEntails {ρ} ((χ₀.or χ₁).substSingle x ρ))
    (hbase : SemEntails {ρ} ψ) :
    SemEntails {ρ} (.box (.star β) ψ) := by
  classical
  refine stepToStar ρ ψ β ?_
  intro State M s hs
  have hsρ : M.Eval s ρ := hs ρ (Set.mem_singleton ρ)
  rw [eval_and]
  refine ⟨hbase M s hs, fun t hst ↦ ?_⟩
  let M' : KripkeSemantics State Atom Prog :=
    { rel := M.rel, val := fun p ↦ {u | if p = x then M.Eval u ρ else u ∈ M.val p} }
  have hβagree : ∀ u v, M.Rel β u v ↔ M'.Rel β u v := fun u v ↦
    (eval_eq_of_eq_on (M₁ := M) (M₂ := M')).2 β (fun p hp w ↦ by
      have hne : p ≠ x := fun h ↦ hx (h ▸ hp)
      simp [M', hne]) (fun _ _ _ _ ↦ Iff.rfl) u v
  have hM'box : M'.Eval s (.box β (.atom x)) := by
    have h1 := (heq M' s).mpr
    have h2 : M'.Eval s (((Formula.atom x).and χ₀).or χ₁) := by
      have hsstep := hstep M s hs
      rw [Formula.substSingle_def, substitutionLemma] at hsstep
      have heqM : M'.Eval s (χ₀.or χ₁) ↔
          (M.substModel (fun q ↦ if q = x then ρ else .atom q)).Eval s (χ₀.or χ₁) :=
        (eval_eq_of_eq_on (M₁ := M')
          (M₂ := M.substModel (fun q ↦ if q = x then ρ else .atom q))).1 (χ₀.or χ₁)
          (fun p _ w ↦ by by_cases hpx : p = x <;> simp [M', hpx])
          (fun _ _ _ _ ↦ Iff.rfl) s
      have hsub := heqM.mpr hsstep
      rw [eval_or] at hsub ⊢
      rcases hsub with h₀ | h₁
      · exact Or.inl ⟨by simp [M', hsρ], h₀⟩
      · exact Or.inr h₁
    exact h1 h2
  have htM' : M'.Eval t (.atom x) := hM'box t ((hβagree s t).mp hst)
  simpa [M'] using htM'

end GuardedStar

section Unfolding

variable {Atom : Type u} {Prog : Type v} [DecidableEq Atom] [DecidableEq Prog]

/-! ### Diamond Unfolding: Test-Path Pairs -/

/-- Recursive pair collection $H_\alpha$ of pairs $(X, \vec{\delta})$ with
$X \subseteq \mathrm{Tests}(\alpha)$ for unfolding $\neg[\alpha]\psi$. -/
@[expose]
def diaPairs : Program Atom Prog → Finset (Finset (Formula Atom Prog) × List (Program Atom Prog))
  | .atom a => {(∅, [.atom a])}
  | .test τ => {({τ}, [])}
  | .choice α β => diaPairs α ∪ diaPairs β
  | .seq α β =>
      ((diaPairs α).filter (fun p ↦ p.2 ≠ []) |>.image (fun p ↦ (p.1, p.2 ++ [β]))) ∪
      ((diaPairs α).filter (fun p ↦ p.2 = []) |>.biUnion (fun p ↦
        (diaPairs β).image (fun q ↦ (p.1 ∪ q.1, q.2))))
  | .star α =>
      insert (∅, []) ((diaPairs α).filter (fun p ↦ p.2 ≠ []) |>.image
        (fun p ↦ (p.1, p.2 ++ [.star α])))

@[simp]
theorem diaPairs_atom (a : Prog) :
    diaPairs (.atom a : Program Atom Prog) = {(∅, [.atom a])} := rfl

@[simp]
theorem diaPairs_test (τ : Formula Atom Prog) :
    diaPairs (.test τ : Program Atom Prog) = {({τ}, [])} := rfl

@[simp]
theorem diaPairs_choice (α β : Program Atom Prog) :
    diaPairs (.choice α β) = diaPairs α ∪ diaPairs β := rfl

/-- `diaPairs α` is always nonempty. -/
theorem diaPairs_nonempty (α : Program Atom Prog) : (diaPairs α).Nonempty := by
  induction α using Program.shallowRec with
  | atom a => exact ⟨(∅, [.atom a]), Finset.mem_singleton_self _⟩
  | test τ => exact ⟨({τ}, []), Finset.mem_singleton_self _⟩
  | choice α β ihα _ =>
    rcases ihα with ⟨p, hp⟩
    exact ⟨p, Finset.mem_union_left _ hp⟩
  | seq α β ihα ihβ =>
    rcases ihα with ⟨⟨X, δs⟩, hp⟩
    by_cases hne : δs = []
    · subst hne
      rcases ihβ with ⟨⟨Y, ηs⟩, hq⟩
      exact ⟨(X ∪ Y, ηs), Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(X, []), Finset.mem_filter.mpr ⟨hp, rfl⟩, Finset.mem_image_of_mem _ hq⟩)⟩
    · exact ⟨(X, δs ++ [β]), Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hne⟩))⟩
  | star α _ =>
    exact ⟨(∅, []), Finset.mem_insert_self _ _⟩

/-- Every test formula in `p.1` for `p ∈ diaPairs α` belongs to `α.tests`. -/
theorem diaPairs_tests_subset (α : Program Atom Prog) :
    ∀ p ∈ diaPairs α, p.1 ⊆ α.tests := by
  induction α using Program.shallowRec with
  | atom a =>
    intro p hp
    simp only [diaPairs_atom, Finset.mem_singleton] at hp
    subst hp
    exact Finset.empty_subset _
  | test τ =>
    intro p hp
    simp only [diaPairs_test, Finset.mem_singleton] at hp
    subst hp
    exact Finset.Subset.refl _
  | choice α β ihα ihβ =>
    intro p hp
    simp only [diaPairs_choice, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact (ihα p hp).trans Finset.subset_union_left
    · exact (ihβ p hp).trans Finset.subset_union_right
  | seq α β ihα ihβ =>
    intro p hp
    simp only [diaPairs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_filter] at hp
    rcases hp with ⟨q, ⟨hq, _⟩, rfl⟩ | ⟨q₁, ⟨hq₁, _⟩, q₂, hq₂, rfl⟩
    · exact (ihα q hq).trans Finset.subset_union_left
    · exact Finset.union_subset ((ihα q₁ hq₁).trans Finset.subset_union_left)
        ((ihβ q₂ hq₂).trans Finset.subset_union_right)
  | star α ihα =>
    intro p hp
    simp only [diaPairs, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hp
    rcases hp with rfl | ⟨q, ⟨hq, _⟩, rfl⟩
    · exact Finset.empty_subset _
    · exact ihα q hq

/-- Every program in `p.2` for `p ∈ diaPairs α` is a shallow subprogram of `α`. -/
theorem diaPairs_subprograms (α : Program Atom Prog) :
    ∀ p ∈ diaPairs α, ∀ β ∈ p.2, β ∈ α.subprograms := by
  induction α using Program.shallowRec with
  | atom a =>
    intro p hp β hβ
    simp only [diaPairs_atom, Finset.mem_singleton] at hp
    subst hp
    simp only [List.mem_singleton] at hβ
    subst hβ
    exact Program.self_mem_subprograms _
  | test τ =>
    intro p hp β hβ
    simp only [diaPairs_test, Finset.mem_singleton] at hp
    subst hp
    simp at hβ
  | choice α₁ α₂ ih₁ ih₂ =>
    intro p hp β hβ
    simp only [diaPairs_choice, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Program.subprograms_subset_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Program.self_mem_subprograms α₁)))
        (ih₁ p hp β hβ)
    · exact Program.subprograms_subset_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Program.self_mem_subprograms α₂)))
        (ih₂ p hp β hβ)
  | seq α₁ α₂ ih₁ ih₂ =>
    intro p hp β hβ
    simp only [diaPairs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_filter] at hp
    rcases hp with ⟨q, ⟨hq, _⟩, rfl⟩ | ⟨q₁, _, q₂, hq₂, rfl⟩
    · rw [List.mem_append, List.mem_singleton] at hβ
      rcases hβ with hβ | rfl
      · exact Program.subprograms_subset_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Program.self_mem_subprograms α₁)))
          (ih₁ q hq β hβ)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Program.self_mem_subprograms β))
    · exact Program.subprograms_subset_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Program.self_mem_subprograms α₂)))
        (ih₂ q₂ hq₂ β hβ)
  | star α₁ ih₁ =>
    intro p hp β hβ
    simp only [diaPairs, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hp
    rcases hp with rfl | ⟨q, ⟨hq, _⟩, rfl⟩
    · simp at hβ
    · rw [List.mem_append, List.mem_singleton] at hβ
      rcases hβ with hβ | rfl
      · exact Finset.mem_insert_of_mem (ih₁ q hq β hβ)
      · exact Program.self_mem_subprograms _

/-- Every non-empty list `p.2` for `p ∈ diaPairs α` starts with an atomic program `.atom a`. -/
theorem diaPairs_head_atomic (α : Program Atom Prog) :
    ∀ p ∈ diaPairs α, p.2 ≠ [] → ∃ a ηs, p.2 = .atom a :: ηs := by
  induction α using Program.shallowRec with
  | atom a =>
    intro p hp _
    simp only [diaPairs_atom, Finset.mem_singleton] at hp
    subst hp
    exact ⟨a, [], rfl⟩
  | test τ =>
    intro p hp hne
    simp only [diaPairs_test, Finset.mem_singleton] at hp
    subst hp
    exact absurd rfl hne
  | choice α₁ α₂ ih₁ ih₂ =>
    intro p hp hne
    simp only [diaPairs_choice, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact ih₁ p hp hne
    · exact ih₂ p hp hne
  | seq α₁ α₂ ih₁ ih₂ =>
    intro p hp hne
    simp only [diaPairs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_filter] at hp
    rcases hp with ⟨q, ⟨hq, hqne⟩, rfl⟩ | ⟨q₁, _, q₂, hq₂, rfl⟩
    · rcases ih₁ q hq hqne with ⟨a, ζs, hEq⟩
      exact ⟨a, ζs ++ [α₂], by simp [hEq]⟩
    · exact ih₂ q₂ hq₂ hne
  | star α₁ ih₁ =>
    intro p hp hne
    simp only [diaPairs, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hp
    rcases hp with rfl | ⟨q, ⟨hq, hqne⟩, rfl⟩
    · exact absurd rfl hne
    · rcases ih₁ q hq hqne with ⟨a, ζs, hEq⟩
      exact ⟨a, ζs ++ [.star α₁], by simp [hEq]⟩

/-- Local diamond unfolding $\mathrm{unfold}_{\lozenge}(\alpha, \psi)$ for $\neg[\alpha]\psi$. -/
@[expose] def unfoldDiamond (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    Finset (Finset (Formula Atom Prog)) :=
  (diaPairs α).image (fun p ↦ insert (.neg (Formula.boxes p.2 ψ)) p.1)

/-- `unfoldDiamond α ψ` is always nonempty. -/
theorem unfoldDiamond_nonempty (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    (unfoldDiamond α ψ).Nonempty := by
  rcases diaPairs_nonempty α with ⟨p, hp⟩
  exact ⟨_, Finset.mem_image_of_mem _ hp⟩

/-- Syntactic characterization of formulas occurring in `unfoldDiamond α ψ`. -/
theorem mem_unfoldDiamond_content {α : Program Atom Prog} {ψ : Formula Atom Prog}
    {Γ : Finset (Formula Atom Prog)} (hΓ : Γ ∈ unfoldDiamond α ψ) {χ : Formula Atom Prog}
    (hχ : χ ∈ Γ) :
    χ ∈ α.tests ∨
    χ = .neg ψ ∨
    (∃ a δs, χ = .neg (.box (.atom a) (Formula.boxes δs ψ)) ∧
      .atom a ∈ α.subprograms ∧ ∀ β ∈ δs, β ∈ α.subprograms) := by
  simp only [unfoldDiamond, Finset.mem_image] at hΓ
  rcases hΓ with ⟨p, hp, rfl⟩
  rw [Finset.mem_insert] at hχ
  rcases hχ with rfl | hχ
  · cases hlist : p.2 with
    | nil => exact Or.inr (Or.inl rfl)
    | cons β ηs =>
      rcases diaPairs_head_atomic α p hp (hlist ▸ List.cons_ne_nil _ _) with ⟨a, ζs, hEq⟩
      rw [hEq] at hlist
      injection hlist with hβ hη
      subst hβ hη
      refine Or.inr (Or.inr ⟨a, ζs, rfl, ?_, fun γ hγ ↦ ?_⟩)
      · exact diaPairs_subprograms α p hp (.atom a) (hEq ▸ List.mem_cons_self)
      · exact diaPairs_subprograms α p hp γ (hEq ▸ List.mem_cons_of_mem (.atom a) hγ)
  · exact Or.inl (diaPairs_tests_subset α p hp hχ)

private theorem boxes_mem_fischerLadner_of_dia {X : Set (Formula Atom Prog)}
    (hX : IsFischerLadnerClosed X) :
    ∀ (α : Program Atom Prog) (ψ : Formula Atom Prog),
      .box α ψ ∈ X → ∀ p ∈ diaPairs α, Formula.boxes p.2 ψ ∈ X := by
  intro α
  induction α using Program.shallowRec with
  | atom a =>
    intro ψ hbox p hp
    simp only [diaPairs_atom, Finset.mem_singleton] at hp
    subst hp
    exact hbox
  | test τ =>
    intro ψ hbox p hp
    simp only [diaPairs_test, Finset.mem_singleton] at hp
    subst hp
    exact (hX.of_box_mem (.test τ) ψ hbox).1
  | choice α₁ α₂ ih₁ ih₂ =>
    intro ψ hbox p hp
    have ⟨h₁, h₂⟩ := hX.of_box_choice α₁ α₂ ψ hbox
    simp only [diaPairs_choice, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact ih₁ ψ h₁ p hp
    · exact ih₂ ψ h₂ p hp
  | seq α₁ α₂ ih₁ ih₂ =>
    intro ψ hbox p hp
    have h₁₂ := hX.of_box_seq α₁ α₂ ψ hbox
    have h₂ := (hX.of_box_mem α₁ (.box α₂ ψ) h₁₂).1
    simp only [diaPairs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_filter] at hp
    rcases hp with ⟨q, ⟨hq, _⟩, rfl⟩ | ⟨q₁, _, q₂, hq₂, rfl⟩
    · rw [Formula.boxes_append]
      exact ih₁ (.box α₂ ψ) h₁₂ q hq
    · exact ih₂ ψ h₂ q₂ hq₂
  | star α₁ ih₁ =>
    intro ψ hbox p hp
    have h₁ := hX.of_box_star α₁ ψ hbox
    simp only [diaPairs, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hp
    rcases hp with rfl | ⟨q, ⟨hq, _⟩, rfl⟩
    · exact (hX.of_box_mem (.star α₁) ψ hbox).1
    · rw [Formula.boxes_append]
      exact ih₁ (.box (.star α₁) ψ) h₁ q hq

/-- Every formula in `unfoldDiamond α ψ` lies in `negClosure (fischerLadner {.neg (.box α ψ)})`.
-/
theorem unfoldDiamond_subset_negClosure_fl (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    ∀ Γ ∈ unfoldDiamond α ψ, Γ ⊆ negClosure (fischerLadner {.neg (.box α ψ)}) := by
  intro Γ hΓ χ hχ
  simp only [unfoldDiamond, Finset.mem_image] at hΓ
  rcases hΓ with ⟨p, hp, rfl⟩
  have hfl := isFischerLadnerClosed_fischerLadner
    ({.neg (.box α ψ)} : Finset (Formula Atom Prog))
  have hnbox : Formula.neg (.box α ψ) ∈ fischerLadner {.neg (.box α ψ)} :=
    subset_fischerLadner _ (Finset.mem_singleton_self _)
  have hbox : Formula.box α ψ ∈ fischerLadner {.neg (.box α ψ)} :=
    hfl.of_neg_mem (.box α ψ) hnbox
  rw [Finset.mem_insert] at hχ
  rcases hχ with rfl | hχ
  · exact neg_mem_negClosure (boxes_mem_fischerLadner_of_dia hfl α ψ hbox p hp)
  · exact subset_negClosure _ ((hfl.of_box_mem α ψ hbox).2 χ (diaPairs_tests_subset α p hp hχ))

/-- Execution lemma `existsDiamondH`: if $(s, t) \in R_\alpha$, then there exists
$(X, \vec{\delta}) \in H_\alpha$ such that $s \Vdash \bigwedge X$ and $(s, t) \in R_{\vec{\delta}}$.
-/
theorem existsDiamondH {State : Type w} (M : KripkeSemantics State Atom Prog)
    (α : Program Atom Prog) (s t : State) (hst : M.Rel α s t) :
    ∃ p ∈ diaPairs α, M.SatFinset s p.1 ∧ M.RelSeq p.2 s t := by
  induction α using Program.shallowRec generalizing s t with
  | atom a =>
    exact ⟨(∅, [.atom a]), Finset.mem_singleton_self _, by simp,
      (relSeq_singleton M (.atom a) s t).mpr hst⟩
  | test τ =>
    rw [rel_test] at hst
    rcases hst with ⟨rfl, hτ⟩
    exact ⟨({τ}, []), Finset.mem_singleton_self _,
      fun χ hχ ↦ (Finset.mem_singleton.mp hχ) ▸ hτ, rfl⟩
  | choice α β ihα ihβ =>
    rw [rel_choice] at hst
    rcases hst with hst | hst
    · rcases ihα s t hst with ⟨p, hp, hX, hrel⟩
      exact ⟨p, Finset.mem_union_left _ hp, hX, hrel⟩
    · rcases ihβ s t hst with ⟨p, hp, hX, hrel⟩
      exact ⟨p, Finset.mem_union_right _ hp, hX, hrel⟩
  | seq α β ihα ihβ =>
    rw [rel_seq] at hst
    rcases hst with ⟨u, hsu, hut⟩
    rcases ihα s u hsu with ⟨⟨X, δs⟩, hp, hX, hrel₁⟩
    by_cases hem : δs = []
    · subst hem
      rw [relSeq_nil] at hrel₁
      subst hrel₁
      rcases ihβ s t hut with ⟨⟨Y, ηs⟩, hq, hY, hrel₂⟩
      refine ⟨(X ∪ Y, ηs), Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(X, []), Finset.mem_filter.mpr ⟨hp, rfl⟩, Finset.mem_image_of_mem _ hq⟩), ?_, hrel₂⟩
      rw [satFinset_union]
      exact ⟨hX, hY⟩
    · refine ⟨(X, δs ++ [β]), Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hem⟩)), hX, ?_⟩
      exact (relSeq_append M δs [β] s t).mpr ⟨u, hrel₁, (relSeq_singleton M β u t).mpr hut⟩
  | star α ihα =>
    rw [rel_star] at hst
    induction hst using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨(∅, []), Finset.mem_insert_self _ _, by simp, rfl⟩
    | @head a b hab hbt _ =>
      by_cases habEq : a = b
      · subst habEq
        exact ‹∃ p ∈ diaPairs (.star α), M.SatFinset a p.1 ∧ M.RelSeq p.2 a t›
      · rcases ihα a b hab with ⟨⟨X, δs⟩, hp, hX, hrel₁⟩
        have hne : δs ≠ [] := fun hnil ↦ habEq ((relSeq_nil M a b).mp (hnil ▸ hrel₁))
        refine ⟨(X, δs ++ [.star α]), Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hne⟩)), hX, ?_⟩
        exact (relSeq_append M δs [.star α] a t).mpr ⟨b, hrel₁,
          (relSeq_singleton M (.star α) b t).mpr ((rel_star M α b t).mpr hbt)⟩

private theorem rel_self_of_empty_mem_diaPairs {State : Type w}
    (M : KripkeSemantics State Atom Prog) :
    ∀ (α : Program Atom Prog) (X : Finset (Formula Atom Prog)) (s : State),
      (X, []) ∈ diaPairs α → M.SatFinset s X → M.Rel α s s := by
  intro α
  induction α using Program.shallowRec with
  | atom a =>
    intro X s hp _
    simp at hp
  | test τ =>
    intro X s hp hX
    simp only [diaPairs_test, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, _⟩
    exact ⟨rfl, hX τ (Finset.mem_singleton_self τ)⟩
  | choice α β ihα ihβ =>
    intro X s hp hX
    rw [diaPairs_choice, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inl (ihα X s hp hX)
    · exact Or.inr (ihβ X s hp hX)
  | seq α β ihα ihβ =>
    intro X s hp hX
    simp only [diaPairs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_filter, Prod.mk.injEq] at hp
    rcases hp with ⟨q, ⟨_, _⟩, _, hEq⟩ | ⟨⟨X₁, δs₁⟩, ⟨hp₁, hδ₁⟩, ⟨X₂, δs₂⟩, hp₂, rfl, hEq⟩
    · exact absurd hEq (List.append_ne_nil_of_right_ne_nil q.2 (List.cons_ne_nil _ _))
    · subst hδ₁ hEq
      rw [satFinset_union] at hX
      exact ⟨s, ihα X₁ s hp₁ hX.1, ihβ X₂ s hp₂ hX.2⟩
  | star α _ =>
    intro X s _ _
    exact Relation.ReflTransGen.refl

private theorem dia_of_mem_diaPairs {State : Type w} (M : KripkeSemantics State Atom Prog) :
    ∀ (α : Program Atom Prog) (p : Finset (Formula Atom Prog) × List (Program Atom Prog))
      (ψ : Formula Atom Prog) (s : State),
      p ∈ diaPairs α → M.SatFinset s p.1 → ¬ M.Eval s (Formula.boxes p.2 ψ) →
        ∃ t, M.Rel α s t ∧ ¬ M.Eval t ψ := by
  intro α
  induction α using Program.shallowRec with
  | atom a =>
    rintro ⟨X, δs⟩ ψ s hp _ hbox
    simp only [diaPairs_atom, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    rw [Formula.boxes_cons, Formula.boxes_nil, eval_box] at hbox
    push Not at hbox
    exact hbox
  | test τ =>
    rintro ⟨X, δs⟩ ψ s hp hX hbox
    simp only [diaPairs_test, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨s, ⟨rfl, hX τ (Finset.mem_singleton_self τ)⟩, hbox⟩
  | choice α β ihα ihβ =>
    intro p ψ s hp hX hbox
    rw [diaPairs_choice, Finset.mem_union] at hp
    rcases hp with hp | hp
    · rcases ihα p ψ s hp hX hbox with ⟨t, hst, ht⟩
      exact ⟨t, Or.inl hst, ht⟩
    · rcases ihβ p ψ s hp hX hbox with ⟨t, hst, ht⟩
      exact ⟨t, Or.inr hst, ht⟩
  | seq α β ihα ihβ =>
    rintro ⟨Z, ηs⟩ ψ s hp hZ hbox
    simp only [diaPairs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_filter, Prod.mk.injEq] at hp
    rcases hp with ⟨⟨X, δs⟩, ⟨hq, _⟩, rfl, rfl⟩ | ⟨⟨X, δs⟩, ⟨hq₁, hδ⟩, ⟨Y, ηs'⟩, hq₂, rfl, rfl⟩
    · rw [Formula.boxes_append] at hbox
      rcases ihα (X, δs) (.box β ψ) s hq hZ hbox with ⟨u, hsu, hu⟩
      rw [eval_box] at hu
      push Not at hu
      rcases hu with ⟨t, hut, ht⟩
      exact ⟨t, ⟨u, hsu, hut⟩, ht⟩
    · subst hδ
      rw [satFinset_union] at hZ
      rcases ihβ (Y, ηs') ψ s hq₂ hZ.2 hbox with ⟨t, hst, ht⟩
      exact ⟨t, ⟨s, rel_self_of_empty_mem_diaPairs M α X s hq₁ hZ.1, hst⟩, ht⟩
  | star α ihα =>
    rintro ⟨Z, ηs⟩ ψ s hp hZ hbox
    simp only [diaPairs, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨⟨X, δs⟩, ⟨hq, _⟩, rfl, rfl⟩
    · exact ⟨s, Relation.ReflTransGen.refl, hbox⟩
    · rw [Formula.boxes_append] at hbox
      rcases ihα (X, δs) (.box (.star α) ψ) s hq hZ hbox with ⟨u, hsu, hu⟩
      rw [eval_box] at hu
      push Not at hu
      rcases hu with ⟨t, hut, ht⟩
      exact ⟨t, Relation.ReflTransGen.head hsu hut, ht⟩

/-- Local Diamond Truth (`localDiamondTruth`): $\neg[\alpha]\psi \equiv
\bigvee \{\bigwedge \Gamma \mid \Gamma \in \mathrm{unfold}_{\lozenge}(\alpha, \psi)\}$. -/
theorem localDiamondTruth {State : Type w} (M : KripkeSemantics State Atom Prog)
    (s : State) (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    M.Eval s (.neg (.box α ψ)) ↔ ∃ Γ ∈ unfoldDiamond α ψ, M.SatFinset s Γ := by
  constructor
  · intro hdia
    rw [eval_neg, eval_box] at hdia
    push Not at hdia
    rcases hdia with ⟨t, hst, ht⟩
    rcases existsDiamondH M α s t hst with ⟨⟨X, δs⟩, hp, hX, hrel⟩
    refine ⟨insert (.neg (Formula.boxes δs ψ)) X, Finset.mem_image_of_mem _ hp, ?_⟩
    rw [satFinset_insert]
    refine ⟨?_, hX⟩
    intro hboxes
    exact ht ((eval_boxes M s δs ψ).mp hboxes t hrel)
  · rintro ⟨Γ, hΓ, hsΓ⟩
    simp only [unfoldDiamond, Finset.mem_image] at hΓ
    rcases hΓ with ⟨p, hp, rfl⟩
    rw [satFinset_insert] at hsΓ
    rcases dia_of_mem_diaPairs M α p ψ s hp hsΓ.2 hsΓ.1 with ⟨t, hst, ht⟩
    intro hbox
    exact ht (hbox t hst)

/-- Semantic equivalence form of `localDiamondTruth`. -/
theorem localDiamondTruth_equiv (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    SemEquiv (.neg (.box α ψ))
      (Formula.disjFinset ((unfoldDiamond α ψ).image Formula.conjFinset)) := by
  intro State M s
  rw [localDiamondTruth, eval_disjFinset]
  simp [satFinset_iff_eval_conjFinset]

end Unfolding

section GuardedStarDiamond

variable {Atom : Type u} {Prog : Type v} [DecidableEq Atom]

/-- Guarded fixpoint induction rule for diamond iteration (`guardToStarDiamond`): if
$\neg[\beta]\neg x \equiv (x \land \chi_0) \lor \chi_1$ where $x \notin
\mathrm{Voc}_{\mathrm{prop}}(\beta)$, and $\chi_1[\rho/x] \models \rho$ and $\neg\psi \models \rho$,
then $\neg[\beta^\ast]\psi \models \rho$. -/
theorem guardToStarDiamond {χ₀ χ₁ ρ ψ : Formula Atom Prog} {β : Program Atom Prog} {x : Atom}
    (hx : x ∉ β.atomVoc)
    (heq : SemEquiv (.neg (.box β (.neg (.atom x)))) (((Formula.atom x).and χ₀).or χ₁))
    (hstep : SemEntails {χ₁.substSingle x ρ} ρ)
    (hbase : SemEntails {Formula.neg ψ} ρ) :
    SemEntails {Formula.neg (.box (.star β) ψ)} ρ := by
  classical
  intro State M s hs
  have hsdia : M.Eval s (.neg (.box (.star β) ψ)) := hs _ (Set.mem_singleton _)
  rw [eval_neg, eval_box] at hsdia
  push Not at hsdia
  rcases hsdia with ⟨t, hstar, htψ⟩
  have htρ : M.Eval t ρ := hbase M t fun χ hχ ↦ (Set.mem_singleton_iff.mp hχ) ▸ htψ
  let M' : KripkeSemantics State Atom Prog :=
    { rel := M.rel, val := fun p ↦ {u | if p = x then M.Eval u ρ else u ∈ M.val p} }
  have hβagree : ∀ u v, M.Rel β u v ↔ M'.Rel β u v := fun u v ↦
    (eval_eq_of_eq_on (M₁ := M) (M₂ := M')).2 β (fun p hp w ↦ by
      have hne : p ≠ x := fun h ↦ hx (h ▸ hp)
      simp [M', hne]) (fun _ _ _ _ ↦ Iff.rfl) u v
  have hback : ∀ u v, M.Rel β u v → M.Eval v ρ → M.Eval u ρ := by
    intro u v huv hvρ
    have huM'dia : M'.Eval u (.neg (.box β (.neg (.atom x)))) := by
      rw [eval_neg, eval_box]
      push Not
      exact ⟨v, (hβagree u v).mp huv, by simp [M', hvρ]⟩
    have huM'or := (heq M' u).mp huM'dia
    rw [eval_or] at huM'or
    rcases huM'or with ⟨hux, _⟩ | huχ₁
    · simpa [M'] using hux
    · refine hstep M u fun χ hχ ↦ ?_
      rw [Set.mem_singleton_iff.mp hχ, Formula.substSingle_def, substitutionLemma]
      have heqM : M'.Eval u χ₁ ↔
          (M.substModel (fun q ↦ if q = x then ρ else .atom q)).Eval u χ₁ :=
        (eval_eq_of_eq_on (M₁ := M')
          (M₂ := M.substModel (fun q ↦ if q = x then ρ else .atom q))).1 χ₁
          (fun p _ w ↦ by by_cases hpx : p = x <;> simp [M', hpx])
          (fun _ _ _ _ ↦ Iff.rfl) u
      exact heqM.mp huχ₁
  clear hs
  rw [rel_star] at hstar
  induction hstar using Relation.ReflTransGen.head_induction_on with
  | refl => exact htρ
  | @head a b hab _ ih => exact hback a b hab ih

end GuardedStarDiamond

section Unfolding

variable {Atom : Type u} {Prog : Type v} [DecidableEq Atom] [DecidableEq Prog]

/-! ### Vocabulary Preservation for Unfoldings -/

/-- Shallow test formulas have atomic vocabulary contained in `α.atomVoc`. -/
theorem tests_atomVoc_subset (α : Program Atom Prog) :
    ∀ τ ∈ α.tests, τ.atomVoc ⊆ α.atomVoc := by
  induction α using Program.shallowRec with
  | atom a => intro τ hτ; simp at hτ
  | test τ' =>
    intro τ hτ
    simp only [Program.tests_test, Finset.mem_singleton] at hτ
    subst hτ; exact Finset.Subset.refl _
  | choice α β ihα ihβ =>
    intro τ hτ
    simp only [Program.tests_choice, Finset.mem_union] at hτ
    rcases hτ with hτ | hτ
    · exact (ihα τ hτ).trans Finset.subset_union_left
    · exact (ihβ τ hτ).trans Finset.subset_union_right
  | seq α β ihα ihβ =>
    intro τ hτ
    simp only [Program.tests_seq, Finset.mem_union] at hτ
    rcases hτ with hτ | hτ
    · exact (ihα τ hτ).trans Finset.subset_union_left
    · exact (ihβ τ hτ).trans Finset.subset_union_right
  | star α ihα =>
    intro τ hτ
    exact ihα τ hτ

private theorem test_mem_subprograms {α : Program Atom Prog} {τ : Formula Atom Prog}
    (hτ : τ ∈ α.tests) : Program.test τ ∈ α.subprograms := by
  induction α using Program.shallowRec with
  | atom a => simp at hτ
  | test τ' =>
    simp only [Program.tests_test, Finset.mem_singleton] at hτ
    subst hτ; exact Program.self_mem_subprograms _
  | choice α₁ α₂ ih₁ ih₂ =>
    simp only [Program.tests_choice, Finset.mem_union] at hτ
    rcases hτ with hτ | hτ
    · exact Program.subprograms_subset_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Program.self_mem_subprograms α₁))) (ih₁ hτ)
    · exact Program.subprograms_subset_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Program.self_mem_subprograms α₂))) (ih₂ hτ)
  | seq α₁ α₂ ih₁ ih₂ =>
    simp only [Program.tests_seq, Finset.mem_union] at hτ
    rcases hτ with hτ | hτ
    · exact Program.subprograms_subset_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Program.self_mem_subprograms α₁))) (ih₁ hτ)
    · exact Program.subprograms_subset_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Program.self_mem_subprograms α₂))) (ih₂ hτ)
  | star α₁ ih₁ =>
    exact Finset.mem_insert_of_mem (ih₁ hτ)

/-- Shallow subprograms have atomic vocabulary contained in `α.atomVoc`. -/
theorem subprograms_atomVoc_subset (α : Program Atom Prog) :
    ∀ β ∈ α.subprograms, β.atomVoc ⊆ α.atomVoc :=
  fun _ hβ ↦ Program.mem_subprograms_rec (motive := fun α β ↦ β.atomVoc ⊆ α.atomVoc)
    (fun _ ↦ Finset.Subset.refl _)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_left)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_right)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_left)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_right)
    (fun _ _ _ ih ↦ ih) hβ

/-- Shallow subprograms have program vocabulary contained in `α.progVoc`. -/
theorem subprograms_progVoc_subset (α : Program Atom Prog) :
    ∀ β ∈ α.subprograms, β.progVoc ⊆ α.progVoc :=
  fun _ hβ ↦ Program.mem_subprograms_rec (motive := fun α β ↦ β.progVoc ⊆ α.progVoc)
    (fun _ ↦ Finset.Subset.refl _)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_left)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_right)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_left)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_right)
    (fun _ _ _ ih ↦ ih) hβ

private theorem boxes_atomVoc_subset_of_subprograms (α : Program Atom Prog)
    (δs : List (Program Atom Prog)) (ψ : Formula Atom Prog)
    (hδs : ∀ β ∈ δs, β ∈ α.subprograms) :
    (Formula.boxes δs ψ).atomVoc ⊆ α.atomVoc ∪ ψ.atomVoc := by
  induction δs with
  | nil => exact Finset.subset_union_right
  | cons β δs ih =>
    rw [Formula.boxes_cons, Formula.atomVoc_box]
    exact Finset.union_subset
      ((subprograms_atomVoc_subset α β (hδs β List.mem_cons_self)).trans Finset.subset_union_left)
      (ih fun γ hγ ↦ hδs γ (List.mem_cons_of_mem β hγ))

private theorem boxes_progVoc_subset_of_subprograms (α : Program Atom Prog)
    (δs : List (Program Atom Prog)) (ψ : Formula Atom Prog)
    (hδs : ∀ β ∈ δs, β ∈ α.subprograms) :
    (Formula.boxes δs ψ).progVoc ⊆ α.progVoc ∪ ψ.progVoc := by
  induction δs with
  | nil => exact Finset.subset_union_right
  | cons β δs ih =>
    rw [Formula.boxes_cons, Formula.progVoc_box]
    exact Finset.union_subset
      ((subprograms_progVoc_subset α β (hδs β List.mem_cons_self)).trans Finset.subset_union_left)
      (ih fun γ hγ ↦ hδs γ (List.mem_cons_of_mem β hγ))

/-- Atomic vocabulary of every formula in `unfoldBox α ψ` is in `α.atomVoc ∪ ψ.atomVoc`. -/
theorem unfoldBox_atomVoc_subset (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    ∀ Γ ∈ unfoldBox α ψ, ∀ χ ∈ Γ, χ.atomVoc ⊆ α.atomVoc ∪ ψ.atomVoc := by
  intro Γ hΓ χ hχ
  rw [unfoldBox, Finset.mem_image] at hΓ
  rcases hΓ with ⟨l, _, rfl⟩
  simp only [boxBranch, Finset.mem_union, mem_failedTests, Finset.mem_image] at hχ
  rcases hχ with ⟨τ, hτ, _, rfl⟩ | ⟨δs, hδs, rfl⟩
  · exact (tests_atomVoc_subset α τ hτ).trans Finset.subset_union_left
  · exact boxes_atomVoc_subset_of_subprograms α δs ψ (boxPaths_subprograms l α δs hδs)

/-- Program vocabulary of every formula in `unfoldBox α ψ` is in `α.progVoc ∪ ψ.progVoc`. -/
theorem unfoldBox_progVoc_subset (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    ∀ Γ ∈ unfoldBox α ψ, ∀ χ ∈ Γ, χ.progVoc ⊆ α.progVoc ∪ ψ.progVoc := by
  intro Γ hΓ χ hχ
  rw [unfoldBox, Finset.mem_image] at hΓ
  rcases hΓ with ⟨l, _, rfl⟩
  simp only [boxBranch, Finset.mem_union, mem_failedTests, Finset.mem_image] at hχ
  rcases hχ with ⟨τ, hτ, _, rfl⟩ | ⟨δs, hδs, rfl⟩
  · exact (subprograms_progVoc_subset α (.test τ) (test_mem_subprograms hτ)).trans
      Finset.subset_union_left
  · exact boxes_progVoc_subset_of_subprograms α δs ψ (boxPaths_subprograms l α δs hδs)

/-- Atomic vocabulary of every formula in `unfoldDiamond α ψ` is in `α.atomVoc ∪ ψ.atomVoc`. -/
theorem unfoldDiamond_atomVoc_subset (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    ∀ Γ ∈ unfoldDiamond α ψ, ∀ χ ∈ Γ, χ.atomVoc ⊆ α.atomVoc ∪ ψ.atomVoc := by
  intro Γ hΓ χ hχ
  simp only [unfoldDiamond, Finset.mem_image] at hΓ
  rcases hΓ with ⟨p, hp, rfl⟩
  rw [Finset.mem_insert] at hχ
  rcases hχ with rfl | hχ
  · exact boxes_atomVoc_subset_of_subprograms α p.2 ψ (diaPairs_subprograms α p hp)
  · exact (tests_atomVoc_subset α χ (diaPairs_tests_subset α p hp hχ)).trans
      Finset.subset_union_left

/-- Program vocabulary of every formula in `unfoldDiamond α ψ` is in `α.progVoc ∪ ψ.progVoc`. -/
theorem unfoldDiamond_progVoc_subset (α : Program Atom Prog) (ψ : Formula Atom Prog) :
    ∀ Γ ∈ unfoldDiamond α ψ, ∀ χ ∈ Γ, χ.progVoc ⊆ α.progVoc ∪ ψ.progVoc := by
  intro Γ hΓ χ hχ
  simp only [unfoldDiamond, Finset.mem_image] at hΓ
  rcases hΓ with ⟨p, hp, rfl⟩
  rw [Finset.mem_insert] at hχ
  rcases hχ with rfl | hχ
  · exact boxes_progVoc_subset_of_subprograms α p.2 ψ (diaPairs_subprograms α p hp)
  · exact (subprograms_progVoc_subset α (.test χ)
      (test_mem_subprograms (diaPairs_tests_subset α p hp hχ))).trans Finset.subset_union_left

end Unfolding

end PaperLib.PDL
