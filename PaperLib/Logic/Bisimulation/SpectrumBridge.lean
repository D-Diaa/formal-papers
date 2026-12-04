module

public import PaperLib.Logic.Bisimulation.Expansion

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set

/-!
# Strong, Branching, Expansion, Weak Bisimulation, and Weak Trace Spectrum Bridge

This module unifies the linear-time/branching-time spectrum on arbitrary $A$-labelled transition
systems `T : A → SetRel X X` over universe-polymorphic state spaces `X : Type u` and action
alphabets `A : Type v` with a distinguished silent action `τ : A`, working strictly under
standard Lean axioms:

- **Silent-action-free transition systems (`IsTauFree`)**: systems with no $\tau$-transitions,
  characterizing collapse of silent reachability (`tauStar`), optional steps (`optStep`), strict
  weak steps (`strictWeakStep`), weak steps (`weakStep`), and absence of divergence.
- **Finite-depth strong bisimulation approximants (`BoundedStrongBisim`,
  `boundedStrongBisimRel`)**: Milner's inductive stratification $\sim_n$ over $n \in \mathbb{N}$,
  forming a decreasing family of equivalence relations (`equivalence_boundedStrongBisim`,
  `boundedStrongBisimRel_antitone`).
- **Strong-to-branching step compatibility (`isStrongBisim_implies_branchingStep_compat`)**:
  every strong bisimulation is a branching bisimulation, an expansion, and a weak bisimulation,
  and directly simulates both $\tau^*$ and optional steps.
- **Stuttering closure and branching bisimilarity transitivity (`stutterClosure`,
  `isBranchingBisimulation_stutterClosure`, `isBranchingBisimulation_comp_union_swap`,
  `branchingBisim_trans`, `equivalence_branchingBisim`,
  `branching_stutteringLemma_tauStar_intermediate`)**: closure of branching bisimulations under
  symmetrized stuttering along $\tau^*$-paths and symmetrized relational composition, yielding
  transitivity, equivalence, and the van Glabbeek--Weijland stuttering lemma on intermediate states.
- **Branching-to-weak simulation and full spectrum inclusion chains
  (`branchingStep_implies_strictWeakStep_simul`, `spectrum_inclusion_chain`,
  `apartness_dual_inclusion_chain`)**: every branching bisimulation simulates strict weak steps,
  establishing `StrongBisim → BranchingBisim → WeakBisim → WeakTraceEquiv`,
  `StrongBisim → Expands → WeakBisim`, and the dual apartness chain
  `WeakApart → BranchingApart → Apart`.
- **Coincidence on silent-action-free systems (`tauFree_strongBranchingWeak_coincide_iff`,
  `tauFree_isStrong_iff_isBranching_iff_isWeak`, `tauFree_apart_coincide_iff`)**: when no
  $\tau$-transitions exist, strong bisimilarity, branching bisimilarity, weak bisimilarity, and
  expansion coincide (and symmetrically for all three apartness notions).
- **Hennessy--Milner $\omega$-approximant collapse (`imageFiniteLTS_strongBisim_omegaIntersection`,
  `imageFiniteLTS_strongBisim_iff_forall_bounded`,
  `imageFiniteLTS_boundedAltWinningRegionS_eq_compl_iInter`)**: on image-finite transition systems,
  strong bisimilarity equals $\bigcap_{n \in \mathbb{N}} {\sim_n}$, bridged to bounded alternating
  game winning regions, together with a non-image-finite counterexample
  (`exists_not_imageFiniteLTS_omegaIntersection_strict`) proving strict inclusion without
  image-finiteness.
- **Strict spectrum separations
  (`vanGlabbeekThreeState_strictSep`, `exists_branchingBisim_not_strongBisim`,
  `exists_weakTraceEquiv_not_weakBisim`)**: explicit finite counterexamples establishing strict
  separation at every link of the spectrum.

## Main declarations

- `PaperLib.Logic.Bisimulation.SpectrumBridge.IsTauFree`, `IsTauFree.tauStar_iff`,
  `IsTauFree.strictWeakStep_eq`, `IsTauFree.weakStep_of_ne`, `IsTauFree.weakStep_tau_eq_id`.
- `PaperLib.Logic.Bisimulation.SpectrumBridge.BoundedStrongBisim`, `boundedStrongBisimRel`,
  `equivalence_boundedStrongBisim`, `BoundedStrongBisim.mono`.
- `PaperLib.Logic.Bisimulation.SpectrumBridge.isStrongBisim_implies_branchingStep_compat`,
  `strongBisim_implies_branching_and_expands`.
- `PaperLib.Logic.Bisimulation.SpectrumBridge.stutterClosure`,
  `isBranchingBisimulation_stutterClosure`, `isBranchingBisimulation_comp_union_swap`,
  `branchingBisim_trans`, `equivalence_branchingBisim`,
  `branching_stutteringLemma_tauStar_intermediate`.
- `PaperLib.Logic.Bisimulation.SpectrumBridge.branchingStep_implies_strictWeakStep_simul`,
  `spectrum_inclusion_chain`, `apartness_dual_inclusion_chain`.
- `PaperLib.Logic.Bisimulation.SpectrumBridge.tauFree_strongBranchingWeak_coincide_iff`,
  `tauFree_isStrong_iff_isBranching_iff_isWeak`, `tauFree_apart_coincide_iff`.
- `PaperLib.Logic.Bisimulation.SpectrumBridge.imageFiniteLTS_strongBisim_omegaIntersection`,
  `exists_not_imageFiniteLTS_omegaIntersection_strict`.
- `PaperLib.Logic.Bisimulation.SpectrumBridge.vanGlabbeekThreeStateLTS`,
  `vanGlabbeekThreeState_strictSep`, `exists_branchingBisim_not_strongBisim`,
  `exists_weakTraceEquiv_not_weakBisim`.
-/

public section

universe u v

namespace PaperLib.Logic.Bisimulation.SpectrumBridge

variable {X : Type u} {A : Type v}

/-! ### 1. Silent-action-free transition systems -/

/-- A labelled transition system `T : A → SetRel X X` is *silent-action-free* (`IsTauFree T τ`)
with respect to silent label `τ : A` when no pair of states is linked by a `τ`-transition. -/
def IsTauFree (T : A → SetRel X X) (τ : A) : Prop :=
  ∀ x y : X, (x, y) ∉ T τ

/-- Definitional expansion of `IsTauFree`. -/
lemma isTauFree_def (T : A → SetRel X X) (τ : A) :
    IsTauFree T τ = ∀ x y : X, (x, y) ∉ T τ := by rfl

/-- Unfolding characterization of `IsTauFree`. -/
@[grind =]
theorem isTauFree_iff {T : A → SetRel X X} {τ : A} :
    IsTauFree T τ ↔ ∀ x y : X, (x, y) ∉ T τ := Iff.rfl

/-- A labelled transition system is silent-action-free iff its `τ`-transition relation is empty. -/
theorem isTauFree_iff_eq_empty {T : A → SetRel X X} {τ : A} :
    IsTauFree T τ ↔ T τ = ∅ := by
  constructor
  · intro hfree
    ext ⟨x, y⟩
    simp [hfree x y]
  · intro hempty x y hmem
    rw [hempty] at hmem
    exact hmem

/-- On a silent-action-free transition system, `SetRel.tauStar T τ` collapses to equality. -/
theorem IsTauFree.tauStar_iff {T : A → SetRel X X} {τ : A} (hfree : IsTauFree T τ) {x y : X} :
    (x, y) ∈ SetRel.tauStar T τ ↔ x = y := by
  constructor
  · intro h
    rw [SetRel.mem_tauStar_iff] at h
    induction h with
    | refl => rfl
    | tail _ hstep _ => exact False.elim (hfree _ _ hstep)
  · rintro rfl
    exact SetRel.tauStar_refl T τ x

/-- On a silent-action-free transition system, `SetRel.optStep T τ τ` equals `SetRel.id`. -/
theorem IsTauFree.optStep_tau_eq_id {T : A → SetRel X X} {τ : A} (hfree : IsTauFree T τ) :
    SetRel.optStep T τ τ = SetRel.id := by
  ext ⟨x, y⟩
  simp [SetRel.mem_optStep_iff, hfree x y]

/-- On a silent-action-free transition system, every strict weak step equals the single-step
relation `T α`. -/
theorem IsTauFree.strictWeakStep_eq {T : A → SetRel X X} {τ : A} (hfree : IsTauFree T τ)
    (α : A) : SetRel.strictWeakStep T τ α = T α := by
  ext ⟨x, y⟩
  constructor
  · intro h
    rw [SetRel.mem_strictWeakStep_iff] at h
    obtain ⟨x₁, x₂, hx₁, hstep, hx₂⟩ := h
    rw [hfree.tauStar_iff] at hx₁ hx₂
    subst hx₁
    subst hx₂
    exact hstep
  · intro h
    exact SetRel.mem_strictWeakStep_of_step τ h

/-- On a silent-action-free transition system, every visible weak step (`α ≠ τ`) equals `T α`. -/
theorem IsTauFree.weakStep_of_ne {T : A → SetRel X X} {τ α : A} (hfree : IsTauFree T τ)
    (hne : α ≠ τ) : SetRel.weakStep T τ α = T α := by
  rw [← SetRel.strictWeakStep_eq_weakStep_of_ne T hne, hfree.strictWeakStep_eq α]

/-- On a silent-action-free transition system, the weak silent step relation equals `SetRel.id`. -/
theorem IsTauFree.weakStep_tau_eq_id {T : A → SetRel X X} {τ : A} (hfree : IsTauFree T τ) :
    SetRel.weakStep T τ τ = SetRel.id := by
  ext ⟨x, y⟩
  rw [SetRel.mem_weakStep_tau_iff, hfree.tauStar_iff, SetRel.mem_id]

/-- No state diverges in a silent-action-free transition system. -/
theorem IsTauFree.not_diverges {T : A → SetRel X X} {τ : A} (hfree : IsTauFree T τ) (x : X) :
    ¬ SetRel.Diverges T τ x := by
  rw [SetRel.diverges_iff]
  rintro ⟨f, _, hstep⟩
  exact hfree (f 0) (f 1) (hstep 0)

/-! ### 2. Finite-depth strong bisimulation approximants -/

/-- Milner's $n$-step strong bisimulation approximant $\sim_n$ (`BoundedStrongBisim T n x y`),
defined inductively on `n : ℕ`. -/
def BoundedStrongBisim (T : A → SetRel X X) : ℕ → X → X → Prop
  | 0, _, _ => True
  | n + 1, x, y =>
      (∀ (a : A) (x' : X), (x, x') ∈ T a →
        ∃ y' : X, (y, y') ∈ T a ∧ BoundedStrongBisim T n x' y') ∧
      (∀ (a : A) (y' : X), (y, y') ∈ T a →
        ∃ x' : X, (x, x') ∈ T a ∧ BoundedStrongBisim T n x' y')

/-- Definitional expansion of `BoundedStrongBisim`. -/
lemma boundedStrongBisim_def (T : A → SetRel X X) (n : ℕ) (x y : X) :
    BoundedStrongBisim T n x y =
      match n with
      | 0 => True
      | m + 1 =>
          (∀ (a : A) (x' : X), (x, x') ∈ T a →
            ∃ y' : X, (y, y') ∈ T a ∧ BoundedStrongBisim T m x' y') ∧
          (∀ (a : A) (y' : X), (y, y') ∈ T a →
            ∃ x' : X, (x, x') ∈ T a ∧ BoundedStrongBisim T m x' y') := by
  cases n <;> rfl

/-- Every pair of states is $0$-step strongly bisimilar. -/
@[simp, grind ←]
theorem boundedStrongBisim_zero (T : A → SetRel X X) (x y : X) :
    BoundedStrongBisim T 0 x y := trivial

/-- Unfolding characterization of `BoundedStrongBisim` at a successor depth. -/
@[grind =]
theorem boundedStrongBisim_succ {T : A → SetRel X X} {n : ℕ} {x y : X} :
    BoundedStrongBisim T (n + 1) x y ↔
      (∀ (a : A) (x' : X), (x, x') ∈ T a →
        ∃ y' : X, (y, y') ∈ T a ∧ BoundedStrongBisim T n x' y') ∧
      (∀ (a : A) (y' : X), (y, y') ∈ T a →
        ∃ x' : X, (x, x') ∈ T a ∧ BoundedStrongBisim T n x' y') := Iff.rfl

/-- The $n$-step strong bisimulation approximant packaged as a `SetRel X X`. -/
def boundedStrongBisimRel (T : A → SetRel X X) (n : ℕ) : SetRel X X :=
  {p : X × X | BoundedStrongBisim T n p.1 p.2}

/-- Definitional expansion of `boundedStrongBisimRel`. -/
lemma boundedStrongBisimRel_def (T : A → SetRel X X) (n : ℕ) :
    boundedStrongBisimRel T n = {p : X × X | BoundedStrongBisim T n p.1 p.2} := by rfl

/-- Membership characterization of `boundedStrongBisimRel`. -/
@[simp, grind =]
theorem mem_boundedStrongBisimRel_iff {T : A → SetRel X X} {n : ℕ} {x y : X} :
    (x, y) ∈ boundedStrongBisimRel T n ↔ BoundedStrongBisim T n x y := Iff.rfl

/-- At depth $0$, `boundedStrongBisimRel` is the universal relation. -/
@[simp, grind =]
theorem boundedStrongBisimRel_zero (T : A → SetRel X X) :
    boundedStrongBisimRel T 0 = Set.univ := by
  ext ⟨x, y⟩
  simp

/-- Reflexivity of $n$-step strong bisimilarity. -/
theorem BoundedStrongBisim.refl (T : A → SetRel X X) (n : ℕ) (x : X) :
    BoundedStrongBisim T n x x := by
  induction n generalizing x with
  | zero => exact trivial
  | succ n ih => exact ⟨fun a x' hx ↦ ⟨x', hx, ih x'⟩, fun a y' hy ↦ ⟨y', hy, ih y'⟩⟩

/-- Symmetry of $n$-step strong bisimilarity. -/
theorem BoundedStrongBisim.symm {T : A → SetRel X X} {n : ℕ} {x y : X}
    (h : BoundedStrongBisim T n x y) : BoundedStrongBisim T n y x := by
  induction n generalizing x y with
  | zero => exact trivial
  | succ n ih =>
    refine ⟨fun a y' hy ↦ ?_, fun a x' hx ↦ ?_⟩
    · obtain ⟨x', hx', h'⟩ := h.2 a y' hy
      exact ⟨x', hx', ih h'⟩
    · obtain ⟨y', hy', h'⟩ := h.1 a x' hx
      exact ⟨y', hy', ih h'⟩

/-- Transitivity of $n$-step strong bisimilarity. -/
theorem BoundedStrongBisim.trans {T : A → SetRel X X} {n : ℕ} {x y z : X}
    (hxy : BoundedStrongBisim T n x y) (hyz : BoundedStrongBisim T n y z) :
    BoundedStrongBisim T n x z := by
  induction n generalizing x y z with
  | zero => exact trivial
  | succ n ih =>
    refine ⟨fun a x' hx ↦ ?_, fun a z' hz ↦ ?_⟩
    · obtain ⟨y', hy', hxy'⟩ := hxy.1 a x' hx
      obtain ⟨z', hz', hyz'⟩ := hyz.1 a y' hy'
      exact ⟨z', hz', ih hxy' hyz'⟩
    · obtain ⟨y', hy', hyz'⟩ := hyz.2 a z' hz
      obtain ⟨x', hx', hxy'⟩ := hxy.2 a y' hy'
      exact ⟨x', hx', ih hxy' hyz'⟩

/-- Each $n$-step strong bisimulation approximant is an equivalence relation. -/
theorem equivalence_boundedStrongBisim (T : A → SetRel X X) (n : ℕ) :
    Equivalence (BoundedStrongBisim T n) :=
  ⟨BoundedStrongBisim.refl T n, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Step-down monotonicity from depth $n + 1$ to depth $n$. -/
theorem BoundedStrongBisim.of_succ {T : A → SetRel X X} {n : ℕ} {x y : X}
    (h : BoundedStrongBisim T (n + 1) x y) : BoundedStrongBisim T n x y := by
  induction n generalizing x y with
  | zero => exact trivial
  | succ n ih =>
    refine ⟨fun a x' hx ↦ ?_, fun a y' hy ↦ ?_⟩
    · obtain ⟨y', hy', h'⟩ := h.1 a x' hx
      exact ⟨y', hy', ih h'⟩
    · obtain ⟨x', hx', h'⟩ := h.2 a y' hy
      exact ⟨x', hx', ih h'⟩

/-- Antitonicity of `BoundedStrongBisim` in the depth index: if $m \le n$ and $x \sim_n y$, then
$x \sim_m y$. -/
theorem BoundedStrongBisim.mono {T : A → SetRel X X} {m n : ℕ} (hmn : m ≤ n) {x y : X}
    (h : BoundedStrongBisim T n x y) : BoundedStrongBisim T m x y := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- The family `n ↦ boundedStrongBisimRel T n` is antitone on `ℕ`. -/
theorem boundedStrongBisimRel_antitone (T : A → SetRel X X) :
    Antitone (boundedStrongBisimRel T) :=
  fun _ _ hmn ⟨_, _⟩ h ↦ h.mono hmn

/-! ### 3. Strong-to-branching step compatibility and expansion corollaries -/

/-- Every strong bisimulation is a branching bisimulation and directly simulates both silent
$\tau^*$-paths and optional steps `SetRel.optStep T τ α`. -/
theorem isStrongBisim_implies_branchingStep_compat {T : A → SetRel X X} (τ : A) {R : SetRel X X}
    (hR : SetRel.IsStrongBisimulation T R) :
    SetRel.IsBranchingBisimulation T τ R ∧
      (∀ ⦃x y x' : X⦄, (x, y) ∈ R → (x, x') ∈ SetRel.tauStar T τ →
        ∃ y' : X, (y, y') ∈ SetRel.tauStar T τ ∧ (x', y') ∈ R) ∧
      (∀ ⦃x y x' : X⦄ ⦃α : A⦄, (x, y) ∈ R → (x, x') ∈ SetRel.optStep T τ α →
        ∃ y' : X, (y, y') ∈ SetRel.optStep T τ α ∧ (x', y') ∈ R) := by
  refine ⟨hR.isBranchingBisimulation τ, ?_, ?_⟩
  · intro x y x' hxy hstar
    rw [SetRel.mem_tauStar_iff] at hstar
    induction hstar with
    | refl => exact ⟨y, SetRel.tauStar_refl T τ y, hxy⟩
    | tail _ hstep ih =>
      obtain ⟨y₁, hyy₁, hmem₁⟩ := ih
      obtain ⟨y₂, hy₁y₂, hmem₂⟩ := hR.step hmem₁ hstep
      exact ⟨y₂, SetRel.tauStar_tail hyy₁ hy₁y₂, hmem₂⟩
  · intro x y x' α hxy hopt
    rw [SetRel.mem_optStep_iff] at hopt
    rcases hopt with hstep | ⟨hα, rfl⟩
    · obtain ⟨y', hy', hmem⟩ := hR.step hxy hstep
      exact ⟨y', SetRel.mem_optStep_of_step τ hy', hmem⟩
    · rw [hα]
      exact ⟨y, SetRel.mem_optStep_tau_refl T τ y, hxy⟩

/-- Every strong bisimulation is simultaneously a branching bisimulation, an expansion relation,
and a weak bisimulation. -/
theorem isStrongBisim_implies_branching_and_expansion {T : A → SetRel X X} (τ : A)
    {R : SetRel X X} (hR : SetRel.IsStrongBisimulation T R) :
    SetRel.IsBranchingBisimulation T τ R ∧
      SetRel.IsExpansion T τ R ∧
      SetRel.IsWeakBisimulation T τ R := by
  have hbr := hR.isBranchingBisimulation τ
  exact ⟨hbr, hR.isExpansion τ, hbr.isWeakBisimulation⟩

/-- Strong bisimilarity implies branching bisimilarity, expansion, weak bisimilarity, and weak
trace equivalence. -/
theorem strongBisim_implies_branching_and_expands {T : A → SetRel X X} (τ : A) {x y : X}
    (h : SetRel.StrongBisim T x y) :
    SetRel.BranchingBisim T τ x y ∧
      SetRel.Expands T τ x y ∧
      SetRel.WeakBisim T τ x y ∧
      SetRel.WeakTraceEquiv T τ x y := by
  have hbr := h.branchingBisim τ
  have hexp := h.expands τ
  have hwk := hbr.weakBisim
  exact ⟨hbr, hexp, hwk, hwk.weakTraceEquiv⟩

/-! ### 4. Stuttering closure, branching bisimilarity transitivity, and stuttering lemma -/

/-- The symmetrized stuttering closure of a relation `R` along silent $\tau^*$-paths: `(x, y)`
belongs to `stutterClosure T τ R` when either `x` lies on a $\tau^*$-path between two states
`R`-related to `y`, or `y` lies on a $\tau^*$-path between two states `R`-related to `x`. -/
def stutterClosure (T : A → SetRel X X) (τ : A) (R : SetRel X X) : SetRel X X :=
  {p : X × X |
    (∃ x₀ x₁ : X, (x₀, p.1) ∈ SetRel.tauStar T τ ∧ (p.1, x₁) ∈ SetRel.tauStar T τ ∧
      (x₀, p.2) ∈ R ∧ (x₁, p.2) ∈ R) ∨
    (∃ y₀ y₁ : X, (y₀, p.2) ∈ SetRel.tauStar T τ ∧ (p.2, y₁) ∈ SetRel.tauStar T τ ∧
      (p.1, y₀) ∈ R ∧ (p.1, y₁) ∈ R)}

/-- Definitional expansion of `stutterClosure`. -/
lemma stutterClosure_def (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    stutterClosure T τ R =
      {p : X × X |
        (∃ x₀ x₁ : X, (x₀, p.1) ∈ SetRel.tauStar T τ ∧ (p.1, x₁) ∈ SetRel.tauStar T τ ∧
          (x₀, p.2) ∈ R ∧ (x₁, p.2) ∈ R) ∨
        (∃ y₀ y₁ : X, (y₀, p.2) ∈ SetRel.tauStar T τ ∧ (p.2, y₁) ∈ SetRel.tauStar T τ ∧
          (p.1, y₀) ∈ R ∧ (p.1, y₁) ∈ R)} := by rfl

/-- Membership characterization of `stutterClosure`. -/
@[grind =]
theorem mem_stutterClosure_iff {T : A → SetRel X X} {τ : A} {R : SetRel X X} {x y : X} :
    (x, y) ∈ stutterClosure T τ R ↔
      (∃ x₀ x₁ : X, (x₀, x) ∈ SetRel.tauStar T τ ∧ (x, x₁) ∈ SetRel.tauStar T τ ∧
        (x₀, y) ∈ R ∧ (x₁, y) ∈ R) ∨
      (∃ y₀ y₁ : X, (y₀, y) ∈ SetRel.tauStar T τ ∧ (y, y₁) ∈ SetRel.tauStar T τ ∧
        (x, y₀) ∈ R ∧ (x, y₁) ∈ R) := Iff.rfl

/-- Every relation is contained in its stuttering closure. -/
theorem subset_stutterClosure (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    R ⊆ stutterClosure T τ R := by
  intro ⟨x, y⟩ hxy
  exact Or.inl ⟨x, x, SetRel.tauStar_refl T τ x, SetRel.tauStar_refl T τ x, hxy, hxy⟩

private lemma optStep_tau_imp_tauStar {T : A → SetRel X X} {τ : A} {x y : X}
    (h : (x, y) ∈ SetRel.optStep T τ τ) : (x, y) ∈ SetRel.tauStar T τ := by
  rw [SetRel.mem_optStep_iff] at h
  rcases h with hstep | ⟨_, rfl⟩
  · exact SetRel.tauStar_single hstep
  · exact SetRel.tauStar_refl T τ x

/-- Any branching bisimulation simulates multi-step silent $\tau^*$-paths. -/
theorem isBranchingBisimulation_tauStar_simul {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : SetRel.IsBranchingBisimulation T τ R) {x y x' : X}
    (hxy : (x, y) ∈ R) (hx : (x, x') ∈ SetRel.tauStar T τ) :
    ∃ y' : X, (y, y') ∈ SetRel.tauStar T τ ∧ (x', y') ∈ R := by
  rw [SetRel.mem_tauStar_iff] at hx
  induction hx with
  | refl => exact ⟨y, SetRel.tauStar_refl T τ y, hxy⟩
  | tail _ hstep ih =>
    obtain ⟨y₁, hyy₁, hmem₁⟩ := ih
    obtain ⟨y₂, y₃, hy₁y₂, hy₂y₃, _, hmem₃⟩ := hR.step hmem₁ hstep
    exact ⟨y₃,
      SetRel.tauStar_trans hyy₁ (SetRel.tauStar_trans hy₁y₂ (optStep_tau_imp_tauStar hy₂y₃)),
      hmem₃⟩

/-- The symmetrized stuttering closure of any branching bisimulation is again a branching
bisimulation. -/
theorem isBranchingBisimulation_stutterClosure {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : SetRel.IsBranchingBisimulation T τ R) :
    SetRel.IsBranchingBisimulation T τ (stutterClosure T τ R) := by
  refine ⟨⟨fun x y h ↦ ?_⟩, ?_⟩
  · rcases h with ⟨x₀, x₁, hx₀, hx₁, h₀, h₁⟩ | ⟨y₀, y₁, hy₀, hy₁, h₀, h₁⟩
    · exact Or.inr ⟨x₀, x₁, hx₀, hx₁, hR.symm h₀, hR.symm h₁⟩
    · exact Or.inl ⟨y₀, y₁, hy₀, hy₁, hR.symm h₀, hR.symm h₁⟩
  · intro x y hxy α x' hx
    rcases hxy with ⟨x₀, x₁, hx₀x, _, hx₀y, _⟩ | ⟨y₀, y₁, _, hyy₁, _, hxy₁⟩
    · obtain ⟨y₁, hyy₁, hxy₁⟩ := isBranchingBisimulation_tauStar_simul hR hx₀y hx₀x
      obtain ⟨y', y'', hy₁y', hy'y'', hxy', hx'y''⟩ := hR.step hxy₁ hx
      exact ⟨y', y'', SetRel.tauStar_trans hyy₁ hy₁y', hy'y'',
        subset_stutterClosure T τ R hxy', subset_stutterClosure T τ R hx'y''⟩
    · obtain ⟨y', y'', hy₁y', hy'y'', hxy', hx'y''⟩ := hR.step hxy₁ hx
      exact ⟨y', y'', SetRel.tauStar_trans hyy₁ hy₁y', hy'y'',
        subset_stutterClosure T τ R hxy', subset_stutterClosure T τ R hx'y''⟩

private lemma branchingBisim_comp_step {T : A → SetRel X X} {τ : A} {R₁ R₂ : SetRel X X}
    (h₁ : SetRel.IsBranchingBisimulation T τ R₁) (h₂ : SetRel.IsBranchingBisimulation T τ R₂)
    {x y z x' : X} {α : A} (hxy : (x, y) ∈ R₁) (hyz : (y, z) ∈ R₂) (hx : (x, x') ∈ T α) :
    ∃ z' z'' : X, (z, z') ∈ SetRel.tauStar T τ ∧ (z', z'') ∈ SetRel.optStep T τ α ∧
      (x, z') ∈ R₁.comp R₂ ∧ (x', z'') ∈ R₁.comp R₂ := by
  obtain ⟨y₁, y₂, hyy₁, hy₁y₂, hxy₁, hx'y₂⟩ := h₁.step hxy hx
  obtain ⟨z₁, hzz₁, hy₁z₁⟩ := isBranchingBisimulation_tauStar_simul h₂ hyz hyy₁
  rw [SetRel.mem_optStep_iff] at hy₁y₂
  rcases hy₁y₂ with hy₁y₂ | ⟨hα, rfl⟩
  · obtain ⟨z', z'', hz₁z', hz'z'', hy₁z', hy₂z''⟩ := h₂.step hy₁z₁ hy₁y₂
    exact ⟨z', z'', SetRel.tauStar_trans hzz₁ hz₁z', hz'z'', ⟨y₁, hxy₁, hy₁z'⟩, ⟨y₂, hx'y₂, hy₂z''⟩⟩
  · rw [hα]
    exact ⟨z₁, z₁, hzz₁, SetRel.mem_optStep_tau_refl T τ z₁, ⟨y₁, hxy₁, hy₁z₁⟩, ⟨y₁, hx'y₂, hy₁z₁⟩⟩

/-- Symmetrized relational composition of two branching bisimulations is a branching
bisimulation. -/
theorem isBranchingBisimulation_comp_union_swap {T : A → SetRel X X} {τ : A} {R₁ R₂ : SetRel X X}
    (h₁ : SetRel.IsBranchingBisimulation T τ R₁) (h₂ : SetRel.IsBranchingBisimulation T τ R₂) :
    SetRel.IsBranchingBisimulation T τ ((R₁.comp R₂) ∪ (R₂.comp R₁)) := by
  refine ⟨⟨fun x z h ↦ ?_⟩, ?_⟩
  · rcases h with ⟨y, hxy, hyz⟩ | ⟨y, hxy, hyz⟩
    · exact Or.inr ⟨y, h₂.symm hyz, h₁.symm hxy⟩
    · exact Or.inl ⟨y, h₁.symm hyz, h₂.symm hxy⟩
  · intro x z hxz α x' hx
    rcases hxz with ⟨y, hxy, hyz⟩ | ⟨y, hxy, hyz⟩
    · obtain ⟨z', z'', hzz', hz'z'', hxz', hx'z''⟩ := branchingBisim_comp_step h₁ h₂ hxy hyz hx
      exact ⟨z', z'', hzz', hz'z'', Or.inl hxz', Or.inl hx'z''⟩
    · obtain ⟨z', z'', hzz', hz'z'', hxz', hx'z''⟩ := branchingBisim_comp_step h₂ h₁ hxy hyz hx
      exact ⟨z', z'', hzz', hz'z'', Or.inr hxz', Or.inr hx'z''⟩

/-- Branching bisimilarity is transitive. -/
theorem branchingBisim_trans {T : A → SetRel X X} {τ : A} {x y z : X}
    (hxy : SetRel.BranchingBisim T τ x y) (hyz : SetRel.BranchingBisim T τ y z) :
    SetRel.BranchingBisim T τ x z := by
  rw [SetRel.branchingBisim_iff] at hxy hyz ⊢
  obtain ⟨R₁, hR₁, hx⟩ := hxy
  obtain ⟨R₂, hR₂, hz⟩ := hyz
  exact ⟨(R₁.comp R₂) ∪ (R₂.comp R₁), isBranchingBisimulation_comp_union_swap hR₁ hR₂,
    Or.inl ⟨y, hx, hz⟩⟩

/-- Branching bisimilarity is an equivalence relation on any labelled transition system. -/
theorem equivalence_branchingBisim (T : A → SetRel X X) (τ : A) :
    Equivalence (SetRel.BranchingBisim T τ) :=
  ⟨SetRel.BranchingBisim.refl T τ, fun h ↦ h.symm, fun h₁ h₂ ↦ branchingBisim_trans h₁ h₂⟩

/-- Van Glabbeek--Weijland stuttering lemma on intermediate silent states: if $x \to_\tau^* z
\to_\tau^* x'$ and both $x$ and $x'$ are branching bisimilar to $y$, then $z$ is branching
bisimilar to $y$, $x$, and $x'$. -/
theorem branching_stutteringLemma_tauStar_intermediate {T : A → SetRel X X} {τ : A} {x z x' y : X}
    (hxz : (x, z) ∈ SetRel.tauStar T τ) (hzx' : (z, x') ∈ SetRel.tauStar T τ)
    (hxy : SetRel.BranchingBisim T τ x y) (hx'y : SetRel.BranchingBisim T τ x' y) :
    SetRel.BranchingBisim T τ z y ∧
      SetRel.BranchingBisim T τ x z ∧
      SetRel.BranchingBisim T τ z x' := by
  have hzy : SetRel.BranchingBisim T τ z y := by
    have hcl : SetRel.IsBranchingBisimulation T τ
        (stutterClosure T τ (SetRel.branchingBisimRel T τ)) :=
      isBranchingBisimulation_stutterClosure (SetRel.isBranchingBisimulation_branchingBisimRel T τ)
    have hmem : (z, y) ∈ stutterClosure T τ (SetRel.branchingBisimRel T τ) :=
      Or.inl ⟨x, x', hxz, hzx', hxy, hx'y⟩
    exact hcl.subset_branchingBisimRel hmem
  exact ⟨hzy, branchingBisim_trans hxy hzy.symm, branchingBisim_trans hzy hx'y.symm⟩

/-! ### 5. Branching-to-weak simulation and spectrum inclusion chains -/

/-- Every branching bisimulation simulates strict weak steps `SetRel.strictWeakStep T τ α` by weak
steps `SetRel.weakStep T τ α`, preserving strictness whenever `α ≠ τ`. -/
theorem branchingStep_implies_strictWeakStep_simul {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : SetRel.IsBranchingBisimulation T τ R) {x y x' : X} {α : A}
    (hxy : (x, y) ∈ R) (hx : (x, x') ∈ SetRel.strictWeakStep T τ α) :
    ∃ y' : X, (y, y') ∈ SetRel.weakStep T τ α ∧
      (α ≠ τ → (y, y') ∈ SetRel.strictWeakStep T τ α) ∧
      (x', y') ∈ R := by
  rw [SetRel.mem_strictWeakStep_iff] at hx
  obtain ⟨x₁, x₂, hxx₁, hx₁x₂, hx₂x'⟩ := hx
  obtain ⟨y₁, hyy₁, hx₁y₁⟩ := isBranchingBisimulation_tauStar_simul hR hxy hxx₁
  obtain ⟨y₂, y₃, hy₁y₂, hy₂y₃, _, hx₂y₃⟩ := hR.step hx₁y₁ hx₁x₂
  obtain ⟨y', hy₃y', hx'y'⟩ := isBranchingBisimulation_tauStar_simul hR hx₂y₃ hx₂x'
  have hwk : (y, y') ∈ SetRel.weakStep T τ α := by
    rw [SetRel.mem_weakStep_iff]
    exact ⟨y₂, y₃, SetRel.tauStar_trans hyy₁ hy₁y₂, hy₂y₃, hy₃y'⟩
  refine ⟨y', hwk, fun hne ↦ ?_, hx'y'⟩
  rwa [SetRel.strictWeakStep_eq_weakStep_of_ne T hne]

/-- Single-step companion to `branchingStep_implies_strictWeakStep_simul`: every single transition
`T α` is matched by a weak step (and a strict weak step when `α ≠ τ`). -/
theorem branchingStep_implies_weakStep_simul {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : SetRel.IsBranchingBisimulation T τ R) {x y x' : X} {α : A}
    (hxy : (x, y) ∈ R) (hx : (x, x') ∈ T α) :
    ∃ y' : X, (y, y') ∈ SetRel.weakStep T τ α ∧
      (α ≠ τ → (y, y') ∈ SetRel.strictWeakStep T τ α) ∧
      (x', y') ∈ R :=
  branchingStep_implies_strictWeakStep_simul hR hxy (SetRel.mem_strictWeakStep_of_step τ hx)

/-- Full inclusion chain across the bisimulation/expansion/trace spectrum:
strong bisimilarity implies branching bisimilarity and expansion, both imply weak bisimilarity,
and weak bisimilarity implies weak trace equivalence. -/
theorem spectrum_inclusion_chain {T : A → SetRel X X} (τ : A) (x y : X) :
    (SetRel.StrongBisim T x y → SetRel.BranchingBisim T τ x y) ∧
      (SetRel.BranchingBisim T τ x y → SetRel.WeakBisim T τ x y) ∧
      (SetRel.WeakBisim T τ x y → SetRel.WeakTraceEquiv T τ x y) ∧
      (SetRel.StrongBisim T x y → SetRel.Expands T τ x y) ∧
      (SetRel.Expands T τ x y → SetRel.WeakBisim T τ x y) :=
  ⟨fun h ↦ h.branchingBisim τ, fun h ↦ h.weakBisim, fun h ↦ h.weakTraceEquiv,
    fun h ↦ h.expands τ, fun h ↦ h.weakBisim⟩

/-- Dual apartness inclusion chain: weak apartness implies branching apartness, which implies
strong apartness. -/
theorem apartness_dual_inclusion_chain {T : A → SetRel X X} (τ : A) (x y : X) :
    (SetRel.WeakApart T τ x y → SetRel.BranchingApart T τ x y) ∧
      (SetRel.BranchingApart T τ x y → SetRel.Apart T x y) ∧
      (SetRel.WeakApart T τ x y → SetRel.Apart T x y) :=
  ⟨fun h ↦ h.branchingApart, fun h ↦ h.apart, fun h ↦ h.branchingApart.apart⟩

/-! ### 6. Complete coincidence on silent-action-free transition systems -/

/-- On a silent-action-free transition system, strong, branching, and weak bisimulation relations
coincide identically. -/
theorem tauFree_isStrong_iff_isBranching_iff_isWeak {T : A → SetRel X X} {τ : A}
    (hfree : IsTauFree T τ) (R : SetRel X X) :
    (SetRel.IsStrongBisimulation T R ↔ SetRel.IsBranchingBisimulation T τ R) ∧
      (SetRel.IsBranchingBisimulation T τ R ↔ SetRel.IsWeakBisimulation T τ R) := by
  have hwk_str : SetRel.IsWeakBisimulation T τ R → SetRel.IsStrongBisimulation T R := by
    intro hR
    refine ⟨hR.isSymm, fun x y hxy α x' hx ↦ ?_⟩
    have hne : α ≠ τ := by
      rintro rfl
      exact hfree x x' hx
    obtain ⟨y', hy', hmem⟩ := hR.step hxy hx
    rw [hfree.weakStep_of_ne hne] at hy'
    exact ⟨y', hy', hmem⟩
  refine ⟨⟨fun h ↦ h.isBranchingBisimulation τ, fun h ↦ hwk_str h.isWeakBisimulation⟩,
    ⟨fun h ↦ h.isWeakBisimulation, fun h ↦ (hwk_str h).isBranchingBisimulation τ⟩⟩

/-- On a silent-action-free transition system, strong bisimilarity, branching bisimilarity, weak
bisimilarity, and expansion all coincide. -/
theorem tauFree_strongBranchingWeak_coincide_iff {T : A → SetRel X X} {τ : A}
    (hfree : IsTauFree T τ) (x y : X) :
    (SetRel.StrongBisim T x y ↔ SetRel.BranchingBisim T τ x y) ∧
      (SetRel.BranchingBisim T τ x y ↔ SetRel.WeakBisim T τ x y) ∧
      (SetRel.StrongBisim T x y ↔ SetRel.Expands T τ x y) := by
  have hwk_str : SetRel.WeakBisim T τ x y → SetRel.StrongBisim T x y := by
    rw [SetRel.weakBisim_iff, SetRel.strongBisim_iff]
    rintro ⟨R, hR, hxy⟩
    exact ⟨R, (tauFree_isStrong_iff_isBranching_iff_isWeak hfree R).1.mpr
      ((tauFree_isStrong_iff_isBranching_iff_isWeak hfree R).2.mpr hR), hxy⟩
  refine ⟨⟨fun h ↦ h.branchingBisim τ, fun h ↦ hwk_str h.weakBisim⟩,
    ⟨fun h ↦ h.weakBisim, fun h ↦ (hwk_str h).branchingBisim τ⟩,
    ⟨fun h ↦ h.expands τ, fun h ↦ hwk_str h.weakBisim⟩⟩

/-- On a silent-action-free transition system, strong, branching, and weak apartness coincide. -/
theorem tauFree_apart_coincide_iff {T : A → SetRel X X} {τ : A}
    (hfree : IsTauFree T τ) (x y : X) :
    (SetRel.Apart T x y ↔ SetRel.BranchingApart T τ x y) ∧
      (SetRel.BranchingApart T τ x y ↔ SetRel.WeakApart T τ x y) := by
  have hcoinc := tauFree_strongBranchingWeak_coincide_iff hfree x y
  rw [SetRel.apart_iff_not_strongBisim, SetRel.branchingApart_iff_not_branchingBisim,
    SetRel.weakApart_iff_not_weakBisim]
  exact ⟨not_congr hcoinc.1, not_congr hcoinc.2.1⟩

/-! ### 7. Hennessy--Milner $\omega$-approximant collapse on image-finite LTSs -/

private lemma strongBisim_bounded {T : A → SetRel X X} {n : ℕ} {x y : X}
    (h : SetRel.StrongBisim T x y) : BoundedStrongBisim T n x y := by
  induction n generalizing x y with
  | zero => exact trivial
  | succ n ih =>
    refine ⟨fun a x' hx ↦ ?_, fun a y' hy ↦ ?_⟩
    · obtain ⟨y', hy', h'⟩ := h.step hx
      exact ⟨y', hy', ih h'⟩
    · obtain ⟨x', hx', h'⟩ := h.symm.step hy
      exact ⟨x', hx', ih h'.symm⟩

/-- On any labelled transition system, strong bisimilarity is contained in the $\omega$-intersection
of all finite-depth strong bisimulation approximants. -/
theorem strongBisim_subset_iInter_boundedStrongBisimRel (T : A → SetRel X X) :
    SetRel.strongBisimRel T ⊆ ⋂ n : ℕ, boundedStrongBisimRel T n := by
  intro ⟨x, y⟩ hxy
  rw [Set.mem_iInter]
  intro n
  exact strongBisim_bounded hxy

private lemma exists_nat_upperBound_of_finite {s : Set X} (hs : s.Finite) (f : X → ℕ) :
    ∃ N : ℕ, ∀ u ∈ s, f u ≤ N := by
  refine Set.Finite.induction_on s hs (motive := fun t _ ↦ ∃ N : ℕ, ∀ u ∈ t, f u ≤ N)
    ⟨0, fun _ h ↦ False.elim h⟩ ?_
  rintro a t _ _ ⟨N, hN⟩
  refine ⟨max (f a) N, fun u hu ↦ ?_⟩
  rcases hu with rfl | hu
  · exact le_max_left _ _
  · exact le_trans (hN u hu) (le_max_right _ _)

/-- Hennessy--Milner $\omega$-approximant collapse: on every image-finite labelled transition
system, strong bisimilarity equals the intersection $\bigcap_{n \in \mathbb{N}} {\sim_n}$. -/
theorem imageFiniteLTS_strongBisim_omegaIntersection {T : A → SetRel X X}
    (hfin : SetRel.IsImageFiniteLTS T) :
    SetRel.strongBisimRel T = ⋂ n : ℕ, boundedStrongBisimRel T n := by
  refine Set.Subset.antisymm (strongBisim_subset_iInter_boundedStrongBisimRel T) ?_
  set R : SetRel X X := ⋂ n : ℕ, boundedStrongBisimRel T n
  have hR : SetRel.IsStrongBisimulation T R := by
    refine ⟨⟨fun x y hxy ↦ ?_⟩, fun x y hxy a x' hx ↦ ?_⟩
    · rw [Set.mem_iInter] at hxy ⊢
      exact fun n ↦ (hxy n).symm
    · classical
      by_contra hno
      push Not at hno
      have hbad : ∀ y' ∈ (T a).succ y, ∃ n : ℕ, ¬ BoundedStrongBisim T n x' y' := by
        intro y' hy'
        have hnot : (x', y') ∉ R := hno y' hy'
        rw [Set.mem_iInter] at hnot
        push Not at hnot
        exact hnot
      have hfinS : ((T a).succ y).Finite := (SetRel.isImageFiniteLTS_iff.mp hfin) a y
      choose f hf using fun y' : {u : X // u ∈ (T a).succ y} ↦ hbad y'.1 y'.2
      let g : X → ℕ := fun u ↦ if hu : u ∈ (T a).succ y then f ⟨u, hu⟩ else 0
      obtain ⟨N, hN⟩ := exists_nat_upperBound_of_finite hfinS g
      have hN1 : BoundedStrongBisim T (N + 1) x y := (Set.mem_iInter.mp hxy) (N + 1)
      obtain ⟨y', hy', hsim⟩ := hN1.1 a x' hx
      have hy'S : y' ∈ (T a).succ y := hy'
      have hle : f ⟨y', hy'S⟩ ≤ N := by
        have hle' := hN y' hy'S
        simp only [g, hy'S, ↓reduceDIte] at hle'
        exact hle'
      exact hf ⟨y', hy'S⟩ (hsim.mono hle)
  exact hR.subset_strongBisimRel

/-- Pointwise form of `imageFiniteLTS_strongBisim_omegaIntersection`. -/
theorem imageFiniteLTS_strongBisim_iff_forall_bounded {T : A → SetRel X X}
    (hfin : SetRel.IsImageFiniteLTS T) (x y : X) :
    SetRel.StrongBisim T x y ↔ ∀ n : ℕ, BoundedStrongBisim T n x y := by
  have hmem : (x, y) ∈ SetRel.strongBisimRel T ↔ (x, y) ∈ ⋂ n : ℕ, boundedStrongBisimRel T n := by
    rw [imageFiniteLTS_strongBisim_omegaIntersection hfin]
  simpa [Set.mem_iInter] using hmem

/-- Game-theoretic bridge for image-finite systems: the union of Spoiler's $n$-bounded alternating
winning regions is the exact complement of the $\omega$-intersection of bounded strong
bisimulations. -/
theorem imageFiniteLTS_boundedAltWinningRegionS_eq_compl_iInter {T : A → SetRel X X}
    (hfin : SetRel.IsImageFiniteLTS T) :
    (⋃ n : ℕ, ReachabilityGame.boundedAltWinningRegionS
        (SetRel.strongSpoilerStep T) (SetRel.strongDuplicatorStep T) n) =
      (⋂ n : ℕ, boundedStrongBisimRel T n)ᶜ := by
  rw [← SetRel.strongWinningRegionS_eq_iUnion_bounded hfin,
    SetRel.strongWinningRegionS_eq_apartRel,
    SetRel.apartRel_eq_compl_strongBisimRel,
    imageFiniteLTS_strongBisim_omegaIntersection hfin]

/-- Sharpness witness for image-finiteness: on a non-image-finite LTS (comparing an infinite
branching sum of finite chains with the same sum plus an infinite loop), there exist states
related by every finite-depth approximant `BoundedStrongBisim T n` yet not strongly bisimilar. -/
theorem exists_not_imageFiniteLTS_omegaIntersection_strict :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (T : A → SetRel X X) (x y : X),
      ¬ SetRel.IsImageFiniteLTS T ∧
        (x, y) ∈ (⋂ n : ℕ, boundedStrongBisimRel T n) ∧
        (x, y) ∉ SetRel.strongBisimRel T := by
  let X := Bool ⊕ Option ℕ
  let T : Unit → SetRel X X := fun _ ↦
    {p : X × X |
      (p.1 = Sum.inl false ∧ ∃ k : ℕ, p.2 = Sum.inr (some k)) ∨
      (p.1 = Sum.inl true ∧ (p.2 = Sum.inr none ∨ ∃ k : ℕ, p.2 = Sum.inr (some k))) ∨
      (p.1 = Sum.inr none ∧ p.2 = Sum.inr none) ∨
      (∃ k : ℕ, p.1 = Sum.inr (some (k + 1)) ∧ p.2 = Sum.inr (some k))}
  have hNontriv : Nontrivial X := ⟨⟨Sum.inl false, Sum.inl true, by intro h; cases h⟩⟩
  have hnotfin : ¬ SetRel.IsImageFiniteLTS T := by
    intro hfin
    have hS : ((T ()).succ (Sum.inl false)).Finite :=
      (SetRel.isImageFiniteLTS_iff.mp hfin) () (Sum.inl false)
    have hinf : ((T ()).succ (Sum.inl false)).Infinite :=
      Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ ↦ (Sum.inr (some k) : X))
        (fun a b hab ↦ by injection hab with h; injection h)
        (fun k ↦ Or.inl ⟨rfl, k, rfl⟩)
    exact hinf hS
  have hloop_chain : ∀ n k : ℕ, n ≤ k →
      BoundedStrongBisim T n (Sum.inr none) (Sum.inr (some k)) := by
    intro n
    induction n with
    | zero => intro _ _; exact trivial
    | succ n ih =>
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hnm : n ≤ m := by omega
      refine ⟨fun _ x' hx ↦ ?_, fun _ y' hy ↦ ?_⟩
      · rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨j, h1, _⟩
        · cases h1
        · cases h1
        · subst h2
          exact ⟨Sum.inr (some m), Or.inr (Or.inr (Or.inr ⟨m, rfl, rfl⟩)), ih m hnm⟩
        · cases h1
      · rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, h1, h2⟩
        · cases h1
        · cases h1
        · cases h1
        · injection h1 with h1'
          injection h1' with h1''
          have hj : m = j := Nat.succ.inj h1''
          subst hj
          subst h2
          exact ⟨Sum.inr none, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ih m hnm⟩
  have hmem_inter : (Sum.inl false, Sum.inl true) ∈ ⋂ n : ℕ, boundedStrongBisimRel T n := by
    rw [Set.mem_iInter]
    intro n
    cases n with
    | zero => exact trivial
    | succ n =>
      refine ⟨fun _ x' hx ↦ ?_, fun _ y' hy ↦ ?_⟩
      · rcases hx with ⟨_, k, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
        · exact ⟨Sum.inr (some k), Or.inr (Or.inl ⟨rfl, Or.inr ⟨k, rfl⟩⟩),
            BoundedStrongBisim.refl T n _⟩
        · cases h1
        · cases h1
        · cases h1
      · rcases hy with ⟨h1, _⟩ | ⟨_, rfl | ⟨k, rfl⟩⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
        · cases h1
        · exact ⟨Sum.inr (some n), Or.inl ⟨rfl, n, rfl⟩, (hloop_chain n n le_rfl).symm⟩
        · exact ⟨Sum.inr (some k), Or.inl ⟨rfl, k, rfl⟩, BoundedStrongBisim.refl T n _⟩
        · cases h1
        · cases h1
  have hloop_not_bisim : ∀ k : ℕ, ¬ SetRel.StrongBisim T (Sum.inr none) (Sum.inr (some k)) := by
    intro k
    induction k with
    | zero =>
      intro h
      obtain ⟨y', hy', _⟩ := h.step (a := ()) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      rcases hy' with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, h1, _⟩
      · cases h1
      · cases h1
      · cases h1
      · cases h1
    | succ k ih =>
      intro h
      obtain ⟨y', hy', h'⟩ := h.step (a := ()) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      rcases hy' with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, h1, h2⟩
      · cases h1
      · cases h1
      · cases h1
      · injection h1 with h1'
        injection h1' with h1''
        have hj : k = j := Nat.succ.inj h1''
        subst hj
        subst h2
        exact ih h'
  have hnot_bisim : (Sum.inl false, Sum.inl true) ∉ SetRel.strongBisimRel T := by
    intro h
    obtain ⟨x', hx', h'⟩ := h.symm.step (a := ()) (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    rcases hx' with ⟨_, k, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
    · exact hloop_not_bisim k h'
    · cases h1
    · cases h1
    · cases h1
  exact ⟨X, hNontriv, Unit, T, Sum.inl false, Sum.inl true, hnotfin, hmem_inter, hnot_bisim⟩

/-! ### 8. Strict spectrum separations -/

/-- Explicit three-state van Glabbeek labelled transition system on `Fin 3` with actions
`Option Bool` (`none` = silent $\tau$, `some false` = $a$, `some true` = $b$) and transitions
$0 \xrightarrow{\tau} 2$, $0 \xrightarrow{a} 0$, $0 \xrightarrow{b} 0$,
$1 \xrightarrow{\tau} 2$, $1 \xrightarrow{b} 0$, and $2 \xrightarrow{a} 0$. -/
def vanGlabbeekThreeStateLTS : Option Bool → SetRel (Fin 3) (Fin 3)
  | none => {(0, 2), (1, 2)}
  | some false => {(0, 0), (2, 0)}
  | some true => {(0, 0), (1, 0)}

/-- Definitional expansion of `vanGlabbeekThreeStateLTS`. -/
lemma vanGlabbeekThreeStateLTS_def (α : Option Bool) :
    vanGlabbeekThreeStateLTS α =
      match α with
      | none => {(0, 2), (1, 2)}
      | some false => {(0, 0), (2, 0)}
      | some true => {(0, 0), (1, 0)} := by
  cases α with
  | none => rfl
  | some b => cases b <;> rfl

/-- The silent transitions of `vanGlabbeekThreeStateLTS`. -/
@[simp, grind =]
theorem vanGlabbeekThreeStateLTS_tau :
    vanGlabbeekThreeStateLTS none = {(0, 2), (1, 2)} := by rfl

/-- The $a$-transitions (`some false`) of `vanGlabbeekThreeStateLTS`. -/
@[simp, grind =]
theorem vanGlabbeekThreeStateLTS_a :
    vanGlabbeekThreeStateLTS (some false) = {(0, 0), (2, 0)} := by rfl

/-- The $b$-transitions (`some true`) of `vanGlabbeekThreeStateLTS`. -/
@[simp, grind =]
theorem vanGlabbeekThreeStateLTS_b :
    vanGlabbeekThreeStateLTS (some true) = {(0, 0), (1, 0)} := by rfl

private lemma vanGlabbeek_tauStar_from_two {z : Fin 3}
    (h : (2, z) ∈ SetRel.tauStar vanGlabbeekThreeStateLTS none) : z = 2 := by
  rw [SetRel.mem_tauStar_iff] at h
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ =>
    simp [vanGlabbeekThreeStateLTS_tau] at hstep

private lemma vanGlabbeek_tauStar_from_one {z : Fin 3}
    (h : (1, z) ∈ SetRel.tauStar vanGlabbeekThreeStateLTS none) : z = 1 ∨ z = 2 := by
  rw [SetRel.mem_tauStar_iff] at h
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head _ b hstep htail _ =>
    have hmid : b = 2 := by
      simpa [vanGlabbeekThreeStateLTS_tau] using hstep
    subst hmid
    exact Or.inr (vanGlabbeek_tauStar_from_two (SetRel.mem_tauStar_iff.mpr htail))

/-- Strict three-state separation witness: in `vanGlabbeekThreeStateLTS`, states `0` and `1`
are weakly bisimilar and `0` expands `1`, while `1` does not expand `0`, and `0` and `1` are
neither branching bisimilar nor strongly bisimilar. -/
theorem vanGlabbeekThreeState_strictSep :
    SetRel.WeakBisim vanGlabbeekThreeStateLTS none 0 1 ∧
      SetRel.Expands vanGlabbeekThreeStateLTS none 0 1 ∧
      ¬ SetRel.Expands vanGlabbeekThreeStateLTS none 1 0 ∧
      ¬ SetRel.BranchingBisim vanGlabbeekThreeStateLTS none 0 1 ∧
      ¬ SetRel.StrongBisim vanGlabbeekThreeStateLTS 0 1 := by
  let T := vanGlabbeekThreeStateLTS
  have hexp01 : SetRel.Expands T none 0 1 := by
    rw [SetRel.expands_iff]
    refine ⟨SetRel.id ∪ {(0, 1)}, ?_, Or.inr rfl⟩
    rw [SetRel.isExpansion_iff]
    rintro x y (rfl | hxy)
    · refine ⟨fun α x' hx ↦ ⟨x', SetRel.mem_strictWeakStep_of_step none hx, Or.inl rfl⟩,
        fun α y' hy ↦ ⟨y', SetRel.mem_optStep_of_step none hy, Or.inl rfl⟩⟩
    · have hpair : x = 0 ∧ y = 1 := by simpa using hxy
      rcases hpair with ⟨rfl, rfl⟩
      refine ⟨fun α x' hx ↦ ?_, fun α y' hy ↦ ?_⟩
      · cases α with
        | none =>
          have hx' : x' = 2 := by simpa [T] using hx
          subst hx'
          exact ⟨2, SetRel.mem_strictWeakStep_of_step none (by simp [T]), Or.inl rfl⟩
        | some b =>
          cases b with
          | false =>
            have hx' : x' = 0 := by simpa [T] using hx
            subst hx'
            refine ⟨0, ?_, Or.inl rfl⟩
            rw [SetRel.mem_strictWeakStep_iff]
            exact ⟨2, 0, SetRel.tauStar_single (by simp [T]), by simp [T],
              SetRel.tauStar_refl T none 0⟩
          | true =>
            have hx' : x' = 0 := by simpa [T] using hx
            subst hx'
            exact ⟨0, SetRel.mem_strictWeakStep_of_step none (by simp [T]), Or.inl rfl⟩
      · cases α with
        | none =>
          have hy' : y' = 2 := by simpa [T] using hy
          subst hy'
          exact ⟨2, SetRel.mem_optStep_of_step none (by simp [T]), Or.inl rfl⟩
        | some b =>
          cases b with
          | false => simp [T] at hy
          | true =>
            have hy' : y' = 0 := by simpa [T] using hy
            subst hy'
            exact ⟨0, SetRel.mem_optStep_of_step none (by simp [T]), Or.inl rfl⟩
  have hwk01 : SetRel.WeakBisim T none 0 1 := hexp01.weakBisim
  have hnot_exp10 : ¬ SetRel.Expands T none 1 0 := by
    intro h
    rw [SetRel.expands_iff] at h
    obtain ⟨R, hR, h10⟩ := h
    obtain ⟨x', hx', _⟩ := hR.step_right h10 (α := some false) (y' := 0) (by simp [T])
    rw [SetRel.optStep_of_ne T (by decide)] at hx'
    simp [T] at hx'
  have hnot_br01 : ¬ SetRel.BranchingBisim T none 0 1 := by
    intro h
    obtain ⟨y', y'', hy1, hy'y'', h0y', _⟩ := h.step (α := some false) (x' := 0) (by simp [T])
    rw [SetRel.optStep_of_ne T (by decide)] at hy'y''
    rcases vanGlabbeek_tauStar_from_one hy1 with rfl | rfl
    · simp [T] at hy'y''
    · obtain ⟨z', z'', hz2, hz'z'', _, _⟩ := h0y'.step (α := some true) (x' := 0) (by simp [T])
      rw [SetRel.optStep_of_ne T (by decide)] at hz'z''
      have hz' : z' = 2 := vanGlabbeek_tauStar_from_two hz2
      subst hz'
      simp [T] at hz'z''
  have hnot_str01 : ¬ SetRel.StrongBisim T 0 1 :=
    fun h ↦ hnot_br01 (h.branchingBisim none)
  exact ⟨hwk01, hexp01, hnot_exp10, hnot_br01, hnot_str01⟩

/-- Separation witness showing branching bisimilarity is strictly coarser than strong
bisimilarity on nontrivial transition systems. -/
theorem exists_branchingBisim_not_strongBisim :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X) (x y : X),
      SetRel.BranchingBisim T τ x y ∧ ¬ SetRel.StrongBisim T x y :=
  SetRel.exists_nontrivial_branchingBisim_not_strongBisim

/-- Separation witness showing weak trace equivalence is strictly coarser than weak
bisimilarity (comparing $a.b$ against $a.b + a.0$ on a four-state silent-action-free system). -/
theorem exists_weakTraceEquiv_not_weakBisim :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X) (x y : X),
      SetRel.WeakTraceEquiv T τ x y ∧ ¬ SetRel.WeakBisim T τ x y := by
  let T : Fin 3 → SetRel (Fin 4) (Fin 4) := fun α ↦
    match α with
    | 0 => ∅
    | 1 => {(0, 2), (1, 2), (1, 3)}
    | 2 => {(2, 3)}
  have hfree : IsTauFree T 0 := by
    intro x y h
    simp [T] at h
  have htr : SetRel.WeakTraceEquiv T 0 0 1 := by
    rw [SetRel.weakTraceEquiv_iff]
    intro w hw
    cases w with
    | nil =>
      exact ⟨fun _ ↦ SetRel.hasWeakTrace_nil T 0 1, fun _ ↦ SetRel.hasWeakTrace_nil T 0 0⟩
    | cons α w' =>
      have hne : α ≠ 0 := hw α (by simp)
      have hwf : ∀ β ∈ w', β ≠ 0 := fun β hβ ↦ hw β (by simp [hβ])
      constructor
      · intro h0
        rw [SetRel.hasWeakTrace_iff] at h0 ⊢
        obtain ⟨z, hz⟩ := h0
        rw [SetRel.mem_weakWordStep_cons_iff] at hz
        obtain ⟨x₁, x₂, hx₁, hx₁x₂, hx₂z⟩ := hz
        rw [hfree.tauStar_iff] at hx₁
        subst hx₁
        rw [SetRel.optStep_of_ne T hne] at hx₁x₂
        have hα1 : α = 1 ∧ x₂ = 2 := by
          fin_cases α
          · exact False.elim (hne rfl)
          · simpa [T] using hx₁x₂
          · simp [T] at hx₁x₂
        rcases hα1 with ⟨rfl, rfl⟩
        refine ⟨z, SetRel.mem_weakWordStep_cons_iff.mpr ?_⟩
        exact ⟨1, 2, SetRel.tauStar_refl T 0 1,
          SetRel.mem_optStep_of_step 0 (by simp [T]), hx₂z⟩
      · intro h1
        rw [SetRel.hasWeakTrace_iff] at h1 ⊢
        obtain ⟨z, hz⟩ := h1
        rw [SetRel.mem_weakWordStep_cons_iff] at hz
        obtain ⟨x₁, x₂, hx₁, hx₁x₂, hx₂z⟩ := hz
        rw [hfree.tauStar_iff] at hx₁
        subst hx₁
        rw [SetRel.optStep_of_ne T hne] at hx₁x₂
        have hα1 : α = 1 ∧ (x₂ = 2 ∨ x₂ = 3) := by
          fin_cases α
          · exact False.elim (hne rfl)
          · simpa [T] using hx₁x₂
          · simp [T] at hx₁x₂
        rcases hα1 with ⟨rfl, rfl | rfl⟩
        · refine ⟨z, SetRel.mem_weakWordStep_cons_iff.mpr ?_⟩
          exact ⟨0, 2, SetRel.tauStar_refl T 0 0,
            SetRel.mem_optStep_of_step 0 (by simp [T]), hx₂z⟩
        · cases w' with
          | nil =>
            refine ⟨2, SetRel.mem_weakWordStep_cons_iff.mpr ?_⟩
            exact ⟨0, 2, SetRel.tauStar_refl T 0 0,
              SetRel.mem_optStep_of_step 0 (by simp [T]), SetRel.tauStar_refl T 0 2⟩
          | cons β w'' =>
            have hβ : β ≠ 0 := hwf β (by simp)
            rw [SetRel.mem_weakWordStep_cons_iff] at hx₂z
            obtain ⟨u₁, u₂, hu₁, hu₁u₂, _⟩ := hx₂z
            rw [hfree.tauStar_iff] at hu₁
            subst hu₁
            rw [SetRel.optStep_of_ne T hβ] at hu₁u₂
            fin_cases β
            · exact False.elim (hβ rfl)
            · simp [T] at hu₁u₂
            · simp [T] at hu₁u₂
  have hnot_wk : ¬ SetRel.WeakBisim T 0 0 1 := by
    intro hwk
    have hcoinc := tauFree_strongBranchingWeak_coincide_iff hfree 0 1
    have hstr : SetRel.StrongBisim T 0 1 := hcoinc.1.mpr (hcoinc.2.1.mpr hwk)
    obtain ⟨x', hx', h3x'⟩ := hstr.symm.step (a := 1) (x' := 3) (by simp [T])
    have hx'2 : x' = 2 := by simpa [T] using hx'
    subst hx'2
    obtain ⟨y', hy', _⟩ := h3x'.symm.step (a := 2) (x' := 3) (by simp [T])
    simp [T] at hy'
  exact ⟨Fin 4, inferInstance, Fin 3, 0, T, 0, 1, htr, hnot_wk⟩

end PaperLib.Logic.Bisimulation.SpectrumBridge

end
