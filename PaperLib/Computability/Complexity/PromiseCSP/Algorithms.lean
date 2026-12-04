module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs
public import PaperLib.Computability.Complexity.PromiseCSP.Minion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `AIP` and `BLP + AIP` Relaxations for Promise CSPs

This module formalizes the Basic Affine Integer Programming (`AIP`) relaxation and the combined
Basic Linear Programming and Affine Integer Programming (`BLP + AIP`) relaxation for finite-template
Promise Constraint Satisfaction Problems (PCSPs), together with finite tractability and the
complete algebraic characterizations of `AIP` (Barto–Bulín–Krokhin–Opršal 2021) and `BLP + AIP`
(Brakensiek–Guruswami–Wrochna–Živný 2020), all proved under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.PCSP.AIPSolution`, `AIPAccepts`, `AIPSolves`: the Basic Affine Integer
  Programming relaxation and when it solves $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$.
- `PaperLib.Computability.PCSP.BLPSolution`, `BLPAIPSolution`, `BLPAIPAccepts`, `BLPAIPSolves`:
  the Basic Linear Programming relaxation, its affine refinement `BLP + AIP`, and when it solves
  $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$.
- `PaperLib.Computability.PCSP.IsFinitelyTractable`: finite tractability of a PCSP template via an
  intermediate finite CSP template in `PromiseP`.

## Main results

- `PaperLib.Computability.PCSP.aipSolves_iff_exists_alternating`: `AIP` solves
  $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ if and only if $\mathrm{Pol}(\mathbf{A}, \mathbf{B})$
  contains alternating polymorphisms of all odd arities.
- `PaperLib.Computability.PCSP.blpAipSolves_iff_exists_twoBlockSymmetric`: `BLP + AIP` solves
  $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ if and only if $\mathrm{Pol}(\mathbf{A}, \mathbf{B})$
  contains $2$-block-symmetric polymorphisms of all odd arities.
- `PaperLib.Computability.PCSP.aipSolves_imp_blpAipSolves`: `BLP + AIP` is at least as powerful as
  `AIP`.
- `PaperLib.Computability.PCSP.IsFinitelyTractable.mem_promiseP`: every finitely tractable PCSP
  lies in `PromiseP`.

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
- J. Brakensiek, V. Guruswami, M. Wrochna, and S. Živný, *The power of the combined basic LP and
  affine relaxation for promise CSPs*, SIAM J. Comput. 49(6), 1232–1248, 2020,
  doi:10.1137/20M1312745.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open FirstOrder Language Structure Function Cslib.Logic Cslib.Complexity

/-- A solution to the **Basic Affine Integer Programming (`AIP`)** relaxation of a finite
relational instance `X` over a finite template structure `A`. -/
@[ext] structure AIPSolution (L : FirstOrder.Language) (X A : Type*) [Fintype X] [Fintype A]
    [L.Structure X] [L.Structure A] where
  /-- Integer variable weights `w_x(a)` for `x : X` and `a : A`. -/
  wVar : X → A → ℤ
  /-- Integer constraint weights `w_{R, x}(a)` for each tuple `x ∈ R^X`. -/
  wRel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → X), RelMap r x → (Fin k → A) → ℤ
  /-- Variable weights at each vertex sum to `1`. -/
  sum_var : ∀ x : X, ∑ a : A, wVar x a = 1
  /-- Constraint weights for each tuple sum to `1` (needed uniformly for nullary relations). -/
  sum_rel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → X) (hx : RelMap r x),
    ∑ a : Fin k → A, wRel r x hx a = 1
  /-- Constraint weights vanish outside `R^A`. -/
  support_rel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → X) (hx : RelMap r x) (a : Fin k → A),
    ¬ RelMap r a → wRel r x hx a = 0
  /-- Marginal consistency between constraint and variable weights. -/
  marginal : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → X) (hx : RelMap r x) (i : Fin k) (c : A),
    ∑ a ∈ @Finset.filter (Fin k → A) (fun a => a i = c)
      (fun a => Classical.propDecidable (a i = c)) Finset.univ, wRel r x hx a = wVar (x i) c

/-- The `AIP` relaxation accepts a finite instance `X` over `A`. -/
@[expose]
def AIPAccepts (L : FirstOrder.Language) (X A : Type*) [Fintype X] [Fintype A]
    [L.Structure X] [L.Structure A] : Prop :=
  Nonempty (AIPSolution L X A)

/-- `AIP` **solves** $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ over vocabulary `v` if every
well-formed encoded instance accepted by `AIP` over `A` admits a homomorphism to `B`. -/
def AIPSolves {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (A B : Type) [Fintype A] [L.Structure A] [L.Structure B] : Prop :=
  ∀ a : EncodedStructure, v.WellFormed a →
    let := v.decode a
    AIPAccepts L (Fin a.1) A → Nonempty (Fin a.1 →[L] B)

/-- A solution to the **Basic Linear Programming (`BLP`)** relaxation of a finite relational
instance `X` over a finite template structure `A`. -/
@[ext] structure BLPSolution (L : FirstOrder.Language) (X A : Type*) [Fintype X] [Fintype A]
    [L.Structure X] [L.Structure A] where
  /-- Rational variable weights `r_x(a) ≥ 0`. -/
  rVar : X → A → ℚ
  /-- Rational constraint weights `r_{R, x}(a) ≥ 0`. -/
  rRel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → X), RelMap r x → (Fin k → A) → ℚ
  /-- Nonnegativity of variable weights. -/
  nonneg_var : ∀ (x : X) (a : A), 0 ≤ rVar x a
  /-- Nonnegativity of constraint weights. -/
  nonneg_rel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → X) (hx : RelMap r x) (a : Fin k → A),
    0 ≤ rRel r x hx a
  /-- Variable weights at each vertex sum to `1`. -/
  sum_var : ∀ x : X, ∑ a : A, rVar x a = 1
  /-- Constraint weights for each tuple sum to `1`. -/
  sum_rel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → X) (hx : RelMap r x),
    ∑ a : Fin k → A, rRel r x hx a = 1
  /-- Constraint weights vanish outside `R^A`. -/
  support_rel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → X) (hx : RelMap r x) (a : Fin k → A),
    ¬ RelMap r a → rRel r x hx a = 0
  /-- Marginal consistency between constraint and variable weights. -/
  marginal : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → X) (hx : RelMap r x) (i : Fin k) (c : A),
    ∑ a ∈ @Finset.filter (Fin k → A) (fun a => a i = c)
      (fun a => Classical.propDecidable (a i = c)) Finset.univ, rRel r x hx a = rVar (x i) c

/-- A solution to the combined **`BLP + AIP`** relaxation: a `BLP` solution refined by an `AIP`
solution whose nonzero entries are contained in the support of the `BLP` solution. -/
structure BLPAIPSolution (L : FirstOrder.Language) (X A : Type*) [Fintype X] [Fintype A]
    [L.Structure X] [L.Structure A] where
  /-- The underlying `BLP` solution. -/
  blp : BLPSolution L X A
  /-- The refining `AIP` solution. -/
  aip : AIPSolution L X A
  /-- Variable-weight support refinement. -/
  refine_var : ∀ (x : X) (a : A), blp.rVar x a = 0 → aip.wVar x a = 0
  /-- Constraint-weight support refinement. -/
  refine_rel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → X) (hx : RelMap r x) (a : Fin k → A),
    blp.rRel r x hx a = 0 → aip.wRel r x hx a = 0

/-- The `BLP + AIP` relaxation accepts a finite instance `X` over `A`. -/
@[expose]
def BLPAIPAccepts (L : FirstOrder.Language) (X A : Type*) [Fintype X] [Fintype A]
    [L.Structure X] [L.Structure A] : Prop :=
  Nonempty (BLPAIPSolution L X A)

/-- `BLP + AIP` **solves** $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ over vocabulary `v` if every
well-formed encoded instance accepted by `BLP + AIP` over `A` admits a homomorphism to `B`. -/
def BLPAIPSolves {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (A B : Type) [Fintype A] [L.Structure A] [L.Structure B] : Prop :=
  ∀ a : EncodedStructure, v.WellFormed a →
    let := v.decode a
    BLPAIPAccepts L (Fin a.1) A → Nonempty (Fin a.1 →[L] B)

/-- A PCSP template `(A, B)` is **finitely tractable** if there exists a finite structure `C`
sandwiched homomorphically between `A` and `B` whose non-promise CSP is in `PromiseP`. -/
@[expose]
def IsFinitelyTractable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (A B : Type) [L.Structure A] [L.Structure B] : Prop :=
  ∃ (C : Type) (_ : Fintype C) (_ : L.Structure C),
    Nonempty (A →[L] C) ∧ Nonempty (C →[L] B) ∧
      pcspProblem v C C ⟨FirstOrder.Language.Hom.id L C⟩ ∈ PromiseP encStructure

/-- Every finitely tractable PCSP belongs to `PromiseP`. -/
theorem IsFinitelyTractable.mem_promiseP {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {v : Vocabulary L} {A B : Type} [L.Structure A] [L.Structure B] (hAB : Nonempty (A →[L] B))
    (h : IsFinitelyTractable v A B) : pcspProblem v A B hAB ∈ PromiseP encStructure := by
  rcases h with ⟨C, _, _, ⟨fAC⟩, ⟨fCB⟩, hC⟩
  have hred : PromiseProblem.PolyTimeReducible encStructure encStructure
      (pcspProblem v A B hAB) (pcspProblem v C C ⟨Hom.id L C⟩) := by
    refine PromiseProblem.PolyTimeReducible.of_subset (fun a ha => ?_) (fun a ha => ?_)
    · rw [mem_yes_pcspProblem] at ha ⊢
      refine ⟨ha.1, ?_⟩
      let := v.decode a
      rcases ha.2 with ⟨g⟩
      exact ⟨fAC.comp g⟩
    · rw [mem_no_pcspProblem] at ha ⊢
      refine ⟨ha.1, ?_⟩
      let := v.decode a
      exact ⟨fun g => ha.2.false (fCB.comp g)⟩
  exact hred.mem_PromiseP hC

private theorem indicator_marginal {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}
    (g : Fin k → β) (i : Fin k) (c : β)
    {R : Type*} [AddCommMonoid R] [One R] :
    (∑ a ∈ Finset.univ.filter (fun a : Fin k → β => a i = c),
      if a = g then (1 : R) else 0) = if c = g i then 1 else 0 := by
  by_cases hc : c = g i
  · subst hc
    rw [Finset.sum_eq_single g]
    · simp
    · intro a _ hne; simp [hne]
    · intro hnm
      exact False.elim (hnm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  · simp only [hc, ite_false]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hai : a i = c := (Finset.mem_filter.mp ha).2
    have hne : a ≠ g := fun heq => hc (by rw [← hai, heq])
    simp [hne]

/-- Every homomorphism `X →[L] A` induces an `AIP` solution on `X` over `A`. -/
noncomputable def AIPSolution.ofHom {L : FirstOrder.Language} {X A : Type*} [Fintype X] [Fintype A]
    [L.Structure X] [L.Structure A] (f : X →[L] A) : AIPSolution L X A := by
  classical
  exact
    { wVar := fun x a => if a = f x then 1 else 0
      wRel := fun r x _ a => if a = fun i => f (x i) then 1 else 0
      sum_var := fun x => by simp
      sum_rel := fun r x _ => by simp
      support_rel := fun r x hx a hna => by
        by_cases h : a = fun i => f (x i)
        · subst h; exact False.elim (hna (f.map_rel r x hx))
        · simp [h]
      marginal := fun r x _ i c => indicator_marginal (R := ℤ) (fun j => f (x j)) i c }

/-- Every homomorphism `X →[L] A` induces a `BLP + AIP` solution on `X` over `A`. -/
noncomputable def BLPAIPSolution.ofHom {L : FirstOrder.Language} {X A : Type*} [Fintype X]
    [Fintype A] [L.Structure X] [L.Structure A] (f : X →[L] A) : BLPAIPSolution L X A := by
  classical
  exact
    { blp :=
        { rVar := fun x a => if a = f x then 1 else 0
          rRel := fun r x _ a => if a = fun i => f (x i) then 1 else 0
          nonneg_var := fun x a => by split_ifs <;> positivity
          nonneg_rel := fun r x _ a => by split_ifs <;> positivity
          sum_var := fun x => by simp
          sum_rel := fun r x _ => by simp
          support_rel := fun r x hx a hna => by
            by_cases h : a = fun i => f (x i)
            · subst h; exact False.elim (hna (f.map_rel r x hx))
            · simp [h]
          marginal := fun r x _ i c => indicator_marginal (R := ℚ) (fun j => f (x j)) i c }
      aip := AIPSolution.ofHom f
      refine_var := fun x a h => by
        dsimp [AIPSolution.ofHom]
        by_cases hEq : a = f x
        · simp [hEq] at h
        · simp [hEq]
      refine_rel := fun r x _ a h => by
        dsimp [AIPSolution.ofHom]
        by_cases hEq : a = fun i => f (x i)
        · simp [hEq] at h
        · simp [hEq] }

/-- Transport an `AIP` solution along an isomorphism of structures. -/
theorem AIPAccepts.of_equiv {L : FirstOrder.Language} {X Y A : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [L.Structure X] [L.Structure Y] [L.Structure A] (e : X ≃[L] Y)
    (h : AIPAccepts L X A) : AIPAccepts L Y A := by
  classical
  rcases h with ⟨w⟩
  refine ⟨{
    wVar := fun y a => w.wVar (e.symm y) a
    wRel := fun r y hy a =>
      w.wRel r (fun i => e.symm (y i)) ((e.symm.map_rel (r := r) (x := y)).mpr hy) a
    sum_var := fun y => w.sum_var (e.symm y)
    sum_rel := fun r y hy => w.sum_rel r _ _
    support_rel := fun r y hy a ha => w.support_rel r _ _ a ha
    marginal := fun r y hy i c => w.marginal r _ _ i c
  }⟩

/-- Transport a `BLP + AIP` solution along an isomorphism of structures. -/
theorem BLPAIPAccepts.of_equiv {L : FirstOrder.Language} {X Y A : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [L.Structure X] [L.Structure Y] [L.Structure A] (e : X ≃[L] Y)
    (h : BLPAIPAccepts L X A) : BLPAIPAccepts L Y A := by
  classical
  rcases h with ⟨⟨r, w, hrv, hrr⟩⟩
  refine ⟨{
    blp :=
      { rVar := fun y a => r.rVar (e.symm y) a
        rRel := fun rel y hy a =>
          r.rRel rel (fun i => e.symm (y i)) ((e.symm.map_rel (r := rel) (x := y)).mpr hy) a
        nonneg_var := fun y a => r.nonneg_var (e.symm y) a
        nonneg_rel := fun rel y hy a => r.nonneg_rel rel _ _ a
        sum_var := fun y => r.sum_var (e.symm y)
        sum_rel := fun rel y hy => r.sum_rel rel _ _
        support_rel := fun rel y hy a ha => r.support_rel rel _ _ a ha
        marginal := fun rel y hy i c => r.marginal rel _ _ i c }
    aip :=
      { wVar := fun y a => w.wVar (e.symm y) a
        wRel := fun rel y hy a =>
          w.wRel rel (fun i => e.symm (y i)) ((e.symm.map_rel (r := rel) (x := y)).mpr hy) a
        sum_var := fun y => w.sum_var (e.symm y)
        sum_rel := fun rel y hy => w.sum_rel rel _ _
        support_rel := fun rel y hy a ha => w.support_rel rel _ _ a ha
        marginal := fun rel y hy i c => w.marginal rel _ _ i c }
    refine_var := fun y a h0 => hrv (e.symm y) a h0
    refine_rel := fun rel y hy a h0 => hrr rel _ _ a h0
  }⟩

/-- Every finite structure `X` admitting an `AIP` solution over `A` maps homomorphically to `B`
whenever `AIPSolves v A B`. -/
theorem AIPSolves.hom_of_accepts {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {v : Vocabulary L} {A B : Type} [Fintype A] [L.Structure A] [L.Structure B]
    (hsol : AIPSolves v A B) {X : Type} [Fintype X] [L.Structure X] (hacc : AIPAccepts L X A) :
    Nonempty (X →[L] B) := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let a : EncodedStructure := v.encode X e
  have hwf : v.WellFormed a := Vocabulary.wellFormed_encode X e
  have heq : let := v.decode a; X ≃[L] Fin a.1 := Vocabulary.decodeEncodeEquiv X e
  let := v.decode a
  rcases hsol a hwf (hacc.of_equiv heq) with ⟨g⟩
  exact ⟨g.comp heq.toHom⟩

/-- Every finite structure `X` admitting a `BLP + AIP` solution over `A` maps homomorphically to `B`
whenever `BLPAIPSolves v A B`. -/
theorem BLPAIPSolves.hom_of_accepts {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {v : Vocabulary L} {A B : Type} [Fintype A] [L.Structure A] [L.Structure B]
    (hsol : BLPAIPSolves v A B) {X : Type} [Fintype X] [L.Structure X]
    (hacc : BLPAIPAccepts L X A) : Nonempty (X →[L] B) := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let a : EncodedStructure := v.encode X e
  have hwf : v.WellFormed a := Vocabulary.wellFormed_encode X e
  have heq : let := v.decode a; X ≃[L] Fin a.1 := Vocabulary.decodeEncodeEquiv X e
  let := v.decode a
  rcases hsol a hwf (hacc.of_equiv heq) with ⟨g⟩
  exact ⟨g.comp heq.toHom⟩

/-! ### Shared combinatorics on counts, permutations, and matrix marginals -/

private def countOn {α β : Type*} [DecidableEq β] (S : Finset α) (u : α → β) (b : β) : ℕ :=
  (S.filter fun i => u i = b).card

private theorem sum_countOn {α β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset α) (u : α → β) : ∑ b : β, countOn S u b = S.card := by
  classical
  simp only [countOn, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem countOn_comp_perm {α β : Type*} [DecidableEq β]
    (S : Finset α) (π : Equiv.Perm α) (hS : ∀ i : α, π i ∈ S ↔ i ∈ S)
    (u : α → β) (b : β) : countOn S (fun i => u (π i)) b = countOn S u b := by
  refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr
      ⟨(hS i).mpr (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  · intro _ _ _ _ heq; exact π.injective heq
  · intro j hj
    refine ⟨π.symm j, Finset.mem_filter.mpr ⟨?_, by simp [(Finset.mem_filter.mp hj).2]⟩, by simp⟩
    exact (hS (π.symm j)).mp (by simpa using (Finset.mem_filter.mp hj).1)

private theorem countOn_marginal {α β : Type*} [Fintype β] [DecidableEq β] {m : ℕ}
    (S : Finset α) (g : α → Fin m → β) (i : Fin m) (c : β)
    [dp : DecidablePred (fun t : Fin m → β => t i = c)] :
    ∑ t ∈ @Finset.filter (Fin m → β) (fun t => t i = c) dp Finset.univ, countOn S g t =
      countOn S (fun j => g j i) c := by
  rw [show @Finset.filter (Fin m → β) (fun t => t i = c) dp Finset.univ =
    Finset.univ.filter (fun t : Fin m → β => t i = c) from by congr 1]
  have h1 : ∀ t : Fin m → β, countOn S g t = ∑ j ∈ S, if g j = t then 1 else 0 := fun t => by
    simp only [countOn, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp only [countOn, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hgj : g j i = c
  · simp only [hgj, ite_true]
    rw [Finset.sum_eq_single (g j)]
    · simp [hgj]
    · intro t _ hne; simp [hne.symm]
    · intro hnm; exact False.elim (hnm (Finset.mem_univ _))
  · simp only [hgj, ite_false]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hEq : g j = t
    · subst hEq; simp [hgj]
    · simp [hEq]

private theorem countOn_congr_fun {α β : Type*} [DecidableEq β] (S : Finset α)
    {u v : α → β} (h : ∀ j ∈ S, u j = v j) (b : β) : countOn S u b = countOn S v b := by
  dsimp [countOn]
  congr 1
  exact Finset.filter_congr fun j hj => by rw [h j hj]

private theorem countOn_update_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (w : α → β) {x : α} (hx : x ∈ S) (a₀ a : β) :
    countOn S (Function.update w x a₀) a =
      if a = w x then
        if a = a₀ then countOn S w a else countOn S w a - 1
      else if a = a₀ then countOn S w a + 1 else countOn S w a := by
  have h1 : countOn S (Function.update w x a₀) a =
      (if a₀ = a then 1 else 0) + countOn (S.erase x) w a := by
    dsimp [countOn]
    conv_lhs => rw [← Finset.insert_erase hx]
    rw [Finset.filter_insert]
    have hrest : (S.erase x).filter (fun i => Function.update w x a₀ i = a) =
        (S.erase x).filter (fun i => w i = a) :=
      Finset.filter_congr fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    simp only [Function.update_self]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega
  have h2 : countOn S w a = (if w x = a then 1 else 0) + countOn (S.erase x) w a := by
    dsimp [countOn]
    conv_lhs => rw [← Finset.insert_erase hx]
    rw [Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega
  rw [h1, h2]
  by_cases ha1 : a = w x <;> by_cases ha2 : a = a₀
  · subst ha1; simp [ha2]
  · subst ha1; simp [ha2, Ne.symm ha2]
  · subst ha2; simp [ha1, Ne.symm ha1]; omega
  · simp [ha1, ha2, Ne.symm ha1, Ne.symm ha2]

private theorem countOn_update_notMem {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (w : α → β) {x : α} (hx : x ∉ S) (a₀ a : β) :
    countOn S (Function.update w x a₀) a = countOn S w a :=
  countOn_congr_fun S (fun j hj => by
    have hne : j ≠ x := fun hEq => hx (hEq ▸ hj)
    exact Function.update_of_ne hne a₀ w) a

private theorem exists_perm_of_countOn_eq {α β : Type*} [DecidableEq β]
    (S : Finset α) (u v : α → β) (h : ∀ b : β, countOn S u b = countOn S v b) :
    ∃ π : Equiv.Perm α, (∀ i : α, π i ∈ S ↔ i ∈ S) ∧ ∀ i ∈ S, u (π i) = v i := by
  classical
  have hfib : ∀ b : β, Nonempty ((S.filter fun i => v i = b) ≃ (S.filter fun i => u i = b)) :=
    fun b => ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact (h b).symm)⟩
  let e : ∀ b : β, (S.filter fun i => v i = b) ≃ (S.filter fun i => u i = b) :=
    fun b => (hfib b).some
  let fwd : α → α := fun i =>
    if hi : i ∈ S then (e (v i) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩).val else i
  have hfwd_mem : ∀ i ∈ S, fwd i ∈ S := fun i hi => by
    simp only [fwd, hi, dite_true]
    exact (Finset.mem_filter.mp (e (v i) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩).property).1
  have hfwd_u : ∀ i : α, (hi : i ∈ S) → u (fwd i) = v i := fun i hi => by
    simp only [fwd, hi, dite_true]
    exact (Finset.mem_filter.mp (e (v i) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩).property).2
  let bwd : α → α := fun j =>
    if hj : j ∈ S then ((e (u j)).symm ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩).val else j
  have hsymm_cast : ∀ {b₁ b₂ : β} (hb : b₁ = b₂) (y : {y // y ∈ S.filter fun y => u y = b₁}),
      ((e b₁).symm y).val = ((e b₂).symm ⟨y.val, hb ▸ y.property⟩).val := fun hb _ => by
    subst hb; rfl
  have hfwd_cast : ∀ {b₁ b₂ : β} (hb : b₁ = b₂) (y : {y // y ∈ S.filter fun y => v y = b₁}),
      (e b₁ y).val = (e b₂ ⟨y.val, hb ▸ y.property⟩).val := fun hb _ => by subst hb; rfl
  have hleft : LeftInverse bwd fwd := fun i => by
    by_cases hi : i ∈ S
    · have hfS := hfwd_mem i hi
      simp only [bwd, hfS, dite_true]
      rw [hsymm_cast (hfwd_u i hi)]
      have harg : (⟨fwd i, by rw [← hfwd_u i hi]; exact Finset.mem_filter.mpr ⟨hfS, rfl⟩⟩ :
          {y // y ∈ S.filter fun y => u y = v i}) =
          e (v i) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩ := by
        apply Subtype.ext; simp [fwd, hi]
      rw [harg, Equiv.symm_apply_apply]
    · simp [fwd, bwd, hi]
  have hright : RightInverse bwd fwd := fun j => by
    by_cases hj : j ∈ S
    · have hbS : bwd j ∈ S := by
        simp only [bwd, hj, dite_true]
        exact (Finset.mem_filter.mp
          ((e (u j)).symm ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩).property).1
      have hbv : v (bwd j) = u j := by
        simp only [bwd, hj, dite_true]
        exact (Finset.mem_filter.mp
          ((e (u j)).symm ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩).property).2
      simp only [fwd, hbS, dite_true]
      rw [hfwd_cast hbv]
      have harg : (⟨bwd j, by rw [← hbv]; exact Finset.mem_filter.mpr ⟨hbS, rfl⟩⟩ :
          {y // y ∈ S.filter fun y => v y = u j}) =
          (e (u j)).symm ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩ := by
        apply Subtype.ext; simp [bwd, hj]
      rw [harg, Equiv.apply_symm_apply]
    · simp [fwd, bwd, hj]
  refine ⟨⟨fwd, bwd, hleft, hright⟩, fun i => ?_, fun i hi => hfwd_u i hi⟩
  constructor
  · intro hfi
    by_contra hi
    have hfi' : fwd i ∈ S := hfi
    have hfeq : fwd i = i := by simp [fwd, hi]
    exact hi (hfeq ▸ hfi')
  · exact hfwd_mem i

private theorem exists_perm_of_twoBlock_countOn_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (B₁ : Finset α) (u v : α → β)
    (h1 : ∀ b : β, countOn B₁ u b = countOn B₁ v b)
    (h2 : ∀ b : β, countOn B₁ᶜ u b = countOn B₁ᶜ v b) :
    ∃ π : Equiv.Perm α, (∀ i : α, π i ∈ B₁ ↔ i ∈ B₁) ∧ ∀ i : α, u (π i) = v i := by
  classical
  rcases exists_perm_of_countOn_eq B₁ u v h1 with ⟨π₁, hπ₁_mem, hπ₁_eq⟩
  rcases exists_perm_of_countOn_eq B₁ᶜ u v h2 with ⟨π₂, hπ₂_mem, hπ₂_eq⟩
  let fwd : α → α := fun i => if i ∈ B₁ then π₁ i else π₂ i
  let bwd : α → α := fun j => if j ∈ B₁ then π₁.symm j else π₂.symm j
  have h1s : ∀ j, π₁.symm j ∈ B₁ ↔ j ∈ B₁ := fun j => by simpa using (hπ₁_mem (π₁.symm j)).symm
  have h2m : ∀ i, π₂ i ∈ B₁ ↔ i ∈ B₁ := fun i => by
    have := hπ₂_mem i; simp only [Finset.mem_compl] at this; tauto
  have h2s : ∀ j, π₂.symm j ∈ B₁ ↔ j ∈ B₁ := fun j => by simpa using (h2m (π₂.symm j)).symm
  refine ⟨⟨fwd, bwd, fun i => ?_, fun j => ?_⟩, fun i => ?_, fun i => ?_⟩
  · dsimp [fwd, bwd]; by_cases hi : i ∈ B₁ <;> simp [hi, (hπ₁_mem i), (h2m i)]
  · dsimp [fwd, bwd]; by_cases hj : j ∈ B₁ <;> simp [hj, (h1s j), (h2s j)]
  · dsimp [fwd]; by_cases hi : i ∈ B₁ <;> simp [hi, (hπ₁_mem i), (h2m i)]
  · dsimp [fwd]
    by_cases hi : i ∈ B₁
    · simp [hi, hπ₁_eq i hi]
    · simp [hi, hπ₂_eq i (Finset.mem_compl.mpr hi)]

private theorem exists_tuple_with_counts {α β : Type*} [Fintype β] [DecidableEq β]
    [Nonempty β] (S : Finset α) (c : β → ℕ) (hsum : ∑ b : β, c b = S.card) :
    ∃ u : α → β, (∀ b : β, countOn S u b = c b) ∧
      ∀ i ∈ S, ∃ b : β, u i = b ∧ 0 < c b := by
  classical
  -- Build a list of length `S.card` containing `c b` copies of each `b : β`.
  have hexL : ∀ T : Finset β, ∃ L : List β,
      L.length = ∑ b ∈ T, c b ∧ ∀ b : β, L.count b = if b ∈ T then c b else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | @insert x s hx ih =>
      rcases ih with ⟨L, hlen, hcnt⟩
      refine ⟨List.replicate (c x) x ++ L, ?_, fun b => ?_⟩
      · rw [List.length_append, List.length_replicate, hlen, Finset.sum_insert hx]
      · rw [List.count_append, List.count_replicate, hcnt]
        by_cases hbx : b = x
        · subst hbx; simp [hx]
        · simp [hbx, Ne.symm hbx]
  rcases hexL Finset.univ with ⟨L, hL_len0, hL_cnt0⟩
  have hL_len : L.length = S.card := hL_len0.trans hsum
  have hL_count : ∀ b : β, L.count b = c b := fun b => by simpa using hL_cnt0 b
  by_cases hS : S.Nonempty
  · rcases hS with ⟨s₀, hs₀⟩
    have hL_pos : 0 < L.length := by rw [hL_len]; exact Finset.card_pos.mpr ⟨s₀, hs₀⟩
    let e : S ≃ Fin L.length := Fintype.equivFinOfCardEq (by simp [hL_len])
    let b₀ : β := L[0]
    let u : α → β := fun i => if hi : i ∈ S then L[(e ⟨i, hi⟩).val] else b₀
    refine ⟨u, fun b => ?_, fun i hi => ?_⟩
    · rw [countOn]
      have hcard : (S.filter fun i => u i = b).card =
          (Finset.univ.filter fun j : Fin L.length => L[j.val] = b).card := by
        refine Finset.card_bij (fun i hi => e ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
        · intro i hi
          have hiS := (Finset.mem_filter.mp hi).1
          have hui := (Finset.mem_filter.mp hi).2
          simp only [u, hiS, dite_true] at hui
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩
        · intro _ _ _ _ heq; exact congrArg Subtype.val (e.injective heq)
        · intro j hj
          let x := e.symm j
          refine ⟨x.val, Finset.mem_filter.mpr ⟨x.property, ?_⟩, by simp [x]⟩
          simp only [u, x.property, dite_true]
          simpa [x] using (Finset.mem_filter.mp hj).2
      rw [hcard, ← hL_count b]
      have hcnt_fin : ∀ l : List β,
          (Finset.univ.filter fun j : Fin l.length => l[j.val] = b).card = l.count b := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          have hsplit : (Finset.univ.filter fun j : Fin (a :: as).length =>
              (a :: as)[j.val] = b).card =
              (if a = b then 1 else 0) +
                (Finset.univ.filter fun j : Fin as.length => as[j.val] = b).card := by
            change (Finset.univ.filter fun j : Fin (as.length + 1) => (a :: as)[j.val] = b).card = _
            rw [Fin.card_filter_univ_succ]
            simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
            split_ifs <;> omega
          rw [hsplit, ih, List.count_cons]
          by_cases hab : a = b
          · subst hab; simp [Nat.add_comm]
          · simp [hab, beq_false_of_ne hab]
      exact hcnt_fin L
    · refine ⟨u i, rfl, ?_⟩
      simp only [u, hi, dite_true]
      rw [← hL_count]
      exact List.count_pos_iff.mpr (List.getElem_mem _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hzero : ∀ b : β, c b = 0 := fun b => by
      have hle : c b ≤ ∑ x : β, c x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      rw [hsum, Finset.card_empty] at hle; omega
    rcases ‹Nonempty β› with ⟨b₀⟩
    exact ⟨fun _ => b₀, fun b => by simp [countOn, hzero b],
      fun _ hi => False.elim (by simp at hi)⟩

/-! ### Even/odd blocks and alternating cancellation -/

private def evenBlock (k : ℕ) : Finset (Fin (2 * k + 1)) :=
  Finset.univ.filter fun i => i.val % 2 = 0

private def oddBlock (k : ℕ) : Finset (Fin (2 * k + 1)) :=
  Finset.univ.filter fun i => i.val % 2 = 1

private theorem card_evenBlock (k : ℕ) : (evenBlock k).card = k + 1 := by
  have hbij : evenBlock k = Finset.univ.image (fun j : Fin (k + 1) =>
      (⟨2 * j.val, by omega⟩ : Fin (2 * k + 1))) := by
    ext i
    simp only [evenBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨j, rfl⟩; dsimp; omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)

private theorem oddBlock_eq_compl_evenBlock (k : ℕ) : oddBlock k = (evenBlock k)ᶜ := by
  ext i
  simp only [oddBlock, evenBlock, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem card_oddBlock (k : ℕ) : (oddBlock k).card = k := by
  rw [oddBlock_eq_compl_evenBlock]
  have := Finset.card_add_card_compl (evenBlock k)
  rw [Fintype.card_fin, card_evenBlock] at this
  omega

private def netCount {A : Type*} [DecidableEq A] {k : ℕ}
    (u : Fin (2 * k + 1) → A) (a : A) : ℤ :=
  (countOn (evenBlock k) u a : ℤ) - (countOn (oddBlock k) u a : ℤ)

private theorem sum_netCount {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ}
    (u : Fin (2 * k + 1) → A) : ∑ a : A, netCount u a = 1 := by
  simp only [netCount, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_countOn,
    card_evenBlock, card_oddBlock]
  omega

private theorem alternating_cancel {L : FirstOrder.Language} {A B : Type*}
    [L.Structure A] [L.Structure B] {k : ℕ} (hk : 0 < k)
    {p : (polymorphismMinion (L := L) A B).carrier (2 * k + 1)}
    (hp : (polymorphismMinion (L := L) A B).IsAlternating p)
    (u : Fin (2 * k + 1) → A) (a b : A) :
    let i0 : Fin (2 * k + 1) := ⟨0, by omega⟩
    let i1 : Fin (2 * k + 1) := ⟨1, by omega⟩
    p.toFun (Function.update (Function.update u i0 a) i1 a) =
      p.toFun (Function.update (Function.update u i0 b) i1 b) := by
  intro i0 i1
  have h2 := ((Minion.isAlternating_iff _ _).mp hp).2 hk
  have hfun := congrArg (fun q : Polymorphism A B (2 * k + 1) =>
    q.toFun (Function.update (Function.update u i0 a) i1 b)) h2
  change p.toFun (fun i => Function.update (Function.update u i0 a) i1 b (if i = i1 then i0 else i))
    = p.toFun (fun i => Function.update (Function.update u i0 a) i1 b (if i = i0 then i1 else i))
    at hfun
  have hne : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hL : (fun i : Fin (2 * k + 1) =>
      Function.update (Function.update u i0 a) i1 b (if i = i1 then i0 else i)) =
      Function.update (Function.update u i0 a) i1 a := by
    funext i
    by_cases hi1 : i = i1
    · subst hi1; simp [hne]
    · by_cases hi0 : i = i0
      · subst hi0; simp [hne]
      · simp [hi1, hi0]
  have hR : (fun i : Fin (2 * k + 1) =>
      Function.update (Function.update u i0 a) i1 b (if i = i0 then i1 else i)) =
      Function.update (Function.update u i0 b) i1 b := by
    funext i
    by_cases hi0 : i = i0
    · subst hi0; simp [hne]
    · by_cases hi1 : i = i1
      · subst hi1; simp
      · simp [hi0, hi1]
  rw [hL, hR] at hfun
  exact hfun

private theorem alternating_eq_of_netCount_eq {L : FirstOrder.Language} {A B : Type*}
    [Finite A] [DecidableEq A] [L.Structure A] [L.Structure B] {k : ℕ}
    {p : (polymorphismMinion (L := L) A B).carrier (2 * k + 1)}
    (hp : (polymorphismMinion (L := L) A B).IsAlternating p)
    {u v : Fin (2 * k + 1) → A} (h : ∀ a : A, netCount u a = netCount v a) :
    p.toFun u = p.toFun v := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hp1 := ((Minion.isAlternating_iff _ _).mp hp).1
  let a₀ : A := u ⟨0, by omega⟩
  let matches_ (w : Fin (2 * k + 1) → A) : ℕ :=
    ∑ a ∈ Finset.univ.filter (fun a : A => a ≠ a₀),
      min (countOn (evenBlock k) w a) (countOn (oddBlock k) w a)
  have hreduce : ∀ m : ℕ, ∀ w : Fin (2 * k + 1) → A, matches_ w ≤ m →
      ∃ w' : Fin (2 * k + 1) → A, (∀ a : A, netCount w' a = netCount w a) ∧
        matches_ w' = 0 ∧ p.toFun w' = p.toFun w := by
    intro m
    induction m with
    | zero => intro w hw; exact ⟨w, fun _ => rfl, Nat.eq_zero_of_le_zero hw, rfl⟩
    | succ m ih =>
      intro w hw
      by_cases hm0 : matches_ w = 0
      · exact ⟨w, fun _ => rfl, hm0, rfl⟩
      · obtain ⟨c, hc_mem, hc_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm0
        have hc_ne : c ≠ a₀ := (Finset.mem_filter.mp hc_mem).2
        have hce : 0 < countOn (evenBlock k) w c := (Nat.lt_min.mp (Nat.pos_of_ne_zero hc_pos)).1
        have hco : 0 < countOn (oddBlock k) w c := (Nat.lt_min.mp (Nat.pos_of_ne_zero hc_pos)).2
        have hk : 0 < k := by
          have hle := (Finset.card_filter_le (oddBlock k) (fun i => w i = c)).trans_eq
            (card_oddBlock k)
          dsimp [countOn] at hco; omega
        obtain ⟨ie, hie⟩ := Finset.card_pos.mp hce
        obtain ⟨io, hio⟩ := Finset.card_pos.mp hco
        have hie_even := (Finset.mem_filter.mp hie).1
        have hwe := (Finset.mem_filter.mp hie).2
        have hio_odd := (Finset.mem_filter.mp hio).1
        have hwo := (Finset.mem_filter.mp hio).2
        let i0 : Fin (2 * k + 1) := ⟨0, by omega⟩
        let i1 : Fin (2 * k + 1) := ⟨1, by omega⟩
        have hi0_even : i0 ∈ evenBlock k := by simp [evenBlock, i0]
        have hi1_odd : i1 ∈ oddBlock k := by simp [oddBlock, i1]
        have h01 : i0 ≠ i1 := by
          intro hEq; have := congrArg Fin.val hEq; dsimp [i0, i1] at this; omega
        let π : Equiv.Perm (Fin (2 * k + 1)) := Equiv.swap i0 ie * Equiv.swap i1 io
        have hπ_par : ∀ i : Fin (2 * k + 1), (π i).val % 2 = i.val % 2 := by
          have hsw : ∀ (x y : Fin (2 * k + 1)), x.val % 2 = y.val % 2 →
              ∀ i, (Equiv.swap x y i).val % 2 = i.val % 2 := fun x y hxy i => by
            by_cases hix : i = x
            · subst hix; simp [hxy]
            · by_cases hiy : i = y
              · subst hiy; simp [hxy]
              · simp [Equiv.swap_apply_of_ne_of_ne hix hiy]
          intro i
          rw [Equiv.Perm.mul_apply,
            hsw i0 ie (by have := (Finset.mem_filter.mp hie_even).2; simp [i0, this]),
            hsw i1 io (by have := (Finset.mem_filter.mp hio_odd).2; simp [i1, this])]
        let w₁ : Fin (2 * k + 1) → A := fun i => w (π i)
        have hpw₁ : p.toFun w₁ = p.toFun w :=
          congrArg (fun q : Polymorphism A B (2 * k + 1) => q.toFun w) (hp1 π hπ_par)
        have hw₁_0 : w₁ i0 = c := by
          have h0io : i0 ≠ io := fun hEq => by
            have := (Finset.mem_filter.mp hio_odd).2; rw [← hEq] at this; simp [i0] at this
          dsimp [w₁, π]; rw [Equiv.swap_apply_of_ne_of_ne h01 h0io, Equiv.swap_apply_left, hwe]
        have hw₁_1 : w₁ i1 = c := by
          have hio_ie : io ≠ ie := fun hEq => by
            have h1 := (Finset.mem_filter.mp hio_odd).2
            have h2 := (Finset.mem_filter.mp hie_even).2; rw [hEq] at h1; omega
          have hio_i0 : io ≠ i0 := fun hEq => by
            have := (Finset.mem_filter.mp hio_odd).2; rw [hEq] at this; simp [i0] at this
          dsimp [w₁, π]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hio_i0 hio_ie, hwo]
        let w₂ : Fin (2 * k + 1) → A := Function.update (Function.update w₁ i0 a₀) i1 a₀
        have hpw₂ : p.toFun w₂ = p.toFun w₁ := by
          have hupd : Function.update (Function.update w₁ i0 c) i1 c = w₁ := by
            funext i
            by_cases h1 : i = i1
            · subst h1; simp [hw₁_1]
            · by_cases h0 : i = i0
              · subst h0; simp [h1, hw₁_0]
              · simp [h1, h0]
          have hcanc := alternating_cancel hk hp w₁ a₀ c
          dsimp only at hcanc; rw [hupd] at hcanc; exact hcanc
        have hce_w₁ : ∀ a, countOn (evenBlock k) w₁ a = countOn (evenBlock k) w a :=
          countOn_comp_perm (evenBlock k) π
            (fun i => by simp [evenBlock, hπ_par i]) w
        have hco_w₁ : ∀ a, countOn (oddBlock k) w₁ a = countOn (oddBlock k) w a :=
          countOn_comp_perm (oddBlock k) π
            (fun i => by simp [oddBlock, hπ_par i]) w
        have hi1_notE : i1 ∉ evenBlock k := by simp [evenBlock, i1]
        have hi0_notO : i0 ∉ oddBlock k := by simp [oddBlock, i0]
        have hce_w₂ : ∀ a : A, countOn (evenBlock k) w₂ a =
            if a = c then countOn (evenBlock k) w c - 1
            else if a = a₀ then countOn (evenBlock k) w a₀ + 1
            else countOn (evenBlock k) w a := fun a => by
          rw [countOn_update_notMem _ _ hi1_notE, countOn_update_mem _ _ hi0_even, hw₁_0, hce_w₁]
          by_cases hac : a = c
          · subst hac; simp [hc_ne]
          · by_cases ha0 : a = a₀
            · subst ha0; simp [hac]
            · simp [hac, ha0]
        have hco_w₂ : ∀ a : A, countOn (oddBlock k) w₂ a =
            if a = c then countOn (oddBlock k) w c - 1
            else if a = a₀ then countOn (oddBlock k) w a₀ + 1
            else countOn (oddBlock k) w a := fun a => by
          rw [countOn_update_mem _ _ hi1_odd]
          have hval : Function.update w₁ i0 a₀ i1 = c := by
            rw [Function.update_of_ne h01.symm, hw₁_1]
          rw [hval, countOn_update_notMem _ _ hi0_notO, hco_w₁]
          by_cases hac : a = c
          · subst hac; simp [hc_ne]
          · by_cases ha0 : a = a₀
            · subst ha0; simp [hac]
            · simp [hac, ha0]
        have hnet_w₂ : ∀ a : A, netCount w₂ a = netCount w a := fun a => by
          simp only [netCount, hce_w₂, hco_w₂]
          by_cases hac : a = c
          · subst hac; simp only [ite_true]; omega
          · by_cases ha0 : a = a₀
            · subst ha0; simp only [hac, ite_false, ite_true]; omega
            · simp [hac, ha0]
        have hmatch_lt : matches_ w₂ < matches_ w := by
          dsimp [matches_]
          refine Finset.sum_lt_sum ?_ ⟨c, hc_mem, ?_⟩
          · intro a ha
            have ha0 : a ≠ a₀ := (Finset.mem_filter.mp ha).2
            rw [hce_w₂, hco_w₂]
            by_cases hac : a = c
            · subst hac; simp only [ite_true]; omega
            · simp [hac, ha0]
          · rw [hce_w₂, hco_w₂]; simp only [ite_true]; omega
        rcases ih w₂ (by omega) with ⟨w', hnet', hm', hpw'⟩
        exact ⟨w', fun a => (hnet' a).trans (hnet_w₂ a), hm', hpw'.trans (hpw₂.trans hpw₁)⟩
  rcases hreduce (matches_ u) u le_rfl with ⟨u', hu'_net, hu'_m0, hpu'⟩
  rcases hreduce (matches_ v) v le_rfl with ⟨v', hv'_net, hv'_m0, hpv'⟩
  have hnet_uv : ∀ a : A, netCount u' a = netCount v' a := fun a => by
    rw [hu'_net a, hv'_net a, h a]
  have hce_eq : ∀ a : A, countOn (evenBlock k) u' a = countOn (evenBlock k) v' a := by
    have hne_eq : ∀ a ≠ a₀,
        countOn (evenBlock k) u' a = countOn (evenBlock k) v' a ∧
        countOn (oddBlock k) u' a = countOn (oddBlock k) v' a := fun a ha0 => by
      have hmem : a ∈ Finset.univ.filter (· ≠ a₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩
      have hu0 := Finset.sum_eq_zero_iff.mp hu'_m0 a hmem
      have hv0 := Finset.sum_eq_zero_iff.mp hv'_m0 a hmem
      have hneta := hnet_uv a; simp only [netCount] at hneta; omega
    intro a
    by_cases ha0 : a = a₀
    · subst ha0
      have hsu := sum_countOn (evenBlock k) u'
      have hsv := sum_countOn (evenBlock k) v'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at hsu hsv
      have hrest : ∑ x ∈ Finset.univ.erase a₀, countOn (evenBlock k) u' x =
          ∑ x ∈ Finset.univ.erase a₀, countOn (evenBlock k) v' x :=
        Finset.sum_congr rfl fun x hx => (hne_eq x (Finset.ne_of_mem_erase hx)).1
      omega
    · exact (hne_eq a ha0).1
  have hco_eq : ∀ a : A, countOn (oddBlock k) u' a = countOn (oddBlock k) v' a := fun a => by
    have hneta := hnet_uv a; have := hce_eq a; simp only [netCount] at hneta; omega
  rw [oddBlock_eq_compl_evenBlock] at hco_eq
  rcases exists_perm_of_twoBlock_countOn_eq (evenBlock k) u' v' hce_eq hco_eq with
    ⟨π, hπ_mem, hπ_eq⟩
  have hπ_par : ∀ i : Fin (2 * k + 1), (π i).val % 2 = i.val % 2 := fun i => by
    have hi := hπ_mem i; simp only [evenBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  have hmin := congrArg (fun q : Polymorphism A B (2 * k + 1) => q.toFun u') (hp1 π hπ_par)
  change p.toFun (fun i => u' (π i)) = p.toFun u' at hmin
  have hfun : (fun i => u' (π i)) = v' := funext hπ_eq
  rw [hfun] at hmin
  rw [← hpu', ← hpv', hmin]

private theorem hom_of_isEmpty_of_aip {L : FirstOrder.Language} [L.IsRelational]
    {X A B : Type*} [Fintype X] [Fintype A] [L.Structure X] [L.Structure A] [L.Structure B]
    (hX : IsEmpty X) (w : AIPSolution L X A) (p₀ : Polymorphism (L := L) A B 1) :
    Nonempty (X →[L] B) := by
  refine ⟨{
    toFun := fun x => isEmptyElim x
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun {m} r x hx => ?_
  }⟩
  cases m with
  | zero =>
    have hsum := w.sum_rel r x hx
    have hne : ∃ t : Fin 0 → A, w.wRel r x hx t ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsum
    rcases hne with ⟨t, ht⟩
    have hrt : RelMap r t := by by_contra hnr; exact ht (w.support_rel r x hx t hnr)
    have hp := p₀.map_rel r (fun i _ => t i) (fun _ => hrt)
    have heq : ((fun x => isEmptyElim x) ∘ x) = fun i => p₀.toFun (fun _ => t i) := by
      funext i; exact Fin.elim0 i
    rwa [heq]
  | succ _ => exact isEmptyElim (x 0)

private theorem vocab_term_le_sum {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    {X : Type} [Fintype X] (F : ∀ {m : ℕ}, L.Relations m → (Fin m → X) → ℕ)
    {m : ℕ} (r : L.Relations m) (x : Fin m → X) :
    F r x ≤ ∑ y : Fin (v.symbol (v.symbol.symm ⟨m, r⟩)).1 → X,
      F (v.symbol (v.symbol.symm ⟨m, r⟩)).2 y := by
  have h : ∀ s : Σ n, L.Relations n, s = ⟨m, r⟩ →
      F r x ≤ ∑ y : Fin s.1 → X, F s.2 y := by
    intro s hs; subst hs
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  exact h _ (Equiv.apply_symm_apply _ _)

private theorem vocab_dvd_prod {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    {X : Type} [Fintype X] (F : ∀ {m : ℕ}, L.Relations m → (Fin m → X) → ℕ)
    {m : ℕ} (r : L.Relations m) (x : Fin m → X) :
    F r x ∣ ∏ i : Fin v.count, ∏ y : Fin (v.symbol i).1 → X, F (v.symbol i).2 y := by
  let idx := v.symbol.symm ⟨m, r⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem
    (fun i => ∏ y : Fin (v.symbol i).1 → X, F (v.symbol i).2 y) (Finset.mem_univ idx))
  have h : ∀ s : Σ n, L.Relations n, s = ⟨m, r⟩ →
      F r x ∣ ∏ y : Fin s.1 → X, F s.2 y := by
    intro s hs; subst hs
    exact Finset.dvd_prod_of_mem (fun y => F r y) (Finset.mem_univ x)
  exact h _ (Equiv.apply_symm_apply _ _)

/-! ### Algebraic characterization of `AIP` -/

/-- **Algebraic characterization of `AIP`** (Barto–Bulín–Krokhin–Opršal 2021): `AIP` solves
$\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ over a finite vocabulary `v` if and only if
$\mathrm{Pol}(\mathbf{A}, \mathbf{B})$ contains alternating polymorphisms of all odd arities. -/
theorem aipSolves_iff_exists_alternating {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A B : Type) [Fintype A] [L.Structure A] [L.Structure B] :
    AIPSolves v A B ↔
      ∀ k : ℕ, ∃ p : (polymorphismMinion (L := L) A B).carrier (2 * k + 1),
        (polymorphismMinion (L := L) A B).IsAlternating p := by
  classical
  constructor
  · intro hsol k
    let setoid : Setoid (Fin (2 * k + 1) → A) :=
      { r := fun u v => ∀ a : A, netCount u a = netCount v a
        iseqv := ⟨fun _ _ => rfl, fun h a => (h a).symm, fun h1 h2 a => (h1 a).trans (h2 a)⟩ }
    let Q := Quotient setoid
    let instL : L.Structure Q :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun r x =>
          ∃ M : Fin _ → Fin (2 * k + 1) → A,
            (∀ j : Fin (2 * k + 1), RelMap r (fun i => M i j)) ∧
            (∀ i, Quotient.mk setoid (M i) = x i) }
    let := instL
    have hw : AIPAccepts L Q A := by
      let wVar : Q → A → ℤ := fun q a =>
        Quotient.lift (fun u => netCount u a)
          (fun _ _ (h : ∀ a, netCount _ a = netCount _ a) => h a) q
      let wRel : ∀ {m : ℕ} (r : L.Relations m) (x : Fin m → Q), instL.RelMap r x →
          (Fin m → A) → ℤ := fun r x hx a =>
        let M := hx.choose
        (countOn (evenBlock k) (fun j i => M i j) a : ℤ) -
          (countOn (oddBlock k) (fun j i => M i j) a : ℤ)
      refine ⟨{
        wVar := wVar
        wRel := wRel
        sum_var := fun q => Quotient.inductionOn q fun u => sum_netCount u
        sum_rel := fun r x hx => by
          dsimp only [wRel]
          simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_countOn,
            card_evenBlock, card_oddBlock]
          omega
        support_rel := fun r x hx a hna => by
          dsimp only [wRel]
          have hM := hx.choose_spec.1
          have hz : ∀ S, countOn S (fun j i => hx.choose i j) a = 0 := fun S =>
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ hj =>
              hna (hj ▸ hM j))
          simp [hz]
        marginal := fun r x hx i c => by
          dsimp only [wRel, wVar]
          rw [← hx.choose_spec.2 i]
          rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
            countOn_marginal, countOn_marginal]; rfl
      }⟩
    rcases hsol.hom_of_accepts hw with ⟨h⟩
    let p : Polymorphism (L := L) A B (2 * k + 1) :=
      { toFun := fun u => h (Quotient.mk setoid u)
        map_rel := fun r M hM =>
          h.map_rel r (fun i => Quotient.mk setoid (M i)) ⟨M, hM, fun _ => rfl⟩ }
    refine ⟨p, (Minion.isAlternating_iff _ _).mpr ⟨fun π hπ => ?_, fun hk => ?_⟩⟩
    · apply Polymorphism.ext; funext u
      simp only [polymorphismMinion_minor_toFun, p]; congr 1; apply Quotient.sound; intro a
      simp only [netCount,
        countOn_comp_perm (evenBlock k) π (fun i => by simp [evenBlock, hπ i]) u a,
        countOn_comp_perm (oddBlock k) π (fun i => by simp [oddBlock, hπ i]) u a]
    · apply Polymorphism.ext; funext u
      simp only [polymorphismMinion_minor_toFun, p]; congr 1; apply Quotient.sound; intro a
      let i0 : Fin (2 * k + 1) := ⟨0, by omega⟩
      let i1 : Fin (2 * k + 1) := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by
        intro hEq; have := congrArg Fin.val hEq; dsimp [i0, i1] at this; omega
      let u0 := fun j => u (if j = i1 then i0 else j)
      let u1 := fun j => u (if j = i0 then i1 else j)
      have hi0E : i0 ∈ evenBlock k := by simp [evenBlock, i0]
      have hi1O : i1 ∈ oddBlock k := by simp [oddBlock, i1]
      have hi1_notE : i1 ∉ evenBlock k := by simp [evenBlock, i1]
      have hi0_notO : i0 ∉ oddBlock k := by simp [oddBlock, i0]
      have hu0_eq : u0 = Function.update u i1 (u i0) := by
        funext j; by_cases hj : j = i1 <;> simp [u0, hj]
      have hu1_eq : u1 = Function.update u i0 (u i1) := by
        funext j; by_cases hj : j = i0 <;> simp [u1, hj]
      have hE0 : countOn (evenBlock k) u0 a = countOn (evenBlock k) u a := by
        rw [hu0_eq]; exact countOn_update_notMem _ _ hi1_notE _ _
      have hO1 : countOn (oddBlock k) u1 a = countOn (oddBlock k) u a := by
        rw [hu1_eq]; exact countOn_update_notMem _ _ hi0_notO _ _
      have hO0 := countOn_update_mem (oddBlock k) u hi1O (u i0) a
      have hE1 := countOn_update_mem (evenBlock k) u hi0E (u i1) a
      have hpos0 : 0 < countOn (evenBlock k) u (u i0) :=
        Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨hi0E, rfl⟩⟩
      have hpos1 : 0 < countOn (oddBlock k) u (u i1) :=
        Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨hi1O, rfl⟩⟩
      change netCount u0 a = netCount u1 a
      dsimp only [netCount]
      rw [hE0, hO1, hu0_eq, hu1_eq, hO0, hE1]
      by_cases h1 : a = u i1 <;> by_cases h0 : a = u i0
      · subst h1; simp [h0]
      · subst h1; simp [h0]; omega
      · subst h0; simp [h1]; omega
      · simp [h1, h0]
  · intro halt a hwf
    dsimp only
    intro hacc
    let := v.decode a
    rcases hacc with ⟨w⟩
    by_cases hX : IsEmpty (Fin a.1)
    · rcases halt 0 with ⟨p₀, _⟩
      exact hom_of_isEmpty_of_aip hX w p₀
    · rw [not_isEmpty_iff] at hX
      rcases hX with ⟨x₀⟩
      have hA : Nonempty A := by
        by_contra hA; rw [not_nonempty_iff] at hA; have := w.sum_var x₀; simp at this
      have : Nonempty A := hA
      rcases hA with ⟨a₀⟩
      let negVar (x : Fin a.1) : ℕ := ∑ c : A, (-w.wVar x c).toNat
      let negRel (i : Fin v.count) : ℕ :=
        ∑ x : Fin (v.symbol i).1 → Fin a.1,
          if hx : RelMap (v.symbol i).2 x then
            ∑ t : Fin (v.symbol i).1 → A, (-w.wRel (v.symbol i).2 x hx t).toNat
          else 0
      let K : ℕ := (Finset.univ.sup negVar) + (Finset.univ.sup negRel)
      rcases halt K with ⟨p, hp⟩
      have hvar_tuple : ∀ x : Fin a.1, ∃ u : Fin (2 * K + 1) → A,
          ∀ c : A, netCount u c = w.wVar x c := by
        intro x
        have hNx : negVar x ≤ K :=
          (Finset.le_sup (f := negVar) (Finset.mem_univ x)).trans (Nat.le_add_right _ _)
        let ce : A → ℕ := fun c => (w.wVar x c).toNat + (if c = a₀ then K - negVar x else 0)
        let co : A → ℕ := fun c => (-w.wVar x c).toNat + (if c = a₀ then K - negVar x else 0)
        have hsum_pn : ((∑ c : A, (w.wVar x c).toNat : ℕ) : ℤ) - (negVar x : ℤ) = 1 := by
          dsimp [negVar]; rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
          have hpt : ∀ c, ((w.wVar x c).toNat : ℤ) - ((-w.wVar x c).toNat : ℤ) = w.wVar x c :=
            fun c => by omega
          simp_rw [hpt]; exact w.sum_var x
        have hsum_e : ∑ c : A, ce c = (evenBlock K).card := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a₀, card_evenBlock]
          simp only [Finset.mem_univ, ite_true]; omega
        have hsum_o : ∑ c : A, co c = (oddBlock K).card := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a₀, card_oddBlock]
          simp only [Finset.mem_univ, ite_true]; change negVar x + (K - negVar x) = K; omega
        rcases exists_tuple_with_counts (evenBlock K) ce hsum_e with ⟨ue, hue, _⟩
        rcases exists_tuple_with_counts (oddBlock K) co hsum_o with ⟨uo, huo, _⟩
        let u : Fin (2 * K + 1) → A := fun j => if j ∈ evenBlock K then ue j else uo j
        refine ⟨u, fun c => ?_⟩
        have hEu : countOn (evenBlock K) u c = ce c :=
          (countOn_congr_fun _ (fun j hj => by simp [u, hj]) c).trans (hue c)
        have hOu : countOn (oddBlock K) u c = co c :=
          (countOn_congr_fun _ (fun j hj => by
            have hne : j ∉ evenBlock K := by
              rw [oddBlock_eq_compl_evenBlock] at hj; exact Finset.mem_compl.mp hj
            simp [u, hne]) c).trans (huo c)
        simp only [netCount, hEu, hOu, ce, co]; omega
      choose ux hux using hvar_tuple
      refine ⟨{
        toFun := fun x => p.toFun (ux x)
        map_fun' := fun f => isEmptyElim f
        map_rel' := fun {m} r x hx => ?_
      }⟩
      have hNrel : ∑ t : Fin m → A, (-w.wRel r x hx t).toNat ≤ K := by
        let F : ∀ {n : ℕ}, L.Relations n → (Fin n → Fin a.1) → ℕ := fun r' y =>
          if hy : RelMap r' y then ∑ t : Fin _ → A, (-w.wRel r' y hy t).toNat else 0
        have h1 : F r x = ∑ t : Fin m → A, (-w.wRel r x hx t).toNat := by simp [F, hx]
        have h2 := vocab_term_le_sum v F r x
        rw [h1] at h2
        exact h2.trans ((Finset.le_sup (f := negRel) (Finset.mem_univ (v.symbol.symm ⟨m, r⟩))).trans
          (Nat.le_add_left _ _))
      have ht₀_ex : ∃ t₀ : Fin m → A, RelMap r t₀ := by
        have hsum := w.sum_rel r x hx
        by_contra hall; push Not at hall
        have h0 : ∀ t, w.wRel r x hx t = 0 := fun t => w.support_rel r x hx t (hall t)
        simp [h0] at hsum
      rcases ht₀_ex with ⟨t₀, ht₀⟩
      let Nrx : ℕ := ∑ t : Fin m → A, (-w.wRel r x hx t).toNat
      let ce : (Fin m → A) → ℕ := fun t =>
        (w.wRel r x hx t).toNat + (if t = t₀ then K - Nrx else 0)
      let co : (Fin m → A) → ℕ := fun t =>
        (-w.wRel r x hx t).toNat + (if t = t₀ then K - Nrx else 0)
      have hsum_pn : ((∑ t : Fin m → A, (w.wRel r x hx t).toNat : ℕ) : ℤ) - (Nrx : ℤ) = 1 := by
        dsimp [Nrx]; rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        have hpt : ∀ t, ((w.wRel r x hx t).toNat : ℤ) - ((-w.wRel r x hx t).toNat : ℤ) =
            w.wRel r x hx t := fun t => by omega
        simp_rw [hpt]; exact w.sum_rel r x hx
      have hsum_e : ∑ t : Fin m → A, ce t = (evenBlock K).card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ t₀, card_evenBlock]
        simp only [Finset.mem_univ, ite_true]; omega
      have hsum_o : ∑ t : Fin m → A, co t = (oddBlock K).card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ t₀, card_oddBlock]
        simp only [Finset.mem_univ, ite_true]; change Nrx + (K - Nrx) = K; omega
      rcases exists_tuple_with_counts (evenBlock K) ce hsum_e with ⟨te, hte, hte_pos⟩
      rcases exists_tuple_with_counts (oddBlock K) co hsum_o with ⟨to_, hto, hto_pos⟩
      let M : Fin m → Fin (2 * K + 1) → A := fun i j => if j ∈ evenBlock K then te j i else to_ j i
      have hM_cols : ∀ j : Fin (2 * K + 1), RelMap r (fun i => M i j) := by
        intro j
        by_cases hj : j ∈ evenBlock K
        · have h1 : (fun i => M i j) = te j := funext fun i => by simp [M, hj]
          rw [h1]; rcases hte_pos j hj with ⟨t, ht, hpos⟩; rw [ht]
          by_contra hnr
          have hw0 := w.support_rel r x hx t hnr
          dsimp [ce] at hpos; rw [hw0] at hpos
          by_cases htt : t = t₀
          · subst htt; exact hnr ht₀
          · simp [htt] at hpos
        · have h1 : (fun i => M i j) = to_ j := funext fun i => by simp [M, hj]
          rw [h1]
          have hjO : j ∈ oddBlock K := by
            rw [oddBlock_eq_compl_evenBlock]; exact Finset.mem_compl.mpr hj
          rcases hto_pos j hjO with ⟨t, ht, hpos⟩; rw [ht]
          by_contra hnr
          have hw0 := w.support_rel r x hx t hnr
          dsimp [co] at hpos; rw [hw0] at hpos
          by_cases htt : t = t₀
          · subst htt; exact hnr ht₀
          · simp [htt] at hpos
      have hM_rows : ∀ i : Fin m, p.toFun (M i) = p.toFun (ux (x i)) := fun i => by
        apply alternating_eq_of_netCount_eq hp
        intro c
        rw [hux (x i) c, ← w.marginal r x hx i c]
        have hE : countOn (evenBlock K) (M i) c =
            ∑ t ∈ Finset.univ.filter (fun t : Fin m → A => t i = c), ce t := by
          rw [countOn_congr_fun (evenBlock K) (v := fun j => te j i)
            (fun j hj => by simp [M, hj]) c, ← countOn_marginal (evenBlock K) te i c]
          exact Finset.sum_congr rfl fun t _ => hte t
        have hO : countOn (oddBlock K) (M i) c =
            ∑ t ∈ Finset.univ.filter (fun t : Fin m → A => t i = c), co t := by
          rw [countOn_congr_fun (oddBlock K) (v := fun j => to_ j i) (fun j hj => by
            have hne : j ∉ evenBlock K := by
              rw [oddBlock_eq_compl_evenBlock] at hj; exact Finset.mem_compl.mp hj
            simp [M, hne]) c, ← countOn_marginal (oddBlock K) to_ i c]
          exact Finset.sum_congr rfl fun t _ => hto t
        simp only [netCount, hE, hO, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [ce, co]; omega
      have hrel := p.map_rel r M hM_cols
      change RelMap r (fun i => p.toFun (ux (x i)))
      have hrow_eq : (fun i => p.toFun (ux (x i))) = (fun i => p.toFun (M i)) :=
        funext fun i => (hM_rows i).symm
      rwa [hrow_eq]

/-! ### Algebraic characterization of `BLP + AIP` -/

private theorem twoBlock_eq_of_countOn_eq {L : FirstOrder.Language} {A B : Type*}
    [DecidableEq A] [L.Structure A] [L.Structure B] {k : ℕ}
    {p : (polymorphismMinion (L := L) A B).carrier (2 * k + 1)}
    {B₁ : Finset (Fin (2 * k + 1))}
    (hperm : ∀ π : Equiv.Perm (Fin (2 * k + 1)),
      (∀ i, π i ∈ B₁ ↔ i ∈ B₁) → (polymorphismMinion (L := L) A B).minor (fun i => π i) p = p)
    {u v : Fin (2 * k + 1) → A}
    (h1 : ∀ a : A, countOn B₁ u a = countOn B₁ v a)
    (h2 : ∀ a : A, countOn B₁ᶜ u a = countOn B₁ᶜ v a) :
    p.toFun u = p.toFun v := by
  classical
  rcases exists_perm_of_twoBlock_countOn_eq B₁ u v h1 h2 with ⟨π, hπ_mem, hπ_eq⟩
  have hmin := congrArg (fun q : Polymorphism A B (2 * k + 1) => q.toFun u) (hperm π hπ_mem)
  change p.toFun (fun i => u (π i)) = p.toFun u at hmin
  have hfun : (fun i => u (π i)) = v := funext hπ_eq
  rw [hfun] at hmin
  exact hmin.symm

private theorem rat_mul_den_eq_nat {q : ℚ} (hq : 0 ≤ q) {D : ℕ} (hD : q.den ∣ D) :
    (((D / q.den : ℕ) * q.num.toNat : ℕ) : ℚ) = (D : ℚ) * q := by
  rcases hD with ⟨m, hm⟩
  have hdiv : D / q.den = m := by rw [hm, Nat.mul_div_cancel_left _ q.den_pos]
  have hnum_eq : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [Nat.cast_mul, hdiv, hnum_eq, hm, Nat.cast_mul]
  have hmul_den : (q.den : ℚ) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
  calc (m : ℚ) * (q.num : ℚ)
      = (m : ℚ) * ((q.den : ℚ) * q) := by rw [hmul_den]
    _ = (q.den : ℚ) * (m : ℚ) * q := by ring

/-- **Algebraic characterization of `BLP + AIP`** (Brakensiek–Guruswami–Wrochna–Živný 2020):
`BLP + AIP` solves $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ over a finite vocabulary `v` iff
$\mathrm{Pol}(\mathbf{A}, \mathbf{B})$ has $2$-block-symmetric polymorphisms of all odd arities. -/
theorem blpAipSolves_iff_exists_twoBlockSymmetric {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A B : Type) [Fintype A] [L.Structure A] [L.Structure B] :
    BLPAIPSolves v A B ↔
      ∀ k : ℕ, ∃ p : (polymorphismMinion (L := L) A B).carrier (2 * k + 1),
        (polymorphismMinion (L := L) A B).IsTwoBlockSymmetric p := by
  classical
  constructor
  · intro hsol k
    let B₁ : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun i => i.val ≤ k
    have hB₁_card : B₁.card = k + 1 := by
      have hbij : B₁ = Finset.univ.image (fun j : Fin (k + 1) =>
          (⟨j.val, by omega⟩ : Fin (2 * k + 1))) := by
        ext i
        simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; dsimp; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; simpa using this)
    have hB₂_card : B₁ᶜ.card = k := by
      have := Finset.card_add_card_compl B₁
      rw [Fintype.card_fin, hB₁_card] at this
      omega
    let setoid : Setoid (Fin (2 * k + 1) → A) :=
      { r := fun u v =>
          (∀ a : A, countOn B₁ u a = countOn B₁ v a) ∧
          (∀ a : A, countOn B₁ᶜ u a = countOn B₁ᶜ v a)
        iseqv :=
          ⟨fun _ => ⟨fun _ => rfl, fun _ => rfl⟩,
           fun h => ⟨fun a => (h.1 a).symm, fun a => (h.2 a).symm⟩,
           fun h1 h2 => ⟨fun a => (h1.1 a).trans (h2.1 a), fun a => (h1.2 a).trans (h2.2 a)⟩⟩ }
    let Q := Quotient setoid
    let instL : L.Structure Q :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun r x =>
          ∃ M : Fin _ → Fin (2 * k + 1) → A,
            (∀ j : Fin (2 * k + 1), RelMap r (fun i => M i j)) ∧
            (∀ i, Quotient.mk setoid (M i) = x i) }
    let := instL
    have h2k1_ne : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    have hw : BLPAIPAccepts L Q A := by
      let rVar : Q → A → ℚ := fun q a =>
        Quotient.lift
          (fun u => ((countOn B₁ u a + countOn B₁ᶜ u a : ℕ) : ℚ) / (2 * (k : ℚ) + 1))
          (fun _ _ (h : (∀ a, countOn B₁ _ a = countOn B₁ _ a) ∧
              (∀ a, countOn B₁ᶜ _ a = countOn B₁ᶜ _ a)) => by rw [h.1 a, h.2 a]) q
      let wVar : Q → A → ℤ := fun q a =>
        Quotient.lift (fun u => (countOn B₁ u a : ℤ) - (countOn B₁ᶜ u a : ℤ))
          (fun _ _ (h : (∀ a, countOn B₁ _ a = countOn B₁ _ a) ∧
              (∀ a, countOn B₁ᶜ _ a = countOn B₁ᶜ _ a)) => by rw [h.1 a, h.2 a]) q
      let rRel : ∀ {m : ℕ} (r : L.Relations m) (x : Fin m → Q), instL.RelMap r x →
          (Fin m → A) → ℚ := fun r x hx a =>
        let M := hx.choose
        ((countOn B₁ (fun j i => M i j) a + countOn B₁ᶜ (fun j i => M i j) a : ℕ) : ℚ) /
          (2 * (k : ℚ) + 1)
      let wRel : ∀ {m : ℕ} (r : L.Relations m) (x : Fin m → Q), instL.RelMap r x →
          (Fin m → A) → ℤ := fun r x hx a =>
        let M := hx.choose
        (countOn B₁ (fun j i => M i j) a : ℤ) - (countOn B₁ᶜ (fun j i => M i j) a : ℤ)
      refine ⟨{
        blp :=
          { rVar := rVar
            rRel := rRel
            nonneg_var := fun q a => Quotient.inductionOn q fun u =>
              div_nonneg (Nat.cast_nonneg _) (by positivity)
            nonneg_rel := fun r x hx a => by dsimp only [rRel]; positivity
            sum_var := fun q => Quotient.inductionOn q fun u => by
              change ∑ a : A, ((countOn B₁ u a + countOn B₁ᶜ u a : ℕ) : ℚ) / (2 * (k : ℚ) + 1) = 1
              rw [← Finset.sum_div]
              simp only [Nat.cast_add, Finset.sum_add_distrib, ← Nat.cast_sum, sum_countOn,
                hB₁_card, hB₂_card]
              have hnum : (k : ℚ) + (1 : ℚ) + (k : ℚ) = 2 * (k : ℚ) + 1 := by ring
              push_cast
              rw [hnum, div_self h2k1_ne]
            sum_rel := fun r x hx => by
              dsimp only [rRel]; rw [← Finset.sum_div]
              simp only [Nat.cast_add, Finset.sum_add_distrib, ← Nat.cast_sum, sum_countOn,
                hB₁_card, hB₂_card]
              have hnum : (k : ℚ) + (1 : ℚ) + (k : ℚ) = 2 * (k : ℚ) + 1 := by ring
              push_cast
              rw [hnum, div_self h2k1_ne]
            support_rel := fun r x hx a hna => by
              dsimp only [rRel]
              have hz : ∀ S, countOn S (fun j i => hx.choose i j) a = 0 := fun S =>
                Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ hj =>
                  hna (hj ▸ hx.choose_spec.1 j))
              simp [hz]
            marginal := fun r x hx i c => by
              dsimp only [rRel, rVar]
              rw [← hx.choose_spec.2 i, ← Finset.sum_div]; congr 1
              simp only [Nat.cast_add, Finset.sum_add_distrib, ← Nat.cast_sum]
              rw [countOn_marginal, countOn_marginal] }
        aip :=
          { wVar := wVar
            wRel := wRel
            sum_var := fun q => Quotient.inductionOn q fun u => by
              change ∑ a : A, ((countOn B₁ u a : ℤ) - (countOn B₁ᶜ u a : ℤ)) = 1
              simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_countOn,
                hB₁_card, hB₂_card]; omega
            sum_rel := fun r x hx => by
              dsimp only [wRel]
              simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_countOn,
                hB₁_card, hB₂_card]; omega
            support_rel := fun r x hx a hna => by
              dsimp only [wRel]
              have hz : ∀ S, countOn S (fun j i => hx.choose i j) a = 0 := fun S =>
                Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ hj =>
                  hna (hj ▸ hx.choose_spec.1 j))
              simp [hz]
            marginal := fun r x hx i c => by
              dsimp only [wRel, wVar]
              rw [← hx.choose_spec.2 i, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
                countOn_marginal, countOn_marginal]; rfl }
        refine_var := fun q a => Quotient.inductionOn q fun u h0 => by
          change ((countOn B₁ u a + countOn B₁ᶜ u a : ℕ) : ℚ) / (2 * (k : ℚ) + 1) = 0 at h0
          rw [div_eq_zero_iff] at h0
          have hsum0 : countOn B₁ u a + countOn B₁ᶜ u a = 0 := by
            exact_mod_cast h0.resolve_right h2k1_ne
          change (countOn B₁ u a : ℤ) - (countOn B₁ᶜ u a : ℤ) = 0; omega
        refine_rel := fun r x hx a h0 => by
          dsimp only [rRel] at h0; dsimp only [wRel]
          rw [div_eq_zero_iff] at h0
          have hsum0 : countOn B₁ (fun j i => hx.choose i j) a +
              countOn B₁ᶜ (fun j i => hx.choose i j) a = 0 := by
            exact_mod_cast h0.resolve_right h2k1_ne
          omega
      }⟩
    rcases hsol.hom_of_accepts hw with ⟨h⟩
    let p : Polymorphism (L := L) A B (2 * k + 1) :=
      { toFun := fun u => h (Quotient.mk setoid u)
        map_rel := fun r M hM =>
          h.map_rel r (fun i => Quotient.mk setoid (M i)) ⟨M, hM, fun _ => rfl⟩ }
    refine ⟨p, (Minion.isTwoBlockSymmetric_iff _ _).mpr ⟨B₁, hB₁_card, fun π hπ => ?_⟩⟩
    apply Polymorphism.ext; funext u
    simp only [polymorphismMinion_minor_toFun, p]; congr 1; apply Quotient.sound
    exact ⟨fun a => countOn_comp_perm B₁ π hπ u a,
      fun a => countOn_comp_perm B₁ᶜ π (fun i => by simp [hπ i]) u a⟩
  · intro h2bs a hwf
    dsimp only
    intro hacc
    let := v.decode a
    rcases hacc with ⟨⟨r, w, hrv, hrr⟩⟩
    by_cases hX : IsEmpty (Fin a.1)
    · rcases h2bs 0 with ⟨p₀, _⟩
      exact hom_of_isEmpty_of_aip hX w p₀
    · rw [not_isEmpty_iff] at hX
      rcases hX with ⟨x₀⟩
      have hA : Nonempty A := by
        by_contra hA; rw [not_nonempty_iff] at hA; have := w.sum_var x₀; simp at this
      have : Nonempty A := hA
      rcases hA with ⟨a₀⟩
      let denVar : ℕ := ∏ x : Fin a.1, ∏ c : A, (r.rVar x c).den
      let Fden : ∀ {n : ℕ}, L.Relations n → (Fin n → Fin a.1) → ℕ := fun r' y =>
        if hy : RelMap r' y then ∏ t : Fin _ → A, (r.rRel r' y hy t).den else 1
      let denRel : ℕ :=
        ∏ i : Fin v.count, ∏ y : Fin (v.symbol i).1 → Fin a.1, Fden (v.symbol i).2 y
      let D : ℕ := denVar * denRel
      have hprod_pos : ∀ {ι : Type} [Fintype ι] (f : ι → ℕ), (∀ i, 0 < f i) → 0 < ∏ i : ι, f i := by
        intro ι _ f hf
        have haux : ∀ S : Finset ι, 0 < S.prod f := fun S => by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih => rw [Finset.prod_insert hx]; exact Nat.mul_pos (hf x) ih
        exact haux Finset.univ
      have hD_pos : 0 < D := by
        refine Nat.mul_pos
          (hprod_pos (fun x => ∏ c : A, (r.rVar x c).den)
            fun _ => hprod_pos _ fun _ => Rat.den_pos _)
          (hprod_pos (ι := Fin v.count)
            (fun i => ∏ y : Fin (v.symbol i).1 → Fin a.1, Fden (v.symbol i).2 y) fun i =>
            hprod_pos (ι := Fin (v.symbol i).1 → Fin a.1)
              (fun y => Fden (v.symbol i).2 y) fun y => ?_)
        dsimp only [Fden]
        split_ifs
        · exact hprod_pos _ fun _ => Rat.den_pos _
        · norm_num
      have hdvd_var : ∀ (x : Fin a.1) (c : A), (r.rVar x c).den ∣ D := fun x c =>
        dvd_mul_of_dvd_left
          ((Finset.dvd_prod_of_mem (fun c => (r.rVar x c).den) (Finset.mem_univ c)).trans
            (Finset.dvd_prod_of_mem (fun x => ∏ c : A, (r.rVar x c).den) (Finset.mem_univ x))) _
      let absVar (x : Fin a.1) : ℕ := ∑ c : A, (w.wVar x c).natAbs
      let Fabs : ∀ {n : ℕ}, L.Relations n → (Fin n → Fin a.1) → ℕ := fun r' y =>
        if hy : RelMap r' y then ∑ t : Fin _ → A, (w.wRel r' y hy t).natAbs else 0
      let absRel (i : Fin v.count) : ℕ :=
        ∑ y : Fin (v.symbol i).1 → Fin a.1, Fabs (v.symbol i).2 y
      let M : ℕ := (Finset.univ.sup absVar) + (Finset.univ.sup absRel) + 1
      have hM_var : ∀ (x : Fin a.1) (c : A), (w.wVar x c).natAbs ≤ M := fun x c =>
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
          (Finset.le_sup (f := absVar) (Finset.mem_univ x))).trans (by omega)
      let K : ℕ := M * D
      rcases h2bs K with ⟨p, hp⟩
      rcases (Minion.isTwoBlockSymmetric_iff _ _).mp hp with ⟨B₁, hB₁_card, hperm⟩
      have hB₂_card : B₁ᶜ.card = K := by
        have := Finset.card_add_card_compl B₁; rw [Fintype.card_fin, hB₁_card] at this; omega
      let nVar (x : Fin a.1) (c : A) : ℕ := (D / (r.rVar x c).den) * (r.rVar x c).num.toNat
      have hnVar_rat : ∀ x c, (nVar x c : ℚ) = (D : ℚ) * r.rVar x c := fun x c =>
        rat_mul_den_eq_nat (r.nonneg_var x c) (hdvd_var x c)
      have hnVar_sum : ∀ x, ∑ c : A, nVar x c = D := fun x => by
        have hq : (∑ c : A, (nVar x c : ℚ)) = (D : ℚ) := by
          simp_rw [hnVar_rat, ← Finset.mul_sum, r.sum_var x, mul_one]
        exact_mod_cast (by simpa [Nat.cast_sum] using hq : ((∑ c : A, nVar x c : ℕ) : ℚ) = (D : ℚ))
      have hnVar_zero : ∀ x c, nVar x c = 0 → w.wVar x c = 0 := fun x c h0 => by
        apply hrv x c
        have hq := hnVar_rat x c; rw [h0, Nat.cast_zero] at hq
        exact (mul_eq_zero.mp hq.symm).resolve_left (by exact_mod_cast hD_pos.ne')
      have hmk : ∀ {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
          (n : β → ℕ) (z : β → ℤ),
          ∑ b, n b = D → ∑ b, z b = 1 → (∀ b, n b = 0 → z b = 0) → (∀ b, (z b).natAbs ≤ M) →
          ∃ u1 u2 : Fin (2 * K + 1) → β,
            (∀ b, (countOn B₁ u1 b : ℤ) = (M * n b : ℤ) + z b) ∧
            (∀ b, countOn B₁ᶜ u2 b = M * n b) ∧
            (∀ j ∈ B₁, 0 < n (u1 j)) ∧ (∀ j ∈ B₁ᶜ, 0 < n (u2 j)) := by
        intro β _ _ _ n z hns hzs hn0 hzm
        let c1 : β → ℕ := fun b => ((M * n b : ℤ) + z b).toNat
        let c2 : β → ℕ := fun b => M * n b
        have hc1 : ∀ b, (c1 b : ℤ) = (M * n b : ℤ) + z b := fun b => by
          dsimp [c1]; apply Int.toNat_of_nonneg
          by_cases h0 : n b = 0
          · rw [h0, hn0 b h0]; simp
          · have : 1 ≤ n b := Nat.pos_of_ne_zero h0
            have := hzm b; have : (M : ℤ) ≤ (M : ℤ) * (n b : ℤ) := by nlinarith
            have : -(M : ℤ) ≤ z b := by rcases Int.natAbs_eq (z b) with h | h <;> omega
            linarith
        have hs1 : ∑ b, c1 b = B₁.card := by
          rw [hB₁_card]
          have hz : ((∑ b, c1 b : ℕ) : ℤ) = (K + 1 : ℤ) := by
            rw [Nat.cast_sum]; simp_rw [hc1]
            rw [Finset.sum_add_distrib, hzs, ← Finset.mul_sum, ← Nat.cast_sum, hns]
            dsimp [K]
          exact_mod_cast hz
        have hs2 : ∑ b, c2 b = B₁ᶜ.card := by
          rw [hB₂_card]; dsimp [c2, K]; rw [← Finset.mul_sum, hns]
        rcases exists_tuple_with_counts B₁ c1 hs1 with ⟨u1, hu1, hu1p⟩
        rcases exists_tuple_with_counts B₁ᶜ c2 hs2 with ⟨u2, hu2, hu2p⟩
        refine ⟨u1, u2, fun b => by rw [hu1, hc1], hu2, fun j hj => ?_, fun j hj => ?_⟩
        · rcases hu1p j hj with ⟨b, hb, hp⟩; rw [hb]; by_contra h0
          have hn0' : n b = 0 := by omega
          have := hc1 b; rw [hn0', hn0 b hn0'] at this; omega
        · rcases hu2p j hj with ⟨b, hb, hp⟩; rw [hb]; dsimp [c2] at hp
          exact Nat.pos_of_mul_pos_left hp
      have hvar_tuple : ∀ x : Fin a.1, ∃ u : Fin (2 * K + 1) → A,
          (∀ c : A, (countOn B₁ u c : ℤ) = (M * nVar x c : ℤ) + w.wVar x c) ∧
          (∀ c : A, countOn B₁ᶜ u c = M * nVar x c) := fun x => by
        rcases hmk (nVar x) (w.wVar x) (hnVar_sum x) (w.sum_var x)
          (hnVar_zero x) (hM_var x) with ⟨u1, u2, hu1, hu2, _, _⟩
        let u : Fin (2 * K + 1) → A := fun j => if j ∈ B₁ then u1 j else u2 j
        exact ⟨u,
          fun c => by rw [countOn_congr_fun B₁ (v := u1) (fun j hj => by simp [u, hj]) c, hu1],
          fun c => by rw [countOn_congr_fun B₁ᶜ (v := u2) (fun j hj => by
            simp [u, Finset.mem_compl.mp hj]) c, hu2]⟩
      choose ux hux1 hux2 using hvar_tuple
      refine ⟨{
        toFun := fun x => p.toFun (ux x)
        map_fun' := fun f => isEmptyElim f
        map_rel' := fun {m} rel x hx => ?_
      }⟩
      have hdvd_r : ∀ t : Fin m → A, (r.rRel rel x hx t).den ∣ D := fun t => by
        have h1 : (r.rRel rel x hx t).den ∣ Fden rel x := by
          simp only [Fden, hx, dite_true]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
        exact dvd_mul_of_dvd_right (dvd_trans h1 (vocab_dvd_prod v Fden rel x)) _
      have hM_r : ∀ t : Fin m → A, (w.wRel rel x hx t).natAbs ≤ M := fun t => by
        have h1 : (w.wRel rel x hx t).natAbs ≤ Fabs rel x := by
          simp only [Fabs, hx, dite_true]
          exact Finset.single_le_sum (f := fun t => (w.wRel rel x hx t).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        exact ((h1.trans (vocab_term_le_sum v Fabs rel x)).trans
          (Finset.le_sup (f := absRel) (Finset.mem_univ (v.symbol.symm ⟨m, rel⟩)))).trans
            (by omega)
      let nRel (t : Fin m → A) : ℕ :=
        (D / (r.rRel rel x hx t).den) * (r.rRel rel x hx t).num.toNat
      have hnRel_rat : ∀ t, (nRel t : ℚ) = (D : ℚ) * r.rRel rel x hx t := fun t =>
        rat_mul_den_eq_nat (r.nonneg_rel rel x hx t) (hdvd_r t)
      have hnRel_sum : ∑ t : Fin m → A, nRel t = D := by
        have hq : (∑ t : Fin m → A, (nRel t : ℚ)) = (D : ℚ) := by
          simp_rw [hnRel_rat, ← Finset.mul_sum, r.sum_rel rel x hx, mul_one]
        exact_mod_cast (by simpa [Nat.cast_sum] using hq :
          ((∑ t : Fin m → A, nRel t : ℕ) : ℚ) = (D : ℚ))
      have hnRel_zero : ∀ t, nRel t = 0 → w.wRel rel x hx t = 0 := fun t h0 => by
        apply hrr rel x hx t
        have hq := hnRel_rat t; rw [h0, Nat.cast_zero] at hq
        exact (mul_eq_zero.mp hq.symm).resolve_left (by exact_mod_cast hD_pos.ne')
      have hnRel_supp : ∀ t, ¬ RelMap rel t → nRel t = 0 := fun t hnt => by
        have hq := hnRel_rat t; rw [r.support_rel rel x hx t hnt, mul_zero] at hq
        exact_mod_cast hq
      rcases hmk nRel (w.wRel rel x hx) hnRel_sum (w.sum_rel rel x hx)
        hnRel_zero hM_r with ⟨t1, t2, ht1, ht2, ht1p, ht2p⟩
      let Mat : Fin m → Fin (2 * K + 1) → A := fun i j => if j ∈ B₁ then t1 j i else t2 j i
      have hMat_cols : ∀ j : Fin (2 * K + 1), RelMap rel (fun i => Mat i j) := fun j => by
        by_cases hj : j ∈ B₁
        · have h1 : (fun i => Mat i j) = t1 j := funext fun i => by simp [Mat, hj]
          rw [h1]; by_contra hnr; have := ht1p j hj; rw [hnRel_supp _ hnr] at this; omega
        · have h1 : (fun i => Mat i j) = t2 j := funext fun i => by simp [Mat, hj]
          rw [h1]; by_contra hnr
          have := ht2p j (Finset.mem_compl.mpr hj); rw [hnRel_supp _ hnr] at this; omega
      have hMat_rows : ∀ i : Fin m, p.toFun (Mat i) = p.toFun (ux (x i)) := fun i => by
        have hnm : ∀ c : A,
            ∑ t ∈ Finset.univ.filter (fun t : Fin m → A => t i = c), nRel t = nVar (x i) c :=
          fun c => by
            have hq : (∑ t ∈ Finset.univ.filter (fun t : Fin m → A => t i = c), (nRel t : ℚ)) =
                (nVar (x i) c : ℚ) := by
              simp_rw [hnRel_rat, ← Finset.mul_sum, r.marginal rel x hx i c, hnVar_rat]
            exact_mod_cast (by simpa [Nat.cast_sum] using hq :
              ((∑ t ∈ Finset.univ.filter (fun t : Fin m → A => t i = c), nRel t : ℕ) : ℚ) =
                (nVar (x i) c : ℚ))
        apply twoBlock_eq_of_countOn_eq hperm
        · intro c
          have hz : (countOn B₁ (Mat i) c : ℤ) = (countOn B₁ (ux (x i)) c : ℤ) := by
            rw [countOn_congr_fun B₁ (v := fun j => t1 j i) (fun j hj => by simp [Mat, hj]) c,
              ← countOn_marginal B₁ t1 i c, Nat.cast_sum]
            simp_rw [ht1]
            rw [Finset.sum_add_distrib, w.marginal rel x hx i c, ← Finset.mul_sum, ← Nat.cast_sum,
              hnm c, hux1 (x i) c]
          exact_mod_cast hz
        · intro c
          rw [countOn_congr_fun B₁ᶜ (v := fun j => t2 j i) (fun j hj => by
              simp [Mat, Finset.mem_compl.mp hj]) c, ← countOn_marginal B₁ᶜ t2 i c]
          simp_rw [ht2]
          rw [← Finset.mul_sum, hnm c, hux2 (x i) c]
      have hrel := p.map_rel rel Mat hMat_cols
      change RelMap rel (fun i => p.toFun (ux (x i)))
      have hrow_eq : (fun i => p.toFun (ux (x i))) = (fun i => p.toFun (Mat i)) :=
        funext fun i => (hMat_rows i).symm
      rwa [hrow_eq]

/-- `BLP + AIP` solves every template solved by `AIP`. -/
theorem aipSolves_imp_blpAipSolves {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {v : Vocabulary L} {A B : Type} [Fintype A] [L.Structure A] [L.Structure B]
    (h : AIPSolves v A B) : BLPAIPSolves v A B :=
  (blpAipSolves_iff_exists_twoBlockSymmetric v A B).mpr fun k => by
    rcases (aipSolves_iff_exists_alternating v A B).mp h k with ⟨p, hp⟩
    exact ⟨p, hp.isTwoBlockSymmetric⟩

end PCSP

end Computability

end PaperLib
