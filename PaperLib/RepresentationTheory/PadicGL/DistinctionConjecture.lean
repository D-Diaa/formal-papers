module

public import PaperLib.RepresentationTheory.PadicGL.Defs

/-!
# Odd Tempered Symplectic Distinction Conjecture for `p`-Adic General Linear Groups

Formalization of the **Odd Tempered Symplectic Distinction Conjecture** for
$(\mathrm{GL}_{2n+1}(F), \mathrm{Sp}_{2n}(F))$ over a non-Archimedean local field $F$, together
with its half-block induction predicate, rank decomposition, and conditional equivalence.

## Main declarations

* `PadicGL.IsInducedFromHalfBlocks`, `PadicGL.isInducedFromHalfBlocks_def`,
  `PadicGL.isInducedFromHalfBlocks_iff`, `PadicGL.isInducedFromHalfBlocks_congr`,
  `PadicGL.isInducedFromHalfBlocks_of_parabolicInd`, `PadicGL.IsInducedFromHalfBlocks.isSmooth`:
  half-block parabolic induction $\pi \simeq \sigma_1 \times \sigma_2$.
* `PadicGL.OddTemperedSymplecticDistinctionAt`, `PadicGL.oddTemperedSymplecticDistinctionAt_def`,
  `PadicGL.oddTemperedSymplecticDistinctionAt_iff`:
  rank-$n$ necessity for $\mathrm{Sp}_{2n}(F)$-distinguished irreducible tempered representations.
* `PadicGL.OddTemperedSymplecticDistinctionConjecture`,
  `PadicGL.oddTemperedSymplecticDistinctionConjecture_def`,
  `PadicGL.oddTemperedSymplecticDistinctionConjecture_iff`,
  `PadicGL.OddTemperedSymplecticDistinctionAllRanks`,
  `PadicGL.oddTemperedSymplecticDistinctionAllRanks_def`,
  `PadicGL.oddTemperedSymplecticDistinctionAllRanks_iff_forall`,
  `PadicGL.oddTemperedSymplecticDistinctionAllRanks_iff`:
  open conjecture ($n \ge 3$), all-ranks form ($n \ge 1$), and rank-$1, 2$ vs. $n \ge 3$ splitting.
* `PadicGL.OddTemperedSymplecticDistinctionAt.distinguished_iff_of_sufficient`,
  `PadicGL.OddTemperedSymplecticDistinctionConjecture.distinguished_iff_of_sufficient`,
  `PadicGL.OddTemperedSymplecticDistinctionAllRanks.distinguished_iff_of_sufficient`:
  conditional characterizations under sufficiency of half-block parabolic induction.
-/

namespace PadicGL

open PaperLib.ZelevinskyLanglands

universe u

section DistinctionConjecture
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A representation $\pi$ of $\mathrm{GL}_{2n+1}(F)$ is **induced from half-blocks** if there
exist smooth irreducible tempered representations $\sigma_1$ of $\mathrm{GL}_n(F)$ and $\sigma_2$
of $\mathrm{GL}_{n+1}(F)$ (with carriers in `Type u`) such that
$\pi \simeq \sigma_1 \times \sigma_2$ via $\mathrm{GL}_{2n+1}(F) \simeq \mathrm{GL}_{n+(n+1)}(F)$.
-/
@[expose] public def IsInducedFromHalfBlocks (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (2 * n + 1)) F) V) : Prop :=
  ∃ (σ₁ : SmoothGLRep F n) (σ₂ : SmoothGLRep F (n + 1)),
    (σ₁.1.rep.IsIrreducible ∧ IsTempered σ₁.1.rep) ∧
    (σ₂.1.rep.IsIrreducible ∧ IsTempered σ₂.1.rep) ∧
    Nonempty (π.Equiv ((parabolicInd σ₁.1.rep σ₂.1.rep).comp
      (glCastEquiv (show 2 * n + 1 = n + (n + 1) by omega)).toMonoidHom))

public lemma isInducedFromHalfBlocks_def (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (2 * n + 1)) F) V) :
    IsInducedFromHalfBlocks F n π =
      (∃ (σ₁ : SmoothGLRep F n) (σ₂ : SmoothGLRep F (n + 1)),
        (σ₁.1.rep.IsIrreducible ∧ IsTempered σ₁.1.rep) ∧
        (σ₂.1.rep.IsIrreducible ∧ IsTempered σ₂.1.rep) ∧
        Nonempty (π.Equiv ((parabolicInd σ₁.1.rep σ₂.1.rep).comp
          (glCastEquiv (show 2 * n + 1 = n + (n + 1) by omega)).toMonoidHom))) := rfl

public theorem isInducedFromHalfBlocks_iff (n : ℕ) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (2 * n + 1)) F) V) :
    IsInducedFromHalfBlocks F n π ↔
      ∃ (σ₁ : SmoothGLRep F n) (σ₂ : SmoothGLRep F (n + 1)),
        (σ₁.1.rep.IsIrreducible ∧ IsTempered σ₁.1.rep) ∧
        (σ₂.1.rep.IsIrreducible ∧ IsTempered σ₂.1.rep) ∧
        Nonempty (π.Equiv ((parabolicInd σ₁.1.rep σ₂.1.rep).comp
          (glCastEquiv (show 2 * n + 1 = n + (n + 1) by omega)).toMonoidHom)) := Iff.rfl

variable {F} in
/-- Being induced from half-blocks is invariant under equivalences of representations. -/
public theorem isInducedFromHalfBlocks_congr {n : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ (GL (Fin (2 * n + 1)) F) V}
    {π₂ : Representation ℂ (GL (Fin (2 * n + 1)) F) W} (e : π₁.Equiv π₂) :
    IsInducedFromHalfBlocks F n π₁ ↔ IsInducedFromHalfBlocks F n π₂ := by
  constructor
  · rintro ⟨σ₁, σ₂, h₁, h₂, ⟨e'⟩⟩
    exact ⟨σ₁, σ₂, h₁, h₂, ⟨e.symm.trans e'⟩⟩
  · rintro ⟨σ₁, σ₂, h₁, h₂, ⟨e'⟩⟩
    exact ⟨σ₁, σ₂, h₁, h₂, ⟨e.trans e'⟩⟩

variable {F} in
/-- Any normalized parabolic induction $\sigma_1 \times \sigma_2$ of irreducible tempered
representations $\sigma_1$ of $\mathrm{GL}_n(F)$ and $\sigma_2$ of $\mathrm{GL}_{n+1}(F)$
(with carriers in `Type u`) satisfies `IsInducedFromHalfBlocks`. -/
public theorem isInducedFromHalfBlocks_of_parabolicInd {n : ℕ} {V₁ V₂ : Type u}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin n) F) V₁}
    {σ₂ : Representation ℂ (GL (Fin (n + 1)) F) V₂}
    (h₁ : σ₁.IsIrreducible ∧ IsTempered σ₁)
    (h₂ : σ₂.IsIrreducible ∧ IsTempered σ₂) :
    IsInducedFromHalfBlocks F n
      ((parabolicInd σ₁ σ₂).comp
        (glCastEquiv (show 2 * n + 1 = n + (n + 1) by omega)).toMonoidHom) :=
  ⟨⟨⟨V₁, inferInstance, inferInstance, σ₁⟩, h₁.2.1⟩,
   ⟨⟨V₂, inferInstance, inferInstance, σ₂⟩, h₂.2.1⟩,
   h₁, h₂, ⟨Representation.Equiv.refl _⟩⟩

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem continuous_glCastEquiv {m n : ℕ} (h : m = n) :
    Continuous (glCastEquiv (F := F) h) := by
  subst h
  have hid : (glCastEquiv (F := F) rfl : GL (Fin m) F → GL (Fin m) F) = id := by
    funext g; apply Units.ext; ext i j
    change ((Equiv.reindexGL (finCongr rfl) F g : Matrix (Fin m) (Fin m) F) i j) = g.val i j
    simp
  rw [hid]; exact continuous_id

variable {F} in
/-- Every representation of $\mathrm{GL}_{2n+1}(F)$ induced from half-blocks is smooth. -/
public theorem IsInducedFromHalfBlocks.isSmooth {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin (2 * n + 1)) F) V}
    (h : IsInducedFromHalfBlocks F n π) : π.IsSmooth := by
  obtain ⟨σ₁, σ₂, _, _, ⟨e⟩⟩ := h
  rw [e.isSmooth_iff, Representation.isSmooth_iff]
  intro v
  obtain ⟨U, hU⟩ :=
    Representation.isSmooth_iff.mp (isSmooth_parabolicInd σ₁.1.rep σ₂.1.rep) v
  exact ⟨U.comap (glCastEquiv (show 2 * n + 1 = n + (n + 1) by omega)).toMonoidHom
      (continuous_glCastEquiv F (by omega)),
    fun g hg ↦ hU (glCastEquiv (show 2 * n + 1 = n + (n + 1) by omega) g) hg⟩

/-- Rank-$n$ necessity for odd tempered symplectic distinction: every $\mathrm{Sp}_{2n}(F)$-
distinguished smooth irreducible tempered representation of $\mathrm{GL}_{2n+1}(F)$ is induced
from half-blocks. -/
@[expose] public def OddTemperedSymplecticDistinctionAt (n : ℕ) : Prop :=
  ∀ π : SmoothGLRep F (2 * n + 1),
    π.1.rep.IsIrreducible ∧ IsTempered π.1.rep →
    IsTrivDistinguished (antiDiagSymplecticOdd F n) π.1.rep →
    IsInducedFromHalfBlocks F n π.1.rep

public lemma oddTemperedSymplecticDistinctionAt_def (n : ℕ) :
    OddTemperedSymplecticDistinctionAt F n =
      (∀ π : SmoothGLRep F (2 * n + 1),
        π.1.rep.IsIrreducible ∧ IsTempered π.1.rep →
        IsTrivDistinguished (antiDiagSymplecticOdd F n) π.1.rep →
        IsInducedFromHalfBlocks F n π.1.rep) := rfl

public theorem oddTemperedSymplecticDistinctionAt_iff (n : ℕ) :
    OddTemperedSymplecticDistinctionAt F n ↔
      ∀ π : SmoothGLRep F (2 * n + 1),
        π.1.rep.IsIrreducible ∧ IsTempered π.1.rep →
        IsTrivDistinguished (antiDiagSymplecticOdd F n) π.1.rep →
        IsInducedFromHalfBlocks F n π.1.rep := Iff.rfl

/-- The **Odd Tempered Symplectic Distinction Conjecture** for $n \ge 3$: every
$\mathrm{Sp}_{2n}(F)$-distinguished smooth irreducible tempered representation of
$\mathrm{GL}_{2n+1}(F)$ is induced from half-blocks. -/
@[expose] public def OddTemperedSymplecticDistinctionConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → OddTemperedSymplecticDistinctionAt F n

public lemma oddTemperedSymplecticDistinctionConjecture_def :
    OddTemperedSymplecticDistinctionConjecture F =
      (∀ n : ℕ, 3 ≤ n → OddTemperedSymplecticDistinctionAt F n) := rfl

public theorem oddTemperedSymplecticDistinctionConjecture_iff :
    OddTemperedSymplecticDistinctionConjecture F ↔
      ∀ n : ℕ, 3 ≤ n → OddTemperedSymplecticDistinctionAt F n := Iff.rfl

/-- All-ranks form ($n \ge 1$) of the odd tempered symplectic distinction necessity statement. -/
@[expose] public def OddTemperedSymplecticDistinctionAllRanks : Prop :=
  ∀ n : ℕ, 1 ≤ n → OddTemperedSymplecticDistinctionAt F n

public lemma oddTemperedSymplecticDistinctionAllRanks_def :
    OddTemperedSymplecticDistinctionAllRanks F =
      (∀ n : ℕ, 1 ≤ n → OddTemperedSymplecticDistinctionAt F n) := rfl

public theorem oddTemperedSymplecticDistinctionAllRanks_iff_forall :
    OddTemperedSymplecticDistinctionAllRanks F ↔
      ∀ n : ℕ, 1 ≤ n → OddTemperedSymplecticDistinctionAt F n := Iff.rfl

/-- Decomposition of the all-ranks ($n \ge 1$) necessity statement into $n = 1$, $n = 2$, and
the open conjecture for $n \ge 3$. -/
public theorem oddTemperedSymplecticDistinctionAllRanks_iff :
    OddTemperedSymplecticDistinctionAllRanks F ↔
      OddTemperedSymplecticDistinctionAt F 1 ∧
      OddTemperedSymplecticDistinctionAt F 2 ∧
      OddTemperedSymplecticDistinctionConjecture F := by
  refine ⟨fun h ↦ ⟨h 1 (by omega), h 2 (by omega), fun n hn ↦ h n (by omega)⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ n hn
  by_cases hn1 : n = 1
  · subst hn1; exact h1
  · by_cases hn2 : n = 2
    · subst hn2; exact h2
    · exact h3 n (by omega)

end DistinctionConjecture

section Conditional
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Rank-$n$ conditional characterization of $\mathrm{Sp}_{2n}(F)$-distinction under necessity
at rank $n$ and sufficiency of half-block parabolic induction. -/
public theorem OddTemperedSymplecticDistinctionAt.distinguished_iff_of_sufficient {n : ℕ}
    (hnec : OddTemperedSymplecticDistinctionAt F n)
    (hsuff : ∀ (σ₁ : SmoothGLRep F n) (σ₂ : SmoothGLRep F (n + 1)),
      (σ₁.1.rep.IsIrreducible ∧ IsTempered σ₁.1.rep) →
      (σ₂.1.rep.IsIrreducible ∧ IsTempered σ₂.1.rep) →
      IsTrivDistinguished (antiDiagSymplecticOdd F n) ((parabolicInd σ₁.1.rep σ₂.1.rep).comp
        (glCastEquiv (show 2 * n + 1 = n + (n + 1) by omega)).toMonoidHom))
    (π : SmoothGLRep F (2 * n + 1)) (hπ : π.1.rep.IsIrreducible ∧ IsTempered π.1.rep) :
    IsTrivDistinguished (antiDiagSymplecticOdd F n) π.1.rep ↔
      IsInducedFromHalfBlocks F n π.1.rep := by
  refine ⟨fun hdist ↦ hnec π hπ hdist, ?_⟩
  rintro ⟨σ₁, σ₂, h₁, h₂, ⟨e⟩⟩
  exact (isDistinguished_congr (antiDiagSymplecticOdd F n) 1 e).mpr (hsuff σ₁ σ₂ h₁ h₂)

/-- Conditional characterization of $\mathrm{Sp}_{2n}(F)$-distinction for $n \ge 3$ under the
Odd Tempered Symplectic Distinction Conjecture and sufficiency of half-block induction. -/
public theorem OddTemperedSymplecticDistinctionConjecture.distinguished_iff_of_sufficient
    (hconj : OddTemperedSymplecticDistinctionConjecture F) {n : ℕ} (hn : 3 ≤ n)
    (hsuff : ∀ (σ₁ : SmoothGLRep F n) (σ₂ : SmoothGLRep F (n + 1)),
      (σ₁.1.rep.IsIrreducible ∧ IsTempered σ₁.1.rep) →
      (σ₂.1.rep.IsIrreducible ∧ IsTempered σ₂.1.rep) →
      IsTrivDistinguished (antiDiagSymplecticOdd F n) ((parabolicInd σ₁.1.rep σ₂.1.rep).comp
        (glCastEquiv (show 2 * n + 1 = n + (n + 1) by omega)).toMonoidHom))
    (π : SmoothGLRep F (2 * n + 1)) (hπ : π.1.rep.IsIrreducible ∧ IsTempered π.1.rep) :
    IsTrivDistinguished (antiDiagSymplecticOdd F n) π.1.rep ↔
      IsInducedFromHalfBlocks F n π.1.rep :=
  (hconj n hn).distinguished_iff_of_sufficient hsuff π hπ

/-- Conditional characterization of $\mathrm{Sp}_{2n}(F)$-distinction for all $n \ge 1$ under
the all-ranks necessity statement and sufficiency of half-block induction. -/
public theorem OddTemperedSymplecticDistinctionAllRanks.distinguished_iff_of_sufficient
    (hall : OddTemperedSymplecticDistinctionAllRanks F) {n : ℕ} (hn : 1 ≤ n)
    (hsuff : ∀ (σ₁ : SmoothGLRep F n) (σ₂ : SmoothGLRep F (n + 1)),
      (σ₁.1.rep.IsIrreducible ∧ IsTempered σ₁.1.rep) →
      (σ₂.1.rep.IsIrreducible ∧ IsTempered σ₂.1.rep) →
      IsTrivDistinguished (antiDiagSymplecticOdd F n) ((parabolicInd σ₁.1.rep σ₂.1.rep).comp
        (glCastEquiv (show 2 * n + 1 = n + (n + 1) by omega)).toMonoidHom))
    (π : SmoothGLRep F (2 * n + 1)) (hπ : π.1.rep.IsIrreducible ∧ IsTempered π.1.rep) :
    IsTrivDistinguished (antiDiagSymplecticOdd F n) π.1.rep ↔
      IsInducedFromHalfBlocks F n π.1.rep :=
  (hall n hn).distinguished_iff_of_sufficient hsuff π hπ

end Conditional

end PadicGL
