module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Defs.Unbundled

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases

/-!
# Linear Preferences, Preference Profiles, and Social Choice Properties

Foundational definitions and elementary structural results for social choice theory over arbitrary
and finite alternative spaces:

1. **Strict linear preferences (`PaperLib.SocialChoice.LinearPreference`)**: bundled strict total
   orders `rel : A → A → Prop` backed by `relSet : Set (A × A)` without `Decidable` data fields
   (avoiding `Decidable` diamond issues), together with `IsStrictTotalOrder` instance propagation,
   `@[simp]` order-theoretic lemmas (`irrefl`, `asymm`, `trichotomous`, `ne_of_rel`, `trans`),
   rank-induced preferences (`PaperLib.SocialChoice.LinearPreference.ofRank`), and universal
   existence on finite types (`PaperLib.SocialChoice.LinearPreference.exists_linearPreference`).
2. **Top alternatives and top-promotion (`PaperLib.SocialChoice.LinearPreference.top`,
   `PaperLib.SocialChoice.LinearPreference.moveToTop`)**: the `Fintype`-independent most-preferred
   alternative `P.top` on any `[Finite A] [Nonempty A]` type via well-foundedness
   (`Finite.wellFounded_of_trans_of_irrefl`), its characterization (`top_rel_of_ne`, `rel_top_iff`,
   `not_rel_top`, `eq_top_of_forall_rel`), and the top-promotion operator `P.moveToTop a`
   (`moveToTop_rel_iff`, `top_moveToTop`, `rel_moveToTop_of_rel`).
3. **Preference profiles and social choice axioms (`PaperLib.SocialChoice.Profile`)**: `N`-voter
   preference profiles `Fin N → LinearPreference A`, Maskin monotonicity
   (`PaperLib.SocialChoice.IsMonotonic`), unanimity (`PaperLib.SocialChoice.IsUnanimous`),
   dictatorship (`PaperLib.SocialChoice.IsDictatorial`), and strategy-proofness
   (`PaperLib.SocialChoice.IsStrategyProof`), together with the implications
   `IsDictatorial.isMonotonic`, `IsDictatorial.isUnanimous`, `IsDictatorial.isStrategyProof`, and
   `IsDictatorial.surjective`.
4. **Concrete `Fin 3` witnesses**: the `2`-voter dictatorial projection
   `PaperLib.SocialChoice.dictatorRule` satisfying all four properties, and the `3`-voter plurality
   tie-break rule `PaperLib.SocialChoice.pluralityFinThree` witnessing that unanimity and
   surjectivity do not imply dictatorship or strategy-proofness.

## Main declarations

- `PaperLib.SocialChoice.LinearPreference`, `PaperLib.SocialChoice.LinearPreference.rel`,
  `PaperLib.SocialChoice.LinearPreference.rel_def`,
  `PaperLib.SocialChoice.LinearPreference.rel_iff`,
  `PaperLib.SocialChoice.LinearPreference.ext`,
  `PaperLib.SocialChoice.LinearPreference.instIsStrictTotalOrder`,
  `PaperLib.SocialChoice.LinearPreference.irrefl`,
  `PaperLib.SocialChoice.LinearPreference.asymm`,
  `PaperLib.SocialChoice.LinearPreference.trichotomous`,
  `PaperLib.SocialChoice.LinearPreference.ne_of_rel`,
  `PaperLib.SocialChoice.LinearPreference.trans`
- `PaperLib.SocialChoice.LinearPreference.top`,
  `PaperLib.SocialChoice.LinearPreference.top_rel_of_ne`,
  `PaperLib.SocialChoice.LinearPreference.rel_top_iff`,
  `PaperLib.SocialChoice.LinearPreference.not_rel_top`,
  `PaperLib.SocialChoice.LinearPreference.eq_top_of_forall_rel`
- `PaperLib.SocialChoice.LinearPreference.moveToTop`,
  `PaperLib.SocialChoice.LinearPreference.moveToTop_rel_iff`,
  `PaperLib.SocialChoice.LinearPreference.top_moveToTop`,
  `PaperLib.SocialChoice.LinearPreference.rel_moveToTop_of_rel`
- `PaperLib.SocialChoice.LinearPreference.ofRank`,
  `PaperLib.SocialChoice.LinearPreference.ofRank_rel_iff`,
  `PaperLib.SocialChoice.LinearPreference.top_ofRank_eq`,
  `PaperLib.SocialChoice.LinearPreference.exists_linearPreference`
- `PaperLib.SocialChoice.Profile`, `PaperLib.SocialChoice.IsMonotonic`,
  `PaperLib.SocialChoice.isMonotonic_def`, `PaperLib.SocialChoice.isMonotonic_iff`,
  `PaperLib.SocialChoice.IsUnanimous`, `PaperLib.SocialChoice.isUnanimous_def`,
  `PaperLib.SocialChoice.isUnanimous_iff`, `PaperLib.SocialChoice.IsDictatorial`,
  `PaperLib.SocialChoice.isDictatorial_def`, `PaperLib.SocialChoice.isDictatorial_iff`,
  `PaperLib.SocialChoice.IsStrategyProof`, `PaperLib.SocialChoice.isStrategyProof_def`,
  `PaperLib.SocialChoice.isStrategyProof_iff`
- `PaperLib.SocialChoice.IsDictatorial.isMonotonic`,
  `PaperLib.SocialChoice.IsDictatorial.isUnanimous`,
  `PaperLib.SocialChoice.IsDictatorial.isStrategyProof`,
  `PaperLib.SocialChoice.IsDictatorial.surjective`
- `PaperLib.SocialChoice.dictatorRule`, `PaperLib.SocialChoice.dictatorRule_def`,
  `PaperLib.SocialChoice.dictatorRule_isDictatorial`,
  `PaperLib.SocialChoice.dictatorFinThree_properties`,
  `PaperLib.SocialChoice.pluralityFinThree`, `PaperLib.SocialChoice.pluralityFinThree_def`,
  `PaperLib.SocialChoice.pluralityFinThree_isUnanimous`,
  `PaperLib.SocialChoice.pluralityFinThree_surjective`,
  `PaperLib.SocialChoice.not_isDictatorial_pluralityFinThree`,
  `PaperLib.SocialChoice.not_isStrategyProof_pluralityFinThree`

## References

- S. Barberà, *The Manipulation of Social Choice Mechanisms that Do Not Leave "Too Much" to
  Chance*, Econometrica (1977), doi:10.2307/1913950.
- A. Gibbard, *Manipulation of Voting Schemes: A General Result*, Econometrica (1973),
  doi:10.2307/1914083.
- J. S. Kelly, *Strategy-Proofness and Social Choice Functions without Singlevaluedness*,
  Econometrica (1977), doi:10.2307/1911220.
- C. F. Manski, *Social Choice with Partial Knowledge of Treatment Response*, Princeton University
  Press, 2006, doi:10.1515/9780691217734.
- A. K. Sen, *Social Choice Theory: A Re-Examination*, Econometrica (1977),
  doi:10.2307/1913287.
-/

public section

namespace PaperLib.SocialChoice

/-! ### Strict Linear Preferences -/

/-- A strict linear preference order on an alternative type `A`, encoded via ordered pairs
`relSet : Set (A × A)` where `(x, y) ∈ relSet` (`P.rel x y`) denotes that alternative `x` is
strictly preferred to `y`. -/
structure LinearPreference (A : Type*) where
  /-- Strict preference pairs: `(x, y) ∈ relSet` means `x` is strictly preferred to `y`. -/
  relSet : Set (A × A)
  /-- The strict preference relation is a strict total order. -/
  isStrictTotalOrder' : IsStrictTotalOrder A (fun x y ↦ (x, y) ∈ relSet)

namespace LinearPreference

/-- Strict preference relation: `P.rel x y` means `x` is strictly preferred to `y`. -/
@[expose]
def rel {A : Type*} (P : LinearPreference A) (x y : A) : Prop :=
  (x, y) ∈ P.relSet

/-- Definitional equality for `PaperLib.SocialChoice.LinearPreference.rel`. -/
theorem rel_def {A : Type*} (P : LinearPreference A) (x y : A) :
    P.rel x y = ((x, y) ∈ P.relSet) :=
  rfl

/-- Characterization of `PaperLib.SocialChoice.LinearPreference.rel` via `P.relSet`. -/
@[grind =]
theorem rel_iff {A : Type*} {P : LinearPreference A} {x y : A} :
    P.rel x y ↔ (x, y) ∈ P.relSet :=
  Iff.rfl

/-- Extensionality for `PaperLib.SocialChoice.LinearPreference` via `rel`. -/
@[ext]
theorem ext {A : Type*} {P₁ P₂ : LinearPreference A}
    (h : ∀ x y : A, P₁.rel x y ↔ P₂.rel x y) : P₁ = P₂ := by
  cases P₁; cases P₂
  congr
  ext ⟨x, y⟩
  exact h x y

/-- Typeclass instance witnessing that `P.rel` is a strict total order. -/
@[expose]
instance instIsStrictTotalOrder (A : Type*) (P : LinearPreference A) :
    IsStrictTotalOrder A P.rel :=
  P.isStrictTotalOrder'

section OrderProperties

variable {A : Type*} (P : LinearPreference A)

/-- Irreflexivity of strict preference `P.rel`. -/
@[simp]
theorem irrefl (a : A) : ¬ P.rel a a :=
  irrefl_of P.rel a

/-- Asymmetry of strict preference `P.rel`. -/
@[simp]
theorem asymm {a b : A} (hab : P.rel a b) : ¬ P.rel b a :=
  asymm_of P.rel hab

/-- Trichotomy of strict preference `P.rel`. -/
@[simp]
theorem trichotomous (a b : A) : P.rel a b ∨ a = b ∨ P.rel b a :=
  trichotomous_of P.rel a b

/-- Distinctness of strictly ordered alternatives under `P.rel`. -/
theorem ne_of_rel {a b : A} (hab : P.rel a b) : a ≠ b :=
  fun h ↦ P.irrefl a (h ▸ hab)

/-- Transitivity of strict preference `P.rel`. -/
theorem trans {a b c : A} (hab : P.rel a b) (hbc : P.rel b c) : P.rel a c :=
  trans_of P.rel hab hbc

end OrderProperties

/-! ### Top Alternatives on Finite Nonempty Types -/

section Top

variable {A : Type*} [Finite A] [Nonempty A] (P : LinearPreference A)

/-- The unique top (most-preferred) alternative of a finite nonempty linear preference `P`,
defined canonically via well-foundedness without dependence on any `Fintype` enumeration. -/
noncomputable def top : A :=
  (Finite.wellFounded_of_trans_of_irrefl P.rel).min Set.univ Set.univ_nonempty

/-- No alternative is strictly preferred to `P.top`. -/
theorem not_rel_top (a : A) : ¬ P.rel a P.top :=
  (Finite.wellFounded_of_trans_of_irrefl P.rel).not_lt_min Set.univ (Set.mem_univ a)

/-- `P.top` is strictly preferred to every alternative distinct from `P.top`. -/
@[simp]
theorem top_rel_of_ne {a : A} (ha : a ≠ P.top) : P.rel P.top a := by
  rcases P.trichotomous P.top a with h | h | h
  · exact h
  · exact absurd h.symm ha
  · exact absurd h (P.not_rel_top a)

/-- Characterization of `P.rel P.top a` as `a ≠ P.top`. -/
theorem rel_top_iff {a : A} : P.rel P.top a ↔ a ≠ P.top :=
  ⟨fun h ↦ (P.ne_of_rel h).symm, P.top_rel_of_ne⟩

/-- Uniqueness characterization of `P.top`: any alternative strictly preferred to all other
alternatives equals `P.top`. -/
theorem eq_top_of_forall_rel {a : A} (h : ∀ b, b ≠ a → P.rel a b) : P.top = a := by
  by_contra hne
  exact P.not_rel_top a (h P.top hne)

end Top

/-! ### Promoting an Alternative to the Top -/

section MoveToTop

variable {A : Type*}

/-- Promotes alternative `a` to the top of `P`, making `a` strictly preferred to every `y ≠ a`
while preserving `P.rel` among all alternatives distinct from `a`. -/
@[expose]
def moveToTop (P : LinearPreference A) (a : A) : LinearPreference A where
  relSet := { p | (p.1 = a ∧ p.2 ≠ a) ∨ (p.1 ≠ a ∧ p.2 ≠ a ∧ P.rel p.1 p.2) }
  isStrictTotalOrder' :=
    { irrefl := by
        intro x hx
        rcases hx with hx | hx
        · exact hx.2 hx.1
        · exact P.irrefl x hx.2.2
      trans := by
        intro x y z hxy hyz
        rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
        · exact absurd hyz.1 hxy.2
        · exact Or.inl ⟨hxy.1, hyz.2.1⟩
        · exact absurd hyz.1 hxy.2.1
        · exact Or.inr ⟨hxy.1, hyz.2.1, P.trans hxy.2.2 hyz.2.2⟩
      trichotomous := by
        intro x y hxy hyx
        by_cases hx : x = a <;> by_cases hy : y = a
        · exact hx.trans hy.symm
        · exact absurd (Or.inl ⟨hx, hy⟩) hxy
        · exact absurd (Or.inl ⟨hy, hx⟩) hyx
        · rcases P.trichotomous x y with h | h | h
          · exact absurd (Or.inr ⟨hx, hy, h⟩) hxy
          · exact h
          · exact absurd (Or.inr ⟨hy, hx, h⟩) hyx }

/-- Evaluates the strict preference relation of `P.moveToTop a`. -/
@[simp, grind =]
theorem moveToTop_rel_iff (P : LinearPreference A) (a x y : A) :
    (P.moveToTop a).rel x y ↔ (x = a ∧ y ≠ a) ∨ (x ≠ a ∧ y ≠ a ∧ P.rel x y) :=
  Iff.rfl

/-- Promoting `a` to the top makes `a` the top alternative of `P.moveToTop a`. -/
@[simp]
theorem top_moveToTop [Finite A] [Nonempty A] (P : LinearPreference A) (a : A) :
    (P.moveToTop a).top = a := by
  refine eq_top_of_forall_rel (P.moveToTop a) fun b hb ↦ ?_
  simp [hb]

/-- Promoting `a` preserves every strict preference `P.rel b c` whose lower alternative `c` is
distinct from `a`. -/
theorem rel_moveToTop_of_rel (P : LinearPreference A) (a b c : A) (hab : P.rel b c)
    (hca : c ≠ a) : (P.moveToTop a).rel b c := by
  rw [moveToTop_rel_iff]
  by_cases hba : b = a
  · exact Or.inl ⟨hba, hca⟩
  · exact Or.inr ⟨hba, hca, hab⟩

end MoveToTop

/-! ### Rank-Induced Preferences and Existence on Finite Types -/

section Rank

/-- Constructs a strict linear preference on `A` from an injective rank function `r : A → ℕ`,
where smaller rank corresponds to strict preference (`r x < r y`). -/
@[expose]
def ofRank {A : Type*} (r : A → ℕ) (hr : Function.Injective r) : LinearPreference A where
  relSet := { p | r p.1 < r p.2 }
  isStrictTotalOrder' :=
    { irrefl := by
        intro x h
        exact Nat.lt_irrefl (r x) h
      trans := by
        intro _ _ _ hxy hyz
        exact Nat.lt_trans hxy hyz
      trichotomous := by
        intro x y hxy hyx
        exact hr (Nat.le_antisymm (Nat.not_lt.mp hyx) (Nat.not_lt.mp hxy)) }

/-- Evaluates the strict preference relation of `LinearPreference.ofRank r hr`. -/
@[simp, grind =]
theorem ofRank_rel_iff {A : Type*} (r : A → ℕ) (hr : Function.Injective r) (x y : A) :
    (ofRank r hr).rel x y ↔ r x < r y :=
  Iff.rfl

/-- Any alternative assigned rank `0` by an injective rank function `r : Fin n → ℕ` is the top
alternative of `LinearPreference.ofRank r hr`. -/
theorem top_ofRank_eq {n : ℕ} [NeZero n] (r : Fin n → ℕ) (hr : Function.Injective r)
    (a : Fin n) (ha : r a = 0) : (ofRank r hr).top = a := by
  refine eq_top_of_forall_rel (ofRank r hr) fun b hba ↦ ?_
  rw [ofRank_rel_iff]
  have hne : r b ≠ 0 := fun hb ↦ hba (hr (hb.trans ha.symm))
  omega

/-- Every finite type admits at least one strict linear preference order. -/
theorem exists_linearPreference (A : Type*) [Finite A] : Nonempty (LinearPreference A) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  exact ⟨ofRank (fun a ↦ (e a).1) (Fin.val_injective.comp e.injective)⟩

end Rank

end LinearPreference

/-! ### Preference Profiles and Social Choice Properties -/

/-- A preference profile for `N` voters over alternative type `A`, assigning each voter `i : Fin N`
a strict linear preference order `LinearPreference A`. -/
abbrev Profile (A : Type*) (N : ℕ) : Type _ :=
  Fin N → LinearPreference A

section SocialChoiceAxioms

variable {A : Type*} {N : ℕ}

/-- A social choice function `f : Profile A N → A` is *Maskin monotonic* if whenever `f p = a` and
every alternative strictly below `a` under `p i` remains strictly below `a` under `p' i` for every
voter `i`, we also have `f p' = a`. -/
@[expose]
def IsMonotonic (f : Profile A N → A) : Prop :=
  ∀ (p p' : Profile A N) (a : A), f p = a → (∀ i b, (p i).rel a b → (p' i).rel a b) → f p' = a

/-- Definitional equality for `PaperLib.SocialChoice.IsMonotonic`. -/
theorem isMonotonic_def (f : Profile A N → A) :
    IsMonotonic f =
      ∀ (p p' : Profile A N) (a : A),
        f p = a → (∀ i b, (p i).rel a b → (p' i).rel a b) → f p' = a :=
  rfl

/-- Characterization of `PaperLib.SocialChoice.IsMonotonic`. -/
@[grind =]
theorem isMonotonic_iff {f : Profile A N → A} :
    IsMonotonic f ↔
      ∀ (p p' : Profile A N) (a : A),
        f p = a → (∀ i b, (p i).rel a b → (p' i).rel a b) → f p' = a :=
  Iff.rfl

/-- A social choice function `f : Profile A N → A` is *unanimous* (Pareto efficient at the top) if
whenever every voter ranks `a` first (`(p i).top = a`), the social choice is `f p = a`. -/
@[expose]
def IsUnanimous [Finite A] [Nonempty A] (f : Profile A N → A) : Prop :=
  ∀ (p : Profile A N) (a : A), (∀ i, (p i).top = a) → f p = a

/-- Definitional equality for `PaperLib.SocialChoice.IsUnanimous`. -/
theorem isUnanimous_def [Finite A] [Nonempty A] (f : Profile A N → A) :
    IsUnanimous f = ∀ (p : Profile A N) (a : A), (∀ i, (p i).top = a) → f p = a :=
  rfl

/-- Characterization of `PaperLib.SocialChoice.IsUnanimous`. -/
@[grind =]
theorem isUnanimous_iff [Finite A] [Nonempty A] {f : Profile A N → A} :
    IsUnanimous f ↔ ∀ (p : Profile A N) (a : A), (∀ i, (p i).top = a) → f p = a :=
  Iff.rfl

/-- A social choice function `f : Profile A N → A` is *dictatorial* if there exists a fixed voter
`i : Fin N` (a dictator) whose top alternative `(p i).top` is always selected. -/
@[expose]
def IsDictatorial [Finite A] [Nonempty A] (f : Profile A N → A) : Prop :=
  ∃ i : Fin N, ∀ p : Profile A N, f p = (p i).top

/-- Definitional equality for `PaperLib.SocialChoice.IsDictatorial`. -/
theorem isDictatorial_def [Finite A] [Nonempty A] (f : Profile A N → A) :
    IsDictatorial f = ∃ i : Fin N, ∀ p : Profile A N, f p = (p i).top :=
  rfl

/-- Characterization of `PaperLib.SocialChoice.IsDictatorial`. -/
@[grind =]
theorem isDictatorial_iff [Finite A] [Nonempty A] {f : Profile A N → A} :
    IsDictatorial f ↔ ∃ i : Fin N, ∀ p : Profile A N, f p = (p i).top :=
  Iff.rfl

/-- A social choice function `f : Profile A N → A` is *strategy-proof* if no voter `i` can ever
obtain a strictly preferred outcome under their true preference `p i` by misreporting `q`. -/
@[expose]
def IsStrategyProof (f : Profile A N → A) : Prop :=
  ∀ (i : Fin N) (p : Profile A N) (q : LinearPreference A),
    (p i).rel (f p) (f (Function.update p i q)) ∨ f p = f (Function.update p i q)

/-- Definitional equality for `PaperLib.SocialChoice.IsStrategyProof`. -/
theorem isStrategyProof_def (f : Profile A N → A) :
    IsStrategyProof f =
      ∀ (i : Fin N) (p : Profile A N) (q : LinearPreference A),
        (p i).rel (f p) (f (Function.update p i q)) ∨ f p = f (Function.update p i q) :=
  rfl

/-- Characterization of `PaperLib.SocialChoice.IsStrategyProof`. -/
@[grind =]
theorem isStrategyProof_iff {f : Profile A N → A} :
    IsStrategyProof f ↔
      ∀ (i : Fin N) (p : Profile A N) (q : LinearPreference A),
        (p i).rel (f p) (f (Function.update p i q)) ∨ f p = f (Function.update p i q) :=
  Iff.rfl

end SocialChoiceAxioms

/-! ### Implications of Dictatorship -/

section DictatorialImplications

variable {A : Type*} [Finite A] [Nonempty A] {N : ℕ} {f : Profile A N → A}

/-- Every dictatorial social choice function is Maskin monotonic. -/
theorem IsDictatorial.isMonotonic (hf : IsDictatorial f) : IsMonotonic f := by
  obtain ⟨i, hi⟩ := hf
  intro p p' a hfp hrel
  have htop : (p i).top = a := (hi p).symm.trans hfp
  rw [hi p']
  refine LinearPreference.eq_top_of_forall_rel (p' i) fun b hba ↦ hrel i b ?_
  rw [← htop]
  exact (p i).top_rel_of_ne (htop.symm ▸ hba)

/-- Every dictatorial social choice function is unanimous. -/
theorem IsDictatorial.isUnanimous (hf : IsDictatorial f) : IsUnanimous f := by
  obtain ⟨i, hi⟩ := hf
  intro p a htop
  exact (hi p).trans (htop i)

/-- Every dictatorial social choice function is strategy-proof. -/
theorem IsDictatorial.isStrategyProof (hf : IsDictatorial f) : IsStrategyProof f := by
  obtain ⟨i, hi⟩ := hf
  intro j p q
  rw [hi p, hi (Function.update p j q)]
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self]
    by_cases htop : q.top = (p j).top
    · exact Or.inr htop.symm
    · exact Or.inl ((p j).top_rel_of_ne htop)
  · rw [Function.update_of_ne (Ne.symm hji)]
    exact Or.inr rfl

/-- Every dictatorial social choice function is surjective (note that `IsDictatorial f` witnesses
a dictator `i : Fin N`, automatically ensuring `0 < N`). -/
theorem IsDictatorial.surjective (hf : IsDictatorial f) : Function.Surjective f := by
  obtain ⟨_, hi⟩ := hf
  obtain ⟨P₀⟩ := LinearPreference.exists_linearPreference A
  intro a
  exact ⟨fun _ ↦ P₀.moveToTop a, (hi _).trans (P₀.top_moveToTop a)⟩

end DictatorialImplications

/-! ### Concrete Non-Vacuity and Non-Triviality Witnesses on `Fin 3` -/

section Witnesses

/-- The dictatorial projection rule selecting voter `i`'s top alternative. -/
noncomputable def dictatorRule (A : Type*) [Finite A] [Nonempty A] {N : ℕ} (i : Fin N)
    (p : Profile A N) : A :=
  (p i).top

/-- Definitional equality for `PaperLib.SocialChoice.dictatorRule`. -/
theorem dictatorRule_def (A : Type*) [Finite A] [Nonempty A] {N : ℕ} (i : Fin N)
    (p : Profile A N) : dictatorRule A i p = (p i).top := by
  rfl

/-- Evaluation lemma for `PaperLib.SocialChoice.dictatorRule`. -/
@[simp, grind =]
theorem dictatorRule_apply (A : Type*) [Finite A] [Nonempty A] {N : ℕ} (i : Fin N)
    (p : Profile A N) : dictatorRule A i p = (p i).top := by
  rfl

/-- `PaperLib.SocialChoice.dictatorRule A i` is dictatorial. -/
theorem dictatorRule_isDictatorial (A : Type*) [Finite A] [Nonempty A] {N : ℕ} (i : Fin N) :
    IsDictatorial (dictatorRule A i) :=
  ⟨i, fun _ ↦ rfl⟩

/-- Non-vacuity witness on `Fin 3` with `N = 2` voters: the first-voter projection satisfies
dictatorship, Maskin monotonicity, unanimity, strategy-proofness, and surjectivity. -/
theorem dictatorFinThree_properties :
    IsDictatorial (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      IsMonotonic (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      IsUnanimous (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      IsStrategyProof (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      Function.Surjective (dictatorRule (Fin 3) (0 : Fin 2)) := by
  have hd : IsDictatorial (dictatorRule (Fin 3) (0 : Fin 2)) :=
    dictatorRule_isDictatorial (Fin 3) (0 : Fin 2)
  exact ⟨hd, hd.isMonotonic, hd.isUnanimous, hd.isStrategyProof, hd.surjective⟩

/-- Plurality rule on `Fin 3` for `3` voters with voter `0` breaking three-way ties: returns
`(p 1).top` whenever voters `1` and `2` agree on their top alternative, and `(p 0).top`
otherwise. -/
noncomputable def pluralityFinThree (p : Profile (Fin 3) 3) : Fin 3 :=
  if (p 1).top = (p 2).top then (p 1).top else (p 0).top

/-- Definitional equality for `PaperLib.SocialChoice.pluralityFinThree`. -/
theorem pluralityFinThree_def (p : Profile (Fin 3) 3) :
    pluralityFinThree p = if (p 1).top = (p 2).top then (p 1).top else (p 0).top := by
  rfl

/-- Evaluation lemma for `PaperLib.SocialChoice.pluralityFinThree`. -/
@[simp, grind =]
theorem pluralityFinThree_apply (p : Profile (Fin 3) 3) :
    pluralityFinThree p = if (p 1).top = (p 2).top then (p 1).top else (p 0).top := by
  rfl

/-- `PaperLib.SocialChoice.pluralityFinThree` is unanimous. -/
theorem pluralityFinThree_isUnanimous : IsUnanimous pluralityFinThree := by
  intro p a htop
  simp only [pluralityFinThree_apply, htop 0, htop 1, htop 2, ite_self]

/-- `PaperLib.SocialChoice.pluralityFinThree` is surjective. -/
theorem pluralityFinThree_surjective : Function.Surjective pluralityFinThree := by
  obtain ⟨P₀⟩ := LinearPreference.exists_linearPreference (Fin 3)
  intro a
  exact ⟨fun _ ↦ P₀.moveToTop a,
    pluralityFinThree_isUnanimous (fun _ ↦ P₀.moveToTop a) a fun _ ↦ P₀.top_moveToTop a⟩

private def pref012 : LinearPreference (Fin 3) :=
  LinearPreference.ofRank ![0, 1, 2] (by decide)

private def pref120 : LinearPreference (Fin 3) :=
  LinearPreference.ofRank ![2, 0, 1] (by decide)

private def pref210 : LinearPreference (Fin 3) :=
  LinearPreference.ofRank ![2, 1, 0] (by decide)

private theorem pref012_top : pref012.top = 0 :=
  LinearPreference.top_ofRank_eq ![0, 1, 2] (by decide) 0 rfl

private theorem pref120_top : pref120.top = 1 :=
  LinearPreference.top_ofRank_eq ![2, 0, 1] (by decide) 1 rfl

private theorem pref210_top : pref210.top = 2 :=
  LinearPreference.top_ofRank_eq ![2, 1, 0] (by decide) 2 rfl

/-- `PaperLib.SocialChoice.pluralityFinThree` is not dictatorial. -/
theorem not_isDictatorial_pluralityFinThree : ¬ IsDictatorial pluralityFinThree := by
  rintro ⟨i, hi⟩
  fin_cases i
  · have h0 := hi ![pref012, pref120, pref120]
    simp [pluralityFinThree_apply, pref012_top, pref120_top] at h0
  · have h1 := hi ![pref012, pref120, pref210]
    simp [pluralityFinThree_apply, pref012_top, pref120_top, pref210_top] at h1
  · have h2 := hi ![pref012, pref120, pref210]
    simp [pluralityFinThree_apply, pref012_top, pref120_top, pref210_top] at h2

/-- `PaperLib.SocialChoice.pluralityFinThree` is not strategy-proof: under `(0 ≻ 1 ≻ 2,
1 ≻ 2 ≻ 0, 2 ≻ 1 ≻ 0)` the tie-breaker selects `0`, whereas voter `2` obtains `1` (strictly
preferred to `0`) by misreporting `1 ≻ 2 ≻ 0`. -/
theorem not_isStrategyProof_pluralityFinThree : ¬ IsStrategyProof pluralityFinThree := by
  intro hsp
  let p : Profile (Fin 3) 3 := ![pref012, pref120, pref210]
  have h0 : pluralityFinThree p = 0 := by
    simp [p, pref120_top, pref210_top, pref012_top]
  have hupd : pluralityFinThree (Function.update p 2 pref120) = 1 := by
    simp [p, pref120_top]
  rcases hsp 2 p pref120 with hrel | heq
  · rw [h0, hupd] at hrel
    simp [p, pref210] at hrel
  · rw [h0, hupd] at heq
    exact absurd heq (by decide)

end Witnesses

end PaperLib.SocialChoice
