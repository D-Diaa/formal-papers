module

public import PaperLib.Probability.ConditionallyFreeProbability.Boolean.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.CStarAlgebra.State.Space

/-!
# Poset $bm$-Independence, Monotone and Boolean Bridges, and Noncommutative Moments

Wysoczański's algebraic $bm$-independence for non-unital subalgebras indexed by a preorder or
partial order, exact specializations to Muraki's monotone independence on linear orders and
`ProbabilityTheory.IsBooleanIndependent` on totally disordered posets, valley reduction and
uniqueness of mixed moments from marginals, and bridges between noncommutative positive unital
states, moment distributions on $\mathbb{R}$, and `TauCeti.stateSpace`.

## Main declarations

- `ProbabilityTheory.PosetComparable`, `ProbabilityTheory.PosetIncomparable`,
  `ProbabilityTheory.poset_quadrichotomy`, `ProbabilityTheory.IsTotallyDisordered`,
  `ProbabilityTheory.DiscretePoset`, `ProbabilityTheory.isTotallyDisordered_discretePoset`.
- `ProbabilityTheory.IsBmPeakTriple`, `ProbabilityTheory.isBmPeakTriple_iff_not_le`,
  `ProbabilityTheory.SatisfiesBm1`, `ProbabilityTheory.IsBmValleyCutpoints`,
  `ProbabilityTheory.IsBmValleySeq`, `ProbabilityTheory.SatisfiesBm2`,
  `ProbabilityTheory.IsBmIndependent`, `ProbabilityTheory.IsBmIndependentElements`,
  `ProbabilityTheory.IsBmIndependentStarSubalgebras`,
  `ProbabilityTheory.IsBmIndependentStarElements`.
- `ProbabilityTheory.IsMonotonePeakTriple`, `ProbabilityTheory.SatisfiesM1`,
  `ProbabilityTheory.IsMonotoneValleySeq`, `ProbabilityTheory.SatisfiesM2`,
  `ProbabilityTheory.IsMonotoneIndependent`,
  `ProbabilityTheory.isBmIndependent_iff_isMonotoneIndependent`,
  `ProbabilityTheory.isBmIndependent_iff_isBooleanIndependent`.
- `ProbabilityTheory.isBmValleySeq_iff_no_adj_eq_and_no_peak`,
  `ProbabilityTheory.exists_bmValley_reduction`,
  `ProbabilityTheory.eq_of_isBmIndependent_of_eqOn`.
- `ProbabilityTheory.IsPosUnitalState`, `ProbabilityTheory.isPosUnitalState_of_mem_stateSpace`,
  `ProbabilityTheory.IsPosUnitalState.map_star`, `ProbabilityTheory.ncMoment`,
  `ProbabilityTheory.IsPosUnitalState.ncMoment_posDef`, `ProbabilityTheory.IsMomentDistribution`.
-/

public section

namespace ProbabilityTheory

open Function MeasureTheory

section PosetLE
variable {X : Type*} [LE X]

/-- Two elements `x` and `y` in a type equipped with `≤` are *comparable* if `x ≤ y ∨ y ≤ x`. -/
def PosetComparable (x y : X) : Prop := x ≤ y ∨ y ≤ x

theorem posetComparable_def (x y : X) : PosetComparable x y = (x ≤ y ∨ y ≤ x) := by
  rw [PosetComparable]

@[simp, grind =] theorem posetComparable_iff {x y : X} : PosetComparable x y ↔ x ≤ y ∨ y ≤ x :=
  Iff.rfl

/-- Two elements `x` and `y` in a type with `≤` are *incomparable* if `¬ x ≤ y ∧ ¬ y ≤ x`. -/
def PosetIncomparable (x y : X) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x

theorem posetIncomparable_def (x y : X) : PosetIncomparable x y = (¬ x ≤ y ∧ ¬ y ≤ x) := by
  rw [PosetIncomparable]

@[simp, grind =] theorem posetIncomparable_iff {x y : X} :
    PosetIncomparable x y ↔ ¬ x ≤ y ∧ ¬ y ≤ x := Iff.rfl

theorem not_posetComparable_iff {x y : X} : ¬ PosetComparable x y ↔ PosetIncomparable x y := by
  simp [PosetComparable, PosetIncomparable]

theorem posetComparable_symm {x y : X} : PosetComparable x y ↔ PosetComparable y x := by
  simp [PosetComparable, or_comm]

theorem posetIncomparable_symm {x y : X} : PosetIncomparable x y ↔ PosetIncomparable y x := by
  simp [PosetIncomparable, and_comm]

variable (X) in
/-- A type equipped with `≤` is *totally disordered* if `x ≤ y` implies `x = y`. -/
def IsTotallyDisordered : Prop := ∀ x y : X, x ≤ y → x = y

theorem isTotallyDisordered_def (X : Type*) [LE X] :
    IsTotallyDisordered X = (∀ x y : X, x ≤ y → x = y) := by rw [IsTotallyDisordered]

@[simp, grind =] theorem isTotallyDisordered_iff :
    IsTotallyDisordered X ↔ ∀ x y : X, x ≤ y → x = y := Iff.rfl
end PosetLE

section PosetOrders
variable {X : Type*}

theorem posetComparable_refl [Preorder X] (x : X) : PosetComparable x x := Or.inl le_rfl

theorem posetIncomparable_irrefl [Preorder X] (x : X) : ¬ PosetIncomparable x x := by
  simp [PosetIncomparable]

theorem ne_of_posetIncomparable [Preorder X] {x y : X} (h : PosetIncomparable x y) : x ≠ y := by
  rintro rfl; exact posetIncomparable_irrefl x h

theorem posetComparable_of_linearOrder [LinearOrder X] (x y : X) : PosetComparable x y :=
  le_total x y

theorem not_posetIncomparable_of_linearOrder [LinearOrder X] (x y : X) :
    ¬ PosetIncomparable x y := fun h ↦ not_posetComparable_iff.2 h (le_total x y)

/-- Quadrichotomy in a partial order: `x < y`, `x = y`, `y < x`, or `PosetIncomparable x y`. -/
theorem poset_quadrichotomy [PartialOrder X] (x y : X) :
    x < y ∨ x = y ∨ y < x ∨ PosetIncomparable x y := by
  by_cases hxy : x ≤ y
  · exact (eq_or_lt_of_le hxy).elim (fun h ↦ Or.inr (Or.inl h)) Or.inl
  · by_cases hyx : y ≤ x
    · exact (eq_or_lt_of_le hyx).elim (fun h ↦ Or.inr (Or.inl h.symm))
        (fun h ↦ Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr ⟨hxy, hyx⟩))

/-- Trichotomy for distinct elements in a partial order: `x < y`, `y < x`, or incomparable. -/
theorem poset_trichotomy_of_ne [PartialOrder X] {x y : X} (hne : x ≠ y) :
    x < y ∨ y < x ∨ PosetIncomparable x y := by
  rcases poset_quadrichotomy x y with h | rfl | h | h
  · exact Or.inl h
  · exact (hne rfl).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem IsTotallyDisordered.not_lt [PartialOrder X] (hX : IsTotallyDisordered X) (x y : X) :
    ¬ x < y := fun h ↦ h.ne (hX x y h.le)

theorem IsTotallyDisordered.posetIncomparable_iff_ne [PartialOrder X]
    (hX : IsTotallyDisordered X) {x y : X} : PosetIncomparable x y ↔ x ≠ y :=
  ⟨ne_of_posetIncomparable, fun hne ↦ ⟨fun h ↦ hne (hX x y h), fun h ↦ hne (hX y x h).symm⟩⟩

/-- Wrapper equipping any type `α` with the discrete equality partial order `x ≤ y ↔ x = y`. -/
@[ext]
structure DiscretePoset (α : Type*) where
  /-- Wraps an element of `α` into `DiscretePoset α`. -/
  of ::
  /-- Underlying element of `α`. -/
  val : α

namespace DiscretePoset
/-- Canonical equivalence between `DiscretePoset α` and `α`. -/
def equiv (α : Type*) : DiscretePoset α ≃ α := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem equiv_def (α : Type*) : equiv α = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =] theorem equiv_apply {α : Type*} (x : DiscretePoset α) : equiv α x = x.val := by rfl

@[simp, grind =] theorem equiv_symm_apply {α : Type*} (a : α) : (equiv α).symm a = of a := by rfl

/-- The discrete partial order on `DiscretePoset α`, where `x ≤ y ↔ x = y`. -/
instance instPartialOrder {α : Type*} : PartialOrder (DiscretePoset α) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

@[simp, grind =] theorem le_iff {α : Type*} {x y : DiscretePoset α} : x ≤ y ↔ x = y := by rfl

/-- `DiscretePoset α` inherits `Nonempty` from `α`. -/
instance instNonempty {α : Type*} [Nonempty α] : Nonempty (DiscretePoset α) :=
  Nonempty.map of ‹Nonempty α›

/-- `DiscretePoset α` inherits `Nontrivial` from `α`. -/
instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (DiscretePoset α) :=
  (equiv α).symm.injective.nontrivial
end DiscretePoset

/-- Every `DiscretePoset α` is totally disordered. -/
theorem isTotallyDisordered_discretePoset (α : Type*) :
    IsTotallyDisordered (DiscretePoset α) := fun _ _ h ↦ h
end PosetOrders

section BmPoset
variable {X : Type*} [Preorder X]

/-- A triple `(ξ, ρ, η)` in a preorder is a *$bm$-peak triple* (triggering `BM1`) if
`ξ < ρ ∧ η < ρ`, or `PosetIncomparable ξ ρ ∧ η < ρ`, or `ξ < ρ ∧ PosetIncomparable ρ η`. -/
def IsBmPeakTriple (ξ ρ η : X) : Prop :=
  (ξ < ρ ∧ η < ρ) ∨ (PosetIncomparable ξ ρ ∧ η < ρ) ∨ (ξ < ρ ∧ PosetIncomparable ρ η)

theorem isBmPeakTriple_def (ξ ρ η : X) : IsBmPeakTriple ξ ρ η =
    ((ξ < ρ ∧ η < ρ) ∨ (PosetIncomparable ξ ρ ∧ η < ρ) ∨ (ξ < ρ ∧ PosetIncomparable ρ η)) := by
  rw [IsBmPeakTriple]

@[simp, grind =] theorem isBmPeakTriple_iff {ξ ρ η : X} : IsBmPeakTriple ξ ρ η ↔
    (ξ < ρ ∧ η < ρ) ∨ (PosetIncomparable ξ ρ ∧ η < ρ) ∨ (ξ < ρ ∧ PosetIncomparable ρ η) := Iff.rfl

theorem isBmPeakTriple_symm {ξ ρ η : X} : IsBmPeakTriple ξ ρ η ↔ IsBmPeakTriple η ρ ξ := by
  have aux : ∀ {u v w : X}, IsBmPeakTriple u v w → IsBmPeakTriple w v u
    | _, _, _, Or.inl ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩
    | _, _, _, Or.inr (Or.inl ⟨h1, h2⟩) => Or.inr (Or.inr ⟨h2, posetIncomparable_symm.1 h1⟩)
    | _, _, _, Or.inr (Or.inr ⟨h1, h2⟩) => Or.inr (Or.inl ⟨posetIncomparable_symm.1 h2, h1⟩)
  exact ⟨aux, aux⟩

/-- Cutpoints `(m, k)` witnessing that `ξ : Fin n → X` is a $bm$-valley sequence
`ξ₀ ≻ ⋯ ≻ ξₘ ≁ ⋯ ≁ ξₖ ≺ ⋯ ≺ ξₙ₋₁`. -/
def IsBmValleyCutpoints {n : ℕ} (ξ : Fin n → X) (m k : ℕ) : Prop :=
  m ≤ k ∧ (n = 0 ∧ k = 0 ∨ k < n) ∧
    (∀ j : ℕ, (hj : j + 1 < n) → j < m → ξ ⟨j + 1, hj⟩ < ξ ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
    (∀ j : ℕ, (hj : j + 1 < n) → m ≤ j → j < k →
      PosetIncomparable (ξ ⟨j, Nat.lt_of_succ_lt hj⟩) (ξ ⟨j + 1, hj⟩)) ∧
    (∀ j : ℕ, (hj : j + 1 < n) → k ≤ j → ξ ⟨j, Nat.lt_of_succ_lt hj⟩ < ξ ⟨j + 1, hj⟩)

theorem isBmValleyCutpoints_def {n : ℕ} (ξ : Fin n → X) (m k : ℕ) :
    IsBmValleyCutpoints ξ m k = (m ≤ k ∧ (n = 0 ∧ k = 0 ∨ k < n) ∧
      (∀ j : ℕ, (hj : j + 1 < n) → j < m → ξ ⟨j + 1, hj⟩ < ξ ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
      (∀ j : ℕ, (hj : j + 1 < n) → m ≤ j → j < k →
        PosetIncomparable (ξ ⟨j, Nat.lt_of_succ_lt hj⟩) (ξ ⟨j + 1, hj⟩)) ∧
      (∀ j : ℕ, (hj : j + 1 < n) → k ≤ j → ξ ⟨j, Nat.lt_of_succ_lt hj⟩ < ξ ⟨j + 1, hj⟩)) := by
  rw [IsBmValleyCutpoints]

@[simp, grind =] theorem isBmValleyCutpoints_iff {n : ℕ} {ξ : Fin n → X} {m k : ℕ} :
    IsBmValleyCutpoints ξ m k ↔ m ≤ k ∧ (n = 0 ∧ k = 0 ∨ k < n) ∧
      (∀ j : ℕ, (hj : j + 1 < n) → j < m → ξ ⟨j + 1, hj⟩ < ξ ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
      (∀ j : ℕ, (hj : j + 1 < n) → m ≤ j → j < k →
        PosetIncomparable (ξ ⟨j, Nat.lt_of_succ_lt hj⟩) (ξ ⟨j + 1, hj⟩)) ∧
      (∀ j : ℕ, (hj : j + 1 < n) → k ≤ j → ξ ⟨j, Nat.lt_of_succ_lt hj⟩ < ξ ⟨j + 1, hj⟩) :=
  Iff.rfl

/-- A finite sequence `ξ : Fin n → X` is a *$bm$-valley sequence* if there exist cutpoints
`m ≤ k` splitting `ξ` into descending, adjacent-incomparable, and ascending segments. -/
def IsBmValleySeq {n : ℕ} (ξ : Fin n → X) : Prop := ∃ m k : ℕ, IsBmValleyCutpoints ξ m k

theorem isBmValleySeq_def {n : ℕ} (ξ : Fin n → X) :
    IsBmValleySeq ξ = (∃ m k : ℕ, IsBmValleyCutpoints ξ m k) := by rw [IsBmValleySeq]

@[simp, grind =] theorem isBmValleySeq_iff {n : ℕ} {ξ : Fin n → X} :
    IsBmValleySeq ξ ↔ ∃ m k : ℕ, IsBmValleyCutpoints ξ m k := Iff.rfl

private lemma isBmValleySeq_zero (ξ : Fin 0 → X) : IsBmValleySeq ξ :=
  ⟨0, 0, le_rfl, Or.inl ⟨rfl, rfl⟩, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
    fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
end BmPoset

/-- On a partial order, `(ξ, ρ, η)` is a $bm$-peak triple iff `(ξ < ρ ∨ η < ρ) ∧ ¬ ρ ≤ ξ ∧ ¬ ρ ≤ η`.
-/
theorem isBmPeakTriple_iff_not_le {X : Type*} [PartialOrder X] {ξ ρ η : X} :
    IsBmPeakTriple ξ ρ η ↔ (ξ < ρ ∨ η < ρ) ∧ ¬ ρ ≤ ξ ∧ ¬ ρ ≤ η := by
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, not_le_of_gt h1, not_le_of_gt h2⟩
    · exact ⟨Or.inr h2, h1.2, not_le_of_gt h2⟩
    · exact ⟨Or.inl h1, not_le_of_gt h1, h2.1⟩
  · rintro ⟨h1 | h2, hrx, hry⟩
    · rcases poset_quadrichotomy η ρ with hlt | rfl | hgt | hinc
      · exact Or.inl ⟨h1, hlt⟩
      · exact (hry le_rfl).elim
      · exact (hry hgt.le).elim
      · exact Or.inr (Or.inr ⟨h1, posetIncomparable_symm.1 hinc⟩)
    · rcases poset_quadrichotomy ξ ρ with hlt | rfl | hgt | hinc
      · exact Or.inl ⟨hlt, h2⟩
      · exact (hrx le_rfl).elim
      · exact (hrx hgt.le).elim
      · exact Or.inr (Or.inl ⟨hinc, h2⟩)

section BmAlgebra
variable {R A X : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Preorder X]

/-- Axiom `BM1`: for every $bm$-peak triple `(ξ, ρ, η)` and `a₁ ∈ I ξ`, `a₂ ∈ I ρ`, `a₃ ∈ I η`,
`a₁ * a₂ * a₃ = φ a₂ • (a₁ * a₃)`. -/
def SatisfiesBm1 (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) : Prop :=
  ∀ ξ ρ η : X, IsBmPeakTriple ξ ρ η →
    ∀ a₁ a₂ a₃ : A, a₁ ∈ I ξ → a₂ ∈ I ρ → a₃ ∈ I η → a₁ * a₂ * a₃ = φ a₂ • (a₁ * a₃)

theorem satisfiesBm1_def (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) :
    SatisfiesBm1 φ I = (∀ ξ ρ η : X, IsBmPeakTriple ξ ρ η →
      ∀ a₁ a₂ a₃ : A, a₁ ∈ I ξ → a₂ ∈ I ρ → a₃ ∈ I η → a₁ * a₂ * a₃ = φ a₂ • (a₁ * a₃)) := by
  rw [SatisfiesBm1]

@[simp, grind =] theorem satisfiesBm1_iff {φ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A} :
    SatisfiesBm1 φ I ↔ ∀ ξ ρ η : X, IsBmPeakTriple ξ ρ η →
      ∀ a₁ a₂ a₃ : A, a₁ ∈ I ξ → a₂ ∈ I ρ → a₃ ∈ I η → a₁ * a₂ * a₃ = φ a₂ • (a₁ * a₃) :=
  Iff.rfl

/-- Axiom `BM2`: expectations of products along nonempty $bm$-valley sequences factorize as
`φ (List.ofFn a).prod = ∏ j, φ (a j)`. -/
def SatisfiesBm2 (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ξ : Fin n → X), IsBmValleySeq ξ →
    ∀ (a : Fin n → A), (∀ j, a j ∈ I (ξ j)) → φ (List.ofFn a).prod = ∏ j, φ (a j)

theorem satisfiesBm2_def (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) :
    SatisfiesBm2 φ I = (∀ (n : ℕ), 0 < n → ∀ (ξ : Fin n → X), IsBmValleySeq ξ →
      ∀ (a : Fin n → A), (∀ j, a j ∈ I (ξ j)) → φ (List.ofFn a).prod = ∏ j, φ (a j)) := by
  rw [SatisfiesBm2]

@[simp, grind =] theorem satisfiesBm2_iff {φ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A} :
    SatisfiesBm2 φ I ↔ ∀ (n : ℕ), 0 < n → ∀ (ξ : Fin n → X), IsBmValleySeq ξ →
      ∀ (a : Fin n → A), (∀ j, a j ∈ I (ξ j)) → φ (List.ofFn a).prod = ∏ j, φ (a j) :=
  Iff.rfl

/-- Non-unital subalgebras `I : X → NonUnitalSubalgebra R A` are *$bm$-independent* under `φ` if
they satisfy both `BM1` and `BM2`. -/
def IsBmIndependent (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) : Prop :=
  SatisfiesBm1 φ I ∧ SatisfiesBm2 φ I

theorem isBmIndependent_def (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) :
    IsBmIndependent φ I = (SatisfiesBm1 φ I ∧ SatisfiesBm2 φ I) := by rw [IsBmIndependent]

@[simp, grind =] theorem isBmIndependent_iff {φ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A} :
    IsBmIndependent φ I ↔ SatisfiesBm1 φ I ∧ SatisfiesBm2 φ I := Iff.rfl

namespace IsBmIndependent
variable {φ : A →ₗ[R] R} {I J : X → NonUnitalSubalgebra R A}
/-- Extract axiom `BM1` from $bm$-independence. -/
theorem bm1 (h : IsBmIndependent φ I) : SatisfiesBm1 φ I := h.1

/-- Extract axiom `BM2` from $bm$-independence. -/
theorem bm2 (h : IsBmIndependent φ I) : SatisfiesBm2 φ I := h.2

/-- $bm$-independence passes to smaller non-unital subalgebras. -/
theorem mono (h : IsBmIndependent φ I) (hJI : ∀ x, J x ≤ I x) : IsBmIndependent φ J :=
  ⟨fun ξ ρ η hp a₁ a₂ a₃ h₁ h₂ h₃ ↦ h.1 ξ ρ η hp a₁ a₂ a₃ (hJI ξ h₁) (hJI ρ h₂) (hJI η h₃),
   fun n hn ξ hv a ha ↦ h.2 n hn ξ hv a fun j ↦ hJI (ξ j) (ha j)⟩
end IsBmIndependent

/-- Elements `a : X → A` are *$bm$-independent* under `φ` if `NonUnitalAlgebra.adjoin R {a x}` are
$bm$-independent. -/
def IsBmIndependentElements (φ : A →ₗ[R] R) (a : X → A) : Prop :=
  IsBmIndependent φ fun x ↦ NonUnitalAlgebra.adjoin R {a x}

theorem isBmIndependentElements_def (φ : A →ₗ[R] R) (a : X → A) :
    IsBmIndependentElements φ a = IsBmIndependent φ fun x ↦ NonUnitalAlgebra.adjoin R {a x} := by
  rw [IsBmIndependentElements]

@[simp, grind =] theorem isBmIndependentElements_iff {φ : A →ₗ[R] R} {a : X → A} :
    IsBmIndependentElements φ a ↔ IsBmIndependent φ fun x ↦ NonUnitalAlgebra.adjoin R {a x} :=
  Iff.rfl

/-- Non-unital $*$-subalgebras `I : X → NonUnitalStarSubalgebra R A` are *$bm$-independent* under
`φ` if their underlying non-unital subalgebras are $bm$-independent. -/
def IsBmIndependentStarSubalgebras [Star A] (φ : A →ₗ[R] R)
    (I : X → NonUnitalStarSubalgebra R A) : Prop :=
  IsBmIndependent φ fun x ↦ (I x).toNonUnitalSubalgebra

theorem isBmIndependentStarSubalgebras_def [Star A] (φ : A →ₗ[R] R)
    (I : X → NonUnitalStarSubalgebra R A) : IsBmIndependentStarSubalgebras φ I =
      IsBmIndependent φ fun x ↦ (I x).toNonUnitalSubalgebra := by
  rw [IsBmIndependentStarSubalgebras]

@[simp, grind =] theorem isBmIndependentStarSubalgebras_iff [Star A] {φ : A →ₗ[R] R}
    {I : X → NonUnitalStarSubalgebra R A} : IsBmIndependentStarSubalgebras φ I ↔
      IsBmIndependent φ fun x ↦ (I x).toNonUnitalSubalgebra := Iff.rfl

/-- Elements `a : X → A` in a $*$-algebra are *$*$-$bm$-independent* under `φ` if the non-unital
$*$-subalgebras `NonUnitalStarAlgebra.adjoin R {a x}` they generate are $bm$-independent. -/
def IsBmIndependentStarElements [StarRing R] [StarRing A] [StarModule R A]
    (φ : A →ₗ[R] R) (a : X → A) : Prop :=
  IsBmIndependentStarSubalgebras φ fun x ↦ NonUnitalStarAlgebra.adjoin R {a x}

theorem isBmIndependentStarElements_def [StarRing R] [StarRing A] [StarModule R A]
    (φ : A →ₗ[R] R) (a : X → A) : IsBmIndependentStarElements φ a =
      IsBmIndependentStarSubalgebras φ fun x ↦ NonUnitalStarAlgebra.adjoin R {a x} := by
  rw [IsBmIndependentStarElements]

@[simp, grind =] theorem isBmIndependentStarElements_iff [StarRing R] [StarRing A] [StarModule R A]
    {φ : A →ₗ[R] R} {a : X → A} : IsBmIndependentStarElements φ a ↔
      IsBmIndependentStarSubalgebras φ fun x ↦ NonUnitalStarAlgebra.adjoin R {a x} := Iff.rfl
end BmAlgebra

section MonotoneDefs
variable {R A X : Type*} [Preorder X]

/-- A triple `(ξ, ρ, η)` in a preorder is a *monotone peak triple* (Muraki's `M1`) if
`ξ < ρ ∧ η < ρ`. -/
def IsMonotonePeakTriple (ξ ρ η : X) : Prop := ξ < ρ ∧ η < ρ

theorem isMonotonePeakTriple_def (ξ ρ η : X) :
    IsMonotonePeakTriple ξ ρ η = (ξ < ρ ∧ η < ρ) := by rw [IsMonotonePeakTriple]

@[simp, grind =] theorem isMonotonePeakTriple_iff {ξ ρ η : X} :
    IsMonotonePeakTriple ξ ρ η ↔ ξ < ρ ∧ η < ρ := Iff.rfl

/-- A finite sequence `ξ : Fin n → X` is a *monotone valley sequence* (`ξ₀ ≻ ⋯ ≻ ξₘ ≺ ⋯ ≺ ξₙ₋₁`)
if it strictly descends up to a cutpoint `m` and strictly ascends thereafter. -/
def IsMonotoneValleySeq {n : ℕ} (ξ : Fin n → X) : Prop :=
  ∃ m : ℕ, (n = 0 ∧ m = 0 ∨ m < n) ∧
    (∀ j : ℕ, (hj : j + 1 < n) → j < m → ξ ⟨j + 1, hj⟩ < ξ ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
    (∀ j : ℕ, (hj : j + 1 < n) → m ≤ j → ξ ⟨j, Nat.lt_of_succ_lt hj⟩ < ξ ⟨j + 1, hj⟩)

theorem isMonotoneValleySeq_def {n : ℕ} (ξ : Fin n → X) :
    IsMonotoneValleySeq ξ = (∃ m : ℕ, (n = 0 ∧ m = 0 ∨ m < n) ∧
      (∀ j : ℕ, (hj : j + 1 < n) → j < m → ξ ⟨j + 1, hj⟩ < ξ ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
      (∀ j : ℕ, (hj : j + 1 < n) → m ≤ j → ξ ⟨j, Nat.lt_of_succ_lt hj⟩ < ξ ⟨j + 1, hj⟩)) := by
  rw [IsMonotoneValleySeq]

@[simp, grind =] theorem isMonotoneValleySeq_iff {n : ℕ} {ξ : Fin n → X} :
    IsMonotoneValleySeq ξ ↔ ∃ m : ℕ, (n = 0 ∧ m = 0 ∨ m < n) ∧
      (∀ j : ℕ, (hj : j + 1 < n) → j < m → ξ ⟨j + 1, hj⟩ < ξ ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
      (∀ j : ℕ, (hj : j + 1 < n) → m ≤ j → ξ ⟨j, Nat.lt_of_succ_lt hj⟩ < ξ ⟨j + 1, hj⟩) :=
  Iff.rfl

variable [CommSemiring R] [Semiring A] [Algebra R A]

/-- Muraki's axiom `M1`: for every monotone peak triple `(ξ, ρ, η)` and `a₁ ∈ I ξ`, `a₂ ∈ I ρ`,
`a₃ ∈ I η`, `a₁ * a₂ * a₃ = φ a₂ • (a₁ * a₃)`. -/
def SatisfiesM1 (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) : Prop :=
  ∀ ξ ρ η : X, IsMonotonePeakTriple ξ ρ η →
    ∀ a₁ a₂ a₃ : A, a₁ ∈ I ξ → a₂ ∈ I ρ → a₃ ∈ I η → a₁ * a₂ * a₃ = φ a₂ • (a₁ * a₃)

theorem satisfiesM1_def (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) :
    SatisfiesM1 φ I = (∀ ξ ρ η : X, IsMonotonePeakTriple ξ ρ η →
      ∀ a₁ a₂ a₃ : A, a₁ ∈ I ξ → a₂ ∈ I ρ → a₃ ∈ I η → a₁ * a₂ * a₃ = φ a₂ • (a₁ * a₃)) := by
  rw [SatisfiesM1]

@[simp, grind =] theorem satisfiesM1_iff {φ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A} :
    SatisfiesM1 φ I ↔ ∀ ξ ρ η : X, IsMonotonePeakTriple ξ ρ η →
      ∀ a₁ a₂ a₃ : A, a₁ ∈ I ξ → a₂ ∈ I ρ → a₃ ∈ I η → a₁ * a₂ * a₃ = φ a₂ • (a₁ * a₃) :=
  Iff.rfl

/-- Muraki's axiom `M2`: expectations of products along nonempty monotone valley sequences
factorize as `φ (List.ofFn a).prod = ∏ j, φ (a j)`. -/
def SatisfiesM2 (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ξ : Fin n → X), IsMonotoneValleySeq ξ →
    ∀ (a : Fin n → A), (∀ j, a j ∈ I (ξ j)) → φ (List.ofFn a).prod = ∏ j, φ (a j)

theorem satisfiesM2_def (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) :
    SatisfiesM2 φ I = (∀ (n : ℕ), 0 < n → ∀ (ξ : Fin n → X), IsMonotoneValleySeq ξ →
      ∀ (a : Fin n → A), (∀ j, a j ∈ I (ξ j)) → φ (List.ofFn a).prod = ∏ j, φ (a j)) := by
  rw [SatisfiesM2]

@[simp, grind =] theorem satisfiesM2_iff {φ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A} :
    SatisfiesM2 φ I ↔ ∀ (n : ℕ), 0 < n → ∀ (ξ : Fin n → X), IsMonotoneValleySeq ξ →
      ∀ (a : Fin n → A), (∀ j, a j ∈ I (ξ j)) → φ (List.ofFn a).prod = ∏ j, φ (a j) :=
  Iff.rfl

/-- Non-unital subalgebras `I : X → NonUnitalSubalgebra R A` are *monotone independent* (Muraki's
`M1` and `M2`) with respect to `φ : A →ₗ[R] R`. -/
def IsMonotoneIndependent (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) : Prop :=
  SatisfiesM1 φ I ∧ SatisfiesM2 φ I

theorem isMonotoneIndependent_def (φ : A →ₗ[R] R) (I : X → NonUnitalSubalgebra R A) :
    IsMonotoneIndependent φ I = (SatisfiesM1 φ I ∧ SatisfiesM2 φ I) := by rw [IsMonotoneIndependent]

@[simp, grind =]
theorem isMonotoneIndependent_iff {φ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A} :
    IsMonotoneIndependent φ I ↔ SatisfiesM1 φ I ∧ SatisfiesM2 φ I := Iff.rfl

/-- Every $bm$-independent family is monotone independent on any preorder. -/
theorem IsBmIndependent.isMonotoneIndependent {φ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A}
    (h : IsBmIndependent φ I) : IsMonotoneIndependent φ I :=
  ⟨fun ξ ρ η hp ↦ h.1 ξ ρ η (Or.inl hp), fun n hn ξ ⟨m, hm, hd, hi⟩ a ha ↦
    h.2 n hn ξ ⟨m, m, le_rfl, hm, hd, fun _ _ hmj hjm ↦ (Nat.not_lt.2 hmj hjm).elim, hi⟩ a ha⟩
end MonotoneDefs

section Bridges
variable {R A X : Type*}

/-- On a linear order, $bm$-peak triples coincide with monotone peak triples. -/
theorem isBmPeakTriple_iff_isMonotonePeakTriple [LinearOrder X] {ξ ρ η : X} :
    IsBmPeakTriple ξ ρ η ↔ IsMonotonePeakTriple ξ ρ η := by
  simp only [isBmPeakTriple_iff, isMonotonePeakTriple_iff, not_posetIncomparable_of_linearOrder,
    false_and, and_false, or_false]

/-- On a linear order, $bm$-valley sequences coincide with monotone valley sequences. -/
theorem isBmValleySeq_iff_isMonotoneValleySeq [LinearOrder X] {n : ℕ} {ξ : Fin n → X} :
    IsBmValleySeq ξ ↔ IsMonotoneValleySeq ξ := by
  refine ⟨fun ⟨m, k, hmk, hk, hd, hmid, hi⟩ ↦ ?_, fun ⟨m, hm, hd, hi⟩ ↦
    ⟨m, m, le_rfl, hm, hd, fun _ _ hmj hjm ↦ (Nat.not_lt.2 hmj hjm).elim, hi⟩⟩
  obtain rfl : m = k := by
    by_contra hne
    have hm1 : m + 1 < n := by rcases hk with ⟨rfl, rfl⟩ | hkn <;> omega
    exact not_posetIncomparable_of_linearOrder _ _ (hmid m hm1 le_rfl (lt_of_le_of_ne hmk hne))
  exact ⟨m, hk, hd, hi⟩

/-- **Linear-order specialization bridge**: on any linear order `X`, $bm$-independence is equivalent
to Muraki's monotone independence. -/
theorem isBmIndependent_iff_isMonotoneIndependent [CommSemiring R] [Semiring A] [Algebra R A]
    [LinearOrder X] {φ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A} :
    IsBmIndependent φ I ↔ IsMonotoneIndependent φ I := by
  simp only [isBmIndependent_iff, isMonotoneIndependent_iff, satisfiesBm1_iff, satisfiesM1_iff,
    satisfiesBm2_iff, satisfiesM2_iff, isBmPeakTriple_iff_isMonotonePeakTriple,
    isBmValleySeq_iff_isMonotoneValleySeq]

/-- A totally disordered partial order has no $bm$-peak triples. -/
theorem not_isBmPeakTriple_of_isTotallyDisordered [PartialOrder X]
    (hX : IsTotallyDisordered X) (ξ ρ η : X) : ¬ IsBmPeakTriple ξ ρ η := by
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> exact hX.not_lt _ _ h

/-- On a totally disordered partial order, axiom `BM1` holds automatically. -/
theorem satisfiesBm1_of_isTotallyDisordered [CommSemiring R] [Semiring A] [Algebra R A]
    [PartialOrder X] (hX : IsTotallyDisordered X) (φ : A →ₗ[R] R)
    (I : X → NonUnitalSubalgebra R A) : SatisfiesBm1 φ I :=
  fun ξ ρ η hpeak ↦ (not_isBmPeakTriple_of_isTotallyDisordered hX ξ ρ η hpeak).elim

/-- On a totally disordered partial order, `ξ : Fin n → X` is a $bm$-valley sequence if and only if
adjacent entries are distinct. -/
theorem isBmValleySeq_iff_adj_ne_of_isTotallyDisordered [PartialOrder X]
    (hX : IsTotallyDisordered X) {n : ℕ} {ξ : Fin n → X} :
    IsBmValleySeq ξ ↔ ∀ j : ℕ, (hj : j + 1 < n) → ξ ⟨j, Nat.lt_of_succ_lt hj⟩ ≠ ξ ⟨j + 1, hj⟩ := by
  refine ⟨fun ⟨m, k, _, _, hd, hm, hi⟩ j hj ↦ ?_, fun hadj ↦ ?_⟩
  · exact if hjm : j < m then (hX.not_lt _ _ (hd j hj hjm)).elim
      else if hjk : j < k then ne_of_posetIncomparable (hm j hj (Nat.le_of_not_lt hjm) hjk)
      else (hX.not_lt _ _ (hi j hj (Nat.le_of_not_lt hjk))).elim
  · cases n with
    | zero => exact isBmValleySeq_zero ξ
    | succ n' =>
      exact ⟨0, n', Nat.zero_le n', Or.inr (Nat.lt_succ_self n'),
        fun _ _ h0 ↦ (Nat.not_lt_zero _ h0).elim,
        fun j hj _ _ ↦ hX.posetIncomparable_iff_ne.2 (hadj j hj), fun _ hj hge ↦ by omega⟩

private lemma list_prod_ofFn_eq_fin_prod [CommSemiring R] {n : ℕ} (f : Fin n → R) :
    (List.ofFn f).prod = ∏ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

/-- **Totally-disordered specialization bridge**: on any totally disordered partial order `X`,
$bm$-independence is equivalent to `ProbabilityTheory.IsBooleanIndependent`. -/
theorem isBmIndependent_iff_isBooleanIndependent [CommSemiring R] [Semiring A] [Algebra R A]
    [PartialOrder X] (hX : IsTotallyDisordered X) {φ : A →ₗ[R] R}
    {I : X → NonUnitalSubalgebra R A} :
    IsBmIndependent φ I ↔ ProbabilityTheory.IsBooleanIndependent φ I := by
  rw [isBmIndependent_iff, ProbabilityTheory.isBooleanIndependent_iff]
  refine ⟨fun ⟨_, hbm2⟩ w hne halt hw ↦ ?_, fun hbool ↦
    ⟨satisfiesBm1_of_isTotallyDisordered hX φ I, fun n hn ξ hval a ha ↦ ?_⟩⟩
  · have hval : IsBmValleySeq (fun j : Fin w.length ↦ (w.get j).1) := by
      rw [isBmValleySeq_iff_adj_ne_of_isTotallyDisordered hX]; intro j hj
      have hch := (List.isChain_iff_getElem.1 halt) j (by simpa using hj)
      simpa only [List.get_eq_getElem, List.getElem_map] using hch
    have hbm := hbm2 w.length (List.length_pos_of_ne_nil hne) _ hval
      (fun j ↦ (w.get j).2) (fun j ↦ hw (w.get j) (List.get_mem w j))
    have hsnd : List.ofFn (fun j : Fin w.length ↦ (w.get j).2) = w.map Prod.snd :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have hphi : List.ofFn (fun j : Fin w.length ↦ φ (w.get j).2) = w.map (fun x ↦ φ x.2) :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    rwa [hsnd, ← list_prod_ofFn_eq_fin_prod, hphi] at hbm
  · let w : List (X × A) := List.ofFn fun j ↦ (ξ j, a j)
    have hne : w ≠ [] := by intro h; have := congrArg List.length h; simp [w] at this; omega
    have hadj := (isBmValleySeq_iff_adj_ne_of_isTotallyDisordered hX).1 hval
    have halt : (w.map Prod.fst).IsChain (· ≠ ·) := List.isChain_iff_getElem.2 fun j hj ↦ by
      simpa [w] using hadj j (by simpa [w] using hj)
    have hres := hbool w hne halt fun x hx ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact ha j
    have hsnd : w.map Prod.snd = List.ofFn a :=
      List.ext_getElem (by simp [w]) fun _ _ _ ↦ by simp [w]
    have hphi : w.map (fun x ↦ φ x.2) = List.ofFn (fun j ↦ φ (a j)) :=
      List.ext_getElem (by simp [w]) fun _ _ _ ↦ by simp [w]
    rwa [hsnd, hphi, list_prod_ofFn_eq_fin_prod] at hres

/-- On `DiscretePoset α`, $bm$-independence of `I ∘ DiscretePoset.val` is equivalent to Boolean
independence of `I`. -/
theorem isBmIndependent_discretePoset_iff [CommSemiring R] [Semiring A] [Algebra R A]
    {α : Type*} {φ : A →ₗ[R] R} {I : α → NonUnitalSubalgebra R A} :
    IsBmIndependent φ (I ∘ DiscretePoset.val) ↔ ProbabilityTheory.IsBooleanIndependent φ I := by
  rw [isBmIndependent_iff_isBooleanIndependent (isTotallyDisordered_discretePoset α)]
  exact ⟨fun h ↦ by simpa [Function.comp_def] using h.comp (DiscretePoset.equiv α).symm.injective,
    fun h ↦ h.comp (DiscretePoset.equiv α).injective⟩
end Bridges

section ValleyReduction
variable {R A X : Type*} [PartialOrder X]

/-- Combinatorial characterization of $bm$-valley sequences on a partial order: `ξ : Fin n → X` is
a $bm$-valley sequence if and only if no two adjacent entries are equal and no three consecutive
entries form a $bm$-peak triple. -/
theorem isBmValleySeq_iff_no_adj_eq_and_no_peak {n : ℕ} {ξ : Fin n → X} :
    IsBmValleySeq ξ ↔
      (∀ j : ℕ, (hj : j + 1 < n) → ξ ⟨j, Nat.lt_of_succ_lt hj⟩ ≠ ξ ⟨j + 1, hj⟩) ∧
      (∀ j : ℕ, (hj : j + 2 < n) →
        ¬ IsBmPeakTriple (ξ ⟨j, by omega⟩) (ξ ⟨j + 1, by omega⟩) (ξ ⟨j + 2, hj⟩)) := by
  refine ⟨fun ⟨m, k, _, _, hd, hm, hi⟩ ↦ ⟨fun j hj ↦ ?_, fun j hj hp ↦ ?_⟩, fun ⟨hadj, hno⟩ ↦ ?_⟩
  · exact if hjm : j < m then (hd j hj hjm).ne'
      else if hjk : j < k then ne_of_posetIncomparable (hm j hj (Nat.le_of_not_lt hjm) hjk)
      else (hi j hj (Nat.le_of_not_lt hjk)).ne
  · obtain ⟨hs, hnl, hnr⟩ := isBmPeakTriple_iff_not_le.1 hp
    have hj1 : j + 1 < n := by omega
    exact if hjm : j < m then hnl (hd j hj1 hjm).le
      else if hjk : j < k then
        hs.elim (fun hlt ↦ (hm j hj1 (Nat.le_of_not_lt hjm) hjk).1 hlt.le) fun hlt ↦
          if hj1k : j + 1 < k then (hm (j + 1) hj (by omega) hj1k).2 hlt.le
          else not_lt_of_gt (hi (j + 1) hj (Nat.le_of_not_lt hj1k)) hlt
      else hnr (hi (j + 1) hj (by omega)).le
  · classical
    cases n with
    | zero => exact isBmValleySeq_zero ξ
    | succ n' =>
      let rank (j : ℕ) (hj : j + 1 < n' + 1) : ℕ :=
        if ξ ⟨j + 1, hj⟩ < ξ ⟨j, Nat.lt_of_succ_lt hj⟩ then 0
        else if PosetIncomparable (ξ ⟨j, Nat.lt_of_succ_lt hj⟩) (ξ ⟨j + 1, hj⟩) then 1 else 2
      have hr0 : ∀ j (hj : j + 1 < n' + 1),
          rank j hj = 0 ↔ ξ ⟨j + 1, hj⟩ < ξ ⟨j, Nat.lt_of_succ_lt hj⟩ := by
        intro j hj; dsimp only [rank]; split_ifs <;> simp_all
      have hr1 : ∀ j (hj : j + 1 < n' + 1),
          rank j hj = 1 ↔ PosetIncomparable (ξ ⟨j, Nat.lt_of_succ_lt hj⟩) (ξ ⟨j + 1, hj⟩) := by
        intro j hj; dsimp only [rank]; split_ifs with h0 h1
        · exact ⟨(fun h ↦ nomatch h), fun h ↦ (h.2 h0.le).elim⟩
        · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
        · exact ⟨(fun h ↦ nomatch h), fun h ↦ (h1 h).elim⟩
      have hr2 : ∀ j (hj : j + 1 < n' + 1),
          rank j hj = 2 → ξ ⟨j, Nat.lt_of_succ_lt hj⟩ < ξ ⟨j + 1, hj⟩ := fun j hj hr ↦ by
        rcases poset_trichotomy_of_ne (hadj j hj) with hlt | hgt | hinc
        · exact hlt
        · have := (hr0 j hj).2 hgt; omega
        · have := (hr1 j hj).2 hinc; omega
      have hstep : ∀ j (hj : j + 2 < n' + 1), rank j (by omega) ≤ rank (j + 1) hj := by
        intro j hj; have hj1 : j + 1 < n' + 1 := by omega
        have hle : rank j hj1 ≤ 2 := by dsimp only [rank]; split_ifs <;> omega
        by_contra hgt
        have h01 : rank (j + 1) hj = 0 ∨ rank (j + 1) hj = 1 := by omega
        have h12 : rank j hj1 = 1 ∨ rank j hj1 = 2 := by omega
        rcases h12 with h_eq | h_eq <;> rcases h01 with h_eq' | h_eq'
        · exact hno j hj (Or.inr (Or.inl ⟨(hr1 j hj1).1 h_eq, (hr0 (j + 1) hj).1 h_eq'⟩))
        · omega
        · exact hno j hj (Or.inl ⟨hr2 j hj1 h_eq, (hr0 (j + 1) hj).1 h_eq'⟩)
        · exact hno j hj (Or.inr (Or.inr ⟨hr2 j hj1 h_eq, (hr1 (j + 1) hj).1 h_eq'⟩))
      have hmono : ∀ i j (hj : j + 1 < n' + 1) (_ : i ≤ j), rank i (by omega) ≤ rank j hj := by
        intro i j hj hij; induction j with
        | zero => obtain rfl : i = 0 := Nat.le_zero.1 hij; exact le_rfl
        | succ j ih =>
          exact (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
            fun hlt ↦ (ih (by omega) (Nat.lt_succ_iff.1 hlt)).trans (hstep j hj)
      have hex1 : ∃ j, j = n' ∨ ∃ hj : j + 1 < n' + 1, 1 ≤ rank j hj := ⟨n', Or.inl rfl⟩
      have hex2 : ∃ j, j = n' ∨ ∃ hj : j + 1 < n' + 1, 2 ≤ rank j hj := ⟨n', Or.inl rfl⟩
      let m := Nat.find hex1; let k := Nat.find hex2
      have hmk : m ≤ k := Nat.find_min' hex1 <| by
        rcases Nat.find_spec hex2 with h | ⟨hk_lt, hge⟩
        · exact Or.inl h
        · exact Or.inr ⟨hk_lt, le_trans (by decide : 1 ≤ 2) hge⟩
      refine ⟨m, k, hmk, Or.inr (Nat.lt_succ_of_le (Nat.find_min' hex2 (Or.inl rfl))), ?_, ?_, ?_⟩
      · intro j hj hjm; have hn := Nat.find_min hex1 hjm; push Not at hn
        exact (hr0 j hj).1 (by have := hn.2 hj; omega)
      · intro j hj hmj hjk
        have hm_ge : 1 ≤ rank m (by omega) := by
          rcases Nat.find_spec hex1 with hm_eq | ⟨_, hge⟩
          · exact absurd hm_eq (by dsimp only [m] at hmj; omega)
          · exact hge
        have hn2 := Nat.find_min hex2 hjk; push Not at hn2
        exact (hr1 j hj).1 (by have := hm_ge.trans (hmono m j hj hmj); have := hn2.2 hj; omega)
      · intro j hj hkj
        have hk_ge : 2 ≤ rank k (by omega) := by
          rcases Nat.find_spec hex2 with hk_eq | ⟨_, hge⟩
          · exact absurd hk_eq (by dsimp only [k] at hkj; omega)
          · exact hge
        have hr_le : rank j hj ≤ 2 := by dsimp only [rank]; split_ifs <;> omega
        exact hr2 j hj (by have := hk_ge.trans (hmono k j hj hkj); omega)

variable [CommSemiring R] [Semiring A] [Algebra R A]

private lemma exists_list_bmValley_reduction {φ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A}
    (hbm1 : SatisfiesBm1 φ I) :
    ∀ n : ℕ, ∀ w : List (X × A), w.length = n → w ≠ [] → (∀ x ∈ w, x.2 ∈ I x.1) →
      ∃ (c : R) (w' : List (X × A)), w' ≠ [] ∧
        IsBmValleySeq (fun j : Fin w'.length ↦ (w'.get j).1) ∧
        (∀ x ∈ w', x.2 ∈ I x.1) ∧ (w.map Prod.snd).prod = c • (w'.map Prod.snd).prod := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hne hw; classical
    let ξ : Fin w.length → X := fun j ↦ (w.get j).1
    by_cases hval : IsBmValleySeq ξ
    · exact ⟨1, w, hne, hval, hw, by simp⟩
    · rw [isBmValleySeq_iff_no_adj_eq_and_no_peak] at hval; push Not at hval
      by_cases hadj : ∃ j : ℕ, ∃ hj : j + 1 < w.length,
          ξ ⟨j, Nat.lt_of_succ_lt hj⟩ = ξ ⟨j + 1, hj⟩
      · obtain ⟨j, hj, heq⟩ := hadj; have hj0 : j < w.length := Nat.lt_of_succ_lt hj
        have hsp : w = w.take j ++ w[j] :: w[j + 1] :: w.drop (j + 2) := by
          rw [← List.drop_eq_getElem_cons hj, ← List.drop_eq_getElem_cons hj0,
            List.take_append_drop]
        let w₁ : List (X × A) := w.take j ++ (w[j].1, w[j].2 * w[j + 1].2) :: w.drop (j + 2)
        have hlen₁ : w₁.length < n := by
          simp only [w₁, List.length_append, List.length_take_of_le hj0.le, List.length_cons,
            List.length_drop]; omega
        have hne₁ : w₁ ≠ [] := by intro h; have := congrArg List.length h; simp [w₁] at this
        have hw₁ : ∀ x ∈ w₁, x.2 ∈ I x.1 := fun x hx ↦ by
          simp only [w₁, List.mem_append, List.mem_cons] at hx; rcases hx with hx | rfl | hx
          · exact hw x (List.mem_of_mem_take hx)
          · have h2 : w[j + 1].2 ∈ I w[j + 1].1 := hw w[j + 1] (List.getElem_mem hj)
            rw [show w[j + 1].1 = w[j].1 by simpa [ξ] using heq.symm] at h2
            exact mul_mem (hw w[j] (List.getElem_mem hj0)) h2
          · exact hw x (List.mem_of_mem_drop hx)
        have hprod : (w.map Prod.snd).prod = (w₁.map Prod.snd).prod := by
          conv_lhs => rw [hsp]
          simp only [w₁, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            mul_assoc]
        obtain ⟨c, w', hne', hval', hw', hprod'⟩ := ih w₁.length hlen₁ w₁ rfl hne₁ hw₁
        exact ⟨c, w', hne', hval', hw', hprod.trans hprod'⟩
      · obtain ⟨j, hj, hpeak⟩ := hval fun j hj hEq ↦ hadj ⟨j, hj, hEq⟩
        have hj0 : j < w.length := by omega
        have hj1 : j + 1 < w.length := by omega
        have hsp : w = w.take j ++ w[j] :: w[j + 1] :: w[j + 2] :: w.drop (j + 3) := by
          rw [← List.drop_eq_getElem_cons hj, ← List.drop_eq_getElem_cons hj1,
            ← List.drop_eq_getElem_cons hj0, List.take_append_drop]
        let w₁ : List (X × A) := w.take j ++ w[j] :: w[j + 2] :: w.drop (j + 3)
        have hlen₁ : w₁.length < n := by
          simp only [w₁, List.length_append, List.length_take_of_le hj0.le, List.length_cons,
            List.length_drop]; omega
        have hne₁ : w₁ ≠ [] := by intro h; have := congrArg List.length h; simp [w₁] at this
        have hw₁ : ∀ x ∈ w₁, x.2 ∈ I x.1 := fun x hx ↦ by
          simp only [w₁, List.mem_append, List.mem_cons] at hx; rcases hx with hx | rfl | rfl | hx
          · exact hw x (List.mem_of_mem_take hx)
          · exact hw w[j] (List.getElem_mem hj0)
          · exact hw w[j + 2] (List.getElem_mem hj)
          · exact hw x (List.mem_of_mem_drop hx)
        have hcol := hbm1 _ _ _ (by simpa [ξ] using hpeak) _ _ _
          (hw _ (List.getElem_mem hj0)) (hw _ (List.getElem_mem hj1)) (hw _ (List.getElem_mem hj))
        have hprod : (w.map Prod.snd).prod = φ w[j + 1].2 • (w₁.map Prod.snd).prod := by
          conv_lhs => rw [hsp]
          simp only [w₁, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          rw [← mul_assoc w[j].2, ← mul_assoc (w[j].2 * w[j + 1].2), hcol, smul_mul_assoc,
            mul_assoc, mul_smul_comm]
        obtain ⟨c, w', hne', hval', hw', hprod'⟩ := ih w₁.length hlen₁ w₁ rfl hne₁ hw₁
        exact ⟨φ w[j + 1].2 * c, w', hne', hval', hw', by rw [hprod, hprod', mul_smul]⟩

/-- **Valley reduction**: for a $bm$-independent family `I` indexed by a partial order `X`, every
nonempty product `(List.ofFn a).prod` with `a j ∈ I (ξ j)` reduces to a scalar multiple of a
product along a $bm$-valley sequence. -/
theorem exists_bmValley_reduction {φ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A}
    (h : IsBmIndependent φ I) {n : ℕ} (hn : 0 < n) {ξ : Fin n → X} {a : Fin n → A}
    (ha : ∀ j, a j ∈ I (ξ j)) :
    ∃ (c : R) (m : ℕ) (_ : 0 < m) (η : Fin m → X) (b : Fin m → A),
      IsBmValleySeq η ∧ (∀ j, b j ∈ I (η j)) ∧ (List.ofFn a).prod = c • (List.ofFn b).prod := by
  let w : List (X × A) := List.ofFn fun j ↦ (ξ j, a j)
  have hne : w ≠ [] := by intro hnil; have := congrArg List.length hnil; simp [w] at this; omega
  obtain ⟨c, w', hne', hval', hw', hprod'⟩ := exists_list_bmValley_reduction h.bm1 w.length w rfl
    hne fun x hx ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact ha j
  have hsnd : w.map Prod.snd = List.ofFn a :=
    List.ext_getElem (by simp [w]) fun _ _ _ ↦ by simp [w]
  have hsnd' : List.ofFn (fun j : Fin w'.length ↦ (w'.get j).2) = w'.map Prod.snd :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  exact ⟨c, w'.length, List.length_pos_of_ne_nil hne', fun j ↦ (w'.get j).1, fun j ↦ (w'.get j).2,
    hval', fun j ↦ hw' (w'.get j) (List.get_mem w' j), by rwa [← hsnd, hsnd']⟩

/-- **Uniqueness of joint moments from marginals**: if `φ` and `ψ` both make `I` $bm$-independent
over a partial order `X` and agree on every `I x`, then `φ` and `ψ` agree on every nonempty word
product from `I`. -/
theorem eq_of_isBmIndependent_of_eqOn {φ ψ : A →ₗ[R] R} {I : X → NonUnitalSubalgebra R A}
    (hφ : IsBmIndependent φ I) (hψ : IsBmIndependent ψ I) (heq : ∀ x : X, ∀ a ∈ I x, φ a = ψ a)
    {n : ℕ} (hn : 0 < n) {ξ : Fin n → X} {a : Fin n → A} (ha : ∀ j, a j ∈ I (ξ j)) :
    φ (List.ofFn a).prod = ψ (List.ofFn a).prod := by
  obtain ⟨c, m, hm, η, b, hval, hb, hprod⟩ := exists_bmValley_reduction hφ hn ha
  rw [hprod, map_smul, map_smul, hφ.bm2 m hm η hval b hb, hψ.bm2 m hm η hval b hb]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ heq (η j) (b j) (hb j)
end ValleyReduction

section NoncommutativeStates
/-- The `n`-th algebraic moment `φ (a ^ n)` of an element `a` under `φ : A →ₗ[R] R`. -/
def ncMoment {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (φ : A →ₗ[R] R) (a : A) (n : ℕ) : R := φ (a ^ n)

theorem ncMoment_def {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (φ : A →ₗ[R] R) (a : A) (n : ℕ) : ncMoment φ a n = φ (a ^ n) := by rw [ncMoment]

@[simp, grind =] theorem ncMoment_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (φ : A →ₗ[R] R) (a : A) (n : ℕ) : ncMoment φ a n = φ (a ^ n) := by rfl

section PosUnitalStateSemiring
variable {A : Type*} [Semiring A] [Star A] [Algebra ℂ A]

/-- A complex linear functional `φ : A →ₗ[ℂ] ℂ` on a unital $*$-algebra is a *positive unital
state* if `φ 1 = 1` and `φ (star a * a)` is real and nonnegative for every `a : A`. -/
def IsPosUnitalState (φ : A →ₗ[ℂ] ℂ) : Prop :=
  φ 1 = 1 ∧ ∀ a : A, 0 ≤ (φ (star a * a)).re ∧ (φ (star a * a)).im = 0

theorem isPosUnitalState_def (φ : A →ₗ[ℂ] ℂ) : IsPosUnitalState φ =
    (φ 1 = 1 ∧ ∀ a : A, 0 ≤ (φ (star a * a)).re ∧ (φ (star a * a)).im = 0) := by
  rw [IsPosUnitalState]

@[simp, grind =] theorem isPosUnitalState_iff {φ : A →ₗ[ℂ] ℂ} :
    IsPosUnitalState φ ↔ φ 1 = 1 ∧ ∀ a : A, 0 ≤ (φ (star a * a)).re ∧ (φ (star a * a)).im = 0 :=
  Iff.rfl

/-- A positive unital state maps `1` to `1`. -/
theorem IsPosUnitalState.map_one {φ : A →ₗ[ℂ] ℂ} (hφ : IsPosUnitalState φ) : φ 1 = 1 := hφ.1

/-- The zeroth moment of any element under a positive unital state is `1`. -/
theorem IsPosUnitalState.ncMoment_zero {φ : A →ₗ[ℂ] ℂ} (hφ : IsPosUnitalState φ) (a : A) :
    ncMoment φ a 0 = 1 := by simp [ncMoment_apply, hφ.map_one]

open scoped ComplexOrder in
/-- Under `ComplexOrder`, `IsPosUnitalState φ` is equivalent to `φ 1 = 1 ∧ ∀ a, 0 ≤ φ (star a * a)`.
-/
theorem isPosUnitalState_iff_nonneg {φ : A →ₗ[ℂ] ℂ} :
    IsPosUnitalState φ ↔ φ 1 = 1 ∧ ∀ a : A, 0 ≤ φ (star a * a) := by
  simp only [isPosUnitalState_iff, Complex.nonneg_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ and_congr_right fun _ ↦ eq_comm
end PosUnitalStateSemiring

/-- Every state in `TauCeti.stateSpace A` of a unital C*-algebra induces an algebraic positive
unital state. -/
theorem isPosUnitalState_of_mem_stateSpace {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) :
    IsPosUnitalState ((WeakDual.toStrongDual φ : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ) :=
  isPosUnitalState_iff_nonneg.2 ⟨TauCeti.map_one_of_mem_stateSpace hφ,
    fun a ↦ TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg a)⟩

section PosUnitalStateRing
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Polarization: every positive unital state on a unital $*$-algebra preserves `star`. -/
theorem IsPosUnitalState.map_star {φ : A →ₗ[ℂ] ℂ} (hφ : IsPosUnitalState φ) (a : A) :
    φ (star a) = star (φ a) := by
  have him : ∀ c : ℂ, (c * φ (star a) + star c * φ a).im = 0 := fun c ↦ by
    have hexpand : star (a + c • (1 : A)) * (a + c • (1 : A)) =
        star a * a + (c • star a + star c • a + (c * star c) • (1 : A)) := by
      rw [star_add, star_smul, star_one, add_mul, mul_add, mul_add, mul_smul_comm, mul_one,
        smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul,
        mul_comm (star c) c]; abel
    have h0 := (hφ.2 (a + c • (1 : A))).2
    rw [hexpand, map_add, map_add, map_add, map_smul, map_smul, map_smul, hφ.1,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one] at h0
    have hcc : (c * star c).im = 0 := by
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    simpa only [Complex.add_im, (hφ.2 a).2, hcc, zero_add, add_zero] using h0
  have h1 := him 1; have hI := him Complex.I
  simp only [star_one, one_mul, Complex.add_im] at h1
  simp only [Complex.star_def, Complex.conj_I, neg_mul, Complex.add_im, Complex.I_mul_im,
    Complex.neg_im] at hI
  apply Complex.ext <;> simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] <;> linarith

/-- A positive unital state takes real values on self-adjoint elements. -/
theorem IsPosUnitalState.im_apply_eq_zero_of_isSelfAdjoint {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsPosUnitalState φ) {a : A} (ha : IsSelfAdjoint a) : (φ a).im = 0 := by
  have him := congrArg Complex.im (by simpa [ha.star_eq] using hφ.map_star a)
  simp only [Complex.conj_im] at him; linarith

/-- Every moment of a self-adjoint element under a positive unital state is real. -/
theorem IsPosUnitalState.im_ncMoment_eq_zero_of_isSelfAdjoint {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsPosUnitalState φ) {a : A} (ha : IsSelfAdjoint a) (n : ℕ) :
    (ncMoment φ a n).im = 0 := hφ.im_apply_eq_zero_of_isSelfAdjoint (ha.pow n)

/-- Positive-definiteness of the moment sequence of a self-adjoint element under a positive unital
state: for every `s : Finset ℕ` and `c : ℕ → ℂ`, the quadratic form
`∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * ncMoment φ a (i + j)` is real and nonnegative. -/
theorem IsPosUnitalState.ncMoment_posDef {φ : A →ₗ[ℂ] ℂ} (hφ : IsPosUnitalState φ)
    {a : A} (ha : IsSelfAdjoint a) (s : Finset ℕ) (c : ℕ → ℂ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * ncMoment φ a (i + j)).re ∧
      (∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * ncMoment φ a (i + j)).im = 0 := by
  let b : A := ∑ i ∈ s, c i • a ^ i
  have hstar : star b * b = ∑ i ∈ s, ∑ j ∈ s, (star (c i) * c j) • a ^ (i + j) := by
    simp only [b, star_sum, star_smul]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(ha.pow i).star_eq, smul_mul_assoc, mul_smul_comm, ← pow_add, smul_smul]
  have heval : φ (star b * b) = ∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * ncMoment φ a (i + j) := by
    rw [hstar, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [ncMoment_apply, smul_eq_mul]
  rw [← heval]; exact hφ.2 b
end PosUnitalStateRing

section MomentDistribution
variable {A : Type*} [Semiring A] [Algebra ℂ A]

/-- A measure `μ` on `ℝ` is a *moment distribution* of `a : A` under `φ : A →ₗ[ℂ] ℂ` if `μ` is a
probability measure with finite polynomial moments satisfying `φ (a ^ n) = (∫ x, x ^ n ∂μ : ℝ)`. -/
def IsMomentDistribution (φ : A →ₗ[ℂ] ℂ) (a : A) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) ∧
    ∀ n : ℕ, φ (a ^ n) = ((∫ x, x ^ n ∂μ : ℝ) : ℂ)

theorem isMomentDistribution_def (φ : A →ₗ[ℂ] ℂ) (a : A) (μ : Measure ℝ) :
    IsMomentDistribution φ a μ = (IsProbabilityMeasure μ ∧
      (∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) ∧
      ∀ n : ℕ, φ (a ^ n) = ((∫ x, x ^ n ∂μ : ℝ) : ℂ)) := by rw [IsMomentDistribution]

@[simp, grind =] theorem isMomentDistribution_iff {φ : A →ₗ[ℂ] ℂ} {a : A} {μ : Measure ℝ} :
    IsMomentDistribution φ a μ ↔ IsProbabilityMeasure μ ∧
      (∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) ∧
      ∀ n : ℕ, φ (a ^ n) = ((∫ x, x ^ n ∂μ : ℝ) : ℂ) := Iff.rfl

namespace IsMomentDistribution
variable {φ : A →ₗ[ℂ] ℂ} {a : A} {μ : Measure ℝ}
/-- A moment distribution is a probability measure. -/
theorem isProbabilityMeasure (h : IsMomentDistribution φ a μ) : IsProbabilityMeasure μ := h.1

/-- Every power `x ↦ x ^ n` is integrable with respect to a moment distribution. -/
theorem integrable_pow (h : IsMomentDistribution φ a μ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) μ := h.2.1 n

/-- The algebraic moments of `a` match the real moments of `μ`. -/
theorem ncMoment_eq (h : IsMomentDistribution φ a μ) (n : ℕ) :
    ncMoment φ a n = ((∫ x, x ^ n ∂μ : ℝ) : ℂ) := h.2.2 n

/-- Any functional admitting a moment distribution for `a` satisfies `φ 1 = 1`. -/
theorem map_one (h : IsMomentDistribution φ a μ) : φ 1 = 1 := by have := h.1; simpa using h.2.2 0

/-- Every algebraic moment of an element admitting a moment distribution is real. -/
theorem im_ncMoment_eq_zero (h : IsMomentDistribution φ a μ) (n : ℕ) :
    (ncMoment φ a n).im = 0 := by rw [h.ncMoment_eq n, Complex.ofReal_im]
end IsMomentDistribution
end MomentDistribution
end NoncommutativeStates

section Witnesses
private abbrev Mat2Q := Matrix (Fin 2) (Fin 2) ℚ

private abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ

private def stateQ00 : Mat2Q →ₗ[ℚ] ℚ := ⟨⟨fun M ↦ M 0 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma stateQ00_apply (M : Mat2Q) : stateQ00 M = M 0 0 := rfl

private def stateC00 : Mat2C →ₗ[ℂ] ℂ := ⟨⟨fun M ↦ M 0 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma stateC00_apply (M : Mat2C) : stateC00 M = M 0 0 := rfl

private def proj00Q : Mat2Q := Matrix.single 0 0 1

private def proj11Q : Mat2Q := Matrix.single 1 1 1

private def diagSubalg (p : Mat2Q) (hp : p * p = p) : NonUnitalSubalgebra ℚ Mat2Q where
  carrier := {M : Mat2Q | ∃ r : ℚ, M = r • p}
  add_mem' := by rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨r + s, by rw [add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r * s, by rw [smul_mul_assoc, mul_smul_comm, smul_smul, hp]⟩
  smul_mem' := by rintro c _ ⟨r, rfl⟩; exact ⟨c * r, by rw [mul_smul]⟩

private lemma proj00Q_idem : proj00Q * proj00Q = proj00Q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj00Q, Matrix.mul_apply]

private lemma proj11Q_idem : proj11Q * proj11Q = proj11Q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj11Q, Matrix.mul_apply]

private lemma fin2_not_lt_lt {a b c : Fin 2} (h1 : a < b) (h2 : b < c) : False := by
  have : (a : ℕ) < b := h1; have : (b : ℕ) < c := h2; omega

private lemma isPosUnitalState_stateC00 : IsPosUnitalState stateC00 := by
  refine ⟨by simp [stateC00_apply], fun M ↦ ?_⟩
  have hmul : (star M * M) 0 0 =
      (starRingEnd ℂ) (M 0 0) * M 0 0 + (starRingEnd ℂ) (M 1 0) * M 1 0 := by
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two]
  rw [stateC00_apply, hmul]
  refine ⟨?_, by simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring⟩
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg (M 0 0).re, mul_self_nonneg (M 0 0).im,
    mul_self_nonneg (M 1 0).re, mul_self_nonneg (M 1 0).im]

/-- Non-vacuity and non-tautology witness for `IsBmPeakTriple` on `Fin 2 × Fin 2`. -/
theorem exists_isBmPeakTriple_and_not :
    ∃ (p₁ p₂ p₃ q₁ q₂ q₃ : Fin 2 × Fin 2),
      IsBmPeakTriple p₁ p₂ p₃ ∧ ¬ IsBmPeakTriple q₁ q₂ q₃ :=
  ⟨(1, 0), (0, 1), (0, 0), (0, 0), (0, 1), (1, 1),
    Or.inr (Or.inl ⟨⟨fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h.2 (by decide)⟩,
      lt_of_le_of_ne (by decide) (by decide)⟩),
    fun h ↦ (isBmPeakTriple_iff_not_le.1 h).2.2 (by decide)⟩

/-- Non-vacuity and non-tautology witness for `IsBmValleySeq` on `Fin 2 × Fin 2`. -/
theorem exists_isBmValleySeq_and_not :
    ∃ (ξ₁ ξ₂ : Fin 3 → Fin 2 × Fin 2), IsBmValleySeq ξ₁ ∧ ¬ IsBmValleySeq ξ₂ := by
  refine ⟨![(1, 0), (0, 0), (0, 1)], ![(1, 0), (0, 1), (0, 0)],
    ⟨1, 1, le_rfl, Or.inr (by decide), ?_, fun _ _ h1 h2 ↦ by omega, ?_⟩, ?_⟩
  · intro j _ _; obtain rfl : j = 0 := by omega
    exact (show ((0 : Fin 2), (0 : Fin 2)) < (1, 0) from lt_of_le_of_ne (by decide) (by decide))
  · intro j _ _; obtain rfl : j = 1 := by omega
    exact (show ((0 : Fin 2), (0 : Fin 2)) < (0, 1) from lt_of_le_of_ne (by decide) (by decide))
  · rw [isBmValleySeq_iff_no_adj_eq_and_no_peak]
    exact fun ⟨_, hno⟩ ↦ hno 0 (by decide)
      (Or.inr (Or.inl ⟨⟨fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h.2 (by decide)⟩,
        lt_of_le_of_ne (by decide) (by decide)⟩))

/-- Non-vacuity and non-tautology witness for `IsMonotoneIndependent` (and `IsBmIndependent` on
`Fin 2`) over `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem exists_isMonotoneIndependent_and_not :
    ∃ (φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ)
      (I₁ I₂ : Fin 2 → NonUnitalSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)),
      φ 1 = 1 ∧ (∀ i, I₁ i ≠ ⊥) ∧ IsMonotoneIndependent φ I₁ ∧ IsBmIndependent φ I₁ ∧
        ¬ IsMonotoneIndependent φ I₂ := by
  let I₁ : Fin 2 → NonUnitalSubalgebra ℚ Mat2Q :=
    ![diagSubalg proj00Q proj00Q_idem, diagSubalg proj11Q proj11Q_idem]
  have hlt : ∀ {x y : Fin 2}, x < y → x = 0 ∧ y = 1 := fun {x y} h ↦ by
    have hx : (x : ℕ) < y := h; have hy : (y : ℕ) < 2 := y.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hmono : IsMonotoneIndependent stateQ00 I₁ := by
    refine ⟨fun ξ ρ η ⟨h1, h2⟩ a₁ a₂ a₃ ha₁ ha₂ ha₃ ↦ ?_, fun n hn ξ ⟨m, hm, hd, hi⟩ a ha ↦ ?_⟩
    · rw [(hlt h1).1] at ha₁; rw [(hlt h1).2] at ha₂; rw [(hlt h2).1] at ha₃
      obtain ⟨r₁, rfl⟩ := ha₁; obtain ⟨r₂, rfl⟩ := ha₂; obtain ⟨r₃, rfl⟩ := ha₃
      simp [stateQ00_apply, proj00Q, proj11Q]
    · have hlen : n ≤ 3 := by
        by_contra hgt
        have hm_le : m ≤ 1 := by
          by_contra hm2
          exact fin2_not_lt_lt (hd 1 (by omega) (by omega)) (hd 0 (by omega) (by omega))
        exact fin2_not_lt_lt (hi m (by omega) le_rfl) (hi (m + 1) (by omega) (Nat.le_succ m))
      match n, hn, ξ, a, ha, hd, hi with
      | 1, _, _, a, _, _, _ => simp [List.ofFn_succ]
      | 2, _, ξ, a, ha, hd, hi =>
        have h0 := ha 0; have h1 := ha 1
        obtain ⟨hξa, hξb⟩ | ⟨hξa, hξb⟩ := if h0m : 0 < m then
            Or.inl (hlt (show ξ 1 < ξ 0 from hd 0 (by omega) h0m))
          else Or.inr (hlt (show ξ 0 < ξ 1 from hi 0 (by omega) (by omega)))
        · rw [hξb] at h0; rw [hξa] at h1; obtain ⟨r₀, hr₀⟩ := h0; obtain ⟨r₁, hr₁⟩ := h1
          simp [List.ofFn_succ, Fin.prod_univ_two, hr₀, hr₁, stateQ00_apply, proj00Q, proj11Q]
        · rw [hξa] at h0; rw [hξb] at h1; obtain ⟨r₀, hr₀⟩ := h0; obtain ⟨r₁, hr₁⟩ := h1
          simp [List.ofFn_succ, Fin.prod_univ_two, hr₀, hr₁, stateQ00_apply, proj00Q, proj11Q]
      | 3, _, ξ, a, ha, hd, hi =>
        have hm1 : m = 1 := by
          by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
          · obtain rfl : m = 0 := by omega
            exact fin2_not_lt_lt (hi 0 (by omega) le_rfl) (hi 1 (by omega) (by omega))
          · exact fin2_not_lt_lt (hd 1 (by omega) (by omega)) (hd 0 (by omega) (by omega))
        subst hm1; obtain ⟨hξ1, hξ0⟩ := hlt (show ξ 1 < ξ 0 from hd 0 (by omega) (by omega))
        have h0 := ha 0; have h1 := ha 1; rw [hξ0] at h0; rw [hξ1] at h1
        obtain ⟨r₀, hr₀⟩ := h0; obtain ⟨r₁, hr₁⟩ := h1
        simp [List.ofFn_succ, Fin.prod_univ_three, hr₀, hr₁, ← mul_assoc, stateQ00_apply,
          proj00Q, proj11Q]
  refine ⟨stateQ00, I₁, fun _ ↦ ⊤, by simp [stateQ00_apply], fun i hbot ↦ ?_, hmono,
    isBmIndependent_iff_isMonotoneIndependent.2 hmono, fun hnot ↦ ?_⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have hmem : proj00Q ∈ I₁ 0 := ⟨1, by simp⟩; rw [hbot] at hmem
      have h0 := congrArg (fun M : Mat2Q ↦ M 0 0) (NonUnitalAlgebra.mem_bot.1 hmem)
      simp [proj00Q] at h0
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      have hmem : proj11Q ∈ I₁ (Fin.succ 0) := ⟨1, by simp⟩; rw [hbot] at hmem
      have h1 := congrArg (fun M : Mat2Q ↦ M 1 1) (NonUnitalAlgebra.mem_bot.1 hmem)
      simp [proj11Q] at h1
  · let B : Mat2Q := Matrix.single 0 1 1 + Matrix.single 1 0 1
    have hval : IsMonotoneValleySeq (fun i : Fin 2 ↦ i) :=
      ⟨0, Or.inr (by decide), fun _ _ h0 ↦ (Nat.not_lt_zero _ h0).elim, fun j _ _ ↦ by
        obtain rfl : j = 0 := by omega
        exact (show (0 : Fin 2) < 1 from lt_of_le_of_ne (by decide) (by decide))⟩
    have hmul := hnot.2 2 (by decide) (fun i : Fin 2 ↦ i) hval (fun _ ↦ B) (fun _ ↦ trivial)
    have hlhs : stateQ00 (List.ofFn (fun _ : Fin 2 ↦ B)).prod = 1 := by
      simp [List.ofFn_succ, stateQ00_apply, B, add_mul, mul_add]
    have hrhs : (∏ _ : Fin 2, stateQ00 B) = 0 := by simp [stateQ00_apply, B]
    rw [hlhs, hrhs] at hmul; norm_num at hmul

/-- Non-vacuity and non-tautology witness for `IsBmIndependent` on `DiscretePoset (Fin 2)`. -/
theorem exists_isBmIndependent_discretePoset_and_not :
    ∃ (φ : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] ℚ)
      (I₁ I₂ : DiscretePoset (Fin 2) → NonUnitalSubalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ)),
      φ 1 = 1 ∧ (∀ x, I₁ x ≠ ⊥) ∧ IsBmIndependent φ I₁ ∧ ¬ IsBmIndependent φ I₂ := by
  obtain ⟨φ, J₁, J₂, h1, hne, hbool, hnot⟩ := exists_isBooleanIndependent_and_not
  exact ⟨φ, J₁ ∘ DiscretePoset.val, J₂ ∘ DiscretePoset.val, h1, fun x ↦ hne x.val,
    isBmIndependent_discretePoset_iff.2 hbool, fun h ↦ hnot (isBmIndependent_discretePoset_iff.1 h)⟩

/-- Non-vacuity and non-tautology witness for `IsPosUnitalState` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_isPosUnitalState_and_not :
    ∃ (φ₁ φ₂ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ), IsPosUnitalState φ₁ ∧ ¬ IsPosUnitalState φ₂ :=
  ⟨stateC00, -stateC00, isPosUnitalState_stateC00, fun h ↦ by
    have h1 := congrArg Complex.re h.1; simp [stateC00_apply] at h1; norm_num at h1⟩

/-- Non-vacuity and non-tautology witness for `IsMomentDistribution` on `Matrix (Fin 2) (Fin 2) ℂ`.
-/
theorem exists_isMomentDistribution_and_not :
    ∃ (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (a : Matrix (Fin 2) (Fin 2) ℂ) (μ₁ μ₂ : Measure ℝ),
      IsPosUnitalState φ ∧ IsSelfAdjoint a ∧
        IsMomentDistribution φ a μ₁ ∧ ¬ IsMomentDistribution φ a μ₂ := by
  let a : Mat2C := Matrix.diagonal ![(2 : ℂ), (-1 : ℂ)]
  refine ⟨stateC00, a, Measure.dirac (2 : ℝ), Measure.dirac (0 : ℝ), isPosUnitalState_stateC00,
    by rw [IsSelfAdjoint]; ext i j; fin_cases i <;> fin_cases j <;> simp [a],
    ⟨inferInstance, fun _ ↦ integrable_dirac (by simp), fun n ↦ ?_⟩, fun hnot ↦ ?_⟩
  · rw [integral_dirac]; simp [stateC00_apply, a, Matrix.diagonal_pow]
  · have h1 := hnot.2.2 1; rw [integral_dirac] at h1; simp [stateC00_apply, a] at h1
end Witnesses

end ProbabilityTheory
