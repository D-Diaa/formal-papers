module

public import PaperLib.Optimization.FirstOrder.PerturbationResilience
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Proximity-Based Superiorization, Strong Perturbation Resilience, and Proximity-Target Curves

This module develops the proximity-based superiorization framework on arbitrary carriers and real
normed spaces:

1. `ε`-compatibility and the unique `ε`-output of a sequence with respect to a proximity function;
2. bounded perturbation sequences and strong perturbation resilience of an algorithmic operator;
3. nonascending directions, backtracking termination, the relational and executable forms of the
   general superiorized algorithm (Algorithm 3), and its `ε'`-output guarantee under strong
   perturbation resilience;
4. monotone-proximity sequences, piecewise-linear proximity-target curves, their uniqueness and
   functional graph property, and the better-targeted comparison relation;
5. general interlaced superiorization orbits and the superiorization guarantee predicate;
6. nontrivial positive and negative separation witnesses on `ℝ`.

## Main declarations

- `Optimization.IsEpsCompatible`, `Optimization.IsEpsOutputIndex`, `Optimization.HasEpsOutput`,
  `Optimization.IsEpsOutput`, `Optimization.epsOutputIndex`, `Optimization.epsOutput`:
  `ε`-compatibility and the canonical `ε`-output index and value, with `_def`, `_iff`,
  `IsEpsOutputIndex.unique`, `IsEpsOutput.unique`, `hasEpsOutput_iff_exists_le`,
  `isEpsOutputIndex_epsOutputIndex`, `isEpsOutput_epsOutput`, `epsOutput_eq_of_isEpsOutput`,
  `HasEpsOutput.mono`, and `epsOutputIndex_antitone`.
- `Optimization.IsBoundedPerturbedSeq`, `Optimization.IsStronglyPerturbationResilient`:
  boundedly perturbed sequences and strong perturbation resilience on real normed spaces, with
  `_def` and `_iff`.
- `Optimization.IsNonascending`, `Optimization.exists_backtrack_index`,
  `Optimization.IsAlg3Sequence`, `Optimization.alg3Run`, `Optimization.isAlg3Sequence_alg3Run`,
  `Optimization.IsAlg3Sequence.isBoundedPerturbedSeq`,
  `Optimization.IsAlg3Sequence.hasEpsOutput_of_isStronglyPerturbationResilient`:
  nonascending directions, backtracking termination, Algorithm 3 (relational specification and
  constructive runner), bounded-perturbation reduction, and `ε'`-output preservation under strong
  perturbation resilience.
- `Optimization.IsMonotoneProximity`, `Optimization.proximityTargetCurve`,
  `Optimization.proximityTargetFunction`, `Optimization.IsBetterTargeted`: monotone proximity
  windows, piecewise-linear proximity-target curves (membership, strip-segment characterization,
  strip inclusion, uniqueness, single-valuedness, and canonical graph function), and the
  better-targeted comparison relation (reflexivity, overlap antisymmetry, and overlap
  transitivity).
- `Optimization.interlacedDirection`, `Optimization.interlacedOrbit`,
  `Optimization.isBoundedPerturbedSeq_interlacedOrbit`,
  `Optimization.SatisfiesSuperiorizationGuarantee`: normalized interlaced perturbation directions,
  interlaced superiorization orbits, and the superiorization guarantee predicate.
- `Optimization.isStronglyPerturbationResilient_half`,
  `Optimization.not_isStronglyPerturbationResilient_jump`,
  `Optimization.exists_isNonascending_and_not`,
  `Optimization.exists_isMonotoneProximity_and_not`,
  `Optimization.exists_isBetterTargeted_and_incomparable`:
  nontrivial positive and negative separation witnesses on `ℝ`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### `ε`-compatibility and `ε`-output of a sequence -/

section EpsOutput

variable {X : Type*}

/-- A point `z` is `ε`-compatible with respect to domain `Λ` and proximity function `prox` if
`z ∈ Λ` and `prox z ≤ ε`. -/
def IsEpsCompatible (Λ : Set X) (prox : X → ℝ) (ε : ℝ) (z : X) : Prop :=
  z ∈ Λ ∧ prox z ≤ ε

/-- Definitional unfolding of `IsEpsCompatible`. -/
theorem isEpsCompatible_def (Λ : Set X) (prox : X → ℝ) (ε : ℝ) (z : X) :
    IsEpsCompatible Λ prox ε z = (z ∈ Λ ∧ prox z ≤ ε) :=
  rfl

theorem isEpsCompatible_iff {Λ : Set X} {prox : X → ℝ} {ε : ℝ} {z : X} :
    IsEpsCompatible Λ prox ε z ↔ z ∈ Λ ∧ prox z ≤ ε :=
  Iff.rfl

/-- An index `K` is the `ε`-output index of a sequence `x` with respect to `prox` if
`prox (x K) ≤ ε` and every strictly earlier iterate has `ε < prox (x k)`. -/
def IsEpsOutputIndex (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) (K : ℕ) : Prop :=
  prox (x K) ≤ ε ∧ ∀ k < K, ε < prox (x k)

/-- Definitional unfolding of `IsEpsOutputIndex`. -/
theorem isEpsOutputIndex_def (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) (K : ℕ) :
    IsEpsOutputIndex prox ε x K = (prox (x K) ≤ ε ∧ ∀ k < K, ε < prox (x k)) :=
  rfl

theorem isEpsOutputIndex_iff {prox : X → ℝ} {ε : ℝ} {x : ℕ → X} {K : ℕ} :
    IsEpsOutputIndex prox ε x K ↔ prox (x K) ≤ ε ∧ ∀ k < K, ε < prox (x k) :=
  Iff.rfl

/-- The `ε`-output index of a sequence, when it exists, is unique. -/
theorem IsEpsOutputIndex.unique {prox : X → ℝ} {ε : ℝ} {x : ℕ → X} {K₁ K₂ : ℕ}
    (h₁ : IsEpsOutputIndex prox ε x K₁) (h₂ : IsEpsOutputIndex prox ε x K₂) : K₁ = K₂ := by
  rcases lt_trichotomy K₁ K₂ with hlt | rfl | hgt
  · exact absurd h₁.1 (not_le_of_gt (h₂.2 K₁ hlt))
  · rfl
  · exact absurd h₂.1 (not_le_of_gt (h₁.2 K₂ hgt))

/-- A sequence `x` has an `ε`-output with respect to `prox` if some index `K` is an `ε`-output
index. -/
def HasEpsOutput (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) : Prop :=
  ∃ K, IsEpsOutputIndex prox ε x K

/-- Definitional unfolding of `HasEpsOutput`. -/
theorem hasEpsOutput_def (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) :
    HasEpsOutput prox ε x = ∃ K, IsEpsOutputIndex prox ε x K :=
  rfl

theorem hasEpsOutput_iff {prox : X → ℝ} {ε : ℝ} {x : ℕ → X} :
    HasEpsOutput prox ε x ↔ ∃ K, IsEpsOutputIndex prox ε x K :=
  Iff.rfl

/-- A sequence has an `ε`-output if and only if at least one iterate achieves `prox (x k) ≤ ε`. -/
theorem hasEpsOutput_iff_exists_le {prox : X → ℝ} {ε : ℝ} {x : ℕ → X} :
    HasEpsOutput prox ε x ↔ ∃ k, prox (x k) ≤ ε := by
  classical
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K, hK.1⟩, fun h ↦ ?_⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun k hk ↦ not_le.mp (Nat.find_min h hk)⟩

/-- Having an `ε`-output is monotone in the tolerance `ε`. -/
theorem HasEpsOutput.mono {prox : X → ℝ} {ε₁ ε₂ : ℝ} {x : ℕ → X}
    (h : HasEpsOutput prox ε₁ x) (hε : ε₁ ≤ ε₂) : HasEpsOutput prox ε₂ x := by
  rw [hasEpsOutput_iff_exists_le] at h ⊢
  exact h.imp fun _ hk ↦ hk.trans hε

/-- A point `y` is the `ε`-output of a sequence `x` with respect to `prox` if `y = x K` where `K`
is the `ε`-output index of `x`. -/
def IsEpsOutput (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) (y : X) : Prop :=
  ∃ K, IsEpsOutputIndex prox ε x K ∧ y = x K

/-- Definitional unfolding of `IsEpsOutput`. -/
theorem isEpsOutput_def (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) (y : X) :
    IsEpsOutput prox ε x y = ∃ K, IsEpsOutputIndex prox ε x K ∧ y = x K :=
  rfl

theorem isEpsOutput_iff {prox : X → ℝ} {ε : ℝ} {x : ℕ → X} {y : X} :
    IsEpsOutput prox ε x y ↔ ∃ K, IsEpsOutputIndex prox ε x K ∧ y = x K :=
  Iff.rfl

/-- The `ε`-output of a sequence, when it exists, is unique. -/
theorem IsEpsOutput.unique {prox : X → ℝ} {ε : ℝ} {x : ℕ → X} {y₁ y₂ : X}
    (h₁ : IsEpsOutput prox ε x y₁) (h₂ : IsEpsOutput prox ε x y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨K₁, hK₁, rfl⟩
  rcases h₂ with ⟨K₂, hK₂, rfl⟩
  rw [hK₁.unique hK₂]

/-- Canonical `ε`-output index of `x` with respect to `prox`: the least index `k` with
`prox (x k) ≤ ε`, defaulting to `0` when no such index exists. -/
noncomputable def epsOutputIndex (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) : ℕ := by
  classical
  exact dite (∃ k, prox (x k) ≤ ε) Nat.find (fun _ ↦ 0)

/-- Definitional unfolding of `epsOutputIndex`. -/
theorem epsOutputIndex_def (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) :
    epsOutputIndex prox ε x = by
      classical
      exact dite (∃ k, prox (x k) ≤ ε) Nat.find (fun _ ↦ 0) :=
  rfl

/-- When `x` has an `ε`-output, `epsOutputIndex prox ε x` is its `ε`-output index. -/
theorem isEpsOutputIndex_epsOutputIndex {prox : X → ℝ} {ε : ℝ} {x : ℕ → X}
    (h : HasEpsOutput prox ε x) :
    IsEpsOutputIndex prox ε x (epsOutputIndex prox ε x) := by
  classical
  have hex : ∃ k, prox (x k) ≤ ε := hasEpsOutput_iff_exists_le.mp h
  rw [epsOutputIndex_def, dite_eq_left hex]
  exact ⟨Nat.find_spec hex, fun k hk ↦ not_le.mp (Nat.find_min hex hk)⟩

/-- Enlarging the tolerance `ε` cannot increase the `ε`-output index whenever the smaller tolerance
already has an output. -/
theorem epsOutputIndex_antitone {prox : X → ℝ} {ε₁ ε₂ : ℝ} {x : ℕ → X}
    (h₁ : HasEpsOutput prox ε₁ x) (hε : ε₁ ≤ ε₂) :
    epsOutputIndex prox ε₂ x ≤ epsOutputIndex prox ε₁ x := by
  have hi₁ := isEpsOutputIndex_epsOutputIndex h₁
  have hi₂ := isEpsOutputIndex_epsOutputIndex (h₁.mono hε)
  by_contra hgt
  linarith [hi₁.1, hi₂.2 _ (Nat.lt_of_not_ge hgt)]

/-- Canonical `ε`-output of `x` with respect to `prox`, equal to `x (epsOutputIndex prox ε x)`. -/
noncomputable def epsOutput (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) : X :=
  x (epsOutputIndex prox ε x)

/-- Definitional unfolding of `epsOutput`. -/
theorem epsOutput_def (prox : X → ℝ) (ε : ℝ) (x : ℕ → X) :
    epsOutput prox ε x = x (epsOutputIndex prox ε x) :=
  rfl

/-- When `x` has an `ε`-output, `epsOutput prox ε x` is its `ε`-output. -/
theorem isEpsOutput_epsOutput {prox : X → ℝ} {ε : ℝ} {x : ℕ → X}
    (h : HasEpsOutput prox ε x) :
    IsEpsOutput prox ε x (epsOutput prox ε x) :=
  ⟨epsOutputIndex prox ε x, isEpsOutputIndex_epsOutputIndex h, rfl⟩

/-- Any `ε`-output of `x` equals the canonical `epsOutput prox ε x`. -/
theorem epsOutput_eq_of_isEpsOutput {prox : X → ℝ} {ε : ℝ} {x : ℕ → X} {y : X}
    (h : IsEpsOutput prox ε x y) :
    epsOutput prox ε x = y := by
  rcases h with ⟨K, hK, rfl⟩
  exact (isEpsOutput_epsOutput ⟨K, hK⟩).unique ⟨K, hK, rfl⟩

end EpsOutput

/-! ### Bounded perturbations and strong perturbation resilience -/

section StrongPerturbationResilience

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A sequence `y` is a boundedly perturbed sequence for an operator `A : X → X` if there exist
nonnegative summable step sizes `β : ℕ → ℝ` and a bounded sequence of directions `v : ℕ → X` such
that `y (k + 1) = A (y k + β k • v k)` for all `k`. -/
def IsBoundedPerturbedSeq (A : X → X) (y : ℕ → X) : Prop :=
  ∃ (β : ℕ → ℝ) (v : ℕ → X),
    (∀ k, 0 ≤ β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range v) ∧
      ∀ k, y (k + 1) = A (y k + β k • v k)

/-- Definitional unfolding of `IsBoundedPerturbedSeq`. -/
theorem isBoundedPerturbedSeq_def (A : X → X) (y : ℕ → X) :
    IsBoundedPerturbedSeq A y =
      (∃ (β : ℕ → ℝ) (v : ℕ → X),
        (∀ k, 0 ≤ β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range v) ∧
          ∀ k, y (k + 1) = A (y k + β k • v k)) :=
  rfl

theorem isBoundedPerturbedSeq_iff {A : X → X} {y : ℕ → X} :
    IsBoundedPerturbedSeq A y ↔
      ∃ (β : ℕ → ℝ) (v : ℕ → X),
        (∀ k, 0 ≤ β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range v) ∧
          ∀ k, y (k + 1) = A (y k + β k • v k) :=
  Iff.rfl

/-- Equivalence between `Optimization.IsBoundedPerturbedSeq` and existence of a bounded
perturbation `Optimization.IsBoundedPerturbation β v` driving `y = perturbedIter A β v (y 0)`. -/
theorem isBoundedPerturbedSeq_iff_isBoundedPerturbation {A : X → X} {y : ℕ → X} :
    IsBoundedPerturbedSeq A y ↔
      ∃ (β : ℕ → ℝ) (v : ℕ → X),
        IsBoundedPerturbation β v ∧ ∀ k, y k = perturbedIter A β v (y 0) k := by
  constructor
  · rintro ⟨β, v, hnn, hsum, hbdd, hstep⟩
    exact ⟨β, v, ⟨hnn, hsum, hbdd⟩, eq_perturbedIter_of_succ hstep⟩
  · rintro ⟨β, v, ⟨hnn, hsum, hbdd⟩, heq⟩
    refine ⟨β, v, hnn, hsum, hbdd, fun k ↦ ?_⟩
    rw [heq (k + 1), heq k, perturbedIter_succ]

/-- An operator `A : X → X` is strongly perturbation resilient with respect to domain `Λ` and
proximity function `prox` if:
1. there exists `ε > 0` for which every unperturbed orbit starting in `Λ` has an `ε`-output; and
2. for every `ε > 0` with this property and every `ε' > ε`, every boundedly perturbed sequence
   starting in `Λ` has an `ε'`-output. -/
def IsStronglyPerturbationResilient (Λ : Set X) (prox : X → ℝ) (A : X → X) : Prop :=
  (∃ ε > 0, ∀ x₀ ∈ Λ, HasEpsOutput prox ε (fun k ↦ A^[k] x₀)) ∧
    (∀ ε > 0, (∀ x₀ ∈ Λ, HasEpsOutput prox ε (fun k ↦ A^[k] x₀)) →
      ∀ ε' > ε, ∀ y : ℕ → X, y 0 ∈ Λ → IsBoundedPerturbedSeq A y → HasEpsOutput prox ε' y)

/-- Definitional unfolding of `IsStronglyPerturbationResilient`. -/
theorem isStronglyPerturbationResilient_def (Λ : Set X) (prox : X → ℝ) (A : X → X) :
    IsStronglyPerturbationResilient Λ prox A =
      ((∃ ε > 0, ∀ x₀ ∈ Λ, HasEpsOutput prox ε (fun k ↦ A^[k] x₀)) ∧
        (∀ ε > 0, (∀ x₀ ∈ Λ, HasEpsOutput prox ε (fun k ↦ A^[k] x₀)) →
          ∀ ε' > ε, ∀ y : ℕ → X, y 0 ∈ Λ → IsBoundedPerturbedSeq A y →
            HasEpsOutput prox ε' y)) :=
  rfl

theorem isStronglyPerturbationResilient_iff {Λ : Set X} {prox : X → ℝ} {A : X → X} :
    IsStronglyPerturbationResilient Λ prox A ↔
      (∃ ε > 0, ∀ x₀ ∈ Λ, HasEpsOutput prox ε (fun k ↦ A^[k] x₀)) ∧
        (∀ ε > 0, (∀ x₀ ∈ Λ, HasEpsOutput prox ε (fun k ↦ A^[k] x₀)) →
          ∀ ε' > ε, ∀ y : ℕ → X, y 0 ∈ Λ → IsBoundedPerturbedSeq A y →
            HasEpsOutput prox ε' y) :=
  Iff.rfl

end StrongPerturbationResilience

/-! ### Nonascending vectors and Algorithm 3 -/

section NonascendingAndAlg3

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A vector `d` is nonascending for `φ : X → ℝ` at `y` if `‖d‖ ≤ 1` and there exists `δ > 0` such
that `φ (y + t • d) ≤ φ y` for every `t ∈ [0, δ]`. -/
def IsNonascending (φ : X → ℝ) (y d : X) : Prop :=
  ‖d‖ ≤ 1 ∧ ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, φ (y + t • d) ≤ φ y

/-- Definitional unfolding of `IsNonascending`. -/
theorem isNonascending_def (φ : X → ℝ) (y d : X) :
    IsNonascending φ y d =
      (‖d‖ ≤ 1 ∧ ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, φ (y + t • d) ≤ φ y) :=
  rfl

theorem isNonascending_iff {φ : X → ℝ} {y d : X} :
    IsNonascending φ y d ↔ ‖d‖ ≤ 1 ∧ ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, φ (y + t • d) ≤ φ y :=
  Iff.rfl

/-- The zero vector is always nonascending for any function at any point. -/
theorem isNonascending_zero (φ : X → ℝ) (y : X) : IsNonascending φ y 0 :=
  ⟨by simp, 1, one_pos, fun _ _ ↦ by simp⟩

/-- A nonascending vector has norm at most `1`. -/
theorem IsNonascending.norm_le_one {φ : X → ℝ} {y d : X} (h : IsNonascending φ y d) : ‖d‖ ≤ 1 :=
  h.1

/-- For a function `φ` convex on `s` with `y ∈ s` and `y + δ • d ∈ s` (`δ > 0`), if `‖d‖ ≤ 1` and
`φ (y + δ • d) ≤ φ y`, then `d` is nonascending for `φ` at `y`. -/
theorem isNonascending_of_convexOn_of_le {φ : X → ℝ} {s : Set X} {y d : X} {δ : ℝ}
    (hconv : ConvexOn ℝ s φ) (hy : y ∈ s) (hδ : 0 < δ) (hyd : y + δ • d ∈ s)
    (hd : ‖d‖ ≤ 1) (hle : φ (y + δ • d) ≤ φ y) :
    IsNonascending φ y d := by
  refine ⟨hd, δ, hδ, fun t ht ↦ ?_⟩
  have h0 : 0 ≤ t / δ := div_nonneg ht.1 hδ.le
  have h1 : 0 ≤ 1 - t / δ := sub_nonneg.mpr ((div_le_one hδ).mpr ht.2)
  have hsum : (1 - t / δ) + t / δ = 1 := sub_add_cancel 1 (t / δ)
  have hcomb : (1 - t / δ) • y + (t / δ) • (y + δ • d) = y + t • d := by
    rw [smul_add, ← add_assoc, ← add_smul, hsum, one_smul, smul_smul, div_mul_cancel₀ _ hδ.ne']
  have hcv := hconv.2 hy hyd h1 h0 hsum
  rw [hcomb] at hcv
  calc
    φ (y + t • d) ≤ (1 - t / δ) * φ y + (t / δ) * φ (y + δ • d) := hcv
    _ ≤ (1 - t / δ) * φ y + (t / δ) * φ y := by gcongr
    _ = φ y := by rw [← add_mul, hsum, one_mul]

/-- Backtracking termination: if `η` is a positive summable step-size sequence, `d` is nonascending
for `φ` at `z`, and `φ z ≤ φ y`, then from any starting index `ℓ₀` there exists `ℓ ≥ ℓ₀` such that
`φ (z + η ℓ • d) ≤ φ y`. -/
theorem exists_backtrack_index {φ : X → ℝ} {η : ℕ → ℝ} {y z d : X}
    (hη_pos : ∀ ℓ, 0 < η ℓ) (hη_sum : Summable η)
    (hd : IsNonascending φ z d) (hz : φ z ≤ φ y) (ℓ₀ : ℕ) :
    ∃ ℓ ≥ ℓ₀, φ (z + η ℓ • d) ≤ φ y := by
  rcases hd with ⟨_, δ, hδ, hstep⟩
  have hev := Filter.eventually_atTop.mp (hη_sum.tendsto_atTop_zero.eventually (Iio_mem_nhds hδ))
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨max ℓ₀ N₀, le_max_left _ _, ?_⟩
  exact (hstep (η (max ℓ₀ N₀)) ⟨(hη_pos _).le, (hN₀ _ (le_max_right _ _)).le⟩).trans hz

/-- Relational specification of Algorithm 3 (the general superiorized version of a basic algorithm
`A` with objective `φ`, step-size kernel `η`, and `N` inner perturbation steps per outer
iteration). Strict lexicographical monotonicity of `idx` models the strictly increasing global step
counter across inner and outer iterations. -/
def IsAlg3Sequence (A : X → X) (φ : X → ℝ) (η : ℕ → ℝ) (N : ℕ) (y : ℕ → X) : Prop :=
  0 < N ∧ (∀ ℓ, 0 < η ℓ) ∧ Summable η ∧
    ∃ (yInner v : ℕ → ℕ → X) (idx : ℕ → ℕ → ℕ),
      (∀ k, yInner k 0 = y k) ∧
      (∀ k n, n < N → IsNonascending φ (yInner k n) (v k n)) ∧
      (∀ k n, n < N →
        yInner k (n + 1) = yInner k n + η (idx k n) • v k n ∧
        φ (yInner k (n + 1)) ≤ φ (y k)) ∧
      (∀ k₁ n₁ k₂ n₂, n₁ < N → n₂ < N →
        (k₁ < k₂ ∨ (k₁ = k₂ ∧ n₁ < n₂)) → idx k₁ n₁ < idx k₂ n₂) ∧
      (∀ k, y (k + 1) = A (yInner k N))

/-- Definitional unfolding of `IsAlg3Sequence`. -/
theorem isAlg3Sequence_def (A : X → X) (φ : X → ℝ) (η : ℕ → ℝ) (N : ℕ) (y : ℕ → X) :
    IsAlg3Sequence A φ η N y =
      (0 < N ∧ (∀ ℓ, 0 < η ℓ) ∧ Summable η ∧
        ∃ (yInner v : ℕ → ℕ → X) (idx : ℕ → ℕ → ℕ),
          (∀ k, yInner k 0 = y k) ∧
          (∀ k n, n < N → IsNonascending φ (yInner k n) (v k n)) ∧
          (∀ k n, n < N →
            yInner k (n + 1) = yInner k n + η (idx k n) • v k n ∧
            φ (yInner k (n + 1)) ≤ φ (y k)) ∧
          (∀ k₁ n₁ k₂ n₂, n₁ < N → n₂ < N →
            (k₁ < k₂ ∨ (k₁ = k₂ ∧ n₁ < n₂)) → idx k₁ n₁ < idx k₂ n₂) ∧
          (∀ k, y (k + 1) = A (yInner k N))) :=
  rfl

theorem isAlg3Sequence_iff {A : X → X} {φ : X → ℝ} {η : ℕ → ℝ} {N : ℕ} {y : ℕ → X} :
    IsAlg3Sequence A φ η N y ↔
      0 < N ∧ (∀ ℓ, 0 < η ℓ) ∧ Summable η ∧
        ∃ (yInner v : ℕ → ℕ → X) (idx : ℕ → ℕ → ℕ),
          (∀ k, yInner k 0 = y k) ∧
          (∀ k n, n < N → IsNonascending φ (yInner k n) (v k n)) ∧
          (∀ k n, n < N →
            yInner k (n + 1) = yInner k n + η (idx k n) • v k n ∧
            φ (yInner k (n + 1)) ≤ φ (y k)) ∧
          (∀ k₁ n₁ k₂ n₂, n₁ < N → n₂ < N →
            (k₁ < k₂ ∨ (k₁ = k₂ ∧ n₁ < n₂)) → idx k₁ n₁ < idx k₂ n₂) ∧
          (∀ k, y (k + 1) = A (yInner k N)) :=
  Iff.rfl

/-- Helper step for the constructive Algorithm 3 runner: returns the accepted index `ℓ ≥ ℓ₀` via
`Nat.find` when one exists, or `ℓ₀` otherwise. -/
noncomputable def alg3NextIdx (φ : X → ℝ) (dir : X → X) (η : ℕ → ℝ)
    (yBase z : X) (ℓ₀ : ℕ) : ℕ := by
  classical
  exact dite (∃ ℓ, ℓ₀ ≤ ℓ ∧ φ (z + η ℓ • dir z) ≤ φ yBase) Nat.find (fun _ ↦ ℓ₀)

private lemma alg3NextIdx_spec {φ : X → ℝ} {dir : X → X} {η : ℕ → ℝ} {yBase z : X} {ℓ₀ : ℕ}
    (hη_pos : ∀ ℓ, 0 < η ℓ) (hη_sum : Summable η)
    (hdir : IsNonascending φ z (dir z)) (hz : φ z ≤ φ yBase) :
    ℓ₀ ≤ alg3NextIdx φ dir η yBase z ℓ₀ ∧
      φ (z + η (alg3NextIdx φ dir η yBase z ℓ₀) • dir z) ≤ φ yBase := by
  classical
  have hex := exists_backtrack_index hη_pos hη_sum hdir hz ℓ₀
  rw [alg3NextIdx, dite_eq_left hex]
  exact Nat.find_spec hex

/-- Inner loop state `(point, nextCounter)` after `n` perturbation steps of Algorithm 3. -/
noncomputable def alg3InnerState (φ : X → ℝ) (dir : X → X) (η : ℕ → ℝ)
    (yBase : X) : ℕ → X × ℕ → X × ℕ
  | 0, s => s
  | n + 1, s =>
    let s' := alg3InnerState φ dir η yBase n s
    let ℓ := alg3NextIdx φ dir η yBase s'.1 s'.2
    (s'.1 + η ℓ • dir s'.1, ℓ + 1)

/-- Outer loop state `(point, nextCounter)` after `k` outer iterations of Algorithm 3. -/
noncomputable def alg3OuterState (A : X → X) (φ : X → ℝ) (dir : X → X) (η : ℕ → ℝ)
    (N : ℕ) (y₀ : X) : ℕ → X × ℕ
  | 0 => (y₀, 0)
  | k + 1 =>
    let s := alg3OuterState A φ dir η N y₀ k
    let sN := alg3InnerState φ dir η s.1 N s
    (A sN.1, sN.2)

/-- Concrete executable runner for Algorithm 3 starting from `y₀`, using `dir` to choose a
nonascending direction at each inner step and `Nat.find` for backtracking index selection. -/
noncomputable def alg3Run (A : X → X) (φ : X → ℝ) (dir : X → X) (η : ℕ → ℝ)
    (N : ℕ) (y₀ : X) (k : ℕ) : X :=
  (alg3OuterState A φ dir η N y₀ k).1

/-- Initial iterate of `alg3Run`. -/
@[simp]
theorem alg3Run_zero (A : X → X) (φ : X → ℝ) (dir : X → X) (η : ℕ → ℝ) (N : ℕ) (y₀ : X) :
    alg3Run A φ dir η N y₀ 0 = y₀ :=
  rfl

private lemma alg3InnerState_snd_mono (φ : X → ℝ) (dir : X → X) (η : ℕ → ℝ)
    (hη_pos : ∀ ℓ, 0 < η ℓ) (hη_sum : Summable η) (hdir : ∀ x, IsNonascending φ x (dir x))
    (yBase : X) (s : X × ℕ) (hφ : φ s.1 ≤ φ yBase) (n : ℕ) :
    φ (alg3InnerState φ dir η yBase n s).1 ≤ φ yBase ∧
      s.2 ≤ (alg3InnerState φ dir η yBase n s).2 := by
  induction n with
  | zero => exact ⟨hφ, le_rfl⟩
  | succ n ih =>
    have hstep := alg3NextIdx_spec (φ := φ) (dir := dir) (η := η)
      (yBase := yBase) (z := (alg3InnerState φ dir η yBase n s).1)
      (ℓ₀ := (alg3InnerState φ dir η yBase n s).2) hη_pos hη_sum (hdir _) ih.1
    exact ⟨hstep.2, ih.2.trans (hstep.1.trans (Nat.le_succ _))⟩

private lemma alg3InnerState_snd_strictMono (φ : X → ℝ) (dir : X → X) (η : ℕ → ℝ)
    (hη_pos : ∀ ℓ, 0 < η ℓ) (hη_sum : Summable η) (hdir : ∀ x, IsNonascending φ x (dir x))
    (yBase : X) (s : X × ℕ) (hφ : φ s.1 ≤ φ yBase) :
    StrictMono (fun n ↦ (alg3InnerState φ dir η yBase n s).2) :=
  strictMono_nat_of_lt_succ fun n ↦ Nat.lt_succ_of_le
    (alg3NextIdx_spec (dir := dir) (η := η) hη_pos hη_sum (hdir _)
      (alg3InnerState_snd_mono φ dir η hη_pos hη_sum hdir yBase s hφ n).1).1

private lemma alg3OuterState_snd_mono (A : X → X) (φ : X → ℝ) (dir : X → X) (η : ℕ → ℝ)
    (N : ℕ) (y₀ : X) (hη_pos : ∀ ℓ, 0 < η ℓ) (hη_sum : Summable η)
    (hdir : ∀ x, IsNonascending φ x (dir x)) :
    Monotone (fun k ↦ (alg3OuterState A φ dir η N y₀ k).2) :=
  monotone_nat_of_le_succ fun k ↦
    (alg3InnerState_snd_mono φ dir η hη_pos hη_sum hdir
      (alg3OuterState A φ dir η N y₀ k).1 (alg3OuterState A φ dir η N y₀ k) le_rfl N).2

/-- Whenever `0 < N`, `η` is positive and summable, and `dir` produces a nonascending direction at
every point, the constructive runner `alg3Run` terminates at every step and satisfies
`IsAlg3Sequence`. -/
theorem isAlg3Sequence_alg3Run {A : X → X} {φ : X → ℝ} {dir : X → X} {η : ℕ → ℝ}
    {N : ℕ} (y₀ : X) (hN : 0 < N) (hη_pos : ∀ ℓ, 0 < η ℓ) (hη_sum : Summable η)
    (hdir : ∀ x, IsNonascending φ x (dir x)) :
    IsAlg3Sequence A φ η N (alg3Run A φ dir η N y₀) := by
  refine ⟨hN, hη_pos, hη_sum, ?_⟩
  let st : ℕ → ℕ → X × ℕ := fun k n ↦
    alg3InnerState φ dir η (alg3OuterState A φ dir η N y₀ k).1 n
      (alg3OuterState A φ dir η N y₀ k)
  let yInner : ℕ → ℕ → X := fun k n ↦ (st k n).1
  let idx : ℕ → ℕ → ℕ := fun k n ↦
    alg3NextIdx φ dir η (alg3OuterState A φ dir η N y₀ k).1 (st k n).1 (st k n).2
  have hst_prop := fun k n ↦ alg3InnerState_snd_mono φ dir η hη_pos hη_sum hdir
    (alg3OuterState A φ dir η N y₀ k).1 (alg3OuterState A φ dir η N y₀ k) le_rfl n
  have hstep_prop : ∀ k n, (st k n).2 ≤ idx k n ∧
      φ ((st k n).1 + η (idx k n) • dir (st k n).1) ≤
        φ (alg3OuterState A φ dir η N y₀ k).1 :=
    fun k n ↦ alg3NextIdx_spec hη_pos hη_sum (hdir _) (hst_prop k n).1
  have hst_strict : ∀ k, StrictMono (fun n ↦ (st k n).2) := fun k ↦
    alg3InnerState_snd_strictMono φ dir η hη_pos hη_sum hdir _ _ le_rfl
  have houter_mono := alg3OuterState_snd_mono A φ dir η N y₀ hη_pos hη_sum hdir
  refine ⟨yInner, fun k n ↦ dir (yInner k n), idx, fun _ ↦ rfl,
    fun k n _ ↦ hdir (yInner k n), fun k n _ ↦ ⟨rfl, (hstep_prop k n).2⟩, ?_, fun _ ↦ rfl⟩
  intro k₁ n₁ k₂ n₂ hn₁ _ hlex
  have hsucc : idx k₁ n₁ + 1 = (st k₁ (n₁ + 1)).2 := rfl
  rcases hlex with hklt | ⟨rfl, hnlt⟩
  · have h2 : (st k₁ (n₁ + 1)).2 ≤ (st k₁ N).2 :=
      (hst_strict k₁).monotone (Nat.succ_le_of_lt hn₁)
    have h3 : (st k₁ N).2 = (alg3OuterState A φ dir η N y₀ (k₁ + 1)).2 := rfl
    have h4 : (alg3OuterState A φ dir η N y₀ (k₁ + 1)).2 ≤
        (alg3OuterState A φ dir η N y₀ k₂).2 := houter_mono (Nat.succ_le_of_lt hklt)
    have h5 : (alg3OuterState A φ dir η N y₀ k₂).2 ≤ (st k₂ n₂).2 := (hst_prop k₂ n₂).2
    have h6 : (st k₂ n₂).2 ≤ idx k₂ n₂ := (hstep_prop k₂ n₂).1
    omega
  · have h2 : (st k₁ (n₁ + 1)).2 ≤ (st k₁ n₂).2 :=
      (hst_strict k₁).monotone (Nat.succ_le_of_lt hnlt)
    have h3 : (st k₁ n₂).2 ≤ idx k₁ n₂ := (hstep_prop k₁ n₂).1
    omega

private lemma alg3_inner_telescope {yInner v : ℕ → ℕ → X} {η : ℕ → ℝ} {idx : ℕ → ℕ → ℕ}
    {N : ℕ} (k : ℕ)
    (hstep : ∀ n < N, yInner k (n + 1) = yInner k n + η (idx k n) • v k n) :
    ∀ m ≤ N, yInner k m = yInner k 0 + ∑ n ∈ Finset.range m, η (idx k n) • v k n
  | 0, _ => by simp
  | m + 1, hm => by
    rw [hstep m (Nat.lt_of_succ_le hm), alg3_inner_telescope k hstep m (Nat.le_of_succ_le hm),
      Finset.sum_range_succ, add_assoc]

private lemma summable_block_sum_of_lex {η : ℕ → ℝ} {idx : ℕ → ℕ → ℕ} {N : ℕ}
    (hη_pos : ∀ ℓ, 0 < η ℓ) (hη_sum : Summable η)
    (hlex : ∀ k₁ n₁ k₂ n₂, n₁ < N → n₂ < N →
      (k₁ < k₂ ∨ (k₁ = k₂ ∧ n₁ < n₂)) → idx k₁ n₁ < idx k₂ n₂) :
    Summable (fun k ↦ ∑ n ∈ Finset.range N, η (idx k n)) := by
  refine summable_of_sum_le (c := ∑' m, η m)
    (fun k ↦ Finset.sum_nonneg fun n _ ↦ (hη_pos _).le) fun s ↦ ?_
  let S : Finset (ℕ × ℕ) := s ×ˢ Finset.range N
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ idx p.1 p.2) (S : Set (ℕ × ℕ)) := by
    rintro ⟨k₁, n₁⟩ hp₁ ⟨k₂, n₂⟩ hp₂ heq
    simp only [S, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp₁ hp₂
    rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
    · exact absurd heq (ne_of_lt (hlex k₁ n₁ k₂ n₂ hp₁.2 hp₂.2 (Or.inl hk)))
    · rcases lt_trichotomy n₁ n₂ with hn | rfl | hn
      · exact absurd heq (ne_of_lt (hlex k₁ n₁ k₁ n₂ hp₁.2 hp₂.2 (Or.inr ⟨rfl, hn⟩)))
      · rfl
      · exact absurd heq.symm (ne_of_lt (hlex k₁ n₂ k₁ n₁ hp₂.2 hp₁.2 (Or.inr ⟨rfl, hn⟩)))
    · exact absurd heq.symm (ne_of_lt (hlex k₂ n₂ k₁ n₁ hp₂.2 hp₁.2 (Or.inl hk)))
  have hsum_eq : ∑ k ∈ s, ∑ n ∈ Finset.range N, η (idx k n) =
      ∑ m ∈ S.image (fun p : ℕ × ℕ ↦ idx p.1 p.2), η m := by
    rw [Finset.sum_image hinj, Finset.sum_product]
  rw [hsum_eq]
  exact hη_sum.sum_le_tsum _ (fun m _ ↦ (hη_pos m).le)

/-- Every sequence generated by Algorithm 3 is a boundedly perturbed sequence for the basic
algorithm `A`. -/
theorem IsAlg3Sequence.isBoundedPerturbedSeq {A : X → X} {φ : X → ℝ} {η : ℕ → ℝ} {N : ℕ}
    {y : ℕ → X} (h : IsAlg3Sequence A φ η N y) :
    IsBoundedPerturbedSeq A y := by
  rcases h with ⟨hN, hη_pos, hη_sum, yInner, v, idx, h0, hna, hstep, hlex, houter⟩
  let β : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range N, η (idx k n)
  let w : ℕ → X := fun k ↦ (β k)⁻¹ • ∑ n ∈ Finset.range N, η (idx k n) • v k n
  have hβ_pos : ∀ k, 0 < β k := fun k ↦
    Finset.sum_pos (fun n _ ↦ hη_pos (idx k n)) ⟨0, Finset.mem_range.mpr hN⟩
  have hw_norm : ∀ k, ‖w k‖ ≤ 1 := fun k ↦ by
    have hnorm_sum : ‖∑ n ∈ Finset.range N, η (idx k n) • v k n‖ ≤ β k := by
      calc
        ‖∑ n ∈ Finset.range N, η (idx k n) • v k n‖
            ≤ ∑ n ∈ Finset.range N, ‖η (idx k n) • v k n‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, η (idx k n) * ‖v k n‖ :=
            Finset.sum_congr rfl fun n _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hη_pos _).le]
        _ ≤ ∑ n ∈ Finset.range N, η (idx k n) * 1 :=
            Finset.sum_le_sum fun n hn ↦
              mul_le_mul_of_nonneg_left (hna k n (Finset.mem_range.mp hn)).1 (hη_pos _).le
        _ = β k := by simp [β]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hβ_pos k).le)]
    exact (mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (hβ_pos k).le)).trans_eq
      (inv_mul_cancel₀ (hβ_pos k).ne')
  have hw_bdd : Bornology.IsBounded (Set.range w) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    exact ⟨1, by rintro _ ⟨k, rfl⟩; simp [hw_norm k]⟩
  refine ⟨β, w, fun k ↦ (hβ_pos k).le, summable_block_sum_of_lex hη_pos hη_sum hlex, hw_bdd,
    fun k ↦ ?_⟩
  have htele := alg3_inner_telescope k (fun n hn ↦ (hstep k n hn).1) N le_rfl
  rw [h0 k] at htele
  rw [houter k, htele]
  congr 2
  dsimp only [w]
  rw [smul_smul, mul_inv_cancel₀ (hβ_pos k).ne', one_smul]

/-- Under strong perturbation resilience of `A`, every Algorithm 3 sequence starting in `Λ` achieves
an `ε'`-output for every `ε' > ε`, where `ε > 0` is any tolerance achieved by all unperturbed
orbits starting in `Λ`. -/
theorem IsAlg3Sequence.hasEpsOutput_of_isStronglyPerturbationResilient
    {Λ : Set X} {prox : X → ℝ} {A : X → X} {φ : X → ℝ} {η : ℕ → ℝ} {N : ℕ} {y : ℕ → X}
    {ε ε' : ℝ} (hspr : IsStronglyPerturbationResilient Λ prox A)
    (halg : IsAlg3Sequence A φ η N y) (hy₀ : y 0 ∈ Λ)
    (hε : 0 < ε) (hbasic : ∀ x₀ ∈ Λ, HasEpsOutput prox ε (fun k ↦ A^[k] x₀))
    (hε' : ε < ε') :
    HasEpsOutput prox ε' y :=
  hspr.2 ε hε hbasic ε' hε' y hy₀ halg.isBoundedPerturbedSeq

end NonascendingAndAlg3

/-! ### Proximity-target curves and comparison of sequences -/

section ProximityTargetCurves

variable {X : Type*}

/-- A sequence `x` has strictly decreasing proximity on the index window `[K_lo, K_hi]` if
`K_lo < K_hi` and `prox (x k) < prox (x (k - 1))` for all `K_lo < k ≤ K_hi`. -/
def IsMonotoneProximity (prox : X → ℝ) (x : ℕ → X) (K_lo K_hi : ℕ) : Prop :=
  K_lo < K_hi ∧ ∀ k, K_lo < k → k ≤ K_hi → prox (x k) < prox (x (k - 1))

/-- Definitional unfolding of `IsMonotoneProximity`. -/
theorem isMonotoneProximity_def (prox : X → ℝ) (x : ℕ → X) (K_lo K_hi : ℕ) :
    IsMonotoneProximity prox x K_lo K_hi =
      (K_lo < K_hi ∧ ∀ k, K_lo < k → k ≤ K_hi → prox (x k) < prox (x (k - 1))) :=
  rfl

theorem isMonotoneProximity_iff {prox : X → ℝ} {x : ℕ → X} {K_lo K_hi : ℕ} :
    IsMonotoneProximity prox x K_lo K_hi ↔
      K_lo < K_hi ∧ ∀ k, K_lo < k → k ≤ K_hi → prox (x k) < prox (x (k - 1)) :=
  Iff.rfl

/-- A monotone-proximity sequence is strictly antitone on the closed index interval
`Set.Icc K_lo K_hi`. -/
theorem IsMonotoneProximity.strictAntiOn {prox : X → ℝ} {x : ℕ → X} {K_lo K_hi : ℕ}
    (h : IsMonotoneProximity prox x K_lo K_hi) :
    StrictAntiOn (fun k ↦ prox (x k)) (Set.Icc K_lo K_hi) := by
  rintro a ⟨ha_lo, ha_hi⟩ b ⟨hb_lo, hb_hi⟩ hab
  have haux : ∀ d : ℕ, a + d + 1 ≤ K_hi → prox (x (a + d + 1)) < prox (x a) := by
    intro d
    induction d with
    | zero => exact fun hle ↦ by simpa using h.2 (a + 1) (by omega) hle
    | succ d ih =>
      intro hle
      have hstep : prox (x (a + d + 1 + 1)) < prox (x (a + d + 1)) := by
        simpa [Nat.add_sub_cancel] using h.2 (a + d + 1 + 1) (by omega) hle
      have heq : a + (d + 1) + 1 = a + d + 1 + 1 := by omega
      rw [heq]
      exact hstep.trans (ih (by omega))
  have hb_eq : b = a + (b - a - 1) + 1 := by omega
  rw [hb_eq]
  exact haux (b - a - 1) (by omega)

/-- The piecewise-linear proximity-target curve determined by a sequence `x` on the window
`[K_lo, K_hi]`, formed by joining consecutive points `(prox (x (k - 1)), φ (x (k - 1)))` and
`(prox (x k), φ (x k))` in `ℝ × ℝ`. -/
def proximityTargetCurve (prox : X → ℝ) (φ : X → ℝ) (x : ℕ → X) (K_lo K_hi : ℕ) : Set (ℝ × ℝ) :=
  ⋃ k ∈ Finset.Ioc K_lo K_hi,
    segment ℝ (prox (x (k - 1)), φ (x (k - 1))) (prox (x k), φ (x k))

/-- Definitional unfolding of `proximityTargetCurve`. -/
theorem proximityTargetCurve_def (prox : X → ℝ) (φ : X → ℝ) (x : ℕ → X) (K_lo K_hi : ℕ) :
    proximityTargetCurve prox φ x K_lo K_hi =
      ⋃ k ∈ Finset.Ioc K_lo K_hi,
        segment ℝ (prox (x (k - 1)), φ (x (k - 1))) (prox (x k), φ (x k)) :=
  rfl

/-- Every iterate point `(prox (x k), φ (x k))` for `K_lo ≤ k ≤ K_hi` lies on the proximity-target
curve when `x` has monotone proximity on `[K_lo, K_hi]`. -/
theorem mem_proximityTargetCurve_of_mem_Icc {prox : X → ℝ} {φ : X → ℝ} {x : ℕ → X}
    {K_lo K_hi k : ℕ} (hm : IsMonotoneProximity prox x K_lo K_hi)
    (hk : k ∈ Set.Icc K_lo K_hi) :
    (prox (x k), φ (x k)) ∈ proximityTargetCurve prox φ x K_lo K_hi := by
  rw [proximityTargetCurve_def, Set.mem_iUnion₂]
  rcases eq_or_lt_of_le hk.1 with heq | hlt
  · subst heq
    refine ⟨K_lo + 1, Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self K_lo, Nat.succ_le_of_lt hm.1⟩, ?_⟩
    simpa [Nat.add_sub_cancel] using
      left_mem_segment ℝ (prox (x K_lo), φ (x K_lo)) (prox (x (K_lo + 1)), φ (x (K_lo + 1)))
  · exact ⟨k, Finset.mem_Ioc.mpr ⟨hlt, hk.2⟩, right_mem_segment ℝ _ _⟩

private lemma fst_mem_Icc_of_mem_segment {a b c d : ℝ} {p : ℝ × ℝ}
    (hba : b ≤ a) (hp : p ∈ segment ℝ (a, c) (b, d)) :
    b ≤ p.1 ∧ p.1 ≤ a := by
  rcases hp with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc
      b = s * b + t * b := by rw [← add_mul, hst, one_mul]
      _ ≤ s * a + t * b := by gcongr
  · calc
      s * a + t * b ≤ s * a + t * a := by gcongr
      _ = a := by rw [← add_mul, hst, one_mul]

private lemma eq_left_of_mem_segment_fst_eq_left {a b c d : ℝ} {p : ℝ × ℝ}
    (hba : b < a) (hp : p ∈ segment ℝ (a, c) (b, d)) (hfst : p.1 = a) :
    p = (a, c) := by
  rcases hp with ⟨s, t, _, _, hst, rfl⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hfst ⊢
  have hs_sub : s = 1 - t := by linarith
  have hprod : t * (a - b) = 0 := by rw [hs_sub] at hfst; linarith
  have ht0 : t = 0 := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hba.ne')
  have hs1 : s = 1 := by linarith
  simp [hs1, ht0]

private lemma eq_right_of_mem_segment_fst_eq_right {a b c d : ℝ} {p : ℝ × ℝ}
    (hba : b < a) (hp : p ∈ segment ℝ (a, c) (b, d)) (hfst : p.1 = b) :
    p = (b, d) := by
  rcases hp with ⟨s, t, _, _, hst, rfl⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hfst ⊢
  have ht_sub : t = 1 - s := by linarith
  have hprod : s * (a - b) = 0 := by rw [ht_sub] at hfst; linarith
  have hs0 : s = 0 := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hba.ne')
  have ht1 : t = 1 := by linarith
  simp [hs0, ht1]

private lemma existsUnique_snd_of_mem_segment {a b c d h : ℝ}
    (hba : b < a) (hb : b ≤ h) (ha : h ≤ a) :
    ∃! v : ℝ, (h, v) ∈ segment ℝ (a, c) (b, d) := by
  have hpos : 0 < a - b := sub_pos.mpr hba
  let s : ℝ := (h - b) / (a - b)
  let t : ℝ := (a - h) / (a - b)
  refine ⟨s * c + t * d, ?_, ?_⟩
  · refine ⟨s, t, div_nonneg (sub_nonneg.mpr hb) hpos.le,
      div_nonneg (sub_nonneg.mpr ha) hpos.le, ?_, ?_⟩
    · dsimp only [s, t]
      rw [← add_div, show h - b + (a - h) = a - b by ring, div_self hpos.ne']
    · ext
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        dsimp only [s, t]; field_simp [hpos.ne']; ring
      · simp [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  · rintro v ⟨s', t', _, _, hst', hpair⟩
    have hpair1 : s' * a + t' * b = h := by
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using congrArg Prod.fst hpair
    have hpair2 : s' * c + t' * d = v := by
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using congrArg Prod.snd hpair
    have hs_eq : s' = s := (eq_div_iff hpos.ne').mpr (by
      have ht_sub : t' = 1 - s' := by linarith
      rw [ht_sub] at hpair1; linarith)
    have ht_eq : t' = t := (eq_div_iff hpos.ne').mpr (by
      have hs_sub : s' = 1 - t' := by linarith
      rw [hs_sub] at hpair1; linarith)
    rw [← hpair2, hs_eq, ht_eq]

/-- Under monotone proximity, intersecting the proximity-target curve with the vertical strip
`prox (x k) ≤ p.1 ≤ prox (x (k - 1))` recovers precisely the `k`-th line segment. -/
theorem inter_strip_proximityTargetCurve_eq_segment {prox : X → ℝ} {φ : X → ℝ} {x : ℕ → X}
    {K_lo K_hi k : ℕ} (hm : IsMonotoneProximity prox x K_lo K_hi)
    (hk_lo : K_lo < k) (hk_hi : k ≤ K_hi) :
    {p : ℝ × ℝ | prox (x k) ≤ p.1 ∧ p.1 ≤ prox (x (k - 1))} ∩
        proximityTargetCurve prox φ x K_lo K_hi =
      segment ℝ (prox (x (k - 1)), φ (x (k - 1))) (prox (x k), φ (x k)) := by
  have hanti := hm.strictAntiOn
  ext p
  constructor
  · rintro ⟨⟨hp_lo, hp_hi⟩, hp_curve⟩
    rw [proximityTargetCurve_def, Set.mem_iUnion₂] at hp_curve
    rcases hp_curve with ⟨j, hj, hp_seg⟩
    rw [Finset.mem_Ioc] at hj
    have hlt_j : prox (x j) < prox (x (j - 1)) := hm.2 j hj.1 hj.2
    have hpj := fst_mem_Icc_of_mem_segment hlt_j.le hp_seg
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hle_idx : j ≤ k - 1 := by omega
      have hj_mem : j ∈ Set.Icc K_lo K_hi := ⟨by omega, hj.2⟩
      have hk1_mem : k - 1 ∈ Set.Icc K_lo K_hi := ⟨by omega, by omega⟩
      have hge := hanti.antitoneOn hj_mem hk1_mem hle_idx
      have hp_eq := eq_right_of_mem_segment_fst_eq_right hlt_j hp_seg
        (le_antisymm (hp_hi.trans hge) hpj.1)
      have hj_eq : j = k - 1 := by
        by_contra hne
        linarith [hanti hj_mem hk1_mem (lt_of_le_of_ne hle_idx hne), hpj.1, hp_hi]
      subst hj_eq
      rw [hp_eq]
      exact left_mem_segment ℝ _ _
    · exact hp_seg
    · have hle_idx : k ≤ j - 1 := by omega
      have hk_mem : k ∈ Set.Icc K_lo K_hi := ⟨by omega, hk_hi⟩
      have hj1_mem : j - 1 ∈ Set.Icc K_lo K_hi := ⟨by omega, by omega⟩
      have hge := hanti.antitoneOn hk_mem hj1_mem hle_idx
      have hp_eq := eq_left_of_mem_segment_fst_eq_left hlt_j hp_seg
        (le_antisymm hpj.2 (hge.trans hp_lo))
      have hj_eq : j - 1 = k := by
        by_contra hne
        linarith [hanti hk_mem hj1_mem (lt_of_le_of_ne hle_idx (Ne.symm hne)), hpj.2, hp_lo]
      rw [hp_eq, hj_eq]
      exact right_mem_segment ℝ _ _
  · intro hp_seg
    refine ⟨fst_mem_Icc_of_mem_segment (hm.2 k hk_lo hk_hi).le hp_seg, ?_⟩
    rw [proximityTargetCurve_def, Set.mem_iUnion₂]
    exact ⟨k, Finset.mem_Ioc.mpr ⟨hk_lo, hk_hi⟩, hp_seg⟩

/-- Under monotone proximity, the proximity-target curve lies inside the vertical strip
`[prox (x K_hi), prox (x K_lo)] × ℝ`. -/
theorem proximityTargetCurve_subset_strip {prox : X → ℝ} {φ : X → ℝ} {x : ℕ → X}
    {K_lo K_hi : ℕ} (hm : IsMonotoneProximity prox x K_lo K_hi) :
    proximityTargetCurve prox φ x K_lo K_hi ⊆
      Set.Icc (prox (x K_hi)) (prox (x K_lo)) ×ˢ Set.univ := by
  have hanti := hm.strictAntiOn
  rintro p hp
  rw [proximityTargetCurve_def, Set.mem_iUnion₂] at hp
  rcases hp with ⟨k, hk, hp_seg⟩
  rw [Finset.mem_Ioc] at hk
  have hpk := fst_mem_Icc_of_mem_segment (hm.2 k hk.1 hk.2).le hp_seg
  have hlo := hanti.antitoneOn ⟨by omega, hk.2⟩ ⟨hm.1.le, le_rfl⟩ hk.2
  have hhi := hanti.antitoneOn ⟨le_rfl, hm.1.le⟩ ⟨by omega, by omega⟩ (by omega : K_lo ≤ k - 1)
  exact ⟨⟨hlo.trans hpk.1, hpk.2.trans hhi⟩, trivial⟩

private lemma exists_subinterval_of_mem_Icc {prox : X → ℝ} {x : ℕ → X} {K_lo K_hi : ℕ} {h : ℝ}
    (hm : IsMonotoneProximity prox x K_lo K_hi)
    (hh : h ∈ Set.Icc (prox (x K_hi)) (prox (x K_lo))) :
    ∃ k, K_lo < k ∧ k ≤ K_hi ∧ prox (x k) ≤ h ∧ h ≤ prox (x (k - 1)) := by
  classical
  have hex : ∃ m, K_lo ≤ m ∧ m ≤ K_hi ∧ prox (x m) ≤ h := ⟨K_hi, hm.1.le, le_rfl, hh.1⟩
  let k := Nat.find hex
  have hk_spec : K_lo ≤ k ∧ k ≤ K_hi ∧ prox (x k) ≤ h := Nat.find_spec hex
  rcases eq_or_lt_of_le hk_spec.1 with hk_eq | hk_lt
  · refine ⟨K_lo + 1, Nat.lt_succ_self K_lo, Nat.succ_le_of_lt hm.1, ?_,
      by simpa [Nat.add_sub_cancel] using hh.2⟩
    have hstep := hm.2 (K_lo + 1) (Nat.lt_succ_self K_lo) (Nat.succ_le_of_lt hm.1)
    have heq : prox (x K_lo) = h := le_antisymm (hk_eq ▸ hk_spec.2.2) hh.2
    simp only [Nat.add_sub_cancel] at hstep
    linarith
  · refine ⟨k, hk_lt, hk_spec.2.1, hk_spec.2.2, ?_⟩
    have hprev_not := Nat.find_min hex (by omega : k - 1 < k)
    exact (not_le.mp fun hle ↦ hprev_not ⟨by omega, by omega, hle⟩).le

/-- The proximity-target curve is the unique subset of `[prox (x K_hi), prox (x K_lo)] × ℝ` whose
intersection with each strip `prox (x k) ≤ p.1 ≤ prox (x (k - 1))` equals the `k`-th segment. -/
theorem proximityTargetCurve_unique {prox : X → ℝ} {φ : X → ℝ} {x : ℕ → X}
    {K_lo K_hi : ℕ} {C : Set (ℝ × ℝ)}
    (hm : IsMonotoneProximity prox x K_lo K_hi)
    (hsub : C ⊆ Set.Icc (prox (x K_hi)) (prox (x K_lo)) ×ˢ Set.univ)
    (hstrip : ∀ k, K_lo < k → k ≤ K_hi →
      {p : ℝ × ℝ | prox (x k) ≤ p.1 ∧ p.1 ≤ prox (x (k - 1))} ∩ C =
        segment ℝ (prox (x (k - 1)), φ (x (k - 1))) (prox (x k), φ (x k))) :
    C = proximityTargetCurve prox φ x K_lo K_hi := by
  ext p
  constructor
  · intro hp
    rcases exists_subinterval_of_mem_Icc hm (hsub hp).1 with ⟨k, hk_lo, hk_hi, hp_lo, hp_hi⟩
    have hp_seg : p ∈ segment ℝ (prox (x (k - 1)), φ (x (k - 1))) (prox (x k), φ (x k)) := by
      rw [← hstrip k hk_lo hk_hi]
      exact ⟨⟨hp_lo, hp_hi⟩, hp⟩
    rw [proximityTargetCurve_def, Set.mem_iUnion₂]
    exact ⟨k, Finset.mem_Ioc.mpr ⟨hk_lo, hk_hi⟩, hp_seg⟩
  · intro hp
    rw [proximityTargetCurve_def, Set.mem_iUnion₂] at hp
    rcases hp with ⟨k, hk, hp_seg⟩
    rw [Finset.mem_Ioc] at hk
    rw [← hstrip k hk.1 hk.2] at hp_seg
    exact hp_seg.2

/-- Under monotone proximity, the proximity-target curve is the graph of a single-valued function on
`[prox (x K_hi), prox (x K_lo)]`: every horizontal coordinate `h` in that interval has a unique
vertical coordinate `v` with `(h, v)` on the curve. -/
theorem existsUnique_mem_proximityTargetCurve {prox : X → ℝ} {φ : X → ℝ} {x : ℕ → X}
    {K_lo K_hi : ℕ} {h : ℝ} (hm : IsMonotoneProximity prox x K_lo K_hi)
    (hh : h ∈ Set.Icc (prox (x K_hi)) (prox (x K_lo))) :
    ∃! v : ℝ, (h, v) ∈ proximityTargetCurve prox φ x K_lo K_hi := by
  rcases exists_subinterval_of_mem_Icc hm hh with ⟨k, hk_lo, hk_hi, h_lo, h_hi⟩
  have hstrip := inter_strip_proximityTargetCurve_eq_segment (φ := φ) hm hk_lo hk_hi
  rcases existsUnique_snd_of_mem_segment (c := φ (x (k - 1))) (d := φ (x k))
      (hm.2 k hk_lo hk_hi) h_lo h_hi with ⟨v, hv_seg, hv_uniq⟩
  refine ⟨v, ?_, fun w hw ↦ hv_uniq w (hstrip ▸ ⟨⟨h_lo, h_hi⟩, hw⟩)⟩
  exact ((hstrip.symm ▸ hv_seg : (h, v) ∈ _ ∩ proximityTargetCurve prox φ x K_lo K_hi)).2

/-- Canonical piecewise-linear target function `γ_U` associated with a sequence `x` on
`[K_lo, K_hi]`: maps `h` to the unique vertical coordinate `v` with
`(h, v) ∈ proximityTargetCurve prox φ x K_lo K_hi` when one exists, and `0` otherwise. -/
noncomputable def proximityTargetFunction (prox : X → ℝ) (φ : X → ℝ) (x : ℕ → X)
    (K_lo K_hi : ℕ) (h : ℝ) : ℝ := by
  classical
  exact if hex : ∃ v, (h, v) ∈ proximityTargetCurve prox φ x K_lo K_hi
    then Classical.choose hex else 0

/-- Under monotone proximity, `(h, v)` lies on `proximityTargetCurve` for
`h ∈ [prox (x K_hi), prox (x K_lo)]` if and only if `v = proximityTargetFunction ... h`. -/
theorem mem_proximityTargetCurve_iff_eq_proximityTargetFunction {prox : X → ℝ} {φ : X → ℝ}
    {x : ℕ → X} {K_lo K_hi : ℕ} {h v : ℝ} (hm : IsMonotoneProximity prox x K_lo K_hi)
    (hh : h ∈ Set.Icc (prox (x K_hi)) (prox (x K_lo))) :
    (h, v) ∈ proximityTargetCurve prox φ x K_lo K_hi ↔
      v = proximityTargetFunction prox φ x K_lo K_hi h := by
  classical
  rcases existsUnique_mem_proximityTargetCurve (φ := φ) hm hh with ⟨v₀, hv₀, huniq⟩
  have hex : ∃ w, (h, w) ∈ proximityTargetCurve prox φ x K_lo K_hi := ⟨v₀, hv₀⟩
  have hchoose : (h, proximityTargetFunction prox φ x K_lo K_hi h) ∈
      proximityTargetCurve prox φ x K_lo K_hi := by
    rw [proximityTargetFunction, dite_eq_left hex]
    exact Classical.choose_spec hex
  exact ⟨fun hv ↦ (huniq v hv).trans (huniq _ hchoose).symm, fun h_eq ↦ h_eq ▸ hchoose⟩

/-- At every knot `k ∈ [K_lo, K_hi]`, `proximityTargetFunction` evaluates to `φ (x k)`. -/
theorem proximityTargetFunction_apply_knot {prox : X → ℝ} {φ : X → ℝ} {x : ℕ → X}
    {K_lo K_hi k : ℕ} (hm : IsMonotoneProximity prox x K_lo K_hi)
    (hk : k ∈ Set.Icc K_lo K_hi) :
    proximityTargetFunction prox φ x K_lo K_hi (prox (x k)) = φ (x k) := by
  have hmem := mem_proximityTargetCurve_of_mem_Icc (φ := φ) hm hk
  have hh := (proximityTargetCurve_subset_strip hm hmem).1
  exact ((mem_proximityTargetCurve_iff_eq_proximityTargetFunction hm hh).mp hmem).symm

/-- On each subinterval `[prox (x k), prox (x (k - 1))]` (`K_lo < k ≤ K_hi`),
`proximityTargetFunction` is given by the explicit affine interpolation formula. -/
theorem proximityTargetFunction_eq_affine_of_mem_Icc {prox : X → ℝ} {φ : X → ℝ} {x : ℕ → X}
    {K_lo K_hi k : ℕ} {h : ℝ} (hm : IsMonotoneProximity prox x K_lo K_hi)
    (hk_lo : K_lo < k) (hk_hi : k ≤ K_hi)
    (hh : h ∈ Set.Icc (prox (x k)) (prox (x (k - 1)))) :
    proximityTargetFunction prox φ x K_lo K_hi h =
      φ (x k) + (h - prox (x k)) / (prox (x (k - 1)) - prox (x k)) *
        (φ (x (k - 1)) - φ (x k)) := by
  have hpos : 0 < prox (x (k - 1)) - prox (x k) := sub_pos.mpr (hm.2 k hk_lo hk_hi)
  let s : ℝ := (h - prox (x k)) / (prox (x (k - 1)) - prox (x k))
  let t : ℝ := (prox (x (k - 1)) - h) / (prox (x (k - 1)) - prox (x k))
  have hseg : (h, φ (x k) + s * (φ (x (k - 1)) - φ (x k))) ∈
      segment ℝ (prox (x (k - 1)), φ (x (k - 1))) (prox (x k), φ (x k)) := by
    refine ⟨s, t, div_nonneg (sub_nonneg.mpr hh.1) hpos.le,
      div_nonneg (sub_nonneg.mpr hh.2) hpos.le, ?_, ?_⟩
    · dsimp only [s, t]
      rw [← add_div, show h - prox (x k) + (prox (x (k - 1)) - h) =
        prox (x (k - 1)) - prox (x k) by ring, div_self hpos.ne']
    · ext <;> { simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
                dsimp only [s, t]; field_simp [hpos.ne']; ring }
  have hcurve : (h, φ (x k) + s * (φ (x (k - 1)) - φ (x k))) ∈
      proximityTargetCurve prox φ x K_lo K_hi :=
    Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Ioc.mpr ⟨hk_lo, hk_hi⟩, hseg⟩
  have hh_global := (proximityTargetCurve_subset_strip hm hcurve).1
  exact ((mem_proximityTargetCurve_iff_eq_proximityTargetFunction hm hh_global).mp hcurve).symm

/-- Sequence `x` on `[K_lo, K_hi]` is better targeted than sequence `y` on `[L_lo, L_hi]` with
respect to proximity `prox` and objective `φ` if the overlap interval
`[max (prox (x K_hi)) (prox (y L_hi)), min (prox (x K_lo)) (prox (y L_lo))]` is nonempty and on it
the proximity-target curve of `x` lies pointwise at or below that of `y`. -/
def IsBetterTargeted (prox : X → ℝ) (φ : X → ℝ) (x : ℕ → X) (K_lo K_hi : ℕ)
    (y : ℕ → X) (L_lo L_hi : ℕ) : Prop :=
  let t := max (prox (x K_hi)) (prox (y L_hi))
  let u := min (prox (x K_lo)) (prox (y L_lo))
  t ≤ u ∧
    ∀ h v w, t ≤ h → h ≤ u →
      (h, v) ∈ proximityTargetCurve prox φ x K_lo K_hi →
      (h, w) ∈ proximityTargetCurve prox φ y L_lo L_hi → v ≤ w

/-- Definitional unfolding of `IsBetterTargeted`. -/
theorem isBetterTargeted_def (prox : X → ℝ) (φ : X → ℝ) (x : ℕ → X) (K_lo K_hi : ℕ)
    (y : ℕ → X) (L_lo L_hi : ℕ) :
    IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi =
      (let t := max (prox (x K_hi)) (prox (y L_hi))
       let u := min (prox (x K_lo)) (prox (y L_lo))
       t ≤ u ∧
         ∀ h v w, t ≤ h → h ≤ u →
           (h, v) ∈ proximityTargetCurve prox φ x K_lo K_hi →
           (h, w) ∈ proximityTargetCurve prox φ y L_lo L_hi → v ≤ w) :=
  rfl

theorem isBetterTargeted_iff {prox : X → ℝ} {φ : X → ℝ} {x : ℕ → X} {K_lo K_hi : ℕ}
    {y : ℕ → X} {L_lo L_hi : ℕ} :
    IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi ↔
      max (prox (x K_hi)) (prox (y L_hi)) ≤ min (prox (x K_lo)) (prox (y L_lo)) ∧
        ∀ h v w,
          max (prox (x K_hi)) (prox (y L_hi)) ≤ h →
          h ≤ min (prox (x K_lo)) (prox (y L_lo)) →
          (h, v) ∈ proximityTargetCurve prox φ x K_lo K_hi →
          (h, w) ∈ proximityTargetCurve prox φ y L_lo L_hi → v ≤ w :=
  Iff.rfl

/-- Functional comparison characterization of `IsBetterTargeted` for monotone-proximity
sequences. -/
theorem isBetterTargeted_iff_proximityTargetFunction_le {prox : X → ℝ} {φ : X → ℝ}
    {x y : ℕ → X} {K_lo K_hi L_lo L_hi : ℕ}
    (hmx : IsMonotoneProximity prox x K_lo K_hi)
    (hmy : IsMonotoneProximity prox y L_lo L_hi) :
    IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi ↔
      max (prox (x K_hi)) (prox (y L_hi)) ≤ min (prox (x K_lo)) (prox (y L_lo)) ∧
        ∀ h ∈ Set.Icc (max (prox (x K_hi)) (prox (y L_hi)))
            (min (prox (x K_lo)) (prox (y L_lo))),
          proximityTargetFunction prox φ x K_lo K_hi h ≤
            proximityTargetFunction prox φ y L_lo L_hi h := by
  rw [isBetterTargeted_iff]
  refine and_congr_right fun _ ↦ ⟨fun hcmp h hh ↦ ?_, fun hfn h v w ht hu hv hw ↦ ?_⟩
  · have hx_dom : h ∈ Set.Icc (prox (x K_hi)) (prox (x K_lo)) :=
      ⟨(le_max_left _ _).trans hh.1, hh.2.trans (min_le_left _ _)⟩
    have hy_dom : h ∈ Set.Icc (prox (y L_hi)) (prox (y L_lo)) :=
      ⟨(le_max_right _ _).trans hh.1, hh.2.trans (min_le_right _ _)⟩
    exact hcmp h _ _ hh.1 hh.2
      ((mem_proximityTargetCurve_iff_eq_proximityTargetFunction (φ := φ) hmx hx_dom).mpr rfl)
      ((mem_proximityTargetCurve_iff_eq_proximityTargetFunction (φ := φ) hmy hy_dom).mpr rfl)
  · have hx_dom : h ∈ Set.Icc (prox (x K_hi)) (prox (x K_lo)) :=
      ⟨(le_max_left _ _).trans ht, hu.trans (min_le_left _ _)⟩
    have hy_dom : h ∈ Set.Icc (prox (y L_hi)) (prox (y L_lo)) :=
      ⟨(le_max_right _ _).trans ht, hu.trans (min_le_right _ _)⟩
    rw [(mem_proximityTargetCurve_iff_eq_proximityTargetFunction hmx hx_dom).mp hv,
      (mem_proximityTargetCurve_iff_eq_proximityTargetFunction hmy hy_dom).mp hw]
    exact hfn h ⟨ht, hu⟩

/-- Under monotone proximity, the better-targeted relation is reflexive on `[K_lo, K_hi]`. -/
theorem isBetterTargeted_refl {prox : X → ℝ} {φ : X → ℝ} {x : ℕ → X} {K_lo K_hi : ℕ}
    (hm : IsMonotoneProximity prox x K_lo K_hi) :
    IsBetterTargeted prox φ x K_lo K_hi x K_lo K_hi := by
  rw [isBetterTargeted_iff_proximityTargetFunction_le hm hm, max_self, min_self]
  exact ⟨(hm.strictAntiOn ⟨le_rfl, hm.1.le⟩ ⟨hm.1.le, le_rfl⟩ hm.1).le, fun _ _ ↦ le_rfl⟩

/-- Overlap antisymmetry of `IsBetterTargeted`: if `x` and `y` are mutually better targeted, their
proximity-target functions agree on the overlap interval. -/
theorem IsBetterTargeted.eq_on_overlap {prox : X → ℝ} {φ : X → ℝ}
    {x y : ℕ → X} {K_lo K_hi L_lo L_hi : ℕ}
    (hmx : IsMonotoneProximity prox x K_lo K_hi)
    (hmy : IsMonotoneProximity prox y L_lo L_hi)
    (hxy : IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi)
    (hyx : IsBetterTargeted prox φ y L_lo L_hi x K_lo K_hi) :
    Set.EqOn (proximityTargetFunction prox φ x K_lo K_hi)
      (proximityTargetFunction prox φ y L_lo L_hi)
      (Set.Icc (max (prox (x K_hi)) (prox (y L_hi)))
        (min (prox (x K_lo)) (prox (y L_lo)))) := fun h hh ↦
  le_antisymm (((isBetterTargeted_iff_proximityTargetFunction_le hmx hmy).mp hxy).2 h hh)
    (((isBetterTargeted_iff_proximityTargetFunction_le hmy hmx).mp hyx).2 h
      (by simpa [max_comm, min_comm] using hh))

/-- Overlap transitivity of `IsBetterTargeted`: when the overlap of `x` and `z` is nonempty and
contained in the proximity range of `y`, `x ≼ y` and `y ≼ z` imply `x ≼ z`. -/
theorem IsBetterTargeted.trans_of_overlap_subset {prox : X → ℝ} {φ : X → ℝ}
    {x y z : ℕ → X} {K_lo K_hi L_lo L_hi M_lo M_hi : ℕ}
    (hmx : IsMonotoneProximity prox x K_lo K_hi)
    (hmy : IsMonotoneProximity prox y L_lo L_hi)
    (hmz : IsMonotoneProximity prox z M_lo M_hi)
    (hxy : IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi)
    (hyz : IsBetterTargeted prox φ y L_lo L_hi z M_lo M_hi)
    (hne : max (prox (x K_hi)) (prox (z M_hi)) ≤ min (prox (x K_lo)) (prox (z M_lo)))
    (hsub : Set.Icc (max (prox (x K_hi)) (prox (z M_hi))) (min (prox (x K_lo)) (prox (z M_lo))) ⊆
      Set.Icc (prox (y L_hi)) (prox (y L_lo))) :
    IsBetterTargeted prox φ x K_lo K_hi z M_lo M_hi := by
  rw [isBetterTargeted_iff_proximityTargetFunction_le hmx hmz]
  refine ⟨hne, fun h hh ↦ ?_⟩
  have hy_dom := hsub hh
  exact (((isBetterTargeted_iff_proximityTargetFunction_le hmx hmy).mp hxy).2 h
    ⟨max_le ((le_max_left _ _).trans hh.1) hy_dom.1,
      le_min (hh.2.trans (min_le_left _ _)) hy_dom.2⟩).trans
    (((isBetterTargeted_iff_proximityTargetFunction_le hmy hmz).mp hyz).2 h
      ⟨max_le hy_dom.1 ((le_max_right _ _).trans hh.1),
        le_min hy_dom.2 (hh.2.trans (min_le_right _ _))⟩)

end ProximityTargetCurves

/-! ### General interlaced superiorization and the Guarantee Problem -/

section InterlacedSuperiorization

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Normalized interlaced perturbation direction induced by an auxiliary operator `B` at `y`:
`‖B y - y‖⁻¹ • (B y - y)` when `‖B y - y‖ ≠ 0`, and `0` otherwise. -/
noncomputable def interlacedDirection (B : X → X) (y : X) : X :=
  if ‖B y - y‖ ≠ 0 then ‖B y - y‖⁻¹ • (B y - y) else 0

/-- Definitional unfolding of `interlacedDirection`. -/
theorem interlacedDirection_def (B : X → X) (y : X) :
    interlacedDirection B y =
      if ‖B y - y‖ ≠ 0 then ‖B y - y‖⁻¹ • (B y - y) else 0 :=
  rfl

/-- The interlaced perturbation direction always has norm at most `1`. -/
theorem norm_interlacedDirection_le_one (B : X → X) (y : X) :
    ‖interlacedDirection B y‖ ≤ 1 := by
  rw [interlacedDirection_def]
  split_ifs with h
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h]
  · simp

/-- Whenever `‖B y - y‖ ≠ 0`, the interlaced perturbation direction has unit norm. -/
theorem norm_interlacedDirection_of_ne {B : X → X} {y : X} (h : ‖B y - y‖ ≠ 0) :
    ‖interlacedDirection B y‖ = 1 := by
  rw [interlacedDirection_def, ite_eq_left h, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h]

/-- At a fixed point of `B`, the interlaced perturbation direction is `0`. -/
theorem interlacedDirection_of_eq {B : X → X} {y : X} (h : B y = y) :
    interlacedDirection B y = 0 := by
  rw [interlacedDirection_def, h, sub_self, norm_zero, ite_eq_right (not_not.mpr rfl)]

/-- Orbit generated by interlacing a basic operator `A` with normalized perturbations from an
auxiliary operator `B` scaled by step sizes `β : ℕ → ℝ`. -/
noncomputable def interlacedOrbit (A B : X → X) (β : ℕ → ℝ) (y₀ : X) : ℕ → X
  | 0 => y₀
  | k + 1 =>
    let yk := interlacedOrbit A B β y₀ k
    A (yk + β k • interlacedDirection B yk)

@[simp]
theorem interlacedOrbit_zero (A B : X → X) (β : ℕ → ℝ) (y₀ : X) :
    interlacedOrbit A B β y₀ 0 = y₀ :=
  rfl

@[simp]
theorem interlacedOrbit_succ (A B : X → X) (β : ℕ → ℝ) (y₀ : X) (k : ℕ) :
    interlacedOrbit A B β y₀ (k + 1) =
      A (interlacedOrbit A B β y₀ k +
        β k • interlacedDirection B (interlacedOrbit A B β y₀ k)) :=
  rfl

/-- Every interlaced orbit `interlacedOrbit A B β y₀` coincides with the perturbed orbit
`perturbedIter A β (fun j ↦ interlacedDirection B (interlacedOrbit A B β y₀ j)) y₀`. -/
theorem interlacedOrbit_eq_perturbedIter (A B : X → X) (β : ℕ → ℝ) (y₀ : X) (k : ℕ) :
    interlacedOrbit A B β y₀ k =
      perturbedIter A β (fun j ↦ interlacedDirection B (interlacedOrbit A B β y₀ j)) y₀ k :=
  eq_perturbedIter_of_succ (interlacedOrbit_succ A B β y₀) k

/-- Under `IsBoundedPerturbationResilient Γ A`, every interlaced orbit `interlacedOrbit A B β y₀`
with nonnegative summable step sizes `β` converges to a point `yStar ∈ Γ`. -/
theorem tendsto_interlacedOrbit_of_isBoundedPerturbationResilient {Γ : Set X} {A B : X → X}
    {β : ℕ → ℝ} (y₀ : X)
    (hbasic : ∀ x₀ : X, ∃ xStar ∈ Γ, Tendsto (fun k ↦ A^[k] x₀) atTop (𝓝 xStar))
    (hbpr : IsBoundedPerturbationResilient Γ A)
    (hβ_nonneg : ∀ k, 0 ≤ β k) (hβ_sum : Summable β) :
    ∃ yStar ∈ Γ, Tendsto (interlacedOrbit A B β y₀) atTop (𝓝 yStar) := by
  have hpert : IsBoundedPerturbation β
      (fun j ↦ interlacedDirection B (interlacedOrbit A B β y₀ j)) :=
    ⟨hβ_nonneg, hβ_sum, (Metric.isBounded_iff_subset_closedBall (0 : X)).mpr
      ⟨1, by rintro _ ⟨k, rfl⟩; simpa using norm_interlacedDirection_le_one B _⟩⟩
  obtain ⟨yStar, hyStar, hlim⟩ := hbpr hbasic hpert y₀
  exact ⟨yStar, hyStar, hlim.congr fun k ↦ (interlacedOrbit_eq_perturbedIter A B β y₀ k).symm⟩

/-- Every interlaced orbit with nonnegative summable step sizes `β` is a boundedly perturbed
sequence for `A`. -/
theorem isBoundedPerturbedSeq_interlacedOrbit {A B : X → X} {β : ℕ → ℝ} (y₀ : X)
    (hβ_nonneg : ∀ k, 0 ≤ β k) (hβ_sum : Summable β) :
    IsBoundedPerturbedSeq A (interlacedOrbit A B β y₀) := by
  let v : ℕ → X := fun k ↦ interlacedDirection B (interlacedOrbit A B β y₀ k)
  refine ⟨β, v, hβ_nonneg, hβ_sum, ?_, fun _ ↦ rfl⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
  exact ⟨1, by rintro _ ⟨k, rfl⟩; simp [v, norm_interlacedDirection_le_one]⟩

end InterlacedSuperiorization

section SuperiorizationGuarantee

variable {X : Type*} [TopologicalSpace X]

/-- A sequence `y` satisfies the superiorization guarantee for feasibility set `Γ`, objective `φ`,
basic operator `A`, and starting point `y₀` if the unperturbed orbit `k ↦ A^[k] y₀` converges to
some `xStar ∈ Γ`, `y` converges to some `yStar ∈ Γ`, and `φ yStar ≤ φ xStar`. -/
def SatisfiesSuperiorizationGuarantee (Γ : Set X) (φ : X → ℝ) (A : X → X)
    (y₀ : X) (y : ℕ → X) : Prop :=
  ∃ xStar ∈ Γ, ∃ yStar ∈ Γ,
    Tendsto (fun k ↦ A^[k] y₀) atTop (𝓝 xStar) ∧
      Tendsto y atTop (𝓝 yStar) ∧ φ yStar ≤ φ xStar

/-- Definitional unfolding of `SatisfiesSuperiorizationGuarantee`. -/
theorem satisfiesSuperiorizationGuarantee_def (Γ : Set X) (φ : X → ℝ) (A : X → X)
    (y₀ : X) (y : ℕ → X) :
    SatisfiesSuperiorizationGuarantee Γ φ A y₀ y =
      (∃ xStar ∈ Γ, ∃ yStar ∈ Γ,
        Tendsto (fun k ↦ A^[k] y₀) atTop (𝓝 xStar) ∧
          Tendsto y atTop (𝓝 yStar) ∧ φ yStar ≤ φ xStar) :=
  rfl

theorem satisfiesSuperiorizationGuarantee_iff {Γ : Set X} {φ : X → ℝ} {A : X → X}
    {y₀ : X} {y : ℕ → X} :
    SatisfiesSuperiorizationGuarantee Γ φ A y₀ y ↔
      ∃ xStar ∈ Γ, ∃ yStar ∈ Γ,
        Tendsto (fun k ↦ A^[k] y₀) atTop (𝓝 xStar) ∧
          Tendsto y atTop (𝓝 yStar) ∧ φ yStar ≤ φ xStar :=
  Iff.rfl

end SuperiorizationGuarantee

/-! ### Nontrivial positive and negative separation witnesses -/

section SeparationWitnesses

private lemma half_iterate_eq (x₀ : ℝ) : ∀ k : ℕ, (fun x : ℝ ↦ x / 2)^[k] x₀ = x₀ / 2 ^ k
  | 0 => by simp
  | k + 1 => by rw [Function.iterate_succ_apply', half_iterate_eq x₀ k, div_div, pow_succ]

private lemma half_perturbed_bound {y : ℕ → ℝ} {β v : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hβ_nonneg : ∀ k, 0 ≤ β k) (hv : ∀ k, |v k| ≤ M)
    (hrec : ∀ k, y (k + 1) = (y k + β k * v k) / 2) (k₀ : ℕ) :
    ∀ m : ℕ, |y (k₀ + m)| ≤ |y k₀| / 2 ^ m + M * ∑ j ∈ Finset.range m, β (k₀ + j)
  | 0 => by simp
  | m + 1 => by
    have ih := half_perturbed_bound hM hβ_nonneg hv hrec k₀ m
    have hstep : |y (k₀ + (m + 1))| ≤ |y (k₀ + m)| / 2 + M * β (k₀ + m) := by
      rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, hrec (k₀ + m),
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le (y (k₀ + m)) (β (k₀ + m) * v (k₀ + m))
      have hterm : |β (k₀ + m) * v (k₀ + m)| ≤ M * β (k₀ + m) := by
        rw [abs_mul, abs_of_nonneg (hβ_nonneg (k₀ + m)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hv (k₀ + m)) (hβ_nonneg (k₀ + m))
      have hnonneg : 0 ≤ M * β (k₀ + m) := mul_nonneg hM (hβ_nonneg (k₀ + m))
      linarith
    have hsum_nonneg : 0 ≤ M * ∑ j ∈ Finset.range m, β (k₀ + j) :=
      mul_nonneg hM (Finset.sum_nonneg fun j _ ↦ hβ_nonneg (k₀ + j))
    calc
      |y (k₀ + (m + 1))| ≤ (|y k₀| / 2 ^ m + M * ∑ j ∈ Finset.range m, β (k₀ + j)) / 2 +
          M * β (k₀ + m) := by linarith
      _ ≤ |y k₀| / 2 ^ (m + 1) + M * ∑ j ∈ Finset.range m, β (k₀ + j) + M * β (k₀ + m) := by
          rw [pow_succ 2 m, add_div, div_div]; linarith
      _ = |y k₀| / 2 ^ (m + 1) + M * ∑ j ∈ Finset.range (m + 1), β (k₀ + j) := by
          rw [Finset.sum_range_succ]; ring

/-- Positive witness: the halving contraction `x ↦ x / 2` on `ℝ` with proximity `x ↦ |x|` is
strongly perturbation resilient on `Set.univ`. -/
theorem isStronglyPerturbationResilient_half :
    IsStronglyPerturbationResilient (Set.univ : Set ℝ) (fun x ↦ |x|) (fun x ↦ x / 2) := by
  constructor
  · refine ⟨1, one_pos, fun x₀ _ ↦ ?_⟩
    rw [hasEpsOutput_iff_exists_le]
    have htend : Tendsto (fun k : ℕ ↦ |x₀| * (1 / 2 : ℝ) ^ k) atTop (𝓝 (|x₀| * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [mul_zero] at htend
    rcases (htend.eventually (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))).exists with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [half_iterate_eq, abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k),
      show |x₀| / (2 : ℝ) ^ k = |x₀| * (1 / 2 : ℝ) ^ k by rw [one_div, inv_pow, div_eq_mul_inv]]
    exact hk.le
  · intro ε hε _ ε' hε' y _ ⟨β, v, hβ_nonneg, hβ_sum, hv_bdd, hrec⟩
    rw [hasEpsOutput_iff_exists_le]
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hv_bdd
    rcases hv_bdd with ⟨R, hR⟩
    let M : ℝ := max R 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right R 1)
    have hv_bound : ∀ k, |v k| ≤ M := fun k ↦ by
      have hmem := hR ⟨k, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact hmem.trans (le_max_left R 1)
    have hε'_pos : 0 < ε' := hε.trans hε'
    have hδ : 0 < ε' / (2 * M) := div_pos hε'_pos (by positivity)
    rcases ((tendsto_sum_nat_add β).eventually (Iio_mem_nhds hδ)).exists with ⟨k₀, hk₀⟩
    have htend2 : Tendsto (fun m : ℕ ↦ |y k₀| * (1 / 2 : ℝ) ^ m) atTop (𝓝 (|y k₀| * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [mul_zero] at htend2
    rcases (htend2.eventually (Iio_mem_nhds (half_pos hε'_pos))).exists with ⟨m, hm⟩
    refine ⟨k₀ + m, ?_⟩
    have hbd := half_perturbed_bound hM_pos.le hβ_nonneg hv_bound
      (fun k ↦ by simpa [smul_eq_mul] using hrec k) k₀ m
    have hshift : Summable (fun j ↦ β (j + k₀)) := (summable_nat_add_iff k₀).mpr hβ_sum
    have hsum_le : ∑ j ∈ Finset.range m, β (k₀ + j) ≤ ∑' j, β (j + k₀) := by
      have hcomm : ∑ j ∈ Finset.range m, β (k₀ + j) = ∑ j ∈ Finset.range m, β (j + k₀) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm]
      rw [hcomm]
      exact hshift.sum_le_tsum _ (fun j _ ↦ hβ_nonneg (j + k₀))
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hsum_le hk₀) hM_pos
    have hsimp : M * (ε' / (2 * M)) = ε' / 2 := by field_simp [hM_pos.ne']
    have hterm1 : |y k₀| / (2 : ℝ) ^ m < ε' / 2 := by
      rwa [show |y k₀| / (2 : ℝ) ^ m = |y k₀| * (1 / 2 : ℝ) ^ m by
        rw [one_div, inv_pow, div_eq_mul_inv]]
    linarith

/-- Negative witness: the discontinuous jump operator `x ↦ if x ≤ 0 then 0 else 10` on `ℝ` with
proximity `x ↦ |x|` and domain `Λ = Set.Iic 0` sends every unperturbed point to `0` in one step,
yet fails strong perturbation resilience because a bounded perturbation pushes the iterate
permanently to `10`. -/
theorem not_isStronglyPerturbationResilient_jump :
    ¬ IsStronglyPerturbationResilient (Set.Iic (0 : ℝ)) (fun x ↦ |x|)
      (fun x : ℝ ↦ if x ≤ 0 then 0 else 10) := by
  intro hspr
  let A : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 10
  have hbasic : ∀ x₀ ∈ Set.Iic (0 : ℝ), HasEpsOutput (fun x ↦ |x|) (1 : ℝ) (fun k ↦ A^[k] x₀) :=
    fun x₀ hx₀ ↦ hasEpsOutput_iff_exists_le.mpr ⟨1, by simp [A, show x₀ ≤ 0 from hx₀]⟩
  let β : ℕ → ℝ := fun k ↦ if k = 0 then (11 : ℝ) else 0
  let v : ℕ → ℝ := fun _ ↦ 1
  let y : ℕ → ℝ := fun k ↦ if k = 0 then -10 else 10
  have hβ_nonneg : ∀ k, 0 ≤ β k := fun k ↦ by dsimp only [β]; split_ifs <;> norm_num
  have hβ_sum : Summable β := summable_of_ne_finset_zero (s := {0}) fun k hk ↦
    ite_eq_right (Finset.notMem_singleton.mp hk)
  have hv_bdd : Bornology.IsBounded (Set.range v) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    exact ⟨1, by rintro _ ⟨k, rfl⟩; simp [v]⟩
  have hrec : ∀ k, y (k + 1) = A (y k + β k • v k) := by
    rintro (_ | k) <;> { simp only [y, A, β, v, smul_eq_mul, Nat.succ_ne_zero, ↓reduceIte]
                         norm_num }
  have hout : HasEpsOutput (fun x ↦ |x|) (2 : ℝ) y :=
    hspr.2 1 one_pos hbasic 2 (by norm_num) y
      (by simp only [y, ↓reduceIte, Set.mem_Iic]; norm_num) ⟨β, v, hβ_nonneg, hβ_sum, hv_bdd, hrec⟩
  rcases hasEpsOutput_iff_exists_le.mp hout with ⟨_ | k, hk⟩ <;>
    { simp only [y, Nat.succ_ne_zero, ↓reduceIte] at hk; norm_num at hk }

/-- Positive and negative separation witness for `IsNonascending` on `ℝ`: for `φ x = x`, the
direction `-1` is nonascending at `0`, whereas `+1` is not. -/
theorem exists_isNonascending_and_not :
    ∃ (φ : ℝ → ℝ) (y d₁ d₂ : ℝ),
      IsNonascending φ y d₁ ∧ ¬ IsNonascending φ y d₂ := by
  refine ⟨id, 0, -1, 1, ⟨by norm_num, 1, one_pos, fun t ht ↦ ?_⟩, ?_⟩
  · simp only [id, zero_add, smul_eq_mul, mul_neg_one]; linarith [ht.1]
  · rintro ⟨_, δ, hδ, hstep⟩
    have := hstep δ ⟨hδ.le, le_rfl⟩
    simp only [id, zero_add, smul_eq_mul, mul_one] at this; linarith

/-- Positive and negative separation witness for `IsMonotoneProximity`: on `ℝ` with `prox = id`,
the strictly decreasing sequence `k ↦ -(k : ℝ)` has monotone proximity on `[0, 2]`, while the
constant sequence `k ↦ 0` does not. -/
theorem exists_isMonotoneProximity_and_not :
    ∃ (prox : ℝ → ℝ) (x y : ℕ → ℝ) (K_lo K_hi : ℕ),
      IsMonotoneProximity prox x K_lo K_hi ∧ ¬ IsMonotoneProximity prox y K_lo K_hi := by
  refine ⟨id, (fun k ↦ -(k : ℝ)), (fun _ ↦ 0), 0, 2, ⟨by omega, fun k hk_lo _ ↦ ?_⟩, fun h ↦ ?_⟩
  · simp only [id]
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - (1 : ℕ) := Nat.cast_sub (Nat.one_le_of_lt hk_lo)
    rw [hsub, Nat.cast_one]; linarith
  · have := h.2 1 (by omega) (by omega); simp at this

/-- Positive and negative separation witness for `IsBetterTargeted` on `ℝ`:
1. a pair of monotone-proximity sequences where the first is better targeted than the second, but
   not conversely; and
2. a pair of monotone-proximity sequences whose proximity-target curves cross on `[0, 1]`, so
   neither is better targeted than the other. -/
theorem exists_isBetterTargeted_and_incomparable :
    (∃ (prox φ : ℝ → ℝ) (x y : ℕ → ℝ) (K_lo K_hi L_lo L_hi : ℕ),
      IsMonotoneProximity prox x K_lo K_hi ∧ IsMonotoneProximity prox y L_lo L_hi ∧
      IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi ∧
      ¬ IsBetterTargeted prox φ y L_lo L_hi x K_lo K_hi) ∧
    (∃ (prox φ : ℝ → ℝ) (x y : ℕ → ℝ) (K_lo K_hi L_lo L_hi : ℕ),
      IsMonotoneProximity prox x K_lo K_hi ∧ IsMonotoneProximity prox y L_lo L_hi ∧
      ¬ IsBetterTargeted prox φ x K_lo K_hi y L_lo L_hi ∧
      ¬ IsBetterTargeted prox φ y L_lo L_hi x K_lo K_hi) := by
  constructor
  · let prox : ℝ → ℝ := fun p ↦ |p|
    let x : ℕ → ℝ := fun k ↦ if k = 0 then -1 else 0
    let y : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    have hm_x : IsMonotoneProximity prox x 0 1 :=
      ⟨by omega, fun k hk_lo hk_hi ↦ by obtain rfl : k = 1 := by omega
                                        norm_num [prox, x]⟩
    have hm_y : IsMonotoneProximity prox y 0 1 :=
      ⟨by omega, fun k hk_lo hk_hi ↦ by obtain rfl : k = 1 := by omega
                                        norm_num [prox, y]⟩
    refine ⟨prox, id, x, y, 0, 1, 0, 1, hm_x, hm_y, ?_, ?_⟩
    · rw [isBetterTargeted_iff_proximityTargetFunction_le hm_x hm_y]
      refine ⟨by norm_num [prox, x, y], fun h hh ↦ ?_⟩
      have hh' : h ∈ Set.Icc (0 : ℝ) 1 := by simpa [prox, x, y] using hh
      have hx_aff := proximityTargetFunction_eq_affine_of_mem_Icc (φ := id) hm_x
        (by omega : 0 < 1) le_rfl (by simpa [prox, x] using hh')
      have hy_aff := proximityTargetFunction_eq_affine_of_mem_Icc (φ := id) hm_y
        (by omega : 0 < 1) le_rfl (by simpa [prox, y] using hh')
      simp only [prox, x, y, id, one_ne_zero, ↓reduceIte, Nat.sub_self, abs_zero, abs_neg,
        abs_one, sub_zero, div_one, zero_add] at hx_aff hy_aff
      rw [hx_aff, hy_aff]; linarith [hh'.1]
    · intro hbad
      have hle := ((isBetterTargeted_iff_proximityTargetFunction_le hm_y hm_x).mp hbad).2
        (prox (x 0)) ⟨by norm_num [prox, x, y], by norm_num [prox, x, y]⟩
      have hx0 := proximityTargetFunction_apply_knot (φ := id) hm_x ⟨le_rfl, by omega⟩
      have hy0 := proximityTargetFunction_apply_knot (φ := id) hm_y ⟨le_rfl, by omega⟩
      have hp_eq : prox (x 0) = prox (y 0) := by norm_num [prox, x, y]
      rw [hx0, hp_eq, hy0] at hle
      norm_num [x, y] at hle
  · let prox : ℝ → ℝ := fun p ↦ |p| - 1
    let φ : ℝ → ℝ := fun p ↦ if p < 0 then -p - 1 else 2 - p
    let x : ℕ → ℝ := fun k ↦ if k = 0 then 2 else 1
    let y : ℕ → ℝ := fun k ↦ if k = 0 then -2 else -1
    have hm_x : IsMonotoneProximity prox x 0 1 :=
      ⟨by omega, fun k hk_lo hk_hi ↦ by obtain rfl : k = 1 := by omega
                                        norm_num [prox, x]⟩
    have hm_y : IsMonotoneProximity prox y 0 1 :=
      ⟨by omega, fun k hk_lo hk_hi ↦ by obtain rfl : k = 1 := by omega
                                        norm_num [prox, y]⟩
    refine ⟨prox, φ, x, y, 0, 1, 0, 1, hm_x, hm_y, fun hxy ↦ ?_, fun hyx ↦ ?_⟩
    · have hle := ((isBetterTargeted_iff_proximityTargetFunction_le hm_x hm_y).mp hxy).2
        (prox (x 1)) ⟨by norm_num [prox, x, y], by norm_num [prox, x, y]⟩
      have hx1 := proximityTargetFunction_apply_knot (φ := φ) hm_x ⟨by omega, le_rfl⟩
      have hy1 := proximityTargetFunction_apply_knot (φ := φ) hm_y ⟨by omega, le_rfl⟩
      have hp_eq : prox (x 1) = prox (y 1) := by norm_num [prox, x, y]
      rw [hx1, hp_eq, hy1] at hle
      norm_num [φ, x, y] at hle
    · have hle := ((isBetterTargeted_iff_proximityTargetFunction_le hm_y hm_x).mp hyx).2
        (prox (x 0)) ⟨by norm_num [prox, x, y], by norm_num [prox, x, y]⟩
      have hx0 := proximityTargetFunction_apply_knot (φ := φ) hm_x ⟨le_rfl, by omega⟩
      have hy0 := proximityTargetFunction_apply_knot (φ := φ) hm_y ⟨le_rfl, by omega⟩
      have hp_eq : prox (x 0) = prox (y 0) := by norm_num [prox, x, y]
      rw [hx0, hp_eq, hy0] at hle
      norm_num [φ, x, y] at hle

end SeparationWitnesses

end Optimization
