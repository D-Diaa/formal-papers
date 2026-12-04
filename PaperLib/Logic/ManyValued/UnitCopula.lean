module

public import PaperLib.Logic.ManyValued.Aggregation

/-!
# Structural Binary Aggregation Classes, De Morgan Duality, and Unit Copulas

This module develops the structural hierarchy of binary aggregation functions on `unitInterval`,
standard De Morgan duality on binary operations, bridges to triangular norms and triangular
conorms, and the theory of two-increasing operations and two-dimensional copulas (`IsUnitCopula`),
including the Fréchet–Hoeffding bounds, conditional increment inequalities, coordinatewise and
joint $\ell^1$ $1$-Lipschitz regularity, joint continuity, and canonical examples.

## Main declarations

- `IsConjunctiveAggregation`, `IsDisjunctiveAggregation`, `IsAveragingAggregation`, `IsSemiCopula`,
  `IsDualSemiCopula`, `IsConjunctor`, `IsDisjunctor`: structural classes of binary aggregations on
  `unitInterval`, idempotent characterization of averaging aggregations, Boolean corner
  characterizations of conjunctors and disjunctors, and inclusion bridges.
- `dualBinaryOp`, `dualBinaryOp_dualBinaryOp`, `isDualTSNorm_iff_eq_dualBinaryOp`: involutive
  standard De Morgan duality $A^*(x, y) = 1 - A(1 - x, 1 - y)$ and duality equivalences across
  aggregation classes.
- `isTNorm_iff_isSemiCopula`, `isSNorm_iff_isDualSemiCopula`, `isSNorm_tfae`: characterizations of
  `IsTNorm` and `IsSNorm` via commutative associative (dual) semi-copulas and De Morgan duality.
- `IsTwoIncreasing`, `IsUnitCopula`, `IsUnitCopula.le_min`, `IsUnitCopula.lukasiewicz_le`,
  `IsUnitCopula.abs_sub_le_add_abs`, `IsUnitCopula.continuous`: two-increasing operations, unit
  copulas, Fréchet–Hoeffding bounds, $1$-Lipschitz bounds, joint continuity, copula instances for
  `TNorm.{godel,product,lukasiewicz}`, and failure for `TNorm.drastic`.
-/

@[expose] public section

section StructuralClassesAndUnitCopulas

open unitInterval

variable {A C S T : I → I → I}

/-- A binary aggregation function $A$ on $[0, 1]$ is conjunctive if $A(x, y) \le \min(x, y)$ for
all $x, y \in [0, 1]$. -/
def IsConjunctiveAggregation (A : I → I → I) : Prop :=
  IsBinaryAggregation A ∧ ∀ x y, A x y ≤ min x y

/-- Definitional unfolding of `IsConjunctiveAggregation`. -/
@[simp, grind =] lemma isConjunctiveAggregation_iff :
    IsConjunctiveAggregation A ↔ IsBinaryAggregation A ∧ ∀ x y, A x y ≤ min x y := Iff.rfl

/-- A binary aggregation function $A$ on $[0, 1]$ is disjunctive if $\max(x, y) \le A(x, y)$ for
all $x, y \in [0, 1]$. -/
def IsDisjunctiveAggregation (A : I → I → I) : Prop :=
  IsBinaryAggregation A ∧ ∀ x y, max x y ≤ A x y

/-- Definitional unfolding of `IsDisjunctiveAggregation`. -/
@[simp, grind =] lemma isDisjunctiveAggregation_iff :
    IsDisjunctiveAggregation A ↔ IsBinaryAggregation A ∧ ∀ x y, max x y ≤ A x y := Iff.rfl

/-- A binary aggregation function $A$ on $[0, 1]$ is averaging if
$\min(x, y) \le A(x, y) \le \max(x, y)$ for all $x, y \in [0, 1]$. -/
def IsAveragingAggregation (A : I → I → I) : Prop :=
  IsBinaryAggregation A ∧ ∀ x y, min x y ≤ A x y ∧ A x y ≤ max x y

/-- Definitional unfolding of `IsAveragingAggregation`. -/
@[simp, grind =] lemma isAveragingAggregation_iff : IsAveragingAggregation A ↔
      IsBinaryAggregation A ∧ ∀ x y, min x y ≤ A x y ∧ A x y ≤ max x y := Iff.rfl

/-- A binary aggregation function $A$ on $[0, 1]$ is a semi-copula if $1$ is a two-sided neutral
element ($A(1, x) = x$ and $A(x, 1) = x$ for all $x \in [0, 1]$). -/
def IsSemiCopula (A : I → I → I) : Prop := IsBinaryAggregation A ∧ IsNeutral A 1

/-- Definitional unfolding of `IsSemiCopula`. -/
@[simp, grind =] lemma isSemiCopula_iff :
    IsSemiCopula A ↔ IsBinaryAggregation A ∧ IsNeutral A 1 := Iff.rfl

/-- A binary aggregation function $A$ on $[0, 1]$ is a dual semi-copula if $0$ is a two-sided
neutral element ($A(0, x) = x$ and $A(x, 0) = x$ for all $x \in [0, 1]$). -/
def IsDualSemiCopula (A : I → I → I) : Prop := IsBinaryAggregation A ∧ IsNeutral A 0

/-- Definitional unfolding of `IsDualSemiCopula`. -/
@[simp, grind =] lemma isDualSemiCopula_iff :
    IsDualSemiCopula A ↔ IsBinaryAggregation A ∧ IsNeutral A 0 := Iff.rfl

/-- A binary aggregation function $A$ on $[0, 1]$ is a conjunctor if $0$ is a two-sided
annihilator ($A(0, x) = 0$ and $A(x, 0) = 0$ for all $x \in [0, 1]$). -/
def IsConjunctor (A : I → I → I) : Prop := IsBinaryAggregation A ∧ IsAnnihilator A 0

/-- Definitional unfolding of `IsConjunctor`. -/
@[simp, grind =] lemma isConjunctor_iff :
    IsConjunctor A ↔ IsBinaryAggregation A ∧ IsAnnihilator A 0 := Iff.rfl

/-- A binary aggregation function $A$ on $[0, 1]$ is a disjunctor if $1$ is a two-sided
annihilator ($A(1, x) = 1$ and $A(x, 1) = 1$ for all $x \in [0, 1]$). -/
def IsDisjunctor (A : I → I → I) : Prop := IsBinaryAggregation A ∧ IsAnnihilator A 1

/-- Definitional unfolding of `IsDisjunctor`. -/
@[simp, grind =] lemma isDisjunctor_iff :
    IsDisjunctor A ↔ IsBinaryAggregation A ∧ IsAnnihilator A 1 := Iff.rfl

/-- A binary aggregation function on $[0, 1]$ is averaging if and only if it is idempotent
($A(x, x) = x$ for all $x \in [0, 1]$). -/
theorem isAveragingAggregation_iff_idempotent :
    IsAveragingAggregation A ↔ IsBinaryAggregation A ∧ ∀ x, A x x = x := by
  refine ⟨fun ⟨hA, h⟩ ↦ ⟨hA, fun x ↦ ?_⟩, fun ⟨hA, hid⟩ ↦ ⟨hA, fun x y ↦
    ⟨(hid (min x y)).symm.trans_le (hA.mono (min_le_left x y) (min_le_right x y)),
      (hA.mono (le_max_left x y) (le_max_right x y)).trans_eq (hid (max x y))⟩⟩⟩
  have hxx := h x x; rw [min_self, max_self] at hxx; exact le_antisymm hxx.2 hxx.1

/-- A binary aggregation function is a conjunctor if and only if it agrees with Boolean
conjunction at the mixed corners: $A(1, 0) = 0$ and $A(0, 1) = 0$. -/
theorem isConjunctor_iff_eval_corners :
    IsConjunctor A ↔ IsBinaryAggregation A ∧ A 1 0 = 0 ∧ A 0 1 = 0 := by
  rw [isConjunctor_iff, isAnnihilator_iff, isLeftAnnihilator_iff, isRightAnnihilator_iff]
  refine ⟨fun ⟨hA, h0l, h0r⟩ ↦ ⟨hA, h0r 1, h0l 1⟩, fun ⟨hA, h10, h01⟩ ↦ ⟨hA, ?_, ?_⟩⟩
  · intro x; exact le_antisymm ((hA.mono le_rfl (le_one x)).trans_eq h01) (nonneg _)
  · intro x; exact le_antisymm ((hA.mono (le_one x) le_rfl).trans_eq h10) (nonneg _)

/-- A binary aggregation function is a disjunctor if and only if it agrees with Boolean
disjunction at the mixed corners: $A(1, 0) = 1$ and $A(0, 1) = 1$. -/
theorem isDisjunctor_iff_eval_corners :
    IsDisjunctor A ↔ IsBinaryAggregation A ∧ A 1 0 = 1 ∧ A 0 1 = 1 := by
  rw [isDisjunctor_iff, isAnnihilator_iff, isLeftAnnihilator_iff, isRightAnnihilator_iff]
  refine ⟨fun ⟨hA, h1l, h1r⟩ ↦ ⟨hA, h1l 0, h1r 0⟩, fun ⟨hA, h10, h01⟩ ↦ ⟨hA, ?_, ?_⟩⟩
  · intro x; exact le_antisymm (le_one _) (h10.symm.trans_le (hA.mono le_rfl (nonneg x)))
  · intro x; exact le_antisymm (le_one _) (h01.symm.trans_le (hA.mono (nonneg x) le_rfl))

/-- Every conjunctive binary aggregation function has $0$ as a two-sided annihilator. -/
theorem IsConjunctiveAggregation.isAnnihilator_zero (hA : IsConjunctiveAggregation A) :
    IsAnnihilator A 0 := by
  rw [isAnnihilator_iff, isLeftAnnihilator_iff, isRightAnnihilator_iff]
  refine ⟨fun x ↦ le_antisymm ?_ (nonneg _), fun x ↦ le_antisymm ?_ (nonneg _)⟩
  · exact (hA.2 0 x).trans_eq (min_eq_left (nonneg x))
  · exact (hA.2 x 0).trans_eq (min_eq_right (nonneg x))

/-- Every conjunctive binary aggregation function is a conjunctor. -/
theorem IsConjunctiveAggregation.isConjunctor (hA : IsConjunctiveAggregation A) : IsConjunctor A :=
  ⟨hA.1, hA.isAnnihilator_zero⟩

/-- Every disjunctive binary aggregation function has $1$ as a two-sided annihilator. -/
theorem IsDisjunctiveAggregation.isAnnihilator_one (hA : IsDisjunctiveAggregation A) :
    IsAnnihilator A 1 := by
  rw [isAnnihilator_iff, isLeftAnnihilator_iff, isRightAnnihilator_iff]
  refine ⟨fun x ↦ le_antisymm (le_one _) ?_, fun x ↦ le_antisymm (le_one _) ?_⟩
  · exact (max_eq_left (le_one x)).symm.trans_le (hA.2 1 x)
  · exact (max_eq_right (le_one x)).symm.trans_le (hA.2 x 1)

/-- Every disjunctive binary aggregation function is a disjunctor. -/
theorem IsDisjunctiveAggregation.isDisjunctor (hA : IsDisjunctiveAggregation A) : IsDisjunctor A :=
  ⟨hA.1, hA.isAnnihilator_one⟩

/-- Every semi-copula is a conjunctive binary aggregation function. -/
theorem IsSemiCopula.isConjunctiveAggregation
    (hA : IsSemiCopula A) : IsConjunctiveAggregation A := by
  rcases isNeutral_iff.mp hA.2 with ⟨hl, hr⟩
  exact ⟨hA.1, fun x y ↦ le_min (hA.1.le_left_of_isRightNeutral_one hr x y)
    (hA.1.le_right_of_isLeftNeutral_one hl x y)⟩

/-- Every dual semi-copula is a disjunctive binary aggregation function. -/
theorem IsDualSemiCopula.isDisjunctiveAggregation
    (hA : IsDualSemiCopula A) : IsDisjunctiveAggregation A := by
  rcases isNeutral_iff.mp hA.2 with ⟨hl, hr⟩
  exact ⟨hA.1, fun x y ↦ max_le (hA.1.left_le_of_isRightNeutral_zero hr x y)
    (hA.1.right_le_of_isLeftNeutral_zero hl x y)⟩

/-- Standard De Morgan dual $A^*(x, y) = 1 - A(1 - x, 1 - y)$ of a binary operation on $[0, 1]$. -/
def dualBinaryOp (A : I → I → I) (x y : I) : I := σ (A (σ x) (σ y))

/-- Function-level definitional unfolding of `dualBinaryOp`. -/
lemma dualBinaryOp_def (A : I → I → I) : dualBinaryOp A = fun x y ↦ σ (A (σ x) (σ y)) := rfl

/-- Pointwise evaluation of `dualBinaryOp`. -/
@[simp, grind =] lemma dualBinaryOp_apply (A : I → I → I) (x y : I) :
    dualBinaryOp A x y = σ (A (σ x) (σ y)) := rfl

/-- Standard De Morgan duality on binary operations $[0, 1]^2 \to [0, 1]$ is an involution. -/
@[simp, grind =] theorem dualBinaryOp_dualBinaryOp (A : I → I → I) :
    dualBinaryOp (dualBinaryOp A) = A := by funext x y; simp only [dualBinaryOp_apply, symm_symm]

/-- Binary operations $T, S$ satisfy `IsDualTSNorm T S` iff $S = \mathrm{dualBinaryOp}\, T$. -/
theorem isDualTSNorm_iff_eq_dualBinaryOp : IsDualTSNorm T S ↔ S = dualBinaryOp T := by
  rw [isDualTSNorm_iff]
  exact ⟨fun h ↦ funext fun x ↦ funext fun y ↦ h x y, fun h _ _ ↦ by rw [h, dualBinaryOp_apply]⟩

/-- The standard De Morgan dual of a binary aggregation function is a binary aggregation
function. -/
theorem IsBinaryAggregation.dualBinaryOp
    (hA : IsBinaryAggregation A) : IsBinaryAggregation (_root_.dualBinaryOp A) := by
  rw [isBinaryAggregation_iff]
  refine ⟨?_, ?_, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  · simp only [dualBinaryOp_apply, symm_zero, hA.map_one_one, symm_one]
  · simp only [dualBinaryOp_apply, symm_one, hA.map_zero_zero, symm_zero]
  · simp only [dualBinaryOp_apply]
    exact symm_le_symm.mpr (hA.mono (symm_le_symm.mpr hx) (symm_le_symm.mpr hy))

/-- A binary operation $A$ is a binary aggregation function if and only if its De Morgan dual is. -/
theorem isBinaryAggregation_dualBinaryOp_iff :
    IsBinaryAggregation (dualBinaryOp A) ↔ IsBinaryAggregation A :=
  ⟨fun h ↦ dualBinaryOp_dualBinaryOp A ▸ h.dualBinaryOp, fun h ↦ h.dualBinaryOp⟩

/-- A binary operation $A$ is a dual semi-copula iff its De Morgan dual is a semi-copula. -/
theorem isDualSemiCopula_iff_isSemiCopula_dualBinaryOp :
    IsDualSemiCopula A ↔ IsSemiCopula (dualBinaryOp A) := by
  simp only [isDualSemiCopula_iff, isSemiCopula_iff, isNeutral_iff, isLeftNeutral_iff,
    isRightNeutral_iff]
  refine ⟨fun ⟨hA, h0l, h0r⟩ ↦ ⟨hA.dualBinaryOp, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hA, h1l, h1r⟩ ↦ ⟨isBinaryAggregation_dualBinaryOp_iff.mp hA, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · simp only [dualBinaryOp_apply, symm_one, h0l (σ x), symm_symm]
  · simp only [dualBinaryOp_apply, symm_one, h0r (σ x), symm_symm]
  · simpa only [dualBinaryOp_apply, symm_one, symm_symm] using congrArg σ (h1l (σ x))
  · simpa only [dualBinaryOp_apply, symm_one, symm_symm] using congrArg σ (h1r (σ x))

/-- A binary operation $A$ is disjunctive if and only if its De Morgan dual is conjunctive. -/
theorem isDisjunctiveAggregation_iff_isConjunctiveAggregation_dualBinaryOp :
    IsDisjunctiveAggregation A ↔ IsConjunctiveAggregation (dualBinaryOp A) := by
  refine ⟨fun ⟨hA, h⟩ ↦ ⟨hA.dualBinaryOp, fun x y ↦ ?_⟩,
    fun ⟨hA, h⟩ ↦ ⟨isBinaryAggregation_dualBinaryOp_iff.mp hA, fun x y ↦ ?_⟩⟩
  · rw [dualBinaryOp_apply, ← symm_le_symm, symm_symm, symm_min]; exact h (σ x) (σ y)
  · have hxy := h (σ x) (σ y)
    rw [dualBinaryOp_apply, ← symm_max, symm_le_symm, symm_symm, symm_symm] at hxy
    exact hxy

/-- A binary operation $A$ is a disjunctor if and only if its De Morgan dual is a conjunctor. -/
theorem isDisjunctor_iff_isConjunctor_dualBinaryOp :
    IsDisjunctor A ↔ IsConjunctor (dualBinaryOp A) := by
  rw [isDisjunctor_iff_eval_corners, isConjunctor_iff_eval_corners,
    isBinaryAggregation_dualBinaryOp_iff]
  simp only [dualBinaryOp_apply, symm_one, symm_zero, symm_eq_zero, and_comm]

/-- Canonical bridge to `IsTNorm`: a binary operation on $[0, 1]$ is a triangular norm if and only
if it is a commutative and associative semi-copula. -/
theorem isTNorm_iff_isSemiCopula :
    IsTNorm A ↔ IsSemiCopula A ∧ (∀ x y, A x y = A y x) ∧ (∀ x y z, A x (A y z) = A (A x y) z) := by
  refine ⟨fun hT ↦ ?_, fun ⟨hsemi, hcomm, hassoc⟩ ↦ isTNorm_iff.mpr
    ⟨fun x y z ↦ (hassoc x y z).symm, hcomm, fun _ _ _ _ hx hy ↦ hsemi.1.mono hx hy,
      isLeftNeutral_iff.mp (isNeutral_iff.mp hsemi.2).1⟩⟩
  let T := TNorm.ofIsTNorm A hT
  refine ⟨⟨isBinaryAggregation_iff.mpr ⟨T.zero_left 0, T.one_left 1, fun _ _ _ _ hx hy ↦
    T.mono hx hy⟩, isNeutral_iff.mpr ⟨isLeftNeutral_iff.mpr T.one_left,
      isRightNeutral_iff.mpr T.one_right⟩⟩, T.comm, fun x y z ↦ (T.assoc x y z).symm⟩

/-- Every bundled `TNorm` is a semi-copula. -/
theorem TNorm.isSemiCopula (T : TNorm) : IsSemiCopula T := (isTNorm_iff_isSemiCopula.mp T.isTNorm).1

/-- Every bundled `TNorm` is a conjunctive binary aggregation function. -/
theorem TNorm.isConjunctiveAggregation (T : TNorm) : IsConjunctiveAggregation T :=
  T.isSemiCopula.isConjunctiveAggregation

/-- Canonical De Morgan characterization of `IsSNorm`: a binary operation $S$ on $[0, 1]$ is a
triangular conorm if and only if it is De Morgan dual to some triangular norm $T$. -/
theorem isSNorm_iff_exists_isTNorm_isDualTSNorm :
    IsSNorm S ↔ ∃ T, IsTNorm T ∧ IsDualTSNorm T S := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · let S' := SNorm.ofIsSNorm S hS
    exact ⟨S'.toTNorm, S'.toTNorm.isTNorm, S'.isDualTSNorm_toTNorm⟩
  · rintro ⟨T, hT, hdual⟩
    let T' := TNorm.ofIsTNorm T hT
    have heq : S = T'.toSNorm := funext fun x ↦ funext fun y ↦ isDualTSNorm_iff.mp hdual x y
    exact heq ▸ T'.toSNorm.isSNorm

/-- Canonical bridge to `IsSNorm`: a binary operation on $[0, 1]$ is a triangular conorm if and
only if it is a commutative and associative dual semi-copula. -/
theorem isSNorm_iff_isDualSemiCopula : IsSNorm S ↔
      IsDualSemiCopula S ∧ (∀ x y, S x y = S y x) ∧ (∀ x y z, S x (S y z) = S (S x y) z) := by
  refine ⟨fun hS ↦ ?_, fun ⟨hdsemi, hcomm, hassoc⟩ ↦ isSNorm_iff.mpr
    ⟨fun x y z ↦ (hassoc x y z).symm, hcomm, fun _ _ _ _ hx hy ↦ hdsemi.1.mono hx hy,
      isLeftNeutral_iff.mp (isNeutral_iff.mp hdsemi.2).1⟩⟩
  let S' := SNorm.ofIsSNorm S hS
  refine ⟨⟨isBinaryAggregation_iff.mpr ⟨S'.zero_left 0, S'.one_left 1, fun _ _ _ _ hx hy ↦
    S'.mono hx hy⟩, isNeutral_iff.mpr ⟨isLeftNeutral_iff.mpr S'.zero_left,
      isRightNeutral_iff.mpr S'.zero_right⟩⟩, S'.comm, fun x y z ↦ (S'.assoc x y z).symm⟩

/-- For a binary operation $S$ on $[0, 1]$, the following are equivalent: (1) $S$ is a triangular
conorm, (2) $S$ is a commutative and associative dual semi-copula, and (3) $S$ is De Morgan dual to
some triangular norm. -/
theorem isSNorm_tfae :
    [IsSNorm S,
      IsDualSemiCopula S ∧ (∀ x y, S x y = S y x) ∧ (∀ x y z, S x (S y z) = S (S x y) z),
      ∃ T, IsTNorm T ∧ IsDualTSNorm T S].TFAE := by
  tfae_have 1 ↔ 2 := isSNorm_iff_isDualSemiCopula
  tfae_have 1 ↔ 3 := isSNorm_iff_exists_isTNorm_isDualTSNorm
  tfae_finish

/-- Every bundled `SNorm` is a dual semi-copula. -/
theorem SNorm.isDualSemiCopula (S : SNorm) : IsDualSemiCopula S :=
  (isSNorm_iff_isDualSemiCopula.mp S.isSNorm).1

/-- Every bundled `SNorm` is a disjunctive binary aggregation function. -/
theorem SNorm.isDisjunctiveAggregation (S : SNorm) : IsDisjunctiveAggregation S :=
  S.isDualSemiCopula.isDisjunctiveAggregation

/-- A binary operation $A : [0, 1] \to [0, 1] \to [0, 1]$ is two-increasing if every axis-aligned
subrectangle $[x_1, x_2] \times [y_1, y_2] \subseteq [0, 1]^2$ has nonnegative $A$-volume, i.e.,
$A(x_1, y_2) + A(x_2, y_1) \le A(x_1, y_1) + A(x_2, y_2)$ whenever $x_1 \le x_2$ and
$y_1 \le y_2$. -/
def IsTwoIncreasing (A : I → I → I) : Prop := ∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
    (A x₁ y₂ : ℝ) + A x₂ y₁ ≤ A x₁ y₁ + A x₂ y₂

/-- Definitional unfolding of `IsTwoIncreasing`. -/
@[simp, grind =] lemma isTwoIncreasing_iff :
    IsTwoIncreasing A ↔ ∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
      (A x₁ y₂ : ℝ) + A x₂ y₁ ≤ A x₁ y₁ + A x₂ y₂ := Iff.rfl

/-- A binary operation $C : [0, 1] \to [0, 1] \to [0, 1]$ is a two-dimensional copula on
`unitInterval` if it is a two-increasing semi-copula. -/
def IsUnitCopula (C : I → I → I) : Prop := IsSemiCopula C ∧ IsTwoIncreasing C

/-- Definitional unfolding of `IsUnitCopula`. -/
@[simp, grind =] lemma isUnitCopula_iff :
    IsUnitCopula C ↔ IsSemiCopula C ∧ IsTwoIncreasing C := Iff.rfl

/-- Every unit copula is a semi-copula. -/
theorem IsUnitCopula.isSemiCopula (hC : IsUnitCopula C) : IsSemiCopula C := hC.1

/-- Every unit copula is two-increasing on $[0, 1]^2$. -/
theorem IsUnitCopula.isTwoIncreasing (hC : IsUnitCopula C) : IsTwoIncreasing C := hC.2

/-- Every unit copula is a conjunctive binary aggregation function. -/
theorem IsUnitCopula.isConjunctiveAggregation
    (hC : IsUnitCopula C) : IsConjunctiveAggregation C := hC.isSemiCopula.isConjunctiveAggregation

/-- Fréchet–Hoeffding upper bound for unit copulas: $C(x, y) \le \min(x, y)$. -/
theorem IsUnitCopula.le_min (hC : IsUnitCopula C) (x y : I) : C x y ≤ min x y :=
  hC.isConjunctiveAggregation.2 x y

/-- Fréchet–Hoeffding lower bound in $\mathbb{R}$: $\max(x + y - 1, 0) \le C(x, y)$. -/
theorem IsUnitCopula.max_add_sub_one_le (hC : IsUnitCopula C) (x y : I) :
    max ((x : ℝ) + y - 1) 0 ≤ C x y := by
  refine max_le ?_ (nonneg (C x y))
  have hrect := hC.isTwoIncreasing (le_one' : x ≤ 1) (le_one' : y ≤ 1)
  rcases isNeutral_iff.mp hC.isSemiCopula.2 with ⟨hl, hr⟩
  rw [isRightNeutral_iff.mp hr x, isLeftNeutral_iff.mp hl y,
    hC.isSemiCopula.1.map_one_one] at hrect
  simp only [Set.Icc.coe_one] at hrect; linarith

/-- Fréchet–Hoeffding lower bound in `unitInterval`: $T_{\mathrm{L}}(x, y) \le C(x, y)$. -/
theorem IsUnitCopula.lukasiewicz_le
    (hC : IsUnitCopula C) (x y : I) : TNorm.lukasiewicz x y ≤ C x y := by
  rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz, max_comm]
  exact hC.max_add_sub_one_le x y

/-- First-coordinate increment bound: $C(x_1, y) - C(x_2, y) \le x_1 - x_2$ for $x_2 \le x_1$. -/
theorem IsUnitCopula.sub_le_sub_left (hC : IsUnitCopula C) {x₁ x₂ : I} (hx : x₂ ≤ x₁) (y : I) :
    (C x₁ y : ℝ) - C x₂ y ≤ (x₁ : ℝ) - x₂ := by
  have hrect := hC.isTwoIncreasing hx (le_one' : y ≤ 1)
  have hr := isRightNeutral_iff.mp (isNeutral_iff.mp hC.isSemiCopula.2).2
  rw [hr x₂, hr x₁] at hrect
  linarith

/-- Second-coordinate increment bound: $C(x, y_1) - C(x, y_2) \le y_1 - y_2$ for $y_2 \le y_1$. -/
theorem IsUnitCopula.sub_le_sub_right (hC : IsUnitCopula C) (x : I) {y₁ y₂ : I} (hy : y₂ ≤ y₁) :
    (C x y₁ : ℝ) - C x y₂ ≤ (y₁ : ℝ) - y₂ := by
  have hrect := hC.isTwoIncreasing (le_one' : x ≤ 1) hy
  have hl := isLeftNeutral_iff.mp (isNeutral_iff.mp hC.isSemiCopula.2).1
  rw [hl y₂, hl y₁] at hrect
  linarith

/-- Coordinatewise $1$-Lipschitz bound in the first variable for a unit copula. -/
theorem IsUnitCopula.abs_sub_le_left (hC : IsUnitCopula C) (x₁ x₂ y : I) :
    |(C x₁ y : ℝ) - C x₂ y| ≤ |(x₁ : ℝ) - x₂| := by
  rcases le_total x₂ x₁ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hC.isSemiCopula.1.mono hle le_rfl))),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hle))]
    exact hC.sub_le_sub_left hle y
  · rw [abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr (hC.isSemiCopula.1.mono hle le_rfl))),
      abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr hle)), neg_sub, neg_sub]
    exact hC.sub_le_sub_left hle y

/-- Coordinatewise $1$-Lipschitz bound in the second variable for a unit copula. -/
theorem IsUnitCopula.abs_sub_le_right (hC : IsUnitCopula C) (x y₁ y₂ : I) :
    |(C x y₁ : ℝ) - C x y₂| ≤ |(y₁ : ℝ) - y₂| := by
  rcases le_total y₂ y₁ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hC.isSemiCopula.1.mono le_rfl hle))),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hle))]
    exact hC.sub_le_sub_right x hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr (hC.isSemiCopula.1.mono le_rfl hle))),
      abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr hle)), neg_sub, neg_sub]
    exact hC.sub_le_sub_right x hle

/-- Joint $\ell^1$ $1$-Lipschitz bound for a unit copula on $[0, 1]^2$. -/
theorem IsUnitCopula.abs_sub_le_add_abs (hC : IsUnitCopula C) (x₁ y₁ x₂ y₂ : I) :
    |(C x₁ y₁ : ℝ) - C x₂ y₂| ≤ |(x₁ : ℝ) - x₂| + |(y₁ : ℝ) - y₂| := by
  calc
    |(C x₁ y₁ : ℝ) - C x₂ y₂| = |((C x₁ y₁ : ℝ) - C x₂ y₁) + ((C x₂ y₁ : ℝ) - C x₂ y₂)| :=
      congrArg abs (by ring)
    _ ≤ |(C x₁ y₁ : ℝ) - C x₂ y₁| + |(C x₂ y₁ : ℝ) - C x₂ y₂| := abs_add_le _ _
    _ ≤ |(x₁ : ℝ) - x₂| + |(y₁ : ℝ) - y₂| :=
      add_le_add (hC.abs_sub_le_left x₁ x₂ y₁) (hC.abs_sub_le_right x₂ y₁ y₂)

/-- Every unit copula is jointly continuous on $[0, 1]^2$. -/
theorem IsUnitCopula.continuous (hC : IsUnitCopula C) :
    Continuous (fun p : I × I ↦ C p.1 p.2) :=
  Metric.continuous_iff.mpr fun p ε hε ↦ ⟨ε / 2, half_pos hε, fun q hq ↦ by
    have h1 : |(q.1 : ℝ) - p.1| < ε / 2 := (le_max_left _ _).trans_lt hq
    have h2 : |(q.2 : ℝ) - p.2| < ε / 2 := (le_max_right _ _).trans_lt hq
    have hdist : dist (C q.1 q.2) (C p.1 p.2) = |(C q.1 q.2 : ℝ) - C p.1 p.2| := rfl
    linarith [hdist, hC.abs_sub_le_add_abs q.1 q.2 p.1 p.2]⟩

/-- The Gödel (minimum) t-norm $T_{\mathrm{G}}(x, y) = \min(x, y)$ is a unit copula. -/
theorem isUnitCopula_godel : IsUnitCopula TNorm.godel := by
  refine ⟨TNorm.godel.isSemiCopula, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  simp only [TNorm.coe_godel]
  have hx' : (x₁ : ℝ) ≤ x₂ := hx
  have hy' : (y₁ : ℝ) ≤ y₂ := hy
  rcases le_total (x₂ : ℝ) (y₁ : ℝ) with h1 | h1
  · rw [min_eq_left (hx'.trans (h1.trans hy')), min_eq_left h1,
      min_eq_left (hx'.trans h1), min_eq_left (h1.trans hy')]
  · rcases le_total (y₂ : ℝ) (x₁ : ℝ) with h2 | h2
    · rw [min_eq_right h2, min_eq_right (hy'.trans (h2.trans hx')),
        min_eq_right (hy'.trans h2), min_eq_right (h2.trans hx')]; linarith
    · rw [min_eq_left h2, min_eq_right h1, min_def (x₁ : ℝ) (y₁ : ℝ),
        min_def (x₂ : ℝ) (y₂ : ℝ)]
      split_ifs <;> linarith

/-- The product (independence) t-norm $T_{\mathrm{P}}(x, y) = x y$ is a unit copula. -/
theorem isUnitCopula_product : IsUnitCopula TNorm.product := by
  refine ⟨TNorm.product.isSemiCopula, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  simp only [TNorm.coe_product]
  have hx' : 0 ≤ (x₂ : ℝ) - x₁ := sub_nonneg.mpr hx
  have hy' : 0 ≤ (y₂ : ℝ) - y₁ := sub_nonneg.mpr hy
  nlinarith

/-- The Łukasiewicz t-norm $T_{\mathrm{L}}(x, y) = \max(0, x + y - 1)$ is a unit copula. -/
theorem isUnitCopula_lukasiewicz : IsUnitCopula TNorm.lukasiewicz := by
  refine ⟨TNorm.lukasiewicz.isSemiCopula, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  simp only [TNorm.coe_lukasiewicz]
  have hx' : (x₁ : ℝ) ≤ x₂ := hx
  have hy' : (y₁ : ℝ) ≤ y₂ := hy
  rcases le_total ((x₂ : ℝ) + y₂ - 1) 0 with h22 | h22
  · rw [max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left h22]
  · rcases le_total 0 ((x₁ : ℝ) + y₁ - 1) with h11 | h11
    · rw [max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_right h11, max_eq_right h22]; linarith
    · rw [max_eq_left h11, max_eq_right h22, max_def 0 ((x₁ : ℝ) + y₂ - 1),
        max_def 0 ((x₂ : ℝ) + y₁ - 1)]
      split_ifs <;> linarith

/-- The drastic t-norm $T_{\mathrm{D}}$ is not two-increasing on $[0, 1]^2$. -/
theorem not_isTwoIncreasing_drastic : ¬ IsTwoIncreasing TNorm.drastic := by
  intro h
  have hle : threeQuartersUnitInterval ≤ 1 := le_one _
  have hrect := h hle hle
  have hmax : max threeQuartersUnitInterval threeQuartersUnitInterval ≠ 1 := by
    rw [max_self]; intro h1
    have hv := congrArg Subtype.val h1
    rw [coe_threeQuartersUnitInterval, Set.Icc.coe_one] at hv
    norm_num at hv
  rw [TNorm.drastic.one_right, TNorm.drastic.one_left, TNorm.drastic.one_left,
    TNorm.drastic_eq_zero_of_max_ne_one hmax] at hrect
  simp only [coe_threeQuartersUnitInterval, Set.Icc.coe_zero, Set.Icc.coe_one] at hrect
  norm_num at hrect

/-- The drastic t-norm $T_{\mathrm{D}}$ is not a unit copula. -/
theorem not_isUnitCopula_drastic : ¬ IsUnitCopula TNorm.drastic :=
  fun h ↦ not_isTwoIncreasing_drastic h.isTwoIncreasing

/-- Non-vacuity witness: there exists a conjunctive binary aggregation on $[0, 1]$. -/
lemma exists_isConjunctiveAggregation : ∃ A, IsConjunctiveAggregation A :=
  ⟨TNorm.godel, TNorm.godel.isConjunctiveAggregation⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not a conjunctive
aggregation. -/
lemma exists_not_isConjunctiveAggregation : ∃ A, ¬ IsConjunctiveAggregation A :=
  ⟨SNorm.godel, fun h ↦ zero_ne_one ((SNorm.godel.one_right 0).symm.trans
    (isLeftAnnihilator_iff.mp (isAnnihilator_iff.mp h.isConjunctor.2).1 1)).symm⟩

/-- Non-vacuity witness: there exists a disjunctive binary aggregation on $[0, 1]$. -/
lemma exists_isDisjunctiveAggregation : ∃ A, IsDisjunctiveAggregation A :=
  ⟨SNorm.godel, SNorm.godel.isDisjunctiveAggregation⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not a disjunctive
aggregation. -/
lemma exists_not_isDisjunctiveAggregation : ∃ A, ¬ IsDisjunctiveAggregation A :=
  ⟨TNorm.godel, fun h ↦ zero_ne_one ((TNorm.godel.zero_right 1).symm.trans
    (isLeftAnnihilator_iff.mp (isAnnihilator_iff.mp h.isDisjunctor.2).1 0))⟩

/-- Non-vacuity witness: there exists an averaging binary aggregation on $[0, 1]$. -/
lemma exists_isAveragingAggregation : ∃ A, IsAveragingAggregation A :=
  ⟨TNorm.godel, isAveragingAggregation_iff_idempotent.mpr
    ⟨TNorm.godel.isSemiCopula.1, fun x ↦ min_self x⟩⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not an averaging
aggregation. -/
lemma exists_not_isAveragingAggregation : ∃ A, ¬ IsAveragingAggregation A :=
  ⟨TNorm.product, fun h ↦ by
    have hhalf := congrArg Subtype.val ((isAveragingAggregation_iff_idempotent.mp h).2
      halfUnitInterval)
    rw [TNorm.coe_product, coe_halfUnitInterval] at hhalf
    norm_num at hhalf⟩

/-- Non-vacuity witness: there exists a semi-copula on $[0, 1]$. -/
lemma exists_isSemiCopula : ∃ A, IsSemiCopula A := ⟨TNorm.godel, TNorm.godel.isSemiCopula⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not a
semi-copula. -/
lemma exists_not_isSemiCopula : ∃ A, ¬ IsSemiCopula A :=
  ⟨SNorm.godel, fun h ↦ zero_ne_one ((SNorm.godel.one_right 0).symm.trans
    (isLeftAnnihilator_iff.mp (isAnnihilator_iff.mp
      h.isConjunctiveAggregation.isConjunctor.2).1 1)).symm⟩

/-- Non-vacuity witness: there exists a dual semi-copula on $[0, 1]$. -/
lemma exists_isDualSemiCopula : ∃ A, IsDualSemiCopula A :=
  ⟨SNorm.godel, SNorm.godel.isDualSemiCopula⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not a dual
semi-copula. -/
lemma exists_not_isDualSemiCopula : ∃ A, ¬ IsDualSemiCopula A :=
  ⟨TNorm.godel, fun h ↦ zero_ne_one ((TNorm.godel.zero_right 1).symm.trans
    (isLeftAnnihilator_iff.mp (isAnnihilator_iff.mp
      h.isDisjunctiveAggregation.isDisjunctor.2).1 0))⟩

/-- Non-vacuity witness: there exists a conjunctor on $[0, 1]$. -/
lemma exists_isConjunctor : ∃ A, IsConjunctor A :=
  ⟨TNorm.godel, TNorm.godel.isConjunctiveAggregation.isConjunctor⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not a conjunctor. -/
lemma exists_not_isConjunctor : ∃ A, ¬ IsConjunctor A :=
  ⟨SNorm.godel, fun h ↦ zero_ne_one ((SNorm.godel.one_right 0).symm.trans
    (isLeftAnnihilator_iff.mp (isAnnihilator_iff.mp h.2).1 1)).symm⟩

/-- Non-vacuity witness: there exists a disjunctor on $[0, 1]$. -/
lemma exists_isDisjunctor : ∃ A, IsDisjunctor A :=
  ⟨SNorm.godel, SNorm.godel.isDisjunctiveAggregation.isDisjunctor⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not a disjunctor. -/
lemma exists_not_isDisjunctor : ∃ A, ¬ IsDisjunctor A :=
  ⟨TNorm.godel, fun h ↦ zero_ne_one ((TNorm.godel.zero_right 1).symm.trans
    (isLeftAnnihilator_iff.mp (isAnnihilator_iff.mp h.2).1 0))⟩

/-- Non-vacuity witness: there exists a two-increasing binary operation on $[0, 1]$. -/
lemma exists_isTwoIncreasing : ∃ A, IsTwoIncreasing A :=
  ⟨TNorm.product, isUnitCopula_product.isTwoIncreasing⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not
two-increasing. -/
lemma exists_not_isTwoIncreasing : ∃ A, ¬ IsTwoIncreasing A :=
  ⟨TNorm.drastic, not_isTwoIncreasing_drastic⟩

/-- Non-vacuity witness: there exists a two-dimensional unit copula on $[0, 1]$. -/
lemma exists_isUnitCopula : ∃ C, IsUnitCopula C := ⟨TNorm.product, isUnitCopula_product⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not a unit
copula. -/
lemma exists_not_isUnitCopula : ∃ C, ¬ IsUnitCopula C := ⟨TNorm.drastic, not_isUnitCopula_drastic⟩

end StructuralClassesAndUnitCopulas
