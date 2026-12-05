module

public import PaperLib.Algebra.Order.OrderedGroup
public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Order.Lattice.InvolutiveResiduatedLattice.Basic
public import Mathlib.Order.Cover
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Bunches of Layer Groups and Reconstructed Involutive Residuated Chains

This module formalizes bunches of layer groups (`ResiduatedLattice.LayerGroupBunch`) and the
reconstruction $\mathbf{X}_{\mathcal{G}}$ (`ResiduatedLattice.ReconstructedChain`) of totally
ordered commutative involutive residuated lattices (involutive $\mathrm{FL}_e$-chains) under
standard Lean axioms:

1. **Upper and lower cover neighbors in posets, chains, and ordered abelian groups**:
   - `Order.upperNeighbor` and `Order.lowerNeighbor` via unique covers (`∃! y, x ⋖ y` and
     `∃! y, y ⋖ x`), poset sharpness (`Order.upperNeighbor_eq_self_of_covBy_ne`,
     `Order.lowerNeighbor_eq_self_of_covBy_ne`), chain cover characterizations, and
     `Order.IsDiscretelyOrdered`.
   - Translation and inversion identities in linearly ordered abelian groups:
     `Order.inv_lowerNeighbor`, `Order.inv_upperNeighbor`, `Order.mul_lowerNeighbor_one`,
     `Order.upperNeighbor_mul_lowerNeighbor_one`, and `Order.lowerNeighbor_mul_upperNeighbor_one`.
2. **Directed families of ordered abelian groups and bunches of layer groups**:
   - `ResiduatedLattice.DirectedGroupFamily` and `ResiduatedLattice.DirectedGroupFamilyHom` over a
     linearly ordered skeleton.
   - `ResiduatedLattice.LayerGroupBunch` partitioning the skeleton into $\kappa_o$, $\kappa_J$, and
     $\kappa_I$ layers with subgroups $H_s \le G_s$ ($s \in \kappa_I$) satisfying
     $\mathrm{(G1)}$–$\mathrm{(G3b)}$.
3. **Layer fibers and reconstructed involutive residuated chain $\mathbf{X}_{\mathcal{G}}$**:
   - `ResiduatedLattice.BunchFiber`, projections `gamma` and `isGrp`, lexicographic linear order,
     fiber multiplication `BunchFiber.mul`, and fiber involution `BunchFiber.rneg`.
   - `ResiduatedLattice.ReconstructedChain`, projection `rho`, linear order, commutative monoid
     structure, residual complement `rneg` (`rneg_three_branches`), falsum, residual implication
     `himp`, residuation `mul_le_iff_le_himp`, `FullyDistribInvolutiveResiduatedLattice` instance,
     and odd/even bottom-layer trichotomy `odd_or_even`.
4. **Concrete nontrivial witnesses**:
   - `ResiduatedLattice.intEvenBunch` (even chain) and `ResiduatedLattice.sugiharaThreeBunch`
     (odd chain).

## Main declarations

- `Order.upperNeighbor`, `Order.lowerNeighbor`, `Order.upperNeighbor_def`,
  `Order.lowerNeighbor_def`, `Order.upperNeighbor_eq_self_of_covBy_ne`,
  `Order.lowerNeighbor_eq_self_of_covBy_ne`, `Order.IsDiscretelyOrdered`,
  `Order.instIsDiscretelyOrderedInt`, `Order.instIsDiscretelyOrderedMultiplicativeInt`,
  `Order.upperNeighbor_eq_of_covBy`, `Order.lowerNeighbor_eq_of_covBy`,
  `Order.inv_lowerNeighbor`, `Order.inv_upperNeighbor`, `Order.mul_lowerNeighbor_one`,
  `Order.upperNeighbor_mul_lowerNeighbor_one`, `Order.lowerNeighbor_mul_upperNeighbor_one`.
- `ResiduatedLattice.DirectedGroupFamily`, `ResiduatedLattice.DirectedGroupFamilyHom`,
  `ResiduatedLattice.LayerGroupBunch`, `ResiduatedLattice.LayerGroupBunch.memSubgroupDec`.
- `ResiduatedLattice.BunchFiber`, `ResiduatedLattice.BunchFiber.gamma`,
  `ResiduatedLattice.BunchFiber.isGrp`, `ResiduatedLattice.BunchFiber.inH`,
  `ResiduatedLattice.BunchFiber.dot_covBy_grp`, `ResiduatedLattice.BunchFiber.mul`,
  `ResiduatedLattice.BunchFiber.rneg`.
- `ResiduatedLattice.ReconstructedChain`, `ResiduatedLattice.ReconstructedChain.rho`,
  `ResiduatedLattice.ReconstructedChain.mul`, `ResiduatedLattice.ReconstructedChain.one`,
  `ResiduatedLattice.ReconstructedChain.rneg`, `ResiduatedLattice.ReconstructedChain.falsum`,
  `ResiduatedLattice.ReconstructedChain.himp`,
  `ResiduatedLattice.ReconstructedChain.mul_le_iff_le_himp`,
  `ResiduatedLattice.ReconstructedChain.odd_or_even`.
- `ResiduatedLattice.intEvenBunch`, `ResiduatedLattice.sugiharaThreeBunch`.
-/

public section

namespace PaperLib

universe u v u₁ v₁ u₂ v₂

/-! ### Section 1: Upper and Lower Neighbors and Discrete Ordered Algebras -/

namespace Order

section Neighbors

/-- Upper cover neighbor of `x` in a partial order: the unique upper cover of `x` if a unique upper
cover exists, and `x` otherwise. -/
@[expose] noncomputable def upperNeighbor {α : Type*} [PartialOrder α] (x : α) : α :=
  @dite _ (∃! y, x ⋖ y) (Classical.propDecidable _) (fun h ↦ h.choose) fun _ ↦ x

/-- Lower cover neighbor of `x` in a partial order: the unique lower cover of `x` if a unique lower
cover exists, and `x` otherwise. -/
@[expose] noncomputable def lowerNeighbor {α : Type*} [PartialOrder α] (x : α) : α :=
  @dite _ (∃! y, y ⋖ x) (Classical.propDecidable _) (fun h ↦ h.choose) fun _ ↦ x

/-- Definitional unfolding of `Order.upperNeighbor`. -/
lemma upperNeighbor_def {α : Type*} [PartialOrder α] (x : α) :
    upperNeighbor x =
      @dite _ (∃! y, x ⋖ y) (Classical.propDecidable _) (fun h ↦ h.choose) fun _ ↦ x := rfl

/-- Definitional unfolding of `Order.lowerNeighbor`. -/
lemma lowerNeighbor_def {α : Type*} [PartialOrder α] (x : α) :
    lowerNeighbor x =
      @dite _ (∃! y, y ⋖ x) (Classical.propDecidable _) (fun h ↦ h.choose) fun _ ↦ x := rfl

/-- In a partial order, if `x` has two distinct upper covers `y₁ ≠ y₂`, `upperNeighbor x = x`. -/
theorem upperNeighbor_eq_self_of_covBy_ne {α : Type*} [PartialOrder α] {x y₁ y₂ : α}
    (h₁ : x ⋖ y₁) (h₂ : x ⋖ y₂) (hne : y₁ ≠ y₂) : upperNeighbor x = x := by
  have hnu : ¬ ∃! y, x ⋖ y := fun ⟨_, _, hy⟩ ↦ hne ((hy y₁ h₁).trans (hy y₂ h₂).symm)
  rw [upperNeighbor_def, dite_eq_right hnu]

/-- In a partial order, if `x` has two distinct lower covers `y₁ ≠ y₂`, `lowerNeighbor x = x`. -/
theorem lowerNeighbor_eq_self_of_covBy_ne {α : Type*} [PartialOrder α] {x y₁ y₂ : α}
    (h₁ : y₁ ⋖ x) (h₂ : y₂ ⋖ x) (hne : y₁ ≠ y₂) : lowerNeighbor x = x := by
  have hnu : ¬ ∃! y, y ⋖ x := fun ⟨_, _, hy⟩ ↦ hne ((hy y₁ h₁).trans (hy y₂ h₂).symm)
  rw [lowerNeighbor_def, dite_eq_right hnu]

section LinearOrderNeighbors

variable {α : Type*} [LinearOrder α]

private lemma existsUnique_covBy_right_iff {x : α} : (∃! y, x ⋖ y) ↔ ∃ y, x ⋖ y :=
  ⟨fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy, fun _ hz ↦ hz.unique_right hy⟩⟩

private lemma existsUnique_covBy_left_iff {x : α} : (∃! y, y ⋖ x) ↔ ∃ y, y ⋖ x :=
  ⟨fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy, fun _ hz ↦ hz.unique_left hy⟩⟩

/-- In a linear order, if `x ⋖ y`, then `upperNeighbor x = y`. -/
theorem upperNeighbor_eq_of_covBy {x y : α} (h : x ⋖ y) : upperNeighbor x = y := by
  have hu : ∃! z, x ⋖ z := existsUnique_covBy_right_iff.mpr ⟨y, h⟩
  rw [upperNeighbor_def, dite_eq_left hu]; exact hu.choose_spec.1.unique_right h

/-- In a linear order, if `y ⋖ x`, then `lowerNeighbor x = y`. -/
theorem lowerNeighbor_eq_of_covBy {x y : α} (h : y ⋖ x) : lowerNeighbor x = y := by
  have hu : ∃! z, z ⋖ x := existsUnique_covBy_left_iff.mpr ⟨y, h⟩
  rw [lowerNeighbor_def, dite_eq_left hu]; exact hu.choose_spec.1.unique_left h

/-- In a linear order, if `x` has an upper cover, then `x ⋖ upperNeighbor x`. -/
theorem covBy_upperNeighbor_of_exists {x : α} (h : ∃ y, x ⋖ y) : x ⋖ upperNeighbor x := by
  obtain ⟨y, hy⟩ := h; rwa [upperNeighbor_eq_of_covBy hy]

/-- In a linear order, if `x` has a lower cover, then `lowerNeighbor x ⋖ x`. -/
theorem lowerNeighbor_covBy_of_exists {x : α} (h : ∃ y, y ⋖ x) : lowerNeighbor x ⋖ x := by
  obtain ⟨y, hy⟩ := h; rwa [lowerNeighbor_eq_of_covBy hy]

/-- In a linear order, if `x ⋖ y`, then `lowerNeighbor (upperNeighbor x) = x`. -/
theorem lowerNeighbor_upperNeighbor_of_covBy {x y : α} (h : x ⋖ y) :
    lowerNeighbor (upperNeighbor x) = x := by
  rw [upperNeighbor_eq_of_covBy h, lowerNeighbor_eq_of_covBy h]

/-- In a linear order, if `y ⋖ x`, then `upperNeighbor (lowerNeighbor x) = x`. -/
theorem upperNeighbor_lowerNeighbor_of_covBy {x y : α} (h : y ⋖ x) :
    upperNeighbor (lowerNeighbor x) = x := by
  rw [lowerNeighbor_eq_of_covBy h, upperNeighbor_eq_of_covBy h]

private lemma upperNeighbor_eq_self {x : α} (h : ¬ ∃ y, x ⋖ y) : upperNeighbor x = x := by
  rw [upperNeighbor_def, dite_eq_right (mt existsUnique_covBy_right_iff.mp h)]

private lemma lowerNeighbor_eq_self {x : α} (h : ¬ ∃ y, y ⋖ x) : lowerNeighbor x = x := by
  rw [lowerNeighbor_def, dite_eq_right (mt existsUnique_covBy_left_iff.mp h)]

end LinearOrderNeighbors

/-- A partial order is **discretely ordered** if every element strictly dominates its lower
neighbor and is strictly dominated by its upper neighbor. -/
class IsDiscretelyOrdered (α : Type*) [PartialOrder α] : Prop where
  /-- Every element sits strictly between its lower and upper cover neighbors. -/
  discrete : ∀ x : α, lowerNeighbor x < x ∧ x < upperNeighbor x

@[grind =] lemma isDiscretelyOrdered_iff (α : Type*) [PartialOrder α] :
    IsDiscretelyOrdered α ↔ ∀ x : α, lowerNeighbor x < x ∧ x < upperNeighbor x :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

section DiscreteLinearOrder

variable {α : Type*} [LinearOrder α] [IsDiscretelyOrdered α]

lemma exists_covBy_left (x : α) : ∃ y, y ⋖ x := by
  by_contra h; have hlt := (IsDiscretelyOrdered.discrete x).1
  rw [lowerNeighbor_eq_self h] at hlt; exact lt_irrefl x hlt

lemma exists_covBy_right (x : α) : ∃ y, x ⋖ y := by
  by_contra h; have hlt := (IsDiscretelyOrdered.discrete x).2
  rw [upperNeighbor_eq_self h] at hlt; exact lt_irrefl x hlt

lemma lowerNeighbor_covBy (x : α) : lowerNeighbor x ⋖ x :=
  lowerNeighbor_covBy_of_exists (exists_covBy_left x)

lemma covBy_upperNeighbor (x : α) : x ⋖ upperNeighbor x :=
  covBy_upperNeighbor_of_exists (exists_covBy_right x)

@[simp, grind =] lemma lowerNeighbor_upperNeighbor (x : α) :
    lowerNeighbor (upperNeighbor x) = x :=
  lowerNeighbor_upperNeighbor_of_covBy (covBy_upperNeighbor x)

@[simp, grind =] lemma upperNeighbor_lowerNeighbor (x : α) :
    upperNeighbor (lowerNeighbor x) = x :=
  upperNeighbor_lowerNeighbor_of_covBy (lowerNeighbor_covBy x)

lemma lt_iff_upperNeighbor_le {x y : α} : x < y ↔ upperNeighbor x ≤ y :=
  (covBy_upperNeighbor x).le_iff_lt_right.symm

lemma lt_iff_le_lowerNeighbor {x y : α} : x < y ↔ x ≤ lowerNeighbor y :=
  (lowerNeighbor_covBy y).lt_iff_le_left

lemma lowerNeighbor_lt_iff_le {x y : α} : lowerNeighbor x < y ↔ x ≤ y := by
  rw [lt_iff_upperNeighbor_le, upperNeighbor_lowerNeighbor]

lemma lt_upperNeighbor_iff_le {x y : α} : x < upperNeighbor y ↔ x ≤ y := by
  rw [lt_iff_le_lowerNeighbor, lowerNeighbor_upperNeighbor]

@[simp] lemma lowerNeighbor_lt_lowerNeighbor_iff {x y : α} :
    lowerNeighbor x < lowerNeighbor y ↔ x < y := by
  rw [lowerNeighbor_lt_iff_le, ← lt_iff_le_lowerNeighbor]

@[simp] lemma upperNeighbor_lt_upperNeighbor_iff {x y : α} :
    upperNeighbor x < upperNeighbor y ↔ x < y := by
  rw [lt_upperNeighbor_iff_le, ← lt_iff_upperNeighbor_le]

end DiscreteLinearOrder

section OrderedGroupNeighbors

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]

lemma mul_covBy_mul_left (x a b : G) : x * a ⋖ x * b ↔ a ⋖ b := by
  refine ⟨fun h ↦ ⟨(mul_lt_mul_iff_left x).mp h.1, fun c hac hcb ↦
      h.2 ((mul_lt_mul_iff_left x).mpr hac) ((mul_lt_mul_iff_left x).mpr hcb)⟩,
    fun h ↦ ⟨(mul_lt_mul_iff_left x).mpr h.1, fun c hac hcb ↦ ?_⟩⟩
  exact h.2 (show a < x⁻¹ * c by simpa using (mul_lt_mul_iff_left x⁻¹).mpr hac)
    (show x⁻¹ * c < b by simpa using (mul_lt_mul_iff_left x⁻¹).mpr hcb)

lemma inv_covBy_inv (a b : G) : a⁻¹ ⋖ b⁻¹ ↔ b ⋖ a := by
  refine ⟨fun h ↦ ⟨inv_lt_inv_iff.mp h.1, fun c hbc hca ↦
      h.2 (inv_lt_inv_iff.mpr hca) (inv_lt_inv_iff.mpr hbc)⟩,
    fun h ↦ ⟨inv_lt_inv_iff.mpr h.1, fun c hac hcb ↦ ?_⟩⟩
  exact h.2 (inv_lt_inv_iff.mp (show (c⁻¹)⁻¹ < b⁻¹ by simpa using hcb))
    (inv_lt_inv_iff.mp (show a⁻¹ < (c⁻¹)⁻¹ by simpa using hac))

/-- In any linearly ordered abelian group, `(lowerNeighbor x)⁻¹ = upperNeighbor (x⁻¹)`. -/
@[simp, grind =] theorem inv_lowerNeighbor (x : G) :
    (lowerNeighbor x)⁻¹ = upperNeighbor (x⁻¹) := by
  by_cases h : ∃ y : G, y ⋖ x
  · obtain ⟨y, hy⟩ := h
    rw [lowerNeighbor_eq_of_covBy hy, upperNeighbor_eq_of_covBy ((inv_covBy_inv x y).mpr hy)]
  · have h' : ¬ ∃ z : G, x⁻¹ ⋖ z := fun ⟨z, hz⟩ ↦
      h ⟨z⁻¹, (inv_covBy_inv x z⁻¹).mp (by simpa using hz)⟩
    rw [lowerNeighbor_eq_self h, upperNeighbor_eq_self h']

/-- In any linearly ordered abelian group, `(upperNeighbor x)⁻¹ = lowerNeighbor (x⁻¹)`. -/
@[simp, grind =] theorem inv_upperNeighbor (x : G) :
    (upperNeighbor x)⁻¹ = lowerNeighbor (x⁻¹) := by
  have h := congrArg Inv.inv (inv_lowerNeighbor (x⁻¹)); rw [inv_inv, inv_inv] at h; exact h.symm

/-- Combined inversion duality for `lowerNeighbor` and `upperNeighbor`. -/
theorem inv_lowerNeighbor_covBy_upperNeighbor_inv (x : G) :
    (lowerNeighbor x)⁻¹ = upperNeighbor (x⁻¹) ∧ (upperNeighbor x)⁻¹ = lowerNeighbor (x⁻¹) :=
  ⟨inv_lowerNeighbor x, inv_upperNeighbor x⟩

/-- Left translation of `lowerNeighbor 1` yields `lowerNeighbor x` when `1` has a lower cover. -/
theorem mul_lowerNeighbor_one {x : G} (h : ∃ y : G, y ⋖ 1) :
    x * lowerNeighbor 1 = lowerNeighbor x := by
  have hcov : lowerNeighbor (1 : G) ⋖ 1 := lowerNeighbor_covBy_of_exists h
  exact (lowerNeighbor_eq_of_covBy (by
    simpa using (mul_covBy_mul_left x (lowerNeighbor (1 : G)) 1).mpr hcov)).symm

/-- Left translation of `upperNeighbor 1` yields `upperNeighbor x` when `1` has an upper cover. -/
theorem mul_upperNeighbor_one {x : G} (h : ∃ y : G, 1 ⋖ y) :
    x * upperNeighbor 1 = upperNeighbor x := by
  have hcov : (1 : G) ⋖ upperNeighbor 1 := covBy_upperNeighbor_of_exists h
  exact (upperNeighbor_eq_of_covBy (by
    simpa using (mul_covBy_mul_left x 1 (upperNeighbor (1 : G))).mpr hcov)).symm

/-- Cancellation `upperNeighbor x * lowerNeighbor 1 = x` whenever `1` has a lower cover. -/
theorem upperNeighbor_mul_lowerNeighbor_one {x : G} (h : ∃ y : G, y ⋖ 1) :
    upperNeighbor x * lowerNeighbor 1 = x := by
  obtain ⟨y, hy⟩ := h
  rw [← mul_upperNeighbor_one ⟨y⁻¹, by simpa using (inv_covBy_inv 1 y).mpr hy⟩]
  have hinv : upperNeighbor (1 : G) = (lowerNeighbor (1 : G))⁻¹ := by
    have hi := (inv_lowerNeighbor (1 : G)).symm; rwa [inv_one] at hi
  rw [mul_assoc, hinv, inv_mul_cancel, mul_one]

/-- Cancellation `lowerNeighbor x * upperNeighbor 1 = x` whenever `1` has a lower cover. -/
theorem lowerNeighbor_mul_upperNeighbor_one {x : G} (h : ∃ y : G, y ⋖ 1) :
    lowerNeighbor x * upperNeighbor 1 = x := by
  rw [← mul_lowerNeighbor_one h]
  have hinv : upperNeighbor (1 : G) = (lowerNeighbor (1 : G))⁻¹ := by
    have hi := (inv_lowerNeighbor (1 : G)).symm; rwa [inv_one] at hi
  rw [mul_assoc, hinv, mul_inv_cancel, mul_one]

/-- Any linearly ordered abelian group in which `1` has a lower cover is discretely ordered. -/
theorem isDiscretelyOrdered_of_exists_covBy_one (h : ∃ y : G, y ⋖ 1) :
    IsDiscretelyOrdered G := by
  obtain ⟨y, hy⟩ := h
  have hy1 : (1 : G) ⋖ y⁻¹ := by simpa using (inv_covBy_inv 1 y).mpr hy
  exact ⟨fun x ↦ ⟨(lowerNeighbor_covBy_of_exists
    ⟨x * y, by simpa using (mul_covBy_mul_left x y 1).mpr hy⟩).lt,
    (covBy_upperNeighbor_of_exists
    ⟨x * y⁻¹, by simpa using (mul_covBy_mul_left x 1 y⁻¹).mpr hy1⟩).lt⟩⟩

lemma mul_lowerNeighbor_one_discrete [IsDiscretelyOrdered G] (x : G) :
    x * lowerNeighbor 1 = lowerNeighbor x := mul_lowerNeighbor_one (exists_covBy_left (1 : G))

@[simp] lemma upperNeighbor_mul_lowerNeighbor_one_discrete [IsDiscretelyOrdered G] (x : G) :
    upperNeighbor x * lowerNeighbor 1 = x :=
  upperNeighbor_mul_lowerNeighbor_one (exists_covBy_left (1 : G))

@[simp] lemma lowerNeighbor_mul_upperNeighbor_one_discrete [IsDiscretelyOrdered G] (x : G) :
    lowerNeighbor x * upperNeighbor 1 = x :=
  lowerNeighbor_mul_upperNeighbor_one (exists_covBy_left (1 : G))

end OrderedGroupNeighbors

private lemma int_covBy_sub (n : ℤ) : n - 1 ⋖ n := ⟨by omega, fun _ h1 h2 ↦ by omega⟩

private lemma int_covBy_add (n : ℤ) : n ⋖ n + 1 := ⟨by omega, fun _ h1 h2 ↦ by omega⟩

/-- The integers with their standard linear order are discretely ordered. -/
instance instIsDiscretelyOrderedInt : IsDiscretelyOrdered ℤ where
  discrete n := by
    rw [lowerNeighbor_eq_of_covBy (int_covBy_sub n), upperNeighbor_eq_of_covBy (int_covBy_add n)]
    omega

/-- `Multiplicative ℤ` is discretely ordered (`lowerNeighbor x < x < upperNeighbor x`). -/
instance instIsDiscretelyOrderedMultiplicativeInt : IsDiscretelyOrdered (Multiplicative ℤ) := by
  refine ⟨fun x ↦ ?_⟩; obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective x
  have hc : ∀ a b : ℤ, a ⋖ b → Multiplicative.ofAdd a ⋖ Multiplicative.ofAdd b := fun a b h ↦ by
    refine ⟨Multiplicative.ofAdd_lt.mpr h.1, fun c hac hcb ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective c
    exact h.2 (Multiplicative.ofAdd_lt.mp hac) (Multiplicative.ofAdd_lt.mp hcb)
  have h1 := hc (n - 1) n (int_covBy_sub n)
  have h2 := hc n (n + 1) (int_covBy_add n)
  rw [lowerNeighbor_eq_of_covBy h1, upperNeighbor_eq_of_covBy h2]
  exact ⟨Multiplicative.ofAdd_lt.mpr (by omega), Multiplicative.ofAdd_lt.mpr (by omega)⟩

end Neighbors

end Order

/-! ### Section 2: Directed Families of Ordered Groups and Bunches of Layer Groups -/

namespace ResiduatedLattice

open _root_.PaperLib.Order

/-- A directed family of linearly ordered abelian groups indexed by a linearly ordered skeleton,
equipped with functorial order-preserving group homomorphisms `transition u v huv`. -/
structure DirectedGroupFamily : Type (max (u + 1) (v + 1)) where
  /-- The linearly ordered skeleton indexing the layers. -/
  Skeleton : Type u
  /-- Linear order on the skeleton. -/
  [skeletonOrder : LinearOrder Skeleton]
  /-- Family of ordered abelian groups indexed by the skeleton. -/
  Group : Skeleton → Type v
  /-- Commutative group structure on each layer group. -/
  [groupComm : ∀ s, CommGroup (Group s)]
  /-- Linear order on each layer group. -/
  [groupOrder : ∀ s, LinearOrder (Group s)]
  /-- Compatibility of group multiplication with order on each layer group. -/
  [groupOrderedMonoid : ∀ s, IsOrderedMonoid (Group s)]
  /-- Order-preserving group homomorphisms between layers for `s ≤ t`. -/
  transition : ∀ s t : Skeleton, s ≤ t → Group s →*o Group t
  /-- Identity transition map on each layer. -/
  transition_self : ∀ s, transition s s le_rfl = OrderMonoidHom.id (Group s)
  /-- Composition law for transition maps across `r ≤ s ≤ t`. -/
  transition_comp : ∀ r s t (hrs : r ≤ s) (hst : s ≤ t),
    transition r t (hrs.trans hst) = (transition s t hst).comp (transition r s hrs)

attribute [instance] DirectedGroupFamily.skeletonOrder DirectedGroupFamily.groupComm
  DirectedGroupFamily.groupOrder DirectedGroupFamily.groupOrderedMonoid

namespace DirectedGroupFamily

@[simp, grind =] lemma transition_self_apply (F : DirectedGroupFamily.{u, v}) (s : F.Skeleton)
    (h : s ≤ s) (x : F.Group s) : F.transition s s h x = x := by
  have heq : h = le_rfl := Subsingleton.elim h le_rfl; subst heq; rw [F.transition_self s]; rfl

lemma transition_comp_apply (F : DirectedGroupFamily.{u, v}) {r s t : F.Skeleton}
    (hrs : r ≤ s) (hst : s ≤ t) (x : F.Group r) :
    F.transition r t (hrs.trans hst) x = F.transition s t hst (F.transition r s hrs x) := by
  rw [F.transition_comp r s t hrs hst]; rfl

@[simp, grind =] lemma transition_transition (F : DirectedGroupFamily.{u, v}) {r s t : F.Skeleton}
    (hrs : r ≤ s) (hst : s ≤ t) (x : F.Group r) :
    F.transition s t hst (F.transition r s hrs x) = F.transition r t (hrs.trans hst) x :=
  (F.transition_comp_apply hrs hst x).symm

lemma transition_of_eq (F : DirectedGroupFamily.{u, v}) {s t : F.Skeleton}
    (hst : s = t) (h : s ≤ t) (x : F.Group s) :
    F.transition s t h x = cast (congrArg F.Group hst) x := by
  subst hst; exact F.transition_self_apply s h x

end DirectedGroupFamily

/-- A morphism of directed families of ordered abelian groups consists of an order embedding of
skeletons and a natural family of order-preserving group homomorphisms on fibers. -/
structure DirectedGroupFamilyHom
    (A : DirectedGroupFamily.{u₁, v₁}) (B : DirectedGroupFamily.{u₂, v₂}) where
  /-- Order embedding of skeletons. -/
  skeletonEmb : A.Skeleton ↪o B.Skeleton
  /-- Fiberwise order-preserving group homomorphisms. -/
  groupHom : ∀ s : A.Skeleton, A.Group s →*o B.Group (skeletonEmb s)
  /-- Compatibility with transition maps. -/
  comm_transition : ∀ s t (hst : s ≤ t) (x : A.Group s),
    groupHom t (A.transition s t hst x) =
      B.transition (skeletonEmb s) (skeletonEmb t) (skeletonEmb.monotone hst) (groupHom s x)

namespace DirectedGroupFamilyHom

/-- Identity morphism on a `DirectedGroupFamily`. -/
@[expose] def id (A : DirectedGroupFamily.{u, v}) : DirectedGroupFamilyHom A A where
  skeletonEmb := RelEmbedding.refl (· ≤ ·)
  groupHom s := OrderMonoidHom.id (A.Group s)
  comm_transition _ _ _ _ := rfl

/-- Composition of morphisms of `DirectedGroupFamily`. -/
@[expose] def comp {A : DirectedGroupFamily.{u, v}} {B : DirectedGroupFamily.{u₁, v₁}}
    {C : DirectedGroupFamily.{u₂, v₂}}
    (g : DirectedGroupFamilyHom B C) (f : DirectedGroupFamilyHom A B) :
    DirectedGroupFamilyHom A C where
  skeletonEmb := f.skeletonEmb.trans g.skeletonEmb
  groupHom s := (g.groupHom (f.skeletonEmb s)).comp (f.groupHom s)
  comm_transition s t hst x := by
    change g.groupHom (f.skeletonEmb t) (f.groupHom t (A.transition s t hst x)) =
      C.transition (g.skeletonEmb (f.skeletonEmb s)) (g.skeletonEmb (f.skeletonEmb t))
        (g.skeletonEmb.monotone (f.skeletonEmb.monotone hst))
        (g.groupHom (f.skeletonEmb s) (f.groupHom s x))
    rw [f.comm_transition s t hst x, g.comm_transition]

@[simp, grind =] lemma id_skeletonEmb (A : DirectedGroupFamily.{u, v}) :
    (id A).skeletonEmb = RelEmbedding.refl (· ≤ ·) := rfl

@[simp, grind =] lemma id_groupHom (A : DirectedGroupFamily.{u, v}) (s : A.Skeleton) :
    (id A).groupHom s = OrderMonoidHom.id (A.Group s) := rfl

end DirectedGroupFamilyHom

/-- A **bunch of layer groups** extends a `DirectedGroupFamily` with a bottom skeleton element `⊥`,
a three-way partition `kappaO`, `kappaJ`, `kappaI` of the skeleton, distinguished subgroups
`subgroup s hs` for `s ∈ κ_I`, and structural axioms `(G1)`–`(G3b)`. -/
structure LayerGroupBunch extends DirectedGroupFamily.{u, v} where
  /-- Least element `⊥` of the skeleton. -/
  [skeletonBot : OrderBot Skeleton]
  /-- Subset for the $\kappa_o$ (odd/idempotent-unit) layer. -/
  kappaO : Set Skeleton
  /-- Subset for the $\kappa_J$ (even/discrete-group) layers. -/
  kappaJ : Set Skeleton
  /-- Subset for the $\kappa_I$ (doubled-subgroup) layers. -/
  kappaI : Set Skeleton
  /-- The three layer classes partition the skeleton. -/
  partition_cover : ∀ s, s ∈ kappaO ∨ s ∈ kappaJ ∨ s ∈ kappaI
  /-- Disjointness of $\kappa_o$ and $\kappa_J$. -/
  disjoint_OJ : ∀ s, ¬ (s ∈ kappaO ∧ s ∈ kappaJ)
  /-- Disjointness of $\kappa_o$ and $\kappa_I$. -/
  disjoint_OI : ∀ s, ¬ (s ∈ kappaO ∧ s ∈ kappaI)
  /-- Disjointness of $\kappa_J$ and $\kappa_I$. -/
  disjoint_JI : ∀ s, ¬ (s ∈ kappaJ ∧ s ∈ kappaI)
  /-- Distinguished subgroup $H_s \le G_s$ for each $s \in \kappa_I$. -/
  subgroup : ∀ s, s ∈ kappaI → Subgroup (Group s)
  /-- Axiom `(G1)`: $\kappa_o \subseteq \{\bot\}$. -/
  kappaO_subset_bot : ∀ s, s ∈ kappaO → s = ⊥
  /-- Axiom `(G2)`: for `s < t` with `t ∈ κ_I`, `transition s t` lands inside `subgroup t ht`. -/
  transition_mem_subgroup : ∀ s t (hst : s < t) (ht : t ∈ kappaI) (x : Group s),
    transition s t hst.le x ∈ subgroup t ht
  /-- Axiom `(G3a)`: for `s ∈ κ_J`, `Group s` is discretely ordered. -/
  kappaJ_discrete : ∀ s, s ∈ kappaJ → IsDiscretelyOrdered (Group s)
  /-- Axiom `(G3b)`: for `s < t` with `s ∈ κ_J`, `transition s t (lowerNeighbor 1) = 1`. -/
  transition_lowerNeighbor_one : ∀ s t (hst : s < t), s ∈ kappaJ →
    transition s t hst.le (lowerNeighbor (1 : Group s)) = 1

attribute [instance] LayerGroupBunch.skeletonBot

namespace LayerGroupBunch

variable (G : LayerGroupBunch.{u, v})

/-- Predicate for the $\kappa_o$ (odd/idempotent-unit) layer. -/
@[expose] def isKappaO (s : G.Skeleton) : Prop := s ∈ G.kappaO

/-- Predicate for the $\kappa_J$ (even/discrete-group) layers. -/
@[expose] def isKappaJ (s : G.Skeleton) : Prop := s ∈ G.kappaJ

/-- Predicate for the $\kappa_I$ (doubled-subgroup) layers. -/
@[expose] def isKappaI (s : G.Skeleton) : Prop := s ∈ G.kappaI

lemma not_isKappaO_of_lt {s t : G.Skeleton} (hst : s < t) : ¬ G.isKappaO t :=
  fun ht ↦ hst.not_ge (G.kappaO_subset_bot t ht ▸ bot_le)

lemma isKappaJ_or_isKappaI_of_lt {s t : G.Skeleton} (hst : s < t) :
    G.isKappaJ t ∨ G.isKappaI t := by
  rcases G.partition_cover t with ht | ht | ht
  exacts [absurd ht (G.not_isKappaO_of_lt hst), Or.inl ht, Or.inr ht]

/-- Classical boolean decision procedure for membership in `G.subgroup s hs`. -/
noncomputable def memSubgroupDec (s : G.Skeleton) (hs : G.isKappaI s) (x : G.Group s) : Bool := by
  classical exact decide (x ∈ G.subgroup s hs)

@[simp, grind =] lemma memSubgroupDec_eq_true (s : G.Skeleton) (hs : G.isKappaI s)
    (x : G.Group s) : G.memSubgroupDec s hs x = true ↔ x ∈ G.subgroup s hs := by
  classical simp [memSubgroupDec]

@[simp, grind =] lemma memSubgroupDec_eq_false (s : G.Skeleton) (hs : G.isKappaI s)
    (x : G.Group s) : G.memSubgroupDec s hs x = false ↔ x ∉ G.subgroup s hs := by
  classical simp [memSubgroupDec]

lemma transition_lowerNeighbor {s t : G.Skeleton} (hst : s < t) (hs : G.isKappaJ s)
    (x : G.Group s) : G.transition s t hst.le (lowerNeighbor x) = G.transition s t hst.le x := by
  have := G.kappaJ_discrete s hs
  rw [← mul_lowerNeighbor_one_discrete x, map_mul, G.transition_lowerNeighbor_one s t hst hs,
    mul_one]

end LayerGroupBunch

/-! ### Section 3: Layer Fibers `BunchFiber` -/

/-- Elements of the fiber over `s : G.Skeleton` in the reconstruction $\mathbf{X}_{\mathcal{G}}$:
a group element `.grp x` for any `x : G.Group s`, or a doubled lower copy `.dot hs a` when
`hs : G.isKappaI s` and `a : G.subgroup s hs`. -/
inductive BunchFiber (G : LayerGroupBunch.{u, v}) (s : G.Skeleton) : Type v
  /-- Principal group copy in the fiber over `s`. -/
  | grp (x : G.Group s) : BunchFiber G s
  /-- Doubled lower copy immediately below `.grp a.1` when `s ∈ κ_I` and `a ∈ H_s`. -/
  | dot (hs : G.isKappaI s) (a : G.subgroup s hs) : BunchFiber G s

namespace BunchFiber

variable {G : LayerGroupBunch.{u, v}} {s : G.Skeleton}

/-- Underlying group element $\gamma(z) \in G_s$ of a fiber element `z : BunchFiber G s`. -/
@[expose] def gamma : BunchFiber G s → G.Group s | .grp x => x | .dot _ a => a.1

/-- Boolean tag distinguishing `.grp` (`true`) from `.dot` (`false`). -/
@[expose] def isGrp : BunchFiber G s → Bool | .grp _ => true | .dot _ _ => false

@[simp, grind =] lemma gamma_grp (x : G.Group s) : (grp x : BunchFiber G s).gamma = x := rfl

@[simp, grind =] lemma gamma_dot (hs : G.isKappaI s) (a : G.subgroup s hs) :
    (dot hs a : BunchFiber G s).gamma = a.1 := rfl

@[simp, grind =] lemma isGrp_grp (x : G.Group s) : (grp x : BunchFiber G s).isGrp = true := rfl

@[simp, grind =] lemma isGrp_dot (hs : G.isKappaI s) (a : G.subgroup s hs) :
    (dot hs a : BunchFiber G s).isGrp = false := rfl

/-- Boolean indicator `inH hs z` recording whether `z` is a `.grp` element whose `gamma` lies in
`G.subgroup s hs`. -/
@[expose] noncomputable def inH (hs : G.isKappaI s) (z : BunchFiber G s) : Bool :=
  z.isGrp && G.memSubgroupDec s hs z.gamma

@[simp, grind =] lemma inH_grp (hs : G.isKappaI s) (x : G.Group s) :
    inH hs (grp x) = G.memSubgroupDec s hs x := by simp [inH]

@[simp, grind =] lemma inH_dot (hs hs' : G.isKappaI s) (a : G.subgroup s hs') :
    inH hs (dot hs' a) = false := by simp [inH]

@[simp, grind =] lemma inH_eq_true (hs : G.isKappaI s) (z : BunchFiber G s) :
    inH hs z = true ↔ z.isGrp = true ∧ z.gamma ∈ G.subgroup s hs := by simp [inH]

/-- Lexicographic pair `(z.gamma, z.isGrp)` embedding `BunchFiber G s` into `G.Group s ×ₗ Bool`. -/
@[expose] def toLexPair (z : BunchFiber G s) : G.Group s ×ₗ Bool := toLex (z.gamma, z.isGrp)

lemma toLexPair_injective : Function.Injective (@toLexPair G s) := by
  intro x y hxy
  have h1 : x.gamma = y.gamma := congrArg (fun p ↦ (ofLex p).1) hxy
  have h2 : x.isGrp = y.isGrp := congrArg (fun p ↦ (ofLex p).2) hxy
  cases x <;> cases y
  · simp only [gamma_grp] at h1; subst h1; rfl
  · simp at h2
  · simp at h2
  · rename_i hs₁ a₁ hs₂ a₂; obtain rfl : hs₁ = hs₂ := Subsingleton.elim hs₁ hs₂
    simp only [gamma_dot] at h1; obtain rfl : a₁ = a₂ := Subtype.ext h1; rfl

/-- Lexicographic linear order on `BunchFiber G s` induced by `(z.gamma, z.isGrp)`. -/
noncomputable instance instLinearOrder : LinearOrder (BunchFiber G s) :=
  LinearOrder.lift' toLexPair toLexPair_injective

/-- Lexicographic characterization of `≤` on `BunchFiber G s`: `x ≤ y` iff `x.gamma < y.gamma` or
`x.gamma = y.gamma` with `x.isGrp = false ∨ y.isGrp = true`. -/
theorem le_iff_gamma_lt_or_eq (x y : BunchFiber G s) :
    x ≤ y ↔ x.gamma < y.gamma ∨ (x.gamma = y.gamma ∧ (x.isGrp = false ∨ y.isGrp = true)) := by
  have h : x ≤ y ↔ toLexPair x ≤ toLexPair y := Iff.rfl
  rw [h, toLexPair, toLexPair, Prod.Lex.toLex_le_toLex]; cases x.isGrp <;> cases y.isGrp <;> simp

/-- Lexicographic characterization of `<` on `BunchFiber G s`: `x < y` iff `x.gamma < y.gamma` or
`x.gamma = y.gamma` with `x.isGrp = false` and `y.isGrp = true`. -/
theorem lt_iff_gamma_lt_or_eq (x y : BunchFiber G s) :
    x < y ↔ x.gamma < y.gamma ∨ (x.gamma = y.gamma ∧ x.isGrp = false ∧ y.isGrp = true) := by
  have h : x < y ↔ toLexPair x < toLexPair y := Iff.rfl
  rw [h, toLexPair, toLexPair, Prod.Lex.toLex_lt_toLex]; cases x.isGrp <;> cases y.isGrp <;> simp

lemma gamma_mono {x y : BunchFiber G s} (h : x ≤ y) : x.gamma ≤ y.gamma := by
  rcases (le_iff_gamma_lt_or_eq x y).mp h with hlt | ⟨heq, _⟩; exacts [hlt.le, heq.le]

lemma grp_le_grp {x y : G.Group s} : (grp x : BunchFiber G s) ≤ grp y ↔ x ≤ y := by
  rw [le_iff_gamma_lt_or_eq]; simp [← le_iff_lt_or_eq]

lemma grp_lt_grp {x y : G.Group s} : (grp x : BunchFiber G s) < grp y ↔ x < y := by
  simp [lt_iff_gamma_lt_or_eq]

@[simp, grind =] lemma le_grp_iff {x : BunchFiber G s} {y : G.Group s} :
    x ≤ grp y ↔ x.gamma ≤ y := by rw [le_iff_gamma_lt_or_eq]; simp [← le_iff_lt_or_eq]

@[simp, grind =] lemma grp_lt_iff {x : G.Group s} {y : BunchFiber G s} :
    grp x < y ↔ x < y.gamma := by simp [lt_iff_gamma_lt_or_eq]

/-- In `BunchFiber G s`, `.dot hs a` is immediately covered by `.grp a.1`. -/
theorem dot_covBy_grp (hs : G.isKappaI s) (a : G.subgroup s hs) :
    (dot hs a : BunchFiber G s) ⋖ grp a.1 := by
  refine ⟨by simp [lt_iff_gamma_lt_or_eq], fun z h1 h2 ↦ ?_⟩
  rcases (lt_iff_gamma_lt_or_eq (dot hs a) z).mp h1 with hlt1 | ⟨heq1, _, hz1⟩ <;>
    rcases (lt_iff_gamma_lt_or_eq z (grp a.1)).mp h2 with hlt2 | ⟨heq2, hz2, _⟩
  · exact (hlt1.trans hlt2).false
  · simp only [gamma_dot, gamma_grp] at hlt1 heq2; exact hlt1.ne heq2.symm
  · simp only [gamma_dot, gamma_grp] at heq1 hlt2; exact hlt2.ne heq1.symm
  · simp [hz1] at hz2

/-- Order isomorphism transporting `BunchFiber G s` to `BunchFiber G t` along `s = t`. -/
@[expose] def cast {s t : G.Skeleton} (h : s = t) : BunchFiber G s ≃o BunchFiber G t where
  toEquiv := Equiv.cast (congrArg (BunchFiber G) h); map_rel_iff' := by subst h; rfl

@[simp] lemma cast_rfl (z : BunchFiber G s) : BunchFiber.cast rfl z = z := rfl

@[simp] lemma gamma_cast {s t : G.Skeleton} (h : s = t) (z : BunchFiber G s) :
    (BunchFiber.cast h z).gamma = _root_.cast (congrArg G.Group h) z.gamma := by subst h; rfl

/-- Multiplication on a single layer fiber `BunchFiber G s`. -/
@[expose] noncomputable def mul (x y : BunchFiber G s) : BunchFiber G s := by
  classical exact
    if hs : G.isKappaI s then
      if h : x.gamma * y.gamma ∈ G.subgroup s hs then
        if inH hs x && inH hs y then .grp (x.gamma * y.gamma) else .dot hs ⟨x.gamma * y.gamma, h⟩
      else .grp (x.gamma * y.gamma)
    else .grp (x.gamma * y.gamma)

@[simp, grind =] lemma gamma_mul (x y : BunchFiber G s) :
    (BunchFiber.mul x y).gamma = x.gamma * y.gamma := by classical unfold mul; split_ifs <;> rfl

lemma mul_of_not_isKappaI (hns : ¬ G.isKappaI s) (x y : BunchFiber G s) :
    BunchFiber.mul x y = grp (x.gamma * y.gamma) := by classical unfold mul; split_ifs; rfl

private lemma mul_eq_grp_of_notMem (hs : G.isKappaI s) {x y : BunchFiber G s}
    (hmem : x.gamma * y.gamma ∉ G.subgroup s hs) :
    BunchFiber.mul x y = grp (x.gamma * y.gamma) := by classical unfold mul; split_ifs; rfl

private lemma mul_eq_grp_of_mem_of_inH (hs : G.isKappaI s) {x y : BunchFiber G s}
    (hmem : x.gamma * y.gamma ∈ G.subgroup s hs) (hin : (inH hs x && inH hs y) = true) :
    BunchFiber.mul x y = grp (x.gamma * y.gamma) := by classical unfold mul; split_ifs; rfl

private lemma mul_eq_dot_of_mem_of_not_inH (hs : G.isKappaI s) {x y : BunchFiber G s}
    (hmem : x.gamma * y.gamma ∈ G.subgroup s hs) (hin : (inH hs x && inH hs y) = false) :
    BunchFiber.mul x y = dot hs ⟨x.gamma * y.gamma, hmem⟩ := by
  classical have hne : ¬ (inH hs x && inH hs y) = true := by simp [hin]
  unfold mul; split_ifs; rfl

/-- Multiplicative homomorphic property of `inH hs` on `BunchFiber G s`. -/
lemma inH_mul (hs : G.isKappaI s) (x y : BunchFiber G s) :
    inH hs (BunchFiber.mul x y) = (inH hs x && inH hs y) := by
  by_cases hmem : x.gamma * y.gamma ∈ G.subgroup s hs
  · cases hin : inH hs x && inH hs y
    · rw [mul_eq_dot_of_mem_of_not_inH hs hmem hin, inH_dot]
    · rw [mul_eq_grp_of_mem_of_inH hs hmem hin, inH_grp,
        (G.memSubgroupDec_eq_true s hs _).mpr hmem]
  · have hfalse : (inH hs x && inH hs y) = false := by
      by_contra htrue; simp only [Bool.not_eq_false, Bool.and_eq_true, inH_eq_true] at htrue
      exact hmem ((G.subgroup s hs).mul_mem htrue.1.2 htrue.2.2)
    rw [mul_eq_grp_of_notMem hs hmem, inH_grp,
      (G.memSubgroupDec_eq_false s hs _).mpr hmem, hfalse]

lemma isGrp_mul_of_isKappaI (hs : G.isKappaI s) (x y : BunchFiber G s) :
    (BunchFiber.mul x y).isGrp =
      (!(G.memSubgroupDec s hs (x.gamma * y.gamma)) || (inH hs x && inH hs y)) := by
  by_cases hmem : x.gamma * y.gamma ∈ G.subgroup s hs
  · rw [(G.memSubgroupDec_eq_true s hs _).mpr hmem, Bool.not_true, Bool.false_or]
    cases hin : inH hs x && inH hs y
    · rw [mul_eq_dot_of_mem_of_not_inH hs hmem hin, isGrp_dot]
    · rw [mul_eq_grp_of_mem_of_inH hs hmem hin, isGrp_grp]
  · rw [mul_eq_grp_of_notMem hs hmem, isGrp_grp,
      (G.memSubgroupDec_eq_false s hs _).mpr hmem, Bool.not_false, Bool.true_or]

lemma mul_comm (x y : BunchFiber G s) : BunchFiber.mul x y = BunchFiber.mul y x := by
  apply toLexPair_injective; refine congrArg toLex (Prod.ext (by simp [_root_.mul_comm]) ?_)
  by_cases hs : G.isKappaI s
  · rw [isGrp_mul_of_isKappaI hs, isGrp_mul_of_isKappaI hs,
      _root_.mul_comm x.gamma y.gamma, Bool.and_comm (inH hs x) (inH hs y)]
  · rw [mul_of_not_isKappaI hs, mul_of_not_isKappaI hs, isGrp_grp, isGrp_grp]

lemma grp_one_mul (y : BunchFiber G s) : BunchFiber.mul (grp 1) y = y := by
  by_cases hs : G.isKappaI s
  · cases y with
    | grp g =>
      by_cases hg : g ∈ G.subgroup s hs
      · exact mul_eq_grp_of_mem_of_inH hs (by simpa using hg) (by simp [hg]) |>.trans (by simp)
      · exact mul_eq_grp_of_notMem hs (by simpa using hg) |>.trans (by simp)
    | dot hs' a =>
      obtain rfl : hs = hs' := Subsingleton.elim hs hs'
      exact mul_eq_dot_of_mem_of_not_inH hs (by simp) (by simp) |>.trans
        (congrArg (dot hs) (Subtype.ext (one_mul a.1)))
  · rw [mul_of_not_isKappaI hs, gamma_grp, one_mul]
    cases y with | grp g => rfl | dot hs' _ => exact absurd hs' hs

lemma mul_grp_grp_of_mem (hs : G.isKappaI s) {a b : G.Group s}
    (ha : a ∈ G.subgroup s hs) (hb : b ∈ G.subgroup s hs) :
    BunchFiber.mul (grp a) (grp b) = grp (a * b) :=
  mul_eq_grp_of_mem_of_inH hs ((G.subgroup s hs).mul_mem ha hb) (by simp [ha, hb])

lemma mul_assoc (x y z : BunchFiber G s) :
    BunchFiber.mul (BunchFiber.mul x y) z = BunchFiber.mul x (BunchFiber.mul y z) := by
  have hgam : (BunchFiber.mul (BunchFiber.mul x y) z).gamma =
      (BunchFiber.mul x (BunchFiber.mul y z)).gamma := by simp [_root_.mul_assoc]
  by_cases hs : G.isKappaI s
  · have his : (BunchFiber.mul (BunchFiber.mul x y) z).isGrp =
        (BunchFiber.mul x (BunchFiber.mul y z)).isGrp := by
      rw [isGrp_mul_of_isKappaI hs, isGrp_mul_of_isKappaI hs]
      simp only [gamma_mul, _root_.mul_assoc, inH_mul hs]
      cases G.memSubgroupDec s hs (x.gamma * (y.gamma * z.gamma)) <;> simp [Bool.and_assoc]
    exact toLexPair_injective (congrArg toLex (Prod.ext hgam his))
  · rw [mul_of_not_isKappaI hs, mul_of_not_isKappaI hs, mul_of_not_isKappaI hs,
      mul_of_not_isKappaI hs, gamma_grp, gamma_grp, _root_.mul_assoc]

/-- Residual complement on a single layer fiber `BunchFiber G s`. -/
@[expose] noncomputable def rneg (x : BunchFiber G s) : BunchFiber G s := by
  classical exact
    if G.isKappaO s then .grp x.gamma⁻¹
    else if G.isKappaJ s then .grp (lowerNeighbor x.gamma⁻¹)
    else if hs : G.isKappaI s then
      if h : x.isGrp = true ∧ x.gamma ∈ G.subgroup s hs then
        .dot hs ⟨x.gamma⁻¹, (G.subgroup s hs).inv_mem h.2⟩
      else .grp x.gamma⁻¹
    else .grp x.gamma⁻¹

lemma rneg_of_isKappaO (ho : G.isKappaO s) (x : BunchFiber G s) :
    BunchFiber.rneg x = grp x.gamma⁻¹ := by classical unfold rneg; split_ifs; rfl

lemma rneg_of_isKappaJ (hj : G.isKappaJ s) (x : BunchFiber G s) :
    BunchFiber.rneg x = grp (lowerNeighbor x.gamma⁻¹) := by
  classical have hno : ¬ G.isKappaO s := fun ho ↦ G.disjoint_OJ s ⟨ho, hj⟩
  unfold rneg; split_ifs; rfl

lemma rneg_of_isKappaI (hs : G.isKappaI s) (x : BunchFiber G s) :
    BunchFiber.rneg x =
      if h : inH hs x = true then
        dot hs ⟨x.gamma⁻¹, (G.subgroup s hs).inv_mem ((inH_eq_true hs x).mp h).2⟩
      else grp x.gamma⁻¹ := by
  classical
  have hno : ¬ G.isKappaO s := fun ho ↦ G.disjoint_OI s ⟨ho, hs⟩
  have hnj : ¬ G.isKappaJ s := fun hj ↦ G.disjoint_JI s ⟨hj, hs⟩
  unfold rneg; by_cases hin : inH hs x = true
  · rw [ite_eq_right hno, ite_eq_right hnj, dite_eq_left hs,
      dite_eq_left ((inH_eq_true hs x).mp hin), dite_eq_left hin]
  · have hx : ¬ (x.isGrp = true ∧ x.gamma ∈ G.subgroup s hs) := fun h ↦
      hin ((inH_eq_true hs x).mpr h)
    rw [ite_eq_right hno, ite_eq_right hnj, dite_eq_left hs, dite_eq_right hx, dite_eq_right hin]

lemma rneg_grp_of_isKappaI_mem (hs : G.isKappaI s) {g : G.Group s} (hg : g ∈ G.subgroup s hs) :
    BunchFiber.rneg (grp g) = dot hs ⟨g⁻¹, (G.subgroup s hs).inv_mem hg⟩ := by
  rw [rneg_of_isKappaI hs, dite_eq_left (by simp [hg])]; rfl

lemma rneg_grp_of_isKappaI_notMem (hs : G.isKappaI s) {g : G.Group s} (hg : g ∉ G.subgroup s hs) :
    BunchFiber.rneg (grp g) = grp g⁻¹ := by
  rw [rneg_of_isKappaI hs, dite_eq_right (by simp [hg])]; rfl

lemma rneg_dot (hs : G.isKappaI s) (a : G.subgroup s hs) :
    BunchFiber.rneg (dot hs a) = grp a.1⁻¹ := by
  rw [rneg_of_isKappaI hs, dite_eq_right (by simp)]; rfl

@[simp] lemma cast_rneg {s t : G.Skeleton} (h : s = t) (x : BunchFiber G s) :
    BunchFiber.cast h (BunchFiber.rneg x) = BunchFiber.rneg (BunchFiber.cast h x) := by subst h; rfl

lemma gamma_rneg_of_not_isKappaJ (hnj : ¬ G.isKappaJ s) (x : BunchFiber G s) :
    (BunchFiber.rneg x).gamma = x.gamma⁻¹ := by
  rcases G.partition_cover s with ho | hj | hs
  · rw [rneg_of_isKappaO ho, gamma_grp]
  · exact absurd hj hnj
  · rw [rneg_of_isKappaI hs]; split_ifs <;> rfl

lemma inH_rneg (hs : G.isKappaI s) (x : BunchFiber G s) (hx : x.gamma ∈ G.subgroup s hs) :
    inH hs (BunchFiber.rneg x) = !(inH hs x) := by
  cases x with
  | grp g =>
    simp only [gamma_grp] at hx
    rw [rneg_grp_of_isKappaI_mem hs hx, inH_dot, inH_grp,
      (G.memSubgroupDec_eq_true s hs g).mpr hx]; rfl
  | dot hs' a =>
    simp only [gamma_dot] at hx
    rw [rneg_dot hs' a, inH_grp, inH_dot,
      (G.memSubgroupDec_eq_true s hs a.1⁻¹).mpr ((G.subgroup s hs).inv_mem hx)]; rfl

private lemma isGrp_rneg_of_mem (hs : G.isKappaI s) {w : BunchFiber G s}
    (hw : w.gamma ∈ G.subgroup s hs) : (BunchFiber.rneg w).isGrp = !(inH hs w) := by
  have hin := inH_rneg hs w hw; have hnj : ¬ G.isKappaJ s := fun h ↦ G.disjoint_JI s ⟨h, hs⟩
  rw [inH, gamma_rneg_of_not_isKappaJ hnj,
    (G.memSubgroupDec_eq_true s hs _).mpr ((G.subgroup s hs).inv_mem hw), Bool.and_true] at hin
  exact hin

@[simp] lemma rneg_rneg (x : BunchFiber G s) : BunchFiber.rneg (BunchFiber.rneg x) = x := by
  rcases G.partition_cover s with ho | hj | hs
  · cases x with | grp g => simp [rneg_of_isKappaO ho] | dot hs' _ =>
      exact absurd ⟨ho, hs'⟩ (G.disjoint_OI s)
  · have := G.kappaJ_discrete s hj
    cases x with
    | grp g =>
      rw [rneg_of_isKappaJ hj, rneg_of_isKappaJ hj, gamma_grp, gamma_grp,
        inv_lowerNeighbor, inv_inv, lowerNeighbor_upperNeighbor]
    | dot hs' _ => exact absurd ⟨hj, hs'⟩ (G.disjoint_JI s)
  · cases x with
    | grp g =>
      by_cases hg : g ∈ G.subgroup s hs
      · rw [rneg_grp_of_isKappaI_mem hs hg, rneg_dot hs, inv_inv]
      · have hginv : g⁻¹ ∉ G.subgroup s hs := fun hi ↦ hg ((G.subgroup s hs).inv_mem_iff.mp hi)
        rw [rneg_grp_of_isKappaI_notMem hs hg, rneg_grp_of_isKappaI_notMem hs hginv, inv_inv]
    | dot hs' a =>
      obtain rfl : hs = hs' := Subsingleton.elim hs hs'
      rw [rneg_dot hs a, rneg_grp_of_isKappaI_mem hs ((G.subgroup s hs).inv_mem a.2)]
      exact congrArg (dot hs) (Subtype.ext (inv_inv a.1))

lemma rneg_strictAnti : StrictAnti (@BunchFiber.rneg G s) := by
  intro x y hxy; rcases G.partition_cover s with ho | hj | hs
  · rw [rneg_of_isKappaO ho, rneg_of_isKappaO ho, grp_lt_grp, inv_lt_inv_iff]
    rcases (lt_iff_gamma_lt_or_eq x y).mp hxy with hlt | ⟨_, his, _⟩; exacts [hlt, by
      cases x with | grp _ => simp at his | dot hs' _ => exact absurd ⟨ho, hs'⟩ (G.disjoint_OI s)]
  · have := G.kappaJ_discrete s hj
    rw [rneg_of_isKappaJ hj, rneg_of_isKappaJ hj, grp_lt_grp,
      lowerNeighbor_lt_lowerNeighbor_iff, inv_lt_inv_iff]
    rcases (lt_iff_gamma_lt_or_eq x y).mp hxy with hlt | ⟨_, his, _⟩; exacts [hlt, by
      cases x with | grp _ => simp at his | dot hs' _ => exact absurd ⟨hj, hs'⟩ (G.disjoint_JI s)]
  · change G.isKappaI s at hs
    have hnj : ¬ G.isKappaJ s := fun h ↦ G.disjoint_JI s ⟨h, hs⟩
    rw [lt_iff_gamma_lt_or_eq, gamma_rneg_of_not_isKappaJ hnj, gamma_rneg_of_not_isKappaJ hnj,
      inv_lt_inv_iff, inv_inj]
    rcases (lt_iff_gamma_lt_or_eq x y).mp hxy with hlt | ⟨heq, hx, hy⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq.symm, ?_, ?_⟩
      · cases y with
        | grp g =>
          have hg : g ∈ G.subgroup s hs := by
            cases x with
            | grp _ => simp at hx
            | dot hs' a =>
              obtain rfl : hs = hs' := Subsingleton.elim hs hs'
              simp only [gamma_dot, gamma_grp] at heq; subst heq; exact a.2
          rw [rneg_grp_of_isKappaI_mem hs hg, isGrp_dot]
        | dot _ _ => simp at hy
      · cases x with | grp _ => simp at hx | dot hs' a => rw [rneg_dot hs' a, isGrp_grp]

@[simp] lemma rneg_lt_rneg_iff {x y : BunchFiber G s} :
    BunchFiber.rneg x < BunchFiber.rneg y ↔ y < x := rneg_strictAnti.lt_iff_gt

@[simp] lemma rneg_le_rneg_iff {x y : BunchFiber G s} :
    BunchFiber.rneg x ≤ BunchFiber.rneg y ↔ y ≤ x := rneg_strictAnti.le_iff_ge

private lemma mul_inv_lt_of_mul_lt_inv {M : Type*} [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
    {a b c : M} (h : a * b < c⁻¹) : b * c < a⁻¹ := by
  have h1 : a * b * c < 1 := by simpa using (mul_lt_mul_iff_right c).mpr h
  have h2 : b * c * a < a⁻¹ * a := by
    rw [inv_mul_cancel]; simpa [_root_.mul_assoc, _root_.mul_comm, _root_.mul_left_comm] using h1
  exact (mul_lt_mul_iff_right a).mp h2

private lemma mul_le_rneg_of_notMem (hs : G.isKappaI s) {x y z : BunchFiber G s}
    (heq' : y.gamma * z.gamma = x.gamma⁻¹) (hxmem : x.gamma ∉ G.subgroup s hs) :
    BunchFiber.mul y z ≤ BunchFiber.rneg x := by
  have hnj : ¬ G.isKappaJ s := fun h ↦ G.disjoint_JI s ⟨h, hs⟩
  rw [le_iff_gamma_lt_or_eq, gamma_mul, gamma_rneg_of_not_isKappaJ hnj]
  refine Or.inr ⟨heq', Or.inr ?_⟩
  cases x with
  | grp g => simp only [gamma_grp] at hxmem; rw [rneg_grp_of_isKappaI_notMem hs hxmem, isGrp_grp]
  | dot hs' a => exact absurd (Subsingleton.elim hs hs' ▸ a.2) hxmem

lemma mul_le_rneg_cycle (x y z : BunchFiber G s)
    (h : BunchFiber.mul x y ≤ BunchFiber.rneg z) :
    BunchFiber.mul y z ≤ BunchFiber.rneg x := by
  classical rcases G.partition_cover s with ho | hj | hs
  · rw [rneg_of_isKappaO ho, le_grp_iff, gamma_mul] at h ⊢
    have h1 : x.gamma * y.gamma * z.gamma ≤ 1 := by simpa using (mul_le_mul_iff_right z.gamma).mpr h
    have h2 : y.gamma * z.gamma * x.gamma ≤ x.gamma⁻¹ * x.gamma := by
      rw [inv_mul_cancel]; simpa [_root_.mul_assoc, _root_.mul_comm, _root_.mul_left_comm] using h1
    exact (mul_le_mul_iff_right x.gamma).mp h2
  · have := G.kappaJ_discrete s hj; rw [rneg_of_isKappaJ hj, le_grp_iff, gamma_mul] at h ⊢
    exact lt_iff_le_lowerNeighbor.mp (mul_inv_lt_of_mul_lt_inv (lt_iff_le_lowerNeighbor.mpr h))
  · change G.isKappaI s at hs
    have hnj : ¬ G.isKappaJ s := fun h' ↦ G.disjoint_JI s ⟨h', hs⟩
    have hgam : x.gamma * y.gamma ≤ z.gamma⁻¹ := by
      have hm := gamma_mono h; rwa [gamma_mul, gamma_rneg_of_not_isKappaJ hnj] at hm
    rcases hgam.lt_or_eq with hlt | heq
    · rw [le_iff_gamma_lt_or_eq, gamma_mul, gamma_rneg_of_not_isKappaJ hnj]
      exact Or.inl (mul_inv_lt_of_mul_lt_inv hlt)
    · have heq' : y.gamma * z.gamma = x.gamma⁻¹ := by
        have h1 : x.gamma * y.gamma * z.gamma = 1 := by rw [heq, inv_mul_cancel]
        have h2 : y.gamma * z.gamma * x.gamma = x.gamma⁻¹ * x.gamma := by
          rw [inv_mul_cancel]
          simpa [_root_.mul_assoc, _root_.mul_comm, _root_.mul_left_comm] using h1
        exact mul_right_cancel h2
      by_cases hxmem : x.gamma ∈ G.subgroup s hs
      · have hyzmem : y.gamma * z.gamma ∈ G.subgroup s hs :=
          heq' ▸ (G.subgroup s hs).inv_mem hxmem
        by_cases hmem : x.gamma * y.gamma ∈ G.subgroup s hs
        · have hzmem : z.gamma ∈ G.subgroup s hs := by
            rw [← inv_inv z.gamma, ← heq]; exact (G.subgroup s hs).inv_mem hmem
          have h1 : (BunchFiber.mul x y).isGrp = true → (BunchFiber.rneg z).isGrp = true := by
            rcases (le_iff_gamma_lt_or_eq (BunchFiber.mul x y) (BunchFiber.rneg z)).mp h with
              hlt | ⟨_, hdisj⟩
            · rw [gamma_mul, gamma_rneg_of_not_isKappaJ hnj] at hlt; exact absurd heq hlt.ne
            · intro hxy; exact hdisj.elim (fun hf ↦ absurd hxy (by simp [hf])) id
          rw [isGrp_mul_of_isKappaI hs, (G.memSubgroupDec_eq_true s hs _).mpr hmem,
            isGrp_rneg_of_mem hs hzmem] at h1
          rw [le_iff_gamma_lt_or_eq, gamma_mul, gamma_rneg_of_not_isKappaJ hnj]
          refine Or.inr ⟨heq', ?_⟩
          rw [isGrp_mul_of_isKappaI hs, (G.memSubgroupDec_eq_true s hs _).mpr hyzmem,
            isGrp_rneg_of_mem hs hxmem]
          revert h1; cases inH hs x <;> cases inH hs y <;> cases inH hs z <;> decide
        · have hymem : y.gamma ∉ G.subgroup s hs := fun hy ↦
            hmem ((G.subgroup s hs).mul_mem hxmem hy)
          rw [le_iff_gamma_lt_or_eq, gamma_mul, gamma_rneg_of_not_isKappaJ hnj]
          refine Or.inr ⟨heq', Or.inl ?_⟩
          rw [isGrp_mul_of_isKappaI hs, (G.memSubgroupDec_eq_true s hs _).mpr hyzmem,
            inH, (G.memSubgroupDec_eq_false s hs _).mpr hymem]; simp
      · exact mul_le_rneg_of_notMem hs heq' hxmem

end BunchFiber

/-! ### Section 4: Reconstructed Chain $\mathbf{X}_{\mathcal{G}}$ -/

/-- The reconstructed chain $\mathbf{X}_{\mathcal{G}} = \bigsqcup_{s \in S} X_s$ of a bunch of
layer groups `G`. -/
abbrev ReconstructedChain (G : LayerGroupBunch.{u, v}) : Type (max u v) :=
  Σ s : G.Skeleton, BunchFiber G s

namespace ReconstructedChain

variable {G : LayerGroupBunch.{u, v}}

/-- Extensionality for `ReconstructedChain G` via `BunchFiber.cast`. -/
lemma ext {x y : ReconstructedChain G} (h₁ : x.1 = y.1)
    (h₂ : BunchFiber.cast h₁ x.2 = y.2) : x = y := by
  rcases x with ⟨s, a⟩; rcases y with ⟨t, b⟩; dsimp only at h₁ h₂
  subst h₁; rw [BunchFiber.cast_rfl] at h₂; rw [h₂]

/-- Projection map $\rho_t : \mathbf{X}_{\mathcal{G}} \to X_t$ lifting elements from layers `≤ t`
into `BunchFiber G t`. -/
@[expose] noncomputable def rho (t : G.Skeleton) (x : ReconstructedChain G) : BunchFiber G t :=
  if h : x.1 < t then .grp (G.transition x.1 t h.le x.2.gamma)
  else if h' : x.1 = t then BunchFiber.cast h' x.2 else .grp 1

@[simp, grind =] lemma rho_self (x : ReconstructedChain G) : rho x.1 x = x.2 := by
  have hlt : ¬ x.1 < x.1 := lt_irrefl x.1; have heq : x.1 = x.1 := rfl; unfold rho; split_ifs; rfl

lemma rho_of_eq {t : G.Skeleton} {x : ReconstructedChain G} (h : x.1 = t) :
    rho t x = BunchFiber.cast h x.2 := by subst h; exact rho_self x

/-- Extensionality for `ReconstructedChain G` via `rho`. -/
lemma ext_rho {x y : ReconstructedChain G} {m : G.Skeleton}
    (hx : x.1 = m) (hy : y.1 = m) (h : rho m x = rho m y) : x = y := by
  rcases x with ⟨s, a⟩; rcases y with ⟨t, b⟩; dsimp only at hx hy; subst hx hy
  exact ext rfl ((rho_self (x := ⟨_, a⟩)).symm.trans (h.trans (rho_self (x := ⟨_, b⟩))))

lemma rho_of_lt {t : G.Skeleton} {x : ReconstructedChain G} (h : x.1 < t) :
    rho t x = .grp (G.transition x.1 t h.le x.2.gamma) := by unfold rho; split_ifs; rfl

@[simp, grind =] lemma gamma_rho_of_le {t : G.Skeleton} {x : ReconstructedChain G} (h : x.1 ≤ t) :
    (rho t x).gamma = G.transition x.1 t h x.2.gamma := by
  rcases h.lt_or_eq with hlt | heq
  · rw [rho_of_lt hlt, BunchFiber.gamma_grp]
  · rw [rho_of_eq heq, BunchFiber.gamma_cast, G.transition_of_eq heq h]

lemma rho_trans {s t : G.Skeleton} {x : ReconstructedChain G} (hs : x.1 ≤ s) (ht : s ≤ t) :
    rho t ⟨s, rho s x⟩ = rho t x := by
  rcases ht.lt_or_eq with hlt | heq
  · rw [rho_of_lt (x := ⟨s, rho s x⟩) hlt, rho_of_lt (x := x) (hs.trans_lt hlt),
      gamma_rho_of_le hs, G.transition_comp_apply hs hlt.le]
  · subst heq; rw [rho_self (x := ⟨s, rho s x⟩)]

lemma rho_mono {s t : G.Skeleton} {x y : ReconstructedChain G}
    (hx : x.1 ≤ s) (hy : y.1 ≤ s) (hst : s ≤ t) (hxy : rho s x ≤ rho s y) :
    rho t x ≤ rho t y := by
  rcases hst.lt_or_eq with hlt | heq
  · rw [← rho_trans hx hlt.le, ← rho_trans hy hlt.le,
      rho_of_lt (x := ⟨s, rho s x⟩) hlt, rho_of_lt (x := ⟨s, rho s y⟩) hlt, BunchFiber.grp_le_grp]
    exact OrderHomClass.monotone (G.transition s t hlt.le) (BunchFiber.gamma_mono hxy)
  · subst heq; exact hxy

lemma rho_lt_of_rho_lt {s t : G.Skeleton} {x y : ReconstructedChain G}
    (hx : x.1 ≤ s) (hy : y.1 ≤ s) (hst : s ≤ t) (hxy : rho t x < rho t y) :
    rho s x < rho s y := by by_contra hge; exact hxy.not_ge (rho_mono hy hx hst (not_lt.mp hge))

/-- Strict ordering on `ReconstructedChain G` via common projection at `max x.1 y.1`. -/
noncomputable instance instLT : LT (ReconstructedChain G) where
  lt x y := let m := max x.1 y.1; rho m x < rho m y ∨ (rho m x = rho m y ∧ x.1 < y.1)

/-- Weak ordering on `ReconstructedChain G`. -/
noncomputable instance instLE : LE (ReconstructedChain G) where
  le x y := x < y ∨ x = y

/-- Definitional characterization of `<` on `ReconstructedChain G`. -/
theorem lt_def (x y : ReconstructedChain G) :
    x < y ↔ let m := max x.1 y.1; rho m x < rho m y ∨ (rho m x = rho m y ∧ x.1 < y.1) := Iff.rfl

/-- Characterization of `≤` on `ReconstructedChain G` via `rho (max x.1 y.1)`. -/
theorem le_def (x y : ReconstructedChain G) :
    x ≤ y ↔ let m := max x.1 y.1; rho m x < rho m y ∨ (rho m x = rho m y ∧ x.1 ≤ y.1) := by
  change (x < y ∨ x = y) ↔ _; rw [lt_def]; refine ⟨?_, ?_⟩
  · rintro (h | rfl); exacts [h.imp_right fun ⟨heq, hlt⟩ ↦ ⟨heq, hlt.le⟩, Or.inr ⟨rfl, le_rfl⟩]
  · rintro (hlt | ⟨heq, hle⟩)
    · exact Or.inl (Or.inl hlt)
    · rcases hle.lt_or_eq with hlt | h1
      exacts [Or.inl (Or.inr ⟨heq, hlt⟩),
        by rw [max_eq_right h1.le] at heq; exact Or.inr (ext_rho h1 rfl heq)]

private lemma lt_asymm_aux (x y : ReconstructedChain G) : x < y → ¬ y < x := by
  rw [lt_def, lt_def, max_comm y.1 x.1]; rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
  exacts [h1.asymm h3, h1.ne h3.symm, h3.ne h1.symm, h2.asymm h4]

private lemma lt_trichotomy_aux (x y : ReconstructedChain G) : x < y ∨ x = y ∨ y < x := by
  rw [lt_def, lt_def, max_comm y.1 x.1]
  rcases lt_trichotomy (rho (max x.1 y.1) x) (rho (max x.1 y.1) y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1
    exacts [Or.inl (Or.inr ⟨heq, h1⟩),
      by rw [max_eq_right h1.le] at heq; exact Or.inr (Or.inl (ext_rho h1 rfl heq)),
      Or.inr (Or.inr (Or.inr ⟨heq.symm, h1⟩))]
  · exact Or.inr (Or.inr (Or.inl hgt))

private lemma rho_max_le_of_lt {x y : ReconstructedChain G} (h : x < y) :
    rho (max x.1 y.1) x ≤ rho (max x.1 y.1) y := by
  rcases (lt_def x y).mp h with hlt | ⟨heq, _⟩; exacts [hlt.le, heq.le]

private lemma rho_lt_of_lt_of_le {x y : ReconstructedChain G}
    (hxy : x < y) (hyx : y.1 ≤ x.1) : rho x.1 x < rho x.1 y := by
  rcases (lt_def x y).mp hxy with hlt | ⟨_, hlt⟩
  exacts [by rwa [max_eq_left hyx] at hlt, absurd hlt (not_lt.mpr hyx)]

private lemma lt_trans_aux (x y z : ReconstructedChain G) (hxy : x < y) (hyz : y < z) : x < z := by
  have hxy_rho := rho_max_le_of_lt hxy; have hyz_rho := rho_max_le_of_lt hyz
  rcases le_total (max x.1 y.1) z.1 with h12_3 | h3_12
  · have hxz : x.1 ≤ z.1 := (le_max_left _ _).trans h12_3
    have hyz1 : y.1 ≤ z.1 := (le_max_right _ _).trans h12_3
    have h1 : rho z.1 x ≤ rho z.1 y := rho_mono (le_max_left _ _) (le_max_right _ _) h12_3 hxy_rho
    have h2 : rho z.1 y ≤ rho z.1 z := by rw [max_eq_right hyz1] at hyz_rho; exact hyz_rho
    rw [lt_def, max_eq_right hxz]
    rcases (h1.trans h2).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · have hyz_lt : y.1 < z.1 := by
        rcases (lt_def y z).mp hyz with hlt | ⟨_, hlt⟩
        exacts [by rw [max_eq_right hyz1] at hlt
                   exact absurd (h1.trans_lt hlt) (heq ▸ lt_irrefl _), hlt]
      refine Or.inr ⟨heq, hxz.lt_of_ne fun hxz_eq ↦ ?_⟩
      have hm1 : max x.1 y.1 = x.1 := max_eq_left (hxz_eq ▸ hyz1)
      have hxy_eq : rho x.1 x = rho x.1 y := by
        rw [hm1] at hxy_rho; exact le_antisymm hxy_rho (by rw [hxz_eq]; exact heq.symm ▸ h2)
      rcases (lt_def x y).mp hxy with hlt | ⟨_, hlt⟩
      exacts [by rw [hm1] at hlt; exact hlt.ne hxy_eq, (hxz_eq ▸ hlt).asymm hyz_lt]
  · rcases le_total y.1 x.1 with hyx1 | hxy1
    · have hzx : z.1 ≤ x.1 := h3_12.trans_eq (max_eq_left hyx1)
      rw [lt_def, max_eq_left hzx]
      exact Or.inl ((rho_lt_of_lt_of_le hxy hyx1).trans_le
        (rho_mono (le_max_left _ _) (le_max_right _ _) (max_le hyx1 hzx) hyz_rho))
    · have hzy1 : z.1 ≤ y.1 := h3_12.trans_eq (max_eq_right hxy1)
      have hxy_y : rho y.1 x ≤ rho y.1 y := by rw [max_eq_right hxy1] at hxy_rho; exact hxy_rho
      rw [lt_def]
      exact Or.inl (rho_lt_of_rho_lt (le_max_left x.1 z.1) (le_max_right x.1 z.1)
        (max_le hxy1 hzy1) (hxy_y.trans_lt (rho_lt_of_lt_of_le hyz hzy1)))

/-- Total linear order on `ReconstructedChain G`. -/
noncomputable instance instLinearOrder : LinearOrder (ReconstructedChain G) where
  le_refl _ := Or.inr rfl
  le_trans x y z hxy hyz := by
    rcases hxy with hxy | rfl
    · rcases hyz with hyz | rfl; exacts [Or.inl (lt_trans_aux x y z hxy hyz), Or.inl hxy]
    · exact hyz
  lt_iff_le_not_ge := fun {x y} ↦ by
    refine ⟨fun h ↦ ⟨Or.inl h, fun hyx ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rcases hyx with hyx | rfl; exacts [lt_asymm_aux _ _ h hyx, lt_asymm_aux _ _ h h]
    · rcases h1 with h1 | rfl; exacts [h1, absurd (Or.inr rfl) h2]
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | rfl
    · rcases hyx with hyx | rfl; exacts [absurd hyx (lt_asymm_aux x y hxy), rfl]
    · rfl
  le_total x y := by
    rcases lt_trichotomy_aux x y with h | rfl | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr rfl), Or.inr (Or.inl h)]
  toDecidableLE := Classical.decRel _; toDecidableLT := Classical.decRel _
  toDecidableEq := Classical.decEq _

/-- Multiplication on `ReconstructedChain G` via common projection at `max x.1 y.1`. -/
@[expose] noncomputable def mul (x y : ReconstructedChain G) : ReconstructedChain G :=
  let m := max x.1 y.1; ⟨m, BunchFiber.mul (rho m x) (rho m y)⟩

/-- Monoidal identity `⟨⊥, .grp 1⟩` on `ReconstructedChain G`. -/
@[expose] def one : ReconstructedChain G := ⟨⊥, .grp 1⟩

noncomputable instance instMul : Mul (ReconstructedChain G) := ⟨mul⟩

instance instOne : One (ReconstructedChain G) := ⟨one⟩

/-- Definitional formula for multiplication on `ReconstructedChain G`. -/
theorem mul_def (x y : ReconstructedChain G) :
    x * y = ⟨max x.1 y.1, BunchFiber.mul (rho (max x.1 y.1) x) (rho (max x.1 y.1) y)⟩ := rfl

@[simp, grind =] lemma fst_mul (x y : ReconstructedChain G) : (x * y).1 = max x.1 y.1 := rfl

@[simp, grind =] lemma fst_one : (1 : ReconstructedChain G).1 = ⊥ := rfl

@[simp, grind =] lemma snd_one : (1 : ReconstructedChain G).2 = .grp 1 := rfl

lemma rho_mul {m : G.Skeleton} {x y : ReconstructedChain G} (hx : x.1 ≤ m) (hy : y.1 ≤ m) :
    rho m (x * y) = BunchFiber.mul (rho m x) (rho m y) := by
  have hkm : max x.1 y.1 ≤ m := max_le hx hy
  rcases hkm.lt_or_eq with hlt | heq
  · have hxm : x.1 < m := (le_max_left x.1 y.1).trans_lt hlt
    have hym : y.1 < m := (le_max_right x.1 y.1).trans_lt hlt
    rw [mul_def, rho_of_lt hlt]; dsimp only
    rw [BunchFiber.gamma_mul, gamma_rho_of_le (le_max_left _ _), gamma_rho_of_le (le_max_right _ _),
      map_mul, G.transition_transition (le_max_left x.1 y.1) hlt.le x.2.gamma,
      G.transition_transition (le_max_right x.1 y.1) hlt.le y.2.gamma,
      rho_of_lt hxm, rho_of_lt hym]
    by_cases hmI : G.isKappaI m
    · exact (BunchFiber.mul_grp_grp_of_mem hmI
        (G.transition_mem_subgroup x.1 m hxm hmI x.2.gamma)
        (G.transition_mem_subgroup y.1 m hym hmI y.2.gamma)).symm
    · rw [BunchFiber.mul_of_not_isKappaI hmI, BunchFiber.gamma_grp, BunchFiber.gamma_grp]
  · subst heq
    exact rho_self (x := ⟨max x.1 y.1, BunchFiber.mul (rho (max x.1 y.1) x) (rho (max x.1 y.1) y)⟩)

/-- Same-layer multiplication formula on `ReconstructedChain G`. -/
theorem mul_of_eq (s : G.Skeleton) (x y : BunchFiber G s) :
    (⟨s, x⟩ : ReconstructedChain G) * ⟨s, y⟩ = ⟨s, BunchFiber.mul x y⟩ := by
  refine ext_rho (max_self s) rfl ?_
  rw [rho_mul (x := ⟨s, x⟩) (y := ⟨s, y⟩) le_rfl le_rfl,
    rho_self (x := ⟨s, x⟩), rho_self (x := ⟨s, y⟩), rho_self (x := ⟨s, BunchFiber.mul x y⟩)]

/-- Cross-layer multiplication formula when `x.1 < y.1`. -/
theorem mul_of_lt {x y : ReconstructedChain G} (h : x.1 < y.1) :
    x * y = ⟨y.1, BunchFiber.mul (.grp (G.transition x.1 y.1 h.le x.2.gamma)) y.2⟩ := by
  refine ext_rho (max_eq_right h.le) rfl ?_
  rw [rho_mul h.le le_rfl, rho_of_lt h, rho_self,
    rho_self (x := ⟨y.1, BunchFiber.mul (.grp (G.transition x.1 y.1 h.le x.2.gamma)) y.2⟩)]

/-- Cross-layer multiplication formula when `y.1 < x.1`. -/
theorem mul_of_gt {x y : ReconstructedChain G} (h : y.1 < x.1) :
    x * y = ⟨x.1, BunchFiber.mul x.2 (.grp (G.transition y.1 x.1 h.le y.2.gamma))⟩ := by
  refine ext_rho (max_eq_left h.le) rfl ?_
  rw [rho_mul le_rfl h.le, rho_self, rho_of_lt h,
    rho_self (x := ⟨x.1, BunchFiber.mul x.2 (.grp (G.transition y.1 x.1 h.le y.2.gamma))⟩)]

/-- Commutativity of multiplication on `ReconstructedChain G`. -/
theorem mul_comm (x y : ReconstructedChain G) : x * y = y * x := by
  refine ext_rho (m := max x.1 y.1) rfl (max_comm y.1 x.1) ?_
  rw [rho_mul (le_max_left x.1 y.1) (le_max_right x.1 y.1),
    rho_mul (le_max_right x.1 y.1) (le_max_left x.1 y.1), BunchFiber.mul_comm]

/-- Left identity law `1 * x = x` on `ReconstructedChain G`. -/
theorem one_mul (x : ReconstructedChain G) : 1 * x = x := by
  refine ext_rho (max_eq_right bot_le) rfl ?_; rw [rho_mul bot_le le_rfl, rho_self]
  have h1 : rho x.1 (1 : ReconstructedChain G) = .grp 1 := by
    rcases (bot_le : (⊥ : G.Skeleton) ≤ x.1).lt_or_eq with hlt | heq
    · rw [rho_of_lt hlt, snd_one, BunchFiber.gamma_grp, map_one]
    · rw [← heq]; exact rho_self (x := (1 : ReconstructedChain G))
  rw [h1, BunchFiber.grp_one_mul]

/-- Right identity law `x * 1 = x` on `ReconstructedChain G`. -/
theorem mul_one (x : ReconstructedChain G) : x * 1 = x := (mul_comm x 1).trans (one_mul x)

/-- Associativity `(x * y) * z = x * (y * z)` on `ReconstructedChain G`. -/
theorem mul_assoc (x y z : ReconstructedChain G) : (x * y) * z = x * (y * z) := by
  set m := max (max x.1 y.1) z.1
  have hx : x.1 ≤ m := (le_max_left x.1 y.1).trans (le_max_left _ z.1)
  have hy : y.1 ≤ m := (le_max_right x.1 y.1).trans (le_max_left _ z.1)
  have hz : z.1 ≤ m := le_max_right (max x.1 y.1) z.1
  refine ext_rho (m := m) rfl (max_assoc x.1 y.1 z.1).symm ?_
  rw [rho_mul (max_le hx hy) hz, rho_mul hx hy, rho_mul hx (max_le hy hz), rho_mul hy hz,
    BunchFiber.mul_assoc]

/-- Commutative monoid instance on `ReconstructedChain G`. -/
noncomputable instance instCommMonoid : CommMonoid (ReconstructedChain G) where
  mul := (· * ·); one := 1; mul_assoc := mul_assoc
  one_mul := one_mul; mul_one := mul_one; mul_comm := mul_comm

/-- Residual complement on `ReconstructedChain G` acting fiberwise via `BunchFiber.rneg`. -/
@[expose] noncomputable def rneg (x : ReconstructedChain G) : ReconstructedChain G :=
  ⟨x.1, BunchFiber.rneg x.2⟩

@[simp, grind =] lemma fst_rneg (x : ReconstructedChain G) : (rneg x).1 = x.1 := rfl

@[simp, grind =] lemma snd_rneg (x : ReconstructedChain G) : (rneg x).2 = BunchFiber.rneg x.2 := rfl

@[simp] lemma rho_rneg_self (x : ReconstructedChain G) :
    rho x.1 (rneg x) = BunchFiber.rneg x.2 := rho_self (x := rneg x)

/-- Case-by-case characterization of `rneg` on `ReconstructedChain G`. -/
theorem rneg_def (x : ReconstructedChain G) :
    (G.isKappaO x.1 → rneg x = ⟨x.1, .grp x.2.gamma⁻¹⟩) ∧
    (G.isKappaJ x.1 → rneg x = ⟨x.1, .grp (lowerNeighbor x.2.gamma⁻¹)⟩) ∧
    (∀ (hs : G.isKappaI x.1) (g : G.Group x.1) (hg : g ∈ G.subgroup x.1 hs),
      x.2 = .grp g → rneg x = ⟨x.1, .dot hs ⟨g⁻¹, (G.subgroup x.1 hs).inv_mem hg⟩⟩) ∧
    (∀ (hs : G.isKappaI x.1) (g : G.Group x.1),
      g ∉ G.subgroup x.1 hs → x.2 = .grp g → rneg x = ⟨x.1, .grp g⁻¹⟩) ∧
    (∀ (hs : G.isKappaI x.1) (a : G.subgroup x.1 hs),
      x.2 = .dot hs a → rneg x = ⟨x.1, .grp a.1⁻¹⟩) := by
  rcases x with ⟨s, z⟩; dsimp only
  refine ⟨fun ho ↦ by rw [rneg, BunchFiber.rneg_of_isKappaO ho],
    fun hj ↦ by rw [rneg, BunchFiber.rneg_of_isKappaJ hj],
    fun hs g hg hx ↦ by rw [hx, rneg, BunchFiber.rneg_grp_of_isKappaI_mem hs hg],
    fun hs g hg hx ↦ by rw [hx, rneg, BunchFiber.rneg_grp_of_isKappaI_notMem hs hg],
    fun hs a hx ↦ by rw [hx, rneg, BunchFiber.rneg_dot hs a]⟩

/-- Simplified three-branch formula for `rneg` on `ReconstructedChain G` across
$\kappa_o$, $\kappa_J$, and $\kappa_I$. -/
theorem rneg_three_branches (x : ReconstructedChain G) :
    (G.isKappaO x.1 → rneg x = ⟨x.1, .grp x.2.gamma⁻¹⟩) ∧
    (G.isKappaJ x.1 → rneg x = ⟨x.1, .grp (lowerNeighbor x.2.gamma⁻¹)⟩) ∧
    (∀ hs : G.isKappaI x.1, rneg x =
      if h : BunchFiber.inH hs x.2 = true then
        ⟨x.1, .dot hs ⟨x.2.gamma⁻¹,
          (G.subgroup x.1 hs).inv_mem ((BunchFiber.inH_eq_true hs x.2).mp h).2⟩⟩
      else ⟨x.1, .grp x.2.gamma⁻¹⟩) := by
  rcases x with ⟨s, z⟩; dsimp only
  refine ⟨(rneg_def ⟨s, z⟩).1, (rneg_def ⟨s, z⟩).2.1, fun hs ↦ ?_⟩
  have h := congrArg (Sigma.mk s) (BunchFiber.rneg_of_isKappaI hs z); split_ifs at h ⊢ <;> exact h

lemma rho_rneg_of_lt {t : G.Skeleton} {x : ReconstructedChain G} (h : x.1 < t) :
    rho t (rneg x) = .grp (G.transition x.1 t h.le x.2.gamma)⁻¹ := by
  rcases x with ⟨s, a⟩
  change rho t ⟨s, BunchFiber.rneg a⟩ = .grp (G.transition s t h.le a.gamma)⁻¹
  rw [rho_of_lt (x := ⟨s, BunchFiber.rneg a⟩) h]
  rcases G.partition_cover s with ho | hj | hs
  · rw [BunchFiber.rneg_of_isKappaO ho, BunchFiber.gamma_grp, map_inv]
  · rw [BunchFiber.rneg_of_isKappaJ hj, BunchFiber.gamma_grp, G.transition_lowerNeighbor h hj,
      map_inv]
  · rw [BunchFiber.gamma_rneg_of_not_isKappaJ (fun h' ↦ G.disjoint_JI s ⟨h', hs⟩), map_inv]

@[simp] theorem rneg_rneg (x : ReconstructedChain G) : rneg (rneg x) = x := by
  rcases x with ⟨s, a⟩; simp [rneg]

private lemma fiber_rneg_lt_grp_of_lt {s t : G.Skeleton} (hst : s < t) (a : G.Group s)
    (y : BunchFiber G t) (hy : .grp (G.transition s t hst.le a) < y) :
    BunchFiber.rneg y < .grp (G.transition s t hst.le a)⁻¹ := by
  rcases G.isKappaJ_or_isKappaI_of_lt hst with hj | hi
  · rw [BunchFiber.rneg_of_isKappaJ hj, BunchFiber.grp_lt_grp]
    have := G.kappaJ_discrete t hj; rw [lowerNeighbor_lt_iff_le]
    exact (inv_lt_inv_iff.mpr (BunchFiber.grp_lt_iff.mp hy)).le
  · have hmem : (G.transition s t hst.le a)⁻¹ ∈ G.subgroup t hi :=
      (G.subgroup t hi).inv_mem (G.transition_mem_subgroup s t hst hi a)
    have hr := BunchFiber.rneg_grp_of_isKappaI_mem hi (G.transition_mem_subgroup s t hst hi a)
    rw [(BunchFiber.dot_covBy_grp hi ⟨_, hmem⟩).lt_iff_le_left, ← hr]
    exact (BunchFiber.rneg_strictAnti hy).le

private lemma fiber_grp_le_rneg_of_lt {s t : G.Skeleton} (hst : s < t) (a : G.Group s)
    (x : BunchFiber G t) (hx : x < .grp (G.transition s t hst.le a)) :
    .grp (G.transition s t hst.le a)⁻¹ ≤ BunchFiber.rneg x := by
  rcases G.isKappaJ_or_isKappaI_of_lt hst with hj | hi
  · rw [BunchFiber.rneg_of_isKappaJ hj, BunchFiber.grp_le_grp]
    have := G.kappaJ_discrete t hj; rw [← lt_iff_le_lowerNeighbor, inv_lt_inv_iff]
    cases x with | grp g => simpa using hx | dot hi' _ => exact absurd ⟨hj, hi'⟩ (G.disjoint_JI t)
  · have hmem : (G.transition s t hst.le a)⁻¹ ∈ G.subgroup t hi :=
      (G.subgroup t hi).inv_mem (G.transition_mem_subgroup s t hst hi a)
    have hr := BunchFiber.rneg_grp_of_isKappaI_mem hi (G.transition_mem_subgroup s t hst hi a)
    rw [← (BunchFiber.dot_covBy_grp hi ⟨_, hmem⟩).lt_iff_le_right, ← hr]
    exact BunchFiber.rneg_strictAnti hx

/-- Strict antitonicity of `rneg` on `ReconstructedChain G`. -/
theorem rneg_strictAnti : StrictAnti (@rneg G) := by
  intro x y hxy; rw [lt_def] at hxy ⊢
  change rho (max y.1 x.1) (rneg y) < rho (max y.1 x.1) (rneg x) ∨
    (rho (max y.1 x.1) (rneg y) = rho (max y.1 x.1) (rneg x) ∧ y.1 < x.1)
  rw [max_comm y.1 x.1]
  rcases hxy with hlt | ⟨heq, h1⟩
  · rcases lt_trichotomy x.1 y.1 with hlt_sk | heq_sk | hgt_sk
    · have hm : max x.1 y.1 = y.1 := max_eq_right hlt_sk.le
      rw [hm, rho_self, rho_of_lt hlt_sk] at hlt; rw [hm, rho_rneg_self, rho_rneg_of_lt hlt_sk]
      exact Or.inl (fiber_rneg_lt_grp_of_lt hlt_sk x.2.gamma y.2 hlt)
    · rcases x with ⟨s, a⟩; rcases y with ⟨t, b⟩; dsimp only at heq_sk hlt ⊢; subst heq_sk
      have hm : max s s = s := max_self s
      rw [hm, rho_self (x := ⟨s, a⟩), rho_self (x := ⟨s, b⟩)] at hlt
      rw [hm, rho_rneg_self ⟨s, b⟩, rho_rneg_self ⟨s, a⟩]
      exact Or.inl (BunchFiber.rneg_strictAnti hlt)
    · have hm : max x.1 y.1 = x.1 := max_eq_left hgt_sk.le
      rw [hm, rho_self, rho_of_lt hgt_sk] at hlt; rw [hm, rho_rneg_of_lt hgt_sk, rho_rneg_self]
      exact (fiber_grp_le_rneg_of_lt hgt_sk y.2.gamma x.2 hlt).lt_or_eq.imp_right fun heq' ↦
        ⟨heq', hgt_sk⟩
  · have hm : max x.1 y.1 = y.1 := max_eq_right h1.le
    rw [hm, rho_of_lt h1, rho_self] at heq; rw [hm, rho_rneg_self, rho_rneg_of_lt h1, ← heq]
    rcases G.isKappaJ_or_isKappaI_of_lt h1 with hj | hi
    · rw [BunchFiber.rneg_of_isKappaJ hj, BunchFiber.grp_lt_grp, BunchFiber.gamma_grp]
      exact Or.inl ((G.kappaJ_discrete y.1 hj).discrete _).1
    · have hmem : (G.transition x.1 y.1 h1.le x.2.gamma)⁻¹ ∈ G.subgroup y.1 hi :=
        (G.subgroup y.1 hi).inv_mem (G.transition_mem_subgroup x.1 y.1 h1 hi x.2.gamma)
      rw [BunchFiber.rneg_grp_of_isKappaI_mem hi
        (G.transition_mem_subgroup x.1 y.1 h1 hi x.2.gamma)]
      exact Or.inl (BunchFiber.dot_covBy_grp hi ⟨_, hmem⟩).lt

@[simp] theorem rneg_lt_rneg_iff {x y : ReconstructedChain G} : rneg x < rneg y ↔ y < x :=
  rneg_strictAnti.lt_iff_gt

@[simp] theorem rneg_le_rneg_iff {x y : ReconstructedChain G} : rneg x ≤ rneg y ↔ y ≤ x :=
  rneg_strictAnti.le_iff_ge

/-- Distinguished falsum element `falsum := rneg 1` in `ReconstructedChain G`. -/
@[expose] noncomputable def falsum : ReconstructedChain G := rneg 1

/-- Residual implication `himp x y := rneg (x * rneg y)` in `ReconstructedChain G`. -/
@[expose]
noncomputable def himp (x y : ReconstructedChain G) : ReconstructedChain G := rneg (x * rneg y)

noncomputable instance instHImp : HImp (ReconstructedChain G) := ⟨himp⟩

/-- Reduction of `x * y ≤ rneg z` to the single fiber `BunchFiber G (max (max x.1 y.1) z.1)`. -/
theorem mul_le_rneg_iff_fiber (x y z : ReconstructedChain G) :
    x * y ≤ rneg z ↔
      let m := max (max x.1 y.1) z.1
      BunchFiber.mul (rho m x) (rho m y) ≤ BunchFiber.rneg (rho m z) := by
  dsimp only; set m := max (max x.1 y.1) z.1
  have hm_eq : max (x * y).1 (rneg z).1 = m := rfl; rw [le_def, hm_eq]
  change rho m (x * y) < rho m (rneg z) ∨
    (rho m (x * y) = rho m (rneg z) ∧ (x * y).1 ≤ (rneg z).1) ↔ _
  rw [rho_mul (m := m) ((le_max_left x.1 y.1).trans (le_max_left _ z.1))
    ((le_max_right x.1 y.1).trans (le_max_left _ z.1))]
  rcases le_or_gt (max x.1 y.1) z.1 with hkz | hzm_lt
  · have hm : m = z.1 := max_eq_right hkz
    have hr : rho m (rneg z) = BunchFiber.rneg (rho m z) := by rw [hm, rho_rneg_self, rho_self]
    rw [hr]
    exact ⟨fun h ↦ h.elim le_of_lt (fun ⟨heq, _⟩ ↦ le_of_eq heq),
      fun h ↦ h.lt_or_eq.imp_right fun heq ↦ ⟨heq, hkz⟩⟩
  · have hm : m = max x.1 y.1 := max_eq_left hzm_lt.le
    have hzm : z.1 < m := hm ▸ hzm_lt; have hnot : ¬ (x * y).1 ≤ (rneg z).1 := not_le.mpr hzm_lt
    simp only [hnot, and_false, or_false]; rw [rho_rneg_of_lt hzm, rho_of_lt hzm]
    rcases G.isKappaJ_or_isKappaI_of_lt hzm with hj | hi
    · rw [BunchFiber.rneg_of_isKappaJ hj]; have := G.kappaJ_discrete m hj
      refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
      · have hgam : (BunchFiber.mul (rho m x) (rho m y)).gamma <
            (G.transition z.1 m hzm.le z.2.gamma)⁻¹ := by
          rcases (BunchFiber.lt_iff_gamma_lt_or_eq _ _).mp hlt with h1 | ⟨h1, _⟩
          · exact h1
          · cases hmul_eq : BunchFiber.mul (rho m x) (rho m y) with
            | grp _ => simp_all | dot hs' _ => exact absurd ⟨hj, hs'⟩ (G.disjoint_JI m)
        rw [BunchFiber.le_grp_iff]; exact lt_iff_le_lowerNeighbor.mp hgam
      · rw [BunchFiber.le_grp_iff, BunchFiber.gamma_grp] at hle
        rw [BunchFiber.lt_iff_gamma_lt_or_eq, BunchFiber.gamma_grp]
        exact Or.inl (lt_iff_le_lowerNeighbor.mpr hle)
    · have hmem : (G.transition z.1 m hzm.le z.2.gamma)⁻¹ ∈ G.subgroup m hi :=
        (G.subgroup m hi).inv_mem (G.transition_mem_subgroup z.1 m hzm hi z.2.gamma)
      rw [BunchFiber.rneg_grp_of_isKappaI_mem hi (G.transition_mem_subgroup z.1 m hzm hi z.2.gamma)]
      exact (BunchFiber.dot_covBy_grp hi ⟨_, hmem⟩).lt_iff_le_left

/-- Cyclic symmetry of `x * y ≤ rneg z` on `ReconstructedChain G`. -/
theorem mul_le_rneg_cycle (x y z : ReconstructedChain G)
    (h : x * y ≤ rneg z) : y * z ≤ rneg x := by
  rw [mul_le_rneg_iff_fiber] at h ⊢; dsimp only at h ⊢
  have hm : max (max x.1 y.1) z.1 = max (max y.1 z.1) x.1 :=
    calc max (max x.1 y.1) z.1 = max x.1 (max y.1 z.1) := max_assoc _ _ _
      _ = max (max y.1 z.1) x.1 := max_comm _ _
  have h' := BunchFiber.mul_le_rneg_cycle (rho (max (max x.1 y.1) z.1) x)
    (rho (max (max x.1 y.1) z.1) y) (rho (max (max x.1 y.1) z.1) z) h
  generalize max (max x.1 y.1) z.1 = m at hm h'; subst hm; exact h'

/-- Commutative residuation law `x * y ≤ z ↔ y ≤ x ⇨ z` on `ReconstructedChain G`. -/
theorem mul_le_iff_le_himp (x y z : ReconstructedChain G) : x * y ≤ z ↔ y ≤ x ⇨ z := by
  change x * y ≤ z ↔ y ≤ rneg (x * rneg z); refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← rneg_rneg z, mul_comm] at h
    have h1 := mul_le_rneg_cycle y x (rneg z) h; rwa [← rneg_le_rneg_iff, rneg_rneg] at h1
  · rw [← rneg_rneg y, rneg_le_rneg_iff] at h
    have h2 := mul_le_rneg_cycle (rneg z) y x (mul_le_rneg_cycle x (rneg z) y h)
    rwa [mul_comm, rneg_rneg] at h2

/-- Involution lattice instance on `ReconstructedChain G`. -/
noncomputable instance instInvolutionLattice : InvolutionLattice (ReconstructedChain G) where
  inv := rneg; inv_antitone _ _ h := rneg_le_rneg_iff.mpr h; inv_inv := rneg_rneg

/-- Commutative residuated lattice structure on `ReconstructedChain G`. -/
noncomputable instance (priority := 10) instCommResiduatedLattice :
    CommResiduatedLattice (ReconstructedChain G) where
  mul_le_iff_le_himp := mul_le_iff_le_himp _ _ _

private lemma mul_mono_right (a b c : ReconstructedChain G) (hbc : b ≤ c) : a * b ≤ a * c :=
  (mul_le_iff_le_himp a b (a * c)).mpr (le_trans hbc ((mul_le_iff_le_himp a c (a * c)).mp le_rfl))

/-- Fully distributive involutive residuated lattice instance on `ReconstructedChain G`. -/
noncomputable instance instFullyDistribInvolutiveResiduatedLattice :
    FullyDistribInvolutiveResiduatedLattice (ReconstructedChain G) where
  mul_le_iff_le_inv_mul a b c := by
    have h := mul_le_iff_le_himp a b c
    change a * b ≤ c ↔ b ≤ rneg (a * rneg c) at h; rwa [mul_comm a (rneg c)] at h
  mul_le_iff_le_mul_inv a b c := by
    have h := mul_le_iff_le_himp b a c
    change b * a ≤ c ↔ a ≤ rneg (b * rneg c) at h; rwa [mul_comm b a] at h
  mul_inf a b c := by
    rcases le_total b c with hbc | hcb
    · rw [inf_eq_left.mpr hbc, inf_eq_left.mpr (mul_mono_right a b c hbc)]
    · rw [inf_eq_right.mpr hcb, inf_eq_right.mpr (mul_mono_right a c b hcb)]
  inf_mul a b c := by
    rw [mul_comm (a ⊓ b) c, mul_comm a c, mul_comm b c]
    rcases le_total a b with hab | hba
    · rw [inf_eq_left.mpr hab, inf_eq_left.mpr (mul_mono_right c a b hab)]
    · rw [inf_eq_right.mpr hba, inf_eq_right.mpr (mul_mono_right c b a hba)]

/-- Odd bottom layer (`⊥ ∈ κ_o`): `falsum = 1`. -/
theorem falsum_eq_one_of_isKappaO (ho : G.isKappaO ⊥) : (falsum : ReconstructedChain G) = 1 := by
  change (⟨⊥, BunchFiber.rneg (.grp 1)⟩ : ReconstructedChain G) = ⟨⊥, .grp 1⟩
  rw [BunchFiber.rneg_of_isKappaO ho]; simp

private lemma lt_one_iff_le_bot_fiber (z₀ : BunchFiber G ⊥)
    (htrans : ∀ s (h : (⊥ : G.Skeleton) < s), G.transition ⊥ s h.le z₀.gamma = 1)
    (hfib : ∀ y : BunchFiber G ⊥, y < .grp 1 ↔ y ≤ z₀) (x : ReconstructedChain G) :
    x < (⟨⊥, .grp 1⟩ : ReconstructedChain G) ↔ x ≤ ⟨⊥, z₀⟩ := by
  rcases x with ⟨s, a⟩; rw [lt_def, le_def]; dsimp only; rw [max_eq_left bot_le]
  rcases (bot_le : (⊥ : G.Skeleton) ≤ s).lt_or_eq with hlt | heq
  · rw [rho_of_lt (x := ⟨⊥, .grp 1⟩) hlt, rho_of_lt (x := ⟨⊥, z₀⟩) hlt]
    simp [htrans s hlt, hlt.not_gt, hlt.not_ge]
  · subst heq; rw [rho_self (x := ⟨⊥, a⟩), rho_self (x := ⟨⊥, .grp 1⟩), rho_self (x := ⟨⊥, z₀⟩)]
    simp only [lt_irrefl, and_false, or_false, le_refl, and_true, ← le_iff_lt_or_eq]; exact hfib a

/-- Even discrete bottom layer (`⊥ ∈ κ_J`): `x < 1 ↔ x ≤ falsum`. -/
theorem lt_one_iff_le_falsum_of_isKappaJ (hj : G.isKappaJ ⊥) (x : ReconstructedChain G) :
    x < 1 ↔ x ≤ falsum := by
  have hfals : (falsum : ReconstructedChain G) = ⟨⊥, .grp (lowerNeighbor 1)⟩ := by
    change (⟨⊥, BunchFiber.rneg (.grp 1)⟩ : ReconstructedChain G) = ⟨⊥, .grp (lowerNeighbor 1)⟩
    rw [BunchFiber.rneg_of_isKappaJ hj]; simp
  rw [hfals]
  refine lt_one_iff_le_bot_fiber (.grp (lowerNeighbor 1))
    (fun s h ↦ G.transition_lowerNeighbor_one ⊥ s h hj) (fun y ↦ ?_) x
  have := G.kappaJ_discrete ⊥ hj
  cases y with | grp g => simp [lt_iff_le_lowerNeighbor] | dot hs' _ =>
    exact absurd ⟨hj, hs'⟩ (G.disjoint_JI ⊥)

/-- Even subgroup-doubled bottom layer (`⊥ ∈ κ_I`): `x < 1 ↔ x ≤ falsum`. -/
theorem lt_one_iff_le_falsum_of_isKappaI (hi : G.isKappaI ⊥) (x : ReconstructedChain G) :
    x < 1 ↔ x ≤ falsum := by
  have hfals : (falsum : ReconstructedChain G) = ⟨⊥, .dot hi 1⟩ := by
    change (⟨⊥, BunchFiber.rneg (.grp 1)⟩ : ReconstructedChain G) = ⟨⊥, .dot hi 1⟩
    rw [BunchFiber.rneg_grp_of_isKappaI_mem hi (G.subgroup ⊥ hi).one_mem]; simp
  rw [hfals]
  exact lt_one_iff_le_bot_fiber (.dot hi 1) (fun s h ↦ by simp)
    (fun y ↦ (BunchFiber.dot_covBy_grp hi (1 : G.subgroup ⊥ hi)).lt_iff_le_left) x

/-- Odd/even bottom-layer trichotomy for `ReconstructedChain G`: `falsum = 1` when `⊥ ∈ κ_o`,
and `x < 1 ↔ x ≤ falsum` for all `x` when `⊥ ∈ κ_J` or `⊥ ∈ κ_I`. -/
theorem odd_or_even :
    (G.isKappaO ⊥ → (falsum : ReconstructedChain G) = 1) ∧
    (G.isKappaJ ⊥ → ∀ x : ReconstructedChain G, x < 1 ↔ x ≤ falsum) ∧
    (G.isKappaI ⊥ → ∀ x : ReconstructedChain G, x < 1 ↔ x ≤ falsum) :=
  ⟨falsum_eq_one_of_isKappaO, lt_one_iff_le_falsum_of_isKappaJ, lt_one_iff_le_falsum_of_isKappaI⟩

end ReconstructedChain

/-! ### Section 5: Concrete Nontrivial Witnesses -/

/-- Concrete single-layer discrete bunch `intEvenBunch` with skeleton `Unit` in `κ_J` and
fiber group `Multiplicative ℤ`, reconstructing an even linearly ordered involutive residuated
lattice. -/
@[expose] noncomputable def intEvenBunch : LayerGroupBunch.{0, 0} where
  Skeleton := Unit; Group _ := Multiplicative ℤ
  transition _ _ _ := OrderMonoidHom.id (Multiplicative ℤ)
  transition_self _ := rfl; transition_comp _ _ _ _ _ := rfl
  kappaO := ∅; kappaJ := Set.univ; kappaI := ∅
  partition_cover _ := Or.inr (Or.inl trivial)
  disjoint_OJ _ h := h.1; disjoint_OI _ h := h.1; disjoint_JI _ h := h.2
  subgroup _ h := False.elim h; kappaO_subset_bot _ h := False.elim h
  transition_mem_subgroup _ _ hst := absurd hst (lt_irrefl _)
  kappaJ_discrete _ _ := inferInstance
  transition_lowerNeighbor_one _ _ hst := absurd hst (lt_irrefl _)

/-- `ReconstructedChain intEvenBunch` is nontrivial. -/
theorem intEvenBunch_nontrivial : Nontrivial (ReconstructedChain intEvenBunch) := by
  refine ⟨⟨(), .grp (Multiplicative.ofAdd (0 : ℤ))⟩,
    ⟨(), .grp (Multiplicative.ofAdd (1 : ℤ))⟩, ?_⟩
  intro h; have hgam := congrArg (fun z : ReconstructedChain intEvenBunch ↦ z.2.gamma) h
  change Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd (1 : ℤ) at hgam
  exact absurd (Multiplicative.ofAdd.injective hgam) (by decide)

/-- Concrete two-layer bunch `sugiharaThreeBunch` with skeleton `Fin 2` (`0 ∈ κ_o`, `1 ∈ κ_I`)
and fiber groups `Multiplicative ℤ` with full subgroup `⊤` on layer `1`, reconstructing an odd
involutive residuated chain (`falsum = 1`). -/
@[expose] noncomputable def sugiharaThreeBunch : LayerGroupBunch.{0, 0} where
  Skeleton := Fin 2; Group _ := Multiplicative ℤ
  transition s t _ := if s = t then OrderMonoidHom.id (Multiplicative ℤ) else 1
  transition_self s := by simp
  transition_comp r s t hrs hst := by
    ext x; fin_cases r <;> fin_cases s <;> fin_cases t <;> simp_all
  kappaO := {0}; kappaJ := ∅; kappaI := {1}
  partition_cover s := by
    fin_cases s; exacts [Or.inl (Set.mem_singleton 0), Or.inr (Or.inr (Set.mem_singleton 1))]
  disjoint_OJ _ h := h.2
  disjoint_OI s h := by
    rcases h with ⟨h0, h1⟩
    rw [Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  disjoint_JI _ h := h.1; subgroup _ _ := ⊤; kappaO_subset_bot _ h := Set.mem_singleton_iff.mp h
  transition_mem_subgroup _ _ _ _ _ := Subgroup.mem_top _
  kappaJ_discrete _ h := False.elim h
  transition_lowerNeighbor_one _ _ _ h := False.elim h

/-- `ReconstructedChain sugiharaThreeBunch` is nontrivial and has an odd idempotent unit
(`falsum = 1`). -/
theorem sugiharaThreeBunch_nontrivial_and_odd :
    Nontrivial (ReconstructedChain sugiharaThreeBunch) ∧
      (ReconstructedChain.falsum : ReconstructedChain sugiharaThreeBunch) = 1 := by
  refine ⟨⟨⟨(0 : Fin 2), .grp (1 : Multiplicative ℤ)⟩,
    ⟨(1 : Fin 2), .grp (1 : Multiplicative ℤ)⟩, ?_⟩,
    ReconstructedChain.falsum_eq_one_of_isKappaO (Set.mem_singleton (0 : Fin 2))⟩
  intro h; exact absurd (congrArg Sigma.fst h) (by decide)

end ResiduatedLattice

end PaperLib
