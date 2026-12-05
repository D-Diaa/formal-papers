module

public import PaperLib.Algebra.Loop.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Inner Mappings, Normal Subloops, Quotient Loops, and Factor Groups
Bruck's inner mapping permutations (`leftInnerPerm`, `rightInnerPerm`, `conjInnerPerm`,
`midInnerPerm`), the multiplication and inner mapping groups of a loop, the general inner-mapping
coset product expansion, normal subloops and their equivalence with coset equalities, quotient
loops with universal property and first isomorphism theorem, Nishigori's factor group theorem for
loop homomorphisms into groups, and `[Nontrivial]` separating witnesses.

## Main declarations
- `Loop.leftInnerPerm`, `Loop.rightInnerPerm`, `Loop.conjInnerPerm`, `Loop.midInnerPerm`,
  `Loop.midInnerPerm_eq_innerPerm`, `Loop.conjInnerPerm_mul_of_mem_nucleus`: Bruck's inner mapping
  permutations, inverse formulas, homomorphism equivariance, and behavior on nuclei.
- `Loop.mulGroup`, `Loop.innerMappingGroup`, `Loop.innerMappingGroup_eq_closure`: the
  multiplication group and Bruck's generator theorem for the inner mapping group.
- `Loop.mul_mul_eq_mul_innerPerm`, `Loop.mul_mul_eq_mul_conjInnerPerm_of_mem_nucleus`: general
  inner-mapping coset product expansion and its nuclear specialization.
- `Loop.IsNormalSubloop`, `Loop.isNormalSubloop_iff_generators`, `Loop.isNormalSubloop_iff_coset`,
  `Loop.isNormalSubloop_ker`, `Loop.normalSetoid`, `Loop.Quotient`, `Loop.Quotient.instLoop`,
  `Loop.Quotient.mk'`, `Loop.Quotient.lift`, `Loop.Quotient.kerEquivRange`: normal subloops,
  two-sided congruences, quotient loops, and the first isomorphism theorem.
- `Loop.rangeSubgroup`, `Loop.Quotient.groupOfHomToGroup`, `Loop.Quotient.liftGroupHom`,
  `Loop.Quotient.equivRangeGroup`: Nishigori's factor group theorem for homomorphisms into groups.
- `Loop.leftInnerPerm_ne_one_commLoop6`, `Loop.conjInnerPerm_ne_one_leftBolLoop8`,
  `Loop.exists_isNormalSubloop_leftBolLoop8`, `Loop.exists_not_isNormalSubloop_leftBolLoop8`,
  `Loop.LeftBolLoop8.toKleinFour`, `Loop.LeftBolLoop8.quotient_nontrivial`: `[Nontrivial]`
  positive and negative witnesses.
-/

@[expose] public section

namespace Loop

/-! ### Bruck's Inner Mapping Permutations -/
section InnerPerm
variable {L : Type*} [Loop L]
/-- Left inner mapping permutation `L(x, y) = L_{x * y}⁻¹ * L_x * L_y` on a loop `L`,
characterized by `(x * y) * leftInnerPerm x y z = x * (y * z)`. -/
def leftInnerPerm (x y : L) : Equiv.Perm L :=
  (Quasigroup.leftMulPerm (x * y))⁻¹ * Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm y

/-- Right inner mapping permutation `R(x, y) = R_{x * y}⁻¹ * R_y * R_x` on a loop `L`,
characterized by `rightInnerPerm x y z * (x * y) = (z * x) * y`. -/
def rightInnerPerm (x y : L) : Equiv.Perm L :=
  (Quasigroup.rightMulPerm (x * y))⁻¹ * Quasigroup.rightMulPerm y * Quasigroup.rightMulPerm x

/-- Conjugation inner mapping permutation `T_x = L_x⁻¹ * R_x` on a loop `L`, characterized by
`x * conjInnerPerm x z = z * x`. -/
def conjInnerPerm (x : L) : Equiv.Perm L :=
  (Quasigroup.leftMulPerm x)⁻¹ * Quasigroup.rightMulPerm x

/-- Middle inner mapping permutation `M(x, y) = R_y⁻¹ * L_x⁻¹ * R_y * L_x` on a loop `L`,
characterized by `x * (midInnerPerm x y z * y) = (x * z) * y`. -/
def midInnerPerm (x y : L) : Equiv.Perm L :=
  (Quasigroup.rightMulPerm y)⁻¹ * (Quasigroup.leftMulPerm x)⁻¹ *
    Quasigroup.rightMulPerm y * Quasigroup.leftMulPerm x

theorem leftInnerPerm_def (x y : L) : leftInnerPerm x y =
    (Quasigroup.leftMulPerm (x * y))⁻¹ * Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm y := rfl

theorem rightInnerPerm_def (x y : L) : rightInnerPerm x y =
    (Quasigroup.rightMulPerm (x * y))⁻¹ * Quasigroup.rightMulPerm y *
      Quasigroup.rightMulPerm x := rfl

theorem conjInnerPerm_def (x : L) :
    conjInnerPerm x = (Quasigroup.leftMulPerm x)⁻¹ * Quasigroup.rightMulPerm x := rfl

theorem midInnerPerm_def (x y : L) : midInnerPerm x y =
    (Quasigroup.rightMulPerm y)⁻¹ * (Quasigroup.leftMulPerm x)⁻¹ *
      Quasigroup.rightMulPerm y * Quasigroup.leftMulPerm x := rfl

@[simp, grind =] theorem leftInnerPerm_apply (x y z : L) :
    leftInnerPerm x y z = Quasigroup.ldiv (x * y) (x * (y * z)) := rfl

@[simp, grind =] theorem rightInnerPerm_apply (x y z : L) :
    rightInnerPerm x y z = Quasigroup.rdiv ((z * x) * y) (x * y) := rfl

@[simp, grind =] theorem conjInnerPerm_apply (x z : L) :
    conjInnerPerm x z = Quasigroup.ldiv x (z * x) := rfl

@[simp, grind =] theorem midInnerPerm_apply (x y z : L) :
    midInnerPerm x y z = Quasigroup.rdiv (Quasigroup.ldiv x ((x * z) * y)) y := rfl

@[simp, grind =] theorem leftInnerPerm_symm_apply (x y z : L) :
    (leftInnerPerm x y).symm z = Quasigroup.ldiv y (Quasigroup.ldiv x ((x * y) * z)) := rfl

@[simp, grind =] theorem rightInnerPerm_symm_apply (x y z : L) :
    (rightInnerPerm x y).symm z = Quasigroup.rdiv (Quasigroup.rdiv (z * (x * y)) y) x := rfl

@[simp, grind =] theorem conjInnerPerm_symm_apply (x z : L) :
    (conjInnerPerm x).symm z = Quasigroup.rdiv (x * z) x := rfl

@[simp, grind =] theorem midInnerPerm_symm_apply (x y z : L) :
    (midInnerPerm x y).symm z = Quasigroup.ldiv x (Quasigroup.rdiv (x * (z * y)) y) := rfl

theorem leftInnerPerm_one (x y : L) : leftInnerPerm x y 1 = 1 := by
  simp only [leftInnerPerm_apply, mul_one, ldiv_self]

theorem rightInnerPerm_one (x y : L) : rightInnerPerm x y 1 = 1 := by
  simp only [rightInnerPerm_apply, one_mul, rdiv_self]

theorem conjInnerPerm_one (x : L) : conjInnerPerm x 1 = 1 := by
  simp only [conjInnerPerm_apply, one_mul, ldiv_self]

theorem midInnerPerm_one (x y : L) : midInnerPerm x y 1 = 1 := by
  simp only [midInnerPerm_apply, mul_one, Quasigroup.ldiv_mul_cancel, rdiv_self]

/-- Characterizing identity of `leftInnerPerm`: `(x * y) * L(x, y)(z) = x * (y * z)`. -/
theorem mul_leftInnerPerm (x y z : L) : (x * y) * leftInnerPerm x y z = x * (y * z) :=
  Quasigroup.mul_ldiv_cancel (x * y) (x * (y * z))

/-- Characterizing identity of `rightInnerPerm`: `R(x, y)(z) * (x * y) = (z * x) * y`. -/
theorem rightInnerPerm_mul (x y z : L) : rightInnerPerm x y z * (x * y) = (z * x) * y :=
  Quasigroup.rdiv_mul_cancel ((z * x) * y) (x * y)

/-- Characterizing identity of `conjInnerPerm`: `x * T_x(z) = z * x`. -/
theorem mul_conjInnerPerm (x z : L) : x * conjInnerPerm x z = z * x :=
  Quasigroup.mul_ldiv_cancel x (z * x)

/-- Characterizing identity of `midInnerPerm`: `x * (M(x, y)(z) * y) = (x * z) * y`. -/
theorem mul_midInnerPerm_mul (x y z : L) : x * (midInnerPerm x y z * y) = (x * z) * y := by
  simp only [midInnerPerm_apply, Quasigroup.rdiv_mul_cancel, Quasigroup.mul_ldiv_cancel]

/-- Characterizing identity of `(leftInnerPerm x y).symm`. -/
theorem mul_mul_leftInnerPerm_symm (x y z : L) :
    x * (y * (leftInnerPerm x y).symm z) = (x * y) * z := by
  simp only [leftInnerPerm_symm_apply, Quasigroup.mul_ldiv_cancel]

/-- Characterizing identity of `(rightInnerPerm x y).symm`. -/
theorem rightInnerPerm_symm_mul_mul (x y z : L) :
    ((rightInnerPerm x y).symm z * x) * y = z * (x * y) := by
  simp only [rightInnerPerm_symm_apply, Quasigroup.rdiv_mul_cancel]

/-- Characterizing identity of `(conjInnerPerm x).symm`. -/
theorem conjInnerPerm_symm_mul (x z : L) : (conjInnerPerm x).symm z * x = x * z :=
  Quasigroup.rdiv_mul_cancel (x * z) x

/-- Characterizing identity of `(midInnerPerm x y).symm`. -/
theorem mul_midInnerPerm_symm_mul (x y z : L) :
    (x * (midInnerPerm x y).symm z) * y = x * (z * y) := by
  simp only [midInnerPerm_symm_apply, Quasigroup.mul_ldiv_cancel, Quasigroup.rdiv_mul_cancel]

theorem leftInnerPerm_eq_iff {x y z w : L} :
    leftInnerPerm x y z = w ↔ (x * y) * w = x * (y * z) := Quasigroup.ldiv_eq_iff

theorem rightInnerPerm_eq_iff {x y z w : L} :
    rightInnerPerm x y z = w ↔ w * (x * y) = (z * x) * y := Quasigroup.rdiv_eq_iff

theorem conjInnerPerm_eq_iff {x z w : L} : conjInnerPerm x z = w ↔ x * w = z * x :=
  Quasigroup.ldiv_eq_iff

theorem midInnerPerm_eq_iff {x y z w : L} :
    midInnerPerm x y z = w ↔ x * (w * y) = (x * z) * y :=
  ⟨fun h ↦ by rw [← h, mul_midInnerPerm_mul], fun h ↦ by
    rw [midInnerPerm_apply, Quasigroup.rdiv_eq_iff, Quasigroup.eq_ldiv_iff, h]⟩

/-- Factorization of `midInnerPerm x y` in terms of `leftInnerPerm`, `rightInnerPerm`, and
`conjInnerPerm`. -/
theorem midInnerPerm_eq_innerPerm (x y : L) :
    midInnerPerm x y = (conjInnerPerm y)⁻¹ * (leftInnerPerm x y)⁻¹ * conjInnerPerm (x * y) *
      rightInnerPerm x y * (conjInnerPerm x)⁻¹ := by
  simp only [midInnerPerm_def, leftInnerPerm_def, rightInnerPerm_def, conjInnerPerm_def,
    mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- Every element of `rightNucleus L` is fixed by `leftInnerPerm x y`. -/
theorem leftInnerPerm_apply_of_mem_rightNucleus {a : L} (ha : a ∈ rightNucleus L) (x y : L) :
    leftInnerPerm x y a = a := leftInnerPerm_eq_iff.mpr (ha x y)

/-- Every element of `leftNucleus L` is fixed by `rightInnerPerm x y`. -/
theorem rightInnerPerm_apply_of_mem_leftNucleus {a : L} (ha : a ∈ leftNucleus L) (x y : L) :
    rightInnerPerm x y a = a := rightInnerPerm_eq_iff.mpr (ha x y).symm

/-- Every element of `midNucleus L` is fixed by `midInnerPerm x y`. -/
theorem midInnerPerm_apply_of_mem_midNucleus {a : L} (ha : a ∈ midNucleus L) (x y : L) :
    midInnerPerm x y a = a := midInnerPerm_eq_iff.mpr (ha x y).symm

/-- Every element of `nucleus L` is fixed by `leftInnerPerm x y`. -/
theorem leftInnerPerm_apply_of_mem_nucleus {a : L} (ha : a ∈ nucleus L) (x y : L) :
    leftInnerPerm x y a = a :=
  leftInnerPerm_apply_of_mem_rightNucleus (mem_nucleus_iff.mp ha).2.2 x y

/-- Every element of `nucleus L` is fixed by `rightInnerPerm x y`. -/
theorem rightInnerPerm_apply_of_mem_nucleus {a : L} (ha : a ∈ nucleus L) (x y : L) :
    rightInnerPerm x y a = a :=
  rightInnerPerm_apply_of_mem_leftNucleus (mem_nucleus_iff.mp ha).1 x y

/-- Every element of `nucleus L` is fixed by `midInnerPerm x y`. -/
theorem midInnerPerm_apply_of_mem_nucleus {a : L} (ha : a ∈ nucleus L) (x y : L) :
    midInnerPerm x y a = a :=
  midInnerPerm_apply_of_mem_midNucleus (mem_nucleus_iff.mp ha).2.1 x y

/-- Every element of `center L` is fixed by `conjInnerPerm x`. -/
theorem conjInnerPerm_apply_of_mem_center {a : L} (ha : a ∈ center L) (x : L) :
    conjInnerPerm x a = a := conjInnerPerm_eq_iff.mpr (ha.2 x).symm

/-- In a commutative loop, every conjugation inner mapping is the identity permutation. -/
theorem conjInnerPerm_eq_one_of_isCommutative (h : IsCommutative L) (x : L) :
    conjInnerPerm x = 1 := by ext z; exact conjInnerPerm_eq_iff.mpr (h x z)

/-- In an associative loop, every left inner mapping is the identity permutation. -/
theorem leftInnerPerm_eq_one_of_mul_assoc (h : ∀ a b c : L, (a * b) * c = a * (b * c))
    (x y : L) : leftInnerPerm x y = 1 := by
  ext z; exact leftInnerPerm_eq_iff.mpr (h x y z)

/-- In an associative loop, every right inner mapping is the identity permutation. -/
theorem rightInnerPerm_eq_one_of_mul_assoc (h : ∀ a b c : L, (a * b) * c = a * (b * c))
    (x y : L) : rightInnerPerm x y = 1 := by
  ext z; exact rightInnerPerm_eq_iff.mpr (h z x y).symm

/-- In an associative loop, every middle inner mapping is the identity permutation. -/
theorem midInnerPerm_eq_one_of_mul_assoc (h : ∀ a b c : L, (a * b) * c = a * (b * c))
    (x y : L) : midInnerPerm x y = 1 := by
  ext z; exact midInnerPerm_eq_iff.mpr (h x z y).symm

/-- If `a ∈ leftNucleus L` and `conjInnerPerm y b ∈ rightNucleus L`, then `conjInnerPerm y`
distributes over `a * b`. -/
theorem conjInnerPerm_mul_of_mem_left_rightNucleus {y a b : L}
    (ha : a ∈ leftNucleus L) (hTb : conjInnerPerm y b ∈ rightNucleus L) :
    conjInnerPerm y (a * b) = conjInnerPerm y a * conjInnerPerm y b := by
  apply Quasigroup.mul_left_cancel (x := y)
  calc y * conjInnerPerm y (a * b) = (a * b) * y := mul_conjInnerPerm y (a * b)
    _ = a * (b * y) := ha b y
    _ = a * (y * conjInnerPerm y b) := by rw [mul_conjInnerPerm]
    _ = (a * y) * conjInnerPerm y b := (ha y _).symm
    _ = (y * conjInnerPerm y a) * conjInnerPerm y b := by rw [mul_conjInnerPerm]
    _ = y * (conjInnerPerm y a * conjInnerPerm y b) := hTb y _

/-- On any `conjInnerPerm y`-invariant subset `N ⊆ nucleus L`, `conjInnerPerm y` preserves
multiplication. -/
theorem conjInnerPerm_mul_of_mem_nucleus {N : Set L} (hN_nuc : N ⊆ nucleus L) {y a b : L}
    (hT : ∀ n ∈ N, conjInnerPerm y n ∈ N) (ha : a ∈ N) (hb : b ∈ N) :
    conjInnerPerm y (a * b) = conjInnerPerm y a * conjInnerPerm y b :=
  conjInnerPerm_mul_of_mem_left_rightNucleus
    (mem_nucleus_iff.mp (hN_nuc ha)).1
    (mem_nucleus_iff.mp (hN_nuc (hT b hb))).2.2
end InnerPerm

section InnerPermHom
variable {L Q : Type*} [Loop L] [Loop Q]
/-- Loop homomorphisms are equivariant with respect to `leftInnerPerm`. -/
theorem map_leftInnerPerm (f : L →* Q) (x y z : L) :
    f (leftInnerPerm x y z) = leftInnerPerm (f x) (f y) (f z) := by
  simp only [leftInnerPerm_apply, map_ldiv, map_mul]

/-- Loop homomorphisms are equivariant with respect to `rightInnerPerm`. -/
theorem map_rightInnerPerm (f : L →* Q) (x y z : L) :
    f (rightInnerPerm x y z) = rightInnerPerm (f x) (f y) (f z) := by
  simp only [rightInnerPerm_apply, map_rdiv, map_mul]

/-- Loop homomorphisms are equivariant with respect to `conjInnerPerm`. -/
theorem map_conjInnerPerm (f : L →* Q) (x z : L) :
    f (conjInnerPerm x z) = conjInnerPerm (f x) (f z) := by
  simp only [conjInnerPerm_apply, map_ldiv, map_mul]

/-- Loop homomorphisms are equivariant with respect to `midInnerPerm`. -/
theorem map_midInnerPerm (f : L →* Q) (x y z : L) :
    f (midInnerPerm x y z) = midInnerPerm (f x) (f y) (f z) := by
  simp only [midInnerPerm_apply, map_rdiv, map_ldiv, map_mul]
end InnerPermHom

/-! ### Multiplication Group and Inner Mapping Group -/
/-- The multiplication group `Mlt(L)` of a loop `L`, generated by all left and right multiplication
permutations. -/
def mulGroup (L : Type*) [Loop L] : Subgroup (Equiv.Perm L) :=
  Subgroup.closure (Set.range Quasigroup.leftMulPerm ∪ Set.range Quasigroup.rightMulPerm)

/-- The inner mapping group `Inn(L)` of a loop `L`: the stabilizer of `1` inside `mulGroup L`. -/
def innerMappingGroup (L : Type*) [Loop L] : Subgroup (Equiv.Perm L) where
  carrier := {φ : Equiv.Perm L | φ ∈ mulGroup L ∧ φ 1 = 1}
  one_mem' := ⟨one_mem _, rfl⟩
  mul_mem' {φ ψ} hφ hψ := ⟨mul_mem hφ.1 hψ.1, by change φ (ψ 1) = 1; rw [hψ.2, hφ.2]⟩
  inv_mem' {φ} hφ := ⟨inv_mem hφ.1, by
    change φ.symm 1 = 1; exact φ.injective (by rw [Equiv.apply_symm_apply, hφ.2])⟩

section InnerMappingGroup
variable {L : Type*} [Loop L]

theorem mulGroup_def :
    mulGroup L =
      Subgroup.closure (Set.range Quasigroup.leftMulPerm ∪ Set.range Quasigroup.rightMulPerm) :=
  rfl

/-- Every left multiplication permutation belongs to `mulGroup L`. -/
theorem leftMulPerm_mem_mulGroup (x : L) : Quasigroup.leftMulPerm x ∈ mulGroup L :=
  Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)

/-- Every right multiplication permutation belongs to `mulGroup L`. -/
theorem rightMulPerm_mem_mulGroup (x : L) : Quasigroup.rightMulPerm x ∈ mulGroup L :=
  Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)

@[simp, grind =] theorem mem_innerMappingGroup_iff {φ : Equiv.Perm L} :
    φ ∈ innerMappingGroup L ↔ φ ∈ mulGroup L ∧ φ 1 = 1 := Iff.rfl

/-- `innerMappingGroup L` is a subgroup of `mulGroup L`. -/
theorem innerMappingGroup_le_mulGroup : innerMappingGroup L ≤ mulGroup L := fun _ hφ ↦ hφ.1

/-- Every element of `innerMappingGroup L` fixes `1`. -/
theorem apply_one_of_mem_innerMappingGroup {φ : Equiv.Perm L} (hφ : φ ∈ innerMappingGroup L) :
    φ 1 = 1 := hφ.2

/-- Every `leftInnerPerm x y` belongs to `innerMappingGroup L`. -/
theorem leftInnerPerm_mem_innerMappingGroup (x y : L) :
    leftInnerPerm x y ∈ innerMappingGroup L :=
  ⟨mul_mem (mul_mem (inv_mem (leftMulPerm_mem_mulGroup (x * y))) (leftMulPerm_mem_mulGroup x))
    (leftMulPerm_mem_mulGroup y), leftInnerPerm_one x y⟩

/-- Every `rightInnerPerm x y` belongs to `innerMappingGroup L`. -/
theorem rightInnerPerm_mem_innerMappingGroup (x y : L) :
    rightInnerPerm x y ∈ innerMappingGroup L :=
  ⟨mul_mem (mul_mem (inv_mem (rightMulPerm_mem_mulGroup (x * y))) (rightMulPerm_mem_mulGroup y))
    (rightMulPerm_mem_mulGroup x), rightInnerPerm_one x y⟩

/-- Every `conjInnerPerm x` belongs to `innerMappingGroup L`. -/
theorem conjInnerPerm_mem_innerMappingGroup (x : L) :
    conjInnerPerm x ∈ innerMappingGroup L :=
  ⟨mul_mem (inv_mem (leftMulPerm_mem_mulGroup x)) (rightMulPerm_mem_mulGroup x),
    conjInnerPerm_one x⟩

/-- Every `midInnerPerm x y` belongs to `innerMappingGroup L`. -/
theorem midInnerPerm_mem_innerMappingGroup (x y : L) :
    midInnerPerm x y ∈ innerMappingGroup L :=
  ⟨mul_mem (mul_mem (mul_mem (inv_mem (rightMulPerm_mem_mulGroup y))
    (inv_mem (leftMulPerm_mem_mulGroup x))) (rightMulPerm_mem_mulGroup y))
    (leftMulPerm_mem_mulGroup x), midInnerPerm_one x y⟩

/-- Bruck's generator theorem: `innerMappingGroup L` is generated as a subgroup of `Equiv.Perm L`
by the permutations `leftInnerPerm x y`, `rightInnerPerm x y`, and `conjInnerPerm x`. -/
theorem innerMappingGroup_eq_closure :
    innerMappingGroup L =
      Subgroup.closure {φ : Equiv.Perm L |
        (∃ x y : L, φ = leftInnerPerm x y) ∨
        (∃ x y : L, φ = rightInnerPerm x y) ∨
        (∃ x : L, φ = conjInnerPerm x)} := by
  set I₀ := Subgroup.closure {φ : Equiv.Perm L |
    (∃ x y : L, φ = leftInnerPerm x y) ∨ (∃ x y : L, φ = rightInnerPerm x y) ∨
    (∃ x : L, φ = conjInnerPerm x)}
  apply le_antisymm
  · intro φ hφ
    have hact : ∀ ψ ∈ mulGroup L, ∀ b : L,
        (Quasigroup.leftMulPerm (ψ b))⁻¹ * ψ * Quasigroup.leftMulPerm b ∈ I₀ := by
      intro ψ hψ
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hψ
      · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) b
        · exact Subgroup.subset_closure (Or.inl ⟨x, b, rfl⟩)
        · have heq : (Quasigroup.leftMulPerm (b * x))⁻¹ * Quasigroup.rightMulPerm x *
              Quasigroup.leftMulPerm b =
              conjInnerPerm (b * x) * rightInnerPerm b x * (conjInnerPerm b)⁻¹ := by
            simp only [conjInnerPerm_def, rightInnerPerm_def, mul_inv_rev, inv_inv,
              mul_assoc, mul_inv_cancel_left]
          change (Quasigroup.leftMulPerm (b * x))⁻¹ * Quasigroup.rightMulPerm x *
            Quasigroup.leftMulPerm b ∈ I₀
          rw [heq]
          exact mul_mem (mul_mem (Subgroup.subset_closure (Or.inr (Or.inr ⟨b * x, rfl⟩)))
            (Subgroup.subset_closure (Or.inr (Or.inl ⟨b, x, rfl⟩))))
            (inv_mem (Subgroup.subset_closure (Or.inr (Or.inr ⟨b, rfl⟩))))
      · intro b; simp only [Equiv.Perm.one_apply, mul_one, inv_mul_cancel, one_mem]
      · intro ψ₁ ψ₂ _ _ ih₁ ih₂ b
        have heq : (Quasigroup.leftMulPerm ((ψ₁ * ψ₂) b))⁻¹ * (ψ₁ * ψ₂) * Quasigroup.leftMulPerm b =
            ((Quasigroup.leftMulPerm (ψ₁ (ψ₂ b)))⁻¹ * ψ₁ * Quasigroup.leftMulPerm (ψ₂ b)) *
            ((Quasigroup.leftMulPerm (ψ₂ b))⁻¹ * ψ₂ * Quasigroup.leftMulPerm b) := by
          simp only [Equiv.Perm.mul_apply, mul_assoc, mul_inv_cancel_left]
        rw [heq]; exact mul_mem (ih₁ (ψ₂ b)) (ih₂ b)
      · intro ψ _ ih b
        have hinv : ((Quasigroup.leftMulPerm (ψ (ψ⁻¹ b)))⁻¹ * ψ *
            Quasigroup.leftMulPerm (ψ⁻¹ b))⁻¹ =
            (Quasigroup.leftMulPerm (ψ⁻¹ b))⁻¹ * ψ⁻¹ * Quasigroup.leftMulPerm b := by
          have hpb : ψ (ψ⁻¹ b) = b := Equiv.apply_symm_apply ψ b
          rw [hpb]; simp only [mul_inv_rev, inv_inv, mul_assoc]
        rw [← hinv]; exact inv_mem (ih (ψ⁻¹ b))
    have hL1 : Quasigroup.leftMulPerm (1 : L) = 1 := by
      ext z; simp only [Quasigroup.leftMulPerm_apply, one_mul, Equiv.Perm.one_apply]
    simpa only [hφ.2, hL1, inv_one, one_mul, mul_one] using hact φ hφ.1 1
  · refine (Subgroup.closure_le _).mpr ?_
    rintro φ (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, rfl⟩)
    · exact leftInnerPerm_mem_innerMappingGroup x y
    · exact rightInnerPerm_mem_innerMappingGroup x y
    · exact conjInnerPerm_mem_innerMappingGroup x

/-- Every element of `innerMappingGroup L` fixes every element of `center L`. -/
theorem apply_eq_self_of_mem_center {φ : Equiv.Perm L} (hφ : φ ∈ innerMappingGroup L)
    {a : L} (ha : a ∈ center L) : φ a = a := by
  rw [innerMappingGroup_eq_closure] at hφ
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, rfl⟩)
    · exact leftInnerPerm_apply_of_mem_nucleus ha.1 x y
    · exact rightInnerPerm_apply_of_mem_nucleus ha.1 x y
    · exact conjInnerPerm_apply_of_mem_center ha x
  · rfl
  · intro ψ₁ ψ₂ _ _ ih₁ ih₂; change ψ₁ (ψ₂ a) = a; rw [ih₂, ih₁]
  · intro ψ _ ih; change ψ.symm a = a; exact ψ.injective (by rw [Equiv.apply_symm_apply, ih])
end InnerMappingGroup

/-! ### General Inner-Mapping Coset Product Expansion -/
section CosetExpansion
variable {L : Type*} [Loop L]
/-- General inner-mapping coset product expansion in an arbitrary loop `L`. -/
theorem mul_mul_eq_mul_innerPerm (x y a b : L) :
    (x * a) * (y * b) =
      (x * y) *
        (midInnerPerm (x * y) (leftInnerPerm (x * a) y b)
            (leftInnerPerm x y (conjInnerPerm y (midInnerPerm x y a))) *
          leftInnerPerm (x * a) y b) := by
  rw [mul_midInnerPerm_mul, mul_leftInnerPerm, mul_conjInnerPerm, mul_midInnerPerm_mul,
    mul_leftInnerPerm]

/-- Nuclear coset product expansion: when `a, b, conjInnerPerm y a ∈ nucleus L`, the general
inner-mapping coset product collapses to `(x * a) * (y * b) = (x * y) * (T_y(a) * b)`. -/
theorem mul_mul_eq_mul_conjInnerPerm_of_mem_nucleus {x y a b : L}
    (ha : a ∈ nucleus L) (hb : b ∈ nucleus L) (hTa : conjInnerPerm y a ∈ nucleus L) :
    (x * a) * (y * b) = (x * y) * (conjInnerPerm y a * b) := by
  have han := mem_nucleus_iff.mp ha; have hbn := mem_nucleus_iff.mp hb
  have hTan := mem_nucleus_iff.mp hTa
  calc (x * a) * (y * b) = ((x * a) * y) * b := (hbn.2.2 (x * a) y).symm
    _ = (x * (a * y)) * b := by rw [han.2.1 x y]
    _ = (x * (y * conjInnerPerm y a)) * b := by rw [mul_conjInnerPerm]
    _ = ((x * y) * conjInnerPerm y a) * b := by rw [← hTan.2.2 x y]
    _ = (x * y) * (conjInnerPerm y a * b) := hbn.2.2 (x * y) (conjInnerPerm y a)
end CosetExpansion

/-! ### Normal Subloops and Congruences -/
section NormalSubloop
variable {L : Type*} [Loop L]
/-- A subset `N` of a loop `L` is a normal subloop if it is a subloop invariant under the entire
inner mapping group `innerMappingGroup L`. -/
def IsNormalSubloop (N : Set L) : Prop :=
  IsSubloop N ∧ ∀ φ ∈ innerMappingGroup L, ∀ n ∈ N, φ n ∈ N

@[simp, grind =] theorem isNormalSubloop_iff {N : Set L} :
    IsNormalSubloop N ↔ IsSubloop N ∧ ∀ φ ∈ innerMappingGroup L, ∀ n ∈ N, φ n ∈ N := Iff.rfl

theorem IsNormalSubloop.isSubloop {N : Set L} (hN : IsNormalSubloop N) : IsSubloop N := hN.1

theorem IsNormalSubloop.apply_mem {N : Set L} (hN : IsNormalSubloop N) {φ : Equiv.Perm L}
    (hφ : φ ∈ innerMappingGroup L) {n : L} (hn : n ∈ N) : φ n ∈ N := hN.2 φ hφ n hn

theorem IsNormalSubloop.apply_mem_iff {N : Set L} (hN : IsNormalSubloop N) {φ : Equiv.Perm L}
    (hφ : φ ∈ innerMappingGroup L) (n : L) : φ n ∈ N ↔ n ∈ N :=
  ⟨fun h ↦ Equiv.symm_apply_apply φ n ▸ hN.2 φ⁻¹ (inv_mem hφ) (φ n) h, fun h ↦ hN.2 φ hφ n h⟩

theorem IsNormalSubloop.leftInnerPerm_mem {N : Set L} (hN : IsNormalSubloop N) (x y : L)
    {n : L} (hn : n ∈ N) : leftInnerPerm x y n ∈ N :=
  hN.apply_mem (leftInnerPerm_mem_innerMappingGroup x y) hn

theorem IsNormalSubloop.leftInnerPerm_symm_mem {N : Set L} (hN : IsNormalSubloop N) (x y : L)
    {n : L} (hn : n ∈ N) : (leftInnerPerm x y).symm n ∈ N :=
  hN.apply_mem (inv_mem (leftInnerPerm_mem_innerMappingGroup x y)) hn

theorem IsNormalSubloop.rightInnerPerm_mem {N : Set L} (hN : IsNormalSubloop N) (x y : L)
    {n : L} (hn : n ∈ N) : rightInnerPerm x y n ∈ N :=
  hN.apply_mem (rightInnerPerm_mem_innerMappingGroup x y) hn

theorem IsNormalSubloop.rightInnerPerm_symm_mem {N : Set L} (hN : IsNormalSubloop N) (x y : L)
    {n : L} (hn : n ∈ N) : (rightInnerPerm x y).symm n ∈ N :=
  hN.apply_mem (inv_mem (rightInnerPerm_mem_innerMappingGroup x y)) hn

theorem IsNormalSubloop.conjInnerPerm_mem {N : Set L} (hN : IsNormalSubloop N) (x : L)
    {n : L} (hn : n ∈ N) : conjInnerPerm x n ∈ N :=
  hN.apply_mem (conjInnerPerm_mem_innerMappingGroup x) hn

theorem IsNormalSubloop.conjInnerPerm_symm_mem {N : Set L} (hN : IsNormalSubloop N) (x : L)
    {n : L} (hn : n ∈ N) : (conjInnerPerm x).symm n ∈ N :=
  hN.apply_mem (inv_mem (conjInnerPerm_mem_innerMappingGroup x)) hn

theorem IsNormalSubloop.midInnerPerm_mem {N : Set L} (hN : IsNormalSubloop N) (x y : L)
    {n : L} (hn : n ∈ N) : midInnerPerm x y n ∈ N :=
  hN.apply_mem (midInnerPerm_mem_innerMappingGroup x y) hn

/-- Characterization of normal subloops by bidirectional invariance under Bruck's three families
of inner mapping generators `leftInnerPerm`, `rightInnerPerm`, and `conjInnerPerm`. -/
theorem isNormalSubloop_iff_generators {N : Set L} :
    IsNormalSubloop N ↔
      IsSubloop N ∧
      (∀ x y n : L, leftInnerPerm x y n ∈ N ↔ n ∈ N) ∧
      (∀ x y n : L, rightInnerPerm x y n ∈ N ↔ n ∈ N) ∧
      (∀ x n : L, conjInnerPerm x n ∈ N ↔ n ∈ N) := by
  refine ⟨fun hN ↦ ⟨hN.1,
    fun x y n ↦ hN.apply_mem_iff (leftInnerPerm_mem_innerMappingGroup x y) n,
    fun x y n ↦ hN.apply_mem_iff (rightInnerPerm_mem_innerMappingGroup x y) n,
    fun x n ↦ hN.apply_mem_iff (conjInnerPerm_mem_innerMappingGroup x) n⟩,
    fun ⟨hsub, hL, hR, hT⟩ ↦ ⟨hsub, fun φ hφ ↦ ?_⟩⟩
  rw [innerMappingGroup_eq_closure] at hφ
  have hiff : ∀ ψ ∈ Subgroup.closure {φ : Equiv.Perm L |
      (∃ x y : L, φ = leftInnerPerm x y) ∨ (∃ x y : L, φ = rightInnerPerm x y) ∨
      (∃ x : L, φ = conjInnerPerm x)}, ∀ n : L, ψ n ∈ N ↔ n ∈ N := fun ψ hψ ↦ by
    refine Subgroup.closure_induction ?_ (fun _ ↦ Iff.rfl)
      (fun _ _ _ _ ih₁ ih₂ n ↦ (ih₁ _).trans (ih₂ n))
      (fun ψ _ ih n ↦ (ih (ψ⁻¹ n)).symm.trans (by rw [show ψ (ψ⁻¹ n) = n from
        Equiv.apply_symm_apply ψ n])) hψ
    rintro _ (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, rfl⟩) n
    · exact hL x y n
    · exact hR x y n
    · exact hT x n
  exact fun n hn ↦ (hiff φ hφ n).mpr hn

/-- Characterization of normal subloops by Bruck's three coset equalities `x N = N x`,
`(x y) N = x (y N)`, and `(N x) y = N (x y)`. -/
theorem isNormalSubloop_iff_coset {N : Set L} :
    IsNormalSubloop N ↔
      IsSubloop N ∧
      (∀ x : L, (fun n ↦ x * n) '' N = (fun n ↦ n * x) '' N) ∧
      (∀ x y : L, (fun n ↦ (x * y) * n) '' N = (fun n ↦ x * (y * n)) '' N) ∧
      (∀ x y : L, (fun n ↦ (n * x) * y) '' N = (fun n ↦ n * (x * y)) '' N) := by
  have himg : ∀ (e₁ e₂ : Equiv.Perm L),
      (∀ n : L, e₁.symm (e₂ n) ∈ N ↔ n ∈ N) ↔ e₁ '' N = e₂ '' N := fun e₁ e₂ ↦
    ⟨fun h ↦ Set.ext fun _ ↦
      ⟨fun ⟨n, hn, hz⟩ ↦ ⟨e₂.symm (e₁ n),
        (h _).mp (by simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hn),
        hz ▸ Equiv.apply_symm_apply _ _⟩,
       fun ⟨n, hn, hz⟩ ↦ ⟨e₁.symm (e₂ n), (h n).mpr hn, hz ▸ Equiv.apply_symm_apply _ _⟩⟩,
     fun h n ↦
      ⟨fun hm ↦ by
        obtain ⟨m, hmn, heq⟩ : e₂ n ∈ e₂ '' N :=
          h ▸ ⟨e₁.symm (e₂ n), hm, Equiv.apply_symm_apply _ _⟩
        rwa [e₂.injective heq] at hmn,
       fun hn ↦ by
        obtain ⟨m, hm, heq⟩ : e₂ n ∈ e₁ '' N := h.symm ▸ ⟨n, hn, rfl⟩
        have h' : e₁.symm (e₂ n) = m := e₁.injective (by rw [Equiv.apply_symm_apply, heq])
        rwa [h']⟩⟩
  rw [isNormalSubloop_iff_generators]
  refine and_congr_right fun _ ↦ ?_
  have hT := forall_congr' fun x ↦ himg (Quasigroup.leftMulPerm x) (Quasigroup.rightMulPerm x)
  have hL := forall₂_congr fun x y ↦ himg (Quasigroup.leftMulPerm (x * y))
    (Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm y)
  have hR := forall₂_congr fun x y ↦ (himg (Quasigroup.rightMulPerm (x * y))
    (Quasigroup.rightMulPerm y * Quasigroup.rightMulPerm x)).trans eq_comm
  exact ⟨fun ⟨hl, hr, ht⟩ ↦ ⟨hT.mp ht, hL.mp hl, hR.mp hr⟩,
    fun ⟨ht, hl, hr⟩ ↦ ⟨hL.mpr hl, hR.mpr hr, hT.mpr ht⟩⟩

/-- For a normal subloop `N`, left and right coset membership coincide:
`(∃ n ∈ N, x * n = y) ↔ (∃ n ∈ N, n * x = y)`. -/
theorem IsNormalSubloop.mul_mem_iff_right {N : Set L} (hN : IsNormalSubloop N) (x y : L) :
    (∃ n ∈ N, x * n = y) ↔ (∃ n ∈ N, n * x = y) :=
  Set.ext_iff.mp ((isNormalSubloop_iff_coset.mp hN).2.1 x) y

/-- For a normal subloop `N`, `ldiv x y ∈ N ↔ rdiv y x ∈ N`. -/
theorem IsNormalSubloop.ldiv_mem_iff_rdiv_mem {N : Set L} (hN : IsNormalSubloop N) (x y : L) :
    Quasigroup.ldiv x y ∈ N ↔ Quasigroup.rdiv y x ∈ N :=
  ⟨fun h ↦ let ⟨_, hm, hmx⟩ := (hN.mul_mem_iff_right x y).mp ⟨_, h, Quasigroup.mul_ldiv_cancel x y⟩
    Quasigroup.rdiv_eq_iff.mpr hmx ▸ hm,
   fun h ↦ let ⟨_, hm, hxm⟩ := (hN.mul_mem_iff_right x y).mpr ⟨_, h, Quasigroup.rdiv_mul_cancel y x⟩
    Quasigroup.ldiv_eq_iff.mpr hxm ▸ hm⟩

/-- The trivial subloop `{1}` is normal in every loop `L`. -/
theorem isNormalSubloop_bot : IsNormalSubloop ({1} : Set L) :=
  ⟨⟨rfl, by rintro _ _ rfl rfl; exact mul_one 1, by rintro _ _ rfl rfl; exact ldiv_self 1,
    by rintro _ _ rfl rfl; exact rdiv_self 1⟩, by rintro φ hφ _ rfl; exact hφ.2⟩

/-- The whole loop `Set.univ` is a normal subloop of `L`. -/
theorem isNormalSubloop_top : IsNormalSubloop (Set.univ : Set L) :=
  ⟨isSubloop_univ, fun _ _ _ _ ↦ trivial⟩

/-- The intersection of two normal subloops is a normal subloop. -/
theorem IsNormalSubloop.inter {N K : Set L} (hN : IsNormalSubloop N) (hK : IsNormalSubloop K) :
    IsNormalSubloop (N ∩ K) :=
  ⟨hN.1.inter hK.1, fun φ hφ _ hn ↦ ⟨hN.2 φ hφ _ hn.1, hK.2 φ hφ _ hn.2⟩⟩

/-- Every subloop contained in `center L` is normal in `L`. -/
theorem isNormalSubloop_of_subset_center {N : Set L} (hN : IsSubloop N) (hZ : N ⊆ center L) :
    IsNormalSubloop N :=
  ⟨hN, fun _ hφ _ hn ↦ by rwa [apply_eq_self_of_mem_center hφ (hZ hn)]⟩

/-- The center `center L` is a normal subloop of `L`. -/
theorem isNormalSubloop_center : IsNormalSubloop (center L) :=
  isNormalSubloop_of_subset_center isSubloop_center Set.Subset.rfl

/-- The kernel `{x : L | f x = 1}` of any loop homomorphism `f : L →* Q` is a normal subloop
of `L`. -/
theorem isNormalSubloop_ker {Q : Type*} [Loop Q] (f : L →* Q) :
    IsNormalSubloop {x : L | f x = 1} := by
  have hfix : ∀ (φ : Equiv.Perm Q), φ 1 = 1 → ∀ z : Q, φ z = 1 ↔ z = 1 :=
    fun φ h1 z ↦ ⟨fun h ↦ φ.injective (h.trans h1.symm), fun h ↦ by rw [h, h1]⟩
  refine isNormalSubloop_iff_generators.mpr ⟨isSubloop_ker f,
    fun x y n ↦ by change f (leftInnerPerm x y n) = 1 ↔ f n = 1
                   rw [map_leftInnerPerm]; exact hfix _ (leftInnerPerm_one _ _) _,
    fun x y n ↦ by change f (rightInnerPerm x y n) = 1 ↔ f n = 1
                   rw [map_rightInnerPerm]; exact hfix _ (rightInnerPerm_one _ _) _,
    fun x n ↦ by change f (conjInnerPerm x n) = 1 ↔ f n = 1
                 rw [map_conjInnerPerm]; exact hfix _ (conjInnerPerm_one _) _⟩

/-- The congruence setoid associated with a normal subloop `N`, relating `x` and `y` when
`Quasigroup.ldiv x y ∈ N`. -/
def normalSetoid (N : Set L) (hN : IsNormalSubloop N) : Setoid L where
  r x y := Quasigroup.ldiv x y ∈ N
  iseqv :=
    { refl := fun x ↦ by simpa only [ldiv_self] using hN.1.one_mem
      symm := fun {x y} hxy ↦ by
        let d := Quasigroup.ldiv x y
        have heq : Quasigroup.ldiv y x = leftInnerPerm x d (rightInv d) :=
          Quasigroup.ldiv_eq_iff.mpr <| by
            calc y * leftInnerPerm x d (rightInv d)
                = (x * d) * leftInnerPerm x d (rightInv d) := by rw [Quasigroup.mul_ldiv_cancel]
              _ = x * (d * rightInv d) := mul_leftInnerPerm x d (rightInv d)
              _ = x := by rw [mul_rightInv, mul_one]
        rw [heq]; exact hN.leftInnerPerm_mem x d (hN.1.ldiv_mem hxy hN.1.one_mem)
      trans := fun {x y z} hxy hyz ↦ by
        have heq : Quasigroup.ldiv x z = Quasigroup.ldiv x y *
            (leftInnerPerm x (Quasigroup.ldiv x y)).symm (Quasigroup.ldiv y z) :=
          Quasigroup.ldiv_eq_iff.mpr <| by
            rw [mul_mul_leftInnerPerm_symm, Quasigroup.mul_ldiv_cancel, Quasigroup.mul_ldiv_cancel]
        rw [heq]; exact hN.1.mul_mem hxy (hN.leftInnerPerm_symm_mem x _ hyz) }

@[simp] theorem normalSetoid_iff {N : Set L} (hN : IsNormalSubloop N) (x y : L) :
    (normalSetoid N hN).r x y ↔ Quasigroup.ldiv x y ∈ N := Iff.rfl

/-- Multiplication respects the congruence `normalSetoid N hN`. -/
theorem normalSetoid_mul {N : Set L} (hN : IsNormalSubloop N)
    {x₁ x₂ y₁ y₂ : L} (hx : (normalSetoid N hN).r x₁ x₂) (hy : (normalSetoid N hN).r y₁ y₂) :
    (normalSetoid N hN).r (x₁ * y₁) (x₂ * y₂) := by
  change Quasigroup.ldiv (x₁ * y₁) (x₂ * y₂) ∈ N
  rw [← Quasigroup.mul_ldiv_cancel x₁ x₂, ← Quasigroup.mul_ldiv_cancel y₁ y₂,
    mul_mul_eq_mul_innerPerm, Quasigroup.ldiv_mul_cancel]
  exact hN.1.mul_mem (hN.midInnerPerm_mem _ _ (hN.leftInnerPerm_mem _ _ (hN.conjInnerPerm_mem _
    (hN.midInnerPerm_mem _ _ hx)))) (hN.leftInnerPerm_mem _ _ hy)

private theorem normalSetoid_mul_left_cancel {N : Set L} (hN : IsNormalSubloop N)
    {x u₁ u₂ : L} (h : (normalSetoid N hN).r (x * u₁) (x * u₂)) : (normalSetoid N hN).r u₁ u₂ := by
  have hu : u₁ * (leftInnerPerm x u₁).symm (Quasigroup.ldiv (x * u₁) (x * u₂)) = u₂ :=
    Quasigroup.mul_left_cancel (x := x) <| by
      rw [mul_mul_leftInnerPerm_symm, Quasigroup.mul_ldiv_cancel]
  change Quasigroup.ldiv u₁ u₂ ∈ N
  rw [Quasigroup.ldiv_eq_iff.mpr hu]; exact hN.leftInnerPerm_symm_mem x u₁ h

private theorem normalSetoid_mul_right_cancel {N : Set L} (hN : IsNormalSubloop N)
    {y v₁ v₂ : L} (h : (normalSetoid N hN).r (v₁ * y) (v₂ * y)) : (normalSetoid N hN).r v₁ v₂ := by
  have hv : (rightInnerPerm v₁ y).symm (Quasigroup.rdiv (v₂ * y) (v₁ * y)) * v₁ = v₂ :=
    Quasigroup.mul_right_cancel (x := y) <| by
      rw [rightInnerPerm_symm_mul_mul, Quasigroup.rdiv_mul_cancel]
  exact (hN.ldiv_mem_iff_rdiv_mem v₁ v₂).mpr <| Quasigroup.rdiv_eq_iff.mpr hv ▸
    hN.rightInnerPerm_symm_mem v₁ y ((hN.ldiv_mem_iff_rdiv_mem _ _).mp h)

/-- Left division respects the congruence `normalSetoid N hN`. -/
theorem normalSetoid_ldiv {N : Set L} (hN : IsNormalSubloop N)
    {x₁ x₂ y₁ y₂ : L} (hx : (normalSetoid N hN).r x₁ x₂) (hy : (normalSetoid N hN).r y₁ y₂) :
    (normalSetoid N hN).r (Quasigroup.ldiv x₁ y₁) (Quasigroup.ldiv x₂ y₂) := by
  have h1 := normalSetoid_mul hN hx ((normalSetoid N hN).refl (Quasigroup.ldiv x₁ y₁))
  rw [Quasigroup.mul_ldiv_cancel] at h1
  refine normalSetoid_mul_left_cancel hN (x := x₂) ?_
  rw [Quasigroup.mul_ldiv_cancel]
  exact (normalSetoid N hN).trans ((normalSetoid N hN).symm h1) hy

/-- Right division respects the congruence `normalSetoid N hN`. -/
theorem normalSetoid_rdiv {N : Set L} (hN : IsNormalSubloop N)
    {x₁ x₂ y₁ y₂ : L} (hx : (normalSetoid N hN).r x₁ x₂) (hy : (normalSetoid N hN).r y₁ y₂) :
    (normalSetoid N hN).r (Quasigroup.rdiv x₁ y₁) (Quasigroup.rdiv x₂ y₂) := by
  have h1 := normalSetoid_mul hN ((normalSetoid N hN).refl (Quasigroup.rdiv x₁ y₁)) hy
  rw [Quasigroup.rdiv_mul_cancel] at h1
  refine normalSetoid_mul_right_cancel hN (y := y₂) ?_
  rw [Quasigroup.rdiv_mul_cancel]
  exact (normalSetoid N hN).trans ((normalSetoid N hN).symm h1) hx
end NormalSubloop

/-! ### Quotient Loops and First Isomorphism Theorem -/
/-- The quotient loop `L / N` of a loop `L` by a normal subloop `N`. -/
def Quotient {L : Type*} [Loop L] (N : Set L) (hN : IsNormalSubloop N) : Type _ :=
  _root_.Quotient (normalSetoid N hN)

namespace Quotient
section Basic
variable {L : Type*} [Loop L] {N : Set L} (hN : IsNormalSubloop N)
/-- Canonical projection from `L` to `Loop.Quotient N hN`. -/
def mk (x : L) : Quotient N hN := _root_.Quotient.mk (normalSetoid N hN) x

/-- Quotient loop structure on `Loop.Quotient N hN`. -/
instance instLoop : Loop (Quotient N hN) where
  one := mk hN 1
  mul := _root_.Quotient.lift₂ (fun x y ↦ mk hN (x * y))
    (fun _ _ _ _ hx hy ↦ _root_.Quotient.sound (normalSetoid_mul hN hx hy))
  ldiv := _root_.Quotient.lift₂ (fun x y ↦ mk hN (Quasigroup.ldiv x y))
    (fun _ _ _ _ hx hy ↦ _root_.Quotient.sound (normalSetoid_ldiv hN hx hy))
  rdiv := _root_.Quotient.lift₂ (fun x y ↦ mk hN (Quasigroup.rdiv x y))
    (fun _ _ _ _ hx hy ↦ _root_.Quotient.sound (normalSetoid_rdiv hN hx hy))
  one_mul := _root_.Quotient.ind fun x ↦ congrArg (mk hN) (one_mul x)
  mul_one := _root_.Quotient.ind fun x ↦ congrArg (mk hN) (mul_one x)
  mul_ldiv_cancel := _root_.Quotient.ind₂ fun _ _ ↦ congrArg (mk hN) <|
    Quasigroup.mul_ldiv_cancel _ _
  ldiv_mul_cancel := _root_.Quotient.ind₂ fun _ _ ↦ congrArg (mk hN) <|
    Quasigroup.ldiv_mul_cancel _ _
  rdiv_mul_cancel := _root_.Quotient.ind₂ fun _ _ ↦ congrArg (mk hN) <|
    Quasigroup.rdiv_mul_cancel _ _
  mul_rdiv_cancel := _root_.Quotient.ind₂ fun _ _ ↦ congrArg (mk hN) <|
    Quasigroup.mul_rdiv_cancel _ _

/-- The quotient projection `L →* Loop.Quotient N hN` as a `MonoidHom`. -/
def mk' : L →* Quotient N hN where
  toFun := mk hN
  map_one' := rfl
  map_mul' _ _ := rfl

@[grind =] theorem mk'_apply (x : L) : mk' hN x = mk hN x := rfl

/-- The quotient homomorphism `mk' hN` is surjective. -/
theorem mk'_surjective : Function.Surjective (mk' hN) :=
  fun q ↦ _root_.Quotient.inductionOn q fun x ↦ ⟨x, rfl⟩

/-- Induction principle for `Loop.Quotient N hN` via `mk'`. -/
theorem ind {p : Quotient N hN → Prop} (h : ∀ x : L, p (mk' hN x)) (q : Quotient N hN) : p q :=
  _root_.Quotient.ind h q

/-- Equality of cosets in `Loop.Quotient N hN`. -/
theorem mk'_eq_mk'_iff {x y : L} : mk' hN x = mk' hN y ↔ Quasigroup.ldiv x y ∈ N :=
  _root_.Quotient.eq (r := normalSetoid N hN)

/-- The kernel of `mk' hN` is precisely `N`. -/
@[simp, grind =] theorem mk'_eq_one_iff {x : L} : mk' hN x = 1 ↔ x ∈ N :=
  (mk'_eq_mk'_iff hN (y := 1)).trans
    ⟨fun h ↦ leftInv_rightInv x ▸ hN.1.rdiv_mem hN.1.one_mem h,
     fun hx ↦ hN.1.ldiv_mem hx hN.1.one_mem⟩

/-- Universal property of the quotient loop: a loop homomorphism `f : L →* Q` vanishing on `N`
descends uniquely to `Loop.Quotient N hN →* Q`. -/
def lift {Q : Type*} [Loop Q] (f : L →* Q) (hf : ∀ n ∈ N, f n = 1) : Quotient N hN →* Q where
  toFun := _root_.Quotient.lift f fun x y hxy ↦ by
    have hfn : f (Quasigroup.ldiv x y) = 1 := hf _ hxy
    rwa [map_ldiv, Quasigroup.ldiv_eq_iff, mul_one] at hfn
  map_one' := map_one f
  map_mul' := _root_.Quotient.ind₂ fun x y ↦ map_mul f x y

@[simp, grind =] theorem lift_mk' {Q : Type*} [Loop Q] (f : L →* Q) (hf : ∀ n ∈ N, f n = 1)
    (x : L) : lift hN f hf (mk' hN x) = f x := rfl

/-- `lift hN f hf` is injective if and only if `N` contains the kernel of `f`. -/
theorem lift_injective_iff {Q : Type*} [Loop Q] (f : L →* Q) (hf : ∀ n ∈ N, f n = 1) :
    Function.Injective (lift hN f hf) ↔ ∀ x : L, f x = 1 → x ∈ N := by
  refine ⟨fun hinj x hx ↦ (mk'_eq_one_iff hN).mp (hinj (by rw [lift_mk', map_one, hx])),
    fun hker q₁ q₂ ↦ ?_⟩
  refine ind hN (p := fun a ↦ lift hN f hf a = lift hN f hf q₂ → a = q₂) (fun x ↦ ?_) q₁
  refine ind hN (p := fun b ↦ lift hN f hf (mk' hN x) = lift hN f hf b → mk' hN x = b)
    (fun y hxy ↦ ?_) q₂
  rw [lift_mk', lift_mk'] at hxy; rw [mk'_eq_mk'_iff]
  exact hker _ (by rw [map_ldiv, hxy, ldiv_self])
end Basic

section FirstIso
variable {L Q : Type*} [Loop L] [Loop Q]
/-- First isomorphism theorem for loops: the quotient of `L` by `ker f` is multiplicatively
isomorphic to `MonoidHom.mrange f`. -/
noncomputable def kerEquivRange (f : L →* Q) :
    Quotient {x : L | f x = 1} (isNormalSubloop_ker f) ≃* MonoidHom.mrange f :=
  MulEquiv.ofBijective
    ({ toFun := fun q ↦ ⟨lift (isNormalSubloop_ker f) f (fun _ h ↦ h) q,
        ind (isNormalSubloop_ker f)
          (p := fun r ↦ lift (isNormalSubloop_ker f) f (fun _ h ↦ h) r ∈ MonoidHom.mrange f)
          (fun x ↦ ⟨x, rfl⟩) q⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun q₁ q₂ ↦ Subtype.ext (map_mul _ q₁ q₂) } :
      Quotient {x : L | f x = 1} (isNormalSubloop_ker f) →* MonoidHom.mrange f)
    ⟨fun _ _ hq ↦ ((lift_injective_iff (isNormalSubloop_ker f) f (fun _ h ↦ h)).mpr
        (fun _ hx ↦ hx)) (congrArg Subtype.val hq),
      fun ⟨_, x, hx⟩ ↦ ⟨mk' (isNormalSubloop_ker f) x, Subtype.ext hx⟩⟩

@[simp] theorem kerEquivRange_apply_coe (f : L →* Q) (x : L) :
    (kerEquivRange f (mk' (isNormalSubloop_ker f) x) : Q) = f x := by
  simp only [kerEquivRange]; rfl

@[simp] theorem kerEquivRange_symm_apply (f : L →* Q) (x : L) :
    (kerEquivRange f).symm ⟨f x, ⟨x, rfl⟩⟩ = mk' (isNormalSubloop_ker f) x :=
  (kerEquivRange f).injective (Subtype.ext (by simp only [MulEquiv.apply_symm_apply,
    kerEquivRange_apply_coe]))
end FirstIso
end Quotient

/-! ### Nishigori's Factor Group Theorem -/
section FactorGroup
variable {Q G : Type*} [Loop Q] [Group G]
/-- The image of a loop homomorphism `θ : Q →* G` into a group `G` as a `Subgroup G`. -/
def rangeSubgroup (θ : Q →* G) : Subgroup G where
  carrier := Set.range θ
  one_mem' := ⟨1, map_one θ⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul θ x y⟩
  inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨leftInv x, by rw [map_leftInv, group_leftInv]⟩

@[simp, grind =] theorem coe_rangeSubgroup (θ : Q →* G) :
    (rangeSubgroup θ : Set G) = Set.range θ := rfl

@[simp, grind =] theorem mem_rangeSubgroup_iff (θ : Q →* G) {g : G} :
    g ∈ rangeSubgroup θ ↔ ∃ x : Q, θ x = g := Iff.rfl

namespace Quotient
/-- The descended injective homomorphism `Loop.Quotient (ker θ) →* G` for a loop homomorphism
`θ : Q →* G` into a group `G`. -/
def liftGroupHom (θ : Q →* G) :
    Quotient {x : Q | θ x = 1} (isNormalSubloop_ker θ) →* G :=
  lift (isNormalSubloop_ker θ) θ (fun _ h ↦ h)

@[simp, grind =] theorem liftGroupHom_mk' (θ : Q →* G) (x : Q) :
    liftGroupHom θ (mk' (isNormalSubloop_ker θ) x) = θ x := rfl

/-- `liftGroupHom θ` is injective. -/
theorem liftGroupHom_injective (θ : Q →* G) : Function.Injective (liftGroupHom θ) :=
  (lift_injective_iff (isNormalSubloop_ker θ) θ (fun _ h ↦ h)).mpr (fun _ h ↦ h)

/-- Nishigori's factor group theorem: for any loop homomorphism `θ : Q →* G` into a group `G`,
the quotient loop `Loop.Quotient (ker θ)` is associative and carries a canonical `Group` structure
sharing `Loop.toMulOneClass`. -/
@[instance_reducible]
def groupOfHomToGroup (θ : Q →* G) :
    Group (Quotient {x : Q | θ x = 1} (isNormalSubloop_ker θ)) :=
  groupOfMulAssoc fun a b c ↦ liftGroupHom_injective θ <| by simp only [map_mul, mul_assoc]

/-- The quotient factor group `Loop.Quotient (ker θ)` is multiplicatively isomorphic to the
subgroup `Loop.rangeSubgroup θ ≤ G`. -/
noncomputable def equivRangeGroup (θ : Q →* G) :
    Quotient {x : Q | θ x = 1} (isNormalSubloop_ker θ) ≃* rangeSubgroup θ :=
  MulEquiv.ofBijective
    ({ toFun := fun q ↦ ⟨liftGroupHom θ q,
        ind (isNormalSubloop_ker θ)
          (p := fun r ↦ liftGroupHom θ r ∈ rangeSubgroup θ) (fun x ↦ ⟨x, rfl⟩) q⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun q₁ q₂ ↦ Subtype.ext (map_mul _ q₁ q₂) } :
      Quotient {x : Q | θ x = 1} (isNormalSubloop_ker θ) →* rangeSubgroup θ)
    ⟨fun _ _ hq ↦ liftGroupHom_injective θ (congrArg Subtype.val hq),
      fun ⟨_, x, hx⟩ ↦ ⟨mk' (isNormalSubloop_ker θ) x, Subtype.ext hx⟩⟩

@[simp] theorem equivRangeGroup_apply_coe (θ : Q →* G) (x : Q) :
    (equivRangeGroup θ (mk' (isNormalSubloop_ker θ) x) : G) = θ x := by
  simp only [equivRangeGroup]; rfl

@[simp] theorem equivRangeGroup_symm_apply (θ : Q →* G) (x : Q) :
    (equivRangeGroup θ).symm ⟨θ x, ⟨x, rfl⟩⟩ = mk' (isNormalSubloop_ker θ) x :=
  (equivRangeGroup θ).injective (Subtype.ext (by simp only [MulEquiv.apply_symm_apply,
    equivRangeGroup_apply_coe]))
end Quotient
end FactorGroup

/-! ### `[Nontrivial]` Separating Witnesses -/
section Witnesses
/-- `CommLoop6` has a nontrivial left inner mapping permutation, witnessing non-associativity. -/
theorem leftInnerPerm_ne_one_commLoop6 : ∃ x y : CommLoop6, leftInnerPerm x y ≠ 1 := by
  refine ⟨⟨1⟩, ⟨2⟩, fun h ↦ ?_⟩
  have hmul : ((⟨1⟩ : CommLoop6) * ⟨2⟩) * ⟨3⟩ = ⟨1⟩ * (⟨2⟩ * ⟨3⟩) := by
    have h' := mul_leftInnerPerm (⟨1⟩ : CommLoop6) ⟨2⟩ ⟨3⟩
    rwa [congrArg (fun φ : Equiv.Perm CommLoop6 ↦ φ ⟨3⟩) h, Equiv.Perm.one_apply] at h'
  have hval := congrArg CommLoop6.val hmul; revert hval; decide

/-- `LeftBolLoop8` has a nontrivial conjugation inner mapping permutation. -/
theorem conjInnerPerm_ne_one_leftBolLoop8 : ∃ x : LeftBolLoop8, conjInnerPerm x ≠ 1 := by
  refine ⟨⟨true, true, false⟩, fun h ↦ ?_⟩
  have hmul : (⟨true, true, false⟩ : LeftBolLoop8) * ⟨true, false, false⟩ =
      ⟨true, false, false⟩ * ⟨true, true, false⟩ := by
    have h' := mul_conjInnerPerm (⟨true, true, false⟩ : LeftBolLoop8) ⟨true, false, false⟩
    rwa [congrArg (fun φ : Equiv.Perm LeftBolLoop8 ↦ φ ⟨true, false, false⟩) h,
      Equiv.Perm.one_apply] at h'
  have hc := congrArg LeftBolLoop8.c hmul; revert hc; decide

/-- Surjective loop homomorphism from the non-associative `LeftBolLoop8` onto the Klein four-group
`Equiv.Perm Bool × Equiv.Perm Bool`, projecting onto the first two Boolean coordinates. -/
def LeftBolLoop8.toKleinFour : LeftBolLoop8 →* Equiv.Perm Bool × Equiv.Perm Bool where
  toFun x :=
    let flip : Equiv.Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    (if x.a then flip else 1, if x.b then flip else 1)
  map_one' := rfl
  map_mul' x y := by
    let flip : Equiv.Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    have hmul : ∀ u v : Bool,
        (if xor u v then flip else 1) = (if u then flip else 1) * (if v then flip else 1) := by
      intro u v; cases u <;> cases v <;> ext b <;> cases b <;> rfl
    exact Prod.ext (hmul x.a y.a) (hmul x.b y.b)

private theorem perm_bool_eq_one_or_not (σ : Equiv.Perm Bool) :
    σ = 1 ∨ σ = ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ := by
  cases h : σ false <;> [left; right] <;> ext b <;> cases b
  · exact h
  · cases h1 : σ true with
    | false => exact Bool.noConfusion (σ.injective (h1.trans h.symm)) | true => rfl
  · exact h
  · cases h1 : σ true with
    | false => rfl | true => exact Bool.noConfusion (σ.injective (h1.trans h.symm))

/-- `LeftBolLoop8.toKleinFour` is surjective onto `Equiv.Perm Bool × Equiv.Perm Bool`. -/
theorem LeftBolLoop8.toKleinFour_surjective : Function.Surjective LeftBolLoop8.toKleinFour := by
  rintro ⟨u, v⟩
  rcases perm_bool_eq_one_or_not u with rfl | rfl <;>
    rcases perm_bool_eq_one_or_not v with rfl | rfl
  · exact ⟨⟨false, false, false⟩, rfl⟩
  · exact ⟨⟨false, true, false⟩, rfl⟩
  · exact ⟨⟨true, false, false⟩, rfl⟩
  · exact ⟨⟨true, true, false⟩, rfl⟩

/-- The factor group `Loop.Quotient (ker LeftBolLoop8.toKleinFour)` obtained via
`Quotient.groupOfHomToGroup` is nontrivial, even though `LeftBolLoop8` is non-associative. -/
theorem LeftBolLoop8.quotient_nontrivial :
    Nontrivial (Quotient {x : LeftBolLoop8 | LeftBolLoop8.toKleinFour x = 1}
      (isNormalSubloop_ker LeftBolLoop8.toKleinFour)) := by
  refine ⟨⟨Quotient.mk' _ ⟨false, false, false⟩, Quotient.mk' _ ⟨true, false, false⟩, fun h ↦ ?_⟩⟩
  have h1 := congrArg (Quotient.liftGroupHom LeftBolLoop8.toKleinFour) h
  simp only [Quotient.liftGroupHom_mk'] at h1
  exact Bool.noConfusion (congrArg (fun p : Equiv.Perm Bool × Equiv.Perm Bool ↦ p.1 false) h1)

/-- `LeftBolLoop8` admits a nontrivial proper normal subloop. -/
theorem exists_isNormalSubloop_leftBolLoop8 :
    ∃ N : Set LeftBolLoop8, IsNormalSubloop N ∧ N ≠ {1} ∧ N ≠ Set.univ := by
  refine ⟨{x : LeftBolLoop8 | LeftBolLoop8.toKleinFour x = 1},
    isNormalSubloop_ker LeftBolLoop8.toKleinFour, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (⟨false, false, true⟩ : LeftBolLoop8) ∈
        {x : LeftBolLoop8 | LeftBolLoop8.toKleinFour x = 1} := rfl
    rw [h] at hmem; exact Bool.noConfusion (congrArg LeftBolLoop8.c hmem)
  · have hmem : (⟨true, false, false⟩ : LeftBolLoop8) ∈
        {x : LeftBolLoop8 | LeftBolLoop8.toKleinFour x = 1} := by rw [h]; trivial
    exact Bool.noConfusion (congrArg (fun p : Equiv.Perm Bool × Equiv.Perm Bool ↦ p.1 false) hmem)

/-- `LeftBolLoop8` admits a nontrivial non-normal subloop, showing normality is strictly stronger
than being a subloop. -/
theorem exists_not_isNormalSubloop_leftBolLoop8 :
    ∃ H : Set LeftBolLoop8, IsSubloop H ∧ ¬ IsNormalSubloop H := by
  let H : Set LeftBolLoop8 := {x : LeftBolLoop8 | x.b = false ∧ x.c = false}
  refine ⟨H, ⟨⟨rfl, rfl⟩, ?_, ?_, ?_⟩, fun hN ↦ ?_⟩
  · rintro ⟨a, _, _⟩ ⟨d, _, _⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, by change xor (xor false false) (a && false && d) = false; cases a <;> rfl⟩
  · rintro ⟨a, _, _⟩ ⟨d, _, _⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, by change xor (xor false false) (a && false && xor a d) = false; cases a <;> rfl⟩
  · rintro ⟨a, _, _⟩ ⟨d, _, _⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, by
      change xor (xor false false) (xor a d && xor false false && d) = false
      cases a <;> cases d <;> rfl⟩
  · have hT := hN.conjInnerPerm_mem ⟨true, true, false⟩ (show (⟨true, false, false⟩ : _) ∈ H from
      ⟨rfl, rfl⟩)
    have hT_eq : conjInnerPerm (⟨true, true, false⟩ : LeftBolLoop8) ⟨true, false, false⟩ =
        ⟨true, false, true⟩ := by rw [conjInnerPerm_eq_iff]; decide
    rw [hT_eq] at hT; exact Bool.noConfusion hT.2
end Witnesses

end Loop
