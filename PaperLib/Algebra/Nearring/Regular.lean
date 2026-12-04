module

public import PaperLib.Algebra.Nearring.Ideal
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod

/-!
# Regular and $P$-Regular Nearrings

Theory of von Neumann regular right nearrings and $P$-regular right nearrings modulo an arbitrary
subset $P \subseteq N$:

1. Regular right nearrings (`Nearring.IsRegular`), witnessing the existence of `y : N` satisfying
   `x * y * x = x` for every `x : N` (`Nearring.IsRegular.witness`,
   `Nearring.IsRegular.witness_spec`), together with regularity of every division ring
   (`Nearring.isRegular_of_divisionRing`) and `ZMod 2` (`Nearring.isRegular_zmod_two`), and
   non-regularity of `ℤ` (`Nearring.not_isRegular_int`) and the non-distributive product nearring
   `ℤ × Nearring.LeftConst ℤ` (`Nearring.not_isRegular_int_prod_leftConst`).
2. $P$-regular right nearrings (`Nearring.IsPRegular`), witnessing `x * y * x - x ∈ P` for every
   `x : N` (`Nearring.IsPRegular.witness`, `Nearring.IsPRegular.witness_spec`), additive
   decomposition formulas and bidirectional equivalences (`Nearring.mul_sub_self_eq_iff_eq_neg_add`,
   `Nearring.IsPRegular.exists_mem_and_mul_sub_eq`,
   `Nearring.isPRegular_iff_exists_mem_and_mul_sub_eq`,
   `Nearring.IsPRegular.exists_eq_neg_add_mul_self`,
   `Nearring.isPRegular_iff_exists_eq_neg_add_mul_self`,
   `Nearring.IsPRegular.exists_mem_and_eq_add_mul_self`,
   `Nearring.IsAddSubgroupSet.isPRegular_iff_exists_eq_add_mul_self`), monotonicity in `P`
   (`Nearring.IsPRegular.mono`), equivalence between `{0}`-regularity and regularity
   (`Nearring.isPRegular_singleton_zero_iff_isRegular`), `{0}`-regularity of division rings
   (`Nearring.isPRegular_singleton_zero_of_divisionRing`), and the left-identity criterion for right
   $N$-subgroups (`Nearring.isPRegular_of_one_mem_of_isRightNSubgroup`).
3. Concrete separating witnesses across `{0}`, `2ℤ`, and `4ℤ` in `ℤ`
   (`Nearring.not_isPRegular_singleton_zero_int`, `Nearring.isPRegular_zmultiples_two_int`,
   `Nearring.not_isPRegular_zmultiples_four_int`) and the proper, nonzero two-sided ideal
   `Nearring.prodFstEvenSet` on the non-distributive, non-regular nearring
   `ℤ × Nearring.LeftConst ℤ` (`Nearring.isIdeal_prodFstEvenSet`,
   `Nearring.isPRegular_prodFstEvenSet`, `Nearring.exists_nontrivial_isPRegular`).

## Main declarations
- `Nearring.IsRegular`, `Nearring.IsRegular.witness`, `Nearring.IsRegular.witness_spec`:
  regular right nearrings and chosen regularity witnesses.
- `Nearring.isRegular_of_divisionRing`, `Nearring.isRegular_zmod_two`,
  `Nearring.not_isRegular_int`, `Nearring.not_isRegular_int_prod_leftConst`:
  positive and negative regularity witnesses on division rings, `ZMod 2`, `ℤ`, and
  `ℤ × Nearring.LeftConst ℤ`.
- `Nearring.IsPRegular`, `Nearring.IsPRegular.witness`, `Nearring.IsPRegular.witness_spec`:
  $P$-regular right nearrings and chosen $P$-regularity witnesses.
- `Nearring.mul_sub_self_eq_iff_eq_neg_add`,
  `Nearring.IsPRegular.exists_mem_and_mul_sub_eq`,
  `Nearring.isPRegular_iff_exists_mem_and_mul_sub_eq`,
  `Nearring.IsPRegular.exists_eq_neg_add_mul_self`,
  `Nearring.isPRegular_iff_exists_eq_neg_add_mul_self`,
  `Nearring.IsPRegular.exists_mem_and_eq_add_mul_self`,
  `Nearring.IsAddSubgroupSet.isPRegular_iff_exists_eq_add_mul_self`: additive decompositions and
  two-way equivalences for $P$-regular nearrings.
- `Nearring.IsPRegular.mono`, `Nearring.isPRegular_singleton_zero_iff_isRegular`,
  `Nearring.isPRegular_singleton_zero_of_divisionRing`,
  `Nearring.isPRegular_of_one_mem_of_isRightNSubgroup`: monotonicity, `{0}`-regularity equivalence,
  division-ring specialization, and left-identity $P$-regularity criterion.
- `Nearring.not_isPRegular_singleton_zero_int`, `Nearring.isPRegular_zmultiples_two_int`,
  `Nearring.not_isPRegular_zmultiples_four_int`, `Nearring.prodFstEvenSet`,
  `Nearring.isIdeal_prodFstEvenSet`, `Nearring.isPRegular_prodFstEvenSet`,
  `Nearring.exists_nontrivial_isPRegular`: concrete $P$-regularity and non-$P$-regularity witnesses
  on `ℤ` and `ℤ × Nearring.LeftConst ℤ`.
-/

@[expose] public section

section RegularAndPRegularNearrings

namespace Nearring

section GeneralNearring

/-- A right nearring `N` is regular if for every `x : N` there exists `y : N` such that
`x * y * x = x`. -/
def IsRegular (N : Type*) [Nearring N] : Prop :=
  ∀ x : N, ∃ y : N, x * y * x = x

/-- Definitional formula for `Nearring.IsRegular`. -/
theorem isRegular_def (N : Type*) [Nearring N] :
    IsRegular N = (∀ x : N, ∃ y : N, x * y * x = x) :=
  rfl

/-- Characterization of `Nearring.IsRegular N` via elementwise witnesses `x * y * x = x`. -/
@[simp, grind =]
theorem isRegular_iff (N : Type*) [Nearring N] :
    IsRegular N ↔ ∀ x : N, ∃ y : N, x * y * x = x :=
  Iff.rfl

variable {N : Type*} [Nearring N]

/-- Chosen regularity witness `y : N` satisfying `x * y * x = x` in a regular right nearring. -/
noncomputable def IsRegular.witness (h : IsRegular N) (x : N) : N :=
  (h x).choose

/-- Definitional formula for `Nearring.IsRegular.witness`. -/
theorem IsRegular.witness_def (h : IsRegular N) (x : N) :
    h.witness x = (h x).choose :=
  rfl

/-- For every element `x` of a regular right nearring `N`, `h.witness x` satisfies
`x * h.witness x * x = x`. -/
@[simp, grind =]
theorem IsRegular.witness_spec (h : IsRegular N) (x : N) :
    x * h.witness x * x = x :=
  (h x).choose_spec

/-- A right nearring `N` is `P`-regular with respect to a subset `P ⊆ N` if for every `x : N`
there exists `y : N` such that `x * y * x - x ∈ P`. -/
def IsPRegular (P : Set N) : Prop :=
  ∀ x : N, ∃ y : N, x * y * x - x ∈ P

/-- Definitional formula for `Nearring.IsPRegular`. -/
theorem isPRegular_def (P : Set N) :
    IsPRegular P = (∀ x : N, ∃ y : N, x * y * x - x ∈ P) :=
  rfl

/-- Characterization of `Nearring.IsPRegular P` via elementwise witnesses `x * y * x - x ∈ P`. -/
@[simp, grind =]
theorem isPRegular_iff {P : Set N} :
    IsPRegular P ↔ ∀ x : N, ∃ y : N, x * y * x - x ∈ P :=
  Iff.rfl

/-- Chosen `P`-regularity witness `y : N` satisfying `x * y * x - x ∈ P`. -/
noncomputable def IsPRegular.witness {P : Set N} (h : IsPRegular P) (x : N) : N :=
  (h x).choose

/-- Definitional formula for `Nearring.IsPRegular.witness`. -/
theorem IsPRegular.witness_def {P : Set N} (h : IsPRegular P) (x : N) :
    h.witness x = (h x).choose :=
  rfl

/-- For every element `x` of a `P`-regular right nearring `N`, `h.witness x` satisfies
`x * h.witness x * x - x ∈ P`. -/
@[simp, grind .]
theorem IsPRegular.witness_spec {P : Set N} (h : IsPRegular P) (x : N) :
    x * h.witness x * x - x ∈ P :=
  (h x).choose_spec

/-- In a right nearring `N`, `x * y * x - x = p` if and only if `x = -p + x * y * x`. -/
theorem mul_sub_self_eq_iff_eq_neg_add (x y p : N) :
    x * y * x - x = p ↔ x = -p + x * y * x := by
  constructor
  · rintro rfl
    rw [neg_sub, sub_add_cancel]
  · intro hx
    nth_rw 3 [hx]
    rw [sub_eq_add_neg, neg_add_rev, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

/-- In a `P`-regular right nearring `N`, for every `x : N` there exist `p ∈ P` and `y : N` such
that `x * y * x - x = p`. -/
theorem IsPRegular.exists_mem_and_mul_sub_eq {P : Set N} (h : IsPRegular P) (x : N) :
    ∃ p ∈ P, ∃ y : N, x * y * x - x = p := by
  obtain ⟨y, hy⟩ := h x
  exact ⟨x * y * x - x, hy, y, rfl⟩

/-- A right nearring `N` is `P`-regular with respect to a subset `P ⊆ N` if and only if for every
`x : N` there exist `p ∈ P` and `y : N` such that `x * y * x - x = p`. -/
theorem isPRegular_iff_exists_mem_and_mul_sub_eq {P : Set N} :
    IsPRegular P ↔ ∀ x : N, ∃ p ∈ P, ∃ y : N, x * y * x - x = p :=
  ⟨fun h ↦ h.exists_mem_and_mul_sub_eq, fun h x ↦ by
    obtain ⟨p, hp, y, rfl⟩ := h x
    exact ⟨y, hp⟩⟩

/-- In a `P`-regular right nearring `N`, for every `x : N` there exist `p ∈ P` and `y : N` such
that `x = -p + x * y * x`. -/
theorem IsPRegular.exists_eq_neg_add_mul_self {P : Set N} (h : IsPRegular P) (x : N) :
    ∃ p ∈ P, ∃ y : N, x = -p + x * y * x := by
  obtain ⟨y, hy⟩ := h x
  exact ⟨x * y * x - x, hy, y, (mul_sub_self_eq_iff_eq_neg_add x y _).mp rfl⟩

/-- A right nearring `N` is `P`-regular with respect to a subset `P ⊆ N` if and only if for every
`x : N` there exist `p ∈ P` and `y : N` such that `x = -p + x * y * x`. -/
theorem isPRegular_iff_exists_eq_neg_add_mul_self {P : Set N} :
    IsPRegular P ↔ ∀ x : N, ∃ p ∈ P, ∃ y : N, x = -p + x * y * x :=
  ⟨fun h ↦ h.exists_eq_neg_add_mul_self, fun h x ↦ by
    obtain ⟨p, hp, y, hx⟩ := h x
    exact ⟨y, (mul_sub_self_eq_iff_eq_neg_add x y p).mpr hx ▸ hp⟩⟩

/-- If `N` is `P`-regular and `P` is an additive subgroup subset of `N`, then for every `x : N`
there exist `p' ∈ P` and `y : N` such that `x = p' + x * y * x`. -/
theorem IsPRegular.exists_mem_and_eq_add_mul_self {P : Set N} (h : IsPRegular P)
    (hP : IsAddSubgroupSet P) (x : N) :
    ∃ p' ∈ P, ∃ y : N, x = p' + x * y * x := by
  obtain ⟨p, hp, y, hx⟩ := h.exists_eq_neg_add_mul_self x
  exact ⟨-p, hP.neg_mem hp, y, hx⟩

/-- For an additive subgroup subset `P ⊆ N`, the right nearring `N` is `P`-regular if and only if
for every `x : N` there exist `p' ∈ P` and `y : N` such that `x = p' + x * y * x`. -/
theorem IsAddSubgroupSet.isPRegular_iff_exists_eq_add_mul_self {P : Set N}
    (hP : IsAddSubgroupSet P) :
    IsPRegular P ↔ ∀ x : N, ∃ p' ∈ P, ∃ y : N, x = p' + x * y * x :=
  ⟨fun h ↦ h.exists_mem_and_eq_add_mul_self hP, fun h x ↦ by
    obtain ⟨p', hp', y, hx⟩ := h x
    have hx' : x = -(-p') + x * y * x := by rwa [neg_neg]
    exact ⟨y, (mul_sub_self_eq_iff_eq_neg_add x y (-p')).mpr hx' ▸ hP.neg_mem hp'⟩⟩

/-- Monotonicity of `Nearring.IsPRegular` with respect to subset inclusion `P₁ ⊆ P₂`. -/
theorem IsPRegular.mono {P₁ P₂ : Set N} (hsub : P₁ ⊆ P₂) (h : IsPRegular P₁) :
    IsPRegular P₂ :=
  fun x ↦ ⟨h.witness x, hsub (h.witness_spec x)⟩

/-- Every right nearring `N` is `Set.univ`-regular. -/
theorem isPRegular_univ : IsPRegular (Set.univ : Set N) :=
  fun _ ↦ ⟨0, Set.mem_univ _⟩

/-- Every regular right nearring `N` is `P`-regular with respect to any subset `P ⊆ N` containing
`0`. -/
theorem IsRegular.isPRegular_of_zero_mem {P : Set N} (hreg : IsRegular N) (h0 : (0 : N) ∈ P) :
    IsPRegular P := by
  intro x
  refine ⟨hreg.witness x, ?_⟩
  rw [hreg.witness_spec x, sub_self]
  exact h0

/-- If a right nearring `N` is `{0}`-regular, then `N` is regular. -/
theorem isRegular_of_isPRegular_singleton_zero (h : IsPRegular ({0} : Set N)) :
    IsRegular N := by
  intro x
  obtain ⟨y, hy⟩ := h x
  exact ⟨y, sub_eq_zero.mp (Set.mem_singleton_iff.mp hy)⟩

/-- Every regular right nearring `N` is `{0}`-regular. -/
theorem isPRegular_singleton_zero_of_isRegular (h : IsRegular N) :
    IsPRegular ({0} : Set N) :=
  h.isPRegular_of_zero_mem (Set.mem_singleton 0)

/-- A right nearring `N` is `{0}`-regular if and only if `N` is regular. -/
theorem isPRegular_singleton_zero_iff_isRegular :
    IsPRegular ({0} : Set N) ↔ IsRegular N :=
  ⟨isRegular_of_isPRegular_singleton_zero, isPRegular_singleton_zero_of_isRegular⟩

/-- In a right nearring `N` equipped with a left multiplicative identity `1`, if `P` is a right
`N`-subgroup containing `1`, then `N` is `P`-regular. -/
theorem isPRegular_of_one_mem_of_isRightNSubgroup [One N]
    (hone_mul : ∀ x : N, (1 : N) * x = x) {P : Set N}
    (hP : IsRightNSubgroup P) (h1 : (1 : N) ∈ P) :
    IsPRegular P := by
  intro x
  refine ⟨1, ?_⟩
  rw [← hone_mul (x * 1 * x - x)]
  exact hP.mul_mem_of_mem_left h1 (x * 1 * x - x)

/-- No right nearring `N` is `∅`-regular. -/
theorem not_isPRegular_empty : ¬ IsPRegular (∅ : Set N) := by
  intro h
  obtain ⟨_, hy⟩ := h 0
  exact hy

end GeneralNearring

section DivisionRingAndConcreteWitnesses

/-- Every division ring `D` is a regular right nearring. -/
theorem isRegular_of_divisionRing (D : Type*) [DivisionRing D] : IsRegular D := by
  intro x
  by_cases hx : x = 0
  · subst hx
    exact ⟨0, by rw [Nearring.zero_mul, Nearring.zero_mul]⟩
  · exact ⟨x⁻¹, by rw [mul_inv_cancel₀ hx, one_mul]⟩

/-- The finite field `ZMod 2` is a nontrivial regular right nearring. -/
theorem isRegular_zmod_two : IsRegular (ZMod 2) :=
  isRegular_of_divisionRing (ZMod 2)

/-- Every division ring `D` is `{0}`-regular as a right nearring. -/
theorem isPRegular_singleton_zero_of_divisionRing (D : Type*) [DivisionRing D] :
    IsPRegular ({0} : Set D) :=
  isPRegular_singleton_zero_of_isRegular (isRegular_of_divisionRing D)

/-- The ring of integers `ℤ` is not a regular nearring because `2 * y * 2 = 2` has no integer
solution. -/
theorem not_isRegular_int : ¬ IsRegular ℤ := by
  intro h
  obtain ⟨y, hy⟩ := h 2
  omega

/-- The non-distributive product nearring `ℤ × LeftConst ℤ` is not regular. -/
theorem not_isRegular_int_prod_leftConst :
    ¬ IsRegular (ℤ × LeftConst ℤ) := by
  intro h
  obtain ⟨y, hy⟩ := h (2, ⟨0⟩)
  have h1 := congr_arg Prod.fst hy
  rw [Prod.fst_mul, Prod.fst_mul] at h1
  dsimp at h1
  omega

/-- Although `{0}` is a two-sided ideal of `ℤ`, the nearring `ℤ` is not `{0}`-regular. -/
theorem not_isPRegular_singleton_zero_int :
    ¬ IsPRegular ({0} : Set ℤ) :=
  fun h ↦ not_isRegular_int (isRegular_of_isPRegular_singleton_zero h)

/-- Relative to the proper, nonzero two-sided ideal `AddSubgroup.zmultiples (2 : ℤ)`, the
non-regular nearring `ℤ` is `(2ℤ)`-regular since `x * 1 * x - x = x * (x - 1)` is always even. -/
theorem isPRegular_zmultiples_two_int :
    IsPRegular (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) := by
  intro x
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self x
  refine ⟨1, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩⟩
  rw [Int.zsmul_eq_mul, mul_one, ← mul_sub_one, hk, mul_two]

/-- Relative to the proper two-sided ideal `AddSubgroup.zmultiples (4 : ℤ)`, the nearring `ℤ` is
not `(4ℤ)`-regular because `2 * y * 2 - 2 = 4 * y - 2` is never divisible by `4`. -/
theorem not_isPRegular_zmultiples_four_int :
    ¬ IsPRegular (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ) := by
  intro h
  obtain ⟨y, hy⟩ := h 2
  rcases AddSubgroup.mem_zmultiples_iff.mp hy with ⟨k, hk⟩
  rw [Int.zsmul_eq_mul] at hk
  omega

/-- The subset `{p | p.1 ∈ 2ℤ}` of the non-distributive product nearring `ℤ × LeftConst ℤ`. -/
def prodFstEvenSet : Set (ℤ × LeftConst ℤ) :=
  {p : ℤ × LeftConst ℤ | p.1 ∈ (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ)}

/-- Definitional formula for `Nearring.prodFstEvenSet`. -/
theorem prodFstEvenSet_def :
    prodFstEvenSet = {p : ℤ × LeftConst ℤ | p.1 ∈ (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ)} :=
  rfl

/-- Membership in `prodFstEvenSet` holds if and only if the first coordinate belongs to `2ℤ`. -/
@[simp, grind =]
theorem mem_prodFstEvenSet_iff {p : ℤ × LeftConst ℤ} :
    p ∈ prodFstEvenSet ↔ p.1 ∈ (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) :=
  Iff.rfl

/-- The subset `prodFstEvenSet` is a two-sided ideal of `ℤ × LeftConst ℤ`. -/
theorem isIdeal_prodFstEvenSet :
    PaperLib.Nearring.IsIdeal prodFstEvenSet := by
  have hAdd : IsAddSubgroupSet prodFstEvenSet := by
    rw [isAddSubgroupSet_iff]
    refine ⟨(PaperLib.Nearring.isIdeal_zmultiples_int 2).zero_mem, ?_, ?_⟩
    · intro a b ha hb
      rw [mem_prodFstEvenSet_iff, Prod.fst_add]
      exact (PaperLib.Nearring.isIdeal_zmultiples_int 2).add_mem ha hb
    · intro a ha
      rw [mem_prodFstEvenSet_iff, Prod.fst_neg]
      exact (PaperLib.Nearring.isIdeal_zmultiples_int 2).neg_mem ha
  rw [PaperLib.Nearring.isIdeal_iff_forall]
  refine ⟨PaperLib.Nearring.isNormalAddSubgroup_of_addComm add_comm hAdd, ?_, ?_⟩
  · intro s hs n
    rw [mem_prodFstEvenSet_iff, Prod.fst_mul]
    exact (PaperLib.Nearring.isIdeal_zmultiples_int 2).mul_right_mem hs n.1
  · intro s hs n₁ n₂
    rw [mem_prodFstEvenSet_iff, Prod.fst_sub, Prod.fst_mul, Prod.fst_add, Prod.fst_mul]
    exact (PaperLib.Nearring.isIdeal_zmultiples_int 2).mul_add_sub_mul_mem hs n₁.1 n₂.1

/-- The two-sided ideal `prodFstEvenSet` is strictly nonzero (`≠ {0}`). -/
theorem prodFstEvenSet_ne_singleton_zero :
    prodFstEvenSet ≠ {0} := fun h ↦ by
  have h0 : ((0, ⟨1⟩) : ℤ × LeftConst ℤ) ∈ prodFstEvenSet :=
    (PaperLib.Nearring.isIdeal_zmultiples_int 2).zero_mem
  have hmem : ((0, ⟨1⟩) : ℤ × LeftConst ℤ) ∈ ({0} : Set (ℤ × LeftConst ℤ)) := h ▸ h0
  simpa using congr_arg (fun x : ℤ × LeftConst ℤ ↦ x.2.val) (Set.mem_singleton_iff.mp hmem)

/-- The two-sided ideal `prodFstEvenSet` is proper (`≠ Set.univ`). -/
theorem prodFstEvenSet_ne_univ :
    prodFstEvenSet ≠ Set.univ :=
  fun h ↦ one_notMem_zmultiples_two_int (Set.eq_univ_iff_forall.mp h (1, ⟨0⟩))

/-- The non-distributive, non-regular nearring `ℤ × LeftConst ℤ` is `prodFstEvenSet`-regular. -/
theorem isPRegular_prodFstEvenSet :
    IsPRegular prodFstEvenSet := by
  intro x
  obtain ⟨y, hy⟩ := isPRegular_zmultiples_two_int x.1
  refine ⟨(y, ⟨0⟩), ?_⟩
  rw [mem_prodFstEvenSet_iff, Prod.fst_sub, Prod.fst_mul, Prod.fst_mul]
  exact hy

/-- There exists a nontrivial, non-distributive, non-regular right nearring admitting a proper,
nonzero two-sided ideal `P` with respect to which it is `P`-regular. -/
theorem exists_nontrivial_isPRegular :
    ∃ (N : Type) (_ : Nearring N) (_ : Nontrivial N) (P : Set N),
      ¬ LeftDistribClass N ∧ ¬ IsRegular N ∧ P ≠ {0} ∧ P ≠ Set.univ ∧
        PaperLib.Nearring.IsIdeal P ∧ IsPRegular P :=
  ⟨ℤ × LeftConst ℤ, inferInstance, inferInstance, prodFstEvenSet,
    not_leftDistribClass_int_prod_leftConst, not_isRegular_int_prod_leftConst,
    prodFstEvenSet_ne_singleton_zero, prodFstEvenSet_ne_univ, isIdeal_prodFstEvenSet,
    isPRegular_prodFstEvenSet⟩

end DivisionRingAndConcreteWitnesses

end Nearring

end RegularAndPRegularNearrings
