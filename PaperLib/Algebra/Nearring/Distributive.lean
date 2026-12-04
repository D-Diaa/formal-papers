module

public import PaperLib.Algebra.Nearring.Ideal
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# Distributive Nearrings and Classical Ring Ideals

Algebraic theory of distributive nearrings (right nearrings satisfying left distributivity),
their elementary right-side annihilation, negation, subtraction, and scalar-multiple identities,
structural simplifications of left and two-sided nearring ideals under left distributivity, and
equivalences with classical ring ideals, formalized under standard Lean axioms:

1. Distributive nearrings `(N, +, *)` (`DistributiveNearring`), canonical instances on non-unital
   associative rings (`NonUnitalRing.toDistributiveNearring`), binary direct products
   (`Prod.instDistributiveNearring`), and indexed direct products (`Pi.instDistributiveNearring`),
   together with the constructor `DistributiveNearring.ofLeftDistribClass` and the extension
   criterion `Nearring.exists_distributiveNearring_iff_leftDistribClass`.
2. Right-side algebraic identities (`DistributiveNearring.mul_add`,
   `DistributiveNearring.mul_zero`, `DistributiveNearring.mul_neg`,
   `DistributiveNearring.mul_sub`, `DistributiveNearring.mul_nsmul`,
   `DistributiveNearring.mul_zsmul`, `DistributiveNearring.add_mul_mul_add`), ideal status of the
   zero singleton (`DistributiveNearring.isLeftNSubgroup_singleton_zero`,
   `DistributiveNearring.isLeftIdeal_singleton_zero`,
   `DistributiveNearring.isIdeal_singleton_zero`), left and two-sided ideal characterizations
   without the explicit left-multiplier difference condition
   (`DistributiveNearring.isLeftIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup`,
   `DistributiveNearring.isIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup_and_isRightNSubgroup`),
   and positive and negative witnesses on nontrivial carriers
   (`Nearring.exists_distributiveNearring_int`,
   `Nearring.not_exists_distributiveNearring_leftConst_int`,
   `Nearring.not_exists_distributiveNearring_leftConst_int_prod`).
3. Bridges between nearring ideals and classical ring ideals: two-sided ideals in non-unital
   associative rings (`TwoSidedIdeal.isIdeal_coe`, `Nearring.isIdeal_iff_exists_twoSidedIdeal`) and
   left ideals in unital associative rings (`Ideal.isLeftIdeal_coe`,
   `Nearring.isLeftIdeal_iff_exists_ideal`).

## Main declarations
- `DistributiveNearring`: class of distributive nearrings extending `Nearring` and
  `LeftDistribClass`.
- `NonUnitalRing.toDistributiveNearring`, `Prod.instDistributiveNearring`,
  `Pi.instDistributiveNearring`, `DistributiveNearring.ofLeftDistribClass`: canonical distributive
  nearring instances and constructor from `LeftDistribClass`.
- `Nearring.leftDistribClass_iff`, `Nearring.exists_distributiveNearring_iff_leftDistribClass`:
  characterizations of left distributivity and extension of a `Nearring` structure to
  `DistributiveNearring`.
- `DistributiveNearring.mul_add`, `DistributiveNearring.mul_zero`, `DistributiveNearring.mul_neg`,
  `DistributiveNearring.mul_sub`, `DistributiveNearring.mul_nsmul`,
  `DistributiveNearring.mul_zsmul`, `DistributiveNearring.add_mul_mul_add`: left-distributive
  algebraic, scalar-multiple, and four-term product identities.
- `DistributiveNearring.isLeftNSubgroup_singleton_zero`,
  `DistributiveNearring.isLeftIdeal_singleton_zero`, `DistributiveNearring.isIdeal_singleton_zero`:
  left `N`-subgroup, left ideal, and two-sided ideal structure of `{0}` in a distributive nearring.
- `DistributiveNearring.isLeftIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup`,
  `DistributiveNearring.isIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup_and_isRightNSubgroup`:
  characterizations of left and two-sided ideals in distributive nearrings via normal additive
  subgroups and one-sided `N`-subgroups.
- `Nearring.exists_distributiveNearring_int`,
  `Nearring.not_exists_distributiveNearring_leftConst_int`,
  `Nearring.not_exists_distributiveNearring_leftConst_int_prod`: positive and negative nontrivial
  witnesses for `DistributiveNearring`.
- `TwoSidedIdeal.isIdeal_coe`, `Nearring.isIdeal_iff_exists_twoSidedIdeal`,
  `Ideal.isLeftIdeal_coe`, `Nearring.isLeftIdeal_iff_exists_ideal`: compatibility equivalences
  between nearring ideals and classical two-sided and left ring ideals.

## References
- G. Pilz, *Near-Rings: The Theory and its Applications*, North-Holland, 1977.
- J. D. P. Meldrum, *Near-rings and their links with groups*, Pitman, 1985.
- J. R. Clay, *Nearrings: Geneses and Applications*, Oxford University Press, 1992.
- T. Y. Lam, *Lectures on Modules and Rings*, Springer, 1999, DOI: 10.1007/978-1-4612-0525-8.
- G. F. Birkenmeier, H. E. Heatherly, and E. Lee, *Prime ideals and prime radicals in near-rings*,
  Monatshefte für Mathematik (1994), DOI: 10.1007/bf01299701.
-/

public section

section DistributiveNearrings

/-- A distributive nearring is a right nearring `N` in which multiplication also distributes over
addition from the left: `a * (b + c) = a * b + a * c` for all `a, b, c : N`. -/
class DistributiveNearring (N : Type*) extends Nearring N, LeftDistribClass N

namespace NonUnitalRing

/-- Every non-unital associative ring is canonically a distributive nearring by forgetting additive
commutativity. -/
instance toDistributiveNearring {R : Type*} [NonUnitalRing R] :
    DistributiveNearring R where
  toNearring := NonUnitalRing.toNearring
  left_distrib := LeftDistribClass.left_distrib

end NonUnitalRing

namespace Prod

/-- The binary direct product `M × N` of two distributive nearrings is canonically a distributive
nearring under componentwise addition and multiplication. -/
instance instDistributiveNearring {M N : Type*}
    [DistributiveNearring M] [DistributiveNearring N] : DistributiveNearring (M × N) where
  toNearring := Prod.instNearring
  left_distrib a b c := Prod.ext (left_distrib a.1 b.1 c.1) (left_distrib a.2 b.2 c.2)

end Prod

namespace Pi

/-- The indexed direct product `∀ i, N i` of a family of distributive nearrings is canonically a
distributive nearring under coordinatewise addition and multiplication. -/
instance instDistributiveNearring {ι : Type*} {N : ι → Type*}
    [∀ i, DistributiveNearring (N i)] : DistributiveNearring (∀ i, N i) where
  toNearring := Pi.instNearring
  left_distrib a b c := funext fun i ↦ left_distrib (a i) (b i) (c i)

end Pi

namespace DistributiveNearring

section Constructor

/-- Construct a `DistributiveNearring` structure on a right nearring `N` satisfying
`LeftDistribClass N`. -/
@[expose, instance_reducible]
def ofLeftDistribClass (N : Type*) [Nearring N] [LeftDistribClass N] : DistributiveNearring N where
  left_distrib := LeftDistribClass.left_distrib

/-- Explicit formula for `DistributiveNearring.ofLeftDistribClass`. -/
theorem ofLeftDistribClass_def (N : Type*) [Nearring N] [LeftDistribClass N] :
    ofLeftDistribClass N = { left_distrib := LeftDistribClass.left_distrib } :=
  rfl

end Constructor

section ElementaryIdentitiesAndIdeals

variable {N : Type*} [DistributiveNearring N]

/-- Left distributivity `a * (b + c) = a * b + a * c` in a distributive nearring. -/
theorem mul_add (a b c : N) : a * (b + c) = a * b + a * c :=
  left_distrib a b c

/-- Right multiplication by `0` annihilates every element of a distributive nearring:
`a * 0 = 0`. -/
@[simp, grind =]
theorem mul_zero (a : N) : a * (0 : N) = 0 :=
  add_left_cancel (a := a * (0 : N)) <| by
    rw [← DistributiveNearring.mul_add, add_zero, add_zero]

/-- Negation commutes with multiplication on the right in a distributive nearring:
`a * (-b) = -(a * b)`. -/
@[simp, grind =]
theorem mul_neg (a b : N) : a * (-b) = -(a * b) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← DistributiveNearring.mul_add, neg_add_cancel, DistributiveNearring.mul_zero]

/-- Subtraction distributes over multiplication from the left in a distributive nearring:
`a * (b - c) = a * b - a * c`. -/
theorem mul_sub (a b c : N) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, DistributiveNearring.mul_add, DistributiveNearring.mul_neg, ← sub_eq_add_neg]

/-- Natural-number scalar multiples commute with left multiplication in a distributive nearring:
`a * (n • b) = n • (a * b)`. -/
@[simp, grind =]
theorem mul_nsmul (a : N) (n : ℕ) (b : N) : a * (n • b) = n • (a * b) := by
  induction n with
  | zero => rw [zero_nsmul, DistributiveNearring.mul_zero, zero_nsmul]
  | succ n ih => rw [succ_nsmul, DistributiveNearring.mul_add, ih, succ_nsmul]

/-- Integer scalar multiples commute with left multiplication in a distributive nearring:
`a * (k • b) = k • (a * b)`. -/
@[simp, grind =]
theorem mul_zsmul (a : N) (k : ℤ) (b : N) : a * (k • b) = k • (a * b) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, DistributiveNearring.mul_nsmul]
  | negSucc n =>
    simp only [negSucc_zsmul, DistributiveNearring.mul_neg, DistributiveNearring.mul_nsmul]

/-- Four-term expansion `(a + b) * x * (c + d) = a * x * c + a * x * d + b * x * c + b * x * d`
in any (not necessarily additively commutative) distributive nearring. -/
theorem add_mul_mul_add (a b x c d : N) :
    (a + b) * x * (c + d) = a * x * c + a * x * d + b * x * c + b * x * d := by
  rw [mul_assoc (a + b) x (c + d), Nearring.add_mul, DistributiveNearring.mul_add x c d,
    DistributiveNearring.mul_add, DistributiveNearring.mul_add, ← mul_assoc a x c,
    ← mul_assoc a x d, ← mul_assoc b x c, ← mul_assoc b x d, ← add_assoc]

/-- In a distributive nearring, a subset `S` is a left ideal if and only if `S` is both a normal
additive subgroup subset and a left `N`-subgroup of `N`. -/
theorem isLeftIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup {S : Set N} :
    PaperLib.Nearring.IsLeftIdeal S ↔
      PaperLib.Nearring.IsNormalAddSubgroup S ∧ Nearring.IsLeftNSubgroup S := by
  refine ⟨fun h ↦ ⟨h.isNormalAddSubgroup, h.isLeftNSubgroup DistributiveNearring.mul_zero⟩, ?_⟩
  rintro ⟨hNorm, hLeft⟩
  refine PaperLib.Nearring.isLeftIdeal_iff.mpr ⟨hNorm, fun s hs n₁ n₂ ↦ ?_⟩
  rw [DistributiveNearring.mul_add]
  exact hNorm.conj_mem (n₁ * n₂) (hLeft.mul_mem_of_mem_right n₁ hs)

/-- In a distributive nearring, a subset `S` is a two-sided ideal if and only if `S` is a normal
additive subgroup subset, a left `N`-subgroup, and a right `N`-subgroup of `N`. -/
theorem isIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup_and_isRightNSubgroup {S : Set N} :
    PaperLib.Nearring.IsIdeal S ↔
      PaperLib.Nearring.IsNormalAddSubgroup S ∧
        Nearring.IsLeftNSubgroup S ∧
        Nearring.IsRightNSubgroup S := by
  rw [PaperLib.Nearring.isIdeal_iff_isLeftIdeal_and_isRightIdeal,
    isLeftIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup,
    PaperLib.Nearring.isRightIdeal_iff_isNormalAddSubgroup_and_isRightNSubgroup]
  exact ⟨fun ⟨⟨hNorm, hLeft⟩, ⟨_, hRight⟩⟩ ↦ ⟨hNorm, hLeft, hRight⟩,
    fun ⟨hNorm, hLeft, hRight⟩ ↦ ⟨⟨hNorm, hLeft⟩, ⟨hNorm, hRight⟩⟩⟩

/-- In a distributive nearring, the zero singleton `{0}` is a left `N`-subgroup. -/
theorem isLeftNSubgroup_singleton_zero : Nearring.IsLeftNSubgroup ({0} : Set N) := by
  rw [Nearring.isLeftNSubgroup_iff_forall]
  refine ⟨Nearring.isAddSubgroupSet_singleton_zero, ?_⟩
  rintro n s rfl
  exact DistributiveNearring.mul_zero n

/-- In a distributive nearring, the zero singleton `{0}` is a left ideal. -/
theorem isLeftIdeal_singleton_zero : PaperLib.Nearring.IsLeftIdeal ({0} : Set N) :=
  PaperLib.Nearring.isLeftIdeal_singleton_zero

/-- In a distributive nearring, the zero singleton `{0}` is a two-sided ideal. -/
theorem isIdeal_singleton_zero : PaperLib.Nearring.IsIdeal ({0} : Set N) :=
  PaperLib.Nearring.isIdeal_singleton_zero

end ElementaryIdentitiesAndIdeals

end DistributiveNearring

namespace Nearring

/-- A right nearring `N` satisfies `LeftDistribClass N` if and only if multiplication distributes
over addition from the left: `a * (b + c) = a * b + a * c` for all `a, b, c : N`. -/
@[grind =]
theorem leftDistribClass_iff (N : Type*) [Nearring N] :
    LeftDistribClass N ↔ ∀ a b c : N, a * (b + c) = a * b + a * c :=
  ⟨fun h ↦ h.left_distrib, fun h ↦ ⟨h⟩⟩

/-- A right nearring structure `hN : Nearring N` extends to a `DistributiveNearring N` with the
same underlying nearring structure if and only if `LeftDistribClass N` holds. -/
theorem exists_distributiveNearring_iff_leftDistribClass (N : Type*) [hN : Nearring N] :
    (∃ d : DistributiveNearring N, d.toNearring = hN) ↔ LeftDistribClass N := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨fun a b c ↦ ?_⟩,
    fun h ↦ ⟨@DistributiveNearring.ofLeftDistribClass N hN h, rfl⟩⟩
  have hmul := d.left_distrib a b c
  cases hd
  exact hmul

/-- The nontrivial ring `ℤ` admits a `DistributiveNearring` structure extending its canonical
`Nearring` structure. -/
theorem exists_distributiveNearring_int :
    ∃ d : DistributiveNearring ℤ, d.toNearring = NonUnitalRing.toNearring :=
  (exists_distributiveNearring_iff_leftDistribClass ℤ).mpr inferInstance

/-- The nontrivial left-constant nearring `LeftConst ℤ` admits no `DistributiveNearring` structure
extending its canonical `Nearring` structure. -/
theorem not_exists_distributiveNearring_leftConst_int :
    ¬ ∃ d : DistributiveNearring (LeftConst ℤ), d.toNearring = LeftConst.instNearring :=
  fun h ↦ not_leftDistribClass_leftConst_int
    ((exists_distributiveNearring_iff_leftDistribClass (LeftConst ℤ)).mp h)

/-- The nontrivial left-constant nearring `LeftConst (ℤ × ℤ)` admits no
`DistributiveNearring` structure extending its canonical `Nearring` structure. -/
theorem not_exists_distributiveNearring_leftConst_int_prod :
    ¬ ∃ d : DistributiveNearring (LeftConst (ℤ × ℤ)), d.toNearring = LeftConst.instNearring :=
  fun h ↦ not_leftDistribClass_leftConst_int_prod
    ((exists_distributiveNearring_iff_leftDistribClass (LeftConst (ℤ × ℤ))).mp h)

end Nearring

end DistributiveNearrings

section RingIdealBridges

/-- In any non-unital associative ring `R`, the underlying carrier of every classical two-sided
ideal `I : TwoSidedIdeal R` is a two-sided nearring ideal. -/
theorem TwoSidedIdeal.isIdeal_coe {R : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R) :
    PaperLib.Nearring.IsIdeal (I : Set R) := by
  rw [DistributiveNearring.isIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup_and_isRightNSubgroup]
  have hAdd : Nearring.IsAddSubgroupSet (I : Set R) :=
    Nearring.isAddSubgroupSet_iff.mpr
      ⟨I.zero_mem, fun _ _ ha hb ↦ I.add_mem ha hb, fun _ ha ↦ I.neg_mem ha⟩
  exact ⟨PaperLib.Nearring.isNormalAddSubgroup_of_addComm add_comm hAdd,
    Nearring.isLeftNSubgroup_iff_forall.mpr ⟨hAdd, fun n s hs ↦ I.mul_mem_left n s hs⟩,
    Nearring.isRightNSubgroup_iff_forall.mpr ⟨hAdd, fun s hs n ↦ I.mul_mem_right s n hs⟩⟩

/-- In a non-unital associative ring `R`, a subset `S ⊆ R` is a two-sided nearring ideal if and
only if `S` is the underlying carrier of some classical two-sided ideal `I : TwoSidedIdeal R`. -/
theorem Nearring.isIdeal_iff_exists_twoSidedIdeal {R : Type*} [NonUnitalRing R] {S : Set R} :
    PaperLib.Nearring.IsIdeal S ↔ ∃ I : TwoSidedIdeal R, (I : Set R) = S := by
  refine ⟨fun hS ↦ ?_, fun ⟨I, hI⟩ ↦ hI ▸ I.isIdeal_coe⟩
  refine ⟨TwoSidedIdeal.mk' S hS.zero_mem (fun hx hy ↦ hS.add_mem hx hy) (fun hx ↦ hS.neg_mem hx)
    (fun {x y} hy ↦ hS.mul_left_mem (fun n ↦ mul_zero n) x hy)
    (fun {x y} hx ↦ hS.mul_right_mem hx y), ?_⟩
  exact TwoSidedIdeal.coe_mk' S _ _ _ _ _

/-- In any unital associative ring `R`, the underlying carrier of every classical left ideal
`I : Ideal R` is a left nearring ideal. -/
theorem Ideal.isLeftIdeal_coe {R : Type*} [Ring R] (I : Ideal R) :
    PaperLib.Nearring.IsLeftIdeal (I : Set R) := by
  rw [DistributiveNearring.isLeftIdeal_iff_isNormalAddSubgroup_and_isLeftNSubgroup]
  have hAdd : Nearring.IsAddSubgroupSet (I : Set R) :=
    Nearring.isAddSubgroupSet_carrier I.toAddSubgroup
  exact ⟨PaperLib.Nearring.isNormalAddSubgroup_of_addComm add_comm hAdd,
    Nearring.isLeftNSubgroup_iff_forall.mpr ⟨hAdd, fun n _ hs ↦ I.mul_mem_left n hs⟩⟩

/-- In a unital associative ring `R`, a subset `S ⊆ R` is a left nearring ideal if and only if `S`
is the underlying carrier of some classical left ideal `I : Ideal R`. -/
theorem Nearring.isLeftIdeal_iff_exists_ideal {R : Type*} [Ring R] {S : Set R} :
    PaperLib.Nearring.IsLeftIdeal S ↔ ∃ I : Ideal R, (I : Set R) = S := by
  refine ⟨fun hS ↦ ?_, fun ⟨I, hI⟩ ↦ hI ▸ I.isLeftIdeal_coe⟩
  refine ⟨
    { carrier := S
      add_mem' := fun ha hb ↦ hS.add_mem ha hb
      zero_mem' := hS.zero_mem
      smul_mem' := fun c x hx ↦ by
        rw [smul_eq_mul]
        exact hS.mul_left_mem (fun n ↦ mul_zero n) c hx }, rfl⟩

end RingIdealBridges
