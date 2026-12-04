module

public import PaperLib.RingTheory.Idempotents.RickartStar.ProjectionLattice
public import Mathlib.Order.Interval.Set.Defs

/-!
# Classical Star, Sharp, and Core Partial Orders on Rickart $*$-Rings

This module develops Drazin's star partial order (`PaperLib.StarRing.starLE`), Cīrulis's right and
left one-sided star partial orders (`PaperLib.StarRing.rightStarLE`,
`PaperLib.StarRing.leftStarLE`), Mitra's sharp and one-sided sharp partial orders
(`PaperLib.Ring.sharpLE`, `PaperLib.Ring.leftSharpLE`, `PaperLib.Ring.rightSharpLE`) on
group-invertible elements, and Baksalary–Trenkler's core and dual core partial orders
(`PaperLib.StarRing.coreLE`, `PaperLib.StarRing.dualCoreLE`) on core- and dual-core-invertible
elements, together with Cīrulis's poset structure, principal down-set order isomorphisms, and
projection formulas for suprema and nonempty infima in Rickart and Baer $*$-rings. All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.Ring.sharpLE`, `PaperLib.Ring.leftSharpLE`, `PaperLib.Ring.rightSharpLE`,
  `PaperLib.StarRing.starLE`, `PaperLib.StarRing.coreLE`, `PaperLib.StarRing.dualCoreLE`,
  `PaperLib.StarRing.rightStarLE`, `PaperLib.StarRing.leftStarLE`: classical sharp, one-sided
  sharp, star, core, dual core, and one-sided star relations (guarded on their respective
  invertibility domains).
- `PaperLib.Ring.WithSharpOrder`, `PaperLib.Ring.WithLeftSharpOrder`,
  `PaperLib.Ring.WithRightSharpOrder`, `PaperLib.StarRing.WithCoreOrder`,
  `PaperLib.StarRing.WithDualCoreOrder`, `PaperLib.StarRing.WithStarOrder`,
  `PaperLib.StarRing.WithRightStarOrder`, `PaperLib.StarRing.WithLeftStarOrder`: poset carriers
  carrying canonical `PartialOrder` (and `OrderBot` on `A`) instances.
- `PaperLib.StarRing.leftStarToRightStarOrderIso`, `PaperLib.StarRing.starOrderIsoStar`,
  `PaperLib.StarRing.rightStarDownSetOrderIso`, `PaperLib.StarRing.leftStarDownSetOrderIso`,
  `PaperLib.StarRing.starDownSetOrderIso`: involution dualities and Cīrulis's principal down-set
  order isomorphisms.

## Main results

- `PaperLib.Ring.sharpLE_iff_sq_eq`, `PaperLib.Ring.leftSharpLE_iff_sq_eq`,
  `PaperLib.Ring.rightSharpLE_iff_sq_eq`, `PaperLib.Ring.sharpLE_iff_leftSharpLE_and_rightSharpLE`,
  `PaperLib.StarRing.IsMoorePenroseInvertible.starLE_iff_moorePenroseInverse`,
  `PaperLib.StarRing.starLE_iff_leftProj_and_rightProj`,
  `PaperLib.StarRing.IsCoreInvertible.coreInverse_mul_eq_iff`,
  `PaperLib.StarRing.IsCoreInvertible.mul_coreInverse_eq_iff`,
  `PaperLib.StarRing.IsDualCoreInvertible.dualCoreInverse_mul_eq_iff`,
  `PaperLib.StarRing.IsDualCoreInvertible.mul_dualCoreInverse_eq_iff`: equivalent projection,
  generalized-inverse, and square characterizations.
- `PaperLib.StarRing.starLE_iff_leftStarLE_and_rightStarLE`,
  `PaperLib.StarRing.isLUB_rightStar_of_isLUB`, `PaperLib.StarRing.isGLB_rightStar_of_isGLB`,
  `PaperLib.StarRing.isLUB_leftStar_of_isLUB`, `PaperLib.StarRing.isGLB_leftStar_of_isGLB`,
  `PaperLib.StarRing.isLUB_star_of_isLUB`, `PaperLib.StarRing.isGLB_star_of_isGLB`: Cīrulis's
  decomposition and `IsLUB`/`IsGLB` theorems.

## Implementation notes

- All public declarations live inside `namespace PaperLib` with plain `public section`. Only the
  computational `OrderIso` definitions (`leftStarToRightStarOrderIso`, `starOrderIsoStar`,
  `rightStarDownSetOrderIso`, `leftStarDownSetOrderIso`, `starDownSetOrderIso`) carry `@[expose]`,
  while the order relations remain unexposed behind their `_def`/`_iff` API lemmas.

## References

- M. P. Drazin, *Natural structures on semigroups with involution*, Bull. Amer. Math. Soc. 84
  (1978), 139–141, doi:10.1090/s0002-9904-1978-14442-5.
- S. K. Mitra, *On group inverses and the sharp order*, Linear Algebra Appl. 92 (1987), 17–37,
  doi:10.1016/0024-3795(87)90248-5.
- O. M. Baksalary and G. Trenkler, *Core inverse of matrices*, Linear Multilinear Algebra 58
  (2010), 681–697, doi:10.1080/03081080902778222.
- J. Cīrulis, *Star, left-star, and right-star partial orders in Rickart $*$-rings*, Linear
  Multilinear Algebra 63 (2014), 497–508, doi:10.1080/03081087.2013.866670.
- S. K. Berberian, *Baer $*$-Rings*, Grundlehren der mathematischen Wissenschaften 195, Springer,
  1972, doi:10.1007/978-3-642-15071-5.
-/

public section

namespace PaperLib

/-! ### Part 1: Sharp and One-Sided Sharp Orders on Group-Invertible Elements -/

namespace Ring

section SharpOrders

open _root_.Ring (elemLeftAnnihilator elemRightAnnihilator
  mem_leftAnnihilator_iff mem_rightAnnihilator_iff)

variable {A : Type*} [_root_.Ring A]

private lemma groupInverse_spec {a : A} (ha : IsGroupInvertible a) :
    Commute a (drazinInverse a) ∧ drazinInverse a * a * drazinInverse a = drazinInverse a ∧
      a * drazinInverse a * a = a := by
  obtain ⟨x, hx⟩ := ha
  have hxeq := hx.eq_drazinInverse
  rw [← hxeq]
  exact ⟨hx.commute, hx.mul_self, by simpa only [pow_one] using hx.pow_mul_self⟩

/-- For a group-invertible element $a \in A^\sharp$ and arbitrary $b \in A$,
$a^\sharp a = a^\sharp b \iff a^2 = a b$. -/
theorem drazinInverse_mul_eq_iff_sq_eq {a b : A} (ha : IsGroupInvertible a) :
    drazinInverse a * a = drazinInverse a * b ↔ a ^ 2 = a * b := by
  obtain ⟨hcomm, hxax, haxa⟩ := groupInverse_spec ha
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : a * (drazinInverse a * a) = a * (drazinInverse a * b) := congrArg (a * ·) h
    rw [← mul_assoc, haxa] at h1
    calc a ^ 2 = a * a := sq a
      _ = a * (a * (drazinInverse a * b)) := congrArg (a * ·) h1
      _ = (a * (a * drazinInverse a)) * b := by
          rw [← mul_assoc a (drazinInverse a) b, ← mul_assoc a (a * drazinInverse a) b]
      _ = (a * (drazinInverse a * a)) * b := by rw [hcomm.eq]
      _ = (a * drazinInverse a * a) * b := by rw [mul_assoc a (drazinInverse a) a]
      _ = a * b := by rw [haxa]
  · calc drazinInverse a * a = drazinInverse a * (a * drazinInverse a * a) := by rw [haxa]
      _ = drazinInverse a * ((drazinInverse a * a) * a) := by rw [hcomm.eq]
      _ = drazinInverse a * (drazinInverse a * a ^ 2) := by rw [mul_assoc, sq]
      _ = drazinInverse a * (drazinInverse a * (a * b)) := by rw [h]
      _ = (drazinInverse a * (drazinInverse a * a)) * b := by simp only [mul_assoc]
      _ = (drazinInverse a * (a * drazinInverse a)) * b := by rw [hcomm.eq]
      _ = (drazinInverse a * a * drazinInverse a) * b := by rw [mul_assoc (drazinInverse a) a]
      _ = drazinInverse a * b := by rw [hxax]

/-- For a group-invertible element $a \in A^\sharp$ and arbitrary $b \in A$,
$a a^\sharp = b a^\sharp \iff a^2 = b a$. -/
theorem mul_drazinInverse_eq_iff_sq_eq {a b : A} (ha : IsGroupInvertible a) :
    a * drazinInverse a = b * drazinInverse a ↔ a ^ 2 = b * a := by
  obtain ⟨hcomm, hxax, haxa⟩ := groupInverse_spec ha
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (a * drazinInverse a) * a = (b * drazinInverse a) * a := congrArg (· * a) h
    rw [haxa] at h1
    calc a ^ 2 = a * a := sq a
      _ = (b * drazinInverse a * a) * a := congrArg (· * a) h1
      _ = b * (a * drazinInverse a * a) := by
          rw [mul_assoc b (drazinInverse a) a, ← hcomm.eq]
          simp only [mul_assoc]
      _ = b * a := by rw [haxa]
  · calc a * drazinInverse a = (a * drazinInverse a * a) * drazinInverse a := by rw [haxa]
      _ = (a ^ 2 * drazinInverse a) * drazinInverse a := by
          rw [sq, mul_assoc a (drazinInverse a) a, ← hcomm.eq, ← mul_assoc]
      _ = ((b * a) * drazinInverse a) * drazinInverse a := by rw [h]
      _ = b * (drazinInverse a * a * drazinInverse a) := by
          rw [mul_assoc (b * a) (drazinInverse a) (drazinInverse a),
            mul_assoc b a (drazinInverse a * drazinInverse a),
            ← mul_assoc a (drazinInverse a) (drazinInverse a), hcomm.eq]
      _ = b * drazinInverse a := by rw [hxax]

/-- Mitra's *sharp partial order* $a \le^\sharp b$ on group-invertible elements of $A$: both $a$
and $b$ are group invertible with $a^\sharp a = a^\sharp b$ and $a a^\sharp = b a^\sharp$. -/
def sharpLE (a b : A) : Prop :=
  IsGroupInvertible a ∧ IsGroupInvertible b ∧
    drazinInverse a * a = drazinInverse a * b ∧ a * drazinInverse a = b * drazinInverse a

@[grind =] theorem sharpLE_iff {a b : A} :
    sharpLE a b ↔
      IsGroupInvertible a ∧ IsGroupInvertible b ∧
        drazinInverse a * a = drazinInverse a * b ∧ a * drazinInverse a = b * drazinInverse a :=
  Iff.rfl

/-- Definitional unfolding of `PaperLib.Ring.sharpLE`. -/
theorem sharpLE_def (a b : A) :
    sharpLE a b =
      (IsGroupInvertible a ∧ IsGroupInvertible b ∧
        drazinInverse a * a = drazinInverse a * b ∧ a * drazinInverse a = b * drazinInverse a) :=
  propext sharpLE_iff

/-- Square characterization of the sharp partial order on $A^\sharp$:
$a \le^\sharp b \iff a^2 = a b \land a^2 = b a$. -/
theorem sharpLE_iff_sq_eq {a b : A} (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) :
    sharpLE a b ↔ a ^ 2 = a * b ∧ a ^ 2 = b * a := by
  rw [sharpLE_iff, and_iff_right ha, and_iff_right hb, drazinInverse_mul_eq_iff_sq_eq ha,
    mul_drazinInverse_eq_iff_sq_eq ha]

/-- Mitra–Marovt *left sharp partial order* $a \le^{\ell\sharp} b$ on group-invertible elements of
$A$: $a^\sharp a = a^\sharp b$ and $\mathrm{lann}_A(b) \le \mathrm{lann}_A(a)$. -/
def leftSharpLE (a b : A) : Prop :=
  IsGroupInvertible a ∧ IsGroupInvertible b ∧
    drazinInverse a * a = drazinInverse a * b ∧ elemLeftAnnihilator b ≤ elemLeftAnnihilator a

@[grind =] theorem leftSharpLE_iff {a b : A} :
    leftSharpLE a b ↔
      IsGroupInvertible a ∧ IsGroupInvertible b ∧
        drazinInverse a * a = drazinInverse a * b ∧
          elemLeftAnnihilator b ≤ elemLeftAnnihilator a := Iff.rfl

/-- Definitional unfolding of `PaperLib.Ring.leftSharpLE`. -/
theorem leftSharpLE_def (a b : A) :
    leftSharpLE a b =
      (IsGroupInvertible a ∧ IsGroupInvertible b ∧
        drazinInverse a * a = drazinInverse a * b ∧
          elemLeftAnnihilator b ≤ elemLeftAnnihilator a) := propext leftSharpLE_iff

/-- Square characterization of the left sharp partial order on $A^\sharp$:
$a \le^{\ell\sharp} b \iff a^2 = a b \land \mathrm{lann}_A(b) \le \mathrm{lann}_A(a)$. -/
theorem leftSharpLE_iff_sq_eq {a b : A} (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) :
    leftSharpLE a b ↔ a ^ 2 = a * b ∧ elemLeftAnnihilator b ≤ elemLeftAnnihilator a := by
  rw [leftSharpLE_iff, and_iff_right ha, and_iff_right hb, drazinInverse_mul_eq_iff_sq_eq ha]

/-- Mitra–Marovt *right sharp partial order* $a \le^{r\sharp} b$ on group-invertible elements of
$A$: $a a^\sharp = b a^\sharp$ and $\mathrm{rann}_A(b) \le \mathrm{rann}_A(a)$. -/
def rightSharpLE (a b : A) : Prop :=
  IsGroupInvertible a ∧ IsGroupInvertible b ∧
    a * drazinInverse a = b * drazinInverse a ∧ elemRightAnnihilator b ≤ elemRightAnnihilator a

@[grind =] theorem rightSharpLE_iff {a b : A} :
    rightSharpLE a b ↔
      IsGroupInvertible a ∧ IsGroupInvertible b ∧
        a * drazinInverse a = b * drazinInverse a ∧
          elemRightAnnihilator b ≤ elemRightAnnihilator a := Iff.rfl

/-- Definitional unfolding of `PaperLib.Ring.rightSharpLE`. -/
theorem rightSharpLE_def (a b : A) :
    rightSharpLE a b =
      (IsGroupInvertible a ∧ IsGroupInvertible b ∧
        a * drazinInverse a = b * drazinInverse a ∧
          elemRightAnnihilator b ≤ elemRightAnnihilator a) := propext rightSharpLE_iff

/-- Square characterization of the right sharp partial order on $A^\sharp$:
$a \le^{r\sharp} b \iff a^2 = b a \land \mathrm{rann}_A(b) \le \mathrm{rann}_A(a)$. -/
theorem rightSharpLE_iff_sq_eq {a b : A} (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) :
    rightSharpLE a b ↔ a ^ 2 = b * a ∧ elemRightAnnihilator b ≤ elemRightAnnihilator a := by
  rw [rightSharpLE_iff, and_iff_right ha, and_iff_right hb, mul_drazinInverse_eq_iff_sq_eq ha]

/-- Decomposition $a \le^\sharp b \iff a \le^{\ell\sharp} b \land a \le^{r\sharp} b$. -/
theorem sharpLE_iff_leftSharpLE_and_rightSharpLE {a b : A} :
    sharpLE a b ↔ leftSharpLE a b ∧ rightSharpLE a b := by
  refine ⟨fun ⟨ha, hb, hL, hR⟩ ↦ ⟨⟨ha, hb, hL, ?_⟩, ⟨ha, hb, hR, ?_⟩⟩,
    fun ⟨⟨ha, hb, hL, _⟩, ⟨_, _, hR, _⟩⟩ ↦ ⟨ha, hb, hL, hR⟩⟩
  · obtain ⟨_, _, haxa⟩ := groupInverse_spec ha
    intro x hxb
    rw [mem_leftAnnihilator_iff] at hxb ⊢
    calc x * a = x * (a * drazinInverse a * a) := by rw [haxa]
      _ = (x * b) * (drazinInverse a * a) := by rw [hR]; simp only [mul_assoc]
      _ = 0 := by rw [hxb, zero_mul]
  · obtain ⟨_, _, haxa⟩ := groupInverse_spec ha
    intro x hbx
    rw [mem_rightAnnihilator_iff] at hbx ⊢
    calc a * x = (a * drazinInverse a * a) * x := by rw [haxa]
      _ = (a * (drazinInverse a * a)) * x := by rw [mul_assoc a (drazinInverse a) a]
      _ = a * drazinInverse a * (b * x) := by rw [hL]; simp only [mul_assoc]
      _ = 0 := by rw [hbx, mul_zero]

/-- Antisymmetry of `PaperLib.Ring.leftSharpLE`. -/
theorem leftSharpLE_antisymm {a b : A} (hab : leftSharpLE a b) (hba : leftSharpLE b a) :
    a = b := by
  obtain ⟨ha, _, hL, _⟩ := hab
  obtain ⟨hcomm, _, haxa⟩ := groupInverse_spec ha
  have h1 : 1 - drazinInverse a * a ∈ elemLeftAnnihilator a := by
    rw [mem_leftAnnihilator_iff, sub_mul, one_mul, ← hcomm.eq, haxa, sub_self]
  have h2 : (1 - drazinInverse a * a) * b = 0 :=
    mem_leftAnnihilator_iff.mp (hba.2.2.2 h1)
  rw [sub_mul, one_mul, sub_eq_zero] at h2
  calc a = a * (drazinInverse a * a) := by rw [← mul_assoc, haxa]
    _ = a * (drazinInverse a * b) := by rw [hL]
    _ = (a * drazinInverse a) * b := (mul_assoc _ _ _).symm
    _ = (drazinInverse a * a) * b := by rw [hcomm.eq]
    _ = b := h2.symm

/-- Transitivity of `PaperLib.Ring.leftSharpLE`. -/
theorem leftSharpLE_trans {a b c : A} (hab : leftSharpLE a b) (hbc : leftSharpLE b c) :
    leftSharpLE a c := by
  obtain ⟨ha, hb, hLab, hann_ab⟩ := hab
  obtain ⟨_, hc, hLbc, hann_bc⟩ := hbc
  refine ⟨ha, hc, (drazinInverse_mul_eq_iff_sq_eq ha).mpr ?_, hann_bc.trans hann_ab⟩
  obtain ⟨_, _, haxa⟩ := groupInverse_spec ha
  have hab_sq := (drazinInverse_mul_eq_iff_sq_eq ha).mp hLab
  have hbc_sq := (drazinInverse_mul_eq_iff_sq_eq hb).mp hLbc
  have ha_eq : a = a * drazinInverse a * b := by
    calc a = a * (drazinInverse a * a) := by rw [← mul_assoc, haxa]
      _ = a * (drazinInverse a * b) := by rw [hLab]
      _ = a * drazinInverse a * b := (mul_assoc _ _ _).symm
  have hsub : b * (b - c) = 0 := by rw [mul_sub, ← sq, hbc_sq, sub_self]
  have hasub : a * (b - c) = 0 := by
    calc a * (b - c) = (a * drazinInverse a * b) * (b - c) := congrArg (· * (b - c)) ha_eq
      _ = a * drazinInverse a * (b * (b - c)) := mul_assoc _ _ _
      _ = 0 := by rw [hsub, mul_zero]
  rw [mul_sub, sub_eq_zero] at hasub
  exact hab_sq.trans hasub

/-- Antisymmetry of `PaperLib.Ring.rightSharpLE`. -/
theorem rightSharpLE_antisymm {a b : A} (hab : rightSharpLE a b) (hba : rightSharpLE b a) :
    a = b := by
  obtain ⟨ha, _, hR, _⟩ := hab
  obtain ⟨hcomm, _, haxa⟩ := groupInverse_spec ha
  have h1 : 1 - a * drazinInverse a ∈ elemRightAnnihilator a := by
    rw [mem_rightAnnihilator_iff, mul_sub, mul_one, hcomm.eq, ← mul_assoc, haxa, sub_self]
  have h2 : b * (1 - a * drazinInverse a) = 0 :=
    mem_rightAnnihilator_iff.mp (hba.2.2.2 h1)
  rw [mul_sub, mul_one, sub_eq_zero] at h2
  calc a = a * drazinInverse a * a := haxa.symm
    _ = b * drazinInverse a * a := by rw [hR]
    _ = b * (a * drazinInverse a) := by rw [mul_assoc, hcomm.eq]
    _ = b := h2.symm

/-- Transitivity of `PaperLib.Ring.rightSharpLE`. -/
theorem rightSharpLE_trans {a b c : A} (hab : rightSharpLE a b) (hbc : rightSharpLE b c) :
    rightSharpLE a c := by
  obtain ⟨ha, hb, hRab, hann_ab⟩ := hab
  obtain ⟨_, hc, hRbc, hann_bc⟩ := hbc
  refine ⟨ha, hc, (mul_drazinInverse_eq_iff_sq_eq ha).mpr ?_, hann_bc.trans hann_ab⟩
  obtain ⟨_, _, haxa⟩ := groupInverse_spec ha
  have hab_sq := (mul_drazinInverse_eq_iff_sq_eq ha).mp hRab
  have hbc_sq := (mul_drazinInverse_eq_iff_sq_eq hb).mp hRbc
  have ha_eq : a = b * (drazinInverse a * a) := by
    calc a = (a * drazinInverse a) * a := haxa.symm
      _ = (b * drazinInverse a) * a := by rw [hRab]
      _ = b * (drazinInverse a * a) := mul_assoc _ _ _
  have hsub : (b - c) * b = 0 := by rw [sub_mul, ← sq, hbc_sq, sub_self]
  have hasub : (b - c) * a = 0 := by
    calc (b - c) * a = (b - c) * (b * (drazinInverse a * a)) := congrArg ((b - c) * ·) ha_eq
      _ = ((b - c) * b) * (drazinInverse a * a) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hsub, zero_mul]
  rw [sub_mul, sub_eq_zero] at hasub
  exact hab_sq.trans hasub

/-- Bundled carrier of group-invertible elements $A^\sharp$ ordered by Mitra's sharp partial order
$\le^\sharp$. -/
@[ext]
structure WithSharpOrder (A : Type*) [Monoid A] where
  /-- Underlying element of $A$. -/
  val : A
  /-- Proof that `val` is group invertible. -/
  isGroupInvertible : IsGroupInvertible val

/-- Partial order instance on `PaperLib.Ring.WithSharpOrder A` given by
`PaperLib.Ring.sharpLE`. -/
instance WithSharpOrder.instPartialOrder : PartialOrder (WithSharpOrder A) where
  le x y := sharpLE x.val y.val
  le_refl x := sharpLE_iff.mpr ⟨x.2, x.2, rfl, rfl⟩
  le_trans _ _ _ hxy hyz :=
    sharpLE_iff_leftSharpLE_and_rightSharpLE.mpr
      ⟨leftSharpLE_trans (sharpLE_iff_leftSharpLE_and_rightSharpLE.mp hxy).1
          (sharpLE_iff_leftSharpLE_and_rightSharpLE.mp hyz).1,
        rightSharpLE_trans (sharpLE_iff_leftSharpLE_and_rightSharpLE.mp hxy).2
          (sharpLE_iff_leftSharpLE_and_rightSharpLE.mp hyz).2⟩
  le_antisymm _ _ hxy hyx := WithSharpOrder.ext <|
    leftSharpLE_antisymm (sharpLE_iff_leftSharpLE_and_rightSharpLE.mp hxy).1
      (sharpLE_iff_leftSharpLE_and_rightSharpLE.mp hyx).1

@[simp, grind =] theorem WithSharpOrder.le_iff {x y : WithSharpOrder A} :
    x ≤ y ↔ sharpLE x.val y.val := Iff.rfl

/-- Bundled carrier of group-invertible elements $A^\sharp$ ordered by the left sharp partial order
$\le^{\ell\sharp}$. -/
@[ext]
structure WithLeftSharpOrder (A : Type*) [Monoid A] where
  /-- Underlying element of $A$. -/
  val : A
  /-- Proof that `val` is group invertible. -/
  isGroupInvertible : IsGroupInvertible val

/-- Partial order instance on `PaperLib.Ring.WithLeftSharpOrder A` given by
`PaperLib.Ring.leftSharpLE`. -/
instance WithLeftSharpOrder.instPartialOrder : PartialOrder (WithLeftSharpOrder A) where
  le x y := leftSharpLE x.val y.val
  le_refl x := leftSharpLE_iff.mpr ⟨x.2, x.2, rfl, le_rfl⟩
  le_trans _ _ _ := leftSharpLE_trans
  le_antisymm _ _ hxy hyx := WithLeftSharpOrder.ext (leftSharpLE_antisymm hxy hyx)

@[simp, grind =] theorem WithLeftSharpOrder.le_iff {x y : WithLeftSharpOrder A} :
    x ≤ y ↔ leftSharpLE x.val y.val := Iff.rfl

/-- Bundled carrier of group-invertible elements $A^\sharp$ ordered by the right sharp partial order
$\le^{r\sharp}$. -/
@[ext]
structure WithRightSharpOrder (A : Type*) [Monoid A] where
  /-- Underlying element of $A$. -/
  val : A
  /-- Proof that `val` is group invertible. -/
  isGroupInvertible : IsGroupInvertible val

/-- Partial order instance on `PaperLib.Ring.WithRightSharpOrder A` given by
`PaperLib.Ring.rightSharpLE`. -/
instance WithRightSharpOrder.instPartialOrder : PartialOrder (WithRightSharpOrder A) where
  le x y := rightSharpLE x.val y.val
  le_refl x := rightSharpLE_iff.mpr ⟨x.2, x.2, rfl, le_rfl⟩
  le_trans _ _ _ := rightSharpLE_trans
  le_antisymm _ _ hxy hyx := WithRightSharpOrder.ext (rightSharpLE_antisymm hxy hyx)

@[simp, grind =] theorem WithRightSharpOrder.le_iff {x y : WithRightSharpOrder A} :
    x ≤ y ↔ rightSharpLE x.val y.val := Iff.rfl

end SharpOrders

end Ring

/-! ### Part 2: Star, One-Sided Star, Core, and Dual Core Relations -/

namespace StarRing

section StarAndCoreDefs

open _root_.StarRing (moorePenroseInverse isMoorePenroseInverse_iff coreInverse dualCoreInverse
  isDualCoreInvertible_iff_isCoreInvertible_star dualCoreInverse_eq_star_coreInverse_star)

variable {A : Type*} [_root_.Ring A] [_root_.StarRing A]

/-- Drazin's *star partial order* $a \preceq^* b$ on a $*$-ring $A$, defined by $a^* a = a^* b$ and
$a a^* = b a^*$. -/
def starLE (a b : A) : Prop := star a * a = star a * b ∧ a * star a = b * star a

@[grind =] theorem starLE_iff {a b : A} :
    starLE a b ↔ star a * a = star a * b ∧ a * star a = b * star a := Iff.rfl

/-- Definitional unfolding of `PaperLib.StarRing.starLE`. -/
theorem starLE_def (a b : A) : starLE a b = (star a * a = star a * b ∧ a * star a = b * star a) :=
  propext starLE_iff

/-- Involution symmetry of `PaperLib.StarRing.starLE`: $a^* \preceq^* b^* \iff a \preceq^* b$. -/
@[grind =] theorem starLE_star_iff {a b : A} :
    starLE (star a) (star b) ↔ starLE a b := by
  rw [starLE_iff, star_star, starLE_iff]
  conv_rhs =>
    rw [← star_inj (x := star a * a), ← star_inj (x := a * star a),
      star_mul, star_mul, star_mul, star_mul, star_star, and_comm]

/-- For a Moore–Penrose invertible element $a$, $a \preceq^* b \iff a a^\dagger = b a^\dagger \land
a^\dagger a = a^\dagger b$. -/
theorem IsMoorePenroseInvertible.starLE_iff_moorePenroseInverse {a b : A}
    (ha : _root_.StarRing.IsMoorePenroseInvertible a) :
    starLE a b ↔ a * moorePenroseInverse a = b * moorePenroseInverse a ∧
      moorePenroseInverse a * a = moorePenroseInverse a * b := by
  have hmp := (isMoorePenroseInverse_iff.mp ha.isMoorePenroseInverse_moorePenroseInverse)
  rcases hmp with ⟨haxa, hxax, hax_sa, hxa_sa⟩
  have hast : star a = star a * a * moorePenroseInverse a := by
    calc star a = star (a * moorePenroseInverse a * a) := congrArg star haxa.symm
      _ = star a * star (a * moorePenroseInverse a) := by rw [star_mul]
      _ = star a * a * moorePenroseInverse a := by rw [hax_sa, mul_assoc]
  have hast' : star a = moorePenroseInverse a * a * star a := by
    calc star a = star (a * (moorePenroseInverse a * a)) := by rw [← mul_assoc, haxa]
      _ = star (moorePenroseInverse a * a) * star a := by rw [star_mul]
      _ = moorePenroseInverse a * a * star a := by rw [hxa_sa]
  have hx1 : moorePenroseInverse a =
      moorePenroseInverse a * star (moorePenroseInverse a) * star a := by
    calc moorePenroseInverse a = moorePenroseInverse a * a * moorePenroseInverse a := hxax.symm
      _ = moorePenroseInverse a * (a * moorePenroseInverse a) := mul_assoc _ _ _
      _ = moorePenroseInverse a * star (a * moorePenroseInverse a) := by rw [hax_sa]
      _ = moorePenroseInverse a * star (moorePenroseInverse a) * star a := by
          rw [star_mul, mul_assoc]
  have hx2 : moorePenroseInverse a =
      star a * star (moorePenroseInverse a) * moorePenroseInverse a := by
    calc moorePenroseInverse a = (moorePenroseInverse a * a) * moorePenroseInverse a := hxax.symm
      _ = star (moorePenroseInverse a * a) * moorePenroseInverse a := by rw [hxa_sa]
      _ = star a * star (moorePenroseInverse a) * moorePenroseInverse a := by rw [star_mul]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · calc a * moorePenroseInverse a
        = (a * star a) * (star (moorePenroseInverse a) * moorePenroseInverse a) := by
            conv_lhs => rw [hx2]
            simp only [mul_assoc]
      _ = (b * star a) * (star (moorePenroseInverse a) * moorePenroseInverse a) := by rw [h2]
      _ = b * (star a * star (moorePenroseInverse a) * moorePenroseInverse a) := by
            simp only [mul_assoc]
      _ = b * moorePenroseInverse a := by rw [← hx2]
  · calc moorePenroseInverse a * a
        = (moorePenroseInverse a * star (moorePenroseInverse a)) * (star a * a) := by
            conv_lhs => rw [hx1]
            simp only [mul_assoc]
      _ = (moorePenroseInverse a * star (moorePenroseInverse a)) * (star a * b) := by rw [h1]
      _ = moorePenroseInverse a * b := by rw [← mul_assoc, ← hx1]
  · calc star a * a = (star a * a) * (moorePenroseInverse a * a) := by
            rw [← mul_assoc (star a * a), ← hast]
      _ = (star a * a) * (moorePenroseInverse a * b) := by rw [h2]
      _ = star a * b := by rw [← mul_assoc (star a * a), ← hast]
  · calc a * star a = (a * moorePenroseInverse a) * (a * star a) := by
            rw [mul_assoc a (moorePenroseInverse a), ← mul_assoc (moorePenroseInverse a), ← hast']
      _ = (b * moorePenroseInverse a) * (a * star a) := by rw [h1]
      _ = b * star a := by
            rw [mul_assoc b, ← mul_assoc (moorePenroseInverse a), ← hast']

/-- Baksalary–Trenkler *core partial order* $a \le^\oplus b$ on core-invertible elements of $A$:
both $a$ and $b$ are core invertible with $a^{\#⃝} a = a^{\#⃝} b$ and $a a^{\#⃝} = b a^{\#⃝}$. -/
def coreLE (a b : A) : Prop :=
  _root_.StarRing.IsCoreInvertible a ∧ _root_.StarRing.IsCoreInvertible b ∧
    coreInverse a * a = coreInverse a * b ∧ a * coreInverse a = b * coreInverse a

@[grind =] theorem coreLE_iff {a b : A} :
    coreLE a b ↔
      _root_.StarRing.IsCoreInvertible a ∧ _root_.StarRing.IsCoreInvertible b ∧
        coreInverse a * a = coreInverse a * b ∧ a * coreInverse a = b * coreInverse a := Iff.rfl

/-- Definitional unfolding of `PaperLib.StarRing.coreLE`. -/
theorem coreLE_def (a b : A) :
    coreLE a b =
      (_root_.StarRing.IsCoreInvertible a ∧ _root_.StarRing.IsCoreInvertible b ∧
        coreInverse a * a = coreInverse a * b ∧ a * coreInverse a = b * coreInverse a) :=
  propext coreLE_iff

/-- Baksalary–Trenkler *dual core partial order* $a \le_\oplus b$ on dual-core-invertible elements
of $A$: both $a$ and $b$ are dual core invertible with $a_{\#⃝} a = a_{\#⃝} b$ and
$a a_{\#⃝} = b a_{\#⃝}$. -/
def dualCoreLE (a b : A) : Prop :=
  _root_.StarRing.IsDualCoreInvertible a ∧ _root_.StarRing.IsDualCoreInvertible b ∧
    dualCoreInverse a * a = dualCoreInverse a * b ∧ a * dualCoreInverse a = b * dualCoreInverse a

@[grind =] theorem dualCoreLE_iff {a b : A} :
    dualCoreLE a b ↔
      _root_.StarRing.IsDualCoreInvertible a ∧ _root_.StarRing.IsDualCoreInvertible b ∧
        dualCoreInverse a * a = dualCoreInverse a * b ∧
          a * dualCoreInverse a = b * dualCoreInverse a := Iff.rfl

/-- Definitional unfolding of `PaperLib.StarRing.dualCoreLE`. -/
theorem dualCoreLE_def (a b : A) :
    dualCoreLE a b =
      (_root_.StarRing.IsDualCoreInvertible a ∧ _root_.StarRing.IsDualCoreInvertible b ∧
        dualCoreInverse a * a = dualCoreInverse a * b ∧
          a * dualCoreInverse a = b * dualCoreInverse a) := propext dualCoreLE_iff

/-- Involution duality between `dualCoreLE` and `coreLE`:
$a \le_\oplus b \iff a^* \le^\oplus b^*$. -/
theorem dualCoreLE_iff_coreLE_star {a b : A} :
    dualCoreLE a b ↔ coreLE (star a) (star b) := by
  rw [dualCoreLE_iff, coreLE_iff, isDualCoreInvertible_iff_isCoreInvertible_star,
    isDualCoreInvertible_iff_isCoreInvertible_star, dualCoreInverse_eq_star_coreInverse_star]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have h1 : star (coreInverse (star a)) * a = star (star a * coreInverse (star a)) := by
    rw [star_mul, star_star]
  have h2 : star (coreInverse (star a)) * b = star (star b * coreInverse (star a)) := by
    rw [star_mul, star_star]
  have h3 : a * star (coreInverse (star a)) = star (coreInverse (star a) * star a) := by
    rw [star_mul, star_star]
  have h4 : b * star (coreInverse (star a)) = star (coreInverse (star a) * star b) := by
    rw [star_mul, star_star]
  rw [h1, h2, h3, h4, star_inj, star_inj, and_comm]

/-- For a core-invertible element $a$ and arbitrary $b \in A$,
$a a^{\#⃝} = b a^{\#⃝} \iff a^2 = b a$. -/
theorem IsCoreInvertible.mul_coreInverse_eq_iff_sq_eq {a b : A}
    (ha : _root_.StarRing.IsCoreInvertible a) :
    a * coreInverse a = b * coreInverse a ↔ a ^ 2 = b * a := by
  obtain ⟨_, _, _, hxa2, hax2⟩ := ha.coreInverse_eqs
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc a ^ 2 = a * (coreInverse a * a ^ 2) := by rw [hxa2, sq]
      _ = (a * coreInverse a) * a ^ 2 := (mul_assoc _ _ _).symm
      _ = (b * coreInverse a) * a ^ 2 := by rw [h]
      _ = b * (coreInverse a * a ^ 2) := mul_assoc _ _ _
      _ = b * a := by rw [hxa2]
  · calc a * coreInverse a = a * (a * coreInverse a ^ 2) := by rw [hax2]
      _ = a ^ 2 * coreInverse a ^ 2 := by rw [← mul_assoc, ← sq]
      _ = (b * a) * coreInverse a ^ 2 := by rw [h]
      _ = b * (a * coreInverse a ^ 2) := mul_assoc _ _ _
      _ = b * coreInverse a := by rw [hax2]

/-- For a dual-core-invertible element $a$ and arbitrary $b \in A$,
$a_{\#⃝} a = a_{\#⃝} b \iff a^2 = a b$. -/
theorem IsDualCoreInvertible.dualCoreInverse_mul_eq_iff_sq_eq {a b : A}
    (ha : _root_.StarRing.IsDualCoreInvertible a) :
    dualCoreInverse a * a = dualCoreInverse a * b ↔ a ^ 2 = a * b := by
  have ha' : _root_.StarRing.IsCoreInvertible (star a) :=
    isDualCoreInvertible_iff_isCoreInvertible_star.mp ha
  rw [dualCoreInverse_eq_star_coreInverse_star]
  conv_lhs => rw [← star_inj, star_mul, star_mul, star_star]
  refine (IsCoreInvertible.mul_coreInverse_eq_iff_sq_eq (b := star b) ha').trans ?_
  rw [← star_pow, ← star_mul, star_inj]

/-- Antisymmetry of `PaperLib.StarRing.coreLE`. -/
theorem coreLE_antisymm {a b : A} (hab : coreLE a b) (hba : coreLE b a) : a = b := by
  obtain ⟨ha, hb, h1ab, h2ab⟩ := hab
  obtain ⟨_, _, _, h2ba⟩ := hba
  obtain ⟨haxa, _, hax_sa, _, _⟩ := ha.coreInverse_eqs
  obtain ⟨hbxb, _, hbx_sa, _, _⟩ := hb.coreInverse_eqs
  have ha_eq : a = a * coreInverse a * b := by
    calc a = a * (coreInverse a * a) := by rw [← mul_assoc, haxa]
      _ = a * coreInverse a * b := by rw [h1ab, mul_assoc]
  have hpq : (b * coreInverse b) * (a * coreInverse a) = a * coreInverse a := by
    calc (b * coreInverse b) * (a * coreInverse a)
        = (b * coreInverse b) * (b * coreInverse a) := by rw [h2ab]
      _ = (b * coreInverse b * b) * coreInverse a := (mul_assoc _ _ _).symm
      _ = b * coreInverse a := by rw [hbxb]
      _ = a * coreInverse a := h2ab.symm
  have hqp : (a * coreInverse a) * (b * coreInverse b) = b * coreInverse b := by
    calc (a * coreInverse a) * (b * coreInverse b)
        = (a * coreInverse a) * (a * coreInverse b) := by rw [h2ba]
      _ = (a * coreInverse a * a) * coreInverse b := (mul_assoc _ _ _).symm
      _ = a * coreInverse b := by rw [haxa]
      _ = b * coreInverse b := h2ba.symm
  have hp_eq_q : a * coreInverse a = b * coreInverse b := by
    calc a * coreInverse a = star (a * coreInverse a) := hax_sa.symm
      _ = star ((b * coreInverse b) * (a * coreInverse a)) := congrArg star hpq.symm
      _ = (a * coreInverse a) * (b * coreInverse b) := by rw [star_mul, hax_sa, hbx_sa]
      _ = b * coreInverse b := hqp
  rw [ha_eq, hp_eq_q, hbxb]

/-- Transitivity of `PaperLib.StarRing.coreLE`. -/
theorem coreLE_trans {a b c : A} (hab : coreLE a b) (hbc : coreLE b c) : coreLE a c := by
  obtain ⟨ha, hb, h1ab, h2ab⟩ := hab
  obtain ⟨_, hc, h1bc, h2bc⟩ := hbc
  obtain ⟨haxa, hxax, hax_sa, _, _⟩ := ha.coreInverse_eqs
  obtain ⟨hbxb, _, hbx_sa, _, _⟩ := hb.coreInverse_eqs
  have hpq : (b * coreInverse b) * (a * coreInverse a) = a * coreInverse a := by
    calc (b * coreInverse b) * (a * coreInverse a)
        = (b * coreInverse b) * (b * coreInverse a) := by rw [h2ab]
      _ = (b * coreInverse b * b) * coreInverse a := (mul_assoc _ _ _).symm
      _ = b * coreInverse a := by rw [hbxb]
      _ = a * coreInverse a := h2ab.symm
  have hqp : (a * coreInverse a) * (b * coreInverse b) = a * coreInverse a := by
    calc (a * coreInverse a) * (b * coreInverse b)
        = star ((b * coreInverse b) * (a * coreInverse a)) := by
            rw [star_mul, hax_sa, hbx_sa]
      _ = star (a * coreInverse a) := congrArg star hpq
      _ = a * coreInverse a := hax_sa
  have hc_eq : b * coreInverse b * c = b := by
    rw [mul_assoc, ← h1bc, ← mul_assoc, hbxb]
  have h1ac : coreInverse a * a = coreInverse a * c := by
    calc coreInverse a * a = coreInverse a * b := h1ab
      _ = (coreInverse a * a * coreInverse a) * b := by rw [hxax]
      _ = coreInverse a * ((a * coreInverse a) * b) := by simp only [mul_assoc]
      _ = coreInverse a * (((a * coreInverse a) * (b * coreInverse b)) * b) := by rw [hqp]
      _ = coreInverse a * ((a * coreInverse a) * (b * coreInverse b * b)) := by
            simp only [mul_assoc]
      _ = coreInverse a * ((a * coreInverse a) * (b * coreInverse b * c)) := by
            rw [hbxb, hc_eq]
      _ = coreInverse a * (((a * coreInverse a) * (b * coreInverse b)) * c) := by
            simp only [mul_assoc]
      _ = (coreInverse a * a * coreInverse a) * c := by rw [hqp]; simp only [mul_assoc]
      _ = coreInverse a * c := by rw [hxax]
  have hab_sq := (IsCoreInvertible.mul_coreInverse_eq_iff_sq_eq ha).mp h2ab
  have hbc_sq := (IsCoreInvertible.mul_coreInverse_eq_iff_sq_eq hb).mp h2bc
  have h2ac : a * coreInverse a = c * coreInverse a := by
    refine (IsCoreInvertible.mul_coreInverse_eq_iff_sq_eq ha).mpr ?_
    have hcb : (b - c) * b = 0 := by rw [sub_mul, ← sq, hbc_sq, sub_self]
    have hca : (b - c) * a = 0 := by
      calc (b - c) * a = (b - c) * (b * coreInverse a * a) := by rw [← h2ab, haxa]
        _ = ((b - c) * b) * (coreInverse a * a) := by simp only [mul_assoc]
        _ = 0 := by rw [hcb, zero_mul]
    rw [sub_mul, sub_eq_zero] at hca
    exact hab_sq.trans hca
  exact ⟨ha, hc, h1ac, h2ac⟩

/-- Bundled carrier of core-invertible elements $A^{\#⃝}$ ordered by Baksalary–Trenkler's core
partial order $\le^\oplus$. -/
@[ext]
structure WithCoreOrder (A : Type*) [Monoid A] [StarMul A] where
  /-- Underlying element of $A$. -/
  val : A
  /-- Proof that `val` is core invertible. -/
  isCoreInvertible : _root_.StarRing.IsCoreInvertible val

/-- Partial order instance on `PaperLib.StarRing.WithCoreOrder A` given by
`PaperLib.StarRing.coreLE`. -/
instance WithCoreOrder.instPartialOrder : PartialOrder (WithCoreOrder A) where
  le x y := coreLE x.val y.val
  le_refl x := coreLE_iff.mpr ⟨x.2, x.2, rfl, rfl⟩
  le_trans _ _ _ := coreLE_trans
  le_antisymm _ _ hxy hyx := WithCoreOrder.ext (coreLE_antisymm hxy hyx)

@[simp, grind =] theorem WithCoreOrder.le_iff {x y : WithCoreOrder A} :
    x ≤ y ↔ coreLE x.val y.val := Iff.rfl

/-- Bundled carrier of dual-core-invertible elements $A_{\#⃝}$ ordered by Baksalary–Trenkler's dual
core partial order $\le_\oplus$. -/
@[ext]
structure WithDualCoreOrder (A : Type*) [Monoid A] [StarMul A] where
  /-- Underlying element of $A$. -/
  val : A
  /-- Proof that `val` is dual core invertible. -/
  isDualCoreInvertible : _root_.StarRing.IsDualCoreInvertible val

/-- Partial order instance on `PaperLib.StarRing.WithDualCoreOrder A` given by
`PaperLib.StarRing.dualCoreLE`. -/
instance WithDualCoreOrder.instPartialOrder : PartialOrder (WithDualCoreOrder A) where
  le x y := dualCoreLE x.val y.val
  le_refl x := dualCoreLE_iff.mpr ⟨x.2, x.2, rfl, rfl⟩
  le_trans _ _ _ hxy hyz :=
    dualCoreLE_iff_coreLE_star.mpr
      (coreLE_trans (dualCoreLE_iff_coreLE_star.mp hxy) (dualCoreLE_iff_coreLE_star.mp hyz))
  le_antisymm x y hxy hyx := WithDualCoreOrder.ext <| star_injective <|
    coreLE_antisymm (dualCoreLE_iff_coreLE_star.mp hxy) (dualCoreLE_iff_coreLE_star.mp hyx)

@[simp, grind =] theorem WithDualCoreOrder.le_iff {x y : WithDualCoreOrder A} :
    x ≤ y ↔ dualCoreLE x.val y.val := Iff.rfl

end StarAndCoreDefs

/-! ### Part 3: Cīrulis's Posets, Down-Set Isomorphisms, and Suprema/Infima on Rickart $*$-Rings -/

section RickartStarOrders

open _root_.StarRing (coreInverse dualCoreInverse isDualCoreInverseOf_iff)

variable {A : Type*} [_root_.Ring A] [_root_.StarRing A] [IsRickartStarRing A]

/-- Cīrulis's *right star partial order* $a \preceq^{r*} b$ on a Rickart $*$-ring $A$:
$a \cdot \mathrm{RP}(b) = a$ and $a = b \cdot \mathrm{RP}(a)$. -/
def rightStarLE (a b : A) : Prop :=
  a * (rightProj b : A) = a ∧ a = b * (rightProj a : A)

@[grind =] theorem rightStarLE_iff {a b : A} :
    rightStarLE a b ↔ a * (rightProj b : A) = a ∧ a = b * (rightProj a : A) := Iff.rfl

/-- Definitional unfolding of `PaperLib.StarRing.rightStarLE`. -/
theorem rightStarLE_def (a b : A) :
    rightStarLE a b = (a * (rightProj b : A) = a ∧ a = b * (rightProj a : A)) :=
  propext rightStarLE_iff

/-- Cīrulis's *left star partial order* $a \preceq^{\ell*} b$ on a Rickart $*$-ring $A$:
$\mathrm{LP}(a) \cdot b = a$ and $a = \mathrm{LP}(b) \cdot a$. -/
def leftStarLE (a b : A) : Prop :=
  (leftProj a : A) * b = a ∧ a = (leftProj b : A) * a

@[grind =] theorem leftStarLE_iff {a b : A} :
    leftStarLE a b ↔ (leftProj a : A) * b = a ∧ a = (leftProj b : A) * a := Iff.rfl

/-- Definitional unfolding of `PaperLib.StarRing.leftStarLE`. -/
theorem leftStarLE_def (a b : A) :
    leftStarLE a b = ((leftProj a : A) * b = a ∧ a = (leftProj b : A) * a) :=
  propext leftStarLE_iff

/-- Projection characterization of `PaperLib.StarRing.starLE` in a Rickart $*$-ring:
$a \preceq^* b \iff \mathrm{LP}(a) b = a \land a = b \cdot \mathrm{RP}(a)$. -/
theorem starLE_iff_leftProj_and_rightProj {a b : A} :
    starLE a b ↔ (leftProj a : A) * b = a ∧ a = b * (rightProj a : A) := by
  rw [starLE_iff, star_mul_self_eq_iff_eq_leftProj_mul, mul_star_self_eq_iff_eq_mul_rightProj,
    eq_comm (a := a) (b := (leftProj a : A) * b)]

/-- Decomposition of the star order into left and right star orders in a Rickart $*$-ring:
$a \preceq^* b \iff a \preceq^{\ell*} b \land a \preceq^{r*} b$. -/
theorem starLE_iff_leftStarLE_and_rightStarLE {a b : A} :
    starLE a b ↔ leftStarLE a b ∧ rightStarLE a b := by
  rw [starLE_iff_leftProj_and_rightProj, leftStarLE_iff, rightStarLE_iff]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨⟨hL, leftProj_mul_eq_of_eq_mul_rightProj hR⟩,
      ⟨(mul_rightProj_eq_of_eq_leftProj_mul hL.symm).symm, hR⟩⟩,
    fun ⟨⟨hL, _⟩, ⟨_, hR⟩⟩ ↦ ⟨hL, hR⟩⟩

/-- Involution exchanges left and right star orders:
$a \preceq^{\ell*} b \iff a^* \preceq^{r*} b^*$. -/
theorem leftStarLE_iff_rightStarLE_star {a b : A} :
    leftStarLE a b ↔ rightStarLE (star a) (star b) := by
  rw [leftStarLE_iff, rightStarLE_iff, rightProj_star, rightProj_star]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa only [star_mul, (leftProj b).star_coe] using congrArg star h2.symm
  · simpa only [star_mul, (leftProj a).star_coe] using congrArg star h1.symm
  · simpa only [star_mul, star_star, (leftProj a).star_coe] using congrArg star h2.symm
  · simpa only [star_mul, star_star, (leftProj b).star_coe] using congrArg star h1.symm

/-- Symmetric involution exchange: $a \preceq^{r*} b \iff a^* \preceq^{\ell*} b^*$. -/
theorem rightStarLE_iff_leftStarLE_star {a b : A} :
    rightStarLE a b ↔ leftStarLE (star a) (star b) := by
  rw [leftStarLE_iff_rightStarLE_star, star_star, star_star]

/-- If $a \preceq^{r*} b$, then $\mathrm{RP}(a) \le \mathrm{RP}(b)$. -/
theorem RightStarLE.rightProj_le {a b : A} (h : rightStarLE a b) :
    rightProj a ≤ rightProj b := mul_rightProj_eq_self_iff_le.mp h.1

/-- If $a \preceq^{r*} b$, then $\mathrm{LP}(a) \le \mathrm{LP}(b)$. -/
theorem RightStarLE.leftProj_le {a b : A} (h : rightStarLE a b) :
    leftProj a ≤ leftProj b := leftProj_le_of_eq_mul_rightProj h.2

/-- If $a \preceq^{r*} b$, then $\mathrm{lann}_A(b) \le \mathrm{lann}_A(a)$. -/
theorem RightStarLE.leftAnnihilator_le {a b : A} (h : rightStarLE a b) :
    _root_.Ring.elemLeftAnnihilator b ≤ _root_.Ring.elemLeftAnnihilator a := by
  intro x hxb
  rw [_root_.Ring.mem_leftAnnihilator_iff, mul_eq_zero_iff_leftProj_mul_eq_zero] at hxb ⊢
  calc x * (leftProj a : A) = (x * (leftProj b : A)) * (leftProj a : A) := by
        rw [mul_assoc, StarProjection.le_iff_mul_eq_right.mp (RightStarLE.leftProj_le h)]
    _ = 0 := by rw [hxb, zero_mul]

/-- If $a \preceq^{r*} b$, then $\mathrm{rann}_A(b) \le \mathrm{rann}_A(a)$. -/
theorem RightStarLE.rightAnnihilator_le {a b : A} (h : rightStarLE a b) :
    _root_.Ring.elemRightAnnihilator b ≤ _root_.Ring.elemRightAnnihilator a := by
  intro x hbx
  rw [_root_.Ring.mem_rightAnnihilator_iff, mul_eq_zero_iff_rightProj_mul_eq_zero] at hbx ⊢
  calc (rightProj a : A) * x = (rightProj a : A) * ((rightProj b : A) * x) := by
        rw [← mul_assoc, StarProjection.le_iff_mul_eq_left.mp (RightStarLE.rightProj_le h)]
    _ = 0 := by rw [hbx, mul_zero]

/-- If $a \preceq^{\ell*} b$, then $\mathrm{LP}(a) \le \mathrm{LP}(b)$. -/
theorem LeftStarLE.leftProj_le {a b : A} (h : leftStarLE a b) :
    leftProj a ≤ leftProj b := leftProj_mul_eq_self_iff_le.mp h.2.symm

/-- If $a \preceq^{\ell*} b$, then $\mathrm{RP}(a) \le \mathrm{RP}(b)$. -/
theorem LeftStarLE.rightProj_le {a b : A} (h : leftStarLE a b) :
    rightProj a ≤ rightProj b := rightProj_le_of_eq_leftProj_mul h.1.symm

/-- If $a \preceq^{\ell*} b$, then $\mathrm{lann}_A(b) \le \mathrm{lann}_A(a)$. -/
theorem LeftStarLE.leftAnnihilator_le {a b : A} (h : leftStarLE a b) :
    _root_.Ring.elemLeftAnnihilator b ≤ _root_.Ring.elemLeftAnnihilator a := by
  intro x hxb
  rw [_root_.Ring.mem_leftAnnihilator_iff] at hxb ⊢
  rw [h.2, ← mul_assoc, mul_eq_zero_iff_leftProj_mul_eq_zero.mp hxb, zero_mul]

/-- If $a \preceq^{\ell*} b$, then $\mathrm{rann}_A(b) \le \mathrm{rann}_A(a)$. -/
theorem LeftStarLE.rightAnnihilator_le {a b : A} (h : leftStarLE a b) :
    _root_.Ring.elemRightAnnihilator b ≤ _root_.Ring.elemRightAnnihilator a := by
  intro x hbx
  rw [_root_.Ring.mem_rightAnnihilator_iff] at hbx ⊢
  rw [← h.1, mul_assoc, hbx, mul_zero]

/-- If $a \preceq^* b$, then $\mathrm{LP}(a) \le \mathrm{LP}(b)$ and
$\mathrm{RP}(a) \le \mathrm{RP}(b)$. -/
theorem StarLE.proj_le {a b : A} (h : starLE a b) :
    leftProj a ≤ leftProj b ∧ rightProj a ≤ rightProj b := by
  obtain ⟨hL, hR⟩ := starLE_iff_leftStarLE_and_rightStarLE.mp h
  exact ⟨LeftStarLE.leftProj_le hL, RightStarLE.rightProj_le hR⟩

/-- In a Rickart $*$-ring, for $a \in A^{\#⃝}$ and $b \in A$,
$a^{\#⃝} a = a^{\#⃝} b \iff a^* a = a^* b$ and $a^{\#⃝} a = a^{\#⃝} b \iff a = \mathrm{LP}(a) b$. -/
theorem IsCoreInvertible.coreInverse_mul_eq_iff {a b : A}
    (ha : _root_.StarRing.IsCoreInvertible a) :
    (coreInverse a * a = coreInverse a * b ↔ star a * a = star a * b) ∧
      (coreInverse a * a = coreInverse a * b ↔ a = (leftProj a : A) * b) := by
  have hiff : coreInverse a * a = coreInverse a * b ↔ a = (leftProj a : A) * b := by
    obtain ⟨haxa, hxax, _, _, _⟩ := ha.coreInverse_eqs
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc a = a * (coreInverse a * a) := by rw [← mul_assoc, haxa]
        _ = (a * coreInverse a) * b := by rw [h, mul_assoc]
        _ = (leftProj a : A) * b := by rw [IsCoreInvertible.mul_coreInverse_eq_leftProj ha]
    · calc coreInverse a * a = coreInverse a * ((leftProj a : A) * b) :=
            congrArg (coreInverse a * ·) h
        _ = (coreInverse a * a * coreInverse a) * b := by
            rw [← IsCoreInvertible.mul_coreInverse_eq_leftProj ha]; simp only [mul_assoc]
        _ = coreInverse a * b := by rw [hxax]
  exact ⟨hiff.trans star_mul_self_eq_iff_eq_leftProj_mul.symm, hiff⟩

omit [IsRickartStarRing A] in
/-- Alias for `IsCoreInvertible.mul_coreInverse_eq_iff_sq_eq` in Rickart $*$-ring context. -/
theorem IsCoreInvertible.mul_coreInverse_eq_iff {a b : A}
    (ha : _root_.StarRing.IsCoreInvertible a) :
    a * coreInverse a = b * coreInverse a ↔ a ^ 2 = b * a :=
  IsCoreInvertible.mul_coreInverse_eq_iff_sq_eq ha

omit [IsRickartStarRing A] in
/-- For a dual-core-invertible element $a \in A_{\#⃝}$ and arbitrary $b \in A$,
$a_{\#⃝} a = a_{\#⃝} b \iff a^2 = a b$ (alias for
`IsDualCoreInvertible.dualCoreInverse_mul_eq_iff_sq_eq`). -/
theorem IsDualCoreInvertible.dualCoreInverse_mul_eq_iff {a b : A}
    (ha : _root_.StarRing.IsDualCoreInvertible a) :
    dualCoreInverse a * a = dualCoreInverse a * b ↔ a ^ 2 = a * b :=
  IsDualCoreInvertible.dualCoreInverse_mul_eq_iff_sq_eq ha

/-- In a Rickart $*$-ring, for $a \in A_{\#⃝}$ and $b \in A$,
$a a_{\#⃝} = b a_{\#⃝} \iff a a^* = b a^*$ and
$a a_{\#⃝} = b a_{\#⃝} \iff a = b \cdot \mathrm{RP}(a)$. -/
theorem IsDualCoreInvertible.mul_dualCoreInverse_eq_iff {a b : A}
    (ha : _root_.StarRing.IsDualCoreInvertible a) :
    (a * dualCoreInverse a = b * dualCoreInverse a ↔ a * star a = b * star a) ∧
      (a * dualCoreInverse a = b * dualCoreInverse a ↔ a = b * (rightProj a : A)) := by
  have hiff : a * dualCoreInverse a = b * dualCoreInverse a ↔ a = b * (rightProj a : A) := by
    have hmp := ha.isDualCoreInverseOf_dualCoreInverse
    rw [isDualCoreInverseOf_iff] at hmp
    rcases hmp with ⟨haxa, hxax, _, _, _⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc a = (a * dualCoreInverse a) * a := haxa.symm
        _ = (b * dualCoreInverse a) * a := by rw [h]
        _ = b * (dualCoreInverse a * a) := mul_assoc _ _ _
        _ = b * (rightProj a : A) := by
            rw [IsDualCoreInvertible.dualCoreInverse_mul_eq_rightProj ha]
    · calc a * dualCoreInverse a = (b * (rightProj a : A)) * dualCoreInverse a :=
            congrArg (· * dualCoreInverse a) h
        _ = b * (dualCoreInverse a * a * dualCoreInverse a) := by
            rw [← IsDualCoreInvertible.dualCoreInverse_mul_eq_rightProj ha]; simp only [mul_assoc]
        _ = b * dualCoreInverse a := by rw [hxax]
  exact ⟨hiff.trans mul_star_self_eq_iff_eq_mul_rightProj.symm, hiff⟩

/-- Transitivity of `PaperLib.StarRing.rightStarLE`. -/
theorem rightStarLE_trans {a b c : A} (hab : rightStarLE a b) (hbc : rightStarLE b c) :
    rightStarLE a c := by
  have hR : rightProj a ≤ rightProj b := RightStarLE.rightProj_le hab
  refine ⟨?_, ?_⟩
  · calc a * (rightProj c : A) = (a * (rightProj b : A)) * (rightProj c : A) := by rw [hab.1]
      _ = a * ((rightProj b : A) * (rightProj c : A)) := mul_assoc _ _ _
      _ = a * (rightProj b : A) :=
          congrArg (a * ·) (StarProjection.le_def.mp (RightStarLE.rightProj_le hbc))
      _ = a := hab.1
  · calc a = b * (rightProj a : A) := hab.2
      _ = (c * (rightProj b : A)) * (rightProj a : A) := by conv_lhs => rw [hbc.2]
      _ = c * ((rightProj b : A) * (rightProj a : A)) := mul_assoc _ _ _
      _ = c * (rightProj a : A) := by rw [StarProjection.le_iff_mul_eq_right.mp hR]

/-- Antisymmetry of `PaperLib.StarRing.rightStarLE`. -/
theorem rightStarLE_antisymm {a b : A} (hab : rightStarLE a b) (hba : rightStarLE b a) :
    a = b := by
  have hReq : rightProj a = rightProj b :=
    le_antisymm (RightStarLE.rightProj_le hab) (RightStarLE.rightProj_le hba)
  calc a = b * (rightProj a : A) := hab.2
    _ = b * (rightProj b : A) := by rw [hReq]
    _ = b := mul_rightProj b

/-- Transitivity of `PaperLib.StarRing.leftStarLE`. -/
theorem leftStarLE_trans {a b c : A} (hab : leftStarLE a b) (hbc : leftStarLE b c) :
    leftStarLE a c :=
  leftStarLE_iff_rightStarLE_star.mpr <|
    rightStarLE_trans (leftStarLE_iff_rightStarLE_star.mp hab)
      (leftStarLE_iff_rightStarLE_star.mp hbc)

/-- Antisymmetry of `PaperLib.StarRing.leftStarLE`. -/
theorem leftStarLE_antisymm {a b : A} (hab : leftStarLE a b) (hba : leftStarLE b a) :
    a = b :=
  star_injective <| rightStarLE_antisymm (leftStarLE_iff_rightStarLE_star.mp hab)
    (leftStarLE_iff_rightStarLE_star.mp hba)

/-- Bundled poset carrier `(A, ⪯^{r*})` equipped with Cīrulis's right star partial order. -/
@[ext]
structure WithRightStarOrder (α : Type*) where
  /-- Underlying element of $\alpha$. -/
  val : α

/-- Partial order instance on `PaperLib.StarRing.WithRightStarOrder A` given by
`PaperLib.StarRing.rightStarLE`. -/
instance WithRightStarOrder.instPartialOrder : PartialOrder (WithRightStarOrder A) where
  le x y := rightStarLE x.val y.val
  le_refl x := rightStarLE_iff.mpr ⟨mul_rightProj x.val, (mul_rightProj x.val).symm⟩
  le_trans _ _ _ := rightStarLE_trans
  le_antisymm _ _ hxy hyx := WithRightStarOrder.ext (rightStarLE_antisymm hxy hyx)

@[simp, grind =] theorem WithRightStarOrder.le_iff {x y : WithRightStarOrder A} :
    x ≤ y ↔ rightStarLE x.val y.val := Iff.rfl

/-- Least element $0$ in `(A, ⪯^{r*})`. -/
instance WithRightStarOrder.instOrderBot : OrderBot (WithRightStarOrder A) where
  bot := ⟨0⟩
  bot_le x := rightStarLE_iff.mpr ⟨zero_mul _, by simp⟩

@[simp, grind =] theorem WithRightStarOrder.bot_val : (⊥ : WithRightStarOrder A).val = 0 := rfl

/-- Bundled poset carrier `(A, ⪯^{\ell*})` equipped with Cīrulis's left star partial order. -/
@[ext]
structure WithLeftStarOrder (α : Type*) where
  /-- Underlying element of $\alpha$. -/
  val : α

/-- Partial order instance on `PaperLib.StarRing.WithLeftStarOrder A` given by
`PaperLib.StarRing.leftStarLE`. -/
instance WithLeftStarOrder.instPartialOrder : PartialOrder (WithLeftStarOrder A) where
  le x y := leftStarLE x.val y.val
  le_refl x := leftStarLE_iff.mpr ⟨leftProj_mul x.val, (leftProj_mul x.val).symm⟩
  le_trans _ _ _ := leftStarLE_trans
  le_antisymm _ _ hxy hyx := WithLeftStarOrder.ext (leftStarLE_antisymm hxy hyx)

@[simp, grind =] theorem WithLeftStarOrder.le_iff {x y : WithLeftStarOrder A} :
    x ≤ y ↔ leftStarLE x.val y.val := Iff.rfl

/-- Least element $0$ in `(A, ⪯^{\ell*})`. -/
instance WithLeftStarOrder.instOrderBot : OrderBot (WithLeftStarOrder A) where
  bot := ⟨0⟩
  bot_le x := leftStarLE_iff.mpr ⟨by simp, by simp⟩

@[simp, grind =] theorem WithLeftStarOrder.bot_val : (⊥ : WithLeftStarOrder A).val = 0 := rfl

/-- Bundled poset carrier `(A, ⪯*)` equipped with Drazin's star partial order. -/
@[ext]
structure WithStarOrder (α : Type*) where
  /-- Underlying element of $\alpha$. -/
  val : α

/-- Partial order instance on `PaperLib.StarRing.WithStarOrder A` given by
`PaperLib.StarRing.starLE`. -/
instance WithStarOrder.instPartialOrder : PartialOrder (WithStarOrder A) where
  le x y := starLE x.val y.val
  le_refl x := starLE_iff.mpr ⟨rfl, rfl⟩
  le_trans _ _ _ hxy hyz := starLE_iff_leftStarLE_and_rightStarLE.mpr
    ⟨leftStarLE_trans (starLE_iff_leftStarLE_and_rightStarLE.mp hxy).1
      (starLE_iff_leftStarLE_and_rightStarLE.mp hyz).1,
     rightStarLE_trans (starLE_iff_leftStarLE_and_rightStarLE.mp hxy).2
      (starLE_iff_leftStarLE_and_rightStarLE.mp hyz).2⟩
  le_antisymm _ _ hxy hyx := WithStarOrder.ext <|
    rightStarLE_antisymm (starLE_iff_leftStarLE_and_rightStarLE.mp hxy).2
      (starLE_iff_leftStarLE_and_rightStarLE.mp hyx).2

@[simp, grind =] theorem WithStarOrder.le_iff {x y : WithStarOrder A} :
    x ≤ y ↔ starLE x.val y.val := Iff.rfl

/-- Least element $0$ in `(A, ⪯*)`. -/
instance WithStarOrder.instOrderBot : OrderBot (WithStarOrder A) where
  bot := ⟨0⟩
  bot_le x := starLE_iff.mpr ⟨by simp, by simp⟩

@[simp, grind =] theorem WithStarOrder.bot_val : (⊥ : WithStarOrder A).val = 0 := rfl

/-- Involution order isomorphism `(A, ⪯^{\ell*}) ≃o (A, ⪯^{r*})`. -/
@[expose]
def leftStarToRightStarOrderIso (α : Type*) [_root_.Ring α] [_root_.StarRing α]
    [IsRickartStarRing α] : WithLeftStarOrder α ≃o WithRightStarOrder α where
  toFun x := ⟨star x.val⟩
  invFun y := ⟨star y.val⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_rel_iff' := by intro x y; exact leftStarLE_iff_rightStarLE_star.symm

@[simp] theorem leftStarToRightStarOrderIso_apply (x : WithLeftStarOrder A) :
    leftStarToRightStarOrderIso A x = ⟨star x.val⟩ := by simp [leftStarToRightStarOrderIso]

@[simp] theorem leftStarToRightStarOrderIso_symm_apply (y : WithRightStarOrder A) :
    (leftStarToRightStarOrderIso A).symm y = ⟨star y.val⟩ := by simp [leftStarToRightStarOrderIso]

/-- Involution order automorphism `(A, ⪯*) ≃o (A, ⪯*)`. -/
@[expose]
def starOrderIsoStar (α : Type*) [_root_.Ring α] [_root_.StarRing α] [IsRickartStarRing α] :
    WithStarOrder α ≃o WithStarOrder α where
  toFun x := ⟨star x.val⟩
  invFun y := ⟨star y.val⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_rel_iff' := by intro x y; exact starLE_star_iff

@[simp] theorem starOrderIsoStar_apply (x : WithStarOrder A) :
    starOrderIsoStar A x = ⟨star x.val⟩ := by simp [starOrderIsoStar]

@[simp] theorem starOrderIsoStar_symm_apply (y : WithStarOrder A) :
    (starOrderIsoStar A).symm y = ⟨star y.val⟩ := by simp [starOrderIsoStar]

/-- Cīrulis's order isomorphism `[0, b]^{r*} ≃o [0, RP(b)]` sending `a ↦ RP(a)` and `p ↦ b p`. -/
@[expose]
noncomputable def rightStarDownSetOrderIso (b : A) :
    Set.Iic (⟨b⟩ : WithRightStarOrder A) ≃o Set.Iic (rightProj b) where
  toFun a := ⟨rightProj a.1.val, RightStarLE.rightProj_le a.2⟩
  invFun p := ⟨⟨b * (p.1 : A)⟩,
    rightStarLE_iff.mpr
      ⟨by rw [mul_assoc, StarProjection.le_def.mp p.2], by rw [rightProj_mul_of_le p.2]⟩⟩
  left_inv a := Subtype.ext (WithRightStarOrder.ext (rightStarLE_iff.mp a.2).2.symm)
  right_inv p := Subtype.ext (rightProj_mul_of_le p.2)
  map_rel_iff' := by
    intro a₁ a₂
    refine ⟨fun hp ↦ ?_, fun h ↦ RightStarLE.rightProj_le h⟩
    have hp' : rightProj a₁.1.val ≤ rightProj a₂.1.val := hp
    refine rightStarLE_iff.mpr ⟨mul_rightProj_eq_self_iff_le.mpr hp', ?_⟩
    calc a₁.1.val = b * (rightProj a₁.1.val : A) := (rightStarLE_iff.mp a₁.2).2
      _ = b * ((rightProj a₂.1.val : A) * (rightProj a₁.1.val : A)) := by
            rw [StarProjection.le_iff_mul_eq_right.mp hp']
      _ = (b * (rightProj a₂.1.val : A)) * (rightProj a₁.1.val : A) := (mul_assoc _ _ _).symm
      _ = a₂.1.val * (rightProj a₁.1.val : A) := by rw [← (rightStarLE_iff.mp a₂.2).2]

@[simp] theorem coe_rightStarDownSetOrderIso_apply (b : A)
    (a : Set.Iic (⟨b⟩ : WithRightStarOrder A)) :
    (rightStarDownSetOrderIso b a : StarProjection A) = rightProj a.1.val := by
  simp [rightStarDownSetOrderIso]

@[simp] theorem val_rightStarDownSetOrderIso_symm_apply (b : A)
    (p : Set.Iic (rightProj b)) :
    ((rightStarDownSetOrderIso b).symm p).1.val = b * (p.1 : A) := by
  simp [rightStarDownSetOrderIso]

/-- Cīrulis's order isomorphism `[0, b]^{\ell*} ≃o [0, LP(b)]` sending `a ↦ LP(a)` and `p ↦ p b`. -/
@[expose]
noncomputable def leftStarDownSetOrderIso (b : A) :
    Set.Iic (⟨b⟩ : WithLeftStarOrder A) ≃o Set.Iic (leftProj b) where
  toFun a := ⟨leftProj a.1.val, LeftStarLE.leftProj_le a.2⟩
  invFun p := ⟨⟨(p.1 : A) * b⟩,
    leftStarLE_iff.mpr
      ⟨by rw [leftProj_mul_of_le p.2],
       by rw [← mul_assoc, StarProjection.le_iff_mul_eq_right.mp p.2]⟩⟩
  left_inv a := Subtype.ext (WithLeftStarOrder.ext (leftStarLE_iff.mp a.2).1)
  right_inv p := Subtype.ext (leftProj_mul_of_le p.2)
  map_rel_iff' := by
    intro a₁ a₂
    refine ⟨fun hp ↦ ?_, fun h ↦ LeftStarLE.leftProj_le h⟩
    have hp' : leftProj a₁.1.val ≤ leftProj a₂.1.val := hp
    refine leftStarLE_iff.mpr ⟨?_, (leftProj_mul_eq_self_iff_le.mpr hp').symm⟩
    calc (leftProj a₁.1.val : A) * a₂.1.val
          = (leftProj a₁.1.val : A) * ((leftProj a₂.1.val : A) * b) := by
              rw [(leftStarLE_iff.mp a₂.2).1]
        _ = ((leftProj a₁.1.val : A) * (leftProj a₂.1.val : A)) * b := (mul_assoc _ _ _).symm
        _ = (leftProj a₁.1.val : A) * b := by rw [StarProjection.le_def.mp hp']
        _ = a₁.1.val := (leftStarLE_iff.mp a₁.2).1

@[simp] theorem coe_leftStarDownSetOrderIso_apply (b : A)
    (a : Set.Iic (⟨b⟩ : WithLeftStarOrder A)) :
    (leftStarDownSetOrderIso b a : StarProjection A) = leftProj a.1.val := by
  simp [leftStarDownSetOrderIso]

@[simp] theorem val_leftStarDownSetOrderIso_symm_apply (b : A)
    (p : Set.Iic (leftProj b)) :
    ((leftStarDownSetOrderIso b).symm p).1.val = (p.1 : A) * b := by
  simp [leftStarDownSetOrderIso]

/-- Commutation of $\mathrm{RP}(a)$ with $b^* b$ whenever $a \preceq^* b$. -/
theorem commute_rightProj_star_mul_self_of_starLE {a b : A} (h : starLE a b) :
    Commute (rightProj a : A) (star b * b) := by
  have ha : a = b * (rightProj a : A) := (starLE_iff_leftProj_and_rightProj.mp h).2
  have hgram : (rightProj a : A) * (star b * b) * (rightProj a : A) =
      (rightProj a : A) * (star b * b) := by
    calc (rightProj a : A) * (star b * b) * (rightProj a : A)
        = (star (b * (rightProj a : A))) * (b * (rightProj a : A)) := by
            rw [star_mul, (rightProj a).star_coe]; simp only [mul_assoc]
      _ = star a * a := by rw [← ha]
      _ = star a * b := h.1
      _ = (rightProj a : A) * (star b * b) := by
            conv_lhs => rw [ha]
            rw [star_mul, (rightProj a).star_coe, mul_assoc]
  have hsa : star ((rightProj a : A) * (star b * b)) = (rightProj a : A) * (star b * b) := by
    calc star ((rightProj a : A) * (star b * b))
        = star ((rightProj a : A) * (star b * b) * (rightProj a : A)) := congrArg star hgram.symm
      _ = (rightProj a : A) * (star b * b) * (rightProj a : A) := by
            simp only [star_mul, star_star, (rightProj a).star_coe, mul_assoc]
      _ = (rightProj a : A) * (star b * b) := hgram
  calc (rightProj a : A) * (star b * b)
      = star ((rightProj a : A) * (star b * b)) := hsa.symm
    _ = (star b * b) * (rightProj a : A) := by
          simp only [star_mul, star_star, (rightProj a).star_coe, mul_assoc]

omit [IsRickartStarRing A] in
/-- If a $*$-projection $p$ commutes with $b^* b$, then $b p \preceq^* b$. -/
theorem starLE_mul_proj_of_commute {b : A} {p : StarProjection A}
    (hcomm : Commute (p : A) (star b * b)) : starLE (b * (p : A)) b := by
  refine ⟨?_, ?_⟩
  · calc star (b * (p : A)) * (b * (p : A))
        = ((p : A) * (star b * b)) * (p : A) := by
            rw [star_mul, p.star_coe]; simp only [mul_assoc]
      _ = ((star b * b) * (p : A)) * (p : A) := by rw [hcomm.eq]
      _ = (star b * b) * ((p : A) * (p : A)) := mul_assoc _ _ _
      _ = (star b * b) * (p : A) := by rw [p.mul_self]
      _ = (p : A) * (star b * b) := hcomm.eq.symm
      _ = star (b * (p : A)) * b := by rw [star_mul, p.star_coe, mul_assoc]
  · calc (b * (p : A)) * star (b * (p : A))
        = (b * ((p : A) * (p : A))) * star b := by
            rw [star_mul, p.star_coe]; simp only [mul_assoc]
      _ = (b * (p : A)) * star b := by rw [p.mul_self]
      _ = b * star (b * (p : A)) := by rw [star_mul, p.star_coe, mul_assoc]

/-- Cīrulis's order isomorphism `[0, b]^* ≃o E_b^*` sending `a ↦ RP(a)` and `p ↦ b p`. -/
@[expose]
noncomputable def starDownSetOrderIso (b : A) :
    Set.Iic (⟨b⟩ : WithStarOrder A) ≃o
      {p : StarProjection A // p ≤ rightProj b ∧ Commute (p : A) (star b * b)} where
  toFun a := ⟨rightProj a.1.val,
    RightStarLE.rightProj_le (starLE_iff_leftStarLE_and_rightStarLE.mp a.2).2,
    commute_rightProj_star_mul_self_of_starLE a.2⟩
  invFun p := ⟨⟨b * (p.1 : A)⟩, starLE_mul_proj_of_commute p.2.2⟩
  left_inv a :=
    Subtype.ext (WithStarOrder.ext (starLE_iff_leftProj_and_rightProj.mp a.2).2.symm)
  right_inv p := Subtype.ext (rightProj_mul_of_le p.2.1)
  map_rel_iff' := by
    intro a₁ a₂
    refine ⟨fun hp ↦ ?_,
      fun h ↦ RightStarLE.rightProj_le (starLE_iff_leftStarLE_and_rightStarLE.mp h).2⟩
    set p₁ := rightProj a₁.1.val
    set p₂ := rightProj a₂.1.val
    have ha₁ : a₁.1.val = b * (p₁ : A) := (starLE_iff_leftProj_and_rightProj.mp a₁.2).2
    have ha₂ : a₂.1.val = b * (p₂ : A) := (starLE_iff_leftProj_and_rightProj.mp a₂.2).2
    have hcomm₁ : Commute (p₁ : A) (star b * b) :=
      commute_rightProj_star_mul_self_of_starLE a₁.2
    have hp_mul : (p₁ : A) * (p₂ : A) = p₁ := StarProjection.le_def.mp hp
    have hp_mul' : (p₂ : A) * (p₁ : A) = p₁ := StarProjection.le_iff_mul_eq_right.mp hp
    rw [Subtype.mk_le_mk, WithStarOrder.le_iff, starLE_iff]
    refine ⟨?_, ?_⟩
    · calc star a₁.1.val * a₁.1.val
          = ((p₁ : A) * (star b * b)) * (p₁ : A) := by
              rw [ha₁, star_mul, p₁.star_coe]; simp only [mul_assoc]
        _ = ((star b * b) * (p₁ : A)) * (p₁ : A) := by rw [hcomm₁.eq]
        _ = (star b * b) * ((p₁ : A) * (p₁ : A)) := mul_assoc _ _ _
        _ = (star b * b) * (p₁ : A) := by rw [p₁.mul_self]
        _ = (p₁ : A) * (star b * b) := hcomm₁.eq.symm
        _ = ((p₁ : A) * (p₂ : A)) * (star b * b) := by rw [hp_mul]
        _ = (p₁ : A) * ((p₂ : A) * (star b * b)) := mul_assoc _ _ _
        _ = (p₁ : A) * ((star b * b) * (p₂ : A)) := by
              rw [(commute_rightProj_star_mul_self_of_starLE a₂.2).eq]
        _ = star a₁.1.val * a₂.1.val := by
              rw [ha₁, ha₂, star_mul, p₁.star_coe]; simp only [mul_assoc]
    · calc a₁.1.val * star a₁.1.val
          = b * (p₁ : A) * star a₁.1.val := by rw [← ha₁]
        _ = b * ((p₂ : A) * (p₁ : A)) * star a₁.1.val := by rw [hp_mul']
        _ = (b * (p₂ : A)) * ((p₁ : A) * star a₁.1.val) := by simp only [mul_assoc]
        _ = a₂.1.val * ((p₁ : A) * ((p₁ : A) * star b)) := by
              rw [← ha₂, ha₁, star_mul, p₁.star_coe]
        _ = a₂.1.val * (((p₁ : A) * (p₁ : A)) * star b) := by rw [mul_assoc (p₁ : A) (p₁ : A)]
        _ = a₂.1.val * star a₁.1.val := by rw [p₁.mul_self, ← p₁.star_coe, ← star_mul, ← ha₁]

@[simp] theorem coe_starDownSetOrderIso_apply (b : A) (a : Set.Iic (⟨b⟩ : WithStarOrder A)) :
    (starDownSetOrderIso b a : StarProjection A) = rightProj a.1.val :=
  rfl

@[simp] theorem val_starDownSetOrderIso_symm_apply (b : A)
    (p : {p : StarProjection A // p ≤ rightProj b ∧ Commute (p : A) (star b * b)}) :
    ((starDownSetOrderIso b).symm p).1.val = b * (p.1 : A) :=
  rfl

/-- In `WithRightStarOrder A`, if `B` is bounded above by `b` and `s = ⨆_{c ∈ B} RP(c)` exists in
`StarProjection A`, then `b s` is the least upper bound of `B` in `[0, b]^{r*}`. -/
theorem isLUB_rightStarDownSet_of_isLUB {B : Set A} {b : A} {s : StarProjection A}
    (hb : ∀ c ∈ B, rightStarLE c b) (hs : IsLUB (rightProj '' B) s) :
    IsLUB {x : Set.Iic (⟨b⟩ : WithRightStarOrder A) | x.1.val ∈ B}
      ⟨⟨b * (s : A)⟩,
        (rightStarDownSetOrderIso b).symm
          ⟨s, hs.2 fun _ ⟨c, hc, hq⟩ ↦ hq ▸ RightStarLE.rightProj_le (hb c hc)⟩ |>.2⟩ := by
  have hs_le : s ≤ rightProj b :=
    hs.2 fun _ ⟨c, hc, hq⟩ ↦ hq ▸ RightStarLE.rightProj_le (hb c hc)
  refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← (rightStarDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_rightStarDownSetOrderIso_apply, coe_rightStarDownSetOrderIso_apply,
      rightProj_mul_of_le hs_le]
    exact hs.1 ⟨x.1.val, hx, rfl⟩
  · rw [← (rightStarDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_rightStarDownSetOrderIso_apply, coe_rightStarDownSetOrderIso_apply,
      rightProj_mul_of_le hs_le]
    refine hs.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    exact (rightStarDownSetOrderIso b).map_rel_iff.mpr
      (hu (show (⟨⟨c⟩, hb c hc⟩ : Set.Iic (⟨b⟩ : WithRightStarOrder A)) ∈ _ from hc))

/-- Cīrulis's supremum theorem for `WithRightStarOrder A`: if `B` is bounded above by `b` and
`s = ⨆_{c ∈ B} RP(c)` exists in `StarProjection A`, then `b s` is the least upper bound of `B` in
the ambient poset `(A, ⪯^{r*})`. -/
theorem isLUB_rightStar_of_isLUB {B : Set A} {b : A} {s : StarProjection A}
    (hb : ∀ c ∈ B, rightStarLE c b) (hs : IsLUB (rightProj '' B) s) :
    IsLUB (WithRightStarOrder.mk '' B) ⟨b * (s : A)⟩ := by
  have hs_le : s ≤ rightProj b :=
    hs.2 fun _ ⟨c, hc, hq⟩ ↦ hq ▸ RightStarLE.rightProj_le (hb c hc)
  have hrp : rightProj (b * (s : A)) = s := rightProj_mul_of_le hs_le
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (isLUB_rightStarDownSet_of_isLUB hb hs).1
      (show (⟨⟨c⟩, hb c hc⟩ : Set.Iic (⟨b⟩ : WithRightStarOrder A)) ∈ _ from hc)
  · intro d hd
    have hsd : s ≤ rightProj d.val :=
      hs.2 fun _ ⟨c, hc, hq⟩ ↦ hq ▸ RightStarLE.rightProj_le (hd ⟨c, hc, rfl⟩)
    have hann : (b - d.val) * (s : A) = 0 := by
      refine StarProjection.mul_coe_eq_zero_of_isLUB hs fun _ ⟨c, hc, hq⟩ ↦ ?_
      rw [← hq, sub_mul, ← (hb c hc).2, ← (hd ⟨c, hc, rfl⟩).2, sub_self]
    rw [sub_mul, sub_eq_zero] at hann
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, StarProjection.le_def.mp hsd]
    · rw [hrp]; exact hann

/-- In `WithRightStarOrder A`, if `B` is nonempty and bounded above by `b` and
`m = ⨅_{c ∈ B} RP(c)` exists in `StarProjection A`, then `b m` is the greatest lower bound of `B`
in `[0, b]^{r*}`. -/
theorem isGLB_rightStarDownSet_of_isGLB {B : Set A} {b : A} {m : StarProjection A}
    (hB : B.Nonempty) (hb : ∀ c ∈ B, rightStarLE c b) (hm : IsGLB (rightProj '' B) m) :
    IsGLB {x : Set.Iic (⟨b⟩ : WithRightStarOrder A) | x.1.val ∈ B}
      ⟨⟨b * (m : A)⟩,
        let ⟨c₀, hc₀⟩ := hB
        (rightStarDownSetOrderIso b).symm
          ⟨m, (hm.1 ⟨c₀, hc₀, rfl⟩).trans (RightStarLE.rightProj_le (hb c₀ hc₀))⟩ |>.2⟩ := by
  obtain ⟨c₀, hc₀⟩ := hB
  have hm_le : m ≤ rightProj b :=
    (hm.1 ⟨c₀, hc₀, rfl⟩).trans (RightStarLE.rightProj_le (hb c₀ hc₀))
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← (rightStarDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_rightStarDownSetOrderIso_apply, coe_rightStarDownSetOrderIso_apply,
      rightProj_mul_of_le hm_le]
    exact hm.1 ⟨x.1.val, hx, rfl⟩
  · rw [← (rightStarDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_rightStarDownSetOrderIso_apply, coe_rightStarDownSetOrderIso_apply,
      rightProj_mul_of_le hm_le]
    refine hm.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    exact (rightStarDownSetOrderIso b).map_rel_iff.mpr
      (hz (show (⟨⟨c⟩, hb c hc⟩ : Set.Iic (⟨b⟩ : WithRightStarOrder A)) ∈ _ from hc))

/-- Cīrulis's infimum theorem for `WithRightStarOrder A`: if `B` is nonempty and bounded above by
`b` and `m = ⨅_{c ∈ B} RP(c)` exists in `StarProjection A`, then `b m` is the greatest lower bound
of `B` in `(A, ⪯^{r*})`. -/
theorem isGLB_rightStar_of_isGLB {B : Set A} {b : A} {m : StarProjection A}
    (hB : B.Nonempty) (hb : ∀ c ∈ B, rightStarLE c b) (hm : IsGLB (rightProj '' B) m) :
    IsGLB (WithRightStarOrder.mk '' B) ⟨b * (m : A)⟩ := by
  obtain ⟨c₀, hc₀⟩ := hB
  have hm_le : m ≤ rightProj b :=
    (hm.1 ⟨c₀, hc₀, rfl⟩).trans (RightStarLE.rightProj_le (hb c₀ hc₀))
  have hmb : (⟨b * (m : A)⟩ : WithRightStarOrder A) ∈ Set.Iic (⟨b⟩ : WithRightStarOrder A) :=
    ((rightStarDownSetOrderIso b).symm ⟨m, hm_le⟩).2
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (isGLB_rightStarDownSet_of_isGLB ⟨c₀, hc₀⟩ hb hm).1
      (show (⟨⟨c⟩, hb c hc⟩ : Set.Iic (⟨b⟩ : WithRightStarOrder A)) ∈ _ from hc)
  · intro z hz
    have hzb : z ∈ Set.Iic (⟨b⟩ : WithRightStarOrder A) :=
      rightStarLE_trans (hz ⟨c₀, hc₀, rfl⟩) (hb c₀ hc₀)
    have hzm : rightProj z.val ≤ m :=
      hm.2 fun _ ⟨c, hc, hq⟩ ↦ hq ▸ RightStarLE.rightProj_le (hz ⟨c, hc, rfl⟩)
    have hsub : (⟨z, hzb⟩ : Set.Iic (⟨b⟩ : WithRightStarOrder A)) ≤ ⟨⟨b * (m : A)⟩, hmb⟩ := by
      rw [← (rightStarDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
        coe_rightStarDownSetOrderIso_apply, coe_rightStarDownSetOrderIso_apply,
        rightProj_mul_of_le hm_le]
      exact hzm
    exact Subtype.mk_le_mk.mp hsub

/-- In `WithLeftStarOrder A`, if `B` is bounded above by `b` and `s = ⨆_{c ∈ B} LP(c)` exists in
`StarProjection A`, then `s b` is the least upper bound of `B` in `[0, b]^{\ell*}`. -/
theorem isLUB_leftStarDownSet_of_isLUB {B : Set A} {b : A} {s : StarProjection A}
    (hb : ∀ c ∈ B, leftStarLE c b) (hs : IsLUB (leftProj '' B) s) :
    IsLUB {x : Set.Iic (⟨b⟩ : WithLeftStarOrder A) | x.1.val ∈ B}
      ⟨⟨(s : A) * b⟩,
        (leftStarDownSetOrderIso b).symm
          ⟨s, hs.2 fun _ ⟨c, hc, hq⟩ ↦ hq ▸ LeftStarLE.leftProj_le (hb c hc)⟩ |>.2⟩ := by
  have hs_le : s ≤ leftProj b :=
    hs.2 fun _ ⟨c, hc, hq⟩ ↦ hq ▸ LeftStarLE.leftProj_le (hb c hc)
  refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← (leftStarDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_leftStarDownSetOrderIso_apply, coe_leftStarDownSetOrderIso_apply,
      leftProj_mul_of_le hs_le]
    exact hs.1 ⟨x.1.val, hx, rfl⟩
  · rw [← (leftStarDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_leftStarDownSetOrderIso_apply, coe_leftStarDownSetOrderIso_apply,
      leftProj_mul_of_le hs_le]
    refine hs.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    exact (leftStarDownSetOrderIso b).map_rel_iff.mpr
      (hu (show (⟨⟨c⟩, hb c hc⟩ : Set.Iic (⟨b⟩ : WithLeftStarOrder A)) ∈ _ from hc))

/-- Cīrulis's supremum theorem for `WithLeftStarOrder A`: if `B` is bounded above by `b` and
`s = ⨆_{c ∈ B} LP(c)` exists in `StarProjection A`, then `s b` is the least upper bound of `B` in
`(A, ⪯^{\ell*})`. -/
theorem isLUB_leftStar_of_isLUB {B : Set A} {b : A} {s : StarProjection A}
    (hb : ∀ c ∈ B, leftStarLE c b) (hs : IsLUB (leftProj '' B) s) :
    IsLUB (WithLeftStarOrder.mk '' B) ⟨(s : A) * b⟩ := by
  have hrp : rightProj '' (star '' B) = leftProj '' B := by
    ext p; simp only [Set.mem_image, exists_exists_and_eq_and, rightProj_star]
  have hR := isLUB_rightStar_of_isLUB (B := star '' B) (b := star b) (s := s)
    (by rintro _ ⟨c, hc, rfl⟩; exact leftStarLE_iff_rightStarLE_star.mp (hb c hc))
    (hrp.symm ▸ hs)
  have hst : star ((s : A) * b) = star b * (s : A) := by rw [star_mul, s.star_coe]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    rw [WithLeftStarOrder.le_iff, leftStarLE_iff_rightStarLE_star, hst]
    exact hR.1 (Set.mem_image_of_mem WithRightStarOrder.mk (Set.mem_image_of_mem star hc))
  · intro d hd
    rw [WithLeftStarOrder.le_iff, leftStarLE_iff_rightStarLE_star, hst]
    refine hR.2 fun x hx ↦ ?_
    rcases hx with ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact leftStarLE_iff_rightStarLE_star.mp (hd (Set.mem_image_of_mem WithLeftStarOrder.mk hc))

/-- In `WithLeftStarOrder A`, if `B` is nonempty and bounded above by `b` and
`m = ⨅_{c ∈ B} LP(c)` exists in `StarProjection A`, then `m b` is the greatest lower bound of `B`
in `[0, b]^{\ell*}`. -/
theorem isGLB_leftStarDownSet_of_isGLB {B : Set A} {b : A} {m : StarProjection A}
    (hB : B.Nonempty) (hb : ∀ c ∈ B, leftStarLE c b) (hm : IsGLB (leftProj '' B) m) :
    IsGLB {x : Set.Iic (⟨b⟩ : WithLeftStarOrder A) | x.1.val ∈ B}
      ⟨⟨(m : A) * b⟩,
        let ⟨c₀, hc₀⟩ := hB
        (leftStarDownSetOrderIso b).symm
          ⟨m, (hm.1 ⟨c₀, hc₀, rfl⟩).trans (LeftStarLE.leftProj_le (hb c₀ hc₀))⟩ |>.2⟩ := by
  obtain ⟨c₀, hc₀⟩ := hB
  have hm_le : m ≤ leftProj b :=
    (hm.1 ⟨c₀, hc₀, rfl⟩).trans (LeftStarLE.leftProj_le (hb c₀ hc₀))
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← (leftStarDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_leftStarDownSetOrderIso_apply, coe_leftStarDownSetOrderIso_apply,
      leftProj_mul_of_le hm_le]
    exact hm.1 ⟨x.1.val, hx, rfl⟩
  · rw [← (leftStarDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_leftStarDownSetOrderIso_apply, coe_leftStarDownSetOrderIso_apply,
      leftProj_mul_of_le hm_le]
    refine hm.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    exact (leftStarDownSetOrderIso b).map_rel_iff.mpr
      (hz (show (⟨⟨c⟩, hb c hc⟩ : Set.Iic (⟨b⟩ : WithLeftStarOrder A)) ∈ _ from hc))

/-- Cīrulis's infimum theorem for `WithLeftStarOrder A`: if `B` is nonempty and bounded above by
`b` and `m = ⨅_{c ∈ B} LP(c)` exists in `StarProjection A`, then `m b` is the greatest lower bound
of `B` in `(A, ⪯^{\ell*})`. -/
theorem isGLB_leftStar_of_isGLB {B : Set A} {b : A} {m : StarProjection A}
    (hB : B.Nonempty) (hb : ∀ c ∈ B, leftStarLE c b) (hm : IsGLB (leftProj '' B) m) :
    IsGLB (WithLeftStarOrder.mk '' B) ⟨(m : A) * b⟩ := by
  have hrp : rightProj '' (star '' B) = leftProj '' B := by
    ext p; simp only [Set.mem_image, exists_exists_and_eq_and, rightProj_star]
  have hR := isGLB_rightStar_of_isGLB (B := star '' B) (b := star b) (m := m)
    (hB.image star)
    (by rintro _ ⟨c, hc, rfl⟩; exact leftStarLE_iff_rightStarLE_star.mp (hb c hc))
    (hrp.symm ▸ hm)
  have hst : star ((m : A) * b) = star b * (m : A) := by rw [star_mul, m.star_coe]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    rw [WithLeftStarOrder.le_iff, leftStarLE_iff_rightStarLE_star, hst]
    exact hR.1 (Set.mem_image_of_mem WithRightStarOrder.mk (Set.mem_image_of_mem star hc))
  · intro z hz
    rw [WithLeftStarOrder.le_iff, leftStarLE_iff_rightStarLE_star, hst]
    refine hR.2 fun x hx ↦ ?_
    rcases hx with ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact leftStarLE_iff_rightStarLE_star.mp (hz (Set.mem_image_of_mem WithLeftStarOrder.mk hc))

/-- In `WithStarOrder A`, if `B` is bounded above by `b` and `s = ⨆_{c ∈ B} RP(c)` exists in
`StarProjection A`, then `b s` is the least upper bound of `B` in `[0, b]^*`. -/
theorem isLUB_starDownSet_of_isLUB {B : Set A} {b : A} {s : StarProjection A}
    (hb : ∀ c ∈ B, starLE c b) (hs : IsLUB (rightProj '' B) s) :
    IsLUB {x : Set.Iic (⟨b⟩ : WithStarOrder A) | x.1.val ∈ B}
      ⟨⟨b * (s : A)⟩,
        starLE_mul_proj_of_commute
          (StarProjection.commute_of_isLUB hs fun _ ⟨c, hc, hq⟩ ↦
            hq ▸ commute_rightProj_star_mul_self_of_starLE (hb c hc))⟩ := by
  have hs_le : s ≤ rightProj b := hs.2 fun _ ⟨c, hc, hq⟩ ↦
    hq ▸ RightStarLE.rightProj_le (starLE_iff_leftStarLE_and_rightStarLE.mp (hb c hc)).2
  refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← (starDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_starDownSetOrderIso_apply, coe_starDownSetOrderIso_apply,
      rightProj_mul_of_le hs_le]
    exact hs.1 ⟨x.1.val, hx, rfl⟩
  · rw [← (starDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_starDownSetOrderIso_apply, coe_starDownSetOrderIso_apply,
      rightProj_mul_of_le hs_le]
    refine hs.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    have hc_mem : (⟨⟨c⟩, hb c hc⟩ : Set.Iic (⟨b⟩ : WithStarOrder A)) ∈
        {x : Set.Iic (⟨b⟩ : WithStarOrder A) | x.1.val ∈ B} := hc
    exact (starDownSetOrderIso b).map_rel_iff.mpr (hu hc_mem)

/-- Cīrulis's supremum theorem for `WithStarOrder A`: if `B` is bounded above by `b` and
`s = ⨆_{c ∈ B} RP(c)` exists in `StarProjection A`, then `b s` is the least upper bound of `B` in
`(A, ⪯*)`. -/
theorem isLUB_star_of_isLUB {B : Set A} {b : A} {s : StarProjection A}
    (hb : ∀ c ∈ B, starLE c b) (hs : IsLUB (rightProj '' B) s) :
    IsLUB (WithStarOrder.mk '' B) ⟨b * (s : A)⟩ := by
  have hbR : ∀ c ∈ B, rightStarLE c b := fun c hc ↦
    (starLE_iff_leftStarLE_and_rightStarLE.mp (hb c hc)).2
  have hR := isLUB_rightStar_of_isLUB hbR hs
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (isLUB_starDownSet_of_isLUB hb hs).1
      (show (⟨⟨c⟩, hb c hc⟩ : Set.Iic (⟨b⟩ : WithStarOrder A)) ∈ _ from hc)
  · intro d hd
    have hRd : (⟨b * (s : A)⟩ : WithRightStarOrder A) ≤ ⟨d.val⟩ :=
      hR.2 (by
        intro x hx
        rcases hx with ⟨c, hc, hq⟩
        rw [← hq]
        exact (starLE_iff_leftStarLE_and_rightStarLE.mp
          (hd (Set.mem_image_of_mem WithStarOrder.mk hc))).2)
    have hcomm_d : Commute (s : A) (star d.val * d.val) :=
      StarProjection.commute_of_isLUB hs fun _ ⟨c, hc, hq⟩ ↦
        hq ▸ commute_rightProj_star_mul_self_of_starLE
          (hd (Set.mem_image_of_mem WithStarOrder.mk hc))
    have hst : starLE (d.val * (s : A)) d.val := starLE_mul_proj_of_commute hcomm_d
    have hs_le : s ≤ rightProj b :=
      hs.2 fun _ ⟨c, hc, hq⟩ ↦ hq ▸ RightStarLE.rightProj_le (hbR c hc)
    have hRd' : rightStarLE (b * (s : A)) d.val := hRd
    have heq : d.val * (s : A) = b * (s : A) := by
      rw [hRd'.2, rightProj_mul_of_le hs_le]
    rwa [heq] at hst

/-- In `WithStarOrder A`, if `B` is nonempty and bounded above by `b` and
`m = ⨅_{c ∈ B} RP(c)` exists in `StarProjection A`, then `b m` is the greatest lower bound of `B`
in `[0, b]^*`. -/
theorem isGLB_starDownSet_of_isGLB {B : Set A} {b : A} {m : StarProjection A}
    (hB : B.Nonempty) (hb : ∀ c ∈ B, starLE c b) (hm : IsGLB (rightProj '' B) m) :
    IsGLB {x : Set.Iic (⟨b⟩ : WithStarOrder A) | x.1.val ∈ B}
      ⟨⟨b * (m : A)⟩,
        starLE_mul_proj_of_commute
          (StarProjection.commute_of_isGLB hm fun _ ⟨c, hc, hq⟩ ↦
            hq ▸ commute_rightProj_star_mul_self_of_starLE (hb c hc))⟩ := by
  obtain ⟨c₀, hc₀⟩ := hB
  have hm_le : m ≤ rightProj b := (hm.1 ⟨c₀, hc₀, rfl⟩).trans <|
    RightStarLE.rightProj_le (starLE_iff_leftStarLE_and_rightStarLE.mp (hb c₀ hc₀)).2
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← (starDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_starDownSetOrderIso_apply, coe_starDownSetOrderIso_apply,
      rightProj_mul_of_le hm_le]
    exact hm.1 ⟨x.1.val, hx, rfl⟩
  · rw [← (starDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
      coe_starDownSetOrderIso_apply, coe_starDownSetOrderIso_apply,
      rightProj_mul_of_le hm_le]
    refine hm.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    have hc_mem : (⟨⟨c⟩, hb c hc⟩ : Set.Iic (⟨b⟩ : WithStarOrder A)) ∈
        {x : Set.Iic (⟨b⟩ : WithStarOrder A) | x.1.val ∈ B} := hc
    exact (starDownSetOrderIso b).map_rel_iff.mpr (hz hc_mem)

/-- Cīrulis's infimum theorem for `WithStarOrder A`: if `B` is nonempty and bounded above by `b`
and `m = ⨅_{c ∈ B} RP(c)` exists in `StarProjection A`, then `b m` is the greatest lower bound of
`B` in `(A, ⪯*)`. -/
theorem isGLB_star_of_isGLB {B : Set A} {b : A} {m : StarProjection A}
    (hB : B.Nonempty) (hb : ∀ c ∈ B, starLE c b) (hm : IsGLB (rightProj '' B) m) :
    IsGLB (WithStarOrder.mk '' B) ⟨b * (m : A)⟩ := by
  obtain ⟨c₀, hc₀⟩ := hB
  have hm_le : m ≤ rightProj b := (hm.1 ⟨c₀, hc₀, rfl⟩).trans <|
    RightStarLE.rightProj_le (starLE_iff_leftStarLE_and_rightStarLE.mp (hb c₀ hc₀)).2
  have hmb : (⟨b * (m : A)⟩ : WithStarOrder A) ∈ Set.Iic (⟨b⟩ : WithStarOrder A) :=
    starLE_mul_proj_of_commute
      (StarProjection.commute_of_isGLB hm fun _ ⟨c, hc, hq⟩ ↦
        hq ▸ commute_rightProj_star_mul_self_of_starLE (hb c hc))
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (isGLB_starDownSet_of_isGLB ⟨c₀, hc₀⟩ hb hm).1
      (show (⟨⟨c⟩, hb c hc⟩ : Set.Iic (⟨b⟩ : WithStarOrder A)) ∈ _ from hc)
  · intro z hz
    have hzb : z ∈ Set.Iic (⟨b⟩ : WithStarOrder A) :=
      le_trans (show (⟨z.val⟩ : WithStarOrder A) ≤ ⟨c₀⟩ from hz ⟨c₀, hc₀, rfl⟩) (hb c₀ hc₀)
    have hzm : rightProj z.val ≤ m :=
      hm.2 fun _ ⟨c, hc, hq⟩ ↦ hq ▸ RightStarLE.rightProj_le
        (starLE_iff_leftStarLE_and_rightStarLE.mp (hz ⟨c, hc, rfl⟩)).2
    have hsub : (⟨z, hzb⟩ : Set.Iic (⟨b⟩ : WithStarOrder A)) ≤ ⟨⟨b * (m : A)⟩, hmb⟩ := by
      rw [← (starDownSetOrderIso b).map_rel_iff, Subtype.mk_le_mk,
        coe_starDownSetOrderIso_apply, coe_starDownSetOrderIso_apply,
        rightProj_mul_of_le hm_le]
      exact hzm
    exact Subtype.mk_le_mk.mp hsub

end RickartStarOrders

end StarRing

end PaperLib
