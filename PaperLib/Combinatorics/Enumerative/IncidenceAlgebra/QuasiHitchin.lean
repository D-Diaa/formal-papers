module

public import PaperLib.Algebra.Polynomial.LefschetzPolynomial
public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.PKernel

import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.KazhdanLusztigStanley

/-!
# Quasi-Hitchin and Projective Quasi-Hitchin Elements in Polynomial Incidence Algebras

This module develops quasi-Hitchin and projective quasi-Hitchin elements in polynomial incidence
algebras $I(\alpha, R[X])$ of locally finite `ℤ`-graded partial orders, establishing their
Kazhdan–Lusztig–Stanley (KLS) multiplicity decompositions, Ngô-type pure-support rigidity,
Andrews–Stanley grade-Lefschetz convolution closure, Global Hard Lefschetz pushforward, and
hierarchy separation on `Fin 3` over `ℤ`.

## Main declarations

- `PaperLib.IncidenceAlgebra.klsMultiplicity`, `PaperLib.IncidenceAlgebra.globalInvariant`: KLS
  multiplicity $M(f_L, F) = f_L^{\mathrm{inv}} * F$ and global pushforward
  $W(f_R, F) = f_R^{\mathrm{ref}} * F$.
- `PaperLib.IncidenceAlgebra.IsQuasiHitchin`, `PaperLib.IncidenceAlgebra.IsGradeLefschetz`,
  `PaperLib.IncidenceAlgebra.IsProjectiveQuasiHitchin`: quasi-Hitchin, grade-Lefschetz, and
  projective quasi-Hitchin predicates.
- `PaperLib.IncidenceAlgebra.isQuasiHitchin_iff_isGradePalindromic_klsMultiplicity`,
  `PaperLib.IncidenceAlgebra.isQuasiHitchin_iff_isGradePalindromic_globalInvariant`,
  `PaperLib.IncidenceAlgebra.quasiHitchinAddEquiv`: three-way decomposition equivalence and
  additive isomorphism `{H // IsGradePalindromic H} ≃+ {F // IsQuasiHitchin κ F}`.
- `PaperLib.IncidenceAlgebra.quasiHitchin_pureSupport_tfae`: Ngô-type four-way pure-support
  rigidity.
- `PaperLib.IncidenceAlgebra.IsGradeLefschetz.mul`,
  `PaperLib.IncidenceAlgebra.isProjectiveQuasiHitchin_iff_isGradeLefschetz_klsMultiplicity`,
  `PaperLib.IncidenceAlgebra.IsProjectiveQuasiHitchin.isGradeLefschetz_globalInvariant`:
  grade-Lefschetz convolution closure, projective quasi-Hitchin characterization, and Global Hard
  Lefschetz.
- `PaperLib.IncidenceAlgebra.finThreePeakMultiplicity`,
  `PaperLib.IncidenceAlgebra.finThreePeakElement`,
  `PaperLib.IncidenceAlgebra.finThreeValleyMultiplicity`,
  `PaperLib.IncidenceAlgebra.finThreeValleyElement`,
  `PaperLib.IncidenceAlgebra.isUnitriangular_one_finThree`: hierarchy separation witnesses on
  `Fin 3` over `ℤ`.
-/

public section

open Finset
open scoped Polynomial PaperLib.Fin

namespace PaperLib.IncidenceAlgebra

open _root_.IncidenceAlgebra (zeta mu zeta_of_le mu_mul_zeta apply_eq_zero_of_not_le)
open PaperLib.Polynomial (IsPalindromicAt IsLefschetzAt)

/-! ### Part 1: KLS Multiplicity, Global Invariant, and Quasi-Hitchin Predicates -/

private lemma eq_of_unitriangular_mul_eq {R α : Type*} [Ring R] [PartialOrder α]
    [LocallyFiniteOrder α] {u x y : IncidenceAlgebra R[X] α}
    (hu : IsUnitriangular u) (h : u * x = u * y) : x = y := by
  classical
  calc x = unitriangularInv u * (u * x) := by rw [← mul_assoc, hu.unitriangularInv_mul, one_mul]
    _ = y := by rw [h, ← mul_assoc, hu.unitriangularInv_mul, one_mul]

section KLSMultiplicity
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- The KLS multiplicity $M(f_L, F) = f_L^{\mathrm{inv}} * F$ in $I(\alpha, R[X])$. -/
noncomputable def klsMultiplicity (fL F : IncidenceAlgebra R[X] α) : IncidenceAlgebra R[X] α :=
  unitriangularInv fL * F

/-- Definitional equality for `PaperLib.IncidenceAlgebra.klsMultiplicity`. -/
lemma klsMultiplicity_def (fL F : IncidenceAlgebra R[X] α) :
    klsMultiplicity fL F = unitriangularInv fL * F := by rw [klsMultiplicity]

/-- Entrywise convolution formula for `PaperLib.IncidenceAlgebra.klsMultiplicity`. -/
lemma klsMultiplicity_apply (fL F : IncidenceAlgebra R[X] α) (a b : α) :
    klsMultiplicity fL F a b = ∑ z ∈ Icc a b, unitriangularInv fL a z * F z b := by
  rw [klsMultiplicity_def, _root_.IncidenceAlgebra.mul_apply]

/-- The KLS multiplicity of $0$ is $0$. -/
@[simp] lemma klsMultiplicity_zero (fL : IncidenceAlgebra R[X] α) : klsMultiplicity fL 0 = 0 := by
  rw [klsMultiplicity_def, mul_zero]

/-- Additivity of `PaperLib.IncidenceAlgebra.klsMultiplicity` in its second argument. -/
@[simp] lemma klsMultiplicity_add (fL F₁ F₂ : IncidenceAlgebra R[X] α) :
    klsMultiplicity fL (F₁ + F₂) = klsMultiplicity fL F₁ + klsMultiplicity fL F₂ := by
  rw [klsMultiplicity_def, mul_add, ← klsMultiplicity_def, ← klsMultiplicity_def]

/-- Negation compatibility of `PaperLib.IncidenceAlgebra.klsMultiplicity` in its second
argument. -/
@[simp] lemma klsMultiplicity_neg (fL F : IncidenceAlgebra R[X] α) :
    klsMultiplicity fL (-F) = -klsMultiplicity fL F := by
  rw [klsMultiplicity_def, mul_neg, ← klsMultiplicity_def]

/-- Subtraction compatibility of `PaperLib.IncidenceAlgebra.klsMultiplicity` in its second
argument. -/
@[simp] lemma klsMultiplicity_sub (fL F₁ F₂ : IncidenceAlgebra R[X] α) :
    klsMultiplicity fL (F₁ - F₂) = klsMultiplicity fL F₁ - klsMultiplicity fL F₂ := by
  rw [klsMultiplicity_def, mul_sub, ← klsMultiplicity_def, ← klsMultiplicity_def]

/-- Right convolution associativity $M(f_L, F * H) = M(f_L, F) * H$. -/
lemma klsMultiplicity_mul_assoc (fL F H : IncidenceAlgebra R[X] α) :
    klsMultiplicity fL (F * H) = klsMultiplicity fL F * H := by
  rw [klsMultiplicity_def, klsMultiplicity_def, mul_assoc]

namespace IsUnitriangular

/-- Left convolution recovery $f_L * M(f_L, F) = F$ for any unitriangular $f_L$. -/
theorem mul_klsMultiplicity {fL : IncidenceAlgebra R[X] α}
    (hfL : IsUnitriangular fL) (F : IncidenceAlgebra R[X] α) : fL * klsMultiplicity fL F = F := by
  rw [klsMultiplicity_def, ← mul_assoc, hfL.mul_unitriangularInv, one_mul]

/-- Cancellation identity $M(f_L, f_L * H) = H$ for any unitriangular $f_L$. -/
theorem klsMultiplicity_mul_self {fL : IncidenceAlgebra R[X] α}
    (hfL : IsUnitriangular fL) (H : IncidenceAlgebra R[X] α) :
    klsMultiplicity fL (fL * H) = H := by
  rw [klsMultiplicity_def, ← mul_assoc, hfL.unitriangularInv_mul, one_mul]

/-- Self-multiplicity identity $M(f_L, f_L) = 1$ for any unitriangular $f_L$. -/
theorem klsMultiplicity_self {fL : IncidenceAlgebra R[X] α}
    (hfL : IsUnitriangular fL) : klsMultiplicity fL fL = 1 := by
  rw [klsMultiplicity_def, hfL.unitriangularInv_mul]

end IsUnitriangular

/-- For unitriangular $f_L$, $M(f_L, F) = 1$ if and only if $F = f_L$. -/
theorem klsMultiplicity_eq_one_iff_eq {fL : IncidenceAlgebra R[X] α}
    (hfL : IsUnitriangular fL) {F : IncidenceAlgebra R[X] α} : klsMultiplicity fL F = 1 ↔ F = fL :=
  ⟨fun h ↦ by rw [← hfL.mul_klsMultiplicity F, h, mul_one],
    by rintro rfl; exact hfL.klsMultiplicity_self⟩

end KLSMultiplicity

section GlobalAndQuasiHitchinSemiring
variable {R α : Type*} [Semiring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]

/-- The global pushforward invariant $W(f_R, F) = f_R^{\mathrm{ref}} * F$ in $I(\alpha, R[X])$. -/
noncomputable def globalInvariant (fR F : IncidenceAlgebra R[X] α) : IncidenceAlgebra R[X] α :=
  gradeReflect fR * F

/-- Definitional equality for `PaperLib.IncidenceAlgebra.globalInvariant`. -/
lemma globalInvariant_def (fR F : IncidenceAlgebra R[X] α) :
    globalInvariant fR F = gradeReflect fR * F := by rw [globalInvariant]

/-- Entrywise convolution formula for `PaperLib.IncidenceAlgebra.globalInvariant`. -/
lemma globalInvariant_apply (fR F : IncidenceAlgebra R[X] α) (a b : α) :
    globalInvariant fR F a b = ∑ z ∈ Icc a b, gradeReflect fR a z * F z b := by
  rw [globalInvariant_def, _root_.IncidenceAlgebra.mul_apply]

/-- The global pushforward invariant of $0$ is $0$. -/
@[simp] lemma globalInvariant_zero (fR : IncidenceAlgebra R[X] α) : globalInvariant fR 0 = 0 := by
  rw [globalInvariant_def, mul_zero]

/-- Additivity of `PaperLib.IncidenceAlgebra.globalInvariant` in its second argument. -/
@[simp] lemma globalInvariant_add (fR F₁ F₂ : IncidenceAlgebra R[X] α) :
    globalInvariant fR (F₁ + F₂) = globalInvariant fR F₁ + globalInvariant fR F₂ := by
  rw [globalInvariant_def, mul_add, ← globalInvariant_def, ← globalInvariant_def]

/-- Right convolution associativity $W(f_R, F * H) = W(f_R, F) * H$. -/
lemma globalInvariant_mul_assoc (fR F H : IncidenceAlgebra R[X] α) :
    globalInvariant fR (F * H) = globalInvariant fR F * H := by
  classical rw [globalInvariant_def, globalInvariant_def, mul_assoc]

/-- Evaluating `globalInvariant` on $f_L$ recovers `zFunction`. -/
lemma globalInvariant_eq_zFunction_right (fR fL : IncidenceAlgebra R[X] α) :
    globalInvariant fR fL = zFunction fR fL := by rw [globalInvariant_def, zFunction_def]

/-- At $f_R = \zeta$, the global pushforward satisfies $W(\zeta, F) = \zeta_X * F$. -/
theorem globalInvariant_zeta [DecidableLE α] (F : IncidenceAlgebra R[X] α) :
    globalInvariant (zeta R[X]) F = rankZeta R α * F := by
  rw [globalInvariant_def, gradeReflect_zeta]

/-- An element $F \in I(\alpha, R[X])$ is quasi-Hitchin relative to $\kappa$ if $F$ is
grade-bounded and $F^{\mathrm{ref}} = \kappa * F$. -/
def IsQuasiHitchin (κ F : IncidenceAlgebra R[X] α) : Prop :=
  IsGradeBounded F ∧ gradeReflect F = κ * F

/-- Definitional equality for `PaperLib.IncidenceAlgebra.IsQuasiHitchin`. -/
lemma isQuasiHitchin_def (κ F : IncidenceAlgebra R[X] α) :
    IsQuasiHitchin κ F = (IsGradeBounded F ∧ gradeReflect F = κ * F) := by rw [IsQuasiHitchin]

/-- Unfolding equivalence characterizing `PaperLib.IncidenceAlgebra.IsQuasiHitchin`. -/
@[simp, grind =] lemma isQuasiHitchin_iff {κ F : IncidenceAlgebra R[X] α} :
    IsQuasiHitchin κ F ↔ IsGradeBounded F ∧ gradeReflect F = κ * F := by rw [IsQuasiHitchin]

/-- Every quasi-Hitchin element is grade-bounded. -/
lemma IsQuasiHitchin.isGradeBounded {κ F : IncidenceAlgebra R[X] α} (hF : IsQuasiHitchin κ F) :
    IsGradeBounded F := hF.1

/-- Every quasi-Hitchin element $F$ relative to $\kappa$ satisfies
$F^{\mathrm{ref}} = \kappa * F$. -/
lemma IsQuasiHitchin.gradeReflect_eq {κ F : IncidenceAlgebra R[X] α} (hF : IsQuasiHitchin κ F) :
    gradeReflect F = κ * F := hF.2

/-- The zero element is quasi-Hitchin relative to any $\kappa \in I(\alpha, R[X])$. -/
theorem IsQuasiHitchin.zero {κ : IncidenceAlgebra R[X] α} : IsQuasiHitchin κ 0 :=
  ⟨.zero, by rw [gradeReflect_zero, mul_zero]⟩

namespace IsLeftKLS

/-- Every left KLS function $f_L$ of $\kappa$ is quasi-Hitchin relative to $\kappa$. -/
theorem isQuasiHitchin {κ fL : IncidenceAlgebra R[X] α} (hfL : IsLeftKLS κ fL) :
    IsQuasiHitchin κ fL := ⟨hfL.isGradeBounded, hfL.gradeReflect_eq⟩

end IsLeftKLS

/-- Quasi-Hitchin elements relative to $\kappa$ are closed under addition. -/
theorem IsQuasiHitchin.add {κ F₁ F₂ : IncidenceAlgebra R[X] α}
    (h₁ : IsQuasiHitchin κ F₁) (h₂ : IsQuasiHitchin κ F₂) : IsQuasiHitchin κ (F₁ + F₂) :=
  ⟨h₁.isGradeBounded.add h₂.isGradeBounded, by
    rw [gradeReflect_add, h₁.gradeReflect_eq, h₂.gradeReflect_eq, mul_add]⟩

/-- Right convolution with any grade-palindromic element preserves `IsQuasiHitchin`. -/
theorem IsQuasiHitchin.mul_isGradePalindromic {κ F H : IncidenceAlgebra R[X] α}
    (hF : IsQuasiHitchin κ F) (hH : IsGradePalindromic H) : IsQuasiHitchin κ (F * H) :=
  ⟨hF.isGradeBounded.mul hH.isGradeBounded, by
    classical
    rw [hF.isGradeBounded.gradeReflect_mul hH.isGradeBounded, hF.gradeReflect_eq,
      hH.gradeReflect_eq, mul_assoc]⟩

end GlobalAndQuasiHitchinSemiring

section GlobalAndQuasiHitchinRing
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]

omit [GradeOrder ℤ α] in
private lemma mul_neg_incidence (f g : IncidenceAlgebra R[X] α) : f * (-g) = -(f * g) := by
  ext a b; simp [_root_.IncidenceAlgebra.mul_apply, mul_neg, sum_neg_distrib]

/-- Negation compatibility of `PaperLib.IncidenceAlgebra.globalInvariant` in its second
argument. -/
@[simp] lemma globalInvariant_neg (fR F : IncidenceAlgebra R[X] α) :
    globalInvariant fR (-F) = -globalInvariant fR F := by
  rw [globalInvariant_def, mul_neg_incidence, ← globalInvariant_def]

/-- Subtraction compatibility of `PaperLib.IncidenceAlgebra.globalInvariant` in its second
argument. -/
@[simp] lemma globalInvariant_sub (fR F₁ F₂ : IncidenceAlgebra R[X] α) :
    globalInvariant fR (F₁ - F₂) = globalInvariant fR F₁ - globalInvariant fR F₂ := by
  rw [sub_eq_add_neg, globalInvariant_add, globalInvariant_neg, ← sub_eq_add_neg]

/-- Quasi-Hitchin elements relative to $\kappa$ are closed under negation. -/
theorem IsQuasiHitchin.neg {κ F : IncidenceAlgebra R[X] α} (hF : IsQuasiHitchin κ F) :
    IsQuasiHitchin κ (-F) :=
  ⟨hF.isGradeBounded.neg, by rw [gradeReflect_neg, hF.gradeReflect_eq, mul_neg_incidence]⟩

/-- Quasi-Hitchin elements relative to $\kappa$ are closed under subtraction. -/
theorem IsQuasiHitchin.sub {κ F₁ F₂ : IncidenceAlgebra R[X] α}
    (h₁ : IsQuasiHitchin κ F₁) (h₂ : IsQuasiHitchin κ F₂) : IsQuasiHitchin κ (F₁ - F₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

end GlobalAndQuasiHitchinRing

section GradeLefschetzPreorder
variable {R α : Type*} [Semiring R] [Preorder R] [PartialOrder α] [GradeOrder ℤ α]

/-- An element $H \in I(\alpha, R[X])$ is grade-Lefschetz if $H(a, b)$ is Lefschetz at formal
degree $\mathrm{relRank}(a, b)$ for all $a \le b$. -/
def IsGradeLefschetz (H : IncidenceAlgebra R[X] α) : Prop :=
  ∀ ⦃a b : α⦄, a ≤ b → IsLefschetzAt (relRank a b) (H a b)

/-- Definitional equality for `PaperLib.IncidenceAlgebra.IsGradeLefschetz`. -/
lemma isGradeLefschetz_def (H : IncidenceAlgebra R[X] α) :
    IsGradeLefschetz H = (∀ ⦃a b : α⦄, a ≤ b → IsLefschetzAt (relRank a b) (H a b)) := by
  rw [IsGradeLefschetz]

/-- Unfolding equivalence characterizing `PaperLib.IncidenceAlgebra.IsGradeLefschetz`. -/
@[grind =] lemma isGradeLefschetz_iff {H : IncidenceAlgebra R[X] α} :
    IsGradeLefschetz H ↔ ∀ ⦃a b : α⦄, a ≤ b → IsLefschetzAt (relRank a b) (H a b) := by
  rw [IsGradeLefschetz]

/-- For $a \le b$, the entry $H(a, b)$ of a grade-Lefschetz element $H$ is Lefschetz at formal
degree $\mathrm{relRank}(a, b)$. -/
lemma IsGradeLefschetz.isLefschetzAt {H : IncidenceAlgebra R[X] α} (hH : IsGradeLefschetz H)
    {a b : α} (hab : a ≤ b) : IsLefschetzAt (relRank a b) (H a b) := hH hab

/-- Every grade-Lefschetz element of $I(\alpha, R[X])$ is grade-palindromic. -/
theorem IsGradeLefschetz.isGradePalindromic {H : IncidenceAlgebra R[X] α}
    (hH : IsGradeLefschetz H) : IsGradePalindromic H :=
  isGradePalindromic_iff.2 ⟨isGradeBounded_iff.2 fun _ _ hab ↦
    (hH.isLefschetzAt hab).isPalindromicAt.natDegree_le,
    _root_.IncidenceAlgebra.ext fun a b hab ↦ by
      rw [gradeReflect_apply]; exact (hH.isLefschetzAt hab).isPalindromicAt.reflect_eq⟩

/-- The zero element of $I(\alpha, R[X])$ is grade-Lefschetz. -/
theorem IsGradeLefschetz.zero : IsGradeLefschetz (0 : IncidenceAlgebra R[X] α) :=
  fun a b _ ↦ by
    rw [_root_.IncidenceAlgebra.zero_apply]; exact IsLefschetzAt.zero (d := relRank a b)

/-- Every polynomial coefficient of every entry of a grade-Lefschetz element is nonnegative. -/
theorem IsGradeLefschetz.coeff_nonneg {H : IncidenceAlgebra R[X] α}
    (hH : IsGradeLefschetz H) (a b : α) (k : ℕ) : 0 ≤ (H a b).coeff k := by
  by_cases hab : a ≤ b
  · exact (hH.isLefschetzAt hab).coeff_nonneg k
  · rw [apply_eq_zero_of_not_le hab, Polynomial.coeff_zero]

/-- For $a \le b$, $\lfloor \mathrm{relRank}(a, b) / 2 \rfloor$ is a mode of $H(a, b)$ on
`Fin (relRank a b + 1)`. -/
theorem IsGradeLefschetz.isModeOfFin_half {H : IncidenceAlgebra R[X] α}
    (hH : IsGradeLefschetz H) {a b : α} (hab : a ≤ b) :
    IsModeOfFin (fun i : Fin (relRank a b + 1) ↦ (H a b).coeff i)
      ⟨relRank a b / 2, Nat.lt_succ_of_le (Nat.div_le_self (relRank a b) 2)⟩ :=
  (hH.isLefschetzAt hab).isModeOfFin_half

end GradeLefschetzPreorder

section ProjectiveQuasiHitchinBasic
variable {R α : Type*} [Semiring R] [Preorder R] [PartialOrder α] [LocallyFiniteOrder α]
  [GradeOrder ℤ α]

/-- An element $F \in I(\alpha, R[X])$ is projective quasi-Hitchin relative to $\kappa$ if
$F = f_L * H$ for some left KLS function $f_L$ of $\kappa$ and grade-Lefschetz $H$. -/
def IsProjectiveQuasiHitchin (κ F : IncidenceAlgebra R[X] α) : Prop :=
  ∃ fL H : IncidenceAlgebra R[X] α, IsLeftKLS κ fL ∧ IsGradeLefschetz H ∧ F = fL * H

/-- Definitional equality for `PaperLib.IncidenceAlgebra.IsProjectiveQuasiHitchin`. -/
lemma isProjectiveQuasiHitchin_def (κ F : IncidenceAlgebra R[X] α) :
    IsProjectiveQuasiHitchin κ F =
      (∃ fL H : IncidenceAlgebra R[X] α, IsLeftKLS κ fL ∧ IsGradeLefschetz H ∧ F = fL * H) := by
  rw [IsProjectiveQuasiHitchin]

/-- Unfolding equivalence characterizing `PaperLib.IncidenceAlgebra.IsProjectiveQuasiHitchin`. -/
@[grind =] lemma isProjectiveQuasiHitchin_iff {κ F : IncidenceAlgebra R[X] α} :
    IsProjectiveQuasiHitchin κ F ↔
      ∃ fL H : IncidenceAlgebra R[X] α, IsLeftKLS κ fL ∧ IsGradeLefschetz H ∧ F = fL * H := by
  rw [IsProjectiveQuasiHitchin]

/-- Every projective quasi-Hitchin element relative to $\kappa$ is quasi-Hitchin. -/
theorem IsProjectiveQuasiHitchin.isQuasiHitchin {κ F : IncidenceAlgebra R[X] α}
    (hF : IsProjectiveQuasiHitchin κ F) : IsQuasiHitchin κ F := by
  obtain ⟨fL, H, hfL, hH, rfl⟩ := hF
  exact hfL.isQuasiHitchin.mul_isGradePalindromic hH.isGradePalindromic

namespace IsLeftKLS

/-- If $\kappa$ admits a left KLS function $f_L$, then $0$ is projective quasi-Hitchin. -/
theorem isProjectiveQuasiHitchin_zero {κ fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS κ fL) : IsProjectiveQuasiHitchin κ 0 :=
  ⟨fL, 0, hfL, .zero, (mul_zero fL).symm⟩

end IsLeftKLS

end ProjectiveQuasiHitchinBasic

/-! ### Part 2: Quasi-Hitchin Decomposition Equivalence and Pure-Support Rigidity -/

section SubtypeAddGroup

namespace IsGradePalindromic

/-- Grade-palindromic elements are closed under natural-number scalar multiplication. -/
lemma nsmul {R α : Type*} [Semiring R] [PartialOrder α] [GradeOrder ℤ α]
    {H : IncidenceAlgebra R[X] α} (hH : IsGradePalindromic H) (n : ℕ) :
    IsGradePalindromic (n • H) := by
  induction n with
  | zero => rw [zero_smul]; exact .zero
  | succ _ ih => rw [succ_nsmul]; exact ih.add hH

end IsGradePalindromic

/-- Quasi-Hitchin elements relative to $\kappa$ are closed under natural-number scalar
multiplication. -/
lemma IsQuasiHitchin.nsmul {R α : Type*} [Semiring R] [PartialOrder α] [LocallyFiniteOrder α]
    [GradeOrder ℤ α] {κ F : IncidenceAlgebra R[X] α} (hF : IsQuasiHitchin κ F) (n : ℕ) :
    IsQuasiHitchin κ (n • F) := by
  induction n with
  | zero => rw [zero_smul]; exact .zero
  | succ _ ih => rw [succ_nsmul]; exact ih.add hF

/-- Canonical additive commutative group structure on the subtype of grade-palindromic elements
of $I(\alpha, R[X])$ over a ring $R$. -/
noncomputable instance instAddCommGroupIsGradePalindromic {R α : Type*} [Ring R]
    [PartialOrder α] [GradeOrder ℤ α] :
    AddCommGroup {H : IncidenceAlgebra R[X] α // IsGradePalindromic H} where
  add x y := ⟨x.1 + y.1, x.2.add y.2⟩; zero := ⟨0, .zero⟩
  neg x := ⟨-x.1, x.2.neg⟩; sub x y := ⟨x.1 - y.1, x.2.sub y.2⟩
  nsmul n x := ⟨n • x.1, x.2.nsmul n⟩
  zsmul n x := ⟨n • x.1, by
    cases n with
    | ofNat m => rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact x.2.nsmul m
    | negSucc m => rw [negSucc_zsmul]; exact (x.2.nsmul (m + 1)).neg⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _); zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _); neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _); sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_smul ℕ _); nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Canonical additive commutative group structure on the subtype of quasi-Hitchin elements of
$I(\alpha, R[X])$ relative to $\kappa$ over a ring $R$. -/
noncomputable instance instAddCommGroupIsQuasiHitchin {R α : Type*} [Ring R]
    [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α] (κ : IncidenceAlgebra R[X] α) :
    AddCommGroup {F : IncidenceAlgebra R[X] α // IsQuasiHitchin κ F} where
  add x y := ⟨x.1 + y.1, x.2.add y.2⟩; zero := ⟨0, .zero⟩
  neg x := ⟨-x.1, x.2.neg⟩; sub x y := ⟨x.1 - y.1, x.2.sub y.2⟩
  nsmul n x := ⟨n • x.1, x.2.nsmul n⟩
  zsmul n x := ⟨n • x.1, by
    cases n with
    | ofNat m => rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact x.2.nsmul m
    | negSucc m => rw [negSucc_zsmul]; exact (x.2.nsmul (m + 1)).neg⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _); zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _); neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _); sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_smul ℕ _); nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)

section GradePalindromicCoe
variable {R α : Type*} [Ring R] [PartialOrder α] [GradeOrder ℤ α]

/-- Coercion of `0` from the grade-palindromic subtype to `IncidenceAlgebra R[X] α`. -/
@[simp] lemma coe_zero_isGradePalindromic :
    ((0 : {H : IncidenceAlgebra R[X] α // IsGradePalindromic H}) :
      IncidenceAlgebra R[X] α) = 0 := rfl

/-- Coercion of addition from the grade-palindromic subtype to `IncidenceAlgebra R[X] α`. -/
@[simp] lemma coe_add_isGradePalindromic
    (x y : {H : IncidenceAlgebra R[X] α // IsGradePalindromic H}) :
    (↑(x + y) : IncidenceAlgebra R[X] α) = x.1 + y.1 := rfl

/-- Coercion of negation from the grade-palindromic subtype to `IncidenceAlgebra R[X] α`. -/
@[simp] lemma coe_neg_isGradePalindromic
    (x : {H : IncidenceAlgebra R[X] α // IsGradePalindromic H}) :
    (↑(-x) : IncidenceAlgebra R[X] α) = -x.1 := rfl

/-- Coercion of subtraction from the grade-palindromic subtype to `IncidenceAlgebra R[X] α`. -/
@[simp] lemma coe_sub_isGradePalindromic
    (x y : {H : IncidenceAlgebra R[X] α // IsGradePalindromic H}) :
    (↑(x - y) : IncidenceAlgebra R[X] α) = x.1 - y.1 := rfl

end GradePalindromicCoe

section QuasiHitchinCoe
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  {κ : IncidenceAlgebra R[X] α}

/-- Coercion of `0` from the quasi-Hitchin subtype to `IncidenceAlgebra R[X] α`. -/
@[simp] lemma coe_zero_isQuasiHitchin :
    ((0 : {F : IncidenceAlgebra R[X] α // IsQuasiHitchin κ F}) :
      IncidenceAlgebra R[X] α) = 0 := rfl

/-- Coercion of addition from the quasi-Hitchin subtype to `IncidenceAlgebra R[X] α`. -/
@[simp] lemma coe_add_isQuasiHitchin (x y : {F : IncidenceAlgebra R[X] α // IsQuasiHitchin κ F}) :
    (↑(x + y) : IncidenceAlgebra R[X] α) = x.1 + y.1 := rfl

/-- Coercion of negation from the quasi-Hitchin subtype to `IncidenceAlgebra R[X] α`. -/
@[simp] lemma coe_neg_isQuasiHitchin (x : {F : IncidenceAlgebra R[X] α // IsQuasiHitchin κ F}) :
    (↑(-x) : IncidenceAlgebra R[X] α) = -x.1 := rfl

/-- Coercion of subtraction from the quasi-Hitchin subtype to `IncidenceAlgebra R[X] α`. -/
@[simp] lemma coe_sub_isQuasiHitchin (x y : {F : IncidenceAlgebra R[X] α // IsQuasiHitchin κ F}) :
    (↑(x - y) : IncidenceAlgebra R[X] α) = x.1 - y.1 := rfl

end QuasiHitchinCoe
end SubtypeAddGroup

section QuasiHitchinDecompositionDecidable
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableEq α]

/-- Factorization $W(f_R, F) = Z(f_R, f_L) * M(f_L, F)$ for unitriangular $f_L$. -/
theorem globalInvariant_eq_zFunction_mul_klsMultiplicity {fL : IncidenceAlgebra R[X] α}
    (hfL : IsUnitriangular fL) (fR F : IncidenceAlgebra R[X] α) :
    globalInvariant fR F = zFunction fR fL * klsMultiplicity fL F := by
  rw [globalInvariant_def, zFunction_def, mul_assoc, hfL.mul_klsMultiplicity]

/-- For grade-bounded unitriangular $f_L$, $M(f_L, F)$ is grade-bounded iff $F$ is grade-bounded. -/
theorem isGradeBounded_klsMultiplicity_iff {fL : IncidenceAlgebra R[X] α}
    (hfL_bd : IsGradeBounded fL) (hfL_uni : IsUnitriangular fL) {F : IncidenceAlgebra R[X] α} :
    IsGradeBounded (klsMultiplicity fL F) ↔ IsGradeBounded F :=
  ⟨fun h ↦ by rw [← hfL_uni.mul_klsMultiplicity F]; exact hfL_bd.mul h,
    fun h ↦ by rw [klsMultiplicity_def]; exact hfL_bd.unitriangularInv.mul h⟩

/-- Given a left KLS function $f_L$ of $\kappa$, $F$ is quasi-Hitchin relative to $\kappa$ if and
only if its KLS multiplicity $M(f_L, F)$ is grade-palindromic. -/
theorem isQuasiHitchin_iff_isGradePalindromic_klsMultiplicity
    {κ fL F : IncidenceAlgebra R[X] α} (hfL : IsLeftKLS κ fL) :
    IsQuasiHitchin κ F ↔ IsGradePalindromic (klsMultiplicity fL F) := by
  refine ⟨fun hF ↦ ?_, fun hH ↦ ?_⟩
  · have hH_bd : IsGradeBounded (klsMultiplicity fL F) :=
      (isGradeBounded_klsMultiplicity_iff hfL.isGradeBounded hfL.isUnitriangular).2
        hF.isGradeBounded
    refine isGradePalindromic_iff.2 ⟨hH_bd,
      eq_of_unitriangular_mul_eq (hfL.isUnitriangular_kernel.mul hfL.isUnitriangular) ?_⟩
    calc
      (κ * fL) * gradeReflect (klsMultiplicity fL F)
        = gradeReflect (fL * klsMultiplicity fL F) := by
          rw [← hfL.gradeReflect_eq, hfL.isGradeBounded.gradeReflect_mul hH_bd]
      _ = κ * (fL * klsMultiplicity fL F) := by
          rw [hfL.isUnitriangular.mul_klsMultiplicity, hF.gradeReflect_eq]
      _ = (κ * fL) * klsMultiplicity fL F := (mul_assoc κ fL _).symm
  · rw [← hfL.isUnitriangular.mul_klsMultiplicity F]
    exact hfL.isQuasiHitchin.mul_isGradePalindromic hH

/-- Bundled additive group isomorphism between grade-palindromic elements and quasi-Hitchin
elements relative to $\kappa$, sending $H \mapsto f_L * H$ with inverse $F \mapsto M(f_L, F)$. -/
noncomputable def quasiHitchinAddEquiv {κ fL : IncidenceAlgebra R[X] α} (hfL : IsLeftKLS κ fL) :
    {H : IncidenceAlgebra R[X] α // IsGradePalindromic H} ≃+
      {F : IncidenceAlgebra R[X] α // IsQuasiHitchin κ F} where
  toFun H := ⟨fL * H.1, hfL.isQuasiHitchin.mul_isGradePalindromic H.2⟩
  invFun F := ⟨klsMultiplicity fL F.1,
    (isQuasiHitchin_iff_isGradePalindromic_klsMultiplicity hfL).1 F.2⟩
  left_inv H := Subtype.ext (hfL.isUnitriangular.klsMultiplicity_mul_self H.1)
  right_inv F := Subtype.ext (hfL.isUnitriangular.mul_klsMultiplicity F.1)
  map_add' H₁ H₂ := Subtype.ext (mul_add fL H₁.1 H₂.1)

/-- Underlying incidence-algebra value of `PaperLib.IncidenceAlgebra.quasiHitchinAddEquiv`. -/
@[simp] lemma quasiHitchinAddEquiv_apply_coe {κ fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS κ fL) (H : {H : IncidenceAlgebra R[X] α // IsGradePalindromic H}) :
    (quasiHitchinAddEquiv hfL H : IncidenceAlgebra R[X] α) = fL * H.1 := by
  rw [quasiHitchinAddEquiv]; rfl

/-- Underlying incidence-algebra value of the inverse of
`PaperLib.IncidenceAlgebra.quasiHitchinAddEquiv`. -/
@[simp] lemma quasiHitchinAddEquiv_symm_apply_coe {κ fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS κ fL) (F : {F : IncidenceAlgebra R[X] α // IsQuasiHitchin κ F}) :
    ((quasiHitchinAddEquiv hfL).symm F : IncidenceAlgebra R[X] α) = klsMultiplicity fL F.1 := by
  rw [quasiHitchinAddEquiv]; rfl

end QuasiHitchinDecompositionDecidable

section QuasiHitchinGlobalAndRigidity
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
/-- For grade-bounded unitriangular $f_R$, $W(f_R, F)$ is grade-bounded iff $F$ is grade-bounded. -/
theorem isGradeBounded_globalInvariant_iff {fR : IncidenceAlgebra R[X] α}
    (hfR_bd : IsGradeBounded fR) (hfR_uni : IsUnitriangular fR) {F : IncidenceAlgebra R[X] α} :
    IsGradeBounded (globalInvariant fR F) ↔ IsGradeBounded F := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [globalInvariant_def]; exact hfR_bd.gradeReflect.mul h⟩
  have hrec : unitriangularInv (gradeReflect fR) * globalInvariant fR F = F := by
    rw [globalInvariant_def, ← mul_assoc, hfR_uni.gradeReflect.unitriangularInv_mul, one_mul]
  rw [← hrec]; exact hfR_bd.gradeReflect.unitriangularInv.mul h

/-- Given right and left KLS functions $f_R, f_L$ of $\kappa$, $W(f_R, F)$ is grade-palindromic if
and only if $M(f_L, F)$ is grade-palindromic. -/
theorem isGradePalindromic_globalInvariant_iff_klsMultiplicity [DecidableEq α]
    {κ fR fL F : IncidenceAlgebra R[X] α} (hfR : IsRightKLS κ fR) (hfL : IsLeftKLS κ fL) :
    IsGradePalindromic (globalInvariant fR F) ↔ IsGradePalindromic (klsMultiplicity fL F) := by
  have hZ_pal : IsGradePalindromic (zFunction fR fL) := isGradePalindromic_zFunction hfR hfL
  refine ⟨fun hW ↦ ?_, fun hH ↦ ?_⟩
  · have hH_bd : IsGradeBounded (klsMultiplicity fL F) :=
      (isGradeBounded_klsMultiplicity_iff hfL.isGradeBounded hfL.isUnitriangular).2
        ((isGradeBounded_globalInvariant_iff hfR.isGradeBounded hfR.isUnitriangular).1
          hW.isGradeBounded)
    refine isGradePalindromic_iff.2 ⟨hH_bd,
      eq_of_unitriangular_mul_eq (hfR.isUnitriangular.zFunction hfL.isUnitriangular) ?_⟩
    calc
      zFunction fR fL * gradeReflect (klsMultiplicity fL F)
        = gradeReflect (zFunction fR fL) * gradeReflect (klsMultiplicity fL F) := by
          rw [hZ_pal.gradeReflect_eq]
      _ = gradeReflect (zFunction fR fL * klsMultiplicity fL F) :=
          (hZ_pal.isGradeBounded.gradeReflect_mul hH_bd).symm
      _ = globalInvariant fR F := by
          rw [← globalInvariant_eq_zFunction_mul_klsMultiplicity hfL.isUnitriangular,
            hW.gradeReflect_eq]
      _ = zFunction fR fL * klsMultiplicity fL F :=
          globalInvariant_eq_zFunction_mul_klsMultiplicity hfL.isUnitriangular fR F
  · rw [globalInvariant_eq_zFunction_mul_klsMultiplicity hfL.isUnitriangular]
    exact hZ_pal.mul hH

/-- Given right and left KLS functions $f_R, f_L$ of $\kappa$, $F$ is quasi-Hitchin relative to
$\kappa$ if and only if $W(f_R, F)$ is grade-palindromic. -/
theorem isQuasiHitchin_iff_isGradePalindromic_globalInvariant
    {κ fR fL F : IncidenceAlgebra R[X] α} (hfR : IsRightKLS κ fR) (hfL : IsLeftKLS κ fL) :
    IsQuasiHitchin κ F ↔ IsGradePalindromic (globalInvariant fR F) := by
  classical
  exact (isQuasiHitchin_iff_isGradePalindromic_klsMultiplicity hfL).trans
    (isGradePalindromic_globalInvariant_iff_klsMultiplicity hfR hfL).symm

/-- *Ngô-type pure-support rigidity*: for any left KLS function $f_L$ of $\kappa$ and unitriangular
$F$, $F$ is quasi-Hitchin with strict half-rank degree if and only if $F = f_L$. -/
theorem isQuasiHitchin_and_hasStrictHalfRankDegree_iff_eq {κ fL F : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS κ fL) (hF_uni : IsUnitriangular F) :
    (IsQuasiHitchin κ F ∧ HasStrictHalfRankDegree F) ↔ F = fL :=
  ⟨fun ⟨hQH, hHalf⟩ ↦
    (isLeftKLS_iff.2 ⟨hQH.isGradeBounded, hF_uni, hHalf, hQH.gradeReflect_eq⟩).unique hfL,
    by rintro rfl; exact ⟨hfL.isQuasiHitchin, hfL.hasStrictHalfRankDegree⟩⟩

/-- For unitriangular $f_R$, $W(f_R, F) = Z(f_R, f_L)$ if and only if $F = f_L$. -/
theorem globalInvariant_eq_zFunction_iff_eq {fR : IncidenceAlgebra R[X] α}
    (hfR : IsUnitriangular fR) {fL F : IncidenceAlgebra R[X] α} :
    globalInvariant fR F = zFunction fR fL ↔ F = fL := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact globalInvariant_eq_zFunction_right fR _⟩
  classical
  apply eq_of_unitriangular_mul_eq hfR.gradeReflect
  rwa [← globalInvariant_def, ← zFunction_def]

/-- Four-way pure-support rigidity equivalence for any unitriangular $F \in I(\alpha, R[X])$
relative to right and left KLS functions $f_R, f_L$ of $\kappa$. -/
theorem quasiHitchin_pureSupport_tfae [DecidableEq α] {κ fR fL F : IncidenceAlgebra R[X] α}
    (hfR : IsRightKLS κ fR) (hfL : IsLeftKLS κ fL) (hF_uni : IsUnitriangular F) :
    [IsQuasiHitchin κ F ∧ HasStrictHalfRankDegree F,
      klsMultiplicity fL F = 1, F = fL, globalInvariant fR F = zFunction fR fL].TFAE := by
  tfae_have 1 ↔ 3 := isQuasiHitchin_and_hasStrictHalfRankDegree_iff_eq hfL hF_uni
  tfae_have 2 ↔ 3 := klsMultiplicity_eq_one_iff_eq hfL.isUnitriangular
  tfae_have 4 ↔ 3 := globalInvariant_eq_zFunction_iff_eq hfR.isUnitriangular
  tfae_finish

end QuasiHitchinGlobalAndRigidity

/-! ### Part 3: Grade-Lefschetz Cone, Projective Quasi-Hitchin, and Global Hard Lefschetz -/

section GradeLefschetzOrderedSemiring
variable {R α : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [PartialOrder α]
  [GradeOrder ℤ α]
/-- The multiplicative identity $1 \in I(\alpha, R[X])$ is grade-Lefschetz. -/
theorem IsGradeLefschetz.one [DecidableEq α] : IsGradeLefschetz (1 : IncidenceAlgebra R[X] α) := by
  intro a b _; rw [_root_.IncidenceAlgebra.one_apply]; split_ifs with heq
  · subst heq; rw [relRank_self]; exact IsLefschetzAt.one_zero
  · exact IsLefschetzAt.zero (d := relRank a b)

/-- Grade-Lefschetz elements are closed under addition. -/
theorem IsGradeLefschetz.add {H₁ H₂ : IncidenceAlgebra R[X] α}
    (h₁ : IsGradeLefschetz H₁) (h₂ : IsGradeLefschetz H₂) : IsGradeLefschetz (H₁ + H₂) :=
  fun a b hab ↦ by rw [_root_.IncidenceAlgebra.add_apply]; exact (h₁ hab).add (h₂ hab)

end GradeLefschetzOrderedSemiring

section ProjectiveQuasiHitchinOrderedSemiring
variable {R α : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [PartialOrder α]
  [LocallyFiniteOrder α] [GradeOrder ℤ α]
namespace IsLeftKLS

/-- Every left KLS function $f_L$ of $\kappa$ is projective quasi-Hitchin relative to $\kappa$. -/
theorem isProjectiveQuasiHitchin_self {κ fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS κ fL) : IsProjectiveQuasiHitchin κ fL := by
  classical exact ⟨fL, 1, hfL, .one, (mul_one fL).symm⟩

end IsLeftKLS
end ProjectiveQuasiHitchinOrderedSemiring

section ProjectiveQuasiHitchinKLS
variable {R α : Type*} [Ring R] [Preorder R] [PartialOrder α] [LocallyFiniteOrder α]
  [GradeOrder ℤ α] [DecidableEq α]
/-- Given a left KLS function $f_L$ of $\kappa$, $F$ is projective quasi-Hitchin relative to
$\kappa$ if and only if $M(f_L, F)$ is grade-Lefschetz. -/
theorem isProjectiveQuasiHitchin_iff_isGradeLefschetz_klsMultiplicity
    {κ fL F : IncidenceAlgebra R[X] α} (hfL : IsLeftKLS κ fL) :
    IsProjectiveQuasiHitchin κ F ↔ IsGradeLefschetz (klsMultiplicity fL F) := by
  refine ⟨?_, fun h ↦ ⟨fL, klsMultiplicity fL F, hfL, h,
    (hfL.isUnitriangular.mul_klsMultiplicity F).symm⟩⟩
  rintro ⟨fL', H, hfL', hH, rfl⟩
  rwa [hfL'.unique hfL, hfL.isUnitriangular.klsMultiplicity_mul_self]

end ProjectiveQuasiHitchinKLS

section ProjectiveQuasiHitchinHardLefschetz
variable {R α : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R] [PartialOrder α]
  [LocallyFiniteOrder α] [GradeOrder ℤ α]
/-- Grade-Lefschetz elements are closed under incidence convolution multiplication. -/
theorem IsGradeLefschetz.mul {H₁ H₂ : IncidenceAlgebra R[X] α}
    (h₁ : IsGradeLefschetz H₁) (h₂ : IsGradeLefschetz H₂) : IsGradeLefschetz (H₁ * H₂) := by
  intro a b _; rw [_root_.IncidenceAlgebra.mul_apply]
  refine IsLefschetzAt.sum fun z hz ↦ ?_
  obtain ⟨haz, hzb⟩ := mem_Icc.1 hz
  rw [← relRank_add_relRank haz hzb]; exact (h₁ haz).mul (h₂ hzb)

/-- Projective quasi-Hitchin elements relative to $\kappa$ are closed under addition. -/
theorem IsProjectiveQuasiHitchin.add {κ F₁ F₂ : IncidenceAlgebra R[X] α}
    (h₁ : IsProjectiveQuasiHitchin κ F₁) (h₂ : IsProjectiveQuasiHitchin κ F₂) :
    IsProjectiveQuasiHitchin κ (F₁ + F₂) := by
  obtain ⟨fL₁, H₁, hfL₁, hH₁, rfl⟩ := h₁
  obtain ⟨fL₂, H₂, hfL₂, hH₂, rfl⟩ := h₂
  exact ⟨fL₁, H₁ + H₂, hfL₁, hH₁.add hH₂, by rw [hfL₂.unique hfL₁, mul_add]⟩

/-- Projective quasi-Hitchin elements are closed under right convolution with grade-Lefschetz
elements. -/
theorem IsProjectiveQuasiHitchin.mul_isGradeLefschetz {κ F H' : IncidenceAlgebra R[X] α}
    (hF : IsProjectiveQuasiHitchin κ F) (hH' : IsGradeLefschetz H') :
    IsProjectiveQuasiHitchin κ (F * H') := by
  classical
  obtain ⟨fL, H, hfL, hH, rfl⟩ := hF
  exact ⟨fL, H * H', hfL, hH.mul hH', mul_assoc fL H H'⟩

/-- *Global Hard Lefschetz Pushforward*: if $f_L$ is a left KLS function of $\kappa$ with
grade-Lefschetz $Z(f_R, f_L)$, then $W(f_R, F)$ is grade-Lefschetz for every projective
quasi-Hitchin $F$. -/
theorem IsProjectiveQuasiHitchin.isGradeLefschetz_globalInvariant
    {κ fR fL F : IncidenceAlgebra R[X] α} (hfL : IsLeftKLS κ fL)
    (hz : IsGradeLefschetz (zFunction fR fL)) (hF : IsProjectiveQuasiHitchin κ F) :
    IsGradeLefschetz (globalInvariant fR F) := by
  classical
  obtain ⟨fL', H, hfL', hH, rfl⟩ := hF
  rw [hfL'.unique hfL, globalInvariant_def, ← mul_assoc, ← zFunction_def]
  exact hz.mul hH

/-- Under Global Hard Lefschetz hypotheses, $W(f_R, F)(a, b)$ is palindromic at `relRank a b` for
all $a \le b$. -/
theorem IsProjectiveQuasiHitchin.isPalindromicAt_globalInvariant
    {κ fR fL F : IncidenceAlgebra R[X] α} (hfL : IsLeftKLS κ fL)
    (hz : IsGradeLefschetz (zFunction fR fL)) (hF : IsProjectiveQuasiHitchin κ F)
    {a b : α} (hab : a ≤ b) : IsPalindromicAt (relRank a b) (globalInvariant fR F a b) :=
  ((hF.isGradeLefschetz_globalInvariant hfL hz).isLefschetzAt hab).isPalindromicAt

/-- Under Global Hard Lefschetz hypotheses, every coefficient of $W(f_R, F)(a, b)$ is
nonnegative. -/
theorem IsProjectiveQuasiHitchin.coeff_globalInvariant_nonneg
    {κ fR fL F : IncidenceAlgebra R[X] α} (hfL : IsLeftKLS κ fL)
    (hz : IsGradeLefschetz (zFunction fR fL)) (hF : IsProjectiveQuasiHitchin κ F)
    (a b : α) (k : ℕ) : 0 ≤ (globalInvariant fR F a b).coeff k :=
  (hF.isGradeLefschetz_globalInvariant hfL hz).coeff_nonneg a b k

/-- Under Global Hard Lefschetz hypotheses, $\lfloor \mathrm{relRank}(a, b) / 2 \rfloor$ is a mode
of $W(f_R, F)(a, b)$ on `Fin (relRank a b + 1)` for all $a \le b$. -/
theorem IsProjectiveQuasiHitchin.isModeOfFin_half_globalInvariant
    {κ fR fL F : IncidenceAlgebra R[X] α} (hfL : IsLeftKLS κ fL)
    (hz : IsGradeLefschetz (zFunction fR fL)) (hF : IsProjectiveQuasiHitchin κ F)
    {a b : α} (hab : a ≤ b) :
    IsModeOfFin (fun i : Fin (relRank a b + 1) ↦ (globalInvariant fR F a b).coeff i)
      ⟨relRank a b / 2, Nat.lt_succ_of_le (Nat.div_le_self (relRank a b) 2)⟩ :=
  (hF.isGradeLefschetz_globalInvariant hfL hz).isModeOfFin_half hab

end ProjectiveQuasiHitchinHardLefschetz

/-! ### Part 4: Sharp Hierarchy Separation on `Fin 3` over `ℤ` -/

section FinThreeSeparation

private lemma relRank_zero_two_finThree : relRank (0 : Fin 3) 2 = 2 := by simp

private lemma finThree_le_cases (P : Fin 3 → Fin 3 → Prop)
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h11 : P 1 1) (h12 : P 1 2) (h22 : P 2 2)
    {i j : Fin 3} (hij : i ≤ j) : P i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00 | ⟨0, _⟩, ⟨1, _⟩ => exact h01 | ⟨0, _⟩, ⟨2, _⟩ => exact h02
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11 | ⟨1, _⟩, ⟨2, _⟩ => exact h12 | ⟨2, _⟩, ⟨2, _⟩ => exact h22
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => simp at hij

private noncomputable def finThreeCorner (p : ℤ[X]) : IncidenceAlgebra ℤ[X] (Fin 3) where
  toFun i j := if i = j then 1 else if i = 0 ∧ j = 2 then p else 0
  eq_zero_of_not_le' i j hij := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => simp at hij ⊢

@[simp] private lemma finThreeCorner_apply (p : ℤ[X]) (i j : Fin 3) :
    finThreeCorner p i j = if i = j then 1 else if i = 0 ∧ j = 2 then p else 0 := rfl

private lemma isUnitriangular_finThreeCorner (p : ℤ[X]) : IsUnitriangular (finThreeCorner p) :=
  isUnitriangular_iff.2 fun _ ↦ by simp

private lemma isGradeLefschetz_finThreeCorner {p : ℤ[X]} (hp : IsLefschetzAt 2 p) :
    IsGradeLefschetz (finThreeCorner p) := by
  have hdiag (a : Fin 3) : IsLefschetzAt (relRank a a) (finThreeCorner p a a) := by
    rw [finThreeCorner_apply, ite_eq_left rfl, relRank_self]
    exact IsLefschetzAt.one_zero
  refine isGradeLefschetz_iff.2 fun i j hij ↦
    finThree_le_cases (fun x y ↦ IsLefschetzAt (relRank x y) (finThreeCorner p x y))
      (hdiag 0) ?_ ?_ (hdiag 1) ?_ (hdiag 2) hij
  · rw [finThreeCorner_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact IsLefschetzAt.zero _
  · rw [finThreeCorner_apply, ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩,
      relRank_zero_two_finThree]; exact hp
  · rw [finThreeCorner_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact IsLefschetzAt.zero _

private lemma isGradePalindromic_finThreeCorner {p : ℤ[X]} (hp : IsPalindromicAt 2 p) :
    IsGradePalindromic (finThreeCorner p) := by
  have h02 : finThreeCorner p 0 2 = p := by simp
  refine isGradePalindromic_iff.2 ⟨isGradeBounded_iff.2 fun i j hij ↦
      finThree_le_cases (fun x y ↦ (finThreeCorner p x y).natDegree ≤ relRank x y)
        (by simp) (by simp) (by rw [h02, relRank_zero_two_finThree]; exact hp.natDegree_le)
        (by simp) (by simp) (by simp) hij,
    _root_.IncidenceAlgebra.ext fun i j hij ↦
      finThree_le_cases (fun x y ↦ gradeReflect (finThreeCorner p) x y = finThreeCorner p x y)
        (by simp) (by simp)
        (by rw [gradeReflect_apply, h02, relRank_zero_two_finThree]; exact hp.reflect_eq)
        (by simp) (by simp) (by simp) hij⟩

private lemma rankZeta_mul_zeta_finThree :
    rankZeta ℤ (Fin 3) * (zeta ℤ[X] : IncidenceAlgebra ℤ[X] (Fin 3)) =
      zeta ℤ[X] * rankZeta ℤ (Fin 3) := by
  have hdiag (a : Fin 3) :
      (rankZeta ℤ (Fin 3) * (zeta ℤ[X] : IncidenceAlgebra ℤ[X] (Fin 3))) a a =
        ((zeta ℤ[X] : IncidenceAlgebra ℤ[X] (Fin 3)) * rankZeta ℤ (Fin 3)) a a :=
    ((IsUnitriangular.rankZeta.mul IsUnitriangular.zeta).apply_self a).trans
      ((IsUnitriangular.zeta.mul IsUnitriangular.rankZeta).apply_self a).symm
  refine _root_.IncidenceAlgebra.ext fun i j hij ↦
    finThree_le_cases
      (fun x y ↦ (rankZeta ℤ (Fin 3) * (zeta ℤ[X] : IncidenceAlgebra ℤ[X] (Fin 3))) x y =
        ((zeta ℤ[X] : IncidenceAlgebra ℤ[X] (Fin 3)) * rankZeta ℤ (Fin 3)) x y)
      (hdiag 0) ?_ ?_ (hdiag 1) ?_ (hdiag 2) hij
  · rw [_root_.IncidenceAlgebra.mul_apply, _root_.IncidenceAlgebra.mul_apply,
      (show Icc (0 : Fin 3) 1 = {0, 1} by decide)]; simp [add_comm]
  · rw [_root_.IncidenceAlgebra.mul_apply, _root_.IncidenceAlgebra.mul_apply,
      (show Icc (0 : Fin 3) 2 = {0, 1, 2} by decide)]; simp; ring
  · rw [_root_.IncidenceAlgebra.mul_apply, _root_.IncidenceAlgebra.mul_apply,
      (show Icc (1 : Fin 3) 2 = {1, 2} by decide)]; simp [add_comm]

/-- On `Fin 3` over `ℤ`, $\zeta$ is the unique left KLS function of `charKernel ℤ (Fin 3)`. -/
theorem isLeftKLS_zeta_charKernel_finThree : IsLeftKLS (charKernel ℤ (Fin 3)) (zeta ℤ[X]) := by
  refine isLeftKLS_iff.2 ⟨IsGradeBounded.zeta, IsUnitriangular.zeta,
    HasStrictHalfRankDegree.zeta, ?_⟩
  rw [gradeReflect_zeta]
  calc
    rankZeta ℤ (Fin 3) = (mu ℤ[X] * zeta ℤ[X]) * rankZeta ℤ (Fin 3) := by rw [mu_mul_zeta, one_mul]
    _ = mu ℤ[X] * (rankZeta ℤ (Fin 3) * zeta ℤ[X]) := by
      rw [mul_assoc, rankZeta_mul_zeta_finThree]
    _ = charKernel ℤ (Fin 3) * zeta ℤ[X] := by rw [← mul_assoc, ← charKernel_def]

/-- On `Fin 3` over `ℤ`, the top-interval entry $Z(\zeta, \zeta)(0, 2)$ equals $1 + X + X^2$. -/
theorem zFunction_zeta_finThree_zero_two :
    zFunction (zeta ℤ[X] : IncidenceAlgebra ℤ[X] (Fin 3)) (zeta ℤ[X]) 0 2 =
      1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [zFunction_zeta_eq_rankZeta_mul, _root_.IncidenceAlgebra.mul_apply,
    (show Icc (0 : Fin 3) 2 = {0, 1, 2} by decide)]; simp; ring

/-- On `Fin 3` over `ℤ`, $\zeta$ is projective quasi-Hitchin relative to $\chi_{\mathrm{char}}$. -/
theorem isProjectiveQuasiHitchin_zeta_finThree :
    IsProjectiveQuasiHitchin (charKernel ℤ (Fin 3)) (zeta ℤ[X]) :=
  isLeftKLS_zeta_charKernel_finThree.isProjectiveQuasiHitchin_self

/-- On `Fin 3` over `ℤ`, $\zeta$ has pure KLS multiplicity $M(\zeta, \zeta) = 1$. -/
theorem klsMultiplicity_zeta_finThree :
    klsMultiplicity (zeta ℤ[X] : IncidenceAlgebra ℤ[X] (Fin 3)) (zeta ℤ[X]) = 1 :=
  IsUnitriangular.zeta.klsMultiplicity_self

/-- Peak multiplicity witness on `Fin 3` over `ℤ`: $1$ on diagonal, $1 + 2 X + X^2$ at $(0, 2)$. -/
noncomputable def finThreePeakMultiplicity : IncidenceAlgebra ℤ[X] (Fin 3) :=
  finThreeCorner (1 + 2 * Polynomial.X + Polynomial.X ^ 2)

/-- Function-level definitional formula for
`PaperLib.IncidenceAlgebra.finThreePeakMultiplicity`. -/
lemma finThreePeakMultiplicity_def :
    ⇑finThreePeakMultiplicity = fun i j : Fin 3 ↦
      if i = j then (1 : ℤ[X])
      else if i = 0 ∧ j = 2 then 1 + 2 * Polynomial.X + Polynomial.X ^ 2 else 0 := by
  ext i j; rw [finThreePeakMultiplicity, finThreeCorner_apply]

/-- Entrywise evaluation formula for `PaperLib.IncidenceAlgebra.finThreePeakMultiplicity`. -/
@[simp, grind =] lemma finThreePeakMultiplicity_apply (i j : Fin 3) :
    finThreePeakMultiplicity i j =
      if i = j then 1
      else if i = 0 ∧ j = 2 then 1 + 2 * Polynomial.X + Polynomial.X ^ 2 else 0 := by
  rw [finThreePeakMultiplicity, finThreeCorner_apply]

/-- Peak projective quasi-Hitchin witness $F_{\mathrm{peak}} = \zeta * H_{\mathrm{peak}}$. -/
noncomputable def finThreePeakElement : IncidenceAlgebra ℤ[X] (Fin 3) :=
  zeta ℤ[X] * finThreePeakMultiplicity

/-- Definitional equality for `PaperLib.IncidenceAlgebra.finThreePeakElement`. -/
lemma finThreePeakElement_def :
    finThreePeakElement = zeta ℤ[X] * finThreePeakMultiplicity := by rw [finThreePeakElement]

/-- Entrywise convolution formula for `PaperLib.IncidenceAlgebra.finThreePeakElement`. -/
lemma finThreePeakElement_apply (i j : Fin 3) :
    finThreePeakElement i j = ∑ z ∈ Icc i j, zeta ℤ[X] i z * finThreePeakMultiplicity z j := by
  rw [finThreePeakElement_def, _root_.IncidenceAlgebra.mul_apply]

/-- `PaperLib.IncidenceAlgebra.finThreePeakMultiplicity` is grade-Lefschetz on `Fin 3` over
`ℤ`. -/
theorem isGradeLefschetz_finThreePeakMultiplicity : IsGradeLefschetz finThreePeakMultiplicity :=
  isGradeLefschetz_finThreeCorner PaperLib.Polynomial.isLefschetzAt_two_one_add_two_X_add_X_sq

/-- `PaperLib.IncidenceAlgebra.finThreePeakElement` is projective quasi-Hitchin relative to
`charKernel`. -/
theorem isProjectiveQuasiHitchin_finThreePeakElement :
    IsProjectiveQuasiHitchin (charKernel ℤ (Fin 3)) finThreePeakElement :=
  ⟨zeta ℤ[X], finThreePeakMultiplicity, isLeftKLS_zeta_charKernel_finThree,
    isGradeLefschetz_finThreePeakMultiplicity, finThreePeakElement_def⟩

/-- KLS multiplicity of `finThreePeakElement` relative to $\zeta$ is `finThreePeakMultiplicity`. -/
theorem klsMultiplicity_finThreePeakElement :
    klsMultiplicity (zeta ℤ[X]) finThreePeakElement = finThreePeakMultiplicity := by
  rw [finThreePeakElement_def]
  exact IsUnitriangular.zeta.klsMultiplicity_mul_self finThreePeakMultiplicity

/-- `finThreePeakElement` has non-pure KLS multiplicity $M(\zeta, F_{\mathrm{peak}}) \ne 1$. -/
theorem klsMultiplicity_finThreePeakElement_ne_one :
    klsMultiplicity (zeta ℤ[X]) finThreePeakElement ≠ 1 := by
  rw [klsMultiplicity_finThreePeakElement]; intro h
  have h02 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (congrFun (DFunLike.congr_fun h 0) 2)
  simp at h02

/-- The global pushforward of `finThreePeakElement` at $(0, 2)$ equals $2 + 3 X + 2 X^2$. -/
theorem globalInvariant_finThreePeakElement_zero_two :
    globalInvariant (zeta ℤ[X]) finThreePeakElement 0 2 =
      2 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  rw [globalInvariant_eq_zFunction_mul_klsMultiplicity IsUnitriangular.zeta,
    klsMultiplicity_finThreePeakElement, _root_.IncidenceAlgebra.mul_apply,
    (show Icc (0 : Fin 3) 2 = {0, 1, 2} by decide)]
  have h00 : zFunction (zeta ℤ[X] : IncidenceAlgebra ℤ[X] (Fin 3)) (zeta ℤ[X]) 0 0 = 1 :=
    (IsUnitriangular.zeta.zFunction IsUnitriangular.zeta).apply_self 0
  simp [h00, zFunction_zeta_finThree_zero_two]; ring

/-- Valley multiplicity witness on `Fin 3` over `ℤ`: $1$ on diagonal, $1 + X^2$ at $(0, 2)$. -/
noncomputable def finThreeValleyMultiplicity : IncidenceAlgebra ℤ[X] (Fin 3) :=
  finThreeCorner (1 + Polynomial.X ^ 2)

/-- Function-level definitional formula for
`PaperLib.IncidenceAlgebra.finThreeValleyMultiplicity`. -/
lemma finThreeValleyMultiplicity_def :
    ⇑finThreeValleyMultiplicity = fun i j : Fin 3 ↦
      if i = j then (1 : ℤ[X]) else if i = 0 ∧ j = 2 then 1 + Polynomial.X ^ 2 else 0 := by
  ext i j; rw [finThreeValleyMultiplicity, finThreeCorner_apply]

/-- Entrywise evaluation formula for `PaperLib.IncidenceAlgebra.finThreeValleyMultiplicity`. -/
@[simp, grind =] lemma finThreeValleyMultiplicity_apply (i j : Fin 3) :
    finThreeValleyMultiplicity i j =
      if i = j then 1 else if i = 0 ∧ j = 2 then 1 + Polynomial.X ^ 2 else 0 := by
  rw [finThreeValleyMultiplicity, finThreeCorner_apply]

/-- Valley quasi-Hitchin witness $F_{\mathrm{valley}} = \zeta * H_{\mathrm{valley}}$ on `Fin 3`. -/
noncomputable def finThreeValleyElement : IncidenceAlgebra ℤ[X] (Fin 3) :=
  zeta ℤ[X] * finThreeValleyMultiplicity

/-- Definitional equality for `PaperLib.IncidenceAlgebra.finThreeValleyElement`. -/
lemma finThreeValleyElement_def :
    finThreeValleyElement = zeta ℤ[X] * finThreeValleyMultiplicity := by rw [finThreeValleyElement]

/-- Entrywise convolution formula for `PaperLib.IncidenceAlgebra.finThreeValleyElement`. -/
lemma finThreeValleyElement_apply (i j : Fin 3) :
    finThreeValleyElement i j = ∑ z ∈ Icc i j, zeta ℤ[X] i z * finThreeValleyMultiplicity z j := by
  rw [finThreeValleyElement_def, _root_.IncidenceAlgebra.mul_apply]

/-- `PaperLib.IncidenceAlgebra.finThreeValleyMultiplicity` is grade-palindromic on `Fin 3` over
`ℤ`. -/
theorem isGradePalindromic_finThreeValleyMultiplicity :
    IsGradePalindromic finThreeValleyMultiplicity :=
  isGradePalindromic_finThreeCorner PaperLib.Polynomial.isPalindromicAt_two_one_add_X_sq

/-- `PaperLib.IncidenceAlgebra.finThreeValleyElement` is unitriangular. -/
theorem isUnitriangular_finThreeValleyElement : IsUnitriangular finThreeValleyElement := by
  rw [finThreeValleyElement_def, finThreeValleyMultiplicity]
  exact IsUnitriangular.zeta.mul (isUnitriangular_finThreeCorner _)

/-- Every polynomial coefficient of every entry of `finThreeValleyElement` is nonnegative. -/
theorem coeff_finThreeValleyElement_nonneg (i j : Fin 3) (k : ℕ) :
    0 ≤ (finThreeValleyElement i j).coeff k := by
  rw [finThreeValleyElement_apply, Polynomial.finsetSum_coeff]
  refine sum_nonneg fun z hz ↦ ?_
  rw [zeta_of_le (mem_Icc.1 hz).1, one_mul, finThreeValleyMultiplicity_apply]
  split_ifs
  · rw [Polynomial.coeff_one]; split_ifs <;> omega
  · exact PaperLib.Polynomial.coeff_nonneg_one_add_X_sq k
  · simp

/-- `PaperLib.IncidenceAlgebra.finThreeValleyElement` is quasi-Hitchin relative to
`charKernel ℤ (Fin 3)`. -/
theorem isQuasiHitchin_finThreeValleyElement :
    IsQuasiHitchin (charKernel ℤ (Fin 3)) finThreeValleyElement := by
  rw [finThreeValleyElement_def]
  exact isLeftKLS_zeta_charKernel_finThree.isQuasiHitchin.mul_isGradePalindromic
    isGradePalindromic_finThreeValleyMultiplicity

private lemma not_isGradeLefschetz_finThreeValleyMultiplicity :
    ¬ IsGradeLefschetz finThreeValleyMultiplicity := by
  intro h
  have h02 := h.isLefschetzAt (by decide : (0 : Fin 3) ≤ 2)
  rw [relRank_zero_two_finThree, finThreeValleyMultiplicity_apply,
    ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩] at h02
  exact PaperLib.Polynomial.not_isLefschetzAt_two_one_add_X_sq h02

/-- `finThreeValleyElement` is not projective quasi-Hitchin relative to `charKernel ℤ (Fin 3)`. -/
theorem not_isProjectiveQuasiHitchin_finThreeValleyElement :
    ¬ IsProjectiveQuasiHitchin (charKernel ℤ (Fin 3)) finThreeValleyElement := by
  intro h
  have hlef := (isProjectiveQuasiHitchin_iff_isGradeLefschetz_klsMultiplicity
    isLeftKLS_zeta_charKernel_finThree).1 h
  rw [finThreeValleyElement_def, IsUnitriangular.zeta.klsMultiplicity_mul_self] at hlef
  exact not_isGradeLefschetz_finThreeValleyMultiplicity hlef

/-- The multiplicative identity $1 \in I(\mathrm{Fin}\, 3, \mathbb{Z}[X])$ is grade-Lefschetz. -/
theorem isGradeLefschetz_one_finThree :
    IsGradeLefschetz (1 : IncidenceAlgebra ℤ[X] (Fin 3)) := IsGradeLefschetz.one

/-- The multiplicative identity $1 \in I(\mathrm{Fin}\, 3, \mathbb{Z}[X])$ is unitriangular. -/
theorem isUnitriangular_one_finThree :
    IsUnitriangular (1 : IncidenceAlgebra ℤ[X] (Fin 3)) := IsUnitriangular.one

/-- The identity $1 \in I(\mathrm{Fin}\, 3, \mathbb{Z}[X])$ is not quasi-Hitchin. -/
theorem not_isQuasiHitchin_charKernel_one_finThree :
    ¬ IsQuasiHitchin (charKernel ℤ (Fin 3)) 1 := by
  intro h
  have heq : (1 : IncidenceAlgebra ℤ[X] (Fin 3)) = zeta ℤ[X] :=
    (isQuasiHitchin_and_hasStrictHalfRankDegree_iff_eq
      isLeftKLS_zeta_charKernel_finThree IsUnitriangular.one).1 ⟨h, HasStrictHalfRankDegree.one⟩
  have h01 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (congrFun (DFunLike.congr_fun heq 0) 1)
  simp at h01

/-- The identity $1 \in I(\mathrm{Fin}\, 3, \mathbb{Z}[X])$ is not projective quasi-Hitchin. -/
theorem not_isProjectiveQuasiHitchin_charKernel_one_finThree :
    ¬ IsProjectiveQuasiHitchin (charKernel ℤ (Fin 3)) 1 :=
  fun h ↦ not_isQuasiHitchin_charKernel_one_finThree h.isQuasiHitchin

/-- Positive and negative separation witness for `IsGradeLefschetz` on `Fin 3` over `ℤ`. -/
theorem exists_isGradeLefschetz_and_not_finThree :
    ∃ H₁ H₂ : IncidenceAlgebra ℤ[X] (Fin 3), IsGradeLefschetz H₁ ∧ ¬ IsGradeLefschetz H₂ :=
  ⟨finThreePeakMultiplicity, finThreeValleyMultiplicity,
    isGradeLefschetz_finThreePeakMultiplicity, not_isGradeLefschetz_finThreeValleyMultiplicity⟩

/-- Positive and negative separation witness for `IsQuasiHitchin` on `Fin 3` over `ℤ`. -/
theorem exists_isQuasiHitchin_and_not_finThree :
    ∃ F₁ F₂ : IncidenceAlgebra ℤ[X] (Fin 3),
      IsQuasiHitchin (charKernel ℤ (Fin 3)) F₁ ∧ ¬ IsQuasiHitchin (charKernel ℤ (Fin 3)) F₂ :=
  ⟨finThreeValleyElement, 1,
    isQuasiHitchin_finThreeValleyElement, not_isQuasiHitchin_charKernel_one_finThree⟩

/-- Positive and negative separation witness for `IsProjectiveQuasiHitchin` on `Fin 3` over `ℤ`. -/
theorem exists_isProjectiveQuasiHitchin_and_not_finThree :
    ∃ F₁ F₂ : IncidenceAlgebra ℤ[X] (Fin 3),
      IsProjectiveQuasiHitchin (charKernel ℤ (Fin 3)) F₁ ∧
        ¬ IsProjectiveQuasiHitchin (charKernel ℤ (Fin 3)) F₂ :=
  ⟨finThreePeakElement, finThreeValleyElement,
    isProjectiveQuasiHitchin_finThreePeakElement,
    not_isProjectiveQuasiHitchin_finThreeValleyElement⟩

end FinThreeSeparation

end PaperLib.IncidenceAlgebra
end
