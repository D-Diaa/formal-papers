module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.ConjJ
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# NEC Hyperbolic Isometries, Friedrich's Elliptic Commutator Obstruction, and Boundary Rigidity

This module develops three foundational theorems on the full hyperbolic isometry group
`PGL(2, ℝ)` (non-Euclidean crystallographic, or NEC, transformations) and its orientation-preserving
subgroup `PSL(2, ℝ)` acting on the upper half-plane `ℍ` and its ideal boundary `OnePoint ℝ`:

1. **Orientation character & NEC pentachotomy on `PGL(2, ℝ)`**:
   - The orientation homomorphism `Matrix.ProjGenLinGroup.orientationSign : PGL(2, ℝ) →* ℤˣ` sends
     the projective class of `A : GL (Fin 2) ℝ` to `1` if `0 < det A` and `-1` if `det A < 0`. Its
     kernel is `ProjectiveSpecialLinearGroup.toPGL.range`, which has index `2` in `PGL(2, ℝ)`
     (witnessed by `mk UpperHalfPlane.J`).
   - Projective ellipticity (`Matrix.ProjectiveSpecialLinearGroup.IsElliptic`) and hyperbolicity
     (`Matrix.ProjectiveSpecialLinearGroup.IsHyperbolic`) on `PSL(2, R)` extend `TauCeti`'s
     `IsParabolic`, giving conjugation invariance (including under `pslConjJ`), inversion
     invariance, mutual exclusivity, and complete trichotomy.
   - Every element `g : PGL(2, ℝ)` is classified by `Matrix.ProjGenLinGroup.NECIsometryType`
     (`identity`, `elliptic`, `parabolic`, `hyperbolicTranslation`, `mirrorReflection`,
     `glideReflection`). Orientation-reversing elements split by trace: `mk A ^ 2 = 1` iff
     `trace A = 0` (`mirrorReflection`, order `2`), and `mk A ^ 2 ≠ 1` iff `trace A ≠ 0`
     (`glideReflection`, whose square lies in `toPGL.range` and is hyperbolic). The classification
     `necIsometryType` is invariant under all conjugations in `PGL(2, ℝ)`, with explicit witnesses
     for all six types.

2. **Friedrich's Elliptic Commutator & Proper-Power Conjugation Obstruction**:
   - For any elliptic `r` and any `t` in `SL(2, ℝ)` (or `PSL(2, ℝ)`), conjugating the fixed point
     of `r` to `I` yields `trace ⁅t', r'⁆ = 2 + v² ((a - d)² + (b + c)²) ≥ 2`, so `⁅t, r⁆` has
     trace `≥ 2` and is never elliptic.
   - Consequently, if an orientation-preserving `t : PSL(2, ℝ)` conjugates an elliptic
     `r : PSL(2, ℝ)` to `r ^ d` (`d : ℤ`), then `r ^ (d - 1) = ⁅t, r⁆` fixes the same interior
     point as `r` while failing to be elliptic, forcing `r ^ (d - 1) = 1` and `r ^ d = r`. By
     contrast, `mk UpperHalfPlane.J` in `PGL(2, ℝ)` conjugates `toPGL (rotation (π / 3))` to its
     distinct inverse.

3. **Four-Point Boundary Rigidity & Trivial Centralizer in `PGL(2, ℝ)`**:
   - Any `f : PGL(2, ℝ)` commuting with `toPGL h` for a hyperbolic `h : PSL(2, ℝ)` fixes every ideal
     fixed point of `h` individually.
   - Any subgroup `G ≤ PGL(2, ℝ)` containing `toPGL h₁` and `toPGL h₂` for two independent
     hyperbolic elements `h₁, h₂ : PSL(2, ℝ)` (disjoint boundary fixed-point sets) has trivial
     centralizer `Subgroup.centralizer (G : Set PGL(2, ℝ)) = ⊥` in `PGL(2, ℝ)`, witnessed by an
     explicit independent hyperbolic pair.

## Main declarations

* `Matrix.ProjGenLinGroup.orientationSign`, `Matrix.ProjGenLinGroup.ker_orientationSign`,
  `Matrix.ProjGenLinGroup.orientationSign_surjective`, `Matrix.ProjGenLinGroup.index_range_toPGL`
* `Matrix.ProjectiveSpecialLinearGroup.IsElliptic`,
  `Matrix.ProjectiveSpecialLinearGroup.IsHyperbolic`,
  `Matrix.ProjectiveSpecialLinearGroup.classification_trichotomy`
* `Matrix.ProjGenLinGroup.NECIsometryType`, `Matrix.ProjGenLinGroup.necIsometryType`,
  `Matrix.ProjGenLinGroup.necIsometryType_conj`,
  `Matrix.ProjGenLinGroup.mk_sq_eq_one_iff_trace_eq_zero_of_det_neg`,
  `Matrix.ProjGenLinGroup.exists_isHyperbolic_toPGL_eq_sq_of_det_neg_of_trace_ne_zero`
* `Matrix.SpecialLinearGroup.two_le_trace_commutatorElement_of_isElliptic`,
  `Matrix.ProjectiveSpecialLinearGroup.not_isElliptic_commutatorElement_of_isElliptic`,
  `Matrix.ProjectiveSpecialLinearGroup.zpow_eq_self_of_conj_eq_zpow_of_isElliptic`,
  `Matrix.ProjGenLinGroup.exists_conj_toPGL_eq_inv_ne_self`
* `Matrix.ProjectiveSpecialLinearGroup.AreIndependentHyperbolic`,
  `Matrix.ProjectiveSpecialLinearGroup.isHyperbolic_pow_and_fixedBy_eq`,
  `Matrix.ProjGenLinGroup.smul_eq_self_of_commute_toPGL_of_isHyperbolic`,
  `Matrix.ProjGenLinGroup.centralizer_eq_bot_of_mem_areIndependentHyperbolic`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_areIndependentHyperbolic`
-/

public section

open Matrix MulAction OnePoint UpperHalfPlane
open scoped MatrixGroups commutatorElement

/-! ### Part 1: Orientation character on `PGL(2, ℝ)` -/

namespace Matrix.ProjGenLinGroup

private lemma det_pos_of_mk_eq_mk {A B : GL (Fin 2) ℝ} (h : mk A = mk B)
    (hA : 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det) :
    0 < (B : Matrix (Fin 2) (Fin 2) ℝ).det := by
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp h
  have hdet := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ).det) hu
  simp only [Units.val_mul, det_mul, GeneralLinearGroup.coe_scalar, scalar_apply, det_diagonal,
    Fin.prod_univ_two] at hdet
  rw [← hdet]
  exact mul_pos hA (mul_self_pos.mpr u.ne_zero)

private noncomputable def glDetSign : GL (Fin 2) ℝ →* ℤˣ where
  toFun g := if 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    simp only [Units.val_mul, det_mul]
    rcases g.det_ne_zero.lt_or_gt with hg | hg <;> rcases h.det_ne_zero.lt_or_gt with hh | hh
    · simp [hg.not_gt, hh.not_gt, mul_pos_of_neg_of_neg hg hh]
    · simp [hg.not_gt, hh, (mul_neg_of_neg_of_pos hg hh).not_gt]
    · simp [hg, hh.not_gt, (mul_neg_of_pos_of_neg hg hh).not_gt]
    · simp [hg, hh, mul_pos hg hh]

/-- The **orientation character** `PGL(2, ℝ) →* ℤˣ`, sending the projective class of
`g : GL (Fin 2) ℝ` to `1` if `0 < det g` (orientation-preserving on `ℍ`) and to `-1` if `det g < 0`
(orientation-reversing on `ℍ`). -/
noncomputable def orientationSign : PGL(2, ℝ) →* ℤˣ :=
  lift glDetSign <| by
    ext u
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, glDetSign, MonoidHom.coe_mk,
      OneHom.coe_mk, GeneralLinearGroup.coe_scalar, scalar_apply, det_diagonal, Fin.prod_univ_two,
      mul_self_pos.mpr u.ne_zero, ↓reduceIte]

/-- Evaluation formula for `orientationSign` on a projective class `mk g`. -/
lemma orientationSign_def (g : GL (Fin 2) ℝ) :
    orientationSign (mk g) = if 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det then 1 else -1 := by
  rw [orientationSign, lift_mk]; rfl

@[simp, grind =]
theorem orientationSign_mk_of_det_pos {g : GL (Fin 2) ℝ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) : orientationSign (mk g) = 1 := by
  rw [orientationSign_def, ite_eq_left hg]

@[simp, grind =]
theorem orientationSign_mk_of_det_neg {g : GL (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det < 0) : orientationSign (mk g) = -1 := by
  rw [orientationSign_def, ite_eq_right hg.not_gt]

@[simp, grind =]
theorem orientationSign_mk_eq_one_iff (g : GL (Fin 2) ℝ) :
    orientationSign (mk g) = 1 ↔ 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [orientationSign_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem orientationSign_mk_eq_neg_one_iff (g : GL (Fin 2) ℝ) :
    orientationSign (mk g) = -1 ↔ (g : Matrix (Fin 2) (Fin 2) ℝ).det < 0 := by
  rw [orientationSign_def]
  split_ifs with h
  · simp [not_lt_of_gt h]
  · exact ⟨fun _ ↦ g.det_ne_zero.lt_or_gt.resolve_right h, fun _ ↦ rfl⟩

@[simp, grind =]
theorem orientationSign_toPGL (g : PSL(2, ℝ)) :
    orientationSign (ProjectiveSpecialLinearGroup.toPGL g) = 1 := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [ProjectiveSpecialLinearGroup.toPGL_mk]
  exact orientationSign_mk_of_det_pos (by simp)

@[grind =]
theorem orientationSign_mk_J : orientationSign (mk UpperHalfPlane.J) = -1 :=
  orientationSign_mk_of_det_neg (by simp [UpperHalfPlane.J])

/-- Every value of `orientationSign` is `1` or `-1`. -/
theorem orientationSign_eq_one_or_neg_one (g : PGL(2, ℝ)) :
    orientationSign g = 1 ∨ orientationSign g = -1 :=
  Int.units_eq_one_or (orientationSign g)

private lemma toGL_smul_mul_scalar {M : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : c ≠ 0)
    (hdet : (c⁻¹ • M).det = 1) :
    let A : SL(2, ℝ) := ⟨c⁻¹ • M, hdet⟩
    ((SpecialLinearGroup.toGL A *
      GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = M := by
  intro A
  ext i j
  have hA : (SpecialLinearGroup.toGL A : Matrix (Fin 2) (Fin 2) ℝ) i j = c⁻¹ * M i j := rfl
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, mul_diagonal,
    Units.val_mk0, hA]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- The kernel of `orientationSign : PGL(2, ℝ) →* ℤˣ` is precisely the image of `PSL(2, ℝ)` under
`toPGL`. -/
theorem ker_orientationSign :
    orientationSign.ker = (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
  ext x
  induction x using induction_on with | mk g =>
  rw [MonoidHom.mem_ker, orientationSign_mk_eq_one_iff]
  constructor
  · intro hdet
    have hs : 0 < Real.sqrt (g : Matrix (Fin 2) (Fin 2) ℝ).det := Real.sqrt_pos.mpr hdet
    have hA_det : ((Real.sqrt (g : Matrix (Fin 2) (Fin 2) ℝ).det)⁻¹ •
        (g : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by
      rw [det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hdet.le, inv_mul_cancel₀ hdet.ne']
    let A : SL(2, ℝ) := ⟨(Real.sqrt (g : Matrix (Fin 2) (Fin 2) ℝ).det)⁻¹ •
        (g : Matrix (Fin 2) (Fin 2) ℝ), hA_det⟩
    refine ⟨(A : PSL(2, ℝ)), ?_⟩
    rw [ProjectiveSpecialLinearGroup.toPGL_mk, mk_eq_mk_iff]
    exact ⟨Units.mk0 _ hs.ne', Units.ext (toGL_smul_mul_scalar hs.ne' hA_det)⟩
  · rintro ⟨s, hs⟩
    induction s using QuotientGroup.induction_on with | H A =>
    rw [ProjectiveSpecialLinearGroup.toPGL_mk] at hs
    exact det_pos_of_mk_eq_mk hs (by simp)

/-- An element of `PGL(2, ℝ)` lies in `PSL(2, ℝ)` (i.e. `toPGL.range`) iff its orientation sign
is `1`. -/
@[grind =]
theorem mem_range_toPGL_iff {g : PGL(2, ℝ)} :
    g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range ↔
      orientationSign g = 1 := by
  rw [← ker_orientationSign, MonoidHom.mem_ker]

/-- The orientation character `orientationSign : PGL(2, ℝ) →* ℤˣ` is surjective. -/
theorem orientationSign_surjective : Function.Surjective orientationSign := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨mk UpperHalfPlane.J, orientationSign_mk_J⟩

/-- The orientation-preserving subgroup `PSL(2, ℝ) ≃ toPGL.range` has index `2` in `PGL(2, ℝ)`. -/
theorem index_range_toPGL :
    (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range.index = 2 := by
  rw [← ker_orientationSign]
  have e := QuotientGroup.quotientKerEquivOfSurjective orientationSign orientationSign_surjective
  rw [Subgroup.index, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  rfl

/-- The square of any element of `PGL(2, ℝ)` preserves orientation and hence lies in
`toPGL.range`. -/
theorem sq_mem_range_toPGL (g : PGL(2, ℝ)) :
    g ^ 2 ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
  rw [mem_range_toPGL_iff, map_pow]
  rcases orientationSign_eq_one_or_neg_one g with h | h <;> simp [h]

end Matrix.ProjGenLinGroup

/-! ### Part 2: Projective elliptic and hyperbolic classification on `PSL(2, R)` -/

namespace Matrix.ProjectiveSpecialLinearGroup

section Preorder

variable {R : Type*} [CommRing R] [Preorder R]

/-- An element of `PSL(2, R)` is **elliptic** when it is the class of an elliptic matrix of
`SL(2, R)` (over a strictly ordered ring, equivalently `|trace A| < 2` for every lift `A`). -/
def IsElliptic (g : PSL(2, R)) : Prop :=
  ∃ A : SL(2, R), (A : PSL(2, R)) = g ∧ (A : GL (Fin 2) R).IsElliptic

/-- An element of `PSL(2, R)` is **hyperbolic** when it is the class of a hyperbolic matrix of
`SL(2, R)` (over a strictly ordered ring, equivalently `2 < |trace A|` for every lift `A`). -/
def IsHyperbolic (g : PSL(2, R)) : Prop :=
  ∃ A : SL(2, R), (A : PSL(2, R)) = g ∧ (A : GL (Fin 2) R).IsHyperbolic

/-- Definitional unfolding of `IsElliptic`. -/
lemma isElliptic_def (g : PSL(2, R)) :
    IsElliptic g ↔ ∃ A : SL(2, R), (A : PSL(2, R)) = g ∧ (A : GL (Fin 2) R).IsElliptic := Iff.rfl

/-- Definitional unfolding of `IsHyperbolic`. -/
lemma isHyperbolic_def (g : PSL(2, R)) :
    IsHyperbolic g ↔ ∃ A : SL(2, R), (A : PSL(2, R)) = g ∧ (A : GL (Fin 2) R).IsHyperbolic :=
  Iff.rfl

end Preorder

private lemma trace_conj_sl {R : Type*} [CommRing R] (A B : SL(2, R)) :
    ((A * B * A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (B : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, Matrix.one_mul]

private lemma trace_inv_sl {R : Type*} [CommRing R] (A : SL(2, R)) :
    ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace := by
  simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, add_comm]

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

@[simp, grind =]
theorem isElliptic_mk_iff (A : SL(2, R)) :
    IsElliptic (A : PSL(2, R)) ↔ (A : GL (Fin 2) R).IsElliptic := by
  refine ⟨fun ⟨B, hB, hell⟩ ↦ ?_, fun h ↦ ⟨A, rfl, h⟩⟩
  rcases mk_eq_mk_iff.mp hB with rfl | rfl
  · exact hell
  · simpa [GeneralLinearGroup.IsElliptic, SpecialLinearGroup.coe_GL_coe_matrix] using hell

@[simp, grind =]
theorem isHyperbolic_mk_iff (A : SL(2, R)) :
    IsHyperbolic (A : PSL(2, R)) ↔ (A : GL (Fin 2) R).IsHyperbolic := by
  refine ⟨fun ⟨B, hB, hhyp⟩ ↦ ?_, fun h ↦ ⟨A, rfl, h⟩⟩
  rcases mk_eq_mk_iff.mp hB with rfl | rfl
  · exact hhyp
  · simpa [GeneralLinearGroup.IsHyperbolic, SpecialLinearGroup.coe_GL_coe_matrix] using hhyp

/-- The class of `A : SL(2, R)` is elliptic iff `|trace A| < 2`. -/
theorem isElliptic_mk_iff_abs_trace_lt_two (A : SL(2, R)) :
    IsElliptic (A : PSL(2, R)) ↔ |(A : Matrix (Fin 2) (Fin 2) R).trace| < 2 := by
  rw [isElliptic_mk_iff, GeneralLinearGroup.IsElliptic, SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe]

/-- The class of `A : SL(2, R)` is hyperbolic iff `2 < |trace A|`. -/
theorem isHyperbolic_mk_iff_two_lt_abs_trace (A : SL(2, R)) :
    IsHyperbolic (A : PSL(2, R)) ↔ 2 < |(A : Matrix (Fin 2) (Fin 2) R).trace| := by
  rw [isHyperbolic_mk_iff, GeneralLinearGroup.IsHyperbolic, SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.isHyperbolic_iff_two_lt_abs_trace A.det_coe]

@[simp]
theorem not_isElliptic_one : ¬ IsElliptic (1 : PSL(2, R)) := by
  rw [← QuotientGroup.mk_one, isElliptic_mk_iff_abs_trace_lt_two]; simp

@[simp]
theorem not_isHyperbolic_one : ¬ IsHyperbolic (1 : PSL(2, R)) := by
  rw [← QuotientGroup.mk_one, isHyperbolic_mk_iff_two_lt_abs_trace]; simp

theorem IsElliptic.ne_one {g : PSL(2, R)} (hg : IsElliptic g) : g ≠ 1 := by
  rintro rfl; exact not_isElliptic_one hg

theorem IsHyperbolic.ne_one {g : PSL(2, R)} (hg : IsHyperbolic g) : g ≠ 1 := by
  rintro rfl; exact not_isHyperbolic_one hg

@[simp, grind =]
theorem isElliptic_conj_iff (g h : PSL(2, R)) : IsElliptic (g * h * g⁻¹) ↔ IsElliptic h := by
  induction g using QuotientGroup.induction_on with | H A =>
  induction h using QuotientGroup.induction_on with | H B =>
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    isElliptic_mk_iff_abs_trace_lt_two, isElliptic_mk_iff_abs_trace_lt_two, trace_conj_sl]

@[simp, grind =]
theorem isElliptic_conj_iff' (g h : PSL(2, R)) : IsElliptic (g⁻¹ * h * g) ↔ IsElliptic h := by
  simpa using isElliptic_conj_iff g⁻¹ h

@[simp, grind =]
theorem isHyperbolic_conj_iff (g h : PSL(2, R)) :
    IsHyperbolic (g * h * g⁻¹) ↔ IsHyperbolic h := by
  induction g using QuotientGroup.induction_on with | H A =>
  induction h using QuotientGroup.induction_on with | H B =>
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    isHyperbolic_mk_iff_two_lt_abs_trace, isHyperbolic_mk_iff_two_lt_abs_trace, trace_conj_sl]

@[simp, grind =]
theorem isHyperbolic_conj_iff' (g h : PSL(2, R)) :
    IsHyperbolic (g⁻¹ * h * g) ↔ IsHyperbolic h := by
  simpa using isHyperbolic_conj_iff g⁻¹ h

@[simp, grind =]
theorem isElliptic_inv_iff {g : PSL(2, R)} : IsElliptic g⁻¹ ↔ IsElliptic g := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [← QuotientGroup.mk_inv, isElliptic_mk_iff_abs_trace_lt_two,
    isElliptic_mk_iff_abs_trace_lt_two, trace_inv_sl]

@[simp, grind =]
theorem isHyperbolic_inv_iff {g : PSL(2, R)} : IsHyperbolic g⁻¹ ↔ IsHyperbolic g := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [← QuotientGroup.mk_inv, isHyperbolic_mk_iff_two_lt_abs_trace,
    isHyperbolic_mk_iff_two_lt_abs_trace, trace_inv_sl]

theorem IsElliptic.not_isParabolic {g : PSL(2, R)} (hg : IsElliptic g) : ¬ IsParabolic g := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [isElliptic_mk_iff, GeneralLinearGroup.IsElliptic, Matrix.IsElliptic] at hg
  rw [isParabolic_mk_iff, GeneralLinearGroup.IsParabolic, Matrix.IsParabolic]
  exact fun hp ↦ hg.ne hp.2

theorem IsElliptic.not_isHyperbolic {g : PSL(2, R)} (hg : IsElliptic g) : ¬ IsHyperbolic g := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [isElliptic_mk_iff, GeneralLinearGroup.IsElliptic, Matrix.IsElliptic] at hg
  rw [isHyperbolic_mk_iff, GeneralLinearGroup.IsHyperbolic, Matrix.IsHyperbolic]
  exact fun hh ↦ (hg.trans hh).false

theorem IsParabolic.not_isHyperbolic {g : PSL(2, R)} (hg : IsParabolic g) : ¬ IsHyperbolic g := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [isParabolic_mk_iff, GeneralLinearGroup.IsParabolic, Matrix.IsParabolic] at hg
  rw [isHyperbolic_mk_iff, GeneralLinearGroup.IsHyperbolic, Matrix.IsHyperbolic]
  exact fun hh ↦ hh.ne' hg.2

/-- **Complete trichotomy on `PSL(2, R)`**: every element is either the identity, elliptic,
parabolic, or hyperbolic (and these four cases are pairwise mutually exclusive). -/
theorem classification_trichotomy (g : PSL(2, R)) :
    g = 1 ∨ IsElliptic g ∨ IsParabolic g ∨ IsHyperbolic g := by
  induction g using QuotientGroup.induction_on with | H A =>
  rcases lt_trichotomy |(A : Matrix (Fin 2) (Fin 2) R).trace| 2 with hlt | heq | hgt
  · exact Or.inr (Or.inl ((isElliptic_mk_iff_abs_trace_lt_two A).mpr hlt))
  · have hsq : (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 = 4 := by rw [← sq_abs, heq]; norm_num
    rcases eq_one_or_isParabolic_of_trace_sq_eq_four hsq with h1 | hpar
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl hpar))
  · exact Or.inr (Or.inr (Or.inr ((isHyperbolic_mk_iff_two_lt_abs_trace A).mpr hgt)))

end Ordered

/-! ### Invariance under `pslConjJ` on `PSL(2, ℝ)` -/

@[simp, grind =]
theorem isElliptic_pslConjJ_iff (g : PSL(2, ℝ)) :
    IsElliptic (TauCeti.UpperHalfPlane.pslConjJ g) ↔ IsElliptic g := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [TauCeti.UpperHalfPlane.pslConjJ_mk, isElliptic_mk_iff_abs_trace_lt_two,
    isElliptic_mk_iff_abs_trace_lt_two]
  have htr : ((SpecialLinearGroup.conjJ A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace := by simp [Matrix.trace_fin_two]
  rw [htr]

@[simp, grind =]
theorem isHyperbolic_pslConjJ_iff (g : PSL(2, ℝ)) :
    IsHyperbolic (TauCeti.UpperHalfPlane.pslConjJ g) ↔ IsHyperbolic g := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [TauCeti.UpperHalfPlane.pslConjJ_mk, isHyperbolic_mk_iff_two_lt_abs_trace,
    isHyperbolic_mk_iff_two_lt_abs_trace]
  have htr : ((SpecialLinearGroup.conjJ A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace := by simp [Matrix.trace_fin_two]
  rw [htr]

@[simp, grind =]
theorem isParabolic_pslConjJ_iff (g : PSL(2, ℝ)) :
    IsParabolic (TauCeti.UpperHalfPlane.pslConjJ g) ↔ IsParabolic g := by
  induction g using QuotientGroup.induction_on with | H A =>
  rw [TauCeti.UpperHalfPlane.pslConjJ_mk, isParabolic_mk_iff, isParabolic_mk_iff]
  have hJ : (SpecialLinearGroup.conjJ A : GL (Fin 2) ℝ) =
      UpperHalfPlane.J * (A : GL (Fin 2) ℝ) * UpperHalfPlane.J⁻¹ := by
    have hinv : UpperHalfPlane.J⁻¹ = UpperHalfPlane.J :=
      inv_eq_of_mul_eq_one_right (by rw [← sq, UpperHalfPlane.J_sq])
    rw [hinv]
    simpa [SpecialLinearGroup.mapGL_coe_matrix, GeneralLinearGroup.ext_iff] using
      (SpecialLinearGroup.J_mul_mapGL_mul_J (R := ℝ) A).symm
  rw [hJ, GeneralLinearGroup.isParabolic_conj_iff]

end Matrix.ProjectiveSpecialLinearGroup

/-! ### Part 3: NEC pentachotomy on `PGL(2, ℝ)` -/

namespace Matrix.ProjGenLinGroup

/-- The six geometric types of hyperbolic plane isometries in `PGL(2, ℝ)` (the identity plus the
five non-trivial NEC isometry types):
- orientation-preserving (`orientationSign = 1`): `identity`, `elliptic`, `parabolic`,
  `hyperbolicTranslation`;
- orientation-reversing (`orientationSign = -1`): `mirrorReflection` (`g ^ 2 = 1`, zero trace) and
  `glideReflection` (`g ^ 2 ≠ 1`, nonzero trace, whose square is hyperbolic). -/
inductive NECIsometryType : Type
  | identity
  | elliptic
  | parabolic
  | hyperbolicTranslation
  | mirrorReflection
  | glideReflection
  deriving DecidableEq, Repr

/-- An orientation-reversing projective transformation `mk A` (`det A < 0`) squares to the identity
in `PGL(2, ℝ)` iff `trace A = 0` (a hyperbolic mirror reflection, of exact order `2`). -/
theorem mk_sq_eq_one_iff_trace_eq_zero_of_det_neg {A : GL (Fin 2) ℝ}
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0) :
    mk A ^ 2 = 1 ↔ (A : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
  rw [← map_pow, mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  have hCH : ((A ^ 2 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace • (A : Matrix (Fin 2) (Fin 2) ℝ) -
        (A : Matrix (Fin 2) (Fin 2) ℝ).det • 1 := by
    rw [Units.val_pow_eq_pow_val]
    exact Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two _
  constructor
  · rintro ⟨c, hc⟩
    by_contra htr
    have h1 : (A : Matrix (Fin 2) (Fin 2) ℝ).trace • (A : Matrix (Fin 2) (Fin 2) ℝ) =
        (c + (A : Matrix (Fin 2) (Fin 2) ℝ).det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [add_smul]
      have hsc : Matrix.scalar (Fin 2) c = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      rw [← hsc, hc, hCH, sub_add_cancel]
    have hAscal : (A : Matrix (Fin 2) (Fin 2) ℝ) =
        ((A : Matrix (Fin 2) (Fin 2) ℝ).trace⁻¹ * (c + (A : Matrix (Fin 2) (Fin 2) ℝ).det)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
        (A : Matrix (Fin 2) (Fin 2) ℝ).trace⁻¹ • M) h1
      simpa only [smul_smul, inv_mul_cancel₀ htr, one_smul] using h2
    have hdet_nonneg : 0 ≤ (A : Matrix (Fin 2) (Fin 2) ℝ).det := by
      rw [hAscal, det_smul, det_one, mul_one, Fintype.card_fin]; exact sq_nonneg _
    exact hdet.not_ge hdet_nonneg
  · intro htr
    refine ⟨-(A : Matrix (Fin 2) (Fin 2) ℝ).det, ?_⟩
    rw [hCH, htr, zero_smul, zero_sub, ← _root_.neg_smul]
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

/-- An orientation-reversing projective transformation `mk A` (`det A < 0`) with `trace A = 0` has
exact order `2` in `PGL(2, ℝ)`. -/
theorem orderOf_mk_eq_two_of_det_neg_of_trace_eq_zero {A : GL (Fin 2) ℝ}
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = 0) : orderOf (mk A) = 2 := by
  have hne : mk A ≠ 1 := by
    intro h1
    have := congrArg orientationSign h1
    rw [orientationSign_mk_of_det_neg hdet, map_one] at this
    exact (by decide : (-1 : ℤˣ) ≠ 1) this
  exact orderOf_eq_prime ((mk_sq_eq_one_iff_trace_eq_zero_of_det_neg hdet).mpr htr) hne

/-- The square of any orientation-reversing transformation `mk A` (`det A < 0`) with `trace A ≠ 0`
(a glide reflection) lies in `PSL(2, ℝ)` and is strictly hyperbolic. -/
theorem exists_isHyperbolic_toPGL_eq_sq_of_det_neg_of_trace_ne_zero {A : GL (Fin 2) ℝ}
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ≠ 0) :
    ∃ h : PSL(2, ℝ), ProjectiveSpecialLinearGroup.IsHyperbolic h ∧
      ProjectiveSpecialLinearGroup.toPGL h = mk A ^ 2 := by
  set d : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ).det
  have hneg_d : 0 < -d := neg_pos.mpr hdet
  have hB_det : ((-d)⁻¹ • ((A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2)).det = 1 := by
    rw [det_smul, Fintype.card_fin, det_pow, inv_pow, neg_sq]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hdet.ne)
  let B : SL(2, ℝ) := ⟨(-d)⁻¹ • ((A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2), hB_det⟩
  refine ⟨(B : PSL(2, ℝ)), ?_, ?_⟩
  · rw [ProjectiveSpecialLinearGroup.isHyperbolic_mk_iff_two_lt_abs_trace]
    have htr_sq : ((A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2).trace =
        (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 2 * d := by
      rw [Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two, trace_sub, trace_smul, trace_smul,
        trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul, sq]
      push_cast; ring
    have hBtr : (B : Matrix (Fin 2) (Fin 2) ℝ).trace =
        ((A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 2 * d) / (-d) := by
      change ((-d)⁻¹ • ((A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2)).trace = _
      rw [trace_smul, smul_eq_mul, htr_sq, div_eq_inv_mul]
    rw [hBtr]
    have hpos : 2 < ((A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 2 * d) / (-d) := by
      rw [lt_div_iff₀ hneg_d]; linarith [sq_pos_of_ne_zero htr]
    exact hpos.trans_le (le_abs_self _)
  · rw [ProjectiveSpecialLinearGroup.toPGL_mk, ← map_pow, mk_eq_mk_iff]
    refine ⟨Units.mk0 (-d) hneg_d.ne', Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val]
    exact toGL_smul_mul_scalar hneg_d.ne' hB_det

/-- The canonical **NEC classification map** `PGL(2, ℝ) → NECIsometryType`, assigning each
hyperbolic plane isometry its unique geometric type (`identity`, `elliptic`, `parabolic`,
`hyperbolicTranslation`, `mirrorReflection`, or `glideReflection`). -/
noncomputable def necIsometryType (g : PGL(2, ℝ)) : NECIsometryType := by
  classical
  exact if h : g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range then
    let s := h.choose
    if s = 1 then .identity
    else if ProjectiveSpecialLinearGroup.IsElliptic s then .elliptic
    else if ProjectiveSpecialLinearGroup.IsParabolic s then .parabolic
    else .hyperbolicTranslation
  else if g ^ 2 = 1 then .mirrorReflection
  else .glideReflection

private theorem necIsometryType_toPGL_aux (s : PSL(2, ℝ)) :
    necIsometryType (ProjectiveSpecialLinearGroup.toPGL s) =
      @ite _ (s = 1) (Classical.propDecidable _) NECIsometryType.identity
        (@ite _ (ProjectiveSpecialLinearGroup.IsElliptic s) (Classical.propDecidable _)
          NECIsometryType.elliptic
          (@ite _ (ProjectiveSpecialLinearGroup.IsParabolic s) (Classical.propDecidable _)
            NECIsometryType.parabolic NECIsometryType.hyperbolicTranslation)) := by
  classical
  have hmem : ProjectiveSpecialLinearGroup.toPGL s ∈
      (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := ⟨s, rfl⟩
  have hch : hmem.choose = s := ProjectiveSpecialLinearGroup.toPGL_injective hmem.choose_spec
  simp only [necIsometryType, dite_eq_left hmem, hch]
  congr!

@[simp, grind =]
theorem necIsometryType_one : necIsometryType (1 : PGL(2, ℝ)) = .identity := by
  have h := necIsometryType_toPGL_aux (1 : PSL(2, ℝ))
  simpa using h

theorem necIsometryType_eq_identity_iff (g : PGL(2, ℝ)) :
    necIsometryType g = .identity ↔ g = 1 := by
  classical
  constructor
  · intro h
    by_cases hmem : g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range
    · obtain ⟨s, rfl⟩ := hmem
      rw [necIsometryType_toPGL_aux] at h; split_ifs at h with hs; rw [hs, map_one]
    · simp only [necIsometryType, dite_eq_right hmem] at h; split_ifs at h
  · rintro rfl; exact necIsometryType_one

theorem necIsometryType_toPGL_of_isElliptic {s : PSL(2, ℝ)}
    (hs : ProjectiveSpecialLinearGroup.IsElliptic s) :
    necIsometryType (ProjectiveSpecialLinearGroup.toPGL s) = .elliptic := by
  rw [necIsometryType_toPGL_aux, ite_eq_right hs.ne_one, ite_eq_left hs]

theorem necIsometryType_toPGL_of_isParabolic {s : PSL(2, ℝ)}
    (hs : ProjectiveSpecialLinearGroup.IsParabolic s) :
    necIsometryType (ProjectiveSpecialLinearGroup.toPGL s) = .parabolic := by
  rw [necIsometryType_toPGL_aux, ite_eq_right hs.ne_one,
    ite_eq_right (fun he ↦ he.not_isParabolic hs), ite_eq_left hs]

theorem necIsometryType_toPGL_of_isHyperbolic {s : PSL(2, ℝ)}
    (hs : ProjectiveSpecialLinearGroup.IsHyperbolic s) :
    necIsometryType (ProjectiveSpecialLinearGroup.toPGL s) = .hyperbolicTranslation := by
  rw [necIsometryType_toPGL_aux, ite_eq_right hs.ne_one,
    ite_eq_right (fun he ↦ he.not_isHyperbolic hs),
    ite_eq_right (fun hp ↦ hp.not_isHyperbolic hs)]

theorem necIsometryType_eq_elliptic_iff (g : PGL(2, ℝ)) :
    necIsometryType g = .elliptic ↔
      ∃ s : PSL(2, ℝ), ProjectiveSpecialLinearGroup.IsElliptic s ∧
        ProjectiveSpecialLinearGroup.toPGL s = g := by
  classical
  constructor
  · intro h
    by_cases hmem : g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range
    · obtain ⟨s, rfl⟩ := hmem
      rw [necIsometryType_toPGL_aux] at h; split_ifs at h with h1 hell; exact ⟨s, hell, rfl⟩
    · simp only [necIsometryType, dite_eq_right hmem] at h; split_ifs at h
  · rintro ⟨s, hs, rfl⟩; exact necIsometryType_toPGL_of_isElliptic hs

theorem necIsometryType_eq_parabolic_iff (g : PGL(2, ℝ)) :
    necIsometryType g = .parabolic ↔
      ∃ s : PSL(2, ℝ), ProjectiveSpecialLinearGroup.IsParabolic s ∧
        ProjectiveSpecialLinearGroup.toPGL s = g := by
  classical
  constructor
  · intro h
    by_cases hmem : g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range
    · obtain ⟨s, rfl⟩ := hmem
      rw [necIsometryType_toPGL_aux] at h; split_ifs at h with h1 hell hpar; exact ⟨s, hpar, rfl⟩
    · simp only [necIsometryType, dite_eq_right hmem] at h; split_ifs at h
  · rintro ⟨s, hs, rfl⟩; exact necIsometryType_toPGL_of_isParabolic hs

theorem necIsometryType_eq_hyperbolicTranslation_iff (g : PGL(2, ℝ)) :
    necIsometryType g = .hyperbolicTranslation ↔
      ∃ s : PSL(2, ℝ), ProjectiveSpecialLinearGroup.IsHyperbolic s ∧
        ProjectiveSpecialLinearGroup.toPGL s = g := by
  classical
  constructor
  · intro h
    by_cases hmem : g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range
    · obtain ⟨s, rfl⟩ := hmem
      rw [necIsometryType_toPGL_aux] at h
      split_ifs at h with h1 hell hpar
      rcases ProjectiveSpecialLinearGroup.classification_trichotomy s with hs1 | hse | hsp | hsh
      · exact absurd hs1 h1
      · exact absurd hse hell
      · exact absurd hsp hpar
      · exact ⟨s, hsh, rfl⟩
    · simp only [necIsometryType, dite_eq_right hmem] at h; split_ifs at h
  · rintro ⟨s, hs, rfl⟩; exact necIsometryType_toPGL_of_isHyperbolic hs

theorem necIsometryType_eq_mirrorReflection_iff (g : PGL(2, ℝ)) :
    necIsometryType g = .mirrorReflection ↔ orientationSign g = -1 ∧ g ^ 2 = 1 := by
  classical
  by_cases hmem : g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range
  · have hpos : orientationSign g = 1 := mem_range_toPGL_iff.mp hmem
    obtain ⟨s, rfl⟩ := hmem
    rw [necIsometryType_toPGL_aux]
    exact ⟨fun h ↦ by split_ifs at h, fun ⟨hneg, _⟩ ↦ absurd (hpos.symm.trans hneg) (by decide)⟩
  · have hneg : orientationSign g = -1 :=
      (orientationSign_eq_one_or_neg_one g).resolve_left (fun h ↦ hmem (mem_range_toPGL_iff.mpr h))
    simp only [necIsometryType, dite_eq_right hmem, hneg, true_and]
    split_ifs with hsq <;> simp [hsq]

theorem necIsometryType_eq_glideReflection_iff (g : PGL(2, ℝ)) :
    necIsometryType g = .glideReflection ↔ orientationSign g = -1 ∧ g ^ 2 ≠ 1 := by
  classical
  by_cases hmem : g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range
  · have hpos : orientationSign g = 1 := mem_range_toPGL_iff.mp hmem
    obtain ⟨s, rfl⟩ := hmem
    rw [necIsometryType_toPGL_aux]
    exact ⟨fun h ↦ by split_ifs at h, fun ⟨hneg, _⟩ ↦ absurd (hpos.symm.trans hneg) (by decide)⟩
  · have hneg : orientationSign g = -1 :=
      (orientationSign_eq_one_or_neg_one g).resolve_left (fun h ↦ hmem (mem_range_toPGL_iff.mpr h))
    simp only [necIsometryType, dite_eq_right hmem, hneg, true_and]
    split_ifs with hsq <;> simp [hsq]

/-- For every glide reflection `g : PGL(2, ℝ)`, its square `g ^ 2` is a hyperbolic translation. -/
theorem necIsometryType_sq_of_glideReflection {g : PGL(2, ℝ)}
    (hg : necIsometryType g = .glideReflection) :
    necIsometryType (g ^ 2) = .hyperbolicTranslation := by
  obtain ⟨hneg, hsq⟩ := (necIsometryType_eq_glideReflection_iff g).mp hg
  induction g using induction_on with | mk A =>
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0 :=
    (orientationSign_mk_eq_neg_one_iff A).mp hneg
  have htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ≠ 0 :=
    mt (mk_sq_eq_one_iff_trace_eq_zero_of_det_neg hdet).mpr hsq
  obtain ⟨h, hhyp, hsqeq⟩ :=
    exists_isHyperbolic_toPGL_eq_sq_of_det_neg_of_trace_ne_zero hdet htr
  exact (necIsometryType_eq_hyperbolicTranslation_iff _).mpr ⟨h, hhyp, hsqeq⟩

/-- Conjugating `toPGL s` by `mk UpperHalfPlane.J` in `PGL(2, ℝ)` equals `toPGL (pslConjJ s)`. -/
theorem mk_J_mul_toPGL_mul_mk_J_inv (s : PSL(2, ℝ)) :
    mk UpperHalfPlane.J * ProjectiveSpecialLinearGroup.toPGL s * (mk UpperHalfPlane.J)⁻¹ =
      ProjectiveSpecialLinearGroup.toPGL (TauCeti.UpperHalfPlane.pslConjJ s) := by
  induction s using QuotientGroup.induction_on with | H A =>
  rw [ProjectiveSpecialLinearGroup.toPGL_mk, TauCeti.UpperHalfPlane.pslConjJ_mk,
    ProjectiveSpecialLinearGroup.toPGL_mk, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  have hinv : UpperHalfPlane.J⁻¹ = UpperHalfPlane.J :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, UpperHalfPlane.J_sq])
  rw [hinv]
  simpa [SpecialLinearGroup.mapGL_coe_matrix, GeneralLinearGroup.ext_iff] using
    SpecialLinearGroup.J_mul_mapGL_mul_J (R := ℝ) A

/-- Every element of `PGL(2, ℝ)` is either in `toPGL.range` or of the form `toPGL s * mk J`. -/
theorem exists_toPGL_or_toPGL_mul_mk_J (g : PGL(2, ℝ)) :
    (∃ s : PSL(2, ℝ), ProjectiveSpecialLinearGroup.toPGL s = g) ∨
      (∃ s : PSL(2, ℝ), ProjectiveSpecialLinearGroup.toPGL s * mk UpperHalfPlane.J = g) := by
  rcases orientationSign_eq_one_or_neg_one g with hpos | hneg
  · exact Or.inl (mem_range_toPGL_iff.mpr hpos)
  · have hmul : orientationSign (g * mk UpperHalfPlane.J) = 1 := by
      rw [map_mul, hneg, orientationSign_mk_J]; decide
    obtain ⟨s, hs⟩ := mem_range_toPGL_iff.mpr hmul
    refine Or.inr ⟨s, ?_⟩
    have hJsq : mk UpperHalfPlane.J * mk UpperHalfPlane.J = 1 := by
      rw [← map_mul, ← sq, UpperHalfPlane.J_sq, map_one]
    calc ProjectiveSpecialLinearGroup.toPGL s * mk UpperHalfPlane.J
        = g * mk UpperHalfPlane.J * mk UpperHalfPlane.J := by rw [hs]
      _ = g := by rw [mul_assoc, hJsq, mul_one]

/-- **Conjugation invariance of `necIsometryType` under the entire group `PGL(2, ℝ)`** (both
orientation-preserving and orientation-reversing conjugations). -/
@[simp, grind =]
theorem necIsometryType_conj (k g : PGL(2, ℝ)) :
    necIsometryType (k * g * k⁻¹) = necIsometryType g := by
  by_cases hmem : g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range
  · obtain ⟨s, rfl⟩ := hmem
    have hconj : ∃ s' : PSL(2, ℝ),
        k * ProjectiveSpecialLinearGroup.toPGL s * k⁻¹ = ProjectiveSpecialLinearGroup.toPGL s' ∧
        (s' = 1 ↔ s = 1) ∧
        (ProjectiveSpecialLinearGroup.IsElliptic s' ↔ ProjectiveSpecialLinearGroup.IsElliptic s) ∧
        (ProjectiveSpecialLinearGroup.IsParabolic s' ↔
          ProjectiveSpecialLinearGroup.IsParabolic s) := by
      rcases exists_toPGL_or_toPGL_mul_mk_J k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · refine ⟨t * s * t⁻¹, by simp [map_mul, map_inv],
          ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun x ↦ t⁻¹ * x * t) h,
            fun h ↦ by simp [h]⟩, by simp, by simp⟩
      · refine ⟨t * TauCeti.UpperHalfPlane.pslConjJ s * t⁻¹, ?_, ?_, by simp, by simp⟩
        · have hJ := mk_J_mul_toPGL_mul_mk_J_inv s
          calc (ProjectiveSpecialLinearGroup.toPGL t * mk UpperHalfPlane.J) *
                ProjectiveSpecialLinearGroup.toPGL s *
                (ProjectiveSpecialLinearGroup.toPGL t * mk UpperHalfPlane.J)⁻¹
              = ProjectiveSpecialLinearGroup.toPGL t *
                (mk UpperHalfPlane.J * ProjectiveSpecialLinearGroup.toPGL s *
                  (mk UpperHalfPlane.J)⁻¹) * (ProjectiveSpecialLinearGroup.toPGL t)⁻¹ := by group
            _ = ProjectiveSpecialLinearGroup.toPGL
                  (t * TauCeti.UpperHalfPlane.pslConjJ s * t⁻¹) := by
                rw [hJ]; simp [map_mul, map_inv]
        · exact ⟨fun h ↦ by
              have hJ1 : TauCeti.UpperHalfPlane.pslConjJ s = 1 := by
                simpa [mul_assoc] using congrArg (fun x ↦ t⁻¹ * x * t) h
              simpa using congrArg TauCeti.UpperHalfPlane.pslConjJ hJ1,
            fun h ↦ by simp [h]⟩
    obtain ⟨s', hconj_eq, h1, hell, hpar⟩ := hconj
    rw [hconj_eq, necIsometryType_toPGL_aux, necIsometryType_toPGL_aux]
    by_cases hs1 : s = 1
    · rw [ite_eq_left (h1.mpr hs1), ite_eq_left hs1]
    · rw [ite_eq_right (mt h1.mp hs1), ite_eq_right hs1]
      by_cases hse : ProjectiveSpecialLinearGroup.IsElliptic s
      · rw [ite_eq_left (hell.mpr hse), ite_eq_left hse]
      · rw [ite_eq_right (mt hell.mp hse), ite_eq_right hse]
        by_cases hsp : ProjectiveSpecialLinearGroup.IsParabolic s
        · rw [ite_eq_left (hpar.mpr hsp), ite_eq_left hsp]
        · rw [ite_eq_right (mt hpar.mp hsp), ite_eq_right hsp]
  · have hneg : orientationSign g = -1 :=
      (orientationSign_eq_one_or_neg_one g).resolve_left (fun h ↦ hmem (mem_range_toPGL_iff.mpr h))
    have hneg' : orientationSign (k * g * k⁻¹) = -1 := by
      rw [map_mul, map_mul, map_inv, mul_comm (orientationSign k), mul_assoc, mul_inv_cancel,
        mul_one, hneg]
    have hsq : (k * g * k⁻¹) ^ 2 = 1 ↔ g ^ 2 = 1 := by
      rw [conj_pow]
      exact ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun x ↦ k⁻¹ * x * k) h,
        fun h ↦ by rw [h, mul_one, mul_inv_cancel]⟩
    by_cases hg2 : g ^ 2 = 1
    · rw [(necIsometryType_eq_mirrorReflection_iff g).mpr ⟨hneg, hg2⟩,
        (necIsometryType_eq_mirrorReflection_iff _).mpr ⟨hneg', hsq.mpr hg2⟩]
    · rw [(necIsometryType_eq_glideReflection_iff g).mpr ⟨hneg, hg2⟩,
        (necIsometryType_eq_glideReflection_iff _).mpr ⟨hneg', mt hsq.mp hg2⟩]

/-! #### Explicit witnesses for all six NEC isometry types -/

private lemma two_lt_exp_half_add_exp_neg_half :
    2 < Real.exp (1 / 2) + Real.exp (-(1 / 2 : ℝ)) := by
  have h1 : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
  have hne : Real.exp (1 / 2) ≠ 1 := fun h ↦ by
    have := Real.exp_injective (h.trans Real.exp_zero.symm); norm_num at this
  rw [Real.exp_neg]
  have hsq : 0 < (Real.exp (1 / 2) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hmul : 2 * Real.exp (1 / 2) < Real.exp (1 / 2) * Real.exp (1 / 2) + 1 := by nlinarith
  have hdiv := (lt_div_iff₀ h1).mpr hmul
  have heq : (Real.exp (1 / 2) * Real.exp (1 / 2) + 1) / Real.exp (1 / 2) =
      Real.exp (1 / 2) + (Real.exp (1 / 2))⁻¹ := by field_simp [h1.ne']
  linarith

/-- Witness for `NECIsometryType.elliptic`: `toPGL (rotation (π / 3))`. -/
theorem necIsometryType_rotation_pi_div_three :
    necIsometryType
        (ProjectiveSpecialLinearGroup.toPGL (SpecialLinearGroup.rotation (Real.pi / 3) : PSL(2, ℝ)))
      = .elliptic := by
  refine necIsometryType_toPGL_of_isElliptic ?_
  rw [ProjectiveSpecialLinearGroup.isElliptic_mk_iff_abs_trace_lt_two]
  have htr : ((SpecialLinearGroup.rotation (Real.pi / 3) : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ).trace = 1 := by
    simp [Matrix.trace_fin_two, Real.cos_pi_div_three]; norm_num
  rw [htr]; norm_num

/-- Witness for `NECIsometryType.parabolic`: `toPGL (upperRightHom 1)`. -/
theorem necIsometryType_upperRightHom_one :
    necIsometryType
        (ProjectiveSpecialLinearGroup.toPGL (ProjectiveSpecialLinearGroup.upperRightHom (1 : ℝ)))
      = .parabolic :=
  necIsometryType_toPGL_of_isParabolic
    (ProjectiveSpecialLinearGroup.isParabolic_upperRightHom_iff.mpr one_ne_zero)

/-- Witness for `NECIsometryType.hyperbolicTranslation`: `toPGL (dilation 1)`. -/
theorem necIsometryType_dilation_one :
    necIsometryType
        (ProjectiveSpecialLinearGroup.toPGL (SpecialLinearGroup.dilation 1 : PSL(2, ℝ)))
      = .hyperbolicTranslation := by
  refine necIsometryType_toPGL_of_isHyperbolic ?_
  rw [ProjectiveSpecialLinearGroup.isHyperbolic_mk_iff_two_lt_abs_trace,
    SpecialLinearGroup.trace_dilation]
  exact two_lt_exp_half_add_exp_neg_half.trans_le (le_abs_self _)

/-- Witness for `NECIsometryType.mirrorReflection`: `mk UpperHalfPlane.J`. -/
theorem necIsometryType_mk_J :
    necIsometryType (mk UpperHalfPlane.J) = .mirrorReflection := by
  refine (necIsometryType_eq_mirrorReflection_iff _).mpr ⟨orientationSign_mk_J, ?_⟩
  rw [← map_pow, UpperHalfPlane.J_sq, map_one]

/-- Witness for `NECIsometryType.glideReflection`: `mk (J * dilation 1)`. -/
theorem necIsometryType_mk_J_mul_dilation_one :
    necIsometryType (mk (UpperHalfPlane.J * (SpecialLinearGroup.dilation 1 : GL (Fin 2) ℝ))) =
      .glideReflection := by
  have hdet : ((UpperHalfPlane.J * (SpecialLinearGroup.dilation 1 : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det < 0 := by
    have hdet_eq : ((UpperHalfPlane.J * (SpecialLinearGroup.dilation 1 : GL (Fin 2) ℝ) :
        GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
      rw [Units.val_mul, det_mul, SpecialLinearGroup.coe_GL_coe_matrix,
        SpecialLinearGroup.det_coe, mul_one]
      have hJ : (UpperHalfPlane.J : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
        simp [UpperHalfPlane.J]
      exact hJ
    rw [hdet_eq]; norm_num
  have htr : ((UpperHalfPlane.J * (SpecialLinearGroup.dilation 1 : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).trace ≠ 0 := by
    have hcalc : ((UpperHalfPlane.J * (SpecialLinearGroup.dilation 1 : GL (Fin 2) ℝ) :
        GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).trace =
        Real.exp (-(1 / 2 : ℝ)) - Real.exp (1 / 2) := by
      simp [Units.val_mul, Matrix.trace_fin_two, UpperHalfPlane.J, SpecialLinearGroup.coe_dilation]
      ring
    rw [hcalc, sub_ne_zero]
    intro h
    have := Real.exp_injective h; norm_num at this
  refine (necIsometryType_eq_glideReflection_iff _).mpr
    ⟨orientationSign_mk_of_det_neg hdet, ?_⟩
  exact mt (mk_sq_eq_one_iff_trace_eq_zero_of_det_neg hdet).mp htr

/-- All six NEC isometry types are inhabited by explicit elements of `PGL(2, ℝ)`. -/
theorem necIsometryType_surjective : Function.Surjective necIsometryType := by
  rintro (_ | _ | _ | _ | _ | _)
  · exact ⟨1, necIsometryType_one⟩
  · exact ⟨_, necIsometryType_rotation_pi_div_three⟩
  · exact ⟨_, necIsometryType_upperRightHom_one⟩
  · exact ⟨_, necIsometryType_dilation_one⟩
  · exact ⟨_, necIsometryType_mk_J⟩
  · exact ⟨_, necIsometryType_mk_J_mul_dilation_one⟩

end Matrix.ProjGenLinGroup

/-! ### Part 4: Friedrich's elliptic commutator and proper-power conjugation obstruction -/

namespace Matrix.SpecialLinearGroup

/-- **Exact trace identity for the commutator of a matrix in `SL(2, ℝ)` with a rotation about `I`**:
if `r' : SL(2, ℝ)` fixes `UpperHalfPlane.I` (so `r' = !![u, v; -v, u]` with `u² + v² = 1`) and
`t' = !![a, b; c, d] ∈ SL(2, ℝ)`, then
`trace ⁅t', r'⁆ = 2 + (r' 0 1)² * ((t' 0 0 - t' 1 1)² + (t' 0 1 + t' 1 0)²)`. -/
theorem trace_commutatorElement_of_smul_I_eq_I {r' : SL(2, ℝ)}
    (hr' : r' • UpperHalfPlane.I = UpperHalfPlane.I) (t' : SL(2, ℝ)) :
    ((⁅t', r'⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 + r' 0 1 ^ 2 * ((t' 0 0 - t' 1 1) ^ 2 + (t' 0 1 + t' 1 0) ^ 2) := by
  obtain ⟨h11, h10⟩ := (smul_I_eq_I_iff r').mp hr'
  have hsub := trace_commutatorElement_sub_two_fin_two t' r'
  rw [Matrix.det_fin_two] at hsub
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, h11, h10] at hsub
  linear_combination hsub

/-- **Friedrich's Elliptic Commutator Trace Bound in `SL(2, ℝ)`**: for every elliptic matrix
`r : SL(2, ℝ)` (`|trace r| < 2`) and every `t : SL(2, ℝ)`, the commutator `⁅t, r⁆` has trace
at least `2`. -/
theorem two_le_trace_commutatorElement_of_isElliptic {r : SL(2, ℝ)}
    (hr : (r : Matrix (Fin 2) (Fin 2) ℝ).IsElliptic) (t : SL(2, ℝ)) :
    2 ≤ ((⁅t, r⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  have hgl_ell : (r : GL (Fin 2) ℝ).IsElliptic := hr
  set z₀ : ℍ := UpperHalfPlane.fixedPt (r : GL (Fin 2) ℝ) hgl_ell
  have hz₀ : r • z₀ = z₀ := by
    rw [← SpecialLinearGroup.toGL_smul]
    exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hgl_ell).mpr rfl
  set g : SL(2, ℝ) := z₀.toSL2R
  set r' : SL(2, ℝ) := g⁻¹ * r * g
  set t' : SL(2, ℝ) := g⁻¹ * t * g
  have hr'I : r' • UpperHalfPlane.I = UpperHalfPlane.I := by
    change (g⁻¹ * r * g) • UpperHalfPlane.I = UpperHalfPlane.I
    rw [mul_smul, mul_smul, show g • UpperHalfPlane.I = z₀ from UpperHalfPlane.toSL2R_smul_I z₀,
      hz₀, show z₀ = g • UpperHalfPlane.I from (UpperHalfPlane.toSL2R_smul_I z₀).symm,
      inv_smul_smul]
  have hconj : ⁅t', r'⁆ = g⁻¹ * ⁅t, r⁆ * g := by
    simp only [t', r', commutatorElement_def]; group
  have htr_eq : ((⁅t, r⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      ((⁅t', r'⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [hconj, coe_mul, coe_mul, Matrix.trace_mul_cycle, ← coe_mul, mul_inv_cancel, coe_one,
      Matrix.one_mul]
  rw [htr_eq, trace_commutatorElement_of_smul_I_eq_I hr'I t']
  have hnn : 0 ≤ r' 0 1 ^ 2 * ((t' 0 0 - t' 1 1) ^ 2 + (t' 0 1 + t' 1 0) ^ 2) := by positivity
  linarith

/-- The commutator of any element `t : SL(2, ℝ)` with an elliptic `r : SL(2, ℝ)` is never
elliptic. -/
theorem not_isElliptic_commutatorElement_of_isElliptic {r : SL(2, ℝ)}
    (hr : (r : Matrix (Fin 2) (Fin 2) ℝ).IsElliptic) (t : SL(2, ℝ)) :
    ¬ ((⁅t, r⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).IsElliptic := by
  rw [Matrix.isElliptic_iff_abs_trace_lt_two (⁅t, r⁆ : SL(2, ℝ)).det_coe]
  exact not_lt.mpr ((two_le_trace_commutatorElement_of_isElliptic hr t).trans (le_abs_self _))

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- **Friedrich's Elliptic Commutator Obstruction in `PSL(2, ℝ)`**: the commutator `⁅t, r⁆` of any
element `t : PSL(2, ℝ)` with an elliptic element `r : PSL(2, ℝ)` is never elliptic. -/
theorem not_isElliptic_commutatorElement_of_isElliptic {r : PSL(2, ℝ)} (hr : IsElliptic r)
    (t : PSL(2, ℝ)) : ¬ IsElliptic ⁅t, r⁆ := by
  induction r using QuotientGroup.induction_on with | H R =>
  induction t using QuotientGroup.induction_on with | H T =>
  rw [isElliptic_mk_iff] at hr
  have hcomm : ⁅(T : PSL(2, ℝ)), (R : PSL(2, ℝ))⁆ = ((⁅T, R⁆ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [hcomm, isElliptic_mk_iff]
  exact SpecialLinearGroup.not_isElliptic_commutatorElement_of_isElliptic hr T

/-- Every elliptic element of `PSL(2, ℝ)` fixes an interior point of the upper half-plane `ℍ`. -/
theorem exists_smul_eq_self_of_isElliptic {r : PSL(2, ℝ)} (hr : IsElliptic r) :
    ∃ z : ℍ, r • z = z := by
  induction r using QuotientGroup.induction_on with | H R =>
  rw [isElliptic_mk_iff] at hr
  refine ⟨UpperHalfPlane.fixedPt (R : GL (Fin 2) ℝ) hr, ?_⟩
  rw [UpperHalfPlane.pslMk_smul, ← SpecialLinearGroup.toGL_smul]
  exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hr).mpr rfl

/-- **Proper-Power Conjugation Obstruction in `PSL(2, ℝ)` (Friedrich 2008)**: if `r : PSL(2, ℝ)` is
elliptic and an orientation-preserving transformation `t : PSL(2, ℝ)` conjugates `r` to an integer
power `r ^ d` (`d : ℤ`), then `r ^ (d - 1) = 1`, and hence `r ^ d = r` (`t * r * t⁻¹ = r`). -/
theorem zpow_sub_one_eq_one_of_conj_eq_zpow_of_isElliptic {r t : PSL(2, ℝ)} (hr : IsElliptic r)
    {d : ℤ} (hconj : t * r * t⁻¹ = r ^ d) : r ^ (d - 1) = 1 := by
  have hcomm : ⁅t, r⁆ = r ^ (d - 1) := by
    rw [commutatorElement_def, hconj, _root_.zpow_sub, zpow_one]
  obtain ⟨z, hz⟩ := exists_smul_eq_self_of_isElliptic hr
  have hfix : r ^ (d - 1) • z = z := by
    have hzpow : ∀ k : ℤ, r ^ k • z = z := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => rw [_root_.zpow_add_one, mul_smul, hz, ih]
      | pred n ih =>
        have hinv : r⁻¹ • z = z := by conv_lhs => rw [← hz]; rw [inv_smul_smul]
        rw [_root_.zpow_sub_one, mul_smul, hinv, ih]
    exact hzpow (d - 1)
  by_contra hne
  have hnotell : ¬ IsElliptic (r ^ (d - 1)) := by
    rw [← hcomm]; exact not_isElliptic_commutatorElement_of_isElliptic hr t
  refine hnotell ?_
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (r ^ (d - 1))
  rw [← hA] at hfix hne ⊢
  rw [UpperHalfPlane.pslMk_smul] at hfix
  have hell := SpecialLinearGroup.isElliptic_of_smul_eq_self_of_ne_one hfix hne
  rw [isElliptic_mk_iff]
  have hmap : SpecialLinearGroup.mapGL ℝ A = (A : GL (Fin 2) ℝ) := by
    ext i j; simp [SpecialLinearGroup.mapGL_coe_matrix]
  rwa [hmap] at hell

/-- Corollary of `zpow_sub_one_eq_one_of_conj_eq_zpow_of_isElliptic`: an elliptic element of
`PSL(2, ℝ)` can only be conjugated to a power `r ^ d` in `PSL(2, ℝ)` when `r ^ d = r` (equivalently
`t * r * t⁻¹ = r`). -/
theorem zpow_eq_self_of_conj_eq_zpow_of_isElliptic {r t : PSL(2, ℝ)} (hr : IsElliptic r)
    {d : ℤ} (hconj : t * r * t⁻¹ = r ^ d) : r ^ d = r := by
  have h1 := zpow_sub_one_eq_one_of_conj_eq_zpow_of_isElliptic hr hconj
  rw [_root_.zpow_sub, zpow_one, mul_inv_eq_one] at h1
  exact h1

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjGenLinGroup

/-- **Sharpness of orientation preservation in the proper-power conjugation obstruction**: in
`PGL(2, ℝ)`, the orientation-reversing reflection `mk UpperHalfPlane.J` conjugates the elliptic
rotation `r = toPGL (rotation (π / 3))` to its distinct inverse `r⁻¹ ≠ r`. -/
theorem exists_conj_toPGL_eq_inv_ne_self :
    ∃ (r : PSL(2, ℝ)) (t : PGL(2, ℝ)),
      ProjectiveSpecialLinearGroup.IsElliptic r ∧
      orientationSign t = -1 ∧
      t * ProjectiveSpecialLinearGroup.toPGL r * t⁻¹ =
        (ProjectiveSpecialLinearGroup.toPGL r)⁻¹ ∧
      (ProjectiveSpecialLinearGroup.toPGL r)⁻¹ ≠ ProjectiveSpecialLinearGroup.toPGL r := by
  let r : PSL(2, ℝ) := (SpecialLinearGroup.rotation (Real.pi / 3) : PSL(2, ℝ))
  refine ⟨r, mk UpperHalfPlane.J, ?_, orientationSign_mk_J, ?_, ?_⟩
  · rw [ProjectiveSpecialLinearGroup.isElliptic_mk_iff_abs_trace_lt_two]
    have htr : ((SpecialLinearGroup.rotation (Real.pi / 3) : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace = 1 := by
      simp [Matrix.trace_fin_two, Real.cos_pi_div_three]; norm_num
    rw [htr]; norm_num
  · rw [mk_J_mul_toPGL_mul_mk_J_inv, ← map_inv]
    congr 1
    rw [TauCeti.UpperHalfPlane.pslConjJ_mk, ← QuotientGroup.mk_inv]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.rotation_inv]
  · intro heq
    have hr_inv : r⁻¹ = r := ProjectiveSpecialLinearGroup.toPGL_injective
      (by simpa [map_inv] using heq)
    have hsq : r ^ 2 = 1 := by
      calc r ^ 2 = r * r := sq r
        _ = r * r⁻¹ := by rw [hr_inv]
        _ = 1 := mul_inv_cancel r
    have h2 : ((SpecialLinearGroup.rotation (Real.pi / 3) ^ 2 : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
      simpa [r] using hsq
    rw [← QuotientGroup.mk_one, ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h2
    have hsq_rot : SpecialLinearGroup.rotation (Real.pi / 3) ^ 2 =
        SpecialLinearGroup.rotation (2 * (Real.pi / 3)) := by
      rw [sq, ← SpecialLinearGroup.rotation_add]; congr 1; ring
    rw [hsq_rot] at h2
    have h00 : Real.cos (2 * (Real.pi / 3)) = 1 ∨ Real.cos (2 * (Real.pi / 3)) = -1 := by
      rcases h2 with h | h
      · left; simpa using congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h.symm
      · right
        have hneg := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h.symm
        simp at hneg; linarith
    have hval : Real.cos (2 * (Real.pi / 3)) = -(1 / 2 : ℝ) := by
      rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [hval] at h00; norm_num at h00

end Matrix.ProjGenLinGroup

/-! ### Part 5: Four-point boundary rigidity and trivial centralizer in `PGL(2, ℝ)` -/

namespace Matrix.ProjectiveSpecialLinearGroup

/-- Two elements `h₁, h₂ : PSL(2, ℝ)` are **independent hyperbolic elements** if both are
hyperbolic and their ideal boundary fixed-point sets in `OnePoint ℝ` are disjoint. -/
def AreIndependentHyperbolic (h₁ h₂ : PSL(2, ℝ)) : Prop :=
  IsHyperbolic h₁ ∧ IsHyperbolic h₂ ∧
    Disjoint (MulAction.fixedBy (OnePoint ℝ) h₁) (MulAction.fixedBy (OnePoint ℝ) h₂)

/-- Definitional unfolding of `AreIndependentHyperbolic`. -/
lemma areIndependentHyperbolic_def (h₁ h₂ : PSL(2, ℝ)) :
    AreIndependentHyperbolic h₁ h₂ ↔
      IsHyperbolic h₁ ∧ IsHyperbolic h₂ ∧
        Disjoint (MulAction.fixedBy (OnePoint ℝ) h₁) (MulAction.fixedBy (OnePoint ℝ) h₂) :=
  Iff.rfl

/-- Symmetry of `AreIndependentHyperbolic`. -/
theorem AreIndependentHyperbolic.symm {h₁ h₂ : PSL(2, ℝ)}
    (h : AreIndependentHyperbolic h₁ h₂) : AreIndependentHyperbolic h₂ h₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Every hyperbolic element of `PSL(2, ℝ)` fixes at least two distinct points on `OnePoint ℝ`. -/
theorem IsHyperbolic.exists_ne_fixedBy {h : PSL(2, ℝ)} (hh : IsHyperbolic h) :
    ∃ ξ η : OnePoint ℝ, ξ ≠ η ∧ ξ ∈ MulAction.fixedBy (OnePoint ℝ) h ∧
      η ∈ MulAction.fixedBy (OnePoint ℝ) h := by
  induction h using QuotientGroup.induction_on with | H A =>
  exact exists_ne_smul_eq_self_of_two_lt_abs_trace
    ((isHyperbolic_mk_iff_two_lt_abs_trace A).mp hh)

/-- A hyperbolic element of `PSL(2, ℝ)` has exactly two fixed points on `OnePoint ℝ`. -/
theorem IsHyperbolic.encard_fixedBy_eq_two {h : PSL(2, ℝ)} (hh : IsHyperbolic h) :
    (MulAction.fixedBy (OnePoint ℝ) h).encard = 2 := by
  obtain ⟨ξ, η, hne, hξ, hη⟩ := hh.exists_ne_fixedBy
  have hge : 2 ≤ (MulAction.fixedBy (OnePoint ℝ) h).encard := by
    have hsub : ({ξ, η} : Set (OnePoint ℝ)) ⊆ MulAction.fixedBy (OnePoint ℝ) h := by
      rintro x (rfl | rfl) <;> assumption
    calc (2 : ENat) = ({ξ, η} : Set (OnePoint ℝ)).encard := (Set.encard_pair hne).symm
      _ ≤ (MulAction.fixedBy (OnePoint ℝ) h).encard := Set.encard_le_encard hsub
  have hle : (MulAction.fixedBy (OnePoint ℝ) h).encard ≤ 2 := by
    induction h using QuotientGroup.induction_on with | H A =>
    have hnotc : (A : GL (Fin 2) ℝ) ∉ Subgroup.center (GL (Fin 2) ℝ) := fun hc ↦
      hh.ne_one <| toPGL_injective <| by
        rw [toPGL_mk, map_one]; exact ProjGenLinGroup.mk_eq_one.mpr hc
    have heq : MulAction.fixedBy (OnePoint ℝ) (A : PSL(2, ℝ)) =
        MulAction.fixedBy (OnePoint ℝ) (A : GL (Fin 2) ℝ) := by
      ext c; simp [MulAction.mem_fixedBy]
    rw [heq]
    exact GeneralLinearGroup.encard_fixedBy_le_two hnotc
  exact le_antisymm hle hge

private theorem exists_dilation_ne_zero_of_isHyperbolic_of_fix_zero_infty {h : PSL(2, ℝ)}
    (hh : IsHyperbolic h) (h0 : h • ((0 : ℝ) : OnePoint ℝ) = (0 : ℝ))
    (hinf : h • (∞ : OnePoint ℝ) = ∞) :
    ∃ s : ℝ, s ≠ 0 ∧ h = (SpecialLinearGroup.dilation s : PSL(2, ℝ)) := by
  induction h using QuotientGroup.induction_on with | H A =>
  have h10 : A 1 0 = 0 := (mk_smul_infty_eq_infty_iff A).mp hinf
  have h01 : A 0 1 = 0 := by simpa using ((mk_smul_zero_eq_coe_iff (A := A) (e := 0)).mp h0).2
  have hdet : A 0 0 * A 1 1 = 1 := by simpa [h10, h01] using A.fin_two_mul_sub_mul_eq_one
  have ha_ne : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  rcases ha_ne.lt_or_gt with ha_neg | ha_pos
  · set s := 2 * Real.log ((-A : SL(2, ℝ)) 0 0)
    have hAneg : (-A : SL(2, ℝ)) = SpecialLinearGroup.dilation s :=
      SpecialLinearGroup.eq_dilation_two_mul_log (by simp [h10]) (by simp [h01])
        (by simpa using neg_pos.mpr ha_neg)
    refine ⟨s, fun hs ↦ hh.ne_one ?_, ?_⟩
    · rw [← mk_neg, hAneg, hs, SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
    · rw [← mk_neg, hAneg]
  · set s := 2 * Real.log (A 0 0)
    have hApos : A = SpecialLinearGroup.dilation s :=
      SpecialLinearGroup.eq_dilation_two_mul_log h10 h01 ha_pos
    refine ⟨s, fun hs ↦ hh.ne_one ?_, ?_⟩
    · rw [hApos, hs, SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
    · rw [hApos]

/-- Every positive natural power `h ^ k` (`k ≠ 0`) of a hyperbolic element `h : PSL(2, ℝ)` is
hyperbolic and has the exact same ideal boundary fixed-point set in `OnePoint ℝ`. -/
theorem isHyperbolic_pow_and_fixedBy_eq {h : PSL(2, ℝ)} (hh : IsHyperbolic h) {k : ℕ}
    (hk : k ≠ 0) :
    IsHyperbolic (h ^ k) ∧
      MulAction.fixedBy (OnePoint ℝ) (h ^ k) = MulAction.fixedBy (OnePoint ℝ) h := by
  obtain ⟨ξ, η, hne, hξ, hη⟩ := hh.exists_ne_fixedBy
  obtain ⟨G, hGdet, hG0, hGinf⟩ := OnePoint.exists_smul_zero_infty_eq hne
  let gSL : SL(2, ℝ) := ⟨G.val, hGdet⟩
  have hgSL_coe : (gSL : GL (Fin 2) ℝ) = G := Units.ext rfl
  let g : PSL(2, ℝ) := (gSL : PSL(2, ℝ))
  have hg0 : g • ((0 : ℝ) : OnePoint ℝ) = ξ := by
    change (gSL : GL (Fin 2) ℝ) • ((0 : ℝ) : OnePoint ℝ) = ξ; rw [hgSL_coe]; exact hG0
  have hginf : g • (∞ : OnePoint ℝ) = η := by
    change (gSL : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ) = η; rw [hgSL_coe]; exact hGinf
  let h' : PSL(2, ℝ) := g⁻¹ * h * g
  have hh' : IsHyperbolic h' := by simpa [h'] using hh
  have h'0 : h' • ((0 : ℝ) : OnePoint ℝ) = (0 : ℝ) := by
    simp only [h', mul_smul, hg0]; rw [show h • ξ = ξ from hξ, ← hg0, inv_smul_smul]
  have h'inf : h' • (∞ : OnePoint ℝ) = ∞ := by
    simp only [h', mul_smul, hginf]; rw [show h • η = η from hη, ← hginf, inv_smul_smul]
  obtain ⟨s, hs, hh'eq⟩ := exists_dilation_ne_zero_of_isHyperbolic_of_fix_zero_infty hh' h'0 h'inf
  have hpow_dil : ∀ n : ℕ, (SpecialLinearGroup.dilation s : SL(2, ℝ)) ^ n =
      SpecialLinearGroup.dilation (n * s) := fun n ↦ by
    induction n with
    | zero => simp [SpecialLinearGroup.dilation_zero]
    | succ m ih => rw [pow_succ, ih, ← SpecialLinearGroup.dilation_add]; congr 1; push_cast; ring
  have hEq_h : h = g * (SpecialLinearGroup.dilation s : PSL(2, ℝ)) * g⁻¹ := by
    rw [← hh'eq]; simp [h', mul_assoc]
  have hhk : IsHyperbolic (h ^ k) := by
    rw [hEq_h, conj_pow, ← QuotientGroup.mk_pow, hpow_dil, isHyperbolic_conj_iff,
      isHyperbolic_mk_iff_two_lt_abs_trace, SpecialLinearGroup.trace_dilation]
    have hks : (k : ℝ) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk) hs
    have hgt : 2 < Real.exp ((k : ℝ) * s / 2) + Real.exp (-((k : ℝ) * s / 2)) := by
      have hne1 : Real.exp ((k : ℝ) * s / 2) ≠ 1 := fun he ↦
        hks (by have h0 := Real.exp_injective (he.trans Real.exp_zero.symm); linarith)
      have hmul : Real.exp ((k : ℝ) * s / 2) * Real.exp (-((k : ℝ) * s / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne1), Real.exp_pos (-((k : ℝ) * s / 2))]
    exact hgt.trans_le (le_abs_self _)
  have hpow_fix : ∀ (n : ℕ) (y : OnePoint ℝ), y ∈ MulAction.fixedBy (OnePoint ℝ) h →
      y ∈ MulAction.fixedBy (OnePoint ℝ) (h ^ n) := fun n y hy ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      change (h ^ (m + 1)) • y = y
      rw [pow_succ, mul_smul, show h • y = y from hy]
      exact ih
  refine ⟨hhk, Set.Subset.antisymm (fun x hx ↦ ?_) (fun y hy ↦ hpow_fix k y hy)⟩
  by_contra hxnot
  have hsub3 : ({x, ξ, η} : Set (OnePoint ℝ)) ⊆ MulAction.fixedBy (OnePoint ℝ) (h ^ k) := by
    intro y hy; rcases hy with hy | hy | hy
    · exact hy ▸ hx
    · exact hy ▸ hpow_fix k ξ hξ
    · exact hy ▸ hpow_fix k η hη
  have hcard3 : (3 : ENat) ≤ (MulAction.fixedBy (OnePoint ℝ) (h ^ k)).encard := by
    have hnotmem : x ∉ ({ξ, η} : Set (OnePoint ℝ)) := fun hm ↦ by
      rcases hm with h1 | h2
      · exact hxnot (h1 ▸ hξ)
      · exact hxnot (h2 ▸ hη)
    have h3 : ({x, ξ, η} : Set (OnePoint ℝ)).encard = 3 := by
      rw [Set.encard_insert_of_notMem hnotmem, Set.encard_pair hne]; norm_num
    exact h3 ▸ Set.encard_le_encard hsub3
  rw [hhk.encard_fixedBy_eq_two] at hcard3; norm_num at hcard3

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjGenLinGroup

private lemma smul_zero_infty_of_commute_dilation {s : ℝ} (hs : s ≠ 0) {f' : PGL(2, ℝ)}
    (hf'comm : f' * ProjectiveSpecialLinearGroup.toPGL (SpecialLinearGroup.dilation s : PSL(2, ℝ)) =
      ProjectiveSpecialLinearGroup.toPGL (SpecialLinearGroup.dilation s : PSL(2, ℝ)) * f') :
    f' • ((0 : ℝ) : OnePoint ℝ) = (0 : ℝ) ∧ f' • (∞ : OnePoint ℝ) = ∞ := by
  obtain ⟨F, rfl⟩ := mk_surjective f'
  rw [ProjectiveSpecialLinearGroup.toPGL_mk, ← map_mul, ← map_mul, mk_eq_mk_iff] at hf'comm
  obtain ⟨u, hu⟩ := hf'comm
  have heq := congrArg (fun M : GL (Fin 2) ℝ ↦ (M : Matrix (Fin 2) (Fin 2) ℝ)) hu
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) heq
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) heq
  simp only [Units.val_mul, SpecialLinearGroup.coe_GL_coe_matrix, GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Fin.sum_univ_two, SpecialLinearGroup.coe_dilation, Matrix.scalar_apply,
    Matrix.diagonal_apply, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero,
    zero_mul, add_zero, zero_add, ↓reduceIte, zero_ne_one, one_ne_zero] at h00 h01 h10 h11
  have hexp_ne : Real.exp (s / 2) ≠ Real.exp (-(s / 2)) := fun h ↦
    hs (by linarith [Real.exp_injective h])
  have hexp_pos : 0 < Real.exp (s / 2) := Real.exp_pos _
  have hexp_neg_pos : 0 < Real.exp (-(s / 2)) := Real.exp_pos _
  have hu1 : (u : ℝ) = 1 := by
    by_cases hF00 : F 0 0 = 0
    · by_cases hF11 : F 1 1 = 0
      · have hdetF := F.det_ne_zero
        rw [Matrix.det_fin_two, hF00, hF11] at hdetF
        have hbc : F 0 1 * F 1 0 ≠ 0 := by simpa using hdetF
        have heq1 : Real.exp (-(s / 2)) * (u : ℝ) = Real.exp (s / 2) :=
          mul_left_cancel₀ (left_ne_zero_of_mul hbc) (by linear_combination h01)
        have heq2 : Real.exp (s / 2) * (u : ℝ) = Real.exp (-(s / 2)) :=
          mul_left_cancel₀ (right_ne_zero_of_mul hbc) (by linear_combination h10)
        have hprod : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hmul : (Real.exp (-(s / 2)) * (u : ℝ)) * (Real.exp (s / 2) * (u : ℝ)) =
            Real.exp (s / 2) * Real.exp (-(s / 2)) := by rw [heq1, heq2]
        have hu_eq : (u : ℝ) = 1 := by nlinarith
        rw [hu_eq, mul_one] at heq1
        exact absurd heq1.symm hexp_ne
      · have h'' := mul_left_cancel₀ hF11 (by linear_combination h11 :
          F 1 1 * (Real.exp (-(s / 2)) * (u : ℝ)) = F 1 1 * Real.exp (-(s / 2)))
        exact mul_left_cancel₀ hexp_neg_pos.ne' (by simpa using h'')
    · have h'' := mul_left_cancel₀ hF00 (by linear_combination h00 :
        F 0 0 * (Real.exp (s / 2) * (u : ℝ)) = F 0 0 * Real.exp (s / 2))
      exact mul_left_cancel₀ hexp_pos.ne' (by simpa using h'')
  have hF01 : F 0 1 = 0 := by
    rw [hu1, mul_one] at h01
    exact (mul_eq_zero.mp (by linear_combination h01 :
      F 0 1 * (Real.exp (-(s / 2)) - Real.exp (s / 2)) = 0)).resolve_right
      (sub_ne_zero.mpr hexp_ne.symm)
  have hF10 : F 1 0 = 0 := by
    rw [hu1, mul_one] at h10
    exact (mul_eq_zero.mp (by linear_combination h10 :
      F 1 0 * (Real.exp (s / 2) - Real.exp (-(s / 2))) = 0)).resolve_right
      (sub_ne_zero.mpr hexp_ne)
  have hF11 : F 1 1 ≠ 0 := by
    have hdetF := F.det_ne_zero
    rw [Matrix.det_fin_two, hF01, hF10] at hdetF
    exact (mul_ne_zero_iff.mp (by simpa using hdetF)).2
  rw [OnePoint.pglMk_smul, OnePoint.pglMk_smul]
  refine ⟨?_, OnePoint.smul_infty_eq_self_iff.mpr hF10⟩
  rw [OnePoint.smul_some_eq_ite]; simp [hF01, hF10, hF11]

/-- **Centralizer fixes boundary endpoints individually**: if `h : PSL(2, ℝ)` is hyperbolic and
`f : PGL(2, ℝ)` commutes with `toPGL h`, then `f` fixes every boundary fixed point of `h`
individually (in particular, `f` cannot exchange the two fixed points of `h`). -/
theorem smul_eq_self_of_commute_toPGL_of_isHyperbolic {h : PSL(2, ℝ)}
    (hh : ProjectiveSpecialLinearGroup.IsHyperbolic h) {f : PGL(2, ℝ)}
    (hcomm : f * ProjectiveSpecialLinearGroup.toPGL h =
      ProjectiveSpecialLinearGroup.toPGL h * f) :
    ∀ ξ ∈ MulAction.fixedBy (OnePoint ℝ) h, f • ξ = ξ := by
  obtain ⟨α, β, hne, hα, hβ⟩ := hh.exists_ne_fixedBy
  obtain ⟨G, hGdet, hG0, hGinf⟩ := OnePoint.exists_smul_zero_infty_eq hne
  let gSL : SL(2, ℝ) := ⟨G.val, hGdet⟩
  have hgSL_coe : (gSL : GL (Fin 2) ℝ) = G := Units.ext rfl
  let g : PSL(2, ℝ) := (gSL : PSL(2, ℝ))
  have hg0 : g • ((0 : ℝ) : OnePoint ℝ) = α := by
    change (gSL : GL (Fin 2) ℝ) • ((0 : ℝ) : OnePoint ℝ) = α; rw [hgSL_coe]; exact hG0
  have hginf : g • (∞ : OnePoint ℝ) = β := by
    change (gSL : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ) = β; rw [hgSL_coe]; exact hGinf
  set h' : PSL(2, ℝ) := g⁻¹ * h * g
  have hh' : ProjectiveSpecialLinearGroup.IsHyperbolic h' := by simpa [h'] using hh
  have hh'0 : h' • ((0 : ℝ) : OnePoint ℝ) = (0 : ℝ) := by
    simp only [h', mul_smul, hg0]; rw [hα, ← hg0, inv_smul_smul]
  have hh'inf : h' • (∞ : OnePoint ℝ) = ∞ := by
    simp only [h', mul_smul, hginf]; rw [hβ, ← hginf, inv_smul_smul]
  obtain ⟨s, hs, hh'dil⟩ :=
    ProjectiveSpecialLinearGroup.exists_dilation_ne_zero_of_isHyperbolic_of_fix_zero_infty
      hh' hh'0 hh'inf
  set f' : PGL(2, ℝ) :=
    ProjectiveSpecialLinearGroup.toPGL g⁻¹ * f * ProjectiveSpecialLinearGroup.toPGL g
  have hf'comm : f' *
        ProjectiveSpecialLinearGroup.toPGL (SpecialLinearGroup.dilation s : PSL(2, ℝ)) =
      ProjectiveSpecialLinearGroup.toPGL (SpecialLinearGroup.dilation s : PSL(2, ℝ)) * f' := by
    rw [← hh'dil]
    simp only [f', h', map_mul, map_inv]
    calc (ProjectiveSpecialLinearGroup.toPGL g)⁻¹ * f * ProjectiveSpecialLinearGroup.toPGL g *
          ((ProjectiveSpecialLinearGroup.toPGL g)⁻¹ * ProjectiveSpecialLinearGroup.toPGL h *
            ProjectiveSpecialLinearGroup.toPGL g)
        = (ProjectiveSpecialLinearGroup.toPGL g)⁻¹ * (f * ProjectiveSpecialLinearGroup.toPGL h) *
            ProjectiveSpecialLinearGroup.toPGL g := by group
      _ = (ProjectiveSpecialLinearGroup.toPGL g)⁻¹ * (ProjectiveSpecialLinearGroup.toPGL h * f) *
            ProjectiveSpecialLinearGroup.toPGL g := by rw [hcomm]
      _ = (ProjectiveSpecialLinearGroup.toPGL g)⁻¹ * ProjectiveSpecialLinearGroup.toPGL h *
            ProjectiveSpecialLinearGroup.toPGL g *
            ((ProjectiveSpecialLinearGroup.toPGL g)⁻¹ * f *
              ProjectiveSpecialLinearGroup.toPGL g) := by group
  have hf'0 := smul_zero_infty_of_commute_dilation hs hf'comm
  have hfα : f • α = α := by
    have h1 := hf'0.1
    simp only [f', mul_smul, ProjectiveSpecialLinearGroup.toPGL_smul, hg0] at h1
    simpa [← mul_smul, hg0] using congrArg (fun x : OnePoint ℝ ↦ g • x) h1
  have hfβ : f • β = β := by
    have h1 := hf'0.2
    simp only [f', mul_smul, ProjectiveSpecialLinearGroup.toPGL_smul, hginf] at h1
    simpa [← mul_smul, hginf] using congrArg (fun x : OnePoint ℝ ↦ g • x) h1
  intro ξ hξ
  by_contra hξ_ne
  have hξα : ξ ≠ α := fun h ↦ hξ_ne (h ▸ hfα)
  have hξβ : ξ ≠ β := fun h ↦ hξ_ne (h ▸ hfβ)
  have hsub : ({ξ, α, β} : Set (OnePoint ℝ)) ⊆ MulAction.fixedBy (OnePoint ℝ) h := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hcard3 : (3 : ENat) ≤ (MulAction.fixedBy (OnePoint ℝ) h).encard := by
    have h3 : ({ξ, α, β} : Set (OnePoint ℝ)).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by simp [hξα, hξβ]), Set.encard_pair hne]; norm_num
    exact h3 ▸ Set.encard_le_encard hsub
  rw [hh.encard_fixedBy_eq_two] at hcard3
  norm_num at hcard3

/-- **Four-Point Boundary Rigidity & Trivial Centralizer in `PGL(2, ℝ)`**: if a subgroup
`G ≤ PGL(2, ℝ)` contains `toPGL h₁` and `toPGL h₂` for two independent hyperbolic elements
`h₁, h₂ : PSL(2, ℝ)`, then every element of `PGL(2, ℝ)` commuting with `G` fixes `4 ≥ 3` distinct
points of `OnePoint ℝ` and is therefore trivial:
`Subgroup.centralizer (G : Set PGL(2, ℝ)) = ⊥`. -/
theorem centralizer_eq_bot_of_mem_areIndependentHyperbolic {G : Subgroup PGL(2, ℝ)}
    {h₁ h₂ : PSL(2, ℝ)} (hind : ProjectiveSpecialLinearGroup.AreIndependentHyperbolic h₁ h₂)
    (hm₁ : ProjectiveSpecialLinearGroup.toPGL h₁ ∈ G)
    (hm₂ : ProjectiveSpecialLinearGroup.toPGL h₂ ∈ G) :
    Subgroup.centralizer (G : Set PGL(2, ℝ)) = ⊥ := by
  refine Subgroup.eq_bot_iff_forall _ |>.mpr fun f hf ↦ ?_
  rw [Subgroup.mem_centralizer_iff] at hf
  have hfix₁ := smul_eq_self_of_commute_toPGL_of_isHyperbolic hind.1 (hf _ hm₁).symm
  have hfix₂ := smul_eq_self_of_commute_toPGL_of_isHyperbolic hind.2.1 (hf _ hm₂).symm
  let S : Set (OnePoint ℝ) :=
    MulAction.fixedBy (OnePoint ℝ) h₁ ∪ MulAction.fixedBy (OnePoint ℝ) h₂
  have hS : ∀ c ∈ S, f • c = c := by
    rintro c (hc | hc)
    · exact hfix₁ c hc
    · exact hfix₂ c hc
  have hcard : (3 : ENat) ≤ S.encard := by
    have h4 : S.encard = 4 := by
      rw [Set.encard_union_eq hind.2.2, hind.1.encard_fixedBy_eq_two,
        hind.2.1.encard_fixedBy_eq_two]
      norm_num
    rw [h4]; norm_num
  exact eq_one_of_forall_smul_eq hS hcard

end Matrix.ProjGenLinGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- **Non-vacuity of `AreIndependentHyperbolic`**: `dilation 1` (fixing `{0, ∞}`) and the
hyperbolic boost `!![cosh 1, sinh 1; sinh 1, cosh 1]` (fixing `{1, -1}`) form an explicit pair of
independent hyperbolic elements in `PSL(2, ℝ)`. -/
theorem exists_areIndependentHyperbolic :
    ∃ h₁ h₂ : PSL(2, ℝ), AreIndependentHyperbolic h₁ h₂ := by
  let h₁ : PSL(2, ℝ) := (SpecialLinearGroup.dilation 1 : PSL(2, ℝ))
  let B : SL(2, ℝ) := ⟨!![Real.cosh 1, Real.sinh 1; Real.sinh 1, Real.cosh 1], by
    rw [Matrix.det_fin_two_of]; simpa [sq] using Real.cosh_sq_sub_sinh_sq 1⟩
  let h₂ : PSL(2, ℝ) := (B : PSL(2, ℝ))
  have hh₁ : IsHyperbolic h₁ := by
    have h := ProjGenLinGroup.necIsometryType_dilation_one
    obtain ⟨s, hs, hseq⟩ := (ProjGenLinGroup.necIsometryType_eq_hyperbolicTranslation_iff _).mp h
    have heq : s = h₁ := toPGL_injective hseq
    rwa [← heq]
  have hh₂ : IsHyperbolic h₂ := by
    rw [isHyperbolic_mk_iff_two_lt_abs_trace]
    have htr : (B : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh 1 := by
      simp [B, Matrix.trace_fin_two]; ring
    rw [htr]
    have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
    have hsq := Real.cosh_sq_sub_sinh_sq 1
    have hpos : 0 < Real.cosh 1 := Real.cosh_pos 1
    have hgt : 2 < 2 * Real.cosh 1 := by nlinarith
    exact hgt.trans_le (le_abs_self _)
  have hfix₁_sub : MulAction.fixedBy (OnePoint ℝ) h₁ ⊆ {((0 : ℝ) : OnePoint ℝ), ∞} := by
    intro c hc
    cases c with
    | infty => exact Set.mem_insert_of_mem _ rfl
    | coe x =>
      left
      simp only [MulAction.mem_fixedBy, h₁, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite,
        SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.coe_dilation, of_apply,
        cons_val_zero, cons_val_one, cons_val_fin_one, zero_mul, zero_add, add_zero] at hc
      have hne0 : Real.exp (-(1 / 2 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      rw [ite_eq_right hne0, OnePoint.coe_eq_coe, div_eq_iff hne0] at hc
      have hexp_ne : Real.exp (1 / 2) ≠ Real.exp (-(1 / 2 : ℝ)) := fun h ↦ by
        have := Real.exp_injective h; norm_num at this
      have hx : x = 0 := (mul_eq_zero.mp (by linear_combination hc :
        x * (Real.exp (1 / 2) - Real.exp (-(1 / 2 : ℝ))) = 0)).resolve_right
        (sub_ne_zero.mpr hexp_ne)
      rw [hx]
  have hsinh_ne : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  have hdisj : Disjoint (MulAction.fixedBy (OnePoint ℝ) h₁)
      (MulAction.fixedBy (OnePoint ℝ) h₂) := by
    rw [Set.disjoint_left]
    intro c hc₁ hc₂
    rcases hfix₁_sub hc₁ with rfl | rfl
    · have hc2 : (B : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = (0 : ℝ) := hc₂
      have hzero := (mk_smul_zero_eq_coe_iff (A := B) (e := 0)).mp hc2
      exact hsinh_ne (by simpa [B] using hzero.2)
    · have h10 := (mk_smul_infty_eq_infty_iff B).mp hc₂
      exact hsinh_ne (by rw [← h10]; rfl)
  exact ⟨h₁, h₂, hh₁, hh₂, hdisj⟩

end Matrix.ProjectiveSpecialLinearGroup
