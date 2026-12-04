module

public import PaperLib.Geometry.Hyperbolic.NECIsometry
public import Mathlib.GroupTheory.Commensurable
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.ConjJ
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Reflection

/-!
# Orientation-Preserving Subgroups, Commensurators in `PGL(2, ℝ)`, and Reflection Geodesics

This module develops foundational theory for the orientation-preserving subgroup `PGL(2, ℝ)⁺`,
conjugation by the diagonal reflection matrix `diag(1, -1)`, commensurators of subgroups of
`PGL(2, ℝ)`, anti-holomorphic reflection on the upper half-plane `ℍ`, hyperbolic reflection
geodesics of trace-zero negative-determinant involutions, and rational and real-quadratic ideal
boundary endpoints on `OnePoint ℝ`.

All results are proved under standard Lean axioms.

## Main declarations

* `Matrix.ProjGenLinGroup.posDetSubgroup`, `Matrix.ProjGenLinGroup.pslEquivPosDetSubgroup`:
  the orientation-preserving index-`2` subgroup `PGL(2, ℝ)⁺ = orientationSign.ker` and its
  canonical group isomorphism with `PSL(2, ℝ)`.
* `Matrix.ProjGenLinGroup.conjDiagGL`, `Matrix.ProjGenLinGroup.conjDiagPGL`,
  `Matrix.ProjGenLinGroup.conjDiagSubgroup`: the diagonal reflection `diag(1, -1)` in
  `GL (Fin 2) ℝ` and `PGL(2, ℝ)` (equal projectively to `UpperHalfPlane.J`), and subgroup
  conjugation by `conjDiagPGL`.
* `UpperHalfPlane.negConj`, `UpperHalfPlane.negConjHomeomorph`: the anti-holomorphic reflection
  `z ↦ -star z` on `ℍ`, its homeomorphism structure, its equivariance with `PSL(2, ℝ)` and
  `PGL(2, ℝ)`, and its coordinate slice `(x + i y, -x + i y)`.
* `Matrix.ProjGenLinGroup.commensurator_conjDiagSubgroup`,
  `Matrix.ProjGenLinGroup.commensurable_of_le_of_finiteIndex`,
  `Matrix.ProjGenLinGroup.commensurator_eq_of_le_of_finiteIndex`,
  `Matrix.ProjGenLinGroup.conjDiagPGL_mul_mem_commensurator_iff`: commensurator invariance under
  conjugation by `diag(1, -1)` and passage to finite-index subgroups, together with the
  characterization of orientation-reversing commensurator elements.
* `Matrix.ProjGenLinGroup.IsTraceZeroNegDet`, `UpperHalfPlane.reflectionGeodesic`,
  `UpperHalfPlane.reflectionGeodesic_nonempty`: trace-zero negative-determinant involutions in
  `PGL(2, ℝ)` and their nonempty hyperbolic reflection geodesics in `ℍ`.
* `UpperHalfPlane.IsRationalEndpoint`, `UpperHalfPlane.IsRealQuadraticConjugatePair`: rational
  boundary points and real-quadratic conjugate pairs on `OnePoint ℝ`, with explicit positive and
  negative witnesses.
-/

public section

open Matrix OnePoint UpperHalfPlane
open scoped MatrixGroups Pointwise

/-! ### Part 1: Orientation-preserving subgroup `PGL(2, ℝ)⁺` and `diag(1, -1)` -/

namespace Matrix.ProjGenLinGroup

/-- The orientation-preserving subgroup `PGL(2, ℝ)⁺` of `PGL(2, ℝ)`, defined as the kernel of
`orientationSign`. -/
noncomputable def posDetSubgroup : Subgroup PGL(2, ℝ) :=
  orientationSign.ker

/-- Unfolding lemma for `posDetSubgroup`. -/
lemma posDetSubgroup_def : posDetSubgroup = orientationSign.ker := by rfl

@[simp, grind =]
theorem mem_posDetSubgroup_iff {g : PGL(2, ℝ)} :
    g ∈ posDetSubgroup ↔ orientationSign g = 1 := by
  rfl

/-- `posDetSubgroup` coincides with the image of `PSL(2, ℝ)` under `toPGL`. -/
theorem posDetSubgroup_eq_range_toPGL :
    posDetSubgroup = (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range :=
  ker_orientationSign

/-- Every element in the image of `PSL(2, ℝ)` under `toPGL` lies in `posDetSubgroup`. -/
theorem toPGL_mem_posDetSubgroup (g : PSL(2, ℝ)) :
    ProjectiveSpecialLinearGroup.toPGL g ∈ posDetSubgroup := by
  rw [mem_posDetSubgroup_iff]
  exact orientationSign_toPGL g

/-- The orientation-preserving subgroup `posDetSubgroup` has index `2` in `PGL(2, ℝ)`. -/
theorem index_posDetSubgroup : posDetSubgroup.index = 2 := by
  rw [posDetSubgroup_eq_range_toPGL]
  exact index_range_toPGL

private lemma codRestrict_toPGL_bijective :
    Function.Bijective
      ((ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).codRestrict
        posDetSubgroup toPGL_mem_posDetSubgroup) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact ProjectiveSpecialLinearGroup.toPGL_injective (congrArg Subtype.val hab)
  · rintro ⟨g, hg⟩
    rw [posDetSubgroup_eq_range_toPGL] at hg
    obtain ⟨s, rfl⟩ := hg
    exact ⟨s, Subtype.ext rfl⟩

/-- The canonical group isomorphism `PSL(2, ℝ) ≃* posDetSubgroup` induced by `toPGL`. -/
noncomputable def pslEquivPosDetSubgroup : PSL(2, ℝ) ≃* posDetSubgroup :=
  MulEquiv.ofBijective
    ((ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).codRestrict
      posDetSubgroup toPGL_mem_posDetSubgroup)
    codRestrict_toPGL_bijective

/-- Unfolding lemma for `pslEquivPosDetSubgroup`. -/
lemma pslEquivPosDetSubgroup_def (g : PSL(2, ℝ)) :
    pslEquivPosDetSubgroup g =
      ⟨ProjectiveSpecialLinearGroup.toPGL g, toPGL_mem_posDetSubgroup g⟩ := by
  rfl

@[simp, grind =]
theorem pslEquivPosDetSubgroup_apply_coe (g : PSL(2, ℝ)) :
    (pslEquivPosDetSubgroup g : PGL(2, ℝ)) = ProjectiveSpecialLinearGroup.toPGL g := by
  rfl

@[simp, grind =]
theorem toPGL_pslEquivPosDetSubgroup_symm (g : posDetSubgroup) :
    ProjectiveSpecialLinearGroup.toPGL (pslEquivPosDetSubgroup.symm g) = (g : PGL(2, ℝ)) := by
  have h := congrArg Subtype.val (pslEquivPosDetSubgroup.apply_symm_apply g)
  simpa only [pslEquivPosDetSubgroup_apply_coe] using h

@[simp, grind =]
theorem pslEquivPosDetSubgroup_symm_toPGL (g : PSL(2, ℝ)) :
    pslEquivPosDetSubgroup.symm ⟨ProjectiveSpecialLinearGroup.toPGL g,
      toPGL_mem_posDetSubgroup g⟩ = g := by
  apply ProjectiveSpecialLinearGroup.toPGL_injective
  simp

/-- The diagonal reflection matrix `diag(1, -1)` in `GL (Fin 2) ℝ`. -/
@[expose]
def conjDiagGL : GL (Fin 2) ℝ where
  val := !![1, 0; 0, -1]
  inv := !![1, 0; 0, -1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Unfolding lemma for `conjDiagGL`. -/
lemma conjDiagGL_def : (conjDiagGL : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] := by rfl

/-- Underlying matrix of `conjDiagGL`. -/
lemma val_conjDiagGL : (conjDiagGL : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] := by rfl

@[simp, grind =]
theorem conjDiagGL_apply_zero_zero : (conjDiagGL : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by rfl

@[simp, grind =]
theorem conjDiagGL_apply_zero_one : (conjDiagGL : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by rfl

@[simp, grind =]
theorem conjDiagGL_apply_one_zero : (conjDiagGL : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by rfl

@[simp, grind =]
theorem conjDiagGL_apply_one_one : (conjDiagGL : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -1 := by rfl

/-- `conjDiagGL` is the negative of `UpperHalfPlane.J`. -/
theorem conjDiagGL_eq_neg_J : conjDiagGL = -UpperHalfPlane.J := by
  ext i j
  simp only [val_conjDiagGL, Units.val_neg, UpperHalfPlane.val_J]
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem conjDiagGL_mul_self : conjDiagGL * conjDiagGL = 1 := by
  ext i j
  simp only [Units.val_mul, val_conjDiagGL, Units.val_one]
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem conjDiagGL_sq : conjDiagGL ^ 2 = 1 := by
  rw [sq, conjDiagGL_mul_self]

@[simp, grind =]
theorem conjDiagGL_inv : conjDiagGL⁻¹ = conjDiagGL :=
  inv_eq_of_mul_eq_one_right conjDiagGL_mul_self

@[simp, grind =]
theorem det_conjDiagGL : (conjDiagGL : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  simp [val_conjDiagGL, Matrix.det_fin_two]

@[simp, grind =]
theorem trace_conjDiagGL : (conjDiagGL : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
  simp [val_conjDiagGL, Matrix.trace_fin_two]

/-- The projective class of `diag(1, -1)` in `PGL(2, ℝ)`. -/
def conjDiagPGL : PGL(2, ℝ) :=
  mk conjDiagGL

/-- Unfolding lemma for `conjDiagPGL`. -/
lemma conjDiagPGL_def : conjDiagPGL = mk conjDiagGL := by rfl

/-- In `PGL(2, ℝ)`, `diag(1, -1)` equals `UpperHalfPlane.J = diag(-1, 1)` because they differ by
the scalar `-1`. -/
theorem conjDiagPGL_eq_mk_J : conjDiagPGL = mk UpperHalfPlane.J := by
  rw [conjDiagPGL_def, mk_eq_mk_iff]
  refine ⟨-1, ?_⟩
  ext i j
  simp only [Units.val_mul, val_conjDiagGL, UpperHalfPlane.val_J, GeneralLinearGroup.coe_scalar,
    scalar_apply, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem conjDiagPGL_mul_self : conjDiagPGL * conjDiagPGL = 1 := by
  rw [conjDiagPGL_def, ← map_mul, conjDiagGL_mul_self, map_one]

@[simp, grind =]
theorem conjDiagPGL_sq : conjDiagPGL ^ 2 = 1 := by
  rw [sq, conjDiagPGL_mul_self]

@[simp, grind =]
theorem conjDiagPGL_inv : conjDiagPGL⁻¹ = conjDiagPGL :=
  inv_eq_of_mul_eq_one_right conjDiagPGL_mul_self

@[simp, grind =]
theorem orientationSign_conjDiagPGL : orientationSign conjDiagPGL = -1 := by
  rw [conjDiagPGL_eq_mk_J]
  exact orientationSign_mk_J

/-- `conjDiagPGL` is orientation-reversing and therefore not in `posDetSubgroup`. -/
theorem conjDiagPGL_notMem_posDetSubgroup : conjDiagPGL ∉ posDetSubgroup := by
  rw [mem_posDetSubgroup_iff, orientationSign_conjDiagPGL]
  decide

/-- Conjugating `toPGL g` by `conjDiagPGL` agrees with `pslConjJ`. -/
theorem toPGL_pslConjJ (g : PSL(2, ℝ)) :
    ProjectiveSpecialLinearGroup.toPGL (TauCeti.UpperHalfPlane.pslConjJ g) =
      conjDiagPGL * ProjectiveSpecialLinearGroup.toPGL g * conjDiagPGL := by
  rw [conjDiagPGL_eq_mk_J]
  have hinv : (mk UpperHalfPlane.J)⁻¹ = mk UpperHalfPlane.J := by
    rw [← conjDiagPGL_eq_mk_J, conjDiagPGL_inv]
  conv_rhs => rhs; rw [← hinv]
  exact (mk_J_mul_toPGL_mul_mk_J_inv g).symm

/-- Conjugation of a subgroup `Γ ≤ PGL(2, ℝ)` by `conjDiagPGL`. -/
def conjDiagSubgroup (Γ : Subgroup PGL(2, ℝ)) : Subgroup PGL(2, ℝ) :=
  MulAut.conj conjDiagPGL • Γ

/-- Unfolding lemma for `conjDiagSubgroup`. -/
lemma conjDiagSubgroup_def (Γ : Subgroup PGL(2, ℝ)) :
    conjDiagSubgroup Γ = MulAut.conj conjDiagPGL • Γ := by rfl

@[simp, grind =]
theorem mem_conjDiagSubgroup_iff (Γ : Subgroup PGL(2, ℝ)) (g : PGL(2, ℝ)) :
    g ∈ conjDiagSubgroup Γ ↔ conjDiagPGL * g * conjDiagPGL ∈ Γ := by
  rw [conjDiagSubgroup_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change conjDiagPGL * (conjDiagPGL * x * conjDiagPGL⁻¹) * conjDiagPGL ∈ Γ
    rw [conjDiagPGL_inv, ← mul_assoc, ← mul_assoc, conjDiagPGL_mul_self, one_mul, mul_assoc,
      conjDiagPGL_mul_self, mul_one]
    exact hx
  · intro hg
    refine ⟨conjDiagPGL * g * conjDiagPGL, hg, ?_⟩
    change conjDiagPGL * (conjDiagPGL * g * conjDiagPGL) * conjDiagPGL⁻¹ = g
    rw [conjDiagPGL_inv, ← mul_assoc, ← mul_assoc, conjDiagPGL_mul_self, one_mul, mul_assoc,
      conjDiagPGL_mul_self, mul_one]

@[simp, grind =]
theorem conjDiagSubgroup_conjDiagSubgroup (Γ : Subgroup PGL(2, ℝ)) :
    conjDiagSubgroup (conjDiagSubgroup Γ) = Γ := by
  ext g
  simp only [mem_conjDiagSubgroup_iff]
  rw [← mul_assoc, ← mul_assoc, conjDiagPGL_mul_self, one_mul, mul_assoc,
    conjDiagPGL_mul_self, mul_one]

/-- Conjugation by `conjDiagPGL` preserves the condition `Γ ≤ posDetSubgroup`. -/
theorem conjDiagSubgroup_le_posDetSubgroup {Γ : Subgroup PGL(2, ℝ)}
    (hΓ : Γ ≤ posDetSubgroup) : conjDiagSubgroup Γ ≤ posDetSubgroup := by
  intro g hg
  have hmem : conjDiagPGL * g * conjDiagPGL ∈ posDetSubgroup :=
    hΓ ((mem_conjDiagSubgroup_iff Γ g).mp hg)
  rw [mem_posDetSubgroup_iff] at hmem ⊢
  rw [map_mul, map_mul, orientationSign_conjDiagPGL] at hmem
  rcases orientationSign_eq_one_or_neg_one g with h1 | hneg
  · exact h1
  · rw [hneg] at hmem
    exact absurd hmem (by decide)

@[simp, grind =]
theorem conjDiagSubgroup_posDetSubgroup :
    conjDiagSubgroup posDetSubgroup = posDetSubgroup := by
  apply le_antisymm (conjDiagSubgroup_le_posDetSubgroup le_rfl)
  intro g hg
  rw [mem_conjDiagSubgroup_iff, mem_posDetSubgroup_iff, map_mul, map_mul,
    orientationSign_conjDiagPGL, mem_posDetSubgroup_iff.mp hg]
  decide

end Matrix.ProjGenLinGroup

/-! ### Part 2: Anti-holomorphic reflection `z ↦ -star z` on `ℍ` -/

namespace UpperHalfPlane

/-- The anti-holomorphic reflection `z ↦ -star z` on the upper half-plane `ℍ`, given by the action
of `UpperHalfPlane.J`. -/
noncomputable def negConj (z : ℍ) : ℍ :=
  UpperHalfPlane.J • z

/-- Unfolding lemma for `negConj`. -/
lemma negConj_def (z : ℍ) : negConj z = UpperHalfPlane.J • z := by rfl

@[simp, grind =]
theorem negConj_coe (z : ℍ) : (negConj z : ℂ) = -star (z : ℂ) := by
  rw [negConj_def, UpperHalfPlane.coe_J_smul]
  rfl

@[simp, grind =]
theorem negConj_re (z : ℍ) : (negConj z).re = -z.re :=
  UpperHalfPlane.J_smul_re z

@[simp, grind =]
theorem negConj_im (z : ℍ) : (negConj z).im = z.im :=
  UpperHalfPlane.J_smul_im z

@[simp, grind =]
theorem negConj_negConj (z : ℍ) : negConj (negConj z) = z := by
  apply UpperHalfPlane.ext
  simp

/-- The fixed locus of `negConj` is the imaginary axis `{z : ℍ | z.re = 0}`. -/
theorem negConj_eq_self_iff (z : ℍ) : negConj z = z ↔ z.re = 0 := by
  simpa [negConj_def, TauCeti.UpperHalfPlane.imaginaryAxisReflection_apply] using
    TauCeti.UpperHalfPlane.imaginaryAxisReflection_apply_eq_self_iff z

/-- `negConj` coincides with the action of `conjDiagPGL` on `ℍ`. -/
theorem conjDiagPGL_smul (z : ℍ) :
    Matrix.ProjGenLinGroup.conjDiagPGL • z = negConj z := by
  rw [Matrix.ProjGenLinGroup.conjDiagPGL_eq_mk_J, UpperHalfPlane.pglMk_smul, negConj_def]

/-- `negConj` is continuous on `ℍ`. -/
theorem continuous_negConj : Continuous negConj := by
  have hfun : negConj = (TauCeti.UpperHalfPlane.imaginaryAxisReflection : ℍ → ℍ) := by
    funext z
    rw [negConj_def, TauCeti.UpperHalfPlane.imaginaryAxisReflection_apply]
  rw [hfun]
  exact TauCeti.UpperHalfPlane.imaginaryAxisReflection.continuous

/-- The anti-holomorphic reflection `z ↦ -star z` as a self-homeomorphism of `ℍ`. -/
noncomputable def negConjHomeomorph : ℍ ≃ₜ ℍ where
  toFun := negConj
  invFun := negConj
  left_inv := negConj_negConj
  right_inv := negConj_negConj
  continuous_toFun := continuous_negConj
  continuous_invFun := continuous_negConj

/-- Unfolding lemma for `negConjHomeomorph`. -/
lemma negConjHomeomorph_def :
    negConjHomeomorph =
      ⟨⟨negConj, negConj, negConj_negConj, negConj_negConj⟩,
        continuous_negConj, continuous_negConj⟩ := by rfl

@[simp, grind =]
theorem negConjHomeomorph_apply (z : ℍ) : negConjHomeomorph z = negConj z := by rfl

@[simp, grind =]
theorem negConjHomeomorph_symm : negConjHomeomorph.symm = negConjHomeomorph := by rfl

/-- Equivariance of `negConj` with the `PSL(2, ℝ)` action on `ℍ`. -/
theorem negConj_smul (g : PSL(2, ℝ)) (z : ℍ) :
    negConj (g • z) = (TauCeti.UpperHalfPlane.pslConjJ g) • negConj z := by
  simpa [negConj_def] using TauCeti.UpperHalfPlane.J_smul_smul g z

/-- Equivariance of `negConj` with the full `PGL(2, ℝ)` action on `ℍ`. -/
theorem negConj_pgl_smul (g : PGL(2, ℝ)) (z : ℍ) :
    negConj (g • z) =
      (Matrix.ProjGenLinGroup.conjDiagPGL * g * Matrix.ProjGenLinGroup.conjDiagPGL) •
        negConj z := by
  rw [← conjDiagPGL_smul, ← conjDiagPGL_smul, ← mul_smul, ← mul_smul, mul_assoc, mul_assoc,
    Matrix.ProjGenLinGroup.conjDiagPGL_mul_self, mul_one]

/-- Coordinate formula for `negConj z` in terms of `z.re` and `z.im`. -/
theorem coe_negConj_eq_neg_re_add_im_I (z : ℍ) :
    (negConj z : ℂ) = -(z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

/-- Base-change slice formula: `(z, negConj z) = (x + i y, -x + i y)` with `x = z.re`,
`y = z.im`. -/
theorem coe_pair_negConj (z : ℍ) :
    ((z : ℂ), (negConj z : ℂ)) =
      ((z.re : ℂ) + (z.im : ℂ) * Complex.I, -(z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
  refine Prod.ext ?_ (coe_negConj_eq_neg_re_add_im_I z)
  apply Complex.ext <;> simp

end UpperHalfPlane

/-! ### Part 3: Commensurators in `PGL(2, ℝ)` and `posDetSubgroup` -/

namespace Matrix.ProjGenLinGroup

/-- The commensurator of `conjDiagSubgroup Γ` is the `conjDiagPGL`-conjugate of the commensurator
of `Γ`. -/
theorem commensurator_conjDiagSubgroup (Γ : Subgroup PGL(2, ℝ)) :
    Subgroup.Commensurable.commensurator (conjDiagSubgroup Γ) =
      conjDiagSubgroup (Subgroup.Commensurable.commensurator Γ) := by
  ext x
  rw [Subgroup.Commensurable.commensurator_mem_iff, mem_conjDiagSubgroup_iff,
    Subgroup.Commensurable.commensurator_mem_iff, conjDiagSubgroup_def]
  have hconj :
      MulAut.conj x • (MulAut.conj conjDiagPGL • Γ) =
        MulAut.conj conjDiagPGL • (MulAut.conj (conjDiagPGL * x * conjDiagPGL) • Γ) := by
    rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul]
    congr 2
    rw [← mul_assoc, ← mul_assoc, conjDiagPGL_mul_self, one_mul]
  rw [hconj, Subgroup.Commensurable.smul_iff]

/-- A finite-index subgroup `Γ' ≤ Γ` is commensurable with `Γ`. -/
theorem commensurable_of_le_of_finiteIndex {Γ' Γ : Subgroup PGL(2, ℝ)}
    (hle : Γ' ≤ Γ) [hfin : (Γ'.subgroupOf Γ).FiniteIndex] :
    Γ'.Commensurable Γ := by
  refine ⟨⟨hfin.index_ne_zero⟩, ⟨?_⟩⟩
  rw [Subgroup.relIndex_eq_one.mpr hle]
  exact one_ne_zero

/-- Passing to a finite-index subgroup leaves the commensurator in `PGL(2, ℝ)` unchanged. -/
theorem commensurator_eq_of_le_of_finiteIndex {Γ' Γ : Subgroup PGL(2, ℝ)}
    (hle : Γ' ≤ Γ) [hfin : (Γ'.subgroupOf Γ).FiniteIndex] :
    Subgroup.Commensurable.commensurator Γ' = Subgroup.Commensurable.commensurator Γ :=
  Subgroup.Commensurable.eq (commensurable_of_le_of_finiteIndex hle)

/-- `conjDiagPGL * h` lies in the commensurator of `Γ` iff `MulAut.conj h • Γ` is commensurable
with `conjDiagSubgroup Γ`. -/
theorem conjDiagPGL_mul_mem_commensurator_iff (Γ : Subgroup PGL(2, ℝ)) (h : PGL(2, ℝ)) :
    conjDiagPGL * h ∈ Subgroup.Commensurable.commensurator Γ ↔
      Subgroup.Commensurable (MulAut.conj h • Γ) (conjDiagSubgroup Γ) := by
  rw [Subgroup.Commensurable.commensurator_mem_iff, map_mul, mul_smul, conjDiagSubgroup_def]
  have hinv : (MulAut.conj conjDiagPGL)⁻¹ = MulAut.conj conjDiagPGL := by
    rw [← map_inv, conjDiagPGL_inv]
  conv_lhs => rw [← hinv]
  exact Subgroup.Commensurable.inv_smul_iff

/-- If `h ∈ posDetSubgroup` conjugates `Γ` to a subgroup commensurable with `conjDiagSubgroup Γ`,
then `conjDiagPGL * h` is an orientation-reversing element of the commensurator of `Γ`. -/
theorem conjDiagPGL_mul_mem_commensurator_and_orientationSign {Γ : Subgroup PGL(2, ℝ)}
    {h : PGL(2, ℝ)} (hh : h ∈ posDetSubgroup)
    (hcomm : Subgroup.Commensurable (MulAut.conj h • Γ) (conjDiagSubgroup Γ)) :
    conjDiagPGL * h ∈ Subgroup.Commensurable.commensurator Γ ∧
      orientationSign (conjDiagPGL * h) = -1 := by
  refine ⟨(conjDiagPGL_mul_mem_commensurator_iff Γ h).mpr hcomm, ?_⟩
  rw [map_mul, orientationSign_conjDiagPGL, mem_posDetSubgroup_iff.mp hh, mul_one]

end Matrix.ProjGenLinGroup

/-! ### Part 4: Trace-zero negative-determinant involutions and reflection geodesics -/

namespace Matrix.ProjGenLinGroup

/-- An element `g : PGL(2, ℝ)` is a trace-zero negative-determinant involution if it admits a
matrix representative `A : GL (Fin 2) ℝ` with `trace A = 0` and `det A < 0`. -/
def IsTraceZeroNegDet (g : PGL(2, ℝ)) : Prop :=
  ∃ A : GL (Fin 2) ℝ, mk A = g ∧
    (A : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0

/-- Unfolding lemma for `IsTraceZeroNegDet`. -/
lemma isTraceZeroNegDet_def (g : PGL(2, ℝ)) :
    IsTraceZeroNegDet g ↔
      ∃ A : GL (Fin 2) ℝ, mk A = g ∧
        (A : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0 :=
  Iff.rfl

/-- Characterization of `IsTraceZeroNegDet` on a projective class `mk A`. -/
@[simp, grind =]
theorem isTraceZeroNegDet_mk_iff (A : GL (Fin 2) ℝ) :
    IsTraceZeroNegDet (mk A) ↔
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0 := by
  constructor
  · rintro ⟨B, hB, htr, hdet⟩
    obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp hB
    have hmat : (A : Matrix (Fin 2) (Fin 2) ℝ) = (u : ℝ) • (B : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hval := congrArg Units.val hu
      ext i j
      simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply] at hval
      simpa [mul_comm] using (congrFun (congrFun hval i) j).symm
    refine ⟨?_, ?_⟩
    · rw [hmat, trace_smul, htr, smul_zero]
    · rw [hmat, det_smul, Fintype.card_fin]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero u.ne_zero) hdet
  · rintro ⟨htr, hdet⟩
    exact ⟨A, rfl, htr, hdet⟩

/-- Every trace-zero negative-determinant element of `PGL(2, ℝ)` is an involution. -/
theorem IsTraceZeroNegDet.mul_self {g : PGL(2, ℝ)} (hg : IsTraceZeroNegDet g) : g * g = 1 := by
  obtain ⟨A, rfl, htr, hdet⟩ := hg
  have hsq : mk A ^ 2 = 1 := (mk_sq_eq_one_iff_trace_eq_zero_of_det_neg hdet).mpr htr
  simpa [sq] using hsq

/-- Every trace-zero negative-determinant element of `PGL(2, ℝ)` equals its own inverse. -/
theorem IsTraceZeroNegDet.inv_eq_self {g : PGL(2, ℝ)} (hg : IsTraceZeroNegDet g) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right hg.mul_self

/-- Every trace-zero negative-determinant element of `PGL(2, ℝ)` is orientation-reversing. -/
theorem IsTraceZeroNegDet.orientationSign_eq_neg_one {g : PGL(2, ℝ)}
    (hg : IsTraceZeroNegDet g) : orientationSign g = -1 := by
  obtain ⟨A, rfl, _, hdet⟩ := hg
  exact orientationSign_mk_of_det_neg hdet

/-- Left multiplication by `conjDiagPGL` sends every trace-zero negative-determinant element into
`posDetSubgroup`. -/
theorem IsTraceZeroNegDet.conjDiagPGL_mul_mem_posDetSubgroup {g : PGL(2, ℝ)}
    (hg : IsTraceZeroNegDet g) : conjDiagPGL * g ∈ posDetSubgroup := by
  rw [mem_posDetSubgroup_iff, map_mul, orientationSign_conjDiagPGL, hg.orientationSign_eq_neg_one]
  decide

/-- `IsTraceZeroNegDet` coincides with being a mirror reflection in the NEC classification. -/
theorem isTraceZeroNegDet_iff_necIsometryType_eq_mirrorReflection (g : PGL(2, ℝ)) :
    IsTraceZeroNegDet g ↔ necIsometryType g = .mirrorReflection := by
  rw [necIsometryType_eq_mirrorReflection_iff]
  induction g using induction_on with | mk A =>
  rw [isTraceZeroNegDet_mk_iff, orientationSign_mk_eq_neg_one_iff]
  constructor
  · rintro ⟨htr, hdet⟩
    exact ⟨hdet, (mk_sq_eq_one_iff_trace_eq_zero_of_det_neg hdet).mpr htr⟩
  · rintro ⟨hdet, hsq⟩
    exact ⟨(mk_sq_eq_one_iff_trace_eq_zero_of_det_neg hdet).mp hsq, hdet⟩

/-- `IsTraceZeroNegDet` is invariant under conjugation in `PGL(2, ℝ)`. -/
theorem IsTraceZeroNegDet.conj {g : PGL(2, ℝ)} (hg : IsTraceZeroNegDet g) (k : PGL(2, ℝ)) :
    IsTraceZeroNegDet (k * g * k⁻¹) := by
  rw [isTraceZeroNegDet_iff_necIsometryType_eq_mirrorReflection, necIsometryType_conj]
  exact (isTraceZeroNegDet_iff_necIsometryType_eq_mirrorReflection g).mp hg

/-- Positive witness: `conjDiagPGL` is a trace-zero negative-determinant involution. -/
theorem isTraceZeroNegDet_conjDiagPGL : IsTraceZeroNegDet conjDiagPGL := by
  rw [conjDiagPGL_def, isTraceZeroNegDet_mk_iff]
  exact ⟨trace_conjDiagGL, by rw [det_conjDiagGL]; norm_num⟩

/-- Negative witness: the identity `1 : PGL(2, ℝ)` is not a trace-zero negative-determinant
involution. -/
theorem not_isTraceZeroNegDet_one : ¬ IsTraceZeroNegDet (1 : PGL(2, ℝ)) := by
  intro h
  have hsign := h.orientationSign_eq_neg_one
  rw [map_one] at hsign
  exact absurd hsign (by decide)

end Matrix.ProjGenLinGroup

namespace UpperHalfPlane

/-- The hyperbolic reflection geodesic associated to a matrix `A : GL (Fin 2) ℝ`, defined as the
locus of `z : ℍ` satisfying `(A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) = star z`. -/
def reflectionGeodesic (A : GL (Fin 2) ℝ) : Set ℍ :=
  {z : ℍ | (A 0 0 * (z : ℂ) + A 0 1) / (A 1 0 * (z : ℂ) + A 1 1) = star (z : ℂ)}

/-- Unfolding lemma for `reflectionGeodesic`. -/
lemma reflectionGeodesic_def (A : GL (Fin 2) ℝ) :
    reflectionGeodesic A =
      {z : ℍ | (A 0 0 * (z : ℂ) + A 0 1) / (A 1 0 * (z : ℂ) + A 1 1) = star (z : ℂ)} := by rfl

@[simp, grind =]
theorem mem_reflectionGeodesic_iff (A : GL (Fin 2) ℝ) (z : ℍ) :
    z ∈ reflectionGeodesic A ↔
      (A 0 0 * (z : ℂ) + A 0 1) / (A 1 0 * (z : ℂ) + A 1 1) = star (z : ℂ) := by rfl

private lemma σ_eq_conjCAE_of_det_neg {A : GL (Fin 2) ℝ}
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0) :
    UpperHalfPlane.σ A = Complex.conjCAE := by
  have hnot : ¬ (0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det) := not_lt_of_gt hdet
  simp [UpperHalfPlane.σ, hnot]

/-- When `det A < 0`, `reflectionGeodesic A` is precisely the fixed-point locus of the
`GL (Fin 2) ℝ` Möbius action of `A` on `ℍ`. -/
theorem reflectionGeodesic_eq_fixed_set {A : GL (Fin 2) ℝ}
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0) :
    reflectionGeodesic A = {z : ℍ | A • z = z} := by
  ext z
  rw [mem_reflectionGeodesic_iff, Set.mem_ofPred_eq, ← UpperHalfPlane.coe_inj,
    UpperHalfPlane.coe_smul, σ_eq_conjCAE_of_det_neg hdet]
  change (UpperHalfPlane.num A z / UpperHalfPlane.denom A z = star (z : ℂ)) ↔
    star (UpperHalfPlane.num A z / UpperHalfPlane.denom A z) = (z : ℂ)
  constructor
  · intro h
    rw [h, star_star]
  · intro h
    have h' := congrArg star h
    simpa only [star_star] using h'

/-- Characterization of `reflectionGeodesic A` via the orientation-preserving element
`h : PSL(2, ℝ)` with `toPGL h = conjDiagPGL * mk A`: `z ∈ reflectionGeodesic A ↔ h • z = negConj z`.
-/
theorem mem_reflectionGeodesic_iff_smul_eq_negConj {A : GL (Fin 2) ℝ}
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0) {h : PSL(2, ℝ)}
    (hh : Matrix.ProjectiveSpecialLinearGroup.toPGL h =
      Matrix.ProjGenLinGroup.conjDiagPGL * Matrix.ProjGenLinGroup.mk A) (z : ℍ) :
    z ∈ reflectionGeodesic A ↔ h • z = negConj z := by
  rw [reflectionGeodesic_eq_fixed_set hdet, Set.mem_ofPred_eq, ← UpperHalfPlane.toPGL_smul, hh,
    mul_smul, UpperHalfPlane.pglMk_smul, conjDiagPGL_smul]
  constructor
  · intro hz
    rw [hz]
  · intro hz
    have hinv := congrArg negConj hz
    simpa only [negConj_negConj] using hinv

/-- Real quadratic-circle / vertical-line equation for `reflectionGeodesic A` when `trace A = 0`.
-/
theorem mem_reflectionGeodesic_iff_normSq_eq {A : GL (Fin 2) ℝ}
    (htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = 0) (z : ℍ) :
    z ∈ reflectionGeodesic A ↔
      A 1 0 * Complex.normSq (z : ℂ) - 2 * A 0 0 * z.re - A 0 1 = 0 := by
  have hd : A 1 1 = -A 0 0 := by
    rw [Matrix.trace_fin_two] at htr
    linarith
  have hden : (A 1 0 * (z : ℂ) + A 1 1) ≠ 0 := UpperHalfPlane.denom_ne_zero A z
  rw [mem_reflectionGeodesic_iff, div_eq_iff hden, ← sub_eq_zero]
  have halg :
      (A 0 0 * (z : ℂ) + A 0 1) - star (z : ℂ) * (A 1 0 * (z : ℂ) + A 1 1) =
        (-(A 1 0 * Complex.normSq (z : ℂ) - 2 * A 0 0 * z.re - A 0 1) : ℝ) := by
    rw [hd]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply, Complex.add_im, Complex.mul_im, add_zero]
      change A 0 0 * z.re + A 0 1 - (z.re * (A 1 0 * z.re + -A 0 0) - -z.im * (A 1 0 * z.im)) =
        -(A 1 0 * (z.re * z.re + z.im * z.im) - 2 * A 0 0 * z.re - A 0 1)
      ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.add_re, Complex.mul_re, sub_zero]
      ring
  rw [halg, Complex.ofReal_eq_zero, neg_eq_zero]

/-- Every trace-zero negative-determinant matrix `A : GL (Fin 2) ℝ` has a nonempty reflection
geodesic in `ℍ`. -/
theorem reflectionGeodesic_nonempty {A : GL (Fin 2) ℝ}
    (htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = 0)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0) :
    (reflectionGeodesic A).Nonempty := by
  have hd : A 1 1 = -A 0 0 := by
    rw [Matrix.trace_fin_two] at htr
    linarith
  have hdisc : 0 < A 0 0 ^ 2 + A 0 1 * A 1 0 := by
    rw [Matrix.det_fin_two, hd] at hdet
    nlinarith
  by_cases hc : A 1 0 = 0
  · have ha : A 0 0 ≠ 0 := by
      intro h0
      rw [h0, hc] at hdisc
      norm_num at hdisc
    refine ⟨⟨⟨-A 0 1 / (2 * A 0 0), 1⟩, by norm_num⟩, ?_⟩
    rw [mem_reflectionGeodesic_iff_normSq_eq htr]
    have hre : (⟨⟨-A 0 1 / (2 * A 0 0), 1⟩, by norm_num⟩ : ℍ).re = -A 0 1 / (2 * A 0 0) := rfl
    rw [hc, zero_mul, hre]
    field_simp [ha]
    ring
  · have hypos : 0 < Real.sqrt (A 0 0 ^ 2 + A 0 1 * A 1 0) / |A 1 0| :=
      div_pos (Real.sqrt_pos.mpr hdisc) (abs_pos.mpr hc)
    let z : ℍ := ⟨⟨A 0 0 / A 1 0, Real.sqrt (A 0 0 ^ 2 + A 0 1 * A 1 0) / |A 1 0|⟩, hypos⟩
    refine ⟨z, ?_⟩
    rw [mem_reflectionGeodesic_iff_normSq_eq htr]
    have hzre : z.re = A 0 0 / A 1 0 := rfl
    have hzim : z.im = Real.sqrt (A 0 0 ^ 2 + A 0 1 * A 1 0) / |A 1 0| := rfl
    have hnorm : Complex.normSq (z : ℂ) =
        (A 0 0 / A 1 0) ^ 2 + (A 0 0 ^ 2 + A 0 1 * A 1 0) / A 1 0 ^ 2 := by
      rw [Complex.normSq_apply]
      change z.re * z.re + z.im * z.im = _
      rw [hzre, hzim, ← sq, ← sq]
      congr 1
      rw [div_pow, Real.sq_sqrt hdisc.le, sq_abs]
    rw [hnorm, hzre]
    field_simp [hc]
    ring

/-- The reflection geodesic of `conjDiagGL` is the imaginary axis `{z : ℍ | z.re = 0}`. -/
theorem reflectionGeodesic_conjDiagGL :
    reflectionGeodesic Matrix.ProjGenLinGroup.conjDiagGL = {z : ℍ | z.re = 0} := by
  ext z
  rw [mem_reflectionGeodesic_iff_normSq_eq Matrix.ProjGenLinGroup.trace_conjDiagGL]
  simp

/-- Positive witness: `UpperHalfPlane.I` lies on `reflectionGeodesic conjDiagGL`. -/
theorem I_mem_reflectionGeodesic_conjDiagGL :
    UpperHalfPlane.I ∈ reflectionGeodesic Matrix.ProjGenLinGroup.conjDiagGL := by
  rw [reflectionGeodesic_conjDiagGL]
  simp

/-- Equivariance of `reflectionGeodesic` under conjugation in `GL (Fin 2) ℝ`. -/
theorem smul_mem_reflectionGeodesic_conj_iff {A : GL (Fin 2) ℝ}
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0) (g : GL (Fin 2) ℝ) (z : ℍ) :
    g • z ∈ reflectionGeodesic (g * A * g⁻¹) ↔ z ∈ reflectionGeodesic A := by
  have hdet' : ((g * A * g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det < 0 := by
    simp only [Units.val_mul, det_mul]
    have hinv : (g⁻¹ : GL (Fin 2) ℝ).val.det * g.val.det = 1 := by
      rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    calc g.val.det * A.val.det * (g⁻¹ : GL (Fin 2) ℝ).val.det
        = A.val.det * ((g⁻¹ : GL (Fin 2) ℝ).val.det * g.val.det) := by ring
      _ = A.val.det := by rw [hinv, mul_one]
      _ < 0 := hdet
  rw [reflectionGeodesic_eq_fixed_set hdet', reflectionGeodesic_eq_fixed_set hdet,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq, mul_smul, mul_smul, inv_smul_smul]
  exact ⟨fun h ↦ by simpa using congrArg (g⁻¹ • ·) h, fun h ↦ congrArg (g • ·) h⟩

/-! ### Part 5: Rational and real-quadratic ideal boundary endpoints on `OnePoint ℝ` -/

/-- An ideal boundary point `ξ : OnePoint ℝ` is rational if it is `∞` or the image of a rational
number `q : ℚ`. -/
def IsRationalEndpoint (ξ : OnePoint ℝ) : Prop :=
  ξ = ∞ ∨ ∃ q : ℚ, ξ = ((q : ℝ) : OnePoint ℝ)

/-- Unfolding lemma for `IsRationalEndpoint`. -/
lemma isRationalEndpoint_def (ξ : OnePoint ℝ) :
    IsRationalEndpoint ξ ↔ ξ = ∞ ∨ ∃ q : ℚ, ξ = ((q : ℝ) : OnePoint ℝ) := Iff.rfl

@[simp]
theorem isRationalEndpoint_infty : IsRationalEndpoint (∞ : OnePoint ℝ) :=
  Or.inl rfl

@[simp]
theorem isRationalEndpoint_rat (q : ℚ) : IsRationalEndpoint ((q : ℝ) : OnePoint ℝ) :=
  Or.inr ⟨q, rfl⟩

/-- A finite real boundary point `(x : OnePoint ℝ)` is rational iff `x` is the cast of a rational
number. -/
theorem isRationalEndpoint_coe_iff (x : ℝ) :
    IsRationalEndpoint (x : OnePoint ℝ) ↔ ∃ q : ℚ, (q : ℝ) = x := by
  rw [isRationalEndpoint_def]
  constructor
  · rintro (h | ⟨q, hq⟩)
    · exact absurd h (OnePoint.coe_ne_infty x)
    · exact ⟨q, (OnePoint.coe_eq_coe.mp hq).symm⟩
  · rintro ⟨q, rfl⟩
    exact Or.inr ⟨q, rfl⟩

/-- Positive witness: `0` is a rational boundary endpoint. -/
theorem isRationalEndpoint_zero : IsRationalEndpoint ((0 : ℝ) : OnePoint ℝ) := by
  simpa using isRationalEndpoint_rat 0

/-- Negative witness: `√2` is not a rational boundary endpoint. -/
theorem not_isRationalEndpoint_sqrt_two :
    ¬ IsRationalEndpoint ((Real.sqrt 2 : ℝ) : OnePoint ℝ) := by
  rw [isRationalEndpoint_coe_iff]
  rintro ⟨q, hq⟩
  exact irrational_sqrt_two ⟨q, hq⟩

/-- Reflection by `UpperHalfPlane.J` preserves rational boundary endpoints. -/
theorem isRationalEndpoint_J_smul_iff (ξ : OnePoint ℝ) :
    IsRationalEndpoint (UpperHalfPlane.J • ξ) ↔ IsRationalEndpoint ξ := by
  induction ξ with
  | infty =>
    simp [TauCeti.UpperHalfPlane.J_smul_infty]
  | coe x =>
    rw [TauCeti.UpperHalfPlane.J_smul_coe, isRationalEndpoint_coe_iff, isRationalEndpoint_coe_iff]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      push_cast
      linarith
    · rintro ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      push_cast
      linarith

/-- Two ideal boundary points `ξ, η : OnePoint ℝ` form a real-quadratic conjugate pair if they are
distinct real roots of a `ℚ`-irreducible quadratic polynomial `a X² + b X + c` with integer
coefficients, `a ≠ 0`, and non-square strictly positive discriminant `b² - 4 a c > 0`. -/
def IsRealQuadraticConjugatePair (ξ η : OnePoint ℝ) : Prop :=
  ∃ (a b c : ℤ) (x y : ℝ), a ≠ 0 ∧ 0 < (b : ℝ) ^ 2 - 4 * a * c ∧
    ¬ IsSquare (b ^ 2 - 4 * a * c) ∧
    ξ = (x : OnePoint ℝ) ∧ η = (y : OnePoint ℝ) ∧ x ≠ y ∧
    (a : ℝ) * x ^ 2 + b * x + c = 0 ∧ (a : ℝ) * y ^ 2 + b * y + c = 0

/-- Unfolding lemma for `IsRealQuadraticConjugatePair`. -/
lemma isRealQuadraticConjugatePair_def (ξ η : OnePoint ℝ) :
    IsRealQuadraticConjugatePair ξ η ↔
      ∃ (a b c : ℤ) (x y : ℝ), a ≠ 0 ∧ 0 < (b : ℝ) ^ 2 - 4 * a * c ∧
        ¬ IsSquare (b ^ 2 - 4 * a * c) ∧
        ξ = (x : OnePoint ℝ) ∧ η = (y : OnePoint ℝ) ∧ x ≠ y ∧
        (a : ℝ) * x ^ 2 + b * x + c = 0 ∧ (a : ℝ) * y ^ 2 + b * y + c = 0 :=
  Iff.rfl

/-- `IsRealQuadraticConjugatePair` is symmetric. -/
theorem IsRealQuadraticConjugatePair.symm {ξ η : OnePoint ℝ}
    (h : IsRealQuadraticConjugatePair ξ η) : IsRealQuadraticConjugatePair η ξ := by
  obtain ⟨a, b, c, x, y, ha, hdisc, hnsq, hξ, hη, hxy, hx, hy⟩ := h
  exact ⟨a, b, c, y, x, ha, hdisc, hnsq, hη, hξ, hxy.symm, hy, hx⟩

/-- The two endpoints of a real-quadratic conjugate pair are distinct. -/
theorem IsRealQuadraticConjugatePair.ne {ξ η : OnePoint ℝ}
    (h : IsRealQuadraticConjugatePair ξ η) : ξ ≠ η := by
  obtain ⟨_, _, _, x, y, _, _, _, rfl, rfl, hxy, _, _⟩ := h
  exact fun heq ↦ hxy (OnePoint.coe_eq_coe.mp heq)

/-- Neither endpoint of a real-quadratic conjugate pair is `∞`. -/
theorem IsRealQuadraticConjugatePair.ne_infty_left {ξ η : OnePoint ℝ}
    (h : IsRealQuadraticConjugatePair ξ η) : ξ ≠ ∞ := by
  obtain ⟨_, _, _, x, _, _, _, _, rfl, _, _, _, _⟩ := h
  exact OnePoint.coe_ne_infty x

/-- Neither endpoint of a real-quadratic conjugate pair is rational. -/
theorem IsRealQuadraticConjugatePair.not_isRationalEndpoint_left {ξ η : OnePoint ℝ}
    (h : IsRealQuadraticConjugatePair ξ η) : ¬ IsRationalEndpoint ξ := by
  obtain ⟨a, b, c, x, _, _, _, hnsq, rfl, _, _, hx, _⟩ := h
  rintro (hinf | ⟨q, hq⟩)
  · exact OnePoint.coe_ne_infty x hinf
  · have hxq : x = (q : ℝ) := OnePoint.coe_eq_coe.mp hq
    subst hxq
    let r : ℚ := 2 * (a : ℚ) * q + (b : ℚ)
    have hr_sq : r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℚ) := by
      have hreal : ((r ^ 2 : ℚ) : ℝ) = (((b ^ 2 - 4 * a * c : ℤ) : ℚ) : ℝ) := by
        dsimp only [r]
        push_cast
        linear_combination 4 * (a : ℝ) * hx
      exact Rat.cast_injective hreal
    have hnum_den : r.num ^ 2 = (b ^ 2 - 4 * a * c) * (r.den : ℤ) ^ 2 := by
      have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hq' : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℚ) := by
        rwa [Rat.num_div_den]
      have hq'' : (r.num : ℚ) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℚ) * (r.den : ℚ) ^ 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hq'
        exact hq'
      exact_mod_cast hq''
    have hdvd_nat : r.den ∣ r.num.natAbs ^ 2 := by
      have hzdvd : (r.den : ℤ) ∣ r.num ^ 2 :=
        ⟨(b ^ 2 - 4 * a * c) * (r.den : ℤ), by rw [hnum_den]; ring⟩
      simpa [Int.natAbs_pow] using Int.natCast_dvd.mp hzdvd
    have hden_one : r.den = 1 :=
      Nat.eq_one_of_dvd_one ((r.reduced.symm.pow_right 2).dvd_of_dvd_mul_left
        (by simpa using hdvd_nat))
    have hsq : b ^ 2 - 4 * a * c = r.num * r.num := by
      rw [hden_one] at hnum_den
      norm_num at hnum_den
      linarith [sq r.num]
    exact hnsq ⟨r.num, hsq⟩

/-- Reflection by `UpperHalfPlane.J` preserves real-quadratic conjugate pairs. -/
theorem IsRealQuadraticConjugatePair.J_smul {ξ η : OnePoint ℝ}
    (h : IsRealQuadraticConjugatePair ξ η) :
    IsRealQuadraticConjugatePair (UpperHalfPlane.J • ξ) (UpperHalfPlane.J • η) := by
  obtain ⟨a, b, c, x, y, ha, hdisc, hnsq, rfl, rfl, hxy, hx, hy⟩ := h
  refine ⟨a, -b, c, -x, -y, ha, ?_, by simpa using hnsq, TauCeti.UpperHalfPlane.J_smul_coe x,
    TauCeti.UpperHalfPlane.J_smul_coe y, neg_inj.not.mpr hxy, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · push_cast
    linarith

/-- Positive witness: `√2` and `-√2` form a real-quadratic conjugate pair (roots of `X² - 2`). -/
theorem isRealQuadraticConjugatePair_sqrt_two :
    IsRealQuadraticConjugatePair ((Real.sqrt 2 : ℝ) : OnePoint ℝ)
      ((-Real.sqrt 2 : ℝ) : OnePoint ℝ) := by
  refine ⟨1, 0, -2, Real.sqrt 2, -Real.sqrt 2, one_ne_zero, by norm_num, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hcase : k ≤ -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    rcases hcase with h | rfl | rfl | rfl | rfl | rfl | h <;> nlinarith
  · have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · push_cast
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · push_cast
    rw [neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- Negative witness: distinct rational endpoints `(0, 1)` do not form a real-quadratic conjugate
pair. -/
theorem not_isRealQuadraticConjugatePair_zero_one :
    ¬ IsRealQuadraticConjugatePair ((0 : ℝ) : OnePoint ℝ) ((1 : ℝ) : OnePoint ℝ) :=
  fun h ↦ h.not_isRationalEndpoint_left isRationalEndpoint_zero

/-- Negative witness: no endpoint forms a real-quadratic conjugate pair with itself. -/
theorem not_isRealQuadraticConjugatePair_self (ξ : OnePoint ℝ) :
    ¬ IsRealQuadraticConjugatePair ξ ξ :=
  fun h ↦ h.ne rfl

/-- Negative witness: `∞` cannot be the first endpoint of a real-quadratic conjugate pair. -/
theorem not_isRealQuadraticConjugatePair_infty_left (η : OnePoint ℝ) :
    ¬ IsRealQuadraticConjugatePair ∞ η :=
  fun h ↦ h.ne_infty_left rfl

end UpperHalfPlane
