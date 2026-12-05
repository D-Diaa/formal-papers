module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.LinearCombination

/-!
# Coxeter–Moser Presentation of $\mathrm{GL}_2(\mathbb{Z})$, Vector Orbits, and Goeritz Blocks

Under standard Lean axioms, this module establishes: (1) the Coxeter–Moser presentation
`PaperLib.PresentedGroup.GL2Presented` of $\mathrm{GL}_2(\mathbb{Z})$ on involutive generators
`gl2R1`, `gl2R2`, `gl2R3` modulo `gl2Relators` and its canonical isomorphism
`PaperLib.Matrix.GeneralLinearGroup.gl2PresentedEquivGL2` onto `GL (Fin 2) ℤ`;
(2) the $\gcd$-classification `PaperLib.Matrix.GeneralLinearGroup.exists_gl2_mulVec_eq_iff` of
$\mathrm{GL}_2(\mathbb{Z})$- and $\mathrm{SL}_2(\mathbb{Z})$-orbits on $\mathbb{Z}^2$; and
(3) the $4 \times 4$ Goeritz block embedding `PaperLib.Matrix.GeneralLinearGroup.goeritzBlockHom`,
its `splitProductVec` and `symplecticFormVec` invariants, fixed-determinant uniqueness, cardinality
bound $\le 2$, complete divisibility criterion when $a b + x y \ne 0$, and determinant-$-1$
stabilizer divisibility criterion.

## Main declarations

- `PaperLib.PresentedGroup.gl2Relators`, `PaperLib.PresentedGroup.GL2Presented`,
  `PaperLib.PresentedGroup.gl2R1`, `PaperLib.PresentedGroup.gl2R2`,
  `PaperLib.PresentedGroup.gl2R3`, `PaperLib.PresentedGroup.gl2Presented_hom_ext`,
  `PaperLib.PresentedGroup.IsGL2CoxeterMoserTriple`,
  `PaperLib.PresentedGroup.gl2PresentedHomEquiv`.
- `PaperLib.Matrix.GeneralLinearGroup.r1GL`, `PaperLib.Matrix.GeneralLinearGroup.r2GL`,
  `PaperLib.Matrix.GeneralLinearGroup.r3GL`,
  `PaperLib.Matrix.GeneralLinearGroup.gl2PresentedToGL2`,
  `PaperLib.Matrix.GeneralLinearGroup.gl2PresentedEquivGL2`,
  `PaperLib.Matrix.GeneralLinearGroup.gl2HomEquiv`.
- `PaperLib.Matrix.GeneralLinearGroup.gcd_gl2_mulVec`,
  `PaperLib.Matrix.GeneralLinearGroup.exists_gl2_det_one_mulVec_eq_iff`,
  `PaperLib.Matrix.GeneralLinearGroup.exists_gl2_mulVec_eq_iff`.
- `PaperLib.Matrix.GeneralLinearGroup.splitProductVec`,
  `PaperLib.Matrix.GeneralLinearGroup.symplecticFormVec`,
  `PaperLib.Matrix.GeneralLinearGroup.goeritzBlock`,
  `PaperLib.Matrix.GeneralLinearGroup.goeritzBlock_def`,
  `PaperLib.Matrix.GeneralLinearGroup.goeritzBlockHom`,
  `PaperLib.Matrix.GeneralLinearGroup.unique_goeritzBlock_of_det_eq`,
  `PaperLib.Matrix.GeneralLinearGroup.ncard_setOf_goeritzBlock_mulVec_eq_le_two`,
  `PaperLib.Matrix.GeneralLinearGroup.ratCast_goeritzBlock_entry_eq`,
  `PaperLib.Matrix.GeneralLinearGroup.exists_goeritzBlock_mulVec_eq_iff_of_ne_zero`,
  `PaperLib.Matrix.GeneralLinearGroup.exists_goeritzBlock_fix_det_neg_one_iff`.

## References

- H. S. M. Coxeter and W. O. J. Moser, *Generators and Relations for Discrete Groups*, 3rd ed.,
  Ergebnisse der Mathematik und ihrer Grenzgebiete **14**, Springer-Verlag, Berlin, 1972,
  `doi:10.1007/978-3-662-21946-1`, `ISBN 978-3-540-09212-4`.
- W. Magnus, A. Karrass, and D. Solitar, *Combinatorial Group Theory: Presentations of Groups in
  Terms of Generators and Relations*, Interscience Publishers, New York, 1966.
- J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics **7**, Springer-Verlag,
  New York, 1973.
- S. Cho, Y. Koda, and A. Seo, *Arc complexes, sphere complexes, and Goeritz groups*, Michigan Math.
  J. **65** (2016), 333–351, `doi:10.1307/mmj/1465329016`.
-/

public section

namespace PaperLib

namespace PresentedGroup

/-- The six Coxeter–Moser relator words in `FreeGroup (Fin 3)` presenting
$\mathrm{GL}_2(\mathbb{Z})$ on generators $R_1, R_2, R_3$ corresponding to `0, 1, 2 : Fin 3`. -/
def gl2Relators : Set (FreeGroup (Fin 3)) :=
  {(FreeGroup.of 0) ^ 2, (FreeGroup.of 1) ^ 2, (FreeGroup.of 2) ^ 2,
   (FreeGroup.of 0 * FreeGroup.of 1) ^ 3 * ((FreeGroup.of 0 * FreeGroup.of 2) ^ 2)⁻¹,
   (FreeGroup.of 0 * FreeGroup.of 1) ^ 6, (FreeGroup.of 0 * FreeGroup.of 2) ^ 4}

/-- Definitional unfolding of `PaperLib.PresentedGroup.gl2Relators`. -/
theorem gl2Relators_def :
    gl2Relators =
      {(FreeGroup.of 0) ^ 2, (FreeGroup.of 1) ^ 2, (FreeGroup.of 2) ^ 2,
       (FreeGroup.of 0 * FreeGroup.of 1) ^ 3 * ((FreeGroup.of 0 * FreeGroup.of 2) ^ 2)⁻¹,
       (FreeGroup.of 0 * FreeGroup.of 1) ^ 6, (FreeGroup.of 0 * FreeGroup.of 2) ^ 4} := by rfl

/-- The Coxeter–Moser relator set `PaperLib.PresentedGroup.gl2Relators` is finite. -/
theorem finite_gl2Relators : gl2Relators.Finite := by
  rw [gl2Relators_def]
  exact (((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _

/-- The Coxeter–Moser presented group $\langle R_1, R_2, R_3 \mid R_1^2, R_2^2, R_3^2,
(R_1 R_2)^3 ((R_1 R_3)^2)^{-1}, (R_1 R_2)^6, (R_1 R_3)^4 \rangle$. -/
abbrev GL2Presented : Type := _root_.PresentedGroup gl2Relators

/-- First Coxeter–Moser generator $R_1$ of `PaperLib.PresentedGroup.GL2Presented`. -/
def gl2R1 : GL2Presented := _root_.PresentedGroup.of (rels := gl2Relators) 0

/-- Definitional unfolding of `PaperLib.PresentedGroup.gl2R1`. -/
theorem gl2R1_def : gl2R1 = _root_.PresentedGroup.of (rels := gl2Relators) 0 := by rfl

/-- Second Coxeter–Moser generator $R_2$ of `PaperLib.PresentedGroup.GL2Presented`. -/
def gl2R2 : GL2Presented := _root_.PresentedGroup.of (rels := gl2Relators) 1

/-- Definitional unfolding of `PaperLib.PresentedGroup.gl2R2`. -/
theorem gl2R2_def : gl2R2 = _root_.PresentedGroup.of (rels := gl2Relators) 1 := by rfl

/-- Third Coxeter–Moser generator $R_3$ of `PaperLib.PresentedGroup.GL2Presented`. -/
def gl2R3 : GL2Presented := _root_.PresentedGroup.of (rels := gl2Relators) 2

/-- Definitional unfolding of `PaperLib.PresentedGroup.gl2R3`. -/
theorem gl2R3_def : gl2R3 = _root_.PresentedGroup.of (rels := gl2Relators) 2 := by rfl

/-- `PaperLib.PresentedGroup.GL2Presented` is a finitely presented group. -/
instance instIsFinitelyPresentedGL2Presented : Group.IsFinitelyPresented GL2Presented :=
  ⟨⟨3, _root_.PresentedGroup.mk gl2Relators, QuotientGroup.mk'_surjective _,
    ⟨gl2Relators, finite_gl2Relators, (QuotientGroup.ker_mk' _).symm⟩⟩⟩

@[simp, grind =] theorem gl2R1_sq : gl2R1 ^ 2 = 1 :=
  _root_.PresentedGroup.one_of_mem (x := (FreeGroup.of 0) ^ 2) (by simp [gl2Relators_def])

@[simp, grind =] theorem gl2R2_sq : gl2R2 ^ 2 = 1 :=
  _root_.PresentedGroup.one_of_mem (x := (FreeGroup.of 1) ^ 2) (by simp [gl2Relators_def])

@[simp, grind =] theorem gl2R3_sq : gl2R3 ^ 2 = 1 :=
  _root_.PresentedGroup.one_of_mem (x := (FreeGroup.of 2) ^ 2) (by simp [gl2Relators_def])

@[simp, grind =] theorem gl2R1_mul_self : gl2R1 * gl2R1 = 1 := by rw [← sq, gl2R1_sq]

@[simp, grind =] theorem gl2R2_mul_self : gl2R2 * gl2R2 = 1 := by rw [← sq, gl2R2_sq]

@[simp, grind =] theorem gl2R3_mul_self : gl2R3 * gl2R3 = 1 := by rw [← sq, gl2R3_sq]

@[simp, grind =] theorem gl2R1_inv : gl2R1⁻¹ = gl2R1 := inv_eq_of_mul_eq_one_right gl2R1_mul_self

@[simp, grind =] theorem gl2R2_inv : gl2R2⁻¹ = gl2R2 := inv_eq_of_mul_eq_one_right gl2R2_mul_self

@[simp, grind =] theorem gl2R3_inv : gl2R3⁻¹ = gl2R3 := inv_eq_of_mul_eq_one_right gl2R3_mul_self

/-- In `PaperLib.PresentedGroup.GL2Presented`, $(R_1 R_2)^3 = (R_1 R_3)^2$. -/
theorem gl2R1_mul_gl2R2_cubed : (gl2R1 * gl2R2) ^ 3 = (gl2R1 * gl2R3) ^ 2 :=
  mul_inv_eq_one.mp <| _root_.PresentedGroup.one_of_mem
    (x := (FreeGroup.of 0 * FreeGroup.of 1) ^ 3 * ((FreeGroup.of 0 * FreeGroup.of 2) ^ 2)⁻¹)
    (by simp [gl2Relators_def])

@[simp, grind =] theorem gl2R1_mul_gl2R2_pow_six : (gl2R1 * gl2R2) ^ 6 = 1 :=
  _root_.PresentedGroup.one_of_mem (x :=
    (FreeGroup.of 0 * FreeGroup.of 1) ^ 6) (by simp [gl2Relators_def])

@[simp, grind =] theorem gl2R1_mul_gl2R3_pow_four : (gl2R1 * gl2R3) ^ 4 = 1 :=
  _root_.PresentedGroup.one_of_mem (x :=
    (FreeGroup.of 0 * FreeGroup.of 2) ^ 4) (by simp [gl2Relators_def])

/-- `PaperLib.PresentedGroup.GL2Presented` is generated by `{gl2R1, gl2R2, gl2R3}`. -/
theorem closure_gl2R1_gl2R2_gl2R3 : Subgroup.closure {gl2R1, gl2R2, gl2R3} = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro x; obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
  let K := Subgroup.closure ({gl2R1, gl2R2, gl2R3} : Set GL2Presented)
  let g : Fin 3 → K := fun i ↦ ⟨_root_.PresentedGroup.of i, by
    fin_cases i <;> exact Subgroup.subset_closure (by simp [gl2R1, gl2R2, gl2R3])⟩
  have hEq : K.subtype.comp (FreeGroup.lift g) = _root_.PresentedGroup.mk gl2Relators := by
    ext i; rfl
  change _root_.PresentedGroup.mk gl2Relators w ∈ K
  rw [← DFunLike.congr_fun hEq w]
  exact (FreeGroup.lift g w).2

/-- Group homomorphisms out of `PaperLib.PresentedGroup.GL2Presented` are determined by their
values on
`gl2R1`, `gl2R2`, and `gl2R3`. -/
@[ext] theorem gl2Presented_hom_ext {G : Type*} [Group G] {φ ψ : GL2Presented →* G}
    (h1 : φ gl2R1 = ψ gl2R1) (h2 : φ gl2R2 = ψ gl2R2) (h3 : φ gl2R3 = ψ gl2R3) : φ = ψ :=
  _root_.PresentedGroup.ext fun i ↦ by fin_cases i <;> [exact h1; exact h2; exact h3]

/-- Predicate characterizing triples $(r_1, r_2, r_3)$ in a group $G$ satisfying the six
Coxeter–Moser relations for $\mathrm{GL}_2(\mathbb{Z})$. -/
def IsGL2CoxeterMoserTriple {G : Type*} [Group G] (r₁ r₂ r₃ : G) : Prop :=
  r₁ ^ 2 = 1 ∧ r₂ ^ 2 = 1 ∧ r₃ ^ 2 = 1 ∧
    (r₁ * r₂) ^ 3 = (r₁ * r₃) ^ 2 ∧ (r₁ * r₂) ^ 6 = 1 ∧ (r₁ * r₃) ^ 4 = 1

/-- Definitional unfolding of `PaperLib.PresentedGroup.IsGL2CoxeterMoserTriple`. -/
theorem isGL2CoxeterMoserTriple_def {G : Type*} [Group G] (r₁ r₂ r₃ : G) :
    IsGL2CoxeterMoserTriple r₁ r₂ r₃ =
      (r₁ ^ 2 = 1 ∧ r₂ ^ 2 = 1 ∧ r₃ ^ 2 = 1 ∧
        (r₁ * r₂) ^ 3 = (r₁ * r₃) ^ 2 ∧ (r₁ * r₂) ^ 6 = 1 ∧ (r₁ * r₃) ^ 4 = 1) := by rfl

@[grind =] theorem isGL2CoxeterMoserTriple_iff {G : Type*} [Group G] (r₁ r₂ r₃ : G) :
    IsGL2CoxeterMoserTriple r₁ r₂ r₃ ↔
      r₁ ^ 2 = 1 ∧ r₂ ^ 2 = 1 ∧ r₃ ^ 2 = 1 ∧
        (r₁ * r₂) ^ 3 = (r₁ * r₃) ^ 2 ∧ (r₁ * r₂) ^ 6 = 1 ∧ (r₁ * r₃) ^ 4 = 1 := by rfl

/-- Constructor for `PaperLib.PresentedGroup.IsGL2CoxeterMoserTriple` deriving $(r_1 r_2)^6 = 1$
from
$(r_1 r_2)^3 = (r_1 r_3)^2$ and $(r_1 r_3)^4 = 1$. -/
theorem IsGL2CoxeterMoserTriple.of_relations {G : Type*} [Group G] {r₁ r₂ r₃ : G}
    (h1 : r₁ ^ 2 = 1) (h2 : r₂ ^ 2 = 1) (h3 : r₃ ^ 2 = 1)
    (h12_13 : (r₁ * r₂) ^ 3 = (r₁ * r₃) ^ 2) (h13 : (r₁ * r₃) ^ 4 = 1) :
    IsGL2CoxeterMoserTriple r₁ r₂ r₃ :=
  ⟨h1, h2, h3, h12_13, by rw [show 6 = 3 * 2 from rfl, pow_mul, h12_13, ← pow_mul, h13], h13⟩

/-- The canonical generators `(gl2R1, gl2R2, gl2R3)` form a Coxeter–Moser triple. -/
theorem isGL2CoxeterMoserTriple_gl2R : IsGL2CoxeterMoserTriple gl2R1 gl2R2 gl2R3 :=
  ⟨gl2R1_sq, gl2R2_sq, gl2R3_sq, gl2R1_mul_gl2R2_cubed,
    gl2R1_mul_gl2R2_pow_six, gl2R1_mul_gl2R3_pow_four⟩

/-- Every group homomorphism preserves `PaperLib.PresentedGroup.IsGL2CoxeterMoserTriple`. -/
theorem IsGL2CoxeterMoserTriple.map {G H : Type*} [Group G] [Group H] {r₁ r₂ r₃ : G}
    (h : IsGL2CoxeterMoserTriple r₁ r₂ r₃) (φ : G →* H) :
    IsGL2CoxeterMoserTriple (φ r₁) (φ r₂) (φ r₃) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨by rw [← map_pow, h1, map_one], by rw [← map_pow, h2, map_one],
    by rw [← map_pow, h3, map_one], by rw [← map_mul, ← map_pow, h4, map_pow, map_mul],
    by rw [← map_mul, ← map_pow, h5, map_one], by rw [← map_mul, ← map_pow, h6, map_one]⟩

private lemma lift_gl2Relators_eq_one {G : Type*} [Group G] {r₁ r₂ r₃ : G}
    (h : IsGL2CoxeterMoserTriple r₁ r₂ r₃) :
    ∀ w ∈ gl2Relators, FreeGroup.lift ![r₁, r₂, r₃] w = 1 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩; intro w hw
  simp only [gl2Relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    [simpa using h1; simpa using h2; simpa using h3;
     simpa [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using mul_inv_eq_one.mpr h4;
     simpa using h5; simpa using h6]

/-- Canonical universal bijection between group homomorphisms `GL2Presented →* G` and triples
`(r₁, r₂, r₃) : G × G × G` satisfying `IsGL2CoxeterMoserTriple`. -/
def gl2PresentedHomEquiv (G : Type*) [Group G] :
    (GL2Presented →* G) ≃ {t : G × G × G // IsGL2CoxeterMoserTriple t.1 t.2.1 t.2.2} where
  toFun φ := ⟨(φ gl2R1, φ gl2R2, φ gl2R3), isGL2CoxeterMoserTriple_gl2R.map φ⟩
  invFun t := _root_.PresentedGroup.toGroup (lift_gl2Relators_eq_one t.2)
  left_inv φ := by ext <;> exact _root_.PresentedGroup.toGroup.of _
  right_inv t := by
    apply Subtype.ext; rcases t with ⟨⟨r₁, r₂, r₃⟩, ht⟩
    simp [gl2R1, gl2R2, gl2R3, _root_.PresentedGroup.toGroup.of]

@[simp, grind =] theorem gl2PresentedHomEquiv_apply {G : Type*} [Group G] (φ : GL2Presented →* G) :
    (gl2PresentedHomEquiv G φ).1 = (φ gl2R1, φ gl2R2, φ gl2R3) := by rfl

@[simp, grind =] theorem gl2PresentedHomEquiv_symm_apply_gl2R1 {G : Type*} [Group G]
    (t : {t : G × G × G // IsGL2CoxeterMoserTriple t.1 t.2.1 t.2.2}) :
    (gl2PresentedHomEquiv G).symm t gl2R1 = t.1.1 := by
  simp [gl2PresentedHomEquiv, gl2R1, _root_.PresentedGroup.toGroup.of]

@[simp, grind =] theorem gl2PresentedHomEquiv_symm_apply_gl2R2 {G : Type*} [Group G]
    (t : {t : G × G × G // IsGL2CoxeterMoserTriple t.1 t.2.1 t.2.2}) :
    (gl2PresentedHomEquiv G).symm t gl2R2 = t.1.2.1 := by
  simp [gl2PresentedHomEquiv, gl2R2, _root_.PresentedGroup.toGroup.of]

@[simp, grind =] theorem gl2PresentedHomEquiv_symm_apply_gl2R3 {G : Type*} [Group G]
    (t : {t : G × G × G // IsGL2CoxeterMoserTriple t.1 t.2.1 t.2.2}) :
    (gl2PresentedHomEquiv G).symm t gl2R3 = t.1.2.2 := by
  simp [gl2PresentedHomEquiv, gl2R3, _root_.PresentedGroup.toGroup.of]

end PresentedGroup

namespace Matrix.GeneralLinearGroup

open scoped _root_.Matrix MatrixGroups
open PaperLib.PresentedGroup

/-! ### Part 1: Explicit Coxeter–Moser generators of $\mathrm{GL}_2(\mathbb{Z})$ and isomorphism -/

private def mat2 (a b c d : ℤ) : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
  _root_.Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a | ⟨0, _⟩, _ => b | _, ⟨0, _⟩ => c | _, _ => d

@[simp] private lemma mat2_00 (a b c d : ℤ) : mat2 a b c d 0 0 = a := rfl

@[simp] private lemma mat2_01 (a b c d : ℤ) : mat2 a b c d 0 1 = b := rfl

@[simp] private lemma mat2_10 (a b c d : ℤ) : mat2 a b c d 1 0 = c := rfl

@[simp] private lemma mat2_11 (a b c d : ℤ) : mat2 a b c d 1 1 = d := rfl

private lemma mat2_mul_adj (p q r s d : ℤ) (hd : p * s - q * r = d) (hd2 : d ^ 2 = 1) :
    mat2 p q r s * mat2 (d * s) (-d * q) (-d * r) (d * p) = 1 ∧
      mat2 (d * s) (-d * q) (-d * r) (d * p) * mat2 p q r s = 1 := by
  constructor <;> (
    ext i j; fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination d * hd + hd2
    · ring
    · ring
    · linear_combination d * hd + hd2)

private def mkGL2 (p q r s d : ℤ) (hd : p * s - q * r = d) (hd2 : d ^ 2 = 1) : GL (Fin 2) ℤ where
  val := mat2 p q r s
  inv := mat2 (d * s) (-d * q) (-d * r) (d * p)
  val_inv := (mat2_mul_adj p q r s d hd hd2).1
  inv_val := (mat2_mul_adj p q r s d hd hd2).2

/-- First Coxeter–Moser generator $R_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{Z})$. -/
def r1GL : GL (Fin 2) ℤ :=
  ⟨mat2 0 1 1 0, mat2 0 1 1 0,
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

/-- Second Coxeter–Moser generator $R_2 = \begin{pmatrix} -1 & 0 \\ 1 & 1 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{Z})$. -/
def r2GL : GL (Fin 2) ℤ :=
  ⟨mat2 (-1) 0 1 1, mat2 (-1) 0 1 1,
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

/-- Third Coxeter–Moser generator $R_3 = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{Z})$. -/
def r3GL : GL (Fin 2) ℤ :=
  ⟨mat2 (-1) 0 0 1, mat2 (-1) 0 0 1,
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

@[simp, grind =] theorem r1GL_apply_zero_zero : r1GL.val 0 0 = 0 := by rfl

@[simp, grind =] theorem r1GL_apply_zero_one : r1GL.val 0 1 = 1 := by rfl

@[simp, grind =] theorem r1GL_apply_one_zero : r1GL.val 1 0 = 1 := by rfl

@[simp, grind =] theorem r1GL_apply_one_one : r1GL.val 1 1 = 0 := by rfl

@[simp, grind =] theorem r2GL_apply_zero_zero : r2GL.val 0 0 = -1 := by rfl

@[simp, grind =] theorem r2GL_apply_zero_one : r2GL.val 0 1 = 0 := by rfl

@[simp, grind =] theorem r2GL_apply_one_zero : r2GL.val 1 0 = 1 := by rfl

@[simp, grind =] theorem r2GL_apply_one_one : r2GL.val 1 1 = 1 := by rfl

@[simp, grind =] theorem r3GL_apply_zero_zero : r3GL.val 0 0 = -1 := by rfl

@[simp, grind =] theorem r3GL_apply_zero_one : r3GL.val 0 1 = 0 := by rfl

@[simp, grind =] theorem r3GL_apply_one_zero : r3GL.val 1 0 = 0 := by rfl

@[simp, grind =] theorem r3GL_apply_one_one : r3GL.val 1 1 = 1 := by rfl

@[simp, grind =] theorem det_r1GL : r1GL.det = -1 := by ext; simp [_root_.Matrix.det_fin_two]

@[simp, grind =] theorem det_r2GL : r2GL.det = -1 := by ext; simp [_root_.Matrix.det_fin_two]

@[simp, grind =] theorem det_r3GL : r3GL.det = -1 := by ext; simp [_root_.Matrix.det_fin_two]

@[simp, grind =] theorem det_coe_r1GL : r1GL.val.det = -1 := by simp [_root_.Matrix.det_fin_two]

@[simp, grind =] theorem det_coe_r2GL : r2GL.val.det = -1 := by simp [_root_.Matrix.det_fin_two]

@[simp, grind =] theorem det_coe_r3GL : r3GL.val.det = -1 := by simp [_root_.Matrix.det_fin_two]

@[simp, grind =] theorem r1GL_mul_self : r1GL * r1GL = 1 := Units.ext r1GL.val_inv

@[simp, grind =] theorem r2GL_mul_self : r2GL * r2GL = 1 := Units.ext r2GL.val_inv

@[simp, grind =] theorem r3GL_mul_self : r3GL * r3GL = 1 := Units.ext r3GL.val_inv

@[simp, grind =] theorem r1GL_sq : r1GL ^ 2 = 1 := by rw [sq, r1GL_mul_self]

@[simp, grind =] theorem r2GL_sq : r2GL ^ 2 = 1 := by rw [sq, r2GL_mul_self]

@[simp, grind =] theorem r3GL_sq : r3GL ^ 2 = 1 := by rw [sq, r3GL_mul_self]

@[simp, grind =] theorem r1GL_inv : r1GL⁻¹ = r1GL := inv_eq_of_mul_eq_one_right r1GL_mul_self

@[simp, grind =] theorem r2GL_inv : r2GL⁻¹ = r2GL := inv_eq_of_mul_eq_one_right r2GL_mul_self

@[simp, grind =] theorem r3GL_inv : r3GL⁻¹ = r3GL := inv_eq_of_mul_eq_one_right r3GL_mul_self

@[simp, grind =] theorem r1GL_mulVec (a b : ℤ) : r1GL.val *ᵥ ![a, b] = ![b, a] := by
  ext i; fin_cases i <;> simp [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem r2GL_mulVec (a b : ℤ) : r2GL.val *ᵥ ![a, b] = ![-a, a + b] := by
  ext i; fin_cases i <;> simp [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem r3GL_mulVec (a b : ℤ) : r3GL.val *ᵥ ![a, b] = ![-a, b] := by
  ext i; fin_cases i <;> simp [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- In $\mathrm{GL}_2(\mathbb{Z})$, $(R_1 R_2)^3 = -I_2$ equals
`Matrix.GeneralLinearGroup.scalar (Fin 2) (-1)`. -/
theorem r1GL_mul_r2GL_cubed_eq_scalar_neg_one : (r1GL * r2GL) ^ 3 =
    _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, pow_zero, _root_.Matrix.mul_apply,
    Fin.sum_univ_two]

/-- In $\mathrm{GL}_2(\mathbb{Z})$, $(R_1 R_3)^2 = -I_2$ equals
`Matrix.GeneralLinearGroup.scalar (Fin 2) (-1)`. -/
theorem r1GL_mul_r3GL_sq_eq_scalar_neg_one : (r1GL * r3GL) ^ 2 =
    _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, pow_zero, _root_.Matrix.mul_apply,
    Fin.sum_univ_two]

/-- `(r1GL, r2GL, r3GL)` satisfies the Coxeter–Moser presentation relations in
$\mathrm{GL}_2(\mathbb{Z})$. -/
theorem isGL2CoxeterMoserTriple_rGL : IsGL2CoxeterMoserTriple r1GL r2GL r3GL :=
  IsGL2CoxeterMoserTriple.of_relations r1GL_sq r2GL_sq r3GL_sq
    (by rw [r1GL_mul_r2GL_cubed_eq_scalar_neg_one, r1GL_mul_r3GL_sq_eq_scalar_neg_one])
    (by rw [show 4 = 2 * 2 from rfl, pow_mul, r1GL_mul_r3GL_sq_eq_scalar_neg_one, sq, ← map_mul];
        decide)

/-- Canonical group homomorphism `GL2Presented →* GL (Fin 2) ℤ` sending `gl2R1 ↦ r1GL`,
`gl2R2 ↦ r2GL`, and `gl2R3 ↦ r3GL`. -/
def gl2PresentedToGL2 : GL2Presented →* GL (Fin 2) ℤ :=
  (gl2PresentedHomEquiv (GL (Fin 2) ℤ)).symm ⟨(r1GL, r2GL, r3GL), isGL2CoxeterMoserTriple_rGL⟩

/-- Definitional unfolding of `PaperLib.Matrix.GeneralLinearGroup.gl2PresentedToGL2`. -/
theorem gl2PresentedToGL2_def :
    gl2PresentedToGL2 = (gl2PresentedHomEquiv (GL (Fin 2) ℤ)).symm
      ⟨(r1GL, r2GL, r3GL), isGL2CoxeterMoserTriple_rGL⟩ := by rfl

@[simp, grind =] theorem gl2PresentedToGL2_gl2R1 : gl2PresentedToGL2 gl2R1 = r1GL := by
  rw [gl2PresentedToGL2_def, gl2PresentedHomEquiv_symm_apply_gl2R1]

@[simp, grind =] theorem gl2PresentedToGL2_gl2R2 : gl2PresentedToGL2 gl2R2 = r2GL := by
  rw [gl2PresentedToGL2_def, gl2PresentedHomEquiv_symm_apply_gl2R2]

@[simp, grind =] theorem gl2PresentedToGL2_gl2R3 : gl2PresentedToGL2 gl2R3 = r3GL := by
  rw [gl2PresentedToGL2_def, gl2PresentedHomEquiv_symm_apply_gl2R3]

@[simp, grind =] theorem gl2PresentedToGL2_of_zero :
    gl2PresentedToGL2 (_root_.PresentedGroup.of (rels := gl2Relators) 0) = r1GL :=
      gl2PresentedToGL2_gl2R1

@[simp, grind =] theorem gl2PresentedToGL2_of_one :
    gl2PresentedToGL2 (_root_.PresentedGroup.of (rels := gl2Relators) 1) = r2GL :=
      gl2PresentedToGL2_gl2R2

@[simp, grind =] theorem gl2PresentedToGL2_of_two :
    gl2PresentedToGL2 (_root_.PresentedGroup.of (rels := gl2Relators) 2) = r3GL :=
      gl2PresentedToGL2_gl2R3

/-- The modular generator $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ factors as
$R_3 R_1$. -/
theorem r3GL_mul_r1GL_eq_S : r3GL * r1GL =
    _root_.Matrix.SpecialLinearGroup.toGL ModularGroup.S := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The modular generator $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ factors as
$R_1 R_3 R_2 R_1$. -/
theorem r1GL_mul_r3GL_mul_r2GL_mul_r1GL_eq_T :
    r1GL * r3GL * r2GL * r1GL = _root_.Matrix.SpecialLinearGroup.toGL ModularGroup.T := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Surjectivity of `PaperLib.Matrix.GeneralLinearGroup.gl2PresentedToGL2` onto
$\mathrm{GL}_2(\mathbb{Z})$.
-/
theorem surjective_gl2PresentedToGL2 : Function.Surjective gl2PresentedToGL2 := by
  have hS : _root_.Matrix.SpecialLinearGroup.toGL ModularGroup.S ∈ gl2PresentedToGL2.range :=
    r3GL_mul_r1GL_eq_S ▸ ⟨gl2R3 * gl2R1, by simp⟩
  have hT : _root_.Matrix.SpecialLinearGroup.toGL ModularGroup.T ∈ gl2PresentedToGL2.range :=
    r1GL_mul_r3GL_mul_r2GL_mul_r1GL_eq_T ▸ ⟨gl2R1 * gl2R3 * gl2R2 * gl2R1, by simp⟩
  have hSL : ∀ g : SL(2, ℤ), _root_.Matrix.SpecialLinearGroup.toGL g ∈ gl2PresentedToGL2.range := by
    intro g; have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [_root_.SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g
    refine Subgroup.closure_induction (fun x hx ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb)
      (fun a _ ha ↦ by rw [map_inv]; exact inv_mem ha) hg
    rcases Set.mem_insert_iff.mp hx with rfl | hxT; · exact hS
    exact Set.mem_singleton_iff.mp hxT ▸ hT
  intro G
  rcases Int.units_eq_one_or G.det with hdet | hdet
  · let gSL : SL(2, ℤ) := ⟨G.val, by simpa using congrArg Units.val hdet⟩
    obtain ⟨w, hw⟩ := hSL gSL; exact ⟨w, hw.trans (Units.ext rfl)⟩
  · have hdet' : (r3GL * G).det = 1 := by rw [map_mul, det_r3GL, hdet]; decide
    let gSL : SL(2, ℤ) := ⟨(r3GL * G).val, by simpa using congrArg Units.val hdet'⟩
    have hcoe : _root_.Matrix.SpecialLinearGroup.toGL gSL = r3GL * G := Units.ext rfl
    obtain ⟨w, hw⟩ := hSL gSL
    exact ⟨gl2R3 * w, by
      rw [map_mul, gl2PresentedToGL2_gl2R3, hw, hcoe, ← mul_assoc, r3GL_mul_self, one_mul]⟩

/-- The three involutions `r1GL`, `r2GL`, `r3GL` generate $\mathrm{GL}_2(\mathbb{Z})$. -/
theorem closure_r1GL_r2GL_r3GL : Subgroup.closure {r1GL, r2GL, r3GL} = ⊤ := by
  have himg : gl2PresentedToGL2 '' {gl2R1, gl2R2, gl2R3} = {r1GL, r2GL, r3GL} := by
    simp [Set.image_insert_eq]
  rw [← himg, ← MonoidHom.map_closure, closure_gl2R1_gl2R2_gl2R3,
    Subgroup.map_top_of_surjective _ surjective_gl2PresentedToGL2]

section Injectivity

private def gl2S : GL2Presented := gl2R1 * gl2R3

private def gl2U : GL2Presented := gl2R1 * gl2R2

private def gl2Z : GL2Presented := gl2S ^ 2

private lemma gl2U_cubed_eq_gl2Z : gl2U ^ 3 = gl2Z := gl2R1_mul_gl2R2_cubed

private lemma gl2Z_sq : gl2Z ^ 2 = 1 := by rw [gl2Z, ← pow_mul]; exact gl2R1_mul_gl2R3_pow_four

private lemma gl2Z_mul_self : gl2Z * gl2Z = 1 := by rw [← sq, gl2Z_sq]

private lemma gl2S_comm_gl2Z : gl2S * gl2Z = gl2Z * gl2S := by rw [gl2Z, sq, mul_assoc]

private lemma gl2U_sq_mul_gl2U : gl2U ^ 2 * gl2U = gl2Z := by rw [← pow_succ, gl2U_cubed_eq_gl2Z]

private lemma gl2U_mul_gl2U_sq : gl2U * gl2U ^ 2 = gl2Z := by rw [← pow_succ', gl2U_cubed_eq_gl2Z]

private lemma gl2U_comm_gl2Z : gl2U * gl2Z = gl2Z * gl2U := by rw [← gl2U_cubed_eq_gl2Z]; group

private lemma gl2S_inv_eq : gl2S⁻¹ = gl2Z * gl2S :=
  inv_eq_of_mul_eq_one_left <| by rw [mul_assoc, ← sq, ← gl2Z, gl2Z_mul_self]

private lemma gl2U_inv_eq : gl2U⁻¹ = gl2Z * (gl2U * gl2U) :=
  inv_eq_of_mul_eq_one_left <| by rw [mul_assoc, ← sq, gl2U_sq_mul_gl2U, gl2Z_mul_self]

private lemma gl2PresentedToGL2_gl2Z : gl2PresentedToGL2 gl2Z =
    _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) := by
  simp only [gl2Z, gl2S, map_pow, map_mul, gl2PresentedToGL2_gl2R1, gl2PresentedToGL2_gl2R3]
  exact r1GL_mul_r3GL_sq_eq_scalar_neg_one

private def gl2OrientSubgroup : Subgroup GL2Presented := Subgroup.closure {gl2S, gl2U}

private lemma mem_gl2OrientSubgroup_or_mul_gl2R1 (x : GL2Presented) :
    x ∈ gl2OrientSubgroup ∨ x * gl2R1 ∈ gl2OrientSubgroup := by
  have hS_mem : gl2S ∈ gl2OrientSubgroup := Subgroup.subset_closure (by simp)
  have hU_mem : gl2U ∈ gl2OrientSubgroup := Subgroup.subset_closure (by simp)
  have hx_top : x ∈ Subgroup.closure ({gl2R1, gl2R2, gl2R3} : Set GL2Presented) := by
    rw [closure_gl2R1_gl2R2_gl2R3]; exact Subgroup.mem_top x
  let Q : GL2Presented → Prop := fun y ↦ y ∈ gl2OrientSubgroup ∨ y * gl2R1 ∈ gl2OrientSubgroup
  have stepGen : ∀ g ∈ ({gl2R1, gl2R2, gl2R3} : Set GL2Presented), ∀ y, Q y → Q (y * g) := by
    intro g hg y hy; rcases Set.mem_insert_iff.mp hg with rfl | hg23
    · change y * gl2R1 ∈ _ ∨ y * gl2R1 * gl2R1 ∈ _
      rw [mul_assoc, gl2R1_mul_self, mul_one]; exact hy.symm
    · rcases Set.mem_insert_iff.mp hg23 with rfl | hg3
      · rcases hy with hy | hy
        · exact Or.inr <| by
            rw [mul_assoc, show gl2R2 * gl2R1 = gl2U⁻¹ by
              rw [gl2U, show (gl2R1 * gl2R2)⁻¹ = gl2R2⁻¹ * gl2R1⁻¹ by group, gl2R1_inv, gl2R2_inv]]
            exact mul_mem hy (inv_mem hU_mem)
        · exact Or.inl <| by
            rw [show y * gl2R2 = (y * gl2R1) * gl2U by
              rw [gl2U, ← mul_assoc, mul_assoc y, gl2R1_mul_self, mul_one]]
            exact mul_mem hy hU_mem
      · rw [Set.mem_singleton_iff.mp hg3]; rcases hy with hy | hy
        · exact Or.inr <| by
            rw [mul_assoc, show gl2R3 * gl2R1 = gl2S⁻¹ by
              rw [gl2S, show (gl2R1 * gl2R3)⁻¹ = gl2R3⁻¹ * gl2R1⁻¹ by group, gl2R1_inv, gl2R3_inv]]
            exact mul_mem hy (inv_mem hS_mem)
        · exact Or.inl <| by
            rw [show y * gl2R3 = (y * gl2R1) * gl2S by
              rw [gl2S, ← mul_assoc, mul_assoc y, gl2R1_mul_self, mul_one]]
            exact mul_mem hy hS_mem
  suffices (∀ y, Q y → Q (y * x)) ∧ (∀ y, Q y → Q (y * x⁻¹)) by
    simpa [Q] using this.1 1 (Or.inl (one_mem _))
  refine Subgroup.closure_induction (fun g hg ↦ ⟨stepGen g hg, fun y hy ↦ ?_⟩)
    ⟨fun y hy ↦ by simpa using hy, fun y hy ↦ by simpa using hy⟩
    (fun a b _ _ iha ihb ↦
      ⟨fun y hy ↦ by rw [← mul_assoc]; exact ihb.1 (y * a) (iha.1 y hy),
       fun y hy ↦ by
         rw [show (a * b)⁻¹ = b⁻¹ * a⁻¹ by group, ← mul_assoc]; exact iha.2 _ (ihb.2 y hy)⟩)
    (fun a _ iha ↦ ⟨iha.2, fun y hy ↦ by simpa using iha.1 y hy⟩) hx_top
  have hginv : g⁻¹ = g := by
    rcases Set.mem_insert_iff.mp hg with rfl | hg23; · exact gl2R1_inv
    rcases Set.mem_insert_iff.mp hg23 with rfl | hg3; · exact gl2R2_inv
    rw [Set.mem_singleton_iff.mp hg3]; exact gl2R3_inv
  rw [hginv]; exact stepGen g hg y hy

private lemma det_gl2PresentedToGL2_of_mem_orient {h : GL2Presented}
    (hh : h ∈ gl2OrientSubgroup) : (gl2PresentedToGL2 h).det = 1 := by
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_mul, map_mul, ha, hb, mul_one])
    (fun a _ ha ↦ by rw [map_inv, map_inv, ha, inv_one]) hh
  rcases Set.mem_insert_iff.mp hx with rfl | hxU; · simp [gl2S]
  rw [Set.mem_singleton_iff.mp hxU]; simp [gl2U]

private def zPow : Bool → GL2Presented | false => 1 | true => gl2Z

@[simp] private lemma zPow_false : zPow false = 1 := rfl

@[simp] private lemma zPow_true : zPow true = gl2Z := rfl

private lemma zPow_mul_zPow (ε₁ ε₂ : Bool) : zPow ε₁ * zPow ε₂ = zPow (xor ε₁ ε₂) := by
  cases ε₁ <;> cases ε₂ <;> simp [gl2Z_mul_self]

private def altElem : Option Bool → GL2Presented
  | none => gl2S | some false => gl2U | some true => gl2U ^ 2

private lemma altElem_comm_zPow (a : Option Bool) (ε : Bool) :
    altElem a * zPow ε = zPow ε * altElem a := by
  cases ε
  · simp
  · simp only [zPow_true]; cases a with
    | none => exact gl2S_comm_gl2Z
    | some b => cases b with
      | false => exact gl2U_comm_gl2Z
      | true => calc
          gl2U ^ 2 * gl2Z = gl2U * (gl2U * gl2Z) := by rw [sq, mul_assoc]
          _ = gl2U * (gl2Z * gl2U) := by rw [gl2U_comm_gl2Z]
          _ = (gl2U * gl2Z) * gl2U := by rw [← mul_assoc]
          _ = gl2Z * gl2U ^ 2 := by rw [gl2U_comm_gl2Z, sq, mul_assoc]

private def evalAlt (L : List (Option Bool)) : GL2Presented := (L.map altElem).prod

private def sameKind : Option Bool → Option Bool → Bool
  | none, none => true | some _, some _ => true | _, _ => false

private def isAlt : List (Option Bool) → Bool
  | [] => true | [_] => true | a :: b :: rest => !sameKind a b && isAlt (b :: rest)

private def mulLeftS : List (Option Bool) → Bool × List (Option Bool)
  | [] => (false, [none]) | none :: tail => (true, tail)
  | some b :: tail => (false, none :: some b :: tail)

private lemma mulLeftS_spec {L : List (Option Bool)} (hL : isAlt L = true) :
    isAlt (mulLeftS L).2 = true ∧
      gl2S * evalAlt L = zPow (mulLeftS L).1 * evalAlt (mulLeftS L).2 := by
  cases L with
  | nil => simp [mulLeftS, isAlt, evalAlt, altElem]
  | cons a tail => cases a with
    | none =>
      refine ⟨by cases tail <;> simp_all [isAlt, mulLeftS], ?_⟩
      simp only [mulLeftS, evalAlt, List.map_cons, List.prod_cons, altElem, zPow_true]
      rw [← mul_assoc, ← sq]; rfl
    | some _ => simp [mulLeftS, isAlt, sameKind, evalAlt, altElem, hL]

private def mulLeftU : List (Option Bool) → Bool × List (Option Bool)
  | [] => (false, [some false]) | none :: tail => (false, some false :: none :: tail)
  | some false :: tail => (false, some true :: tail) | some true :: tail => (true, tail)

private lemma mulLeftU_spec {L : List (Option Bool)} (hL : isAlt L = true) :
    isAlt (mulLeftU L).2 = true ∧
      gl2U * evalAlt L = zPow (mulLeftU L).1 * evalAlt (mulLeftU L).2 := by
  cases L with
  | nil => simp [mulLeftU, isAlt, evalAlt, altElem]
  | cons a tail => cases a with
    | none => simp [mulLeftU, isAlt, sameKind, evalAlt, altElem, hL]
    | some b => cases b with
      | false =>
        refine ⟨by cases tail with
            | nil => rfl
            | cons c _ => cases c <;> simp_all [mulLeftU, isAlt, sameKind], ?_⟩
        simp only [mulLeftU, evalAlt, List.map_cons, List.prod_cons, altElem]
        rw [zPow_false, one_mul, ← mul_assoc, ← sq]
      | true =>
        refine ⟨by cases tail <;> simp_all [mulLeftU, isAlt], ?_⟩
        simp only [mulLeftU, evalAlt, List.map_cons, List.prod_cons, altElem, zPow_true]
        rw [← mul_assoc, gl2U_mul_gl2U_sq]

private lemma exists_alt_of_mem_orient {h : GL2Presented} (hh : h ∈ gl2OrientSubgroup) :
    ∃ (ε : Bool) (L : List (Option Bool)), isAlt L = true ∧ h = zPow ε * evalAlt L := by
  let rep : GL2Presented → Prop := fun y ↦
    ∃ (ε : Bool) (L : List (Option Bool)), isAlt L = true ∧ y = zPow ε * evalAlt L
  have mulStep : ∀ (a : Option Bool) (step : List (Option Bool) → Bool × List (Option Bool)),
      (∀ L, isAlt L = true → isAlt (step L).2 = true ∧
        altElem a * evalAlt L = zPow (step L).1 * evalAlt (step L).2) →
      ∀ y, rep y → rep (altElem a * y) := by
    rintro a step hstep y ⟨ε, L, hL, rfl⟩; obtain ⟨hL', heq⟩ := hstep L hL
    refine ⟨xor ε (step L).1, (step L).2, hL', ?_⟩
    rw [← mul_assoc, altElem_comm_zPow, mul_assoc, heq, ← mul_assoc, zPow_mul_zPow]
  have mulS : ∀ y, rep y → rep (gl2S * y) := mulStep none mulLeftS fun _ ↦ mulLeftS_spec
  have mulU : ∀ y, rep y → rep (gl2U * y) := mulStep (some false) mulLeftU fun _ ↦ mulLeftU_spec
  have mulZ : ∀ y, rep y → rep (gl2Z * y) := fun y ⟨ε, L, hL, hy⟩ ↦
    ⟨xor true ε, L, hL, by rw [hy]; change zPow true * _ = _; rw [← mul_assoc, zPow_mul_zPow]⟩
  suffices (∀ y, rep y → rep (h * y)) ∧ (∀ y, rep y → rep (h⁻¹ * y)) by
    obtain ⟨ε, L, hL, hEq⟩ := this.1 1 ⟨false, [], rfl, by simp [evalAlt]⟩
    exact ⟨ε, L, hL, by simpa using hEq⟩
  refine Subgroup.closure_induction (fun x hx ↦ ?_)
    ⟨fun y hy ↦ by simpa using hy, fun y hy ↦ by simpa using hy⟩
    (fun a b _ _ iha ihb ↦
      ⟨fun y hy ↦ by rw [mul_assoc]; exact iha.1 (b * y) (ihb.1 y hy),
       fun y hy ↦ by
         rw [show (a * b)⁻¹ = b⁻¹ * a⁻¹ by group, mul_assoc]; exact ihb.2 (a⁻¹ * y) (iha.2 y hy)⟩)
    (fun a _ iha ↦ ⟨iha.2, fun y hy ↦ by simpa using iha.1 y hy⟩) hh
  rcases Set.mem_insert_iff.mp hx with rfl | hxU
  · exact ⟨mulS, fun y hy ↦ by rw [gl2S_inv_eq, mul_assoc]; exact mulZ _ (mulS y hy)⟩
  · rw [Set.mem_singleton_iff.mp hxU]
    exact ⟨mulU, fun y hy ↦ by
      rw [gl2U_inv_eq, mul_assoc, mul_assoc]; exact mulZ _ (mulU _ (mulU y hy))⟩

private def coordProd (v : Fin 2 → ℤ) : ℤ := v 0 * v 1

private lemma coordProd_one_one : coordProd ![1, 1] = 1 := rfl

private lemma coordProd_one_neg_one : coordProd ![1, -1] = -1 := rfl

private lemma sq_ge_one_of_ne_zero {n : ℤ} (hn : n ≠ 0) : 1 ≤ n ^ 2 := by
  rcases lt_or_gt_of_ne hn with hlt | hgt <;> nlinarith

private lemma altElem_mulVec_coordProd :
    (∀ u : Fin 2 → ℤ, coordProd u ≤ -2 →
      2 ≤ coordProd ((gl2PresentedToGL2 (altElem none)).val *ᵥ u)) ∧
    (∀ (d : Bool) (u : Fin 2 → ℤ), 1 ≤ coordProd u →
      coordProd ((gl2PresentedToGL2 (altElem (some d))).val *ᵥ u) ≤ -2) := by
  constructor
  · intro u hu
    have h0 : ((gl2PresentedToGL2 (altElem none)).val *ᵥ u) 0 = u 1 := by
      simp [altElem, gl2S, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        _root_.Matrix.mul_apply]
    have h1 : ((gl2PresentedToGL2 (altElem none)).val *ᵥ u) 1 = -u 0 := by
      simp [altElem, gl2S, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        _root_.Matrix.mul_apply]
    simp only [coordProd] at hu; simp only [coordProd, h0, h1]; linarith
  · intro d u hu; simp only [coordProd] at hu
    cases d
    · have hu0 := sq_ge_one_of_ne_zero (n := u 0) (fun h0 ↦ by rw [h0, zero_mul] at hu; omega)
      have h0 : ((gl2PresentedToGL2 (altElem (some false))).val *ᵥ u) 0 = u 0 + u 1 := by
        simp [altElem, gl2U, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          _root_.Matrix.mul_apply]
      have h1 : ((gl2PresentedToGL2 (altElem (some false))).val *ᵥ u) 1 = -u 0 := by
        simp [altElem, gl2U, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          _root_.Matrix.mul_apply]
      simp only [coordProd, h0, h1]; nlinarith
    · have hu1 := sq_ge_one_of_ne_zero (n := u 1) (fun h1 ↦ by rw [h1, mul_zero] at hu; omega)
      have h0 : ((gl2PresentedToGL2 (altElem (some true))).val *ᵥ u) 0 = u 1 := by
        simp [altElem, gl2U, sq, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          _root_.Matrix.mul_apply]
      have h1 : ((gl2PresentedToGL2 (altElem (some true))).val *ᵥ u) 1 = -u 0 - u 1 := by
        simp [altElem, gl2U, sq, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          _root_.Matrix.mul_apply]
        ring
      simp only [coordProd, h0, h1]; nlinarith

private lemma ping_pong_evalAlt :
    ∀ (a : Option Bool) (tail : List (Option Bool)), isAlt (a :: tail) = true →
      ∃ v : Fin 2 → ℤ, (v = ![1, 1] ∨ v = ![1, -1]) ∧
        (match a with
         | none => 1 ≤ coordProd ((gl2PresentedToGL2 (evalAlt (a :: tail))).val *ᵥ v) ∧
             coordProd v < coordProd ((gl2PresentedToGL2 (evalAlt (a :: tail))).val *ᵥ v)
         | some _ => coordProd ((gl2PresentedToGL2 (evalAlt (a :: tail))).val *ᵥ v) ≤ -2)
  | none, [], _ =>
    ⟨![1, -1], Or.inr rfl, by
      simp [coordProd, evalAlt, altElem, gl2S, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        _root_.Matrix.mul_apply]⟩
  | some d, [], _ =>
    ⟨![1, 1], Or.inl rfl, by
      simpa [evalAlt] using altElem_mulVec_coordProd.2 d ![1, 1] (by decide)⟩
  | none, b :: rest, hAlt => by
    obtain ⟨hnb, hTail⟩ := Bool.and_eq_true_iff.mp hAlt
    cases b with
    | none => simp [sameKind] at hnb
    | some d =>
      obtain ⟨v, hv, hIH⟩ := ping_pong_evalAlt (some d) rest hTail
      have hGe2 := altElem_mulVec_coordProd.1 _ hIH
      refine ⟨v, hv, ?_⟩
      rw [show (gl2PresentedToGL2 (evalAlt (none :: some d :: rest))).val *ᵥ v =
          (gl2PresentedToGL2 (altElem none)).val *ᵥ
            ((gl2PresentedToGL2 (evalAlt (some d :: rest))).val *ᵥ v) by
        simp [evalAlt, _root_.Matrix.mulVec_mulVec]]
      refine ⟨by omega, ?_⟩
      rcases hv with rfl | rfl <;> [rw [coordProd_one_one]; rw [coordProd_one_neg_one]] <;> omega
  | some d, b :: rest, hAlt => by
    obtain ⟨hnb, hTail⟩ := Bool.and_eq_true_iff.mp hAlt
    cases b with
    | some _ => simp [sameKind] at hnb
    | none =>
      obtain ⟨v, hv, hGe1, _⟩ := ping_pong_evalAlt none rest hTail
      refine ⟨v, hv, ?_⟩
      rw [show (gl2PresentedToGL2 (evalAlt (some d :: none :: rest))).val *ᵥ v =
          (gl2PresentedToGL2 (altElem (some d))).val *ᵥ
            ((gl2PresentedToGL2 (evalAlt (none :: rest))).val *ᵥ v) by
        simp [evalAlt, _root_.Matrix.mulVec_mulVec]]
      exact altElem_mulVec_coordProd.2 d _ hGe1

/-- Injectivity of `PaperLib.Matrix.GeneralLinearGroup.gl2PresentedToGL2`. -/
theorem injective_gl2PresentedToGL2 : Function.Injective gl2PresentedToGL2 := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx; rw [MonoidHom.mem_ker] at hx
  have hxOrient : x ∈ gl2OrientSubgroup := by
    rcases mem_gl2OrientSubgroup_or_mul_gl2R1 x with h | h; · exact h
    exfalso; have hdet := det_gl2PresentedToGL2_of_mem_orient h
    rw [map_mul, hx, one_mul, gl2PresentedToGL2_gl2R1, det_r1GL] at hdet
    exact absurd (congrArg Units.val hdet) (by decide)
  obtain ⟨ε, L, hAlt, rfl⟩ := exists_alt_of_mem_orient hxOrient
  cases L with
  | nil =>
    simp only [evalAlt, List.map_nil, List.prod_nil, mul_one] at hx ⊢
    cases ε; · rfl
    exfalso; rw [zPow_true, gl2PresentedToGL2_gl2Z] at hx
    have h00 := congrArg (fun M : GL (Fin 2) ℤ ↦ M.val 0 0) hx; simp at h00
  | cons a tail =>
    exfalso; obtain ⟨v, hv, hPP⟩ := ping_pong_evalAlt a tail hAlt
    have hSame : coordProd ((gl2PresentedToGL2 (evalAlt (a :: tail))).val *ᵥ v) = coordProd v := by
      cases ε
      · simp only [zPow_false, one_mul] at hx; rw [hx, Units.val_one, _root_.Matrix.one_mulVec]
      · simp only [zPow_true, map_mul, gl2PresentedToGL2_gl2Z] at hx
        have hEq : (gl2PresentedToGL2 (evalAlt (a :: tail))).val = -1 := by
          have hmul := congrArg (_root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℤˣ) * ·) hx
          have hsq : _root_.Matrix.GeneralLinearGroup.scalar (Fin 2)
            (-1 : ℤˣ) * _root_.Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℤˣ) = 1 := by
            rw [← map_mul]; decide
          rw [← mul_assoc, hsq, one_mul, mul_one] at hmul; rw [hmul,
            _root_.Matrix.GeneralLinearGroup.coe_scalar]
          ext i j; fin_cases i <;> fin_cases j <;> decide
        rw [hEq, _root_.Matrix.neg_mulVec, _root_.Matrix.one_mulVec]; simp [coordProd]
    cases a with
    | none => exact (ne_of_lt hPP.2) hSame.symm
    | some _ =>
      change coordProd ((gl2PresentedToGL2 (evalAlt _)).val *ᵥ v) ≤ -2 at hPP
      rw [hSame] at hPP
      rcases hv with rfl | rfl
      · rw [coordProd_one_one] at hPP; omega
      · rw [coordProd_one_neg_one] at hPP; omega

end Injectivity

/-- Bijectivity of the Coxeter–Moser presentation homomorphism `gl2PresentedToGL2`. -/
theorem bijective_gl2PresentedToGL2 : Function.Bijective gl2PresentedToGL2 :=
  ⟨injective_gl2PresentedToGL2, surjective_gl2PresentedToGL2⟩

/-- Canonical Coxeter–Moser group isomorphism `GL2Presented ≃* GL (Fin 2) ℤ` sending `gl2R1 ↦ r1GL`,
`gl2R2 ↦ r2GL`, and `gl2R3 ↦ r3GL`. -/
noncomputable def gl2PresentedEquivGL2 : GL2Presented ≃* GL (Fin 2) ℤ :=
  MulEquiv.ofBijective gl2PresentedToGL2 bijective_gl2PresentedToGL2

@[simp] theorem coe_gl2PresentedEquivGL2_toMonoidHom :
    (gl2PresentedEquivGL2 : GL2Presented →* GL (Fin 2) ℤ) = gl2PresentedToGL2 := by rfl

/-- Applying `PaperLib.Matrix.GeneralLinearGroup.gl2PresentedEquivGL2` agrees with
`gl2PresentedToGL2`. -/
theorem gl2PresentedEquivGL2_apply (x : GL2Presented) :
    gl2PresentedEquivGL2 x = gl2PresentedToGL2 x := by rfl

@[simp, grind =] theorem gl2PresentedEquivGL2_gl2R1 : gl2PresentedEquivGL2 gl2R1 = r1GL :=
  gl2PresentedToGL2_gl2R1

@[simp, grind =] theorem gl2PresentedEquivGL2_gl2R2 : gl2PresentedEquivGL2 gl2R2 = r2GL :=
  gl2PresentedToGL2_gl2R2

@[simp, grind =] theorem gl2PresentedEquivGL2_gl2R3 : gl2PresentedEquivGL2 gl2R3 = r3GL :=
  gl2PresentedToGL2_gl2R3

@[simp, grind =] theorem gl2PresentedEquivGL2_of_zero :
    gl2PresentedEquivGL2 (_root_.PresentedGroup.of (rels := gl2Relators) 0) = r1GL :=
  gl2PresentedToGL2_of_zero

@[simp, grind =] theorem gl2PresentedEquivGL2_of_one :
    gl2PresentedEquivGL2 (_root_.PresentedGroup.of (rels := gl2Relators) 1) = r2GL :=
  gl2PresentedToGL2_of_one

@[simp, grind =] theorem gl2PresentedEquivGL2_of_two :
    gl2PresentedEquivGL2 (_root_.PresentedGroup.of (rels := gl2Relators) 2) = r3GL :=
  gl2PresentedToGL2_of_two

@[simp, grind =] theorem gl2PresentedEquivGL2_symm_r1GL : gl2PresentedEquivGL2.symm r1GL = gl2R1 :=
  gl2PresentedEquivGL2.injective (by simp)

@[simp, grind =] theorem gl2PresentedEquivGL2_symm_r2GL : gl2PresentedEquivGL2.symm r2GL = gl2R2 :=
  gl2PresentedEquivGL2.injective (by simp)

@[simp, grind =] theorem gl2PresentedEquivGL2_symm_r3GL : gl2PresentedEquivGL2.symm r3GL = gl2R3 :=
  gl2PresentedEquivGL2.injective (by simp)

/-- $\mathrm{GL}_2(\mathbb{Z})$ is finitely presented via its Coxeter–Moser presentation. -/
scoped instance instIsFinitelyPresentedGL2Int : Group.IsFinitelyPresented (GL (Fin 2) ℤ) :=
  Group.IsFinitelyPresented.equiv gl2PresentedEquivGL2

/-- Group homomorphisms out of `GL (Fin 2) ℤ` are uniquely determined by their values on `r1GL`,
`r2GL`, and `r3GL`. -/
theorem gl2_hom_ext {G : Type*} [Group G] {φ ψ : GL (Fin 2) ℤ →* G}
    (h1 : φ r1GL = ψ r1GL) (h2 : φ r2GL = ψ r2GL) (h3 : φ r3GL = ψ r3GL) : φ = ψ := by
  have hcomp : φ.comp gl2PresentedToGL2 = ψ.comp gl2PresentedToGL2 := by ext <;> simp [h1, h2, h3]
  ext g; obtain ⟨w, rfl⟩ := surjective_gl2PresentedToGL2 g; exact DFunLike.congr_fun hcomp w

/-- Universal bijection between group homomorphisms `GL (Fin 2) ℤ →* G` and triples
`(r₁, r₂, r₃) : G × G × G` satisfying `IsGL2CoxeterMoserTriple`. -/
noncomputable def gl2HomEquiv (G : Type*) [Group G] :
    (GL (Fin 2) ℤ →* G) ≃ {t : G × G × G // IsGL2CoxeterMoserTriple t.1 t.2.1 t.2.2} where
  toFun φ := ⟨(φ r1GL, φ r2GL, φ r3GL), isGL2CoxeterMoserTriple_rGL.map φ⟩
  invFun t := ((gl2PresentedHomEquiv G).symm t).comp gl2PresentedEquivGL2.symm.toMonoidHom
  left_inv φ := gl2_hom_ext (by simp) (by simp) (by simp)
  right_inv t := by apply Subtype.ext; rcases t with ⟨⟨r₁, r₂, r₃⟩, ht⟩; simp

@[simp, grind =] theorem gl2HomEquiv_apply {G : Type*} [Group G] (φ : GL (Fin 2) ℤ →* G) :
    (gl2HomEquiv G φ).1 = (φ r1GL, φ r2GL, φ r3GL) := by rfl

@[simp, grind =] theorem gl2HomEquiv_symm_apply_r1GL {G : Type*} [Group G]
    (t : {t : G × G × G // IsGL2CoxeterMoserTriple t.1 t.2.1 t.2.2}) :
    (gl2HomEquiv G).symm t r1GL = t.1.1 := by simp [gl2HomEquiv]

@[simp, grind =] theorem gl2HomEquiv_symm_apply_r2GL {G : Type*} [Group G]
    (t : {t : G × G × G // IsGL2CoxeterMoserTriple t.1 t.2.1 t.2.2}) :
    (gl2HomEquiv G).symm t r2GL = t.1.2.1 := by simp [gl2HomEquiv]

@[simp, grind =] theorem gl2HomEquiv_symm_apply_r3GL {G : Type*} [Group G]
    (t : {t : G × G × G // IsGL2CoxeterMoserTriple t.1 t.2.1 t.2.2}) :
    (gl2HomEquiv G).symm t r3GL = t.1.2.2 := by simp [gl2HomEquiv]

/-! ### Part 2: $\mathrm{GL}_2(\mathbb{Z})$ vector orbit classification -/

private lemma gcd_dvd_mulVec (A : _root_.Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    Int.gcd (v 0) (v 1) ∣ Int.gcd ((A *ᵥ v) 0) ((A *ᵥ v) 1) := by
  rw [← Int.ofNat_dvd]; refine Int.dvd_coe_gcd ?_ ?_ <;> (
    simp only [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _))

/-- Action by any matrix in $\mathrm{GL}_2(\mathbb{Z})$ preserves the greatest common divisor of the
two coordinates of an integer column vector. -/
@[simp, grind =] theorem gcd_gl2_mulVec (G : GL (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    Int.gcd ((G.val *ᵥ v) 0) ((G.val *ᵥ v) 1) = Int.gcd (v 0) (v 1) := by
  refine Nat.dvd_antisymm ?_ (gcd_dvd_mulVec G.val v)
  have hInv : (G⁻¹).val *ᵥ (G.val *ᵥ v) = v := by
    rw [_root_.Matrix.mulVec_mulVec, Units.inv_mul, _root_.Matrix.one_mulVec]
  simpa [hInv] using gcd_dvd_mulVec (G⁻¹).val (G.val *ᵥ v)

private lemma exists_gl2_det_one_mulVec_eq_gcd_vec (v : Fin 2 → ℤ) :
    ∃ G : GL (Fin 2) ℤ, G.det = 1 ∧ G.val *ᵥ v = ![(Int.gcd (v 0) (v 1) : ℤ), 0] := by
  by_cases hg0 : Int.gcd (v 0) (v 1) = 0
  · obtain ⟨hv0, hv1⟩ := Int.gcd_eq_zero_iff.mp hg0
    exact ⟨1, map_one _, by ext i; fin_cases i <;> simp [hv0, hv1]⟩
  · let g : ℤ := (Int.gcd (v 0) (v 1) : ℤ)
    obtain ⟨a₀, ha₀⟩ := Int.gcd_dvd_left (v 0) (v 1)
    obtain ⟨b₀, hb₀⟩ := Int.gcd_dvd_right (v 0) (v 1)
    let p : ℤ := Int.gcdA (v 0) (v 1); let q : ℤ := Int.gcdB (v 0) (v 1)
    have hbez : p * a₀ - q * (-b₀) = 1 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg0) <| by
      rw [show g * (p * a₀ - q * (-b₀)) = v 0 * p + v 1 * q by
          change v 0 = g * a₀ at ha₀; change v 1 = g * b₀ at hb₀
          linear_combination -p * ha₀ - q * hb₀,
        ← Int.gcd_eq_gcd_ab (v 0) (v 1), mul_one]
    let G : GL (Fin 2) ℤ := mkGL2 p q (-b₀) a₀ 1 hbez (one_pow 2)
    refine ⟨G, Units.ext (by simp only [_root_.Matrix.GeneralLinearGroup.val_det_apply,
      Units.val_one, G, mkGL2, _root_.Matrix.det_fin_two,
      mat2_00, mat2_01, mat2_10, mat2_11]; linear_combination hbez), ?_⟩
    ext i; fin_cases i
    · simp only [G, mkGL2, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      mat2_00, mat2_01, _root_.Matrix.cons_val_zero]
      linear_combination (Int.gcd_eq_gcd_ab (v 0) (v 1)).symm
    · simp only [G, mkGL2, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, mat2_10,
        mat2_11, _root_.Matrix.cons_val_one,
          _root_.Matrix.cons_val_zero]; linear_combination -b₀ * ha₀ + a₀ * hb₀

/-- Two vectors $v, w \in \mathbb{Z}^2$ lie in the same orbit of $\mathrm{SL}_2(\mathbb{Z})$ if and
only if $\gcd(v_0, v_1) = \gcd(w_0, w_1)$. -/
theorem exists_gl2_det_one_mulVec_eq_iff (v w : Fin 2 → ℤ) :
    (∃ G : GL (Fin 2) ℤ, G.det = 1 ∧ G.val *ᵥ v = w) ↔ Int.gcd (v 0) (v 1) = Int.gcd (w 0) (w 1) :=
  ⟨fun ⟨G, _, hG⟩ ↦ by rw [← hG, gcd_gl2_mulVec], fun hgcd ↦ by
    obtain ⟨G₁, hdet₁, hG₁⟩ := exists_gl2_det_one_mulVec_eq_gcd_vec v
    obtain ⟨G₂, hdet₂, hG₂⟩ := exists_gl2_det_one_mulVec_eq_gcd_vec w
    refine ⟨G₂⁻¹ * G₁, by rw [map_mul, map_inv, hdet₁, hdet₂, inv_one, one_mul], ?_⟩
    rw [Units.val_mul, ← _root_.Matrix.mulVec_mulVec, hG₁, hgcd, ← hG₂, _root_.Matrix.mulVec_mulVec,
      Units.inv_mul, _root_.Matrix.one_mulVec]⟩

/-- Two vectors $v, w \in \mathbb{Z}^2$ lie in the same $\mathrm{GL}_2(\mathbb{Z})$-orbit if and
only if $\gcd(v_0, v_1) = \gcd(w_0, w_1)$. -/
theorem exists_gl2_mulVec_eq_iff (v w : Fin 2 → ℤ) :
    (∃ G : GL (Fin 2) ℤ, G.val *ᵥ v = w) ↔ Int.gcd (v 0) (v 1) = Int.gcd (w 0) (w 1) :=
  ⟨fun ⟨G, hG⟩ ↦ by rw [← hG, gcd_gl2_mulVec], fun hgcd ↦
    let ⟨G, _, hG⟩ := (exists_gl2_det_one_mulVec_eq_iff v w).mpr hgcd; ⟨G, hG⟩⟩

/-! ### Part 3: Goeritz $4 \times 4$ block matrices $\mathrm{diag}(C, (C^{-1})^{\mathsf{T}})$ -/

/-- The split quadratic pairing $v_0 v_2 + v_1 v_3$ on $\mathbb{Z}^4$, equal to $a b + x y$ on
$v = ![a, x, b, y]$. -/
def splitProductVec (v : Fin 4 → ℤ) : ℤ := v 0 * v 2 + v 1 * v 3

/-- Definitional unfolding of `PaperLib.Matrix.GeneralLinearGroup.splitProductVec`. -/
theorem splitProductVec_def (v : Fin 4 → ℤ) : splitProductVec v = v 0 * v 2 + v 1 * v 3 := by rfl

@[simp, grind =] theorem splitProductVec_vec4 (a x b y : ℤ) :
    splitProductVec ![a, x, b, y] = a * b + x * y := by rfl

@[simp, grind =] theorem splitProductVec_zero : splitProductVec 0 = 0 := by simp [splitProductVec]

@[simp, grind =] theorem splitProductVec_neg (v : Fin 4 → ℤ) :
    splitProductVec (-v) = splitProductVec v := by simp [splitProductVec]

/-- The standard symplectic form $u_0 v_2 - u_2 v_0 + u_1 v_3 - u_3 v_1$ on $\mathbb{Z}^4$. -/
def symplecticFormVec (u v : Fin 4 → ℤ) : ℤ := u 0 * v 2 - u 2 * v 0 + u 1 * v 3 - u 3 * v 1

/-- Definitional unfolding of `PaperLib.Matrix.GeneralLinearGroup.symplecticFormVec`. -/
theorem symplecticFormVec_def (u v : Fin 4 → ℤ) :
    symplecticFormVec u v = u 0 * v 2 - u 2 * v 0 + u 1 * v 3 - u 3 * v 1 := by rfl

@[simp, grind =] theorem symplecticFormVec_self (v : Fin 4 → ℤ) : symplecticFormVec v v = 0 := by
  simp only [symplecticFormVec]; ring

theorem symplecticFormVec_swap (u v : Fin 4 → ℤ) :
    symplecticFormVec u v = -symplecticFormVec v u := by simp only [symplecticFormVec]; ring

private def blockDiagMat4 (A B : _root_.Matrix (Fin 2) (Fin 2) ℤ) : _root_.Matrix (Fin 4)
    (Fin 4) ℤ :=
  _root_.Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then A 0 0 else if j = 1 then A 0 1 else 0)
    else if i = 1 then (if j = 0 then A 1 0 else if j = 1 then A 1 1 else 0)
    else if i = 2 then (if j = 2 then B 0 0 else if j = 3 then B 0 1 else 0)
    else (if j = 2 then B 1 0 else if j = 3 then B 1 1 else 0)

private lemma blockDiagMat4_one : blockDiagMat4 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma blockDiagMat4_mul (A₁ A₂ B₁ B₂ : _root_.Matrix (Fin 2) (Fin 2) ℤ) :
    blockDiagMat4 (A₁ * A₂) (B₁ * B₂) = blockDiagMat4 A₁ B₁ * blockDiagMat4 A₂ B₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockDiagMat4, _root_.Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]

/-- The $4 \times 4$ Goeritz block matrix $\mathrm{diag}(C, (C^{-1})^{\mathsf{T}}) \in
\mathrm{GL}_4(\mathbb{Z})$ associated to $C \in \mathrm{GL}_2(\mathbb{Z})$. -/
def goeritzBlock (C : GL (Fin 2) ℤ) : GL (Fin 4) ℤ :=
  ⟨blockDiagMat4 C.val ((C⁻¹).val)ᵀ, blockDiagMat4 (C⁻¹).val (C.val)ᵀ,
    by rw [← blockDiagMat4_mul, ← _root_.Matrix.transpose_mul, Units.mul_inv,
      _root_.Matrix.transpose_one,
      blockDiagMat4_one],
    by rw [← blockDiagMat4_mul, ← _root_.Matrix.transpose_mul, Units.inv_mul,
      _root_.Matrix.transpose_one,
      blockDiagMat4_one]⟩

/-- Definitional entry formula for `PaperLib.Matrix.GeneralLinearGroup.goeritzBlock`. -/
theorem goeritzBlock_def (C : GL (Fin 2) ℤ) :
    (goeritzBlock C).val =
      _root_.Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then C.val 0 0 else if j = 1 then C.val 0 1 else 0)
        else if i = 1 then (if j = 0 then C.val 1 0 else if j = 1 then C.val 1 1 else 0)
        else if i = 2 then (if j = 2 then (C⁻¹).val 0 0 else if j = 3 then (C⁻¹).val 1 0 else 0)
        else (if j = 2 then (C⁻¹).val 0 1 else if j = 3 then (C⁻¹).val 1 1 else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [goeritzBlock, blockDiagMat4]

@[simp, grind =] theorem goeritzBlock_one : goeritzBlock 1 = 1 := Units.ext blockDiagMat4_one

@[simp, grind =] theorem goeritzBlock_mul (C₁ C₂ : GL (Fin 2) ℤ) :
    goeritzBlock (C₁ * C₂) = goeritzBlock C₁ * goeritzBlock C₂ := by
  apply Units.ext; have hinv : (C₁ * C₂)⁻¹ = C₂⁻¹ * C₁⁻¹ := by group
  change blockDiagMat4 (C₁ * C₂).val (((C₁ * C₂)⁻¹).val)ᵀ = _
  rw [hinv, Units.val_mul, Units.val_mul, _root_.Matrix.transpose_mul, blockDiagMat4_mul]; rfl

/-- The Goeritz block embedding `C ↦ goeritzBlock C` bundled as an injective group homomorphism
`GL (Fin 2) ℤ →* GL (Fin 4) ℤ`. -/
def goeritzBlockHom : GL (Fin 2) ℤ →* GL (Fin 4) ℤ :=
  ⟨⟨goeritzBlock, goeritzBlock_one⟩, goeritzBlock_mul⟩

/-- Definitional unfolding of `PaperLib.Matrix.GeneralLinearGroup.goeritzBlockHom`. -/
theorem goeritzBlockHom_def : ⇑goeritzBlockHom = goeritzBlock := by rfl

@[simp, grind =] theorem goeritzBlockHom_apply (C : GL (Fin 2) ℤ) :
    goeritzBlockHom C = goeritzBlock C := by rfl

@[simp, grind =] theorem goeritzBlock_inv (C : GL (Fin 2) ℤ) :
    goeritzBlock C⁻¹ = (goeritzBlock C)⁻¹ := map_inv goeritzBlockHom C

/-- `PaperLib.Matrix.GeneralLinearGroup.goeritzBlock` is injective. -/
theorem injective_goeritzBlock : Function.Injective goeritzBlock := fun _ _ h ↦ by
  ext i j; fin_cases i <;> fin_cases j <;>
    [exact congrArg (fun M : GL (Fin 4) ℤ ↦ M.val 0 0) h;
     exact congrArg (fun M : GL (Fin 4) ℤ ↦ M.val 0 1) h;
     exact congrArg (fun M : GL (Fin 4) ℤ ↦ M.val 1 0) h;
     exact congrArg (fun M : GL (Fin 4) ℤ ↦ M.val 1 1) h]

/-- `PaperLib.Matrix.GeneralLinearGroup.goeritzBlockHom` is injective. -/
theorem injective_goeritzBlockHom : Function.Injective goeritzBlockHom := injective_goeritzBlock

@[simp, grind =] theorem goeritzBlock_mulVec_zero (C : GL (Fin 2) ℤ) (v : Fin 4 → ℤ) :
    ((goeritzBlock C).val *ᵥ v) 0 = C.val 0 0 * v 0 + C.val 0 1 * v 1 := by
  simp [goeritzBlock, blockDiagMat4, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp, grind =] theorem goeritzBlock_mulVec_one (C : GL (Fin 2) ℤ) (v : Fin 4 → ℤ) :
    ((goeritzBlock C).val *ᵥ v) 1 = C.val 1 0 * v 0 + C.val 1 1 * v 1 := by
  simp [goeritzBlock, blockDiagMat4, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp, grind =] theorem goeritzBlock_mulVec_two (C : GL (Fin 2) ℤ) (v : Fin 4 → ℤ) :
    ((goeritzBlock C).val *ᵥ v) 2 = (C⁻¹).val 0 0 * v 2 + (C⁻¹).val 1 0 * v 3 := by
  simp [goeritzBlock, blockDiagMat4, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp, grind =] theorem goeritzBlock_mulVec_three (C : GL (Fin 2) ℤ) (v : Fin 4 → ℤ) :
    ((goeritzBlock C).val *ᵥ v) 3 = (C⁻¹).val 0 1 * v 2 + (C⁻¹).val 1 1 * v 3 := by
  simp [goeritzBlock, blockDiagMat4, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp, grind =] theorem det_goeritzBlock (C : GL (Fin 2) ℤ) : (goeritzBlock C).det = 1 :=
  DFunLike.congr_fun (gl2_hom_ext (φ :=
    _root_.Matrix.GeneralLinearGroup.det.comp goeritzBlockHom) (ψ := 1)
    (by ext; decide) (by ext; decide) (by ext; decide)) C

private lemma top_dot_bot_goeritzBlock_mulVec (C : GL (Fin 2) ℤ) (u v : Fin 4 → ℤ) :
    ((goeritzBlock C).val *ᵥ u) 0 * ((goeritzBlock C).val *ᵥ v) 2 +
      ((goeritzBlock C).val *ᵥ u) 1 * ((goeritzBlock C).val *ᵥ v) 3 =
    u 0 * v 2 + u 1 * v 3 := by
  have h00 : ((C⁻¹).val * C.val) 0 0 = 1 := by rw [Units.inv_mul]; rfl
  have h01 : ((C⁻¹).val * C.val) 0 1 = 0 := by rw [Units.inv_mul]; rfl
  have h10 : ((C⁻¹).val * C.val) 1 0 = 0 := by rw [Units.inv_mul]; rfl
  have h11 : ((C⁻¹).val * C.val) 1 1 = 1 := by rw [Units.inv_mul]; rfl
  simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  simp only [goeritzBlock_mulVec_zero, goeritzBlock_mulVec_one, goeritzBlock_mulVec_two,
    goeritzBlock_mulVec_three]
  linear_combination u 0 * v 2 * h00 + u 1 * v 2 * h01 + u 0 * v 3 * h10 + u 1 * v 3 * h11

/-- Every Goeritz block matrix preserves `splitProductVec`. -/
@[simp, grind =] theorem splitProductVec_goeritzBlock_mulVec (C : GL (Fin 2) ℤ) (v : Fin 4 → ℤ) :
    splitProductVec ((goeritzBlock C).val *ᵥ v) = splitProductVec v :=
  top_dot_bot_goeritzBlock_mulVec C v v

/-- Every Goeritz block matrix preserves the standard symplectic form `symplecticFormVec`. -/
@[simp, grind =] theorem symplecticFormVec_goeritzBlock_mulVec (C : GL (Fin 2) ℤ)
    (u v : Fin 4 → ℤ) :
    symplecticFormVec ((goeritzBlock C).val *ᵥ u) ((goeritzBlock C).val *ᵥ v) =
      symplecticFormVec u v := by
  have h1 := top_dot_bot_goeritzBlock_mulVec C u v
  have h2 := top_dot_bot_goeritzBlock_mulVec C v u
  simp only [symplecticFormVec]; linear_combination h1 - h2

private lemma gl2_det_sq_eq_one (C : GL (Fin 2) ℤ) : (C.det : ℤ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or C.det with h | h <;> rw [h] <;> decide

private lemma gl2_inv_entries (C : GL (Fin 2) ℤ) :
    (C⁻¹).val 0 0 = (C.det : ℤ) * C.val 1 1 ∧ (C⁻¹).val 0 1 = -(C.det : ℤ) * C.val 0 1 ∧
      (C⁻¹).val 1 0 = -(C.det : ℤ) * C.val 1 0 ∧ (C⁻¹).val 1 1 = (C.det : ℤ) * C.val 0 0 := by
  let C' : GL (Fin 2) ℤ := mkGL2 (C.val 0 0) (C.val 0 1) (C.val 1 0) (C.val 1 1) (C.det : ℤ)
    (by rw [← _root_.Matrix.det_fin_two]; rfl) (gl2_det_sq_eq_one C)
  have hCC' : C = C' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [congrArg (fun X : GL (Fin 2) ℤ ↦ (X⁻¹).val) hCC']; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit integer-scaled entry formulas for any $C \in \mathrm{GL}_2(\mathbb{Z})$ whose Goeritz
block matrix maps $v \in \mathbb{Z}^4$ to $w \in \mathbb{Z}^4$. -/
theorem mul_goeritzBlock_entry_eq {C : GL (Fin 2) ℤ} {v w : Fin 4 → ℤ}
    (h : (goeritzBlock C).val *ᵥ v = w) :
    splitProductVec v * C.val 0 0 = w 0 * v 2 + (C.det : ℤ) * v 1 * w 3 ∧
      splitProductVec v * C.val 0 1 = w 0 * v 3 - (C.det : ℤ) * v 0 * w 3 ∧
      splitProductVec v * C.val 1 0 = v 2 * w 1 - (C.det : ℤ) * v 1 * w 2 ∧
      splitProductVec v * C.val 1 1 = w 1 * v 3 + (C.det : ℤ) * v 0 * w 2 := by
  obtain ⟨hi00, hi01, hi10, hi11⟩ := gl2_inv_entries C
  have hd2 : (C.det : ℤ) ^ 2 = 1 := gl2_det_sq_eq_one C
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  rw [goeritzBlock_mulVec_zero] at h0; rw [goeritzBlock_mulVec_one] at h1
  rw [goeritzBlock_mulVec_two, hi00, hi10] at h2; rw [goeritzBlock_mulVec_three, hi01, hi11] at h3
  simp only [splitProductVec]
  exact ⟨by linear_combination v 2 * h0 + (C.det : ℤ) * v 1 * h3 +
      (v 1 * v 2 * C.val 0 1 - v 1 * v 3 * C.val 0 0) * hd2,
    by linear_combination v 3 * h0 - (C.det : ℤ) * v 0 * h3 +
      (v 0 * v 3 * C.val 0 0 - v 0 * v 2 * C.val 0 1) * hd2,
    by linear_combination v 2 * h1 - (C.det : ℤ) * v 1 * h2 +
      (v 1 * v 2 * C.val 1 1 - v 1 * v 3 * C.val 1 0) * hd2,
    by linear_combination v 3 * h1 + (C.det : ℤ) * v 0 * h2 +
      (v 0 * v 3 * C.val 1 0 - v 0 * v 2 * C.val 1 1) * hd2⟩

/-- Explicit rational entry formulas in $\mathbb{Q}$ for $C \in \mathrm{GL}_2(\mathbb{Z})$ when
$\mathrm{goeritzBlock}(C)$ sends $![a, x, b, y]$ to $![a', x', b', y']$ and $a b + x y \ne 0$. -/
theorem ratCast_goeritzBlock_entry_eq {C : GL (Fin 2) ℤ} {a x b y a' x' b' y' : ℤ}
    (hs₀ : a * b + x * y ≠ 0)
    (h : (goeritzBlock C).val *ᵥ ![a, x, b, y] = ![a', x', b', y']) :
    (C.val 0 0 : ℚ) = (a' * b + (C.det : ℤ) * x * y' : ℚ) / (a * b + x * y : ℚ) ∧
      (C.val 0 1 : ℚ) = (a' * y - (C.det : ℤ) * a * y' : ℚ) / (a * b + x * y : ℚ) ∧
      (C.val 1 0 : ℚ) = (b * x' - (C.det : ℤ) * x * b' : ℚ) / (a * b + x * y : ℚ) ∧
      (C.val 1 1 : ℚ) = (x' * y + (C.det : ℤ) * a * b' : ℚ) / (a * b + x * y : ℚ) := by
  have hsQ : (a * b + x * y : ℚ) ≠ 0 := by exact_mod_cast hs₀
  obtain ⟨e00, e01, e10, e11⟩ := mul_goeritzBlock_entry_eq h
  simp only [splitProductVec_vec4, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_two,
    _root_.Matrix.cons_val_three, _root_.Matrix.head_cons,
      _root_.Matrix.tail_cons] at e00 e01 e10 e11
  exact ⟨by rw [eq_div_iff hsQ, mul_comm]; exact_mod_cast e00,
    by rw [eq_div_iff hsQ, mul_comm]; exact_mod_cast e01,
    by rw [eq_div_iff hsQ, mul_comm]; exact_mod_cast e10,
    by rw [eq_div_iff hsQ, mul_comm]; exact_mod_cast e11⟩

/-- When $\mathrm{splitProductVec}(v) \ne 0$, at most one $C \in \mathrm{GL}_2(\mathbb{Z})$ of a
given determinant $\det(C)$ satisfies $\mathrm{goeritzBlock}(C) v = w$. -/
theorem unique_goeritzBlock_of_det_eq {v w : Fin 4 → ℤ} (hv : splitProductVec v ≠ 0)
    {C₁ C₂ : GL (Fin 2) ℤ} (hd : C₁.det = C₂.det)
    (h₁ : (goeritzBlock C₁).val *ᵥ v = w) (h₂ : (goeritzBlock C₂).val *ᵥ v = w) : C₁ = C₂ := by
  obtain ⟨a00, a01, a10, a11⟩ := mul_goeritzBlock_entry_eq h₁
  obtain ⟨b00, b01, b10, b11⟩ := mul_goeritzBlock_entry_eq h₂; rw [hd] at a00 a01 a10 a11
  ext i j; fin_cases i <;> fin_cases j <;>
    [exact mul_left_cancel₀ hv (a00.trans b00.symm);
     exact mul_left_cancel₀ hv (a01.trans b01.symm);
     exact mul_left_cancel₀ hv (a10.trans b10.symm);
     exact mul_left_cancel₀ hv (a11.trans b11.symm)]

private lemma det_mapsTo_and_injOn {v w : Fin 4 → ℤ} (hv : splitProductVec v ≠ 0) :
    Set.MapsTo (fun C : GL (Fin 2) ℤ ↦ (C.det : ℤ))
        {C : GL (Fin 2) ℤ | (goeritzBlock C).val *ᵥ v = w} ({1, -1} : Set ℤ) ∧
      Set.InjOn (fun C : GL (Fin 2) ℤ ↦ (C.det : ℤ))
        {C : GL (Fin 2) ℤ | (goeritzBlock C).val *ᵥ v = w} := by
  refine ⟨fun C _ ↦ ?_, fun _ h₁ _ h₂ hd ↦ unique_goeritzBlock_of_det_eq hv (Units.ext hd) h₁ h₂⟩
  rcases Int.units_eq_one_or C.det with h | h
  · exact Set.mem_insert_iff.mpr (Or.inl (congrArg Units.val h))
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (congrArg Units.val h)))

/-- When $\mathrm{splitProductVec}(v) \ne 0$, the set of $C \in \mathrm{GL}_2(\mathbb{Z})$ mapping
$v$ to $w$ via `goeritzBlock` is finite. -/
theorem finite_setOf_goeritzBlock_mulVec_eq {v w : Fin 4 → ℤ} (hv : splitProductVec v ≠ 0) :
    {C : GL (Fin 2) ℤ | (goeritzBlock C).val *ᵥ v = w}.Finite := by
  obtain ⟨hMaps, hInj⟩ := det_mapsTo_and_injOn (w := w) hv
  exact Set.Finite.of_injOn hMaps hInj ((Set.finite_singleton (-1)).insert 1)

/-- When $\mathrm{splitProductVec}(v) \ne 0$, at most two matrices $C \in \mathrm{GL}_2(\mathbb{Z})$
satisfy $\mathrm{goeritzBlock}(C) v = w$. -/
theorem ncard_setOf_goeritzBlock_mulVec_eq_le_two {v w : Fin 4 → ℤ}
    (hv : splitProductVec v ≠ 0) :
    {C : GL (Fin 2) ℤ | (goeritzBlock C).val *ᵥ v = w}.ncard ≤ 2 := by
  obtain ⟨hMaps, hInj⟩ := det_mapsTo_and_injOn (w := w) hv
  exact hInj.ncard_image.symm.trans_le <|
    (Set.ncard_le_ncard hMaps.image_subset ((Set.finite_singleton (-1)).insert 1)).trans <|
      (Set.ncard_insert_le 1 {-1}).trans (by simp)

private lemma exists_goeritzBlock_of_det_sign_iff {a x b y a' x' b' y' : ℤ} (d : ℤˣ)
    (hs₀ : a * b + x * y ≠ 0) :
    (∃ C : GL (Fin 2) ℤ,
        C.det = d ∧ (goeritzBlock C).val *ᵥ ![a, x, b, y] = ![a', x', b', y']) ↔
      a * b + x * y = a' * b' + x' * y' ∧
        a * b + x * y ∣ a' * b + (d : ℤ) * x * y' ∧ a * b + x * y ∣ a' * y - (d : ℤ) * a * y' ∧
        a * b + x * y ∣ b * x' - (d : ℤ) * x * b' ∧ a * b + x * y ∣ x' * y + (d : ℤ) * a * b' := by
  have hd2 : (d : ℤ) ^ 2 = 1 := by rcases Int.units_eq_one_or d with h | h <;> rw [h] <;> decide
  constructor
  · rintro ⟨C, rfl, hC⟩
    have hs := splitProductVec_goeritzBlock_mulVec C ![a, x, b, y]
    rw [hC, splitProductVec_vec4, splitProductVec_vec4] at hs
    obtain ⟨e00, e01, e10, e11⟩ := mul_goeritzBlock_entry_eq hC
    simp only [splitProductVec_vec4, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
      _root_.Matrix.cons_val_two, _root_.Matrix.cons_val_three, _root_.Matrix.head_cons,
      _root_.Matrix.tail_cons] at e00 e01 e10 e11
    exact ⟨hs.symm, ⟨C.val 0 0, e00.symm⟩, ⟨C.val 0 1, e01.symm⟩,
      ⟨C.val 1 0, e10.symm⟩, ⟨C.val 1 1, e11.symm⟩⟩
  · rintro ⟨hsp, ⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, ⟨s, hs⟩⟩
    set s₀ : ℤ := a * b + x * y
    have hdet_psqr : p * s - q * r = (d : ℤ) := mul_left_cancel₀ (pow_ne_zero 2 hs₀) <| by
      linear_combination -(x' * y + (d : ℤ) * a * b') * hp - s₀ * p * hs +
        (b * x' - (d : ℤ) * x * b') * hq + s₀ * q * hr - (d : ℤ) * s₀ * hsp
    let C : GL (Fin 2) ℤ := mkGL2 p q r s (d : ℤ) hdet_psqr hd2
    have hCdet : C.det = d := Units.ext <| by
      simp only [_root_.Matrix.GeneralLinearGroup.val_det_apply, C, mkGL2,
        _root_.Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11]
      exact hdet_psqr
    have hCinv : (C⁻¹).val = mat2 ((d : ℤ) * s) (-(d : ℤ) * q) (-(d : ℤ) * r) ((d : ℤ) * p) := rfl
    refine ⟨C, hCdet, ?_⟩; ext i; fin_cases i
    · rw [Fin.zero_eta, goeritzBlock_mulVec_zero]; apply mul_left_cancel₀ hs₀
      simp only [C, mkGL2, mat2_00, mat2_01, _root_.Matrix.cons_val_zero,
        _root_.Matrix.cons_val_one]
      linear_combination -a * hp - x * hq
    · rw [Fin.mk_one, goeritzBlock_mulVec_one]; apply mul_left_cancel₀ hs₀
      simp only [C, mkGL2, mat2_10, mat2_11, _root_.Matrix.cons_val_zero,
        _root_.Matrix.cons_val_one]
      linear_combination -a * hr - x * hs
    · change ((goeritzBlock C).val *ᵥ ![a, x, b, y]) 2 = b'
      rw [goeritzBlock_mulVec_two, hCinv]; apply mul_left_cancel₀ hs₀
      simp only [mat2_00, mat2_10, _root_.Matrix.cons_val_two, _root_.Matrix.cons_val_three,
        _root_.Matrix.head_cons,
        _root_.Matrix.tail_cons]
      linear_combination -(d : ℤ) * b * hs + (d : ℤ) * y * hr + (a * b + x * y) * b' * hd2
    · change ((goeritzBlock C).val *ᵥ ![a, x, b, y]) 3 = y'
      rw [goeritzBlock_mulVec_three, hCinv]; apply mul_left_cancel₀ hs₀
      simp only [mat2_01, mat2_11, _root_.Matrix.cons_val_two, _root_.Matrix.cons_val_three,
        _root_.Matrix.head_cons,
        _root_.Matrix.tail_cons]
      linear_combination -(d : ℤ) * y * hp + (d : ℤ) * b * hq + (a * b + x * y) * y' * hd2

/-- Orientation-preserving ($\det C = 1$) Goeritz block equivalence criterion when
$a b + x y \ne 0$. -/
theorem exists_goeritzBlock_det_one_mulVec_eq_iff_of_ne_zero
    {a x b y a' x' b' y' : ℤ} (hs₀ : a * b + x * y ≠ 0) :
    (∃ C : GL (Fin 2) ℤ,
        C.det = 1 ∧ (goeritzBlock C).val *ᵥ ![a, x, b, y] = ![a', x', b', y']) ↔
      a * b + x * y = a' * b' + x' * y' ∧
        a * b + x * y ∣ a' * b + x * y' ∧ a * b + x * y ∣ a' * y - a * y' ∧
        a * b + x * y ∣ b * x' - x * b' ∧ a * b + x * y ∣ x' * y + a * b' := by
  simpa using exists_goeritzBlock_of_det_sign_iff 1 hs₀

/-- Orientation-reversing ($\det C = -1$) Goeritz block equivalence criterion when
$a b + x y \ne 0$. -/
theorem exists_goeritzBlock_det_neg_one_mulVec_eq_iff_of_ne_zero
    {a x b y a' x' b' y' : ℤ} (hs₀ : a * b + x * y ≠ 0) :
    (∃ C : GL (Fin 2) ℤ,
        C.det = -1 ∧ (goeritzBlock C).val *ᵥ ![a, x, b, y] = ![a', x', b', y']) ↔
      a * b + x * y = a' * b' + x' * y' ∧
        a * b + x * y ∣ a' * b - x * y' ∧ a * b + x * y ∣ a' * y + a * y' ∧
        a * b + x * y ∣ b * x' + x * b' ∧ a * b + x * y ∣ x' * y - a * b' := by
  simpa [sub_eq_add_neg] using exists_goeritzBlock_of_det_sign_iff (-1) hs₀

/-- Complete characterization of when a Goeritz block matrix
$\mathrm{diag}(C, (C^{-1})^{\mathsf{T}})$ sends $![a, x, b, y]$ to $![a', x', b', y']$ under
$a b + x y \ne 0$. -/
theorem exists_goeritzBlock_mulVec_eq_iff_of_ne_zero
    {a x b y a' x' b' y' : ℤ} (hs₀ : a * b + x * y ≠ 0) :
    (∃ C : GL (Fin 2) ℤ, (goeritzBlock C).val *ᵥ ![a, x, b, y] = ![a', x', b', y']) ↔
      a * b + x * y = a' * b' + x' * y' ∧ Int.gcd a x = Int.gcd a' x' ∧
        Int.gcd b y = Int.gcd b' y' ∧
        ((a * b + x * y ∣ a' * b + x * y' ∧ a * b + x * y ∣ a' * y - a * y' ∧
          a * b + x * y ∣ b * x' - x * b' ∧ a * b + x * y ∣ x' * y + a * b') ∨
         (a * b + x * y ∣ a' * b - x * y' ∧ a * b + x * y ∣ a' * y + a * y' ∧
          a * b + x * y ∣ b * x' + x * b' ∧ a * b + x * y ∣ x' * y - a * b')) := by
  constructor
  · rintro ⟨C, hC⟩
    have h0 := congrFun hC 0; have h1 := congrFun hC 1
    have h2 := congrFun hC 2; have h3 := congrFun hC 3
    rw [goeritzBlock_mulVec_zero] at h0; rw [goeritzBlock_mulVec_one] at h1
    rw [goeritzBlock_mulVec_two] at h2; rw [goeritzBlock_mulVec_three] at h3
    have hTop : C.val *ᵥ ![a, x] = ![a', x'] := by
      ext i; fin_cases i <;> simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ‹_›
    let Ct : GL (Fin 2) ℤ :=
      (_root_.Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) (C⁻¹ : GL (Fin 2) ℤ)).unop
    have hBot : Ct.val *ᵥ ![b, y] = ![b', y'] := by
      have hc00 : Ct.val 0 0 = (C⁻¹).val 0 0 := rfl; have hc01 : Ct.val 0 1 = (C⁻¹).val 1 0 := rfl
      have hc10 : Ct.val 1 0 = (C⁻¹).val 0 1 := rfl; have hc11 : Ct.val 1 1 = (C⁻¹).val 1 1 := rfl
      ext i; fin_cases i
      · simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc00, hc01] using h2
      · simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc10, hc11] using h3
    have hgcd1 := (exists_gl2_mulVec_eq_iff ![a, x] ![a', x']).mp ⟨C, hTop⟩
    have hgcd2 := (exists_gl2_mulVec_eq_iff ![b, y] ![b', y']).mp ⟨Ct, hBot⟩
    rcases Int.units_eq_one_or C.det with hd | hd
    · obtain ⟨hsp, h4⟩ := (exists_goeritzBlock_det_one_mulVec_eq_iff_of_ne_zero hs₀).mp ⟨C, hd, hC⟩
      exact ⟨hsp, hgcd1, hgcd2, Or.inl h4⟩
    · obtain ⟨hsp, h4⟩ :=
        (exists_goeritzBlock_det_neg_one_mulVec_eq_iff_of_ne_zero hs₀).mp ⟨C, hd, hC⟩
      exact ⟨hsp, hgcd1, hgcd2, Or.inr h4⟩
  · rintro ⟨hsp, _, _, h4 | h4⟩
    · obtain ⟨C, _, hC⟩ :=
        (exists_goeritzBlock_det_one_mulVec_eq_iff_of_ne_zero hs₀).mpr ⟨hsp, h4⟩; exact ⟨C, hC⟩
    · obtain ⟨C, _, hC⟩ :=
        (exists_goeritzBlock_det_neg_one_mulVec_eq_iff_of_ne_zero hs₀).mpr ⟨hsp, h4⟩; exact ⟨C, hC⟩

/-- Coordinate-tuple criterion for when $v = ![a, x, b, y]$ with $s_0 = a b + x y \ne 0$ is fixed
by an orientation-reversing ($\det C = -1$) Goeritz block matrix. -/
theorem exists_goeritzBlock_fix_det_neg_one_iff {a x b y : ℤ} (hs₀ : a * b + x * y ≠ 0) :
    (∃ C : GL (Fin 2) ℤ, C.det = -1 ∧ (goeritzBlock C).val *ᵥ ![a, x, b, y] = ![a, x, b, y]) ↔
      a * b + x * y ∣ 2 * (Int.gcd a x : ℤ) * (Int.gcd b y : ℤ) := by
  rw [exists_goeritzBlock_det_neg_one_mulVec_eq_iff_of_ne_zero hs₀]
  let s₀ : ℤ := a * b + x * y; let g₁ : ℤ := (Int.gcd a x : ℤ); let g₂ : ℤ := (Int.gcd b y : ℤ)
  constructor
  · rintro ⟨_, h4, h5, h6, h7⟩
    have h2ab : s₀ ∣ 2 * a * b := by
      rw [show 2 * a * b = s₀ + (a * b - x * y) by simp [s₀]; ring]; exact dvd_add dvd_rfl h4
    have h2xy : s₀ ∣ 2 * x * y := by
      rw [show 2 * x * y = s₀ + (x * y - a * b) by simp [s₀]; ring]; exact dvd_add dvd_rfl h7
    have h2ay : s₀ ∣ 2 * a * y := by rw [show 2 * a * y = a * y + a * y by ring]; exact h5
    have h2xb : s₀ ∣ 2 * x * b := by rw [show 2 * x * b = b * x + x * b by ring]; exact h6
    have hlin : 2 * g₁ * g₂ =
        (2 * a * b) * (Int.gcdA a x * Int.gcdA b y) + (2 * a * y) * (Int.gcdA a x * Int.gcdB b y) +
          (2 * x * b) * (Int.gcdB a x * Int.gcdA b y) +
          (2 * x * y) * (Int.gcdB a x * Int.gcdB b y) := by
      change 2 * (Int.gcd a x : ℤ) * (Int.gcd b y : ℤ) = _
      rw [Int.gcd_eq_gcd_ab a x, Int.gcd_eq_gcd_ab b y]; ring
    rw [hlin]
    exact dvd_add
      (dvd_add (dvd_add (dvd_mul_of_dvd_left h2ab _) (dvd_mul_of_dvd_left h2ay _))
        (dvd_mul_of_dvd_left h2xb _)) (dvd_mul_of_dvd_left h2xy _)
  · intro hdvd
    have h2ab : s₀ ∣ 2 * a * b := hdvd.trans <| by
      rw [mul_assoc, mul_assoc]
      exact mul_dvd_mul_left 2 (mul_dvd_mul (Int.gcd_dvd_left a x) (Int.gcd_dvd_left b y))
    have h2ay : s₀ ∣ a * y + a * y := by
      rw [show a * y + a * y = 2 * (a * y) by ring]
      exact hdvd.trans (mul_assoc 2 g₁ g₂ ▸
        mul_dvd_mul_left 2 (mul_dvd_mul (Int.gcd_dvd_left a x) (Int.gcd_dvd_right b y)))
    have h2xb : s₀ ∣ b * x + x * b := by
      rw [show b * x + x * b = 2 * (x * b) by ring]
      exact hdvd.trans (mul_assoc 2 g₁ g₂ ▸
        mul_dvd_mul_left 2 (mul_dvd_mul (Int.gcd_dvd_right a x) (Int.gcd_dvd_left b y)))
    refine ⟨rfl, ?_, h2ay, h2xb, ?_⟩
    · rw [show a * b - x * y = 2 * a * b - s₀ by simp [s₀]; ring]; exact dvd_sub h2ab dvd_rfl
    · rw [show x * y - a * b = s₀ - 2 * a * b by simp [s₀]; ring]; exact dvd_sub dvd_rfl h2ab

/-- Vector-form criterion for when $v : \mathrm{Fin}\, 4 \to \mathbb{Z}$ with
$s_0 = \mathrm{splitProductVec}(v) \ne 0$ is fixed by an orientation-reversing ($\det C = -1$)
Goeritz block matrix. -/
theorem exists_goeritzBlock_fix_det_neg_one_vec_iff {v : Fin 4 → ℤ}
    (hv : splitProductVec v ≠ 0) :
    (∃ C : GL (Fin 2) ℤ, C.det = -1 ∧ (goeritzBlock C).val *ᵥ v = v) ↔
      splitProductVec v ∣ 2 * (Int.gcd (v 0) (v 1) : ℤ) * (Int.gcd (v 2) (v 3) : ℤ) := by
  have hv_eq : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv_eq]
  exact exists_goeritzBlock_fix_det_neg_one_iff hv

end Matrix.GeneralLinearGroup

end PaperLib
