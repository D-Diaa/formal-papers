module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.CycleObstruction
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.LieTwoArithmetic

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Conjugacy, Reality, and Unipotent Centralizers in $\mathrm{PSL}_2(F)$

Under standard Lean axioms, matrix conjugacy, finite-field quadratic-form reality witnesses,
odd-characteristic
involution cycle witnesses, and upper-triangular unipotent centralizer machinery over finite fields
`F`, supporting the classification of finite-dimensional simple Yetter–Drinfeld Nichols algebras
over $\mathrm{PSL}_2(q)$.

## Main declarations

- **Matrix conjugacy**: `NicholsAlgebra.psl2Mat`, `NicholsAlgebra.gl2ConjSL2`,
  `NicholsAlgebra.gl2ConjPSL2`, `NicholsAlgebra.companionSL2`,
  `NicholsAlgebra.exists_gl2_conj_companion`, `NicholsAlgebra.uMat`, `NicholsAlgebra.uElem`,
  `NicholsAlgebra.exists_gl2_conj_uMat_one_of_trace_eq_two`.
- **Finite-field quadratic pigeonhole, reality, & involution witnesses**:
  `NicholsAlgebra.exists_sq_add_mul_sq_eq`, `NicholsAlgebra.isReal_psl2_of_two_eq_zero`,
  `NicholsAlgebra.isReal_psl2_of_isSquare_neg_one`,
  `NicholsAlgebra.isReal_psl2_of_trace_sq_ne_four`,
  `NicholsAlgebra.exists_odd_involution_cycle_witness`.
- **Induced YD helpers**: `NicholsAlgebra.isIrreducibleCentralizerRep_comp_mulEquiv`,
  `NicholsAlgebra.not_finite_inducedYD_of_mulEquiv_eq`,
  `NicholsAlgebra.single_centralizer_smul_single`,
  `NicholsAlgebra.linearIndependent_of_mem_weightSpace_injective`,
  `NicholsAlgebra.yd_single_mul_smul`, `NicholsAlgebra.yd_braid_of_smul`.
- **Unipotent centralizer engine**: `NicholsAlgebra.mem_centralizer_uElem_one_iff`,
  `NicholsAlgebra.sl2_trace_of_mk_eq_uElem`, `NicholsAlgebra.exists_uElem_character`,
  `NicholsAlgebra.char_map_natCast`, `NicholsAlgebra.char_map_sum`,
  `NicholsAlgebra.exists_uElem_square_braided_family`.
-/

@[expose] public section

open scoped TensorProduct

namespace NicholsAlgebra

/-! ### 1. Matrix Conjugacy, Pigeonhole Reality, and Induced-Module Transport -/

section SL2ConjugacyAndReality

/-- Construct an element of $\mathrm{SL}_2(F)$ from four entries of determinant `1`. -/
def psl2Mat {F : Type*} [Field F] (a b c d : F) (hdet : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d,
   by simpa only [Matrix.det_fin_two, Matrix.of_apply] using hdet⟩

/-- `(0, 0)` entry of `psl2Mat`. -/
@[simp] lemma psl2Mat_coe_00 {F : Type*} [Field F] (a b c d : F) (hdet : a * d - b * c = 1) :
    (psl2Mat a b c d hdet).1 0 0 = a := rfl

/-- `(0, 1)` entry of `psl2Mat`. -/
@[simp] lemma psl2Mat_coe_01 {F : Type*} [Field F] (a b c d : F) (hdet : a * d - b * c = 1) :
    (psl2Mat a b c d hdet).1 0 1 = b := rfl

/-- `(1, 0)` entry of `psl2Mat`. -/
@[simp] lemma psl2Mat_coe_10 {F : Type*} [Field F] (a b c d : F) (hdet : a * d - b * c = 1) :
    (psl2Mat a b c d hdet).1 1 0 = c := rfl

/-- `(1, 1)` entry of `psl2Mat`. -/
@[simp] lemma psl2Mat_coe_11 {F : Type*} [Field F] (a b c d : F) (hdet : a * d - b * c = 1) :
    (psl2Mat a b c d hdet).1 1 1 = d := rfl

private def mat2 {F : Type*} (a b c d : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private def mat2Unit {F : Type*} [Field F] (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    (Matrix (Fin 2) (Fin 2) F)ˣ where
  val := mat2 a b c d
  inv := mat2 (d * (a * d - b * c)⁻¹) (-b * (a * d - b * c)⁻¹)
    (-c * (a * d - b * c)⁻¹) (a * (a * d - b * c)⁻¹)
  val_inv := by
    set invD := (a * d - b * c)⁻¹
    have hmul : (a * d - b * c) * invD = 1 := mul_inv_cancel₀ hdet
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.one_apply_eq, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne] <;>
      (first | linear_combination hmul | ring)
  inv_val := by
    set invD := (a * d - b * c)⁻¹
    have hmul : (a * d - b * c) * invD = 1 := mul_inv_cancel₀ hdet
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.one_apply_eq, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne] <;>
      (first | linear_combination hmul | ring)

private lemma unit_mul_inv_val {α : Type*} [Monoid α] (P : αˣ) : (P : α) * (P⁻¹ : αˣ) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma unit_inv_mul_val {α : Type*} [Monoid α] (P : αˣ) : (P⁻¹ : αˣ) * (P : α) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- Conjugation automorphism of $\mathrm{SL}_2(F)$ induced by $P \in \mathrm{GL}_2(F)$. -/
def gl2ConjSL2 {F : Type*} [Field F] (P : (Matrix (Fin 2) (Fin 2) F)ˣ) :
    Matrix.SpecialLinearGroup (Fin 2) F ≃* Matrix.SpecialLinearGroup (Fin 2) F where
  toFun g := ⟨P.1 * g.1 * (P⁻¹).1, by
    rw [Matrix.det_mul, Matrix.det_mul, g.2, mul_one, ← Matrix.det_mul, unit_mul_inv_val,
      Matrix.det_one]⟩
  invFun g := ⟨(P⁻¹).1 * g.1 * P.1, by
    rw [Matrix.det_mul, Matrix.det_mul, g.2, mul_one, ← Matrix.det_mul, unit_inv_mul_val,
      Matrix.det_one]⟩
  left_inv g := Subtype.ext (by
    change (P⁻¹).1 * (P.1 * g.1 * (P⁻¹).1) * P.1 = g.1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unit_inv_mul_val, Matrix.one_mul,
      Matrix.mul_assoc, unit_inv_mul_val, Matrix.mul_one])
  right_inv g := Subtype.ext (by
    change P.1 * ((P⁻¹).1 * g.1 * P.1) * (P⁻¹).1 = g.1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unit_mul_inv_val, Matrix.one_mul,
      Matrix.mul_assoc, unit_mul_inv_val, Matrix.mul_one])
  map_mul' g h := Subtype.ext (by
    change P.1 * (g * h).1 * (P⁻¹).1 = (P.1 * g.1 * (P⁻¹).1) * (P.1 * h.1 * (P⁻¹).1)
    rw [Matrix.SpecialLinearGroup.coe_mul]
    calc P.1 * (g.1 * h.1) * (P⁻¹).1
        = P.1 * g.1 * (1 * (h.1 * (P⁻¹).1)) := by simp [Matrix.mul_assoc]
      _ = P.1 * g.1 * (((P⁻¹).1 * P.1) * (h.1 * (P⁻¹).1)) := by rw [unit_inv_mul_val]
      _ = (P.1 * g.1 * (P⁻¹).1) * (P.1 * h.1 * (P⁻¹).1) := by simp [Matrix.mul_assoc])

/-- Underlying matrix of `gl2ConjSL2 P g`. -/
@[simp] lemma gl2ConjSL2_coe {F : Type*} [Field F] (P : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    (gl2ConjSL2 P g).1 = P.1 * g.1 * (P⁻¹).1 := rfl

/-- Conjugation automorphism of $\mathrm{PSL}_2(F)$ induced by $P \in \mathrm{GL}_2(F)$. -/
def gl2ConjPSL2 {F : Type*} [Field F] (P : (Matrix (Fin 2) (Fin 2) F)ˣ) :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) F ≃*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F :=
  QuotientGroup.congr
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
    (gl2ConjSL2 P) (by
      ext z
      simp only [Subgroup.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact Subgroup.mem_center_iff.mpr fun y ↦ by
          have := congrArg (gl2ConjSL2 P) (Subgroup.mem_center_iff.mp hw ((gl2ConjSL2 P).symm y))
          simpa [map_mul] using this
      · intro hz
        refine ⟨(gl2ConjSL2 P).symm z, Subgroup.mem_center_iff.mpr fun y ↦ ?_,
          (gl2ConjSL2 P).apply_symm_apply z⟩
        have := congrArg (gl2ConjSL2 P).symm (Subgroup.mem_center_iff.mp hz (gl2ConjSL2 P y))
        simpa [map_mul] using this)

/-- Action of `gl2ConjPSL2` on coset representatives. -/
@[simp] lemma gl2ConjPSL2_mk {F : Type*} [Field F] (P : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    gl2ConjPSL2 P (QuotientGroup.mk g) = QuotientGroup.mk (gl2ConjSL2 P g) :=
  rfl

private lemma gl2ConjSL2_eq_of_mul_eq {F : Type*} [Field F] (P : (Matrix (Fin 2) (Fin 2) F)ˣ)
    {g h : Matrix.SpecialLinearGroup (Fin 2) F} (heq : P.1 * g.1 = h.1 * P.1) :
    gl2ConjSL2 P g = h := by
  apply Subtype.ext
  rw [gl2ConjSL2_coe, heq, Matrix.mul_assoc, unit_mul_inv_val, Matrix.mul_one]

/-- Trace invariance of $\mathrm{SL}_2(F)$ under $\mathrm{GL}_2(F)$-conjugation. -/
lemma sl2_trace_conj {F : Type*} [Field F] (P : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    (gl2ConjSL2 P g).1 0 0 + (gl2ConjSL2 P g).1 1 1 = g.1 0 0 + g.1 1 1 := by
  have htr : Matrix.trace (gl2ConjSL2 P g).1 = Matrix.trace g.1 := by
    rw [gl2ConjSL2_coe, Matrix.trace_mul_cycle, unit_inv_mul_val, Matrix.one_mul]
  simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using htr

/-- Companion matrix $\begin{pmatrix} 0 & -1 \\ 1 & t \end{pmatrix} \in \mathrm{SL}_2(F)$. -/
def companionSL2 {F : Type*} [Field F] (t : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  psl2Mat 0 (-1) 1 t (by ring)

/-- `(0, 0)` entry of `companionSL2`. -/
@[simp] lemma companionSL2_coe_00 {F : Type*} [Field F] (t : F) :
    (companionSL2 t).1 0 0 = 0 := rfl

/-- `(0, 1)` entry of `companionSL2`. -/
@[simp] lemma companionSL2_coe_01 {F : Type*} [Field F] (t : F) :
    (companionSL2 t).1 0 1 = -1 := rfl

/-- `(1, 0)` entry of `companionSL2`. -/
@[simp] lemma companionSL2_coe_10 {F : Type*} [Field F] (t : F) :
    (companionSL2 t).1 1 0 = 1 := rfl

/-- `(1, 1)` entry of `companionSL2`. -/
@[simp] lemma companionSL2_coe_11 {F : Type*} [Field F] (t : F) :
    (companionSL2 t).1 1 1 = t := rfl

/-- Every non-central element of $\mathrm{SL}_2(F)$ is $\mathrm{GL}_2(F)$-conjugate to its
companion matrix `companionSL2 (tr g)`. -/
theorem exists_gl2_conj_companion {F : Type*} [Field F]
    {g : Matrix.SpecialLinearGroup (Fin 2) F}
    (hg : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ≠ 1) :
    ∃ P : (Matrix (Fin 2) (Fin 2) F)ˣ, gl2ConjSL2 P g = companionSL2 (g.1 0 0 + g.1 1 1) := by
  set a := g.1 0 0
  set b := g.1 0 1
  set c := g.1 1 0
  set d := g.1 1 1
  have hdet : a * d - b * c = 1 := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one g
  have hbuild : ∀ p q : F, -b * p ^ 2 + (a - d) * p * q + c * q ^ 2 ≠ 0 →
      ∃ P : (Matrix (Fin 2) (Fin 2) F)ˣ, gl2ConjSL2 P g = companionSL2 (a + d) := by
    intro p q hdetP
    let r : F := -(p * a + q * c)
    let s : F := -(p * b + q * d)
    have hdet' : p * s - q * r ≠ 0 := by
      have : p * s - q * r = -b * p ^ 2 + (a - d) * p * q + c * q ^ 2 := by dsimp only [r, s]; ring
      rwa [this]
    refine ⟨mat2Unit p q r s hdet', gl2ConjSL2_eq_of_mul_eq _ ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, mat2Unit, Units.val_mk, mat2,
        Matrix.of_apply, companionSL2_coe_00, companionSL2_coe_01, zero_mul, neg_mul, one_mul,
        zero_add, r]
      change p * a + q * c = -(-(p * a + q * c))
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, mat2Unit,
        Units.val_mk, mat2, Matrix.of_apply, companionSL2_coe_00, companionSL2_coe_01, zero_mul,
        neg_mul, one_mul, zero_add, s]
      change p * b + q * d = -(-(p * b + q * d))
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, mat2Unit,
        Units.val_mk, mat2, Matrix.of_apply, companionSL2_coe_10, companionSL2_coe_11, one_mul,
        r, s]
      change -(p * a + q * c) * a + -(p * b + q * d) * c = p + (a + d) * -(p * a + q * c)
      linear_combination p * hdet
    · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, mat2Unit, Units.val_mk, mat2,
        Matrix.of_apply, companionSL2_coe_10, companionSL2_coe_11, one_mul, r, s]
      change -(p * a + q * c) * b + -(p * b + q * d) * d = q + (a + d) * -(p * b + q * d)
      linear_combination q * hdet
  by_cases hc : c ≠ 0
  · exact hbuild 0 1 (by simpa using hc)
  · by_cases hb : b ≠ 0
    · exact hbuild 1 0 (by simpa using hb)
    · push Not at hc hb
      have had_ne : a ≠ d := by
        intro had
        have hsq : a ^ 2 = 1 := by rw [sq]; linear_combination hdet + a * had + b * hc
        rcases sq_eq_one_iff.mp hsq with ha1 | haneg
        · have hg1 : g = 1 := by
            apply Subtype.ext; ext i j
            fin_cases i <;> fin_cases j
            · exact ha1
            · exact hb
            · exact hc
            · exact had.symm.trans ha1
          exact hg (by rw [hg1, QuotientGroup.mk_one])
        · have hgn : g = -1 := by
            apply Subtype.ext; ext i j
            fin_cases i <;> fin_cases j
            · exact haneg
            · simpa using hb
            · simpa using hc
            · exact had.symm.trans haneg
          exact hg (by
            rw [hgn, QuotientGroup.eq_one_iff,
              Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
            exact Or.inr rfl)
      exact hbuild 1 1 (by
        have : -b * 1 ^ 2 + (a - d) * 1 * 1 + c * 1 ^ 2 = a - d := by rw [hb, hc]; ring
        rw [this]
        exact sub_ne_zero.mpr had_ne)

/-- Upper-triangular unipotent matrix $\begin{pmatrix} 1 & a \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}_2(F)$. -/
def uMat {F : Type*} [Field F] (a : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  psl2Mat 1 a 0 1 (by ring)

/-- `(0, 0)` entry of `uMat`. -/
@[simp] lemma uMat_coe_00 {F : Type*} [Field F] (a : F) : (uMat a).1 0 0 = 1 := rfl

/-- `(0, 1)` entry of `uMat`. -/
@[simp] lemma uMat_coe_01 {F : Type*} [Field F] (a : F) : (uMat a).1 0 1 = a := rfl

/-- `(1, 0)` entry of `uMat`. -/
@[simp] lemma uMat_coe_10 {F : Type*} [Field F] (a : F) : (uMat a).1 1 0 = 0 := rfl

/-- `(1, 1)` entry of `uMat`. -/
@[simp] lemma uMat_coe_11 {F : Type*} [Field F] (a : F) : (uMat a).1 1 1 = 1 := rfl

/-- Image of `uMat a` in $\mathrm{PSL}_2(F)$. -/
def uElem {F : Type*} [Field F] (a : F) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F :=
  QuotientGroup.mk (uMat a)

private lemma exists_gl2_conj_companion_two_to_uMat_one {F : Type*} [Field F] :
    ∃ Q : (Matrix (Fin 2) (Fin 2) F)ˣ, gl2ConjSL2 Q (companionSL2 (2 : F)) = uMat 1 := by
  have hdet : (1 : F) * (-1) - 0 * (-1) ≠ 0 := by simp
  refine ⟨mat2Unit 1 0 (-1) (-1) hdet, gl2ConjSL2_eq_of_mul_eq _ ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat2Unit, mat2, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Every non-central element of $\mathrm{SL}_2(F)$ of trace `2` is $\mathrm{GL}_2(F)$-conjugate to
`uMat 1` (in any characteristic, including characteristic `2`). -/
theorem exists_gl2_conj_uMat_one_of_trace_eq_two {F : Type*} [Field F]
    {g : Matrix.SpecialLinearGroup (Fin 2) F}
    (hg : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ≠ 1)
    (ht : g.1 0 0 + g.1 1 1 = 2) :
    ∃ P : (Matrix (Fin 2) (Fin 2) F)ˣ, gl2ConjSL2 P g = uMat 1 := by
  obtain ⟨P, hP⟩ := exists_gl2_conj_companion hg
  obtain ⟨Q, hQ⟩ := exists_gl2_conj_companion_two_to_uMat_one (F := F)
  refine ⟨Q * P, ?_⟩
  rw [ht] at hP
  have hcomp : gl2ConjSL2 (Q * P) g = gl2ConjSL2 Q (gl2ConjSL2 P g) := by
    apply Subtype.ext
    rw [gl2ConjSL2_coe, gl2ConjSL2_coe, gl2ConjSL2_coe, Units.val_mul, mul_inv_rev, Units.val_mul]
    simp [Matrix.mul_assoc]
  rw [hcomp, hP, hQ]

/-- Finite-field pigeonhole representation: for any finite field `F` and $a \neq 0$, every
$b \in F$ can be written as $x^2 + a y^2 = b$. -/
theorem exists_sq_add_mul_sq_eq {F : Type*} [Field F] [Finite F]
    {a : F} (ha : a ≠ 0) (b : F) :
    ∃ x y : F, x ^ 2 + a * y ^ 2 = b := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let S : Finset F := Finset.univ.image (fun x : F ↦ x ^ 2)
  have h0S : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by ring⟩
  have hfib : ∀ s ∈ S, (Finset.univ.filter (fun x : F ↦ x ^ 2 = s)).card ≤
      if s = 0 then 1 else 2 := by
    intro s hs
    split_ifs with hs0
    · subst hs0
      have hsub : Finset.univ.filter (fun x : F ↦ x ^ 2 = 0) ⊆ ({0} : Finset F) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff] at hx
        simp [hx]
      exact (Finset.card_le_card hsub).trans (by simp)
    · obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hs
      have hsub : Finset.univ.filter (fun x : F ↦ x ^ 2 = s) ⊆ ({x₀, -x₀} : Finset F) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hmul : (x - x₀) * (x + x₀) = 0 := by linear_combination hx - hx₀
        rcases mul_eq_zero.mp hmul with h1 | h2
        · simp [sub_eq_zero.mp h1]
        · simp [eq_neg_of_add_eq_zero_left h2]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hcardF : Fintype.card F ≤ 2 * S.card - 1 := by
    have hsum : Fintype.card F = ∑ s ∈ S, (Finset.univ.filter (fun x : F ↦ x ^ 2 = s)).card := by
      simpa [S] using Finset.card_eq_sum_card_fiberwise
        (f := fun x : F ↦ x ^ 2) (s := Finset.univ) (t := S)
        (fun x _ ↦ Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    rw [hsum]
    have hle := Finset.sum_le_sum hfib
    have hsum_if : (∑ s ∈ S, if s = 0 then 1 else 2) = 2 * S.card - 1 := by
      rw [← Finset.add_sum_erase S _ h0S]
      simp only [↓reduceIte]
      have hrest : (∑ s ∈ S.erase 0, if s = 0 then 1 else 2) = 2 * (S.card - 1) := by
        rw [Finset.sum_congr rfl (fun s hs ↦ ite_eq_right (Finset.ne_of_mem_erase hs)),
          Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0S, mul_comm]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
      omega
    omega
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  let T : Finset F := S.image (fun s ↦ b - a * s)
  have hT_card : T.card = S.card := Finset.card_image_of_injective S fun u v huv ↦ by
    have : a * (u - v) = 0 := by linear_combination -huv
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
  have hnot_disj : ¬ Disjoint S T := by
    intro hdisj
    have hle := Finset.card_le_univ (S ∪ T)
    rw [Finset.card_union_of_disjoint hdisj, hT_card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨u, huS, huT⟩ := hnot_disj
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp huS
  obtain ⟨s, hsS, hs⟩ := Finset.mem_image.mp huT
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hsS
  exact ⟨x, y, by linear_combination hx + a * hy - hs⟩

private lemma isReal_psl2_of_quadratic {F : Type*} [Field F]
    {g : Matrix.SpecialLinearGroup (Fin 2) F}
    (hg : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ≠ 1)
    (hquad : ∃ u v : F, u ^ 2 - (g.1 0 0 + g.1 1 1) * u * v + v ^ 2 = -1) :
    ∃ h : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F,
      conjAct h (QuotientGroup.mk g) = (QuotientGroup.mk g)⁻¹ := by
  obtain ⟨P, hP⟩ := exists_gl2_conj_companion hg
  obtain ⟨u, v, huv⟩ := hquad
  set t : F := g.1 0 0 + g.1 1 1
  have hdetS : u * (-u) - v * (v - t * u) = 1 := by linear_combination -huv
  let S : Matrix.SpecialLinearGroup (Fin 2) F := psl2Mat u v (v - t * u) (-u) hdetS
  let M : Matrix.SpecialLinearGroup (Fin 2) F := companionSL2 t
  let Minv : Matrix.SpecialLinearGroup (Fin 2) F := psl2Mat t 1 (-1) 0 (by ring)
  have hMinv : M⁻¹ = Minv := by
    rw [inv_eq_iff_mul_eq_one]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
  have hSM : S * M = M⁻¹ * S := by
    rw [hMinv]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hS_conj : S * M * S⁻¹ = M⁻¹ := by rw [hSM, mul_inv_cancel_right]
  let H : Matrix.SpecialLinearGroup (Fin 2) F := (gl2ConjSL2 P).symm S
  refine ⟨QuotientGroup.mk H, ?_⟩
  rw [conjAct_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  apply (gl2ConjSL2 P).injective
  simp only [map_mul, map_inv, H, MulEquiv.apply_symm_apply, hP]
  exact hS_conj

/-- In characteristic `2`, every nontrivial element of $\mathrm{PSL}_2(F)$ is real. -/
theorem isReal_psl2_of_two_eq_zero {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {g : Matrix.SpecialLinearGroup (Fin 2) F}
    (hg : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ≠ 1) :
    ∃ h : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F,
      conjAct h (QuotientGroup.mk g) = (QuotientGroup.mk g)⁻¹ :=
  isReal_psl2_of_quadratic hg ⟨0, 1, by linear_combination h2⟩

/-- When `-1` is a square in `F`, every nontrivial element of $\mathrm{PSL}_2(F)$ is real. -/
theorem isReal_psl2_of_isSquare_neg_one {F : Type*} [Field F] (hsq : IsSquare (-1 : F))
    {g : Matrix.SpecialLinearGroup (Fin 2) F}
    (hg : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ≠ 1) :
    ∃ h : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F,
      conjAct h (QuotientGroup.mk g) = (QuotientGroup.mk g)⁻¹ := by
  obtain ⟨r, hr⟩ := hsq
  exact isReal_psl2_of_quadratic hg ⟨r, 0, by linear_combination -hr⟩

/-- Over a finite field `F` of odd characteristic, every non-unipotent element
(`(tr g) ^ 2 ≠ 4`) of $\mathrm{PSL}_2(F)$ is real. -/
theorem isReal_psl2_of_trace_sq_ne_four {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {g : Matrix.SpecialLinearGroup (Fin 2) F}
    (hg : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ≠ 1)
    (ht4 : (g.1 0 0 + g.1 1 1) ^ 2 ≠ 4) :
    ∃ h : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F,
      conjAct h (QuotientGroup.mk g) = (QuotientGroup.mk g)⁻¹ := by
  set t : F := g.1 0 0 + g.1 1 1
  let a : F := 1 - (t / 2) ^ 2
  have ha : a ≠ 0 := by
    intro h0
    apply ht4
    have hmul : 4 * a = 0 := by rw [h0, mul_zero]
    have h4 : 4 * a = 4 - t ^ 2 := by dsimp only [a]; field_simp [h2]; ring
    linear_combination h4 - hmul
  obtain ⟨x, y, hxy⟩ := exists_sq_add_mul_sq_eq ha (-1)
  refine isReal_psl2_of_quadratic hg ⟨x + (t / 2) * y, y, ?_⟩
  have hlin : (x + t / 2 * y) ^ 2 - t * (x + t / 2 * y) * y + y ^ 2 = x ^ 2 + a * y ^ 2 := by
    dsimp only [a]; field_simp [h2]; ring
  rw [hlin, hxy]

/-- Over a finite field `F` of odd characteristic, construct an explicit cyclic permutation
`gP` in $\mathrm{PSL}_2(F)$ permuting three distinct commuting involutions `x, y, z` with
`x = QuotientGroup.mk (companionSL2 0)` and `x * y = z`. -/
theorem exists_odd_involution_cycle_witness {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) :
    let x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := QuotientGroup.mk (companionSL2 0)
    ∃ y z gP : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F,
      x * x = 1 ∧ y * y = 1 ∧ x * y = z ∧ y * x = z ∧
      gP * x = y * gP ∧ gP * y = z * gP ∧ gP * z = x * gP ∧
      x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  intro x
  obtain ⟨a, b, hab⟩ := exists_sq_add_mul_sq_eq (one_ne_zero (α := F)) (-1)
  have hab' : a ^ 2 + b ^ 2 = -1 := by simpa using hab
  let X : Matrix.SpecialLinearGroup (Fin 2) F := companionSL2 0
  let Y : Matrix.SpecialLinearGroup (Fin 2) F := psl2Mat a b b (-a) (by linear_combination -hab')
  let Z : Matrix.SpecialLinearGroup (Fin 2) F := psl2Mat (-b) a a b (by linear_combination -hab')
  have hdetG : ((1 + a - b) / 2) * ((1 - a + b) / 2) -
      ((-1 + a + b) / 2) * ((1 + a + b) / 2) = 1 := by
    field_simp [h2]; linear_combination -2 * hab'
  let G : Matrix.SpecialLinearGroup (Fin 2) F :=
    psl2Mat ((1 + a - b) / 2) ((-1 + a + b) / 2) ((1 + a + b) / 2) ((1 - a + b) / 2) hdetG
  have hX2 : X * X = -1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hY2 : Y * Y = -1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Y, Matrix.mul_apply, Fin.sum_univ_two, psl2Mat_coe_00, psl2Mat_coe_01,
        psl2Mat_coe_10, psl2Mat_coe_11, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.neg_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, Matrix.one_apply_ne] <;>
      (first | linear_combination hab' | ring)
  have hXY : X * Y = Z := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hYX : Y * X = -Z := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hGX : G * X = Y * G := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, X, Y, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h2] <;> (first | linear_combination hab' | linear_combination -hab')
  have hGY : G * Y = Z * G := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, Y, Z, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h2] <;> (first | linear_combination hab' | linear_combination -hab' | ring)
  have hGZ : G * Z = X * G := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, X, Z, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h2] <;> (first | linear_combination hab' | linear_combination -hab')
  let y : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := QuotientGroup.mk Y
  let z : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := QuotientGroup.mk Z
  let gP : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := QuotientGroup.mk G
  have hneg1_mk : (QuotientGroup.mk (-1 : Matrix.SpecialLinearGroup (Fin 2) F) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = 1 := by
    rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    exact Or.inr rfl
  have hx2 : x * x = 1 := by rw [← QuotientGroup.mk_mul, hX2, hneg1_mk]
  have hy2 : y * y = 1 := by rw [← QuotientGroup.mk_mul, hY2, hneg1_mk]
  have hxy : x * y = z := by rw [← QuotientGroup.mk_mul, hXY]
  have hyx : y * x = z := by
    rw [← QuotientGroup.mk_mul, hYX, show -Z = (-1) * Z by simp, QuotientGroup.mk_mul,
      hneg1_mk, one_mul]
  have hgx : gP * x = y * gP := by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hGX]
  have hgy : gP * y = z * gP := by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hGY]
  have hgz : gP * z = x * gP := by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hGZ]
  have hconj_gx : conjAct gP x = y := by rw [conjAct_apply, hgx, mul_inv_cancel_right]
  have hconj_gy : conjAct gP y = z := by rw [conjAct_apply, hgy, mul_inv_cancel_right]
  have hconj_gz : conjAct gP z = x := by rw [conjAct_apply, hgz, mul_inv_cancel_right]
  have hxy_ne : x ≠ y := by
    intro hxy_eq
    rw [QuotientGroup.eq_iff_div_mem,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hxy_eq
    rcases hxy_eq with h1 | hn
    · have hXY' : X = Y := div_eq_one.mp h1
      have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 1) hXY'
      have h10 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 1 0) hXY'
      simp only [X, Y, companionSL2_coe_01, companionSL2_coe_10, psl2Mat_coe_01,
        psl2Mat_coe_10] at h01 h10
      exact h2 (by linear_combination h10 - h01)
    · have hXY' : X = -Y := by
        have := div_eq_iff_eq_mul.mp hn; simpa using this
      have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 1) hXY'
      have h10 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 1 0) hXY'
      simp only [X, Y, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, companionSL2_coe_01,
        companionSL2_coe_10, psl2Mat_coe_01, psl2Mat_coe_10] at h01 h10
      exact h2 (by linear_combination h10 - h01)
  have hyz_ne : y ≠ z := fun h ↦ hxy_ne (by
    have := congrArg (conjAct gP⁻¹) h
    rwa [← hconj_gx, ← hconj_gy, conjAct_inv_cancel, conjAct_inv_cancel] at this)
  have hxz_ne : x ≠ z := fun h ↦ hxy_ne (by
    have := congrArg (conjAct gP) h
    rw [hconj_gx, hconj_gz] at this
    exact this.symm)
  exact ⟨y, z, gP, hx2, hy2, hxy, hyx, hgx, hgy, hgz, hxy_ne, hyz_ne, hxz_ne⟩

/-- Transport irreducibility of a centralizer representation across a group isomorphism `e`. -/
theorem isIrreducibleCentralizerRep_comp_mulEquiv {K G H W : Type*}
    [Field K] [Group G] [Group H] [AddCommGroup W] [Module K W]
    (e : G ≃* H) {g : G} {ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ) :
    IsIrreducibleCentralizerRep (ρ.comp (centralizerSymmMulEquiv e g)) := by
  refine ⟨hirr.1, fun S hS ↦ hirr.2 S fun c w hw ↦ ?_⟩
  let cH : Subgroup.centralizer ({e g} : Set H) :=
    ⟨e c.1, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]
      simpa [map_mul] using congrArg e (Subgroup.mem_centralizer_iff.mp c.2 g rfl)⟩
  have hψ : centralizerSymmMulEquiv e g cH = c := Subtype.ext (e.symm_apply_apply c.1)
  simpa [MonoidHom.comp_apply, hψ] using hS cH hw

/-- Transport infinite-dimensionality of an induced Yetter–Drinfeld Nichols algebra across a group
isomorphism sending `g` to `h`. -/
theorem not_finite_inducedYD_of_mulEquiv_eq {K G H W : Type*} [Field K] [Group G] [Group H]
    [AddCommGroup W] [Module K W]
    (e : G ≃* H) {g : G} {h : H} (heq : e g = h)
    {ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ)
    (hinf : ∀ ρ' : Subgroup.centralizer ({h} : Set H) →* (W ≃ₗ[K] W),
      IsIrreducibleCentralizerRep ρ' →
      ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K H h ρ'))) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G g ρ)) := by
  subst heq
  intro hfin
  exact hinf _ (isIrreducibleCentralizerRep_comp_mulEquiv e hirr)
    ((finite_inducedYDModule_of_mulEquiv_iff e g ρ).mp hfin)

/-- Action of a centralizer element on the base fiber of an induced Yetter–Drinfeld module. -/
lemma single_centralizer_smul_single {K G W : Type*} [Field K] [Group G]
    [AddCommGroup W] [Module K W] {g : G}
    (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W))
    (c : Subgroup.centralizer ({g} : Set G)) (w : W) :
    MonoidAlgebra.single c.1 (1 : K) • InducedYDModule.single ρ ⟨g, self_mem_conjClass g⟩ w =
      InducedYDModule.single ρ ⟨g, self_mem_conjClass g⟩ (ρ c w) := by
  have hact : conjAct c.1 g = g := by
    rw [conjAct_apply, ← Subgroup.mem_centralizer_iff.mp c.2 g rfl, mul_inv_cancel_right]
  rw [InducedYDModule.single_one_smul_single]
  have hx : (⟨conjAct c.1 g, conjAct_mem_conjClass c.1 (self_mem_conjClass g)⟩ : conjClass G g) =
      ⟨g, self_mem_conjClass g⟩ := Subtype.ext hact
  have hcoc : conjActionCocycle g c.1 ⟨g, self_mem_conjClass g⟩ = c := by
    apply Subtype.ext
    simp [conjActionCocycle_coe, hx]
  rw [hx, hcoc]

/-- Nonzero vectors lying in distinct weight spaces of `InducedYDModule` are linearly
independent. -/
lemma linearIndependent_of_mem_weightSpace_injective {K G W : Type*} [Field K] [Group G]
    [AddCommGroup W] [Module K W] {g : G}
    {ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)}
    {k : ℕ} {wt : Fin k → G} {v : Fin k → InducedYDModule K G g ρ}
    (hwt_inj : Function.Injective wt)
    (hv_wt : ∀ i, v i ∈ TauCeti.Comodule.weightSpace K G _ (wt i))
    (hv_ne : ∀ i, v i ≠ 0) :
    LinearIndependent K v := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hp := congrArg (TauCeti.Comodule.weightProj K G _ (wt i)) hc
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hp
  · rw [map_smul, TauCeti.Comodule.weightProj_of_mem (hv_wt i)] at hp
    exact (smul_eq_zero.mp hp).resolve_right (hv_ne i)
  · intro j _ hji
    rw [map_smul, TauCeti.Comodule.weightProj_of_mem_of_ne (fun heq ↦ hji (hwt_inj heq).symm)
      (hv_wt j), smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Associativity of single-element `MonoidAlgebra` actions on `InducedYDModule`. -/
lemma yd_single_mul_smul {K G W : Type*} [Field K] [Group G]
    [AddCommGroup W] [Module K W] {g : G}
    {ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)}
    (a b : G) (v : InducedYDModule K G g ρ) :
    MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single b (1 : K) • v) =
      MonoidAlgebra.single (a * b) (1 : K) • v := by
  rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

/-- Braiding of a homogeneous vector with an eigenvector of its weight in `InducedYDModule`. -/
lemma yd_braid_of_smul {K G W : Type*} [Field K] [Group G]
    [AddCommGroup W] [Module K W] {g : G}
    {ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)}
    {a : G} {u v : InducedYDModule K G g ρ} {r : K}
    (hu : u ∈ TauCeti.Comodule.weightSpace K G _ a)
    (hact : MonoidAlgebra.single a (1 : K) • v = r • v) :
    BraidedVectorSpace.braid (u ⊗ₜ[K] v) = r • (v ⊗ₜ[K] u) := by
  rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace hu, hact,
    TensorProduct.smul_tmul']

end SL2ConjugacyAndReality

/-! ### 2. Upper-Triangular Unipotent Centralizer Engine -/

section UnipotentEngine

private lemma uMat_zero {F : Type*} [Field F] : uMat (0 : F) = 1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma uMat_mul {F : Type*} [Field F] (a b : F) : uMat a * uMat b = uMat (a + b) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `uElem 0 = 1` in $\mathrm{PSL}_2(F)$. -/
@[simp] lemma uElem_zero {F : Type*} [Field F] : uElem (0 : F) = 1 := by
  simp [uElem, uMat_zero]

/-- Multiplicative law `uElem a * uElem b = uElem (a + b)` in $\mathrm{PSL}_2(F)$. -/
lemma uElem_mul {F : Type*} [Field F] (a b : F) : uElem a * uElem b = uElem (a + b) := by
  rw [uElem, uElem, uElem, ← QuotientGroup.mk_mul, uMat_mul]

/-- Power law `uElem a ^ n = uElem (n * a)` in $\mathrm{PSL}_2(F)$. -/
lemma uElem_pow {F : Type*} [Field F] (a : F) (n : ℕ) :
    uElem a ^ n = uElem ((n : F) * a) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, uElem_mul, Nat.cast_succ, add_mul, one_mul]

/-- The unipotent embedding $a \mapsto \overline{u_a}$ into $\mathrm{PSL}_2(F)$ is injective. -/
lemma uElem_injective {F : Type*} [Field F] : Function.Injective (uElem (F := F)) := by
  intro a b hab
  have h1 : uElem (a - b) = 1 := by
    have hmul : uElem (a - b) * uElem b = 1 * uElem b := by
      rw [uElem_mul, sub_add_cancel, one_mul, hab]
    exact mul_right_cancel hmul
  rw [uElem, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h1
  rcases h1 with h | h
  · have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 1) h
    simp only [uMat_coe_01, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact sub_eq_zero.mp h01
  · have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 1) h
    simp only [uMat_coe_01, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero] at h01
    exact sub_eq_zero.mp h01

/-- Explicit characterization of the centralizer of `uElem 1` in $\mathrm{PSL}_2(F)$: it consists
precisely of the upper-triangular unipotent subgroup $\{\overline{u_a} : a \in F\}$. -/
theorem mem_centralizer_uElem_one_iff {F : Type*} [Field F]
    (y : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :
    y ∈ Subgroup.centralizer ({uElem (1 : F)} : Set _) ↔ ∃ a : F, y = uElem a := by
  constructor
  · intro hy
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    have hcomm := Subgroup.mem_centralizer_iff.mp hy (uElem 1) rfl
    rw [uElem, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hcomm
    have hcase_pos : uMat 1 * h = h * uMat 1 → ∃ a : F, QuotientGroup.mk h = uElem a := by
      intro heq
      have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 0) heq
      have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 1) heq
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h00 h01
      simp only [Matrix.mul_apply, Fin.sum_univ_two, uMat_coe_00, uMat_coe_01, uMat_coe_10,
        uMat_coe_11, one_mul, add_zero, mul_one, mul_zero] at h00 h01
      have ht0 : h.1 1 0 = 0 := by linear_combination h00
      have hrw : h.1 0 0 = h.1 1 1 := by linear_combination -h01
      have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 :=
        Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one h
      have hsq : h.1 0 0 ^ 2 = 1 := by
        rw [sq]; linear_combination hdet + h.1 0 0 * hrw + h.1 0 1 * ht0
      rcases sq_eq_one_iff.mp hsq with h1 | hn1
      · refine ⟨h.1 0 1, congrArg QuotientGroup.mk (Subtype.ext ?_)⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [h1, ← hrw, ht0]
      · refine ⟨-(h.1 0 1), ?_⟩
        rw [uElem, QuotientGroup.eq_iff_div_mem,
          Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
        right
        rw [div_eq_iff_eq_mul, neg_one_mul]
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_neg]
        ext i j; fin_cases i <;> fin_cases j <;> simp [hn1, ← hrw, ht0]
    rcases hcomm with h1 | hn
    · exact hcase_pos (div_eq_one.mp h1)
    · have heq : uMat 1 * h = -(h * uMat 1) := by
        have := div_eq_iff_eq_mul.mp hn; simpa using this
      by_cases h2 : (2 : F) = 0
      · apply hcase_pos
        rw [heq]
        apply Subtype.ext; ext i j
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        linear_combination -((h * uMat 1).1 i j) * h2
      · have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 0) heq
        have h10 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 1 0) heq
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_mul] at h00 h10
        simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, uMat_coe_00, uMat_coe_01,
          uMat_coe_10, uMat_coe_11, one_mul, zero_mul, add_zero, mul_one, mul_zero,
          zero_add] at h00 h10
        have ht0 : h.1 1 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination h10 : (2 : F) * h.1 1 0 = 0)).resolve_left h2
        have hr0 : h.1 0 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination h00 - ht0 : (2 : F) * h.1 0 0 = 0)).resolve_left h2
        have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one h
        rw [hr0, ht0, zero_mul, mul_zero, sub_self] at hdet
        exact absurd hdet zero_ne_one
  · rintro ⟨a, rfl⟩
    exact Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
      rw [Set.mem_singleton_iff.mp hm, uElem_mul, uElem_mul, add_comm]

/-- If `QuotientGroup.mk g = uElem a` in characteristic `2`, then `g` has trace `0`. -/
lemma sl2_trace_eq_zero_of_mk_eq_uElem {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {g : Matrix.SpecialLinearGroup (Fin 2) F} {a : F}
    (h : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = uElem a) :
    g.1 0 0 + g.1 1 1 = 0 := by
  rw [uElem, QuotientGroup.eq_iff_div_mem,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
  rcases h with h1 | hn
  · have heq := div_eq_one.mp h1
    rw [heq]; simp; linear_combination h2
  · have heq : g = -uMat a := by
      have := div_eq_iff_eq_mul.mp hn; simpa using this
    rw [heq, Matrix.SpecialLinearGroup.coe_neg]; simp; linear_combination -h2

private def uCentralizer {F : Type*} [Field F] (a : F) :
    Subgroup.centralizer ({uElem (1 : F)} : Set _) :=
  ⟨uElem a, (mem_centralizer_uElem_one_iff _).mpr ⟨a, rfl⟩⟩

private def dMat {F : Type*} [Field F] (c : Fˣ) : Matrix.SpecialLinearGroup (Fin 2) F :=
  psl2Mat c.1 0 0 (c⁻¹).1 (by simp)

private def dElem {F : Type*} [Field F] (c : Fˣ) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F :=
  QuotientGroup.mk (dMat c)

private lemma dElem_conj_uElem {F : Type*} [Field F] (c : Fˣ) (a : F) :
    conjAct (dElem c) (uElem a) = uElem (c.1 ^ 2 * a) := by
  have hmul : dMat c * uMat a = uMat (c.1 ^ 2 * a) * dMat c := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dMat, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [c.ne_zero]
  rw [conjAct_apply, dElem, uElem, uElem, ← QuotientGroup.mk_mul, hmul, QuotientGroup.mk_mul,
    mul_inv_cancel_right]

private lemma uElem_mul_dElem {F : Type*} [Field F] (c : Fˣ) (b : F) :
    uElem b * dElem c = dElem c * uElem (((c⁻¹).1) ^ 2 * b) := by
  have h := dElem_conj_uElem c (((c⁻¹).1) ^ 2 * b)
  have hcancel : c.1 ^ 2 * ((c⁻¹).1) ^ 2 * b = b := by
    rw [← mul_pow, unit_mul_inv_val, one_pow, one_mul]
  rw [← mul_assoc, hcancel, conjAct_apply] at h
  rw [← h, inv_mul_cancel_right]

universe u

/-- Extract the nontrivial additive character $\chi : F \to K^\times$ associated to a
finite-dimensional irreducible centralizer representation at `uElem 1` with finite-dimensional
induced Nichols algebra. -/
theorem exists_uElem_character {K : Type u} {F : Type*} {W : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] [Field F]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    {ρ : Subgroup.centralizer ({uElem (1 : F)} : Set _) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ)
    (hfin : Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) (uElem (1 : F)) ρ))) :
    ∃ (χ : F → K) (v₀ : InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
        (uElem (1 : F)) ρ),
      v₀ ∈ TauCeti.Comodule.weightSpace K _ _ (uElem (1 : F)) ∧
      v₀ ≠ 0 ∧
      (∀ a : F, MonoidAlgebra.single (uElem a) (1 : K) • v₀ = χ a • v₀) ∧
      χ 0 = 1 ∧
      (∀ a b : F, χ (a + b) = χ a * χ b) ∧
      (∀ a : F, χ a ≠ 0) ∧
      χ 1 ≠ 1 := by
  classical
  have hcomm : ∀ (a : F) (c : Subgroup.centralizer ({uElem (1 : F)} : Set _)),
      uCentralizer a * c = c * uCentralizer a := fun a c ↦ by
    obtain ⟨b, hb⟩ := (mem_centralizer_uElem_one_iff c.1).mp c.2
    exact Subtype.ext (by
      change uElem a * c.1 = c.1 * uElem a
      rw [hb, uElem_mul, uElem_mul, add_comm])
  have hex : ∀ a : F, ∃ lam : K, ∀ w : W, ρ (uCentralizer a) w = lam • w := fun a ↦
    exists_scalar_of_isIrreducibleCentralizerRep_of_comm hirr (uCentralizer a) (hcomm a)
  let χ : F → K := fun a ↦ Classical.choose (hex a)
  have hχ : ∀ (a : F) (w : W), ρ (uCentralizer a) w = χ a • w :=
    fun a ↦ Classical.choose_spec (hex a)
  have _ : Nontrivial W := hirr.1
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let x₀ : conjClass (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) (uElem (1 : F)) :=
    ⟨uElem 1, self_mem_conjClass _⟩
  let v₀ := InducedYDModule.single ρ x₀ w₀
  have hv₀_wt : v₀ ∈ TauCeti.Comodule.weightSpace K _ _ (uElem (1 : F)) :=
    InducedYDModule.single_mem_weightSpace x₀ w₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hw₀ (RackModuleBraidedSpace.lsingle_injective x₀ (h0.trans (map_zero _).symm))
  have hact : ∀ a : F, MonoidAlgebra.single (uElem a) (1 : K) • v₀ = χ a • v₀ := fun a ↦ by
    change MonoidAlgebra.single (uCentralizer a).1 (1 : K) • v₀ = χ a • v₀
    rw [single_centralizer_smul_single, hχ a w₀]
    exact (InducedYDModule.lsingle ρ _).map_smul (χ a) w₀
  have hχ0 : χ 0 = 1 := by
    have h1 : χ 0 • w₀ = (1 : K) • w₀ := by
      rw [← hχ 0 w₀, show uCentralizer (0 : F) = 1 from Subtype.ext uElem_zero, map_one, one_smul]
      rfl
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right hw₀)
  have hχadd : ∀ a b : F, χ (a + b) = χ a * χ b := fun a b ↦ by
    have h1 : χ (a + b) • w₀ = (χ a * χ b) • w₀ := by
      rw [← hχ (a + b) w₀, show uCentralizer (a + b) = uCentralizer a * uCentralizer b from
        Subtype.ext (uElem_mul a b).symm, map_mul, mul_apply_eq_comp, hχ b w₀, map_smul,
        hχ a w₀, smul_smul, mul_comm]
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right hw₀)
  have hχne0 : ∀ a : F, χ a ≠ 0 := fun a h0 ↦ by
    have h1 : χ a * χ (-a) = 1 := by rw [← hχadd, add_neg_cancel, hχ0]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hχ1 : χ 1 ≠ 1 := fun h1 ↦
    not_finite_braidedNicholsAlgebra_of_braid_self_eq_self hv₀_ne (by
      rw [yd_braid_of_smul hv₀_wt (hact 1), h1, one_smul]) hfin
  exact ⟨χ, v₀, hv₀_wt, hv₀_ne, hact, hχ0, hχadd, hχne0, hχ1⟩

/-- Evaluate an additive-to-multiplicative character on natural numbers. -/
lemma char_map_natCast {K F : Type*} [Field K] [Field F] {χ : F → K}
    (h0 : χ 0 = 1) (hadd : ∀ a b : F, χ (a + b) = χ a * χ b) (n : ℕ) :
    χ (n : F) = (χ 1) ^ n := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [Nat.cast_succ, hadd, ih, pow_succ]

/-- Evaluate an additive-to-multiplicative character on finite sums. -/
lemma char_map_sum {K F ι : Type*} [Field K] [Field F] {χ : F → K}
    (h0 : χ 0 = 1) (hadd : ∀ a b : F, χ (a + b) = χ a * χ b) (s : Finset ι) (f : ι → F) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  refine Finset.induction_on s (by simp [h0]) fun a t ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih]

/-- Build a linearly independent diagonal-braided family in `InducedYDModule` at `uElem 1` from
any injective family of squares in $F^\times$. -/
theorem exists_uElem_square_braided_family {K F W : Type*} [Field K] [Field F]
    [AddCommGroup W] [Module K W]
    {ρ : Subgroup.centralizer ({uElem (1 : F)} : Set _) →* (W ≃ₗ[K] W)}
    {χ : F → K} {v₀ : InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
      (uElem (1 : F)) ρ}
    (hv₀_wt : v₀ ∈ TauCeti.Comodule.weightSpace K _ _ (uElem (1 : F)))
    (hv₀_ne : v₀ ≠ 0)
    (hact : ∀ a : F, MonoidAlgebra.single (uElem a) (1 : K) • v₀ = χ a • v₀)
    {k : ℕ} {s : Fin k → Fˣ} (hs_inj : Function.Injective s)
    (hsq : ∀ i : Fin k, IsSquare (s i)) :
    ∃ v : Fin k → InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
        (uElem (1 : F)) ρ,
      LinearIndependent K v ∧
      ∀ i j : Fin k,
        BraidedVectorSpace.braid (v i ⊗ₜ[K] v j) = χ ((s i).1 * (s j)⁻¹.1) • (v j ⊗ₜ[K] v i) := by
  classical
  let c : Fin k → Fˣ := fun i ↦ Classical.choose (hsq i)
  have hc : ∀ i : Fin k, c i ^ 2 = s i := fun i ↦ by
    rw [sq]; exact (Classical.choose_spec (hsq i)).symm
  let v : Fin k → InducedYDModule K _ (uElem (1 : F)) ρ :=
    fun i ↦ MonoidAlgebra.single (dElem (c i)) (1 : K) • v₀
  have hv_wt : ∀ i : Fin k, v i ∈ TauCeti.Comodule.weightSpace K _ _ (uElem (s i).1) := fun i ↦ by
    have h := ydAct_mem_weightSpace (dElem (c i)) (uElem (1 : F)) hv₀_wt
    rw [dElem_conj_uElem, mul_one, show (c i).1 ^ 2 = (s i).1 from
      by rw [← Units.val_pow_eq_pow_val, hc i]] at h
    exact h
  have hv_ne : ∀ i : Fin k, v i ≠ 0 := fun i h0 ↦
    hv₀_ne ((ydActEquiv K _ _ (dElem (c i))).injective (by simpa [v] using h0))
  have hwt_inj : Function.Injective (fun i : Fin k ↦ uElem (s i).1) := fun i j hij ↦
    hs_inj (Units.ext (uElem_injective hij))
  refine ⟨v, linearIndependent_of_mem_weightSpace_injective hwt_inj hv_wt hv_ne, fun i j ↦ ?_⟩
  refine yd_braid_of_smul (hv_wt i) ?_
  dsimp only [v]
  rw [yd_single_mul_smul, uElem_mul_dElem, ← yd_single_mul_smul, hact, single_one_smul_smul]
  have hval : ((c j)⁻¹).1 ^ 2 * (s i).1 = (s i).1 * (s j)⁻¹.1 := by
    rw [mul_comm, ← Units.val_pow_eq_pow_val, inv_pow, hc j]
  rw [hval]

end UnipotentEngine

end NicholsAlgebra
