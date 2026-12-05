module

public import PaperLib.NumberTheory.ModularForms.SiegelGSp4
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endoscopy, Centralizers, and Conjugacy Rigidity for $\mathrm{GSp}_4$

Foundations of $\mathrm{GSp}_4$-endoscopy on `SiegelGSp4.GSp4` and `TauCeti.GLSymplecticFin`:
Pfaffian determinant–similitude identity $\det(g) = \nu(g)^2$, central scalars `scalarCenter`,
the endoscopic group `GSpin4` with embedding `gspin4ToGSp4` and split representation `stdRep`,
centralizers and endoscopic character table, Schur's-lemma centralizer theorems and Gan–Takeda
conjugacy rigidity over algebraically closed fields, the twisted outer involution $\sigma$ on
$\mathrm{GL}_4(R) \times R^\times$, and nontrivial witnesses over $\mathbb{Q}$.

## Main declarations

* `SiegelGSp4.det_eq_similitude_sq`, `SiegelGSp4.glDet_eq_similitude_sq`, `SiegelGSp4.sympJ4`,
  `SiegelGSp4.scalarCenter`, `SiegelGSp4.GSpin4`, `SiegelGSp4.gspin4ToGSp4`, `SiegelGSp4.stdRep`,
  `SiegelGSp4.gl2Rep`, `SiegelGSp4.stdRepGSpin4EquivProd`.
* `SiegelGSp4.gsp4Centralizer`, `SiegelGSp4.sp4Centralizer`, `SiegelGSp4.EndoscopicCentralizer`,
  `SiegelGSp4.endoscopicCenterDiag`, `SiegelGSp4.endoscopicComponentMap`,
  `SiegelGSp4.endoscopicCentralizerToGSp4`, `SiegelGSp4.endoCharPlus`–`SiegelGSp4.endoCharTwo`.
* `SiegelGSp4.gsp4Centralizer_eq_range_scalarCenter_of_isSimple`,
  `SiegelGSp4.sp4Centralizer_eq_pm_one_of_isSimple`, `SiegelGSp4.gsp4CentralizerGSpin4Equiv`,
  `SiegelGSp4.sp4Centralizer_gspin4_iff`, `SiegelGSp4.sp4ComponentMap`.
* `SiegelGSp4.AreGSp4Conjugate`, `SiegelGSp4.areGSp4Conjugate_of_stdRep_equiv_stable`,
  `SiegelGSp4.areGSp4Conjugate_of_stdRep_equiv_endoscopic`, `SiegelGSp4.twistedGL4Involution`,
  `SiegelGSp4.twistedGL4Involution_involutive`, `SiegelGSp4.twistedGL4Involution_fixed_iff`.
-/

public section

open Matrix
open scoped MonoidAlgebra

namespace SiegelGSp4

/-! ### Determinant–Similitude Identity, Symplectic Form, and Center of $\mathrm{GSp}_4$ -/

section DetAndCenter
variable {R : Type*} [CommRing R]

private def pfaffian4 (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

private lemma pfaffian4_mul_JFin_mul_transpose (A : Matrix (Fin 4) (Fin 4) R) :
    pfaffian4 (A * TauCeti.JFin 2 R * Aᵀ) = -A.det := by
  have hE : ∀ i j : Fin 4, (A * TauCeti.JFin 2 R * Aᵀ) i j =
      A i 2 * A j 0 - A i 0 * A j 2 + A i 3 * A j 1 - A i 1 * A j 3 := fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, JFin_two_apply]
    norm_num; ring
  have h2s : (2 : Fin 3).succ = 3 := by decide
  have hsucc : ∀ (i : Fin 4) (j : Fin 3), i.succAbove j =
      if j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩ := by decide
  rw [pfaffian4, hE, hE, hE, hE, hE, hE, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, h2s, hsucc, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring

/-- **Determinant–similitude identity**: every $g \in \mathrm{GSp}_4(R)$ satisfies
$\det(g) = \nu(g)^2$. -/
@[simp, grind =] theorem det_eq_similitude_sq (g : GSp4 R) :
    g.1.val.det = (similitude g : R) ^ 2 := by
  have h1 := pfaffian4_mul_JFin_mul_transpose g.1.val; rw [mul_JFin_mul_transpose g] at h1
  have h2 : pfaffian4 ((similitude g : R) • TauCeti.JFin 2 R) = -((similitude g : R) ^ 2) := by
    simp only [pfaffian4, Matrix.smul_apply, smul_eq_mul, JFin_two_apply]; norm_num; ring
  rw [h2] at h1; exact neg_inj.mp h1.symm

/-- Unit-valued determinant–similitude identity: $\det_{\mathrm{GL}_4}(g) = \nu(g)^2$. -/
@[simp, grind =] theorem glDet_eq_similitude_sq (g : GSp4 R) :
    Matrix.GeneralLinearGroup.det g.1 = similitude g ^ 2 := Units.ext <| by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_pow_eq_pow_val, det_eq_similitude_sq]

variable (R) in
/-- The standard alternating matrix $J_4 = \mathrm{TauCeti.JFin}\;2\;R$ in $\mathrm{GSp}_4(R)$. -/
def sympJ4 : GSp4 R :=
  ⟨⟨TauCeti.JFin 2 R, -TauCeti.JFin 2 R,
      by rw [Matrix.mul_neg, TauCeti.JFin_mul_self, neg_neg],
      by rw [Matrix.neg_mul, TauCeti.JFin_mul_self, neg_neg]⟩,
    mem_GSp4_iff.mpr ⟨1, by
      change TauCeti.JFin 2 R * TauCeti.JFin 2 R * (TauCeti.JFin 2 R)ᵀ = (1 : R) • TauCeti.JFin 2 R
      rw [TauCeti.JFin_mul_self, TauCeti.JFin_transpose]; simp⟩⟩

@[simp, grind =] theorem sympJ4_val : (sympJ4 R).1.val = TauCeti.JFin 2 R := (rfl)

theorem sympJ4_inv_val : (sympJ4 R)⁻¹.1.val = -TauCeti.JFin 2 R := (rfl)

@[simp, grind =] theorem similitude_sympJ4 : similitude (sympJ4 R) = 1 := by
  rw [similitude_eq_iff, sympJ4_val, TauCeti.JFin_mul_self, TauCeti.JFin_transpose]; simp

private lemma scalarCenter_symplectic (a : Rˣ) :
    (Units.map (Matrix.scalar (Fin 4)).toMonoidHom a).val * TauCeti.JFin 2 R *
      (Units.map (Matrix.scalar (Fin 4)).toMonoidHom a).valᵀ =
      ((a ^ 2 : Rˣ) : R) • TauCeti.JFin 2 R := by
  change Matrix.scalar (Fin 4) (a : R) * TauCeti.JFin 2 R * (Matrix.scalar (Fin 4) (a : R))ᵀ = _
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, Units.val_pow_eq_pow_val, sq]

/-- The central scalar embedding $R^\times \to \mathrm{GSp}_4(R)$, $a \mapsto a \cdot I_4$. -/
def scalarCenter : Rˣ →* GSp4 R where
  toFun a := ⟨Units.map (Matrix.scalar (Fin 4)).toMonoidHom a,
    mem_GSp4_iff.mpr ⟨a ^ 2, scalarCenter_symplectic a⟩⟩
  map_one' := Subtype.ext (map_one _); map_mul' a b := Subtype.ext (map_mul _ a b)

/-- Matrix formula for `scalarCenter`: $a \cdot I_4$ as a scalar multiple of the identity. -/
theorem scalarCenter_def (a : Rˣ) :
    (scalarCenter a).1.val = (a : R) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  change Matrix.scalar (Fin 4) (a : R) = _; rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]

@[simp, grind =] theorem scalarCenter_apply (a : Rˣ) (i j : Fin 4) :
    (scalarCenter a).1.val i j = if i = j then (a : R) else 0 := by
  rw [scalarCenter_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp

/-- The similitude of `scalarCenter a` is $a^2$. -/
@[simp, grind =] theorem similitude_scalarCenter (a : Rˣ) : similitude (scalarCenter a) = a ^ 2 :=
  (similitude_eq_iff _ _).mpr (scalarCenter_symplectic a)

/-- `scalarCenter` is injective over any commutative ring $R$. -/
theorem scalarCenter_injective : Function.Injective (scalarCenter (R := R)) :=
  fun _ _ h ↦ Units.ext <| by
    simpa [scalarCenter_apply] using congrFun (congrFun (congrArg (fun x : GSp4 R ↦ x.1.val) h) 0) 0

/-- Every scalar matrix `scalarCenter a` lies in `Subgroup.center (GSp4 R)`. -/
theorem scalarCenter_mem_center (a : Rˣ) : scalarCenter a ∈ Subgroup.center (GSp4 R) := by
  rw [Subgroup.mem_center_iff]; intro g; apply Subtype.ext; apply Units.ext
  change g.1.val * (scalarCenter a).1.val = (scalarCenter a).1.val * g.1.val
  rw [scalarCenter_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
end DetAndCenter

/-! ### The Endoscopic Group $\mathrm{GSpin}_4$, Canonical Embedding, and Standard Representation -/

/-- Endoscopic group $\mathrm{GSpin}_4(R) = \{(g_1, g_2) \in \mathrm{GL}_2(R)^2 \mid
\det g_1 = \det g_2\}$. -/
def GSpin4 (R : Type*) [CommRing R] : Subgroup (GL (Fin 2) R × GL (Fin 2) R) where
  carrier := {p | p.1.val.det = p.2.val.det}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (a.1.val * b.1.val).det = (a.2.val * b.2.val).det
    rw [Matrix.det_mul, Matrix.det_mul, ha, hb]
  inv_mem' {p} hp := by
    have hu : Matrix.GeneralLinearGroup.det p.1 = Matrix.GeneralLinearGroup.det p.2 :=
      Units.ext (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hp)
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg (fun u ↦ (u⁻¹ : Rˣ).val) hu

section GSpin4Basic
variable {R : Type*} [CommRing R]

theorem GSpin4_def (p : GL (Fin 2) R × GL (Fin 2) R) :
    p ∈ GSpin4 R ↔ p.1.val.det = p.2.val.det := Iff.rfl

@[simp, grind =] theorem mem_GSpin4_iff {p : GL (Fin 2) R × GL (Fin 2) R} :
    p ∈ GSpin4 R ↔ p.1.val.det = p.2.val.det := Iff.rfl

/-- First projection $\mathrm{GSpin}_4(R) \to \mathrm{GL}_2(R)$. -/
def gspin4Fst : GSpin4 R →* GL (Fin 2) R := (MonoidHom.fst _ _).comp (GSpin4 R).subtype

/-- Second projection $\mathrm{GSpin}_4(R) \to \mathrm{GL}_2(R)$. -/
def gspin4Snd : GSpin4 R →* GL (Fin 2) R := (MonoidHom.snd _ _).comp (GSpin4 R).subtype

@[simp, grind =] theorem gspin4Fst_apply (x : GSpin4 R) : gspin4Fst x = x.1.1 := (rfl)

@[simp, grind =] theorem gspin4Snd_apply (x : GSpin4 R) : gspin4Snd x = x.1.2 := (rfl)

private def gspin4Matrix (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => A 0 0 | 0, 2 => A 0 1 | 2, 0 => A 1 0 | 2, 2 => A 1 1
    | 1, 1 => B 0 0 | 1, 3 => B 0 1 | 3, 1 => B 1 0 | 3, 3 => B 1 1 | _, _ => 0

private lemma gspin4Matrix_one : gspin4Matrix (1 : Matrix (Fin 2) (Fin 2) R) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gspin4Matrix]

private lemma gspin4Matrix_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) R) :
    gspin4Matrix (A₁ * A₂) (B₁ * B₂) = gspin4Matrix A₁ B₁ * gspin4Matrix A₂ B₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [gspin4Matrix, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private lemma diagonal_comm_gspin4Matrix (a b : R) (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix.diagonal ![a, b, a, b] * gspin4Matrix A B =
      gspin4Matrix A B * Matrix.diagonal ![a, b, a, b] := by
  ext i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [gspin4Matrix, mul_comm]

private lemma gspin4Matrix_symplectic {A B : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = B.det) :
    gspin4Matrix A B * TauCeti.JFin 2 R * (gspin4Matrix A B)ᵀ = A.det • TauCeti.JFin 2 R := by
  have hB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    simpa [Matrix.det_fin_two] using hdet.symm
  have hB' : B 0 1 * B 1 0 - B 0 0 * B 1 1 = A 0 1 * A 1 0 - A 0 0 * A 1 1 := by
    rw [← neg_sub, ← neg_sub (A 0 0 * A 1 1), hB]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [gspin4Matrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, JFin_two_apply, Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two]
  all_goals norm_num
  all_goals first
    | (rw [← sub_eq_add_neg]; exact hB')
    | (rw [← sub_eq_add_neg, mul_comm (B 1 1), mul_comm (B 1 0)]; exact hB) | ring

private def gspin4GL (x : GSpin4 R) : GL (Fin 4) R where
  val := gspin4Matrix x.1.1.val x.1.2.val; inv := gspin4Matrix x.1.1.inv x.1.2.inv
  val_inv := by rw [← gspin4Matrix_mul, Units.val_inv, Units.val_inv, gspin4Matrix_one]
  inv_val := by rw [← gspin4Matrix_mul, Units.inv_val, Units.inv_val, gspin4Matrix_one]

/-- Canonical endoscopic embedding $\mathrm{GSpin}_4(R) \hookrightarrow \mathrm{GSp}_4(R)$ placing
$(g_1, g_2)$ on the two orthogonal symplectic planes $(e_0, e_2)$ and $(e_1, e_3)$. -/
def gspin4ToGSp4 : GSpin4 R →* GSp4 R where
  toFun x := ⟨gspin4GL x, mem_GSp4_iff.mpr ⟨Matrix.GeneralLinearGroup.det x.1.1, by
    change gspin4Matrix x.1.1.val x.1.2.val * TauCeti.JFin 2 R *
      (gspin4Matrix x.1.1.val x.1.2.val)ᵀ = _
    rw [Matrix.GeneralLinearGroup.val_det_apply]; exact gspin4Matrix_symplectic x.2⟩⟩
  map_one' := Subtype.ext (Units.ext gspin4Matrix_one)
  map_mul' _ _ := Subtype.ext (Units.ext (gspin4Matrix_mul _ _ _ _))

@[simp, grind =] theorem gspin4ToGSp4_apply (x : GSpin4 R) (i j : Fin 4) :
    (gspin4ToGSp4 x).1.val i j = match i, j with
      | 0, 0 => x.1.1.val 0 0 | 0, 2 => x.1.1.val 0 1 | 2, 0 => x.1.1.val 1 0
      | 2, 2 => x.1.1.val 1 1 | 1, 1 => x.1.2.val 0 0 | 1, 3 => x.1.2.val 0 1
      | 3, 1 => x.1.2.val 1 0 | 3, 3 => x.1.2.val 1 1 | _, _ => 0 := (rfl)

/-- The endoscopic embedding `gspin4ToGSp4` is injective over any commutative ring $R$. -/
theorem gspin4ToGSp4_injective : Function.Injective (gspin4ToGSp4 (R := R)) := fun _ _ h ↦ by
  have hm := fun i j ↦ congrFun (congrFun (congrArg (fun g : GSp4 R ↦ g.1.val) h) i) j
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_)) <;>
    (ext i j; fin_cases i <;> fin_cases j)
  exacts [hm 0 0, hm 0 2, hm 2 0, hm 2 2, hm 1 1, hm 1 3, hm 3 1, hm 3 3]

/-- The similitude of `gspin4ToGSp4 x` is the common determinant $\det(g_1) = \det(g_2)$. -/
@[simp, grind =] theorem similitude_gspin4ToGSp4 (x : GSpin4 R) :
    similitude (gspin4ToGSp4 x) = Matrix.GeneralLinearGroup.det x.1.1 := by
  rw [similitude_eq_iff, Matrix.GeneralLinearGroup.val_det_apply]
  exact gspin4Matrix_symplectic x.2
end GSpin4Basic

section Representations
variable {k Γ : Type*} [CommRing k] [Monoid Γ]

/-- Standard $4$-dimensional representation of $\varphi : \Gamma \to \mathrm{GSp}_4(k)$. -/
def stdRep (φ : Γ →* GSp4 k) : Representation k Γ (Fin 4 → k) where
  toFun γ := Matrix.toLin' (φ γ).1.val; map_one' := by simp [Module.End.one_eq_id]
  map_mul' _ _ := by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]

theorem stdRep_def (φ : Γ →* GSp4 k) (γ : Γ) : stdRep φ γ = Matrix.toLin' (φ γ).1.val := (rfl)

@[simp, grind =] theorem stdRep_apply (φ : Γ →* GSp4 k) (γ : Γ) (v : Fin 4 → k) :
    stdRep φ γ v = (φ γ).1.val *ᵥ v := (rfl)

/-- Standard $2$-dimensional representation of $\rho : \Gamma \to \mathrm{GL}_2(k)$. -/
def gl2Rep (ρ : Γ →* GL (Fin 2) k) : Representation k Γ (Fin 2 → k) where
  toFun γ := Matrix.toLin' (ρ γ).val; map_one' := by simp [Module.End.one_eq_id]
  map_mul' _ _ := by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]

theorem gl2Rep_def (ρ : Γ →* GL (Fin 2) k) (γ : Γ) : gl2Rep ρ γ = Matrix.toLin' (ρ γ).val := (rfl)

@[simp, grind =] theorem gl2Rep_apply (ρ : Γ →* GL (Fin 2) k) (γ : Γ) (v : Fin 2 → k) :
    gl2Rep ρ γ v = (ρ γ).val *ᵥ v := (rfl)

variable (k) in
private def fin4EquivProdFin2 : (Fin 4 → k) ≃ₗ[k] (Fin 2 → k) × (Fin 2 → k) where
  toFun v := (![v 0, v 2], ![v 1, v 3]); invFun p := ![p.1 0, p.2 0, p.1 1, p.2 1]
  map_add' _ _ := by ext i <;> fin_cases i <;> simp
  map_smul' _ _ := by ext i <;> fin_cases i <;> simp
  left_inv _ := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext i <;> fin_cases i <;> rfl

/-- The standard representation of $\mathrm{gspin4ToGSp4} \circ \psi$ splits as the direct sum
of its two $2$-dimensional components. -/
noncomputable def stdRepGSpin4EquivProd (ψ : Γ →* GSpin4 k) :
    (stdRep (gspin4ToGSp4.comp ψ)).Equiv
      ((gl2Rep (gspin4Fst.comp ψ)).prod (gl2Rep (gspin4Snd.comp ψ))) :=
  Representation.Equiv.mk (fin4EquivProdFin2 k) fun γ ↦ by
    ext v i <;> fin_cases i <;>
      simp [fin4EquivProdFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
        gspin4ToGSp4_apply]

@[simp, grind =] theorem stdRepGSpin4EquivProd_apply (ψ : Γ →* GSpin4 k) (v : Fin 4 → k) :
    stdRepGSpin4EquivProd ψ v = (![v 0, v 2], ![v 1, v 3]) := (rfl)

@[simp, grind =] theorem stdRepGSpin4EquivProd_symm_apply (ψ : Γ →* GSpin4 k)
    (p : (Fin 2 → k) × (Fin 2 → k)) :
    (stdRepGSpin4EquivProd ψ).symm p = ![p.1 0, p.2 0, p.1 1, p.2 1] := (rfl)
end Representations

/-! ### Centralizers, Component Groups, and Endoscopic Character Table -/

section GeneralRing
variable {R : Type*} [CommRing R]

/-- The centralizer of $\varphi : \Gamma \to \mathrm{GSp}_4(R)$ inside $\mathrm{GSp}_4(R)$. -/
def gsp4Centralizer {Γ : Type*} [Monoid Γ] (φ : Γ →* GSp4 R) : Subgroup (GSp4 R) where
  carrier := {g | ∀ γ, g * φ γ = φ γ * g}; one_mem' _ := by simp
  mul_mem' {a b} ha hb γ := by rw [mul_assoc, hb γ, ← mul_assoc, ha γ, mul_assoc]
  inv_mem' {g} hg γ := by simpa [mul_assoc] using congrArg (fun x ↦ g⁻¹ * x * g⁻¹) (hg γ).symm

@[simp, grind =] theorem mem_gsp4Centralizer_iff {Γ : Type*} [Monoid Γ] (φ : Γ →* GSp4 R)
    {g : GSp4 R} : g ∈ gsp4Centralizer φ ↔ ∀ γ, g * φ γ = φ γ * g := Iff.rfl

/-- Symplectic centralizer $S_\varphi = \{g \in C_{\mathrm{GSp}_4}(\varphi) \mid \nu(g) = 1\}$. -/
def sp4Centralizer {Γ : Type*} [Monoid Γ] (φ : Γ →* GSp4 R) : Subgroup (GSp4 R) where
  carrier := {g | g ∈ gsp4Centralizer φ ∧ similitude g = 1}
  one_mem' := ⟨(gsp4Centralizer φ).one_mem, map_one similitude⟩
  mul_mem' {_ _} ha hb :=
    ⟨(gsp4Centralizer φ).mul_mem ha.1 hb.1, by rw [map_mul, ha.2, hb.2, mul_one]⟩
  inv_mem' {_} hg := ⟨(gsp4Centralizer φ).inv_mem hg.1, by rw [map_inv, hg.2, inv_one]⟩

@[simp, grind =] theorem mem_sp4Centralizer_iff {Γ : Type*} [Monoid Γ] (φ : Γ →* GSp4 R)
    {g : GSp4 R} : g ∈ sp4Centralizer φ ↔ g ∈ gsp4Centralizer φ ∧ similitude g = 1 := Iff.rfl

theorem sp4Centralizer_le_gsp4Centralizer {Γ : Type*} [Monoid Γ] (φ : Γ →* GSp4 R) :
    sp4Centralizer φ ≤ gsp4Centralizer φ := fun _ h ↦ h.1

theorem scalarCenter_mem_gsp4Centralizer {Γ : Type*} [Monoid Γ] (φ : Γ →* GSp4 R) (a : Rˣ) :
    scalarCenter a ∈ gsp4Centralizer φ := fun γ ↦
  ((Subgroup.mem_center_iff.mp (scalarCenter_mem_center a)) (φ γ)).symm

variable (R) in
/-- Abstract endoscopic centralizer $\{(a, b) \in R^\times \times R^\times \mid a^2 = b^2\}$. -/
def EndoscopicCentralizer : Subgroup (Rˣ × Rˣ) where
  carrier := {p | p.1 ^ 2 = p.2 ^ 2}; one_mem' := by simp
  mul_mem' {x y} hx hy := by change (x.1 * y.1) ^ 2 = (x.2 * y.2) ^ 2; rw [mul_pow, mul_pow, hx, hy]
  inv_mem' {x} hx := by change (x.1⁻¹) ^ 2 = (x.2⁻¹) ^ 2; rw [inv_pow, inv_pow, hx]

theorem EndoscopicCentralizer_def (p : Rˣ × Rˣ) :
    p ∈ EndoscopicCentralizer R ↔ p.1 ^ 2 = p.2 ^ 2 := Iff.rfl

@[simp, grind =] theorem mem_EndoscopicCentralizer_iff {p : Rˣ × Rˣ} :
    p ∈ EndoscopicCentralizer R ↔ p.1 ^ 2 = p.2 ^ 2 := Iff.rfl

/-- The diagonal center embedding $a \mapsto (a, a)$ into `EndoscopicCentralizer R`. -/
def endoscopicCenterDiag : Rˣ →* EndoscopicCentralizer R where
  toFun a := ⟨(a, a), rfl⟩; map_one' := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem endoscopicCenterDiag_apply (a : Rˣ) :
    (endoscopicCenterDiag a).1 = (a, a) := (rfl)

theorem endoscopicCenterDiag_injective : Function.Injective (endoscopicCenterDiag (R := R)) :=
  fun _ _ h ↦ congrArg (fun x : EndoscopicCentralizer R ↦ x.1.1) h

/-- The component-group homomorphism $(a, b) \mapsto a b^{-1}$ on `EndoscopicCentralizer R`. -/
def endoscopicComponentMap : EndoscopicCentralizer R →* Rˣ where
  toFun x := x.1.1 * x.1.2⁻¹; map_one' := by simp
  map_mul' x y := by
    change (x.1.1 * y.1.1) * (x.1.2 * y.1.2)⁻¹ = (x.1.1 * x.1.2⁻¹) * (y.1.1 * y.1.2⁻¹)
    rw [mul_inv, mul_mul_mul_comm]

@[simp, grind =] theorem endoscopicComponentMap_apply (x : EndoscopicCentralizer R) :
    endoscopicComponentMap x = x.1.1 * x.1.2⁻¹ := (rfl)

theorem endoscopicComponentMap_sq (x : EndoscopicCentralizer R) :
    endoscopicComponentMap x ^ 2 = 1 := by
  rw [endoscopicComponentMap_apply, mul_pow, inv_pow, x.2, mul_inv_cancel]

/-- The kernel of `endoscopicComponentMap` is `endoscopicCenterDiag.range`. -/
theorem ker_endoscopicComponentMap :
    (endoscopicComponentMap (R := R)).ker = (endoscopicCenterDiag (R := R)).range := by
  ext x; simp only [MonoidHom.mem_ker, MonoidHom.mem_range, endoscopicComponentMap_apply]
  exact ⟨fun h ↦ ⟨x.1.1, Subtype.ext (Prod.ext rfl (mul_inv_eq_one.mp h))⟩,
    by rintro ⟨a, rfl⟩; simp⟩

variable (R) in
/-- The distinguished sign element $(1, -1) \in \mathrm{EndoscopicCentralizer}(R)$. -/
def endoscopicSignElem : EndoscopicCentralizer R := ⟨(1, -1), by simp⟩

@[simp, grind =] theorem endoscopicSignElem_val : (endoscopicSignElem R).1 = (1, -1) := (rfl)

/-- Canonical embedding $\mathrm{EndoscopicCentralizer}(R) \hookrightarrow \mathrm{GSp}_4(R)$,
$(a, b) \mapsto \mathrm{diag}(a, b, a, b)$. -/
def endoscopicCentralizerToGSp4 : EndoscopicCentralizer R →* GSp4 R where
  toFun x := diagTorus (x.1.1, x.1.2, x.1.1 ^ 2)
  map_one' := by change diagTorus (1, 1, (1 : Rˣ) ^ 2) = 1; rw [one_pow]; exact map_one diagTorus
  map_mul' x y := by
    change diagTorus (x.1.1 * y.1.1, x.1.2 * y.1.2, (x.1.1 * y.1.1) ^ 2) = _
    rw [mul_pow]
    exact (diagTorus (R := R)).map_mul (x.1.1, x.1.2, x.1.1 ^ 2) (y.1.1, y.1.2, y.1.1 ^ 2)

/-- Explicit diagonal matrix formula for `endoscopicCentralizerToGSp4`. -/
theorem endoscopicCentralizerToGSp4_val (x : EndoscopicCentralizer R) :
    (endoscopicCentralizerToGSp4 x).1.val =
      Matrix.diagonal ![(x.1.1 : R), (x.1.2 : R), (x.1.1 : R), (x.1.2 : R)] := by
  have h1 : x.1.1⁻¹ * x.1.1 ^ 2 = x.1.1 := by rw [sq, inv_mul_cancel_left]
  have h2 : x.1.2⁻¹ * x.1.1 ^ 2 = x.1.2 := by rw [x.2, sq, inv_mul_cancel_left]
  change (diagTorus (x.1.1, x.1.2, x.1.1 ^ 2)).1.val = _; rw [diagTorus_def, h1, h2]

@[simp, grind =] theorem endoscopicCentralizerToGSp4_apply (x : EndoscopicCentralizer R)
    (i j : Fin 4) : (endoscopicCentralizerToGSp4 x).1.val i j =
      if i = j then ![(x.1.1 : R), (x.1.2 : R), (x.1.1 : R), (x.1.2 : R)] i else 0 := by
  rw [endoscopicCentralizerToGSp4_val, Matrix.diagonal_apply]

@[simp, grind =] theorem similitude_endoscopicCentralizerToGSp4 (x : EndoscopicCentralizer R) :
    similitude (endoscopicCentralizerToGSp4 x) = x.1.1 ^ 2 :=
  similitude_diagTorus x.1.1 x.1.2 (x.1.1 ^ 2)

/-- `endoscopicCentralizerToGSp4` is injective over any commutative ring $R$. -/
theorem endoscopicCentralizerToGSp4_injective :
    Function.Injective (endoscopicCentralizerToGSp4 (R := R)) := fun _ _ h ↦ by
  have hm := congrArg (fun g : GSp4 R ↦ g.1.val) h
  apply Subtype.ext; apply Prod.ext <;> apply Units.ext
  · simpa [endoscopicCentralizerToGSp4_apply] using congrFun (congrFun hm 0) 0
  · simpa [endoscopicCentralizerToGSp4_apply] using congrFun (congrFun hm 1) 1

@[simp] theorem endoscopicCentralizerToGSp4_comp_endoscopicCenterDiag :
    (endoscopicCentralizerToGSp4 (R := R)).comp endoscopicCenterDiag = scalarCenter := by
  ext a i j
  fin_cases i <;> fin_cases j <;> simp [endoscopicCentralizerToGSp4_apply, scalarCenter_apply]

/-- Every element of `endoscopicCentralizerToGSp4` commutes with `gspin4ToGSp4`. -/
theorem endoscopicCentralizerToGSp4_comm_gspin4ToGSp4 (x : EndoscopicCentralizer R)
    (y : GSpin4 R) : endoscopicCentralizerToGSp4 x * gspin4ToGSp4 y =
      gspin4ToGSp4 y * endoscopicCentralizerToGSp4 x := Subtype.ext <| Units.ext <| by
  change (endoscopicCentralizerToGSp4 x).1.val * (gspin4ToGSp4 y).1.val =
    (gspin4ToGSp4 y).1.val * (endoscopicCentralizerToGSp4 x).1.val
  rw [endoscopicCentralizerToGSp4_val]; exact diagonal_comm_gspin4Matrix _ _ y.1.1.val y.1.2.val

/-- The trivial character `1` on `EndoscopicCentralizer R`. -/
def endoCharPlus : EndoscopicCentralizer R →* Rˣ := 1

/-- The sign/component character `(a, b) ↦ a * b⁻¹` on `EndoscopicCentralizer R`. -/
def endoCharMinus : EndoscopicCentralizer R →* Rˣ := endoscopicComponentMap

/-- The first coordinate character `(a, b) ↦ a` on `EndoscopicCentralizer R`. -/
def endoCharOne : EndoscopicCentralizer R →* Rˣ where
  toFun x := x.1.1; map_one' := rfl; map_mul' _ _ := rfl

/-- The second coordinate character `(a, b) ↦ b` on `EndoscopicCentralizer R`. -/
def endoCharTwo : EndoscopicCentralizer R →* Rˣ where
  toFun x := x.1.2; map_one' := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem endoCharPlus_apply (x : EndoscopicCentralizer R) :
    endoCharPlus x = 1 := (rfl)

@[simp, grind =] theorem endoCharMinus_apply (x : EndoscopicCentralizer R) :
    endoCharMinus x = x.1.1 * x.1.2⁻¹ := (rfl)

@[simp, grind =] theorem endoCharOne_apply (x : EndoscopicCentralizer R) :
    endoCharOne x = x.1.1 := (rfl)

@[simp, grind =] theorem endoCharTwo_apply (x : EndoscopicCentralizer R) :
    endoCharTwo x = x.1.2 := (rfl)

@[simp] theorem endoCharPlus_comp_endoscopicCenterDiag :
    (endoCharPlus (R := R)).comp endoscopicCenterDiag = 1 := MonoidHom.ext fun _ ↦ rfl

@[simp] theorem endoCharMinus_comp_endoscopicCenterDiag :
    (endoCharMinus (R := R)).comp endoscopicCenterDiag = 1 :=
  MonoidHom.ext fun _ ↦ by simp [endoCharMinus_apply]

@[simp] theorem endoCharOne_comp_endoscopicCenterDiag :
    (endoCharOne (R := R)).comp endoscopicCenterDiag = MonoidHom.id Rˣ := MonoidHom.ext fun _ ↦ rfl

@[simp] theorem endoCharTwo_comp_endoscopicCenterDiag :
    (endoCharTwo (R := R)).comp endoscopicCenterDiag = MonoidHom.id Rˣ := MonoidHom.ext fun _ ↦ rfl

@[simp] theorem endoCharMinus_mul_self : (endoCharMinus (R := R)) * endoCharMinus = endoCharPlus :=
  MonoidHom.ext fun x ↦ by simpa [sq] using endoscopicComponentMap_sq x

@[simp] theorem endoCharMinus_mul_endoCharOne :
    (endoCharMinus (R := R)) * endoCharOne = endoCharTwo := MonoidHom.ext fun x ↦ by
  change x.1.1 * x.1.2⁻¹ * x.1.1 = x.1.2; rw [mul_right_comm, ← sq, x.2, sq, mul_inv_cancel_right]

@[simp] theorem endoCharMinus_mul_endoCharTwo :
    (endoCharMinus (R := R)) * endoCharTwo = endoCharOne := MonoidHom.ext fun x ↦ by
  change x.1.1 * x.1.2⁻¹ * x.1.2 = x.1.1; exact inv_mul_cancel_right _ _

@[simp] theorem endoCharOne_inv_mul_endoCharTwo :
    (endoCharOne (R := R))⁻¹ * endoCharTwo = endoCharMinus := MonoidHom.ext fun x ↦ by
  change x.1.1⁻¹ * x.1.2 = x.1.1 * x.1.2⁻¹
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← sq, ← x.2, sq, inv_mul_cancel_left]

@[simp] theorem endoCharOne_mul_endoCharTwo_inv :
    (endoCharOne (R := R)) * (endoCharTwo (R := R))⁻¹ = endoCharMinus := MonoidHom.ext fun _ ↦ rfl

theorem endoCharPlus_endoscopicSignElem : endoCharPlus (endoscopicSignElem R) = 1 := by simp

theorem endoCharMinus_endoscopicSignElem :
    endoCharMinus (endoscopicSignElem R) = -1 := by simp

theorem endoCharOne_endoscopicSignElem : endoCharOne (endoscopicSignElem R) = 1 := by simp

theorem endoCharTwo_endoscopicSignElem : endoCharTwo (endoscopicSignElem R) = -1 := by simp
end GeneralRing

/-! ### Schur's Lemma Computation of Stable and Endoscopic Centralizers -/

section AlgClosedCentralizers
variable {k Γ : Type*} [Field k] [Monoid Γ]

private lemma units_sq_eq_one_iff {u : kˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have hval : (u : k) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  exact (sq_eq_one_iff.mp hval).imp Units.ext Units.ext

private lemma det_diagonal_endo (a b : k) :
    (Matrix.diagonal ![a, b, a, b]).det = a ^ 2 * b ^ 2 := by
  simp [Matrix.det_diagonal, Fin.prod_univ_four]; ring

variable [IsAlgClosed k]

private lemma intertwining_matrix_eq_scalar_of_isSimple
    {n : ℕ} (ρ : Representation k Γ (Fin n → k)) [IsSimpleModule k[Γ] ρ.asModule]
    {M : Matrix (Fin n) (Fin n) k} (hM : ∀ γ, Matrix.toLin' M ∘ₗ ρ γ = ρ γ ∘ₗ Matrix.toLin' M) :
    ∃ c : k, M = c • (1 : Matrix (Fin n) (Fin n) k) := by
  have _ : ρ.IsIrreducible :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mpr inferInstance
  let f : ρ.IntertwiningMap ρ := ⟨Matrix.toLin' M, hM⟩
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 f
  refine ⟨c, Matrix.toLin'.injective ?_⟩
  have hid : (1 : ρ.IntertwiningMap ρ).toLinearMap = LinearMap.id := rfl
  simpa [f, map_smul, Matrix.toLin'_one, hid] using
    congrArg Representation.IntertwiningMap.toLinearMap hc.symm

/-- **Stable centralizer theorem**: over an algebraically closed field $k$, if `(stdRep φ).asModule`
is simple, then `gsp4Centralizer φ` equals the range of `scalarCenter`. -/
theorem gsp4Centralizer_eq_range_scalarCenter_of_isSimple
    (φ : Γ →* GSp4 k) [IsSimpleModule k[Γ] (stdRep φ).asModule] :
    gsp4Centralizer φ = (scalarCenter (R := k)).range := by
  ext g; constructor
  · intro hg
    obtain ⟨c, hc⟩ := intertwining_matrix_eq_scalar_of_isSimple (stdRep φ) (M := g.1.val) fun γ ↦ by
      change Matrix.toLin' g.1.val ∘ₗ Matrix.toLin' (φ γ).1.val =
        Matrix.toLin' (φ γ).1.val ∘ₗ Matrix.toLin' g.1.val
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
      exact congrArg Matrix.toLin' (congrArg (fun x : GSp4 k ↦ x.1.val) (hg γ))
    have hc_ne : c ≠ 0 := by
      rintro rfl; have hd := ((Matrix.isUnit_iff_isUnit_det g.1.val).mp g.1.isUnit).ne_zero
      simp [hc] at hd
    exact ⟨Units.mk0 c hc_ne, Subtype.ext (Units.ext (by rw [scalarCenter_def, Units.val_mk0, hc]))⟩
  · rintro ⟨a, rfl⟩; exact scalarCenter_mem_gsp4Centralizer φ a

/-- In the stable regime over $k$, every element of `sp4Centralizer φ` is $\pm I_4$. -/
theorem sp4Centralizer_eq_pm_one_of_isSimple
    (φ : Γ →* GSp4 k) [IsSimpleModule k[Γ] (stdRep φ).asModule]
    {g : GSp4 k} (hg : g ∈ sp4Centralizer φ) : g = 1 ∨ g = scalarCenter (-1) := by
  rcases (gsp4Centralizer_eq_range_scalarCenter_of_isSimple φ ▸ hg.1) with ⟨a, rfl⟩
  exact (units_sq_eq_one_iff (by simpa using hg.2 : a ^ 2 = 1)).imp
    (fun h ↦ by rw [h, map_one]) (fun h ↦ by rw [h])

section EndoscopicCentralizer
variable (ψ : Γ →* GSpin4 k)
  [IsSimpleModule k[Γ] (gl2Rep (gspin4Fst.comp ψ)).asModule]
  [IsSimpleModule k[Γ] (gl2Rep (gspin4Snd.comp ψ)).asModule]
  [IsEmpty ((gl2Rep (gspin4Fst.comp ψ)).Equiv (gl2Rep (gspin4Snd.comp ψ)))]

private lemma intertwining_matrix_gspin4_diagonal {M : Matrix (Fin 4) (Fin 4) k}
    (hM : ∀ γ, M * (gspin4ToGSp4 (ψ γ)).1.val = (gspin4ToGSp4 (ψ γ)).1.val * M) :
    ∃ a b : k, M = Matrix.diagonal ![a, b, a, b] := by
  let ρ₁ := gl2Rep (gspin4Fst.comp ψ); let ρ₂ := gl2Rep (gspin4Snd.comp ψ)
  have _ : ρ₁.IsIrreducible :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ₁).mpr inferInstance
  have _ : ρ₂.IsIrreducible :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ₂).mpr inferInstance
  have _ : IsEmpty (ρ₂.Equiv ρ₁) := ⟨fun e ↦ IsEmpty.false e.symm⟩
  let e := stdRepGSpin4EquivProd ψ
  let f : (stdRep (gspin4ToGSp4.comp ψ)).IntertwiningMap (stdRep (gspin4ToGSp4.comp ψ)) :=
    ⟨Matrix.toLin' M, fun γ ↦ by
      change Matrix.toLin' M ∘ₗ Matrix.toLin' (gspin4ToGSp4 (ψ γ)).1.val =
        Matrix.toLin' (gspin4ToGSp4 (ψ γ)).1.val ∘ₗ Matrix.toLin' M
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hM γ]⟩
  let h := e.toIntertwiningMap.comp (f.comp e.symm.toIntertwiningMap)
  let p₁ := Representation.IntertwiningMap.fst k ρ₁ ρ₂
  let p₂ := Representation.IntertwiningMap.snd k ρ₁ ρ₂
  let i₁ := Representation.IntertwiningMap.inl k ρ₁ ρ₂
  let i₂ := Representation.IntertwiningMap.inr k ρ₁ ρ₂
  have hh₁₂ : p₁.comp (h.comp i₂) = 0 := Subsingleton.elim _ _
  have hh₂₁ : p₂.comp (h.comp i₁) = 0 := Subsingleton.elim _ _
  obtain ⟨a, ha⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ₁)).2
      (p₁.comp (h.comp i₁))
  obtain ⟨b, hb⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ₂)).2
      (p₂.comp (h.comp i₂))
  have hh_apply : ∀ p : (Fin 2 → k) × (Fin 2 → k), h p = (a • p.1, b • p.2) := fun ⟨u, w⟩ ↦ by
    have hsp : (u, w) = i₁ u + i₂ w := by
      ext j <;> simp [i₁, i₂, Representation.IntertwiningMap.inl,
        Representation.IntertwiningMap.inr, Representation.IntertwiningMap.prod]
    exact Prod.ext
      (by rw [congrArg (fun x ↦ (h x).1) hsp,
        show (h (i₁ u + i₂ w)).1 = (p₁.comp (h.comp i₁)) u + (p₁.comp (h.comp i₂)) w by
          simp [p₁, map_add], ← ha, hh₁₂]; simp)
      (by rw [congrArg (fun x ↦ (h x).2) hsp,
        show (h (i₁ u + i₂ w)).2 = (p₂.comp (h.comp i₁)) u + (p₂.comp (h.comp i₂)) w by
          simp [p₂, map_add], ← hb, hh₂₁]; simp)
  refine ⟨a, b, Matrix.toLin'.injective (LinearMap.ext fun v ↦ funext fun i ↦ ?_)⟩
  have hi := congrFun (show M *ᵥ v = e.symm (a • (e v).1, b • (e v).2) by
    simpa [f, hh_apply] using congrArg e.symm (show e (f v) = h (e v) by simp [h])) i
  fin_cases i <;>
    simpa [e, Matrix.toLin'_apply, Matrix.mulVec_diagonal, stdRepGSpin4EquivProd_apply,
      stdRepGSpin4EquivProd_symm_apply] using hi

/-- **Endoscopic centralizer range theorem**: if $\varphi = \mathrm{gspin4ToGSp4} \circ \psi$ has
simple non-isomorphic $2$-dimensional components over $k$, then `gsp4Centralizer φ` equals the
range of `endoscopicCentralizerToGSp4`. -/
theorem gsp4Centralizer_gspin4_eq_range :
    gsp4Centralizer (gspin4ToGSp4.comp ψ) = (endoscopicCentralizerToGSp4 (R := k)).range := by
  ext g; constructor
  · intro hg
    obtain ⟨a, b, hab⟩ := intertwining_matrix_gspin4_diagonal ψ (M := g.1.val) fun γ ↦
      congrArg (fun x : GSp4 k ↦ x.1.val) (hg γ)
    have hdet : a ^ 2 * b ^ 2 ≠ 0 := by
      rw [← det_diagonal_endo, ← hab]
      exact ((Matrix.isUnit_iff_isUnit_det g.1.val).mp g.1.isUnit).ne_zero
    have h20 := congrFun (congrFun (mul_JFin_mul_transpose g) 2) 0
    have h31 := congrFun (congrFun (mul_JFin_mul_transpose g) 3) 1
    rw [hab] at h20 h31
    simp only [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.smul_apply, smul_eq_mul, JFin_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h20 h31
    let ua : kˣ := Units.mk0 a (fun h ↦ hdet (by simp [h]))
    let ub : kˣ := Units.mk0 b (fun h ↦ hdet (by simp [h]))
    have hsq : ua ^ 2 = ub ^ 2 := Units.ext <| by
      simpa [ua, ub, sq] using
        (by simpa using h20 : a * a = (similitude g : k)).trans (by simpa using h31.symm)
    exact ⟨⟨(ua, ub), hsq⟩,
      Subtype.ext (Units.ext (by rw [endoscopicCentralizerToGSp4_val, hab]; rfl))⟩
  · rintro ⟨x, rfl⟩ γ; exact endoscopicCentralizerToGSp4_comm_gspin4ToGSp4 x (ψ γ)

/-- **Endoscopic centralizer isomorphism**: `gsp4Centralizer (gspin4ToGSp4.comp ψ) ≃*
EndoscopicCentralizer k` for simple non-isomorphic $2$-dimensional components over $k$. -/
noncomputable def gsp4CentralizerGSpin4Equiv :
    gsp4Centralizer (gspin4ToGSp4.comp ψ) ≃* EndoscopicCentralizer k :=
  (MulEquiv.subgroupCongr (gsp4Centralizer_gspin4_eq_range ψ)).trans
    (MulEquiv.ofBijective (endoscopicCentralizerToGSp4 (R := k)).rangeRestrict
      ⟨fun _ _ h ↦ endoscopicCentralizerToGSp4_injective (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩).symm

@[simp] theorem gsp4CentralizerGSpin4Equiv_symm_apply (x : EndoscopicCentralizer k) :
    ((gsp4CentralizerGSpin4Equiv ψ).symm x).1 = endoscopicCentralizerToGSp4 x := by
  simp [gsp4CentralizerGSpin4Equiv]; rfl

/-- Characterization of $S_\varphi$ as $\mathrm{diag}(\varepsilon_1, \varepsilon_2,
\varepsilon_1, \varepsilon_2)$ with $\varepsilon_1^2 = \varepsilon_2^2 = 1$. -/
theorem sp4Centralizer_gspin4_iff (g : GSp4 k) :
    g ∈ sp4Centralizer (gspin4ToGSp4.comp ψ) ↔
      ∃ (a b : kˣ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1), g = endoscopicCentralizerToGSp4
        ⟨(a, b), mem_EndoscopicCentralizer_iff.mpr (ha.trans hb.symm)⟩ := by
  constructor
  · intro hg; rcases (gsp4Centralizer_gspin4_eq_range ψ ▸ hg.1) with ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
    have ha : a ^ 2 = 1 := by simpa [similitude_endoscopicCentralizerToGSp4] using hg.2
    exact ⟨a, b, ha, hab.symm.trans ha, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(gsp4Centralizer_gspin4_eq_range ψ).symm ▸ ⟨_, rfl⟩,
      by simpa [similitude_endoscopicCentralizerToGSp4] using ha⟩

/-- The component-group homomorphism $S_\varphi \to k^\times$ via `endoscopicComponentMap`. -/
noncomputable def sp4ComponentMap : sp4Centralizer (gspin4ToGSp4.comp ψ) →* kˣ :=
  endoscopicComponentMap.comp ((gsp4CentralizerGSpin4Equiv ψ).toMonoidHom.comp
    (Subgroup.inclusion (sp4Centralizer_le_gsp4Centralizer _)))

/-- Exactness at $S_\varphi$: the kernel of `sp4ComponentMap ψ` is $\{\pm I_4\}$. -/
theorem sp4ComponentMap_ker (g : sp4Centralizer (gspin4ToGSp4.comp ψ)) :
    g ∈ (sp4ComponentMap ψ).ker ↔ g.1 = 1 ∨ g.1 = scalarCenter (-1) := by
  set x := gsp4CentralizerGSpin4Equiv ψ ⟨g.1, g.2.1⟩
  have hgx : endoscopicCentralizerToGSp4 x = g.1 := by
    simpa only [gsp4CentralizerGSpin4Equiv_symm_apply] using
      congrArg Subtype.val ((gsp4CentralizerGSpin4Equiv ψ).symm_apply_apply ⟨g.1, g.2.1⟩)
  constructor
  · intro hker
    have hx : x ∈ (endoscopicComponentMap (R := k)).ker := hker
    rcases (ker_endoscopicComponentMap (R := k) ▸ hx) with ⟨a, ha⟩
    have hga : g.1 = scalarCenter a := by
      rw [← hgx, ← ha]
      exact DFunLike.congr_fun endoscopicCentralizerToGSp4_comp_endoscopicCenterDiag a
    exact (units_sq_eq_one_iff (by rw [← similitude_scalarCenter a, ← hga, g.2.2] : a ^ 2 = 1)).imp
      (fun h ↦ by rw [hga, h, map_one]) (fun h ↦ by rw [hga, h])
  · intro hpm
    have hmem : x ∈ (endoscopicCenterDiag (R := k)).range := hpm.elim
      (fun h1 ↦ ⟨1, endoscopicCentralizerToGSp4_injective (by rw [hgx, h1, map_one, map_one])⟩)
      (fun h1 ↦ ⟨-1, endoscopicCentralizerToGSp4_injective (by
        rw [hgx, h1]
        exact DFunLike.congr_fun endoscopicCentralizerToGSp4_comp_endoscopicCenterDiag (-1))⟩)
    rwa [← ker_endoscopicComponentMap] at hmem

/-- Surjectivity onto the $2$-torsion component group: `range (sp4ComponentMap ψ)` is
$\{u \in k^\times \mid u^2 = 1\}$. -/
theorem sp4ComponentMap_range (u : kˣ) : u ∈ (sp4ComponentMap ψ).range ↔ u ^ 2 = 1 := by
  refine ⟨by rintro ⟨g, rfl⟩; exact endoscopicComponentMap_sq _, fun hu ↦ ?_⟩
  rcases units_sq_eq_one_iff hu with rfl | rfl
  · exact ⟨1, map_one _⟩
  · let s : sp4Centralizer (gspin4ToGSp4.comp ψ) :=
      ⟨endoscopicCentralizerToGSp4 (endoscopicSignElem k),
        (sp4Centralizer_gspin4_iff ψ _).mpr ⟨1, -1, by simp, by simp, rfl⟩⟩
    have hmap : gsp4CentralizerGSpin4Equiv ψ ⟨s.1, s.2.1⟩ = endoscopicSignElem k :=
      (gsp4CentralizerGSpin4Equiv ψ).symm.injective (Subtype.ext <| by
        rw [MulEquiv.symm_apply_apply, gsp4CentralizerGSpin4Equiv_symm_apply])
    exact ⟨s, by change endoscopicComponentMap (gsp4CentralizerGSpin4Equiv ψ ⟨s.1, s.2.1⟩) = -1
                 rw [hmap]; simp⟩
end EndoscopicCentralizer
end AlgClosedCentralizers

/-! ### Gan–Takeda Conjugacy Rigidity (Lemma 6.1) -/

section ConjugacyBasic
variable {k Γ : Type*} [CommRing k] [Monoid Γ]

/-- Two homomorphisms $\varphi_1, \varphi_2 : \Gamma \to \mathrm{GSp}_4(k)$ are
$\mathrm{GSp}_4$-conjugate if $\varphi_2(\gamma) = g \varphi_1(\gamma) g^{-1}$ for some
$g \in \mathrm{GSp}_4(k)$. -/
def AreGSp4Conjugate (φ₁ φ₂ : Γ →* GSp4 k) : Prop := ∃ g : GSp4 k, ∀ γ, φ₂ γ = g * φ₁ γ * g⁻¹

theorem AreGSp4Conjugate_def (φ₁ φ₂ : Γ →* GSp4 k) :
    AreGSp4Conjugate φ₁ φ₂ ↔ ∃ g : GSp4 k, ∀ γ, φ₂ γ = g * φ₁ γ * g⁻¹ := Iff.rfl

@[simp, grind =] theorem areGSp4Conjugate_iff (φ₁ φ₂ : Γ →* GSp4 k) :
    AreGSp4Conjugate φ₁ φ₂ ↔ ∃ g : GSp4 k, ∀ γ, φ₂ γ = g * φ₁ γ * g⁻¹ := Iff.rfl

theorem AreGSp4Conjugate.refl (φ : Γ →* GSp4 k) : AreGSp4Conjugate φ φ := ⟨1, fun _ ↦ by simp⟩

theorem AreGSp4Conjugate.symm {φ₁ φ₂ : Γ →* GSp4 k} (h : AreGSp4Conjugate φ₁ φ₂) :
    AreGSp4Conjugate φ₂ φ₁ := by rcases h with ⟨g, hg⟩; exact ⟨g⁻¹, fun γ ↦ by rw [hg γ]; group⟩

theorem AreGSp4Conjugate.trans {φ₁ φ₂ φ₃ : Γ →* GSp4 k}
    (h₁₂ : AreGSp4Conjugate φ₁ φ₂) (h₂₃ : AreGSp4Conjugate φ₂ φ₃) : AreGSp4Conjugate φ₁ φ₃ := by
  rcases h₁₂ with ⟨g₁, hg₁⟩; rcases h₂₃ with ⟨g₂, hg₂⟩
  exact ⟨g₂ * g₁, fun γ ↦ by rw [hg₂ γ, hg₁ γ]; group⟩

/-- `AreGSp4Conjugate` is an equivalence relation on `Γ →* GSp4 k`. -/
theorem equivalence_areGSp4Conjugate : Equivalence (AreGSp4Conjugate (k := k) (Γ := Γ)) :=
  ⟨AreGSp4Conjugate.refl, AreGSp4Conjugate.symm, AreGSp4Conjugate.trans⟩

/-- $\mathrm{GSp}_4$-conjugate homomorphisms have identical similitude characters. -/
theorem similitude_eq_of_areGSp4Conjugate {φ₁ φ₂ : Γ →* GSp4 k}
    (h : AreGSp4Conjugate φ₁ φ₂) : similitude.comp φ₁ = similitude.comp φ₂ := by
  rcases h with ⟨g, hg⟩; refine MonoidHom.ext fun γ ↦ ?_
  have h1 := congrArg similitude (hg γ); simp only [MonoidHom.comp_apply, map_mul, map_inv] at h1 ⊢
  rw [h1, mul_comm (similitude g), mul_inv_cancel_right]

/-- $\mathrm{GSp}_4$-conjugate homomorphisms have equivalent standard representations. -/
noncomputable def stdRepEquivOfConj {φ₁ φ₂ : Γ →* GSp4 k} (g : GSp4 k)
    (hg : ∀ γ, φ₂ γ = g * φ₁ γ * g⁻¹) : (stdRep φ₁).Equiv (stdRep φ₂) :=
  Representation.Equiv.mk (LinearEquiv.ofLinearMap (Matrix.toLin' g.1.val) (Matrix.toLin' g⁻¹.1.val)
    (by rw [← Matrix.toLin'_mul, Subgroup.coe_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Subgroup.coe_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.toLin'_one])) fun γ ↦ by
    have hmul : g.1.val * (φ₁ γ).1.val = (φ₂ γ).1.val * g.1.val :=
      congrArg (fun x : GSp4 k ↦ x.1.val) (by rw [hg γ]; group : g * φ₁ γ = φ₂ γ * g)
    change Matrix.toLin' g.1.val ∘ₗ Matrix.toLin' (φ₁ γ).1.val =
      Matrix.toLin' (φ₂ γ).1.val ∘ₗ Matrix.toLin' g.1.val
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hmul]

private def glOfRepEquiv {φ₁ φ₂ : Γ →* GSp4 k} (e : (stdRep φ₁).Equiv (stdRep φ₂)) :
    GL (Fin 4) k where
  val := LinearMap.toMatrix' e.toLinearMap; inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by rw [← LinearMap.toMatrix'_comp, show e.toLinearMap ∘ₗ e.symm.toLinearMap =
    LinearMap.id by ext v; simp, LinearMap.toMatrix'_id]
  inv_val := by rw [← LinearMap.toMatrix'_comp, show e.symm.toLinearMap ∘ₗ e.toLinearMap =
    LinearMap.id by ext v; simp, LinearMap.toMatrix'_id]

private lemma glOfRepEquiv_conj {φ₁ φ₂ : Γ →* GSp4 k} (e : (stdRep φ₁).Equiv (stdRep φ₂)) (γ : Γ) :
    (φ₂ γ).1.val = (glOfRepEquiv e).val * (φ₁ γ).1.val * (glOfRepEquiv e)⁻¹.val := by
  have hmat : (glOfRepEquiv e).val * (φ₁ γ).1.val = (φ₂ γ).1.val * (glOfRepEquiv e).val := by
    simpa [glOfRepEquiv, stdRep_def, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using
      congrArg LinearMap.toMatrix' (e.isIntertwining' γ)
  rw [hmat, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
end ConjugacyBasic

section ConjugacyAlgClosed
variable {k Γ : Type*} [Field k] [Monoid Γ]

private def pullbackForm (P : GL (Fin 4) k) : Matrix (Fin 4) (Fin 4) k :=
  (P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ) * (-TauCeti.JFin 2 k)

private lemma pullbackForm_mul_JFin (P : GL (Fin 4) k) :
    pullbackForm P * TauCeti.JFin 2 k = P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ := by
  simp only [pullbackForm, Matrix.mul_assoc, Matrix.neg_mul, TauCeti.JFin_mul_self, neg_neg,
    Matrix.mul_one]

private lemma det_pullbackForm_ne_zero (P : GL (Fin 4) k) : (pullbackForm P).det ≠ 0 := by
  have hP : P⁻¹.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp P⁻¹.isUnit).ne_zero
  have hJ : (TauCeti.JFin 2 k).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (TauCeti.isUnit_JFin 2 k)).ne_zero
  simp only [pullbackForm, Matrix.det_mul, Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP hJ) hP) (by simpa using hJ)

private lemma pullbackForm_comm_of_similitude_eq {φ₁ φ₂ : Γ →* GSp4 k}
    (e : (stdRep φ₁).Equiv (stdRep φ₂)) (hsim : similitude.comp φ₁ = similitude.comp φ₂) (γ : Γ) :
    (φ₁ γ).1.val * pullbackForm (glOfRepEquiv e) =
      pullbackForm (glOfRepEquiv e) * (φ₁ γ).1.val := by
  set P := glOfRepEquiv e
  have hPinv : P⁻¹.val * P.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hPinvT : P.valᵀ * P⁻¹.valᵀ = 1 := by rw [← Matrix.transpose_mul, hPinv, Matrix.transpose_one]
  have h2 := mul_JFin_mul_transpose (φ₂ γ)
  have hsimγ : similitude (φ₁ γ) = similitude (φ₂ γ) := DFunLike.congr_fun hsim γ
  rw [← hsimγ, glOfRepEquiv_conj e γ] at h2
  have hA : (φ₁ γ).1.val * (P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ) * (φ₁ γ).1.valᵀ =
      (similitude (φ₁ γ) : k) • (P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ) := by
    have hL := congrArg (fun X ↦ P⁻¹.val * X * P⁻¹.valᵀ) h2
    calc (φ₁ γ).1.val * (P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ) * (φ₁ γ).1.valᵀ
        = P⁻¹.val * ((P.val * (φ₁ γ).1.val * P⁻¹.val) * TauCeti.JFin 2 k *
            (P.val * (φ₁ γ).1.val * P⁻¹.val)ᵀ) * P⁻¹.valᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P⁻¹.val P.val, hPinv, Matrix.one_mul, hPinvT, Matrix.mul_one]
      _ = (similitude (φ₁ γ) : k) • (P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ) := by
            rw [hL]; simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hφ1inv : (φ₁ γ).1.valᵀ * (-TauCeti.JFin 2 k) * (φ₁ γ).1.val =
      (similitude (φ₁ γ) : k) • (-TauCeti.JFin 2 k) := by
    have hmul : (φ₁ γ)⁻¹.1.val * (φ₁ γ).1.val = 1 := by
      rw [Subgroup.coe_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [inv_val_eq_symplectic_adj (φ₁ γ)] at hmul
    have hu : (similitude (φ₁ γ) : k) * ((similitude (φ₁ γ))⁻¹ : kˣ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hstep := congrArg (fun X ↦ (similitude (φ₁ γ) : k) • (TauCeti.JFin 2 k * X)) hmul
    rw [Matrix.mul_one, neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, smul_smul, hu, one_smul] at hstep
    simp only [← Matrix.mul_assoc, TauCeti.JFin_mul_self, Matrix.neg_mul, neg_neg,
      Matrix.one_mul] at hstep
    simpa only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc] using
      congrArg (fun X ↦ -X) hstep
  apply smul_right_injective (Matrix (Fin 4) (Fin 4) k) (similitude (φ₁ γ)).ne_zero
  calc (similitude (φ₁ γ) : k) • ((φ₁ γ).1.val * pullbackForm P)
      = (φ₁ γ).1.val * (P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ) *
          ((similitude (φ₁ γ) : k) • (-TauCeti.JFin 2 k)) := by
          simp only [pullbackForm, Matrix.mul_smul, Matrix.mul_assoc]
    _ = ((φ₁ γ).1.val * (P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ) * (φ₁ γ).1.valᵀ) *
          (-TauCeti.JFin 2 k) * (φ₁ γ).1.val := by rw [← hφ1inv]; simp only [Matrix.mul_assoc]
    _ = (similitude (φ₁ γ) : k) • (pullbackForm P * (φ₁ γ).1.val) := by
          rw [hA]; simp only [pullbackForm, Matrix.smul_mul, Matrix.mul_assoc]

variable [IsAlgClosed k]

/-- **Gan–Takeda conjugacy rigidity (stable case)**: over an algebraically closed field $k$, if
`stdRep φ₁` is simple, `stdRep φ₁` is equivalent to `stdRep φ₂`, and `φ₁`, `φ₂` have the same
similitude character, then `φ₁` and `φ₂` are $\mathrm{GSp}_4$-conjugate. -/
theorem areGSp4Conjugate_of_stdRep_equiv_stable
    {φ₁ φ₂ : Γ →* GSp4 k} [IsSimpleModule k[Γ] (stdRep φ₁).asModule]
    (e : (stdRep φ₁).Equiv (stdRep φ₂))
    (hsim : similitude.comp φ₁ = similitude.comp φ₂) : AreGSp4Conjugate φ₁ φ₂ := by
  let P := glOfRepEquiv e
  obtain ⟨c, hc⟩ := intertwining_matrix_eq_scalar_of_isSimple (stdRep φ₁) (M := pullbackForm P)
    fun γ ↦ by
      change Matrix.toLin' (pullbackForm P) ∘ₗ Matrix.toLin' (φ₁ γ).1.val =
        Matrix.toLin' (φ₁ γ).1.val ∘ₗ Matrix.toLin' (pullbackForm P)
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← pullbackForm_comm_of_similitude_eq e hsim γ]
  have hMJ : P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ = c • TauCeti.JFin 2 k := by
    rw [← pullbackForm_mul_JFin P, hc, Matrix.smul_mul, Matrix.one_mul]
  have hc_ne : c ≠ 0 := by
    rintro rfl; have hd := det_pullbackForm_ne_zero P; rw [hc] at hd; simp at hd
  have hP_mem : P ∈ GSp4 k := by
    simpa using (GSp4 k).inv_mem (mem_GSp4_iff.mpr ⟨Units.mk0 c hc_ne, hMJ⟩)
  exact ⟨⟨P, hP_mem⟩, fun γ ↦ Subtype.ext (Units.ext (glOfRepEquiv_conj e γ))⟩

/-- **Gan–Takeda conjugacy rigidity (endoscopic case)**: over an algebraically closed field $k$,
if $\varphi_1 = \mathrm{gspin4ToGSp4} \circ \psi$ has simple non-isomorphic $2$-dimensional
components, `stdRep φ₁` is equivalent to `stdRep φ₂`, and `φ₁`, `φ₂` have the same similitude
character, then `φ₁` and `φ₂` are $\mathrm{GSp}_4$-conjugate. -/
theorem areGSp4Conjugate_of_stdRep_equiv_endoscopic
    (ψ : Γ →* GSpin4 k) {φ₂ : Γ →* GSp4 k}
    [IsSimpleModule k[Γ] (gl2Rep (gspin4Fst.comp ψ)).asModule]
    [IsSimpleModule k[Γ] (gl2Rep (gspin4Snd.comp ψ)).asModule]
    [IsEmpty ((gl2Rep (gspin4Fst.comp ψ)).Equiv (gl2Rep (gspin4Snd.comp ψ)))]
    (e : (stdRep (gspin4ToGSp4.comp ψ)).Equiv (stdRep φ₂))
    (hsim : similitude.comp (gspin4ToGSp4.comp ψ) = similitude.comp φ₂) :
    AreGSp4Conjugate (gspin4ToGSp4.comp ψ) φ₂ := by
  let P := glOfRepEquiv e
  obtain ⟨c₁, c₂, hc⟩ := intertwining_matrix_gspin4_diagonal ψ (M := pullbackForm P) fun γ ↦
    (pullbackForm_comm_of_similitude_eq e hsim γ).symm
  have hMJ : P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ =
      Matrix.diagonal ![c₁, c₂, c₁, c₂] * TauCeti.JFin 2 k := by rw [← pullbackForm_mul_JFin P, hc]
  have hdetM : c₁ ^ 2 * c₂ ^ 2 ≠ 0 := by
    rw [← det_diagonal_endo, ← hc]; exact det_pullbackForm_ne_zero P
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ hdetM (by simp [h])
  have hc₂_ne : c₂ ≠ 0 := fun h ↦ hdetM (by simp [h])
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (c₂ * c₁⁻¹) zero_lt_two
  have hs_ne : s ≠ 0 := fun h ↦
    (mul_ne_zero hc₂_ne (inv_ne_zero hc₁_ne)) (by simpa [h] using hs.symm)
  let S : GL (Fin 4) k :=
    { val := Matrix.diagonal ![1, s, 1, s], inv := Matrix.diagonal ![1, s⁻¹, 1, s⁻¹]
      val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hs_ne]
      inv_val := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hs_ne] }
  let Q : GL (Fin 4) k := P * S
  have hQinv : Q⁻¹.val = S⁻¹.val * P⁻¹.val := by simp [Q, _root_.mul_inv_rev]
  have hs2 : s⁻¹ * c₂ * s⁻¹ = c₁ := by
    rw [mul_right_comm, ← mul_inv, show s * s = c₂ * c₁⁻¹ by simpa [sq] using hs, mul_inv, inv_inv,
      mul_right_comm, inv_mul_cancel₀ hc₂_ne, one_mul]
  have hQinv_sym : Q⁻¹.val * TauCeti.JFin 2 k * Q⁻¹.valᵀ = c₁ • TauCeti.JFin 2 k := by
    rw [hQinv, Matrix.transpose_mul]
    calc S⁻¹.val * P⁻¹.val * TauCeti.JFin 2 k * (P⁻¹.valᵀ * S⁻¹.valᵀ)
        = S⁻¹.val * (P⁻¹.val * TauCeti.JFin 2 k * P⁻¹.valᵀ) * S⁻¹.valᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![1, s⁻¹, 1, s⁻¹] *
            (Matrix.diagonal ![c₁, c₂, c₁, c₂] * TauCeti.JFin 2 k) *
            (Matrix.diagonal ![1, s⁻¹, 1, s⁻¹])ᵀ := by rw [hMJ]; rfl
      _ = c₁ • TauCeti.JFin 2 k := by
            rw [Matrix.diagonal_transpose]; ext i j
            rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.smul_apply,
              smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [JFin_two_apply, hs2]
  have hQ_mem : Q ∈ GSp4 k := by
    simpa using (GSp4 k).inv_mem (mem_GSp4_iff.mpr ⟨Units.mk0 c₁ hc₁_ne, hQinv_sym⟩)
  refine ⟨⟨Q, hQ_mem⟩, fun γ ↦ Subtype.ext (Units.ext ?_)⟩
  have hSS : S.val * S⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hS_comm : S.val * (gspin4ToGSp4 (ψ γ)).1.val = (gspin4ToGSp4 (ψ γ)).1.val * S.val :=
    diagonal_comm_gspin4Matrix 1 s (ψ γ).1.1.val (ψ γ).1.2.val
  change (φ₂ γ).1.val = (P.val * S.val) * (gspin4ToGSp4 (ψ γ)).1.val * Q⁻¹.val
  rw [hQinv, glOfRepEquiv_conj e γ]
  calc P.val * (gspin4ToGSp4 (ψ γ)).1.val * P⁻¹.val
      = P.val * ((gspin4ToGSp4 (ψ γ)).1.val * (S.val * S⁻¹.val)) * P⁻¹.val := by
          rw [hSS, Matrix.mul_one]
    _ = P.val * S.val * (gspin4ToGSp4 (ψ γ)).1.val * (S⁻¹.val * P⁻¹.val) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S.val (gspin4ToGSp4 (ψ γ)).1.val, hS_comm, Matrix.mul_assoc]
end ConjugacyAlgClosed

/-! ### The Twisted Outer Involution on $\mathrm{GL}_4(R) \times R^\times$ -/

section TwistedInvolution
variable (R : Type*) [CommRing R]

private def gl4InvTranspose (g : GL (Fin 4) R) : GL (Fin 4) R where
  val := g⁻¹.valᵀ; inv := g.valᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]

private def twistedGL4Matrix (g : GL (Fin 4) R) : GL (Fin 4) R :=
  (sympJ4 R).1 * gl4InvTranspose R g * (sympJ4 R).1⁻¹

private lemma twistedGL4Matrix_mul (g₁ g₂ : GL (Fin 4) R) :
    twistedGL4Matrix R (g₁ * g₂) = twistedGL4Matrix R g₁ * twistedGL4Matrix R g₂ := by
  have hT : gl4InvTranspose R (g₁ * g₂) = gl4InvTranspose R g₁ * gl4InvTranspose R g₂ :=
    Units.ext <| by
      change (g₁ * g₂)⁻¹.valᵀ = g₁⁻¹.valᵀ * g₂⁻¹.valᵀ
      rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
  simp only [twistedGL4Matrix, hT]; group

private lemma twistedGL4Matrix_involutive (g : GL (Fin 4) R) :
    twistedGL4Matrix R (twistedGL4Matrix R g) = g := Units.ext <| by
  have hinv : (twistedGL4Matrix R g)⁻¹.val = TauCeti.JFin 2 R * g.valᵀ * (-TauCeti.JFin 2 R) := by
    rw [show (twistedGL4Matrix R g)⁻¹ = (sympJ4 R).1 * (gl4InvTranspose R g)⁻¹ * (sympJ4 R).1⁻¹ by
      simp [twistedGL4Matrix, mul_assoc]]; rfl
  change TauCeti.JFin 2 R * (twistedGL4Matrix R g)⁻¹.valᵀ * (-TauCeti.JFin 2 R) = g.val
  rw [hinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_neg, TauCeti.JFin_transpose, neg_neg]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, TauCeti.JFin_mul_self,
    Matrix.one_mul]
  rw [Matrix.mul_assoc, TauCeti.JFin_mul_self, Matrix.mul_neg, Matrix.mul_one, neg_neg]

private lemma det_twistedGL4Matrix (g : GL (Fin 4) R) :
    Matrix.GeneralLinearGroup.det (twistedGL4Matrix R g) = (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  rw [show Matrix.GeneralLinearGroup.det (twistedGL4Matrix R g) =
      Matrix.GeneralLinearGroup.det (gl4InvTranspose R g) by simp [twistedGL4Matrix, map_mul]]
  exact Units.ext (by
    rw [Matrix.GeneralLinearGroup.val_det_apply, ← map_inv, Matrix.GeneralLinearGroup.val_det_apply]
    exact Matrix.det_transpose g⁻¹.val)

/-- The twisted outer involution $\sigma$ on $\mathrm{GL}_4(R) \times R^\times$, sending
$(g, e) \mapsto (J_4 g^{-\mathsf{T}} J_4^{-1},\; e \cdot \det g)$. -/
def twistedGL4Involution : (GL (Fin 4) R × Rˣ) ≃* (GL (Fin 4) R × Rˣ) where
  toFun p := (twistedGL4Matrix R p.1, p.2 * Matrix.GeneralLinearGroup.det p.1)
  invFun p := (twistedGL4Matrix R p.1, p.2 * Matrix.GeneralLinearGroup.det p.1)
  left_inv p := Prod.ext (twistedGL4Matrix_involutive R p.1) <| by
    dsimp only; rw [det_twistedGL4Matrix, mul_assoc, mul_inv_cancel, mul_one]
  right_inv p := Prod.ext (twistedGL4Matrix_involutive R p.1) <| by
    dsimp only; rw [det_twistedGL4Matrix, mul_assoc, mul_inv_cancel, mul_one]
  map_mul' p q := Prod.ext (twistedGL4Matrix_mul R p.1 q.1) <| by
    rw [Prod.snd_mul, Prod.fst_mul, Prod.snd_mul, map_mul, mul_mul_mul_comm]

@[simp, grind =] theorem twistedGL4Involution_fst_val (g : GL (Fin 4) R) (e : Rˣ) :
    (twistedGL4Involution R (g, e)).1.val = TauCeti.JFin 2 R * g⁻¹.valᵀ * (-TauCeti.JFin 2 R) := by
  rfl

@[simp, grind =] theorem twistedGL4Involution_snd (g : GL (Fin 4) R) (e : Rˣ) :
    (twistedGL4Involution R (g, e)).2 = e * Matrix.GeneralLinearGroup.det g := (rfl)

@[simp] theorem twistedGL4Involution_symm :
    (twistedGL4Involution R).symm = twistedGL4Involution R := MulEquiv.ext fun _ ↦ rfl

/-- `twistedGL4Involution R` is an involution: $\sigma(\sigma(x)) = x$. -/
@[simp, grind =] theorem twistedGL4Involution_involutive (x : GL (Fin 4) R × Rˣ) :
    twistedGL4Involution R (twistedGL4Involution R x) = x := (twistedGL4Involution R).left_inv x

/-- **Fixed-point locus of `twistedGL4Involution`**: $(g, e)$ is fixed by $\sigma$ if and only
if $g \in \mathrm{Sp}_4(R) = \mathrm{TauCeti.GLSymplecticFin}\;2\;R$. -/
@[simp] theorem twistedGL4Involution_fixed_iff (g : GL (Fin 4) R) (e : Rˣ) :
    twistedGL4Involution R (g, e) = (g, e) ↔ g ∈ TauCeti.GLSymplecticFin 2 R := by
  rw [TauCeti.GLSymplecticFin.mem_iff]; constructor
  · intro h
    have h1 : TauCeti.JFin 2 R * g⁻¹.valᵀ * (-TauCeti.JFin 2 R) = g.val :=
      congrArg (fun p : GL (Fin 4) R × Rˣ ↦ p.1.val) h
    have hinvT : g⁻¹.valᵀ * g.valᵀ = 1 := (gl4InvTranspose R g).val_inv
    nth_rw 1 [← h1]
    simp only [Matrix.mul_assoc, Matrix.neg_mul, TauCeti.JFin_mul_self, neg_neg, Matrix.one_mul]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (TauCeti.JFin 2 R), hinvT, Matrix.mul_one]
  · intro hg
    have hdet : Matrix.GeneralLinearGroup.det g = 1 := Units.ext <| by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
      exact TauCeti.GLSymplecticFin.det_eq_one (m := 2) (R := R)
        ⟨g, TauCeti.GLSymplecticFin.mem_iff.mpr hg⟩
    refine Prod.ext (Units.ext ?_) (by rw [twistedGL4Involution_snd, hdet, mul_one])
    rw [twistedGL4Involution_fst_val]
    have hTinv : g.valᵀ * g⁻¹.valᵀ = 1 := (gl4InvTranspose R g).inv_val
    simpa only [Matrix.mul_assoc, hTinv, Matrix.mul_one, Matrix.mul_neg, TauCeti.JFin_mul_self,
      neg_neg] using (congrArg (fun X ↦ X * g⁻¹.valᵀ * (-TauCeti.JFin 2 R)) hg).symm
end TwistedInvolution

/-! ### Nontriviality and Non-Vacuity Witnesses -/

section Witnesses
private def ratTwo : ℚˣ := Units.mk0 2 (by norm_num)

private def diag2Unit (a b : ℚˣ) : GL (Fin 2) ℚ where
  val := Matrix.diagonal ![(a : ℚ), (b : ℚ)]
  inv := Matrix.diagonal ![((a⁻¹ : ℚˣ) : ℚ), ((b⁻¹ : ℚˣ) : ℚ)]
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Non-vacuity and non-tautology witness for `GSpin4 ℚ`. -/
theorem exists_mem_and_notMem_GSpin4_rat :
    (∃ p : GL (Fin 2) ℚ × GL (Fin 2) ℚ, p ≠ 1 ∧ p ∈ GSpin4 ℚ) ∧
      (∃ p : GL (Fin 2) ℚ × GL (Fin 2) ℚ, p ∉ GSpin4 ℚ) := by
  refine ⟨⟨(diag2Unit ratTwo 1, diag2Unit 1 ratTwo), fun h ↦ ?_,
    by rw [mem_GSpin4_iff]; simp [diag2Unit, ratTwo]⟩,
    ⟨(diag2Unit ratTwo 1, 1), by rw [mem_GSpin4_iff]; simp [diag2Unit, ratTwo]⟩⟩
  have h00 := congrFun (congrFun (congrArg (fun p : GL (Fin 2) ℚ × GL (Fin 2) ℚ ↦ p.1.val) h) 0) 0
  norm_num [diag2Unit, ratTwo] at h00

/-- Non-vacuity and non-tautology witness for `EndoscopicCentralizer ℚ`. -/
theorem exists_mem_and_notMem_EndoscopicCentralizer_rat :
    (∃ x : EndoscopicCentralizer ℚ, endoscopicComponentMap x ≠ 1) ∧
      (∃ p : ℚˣ × ℚˣ, p ∉ EndoscopicCentralizer ℚ) := by
  refine ⟨⟨endoscopicSignElem ℚ, fun h ↦ ?_⟩, ⟨(ratTwo, 1), fun h ↦ ?_⟩⟩
  · have hval := congrArg Units.val h; norm_num [endoscopicSignElem] at hval
  · have hval := congrArg Units.val h; norm_num [ratTwo] at hval

/-- Non-vacuity and non-tautology witness for `AreGSp4Conjugate` over $\mathbb{Q}$. -/
theorem exists_areGSp4Conjugate_and_not_rat :
    (∃ φ₁ φ₂ : Multiplicative ℤ →* GSp4 ℚ, φ₁ ≠ φ₂ ∧ AreGSp4Conjugate φ₁ φ₂) ∧
      (∃ φ₁ φ₂ : Multiplicative ℤ →* GSp4 ℚ, ¬ AreGSp4Conjugate φ₁ φ₂) := by
  let g₁ : GSp4 ℚ := diagTorus (ratTwo, 1, 1)
  let φ₁ : Multiplicative ℤ →* GSp4 ℚ := zpowersHom (GSp4 ℚ) g₁
  let φ₂ : Multiplicative ℤ →* GSp4 ℚ := (MulAut.conj (sympJ4 ℚ)).toMonoidHom.comp φ₁
  let φ₃ : Multiplicative ℤ →* GSp4 ℚ := zpowersHom (GSp4 ℚ) (diagTorus (1, 1, ratTwo))
  refine ⟨⟨φ₁, φ₂, fun heq ↦ ?_, ⟨sympJ4 ℚ, fun _ ↦ rfl⟩⟩, ⟨1, φ₃, fun hconj ↦ ?_⟩⟩
  · have h00 := congrFun (congrFun (congrArg (fun x : GSp4 ℚ ↦ x.1.val)
      (DFunLike.congr_fun heq (Multiplicative.ofAdd (1 : ℤ)))) 0) 0
    have hφ : φ₁ (Multiplicative.ofAdd (1 : ℤ)) = g₁ := by simp [φ₁]
    simp only [φ₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hφ] at h00
    change g₁.1.val 0 0 = ((sympJ4 ℚ).1.val * g₁.1.val * (sympJ4 ℚ)⁻¹.1.val) 0 0 at h00
    rw [sympJ4_val, sympJ4_inv_val] at h00
    simp [g₁, Matrix.mul_apply, JFin_two_apply, ratTwo] at h00; norm_num at h00
  · have hval := congrArg Units.val (DFunLike.congr_fun (similitude_eq_of_areGSp4Conjugate hconj)
      (Multiplicative.ofAdd (1 : ℤ))); simp [φ₃, ratTwo] at hval

/-- Non-vacuity and non-tautology witness for `twistedGL4Involution ℚ`. -/
theorem exists_fixed_and_not_fixed_twistedGL4Involution_rat :
    (∃ p : GL (Fin 4) ℚ × ℚˣ, p ≠ 1 ∧ twistedGL4Involution ℚ p = p) ∧
      (∃ p : GL (Fin 4) ℚ × ℚˣ, twistedGL4Involution ℚ p ≠ p) := by
  refine ⟨⟨((sympJ4 ℚ).1, 1), fun h ↦ ?_, by
    rw [twistedGL4Involution_fixed_iff, mem_glSymplecticFin_iff_similitude_eq_one,
      similitude_sympJ4]⟩, ⟨((diagTorus (1, 1, ratTwo)).1, 1), ?_⟩⟩
  · have h20 := congrFun (congrFun (congrArg (fun p : GL (Fin 4) ℚ × ℚˣ ↦ p.1.val) h) 2) 0
    rw [sympJ4_val, JFin_two_apply] at h20; norm_num at h20
  · rw [ne_eq, twistedGL4Involution_fixed_iff, mem_glSymplecticFin_iff_similitude_eq_one,
      similitude_diagTorus]
    intro h; have hval := congrArg Units.val h; norm_num [ratTwo] at hval
end Witnesses

end SiegelGSp4
