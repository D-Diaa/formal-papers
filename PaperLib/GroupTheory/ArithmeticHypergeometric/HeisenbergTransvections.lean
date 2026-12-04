module

public import PaperLib.GroupTheory.ArithmeticHypergeometric.SymplecticCongruence
public import PaperLib.GroupTheory.ArithmeticHypergeometric.ZariskiDensity

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Pair-Transvections, Symplectic Basis Completion, and Heisenberg Parabolic Bridges

Under standard Lean axioms, infrastructure on top of `SymplecticCongruence` and `ZariskiDensity`
for isotropic-plane
pair-transvections in the Heisenberg unipotent radical $U(e_0)$, symplectic basis completion over
arbitrary fields, isotropic-pair transitivity of $\mathrm{Sp}(Q)$, and transport of level-$N$
opposite Heisenberg parabolic subgroups along rational symplectic congruences.

## Main declarations

- **Alternating-form & pair-transvection API**: `Matrix.dotProduct_mulVec_self_of_isAlt`,
  `Matrix.dotProduct_mulVec_antisymm_of_isAlt`, `Matrix.dotProduct_mulVec_eq_zero_symm_of_isAlt`,
  `Matrix.formTransvectionGL_zpow`, `Matrix.formPairTransv` (`_def`, `_zero_right`, `_zero_left`,
  `_zero_mid`, `_mem_formIsometrySubgroup`, `coe_formPairTransv`, `_mulVec`, `_comm`,
  `_smul_left`, `_smul_right`, `_mul_same_left`, `_add`, `_inv`, `_zpow`),
  `Matrix.conj_formPairTransv_of_mem_formIsometrySubgroup`,
  `Matrix.commute_formPairTransv_formTransvectionGL`,
  `Matrix.commutator_formPairTransv_mul_same_left`,
  `Matrix.commutator_formTransvectionGL_formPairTransv_mul`.
- **Symplectic basis completion & isotropic-pair transitivity**:
  `Matrix.exists_gl_symplecticBasis_pair`, `Matrix.exists_gl_symplecticBasis_isotropic_pair`,
  `Matrix.mul_inv_mem_formIsometrySubgroup_of_congr`,
  `Matrix.exists_mem_formIsometrySubgroup_mulVec_pair`.
- **Opposite Heisenberg parabolic bridges**:
  `Matrix.dotProduct_mulVec_single_eq_zero_of_congr_JFin`, `Matrix.JFin_inlIdx_inlIdx`,
  `Matrix.JFin_inrIdx_inrIdx`, `Matrix.JFin_inlIdx_inrIdx`,
  `Matrix.posHeisenbergPowerSubgroup_le_comap_of_mem`,
  `Matrix.negHeisenbergPowerSubgroup_le_comap_of_mem`.

## Source correspondence

- Singh–Venkataramana (2014), *Arithmeticity of certain symplectic hypergeometric groups*,
  Duke Math. J. 163 (3), 591–617, Section 3.
-/

public section

open Matrix Finset
open scoped commutatorElement

namespace Matrix

/-! ### 1. Pair-transvection and Heisenberg radical API -/

section FormPairTransv

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma vecMulVec_Q_mul {Q : Matrix (Fin n) (Fin n) R} (a b c d : Fin n → R) :
    vecMulVec a (b ᵥ* Q) * vecMulVec c (d ᵥ* Q) = (b ⬝ᵥ (Q *ᵥ c)) • vecMulVec a (d ᵥ* Q) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dotProduct_mulVec, dotProduct,
    Finset.sum_mul, vecMulVec_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [vecMulVec_apply]; ring

/-- Every vector is isotropic for an alternating bilinear form `Matrix.toBilin' Q`. -/
lemma dotProduct_mulVec_self_of_isAlt {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) (v : Fin n → R) : v ⬝ᵥ (Q *ᵥ v) = 0 := by
  rw [← Matrix.toBilin'_apply']; exact hQ v

/-- Skew-symmetry of `u ⬝ᵥ (Q *ᵥ w)` for an alternating bilinear form `Matrix.toBilin' Q`. -/
lemma dotProduct_mulVec_antisymm_of_isAlt {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) (u w : Fin n → R) : w ⬝ᵥ (Q *ᵥ u) = -(u ⬝ᵥ (Q *ᵥ w)) := by
  rw [← Matrix.toBilin'_apply', ← Matrix.toBilin'_apply', hQ.neg_eq]

/-- Symmetry of orthogonality for an alternating bilinear form `Matrix.toBilin' Q`. -/
lemma dotProduct_mulVec_eq_zero_symm_of_isAlt {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) {u w : Fin n → R} (h : u ⬝ᵥ (Q *ᵥ w) = 0) :
    w ⬝ᵥ (Q *ᵥ u) = 0 := by
  rw [dotProduct_mulVec_antisymm_of_isAlt hQ, h, neg_zero]

/-- Integer power law for `Matrix.formTransvectionGL`. -/
theorem formTransvectionGL_zpow {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) (v : Fin n → R) (c : R) (k : ℤ) :
    formTransvectionGL Q hQ v c ^ k = formTransvectionGL Q hQ v ((k : R) * c) := by
  cases k with
  | ofNat m => simp [formTransvectionGL_pow]
  | negSucc m =>
    rw [zpow_negSucc, formTransvectionGL_pow, formTransvectionGL_inv, Int.cast_negSucc]
    congr 1; ring

/-- The isotropic-plane pair-transvection operator
`τ_{u + w, c} τ_{u, -c} τ_{w, -c}` in `GL (Fin n) R` attached to an alternating form `Q`. -/
def formPairTransv (Q : Matrix (Fin n) (Fin n) R) (hQ : (Matrix.toBilin' Q).IsAlt)
    (u w : Fin n → R) (c : R) : GL (Fin n) R :=
  formTransvectionGL Q hQ (u + w) c * formTransvectionGL Q hQ u (-c) *
    formTransvectionGL Q hQ w (-c)

/-- Definitional unfolding of `Matrix.formPairTransv`. -/
theorem formPairTransv_def (Q : Matrix (Fin n) (Fin n) R) (hQ : (Matrix.toBilin' Q).IsAlt)
    (u w : Fin n → R) (c : R) :
    formPairTransv Q hQ u w c = formTransvectionGL Q hQ (u + w) c *
      formTransvectionGL Q hQ u (-c) * formTransvectionGL Q hQ w (-c) := by rfl

/-- At parameter `0`, `Matrix.formPairTransv` is `1`. -/
@[simp] theorem formPairTransv_zero_right (Q : Matrix (Fin n) (Fin n) R)
    (hQ : (Matrix.toBilin' Q).IsAlt) (u w : Fin n → R) : formPairTransv Q hQ u w 0 = 1 := by
  simp [formPairTransv_def]

/-- With `0` in the first slot, `Matrix.formPairTransv` is `1`. -/
@[simp] theorem formPairTransv_zero_left (Q : Matrix (Fin n) (Fin n) R)
    (hQ : (Matrix.toBilin' Q).IsAlt) (w : Fin n → R) (c : R) : formPairTransv Q hQ 0 w c = 1 := by
  simp [formPairTransv_def]

/-- With `0` in the second slot, `Matrix.formPairTransv` is `1`. -/
@[simp] theorem formPairTransv_zero_mid (Q : Matrix (Fin n) (Fin n) R)
    (hQ : (Matrix.toBilin' Q).IsAlt) (u : Fin n → R) (c : R) : formPairTransv Q hQ u 0 c = 1 := by
  simp [formPairTransv_def]

/-- Every `Matrix.formPairTransv` preserves the alternating form `Q`. -/
theorem formPairTransv_mem_formIsometrySubgroup (Q : Matrix (Fin n) (Fin n) R)
    (hQ : (Matrix.toBilin' Q).IsAlt) (u w : Fin n → R) (c : R) :
    formPairTransv Q hQ u w c ∈ GeneralLinearGroup.formIsometrySubgroup Q :=
  mul_mem (mul_mem (formTransvectionGL_mem_formIsometrySubgroup Q hQ _ _)
    (formTransvectionGL_mem_formIsometrySubgroup Q hQ _ _))
    (formTransvectionGL_mem_formIsometrySubgroup Q hQ _ _)

/-- Explicit matrix formula for `Matrix.formPairTransv Q hQ u w c` when `u ⊥ w`. -/
theorem coe_formPairTransv {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    {u w : Fin n → R} (huw : u ⬝ᵥ (Q *ᵥ w) = 0) (c : R) :
    (formPairTransv Q hQ u w c : Matrix (Fin n) (Fin n) R) =
      1 + c • (vecMulVec u (w ᵥ* Q) + vecMulVec w (u ᵥ* Q)) := by
  have hsum : vecMulVec (u + w) ((u + w) ᵥ* Q) = vecMulVec u (u ᵥ* Q) + vecMulVec w (w ᵥ* Q) +
      vecMulVec u (w ᵥ* Q) + vecMulVec w (u ᵥ* Q) := by
    rw [add_vecMul, add_vecMulVec, vecMulVec_add, vecMulVec_add]; abel
  simp only [formPairTransv_def, Units.val_mul, coe_formTransvectionGL, formTransvection_def, hsum,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_Q_mul, dotProduct_mulVec_self_of_isAlt hQ, huw,
    dotProduct_mulVec_eq_zero_symm_of_isAlt hQ huw, zero_smul, smul_zero, add_zero]; module

/-- Action of `Matrix.formPairTransv Q hQ u w c` on a column vector `x` when `u ⊥ w`. -/
theorem formPairTransv_mulVec {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    {u w : Fin n → R} (huw : u ⬝ᵥ (Q *ᵥ w) = 0) (c : R) (x : Fin n → R) :
    (formPairTransv Q hQ u w c : Matrix (Fin n) (Fin n) R) *ᵥ x =
      x + (c * (w ⬝ᵥ (Q *ᵥ x))) • u + (c * (u ⬝ᵥ (Q *ᵥ x))) • w := by
  rw [coe_formPairTransv hQ huw, add_mulVec, one_mulVec, smul_mulVec, add_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
    smul_add, op_smul_eq_smul, op_smul_eq_smul, smul_smul, smul_smul, add_assoc]

/-- Symmetry of `Matrix.formPairTransv` in an isotropic pair. -/
theorem formPairTransv_comm {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    {u w : Fin n → R} (huw : u ⬝ᵥ (Q *ᵥ w) = 0) (c : R) :
    formPairTransv Q hQ u w c = formPairTransv Q hQ w u c := Units.ext <| by
  rw [coe_formPairTransv hQ huw,
    coe_formPairTransv hQ (dotProduct_mulVec_eq_zero_symm_of_isAlt hQ huw),
    add_comm (vecMulVec u _)]

/-- Scaling the first vector in `Matrix.formPairTransv` multiplies the parameter. -/
theorem formPairTransv_smul_left {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    {u w : Fin n → R} (huw : u ⬝ᵥ (Q *ᵥ w) = 0) (a c : R) :
    formPairTransv Q hQ (a • u) w c = formPairTransv Q hQ u w (a * c) := Units.ext <| by
  rw [coe_formPairTransv hQ (by rw [smul_dotProduct, huw, smul_zero]), coe_formPairTransv hQ huw,
    smul_vecMulVec, smul_vecMul, vecMulVec_smul, ← smul_add, smul_smul, mul_comm c a]

/-- Scaling the second vector in `Matrix.formPairTransv` multiplies the parameter. -/
theorem formPairTransv_smul_right {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    {u w : Fin n → R} (huw : u ⬝ᵥ (Q *ᵥ w) = 0) (a c : R) :
    formPairTransv Q hQ u (a • w) c = formPairTransv Q hQ u w (a * c) := by
  rw [formPairTransv_comm hQ (by rw [mulVec_smul, dotProduct_smul, huw, smul_zero]),
    formPairTransv_smul_left hQ (dotProduct_mulVec_eq_zero_symm_of_isAlt hQ huw),
    formPairTransv_comm hQ (dotProduct_mulVec_eq_zero_symm_of_isAlt hQ huw)]

/-- Heisenberg multiplication law for two pair-transvections sharing an isotropic anchor `e₀`. -/
theorem formPairTransv_mul_same_left {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) {e₀ v₁ v₂ : Fin n → R}
    (h1 : e₀ ⬝ᵥ (Q *ᵥ v₁) = 0) (h2 : e₀ ⬝ᵥ (Q *ᵥ v₂) = 0) (a b c : R) :
    formPairTransv Q hQ e₀ v₁ (c * a) * formPairTransv Q hQ e₀ v₂ (c * b) =
      formPairTransv Q hQ e₀ (a • v₁ + b • v₂) c *
        formTransvectionGL Q hQ e₀ (c ^ 2 * a * b * (v₁ ⬝ᵥ (Q *ᵥ v₂))) := Units.ext <| by
  have h12 : e₀ ⬝ᵥ (Q *ᵥ (a • v₁ + b • v₂)) = 0 := by
    simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h1, h2]
  rw [Units.val_mul, Units.val_mul, coe_formPairTransv hQ h1, coe_formPairTransv hQ h2,
    coe_formPairTransv hQ h12, coe_formTransvectionGL, formTransvection_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_Q_mul, dotProduct_mulVec_self_of_isAlt hQ, h2,
    dotProduct_mulVec_eq_zero_symm_of_isAlt hQ h1, dotProduct_mulVec_eq_zero_symm_of_isAlt hQ h2,
    zero_smul, add_zero, smul_zero, add_vecMulVec, smul_vecMulVec, add_vecMul, smul_vecMul,
    vecMulVec_add, vecMulVec_smul, smul_add, smul_smul]
  rw [show c * b * (c * a * (v₁ ⬝ᵥ (Q *ᵥ v₂))) = c ^ 2 * a * b * (v₁ ⬝ᵥ (Q *ᵥ v₂)) by ring]; abel

/-- Additivity in the scalar parameter of `Matrix.formPairTransv` when `u ⊥ w`. -/
theorem formPairTransv_add {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    {u w : Fin n → R} (huw : u ⬝ᵥ (Q *ᵥ w) = 0) (a b : R) :
    formPairTransv Q hQ u w (a + b) = formPairTransv Q hQ u w a * formPairTransv Q hQ u w b := by
  have h := formPairTransv_mul_same_left hQ huw huw a b 1
  simp only [one_mul, one_pow, dotProduct_mulVec_self_of_isAlt hQ, mul_zero,
    formTransvectionGL_zero_right, mul_one, ← add_smul] at h
  rw [h, formPairTransv_smul_right hQ huw, mul_one]

/-- Inversion of `Matrix.formPairTransv` negates the parameter when `u ⊥ w`. -/
@[simp] theorem formPairTransv_inv {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    {u w : Fin n → R} (huw : u ⬝ᵥ (Q *ᵥ w) = 0) (c : R) :
    (formPairTransv Q hQ u w c)⁻¹ = formPairTransv Q hQ u w (-c) :=
  inv_eq_of_mul_eq_one_right (by rw [← formPairTransv_add hQ huw, add_neg_cancel,
    formPairTransv_zero_right])

/-- Integer power law for `Matrix.formPairTransv` when `u ⊥ w`. -/
theorem formPairTransv_zpow {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    {u w : Fin n → R} (huw : u ⬝ᵥ (Q *ᵥ w) = 0) (c : R) (k : ℤ) :
    formPairTransv Q hQ u w c ^ k = formPairTransv Q hQ u w ((k : R) * c) := by
  let φ : Multiplicative ℤ →* GL (Fin n) R :=
    ⟨⟨fun x ↦ formPairTransv Q hQ u w ((x.toAdd : R) * c), by simp⟩,
     fun x y ↦ by simp only [toAdd_mul, Int.cast_add, add_mul]; exact formPairTransv_add hQ huw _ _⟩
  simpa [φ, zsmul_eq_mul] using (map_zpow φ (Multiplicative.ofAdd (1 : ℤ)) k).symm

/-- Conjugation of `Matrix.formPairTransv` by an isometry `g ∈ formIsometrySubgroup Q`. -/
theorem conj_formPairTransv_of_mem_formIsometrySubgroup {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) {g : GL (Fin n) R}
    (hg : g ∈ GeneralLinearGroup.formIsometrySubgroup Q) (u w : Fin n → R) (c : R) :
    g * formPairTransv Q hQ u w c * g⁻¹ =
      formPairTransv Q hQ ((g : Matrix (Fin n) (Fin n) R) *ᵥ u)
        ((g : Matrix (Fin n) (Fin n) R) *ᵥ w) c := by
  rw [show g * formPairTransv Q hQ u w c * g⁻¹ =
      (g * formTransvectionGL Q hQ (u + w) c * g⁻¹) * (g * formTransvectionGL Q hQ u (-c) * g⁻¹) *
        (g * formTransvectionGL Q hQ w (-c) * g⁻¹) by simp only [formPairTransv_def]; group,
    conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hg,
    conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hg,
    conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hg, mulVec_add]; rfl

/-- Central transvections `formTransvectionGL Q hQ e₀ t` commute with `formPairTransv Q hQ e₀ v c`
whenever `e₀ ⊥ v`. -/
theorem commute_formPairTransv_formTransvectionGL {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) {e₀ v : Fin n → R} (hev : e₀ ⬝ᵥ (Q *ᵥ v) = 0) (c t : R) :
    Commute (formPairTransv Q hQ e₀ v c) (formTransvectionGL Q hQ e₀ t) := by
  have hconj := conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ
    (formPairTransv_mem_formIsometrySubgroup Q hQ e₀ v c) e₀ t
  rw [formPairTransv_mulVec hQ hev, dotProduct_mulVec_self_of_isAlt hQ,
    dotProduct_mulVec_eq_zero_symm_of_isAlt hQ hev, mul_zero, zero_smul, add_zero, zero_smul,
    add_zero] at hconj
  exact mul_inv_eq_iff_eq_mul.mp hconj

/-- Heisenberg commutator identity between two elements of the radical $U(e_0)$. -/
theorem commutator_formPairTransv_mul_same_left {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) {e₀ v₁ v₂ : Fin n → R}
    (h1 : e₀ ⬝ᵥ (Q *ᵥ v₁) = 0) (h2 : e₀ ⬝ᵥ (Q *ᵥ v₂) = 0) (a b t₁ t₂ : R) :
    ⁅formPairTransv Q hQ e₀ v₁ a * formTransvectionGL Q hQ e₀ t₁,
      formPairTransv Q hQ e₀ v₂ b * formTransvectionGL Q hQ e₀ t₂⁆ =
      formTransvectionGL Q hQ e₀ (2 * a * b * (v₁ ⬝ᵥ (Q *ᵥ v₂))) := by
  set P₁ := formPairTransv Q hQ e₀ v₁ a; set P₂ := formPairTransv Q hQ e₀ v₂ b
  set Z₁ := formTransvectionGL Q hQ e₀ t₁; set Z₂ := formTransvectionGL Q hQ e₀ t₂
  have hzz : Commute Z₁ Z₂ := by
    rw [Commute, SemiconjBy, formTransvectionGL_mul, formTransvectionGL_mul, add_comm]
  have hc21 : Commute P₂ Z₁ := commute_formPairTransv_formTransvectionGL hQ h2 b t₁
  have hc12 : Commute P₁ Z₂ := commute_formPairTransv_formTransvectionGL hQ h1 a t₂
  have hred : ⁅P₁ * Z₁, P₂ * Z₂⁆ = (P₁ * P₂) * (P₂ * P₁)⁻¹ := by
    rw [commutatorElement_def, _root_.mul_inv_rev, _root_.mul_inv_rev,
      show P₁ * Z₁ * (P₂ * Z₂) * (Z₁⁻¹ * P₁⁻¹) * (Z₂⁻¹ * P₂⁻¹) =
        P₁ * (Z₁ * P₂) * Z₂ * Z₁⁻¹ * P₁⁻¹ * Z₂⁻¹ * P₂⁻¹ by group, hc21.symm.eq,
      show P₁ * (P₂ * Z₁) * Z₂ * Z₁⁻¹ * P₁⁻¹ * Z₂⁻¹ * P₂⁻¹ =
        P₁ * P₂ * (Z₁ * Z₂) * Z₁⁻¹ * P₁⁻¹ * Z₂⁻¹ * P₂⁻¹ by group, hzz.eq,
      show P₁ * P₂ * (Z₂ * Z₁) * Z₁⁻¹ * P₁⁻¹ * Z₂⁻¹ * P₂⁻¹ =
        P₁ * P₂ * (Z₂ * P₁⁻¹) * Z₂⁻¹ * P₂⁻¹ by group, hc12.inv_left.symm.eq]; group
  have hAB := formPairTransv_mul_same_left hQ h1 h2 a b 1
  have hBA := formPairTransv_mul_same_left hQ h2 h1 b a 1
  simp only [one_mul, one_pow] at hAB hBA
  rw [add_comm (b • v₂) (a • v₁), dotProduct_mulVec_antisymm_of_isAlt hQ v₁ v₂, mul_neg,
    mul_comm b a] at hBA
  set d := a * b * (v₁ ⬝ᵥ (Q *ᵥ v₂))
  have h12 : e₀ ⬝ᵥ (Q *ᵥ (a • v₁ + b • v₂)) = 0 := by
    simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h1, h2]
  have hconj := mul_inv_eq_iff_eq_mul.mpr
    (commute_formPairTransv_formTransvectionGL hQ h12 1 (2 * d)).eq
  rw [hred, hAB, hBA, _root_.mul_inv_rev, formTransvectionGL_inv, neg_neg,
    show formPairTransv Q hQ e₀ (a • v₁ + b • v₂) 1 * formTransvectionGL Q hQ e₀ d *
        (formTransvectionGL Q hQ e₀ d * (formPairTransv Q hQ e₀ (a • v₁ + b • v₂) 1)⁻¹) =
      formPairTransv Q hQ e₀ (a • v₁ + b • v₂) 1 *
        (formTransvectionGL Q hQ e₀ d * formTransvectionGL Q hQ e₀ d) *
        (formPairTransv Q hQ e₀ (a • v₁ + b • v₂) 1)⁻¹ by group,
    formTransvectionGL_mul, show d + d = 2 * d by ring, hconj]; congr 1; dsimp [d]; ring

/-- Commutator of a transvection `T_y(a)` with a Heisenberg element `P(e₀, v, c) * T_{e₀}(t)` when
`e₀ ⊥ y` and `e₀ ⊥ v`. -/
theorem commutator_formTransvectionGL_formPairTransv_mul {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) {e₀ y v : Fin n → R}
    (hey : e₀ ⬝ᵥ (Q *ᵥ y) = 0) (hev : e₀ ⬝ᵥ (Q *ᵥ v) = 0) (a c t : R) :
    ⁅formTransvectionGL Q hQ y a,
      formPairTransv Q hQ e₀ v c * formTransvectionGL Q hQ e₀ t⁆ =
      formPairTransv Q hQ e₀ y (a * c * (y ⬝ᵥ (Q *ᵥ v))) *
        formTransvectionGL Q hQ e₀ (-(c ^ 2 * a * (y ⬝ᵥ (Q *ᵥ v)) ^ 2)) := by
  set T := formTransvectionGL Q hQ y a
  have hT_iso := formTransvectionGL_mem_formIsometrySubgroup Q hQ y a
  have hTe : (T : Matrix (Fin n) (Fin n) R) *ᵥ e₀ = e₀ := by
    rw [coe_formTransvectionGL, formTransvection_mulVec,
      dotProduct_mulVec_eq_zero_symm_of_isAlt hQ hey]; simp
  have hTv : (T : Matrix (Fin n) (Fin n) R) *ᵥ v = v + (a * (y ⬝ᵥ (Q *ᵥ v))) • y := by
    rw [coe_formTransvectionGL, formTransvection_mulVec]
  rw [commutatorElement_def, _root_.mul_inv_rev,
    show T * (formPairTransv Q hQ e₀ v c * formTransvectionGL Q hQ e₀ t) * T⁻¹ *
        ((formTransvectionGL Q hQ e₀ t)⁻¹ * (formPairTransv Q hQ e₀ v c)⁻¹) =
      (T * formPairTransv Q hQ e₀ v c * T⁻¹) *
        ((T * formTransvectionGL Q hQ e₀ t * T⁻¹) * (formTransvectionGL Q hQ e₀ t)⁻¹) *
        (formPairTransv Q hQ e₀ v c)⁻¹ by group,
    conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hT_iso, hTe, mul_inv_cancel, mul_one,
    conj_formPairTransv_of_mem_formIsometrySubgroup hQ hT_iso, hTe, hTv, formPairTransv_inv hQ hev]
  have hmul := formPairTransv_mul_same_left hQ (v₁ := v + (a * (y ⬝ᵥ (Q *ᵥ v))) • y)
    (by simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hev, hey]) hev 1 (-1) c
  simp only [mul_one, mul_neg, one_smul, neg_one_smul] at hmul
  rw [hmul, show v + (a * (y ⬝ᵥ (Q *ᵥ v))) • y + -v = (a * (y ⬝ᵥ (Q *ᵥ v))) • y by abel,
    formPairTransv_smul_right hQ hey, add_dotProduct, smul_dotProduct,
    dotProduct_mulVec_self_of_isAlt hQ, zero_add, smul_eq_mul]
  congr 1 <;> (congr 1; ring)

end FormPairTransv

/-! ### 2. Symplectic basis completion, isotropic-pair transitivity, and Heisenberg bridge -/

section SymplecticBasis

variable {K : Type*} [Field K]

private lemma exists_gl_of_symplecticBasis {m r : ℕ} (hr : r = m)
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) K}
    (b : Module.Basis (Fin r ⊕ Fin r) K (Fin (m + m) → K))
    (hb : ∀ x y, Matrix.toBilin' Q (b x) (b y) = Matrix.J (Fin r) K x y) :
    ∃ P : GL (Fin (m + m)) K,
      (P : Matrix _ _ K)ᵀ * Q * (P : Matrix _ _ K) = TauCeti.JFin m K ∧
      (∀ i : Fin m, (P : Matrix _ _ K) *ᵥ Pi.single (TauCeti.GLSymplecticFin.inlIdx m i) 1 =
        b (Sum.inl (finCongr hr.symm i))) ∧
      (∀ i : Fin m, (P : Matrix _ _ K) *ᵥ Pi.single (TauCeti.GLSymplecticFin.inrIdx m i) 1 =
        b (Sum.inr (finCongr hr.symm i))) := by
  subst hr
  let b' := b.reindex finSumFinEquiv
  let Pmat : Matrix (Fin (r + r)) (Fin (r + r)) K := Matrix.of fun i j ↦ b' j i
  have hPmat_single : ∀ j, Pmat *ᵥ Pi.single j 1 = b' j := fun j ↦ by
    ext i; rw [mulVec_single_one, Matrix.col_apply]; rfl
  have hPunit : IsUnit Pmat := (mulVec_injective_iff_isUnit (A := Pmat)).mp fun x y hxy ↦ by
    have hsub : ∑ j : Fin (r + r), (x j - y j) • b' j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
      ext i; simpa [mulVec, dotProduct, Pmat, mul_comm] using congrFun hxy i
    ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b'.linearIndependent _ hsub j)
  refine ⟨hPunit.unit, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · ext i j; change (Pmatᵀ * Q * Pmat) i j = TauCeti.JFin r K i j
    rw [show (Pmatᵀ * Q * Pmat) i j = Matrix.toBilin' Q (b' i) (b' j) by
          rw [Matrix.toBilin'_apply', ← hPmat_single i, ← hPmat_single j, dotProduct_mulVec,
            ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec,
            mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply],
      TauCeti.JFin_eq_submatrix, Matrix.submatrix_apply, Module.Basis.reindex_apply,
      Module.Basis.reindex_apply, hb]
  · rw [show (hPunit.unit : Matrix _ _ K) = Pmat from rfl, hPmat_single]
    simp only [b', Module.Basis.reindex_apply,
      TauCeti.GLSymplecticFin.finSumFinEquiv_symm_inlIdx]; rfl
  · rw [show (hPunit.unit : Matrix _ _ K) = Pmat from rfl, hPmat_single]
    simp only [b', Module.Basis.reindex_apply,
      TauCeti.GLSymplecticFin.finSumFinEquiv_symm_inrIdx]; rfl

/-- Complete any hyperbolic pair `(e₀, f₀)` with `e₀ ⬝ᵥ (Q *ᵥ f₀) = -1` to a symplectic basis
matrix `P : GL (Fin (m + m)) K` satisfying `Pᵀ * Q * P = TauCeti.JFin m K`. -/
theorem exists_gl_symplecticBasis_pair {m : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) K} (hQ : (Matrix.toBilin' Q).IsAlt) (hdet : Q.det ≠ 0)
    {e₀ f₀ : Fin (m + m) → K} (hef : e₀ ⬝ᵥ (Q *ᵥ f₀) = -1) :
    ∃ P : GL (Fin (m + m)) K,
      (P : Matrix (Fin (m + m)) (Fin (m + m)) K)ᵀ * Q *
          (P : Matrix (Fin (m + m)) (Fin (m + m)) K) = TauCeti.JFin m K ∧
      (P : Matrix (Fin (m + m)) (Fin (m + m)) K) *ᵥ
          Pi.single (TauCeti.GLSymplecticFin.inlIdx m ⟨0, hm⟩) 1 = e₀ ∧
      (P : Matrix (Fin (m + m)) (Fin (m + m)) K) *ᵥ
          Pi.single (TauCeti.GLSymplecticFin.inrIdx m ⟨0, hm⟩) 1 = f₀ := by
  let B := Matrix.toBilin' Q
  have hnd := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet
  have hfe : B f₀ e₀ = 1 := by
    rw [Matrix.toBilin'_apply', dotProduct_mulVec_antisymm_of_isAlt hQ e₀ f₀, hef, neg_neg]
  set Z := B.orthogonal (Submodule.span K ({e₀, f₀} : Set (Fin (m + m) → K)))
  obtain ⟨r, c, hc⟩ := (show (B.restrict Z).IsAlt from fun z ↦ hQ z.1).exists_basis_toMatrix_eq_J
    (hQ.restrict_nondegenerate_orthogonal_span_pair hfe hnd)
  obtain ⟨b, hb_J, hbd⟩ := hQ.exists_basis_apply_eq_J_of_basis_orthogonal_span_pair hfe c
    fun x y ↦ by rw [← hc, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply]
  have hr_eq : r + 1 = m := by
    have hcard := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at hcard; omega
  obtain ⟨P, hPJ, hPinl, hPinr⟩ := exists_gl_of_symplecticBasis hr_eq b hb_J
  exact ⟨P, hPJ, (hPinl ⟨0, hm⟩).trans (by change b (Sum.inl 0) = e₀; rw [hbd]; simp),
    (hPinr ⟨0, hm⟩).trans (by change b (Sum.inr 0) = f₀; rw [hbd]; simp)⟩

/-- Over any field `K` and rank `m ≥ 2`, complete a linearly independent isotropic pair `(u₁, u₂)`
to a symplectic basis matrix `P : GL (Fin (m + m)) K` with `Pᵀ * Q * P = TauCeti.JFin m K`. -/
theorem exists_gl_symplecticBasis_isotropic_pair {m : ℕ} (hm : 2 ≤ m)
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) K} (hQ : (Matrix.toBilin' Q).IsAlt) (hdet : Q.det ≠ 0)
    {u₁ u₂ : Fin (m + m) → K} (hli : LinearIndependent K ![u₁, u₂])
    (horth : u₁ ⬝ᵥ (Q *ᵥ u₂) = 0) :
    ∃ P : GL (Fin (m + m)) K,
      (P : Matrix (Fin (m + m)) (Fin (m + m)) K)ᵀ * Q *
          (P : Matrix (Fin (m + m)) (Fin (m + m)) K) = TauCeti.JFin m K ∧
      (P : Matrix (Fin (m + m)) (Fin (m + m)) K) *ᵥ
          Pi.single (TauCeti.GLSymplecticFin.inlIdx m ⟨0, by omega⟩) 1 = u₁ ∧
      (P : Matrix (Fin (m + m)) (Fin (m + m)) K) *ᵥ
          Pi.single (TauCeti.GLSymplecticFin.inlIdx m ⟨1, by omega⟩) 1 = u₂ := by
  let B := Matrix.toBilin' Q
  have hnd := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet
  obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin (m + m) → K, B w u₁ ≠ 0 ∧ B w u₂ = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, B a u₁ ≠ 0 := by by_contra! h; exact hli.ne_zero 0 (hnd.2 u₁ h)
    by_cases ha2 : B a u₂ = 0
    · exact ⟨a, ha, ha2⟩
    · by_contra! hall
      have hdep : u₁ - (B a u₁ * (B a u₂)⁻¹) • u₂ = 0 := hnd.2 _ fun x ↦ by
        have hx1 : B (x - (B x u₂ * (B a u₂)⁻¹) • a) u₁ = 0 := by_contra fun hne ↦ hall _ hne (by
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [mul_assoc, inv_mul_cancel₀ ha2, mul_one, sub_self])
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          at hx1 ⊢; linear_combination hx1
      exact one_ne_zero ((LinearIndependent.pair_iff.mp hli) 1 (-(B a u₁ * (B a u₂)⁻¹))
        (by rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact hdep)).1
  set f₁ : Fin (m + m) → K := (B w u₁)⁻¹ • w
  have hfe : B f₁ u₁ = 1 := by simp [f₁, inv_mul_cancel₀ hw1]
  set Z := B.orthogonal (Submodule.span K ({u₁, f₁} : Set (Fin (m + m) → K)))
  have hu₂_Z : u₂ ∈ Z := LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    have h1 : B u₁ u₂ = 0 := by rw [Matrix.toBilin'_apply']; exact horth
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, f₁,
      h1, hw2, mul_zero, add_zero]
  obtain ⟨r, c, hc_J, hc0⟩ := (show (B.restrict Z).IsAlt from fun z ↦ hQ z.1)
    |>.exists_basis_apply_eq_J_inl_zero_eq (hQ.restrict_nondegenerate_orthogonal_span_pair hfe hnd)
      (show (⟨u₂, hu₂_Z⟩ : Z) ≠ 0 from fun h ↦ hli.ne_zero 1 (congrArg Subtype.val h))
  obtain ⟨b, hb_J, hbd⟩ := hQ.exists_basis_apply_eq_J_of_basis_orthogonal_span_pair hfe c hc_J
  have hr_eq : r + 1 + 1 = m := by
    have hcard := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at hcard; omega
  obtain ⟨P, hPJ, hPinl, _⟩ := exists_gl_of_symplecticBasis hr_eq b hb_J
  exact ⟨P, hPJ, (hPinl ⟨0, by omega⟩).trans (by change b (Sum.inl 0) = u₁; rw [hbd]; simp),
    (hPinl ⟨1, by omega⟩).trans (by change b (Sum.inl (Fin.succ 0)) = u₂; rw [hbd]; simp [hc0])⟩

/-- If `P₁` and `P₂` both conjugate `Q` to `TauCeti.JFin m K`, then `P₂ * P₁⁻¹` preserves `Q`. -/
theorem mul_inv_mem_formIsometrySubgroup_of_congr {m : ℕ}
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) K} {P₁ P₂ : GL (Fin (m + m)) K}
    (hP₁ : (P₁ : Matrix _ _ K)ᵀ * Q * (P₁ : Matrix _ _ K) = TauCeti.JFin m K)
    (hP₂ : (P₂ : Matrix _ _ K)ᵀ * Q * (P₂ : Matrix _ _ K) = TauCeti.JFin m K) :
    P₂ * P₁⁻¹ ∈ GeneralLinearGroup.formIsometrySubgroup Q :=
  GeneralLinearGroup.mem_formIsometrySubgroup_iff.mpr <| by
    simp only [Units.val_mul, transpose_mul]
    calc (↑P₁⁻¹ : Matrix _ _ K)ᵀ * (P₂ : Matrix _ _ K)ᵀ * Q *
          ((P₂ : Matrix _ _ K) * (↑P₁⁻¹ : Matrix _ _ K))
        = (↑P₁⁻¹ : Matrix _ _ K)ᵀ * ((P₂ : Matrix _ _ K)ᵀ * Q * (P₂ : Matrix _ _ K)) *
          (↑P₁⁻¹ : Matrix _ _ K) := by simp only [Matrix.mul_assoc]
      _ = (↑P₁⁻¹ : Matrix _ _ K)ᵀ * ((P₁ : Matrix _ _ K)ᵀ * Q * (P₁ : Matrix _ _ K)) *
          (↑P₁⁻¹ : Matrix _ _ K) := by rw [hP₂, ← hP₁]
      _ = ((P₁ : Matrix _ _ K) * (↑P₁⁻¹ : Matrix _ _ K))ᵀ * Q *
          ((P₁ : Matrix _ _ K) * (↑P₁⁻¹ : Matrix _ _ K)) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- **Isotropic-pair transitivity of `Sp(Q)`**: for rank `m ≥ 2` over any field `K`, any two
linearly independent isotropic pairs `(u₁, u₂)` and `(v₁, v₂)` are related by an element of
`GeneralLinearGroup.formIsometrySubgroup Q`. -/
theorem exists_mem_formIsometrySubgroup_mulVec_pair {m : ℕ} (hm : 2 ≤ m)
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) K} (hQ : (Matrix.toBilin' Q).IsAlt) (hdet : Q.det ≠ 0)
    {u₁ u₂ v₁ v₂ : Fin (m + m) → K}
    (hu_li : LinearIndependent K ![u₁, u₂]) (hu_orth : u₁ ⬝ᵥ (Q *ᵥ u₂) = 0)
    (hv_li : LinearIndependent K ![v₁, v₂]) (hv_orth : v₁ ⬝ᵥ (Q *ᵥ v₂) = 0) :
    ∃ g ∈ GeneralLinearGroup.formIsometrySubgroup Q,
      (g : Matrix (Fin (m + m)) (Fin (m + m)) K) *ᵥ u₁ = v₁ ∧
      (g : Matrix (Fin (m + m)) (Fin (m + m)) K) *ᵥ u₂ = v₂ := by
  obtain ⟨P₁, hP₁J, hP₁1, hP₁2⟩ := exists_gl_symplecticBasis_isotropic_pair hm hQ hdet hu_li hu_orth
  obtain ⟨P₂, hP₂J, hP₂1, hP₂2⟩ := exists_gl_symplecticBasis_isotropic_pair hm hQ hdet hv_li hv_orth
  refine ⟨P₂ * P₁⁻¹, mul_inv_mem_formIsometrySubgroup_of_congr hP₁J hP₂J, ?_, ?_⟩
  · rw [Units.val_mul, ← hP₁1, mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, hP₂1]
  · rw [Units.val_mul, ← hP₁2, mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, hP₂2]

end SymplecticBasis

section HeisenbergBridge
open TauCeti.GLSymplecticFin

private lemma conj_formTransvectionGL_of_congr {m : ℕ}
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) ℚ} (hQ : (Matrix.toBilin' Q).IsAlt)
    (P : GL (Fin (m + m)) ℚ) (hP : (P : Matrix _ _ ℚ)ᵀ * Q * (P : Matrix _ _ ℚ) = TauCeti.JFin m ℚ)
    (v : Fin (m + m) → ℚ) (c : ℚ) :
    P * formTransvectionGL (TauCeti.JFin m ℚ)
        (isAlt_toBilin'_of_transpose_eq_neg (TauCeti.JFin_transpose m ℚ)) v c * P⁻¹ =
      formTransvectionGL Q hQ ((P : Matrix _ _ ℚ) *ᵥ v) c := Units.ext <| by
  have hJP : TauCeti.JFin m ℚ * (↑P⁻¹ : Matrix _ _ ℚ) = (P : Matrix _ _ ℚ)ᵀ * Q := by
    rw [← hP, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  simp only [Units.val_mul, coe_formTransvectionGL, formTransvection_def, mul_add, add_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Units.mul_inv, mul_vecMulVec, vecMulVec_mul]
  rw [vecMul_vecMul, hJP, ← vecMul_vecMul, vecMul_transpose]

private lemma map_symplecticTransvection_eq {m : ℕ} (v : Fin (m + m) → ℤ) (c : ℤ) :
    GeneralLinearGroup.map (Int.castRingHom ℚ)
        ((symplecticTransvection v c : TauCeti.GLSymplecticFin m ℤ) : GL (Fin (m + m)) ℤ) =
      formTransvectionGL (TauCeti.JFin m ℚ)
        (isAlt_toBilin'_of_transpose_eq_neg (TauCeti.JFin_transpose m ℚ))
        (fun i ↦ (v i : ℚ)) (c : ℚ) := by
  ext i j
  rw [GeneralLinearGroup.map_apply, coe_symplecticTransvection, coe_formTransvectionGL,
    formTransvection_def]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    Int.coe_castRingHom, Int.cast_add, Int.cast_mul, vecMul, dotProduct]
  have hJ : ∀ k, ((TauCeti.JFin m ℤ k j : ℤ) : ℚ) = TauCeti.JFin m ℚ k j := fun k ↦ by
    rw [TauCeti.JFin_eq_submatrix, TauCeti.JFin_eq_submatrix, submatrix_apply, submatrix_apply]
    obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective k <;>
      obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j <;>
      (rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; by_cases h : a = b <;> simp [J, h])
  split_ifs <;> simp [hJ]

private lemma single_intCast_rat {m : ℕ} (k : Fin (m + m)) :
    (fun i : Fin (m + m) ↦ (((Pi.single k (1 : ℤ) : Fin (m + m) → ℤ) i : ℤ) : ℚ)) =
      Pi.single k (1 : ℚ) := by ext i; by_cases hik : i = k <;> simp [hik]

/-- Orthogonality of transported standard basis vectors under `Pᵀ * Q * P = JFin m ℚ`. -/
lemma dotProduct_mulVec_single_eq_zero_of_congr_JFin {m : ℕ}
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) ℚ} {P : GL (Fin (m + m)) ℚ}
    (hP : (P : Matrix _ _ ℚ)ᵀ * Q * (P : Matrix _ _ ℚ) = TauCeti.JFin m ℚ)
    (a b : Fin (m + m)) (hJ : TauCeti.JFin m ℚ a b = 0) :
    ((P : Matrix _ _ ℚ) *ᵥ Pi.single a 1) ⬝ᵥ (Q *ᵥ ((P : Matrix _ _ ℚ) *ᵥ Pi.single b 1)) = 0 := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec, hP,
    mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply, hJ]

/-- The upper-left Lagrangian block of `TauCeti.JFin m ℚ` vanishes identically. -/
lemma JFin_inlIdx_inlIdx {m : ℕ} (i j : Fin m) :
    TauCeti.JFin m ℚ (inlIdx m i) (inlIdx m j) = 0 := by
  rw [TauCeti.JFin_eq_submatrix, submatrix_apply, finSumFinEquiv_symm_inlIdx,
    finSumFinEquiv_symm_inlIdx]; rfl

/-- The lower-right Lagrangian block of `TauCeti.JFin m ℚ` vanishes identically. -/
lemma JFin_inrIdx_inrIdx {m : ℕ} (i j : Fin m) :
    TauCeti.JFin m ℚ (inrIdx m i) (inrIdx m j) = 0 := by
  rw [TauCeti.JFin_eq_submatrix, submatrix_apply, finSumFinEquiv_symm_inrIdx,
    finSumFinEquiv_symm_inrIdx]; rfl

/-- Off-diagonal entries of the upper-right block of `TauCeti.JFin m ℚ` vanish. -/
lemma JFin_inlIdx_inrIdx {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    TauCeti.JFin m ℚ (inlIdx m i) (inrIdx m j) = 0 := by
  rw [TauCeti.JFin_eq_submatrix, submatrix_apply, finSumFinEquiv_symm_inlIdx,
    finSumFinEquiv_symm_inrIdx]; simp [Matrix.J, hij]

private lemma heisenberg_pair_mem {m N : ℕ} {Q : Matrix (Fin (m + m)) (Fin (m + m)) ℚ}
    (hQ : (Matrix.toBilin' Q).IsAlt) (P : GL (Fin (m + m)) ℚ)
    (hP : (P : Matrix _ _ ℚ)ᵀ * Q * (P : Matrix _ _ ℚ) = TauCeti.JFin m ℚ)
    {H : Subgroup (GL (Fin (m + m)) ℚ)} {a b : Fin (m + m)}
    (horth : ((P : Matrix _ _ ℚ) *ᵥ Pi.single a 1) ⬝ᵥ
      (Q *ᵥ ((P : Matrix _ _ ℚ) *ᵥ Pi.single b 1)) = 0)
    (hmem : formPairTransv Q hQ ((P : Matrix _ _ ℚ) *ᵥ Pi.single a 1)
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single b 1) (N : ℚ) ∈ H) (k : ℤ) :
    MulAut.conj P (GeneralLinearGroup.map (Int.castRingHom ℚ)
      ((pairTransv (Pi.single a 1) (Pi.single b 1) ((N : ℤ) * k) :
        TauCeti.GLSymplecticFin m ℤ) : GL (Fin (m + m)) ℤ)) ∈ H := by
  have hadd : (fun i : Fin (m + m) ↦
      (((Pi.single a (1 : ℤ) + Pi.single b (1 : ℤ) : Fin (m + m) → ℤ) i : ℤ) : ℚ)) =
      Pi.single a (1 : ℚ) + Pi.single b (1 : ℚ) := by
    ext i
    simp only [Pi.add_apply, Int.cast_add]
    rw [← single_intCast_rat a, ← single_intCast_rat b]
  simp only [pairTransv_def, Subgroup.coe_mul, map_mul, MulAut.conj_apply,
    map_symplecticTransvection_eq, conj_formTransvectionGL_of_congr hQ P hP, Int.cast_neg]
  rw [hadd, single_intCast_rat, single_intCast_rat, mulVec_add, ← formPairTransv_def]
  have hpow := zpow_mem hmem k; rw [formPairTransv_zpow hQ horth] at hpow
  convert hpow using 2; push_cast; ring

/-- Bridge for `posHeisenbergPowerSubgroup m N`: if `H ≤ GL (Fin (m + m)) ℚ` contains the
`P`-transported level-`N` positive Heisenberg generators along `e₀ = P eVec 0`, then
`posHeisenbergPowerSubgroup m N` pulls back into `H`. -/
theorem posHeisenbergPowerSubgroup_le_comap_of_mem {m N : ℕ}
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) ℚ} (hQ : (Matrix.toBilin' Q).IsAlt)
    (P : GL (Fin (m + m)) ℚ) (hP : (P : Matrix _ _ ℚ)ᵀ * Q * (P : Matrix _ _ ℚ) = TauCeti.JFin m ℚ)
    {H : Subgroup (GL (Fin (m + m)) ℚ)}
    (hlong : ∀ (h0 : 0 < m), formTransvectionGL Q hQ
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single (inlIdx m ⟨0, h0⟩) 1) (N : ℚ) ∈ H)
    (hdiff : ∀ (h0 : 0 < m) (j : Fin m), ⟨0, h0⟩ ≠ j → formPairTransv Q hQ
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single (inlIdx m ⟨0, h0⟩) 1)
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single (inrIdx m j) 1) (N : ℚ) ∈ H)
    (hsum : ∀ (h0 : 0 < m) (j : Fin m), ⟨0, h0⟩ ≠ j → formPairTransv Q hQ
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single (inlIdx m ⟨0, h0⟩) 1)
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single (inlIdx m j) 1) (N : ℚ) ∈ H) :
    posHeisenbergPowerSubgroup m N ≤ H.comap ((MulAut.conj P).toMonoidHom.comp
      ((GeneralLinearGroup.map (Int.castRingHom ℚ)).comp
        (TauCeti.GLSymplecticFin m ℤ).subtype)) := by
  rw [posHeisenbergPowerSubgroup_def, Subgroup.closure_le]
  rintro g ((⟨h0, t, rfl⟩ | ⟨h0, j, hj, t, rfl⟩) | ⟨h0, j, hj, t, rfl⟩)
  · simp only [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      positiveLongRootTransvectionUnit_eq_symplecticTransvection, map_symplecticTransvection_eq,
      conj_formTransvectionGL_of_congr hQ P hP, single_intCast_rat]
    have hpow := zpow_mem (hlong h0) (-t); rw [formTransvectionGL_zpow] at hpow
    convert hpow using 2; push_cast; ring
  · simp only [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom, differenceShortRootUnit_eq_symplecticTransvection]
    exact heisenberg_pair_mem hQ P hP
      (dotProduct_mulVec_single_eq_zero_of_congr_JFin hP _ _ (JFin_inlIdx_inrIdx hj))
      (hdiff h0 j hj) t
  · simp only [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom]
    rw [show positiveSumShortRootUnit hj ((N : ℤ) * t) =
        pairTransv (eVec m ⟨0, h0⟩) (eVec m j) ((N : ℤ) * (-t)) by
      rw [positiveSumShortRootUnit_eq_symplecticTransvection, pairTransv_def, mul_neg, neg_neg]]
    exact heisenberg_pair_mem hQ P hP
      (dotProduct_mulVec_single_eq_zero_of_congr_JFin hP _ _ (JFin_inlIdx_inlIdx _ _))
      (hsum h0 j hj) (-t)

/-- Bridge for `negHeisenbergPowerSubgroup m N`: if `H ≤ GL (Fin (m + m)) ℚ` contains the
`P`-transported level-`N` negative Heisenberg generators along `f₀ = P fVec 0`, then
`negHeisenbergPowerSubgroup m N` pulls back into `H`. -/
theorem negHeisenbergPowerSubgroup_le_comap_of_mem {m N : ℕ}
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) ℚ} (hQ : (Matrix.toBilin' Q).IsAlt)
    (P : GL (Fin (m + m)) ℚ) (hP : (P : Matrix _ _ ℚ)ᵀ * Q * (P : Matrix _ _ ℚ) = TauCeti.JFin m ℚ)
    {H : Subgroup (GL (Fin (m + m)) ℚ)}
    (hlong : ∀ (h0 : 0 < m), formTransvectionGL Q hQ
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single (inrIdx m ⟨0, h0⟩) 1) (N : ℚ) ∈ H)
    (hdiff : ∀ (h0 : 0 < m) (j : Fin m), j ≠ ⟨0, h0⟩ → formPairTransv Q hQ
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single (inrIdx m ⟨0, h0⟩) 1)
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single (inlIdx m j) 1) (N : ℚ) ∈ H)
    (hsum : ∀ (h0 : 0 < m) (j : Fin m), ⟨0, h0⟩ ≠ j → formPairTransv Q hQ
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single (inrIdx m ⟨0, h0⟩) 1)
      ((P : Matrix _ _ ℚ) *ᵥ Pi.single (inrIdx m j) 1) (N : ℚ) ∈ H) :
    negHeisenbergPowerSubgroup m N ≤ H.comap ((MulAut.conj P).toMonoidHom.comp
      ((GeneralLinearGroup.map (Int.castRingHom ℚ)).comp
        (TauCeti.GLSymplecticFin m ℤ).subtype)) := by
  rw [negHeisenbergPowerSubgroup_def, Subgroup.closure_le]
  rintro g ((⟨h0, t, rfl⟩ | ⟨h0, j, hj, t, rfl⟩) | ⟨h0, j, hj, t, rfl⟩)
  · simp only [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      negativeLongRootTransvectionUnit_eq_symplecticTransvection, map_symplecticTransvection_eq,
      conj_formTransvectionGL_of_congr hQ P hP, single_intCast_rat]
    have hpow := zpow_mem (hlong h0) t; rw [formTransvectionGL_zpow] at hpow
    convert hpow using 2; push_cast; ring
  · simp only [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom, differenceShortRootUnit_eq_symplecticTransvection]
    have ho := dotProduct_mulVec_single_eq_zero_of_congr_JFin hP (inlIdx m j) (inrIdx m ⟨0, h0⟩)
      (JFin_inlIdx_inrIdx hj)
    exact heisenberg_pair_mem hQ P hP ho
      (by rw [formPairTransv_comm hQ ho]; exact hdiff h0 j hj) t
  · simp only [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom, negativeSumShortRootUnit_eq_symplecticTransvection]
    exact heisenberg_pair_mem hQ P hP
      (dotProduct_mulVec_single_eq_zero_of_congr_JFin hP _ _ (JFin_inrIdx_inrIdx _ _))
      (hsum h0 j hj) t

end HeisenbergBridge

end Matrix
