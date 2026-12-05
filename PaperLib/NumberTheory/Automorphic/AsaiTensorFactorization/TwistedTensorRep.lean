module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Weil Restriction $L$-Group and Twisted Tensor (Asai) Representations

Unconditional representation-theoretic and matrix-basis foundations for the Langlands $L$-group of
the Weil restriction $G = \mathrm{Res}_{E/F}\mathrm{GL}_n$ across a quadratic extension $E/F$ with
Galois group $\mathrm{Gal}(E/F) \cong \mathbb{Z}/2\mathbb{Z}$ and its $n^2$-dimensional twisted
tensor (Asai) representations $\mathrm{Asai}^+$ and $\mathrm{Asai}^-$ (Goldberg 1994, §§2–3,
pp. 70–75, and Cartier 1979, §3):
* **Concrete Weil restriction $L$-group**: `ResGLLGroup n C` realizing the semidirect product
  $(\mathrm{GL}_n(C) \times \mathrm{GL}_n(C)) \rtimes_{\mathrm{swap}} (\mathbb{Z}/2\mathbb{Z})$,
  its group structure, Galois projection `galHom`, index-$2$ Weil subgroup `weilSubgroup`,
  Frobenius-squaring identity `frobenius_sq`, diagonal base-change $L$-homomorphism
  `baseChangeLHom`, Chevalley–contragredient automorphism `contragredientLGroupEquiv`, and
  quadratic Galois sign character `quadSignChar`.
* **Asai representations $\mathrm{Asai}^+$ and $\mathrm{Asai}^-$**: `asaiSignedRep`,
  `asaiPlusRep`, and `asaiMinusRep` acting by $C$-linear automorphisms on
  `Matrix (Fin n) (Fin n) C`, character-twist relation `asaiMinusRep_eq_quadSignChar_smul`,
  Frobenius-square coincidence `asaiPlusRep_frobenius_sq` and `asaiMinusRep_frobenius_sq`,
  canonical tensor-product equivariance under `vecTensorEquivMat` on $(C^n) \otimes_C (C^n)$,
  symmetric/skew-symmetric direct-sum decomposition along `baseChangeLHom`, and contragredient
  duality under `frobPairing`.
* **Standard-basis matrix model, Kronecker tensor product, and twisted traces**:
  `matToVecEquiv`, `matEndAlgEquiv`, `asaiPlusMat`, and `asaiMinusMat` on `Fin n × Fin n`,
  proving `asaiPlusMat ⟨A, B, 0⟩ = Matrix.kroneckerMap (· * ·) A.val B.val` on the split coset and
  the exact inert-coset trace formulas `trace (asaiPlusMat ⟨g₁, g₂, 1⟩) = trace (g₁.val * g₂.val)`
  and `trace (asaiMinusMat ⟨g₁, g₂, 1⟩) = -trace (g₁.val * g₂.val)`.

Diagonal Satake eigenvalue polynomials, inert local Asai $L$-factor factorizations, and
characteristic-zero vs characteristic-$2$ equivalence sharpness are developed in
`PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.AsaiCharPoly`.

## Main declarations

- `AsaiTensorFactorization.TwistedTensorRep.ResGLLGroup`,
  `AsaiTensorFactorization.TwistedTensorRep.galHom`,
  `AsaiTensorFactorization.TwistedTensorRep.weilSubgroup`,
  `AsaiTensorFactorization.TwistedTensorRep.weilSubgroup_index`,
  `AsaiTensorFactorization.TwistedTensorRep.frobenius_sq`,
  `AsaiTensorFactorization.TwistedTensorRep.baseChangeLHom`,
  `AsaiTensorFactorization.TwistedTensorRep.contragredientLGroupEquiv`,
  `AsaiTensorFactorization.TwistedTensorRep.quadSignChar`
- `AsaiTensorFactorization.TwistedTensorRep.asaiSignedRep`,
  `AsaiTensorFactorization.TwistedTensorRep.asaiPlusRep`,
  `AsaiTensorFactorization.TwistedTensorRep.asaiMinusRep`,
  `AsaiTensorFactorization.TwistedTensorRep.asaiMinusRep_eq_quadSignChar_smul`,
  `AsaiTensorFactorization.TwistedTensorRep.vecTensorEquivMat`,
  `AsaiTensorFactorization.TwistedTensorRep.isCompl_symm_skewSymm`,
  `AsaiTensorFactorization.TwistedTensorRep.frobPairing_asaiSignedRep_contragredient`
- `AsaiTensorFactorization.TwistedTensorRep.matToVecEquiv`,
  `AsaiTensorFactorization.TwistedTensorRep.matEndAlgEquiv`,
  `AsaiTensorFactorization.TwistedTensorRep.asaiPlusMat`,
  `AsaiTensorFactorization.TwistedTensorRep.asaiMinusMat`,
  `AsaiTensorFactorization.TwistedTensorRep.asaiPlusMat_gal_zero`,
  `AsaiTensorFactorization.TwistedTensorRep.trace_asaiPlusMat_gal_one`,
  `AsaiTensorFactorization.TwistedTensorRep.trace_asaiMinusMat_gal_one`
-/

@[expose] public section

open Matrix
open scoped TensorProduct

namespace AsaiTensorFactorization.TwistedTensorRep

/-! ### 1. Concrete Weil Restriction $L$-Group ${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$ -/

private theorem zmod_two_eq_zero_or_one (ε : ZMod 2) : ε = 0 ∨ ε = 1 := by
  fin_cases ε
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private theorem zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

/-- Concrete Langlands $L$-group $(\mathrm{GL}_n(C) \times \mathrm{GL}_n(C)) \rtimes_{\mathrm{swap}}
(\mathbb{Z}/2\mathbb{Z})$ of the Weil restriction $\mathrm{Res}_{E/F}\mathrm{GL}_n$ for a quadratic
extension $E/F$, over an arbitrary commutative ring $C$. -/
@[ext]
structure ResGLLGroup (n : ℕ) (C : Type*) [CommRing C] where
  /-- First $\mathrm{GL}_n(C)$ coordinate in the dual group $(\mathrm{GL}_n(C))^2$. -/
  leftGL : Matrix.GeneralLinearGroup (Fin n) C
  /-- Second $\mathrm{GL}_n(C)$ coordinate swapped by the non-trivial Galois element. -/
  rightGL : Matrix.GeneralLinearGroup (Fin n) C
  /-- Quadratic Galois component in $\mathrm{Gal}(E/F) \cong \mathbb{Z}/2\mathbb{Z}$. -/
  gal : ZMod 2

section LGroupStructure

variable {n : ℕ} {C : Type*} [CommRing C]

/-- Dichotomy on the Galois component of any element in `ResGLLGroup n C`. -/
theorem gal_eq_zero_or_one (w : ResGLLGroup n C) : w.gal = 0 ∨ w.gal = 1 :=
  zmod_two_eq_zero_or_one w.gal

instance instOneResGLLGroup : One (ResGLLGroup n C) where
  one := ⟨1, 1, 0⟩

/-- Semidirect multiplication on `ResGLLGroup n C`: `(g₁, g₂, 0)` multiplies componentwise, while
`(g₁, g₂, 1)` swaps `(h₁, h₂)` into `(h₂, h₁)` on the right factor. -/
instance instMulResGLLGroup : Mul (ResGLLGroup n C) where
  mul w₁ w₂ :=
    if w₁.gal = 0 then
      ⟨w₁.leftGL * w₂.leftGL, w₁.rightGL * w₂.rightGL, w₂.gal⟩
    else
      ⟨w₁.leftGL * w₂.rightGL, w₁.rightGL * w₂.leftGL, w₁.gal + w₂.gal⟩

/-- Explicit semidirect inverse on `ResGLLGroup n C`: `(g₁, g₂, 0)⁻¹ = (g₁⁻¹, g₂⁻¹, 0)` and
`(g₁, g₂, 1)⁻¹ = (g₂⁻¹, g₁⁻¹, 1)`. -/
instance instInvResGLLGroup : Inv (ResGLLGroup n C) where
  inv w :=
    if w.gal = 0 then ⟨w.leftGL⁻¹, w.rightGL⁻¹, 0⟩ else ⟨w.rightGL⁻¹, w.leftGL⁻¹, 1⟩

theorem one_def : (1 : ResGLLGroup n C) = ⟨1, 1, 0⟩ := rfl

@[simp] theorem one_leftGL : (1 : ResGLLGroup n C).leftGL = 1 := rfl

@[simp] theorem one_rightGL : (1 : ResGLLGroup n C).rightGL = 1 := rfl

@[simp] theorem one_gal : (1 : ResGLLGroup n C).gal = 0 := rfl

@[simp]
theorem mul_of_gal_zero (g₁ g₂ h₁ h₂ : Matrix.GeneralLinearGroup (Fin n) C) (ε' : ZMod 2) :
    (⟨g₁, g₂, 0⟩ : ResGLLGroup n C) * ⟨h₁, h₂, ε'⟩ = ⟨g₁ * h₁, g₂ * h₂, ε'⟩ := rfl

@[simp]
theorem mul_of_gal_one (g₁ g₂ h₁ h₂ : Matrix.GeneralLinearGroup (Fin n) C) (ε' : ZMod 2) :
    (⟨g₁, g₂, 1⟩ : ResGLLGroup n C) * ⟨h₁, h₂, ε'⟩ = ⟨g₁ * h₂, g₂ * h₁, 1 + ε'⟩ :=
  ite_eq_right zmod_two_one_ne_zero

@[simp]
theorem mul_gal (w₁ w₂ : ResGLLGroup n C) : (w₁ * w₂).gal = w₁.gal + w₂.gal := by
  rcases w₁ with ⟨g₁, g₂, ε₁⟩
  rcases w₂ with ⟨h₁, h₂, ε₂⟩
  rcases zmod_two_eq_zero_or_one ε₁ with rfl | rfl
  · simp
  · simp

@[simp]
theorem inv_of_gal_zero (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (⟨g₁, g₂, 0⟩ : ResGLLGroup n C)⁻¹ = ⟨g₁⁻¹, g₂⁻¹, 0⟩ := rfl

@[simp]
theorem inv_of_gal_one (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (⟨g₁, g₂, 1⟩ : ResGLLGroup n C)⁻¹ = ⟨g₂⁻¹, g₁⁻¹, 1⟩ :=
  ite_eq_right zmod_two_one_ne_zero

@[simp]
theorem inv_gal (w : ResGLLGroup n C) : w⁻¹.gal = w.gal := by
  rcases w with ⟨g₁, g₂, ε⟩
  rcases zmod_two_eq_zero_or_one ε with rfl | rfl
  · rfl
  · simp

instance instGroupResGLLGroup : Group (ResGLLGroup n C) where
  mul_assoc w₁ w₂ w₃ := by
    rcases w₁ with ⟨g₁, g₂, ε₁⟩
    rcases w₂ with ⟨h₁, h₂, ε₂⟩
    rcases w₃ with ⟨k₁, k₂, ε₃⟩
    rcases zmod_two_eq_zero_or_one ε₁ with rfl | rfl
    · rcases zmod_two_eq_zero_or_one ε₂ with rfl | rfl
      · simp [mul_assoc]
      · simp [mul_assoc]
    · rcases zmod_two_eq_zero_or_one ε₂ with rfl | rfl
      · simp [mul_assoc]
      · simp [← add_assoc, zmod_two_one_add_one, mul_assoc]
  one_mul w := by
    rcases w with ⟨g₁, g₂, ε⟩
    simp [one_def]
  mul_one w := by
    rcases w with ⟨g₁, g₂, ε⟩
    rcases zmod_two_eq_zero_or_one ε with rfl | rfl
    · simp [one_def]
    · simp [one_def]
  inv_mul_cancel w := by
    rcases w with ⟨g₁, g₂, ε⟩
    rcases zmod_two_eq_zero_or_one ε with rfl | rfl
    · simp [one_def]
    · simp [zmod_two_one_add_one, one_def]

/-- Frobenius-squaring product identity in ${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$:
for `w = ⟨g₁, g₂, 1⟩`, `w * w = ⟨g₁ * g₂, g₂ * g₁, 0⟩`. -/
theorem frobenius_mul_self (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (⟨g₁, g₂, 1⟩ : ResGLLGroup n C) * ⟨g₁, g₂, 1⟩ = ⟨g₁ * g₂, g₂ * g₁, 0⟩ := by
  simp [zmod_two_one_add_one]

/-- Frobenius-squaring power identity: `⟨g₁, g₂, 1⟩ ^ 2 = ⟨g₁ * g₂, g₂ * g₁, 0⟩`. -/
@[simp]
theorem frobenius_sq (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (⟨g₁, g₂, 1⟩ : ResGLLGroup n C) ^ 2 = ⟨g₁ * g₂, g₂ * g₁, 0⟩ := by
  rw [sq, frobenius_mul_self]

/-- Right coset factorization of any element in the non-trivial Galois coset as an identity-coset
element times the pure swap involution `⟨1, 1, 1⟩`. -/
theorem coset_decomp_gal_one (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (⟨g₁, g₂, 1⟩ : ResGLLGroup n C) = ⟨g₁, g₂, 0⟩ * ⟨1, 1, 1⟩ := by simp

end LGroupStructure

/-- Galois projection homomorphism `ResGLLGroup n C →* Multiplicative (ZMod 2)` onto the
quotient $\mathrm{Gal}(E/F) \cong \mathbb{Z}/2\mathbb{Z}$. -/
def galHom (n : ℕ) (C : Type*) [CommRing C] :
    ResGLLGroup n C →* Multiplicative (ZMod 2) where
  toFun w := Multiplicative.ofAdd w.gal
  map_one' := rfl
  map_mul' w₁ w₂ := by rw [mul_gal, ofAdd_add]

@[simp]
theorem galHom_apply {n : ℕ} {C : Type*} [CommRing C] (w : ResGLLGroup n C) :
    galHom n C w = Multiplicative.ofAdd w.gal := rfl

theorem galHom_surjective (n : ℕ) (C : Type*) [CommRing C] :
    Function.Surjective (galHom n C) :=
  fun x ↦ ⟨⟨1, 1, Multiplicative.toAdd x⟩, rfl⟩

/-- The normal index-$2$ Weil dual subgroup
$\mathrm{GL}_n(C) \times \mathrm{GL}_n(C) \trianglelefteq {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$
cut out by `gal = 0`. -/
def weilSubgroup (n : ℕ) (C : Type*) [CommRing C] : Subgroup (ResGLLGroup n C) :=
  (galHom n C).ker

@[simp]
theorem mem_weilSubgroup_iff {n : ℕ} {C : Type*} [CommRing C] (w : ResGLLGroup n C) :
    w ∈ weilSubgroup n C ↔ w.gal = 0 := by
  rw [weilSubgroup, MonoidHom.mem_ker, galHom_apply]
  exact ⟨fun h ↦ Multiplicative.ofAdd.injective h, fun h ↦ by rw [h, ofAdd_zero]⟩

/-- `weilSubgroup n C` has index exactly $2$ in `ResGLLGroup n C`. -/
theorem weilSubgroup_index (n : ℕ) (C : Type*) [CommRing C] :
    (weilSubgroup n C).index = 2 := by
  rw [weilSubgroup, Subgroup.index_ker, MonoidHom.range_eq_top.mpr (galHom_surjective n C)]
  rw [Subgroup.card_top]
  simp

/-- Canonical inclusion homomorphism `(GL_n(C) × GL_n(C)) →* ResGLLGroup n C` onto the
identity Galois component `weilSubgroup n C`. -/
def weilInlHom (n : ℕ) (C : Type*) [CommRing C] :
    Matrix.GeneralLinearGroup (Fin n) C × Matrix.GeneralLinearGroup (Fin n) C →*
      ResGLLGroup n C where
  toFun p := ⟨p.1, p.2, 0⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem weilInlHom_apply {n : ℕ} {C : Type*} [CommRing C]
    (p : Matrix.GeneralLinearGroup (Fin n) C × Matrix.GeneralLinearGroup (Fin n) C) :
    weilInlHom n C p = ⟨p.1, p.2, 0⟩ := rfl

theorem weilInlHom_injective (n : ℕ) (C : Type*) [CommRing C] :
    Function.Injective (weilInlHom n C) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ hpq
  simpa [ResGLLGroup.ext_iff] using hpq

theorem range_weilInlHom (n : ℕ) (C : Type*) [CommRing C] :
    (weilInlHom n C).range = weilSubgroup n C := by
  ext w
  rw [MonoidHom.mem_range, mem_weilSubgroup_iff]
  exact ⟨by rintro ⟨⟨g₁, g₂⟩, rfl⟩
            rfl,
    fun hw ↦ ⟨(w.leftGL, w.rightGL), ResGLLGroup.ext rfl rfl hw.symm⟩⟩

/-- Diagonal base-change $L$-group homomorphism
${}^L\mathrm{BC} : \mathrm{GL}_n(C) \times \mathrm{Gal}(E/F) \to
{}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$ sending `(g, ε)` to `⟨g, g, ε⟩`. -/
def baseChangeLHom (n : ℕ) (C : Type*) [CommRing C] :
    Matrix.GeneralLinearGroup (Fin n) C × Multiplicative (ZMod 2) →* ResGLLGroup n C where
  toFun p := ⟨p.1, p.1, Multiplicative.toAdd p.2⟩
  map_one' := rfl
  map_mul' p q := by
    rcases p with ⟨g, ε₁⟩
    rcases q with ⟨h, ε₂⟩
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd ε₁) with h0 | h1
    · simp [toAdd_mul, h0]
    · simp [toAdd_mul, h1]

@[simp]
theorem baseChangeLHom_apply {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) (ε : Multiplicative (ZMod 2)) :
    baseChangeLHom n C (g, ε) = ⟨g, g, Multiplicative.toAdd ε⟩ := rfl

theorem baseChangeLHom_injective (n : ℕ) (C : Type*) [CommRing C] :
    Function.Injective (baseChangeLHom n C) := by
  rintro ⟨g, ε₁⟩ ⟨h, ε₂⟩ hpq
  exact Prod.ext (congrArg ResGLLGroup.leftGL hpq)
    (Multiplicative.toAdd.injective (congrArg ResGLLGroup.gal hpq))

/-- Inverse-transpose Chevalley involution $g \mapsto (g^{-1})^T$ on $\mathrm{GL}_n(C)$. -/
def contragredientGL {n : ℕ} {C : Type*} [CommRing C] :
    Matrix.GeneralLinearGroup (Fin n) C ≃* Matrix.GeneralLinearGroup (Fin n) C where
  toFun g :=
    { val := (g⁻¹).valᵀ
      inv := g.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  invFun g :=
    { val := (g⁻¹).valᵀ
      inv := g.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  left_inv g := by
    ext : 1
    exact Matrix.transpose_transpose g.val
  right_inv g := by
    ext : 1
    exact Matrix.transpose_transpose g.val
  map_mul' g h := by
    ext : 1
    change ((g * h)⁻¹).valᵀ = (g⁻¹).valᵀ * (h⁻¹).valᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

@[simp]
theorem val_contragredientGL {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (contragredientGL g).val = (g⁻¹).valᵀ := rfl

@[simp]
theorem contragredientGL_involutive {n : ℕ} {C : Type*} [CommRing C]
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    contragredientGL (contragredientGL g) = g :=
  contragredientGL.left_inv g

/-- Contragredient $L$-group automorphism $\vartheta(g_1, g_2, \varepsilon) =
((g_1^{-1})^T, (g_2^{-1})^T, \varepsilon)$ on ${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$. -/
def contragredientLGroupEquiv (n : ℕ) (C : Type*) [CommRing C] :
    ResGLLGroup n C ≃* ResGLLGroup n C where
  toFun w := ⟨contragredientGL w.leftGL, contragredientGL w.rightGL, w.gal⟩
  invFun w := ⟨contragredientGL w.leftGL, contragredientGL w.rightGL, w.gal⟩
  left_inv w := by
    rcases w with ⟨g₁, g₂, ε⟩
    simp
  right_inv w := by
    rcases w with ⟨g₁, g₂, ε⟩
    simp
  map_mul' w₁ w₂ := by
    rcases w₁ with ⟨g₁, g₂, ε₁⟩
    rcases w₂ with ⟨h₁, h₂, ε₂⟩
    rcases zmod_two_eq_zero_or_one ε₁ with rfl | rfl
    · simp [map_mul]
    · simp [map_mul]

/-- Quadratic Galois sign character $\omega_{E/F} :
{}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C) \to C^\times$ sending `gal = 0` to `1` and `gal = 1` to
`-1`. -/
def quadSignChar (n : ℕ) (C : Type*) [CommRing C] : ResGLLGroup n C →* Cˣ where
  toFun w := if w.gal = 0 then 1 else -1
  map_one' := rfl
  map_mul' w₁ w₂ := by
    rcases w₁ with ⟨g₁, g₂, ε₁⟩
    rcases w₂ with ⟨h₁, h₂, ε₂⟩
    rcases zmod_two_eq_zero_or_one ε₁ with rfl | rfl
    · rcases zmod_two_eq_zero_or_one ε₂ with rfl | rfl
      · simp
      · simp
    · rcases zmod_two_eq_zero_or_one ε₂ with rfl | rfl
      · simp
      · simp [zmod_two_one_add_one]

@[simp]
theorem quadSignChar_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    quadSignChar n C ⟨g₁, g₂, 0⟩ = 1 := rfl

@[simp]
theorem quadSignChar_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    quadSignChar n C ⟨g₁, g₂, 1⟩ = -1 := by
  change (if (1 : ZMod 2) = 0 then (1 : Cˣ) else -1) = -1
  exact ite_eq_right zmod_two_one_ne_zero

@[simp]
theorem quadSignChar_sq_eq_one {n : ℕ} {C : Type*} [CommRing C] (w : ResGLLGroup n C) :
    quadSignChar n C w * quadSignChar n C w = 1 := by
  rcases w with ⟨g₁, g₂, ε⟩
  rcases zmod_two_eq_zero_or_one ε with rfl | rfl
  · simp
  · simp

/-! ### 2. Asai Representations $\mathrm{Asai}^+$ and $\mathrm{Asai}^-$ on Matrix Space -/

/-- Sign unit associated to `s : Bool`: `+1` for `s = false` ($\mathrm{Asai}^+$) and `-1` for
`s = true` ($\mathrm{Asai}^-$). -/
def asaiSignUnit (C : Type*) [CommRing C] (s : Bool) : Cˣ :=
  if s then -1 else 1

@[simp] theorem asaiSignUnit_false (C : Type*) [CommRing C] : asaiSignUnit C false = 1 := rfl

@[simp] theorem asaiSignUnit_true (C : Type*) [CommRing C] : asaiSignUnit C true = -1 := rfl

@[simp]
theorem asaiSignUnit_mul_self (C : Type*) [CommRing C] (s : Bool) :
    asaiSignUnit C s * asaiSignUnit C s = 1 := by
  cases s
  · simp
  · simp

@[simp]
theorem val_asaiSignUnit_mul_self (C : Type*) [CommRing C] (s : Bool) :
    (asaiSignUnit C s : C) * (asaiSignUnit C s : C) = 1 := by
  cases s
  · simp
  · simp

/-- Matrix transpose as an involutive $C$-linear equivalence on `Matrix (Fin n) (Fin n) C`. -/
def transposeLinearEquiv (n : ℕ) (C : Type*) [CommRing C] :
    Matrix (Fin n) (Fin n) C ≃ₗ[C] Matrix (Fin n) (Fin n) C where
  toFun X := Xᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := by simp
  invFun X := Xᵀ
  left_inv X := Matrix.transpose_transpose X
  right_inv X := Matrix.transpose_transpose X

@[simp]
theorem transposeLinearEquiv_apply {n : ℕ} {C : Type*} [CommRing C]
    (X : Matrix (Fin n) (Fin n) C) :
    transposeLinearEquiv n C X = Xᵀ := rfl

/-- Bilateral congruence equivalence $X \mapsto g_1 X g_2^T$ on `Matrix (Fin n) (Fin n) C` for
$(g_1, g_2) \in \mathrm{GL}_n(C) \times \mathrm{GL}_n(C)$. -/
def bilinConjEquiv {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix (Fin n) (Fin n) C ≃ₗ[C] Matrix (Fin n) (Fin n) C where
  toFun X := g₁.val * X * g₂.valᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp
  invFun X := (g₁⁻¹).val * X * (g₂⁻¹).valᵀ
  left_inv X := by
    calc
      (g₁⁻¹).val * (g₁.val * X * g₂.valᵀ) * (g₂⁻¹).valᵀ
          = ((g₁⁻¹).val * g₁.val) * X * (g₂.valᵀ * (g₂⁻¹).valᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * X * (g₂⁻¹.val * g₂.val)ᵀ := by
            rw [Units.inv_mul, Matrix.transpose_mul]
      _ = X := by
            rw [Units.inv_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  right_inv X := by
    calc
      g₁.val * ((g₁⁻¹).val * X * (g₂⁻¹).valᵀ) * g₂.valᵀ
          = (g₁.val * (g₁⁻¹).val) * X * ((g₂⁻¹).valᵀ * g₂.valᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * X * (g₂.val * (g₂⁻¹).val)ᵀ := by
            rw [Units.mul_inv, Matrix.transpose_mul]
      _ = X := by
            rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

@[simp]
theorem bilinConjEquiv_apply {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (X : Matrix (Fin n) (Fin n) C) :
    bilinConjEquiv g₁ g₂ X = g₁.val * X * g₂.valᵀ := rfl

/-- Unified signed Asai linear automorphism on `Matrix (Fin n) (Fin n) C`:
acts by $X \mapsto g_1 X g_2^T$ when `w.gal = 0`, and by $X \mapsto \pm g_1 X^T g_2^T$
(`+` for `s = false`, `-` for `s = true`) when `w.gal = 1`. -/
def asaiSignedEquiv (n : ℕ) (C : Type*) [CommRing C] (s : Bool) (w : ResGLLGroup n C) :
    Matrix (Fin n) (Fin n) C ≃ₗ[C] Matrix (Fin n) (Fin n) C :=
  if w.gal = 0 then
    bilinConjEquiv w.leftGL w.rightGL
  else
    asaiSignUnit C s • ((transposeLinearEquiv n C).trans (bilinConjEquiv w.leftGL w.rightGL))

@[simp]
theorem asaiSignedEquiv_gal_zero {n : ℕ} {C : Type*} [CommRing C] (s : Bool)
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (X : Matrix (Fin n) (Fin n) C) :
    asaiSignedEquiv n C s ⟨g₁, g₂, 0⟩ X = g₁.val * X * g₂.valᵀ := rfl

@[simp]
theorem asaiSignedEquiv_gal_one {n : ℕ} {C : Type*} [CommRing C] (s : Bool)
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (X : Matrix (Fin n) (Fin n) C) :
    asaiSignedEquiv n C s ⟨g₁, g₂, 1⟩ X =
      (asaiSignUnit C s : C) • (g₁.val * Xᵀ * g₂.valᵀ) := by
  rw [asaiSignedEquiv, ite_eq_right zmod_two_one_ne_zero]
  rfl

/-- Bundled signed Asai representation homomorphism
`ResGLLGroup n C →* (Matrix (Fin n) (Fin n) C ≃ₗ[C] Matrix (Fin n) (Fin n) C)`. -/
def asaiSignedRep (n : ℕ) (C : Type*) [CommRing C] (s : Bool) :
    ResGLLGroup n C →* (Matrix (Fin n) (Fin n) C ≃ₗ[C] Matrix (Fin n) (Fin n) C) where
  toFun := asaiSignedEquiv n C s
  map_one' := by
    ext X i j
    simp [one_def]
  map_mul' w₁ w₂ := by
    ext X : 1
    rcases w₁ with ⟨g₁, g₂, ε₁⟩
    rcases w₂ with ⟨h₁, h₂, ε₂⟩
    rcases zmod_two_eq_zero_or_one ε₁ with rfl | rfl
    · rcases zmod_two_eq_zero_or_one ε₂ with rfl | rfl
      · simp [Matrix.transpose_mul, Matrix.mul_assoc]
      · simp [Matrix.transpose_mul, Matrix.mul_assoc]
    · rcases zmod_two_eq_zero_or_one ε₂ with rfl | rfl
      · simp [Matrix.transpose_mul, Matrix.mul_assoc]
      · simp [zmod_two_one_add_one, Matrix.transpose_mul, Matrix.mul_assoc, smul_smul]

/-- The even twisted tensor representation $\mathrm{Asai}^+$ (`s = false`) of
${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$ on `Matrix (Fin n) (Fin n) C`. -/
def asaiPlusRep (n : ℕ) (C : Type*) [CommRing C] :
    ResGLLGroup n C →* (Matrix (Fin n) (Fin n) C ≃ₗ[C] Matrix (Fin n) (Fin n) C) :=
  asaiSignedRep n C false

/-- The odd twisted tensor representation $\mathrm{Asai}^-$ (`s = true`) of
${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$ on `Matrix (Fin n) (Fin n) C`. -/
def asaiMinusRep (n : ℕ) (C : Type*) [CommRing C] :
    ResGLLGroup n C →* (Matrix (Fin n) (Fin n) C ≃ₗ[C] Matrix (Fin n) (Fin n) C) :=
  asaiSignedRep n C true

@[simp]
theorem asaiSignedRep_false (n : ℕ) (C : Type*) [CommRing C] :
    asaiSignedRep n C false = asaiPlusRep n C := rfl

@[simp]
theorem asaiSignedRep_true (n : ℕ) (C : Type*) [CommRing C] :
    asaiSignedRep n C true = asaiMinusRep n C := rfl

@[simp]
theorem asaiPlusRep_apply_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (X : Matrix (Fin n) (Fin n) C) :
    asaiPlusRep n C ⟨g₁, g₂, 0⟩ X = g₁.val * X * g₂.valᵀ := rfl

@[simp]
theorem asaiPlusRep_apply_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (X : Matrix (Fin n) (Fin n) C) :
    asaiPlusRep n C ⟨g₁, g₂, 1⟩ X = g₁.val * Xᵀ * g₂.valᵀ := by
  change asaiSignedEquiv n C false ⟨g₁, g₂, 1⟩ X = _
  simp

@[simp]
theorem asaiMinusRep_apply_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (X : Matrix (Fin n) (Fin n) C) :
    asaiMinusRep n C ⟨g₁, g₂, 0⟩ X = g₁.val * X * g₂.valᵀ := rfl

@[simp]
theorem asaiMinusRep_apply_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (X : Matrix (Fin n) (Fin n) C) :
    asaiMinusRep n C ⟨g₁, g₂, 1⟩ X = -(g₁.val * Xᵀ * g₂.valᵀ) := by
  change asaiSignedEquiv n C true ⟨g₁, g₂, 1⟩ X = _
  simp

/-- Multiplicative homomorphism law for $\mathrm{Asai}^+$, expressed both via endomorphism
multiplication and `LinearEquiv.trans` composition (`(e₂.trans e₁) X = e₁ (e₂ X)`). -/
theorem asaiPlusRep_mul {n : ℕ} {C : Type*} [CommRing C] (w₁ w₂ : ResGLLGroup n C) :
    asaiPlusRep n C (w₁ * w₂) = asaiPlusRep n C w₁ * asaiPlusRep n C w₂ :=
  map_mul (asaiPlusRep n C) w₁ w₂

theorem asaiPlusRep_mul_eq_trans {n : ℕ} {C : Type*} [CommRing C] (w₁ w₂ : ResGLLGroup n C) :
    asaiPlusRep n C (w₁ * w₂) = (asaiPlusRep n C w₂).trans (asaiPlusRep n C w₁) := by
  ext X
  rw [asaiPlusRep_mul]
  rfl

/-- Multiplicative homomorphism law for $\mathrm{Asai}^-$, expressed both via endomorphism
multiplication and `LinearEquiv.trans` composition. -/
theorem asaiMinusRep_mul {n : ℕ} {C : Type*} [CommRing C] (w₁ w₂ : ResGLLGroup n C) :
    asaiMinusRep n C (w₁ * w₂) = asaiMinusRep n C w₁ * asaiMinusRep n C w₂ :=
  map_mul (asaiMinusRep n C) w₁ w₂

theorem asaiMinusRep_mul_eq_trans {n : ℕ} {C : Type*} [CommRing C] (w₁ w₂ : ResGLLGroup n C) :
    asaiMinusRep n C (w₁ * w₂) = (asaiMinusRep n C w₂).trans (asaiMinusRep n C w₁) := by
  ext X
  rw [asaiMinusRep_mul]
  rfl

/-- Exact Galois character-twist identity (Goldberg 1994, p. 71):
$\mathrm{Asai}^-(w) = \omega_{E/F}(w) \cdot \mathrm{Asai}^+(w)$ for every
$w \in {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$. -/
theorem asaiMinusRep_eq_quadSignChar_smul {n : ℕ} {C : Type*} [CommRing C]
    (w : ResGLLGroup n C) :
    asaiMinusRep n C w = quadSignChar n C w • asaiPlusRep n C w := by
  ext X
  rcases w with ⟨g₁, g₂, ε⟩
  rcases zmod_two_eq_zero_or_one ε with rfl | rfl
  · simp
  · simp

/-- On the index-$2$ Weil subgroup `gal = 0`, $\mathrm{Asai}^+$ and $\mathrm{Asai}^-$ coincide. -/
theorem asaiMinusRep_eq_asaiPlusRep_of_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    {w : ResGLLGroup n C} (hw : w.gal = 0) :
    asaiMinusRep n C w = asaiPlusRep n C w := by
  rcases w with ⟨g₁, g₂, ε⟩
  simp only at hw
  subst hw
  rfl

theorem asaiMinusRep_restrict_weilSubgroup (n : ℕ) (C : Type*) [CommRing C] :
    (asaiMinusRep n C).comp (weilSubgroup n C).subtype =
      (asaiPlusRep n C).comp (weilSubgroup n C).subtype := by
  ext ⟨w, hw⟩ X
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
  rw [asaiMinusRep_eq_asaiPlusRep_of_gal_zero (mem_weilSubgroup_iff w |>.mp hw)]

/-- For any inert-coset element `w = ⟨g₁, g₂, 1⟩`, `(asaiPlusRep w)^2` equals
`asaiPlusRep ⟨g₁ * g₂, g₂ * g₁, 0⟩`. -/
@[simp]
theorem asaiPlusRep_frobenius_sq {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (asaiPlusRep n C ⟨g₁, g₂, 1⟩) ^ 2 = asaiPlusRep n C ⟨g₁ * g₂, g₂ * g₁, 0⟩ := by
  rw [← map_pow, frobenius_sq]

/-- For any inert-coset element `w = ⟨g₁, g₂, 1⟩`, `(asaiMinusRep w)^2` also equals
`asaiPlusRep ⟨g₁ * g₂, g₂ * g₁, 0⟩`. -/
@[simp]
theorem asaiMinusRep_frobenius_sq {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (asaiMinusRep n C ⟨g₁, g₂, 1⟩) ^ 2 = asaiPlusRep n C ⟨g₁ * g₂, g₂ * g₁, 0⟩ := by
  rw [← map_pow, frobenius_sq]
  rfl

theorem asaiPlusRep_sq_eq_asaiMinusRep_sq_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (asaiPlusRep n C ⟨g₁, g₂, 1⟩) ^ 2 = (asaiMinusRep n C ⟨g₁, g₂, 1⟩) ^ 2 := by
  rw [asaiPlusRep_frobenius_sq, asaiMinusRep_frobenius_sq]

theorem asaiPlusRep_frobenius_sq_apply {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (X : Matrix (Fin n) (Fin n) C) :
    ((asaiPlusRep n C ⟨g₁, g₂, 1⟩) ^ 2) X = (g₁ * g₂).val * X * (g₂ * g₁).valᵀ := by
  rw [asaiPlusRep_frobenius_sq, asaiPlusRep_apply_gal_zero]

theorem asaiMinusRep_frobenius_sq_apply {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (X : Matrix (Fin n) (Fin n) C) :
    ((asaiMinusRep n C ⟨g₁, g₂, 1⟩) ^ 2) X = (g₁ * g₂).val * X * (g₂ * g₁).valᵀ := by
  rw [asaiMinusRep_frobenius_sq, asaiPlusRep_apply_gal_zero]

/-- $C$-linear map sending an $n \times n$ matrix $X$ to the coordinate tensor
$\sum_{i,j} X_{i,j} (e_i \otimes e_j) \in C^n \otimes_C C^n$. -/
def matToTensorLinearMap (n : ℕ) (C : Type*) [CommRing C] :
    Matrix (Fin n) (Fin n) C →ₗ[C] ((Fin n → C) ⊗[C] (Fin n → C)) where
  toFun X := ∑ i : Fin n, ∑ j : Fin n, X i j • (Pi.single i (1 : C) ⊗ₜ[C] Pi.single j (1 : C))
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

@[simp]
theorem matToTensorLinearMap_apply {n : ℕ} {C : Type*} [CommRing C]
    (X : Matrix (Fin n) (Fin n) C) :
    matToTensorLinearMap n C X =
      ∑ i : Fin n, ∑ j : Fin n, X i j • (Pi.single i (1 : C) ⊗ₜ[C] Pi.single j (1 : C)) := rfl

/-- Canonical $C$-linear isomorphism $(C^n) \otimes_C (C^n) \simeq_C \mathrm{Matrix}_n(C)$ sending
$u \otimes v$ to the outer-product matrix `vecMulVec u v` ($u_i v_j$). -/
def vecTensorEquivMat (n : ℕ) (C : Type*) [CommRing C] :
    ((Fin n → C) ⊗[C] (Fin n → C)) ≃ₗ[C] Matrix (Fin n) (Fin n) C :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (vecMulVecBilin C C))
    (matToTensorLinearMap n C)
    (by
      ext X a b
      simp only [LinearMap.comp_apply, LinearMap.id_apply, matToTensorLinearMap_apply, map_sum,
        map_smul, TensorProduct.lift.tmul, vecMulVecBilin_apply_apply, Matrix.sum_apply,
        Matrix.smul_apply, vecMulVec_apply, Pi.single_apply, smul_eq_mul]
      simp)
    (TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        vecMulVecBilin_apply_apply, matToTensorLinearMap_apply, vecMulVec_apply]
      have hu : (∑ i : Fin n, u i • Pi.single i (1 : C)) = u := by
        ext k
        simp [Pi.single_apply]
      have hv : (∑ j : Fin n, v j • Pi.single j (1 : C)) = v := by
        ext k
        simp [Pi.single_apply]
      calc
        (∑ i : Fin n, ∑ j : Fin n,
            (u i * v j) • (Pi.single i (1 : C) ⊗ₜ[C] Pi.single j (1 : C)))
            = ∑ i : Fin n, ∑ j : Fin n,
                (u i • Pi.single i (1 : C)) ⊗ₜ[C] (v j • Pi.single j (1 : C)) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← TensorProduct.smul_tmul_smul]
        _ = (∑ i : Fin n, u i • Pi.single i (1 : C)) ⊗ₜ[C]
              (∑ j : Fin n, v j • Pi.single j (1 : C)) := by
              rw [TensorProduct.sum_tmul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [TensorProduct.tmul_sum]
        _ = u ⊗ₜ[C] v := by rw [hu, hv])

@[simp]
theorem vecTensorEquivMat_tmul {n : ℕ} {C : Type*} [CommRing C] (u v : Fin n → C) :
    vecTensorEquivMat n C (u ⊗ₜ[C] v) = Matrix.vecMulVec u v := rfl

/-- Under `vecTensorEquivMat`, the identity-coset element `⟨g₁, g₂, 0⟩` acts on pure tensors by
$(g_1, g_2, 0) \cdot (u \otimes v) = (g_1 u) \otimes (g_2 v)$. -/
theorem asaiPlusRep_tmul_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (u v : Fin n → C) :
    asaiPlusRep n C ⟨g₁, g₂, 0⟩ (vecTensorEquivMat n C (u ⊗ₜ[C] v)) =
      vecTensorEquivMat n C ((g₁.val *ᵥ u) ⊗ₜ[C] (g₂.val *ᵥ v)) := by
  rw [asaiPlusRep_apply_gal_zero, vecTensorEquivMat_tmul, vecTensorEquivMat_tmul]
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  calc
    (∑ l : Fin n, (∑ k : Fin n, g₁.val i k * (u k * v l)) * g₂.val j l)
        = ∑ l : Fin n, (∑ k : Fin n, g₁.val i k * u k) * (g₂.val j l * v l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = (∑ k : Fin n, g₁.val i k * u k) * (∑ l : Fin n, g₂.val j l * v l) := by
          rw [← Finset.mul_sum]

/-- Under `vecTensorEquivMat`, `⟨g₁, g₂, 1⟩` acts in $\mathrm{Asai}^+$ on pure tensors by
$(g_1, g_2, 1) \cdot (u \otimes v) = (g_1 v) \otimes (g_2 u)$, swapping the two tensor factors. -/
theorem asaiPlusRep_tmul_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (u v : Fin n → C) :
    asaiPlusRep n C ⟨g₁, g₂, 1⟩ (vecTensorEquivMat n C (u ⊗ₜ[C] v)) =
      vecTensorEquivMat n C ((g₁.val *ᵥ v) ⊗ₜ[C] (g₂.val *ᵥ u)) := by
  have htr : (vecTensorEquivMat n C (u ⊗ₜ[C] v))ᵀ = vecTensorEquivMat n C (v ⊗ₜ[C] u) := by
    rw [vecTensorEquivMat_tmul, vecTensorEquivMat_tmul]
    ext i j
    simp [vecMulVec_apply, mul_comm]
  rw [asaiPlusRep_apply_gal_one, htr, ← asaiPlusRep_apply_gal_zero]
  exact asaiPlusRep_tmul_gal_zero g₁ g₂ v u

/-- Under `vecTensorEquivMat`, $\mathrm{Asai}^-$ acts on pure tensors at `⟨g₁, g₂, 1⟩` by
$-(g_1 v) \otimes (g_2 u)$. -/
theorem asaiMinusRep_tmul_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (u v : Fin n → C) :
    asaiMinusRep n C ⟨g₁, g₂, 1⟩ (vecTensorEquivMat n C (u ⊗ₜ[C] v)) =
      -vecTensorEquivMat n C ((g₁.val *ᵥ v) ⊗ₜ[C] (g₂.val *ᵥ u)) := by
  rw [asaiMinusRep_apply_gal_one, ← asaiPlusRep_apply_gal_one, asaiPlusRep_tmul_gal_one]

/-- Submodule of symmetric $n \times n$ matrices $\{X \mid X^T = X\}$ realizing
$\mathrm{Sym}^2(C^n)$ under `baseChangeLHom`. -/
def symmMatSubmodule (n : ℕ) (C : Type*) [CommRing C] :
    Submodule C (Matrix (Fin n) (Fin n) C) where
  carrier := {X | Xᵀ = X}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ = X + Y
    have hXt : Xᵀ = X := hX
    have hYt : Yᵀ = Y := hY
    rw [Matrix.transpose_add, hXt, hYt]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c {X} hX := by
    change (c • X)ᵀ = c • X
    have hXt : Xᵀ = X := hX
    rw [Matrix.transpose_smul, hXt]

/-- Submodule of skew-symmetric $n \times n$ matrices $\{X \mid X^T = -X\}$ realizing
$\bigwedge^2(C^n)$ under `baseChangeLHom`. -/
def skewSymmMatSubmodule (n : ℕ) (C : Type*) [CommRing C] :
    Submodule C (Matrix (Fin n) (Fin n) C) where
  carrier := {X | Xᵀ = -X}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ = -(X + Y)
    have hXt : Xᵀ = -X := hX
    have hYt : Yᵀ = -Y := hY
    rw [Matrix.transpose_add, hXt, hYt]
    abel
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change (c • X)ᵀ = -(c • X)
    have hXt : Xᵀ = -X := hX
    rw [Matrix.transpose_smul, hXt, smul_neg]

/-- Goldberg's base-change invariance (Goldberg 1994, Theorem 2.2): both `symmMatSubmodule` and
`skewSymmMatSubmodule` are preserved by `asaiSignedRep` along `baseChangeLHom`. -/
theorem symmMatSubmodule_invariant_baseChange {n : ℕ} {C : Type*} [CommRing C] (s : Bool)
    (p : Matrix.GeneralLinearGroup (Fin n) C × Multiplicative (ZMod 2))
    {X : Matrix (Fin n) (Fin n) C} (hX : X ∈ symmMatSubmodule n C) :
    asaiSignedRep n C s (baseChangeLHom n C p) X ∈ symmMatSubmodule n C := by
  rcases p with ⟨g, ε⟩
  change (asaiSignedRep n C s (baseChangeLHom n C (g, ε)) X)ᵀ = _
  have hXt : Xᵀ = X := hX
  rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd ε) with h0 | h1
  · simp [baseChangeLHom_apply, h0, asaiSignedRep, Matrix.transpose_mul, Matrix.mul_assoc, hXt]
  · simp [baseChangeLHom_apply, h1, asaiSignedRep, Matrix.transpose_mul, Matrix.mul_assoc, hXt]

theorem skewSymmMatSubmodule_invariant_baseChange {n : ℕ} {C : Type*} [CommRing C] (s : Bool)
    (p : Matrix.GeneralLinearGroup (Fin n) C × Multiplicative (ZMod 2))
    {X : Matrix (Fin n) (Fin n) C} (hX : X ∈ skewSymmMatSubmodule n C) :
    asaiSignedRep n C s (baseChangeLHom n C p) X ∈ skewSymmMatSubmodule n C := by
  rcases p with ⟨g, ε⟩
  change (asaiSignedRep n C s (baseChangeLHom n C (g, ε)) X)ᵀ = -_
  have hXt : Xᵀ = -X := hX
  rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd ε) with h0 | h1
  · simp [baseChangeLHom_apply, h0, asaiSignedRep, Matrix.transpose_mul, Matrix.mul_assoc, hXt]
  · simp [baseChangeLHom_apply, h1, asaiSignedRep, Matrix.transpose_mul, Matrix.mul_assoc, hXt]

/-- Whenever $2 \in C^\times$ (`[Invertible (2 : C)]`), `Matrix (Fin n) (Fin n) C` decomposes as
the internal direct sum `symmMatSubmodule n C ⊕ skewSymmMatSubmodule n C`, realizing the
base-change decomposition $\mathrm{Asai}^\pm \circ {}^L\mathrm{BC} \cong \mathrm{Sym}^2 \oplus
\bigwedge^2$ up to $\omega_{E/F}$. -/
theorem isCompl_symm_skewSymm (n : ℕ) (C : Type*) [CommRing C] [Invertible (2 : C)] :
    IsCompl (symmMatSubmodule n C) (skewSymmMatSubmodule n C) := by
  refine IsCompl.of_eq ?_ ?_
  · ext X
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hS, hA⟩ ↦ ?_, ?_⟩
    · have h2X : (2 : C) • X = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp (hS.symm.trans hA)
      calc
        X = (⅟(2 : C) * 2) • X := by rw [invOf_mul_self, one_smul]
        _ = ⅟(2 : C) • (2 : C) • X := mul_smul _ _ _
        _ = 0 := by rw [h2X, smul_zero]
    · rintro rfl
      exact ⟨Matrix.transpose_zero, by simp⟩
  · ext X
    simp only [Submodule.mem_top, iff_true]
    have hsymm : ⅟(2 : C) • (X + Xᵀ) ∈ symmMatSubmodule n C := by
      change (⅟(2 : C) • (X + Xᵀ))ᵀ = ⅟(2 : C) • (X + Xᵀ)
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    have hskew : ⅟(2 : C) • (X - Xᵀ) ∈ skewSymmMatSubmodule n C := by
      change (⅟(2 : C) • (X - Xᵀ))ᵀ = -(⅟(2 : C) • (X - Xᵀ))
      rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
        neg_sub]
    have hsum : ⅟(2 : C) • (X + Xᵀ) + ⅟(2 : C) • (X - Xᵀ) = X := by
      rw [← smul_add]
      have h2 : (X + Xᵀ) + (X - Xᵀ) = (2 : C) • X := by
        rw [two_smul]
        abel
      rw [h2, smul_smul, invOf_mul_self, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hsymm hskew

/-- Canonical symmetric trace bilinear pairing $\langle X, Y \rangle = \mathrm{tr}(X^T Y) =
\sum_{i,j} X_{i,j} Y_{i,j}$ on `Matrix (Fin n) (Fin n) C`. -/
def frobPairing {n : ℕ} {C : Type*} [CommRing C] (X Y : Matrix (Fin n) (Fin n) C) : C :=
  Matrix.trace (Xᵀ * Y)

/-- Exact contragredient duality of $\mathrm{Asai}^+$ and $\mathrm{Asai}^-$ (Goldberg 1994, §2):
$\langle \mathrm{Asai}^\pm(\vartheta(w)) X, \mathrm{Asai}^\pm(w) Y \rangle = \langle X, Y \rangle$
for all $w \in {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$. -/
theorem frobPairing_asaiSignedRep_contragredient {n : ℕ} {C : Type*} [CommRing C]
    (s : Bool) (w : ResGLLGroup n C) (X Y : Matrix (Fin n) (Fin n) C) :
    frobPairing (asaiSignedRep n C s (contragredientLGroupEquiv n C w) X)
      (asaiSignedRep n C s w Y) = frobPairing X Y := by
  rcases w with ⟨g₁, g₂, ε⟩
  have hcancel : g₂.valᵀ * (g₂⁻¹).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  rcases zmod_two_eq_zero_or_one ε with rfl | rfl
  · simp only [contragredientLGroupEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, asaiSignedRep,
      MonoidHom.coe_mk, OneHom.coe_mk, asaiSignedEquiv_gal_zero, val_contragredientGL,
      frobPairing]
    have hprod : ((g₁⁻¹).valᵀ * X * (g₂⁻¹).valᵀᵀ)ᵀ * (g₁.val * Y * g₂.valᵀ) =
        (g₂⁻¹).valᵀ * (Xᵀ * Y) * g₂.valᵀ := by
      rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      calc
        ((g₂⁻¹).valᵀ * (Xᵀ * (g₁⁻¹).val)) * (g₁.val * Y * g₂.valᵀ)
            = (g₂⁻¹).valᵀ * (Xᵀ * ((g₁⁻¹).val * g₁.val) * Y) * g₂.valᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (g₂⁻¹).valᵀ * (Xᵀ * Y) * g₂.valᵀ := by rw [Units.inv_mul, Matrix.mul_one]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]
  · simp only [contragredientLGroupEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, asaiSignedRep,
      MonoidHom.coe_mk, OneHom.coe_mk, asaiSignedEquiv_gal_one, val_contragredientGL,
      frobPairing]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      val_asaiSignUnit_mul_self, one_smul]
    have hprod : ((g₁⁻¹).valᵀ * Xᵀ * (g₂⁻¹).valᵀᵀ)ᵀ * (g₁.val * Yᵀ * g₂.valᵀ) =
        (g₂⁻¹).valᵀ * (X * Yᵀ) * g₂.valᵀ := by
      rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose]
      calc
        ((g₂⁻¹).valᵀ * (X * (g₁⁻¹).val)) * (g₁.val * Yᵀ * g₂.valᵀ)
            = (g₂⁻¹).valᵀ * (X * ((g₁⁻¹).val * g₁.val) * Yᵀ) * g₂.valᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (g₂⁻¹).valᵀ * (X * Yᵀ) * g₂.valᵀ := by rw [Units.inv_mul, Matrix.mul_one]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact Matrix.trace_mul_comm Y Xᵀ

/-! ### 3. Explicit Matrix Representation in Basis `Fin n × Fin n`, Kronecker Form, and Traces -/

/-- Flattening $C$-linear equivalence `Matrix (Fin n) (Fin n) C ≃ₗ[C] (Fin n × Fin n → C)` sending
$X$ to $(i, j) \mapsto X_{i,j}$ and `Pi.single (i, j) 1` back to `Matrix.single i j 1`. -/
def matToVecEquiv (n : ℕ) (C : Type*) [CommRing C] :
    Matrix (Fin n) (Fin n) C ≃ₗ[C] (Fin n × Fin n → C) where
  toFun X p := X p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem matToVecEquiv_apply {n : ℕ} {C : Type*} [CommRing C]
    (X : Matrix (Fin n) (Fin n) C) (p : Fin n × Fin n) :
    matToVecEquiv n C X p = X p.1 p.2 := rfl

@[simp]
theorem matToVecEquiv_symm_single {n : ℕ} {C : Type*} [CommRing C]
    (q : Fin n × Fin n) (c : C) :
    (matToVecEquiv n C).symm (Pi.single q c) = Matrix.single q.1 q.2 c := by
  ext i j
  change (Pi.single q c : Fin n × Fin n → C) (i, j) = Matrix.single q.1 q.2 c i j
  rw [Pi.single_apply, Matrix.single_apply]
  rcases q with ⟨k, l⟩
  simp [Prod.ext_iff, eq_comm]

/-- $C$-algebra isomorphism between endomorphisms of `Matrix (Fin n) (Fin n) C` and
`Matrix (Fin n × Fin n) (Fin n × Fin n) C` induced by `matToVecEquiv` and `toMatrixAlgEquiv'`. -/
def matEndAlgEquiv (n : ℕ) (C : Type*) [CommRing C] :
    Module.End C (Matrix (Fin n) (Fin n) C) ≃ₐ[C]
      Matrix (Fin n × Fin n) (Fin n × Fin n) C :=
  (AlgEquiv.ofLinearEquiv
    (LinearEquiv.conj (matToVecEquiv n C))
    (by
      ext v p
      rfl)
    (fun _ _ ↦ by
      ext v p
      rfl)).trans LinearMap.toMatrixAlgEquiv'

@[simp]
theorem matEndAlgEquiv_apply {n : ℕ} {C : Type*} [CommRing C]
    (f : Module.End C (Matrix (Fin n) (Fin n) C)) (p q : Fin n × Fin n) :
    matEndAlgEquiv n C f p q = f (Matrix.single q.1 q.2 (1 : C)) p.1 p.2 := by
  simp [matEndAlgEquiv, LinearEquiv.conj_apply]

/-- Explicit $n^2 \times n^2$ matrix of the signed Asai operator `asaiSignedRep n C s w` in the
standard matrix basis indexed by `Fin n × Fin n`. -/
def asaiSignedMat {n : ℕ} {C : Type*} [CommRing C] (s : Bool) (w : ResGLLGroup n C) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) C :=
  matEndAlgEquiv n C (asaiSignedRep n C s w).toLinearMap

/-- Explicit $n^2 \times n^2$ matrix of $\mathrm{Asai}^+(w)$ on `Fin n × Fin n`. -/
def asaiPlusMat {n : ℕ} {C : Type*} [CommRing C] (w : ResGLLGroup n C) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) C :=
  asaiSignedMat false w

/-- Explicit $n^2 \times n^2$ matrix of $\mathrm{Asai}^-(w)$ on `Fin n × Fin n`. -/
def asaiMinusMat {n : ℕ} {C : Type*} [CommRing C] (w : ResGLLGroup n C) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) C :=
  asaiSignedMat true w

theorem matEndAlgEquiv_asaiPlusRep {n : ℕ} {C : Type*} [CommRing C] (w : ResGLLGroup n C) :
    matEndAlgEquiv n C (asaiPlusRep n C w).toLinearMap = asaiPlusMat w := rfl

theorem matEndAlgEquiv_asaiMinusRep {n : ℕ} {C : Type*} [CommRing C] (w : ResGLLGroup n C) :
    matEndAlgEquiv n C (asaiMinusRep n C w).toLinearMap = asaiMinusMat w := rfl

private theorem toLinearMap_linearEquiv_mul {M C : Type*} [CommRing C] [AddCommGroup M] [Module C M]
    (e₁ e₂ : M ≃ₗ[C] M) :
    (e₁ * e₂).toLinearMap = e₁.toLinearMap * e₂.toLinearMap := rfl

@[simp]
theorem asaiSignedMat_one {n : ℕ} {C : Type*} [CommRing C] (s : Bool) :
    asaiSignedMat s (1 : ResGLLGroup n C) = 1 := by
  rw [asaiSignedMat, map_one]
  exact map_one (matEndAlgEquiv n C)

@[simp]
theorem asaiSignedMat_mul {n : ℕ} {C : Type*} [CommRing C] (s : Bool)
    (w₁ w₂ : ResGLLGroup n C) :
    asaiSignedMat s (w₁ * w₂) = asaiSignedMat s w₁ * asaiSignedMat s w₂ := by
  rw [asaiSignedMat, map_mul, toLinearMap_linearEquiv_mul, map_mul]
  rfl

@[simp]
theorem asaiPlusMat_one {n : ℕ} {C : Type*} [CommRing C] :
    asaiPlusMat (1 : ResGLLGroup n C) = 1 :=
  asaiSignedMat_one false

@[simp]
theorem asaiPlusMat_mul {n : ℕ} {C : Type*} [CommRing C] (w₁ w₂ : ResGLLGroup n C) :
    asaiPlusMat (w₁ * w₂) = asaiPlusMat w₁ * asaiPlusMat w₂ :=
  asaiSignedMat_mul false w₁ w₂

@[simp]
theorem asaiMinusMat_one {n : ℕ} {C : Type*} [CommRing C] :
    asaiMinusMat (1 : ResGLLGroup n C) = 1 :=
  asaiSignedMat_one true

@[simp]
theorem asaiMinusMat_mul {n : ℕ} {C : Type*} [CommRing C] (w₁ w₂ : ResGLLGroup n C) :
    asaiMinusMat (w₁ * w₂) = asaiMinusMat w₁ * asaiMinusMat w₂ :=
  asaiSignedMat_mul true w₁ w₂

/-- Bundled $\mathrm{GL}_{n^2}(C)$-valued Asai matrix representation homomorphism. -/
def asaiSignedGLHom (n : ℕ) (C : Type*) [CommRing C] (s : Bool) :
    ResGLLGroup n C →* Matrix.GeneralLinearGroup (Fin n × Fin n) C where
  toFun w :=
    { val := asaiSignedMat s w
      inv := asaiSignedMat s w⁻¹
      val_inv := by rw [← asaiSignedMat_mul, mul_inv_cancel, asaiSignedMat_one]
      inv_val := by rw [← asaiSignedMat_mul, inv_mul_cancel, asaiSignedMat_one] }
  map_one' := by
    ext p q
    simp
  map_mul' w₁ w₂ := by
    ext p q
    simp

theorem asaiMinusMat_eq_quadSignChar_smul {n : ℕ} {C : Type*} [CommRing C]
    (w : ResGLLGroup n C) :
    asaiMinusMat w = (quadSignChar n C w : C) • asaiPlusMat w := by
  change matEndAlgEquiv n C (asaiMinusRep n C w).toLinearMap = _
  rw [asaiMinusRep_eq_quadSignChar_smul]
  have hsmul : (quadSignChar n C w • asaiPlusRep n C w).toLinearMap =
      (quadSignChar n C w : C) • (asaiPlusRep n C w).toLinearMap := by
    ext X i j
    rfl
  rw [hsmul, map_smul]
  rfl

@[simp]
theorem asaiMinusMat_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    asaiMinusMat (⟨g₁, g₂, 0⟩ : ResGLLGroup n C) =
      asaiPlusMat (⟨g₁, g₂, 0⟩ : ResGLLGroup n C) := by
  rw [asaiMinusMat_eq_quadSignChar_smul, quadSignChar_gal_zero, Units.val_one, one_smul]

@[simp]
theorem asaiMinusMat_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    asaiMinusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C) =
      -asaiPlusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C) := by
  rw [asaiMinusMat_eq_quadSignChar_smul, quadSignChar_gal_one, Units.val_neg, Units.val_one,
    neg_one_smul]

private theorem single_mul_transpose_entry {n : ℕ} {C : Type*} [CommRing C]
    (A B : Matrix (Fin n) (Fin n) C) (i j k l : Fin n) :
    (A * Matrix.single k l (1 : C) * Bᵀ) i j = A i k * B j l := by
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.transpose_apply]
  have hinner : ∀ m : Fin n,
      (∑ r : Fin n, A i r * (if k = r ∧ l = m then (1 : C) else 0)) =
        if l = m then A i k else 0 := by
    intro m
    by_cases hlm : l = m
    · subst hlm
      simp
    · simp [hlm]
  simp_rw [hinner]
  simp

/-- On the identity Galois component `gal = 0`, `asaiPlusMat ⟨A, B, 0⟩` is the exact Kronecker
tensor product `Matrix.kroneckerMap (· * ·) A.val B.val`. -/
@[simp]
theorem asaiPlusMat_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    (A B : Matrix.GeneralLinearGroup (Fin n) C) :
    asaiPlusMat (⟨A, B, 0⟩ : ResGLLGroup n C) = Matrix.kroneckerMap (· * ·) A.val B.val := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [asaiPlusMat, asaiSignedMat, matEndAlgEquiv_apply]
  change (asaiPlusRep n C ⟨A, B, 0⟩ (Matrix.single k l (1 : C))) i j = _
  rw [asaiPlusRep_apply_gal_zero, single_mul_transpose_entry, Matrix.kroneckerMap_apply]

/-- On `gal = 0`, `asaiMinusMat ⟨A, B, 0⟩` is likewise `Matrix.kroneckerMap (· * ·) A.val B.val`. -/
theorem asaiMinusMat_eq_kronecker_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    (A B : Matrix.GeneralLinearGroup (Fin n) C) :
    asaiMinusMat (⟨A, B, 0⟩ : ResGLLGroup n C) = Matrix.kroneckerMap (· * ·) A.val B.val := by
  rw [asaiMinusMat_gal_zero, asaiPlusMat_gal_zero]

/-- Explicit matrix entries of `asaiPlusMat ⟨g₁, g₂, 1⟩` on `Fin n × Fin n`:
since $E_{k,l}^T = E_{l,k}$, the $((i, j), (k, l))$ entry is $(g_1)_{i,l} (g_2)_{j,k}$. -/
@[simp]
theorem asaiPlusMat_gal_one_apply {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (p q : Fin n × Fin n) :
    asaiPlusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C) p q = g₁.val p.1 q.2 * g₂.val p.2 q.1 := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  rw [asaiPlusMat, asaiSignedMat, matEndAlgEquiv_apply]
  change (asaiPlusRep n C ⟨g₁, g₂, 1⟩ (Matrix.single k l (1 : C))) i j = _
  rw [asaiPlusRep_apply_gal_one, Matrix.transpose_single, single_mul_transpose_entry]

/-- Explicit matrix entries of `asaiMinusMat ⟨g₁, g₂, 1⟩` on `Fin n × Fin n`:
the $((i, j), (k, l))$ entry is $-(g_1)_{i,l} (g_2)_{j,k}$. -/
@[simp]
theorem asaiMinusMat_gal_one_apply {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) (p q : Fin n × Fin n) :
    asaiMinusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C) p q = -(g₁.val p.1 q.2 * g₂.val p.2 q.1) := by
  rw [asaiMinusMat_gal_one, Matrix.neg_apply, asaiPlusMat_gal_one_apply]

/-- Split-coset trace identity: $\mathrm{tr}(\mathrm{Asai}^+(g_1, g_2, 0)) =
\mathrm{tr}(g_1)\,\mathrm{tr}(g_2)$. -/
theorem trace_asaiPlusMat_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.trace (asaiPlusMat (⟨g₁, g₂, 0⟩ : ResGLLGroup n C)) =
      Matrix.trace g₁.val * Matrix.trace g₂.val := by
  rw [asaiPlusMat_gal_zero]
  exact Matrix.trace_kronecker g₁.val g₂.val

theorem trace_asaiMinusMat_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.trace (asaiMinusMat (⟨g₁, g₂, 0⟩ : ResGLLGroup n C)) =
      Matrix.trace g₁.val * Matrix.trace g₂.val := by
  rw [asaiMinusMat_gal_zero, trace_asaiPlusMat_gal_zero]

/-- Twisted (inert-coset) trace gem for $\mathrm{Asai}^+$:
$\mathrm{tr}(\mathrm{Asai}^+(g_1, g_2, 1)) = \mathrm{tr}(g_1 g_2)$. -/
@[simp]
theorem trace_asaiPlusMat_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.trace (asaiPlusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C)) =
      Matrix.trace (g₁.val * g₂.val) := by
  simp only [Matrix.trace, Matrix.diag_apply, asaiPlusMat_gal_one_apply]
  rw [Fintype.sum_prod_type]
  rfl

/-- Twisted (inert-coset) trace gem for $\mathrm{Asai}^-$:
$\mathrm{tr}(\mathrm{Asai}^-(g_1, g_2, 1)) = -\mathrm{tr}(g_1 g_2)$. -/
theorem trace_asaiMinusMat_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.trace (asaiMinusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C)) =
      -Matrix.trace (g₁.val * g₂.val) := by
  rw [asaiMinusMat_gal_one, Matrix.trace_neg, trace_asaiPlusMat_gal_one]

/-- Concrete $n = 2$ non-vacuity witness over $\mathbb{Z}$ contrasting the split-coset trace
$\mathrm{tr}(I_2)^2 = 4$ with the inert-coset traces $\pm \mathrm{tr}(I_2) = \pm 2$. -/
theorem eval_n2_split_vs_inert_trace_int :
    Matrix.trace (asaiPlusMat (⟨1, 1, 0⟩ : ResGLLGroup 2 ℤ)) = 4 ∧
      Matrix.trace (asaiPlusMat (⟨1, 1, 1⟩ : ResGLLGroup 2 ℤ)) = 2 ∧
      Matrix.trace (asaiMinusMat (⟨1, 1, 1⟩ : ResGLLGroup 2 ℤ)) = -2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · simp

end AsaiTensorFactorization.TwistedTensorRep

end
