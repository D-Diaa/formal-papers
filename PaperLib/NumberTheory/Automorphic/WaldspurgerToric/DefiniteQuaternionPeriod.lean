module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definite Quaternion Class Sets, Brandt Operators, and Gross–Waldspurger Toric Periods

Algebraic theory of automorphic forms, self-adjoint Brandt–Hecke operators, CM Picard torus
orbits, and Gross–Waldspurger toric period norm-square identities on finite double-coset class
sets $X = B^\times \backslash \widehat{B}^\times / \widehat{R}^\times$ of definite quaternion
algebras (Waldspurger 1985, *Compos. Math.* 54, §II, Gross 1987, *CMS Conf. Proc.* 7, pp. 115–187,
and Yuan–Zhang–Zhang 2013, *Ann. of Math. Studies* 184, §1.4–1.6):

* **Class sets and Eichler mass**: `Automorphic.QuaternionPeriod.DefiniteClassSet`,
  `Automorphic.QuaternionPeriod.uniformClassSet`, `Automorphic.QuaternionPeriod.eichlerMass`, and
  `Automorphic.QuaternionPeriod.eichlerMass_pos`.
* **Weighted Petersson pairing and cuspidal subspace**:
  `Automorphic.QuaternionPeriod.quatPetersson`, positive-definiteness
  `Automorphic.QuaternionPeriod.quatPetersson_self_re_eq_zero_iff`,
  `Automorphic.QuaternionPeriod.CuspSpace`, and
  `Automorphic.QuaternionPeriod.eisenstein_cusp_decomp`.
* **Brandt–Hecke matrices and eigenform orthogonality**:
  `Automorphic.QuaternionPeriod.BrandtOperator`, Petersson self-adjointness
  `Automorphic.QuaternionPeriod.BrandtOperator.quatPetersson_apply_self_adj`, invariance of
  `CuspSpace`, real eigenvalues, automatic cuspidality for $\mu \ne \mathrm{deg}$, and
  `Automorphic.QuaternionPeriod.BrandtOperator.eigenform_orthogonal_of_ne`.
* **CM Picard orbits, Gross reproducing kernel, and Waldspurger spectral identities**:
  `Automorphic.QuaternionPeriod.globalToricPeriod`, `Automorphic.QuaternionPeriod.grossKernel`,
  `Automorphic.QuaternionPeriod.quatPetersson_grossKernel_left`,
  `Automorphic.QuaternionPeriod.norm_sq_globalToricPeriod_complex`,
  `Automorphic.QuaternionPeriod.grossKernel_parseval_re`,
  `Automorphic.QuaternionPeriod.waldspurgerQuotient`, and translation invariance
  `Automorphic.QuaternionPeriod.norm_sq_globalToricPeriod_translate`.
* **Prime-level $p = 11$ supersingular realization and vanishing obstructions**:
  `Automorphic.QuaternionPeriod.level11ClassSet`, `Automorphic.QuaternionPeriod.level11Brandt2`,
  `Automorphic.QuaternionPeriod.level11CuspForm`, exact ratios $9/5$ ($D = -3$) and $4/5$
  ($D = -4$), and vanishing obstructions from stabilizer characters, Fricke sign $-1$, and
  mass-proportional CM orbits.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Automorphic.QuaternionPeriod

/-! ### Definite quaternion class sets and Eichler mass -/

/-- A finite definite quaternion double-coset class set
$X = B^\times \backslash \widehat{B}^\times / \widehat{R}^\times$, equipped with positive reduced
stabilizer orders $w_x = |\Gamma_x| \ge 1$ where
$\Gamma_x = (B^\times \cap x \widehat{R}^\times x^{-1}) / \mathcal{O}_F^\times$. -/
structure DefiniteClassSet (X : Type*) [Fintype X] where
  /-- Positive reduced unit-group order $w_x = |\Gamma_x|$ at the ideal class $x \in X$. -/
  stabWeight : X → ℕ
  /-- Every class stabilizer order $w_x$ is strictly positive. -/
  stabWeight_pos : ∀ x : X, 0 < stabWeight x

private lemma stabWeight_ne_zero {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (x : X) : D.stabWeight x ≠ 0 :=
  (D.stabWeight_pos x).ne'

private lemma stabWeight_rat_pos {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (x : X) : (0 : ℚ) < (D.stabWeight x : ℚ) :=
  Nat.cast_pos.mpr (D.stabWeight_pos x)

private lemma stabWeight_real_pos {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (x : X) : (0 : ℝ) < (D.stabWeight x : ℝ) :=
  Nat.cast_pos.mpr (D.stabWeight_pos x)

private lemma stabWeight_complex_ne_zero {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (x : X) : (D.stabWeight x : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (stabWeight_ne_zero D x)

/-- Constant-weight definite class set on a finite type `X` with stabilizer order `w > 0`. -/
def uniformClassSet (X : Type*) [Fintype X] (w : ℕ) (hw : 0 < w) : DefiniteClassSet X where
  stabWeight := fun _ ↦ w
  stabWeight_pos := fun _ ↦ hw

/-- Stabilizer weight of `uniformClassSet` at any class `x`. -/
@[simp] lemma uniformClassSet_stabWeight {X : Type*} [Fintype X] (w : ℕ) (hw : 0 < w) (x : X) :
    (uniformClassSet X w hw).stabWeight x = w := rfl

/-- The Eichler mass $\mathrm{Mass}(X, R) = \sum_{x \in X} w_x^{-1} \in \mathbb{Q}$ of a definite
quaternion class set. -/
def eichlerMass {X : Type*} [Fintype X] (D : DefiniteClassSet X) : ℚ :=
  ∑ x : X, (D.stabWeight x : ℚ)⁻¹

private lemma eichlerMass_def {X : Type*} [Fintype X] (D : DefiniteClassSet X) :
    eichlerMass D = ∑ x : X, (D.stabWeight x : ℚ)⁻¹ := rfl

/-- The Eichler mass of any `DefiniteClassSet` is nonnegative. -/
theorem eichlerMass_nonneg {X : Type*} [Fintype X] (D : DefiniteClassSet X) :
    0 ≤ eichlerMass D :=
  Finset.sum_nonneg fun x _ ↦ inv_nonneg.mpr (stabWeight_rat_pos D x).le

/-- On any nonempty definite quaternion class set, the Eichler mass is strictly positive. -/
theorem eichlerMass_pos {X : Type*} [Fintype X] [Nonempty X] (D : DefiniteClassSet X) :
    0 < eichlerMass D :=
  Finset.sum_pos (fun x _ ↦ inv_pos.mpr (stabWeight_rat_pos D x)) Finset.univ_nonempty

/-- Eichler mass of `uniformClassSet X w hw` equals $|X| / w$. -/
theorem eichlerMass_uniform (X : Type*) [Fintype X] (w : ℕ) (hw : 0 < w) :
    eichlerMass (uniformClassSet X w hw) = (Fintype.card X : ℚ) / (w : ℚ) := by
  rw [eichlerMass_def]
  simp [div_eq_mul_inv]

private lemma coe_eichlerMass_complex {X : Type*} [Fintype X] (D : DefiniteClassSet X) :
    (eichlerMass D : ℂ) = ∑ x : X, ((D.stabWeight x : ℂ)⁻¹) := by
  rw [eichlerMass_def]
  push_cast
  rfl

/-! ### Weighted Petersson Hermitian pairing and cuspidal subspace -/

/-- Gross's weighted Petersson Hermitian inner product on $M(X, \mathbb{C}) = (X \to \mathbb{C})$,
conjugate-linear in the first slot and $\mathbb{C}$-linear in the second slot:
$\langle \varphi_1, \varphi_2 \rangle = \sum_{x \in X} w_x^{-1} \overline{\varphi_1(x)}
\varphi_2(x)$. -/
def quatPetersson {X : Type*} [Fintype X] (D : DefiniteClassSet X) (φ₁ φ₂ : X → ℂ) : ℂ :=
  ∑ x : X, ((D.stabWeight x : ℂ)⁻¹) * star (φ₁ x) * φ₂ x

private lemma quatPetersson_def {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ₁ φ₂ : X → ℂ) :
    quatPetersson D φ₁ φ₂ = ∑ x : X, ((D.stabWeight x : ℂ)⁻¹) * star (φ₁ x) * φ₂ x := rfl

/-- Left vanishing of `quatPetersson` at `0`. -/
@[simp] theorem quatPetersson_zero_left {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) : quatPetersson D 0 φ = 0 := by
  simp [quatPetersson_def]

/-- Right vanishing of `quatPetersson` at `0`. -/
@[simp] theorem quatPetersson_zero_right {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) : quatPetersson D φ 0 = 0 := by
  simp [quatPetersson_def]

/-- Additivity of `quatPetersson` in the first argument. -/
theorem quatPetersson_add_left {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ₁ φ₂ ψ : X → ℂ) :
    quatPetersson D (φ₁ + φ₂) ψ = quatPetersson D φ₁ ψ + quatPetersson D φ₂ ψ := by
  simp only [quatPetersson_def, Pi.add_apply, star_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Additivity of `quatPetersson` in the second argument. -/
theorem quatPetersson_add_right {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ ψ₁ ψ₂ : X → ℂ) :
    quatPetersson D φ (ψ₁ + ψ₂) = quatPetersson D φ ψ₁ + quatPetersson D φ ψ₂ := by
  simp only [quatPetersson_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Conjugate-linearity of `quatPetersson` under scalar multiplication in the first slot. -/
theorem quatPetersson_smul_left {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (c : ℂ) (φ₁ φ₂ : X → ℂ) :
    quatPetersson D (c • φ₁) φ₂ = star c * quatPetersson D φ₁ φ₂ := by
  simp only [quatPetersson_def, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- $\mathbb{C}$-linearity of `quatPetersson` under scalar multiplication in the second slot. -/
theorem quatPetersson_smul_right {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (c : ℂ) (φ₁ φ₂ : X → ℂ) :
    quatPetersson D φ₁ (c • φ₂) = c * quatPetersson D φ₁ φ₂ := by
  simp only [quatPetersson_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma quatPetersson_sub_right {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ ψ₁ ψ₂ : X → ℂ) :
    quatPetersson D φ (ψ₁ - ψ₂) = quatPetersson D φ ψ₁ - quatPetersson D φ ψ₂ := by
  have h : ψ₁ - ψ₂ = ψ₁ + (-1 : ℂ) • ψ₂ := by
    ext x
    simp [sub_eq_add_neg]
  rw [h, quatPetersson_add_right, quatPetersson_smul_right, neg_one_mul, sub_eq_add_neg]

private lemma quatPetersson_sum_right {X ι : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) (s : Finset ι) (g : ι → X → ℂ) :
    quatPetersson D φ (∑ i ∈ s, g i) = ∑ i ∈ s, quatPetersson D φ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, quatPetersson_add_right, ih, Finset.sum_insert ha]

/-- Hermitian conjugate symmetry of `quatPetersson`. -/
theorem quatPetersson_conj_symm {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ₁ φ₂ : X → ℂ) :
    star (quatPetersson D φ₁ φ₂) = quatPetersson D φ₂ φ₁ := by
  rw [quatPetersson_def, quatPetersson_def, star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [star_mul', star_inv₀, star_natCast, star_star]
  ring

private lemma inv_stabWeight_mul_conj_self {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) (x : X) :
    ((D.stabWeight x : ℂ)⁻¹) * star (φ x) * φ x =
      ((‖φ x‖ ^ 2 / (D.stabWeight x : ℝ) : ℝ) : ℂ) := by
  have hmul : star (φ x) * φ x = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  calc
    ((D.stabWeight x : ℂ)⁻¹) * star (φ x) * φ x
        = ((D.stabWeight x : ℂ)⁻¹) * (star (φ x) * φ x) := by ring
    _ = ((D.stabWeight x : ℂ)⁻¹) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
    _ = ((‖φ x‖ ^ 2 / (D.stabWeight x : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring

/-- Complex self-pairing formula: `quatPetersson D φ φ` is the coercion of
$\sum_{x \in X} \|\varphi(x)\|^2 / w_x$. -/
theorem quatPetersson_self_eq {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    quatPetersson D φ φ = ∑ x : X, ((‖φ x‖ ^ 2 / (D.stabWeight x : ℝ) : ℝ) : ℂ) :=
  Finset.sum_congr rfl fun x _ ↦ inv_stabWeight_mul_conj_self D φ x

/-- The imaginary part of `quatPetersson D φ φ` vanishes identically. -/
theorem quatPetersson_self_im {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    (quatPetersson D φ φ).im = 0 := by
  rw [quatPetersson_self_eq, ← Complex.ofReal_sum, Complex.ofReal_im]

/-- Real-part formula for the weighted Petersson self-pairing:
$\mathrm{Re}\langle \varphi, \varphi \rangle = \sum_{x \in X} \|\varphi(x)\|^2 / w_x$. -/
theorem quatPetersson_self_re {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    (quatPetersson D φ φ).re = ∑ x : X, ‖φ x‖ ^ 2 / (D.stabWeight x : ℝ) := by
  rw [quatPetersson_self_eq, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma quatPetersson_self_eq_ofReal_re {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    ((quatPetersson D φ φ).re : ℂ) = quatPetersson D φ φ := by
  apply Complex.ext
  · simp
  · simp [quatPetersson_self_im]

/-- Nonnegativity of the weighted Petersson norm-square `(quatPetersson D φ φ).re`. -/
theorem quatPetersson_self_re_nonneg {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    0 ≤ (quatPetersson D φ φ).re := by
  rw [quatPetersson_self_re]
  exact Finset.sum_nonneg fun x _ ↦
    div_nonneg (sq_nonneg ‖φ x‖) (stabWeight_real_pos D x).le

/-- Positive-definiteness of the weighted Petersson inner product:
`(quatPetersson D φ φ).re = 0` if and only if `φ = 0`. -/
theorem quatPetersson_self_re_eq_zero_iff {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    (quatPetersson D φ φ).re = 0 ↔ φ = 0 := by
  rw [quatPetersson_self_re]
  have h_nn : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ ‖φ x‖ ^ 2 / (D.stabWeight x : ℝ) :=
    fun x _ ↦ div_nonneg (sq_nonneg ‖φ x‖) (stabWeight_real_pos D x).le
  rw [Finset.sum_eq_zero_iff_of_nonneg h_nn]
  constructor
  · intro h
    ext x
    have hx := h x (Finset.mem_univ x)
    have hw : (D.stabWeight x : ℝ) ≠ 0 := (stabWeight_real_pos D x).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx).resolve_right hw))
  · rintro rfl x _
    simp

/-- Complex vanishing characterization: `quatPetersson D φ φ = 0 ↔ φ = 0`. -/
theorem quatPetersson_self_eq_zero_iff {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    quatPetersson D φ φ = 0 ↔ φ = 0 := by
  rw [← quatPetersson_self_eq_ofReal_re D φ, Complex.ofReal_eq_zero]
  exact quatPetersson_self_re_eq_zero_iff D φ

/-- Strict positivity of `(quatPetersson D φ φ).re` for any nonzero `φ : X → ℂ`. -/
theorem quatPetersson_self_re_pos_of_ne_zero {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) {φ : X → ℂ} (hφ : φ ≠ 0) :
    0 < (quatPetersson D φ φ).re :=
  lt_of_le_of_ne (quatPetersson_self_re_nonneg D φ)
    (Ne.symm (mt (quatPetersson_self_re_eq_zero_iff D φ).mp hφ))

/-- Pairing with the Eisenstein constant function `1 : X → ℂ` evaluates the mass-weighted average
$\sum_{x \in X} \varphi(x) / w_x$. -/
theorem quatPetersson_one_left {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    quatPetersson D 1 φ = ∑ x : X, φ x / (D.stabWeight x : ℂ) := by
  rw [quatPetersson_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [div_eq_inv_mul]

/-- The Petersson self-pairing of the constant function `1 : X → ℂ` equals the Eichler mass. -/
theorem quatPetersson_one_one {X : Type*} [Fintype X] (D : DefiniteClassSet X) :
    quatPetersson D 1 1 = (eichlerMass D : ℂ) := by
  rw [quatPetersson_one_left, coe_eichlerMass_complex]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

/-- Orthogonality to the constant Eisenstein function `1` is equivalent to vanishing of the
weighted sum $\sum_{x \in X} \varphi(x) / w_x = 0$. -/
theorem quatPetersson_one_eq_zero_iff {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    quatPetersson D 1 φ = 0 ↔ ∑ x : X, φ x / (D.stabWeight x : ℂ) = 0 := by
  rw [quatPetersson_one_left]

/-- The cuspidal subspace `CuspSpace D ≤ (X → ℂ)` consisting of automorphic functions on $X$
Petersson-orthogonal to the constant Eisenstein space $\mathbb{C} \cdot 1$. -/
def CuspSpace {X : Type*} [Fintype X] (D : DefiniteClassSet X) : Submodule ℂ (X → ℂ) where
  carrier := {φ | quatPetersson D 1 φ = 0}
  zero_mem' := quatPetersson_zero_right D 1
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    change quatPetersson D 1 (φ₁ + φ₂) = 0
    rw [quatPetersson_add_right, h₁, h₂, add_zero]
  smul_mem' c {φ} hφ := by
    change quatPetersson D 1 (c • φ) = 0
    rw [quatPetersson_smul_right, hφ, mul_zero]

/-- Membership in `CuspSpace D` via `quatPetersson D 1 φ = 0`. -/
theorem mem_cuspSpace_iff {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    φ ∈ CuspSpace D ↔ quatPetersson D 1 φ = 0 := Iff.rfl

/-- Membership in `CuspSpace D` via the mass-weighted sum condition
$\sum_{x \in X} \varphi(x) / w_x = 0$. -/
theorem mem_cuspSpace_iff_sum_div_eq_zero {X : Type*} [Fintype X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    φ ∈ CuspSpace D ↔ ∑ x : X, φ x / (D.stabWeight x : ℂ) = 0 :=
  quatPetersson_one_eq_zero_iff D φ

/-- On a nonempty definite class set, the constant function `1` is not cuspidal. -/
theorem one_notMem_cuspSpace {X : Type*} [Fintype X] [Nonempty X]
    (D : DefiniteClassSet X) : (1 : X → ℂ) ∉ CuspSpace D := by
  rw [mem_cuspSpace_iff, quatPetersson_one_one]
  exact_mod_cast (eichlerMass_pos D).ne'

/-- Constant Eisenstein scalar component $\langle 1, \varphi \rangle / \mathrm{Mass}(X, R)$ of
$\varphi : X \to \mathbb{C}$. -/
def eisensteinCoeff {X : Type*} [Fintype X] (D : DefiniteClassSet X) (φ : X → ℂ) : ℂ :=
  quatPetersson D 1 φ / (eichlerMass D : ℂ)

/-- Orthogonal projection of $\varphi : X \to \mathbb{C}$ onto `CuspSpace D`. -/
def cuspProjection {X : Type*} [Fintype X] (D : DefiniteClassSet X) (φ : X → ℂ) : X → ℂ :=
  φ - eisensteinCoeff D φ • (1 : X → ℂ)

/-- On a nonempty class set, `cuspProjection D φ` lies in `CuspSpace D`. -/
theorem cuspProjection_mem_cuspSpace {X : Type*} [Fintype X] [Nonempty X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    cuspProjection D φ ∈ CuspSpace D := by
  rw [mem_cuspSpace_iff, cuspProjection, quatPetersson_sub_right, quatPetersson_smul_right,
    quatPetersson_one_one, eisensteinCoeff]
  have hm : (eichlerMass D : ℂ) ≠ 0 := by exact_mod_cast (eichlerMass_pos D).ne'
  rw [div_mul_cancel₀ _ hm, sub_self]

/-- Orthogonal decomposition $M(X, \mathbb{C}) = \mathbb{C} \cdot 1 \oplus \mathrm{CuspSpace}(D)$
on any nonempty definite quaternion class set. -/
theorem eisenstein_cusp_decomp {X : Type*} [Fintype X] [Nonempty X]
    (D : DefiniteClassSet X) (φ : X → ℂ) :
    φ = eisensteinCoeff D φ • (1 : X → ℂ) + cuspProjection D φ ∧
      quatPetersson D (eisensteinCoeff D φ • (1 : X → ℂ)) (cuspProjection D φ) = 0 := by
  refine ⟨?_, ?_⟩
  · ext x
    simp [cuspProjection]
  · rw [quatPetersson_smul_left, (mem_cuspSpace_iff D _).mp (cuspProjection_mem_cuspSpace D φ),
      mul_zero]

/-! ### Self-adjoint Brandt–Hecke matrices and eigenform orthogonality -/

/-- A rational Brandt–Hecke operator $T = (T_{x, y})_{x, y \in X}$ on a definite quaternion class
set $D$, satisfying Eichler's stabilizer detailed-balance law $w_y T_{x, y} = w_x T_{y, x}$
(equivalently $w_x^{-1} T_{x, y} = w_y^{-1} T_{y, x}$) and constant row degree
$\sum_{y \in X} T_{x, y} = \mathrm{deg}(T)$. -/
structure BrandtOperator {X : Type*} [Fintype X] (D : DefiniteClassSet X) where
  /-- Rational matrix entry $T_{x, y}$ from class $x$ to class $y$. -/
  entry : X → X → ℚ
  /-- Constant rational Hecke degree $\mathrm{deg}(T)$ of each row. -/
  deg : ℚ
  /-- Eichler stabilizer detailed-balance identity $w_y T_{x, y} = w_x T_{y, x}$. -/
  detailed_balance : ∀ x y : X,
    (D.stabWeight y : ℚ) * entry x y = (D.stabWeight x : ℚ) * entry y x
  /-- Constant row-sum identity $\sum_{y \in X} T_{x, y} = \mathrm{deg}(T)$. -/
  row_sum : ∀ x : X, ∑ y : X, entry x y = deg

/-- The identity Brandt operator $B(1) = I_X$ of degree $1$. -/
def BrandtOperator.id {X : Type*} [Fintype X] [DecidableEq X]
    (D : DefiniteClassSet X) : BrandtOperator D where
  entry x y := if x = y then 1 else 0
  deg := 1
  detailed_balance x y := by
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx]
  row_sum x := by simp

private lemma BrandtOperator.weighted_entry_symm {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) (x y : X) :
    ((D.stabWeight x : ℂ)⁻¹) * (T.entry x y : ℂ) =
      ((D.stabWeight y : ℂ)⁻¹) * (T.entry y x : ℂ) := by
  have hx : (D.stabWeight x : ℂ) ≠ 0 := stabWeight_complex_ne_zero D x
  have hy : (D.stabWeight y : ℂ) ≠ 0 := stabWeight_complex_ne_zero D y
  have hbal : (D.stabWeight y : ℂ) * (T.entry x y : ℂ) =
      (D.stabWeight x : ℂ) * (T.entry y x : ℂ) := by
    exact_mod_cast T.detailed_balance x y
  field_simp [hx, hy]
  linear_combination hbal

/-- Action $(T \varphi)(x) = \sum_{y \in X} T_{x, y} \varphi(y)$ of a `BrandtOperator` on
$M(X, \mathbb{C})$. -/
def BrandtOperator.apply {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) (φ : X → ℂ) : X → ℂ :=
  fun x ↦ ∑ y : X, (T.entry x y : ℂ) * φ y

private lemma BrandtOperator.apply_def {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) (φ : X → ℂ) (x : X) :
    T.apply φ x = ∑ y : X, (T.entry x y : ℂ) * φ y := rfl

/-- Action of a `BrandtOperator` on `0`. -/
@[simp] theorem BrandtOperator.apply_zero {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) : T.apply 0 = 0 := by
  ext x
  simp [BrandtOperator.apply_def]

/-- Additivity of `BrandtOperator.apply`. -/
theorem BrandtOperator.apply_add {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) (φ₁ φ₂ : X → ℂ) :
    T.apply (φ₁ + φ₂) = T.apply φ₁ + T.apply φ₂ := by
  ext x
  simp only [BrandtOperator.apply_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- $\mathbb{C}$-homogeneity of `BrandtOperator.apply`. -/
theorem BrandtOperator.apply_smul {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) (c : ℂ) (φ : X → ℂ) :
    T.apply (c • φ) = c • T.apply φ := by
  ext x
  simp only [BrandtOperator.apply_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Packaging `BrandtOperator.apply` as a $\mathbb{C}$-linear endomorphism of `X → ℂ`. -/
def BrandtOperator.toLinearMap {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun := T.apply
  map_add' := T.apply_add
  map_smul' c φ := by simp [T.apply_smul]

/-- Petersson Hermitian self-adjointness of Brandt–Hecke operators:
$\langle T \varphi_1, \varphi_2 \rangle = \langle \varphi_1, T \varphi_2 \rangle$. -/
theorem BrandtOperator.quatPetersson_apply_self_adj {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) (φ₁ φ₂ : X → ℂ) :
    quatPetersson D (T.apply φ₁) φ₂ = quatPetersson D φ₁ (T.apply φ₂) := by
  simp only [quatPetersson_def, BrandtOperator.apply_def, star_sum, star_mul', star_ratCast]
  have hL : (∑ x : X, ((D.stabWeight x : ℂ)⁻¹) *
        (∑ y : X, (T.entry x y : ℂ) * star (φ₁ y)) * φ₂ x) =
      ∑ x : X, ∑ y : X,
        (((D.stabWeight x : ℂ)⁻¹) * (T.entry x y : ℂ)) * star (φ₁ y) * φ₂ x :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hR : (∑ y : X, ((D.stabWeight y : ℂ)⁻¹) * star (φ₁ y) *
        (∑ x : X, (T.entry y x : ℂ) * φ₂ x)) =
      ∑ y : X, ∑ x : X,
        (((D.stabWeight y : ℂ)⁻¹) * (T.entry y x : ℂ)) * star (φ₁ y) * φ₂ x :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hL, hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [T.weighted_entry_symm x y]

/-- Every Brandt–Hecke operator acts on the constant Eisenstein function `1` with eigenvalue
`T.deg`. -/
theorem BrandtOperator.apply_one {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) :
    T.apply 1 = (T.deg : ℂ) • (1 : X → ℂ) := by
  ext x
  simp only [BrandtOperator.apply_def, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  exact_mod_cast T.row_sum x

/-- Every Brandt–Hecke operator preserves `CuspSpace D`. -/
theorem BrandtOperator.apply_mem_cuspSpace {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) {φ : X → ℂ} (hφ : φ ∈ CuspSpace D) :
    T.apply φ ∈ CuspSpace D := by
  rw [mem_cuspSpace_iff] at hφ ⊢
  rw [← T.quatPetersson_apply_self_adj 1 φ, T.apply_one, quatPetersson_smul_left, hφ, mul_zero]

private lemma BrandtOperator.eigenvalue_conj_eq {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) {φ : X → ℂ} {μ : ℂ}
    (heig : T.apply φ = μ • φ) (hφ : φ ≠ 0) : star μ = μ := by
  have hadj := T.quatPetersson_apply_self_adj φ φ
  rw [heig, quatPetersson_smul_left, quatPetersson_smul_right] at hadj
  exact mul_right_cancel₀ (mt (quatPetersson_self_eq_zero_iff D φ).mp hφ) hadj

/-- Every eigenvalue $\mu$ of a Brandt–Hecke operator attached to a nonzero eigenform is real
($\mathrm{Im}(\mu) = 0$). -/
theorem BrandtOperator.eigenvalue_im_eq_zero {X : Type*} [Fintype X] {D : DefiniteClassSet X}
    (T : BrandtOperator D) {φ : X → ℂ} {μ : ℂ}
    (heig : T.apply φ = μ • φ) (hφ : φ ≠ 0) : μ.im = 0 := by
  have him : (star μ).im = μ.im := congrArg Complex.im (T.eigenvalue_conj_eq heig hφ)
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- Any Brandt eigenform $T \varphi = \mu \varphi$ with $\mu \ne \mathrm{deg}(T)$ automatically
lies in `CuspSpace D`. -/
theorem BrandtOperator.eigenform_mem_cuspSpace_of_ne_deg {X : Type*} [Fintype X]
    {D : DefiniteClassSet X} (T : BrandtOperator D) {φ : X → ℂ} {μ : ℂ}
    (heig : T.apply φ = μ • φ) (hμ : μ ≠ (T.deg : ℂ)) :
    φ ∈ CuspSpace D := by
  rw [mem_cuspSpace_iff]
  have hadj := T.quatPetersson_apply_self_adj 1 φ
  rw [T.apply_one, heig, quatPetersson_smul_left, quatPetersson_smul_right, star_ratCast] at hadj
  have hsub : (μ - (T.deg : ℂ)) * quatPetersson D 1 φ = 0 := by linear_combination -hadj
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμ)

/-- Explicit mass-sum form of automatic cuspidality for eigenforms with $\mu \ne \mathrm{deg}(T)$.
-/
theorem BrandtOperator.eigenform_sum_div_eq_zero_of_ne_deg {X : Type*} [Fintype X]
    {D : DefiniteClassSet X} (T : BrandtOperator D) {φ : X → ℂ} {μ : ℂ}
    (heig : T.apply φ = μ • φ) (hμ : μ ≠ (T.deg : ℂ)) :
    ∑ x : X, φ x / (D.stabWeight x : ℂ) = 0 :=
  (mem_cuspSpace_iff_sum_div_eq_zero D φ).mp (T.eigenform_mem_cuspSpace_of_ne_deg heig hμ)

/-- Brandt–Hecke eigenforms attached to distinct eigenvalues are Petersson-orthogonal. -/
theorem BrandtOperator.eigenform_orthogonal_of_ne {X : Type*} [Fintype X]
    {D : DefiniteClassSet X} (T : BrandtOperator D) {φ₁ φ₂ : X → ℂ} {μ₁ μ₂ : ℂ}
    (heig₁ : T.apply φ₁ = μ₁ • φ₁) (heig₂ : T.apply φ₂ = μ₂ • φ₂) (hne : μ₁ ≠ μ₂) :
    quatPetersson D φ₁ φ₂ = 0 := by
  by_cases hφ₁ : φ₁ = 0
  · subst hφ₁
    simp
  · have hconj : star μ₁ = μ₁ := T.eigenvalue_conj_eq heig₁ hφ₁
    have hadj := T.quatPetersson_apply_self_adj φ₁ φ₂
    rw [heig₁, heig₂, quatPetersson_smul_left, quatPetersson_smul_right, hconj] at hadj
    have hsub : (μ₁ - μ₂) * quatPetersson D φ₁ φ₂ = 0 := by linear_combination hadj
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-! ### CM Picard torus orbits, toric periods, and the Gross reproducing kernel -/

/-- Every character $\chi : \mathrm{Cl} \to \mathbb{C}^\times$ of a finite abelian Picard group
takes values on the unit circle $\|\chi(c)\| = 1$. -/
theorem norm_picardChar_eq_one {Cl : Type*} [CommGroup Cl] [Finite Cl]
    (χ : Cl →* ℂˣ) (c : Cl) : ‖(χ c : ℂ)‖ = 1 := by
  cases nonempty_fintype Cl
  have hpow : ((χ c : ℂ)) ^ Fintype.card Cl = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hnorm : ‖(χ c : ℂ)‖ ^ Fintype.card Cl = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm

/-- Complex conjugation of a finite Picard character equals evaluation at the inverse class:
$\overline{\chi(c)} = \chi(c^{-1})$. -/
theorem star_picardChar_eq_inv {Cl : Type*} [CommGroup Cl] [Finite Cl]
    (χ : Cl →* ℂˣ) (c : Cl) : star (χ c : ℂ) = (χ c⁻¹ : ℂ) := by
  have hmul : star (χ c : ℂ) * (χ c : ℂ) = 1 := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj', norm_picardChar_eq_one χ c]
    norm_num
  have hinv : (χ c⁻¹ : ℂ) * (χ c : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  exact mul_right_cancel₀ (Units.ne_zero (χ c)) (hmul.trans hinv.symm)

/-- Character orthogonality on a finite Picard group: for every nontrivial character $\chi \ne 1$,
$\sum_{c \in \mathrm{Cl}} \chi(c) = 0$. -/
theorem sum_picardChar_eq_zero_of_ne_one {Cl : Type*} [CommGroup Cl] [Fintype Cl]
    {χ : Cl →* ℂˣ} (hχ : χ ≠ 1) : ∑ c : Cl, (χ c : ℂ) = 0 := by
  have hex : ∃ c₀ : Cl, χ c₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext hall)
  obtain ⟨c₀, hc₀⟩ := hex
  have hshift : (∑ c : Cl, (χ c : ℂ)) = (χ c₀ : ℂ) * ∑ c : Cl, (χ c : ℂ) := by
    calc
      (∑ c : Cl, (χ c : ℂ)) = ∑ c : Cl, (χ (c₀ * c) : ℂ) :=
        (Equiv.sum_comp (Equiv.mulLeft c₀) fun c ↦ (χ c : ℂ)).symm
      _ = ∑ c : Cl, (χ c₀ : ℂ) * (χ c : ℂ) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_mul, Units.val_mul]
      _ = (χ c₀ : ℂ) * ∑ c : Cl, (χ c : ℂ) := (Finset.mul_sum _ _ _).symm
  have hne : (χ c₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun hval ↦ hc₀ (Units.ext hval)
  have hmul : ((χ c₀ : ℂ) - 1) * ∑ c : Cl, (χ c : ℂ) = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Gross's algebraic global toric period
$P_E(\varphi, \chi) = \sum_{c \in \mathrm{Cl}} \varphi(\mathrm{cmPoint}(c)) \chi(c)$ along a CM
Picard optimal-embedding orbit `cmPoint : Cl → X`. -/
def globalToricPeriod {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) : ℂ :=
  ∑ c : Cl, φ (cmPoint c) * (χ c : ℂ)

private lemma globalToricPeriod_def {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) :
    globalToricPeriod cmPoint χ φ = ∑ c : Cl, φ (cmPoint c) * (χ c : ℂ) := rfl

/-- Vanishing of `globalToricPeriod` at `φ = 0`. -/
@[simp] theorem globalToricPeriod_zero {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) :
    globalToricPeriod cmPoint χ 0 = 0 := by
  simp [globalToricPeriod_def]

/-- Additivity of `globalToricPeriod` in the automorphic form `φ`. -/
theorem globalToricPeriod_add {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ₁ φ₂ : X → ℂ) :
    globalToricPeriod cmPoint χ (φ₁ + φ₂) =
      globalToricPeriod cmPoint χ φ₁ + globalToricPeriod cmPoint χ φ₂ := by
  simp only [globalToricPeriod_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- $\mathbb{C}$-linearity of `globalToricPeriod` under scalar multiplication. -/
theorem globalToricPeriod_smul {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (a : ℂ) (φ : X → ℂ) :
    globalToricPeriod cmPoint χ (a • φ) = a * globalToricPeriod cmPoint χ φ := by
  simp only [globalToricPeriod_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- For the trivial character $\chi = 1$ and constant form $\varphi = 1$, `globalToricPeriod`
equals $|\mathrm{Cl}|$. -/
theorem globalToricPeriod_one_one {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) :
    globalToricPeriod cmPoint 1 1 = (Fintype.card Cl : ℂ) := by
  simp [globalToricPeriod_def]

/-- The Gross–Poincaré reproducing kernel $K_{E, \chi} : X \to \mathbb{C}$ associated to a CM
optimal-embedding orbit `cmPoint : Cl → X` and character `χ : Cl →* ℂˣ`, given at $x \in X$ by
$K_{E, \chi}(x) = w_x \sum_{c \in \mathrm{Cl},\, \mathrm{cmPoint}(c) = x} \overline{\chi(c)}$. -/
def grossKernel {X Cl : Type*} [Fintype X] [DecidableEq X] [CommGroup Cl] [Fintype Cl]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (χ : Cl →* ℂˣ) : X → ℂ :=
  fun x ↦ (D.stabWeight x : ℂ) *
    ∑ c ∈ Finset.univ.filter (fun c ↦ cmPoint c = x), star (χ c : ℂ)

private lemma grossKernel_def {X Cl : Type*} [Fintype X] [DecidableEq X] [CommGroup Cl] [Fintype Cl]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (x : X) :
    grossKernel D cmPoint χ x =
      (D.stabWeight x : ℂ) *
        ∑ c ∈ Finset.univ.filter (fun c ↦ cmPoint c = x), star (χ c : ℂ) := rfl

/-- Fundamental reproducing identity for the Gross–Poincaré kernel:
$\langle K_{E, \chi}, \varphi \rangle = P_E(\varphi, \chi)$ for every $\varphi : X \to \mathbb{C}$.
-/
theorem quatPetersson_grossKernel_left {X Cl : Type*} [Fintype X] [DecidableEq X]
    [CommGroup Cl] [Fintype Cl] (D : DefiniteClassSet X)
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) :
    quatPetersson D (grossKernel D cmPoint χ) φ = globalToricPeriod cmPoint χ φ := by
  rw [quatPetersson_def, globalToricPeriod_def]
  have hterm : ∀ x : X,
      ((D.stabWeight x : ℂ)⁻¹) * star (grossKernel D cmPoint χ x) * φ x =
        ∑ c ∈ Finset.univ.filter (fun c ↦ cmPoint c = x), φ (cmPoint c) * (χ c : ℂ) := by
    intro x
    have hw : (D.stabWeight x : ℂ) ≠ 0 := stabWeight_complex_ne_zero D x
    rw [grossKernel_def, star_mul', star_natCast, star_sum]
    simp only [star_star]
    rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [(Finset.mem_filter.mp hc).2, mul_comm]
  simp_rw [hterm]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)
    (fun c ↦ φ (cmPoint c) * (χ c : ℂ))

/-- Conjugate-reversed reproducing identity:
$\langle \varphi, K_{E, \chi} \rangle = \overline{P_E(\varphi, \chi)}$. -/
theorem quatPetersson_grossKernel_right {X Cl : Type*} [Fintype X] [DecidableEq X]
    [CommGroup Cl] [Fintype Cl] (D : DefiniteClassSet X)
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) :
    quatPetersson D φ (grossKernel D cmPoint χ) = star (globalToricPeriod cmPoint χ φ) := by
  rw [← quatPetersson_conj_symm, quatPetersson_grossKernel_left]

/-- For every nontrivial Picard character $\chi \ne 1$, the Gross–Poincaré kernel $K_{E, \chi}$
lies in `CuspSpace D`. -/
theorem grossKernel_mem_cuspSpace_of_ne_one {X Cl : Type*} [Fintype X] [DecidableEq X]
    [CommGroup Cl] [Fintype Cl] (D : DefiniteClassSet X)
    (cmPoint : Cl → X) {χ : Cl →* ℂˣ} (hχ : χ ≠ 1) :
    grossKernel D cmPoint χ ∈ CuspSpace D := by
  rw [mem_cuspSpace_iff, quatPetersson_grossKernel_right, globalToricPeriod_def]
  simp only [Pi.one_apply, one_mul]
  rw [sum_picardChar_eq_zero_of_ne_one hχ, star_zero]

/-! ### Gross–Waldspurger norm-square spectral formula and invariance -/

/-- Gross–Waldspurger double-sum formula for $\|P_E(\varphi, \chi)\|^2$ in $\mathbb{C}$:
$\|P_E(\varphi, \chi)\|^2 = \sum_{c_1, c_2 \in \mathrm{Cl}} \varphi(\mathrm{cmPoint}(c_1))
\overline{\varphi(\mathrm{cmPoint}(c_2))} \chi(c_1 c_2^{-1})$. -/
theorem norm_sq_globalToricPeriod_complex {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) :
    ((‖globalToricPeriod cmPoint χ φ‖ : ℂ) ^ 2) =
      ∑ c₁ : Cl, ∑ c₂ : Cl, φ (cmPoint c₁) * star (φ (cmPoint c₂)) * (χ (c₁ * c₂⁻¹) : ℂ) := by
  have hnorm : ((‖globalToricPeriod cmPoint χ φ‖ : ℂ) ^ 2) =
      globalToricPeriod cmPoint χ φ * star (globalToricPeriod cmPoint χ φ) := by
    rw [← Complex.mul_conj', RCLike.star_def]
  rw [hnorm, globalToricPeriod_def, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  rw [star_mul', star_picardChar_eq_inv χ c₂, map_mul, Units.val_mul]
  ring

/-- Real-valued Gross–Waldspurger double-sum formula for $\|P_E(\varphi, \chi)\|^2$. -/
theorem norm_sq_globalToricPeriod_re {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) :
    ‖globalToricPeriod cmPoint χ φ‖ ^ 2 =
      ∑ c₁ : Cl, ∑ c₂ : Cl,
        (φ (cmPoint c₁) * star (φ (cmPoint c₂)) * (χ (c₁ * c₂⁻¹) : ℂ)).re := by
  have h := congrArg Complex.re (norm_sq_globalToricPeriod_complex cmPoint χ φ)
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [h]
  simp only [Complex.re_sum]

/-- Extraction of Fourier–Petersson spectral coefficients along any pairwise Petersson-orthogonal
family $\{\psi_i\}_{i \in \iota}$ of nonzero forms on $X$. -/
theorem quatPetersson_orthog_coeff {X ι : Type*} [Fintype X] [Fintype ι]
    (D : DefiniteClassSet X) {ψ : ι → X → ℂ}
    (h_orth : Pairwise fun i j ↦ quatPetersson D (ψ i) (ψ j) = 0)
    (h_nz : ∀ i : ι, ψ i ≠ 0) {f : X → ℂ} {c : ι → ℂ}
    (hf : f = ∑ i : ι, c i • ψ i) (j : ι) :
    c j = quatPetersson D (ψ j) f / quatPetersson D (ψ j) (ψ j) := by
  classical
  have hpair : quatPetersson D (ψ j) f = c j * quatPetersson D (ψ j) (ψ j) := by
    rw [hf, quatPetersson_sum_right, Finset.sum_eq_single j]
    · exact quatPetersson_smul_right D (c j) (ψ j) (ψ j)
    · intro i _ hij
      rw [quatPetersson_smul_right, h_orth hij.symm, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hdenom : quatPetersson D (ψ j) (ψ j) ≠ 0 :=
    mt (quatPetersson_self_eq_zero_iff D (ψ j)).mp (h_nz j)
  rw [hpair, mul_div_cancel_right₀ _ hdenom]

/-- Spectral expansion of the Gross–Poincaré kernel $K_{E, \chi}$ along any spanning
Petersson-orthogonal eigenbasis $\{\psi_i\}_{i \in \iota}$ of $M(X, \mathbb{C})$:
$K_{E, \chi} = \sum_{i \in \iota}
(\overline{P_E(\psi_i, \chi)} / \langle \psi_i, \psi_i \rangle) \psi_i$. -/
theorem grossKernel_spectral_expansion {X Cl ι : Type*} [Fintype X] [DecidableEq X]
    [CommGroup Cl] [Fintype Cl] [Fintype ι]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (χ : Cl →* ℂˣ) {ψ : ι → X → ℂ}
    (h_orth : Pairwise fun i j ↦ quatPetersson D (ψ i) (ψ j) = 0)
    (h_nz : ∀ i : ι, ψ i ≠ 0)
    (h_span : ∀ f : X → ℂ, ∃ c : ι → ℂ, f = ∑ i : ι, c i • ψ i) :
    grossKernel D cmPoint χ =
      ∑ i : ι,
        (star (globalToricPeriod cmPoint χ (ψ i)) / quatPetersson D (ψ i) (ψ i)) • ψ i := by
  obtain ⟨c, hc⟩ := h_span (grossKernel D cmPoint χ)
  calc
    grossKernel D cmPoint χ = ∑ i : ι, c i • ψ i := hc
    _ = ∑ i : ι,
          (star (globalToricPeriod cmPoint χ (ψ i)) / quatPetersson D (ψ i) (ψ i)) • ψ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [quatPetersson_orthog_coeff D h_orth h_nz hc i, quatPetersson_grossKernel_right]

/-- Parseval's spectral identity for the Gross–Poincaré kernel along a spanning
Petersson-orthogonal basis $\{\psi_i\}_{i \in \iota}$:
$\mathrm{Re}\langle K_{E, \chi}, K_{E, \chi} \rangle =
\sum_{i \in \iota} \|P_E(\psi_i, \chi)\|^2 / \mathrm{Re}\langle \psi_i, \psi_i \rangle$. -/
theorem grossKernel_parseval_re {X Cl ι : Type*} [Fintype X] [DecidableEq X]
    [CommGroup Cl] [Fintype Cl] [Fintype ι]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (χ : Cl →* ℂˣ) {ψ : ι → X → ℂ}
    (h_orth : Pairwise fun i j ↦ quatPetersson D (ψ i) (ψ j) = 0)
    (h_nz : ∀ i : ι, ψ i ≠ 0)
    (h_span : ∀ f : X → ℂ, ∃ c : ι → ℂ, f = ∑ i : ι, c i • ψ i) :
    (quatPetersson D (grossKernel D cmPoint χ) (grossKernel D cmPoint χ)).re =
      ∑ i : ι, ‖globalToricPeriod cmPoint χ (ψ i)‖ ^ 2 / (quatPetersson D (ψ i) (ψ i)).re := by
  have hexp := grossKernel_spectral_expansion D cmPoint χ h_orth h_nz h_span
  have hcomplex : quatPetersson D (grossKernel D cmPoint χ) (grossKernel D cmPoint χ) =
      ∑ i : ι, ((‖globalToricPeriod cmPoint χ (ψ i)‖ ^ 2 /
        (quatPetersson D (ψ i) (ψ i)).re : ℝ) : ℂ) := by
    nth_rw 2 [hexp]
    rw [quatPetersson_sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quatPetersson_smul_right, quatPetersson_grossKernel_left]
    have hnum : star (globalToricPeriod cmPoint χ (ψ i)) * globalToricPeriod cmPoint χ (ψ i) =
        ((‖globalToricPeriod cmPoint χ (ψ i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [div_mul_eq_mul_div, hnum, ← quatPetersson_self_eq_ofReal_re D (ψ i)]
    push_cast
    rfl
  rw [hcomplex, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Normalized Gross–Waldspurger toric period ratio
$\|P_E(\varphi, \chi)\|^2 / \mathrm{Re}\langle \varphi, \varphi \rangle \in \mathbb{R}$. -/
def waldspurgerQuotient {X Cl : Type*} [Fintype X] [CommGroup Cl] [Fintype Cl]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) : ℝ :=
  ‖globalToricPeriod cmPoint χ φ‖ ^ 2 / (quatPetersson D φ φ).re

/-- Vanishing of `waldspurgerQuotient` at `φ = 0`. -/
@[simp] theorem waldspurgerQuotient_zero {X Cl : Type*} [Fintype X] [CommGroup Cl] [Fintype Cl]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (χ : Cl →* ℂˣ) :
    waldspurgerQuotient D cmPoint χ 0 = 0 := by
  simp [waldspurgerQuotient]

/-- Nonnegativity of `waldspurgerQuotient`. -/
theorem waldspurgerQuotient_nonneg {X Cl : Type*} [Fintype X] [CommGroup Cl] [Fintype Cl]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) :
    0 ≤ waldspurgerQuotient D cmPoint χ φ :=
  div_nonneg (sq_nonneg _) (quatPetersson_self_re_nonneg D φ)

/-- Scale invariance of the Waldspurger period-squared / Petersson-norm ratio across nonzero scalar
multiples $\varphi = a \cdot \varphi_0$ ($a \ne 0$). -/
theorem norm_sq_div_petersson_smul {X Cl : Type*} [Fintype X] [CommGroup Cl] [Fintype Cl]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (χ : Cl →* ℂˣ)
    {a : ℂ} (ha : a ≠ 0) (φ₀ : X → ℂ) :
    ‖globalToricPeriod cmPoint χ (a • φ₀)‖ ^ 2 / (quatPetersson D (a • φ₀) (a • φ₀)).re =
      ‖globalToricPeriod cmPoint χ φ₀‖ ^ 2 / (quatPetersson D φ₀ φ₀).re := by
  have hnum : ‖globalToricPeriod cmPoint χ (a • φ₀)‖ ^ 2 =
      ‖a‖ ^ 2 * ‖globalToricPeriod cmPoint χ φ₀‖ ^ 2 := by
    rw [globalToricPeriod_smul, norm_mul, mul_pow]
  have hc : quatPetersson D (a • φ₀) (a • φ₀) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * quatPetersson D φ₀ φ₀ := by
    rw [quatPetersson_smul_left, quatPetersson_smul_right, ← mul_assoc,
      mul_comm (star a) a, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hanorm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [hnum, hc, Complex.re_ofReal_mul, mul_div_mul_left _ _ hanorm]

/-- Scale invariance of `waldspurgerQuotient` under nonzero scalar multiplication. -/
theorem waldspurgerQuotient_smul {X Cl : Type*} [Fintype X] [CommGroup Cl] [Fintype Cl]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (χ : Cl →* ℂˣ)
    {a : ℂ} (ha : a ≠ 0) (φ₀ : X → ℂ) :
    waldspurgerQuotient D cmPoint χ (a • φ₀) = waldspurgerQuotient D cmPoint χ φ₀ :=
  norm_sq_div_petersson_smul D cmPoint χ ha φ₀

/-- Multiplicity-one invariance of the Waldspurger ratio: on any one-dimensional Brandt–Hecke
eigenspace $\mathbb{C} \cdot \varphi_0$, every nonzero eigenform $\varphi$ has the same ratio
$\|P_E(\varphi, \chi)\|^2 / \mathrm{Re}\langle \varphi, \varphi \rangle$ as $\varphi_0$. -/
theorem waldspurgerQuotient_eq_on_mult_one_eigenspace {X Cl : Type*} [Fintype X]
    [CommGroup Cl] [Fintype Cl] {D : DefiniteClassSet X} (T : BrandtOperator D)
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) {φ₀ : X → ℂ} {μ : ℂ}
    (h_mult_one : ∀ ψ : X → ℂ, T.apply ψ = μ • ψ → ∃ a : ℂ, ψ = a • φ₀)
    {φ : X → ℂ} (heig : T.apply φ = μ • φ) (hφ : φ ≠ 0) :
    ‖globalToricPeriod cmPoint χ φ‖ ^ 2 / (quatPetersson D φ φ).re =
      ‖globalToricPeriod cmPoint χ φ₀‖ ^ 2 / (quatPetersson D φ₀ φ₀).re := by
  obtain ⟨a, rfl⟩ := h_mult_one φ heig
  have ha : a ≠ 0 := by
    rintro rfl
    exact hφ (zero_smul ℂ φ₀)
  exact norm_sq_div_petersson_smul D cmPoint χ ha φ₀

/-- Translating the CM optimal-embedding orbit by $c_0 \in \mathrm{Cl}$ twists `globalToricPeriod`
by the unit-norm scalar $\chi(c_0)^{-1} = \chi(c_0^{-1})$. -/
theorem globalToricPeriod_translate {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) (c₀ : Cl) :
    globalToricPeriod (fun c ↦ cmPoint (c₀ * c)) χ φ =
      (((χ c₀)⁻¹ : ℂˣ) : ℂ) * globalToricPeriod cmPoint χ φ := by
  rw [globalToricPeriod_def, globalToricPeriod_def]
  calc
    (∑ c : Cl, φ (cmPoint (c₀ * c)) * (χ c : ℂ))
        = ∑ d : Cl, φ (cmPoint d) * (χ (c₀⁻¹ * d) : ℂ) := by
          refine Fintype.sum_equiv (Equiv.mulLeft c₀) _ _ fun c ↦ ?_
          simp
    _ = ∑ d : Cl, (((χ c₀)⁻¹ : ℂˣ) : ℂ) * (φ (cmPoint d) * (χ d : ℂ)) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [map_mul, map_inv, Units.val_mul]
          ring
    _ = (((χ c₀)⁻¹ : ℂˣ) : ℂ) * ∑ d : Cl, φ (cmPoint d) * (χ d : ℂ) :=
          (Finset.mul_sum _ _ _).symm

/-- Exact invariance of $\|P_E(\varphi, \chi)\|^2$ under Picard translation of the optimal CM
embedding basepoint `cmPoint ↦ (c ↦ cmPoint (c₀ * c))`. -/
theorem norm_sq_globalToricPeriod_translate {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) (c₀ : Cl) :
    ‖globalToricPeriod (fun c ↦ cmPoint (c₀ * c)) χ φ‖ ^ 2 =
      ‖globalToricPeriod cmPoint χ φ‖ ^ 2 := by
  rw [globalToricPeriod_translate, norm_mul, ← map_inv χ c₀, norm_picardChar_eq_one χ c₀⁻¹,
    one_mul]

/-- Exact invariance of `waldspurgerQuotient` under Picard translation of the optimal CM
  embedding. -/
theorem waldspurgerQuotient_translate {X Cl : Type*} [Fintype X] [CommGroup Cl] [Fintype Cl]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) (c₀ : Cl) :
    waldspurgerQuotient D (fun c ↦ cmPoint (c₀ * c)) χ φ = waldspurgerQuotient D cmPoint χ φ := by
  simp only [waldspurgerQuotient, norm_sq_globalToricPeriod_translate]

/-- Galois inversion symmetry of `globalToricPeriod` under `c ↦ c⁻¹`. -/
theorem globalToricPeriod_inv_orbit {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) :
    globalToricPeriod (fun c ↦ cmPoint c⁻¹) χ φ = globalToricPeriod cmPoint χ⁻¹ φ := by
  rw [globalToricPeriod_def, globalToricPeriod_def]
  refine Fintype.sum_equiv (Equiv.inv Cl) _ _ fun c ↦ ?_
  simp

/-! ### Prime-level $p = 11$ supersingular arithmetic realization and vanishing obstructions -/

/-- Prime-level $p = 11$ supersingular definite quaternion class set on `Fin 2`:
class `0` ($j = 0 \in \mathbb{F}_{11}$) has reduced unit order $w_0 = 3$, and class `1`
($j = 1728 \equiv 1 \pmod{11}$) has reduced unit order $w_1 = 2$. -/
def level11ClassSet : DefiniteClassSet (Fin 2) where
  stabWeight := ![3, 2]
  stabWeight_pos := by
    rw [Fin.forall_fin_two]
    norm_num

/-- Stabilizer weight $w_0 = 3$ at the $j = 0$ supersingular class of level $11$. -/
@[simp] lemma level11ClassSet_stabWeight_zero : level11ClassSet.stabWeight 0 = 3 := rfl

/-- Stabilizer weight $w_1 = 2$ at the $j = 1728$ supersingular class of level $11$. -/
@[simp] lemma level11ClassSet_stabWeight_one : level11ClassSet.stabWeight 1 = 2 := rfl

/-- Eichler mass of the prime-level $p = 11$ quaternion algebra:
$1/3 + 1/2 = 5/6 = (11 - 1) / 12$. -/
theorem eichlerMass_level11 :
    eichlerMass level11ClassSet = 5 / 6 ∧ eichlerMass level11ClassSet = (11 - 1 : ℚ) / 12 := by
  rw [eichlerMass_def, Fin.sum_univ_two]
  norm_num

/-- The prime-$\ell = 2$ Brandt–Hecke operator $B_2 = \begin{pmatrix} 0 & 3 \\ 2 & 1 \end{pmatrix}$
of degree $2 + 1 = 3$ on `level11ClassSet`, satisfying detailed balance $2 \cdot 3 = 3 \cdot 2 = 6$.
-/
def level11Brandt2 : BrandtOperator level11ClassSet where
  entry := ![![0, 3], ![2, 1]]
  deg := 3
  detailed_balance := by
    simp only [Fin.forall_fin_two]
    norm_num
  row_sum := by
    rw [Fin.forall_fin_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num

/-- Unique normalized integral cusp eigenform $\varphi_{11} = (3, -2)$ at prime level $p = 11$,
corresponding via Jacquet–Langlands to the modular elliptic curve `11a1`. -/
def level11CuspForm : Fin 2 → ℂ := ![3, -2]

/-- Value of `level11CuspForm` at supersingular class `0` ($j = 0$). -/
@[simp] lemma level11CuspForm_zero : level11CuspForm 0 = 3 := rfl

/-- Value of `level11CuspForm` at supersingular class `1` ($j = 1728$). -/
@[simp] lemma level11CuspForm_one : level11CuspForm 1 = -2 := rfl

/-- Nonvanishing of `level11CuspForm`. -/
theorem level11CuspForm_ne_zero : level11CuspForm ≠ 0 := by
  intro h
  have h0 : level11CuspForm 0 = 0 := congrFun h 0
  norm_num at h0

/-- `level11CuspForm` lies in `CuspSpace level11ClassSet`, is a `level11Brandt2` Hecke eigenform
with eigenvalue $a_2(11\mathrm{a}1) = -2$, and has exact weighted Petersson norm-square $5$. -/
theorem level11CuspForm_properties :
    level11CuspForm ∈ CuspSpace level11ClassSet ∧
      level11Brandt2.apply level11CuspForm = (-2 : ℂ) • level11CuspForm ∧
      quatPetersson level11ClassSet level11CuspForm level11CuspForm = 5 ∧
      (quatPetersson level11ClassSet level11CuspForm level11CuspForm).re = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_cuspSpace_iff_sum_div_eq_zero, Fin.sum_univ_two]
    norm_num
  · rw [funext_iff, Fin.forall_fin_two]
    simp only [BrandtOperator.apply_def, Fin.sum_univ_two, level11Brandt2]
    norm_num
  · rw [quatPetersson_def, Fin.sum_univ_two]
    norm_num
  · rw [quatPetersson_self_re, Fin.sum_univ_two]
    norm_num

/-- Orthogonal Brandt–Hecke eigenbasis `![1, level11CuspForm]` of `Fin 2 → ℂ` at level $11$. -/
def level11Eigenbasis : Fin 2 → Fin 2 → ℂ := ![1, level11CuspForm]

/-- `level11Eigenbasis` is a complete pairwise Petersson-orthogonal basis of nonzero forms on
`Fin 2`, witnessing the hypotheses of `grossKernel_parseval_re`. -/
theorem level11Eigenbasis_orthogonal_spanning :
    (Pairwise fun i j ↦
      quatPetersson level11ClassSet (level11Eigenbasis i) (level11Eigenbasis j) = 0) ∧
      (∀ i : Fin 2, level11Eigenbasis i ≠ 0) ∧
      (∀ f : Fin 2 → ℂ, ∃ c : Fin 2 → ℂ, f = ∑ i : Fin 2, c i • level11Eigenbasis i) := by
  refine ⟨?_, ?_, ?_⟩
  · change ∀ i j : Fin 2, i ≠ j →
      quatPetersson level11ClassSet (level11Eigenbasis i) (level11Eigenbasis j) = 0
    simp only [Fin.forall_fin_two, ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and,
      and_true, Fin.reduceEq, not_false_eq_true, forall_true_left, level11Eigenbasis,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨(mem_cuspSpace_iff _ _).mp level11CuspForm_properties.1, ?_⟩
    rw [← quatPetersson_conj_symm, (mem_cuspSpace_iff _ _).mp level11CuspForm_properties.1,
      star_zero]
  · rw [Fin.forall_fin_two]
    refine ⟨?_, level11CuspForm_ne_zero⟩
    intro h1
    have h0 : (1 : Fin 2 → ℂ) 0 = 0 := congrFun h1 0
    norm_num at h0
  · intro f
    refine ⟨![(2 * f 0 + 3 * f 1) / 5, (f 0 - f 1) / 5], ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Fin.sum_univ_two, level11Eigenbasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, level11CuspForm_zero,
      level11CuspForm_one]
    constructor
    · ring
    · ring

/-- Exact Gross–Waldspurger toric period ratio at discriminant $D = -3$ ($j = 0$, class `0`) for
`level11CuspForm`: $|P(\varphi_{11}, 1)|^2 / \langle \varphi_{11}, \varphi_{11} \rangle = 9/5 > 0$.
-/
theorem waldspurgerQuotient_level11_disc_neg3 :
    globalToricPeriod (fun _ : Unit ↦ (0 : Fin 2)) 1 level11CuspForm = 3 ∧
      waldspurgerQuotient level11ClassSet (fun _ : Unit ↦ (0 : Fin 2)) 1 level11CuspForm = 9 / 5 ∧
      0 < waldspurgerQuotient level11ClassSet (fun _ : Unit ↦ (0 : Fin 2)) 1 level11CuspForm := by
  have hp : globalToricPeriod (fun _ : Unit ↦ (0 : Fin 2)) 1 level11CuspForm = 3 := by
    simp [globalToricPeriod_def]
  have hr : waldspurgerQuotient level11ClassSet
      (fun _ : Unit ↦ (0 : Fin 2)) 1 level11CuspForm = 9 / 5 := by
    rw [waldspurgerQuotient, hp, level11CuspForm_properties.2.2.2]
    norm_num
  exact ⟨hp, hr, hr.symm ▸ by norm_num⟩

/-- Exact Gross–Waldspurger toric period ratio at discriminant $D = -4$ ($j = 1728$, class `1`) for
`level11CuspForm`: $|P(\varphi_{11}, 1)|^2 / \langle \varphi_{11}, \varphi_{11} \rangle = 4/5 > 0$.
-/
theorem waldspurgerQuotient_level11_disc_neg4 :
    globalToricPeriod (fun _ : Unit ↦ (1 : Fin 2)) 1 level11CuspForm = -2 ∧
      waldspurgerQuotient level11ClassSet (fun _ : Unit ↦ (1 : Fin 2)) 1 level11CuspForm = 4 / 5 ∧
      0 < waldspurgerQuotient level11ClassSet (fun _ : Unit ↦ (1 : Fin 2)) 1 level11CuspForm := by
  have hp : globalToricPeriod (fun _ : Unit ↦ (1 : Fin 2)) 1 level11CuspForm = -2 := by
    simp [globalToricPeriod_def]
  have hr : waldspurgerQuotient level11ClassSet
      (fun _ : Unit ↦ (1 : Fin 2)) 1 level11CuspForm = 4 / 5 := by
    rw [waldspurgerQuotient, hp, level11CuspForm_properties.2.2.2]
    norm_num
  exact ⟨hp, hr, hr.symm ▸ by norm_num⟩

/-- Stabilizer character obstruction: if $h \in \mathrm{Cl}$ fixes the CM orbit (`cmPoint (h * c) =
cmPoint c`) while $\chi(h) \ne 1$, then $P_E(\varphi, \chi) = 0$. -/
theorem globalToricPeriod_eq_zero_of_stabilizer {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    {cmPoint : Cl → X} {χ : Cl →* ℂˣ} (φ : X → ℂ) {h : Cl}
    (hstab : ∀ c : Cl, cmPoint (h * c) = cmPoint c) (hχ : χ h ≠ 1) :
    globalToricPeriod cmPoint χ φ = 0 := by
  have htr := globalToricPeriod_translate cmPoint χ φ h
  rw [funext hstab] at htr
  have hinv_ne : (((χ h)⁻¹ : ℂˣ) : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun hval ↦ hχ (inv_eq_one.mp (Units.ext hval))
  have hmul : ((((χ h)⁻¹ : ℂˣ) : ℂ) - 1) * globalToricPeriod cmPoint χ φ = 0 := by
    linear_combination -htr
  exact (mul_eq_zero.mp hmul).resolve_left hinv_ne

/-- Constant-orbit character vanishing: if `cmPoint` collapses to a single quaternion class $x_0$
and $\chi \ne 1$ is any nontrivial character on $\mathrm{Cl}$, then $P_E(\varphi, \chi) = 0$ and
$\|P_E(\varphi, \chi)\|^2 = 0$. -/
theorem globalToricPeriod_const_eq_zero_of_ne_one {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (x₀ : X) {χ : Cl →* ℂˣ} (hχ : χ ≠ 1) (φ : X → ℂ) :
    globalToricPeriod (fun _ : Cl ↦ x₀) χ φ = 0 ∧
      ‖globalToricPeriod (fun _ : Cl ↦ x₀) χ φ‖ ^ 2 = 0 := by
  have hex : ∃ h : Cl, χ h ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext hall)
  obtain ⟨h, hh⟩ := hex
  have hz := @globalToricPeriod_eq_zero_of_stabilizer X Cl _ _
    (fun _ : Cl ↦ x₀) χ φ h (fun _ ↦ rfl) hh
  refine ⟨hz, ?_⟩
  rw [hz, norm_zero, zero_pow two_ne_zero]

/-- Concrete nontrivial quadratic genus character $\chi_2 : \mathrm{Multiplicative}(\mathbb{Z}/2)
\to \mathbb{C}^\times$ sending $0 \mapsto 1$ and $1 \mapsto -1$. -/
def quadGenusChar : Multiplicative (ZMod 2) →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp
    { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
      map_one' := rfl
      map_mul' := by decide }

/-- `quadGenusChar` is nontrivial and forces `globalToricPeriod` to vanish on any collapsed level-11
CM orbit even though `level11CuspForm ≠ 0`. -/
theorem globalToricPeriod_level11_quadGenusChar_eq_zero (x₀ : Fin 2) :
    quadGenusChar ≠ 1 ∧
      globalToricPeriod (fun _ : Multiplicative (ZMod 2) ↦ x₀)
        quadGenusChar level11CuspForm = 0 := by
  have hne : quadGenusChar ≠ 1 := by
    intro h
    have h1 := congrArg
      (fun f : Multiplicative (ZMod 2) →* ℂˣ ↦ (f (Multiplicative.ofAdd 1) : ℂ)) h
    change ((((if (1 : ZMod 2) = 0 then (1 : ℤˣ) else -1 : ℤˣ).val : ℤ) : ℂ)) = 1 at h1
    have hif : (if (1 : ZMod 2) = 0 then (1 : ℤˣ) else -1) = -1 := by decide
    rw [hif] at h1
    norm_num at h1
  exact ⟨hne, (globalToricPeriod_const_eq_zero_of_ne_one x₀ hne level11CuspForm).1⟩

/-- Fricke / Atkin–Lehner parity vanishing obstruction (root-number $-1$): if an operator
$w : X \to X$ negates $\varphi$ ($\varphi(w(x)) = -\varphi(x)$) and is intertwined with a Picard
orbit bijection $\sigma : \mathrm{Cl} \simeq \mathrm{Cl}$ preserving $\chi$, then
$P_E(\varphi, \chi) = 0$ and $\|P_E(\varphi, \chi)\|^2 = 0$. -/
theorem globalToricPeriod_eq_zero_of_fricke_neg {X Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (cmPoint : Cl → X) (χ : Cl →* ℂˣ) (φ : X → ℂ) (w : X → X) (σ : Cl ≃ Cl)
    (horbit : ∀ c : Cl, cmPoint (σ c) = w (cmPoint c))
    (hchar : ∀ c : Cl, χ (σ c) = χ c)
    (hfricke : ∀ x : X, φ (w x) = -φ x) :
    globalToricPeriod cmPoint χ φ = 0 ∧
      ‖globalToricPeriod cmPoint χ φ‖ ^ 2 = 0 := by
  have hneg : globalToricPeriod cmPoint χ φ = -globalToricPeriod cmPoint χ φ := by
    calc
      globalToricPeriod cmPoint χ φ
          = ∑ c : Cl, φ (cmPoint (σ c)) * (χ (σ c) : ℂ) :=
            (Equiv.sum_comp σ fun c ↦ φ (cmPoint c) * (χ c : ℂ)).symm
      _ = ∑ c : Cl, (-(φ (cmPoint c) * (χ c : ℂ))) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [horbit c, hfricke (cmPoint c), hchar c, neg_mul]
      _ = -globalToricPeriod cmPoint χ φ := by
            rw [Finset.sum_neg_distrib, globalToricPeriod_def]
  have hz : globalToricPeriod cmPoint χ φ = 0 := by
    have h2 : (2 : ℂ) * globalToricPeriod cmPoint χ φ = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨hz, ?_⟩
  rw [hz, norm_zero, zero_pow two_ne_zero]

/-- Mass-proportional CM orbit identity: if `cmPoint : Cl → X` covers every class $x \in X$ with
multiplicity $w_x \cdot \#\{c : \mathrm{cmPoint}(c) = x\} = \kappa$ (fiber size proportional to
$1 / w_x$), then `grossKernel D cmPoint 1 = κ • 1`, and for every cusp form $\varphi \in
\mathrm{CuspSpace}(D)$, $P_E(\varphi, 1) = 0$. -/
theorem globalToricPeriod_eq_zero_of_cusp_of_weighted_equidist {X Cl : Type*}
    [Fintype X] [DecidableEq X] [CommGroup Cl] [Fintype Cl]
    (D : DefiniteClassSet X) (cmPoint : Cl → X) (κ : ℕ)
    (hequi : ∀ x : X,
      D.stabWeight x * (Finset.univ.filter (fun c ↦ cmPoint c = x)).card = κ) :
    grossKernel D cmPoint 1 = (κ : ℂ) • (1 : X → ℂ) ∧
      ∀ φ ∈ CuspSpace D, globalToricPeriod cmPoint 1 φ = 0 := by
  have hker : grossKernel D cmPoint 1 = (κ : ℂ) • (1 : X → ℂ) := by
    ext x
    rw [grossKernel_def]
    simp only [MonoidHom.one_apply, Units.val_one, star_one, Finset.sum_const, nsmul_eq_mul,
      mul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    exact_mod_cast hequi x
  refine ⟨hker, fun φ hφ ↦ ?_⟩
  rw [← quatPetersson_grossKernel_left D cmPoint 1 φ, hker, quatPetersson_smul_left,
    (mem_cuspSpace_iff D φ).mp hφ, mul_zero]

/-- Explicit order-$5$ Picard orbit on `level11ClassSet` covering class `0` ($w_0 = 3$) twice and
class `1` ($w_1 = 2$) three times ($3 \cdot 2 = 2 \cdot 3 = 6$). -/
def level11EquidistOrbit : Multiplicative (ZMod 5) → Fin 2 :=
  fun g ↦ if (Multiplicative.toAdd g).val < 2 then 0 else 1

/-- Explicit witness at prime level $p = 11$ of mass-proportional orbit vanishing:
`level11EquidistOrbit` covers `level11ClassSet` proportionally to $1 / w_x$ with constant $\kappa =
6$, forcing $P_E(\varphi_{11}, 1) = 0$ even though $\varphi_{11} \ne 0$. -/
theorem globalToricPeriod_level11EquidistOrbit_cuspForm :
    (∀ x : Fin 2,
      level11ClassSet.stabWeight x *
        (Finset.univ.filter (fun c ↦ level11EquidistOrbit c = x)).card = 6) ∧
      globalToricPeriod level11EquidistOrbit 1 level11CuspForm = 0 := by
  have hequi : ∀ x : Fin 2,
      level11ClassSet.stabWeight x *
        (Finset.univ.filter (fun c ↦ level11EquidistOrbit c = x)).card = 6 := by
    rw [Fin.forall_fin_two]
    decide
  refine ⟨hequi, ?_⟩
  exact (globalToricPeriod_eq_zero_of_cusp_of_weighted_equidist
    level11ClassSet level11EquidistOrbit 6 hequi).2
    level11CuspForm level11CuspForm_properties.1

/-- Prime-level $p = 2$ Hurwitz single-class definite quaternion class set ($w_0 = 12$). -/
def primeTwoClassSet : DefiniteClassSet Unit := uniformClassSet Unit 12 (by decide)

/-- Prime-$\ell = 3$ Brandt--Hecke operator of degree $4$ on `primeTwoClassSet`. -/
def primeTwoBrandt3 : BrandtOperator primeTwoClassSet where
  entry _ _ := 4
  deg := 4
  detailed_balance _ _ := rfl
  row_sum _ := by simp

end Automorphic.QuaternionPeriod
