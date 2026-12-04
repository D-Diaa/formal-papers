module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Strong Symplectic Spinor Transfer from $\mathrm{GSp}_4$ to $\mathrm{GL}_4$

Algebraic, representation-theoretic, and $L$-factor foundations for the strong spinor Langlands
transfer from general-type cohomological cuspidal automorphic representations of
$\mathrm{GSp}_4(\mathbb{A}_{\mathbb{Q}})$ to symplectically self-dual cuspidal automorphic
representations of $\mathrm{GL}_4(\mathbb{A}_{\mathbb{Q}})$, following Claus Sorensen
(Ann. of Math. 172, 2010, Theorem B) and Toby Gee and Olivier Taibi (J. Ec. polytech. Math. 6,
2019, Theorem 1.1 and Section 2.5, and J. Inst. Math. Jussieu 18, 2019, Corollary 2.5.4).

Over a commutative ring $R$ or field $K$, this module establishes:
1. **Dual Spinor Torus and Symplectic Similitude Embedding**: the split $4 \times 4$ alternating
   form $J_4$, the similitude relation $g^{\mathsf{T}} J_4 g = c J_4$, the spinor diagonal Satake
   embedding $\mathrm{diag}(a, b, c b^{-1}, c a^{-1})$ for $(a, b, c) \in (R^{\times})^3$ with
   determinant $c^2$, and contragredient self-duality $(g^{\mathsf{T}})^{-1} = c^{-1} J_4 g
   J_4^{-1}$ conjugating the inverse transpose to $c^{-1} g$.
2. **Degree-$4$ Spinor and Degree-$6$ Twisted Exterior-Square Euler Polynomials**: the degree-$4$
   spinor Euler polynomial, its palindromic Hecke expansion $1 - T X + R_2 X^2 - c T X^3 + c^2
   X^4$, its twisted-contragredient functional equation, the $6 \times 6$ exterior-square operator
   on $\Lambda^2(R^4)$ with Newton trace identity and $J_4$-invariant line, and the factorization
   $\Lambda^2(\mathrm{spin}) \otimes \nu^{-1} = \mathbf{1} \oplus \mathrm{std}_5$ with the Weyl
   denominator formula at $X = 1$.
3. **Weyl Group Fiber Rigidity and Endoscopic Pole-Order Dichotomy**: $8$-element hyperoctahedral
   $W(\mathrm{GSp}_4)$-orbit completeness over integral domains, automatic similitude recovery when
   the spinor Hecke trace is nonzero, and the division-free meromorphic germ calculus at $s = 1$
   separating general-type transfers (simple pole of order $1$) from Yoshida lifts $\pi_1 \boxplus
   \pi_2$ (double pole of order $2$), with punctured uniqueness over characteristic-zero fields.
4. **Cohomological Hodge-Tate Weights, Steinberg Monodromy, and Ground Realizations**: strict
   descending regularity $w_0 > w_1 > w_2 > w_3$ and symplectic self-duality $w_0 + w_3 = w_1 +
   w_2 = k_1 + k_2 - 3$ for $(k_1 + k_2 - 3, k_1 - 1, k_2 - 2, 0)$ iff $k_1 \ge k_2 \ge 3$, the
   principal symplectic Jordan block $N_{\mathrm{St}} \in \mathfrak{sp}_4(R)$ commuting up to $q$
   with $\Phi(q, u)$, global-to-local transfer rigidity, and realizations over $\mathbb{Q}$ and
   $\mathbb{Q}[X]$.
-/

@[expose] public section

open Matrix Polynomial

namespace NumberTheory.Automorphic.SpinorGl4Transfr

/-! ### Private Finite-Index Summation, Product, and Extensionality Helpers -/

private theorem fin4_sum_eq {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
private theorem fin4_prod_eq {M : Type*} [CommMonoid M] (f : Fin 4 → M) :
    (∏ i : Fin 4, f i) = f 0 * f 1 * f 2 * f 3 := Fin.prod_univ_four f
private theorem fin6_sum_eq {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := Fin.sum_univ_six f
private theorem fin6_prod_eq {M : Type*} [CommMonoid M] (f : Fin 6 → M) :
    (∏ i : Fin 6, f i) = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := Fin.prod_univ_six f

private theorem vec4_ext {α : Type*} {u v : Fin 4 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v :=
  funext fun ⟨i, hi⟩ => match i, hi with
    | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | _ + 4, hi => absurd hi (by omega)
private theorem vec6_ext {α : Type*} {u v : Fin 6 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5) : u = v :=
  funext fun ⟨i, hi⟩ => match i, hi with
    | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5
    | _ + 6, hi => absurd hi (by omega)
private theorem mat4_ext {α : Type*} {A B : Matrix (Fin 4) (Fin 4) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) (h23 : A 2 3 = B 2 3)
    (h30 : A 3 0 = B 3 0) (h31 : A 3 1 = B 3 1) (h32 : A 3 2 = B 3 2) (h33 : A 3 3 = B 3 3) :
    A = B :=
  Matrix.ext fun i j => congrFun (congrFun
    (vec4_ext (vec4_ext h00 h01 h02 h03) (vec4_ext h10 h11 h12 h13)
      (vec4_ext h20 h21 h22 h23) (vec4_ext h30 h31 h32 h33)) i) j

private theorem mat4_mul_eq {R : Type*} [CommRing R]
    (A B : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, fin4_sum_eq]

/-! ### Unit Inversion Without Division-by-Zero Totalization -/

/-- Multiplicative inverse unit in $R^{\times}$ constructed from `Units` witness fields. -/
def unitInv {R : Type*} [Monoid R] (u : Rˣ) : Rˣ := ⟨u.inv, u.val, u.inv_val, u.val_inv⟩
/-- Underlying ring value of `unitInv u`. -/
@[scoped simp] theorem val_unitInv {R : Type*} [Monoid R] (u : Rˣ) :
    (unitInv u).val = u.inv := rfl
/-- Underlying inverse witness of `unitInv u`. -/
@[scoped simp] theorem inv_unitInv {R : Type*} [Monoid R] (u : Rˣ) :
    (unitInv u).inv = u.val := rfl
/-- Left and right cancellation identities for `unitInv` in $R^{\times}$. -/
theorem unitInv_mul_cancel {R : Type*} [Monoid R] (u : Rˣ) :
    unitInv u * u = 1 ∧ u * unitInv u = 1 := ⟨Units.ext u.inv_val, Units.ext u.val_inv⟩
/-- Double application of `unitInv` is the identity on $R^{\times}$. -/
@[scoped simp] theorem unitInv_unitInv {R : Type*} [Monoid R] (u : Rˣ) :
    unitInv (unitInv u) = u := Units.ext rfl

/-! ### Split Symplectic Form $J_4$, Dual Spinor Torus, and Contragredient Self-Duality -/

/-- Canonical split anti-diagonal $4 \times 4$ alternating symplectic matrix $J_4$ over $R$. -/
def symplecticForm4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
/-- Skew-symmetry $J_4^{\mathsf{T}} = -J_4$ of the split $4 \times 4$ symplectic form. -/
@[scoped simp] theorem symplecticForm4_transpose (R : Type*) [CommRing R] :
    (symplecticForm4 R)ᵀ = -symplecticForm4 R := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [symplecticForm4]
/-- Complex-structure square identity $J_4^2 = -I_4$ over any commutative ring $R$. -/
@[scoped simp] theorem symplecticForm4_sq (R : Type*) [CommRing R] :
    symplecticForm4 R * symplecticForm4 R = -1 := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    rw [mat4_mul_eq]
    simp [symplecticForm4]
/-- Two-sided inverse relation $J_4 (-J_4) = I_4$ and $(-J_4) J_4 = I_4$. -/
theorem symplecticForm4_mul_neg (R : Type*) [CommRing R] :
    symplecticForm4 R * (-symplecticForm4 R) = 1 ∧
      (-symplecticForm4 R) * symplecticForm4 R = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_neg, symplecticForm4_sq, neg_neg]
  · rw [Matrix.neg_mul, symplecticForm4_sq, neg_neg]
/-- Trace of the alternating matrix $J_4$ vanishes identically. -/
@[scoped simp] theorem trace_symplecticForm4 (R : Type*) [CommRing R] :
    (symplecticForm4 R).trace = 0 := by
  rw [Matrix.trace, fin4_sum_eq]
  simp [symplecticForm4]
/-- Determinant of the split $4 \times 4$ symplectic form $J_4$ equals $1$. -/
@[scoped simp] theorem det_symplecticForm4 (R : Type*) [CommRing R] :
    (symplecticForm4 R).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h0 : symplecticForm4 R 0 0 = 0 := rfl
  have h1 : symplecticForm4 R 0 1 = 0 := rfl
  have h2 : symplecticForm4 R 0 2 = 0 := rfl
  have h3 : symplecticForm4 R 0 3 = 1 := rfl
  rw [h0, h1, h2, h3]
  simp only [mul_zero, zero_mul, zero_add, mul_one]
  rw [Matrix.det_fin_three]
  norm_num [symplecticForm4, Fin.succAbove]

/-- Symplectic similitude condition $g^{\mathsf{T}} J_4 g = m J_4$ with multiplier $m \in R$. -/
def IsSymplecticSimilitude {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) (m : R) : Prop :=
  gᵀ * symplecticForm4 R * g = m • symplecticForm4 R
/-- The identity matrix is a symplectic similitude with multiplier $1$. -/
theorem isSymplecticSimilitude_one (R : Type*) [CommRing R] :
    IsSymplecticSimilitude (1 : Matrix (Fin 4) (Fin 4) R) 1 := by
  dsimp [IsSymplecticSimilitude]
  rw [Matrix.transpose_one, one_mul, mul_one, one_smul]
/-- The symplectic form $J_4$ itself is a symplectic similitude with multiplier $1$. -/
theorem isSymplecticSimilitude_form4 (R : Type*) [CommRing R] :
    IsSymplecticSimilitude (symplecticForm4 R) 1 := by
  dsimp [IsSymplecticSimilitude]
  rw [symplecticForm4_transpose, Matrix.mul_assoc, Matrix.neg_mul, symplecticForm4_sq,
    Matrix.mul_neg, Matrix.mul_one, neg_neg, one_smul]
/-- Symplectic similitudes are closed under matrix multiplication with multiplied multipliers. -/
theorem IsSymplecticSimilitude.mul {R : Type*} [CommRing R]
    {g₁ g₂ : Matrix (Fin 4) (Fin 4) R} {m₁ m₂ : R}
    (h₁ : IsSymplecticSimilitude g₁ m₁) (h₂ : IsSymplecticSimilitude g₂ m₂) :
    IsSymplecticSimilitude (g₁ * g₂) (m₁ * m₂) := by
  dsimp [IsSymplecticSimilitude] at h₁ h₂ ⊢
  calc
    (g₁ * g₂)ᵀ * symplecticForm4 R * (g₁ * g₂)
      = g₂ᵀ * (g₁ᵀ * symplecticForm4 R * g₁) * g₂ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = m₁ • (g₂ᵀ * symplecticForm4 R * g₂) := by rw [h₁, Matrix.mul_smul, Matrix.smul_mul]
    _ = (m₁ * m₂) • symplecticForm4 R := by rw [h₂, smul_smul]

/-- Twisted symplectic contragredient operator $c^{-1} J_4 g (-J_4) = c^{-1} J_4 g J_4^{-1}$. -/
def symplecticDual {R : Type*} [CommRing R] (c : Rˣ)
    (g : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  c.inv • (symplecticForm4 R * g * (-symplecticForm4 R))
/-- Right-inverse relation $g^{\mathsf{T}} \cdot \mathrm{symplecticDual}(c, g) = I_4$ for every
symplectic similitude $g$ with unit multiplier $c$. -/
theorem transpose_mul_symplecticDual {R : Type*} [CommRing R] {c : Rˣ}
    {g : Matrix (Fin 4) (Fin 4) R} (hg : IsSymplecticSimilitude g c.val) :
    gᵀ * symplecticDual c g = 1 := by
  dsimp [symplecticDual]
  have hmid : gᵀ * (symplecticForm4 R * g * (-symplecticForm4 R)) =
      (gᵀ * symplecticForm4 R * g) * (-symplecticForm4 R) := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_smul, hmid, hg, Matrix.smul_mul, (symplecticForm4_mul_neg R).1, smul_smul]
  change (c.inv * c.val) • (1 : Matrix (Fin 4) (Fin 4) R) = 1
  rw [c.inv_val, one_smul]
/-- Conjugation identity $J_4 (c^{-1} g) (-J_4) = \mathrm{symplecticDual}(c, g)$ showing that
`symplecticDual c g` is $J_4$-conjugate to $c^{-1} g$. -/
theorem symplecticDual_eq_conj_scale {R : Type*} [CommRing R] (c : Rˣ)
    (g : Matrix (Fin 4) (Fin 4) R) :
    symplecticDual c g = symplecticForm4 R * (c.inv • g) * (-symplecticForm4 R) := by
  dsimp [symplecticDual]
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Diagonal character tuple $(a, b, c b^{-1}, c a^{-1})$ of the dual spinor torus. -/
def spinorWeights {R : Type*} [CommRing R] (a b c : Rˣ) : Fin 4 → R :=
  ![a.val, b.val, c.val * b.inv, c.val * a.inv]
/-- Entry $0$ of `spinorWeights a b c` is $a$. -/
@[scoped simp] theorem spinorWeights_zero {R : Type*} [CommRing R] (a b c : Rˣ) :
    spinorWeights a b c 0 = a.val := rfl
/-- Entry $1$ of `spinorWeights a b c` is $b$. -/
@[scoped simp] theorem spinorWeights_one {R : Type*} [CommRing R] (a b c : Rˣ) :
    spinorWeights a b c 1 = b.val := rfl
/-- Entry $2$ of `spinorWeights a b c` is $c b^{-1}$. -/
@[scoped simp] theorem spinorWeights_two {R : Type*} [CommRing R] (a b c : Rˣ) :
    spinorWeights a b c 2 = c.val * b.inv := rfl
/-- Entry $3$ of `spinorWeights a b c` is $c a^{-1}$. -/
@[scoped simp] theorem spinorWeights_three {R : Type*} [CommRing R] (a b c : Rˣ) :
    spinorWeights a b c 3 = c.val * a.inv := rfl
/-- Opposite symplectic pairings $\lambda_0 \lambda_3 = c$ and $\lambda_1 \lambda_2 = c$. -/
theorem spinorWeights_symplectic_pair {R : Type*} [CommRing R] (a b c : Rˣ) :
    spinorWeights a b c 0 * spinorWeights a b c 3 = c.val ∧
      spinorWeights a b c 1 * spinorWeights a b c 2 = c.val :=
  ⟨by dsimp [spinorWeights]
      linear_combination c.val * a.val_inv,
   by dsimp [spinorWeights]
      linear_combination c.val * b.val_inv⟩

/-- Spinor diagonal matrix $\mathrm{diag}(a, b, c b^{-1}, c a^{-1}) \in \mathrm{M}_4(R)$ embedding
the dual maximal torus of $\mathrm{GSp}_4$ into $\mathrm{GL}_4$. -/
def spinorDiag {R : Type*} [CommRing R] (a b c : Rˣ) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal (spinorWeights a b c)
/-- Inverse diagonal matrix $\mathrm{diag}(a^{-1}, b^{-1}, c^{-1} b, c^{-1} a)$ of `spinorDiag`. -/
def spinorDiagInv {R : Type*} [CommRing R] (a b c : Rˣ) : Matrix (Fin 4) (Fin 4) R :=
  spinorDiag (unitInv a) (unitInv b) (unitInv c)
/-- Evaluation of `spinorDiag` at trivial units $(1, 1, 1)$ yields the $4 \times 4$ identity. -/
@[scoped simp] theorem spinorDiag_one (R : Type*) [CommRing R] :
    spinorDiag (1 : Rˣ) 1 1 = 1 := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [spinorDiag, spinorWeights]
/-- Multiplicativity of the spinor torus embedding $(R^{\times})^3 \to \mathrm{M}_4(R)$. -/
theorem spinorDiag_mul {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : Rˣ) :
    spinorDiag a₁ b₁ c₁ * spinorDiag a₂ b₂ c₂ =
      spinorDiag (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) := by
  dsimp [spinorDiag]
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  refine vec4_ext rfl rfl ?_ ?_
  · change (c₁.val * b₁.inv) * (c₂.val * b₂.inv) = (c₁.val * c₂.val) * (b₂.inv * b₁.inv)
    ring
  · change (c₁.val * a₁.inv) * (c₂.val * a₂.inv) = (c₁.val * c₂.val) * (a₂.inv * a₁.inv)
    ring
/-- Symmetry $(g^{\mathsf{T}} = g)$ of every diagonal spinor matrix `spinorDiag a b c`. -/
@[scoped simp] theorem spinorDiag_transpose {R : Type*} [CommRing R] (a b c : Rˣ) :
    (spinorDiag a b c)ᵀ = spinorDiag a b c := Matrix.diagonal_transpose (spinorWeights a b c)
/-- Two-sided invertibility of `spinorDiag a b c` with inverse `spinorDiagInv a b c`. -/
theorem spinorDiag_mul_inv {R : Type*} [CommRing R] (a b c : Rˣ) :
    spinorDiag a b c * spinorDiagInv a b c = 1 ∧
      spinorDiagInv a b c * spinorDiag a b c = 1 := by
  dsimp [spinorDiagInv]
  rw [spinorDiag_mul, spinorDiag_mul, (unitInv_mul_cancel a).2, (unitInv_mul_cancel b).2,
    (unitInv_mul_cancel c).2, (unitInv_mul_cancel a).1, (unitInv_mul_cancel b).1,
    (unitInv_mul_cancel c).1]
  exact ⟨spinorDiag_one R, spinorDiag_one R⟩
/-- Every `spinorDiag a b c` preserves the split symplectic form $J_4$ with multiplier $c$. -/
theorem isSymplecticSimilitude_spinorDiag {R : Type*} [CommRing R] (a b c : Rˣ) :
    IsSymplecticSimilitude (spinorDiag a b c) c.val := by
  dsimp [IsSymplecticSimilitude, spinorDiag]
  rw [Matrix.diagonal_transpose]
  have ha : a.val * (c.val * a.inv) = c.val := by linear_combination c.val * a.val_inv
  have hb : b.val * (c.val * b.inv) = c.val := by linear_combination c.val * b.val_inv
  simp only [Units.inv_eq_val_inv] at ha hb
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  all_goals simp [symplecticForm4, ha, hb]
/-- Determinant identity $\det(\mathrm{spinorDiag}(a, b, c)) = c^2$. -/
@[scoped simp] theorem det_spinorDiag {R : Type*} [CommRing R] (a b c : Rˣ) :
    (spinorDiag a b c).det = c.val ^ 2 := by
  dsimp [spinorDiag]
  rw [Matrix.det_diagonal, fin4_prod_eq]
  obtain ⟨h03, h12⟩ := spinorWeights_symplectic_pair a b c
  linear_combination (spinorWeights a b c 1 * spinorWeights a b c 2) * h03 + c.val * h12
/-- Contragredient self-duality on the spinor torus: $c^{-1} J_4 \mathrm{spinorDiag}(a, b, c)
(-J_4)$ equals `spinorDiagInv a b c`. -/
theorem symplecticDual_spinorDiag {R : Type*} [CommRing R] (a b c : Rˣ) :
    symplecticDual c (spinorDiag a b c) = spinorDiagInv a b c := by
  have hmul := transpose_mul_symplecticDual (isSymplecticSimilitude_spinorDiag a b c)
  rw [spinorDiag_transpose] at hmul
  calc
    symplecticDual c (spinorDiag a b c)
      = spinorDiagInv a b c * (spinorDiag a b c * symplecticDual c (spinorDiag a b c)) := by
          rw [← Matrix.mul_assoc, (spinorDiag_mul_inv a b c).2, one_mul]
    _ = spinorDiagInv a b c := by rw [hmul, mul_one]

/-! ### $6 \times 6$ Exterior-Square Operator, Newton Trace Formula, and $J_4$-Invariant Line -/

/-- Six pairwise products $(d_0 d_1, d_0 d_2, d_0 d_3, d_1 d_2, d_1 d_3, d_2 d_3)$ on
$\Lambda^2(R^4)$. -/
def extSqWeights {R : Type*} [CommRing R] (d : Fin 4 → R) : Fin 6 → R :=
  ![d 0 * d 1, d 0 * d 2, d 0 * d 3, d 1 * d 2, d 1 * d 3, d 2 * d 3]
/-- Diagonal $6 \times 6$ matrix of $\Lambda^2(\mathrm{diag}(d))$ in the ordered Plucker basis. -/
def extSqDiag {R : Type*} [CommRing R] (d : Fin 4 → R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.diagonal (extSqWeights d)
/-- Twisted $6 \times 6$ exterior-square matrix $c^{-1} \Lambda^2(\mathrm{spinorDiag}(a, b, c))$. -/
def twistedExtDiag {R : Type*} [CommRing R] (a b c : Rˣ) : Matrix (Fin 6) (Fin 6) R :=
  c.inv • extSqDiag (spinorWeights a b c)
/-- Plucker coordinate vector $e_0 \wedge e_3 + e_1 \wedge e_2 \in R^6$ of $J_4$. -/
def symplecticVec6 (R : Type*) [CommRing R] : Fin 6 → R := ![0, 0, 1, 1, 0, 0]
/-- Traceless $5$-dimensional subspace predicate $v_2 + v_3 = 0$ cutting out $\mathrm{std}_5$. -/
def IsStd5Traceless {R : Type*} [CommRing R] (v : Fin 6 → R) : Prop := v 2 + v 3 = 0

/-- Newton exterior-square trace identity $2\,\mathrm{tr}(\Lambda^2 D) = (\mathrm{tr}\,D)^2 -
\mathrm{tr}(D^2)$ for every $4 \times 4$ diagonal matrix. -/
theorem trace_extSqDiag_newton {R : Type*} [CommRing R] (d : Fin 4 → R) :
    2 * (extSqDiag d).trace =
      (Matrix.diagonal d).trace ^ 2 - (Matrix.diagonal d * Matrix.diagonal d).trace := by
  dsimp [extSqDiag]
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal,
    Matrix.trace_diagonal, fin6_sum_eq, fin4_sum_eq, fin4_sum_eq]
  change 2 * (d 0 * d 1 + d 0 * d 2 + d 0 * d 3 + d 1 * d 2 + d 1 * d 3 + d 2 * d 3) =
    (d 0 + d 1 + d 2 + d 3) ^ 2 - (d 0 * d 0 + d 1 * d 1 + d 2 * d 2 + d 3 * d 3)
  ring
/-- Determinant of $\Lambda^2(\mathrm{diag}(d))$ equals $(\det \mathrm{diag}(d))^3$. -/
theorem det_extSqDiag {R : Type*} [CommRing R] (d : Fin 4 → R) :
    (extSqDiag d).det = (Matrix.diagonal d).det ^ 3 := by
  dsimp [extSqDiag]
  rw [Matrix.det_diagonal, Matrix.det_diagonal, fin6_prod_eq, fin4_prod_eq]
  change (d 0 * d 1) * (d 0 * d 2) * (d 0 * d 3) * (d 1 * d 2) * (d 1 * d 3) * (d 2 * d 3) =
    (d 0 * d 1 * d 2 * d 3) ^ 3
  ring
/-- Diagonal entries of `twistedExtDiag a b c`: coordinates $2$ and $3$ equal $1$, while $0$ and
$5$ give the long $\mathrm{SO}_5$ weights. -/
theorem twistedExtDiag_diag_entries {R : Type*} [CommRing R] (a b c : Rˣ) :
    twistedExtDiag a b c 2 2 = 1 ∧ twistedExtDiag a b c 3 3 = 1 ∧
      twistedExtDiag a b c 0 0 = c.inv * (a.val * b.val) ∧
      twistedExtDiag a b c 5 5 = c.val * a.inv * b.inv := by
  obtain ⟨h03, h12⟩ := spinorWeights_symplectic_pair a b c
  refine ⟨?_, ?_, rfl, ?_⟩
  · change c.inv * (spinorWeights a b c 0 * spinorWeights a b c 3) = 1
    rw [h03, c.inv_val]
  · change c.inv * (spinorWeights a b c 1 * spinorWeights a b c 2) = 1
    rw [h12, c.inv_val]
  · change c.inv * ((c.val * b.inv) * (c.val * a.inv)) = c.val * a.inv * b.inv
    linear_combination (c.val * a.inv * b.inv) * c.inv_val
/-- Unimodularity $\det(\mathrm{twistedExtDiag}(a, b, c)) = 1$ in $\mathrm{GL}_6(R)$. -/
@[scoped simp] theorem det_twistedExtDiag {R : Type*} [CommRing R] (a b c : Rˣ) :
    (twistedExtDiag a b c).det = 1 := by
  dsimp [twistedExtDiag]
  rw [Matrix.det_smul, Fintype.card_fin, det_extSqDiag]
  have hdet : (Matrix.diagonal (spinorWeights a b c)).det = c.val ^ 2 := det_spinorDiag a b c
  rw [hdet]
  calc
    c.inv ^ 6 * (c.val ^ 2) ^ 3 = (c.inv * c.val) ^ 6 := by ring
    _ = 1 := by rw [c.inv_val, one_pow]
private theorem mulVec_twistedExtDiag_apply {R : Type*} [CommRing R] (a b c : Rˣ)
    (v : Fin 6 → R) (i : Fin 6) :
    (twistedExtDiag a b c *ᵥ v) i = twistedExtDiag a b c i i * v i := by
  have hlhs : (twistedExtDiag a b c *ᵥ v) i =
      c.inv * (extSqWeights (spinorWeights a b c) i * v i) := by
    dsimp [twistedExtDiag, extSqDiag]
    rw [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
  have hrhs : twistedExtDiag a b c i i = c.inv * extSqWeights (spinorWeights a b c) i := by
    simp [twistedExtDiag, extSqDiag]
  rw [hlhs, hrhs, mul_assoc]
/-- The symplectic Plucker vector $e_0 \wedge e_3 + e_1 \wedge e_2$ is fixed pointwise by
`twistedExtDiag a b c`. -/
theorem twistedExtDiag_fixes_symplecticVec6 {R : Type*} [CommRing R] (a b c : Rˣ) :
    twistedExtDiag a b c *ᵥ symplecticVec6 R = symplecticVec6 R := by
  obtain ⟨h2, h3, _, _⟩ := twistedExtDiag_diag_entries a b c
  refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [mulVec_twistedExtDiag_apply]
  all_goals simp [symplecticVec6, h2, h3]
/-- The anti-symmetric vector $e_0 \wedge e_3 - e_1 \wedge e_2$ lies in `IsStd5Traceless`. -/
theorem isStd5Traceless_antiSymVec (R : Type*) [CommRing R] :
    IsStd5Traceless (![(0 : R), 0, 1, -1, 0, 0]) := by
  dsimp [IsStd5Traceless]
  ring
/-- The $5$-dimensional subspace `IsStd5Traceless` is invariant under `twistedExtDiag a b c`. -/
theorem IsStd5Traceless.twistedExtDiag_mulVec {R : Type*} [CommRing R] (a b c : Rˣ)
    {v : Fin 6 → R} (hv : IsStd5Traceless v) :
    IsStd5Traceless (twistedExtDiag a b c *ᵥ v) := by
  obtain ⟨h2, h3, _, _⟩ := twistedExtDiag_diag_entries a b c
  dsimp [IsStd5Traceless] at hv ⊢
  rw [mulVec_twistedExtDiag_apply, mulVec_twistedExtDiag_apply, h2, h3, one_mul, one_mul]
  exact hv

/-! ### Degree-$4$ Spinor and Degree-$6$ Twisted Exterior-Square Euler Polynomials -/

/-- Linear spinor Hecke eigenvalue $T = a + b + c b^{-1} + c a^{-1}$. -/
def spinorTrace {R : Type*} [CommRing R] (a b c : Rˣ) : R :=
  a.val + b.val + c.val * b.inv + c.val * a.inv
/-- Quadratic spinor Hecke eigenvalue $R_2$ of `spinorDiag a b c`. -/
def spinorQuad {R : Type*} [CommRing R] (a b c : Rˣ) : R :=
  a.val * b.val + a.val * c.val * b.inv + b.val * c.val * a.inv + 2 * c.val +
    c.val ^ 2 * a.inv * b.inv
/-- Matrix trace of `spinorDiag a b c` equals `spinorTrace a b c`. -/
theorem trace_spinorDiag_eq {R : Type*} [CommRing R] (a b c : Rˣ) :
    (spinorDiag a b c).trace = spinorTrace a b c := by
  dsimp [spinorDiag]
  rw [Matrix.trace_diagonal, fin4_sum_eq]
  rfl
/-- Plucker coordinate $2$ of `spinorWeights a b c` equals $c$, and the matrix trace of
$\Lambda^2(\mathrm{spinorDiag}(a, b, c))$ equals `spinorQuad a b c`. -/
theorem trace_extSqDiag_spinor {R : Type*} [CommRing R] (a b c : Rˣ) :
    extSqWeights (spinorWeights a b c) 2 = c.val ∧
      (extSqDiag (spinorWeights a b c)).trace = spinorQuad a b c := by
  obtain ⟨h03, h12⟩ := spinorWeights_symplectic_pair a b c
  refine ⟨h03, ?_⟩
  dsimp [extSqDiag]
  rw [Matrix.trace_diagonal, fin6_sum_eq]
  change (a.val * b.val) + (a.val * (c.val * b.inv)) +
      (spinorWeights a b c 0 * spinorWeights a b c 3) +
      (spinorWeights a b c 1 * spinorWeights a b c 2) +
      (b.val * (c.val * a.inv)) + ((c.val * b.inv) * (c.val * a.inv)) = spinorQuad a b c
  rw [h03, h12]
  dsimp [spinorQuad]
  ring

/-- Local degree-$4$ spinor Euler polynomial
$(1 - a X)(1 - b X)(1 - c b^{-1} X)(1 - c a^{-1} X) \in R[X]$. -/
noncomputable def spinorPoly {R : Type*} [CommRing R] (a b c : Rˣ) : Polynomial R :=
  (1 - C a.val * X) * (1 - C b.val * X) *
    (1 - C (c.val * b.inv) * X) * (1 - C (c.val * a.inv) * X)
/-- Dual contragredient degree-$4$ spinor Euler polynomial for $(a^{-1}, b^{-1}, c^{-1})$. -/
noncomputable def spinorDualPoly {R : Type*} [CommRing R] (a b c : Rˣ) : Polynomial R :=
  spinorPoly (unitInv a) (unitInv b) (unitInv c)
/-- Constant-term normalization `(spinorPoly a b c).eval 0 = 1`. -/
@[scoped simp] theorem spinorPoly_eval_zero {R : Type*} [CommRing R] (a b c : Rˣ) :
    (spinorPoly a b c).eval 0 = 1 := by simp [spinorPoly]
/-- Characteristic determinant identity $\det(I_4 - X \cdot \mathrm{spinorDiag}(a, b, c)) =
\mathrm{spinorPoly}(a, b, c)$ in $R[X]$. -/
theorem det_char_spinorDiag {R : Type*} [CommRing R] (a b c : Rˣ) :
    ((1 : Matrix (Fin 4) (Fin 4) (Polynomial R)) -
      (X : Polynomial R) • (spinorDiag a b c).map (C : R →+* Polynomial R)).det =
      spinorPoly a b c := by
  have hdiag : (1 : Matrix (Fin 4) (Fin 4) (Polynomial R)) -
      (X : Polynomial R) • (spinorDiag a b c).map (C : R →+* Polynomial R) =
      Matrix.diagonal (fun i => 1 - C (spinorWeights a b c i) * X) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [spinorDiag, mul_comm X]
    · simp [spinorDiag, hij]
  rw [hdiag, Matrix.det_diagonal, fin4_prod_eq]
  rfl

private theorem quad_spinor_factor {R : Type*} [CommRing R] (u c : Rˣ) :
    (1 - C u.val * X) * (1 - C (c.val * u.inv) * X) =
      1 - C (u.val + c.val * u.inv) * X + C c.val * X ^ 2 := by
  have huc : u.val * (c.val * u.inv) = c.val := by linear_combination c.val * u.val_inv
  calc
    (1 - C u.val * X) * (1 - C (c.val * u.inv) * X)
      = 1 - (C u.val + C (c.val * u.inv)) * X + (C u.val * C (c.val * u.inv)) * X ^ 2 := by ring
    _ = 1 - C (u.val + c.val * u.inv) * X + C c.val * X ^ 2 := by rw [← C_add, ← C_mul, huc]

/-- Exact palindromic Hecke polynomial expansion
$\mathrm{spinorPoly}(a, b, c) = 1 - T X + R_2 X^2 - c T X^3 + c^2 X^4$. -/
theorem spinorPoly_hecke_expansion {R : Type*} [CommRing R] (a b c : Rˣ) :
    spinorPoly a b c =
      1 - C (spinorTrace a b c) * X + C (spinorQuad a b c) * X ^ 2 -
        C (c.val * spinorTrace a b c) * X ^ 3 + C (c.val ^ 2) * X ^ 4 := by
  calc
    spinorPoly a b c
      = ((1 - C a.val * X) * (1 - C (c.val * a.inv) * X)) *
          ((1 - C b.val * X) * (1 - C (c.val * b.inv) * X)) := by
          dsimp [spinorPoly]
          ring
    _ = (1 - C (a.val + c.val * a.inv) * X + C c.val * X ^ 2) *
          (1 - C (b.val + c.val * b.inv) * X + C c.val * X ^ 2) := by
          rw [quad_spinor_factor a c, quad_spinor_factor b c]
    _ = 1 - C (spinorTrace a b c) * X + C (spinorQuad a b c) * X ^ 2 -
          C (c.val * spinorTrace a b c) * X ^ 3 + C (c.val ^ 2) * X ^ 4 := by
          dsimp [spinorTrace, spinorQuad]
          simp only [map_add, map_mul, map_pow, map_ofNat]
          ring
/-- Degree-$1$, degree-$2$, degree-$3$, and degree-$4$ coefficients of `spinorPoly a b c`. -/
theorem spinorPoly_coeffs {R : Type*} [CommRing R] (a b c : Rˣ) :
    (spinorPoly a b c).coeff 1 = -spinorTrace a b c ∧
      (spinorPoly a b c).coeff 2 = spinorQuad a b c ∧
      (spinorPoly a b c).coeff 3 = -(c.val * spinorTrace a b c) ∧
      (spinorPoly a b c).coeff 4 = c.val ^ 2 := by
  rw [spinorPoly_hecke_expansion]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
    simp
/-- Twisted-contragredient identity `(spinorDualPoly a b c).comp (C c * X) = spinorPoly a b c`
expressing symplectic self-duality $\widetilde{\Pi} \simeq \omega^{-1} \otimes \Pi$. -/
theorem spinorDualPoly_comp_scale {R : Type*} [CommRing R] (a b c : Rˣ) :
    (spinorDualPoly a b c).comp (C c.val * X) = spinorPoly a b c := by
  unfold spinorDualPoly spinorPoly
  rw [val_unitInv, val_unitInv, val_unitInv, inv_unitInv, inv_unitInv]
  simp only [sub_comp, mul_comp, one_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]
  have hc1 : c.inv * a.val * c.val = a.val := by linear_combination a.val * c.inv_val
  have hc2 : c.inv * b.val * c.val = b.val := by linear_combination b.val * c.inv_val
  rw [hc1, hc2, mul_comm a.inv c.val, mul_comm b.inv c.val]
  ring
/-- Reciprocal functional equation $c^2 u^4 P_{\mathrm{spin}}(a, b, c)(c^{-1} u^{-1}) =
P_{\mathrm{spin}}(a, b, c)(u)$ for every unit $u \in R^{\times}$. -/
theorem spinorPoly_reciprocal_eval {R : Type*} [CommRing R] (a b c u : Rˣ) :
    c.val ^ 2 * u.val ^ 4 * (spinorPoly a b c).eval (c.inv * u.inv) =
      (spinorPoly a b c).eval u.val := by
  dsimp [spinorPoly]
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X]
  have f1 : (c.val * a.inv * u.val) * (1 - a.val * (c.inv * u.inv)) =
      -(1 - c.val * a.inv * u.val) := by
    linear_combination -(c.val * c.inv * u.val * u.inv) * a.val_inv -
      (u.val * u.inv) * c.val_inv - u.val_inv
  have f2 : (c.val * b.inv * u.val) * (1 - b.val * (c.inv * u.inv)) =
      -(1 - c.val * b.inv * u.val) := by
    linear_combination -(c.val * c.inv * u.val * u.inv) * b.val_inv -
      (u.val * u.inv) * c.val_inv - u.val_inv
  have f3 : (b.val * u.val) * (1 - c.val * b.inv * (c.inv * u.inv)) = -(1 - b.val * u.val) := by
    linear_combination -(b.val * b.inv * u.val * u.inv) * c.val_inv -
      (u.val * u.inv) * b.val_inv - u.val_inv
  have f4 : (a.val * u.val) * (1 - c.val * a.inv * (c.inv * u.inv)) = -(1 - a.val * u.val) := by
    linear_combination -(a.val * a.inv * u.val * u.inv) * c.val_inv -
      (u.val * u.inv) * a.val_inv - u.val_inv
  have hprod : (c.val * a.inv * u.val) * (c.val * b.inv * u.val) *
      (b.val * u.val) * (a.val * u.val) = c.val ^ 2 * u.val ^ 4 := by
    linear_combination (c.val ^ 2 * u.val ^ 4 * b.val * b.inv) * a.val_inv +
      (c.val ^ 2 * u.val ^ 4) * b.val_inv
  calc
    c.val ^ 2 * u.val ^ 4 *
        ((1 - a.val * (c.inv * u.inv)) * (1 - b.val * (c.inv * u.inv)) *
          (1 - c.val * b.inv * (c.inv * u.inv)) * (1 - c.val * a.inv * (c.inv * u.inv)))
      = ((c.val * a.inv * u.val) * (1 - a.val * (c.inv * u.inv))) *
          ((c.val * b.inv * u.val) * (1 - b.val * (c.inv * u.inv))) *
          ((b.val * u.val) * (1 - c.val * b.inv * (c.inv * u.inv))) *
          ((a.val * u.val) * (1 - c.val * a.inv * (c.inv * u.inv))) := by
          rw [← hprod]
          ring
    _ = (1 - a.val * u.val) * (1 - b.val * u.val) *
          (1 - c.val * b.inv * u.val) * (1 - c.val * a.inv * u.val) := by
          rw [f1, f2, f3, f4]
          ring

/-- Nonzero-root degree-$4$ factor of the $5$-dimensional $\mathrm{SO}_5$ standard polynomial. -/
noncomputable def std5RootPoly {R : Type*} [CommRing R] (a b c : Rˣ) : Polynomial R :=
  (1 - C (a.val * b.val * c.inv) * X) * (1 - C (a.val * b.inv) * X) *
    (1 - C (a.inv * b.val) * X) * (1 - C (c.val * a.inv * b.inv) * X)
/-- Degree-$5$ standard Euler polynomial $(1 - X) \cdot \mathrm{std5RootPoly}(a, b, c)$ of
$\mathrm{PGSp}_4 \simeq \mathrm{SO}_5$. -/
noncomputable def std5Poly {R : Type*} [CommRing R] (a b c : Rˣ) : Polynomial R :=
  (1 - X) * std5RootPoly a b c
/-- Degree-$6$ twisted exterior-square Euler polynomial defined directly as the product over the
six twisted exterior-square weights. -/
noncomputable def twistedExtPoly {R : Type*} [CommRing R] (a b c : Rˣ) : Polynomial R :=
  ∏ i : Fin 6, (1 - C (c.inv * extSqWeights (spinorWeights a b c) i) * X)
/-- Constant-term evaluations at $X = 0$ equal $1$. -/
@[scoped simp] theorem std5Poly_eval_zero {R : Type*} [CommRing R] (a b c : Rˣ) :
    (std5RootPoly a b c).eval 0 = 1 ∧ (std5Poly a b c).eval 0 = 1 ∧
      (twistedExtPoly a b c).eval 0 = 1 := by
  refine ⟨by simp [std5RootPoly], by simp [std5Poly, std5RootPoly], ?_⟩
  dsimp [twistedExtPoly]
  rw [fin6_prod_eq]
  simp
/-- Characteristic determinant identity $\det(I_6 - X \cdot \mathrm{twistedExtDiag}(a, b, c)) =
\mathrm{twistedExtPoly}(a, b, c)$ in $R[X]$. -/
theorem det_char_twistedExtDiag {R : Type*} [CommRing R] (a b c : Rˣ) :
    ((1 : Matrix (Fin 6) (Fin 6) (Polynomial R)) -
      (X : Polynomial R) • (twistedExtDiag a b c).map (C : R →+* Polynomial R)).det =
      twistedExtPoly a b c := by
  have hdiag : (1 : Matrix (Fin 6) (Fin 6) (Polynomial R)) -
      (X : Polynomial R) • (twistedExtDiag a b c).map (C : R →+* Polynomial R) =
      Matrix.diagonal (fun i => 1 - C (c.inv * extSqWeights (spinorWeights a b c) i) * X) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [twistedExtDiag, extSqDiag, mul_comm X]
    · simp [twistedExtDiag, extSqDiag, hij]
  rw [hdiag, Matrix.det_diagonal]
  rfl
/-- Canonical exterior-square decomposition factorization
`twistedExtPoly a b c = (1 - X) * std5Poly a b c` in $R[X]$. -/
theorem twistedExtPoly_eq_mul_std5 {R : Type*} [CommRing R] (a b c : Rˣ) :
    twistedExtPoly a b c = (1 - X) * std5Poly a b c := by
  obtain ⟨h2, h3, _, h5⟩ := twistedExtDiag_diag_entries a b c
  unfold twistedExtPoly std5Poly std5RootPoly
  rw [fin6_prod_eq]
  have hw0 : c.inv * extSqWeights (spinorWeights a b c) 0 = a.val * b.val * c.inv := by
    change c.inv * (a.val * b.val) = a.val * b.val * c.inv
    ring
  have hw1 : c.inv * extSqWeights (spinorWeights a b c) 1 = a.val * b.inv := by
    change c.inv * (a.val * (c.val * b.inv)) = a.val * b.inv
    linear_combination (a.val * b.inv) * c.inv_val
  have hw4 : c.inv * extSqWeights (spinorWeights a b c) 4 = a.inv * b.val := by
    change c.inv * (b.val * (c.val * a.inv)) = a.inv * b.val
    linear_combination (a.inv * b.val) * c.inv_val
  change (1 - C (c.inv * extSqWeights (spinorWeights a b c) 0) * X) *
      (1 - C (c.inv * extSqWeights (spinorWeights a b c) 1) * X) *
      (1 - C (twistedExtDiag a b c 2 2) * X) * (1 - C (twistedExtDiag a b c 3 3) * X) *
      (1 - C (c.inv * extSqWeights (spinorWeights a b c) 4) * X) *
      (1 - C (twistedExtDiag a b c 5 5) * X) = _
  rw [hw0, hw1, h2, h3, hw4, h5]
  simp only [C_1, one_mul]
  ring
/-- Divisibility `(1 - X) ∣ twistedExtPoly a b c` encoding the trivial summand $\mathbf{1}$. -/
theorem one_sub_X_dvd_twistedExtPoly {R : Type*} [CommRing R] (a b c : Rˣ) :
    (1 - X) ∣ twistedExtPoly a b c := ⟨std5Poly a b c, twistedExtPoly_eq_mul_std5 a b c⟩
/-- Central-scaling invariance `std5Poly (t * a) (t * b) (t * t * c) = std5Poly a b c`, proving
descent of $\mathrm{std}_5$ to $\mathrm{PGSp}_4 \simeq \mathrm{SO}_5$. -/
theorem std5Poly_central_scale {R : Type*} [CommRing R] (t a b c : Rˣ) :
    std5Poly (t * a) (t * b) (t * t * c) = std5Poly a b c := by
  unfold std5Poly std5RootPoly
  have h1 : (t * a).val * (t * b).val * (t * t * c).inv = a.val * b.val * c.inv := by
    change (t.val * a.val) * (t.val * b.val) * (c.inv * (t.inv * t.inv)) = a.val * b.val * c.inv
    linear_combination (a.val * b.val * c.inv * (t.val * t.inv + 1)) * t.val_inv
  have h2 : (t * a).val * (t * b).inv = a.val * b.inv := by
    change (t.val * a.val) * (b.inv * t.inv) = a.val * b.inv
    linear_combination (a.val * b.inv) * t.val_inv
  have h3 : (t * a).inv * (t * b).val = a.inv * b.val := by
    change (a.inv * t.inv) * (t.val * b.val) = a.inv * b.val
    linear_combination (a.inv * b.val) * t.inv_val
  have h4 : (t * t * c).val * (t * a).inv * (t * b).inv = c.val * a.inv * b.inv := by
    change (t.val * t.val * c.val) * (a.inv * t.inv) * (b.inv * t.inv) = c.val * a.inv * b.inv
    linear_combination (c.val * a.inv * b.inv * (t.val * t.inv + 1)) * t.val_inv
  rw [h1, h2, h3, h4]
/-- Weyl denominator evaluation identity at $X = 1$:
`(a ^ 2 * b ^ 2 * c) * (std5RootPoly a b c).eval 1 = (a - b) ^ 2 * (a * b - c) ^ 2`. -/
theorem std5RootPoly_eval_one_weyl {R : Type*} [CommRing R] (a b c : Rˣ) :
    (a.val ^ 2 * b.val ^ 2 * c.val) * (std5RootPoly a b c).eval 1 =
      (a.val - b.val) ^ 2 * (a.val * b.val - c.val) ^ 2 := by
  dsimp [std5RootPoly]
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_one]
  calc
    (a.val ^ 2 * b.val ^ 2 * c.val) * ((1 - a.val * b.val * c.inv) * (1 - a.val * b.inv) *
        (1 - a.inv * b.val) * (1 - c.val * a.inv * b.inv))
      = (c.val - a.val * b.val * (c.val * c.inv)) * (b.val - a.val * (b.val * b.inv)) *
          (a.val - (a.val * a.inv) * b.val) *
          (a.val * b.val - c.val * (a.val * a.inv) * (b.val * b.inv)) := by ring
    _ = (a.val - b.val) ^ 2 * (a.val * b.val - c.val) ^ 2 := by
          rw [a.val_inv, b.val_inv, c.val_inv]
          ring
/-- Over an integral domain, `(std5RootPoly a b c).eval 1 ≠ 0` iff $a \neq b$ and $a b \neq c$. -/
theorem std5RootPoly_eval_one_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] (a b c : Rˣ) :
    (std5RootPoly a b c).eval 1 ≠ 0 ↔ a.val ≠ b.val ∧ a.val * b.val ≠ c.val := by
  have hunit : a.val ^ 2 * b.val ^ 2 * c.val ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 a.ne_zero) (pow_ne_zero 2 b.ne_zero)) c.ne_zero
  have hweyl := std5RootPoly_eval_one_weyl a b c
  constructor
  · intro hne
    have hrhs : (a.val - b.val) ^ 2 * (a.val * b.val - c.val) ^ 2 ≠ 0 :=
      hweyl ▸ mul_ne_zero hunit hne
    exact ⟨fun hab => hrhs (by rw [hab, sub_self, zero_pow two_ne_zero, zero_mul]),
      fun habc => hrhs (by rw [habc, sub_self, zero_pow two_ne_zero, mul_zero])⟩
  · rintro ⟨hab, habc⟩ hzero
    have hrhs : (a.val - b.val) ^ 2 * (a.val * b.val - c.val) ^ 2 = 0 := by
      rw [← hweyl, hzero, mul_zero]
    exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hab))
      (pow_ne_zero 2 (sub_ne_zero.mpr habc)) hrhs

/-! ### Bundled Spinor Satake Parameters and $W(\mathrm{GSp}_4)$-Orbit Completeness -/

/-- Pure-data Satake parameter $(a, b, c) \in (R^{\times})^3$ of $\widehat{T}(\mathrm{GSp}_4)$. -/
structure SpinorParam (R : Type*) [CommRing R] where
  /-- First spinor character coordinate $a \in R^{\times}$. -/
  alpha : Rˣ
  /-- Second spinor character coordinate $b \in R^{\times}$. -/
  beta : Rˣ
  /-- Similitude multiplier coordinate $c \in R^{\times}$. -/
  similitude : Rˣ
/-- Extensionality for `SpinorParam R`. -/
@[scoped ext] theorem SpinorParam.ext {R : Type*} [CommRing R] {p₁ p₂ : SpinorParam R}
    (ha : p₁.alpha = p₂.alpha) (hb : p₁.beta = p₂.beta) (hc : p₁.similitude = p₂.similitude) :
    p₁ = p₂ := by
  cases p₁
  cases p₂
  congr
/-- Trivial Satake parameter $(1, 1, 1)$ on `SpinorParam R`. -/
scoped instance instOneSpinor (R : Type*) [CommRing R] : One (SpinorParam R) := ⟨⟨1, 1, 1⟩⟩
/-- Coordinatewise multiplication on `SpinorParam R`. -/
scoped instance instMulSpinor (R : Type*) [CommRing R] : Mul (SpinorParam R) :=
  ⟨fun p₁ p₂ => ⟨p₁.alpha * p₂.alpha, p₁.beta * p₂.beta, p₁.similitude * p₂.similitude⟩⟩
/-- Default inhabited instance on `SpinorParam R` at $(1, 1, 1)$. -/
scoped instance instInhabitedSpinor (R : Type*) [CommRing R] : Inhabited (SpinorParam R) := ⟨1⟩
/-- Embedded $4 \times 4$ diagonal matrix of `p : SpinorParam R`. -/
def SpinorParam.toMatrix {R : Type*} [CommRing R] (p : SpinorParam R) : Matrix (Fin 4) (Fin 4) R :=
  spinorDiag p.alpha p.beta p.similitude
/-- Local degree-$4$ spinor Euler polynomial of `p : SpinorParam R`. -/
noncomputable def SpinorParam.eulerPoly {R : Type*} [CommRing R] (p : SpinorParam R) :
    Polynomial R := spinorPoly p.alpha p.beta p.similitude
/-- Local degree-$5$ $\mathrm{PGSp}_4$ standard Euler polynomial of `p : SpinorParam R`. -/
noncomputable def SpinorParam.std5 {R : Type*} [CommRing R] (p : SpinorParam R) : Polynomial R :=
  std5Poly p.alpha p.beta p.similitude
/-- Local degree-$6$ twisted exterior-square Euler polynomial of `p : SpinorParam R`. -/
noncomputable def SpinorParam.extSq {R : Type*} [CommRing R] (p : SpinorParam R) : Polynomial R :=
  twistedExtPoly p.alpha p.beta p.similitude
/-- Character twist $\chi \otimes p = (\chi a, \chi b, \chi^2 c)$ on `SpinorParam R`. -/
def SpinorParam.twist {R : Type*} [CommRing R] (χ : Rˣ) (p : SpinorParam R) : SpinorParam R :=
  ⟨χ * p.alpha, χ * p.beta, χ * χ * p.similitude⟩
/-- Yoshida endoscopic parameter lifting two $\mathrm{GL}_2$ parameters of central character $c$. -/
def yoshidaParam {R : Type*} [CommRing R] (a₁ a₂ c : Rˣ) : SpinorParam R := ⟨a₁, a₂, c⟩
/-- Weyl transposition $s_0 : (a, b, c) \mapsto (b, a, c)$ in $W(\mathrm{GSp}_4)$. -/
def weylSwap {R : Type*} [CommRing R] (p : SpinorParam R) : SpinorParam R :=
  ⟨p.beta, p.alpha, p.similitude⟩
/-- First Siegel reflection $s_1 : (a, b, c) \mapsto (c a^{-1}, b, c)$ in $W(\mathrm{GSp}_4)$. -/
def weylFlipFirst {R : Type*} [CommRing R] (p : SpinorParam R) : SpinorParam R :=
  ⟨p.similitude * unitInv p.alpha, p.beta, p.similitude⟩
/-- Second Siegel reflection $s_2 : (a, b, c) \mapsto (a, c b^{-1}, c)$ in $W(\mathrm{GSp}_4)$. -/
def weylFlipSecond {R : Type*} [CommRing R] (p : SpinorParam R) : SpinorParam R :=
  ⟨p.alpha, p.similitude * unitInv p.beta, p.similitude⟩
/-- Matrix multiplicativity and unit normalization for `SpinorParam.toMatrix`. -/
theorem SpinorParam.toMatrix_mul_and_one {R : Type*} [CommRing R] (p₁ p₂ : SpinorParam R) :
    (1 : SpinorParam R).toMatrix = 1 ∧ (p₁ * p₂).toMatrix = p₁.toMatrix * p₂.toMatrix :=
  ⟨spinorDiag_one R, (spinorDiag_mul p₁.alpha p₁.beta p₁.similitude
    p₂.alpha p₂.beta p₂.similitude).symm⟩
/-- Character-twist equivariance of `toMatrix` and invariance of `std5` and `extSq`. -/
theorem SpinorParam.twist_invariants {R : Type*} [CommRing R] (χ : Rˣ) (p : SpinorParam R) :
    (SpinorParam.twist χ p).toMatrix = χ.val • p.toMatrix ∧
      (SpinorParam.twist χ p).std5 = p.std5 ∧ (SpinorParam.twist χ p).extSq = p.extSq := by
  refine ⟨?_, std5Poly_central_scale χ p.alpha p.beta p.similitude, ?_⟩
  · dsimp [SpinorParam.twist, SpinorParam.toMatrix, spinorDiag]
    rw [← Matrix.diagonal_smul]
    congr 1
    refine vec4_ext rfl rfl ?_ ?_
    · change (χ.val * χ.val * p.similitude.val) * (p.beta.inv * χ.inv) =
        χ.val * (p.similitude.val * p.beta.inv)
      linear_combination (χ.val * p.similitude.val * p.beta.inv) * χ.val_inv
    · change (χ.val * χ.val * p.similitude.val) * (p.alpha.inv * χ.inv) =
        χ.val * (p.similitude.val * p.alpha.inv)
      linear_combination (χ.val * p.similitude.val * p.alpha.inv) * χ.val_inv
  · dsimp [SpinorParam.extSq]
    rw [twistedExtPoly_eq_mul_std5, twistedExtPoly_eq_mul_std5]
    exact congrArg ((1 - X) * ·) (std5Poly_central_scale χ p.alpha p.beta p.similitude)
/-- For a Yoshida parameter $(a_1, a_2, c)$, its spinor Euler polynomial splits as the product of
the two constituent $\mathrm{GL}_2$ Euler polynomials. -/
theorem yoshidaParam_eulerPoly_splits {R : Type*} [CommRing R] (a₁ a₂ c : Rˣ) :
    (yoshidaParam a₁ a₂ c).eulerPoly =
      ((1 - C a₁.val * X) * (1 - C (c.val * a₁.inv) * X)) *
        ((1 - C a₂.val * X) * (1 - C (c.val * a₂.inv) * X)) := by
  dsimp [yoshidaParam, SpinorParam.eulerPoly, spinorPoly]
  ring
/-- Involutive identities $s_0^2 = s_1^2 = s_2^2 = \mathrm{id}$ for the generators of
$W(\mathrm{GSp}_4)$. -/
theorem weylGenerators_involutive {R : Type*} [CommRing R] (p : SpinorParam R) :
    weylSwap (weylSwap p) = p ∧
      weylFlipFirst (weylFlipFirst p) = p ∧ weylFlipSecond (weylFlipSecond p) = p := by
  refine ⟨SpinorParam.ext rfl rfl rfl, SpinorParam.ext (Units.ext ?_) rfl rfl,
    SpinorParam.ext rfl (Units.ext ?_) rfl⟩
  · change p.similitude.val * (p.alpha.val * p.similitude.inv) = p.alpha.val
    linear_combination p.alpha.val * p.similitude.val_inv
  · change p.similitude.val * (p.beta.val * p.similitude.inv) = p.beta.val
    linear_combination p.beta.val * p.similitude.val_inv
/-- Invariance of `SpinorParam.eulerPoly` under all three generators of $W(\mathrm{GSp}_4)$. -/
theorem weylGenerators_eulerPoly_eq {R : Type*} [CommRing R] (p : SpinorParam R) :
    (weylSwap p).eulerPoly = p.eulerPoly ∧
      (weylFlipFirst p).eulerPoly = p.eulerPoly ∧
      (weylFlipSecond p).eulerPoly = p.eulerPoly := by
  have hswap : ∀ q : SpinorParam R, (weylSwap q).eulerPoly = q.eulerPoly := fun q => by
    unfold weylSwap SpinorParam.eulerPoly spinorPoly
    ring
  have hflip2 : ∀ q : SpinorParam R, (weylFlipSecond q).eulerPoly = q.eulerPoly := fun q => by
    unfold weylFlipSecond SpinorParam.eulerPoly spinorPoly
    have h1 : (weylFlipSecond q).similitude.val * (q.similitude * unitInv q.beta).inv =
        q.beta.val := by
      change q.similitude.val * (q.beta.val * q.similitude.inv) = q.beta.val
      linear_combination q.beta.val * q.similitude.val_inv
    have h2 : (q.similitude * unitInv q.beta).val = q.similitude.val * q.beta.inv := rfl
    change (1 - C q.alpha.val * X) * (1 - C (q.similitude * unitInv q.beta).val * X) *
        (1 - C ((weylFlipSecond q).similitude.val * (q.similitude * unitInv q.beta).inv) * X) *
        (1 - C (q.similitude.val * q.alpha.inv) * X) = _
    rw [h1, h2]
    ring
  refine ⟨hswap p, ?_, hflip2 p⟩
  change (weylSwap (weylFlipSecond (weylSwap p))).eulerPoly = p.eulerPoly
  rw [hswap, hflip2, hswap]

/-- Explicit $8$-element hyperoctahedral $W(\mathrm{GSp}_4)$-orbit relation on `SpinorParam R`. -/
def SpinorWeylOrbit {R : Type*} [CommRing R] (p₁ p₂ : SpinorParam R) : Prop :=
  p₁.similitude = p₂.similitude ∧
    (((p₂.alpha = p₁.alpha ∨ p₂.alpha = p₁.similitude * unitInv p₁.alpha) ∧
        (p₂.beta = p₁.beta ∨ p₂.beta = p₁.similitude * unitInv p₁.beta)) ∨
      ((p₂.alpha = p₁.beta ∨ p₂.alpha = p₁.similitude * unitInv p₁.beta) ∧
        (p₂.beta = p₁.alpha ∨ p₂.beta = p₁.similitude * unitInv p₁.alpha)))
/-- Reflexivity of `SpinorWeylOrbit`. -/
theorem spinorWeylOrbit_refl {R : Type*} [CommRing R] (p : SpinorParam R) :
    SpinorWeylOrbit p p := ⟨rfl, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩

private theorem eulerPoly_eq_of_flips {R : Type*} [CommRing R] {q p : SpinorParam R}
    (hc : q.similitude = p.similitude)
    (ha : p.alpha = q.alpha ∨ p.alpha = q.similitude * unitInv q.alpha)
    (hb : p.beta = q.beta ∨ p.beta = q.similitude * unitInv q.beta) :
    q.eulerPoly = p.eulerPoly := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · have heq : p = q := SpinorParam.ext ha hb hc.symm
      rw [heq]
    · have heq : p = weylFlipSecond q := SpinorParam.ext ha hb hc.symm
      rw [heq, (weylGenerators_eulerPoly_eq q).2.2]
  · rcases hb with hb | hb
    · have heq : p = weylFlipFirst q := SpinorParam.ext ha hb hc.symm
      rw [heq, (weylGenerators_eulerPoly_eq q).2.1]
    · have heq : p = weylFlipSecond (weylFlipFirst q) := SpinorParam.ext ha hb hc.symm
      rw [heq, (weylGenerators_eulerPoly_eq (weylFlipFirst q)).2.2,
        (weylGenerators_eulerPoly_eq q).2.1]
/-- Orbit mates in `SpinorWeylOrbit` share the same $\mathrm{GL}_4$ spinor Euler polynomial. -/
theorem SpinorWeylOrbit.eulerPoly_eq {R : Type*} [CommRing R] {p₁ p₂ : SpinorParam R}
    (horb : SpinorWeylOrbit p₁ p₂) : p₁.eulerPoly = p₂.eulerPoly := by
  obtain ⟨hc, hcases⟩ := horb
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact eulerPoly_eq_of_flips hc ha hb
  · rw [← (weylGenerators_eulerPoly_eq p₁).1]
    exact eulerPoly_eq_of_flips hc ha hb
private theorem sum_prod_pair_iff {R : Type*} [CommRing R] [IsDomain R]
    {x₁ y₁ x₂ y₂ : R} (hsum : x₁ + y₁ = x₂ + y₂) (hprod : x₁ * y₁ = x₂ * y₂) :
    (x₂ = x₁ ∧ y₂ = y₁) ∨ (x₂ = y₁ ∧ y₂ = x₁) := by
  have hfac : (x₂ - x₁) * (x₂ - y₁) = 0 := by linear_combination x₂ * hsum.symm + hprod
  rcases mul_eq_zero.mp hfac with hx | hy
  · exact Or.inl ⟨sub_eq_zero.mp hx, by linear_combination hsum.symm - sub_eq_zero.mp hx⟩
  · exact Or.inr ⟨sub_eq_zero.mp hy, by linear_combination hsum.symm - sub_eq_zero.mp hy⟩

private theorem unit_arch_sum_eq {R : Type*} [CommRing R] [IsDomain R]
    {u v c : Rˣ} (h : u.val + c.val * u.inv = v.val + c.val * v.inv) :
    u = v ∨ u = c * unitInv v := by
  have hfac : (u.val - v.val) * (u.val * v.val - c.val) = 0 := by
    linear_combination u.val * v.val * h - c.val * v.val * u.val_inv + c.val * u.val * v.val_inv
  rcases mul_eq_zero.mp hfac with huv | huvc
  · exact Or.inl (Units.ext (sub_eq_zero.mp huv))
  · right
    apply Units.ext
    change u.val = c.val * v.inv
    linear_combination v.inv * (sub_eq_zero.mp huvc) - u.val * v.val_inv

private theorem trace_eq_of_eulerPoly_eq {R : Type*} [CommRing R]
    {p₁ p₂ : SpinorParam R} (hpoly : p₁.eulerPoly = p₂.eulerPoly) :
    spinorTrace p₁.alpha p₁.beta p₁.similitude = spinorTrace p₂.alpha p₂.beta p₂.similitude := by
  have hc1 := congrArg (fun P => P.coeff 1) hpoly
  dsimp [SpinorParam.eulerPoly] at hc1
  rw [(spinorPoly_coeffs p₁.alpha p₁.beta p₁.similitude).1,
    (spinorPoly_coeffs p₂.alpha p₂.beta p₂.similitude).1] at hc1
  exact neg_inj.mp hc1

/-- **Completeness of $W(\mathrm{GSp}_4)$-orbits**: over an integral domain, two Satake parameters
with equal similitude multiplier produce equal $\mathrm{GL}_4$ spinor Euler polynomials only when
they lie in the same $8$-element $W(\mathrm{GSp}_4)$-orbit. -/
theorem spinorWeylOrbit_of_eulerPoly_eq {R : Type*} [CommRing R] [IsDomain R]
    {p₁ p₂ : SpinorParam R} (hc : p₁.similitude = p₂.similitude)
    (hpoly : p₁.eulerPoly = p₂.eulerPoly) : SpinorWeylOrbit p₁ p₂ := by
  have htr := trace_eq_of_eulerPoly_eq hpoly
  have hqd : spinorQuad p₁.alpha p₁.beta p₁.similitude =
      spinorQuad p₂.alpha p₂.beta p₂.similitude := by
    have hc2 := congrArg (fun P => P.coeff 2) hpoly
    dsimp [SpinorParam.eulerPoly] at hc2
    rwa [(spinorPoly_coeffs p₁.alpha p₁.beta p₁.similitude).2.1,
      (spinorPoly_coeffs p₂.alpha p₂.beta p₂.similitude).2.1] at hc2
  rw [← hc] at htr hqd
  set c := p₁.similitude
  set s₁ := p₁.alpha.val + c.val * p₁.alpha.inv
  set t₁ := p₁.beta.val + c.val * p₁.beta.inv
  set s₂ := p₂.alpha.val + c.val * p₂.alpha.inv
  set t₂ := p₂.beta.val + c.val * p₂.beta.inv
  have hsum : s₁ + t₁ = s₂ + t₂ := by
    dsimp [s₁, t₁, s₂, t₂]
    dsimp [spinorTrace] at htr
    linear_combination htr
  have hprod : s₁ * t₁ = s₂ * t₂ := by
    dsimp [s₁, t₁, s₂, t₂]
    dsimp [spinorQuad] at hqd
    linear_combination hqd
  refine ⟨hc, ?_⟩
  rcases sum_prod_pair_iff hsum hprod with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact Or.inl ⟨unit_arch_sum_eq hs, unit_arch_sum_eq ht⟩
  · exact Or.inr ⟨unit_arch_sum_eq hs, unit_arch_sum_eq ht⟩
/-- Exact characterization of spinor Euler polynomial equality on a fixed similitude fiber. -/
theorem eulerPoly_eq_iff_spinorWeylOrbit {R : Type*} [CommRing R] [IsDomain R]
    {p₁ p₂ : SpinorParam R} (hc : p₁.similitude = p₂.similitude) :
    p₁.eulerPoly = p₂.eulerPoly ↔ SpinorWeylOrbit p₁ p₂ :=
  ⟨spinorWeylOrbit_of_eulerPoly_eq hc, SpinorWeylOrbit.eulerPoly_eq⟩
/-- **Automatic Similitude Recovery**: over an integral domain, if `p₁` has nonzero spinor Hecke
trace, then `p₁.eulerPoly = p₂.eulerPoly` forces `p₁.similitude = p₂.similitude` and
$W(\mathrm{GSp}_4)$-equivalence without assuming equal central characters in advance. -/
theorem similitude_and_orbit_of_eulerPoly_eq {R : Type*} [CommRing R] [IsDomain R]
    {p₁ p₂ : SpinorParam R}
    (htr_ne : spinorTrace p₁.alpha p₁.beta p₁.similitude ≠ 0)
    (hpoly : p₁.eulerPoly = p₂.eulerPoly) :
    p₁.similitude = p₂.similitude ∧ SpinorWeylOrbit p₁ p₂ := by
  have htr := trace_eq_of_eulerPoly_eq hpoly
  have hc3 : p₁.similitude.val * spinorTrace p₁.alpha p₁.beta p₁.similitude =
      p₂.similitude.val * spinorTrace p₂.alpha p₂.beta p₂.similitude := by
    have hcoeff3 := congrArg (fun P => P.coeff 3) hpoly
    dsimp [SpinorParam.eulerPoly] at hcoeff3
    rw [(spinorPoly_coeffs p₁.alpha p₁.beta p₁.similitude).2.2.1,
      (spinorPoly_coeffs p₂.alpha p₂.beta p₂.similitude).2.2.1] at hcoeff3
    exact neg_inj.mp hcoeff3
  rw [← htr] at hc3
  have hsub : (p₁.similitude.val - p₂.similitude.val) *
      spinorTrace p₁.alpha p₁.beta p₁.similitude = 0 := by linear_combination hc3
  rcases mul_eq_zero.mp hsub with hsim | hzero
  · have hsim_eq : p₁.similitude = p₂.similitude := Units.ext (sub_eq_zero.mp hsim)
    exact ⟨hsim_eq, spinorWeylOrbit_of_eulerPoly_eq hsim_eq hpoly⟩
  · exact absurd hzero htr_ne

/-! ### Meromorphic Germ Pole-Order Dichotomy: General-Type Simple Pole vs Yoshida Double Pole -/

/-- Algebraic meromorphic germ $(X - 1)^{-\mathrm{poleExp}} \cdot \mathrm{holoNum}(X)$ along $s =
1$, encoding partial $L$-series pole multiplicity without division-by-zero junk. -/
structure PoleGerm (K : Type*) [CommRing K] where
  /-- Formal denominator exponent of $(X - 1)$ at $s = 1$. -/
  poleExp : ℕ
  /-- Holomorphic polynomial factor in $K[X]$. -/
  holoNum : Polynomial K
/-- Extensionality for `PoleGerm K`. -/
@[scoped ext] theorem PoleGerm.ext {K : Type*} [CommRing K] {g₁ g₂ : PoleGerm K}
    (he : g₁.poleExp = g₂.poleExp) (hn : g₁.holoNum = g₂.holoNum) : g₁ = g₂ := by
  cases g₁
  cases g₂
  congr
/-- Multiplicative identity germ $(0, 1)$ on `PoleGerm K`. -/
noncomputable scoped instance instOneGerm (K : Type*) [CommRing K] : One (PoleGerm K) := ⟨⟨0, 1⟩⟩
/-- Product of meromorphic germs adding formal pole exponents and multiplying numerators. -/
noncomputable scoped instance instMulGerm (K : Type*) [CommRing K] : Mul (PoleGerm K) :=
  ⟨fun g₁ g₂ => ⟨g₁.poleExp + g₂.poleExp, g₁.holoNum * g₂.holoNum⟩⟩
/-- Commutative monoid structure on `PoleGerm K`. -/
noncomputable scoped instance instCommGerm (K : Type*) [CommRing K] : CommMonoid (PoleGerm K) where
  mul_assoc a b c := PoleGerm.ext (add_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := PoleGerm.ext (zero_add _) (one_mul _)
  mul_one a := PoleGerm.ext (add_zero _) (mul_one _)
  mul_comm a b := PoleGerm.ext (add_comm _ _) (mul_comm _ _)
/-- Inhabited instance on `PoleGerm K` at `1`. -/
noncomputable scoped instance instInhabitedGerm (K : Type*) [CommRing K] :
    Inhabited (PoleGerm K) := ⟨1⟩
/-- Canonical simple-pole zeta germ $(X - 1)^{-1}$ representing $\zeta^S(s)$ near $s = 1$. -/
noncomputable def zetaGerm (K : Type*) [CommRing K] : PoleGerm K := ⟨1, 1⟩
/-- Holomorphic germ $(0, H)$ of formal pole exponent $0$. -/
def holoGerm {K : Type*} [CommRing K] (H : Polynomial K) : PoleGerm K := ⟨0, H⟩
/-- Twisted exterior-square germ $\zeta^S(s) L^S(s, \pi, \mathrm{std}_5)$ of a general-type
$\mathrm{GSp}_4$ cuspidal representation with holomorphic standard $L$-factor `Hstd`. -/
noncomputable def generalExtGerm {K : Type*} [CommRing K] (Hstd : Polynomial K) : PoleGerm K :=
  zetaGerm K * holoGerm Hstd
/-- Twisted exterior-square germ $\zeta^S(s)^2 L^S(s, \pi_1 \times \widetilde{\pi}_2)$ of a
Yoshida endoscopic lift $\Pi = \pi_1 \boxplus \pi_2$ with distinct components. -/
noncomputable def yoshidaExtGerm {K : Type*} [CommRing K] (Hpair : Polynomial K) : PoleGerm K :=
  zetaGerm K * (zetaGerm K * holoGerm Hpair)
/-- Exact pole order $k$ at $s = 1$: cross-multiplied equality in $K[X]$ against a polynomial $H$
satisfying $H(1) \neq 0$. -/
def ExactPoleOrder {K : Type*} [CommRing K] (g : PoleGerm K) (k : ℕ) : Prop :=
  ∃ H : Polynomial K, H.eval 1 ≠ 0 ∧ (X - 1) ^ g.poleExp * H = (X - 1) ^ k * g.holoNum
/-- Punctured scalar representation of a function $L : K \to K$ away from $s = 1$:
for all $s \neq 1$, $(s - 1)^{\mathrm{poleExp}} L(s) = \mathrm{holoNum}(s)$. -/
def PuncturedGerm {K : Type*} [CommRing K] (g : PoleGerm K) (L : K → K) : Prop :=
  ∀ s : K, s ≠ 1 → (s - 1) ^ g.poleExp * L s = g.holoNum.eval s

/-- Uniqueness of `ExactPoleOrder` over any integral domain. -/
theorem exactPoleOrder_unique {K : Type*} [CommRing K] [IsDomain K]
    {g : PoleGerm K} {k₁ k₂ : ℕ}
    (h₁ : ExactPoleOrder g k₁) (h₂ : ExactPoleOrder g k₂) : k₁ = k₂ := by
  obtain ⟨H₁, hH₁, heq₁⟩ := h₁
  obtain ⟨H₂, hH₂, heq₂⟩ := h₂
  have hne : (X : Polynomial K) - 1 ≠ 0 := by simpa using Polynomial.X_sub_C_ne_zero (1 : K)
  have hcross : (X - 1) ^ g.poleExp * ((X - 1) ^ k₂ * H₁) =
      (X - 1) ^ g.poleExp * ((X - 1) ^ k₁ * H₂) := by
    linear_combination (X - 1) ^ k₂ * heq₁ - (X - 1) ^ k₁ * heq₂
  have hred : (X - 1) ^ k₂ * H₁ = (X - 1) ^ k₁ * H₂ :=
    mul_left_cancel₀ (pow_ne_zero g.poleExp hne) hcross
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hk : k₂ = k₁ + (d + 1) := by omega
    rw [hk, pow_add, mul_assoc] at hred
    have hdiv : (X - 1) ^ (d + 1) * H₁ = H₂ := mul_left_cancel₀ (pow_ne_zero k₁ hne) hred
    have heval : H₂.eval 1 = 0 := by
      rw [← hdiv, eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self,
        zero_pow (Nat.succ_ne_zero d), zero_mul]
    exact absurd heval hH₂
  · rfl
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
    have hk : k₁ = k₂ + (d + 1) := by omega
    rw [hk, pow_add, mul_assoc] at hred
    have hdiv : H₁ = (X - 1) ^ (d + 1) * H₂ := mul_left_cancel₀ (pow_ne_zero k₂ hne) hred
    have heval : H₁.eval 1 = 0 := by
      rw [hdiv, eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self,
        zero_pow (Nat.succ_ne_zero d), zero_mul]
    exact absurd heval hH₁
/-- Additivity of `ExactPoleOrder` under multiplication of meromorphic germs. -/
theorem ExactPoleOrder.mul {K : Type*} [CommRing K] [IsDomain K]
    {g₁ g₂ : PoleGerm K} {k₁ k₂ : ℕ}
    (h₁ : ExactPoleOrder g₁ k₁) (h₂ : ExactPoleOrder g₂ k₂) :
    ExactPoleOrder (g₁ * g₂) (k₁ + k₂) := by
  obtain ⟨H₁, hH₁, heq₁⟩ := h₁
  obtain ⟨H₂, hH₂, heq₂⟩ := h₂
  refine ⟨H₁ * H₂, by rw [eval_mul]
                      exact mul_ne_zero hH₁ hH₂, ?_⟩
  change (X - 1) ^ (g₁.poleExp + g₂.poleExp) * (H₁ * H₂) =
    (X - 1) ^ (k₁ + k₂) * (g₁.holoNum * g₂.holoNum)
  rw [pow_add, pow_add]
  linear_combination ((X - 1) ^ g₂.poleExp * H₂) * heq₁ + ((X - 1) ^ k₁ * g₁.holoNum) * heq₂
/-- The zeta germ `zetaGerm K` has exact simple pole order $1$ over every integral domain. -/
theorem exactPoleOrder_zetaGerm (K : Type*) [CommRing K] [IsDomain K] :
    ExactPoleOrder (zetaGerm K) 1 := ⟨1, by simp, rfl⟩
/-- **General-Type Simple-Pole Theorem (Sorensen Theorem B / Gee-Taibi Corollary 2.5.4)**:
when `Hstd(1) ≠ 0`, `generalExtGerm Hstd` has exact pole order $1$ and not pole order $2$. -/
theorem exactPoleOrder_generalExtGerm {K : Type*} [CommRing K] [IsDomain K]
    {Hstd : Polynomial K} (hstd : Hstd.eval 1 ≠ 0) :
    ExactPoleOrder (generalExtGerm Hstd) 1 ∧ ¬ ExactPoleOrder (generalExtGerm Hstd) 2 := by
  have h1 : ExactPoleOrder (generalExtGerm Hstd) 1 := by
    refine ⟨Hstd, hstd, ?_⟩
    change (X - 1) ^ (1 + 0) * Hstd = (X - 1) ^ 1 * (1 * Hstd)
    ring
  exact ⟨h1, fun h2 => absurd (exactPoleOrder_unique h1 h2) (by omega)⟩
/-- **Yoshida Endoscopic Double-Pole Dichotomy**: when `Hpair(1) ≠ 0`, `yoshidaExtGerm Hpair` has
exact pole order $2$ and cannot have a simple pole of order $1$. -/
theorem exactPoleOrder_yoshidaExtGerm {K : Type*} [CommRing K] [IsDomain K]
    {Hpair : Polynomial K} (hpair : Hpair.eval 1 ≠ 0) :
    ExactPoleOrder (yoshidaExtGerm Hpair) 2 ∧ ¬ ExactPoleOrder (yoshidaExtGerm Hpair) 1 := by
  have h2 : ExactPoleOrder (yoshidaExtGerm Hpair) 2 := by
    refine ⟨Hpair, hpair, ?_⟩
    change (X - 1) ^ (1 + (1 + 0)) * Hpair = (X - 1) ^ 2 * (1 * (1 * Hpair))
    ring
  exact ⟨h2, fun h1 => absurd (exactPoleOrder_unique h2 h1) (by omega)⟩
/-- Every holomorphic polynomial $H$ satisfies `PuncturedGerm (holoGerm H) (fun s => H.eval s)`. -/
theorem puncturedGerm_holoGerm {K : Type*} [CommRing K] (H : Polynomial K) :
    PuncturedGerm (holoGerm H) (fun s => H.eval s) := fun s _ => by simp [holoGerm]
/-- Pointwise multiplication of punctured functions multiplies their meromorphic germs away from
$s = 1$. -/
theorem PuncturedGerm.mul {K : Type*} [CommRing K] {g₁ g₂ : PoleGerm K}
    {L₁ L₂ : K → K} (h₁ : PuncturedGerm g₁ L₁) (h₂ : PuncturedGerm g₂ L₂) :
    PuncturedGerm (g₁ * g₂) (fun s => L₁ s * L₂ s) := by
  intro s hs
  change (s - 1) ^ (g₁.poleExp + g₂.poleExp) * (L₁ s * L₂ s) = (g₁.holoNum * g₂.holoNum).eval s
  rw [pow_add, eval_mul]
  linear_combination ((s - 1) ^ g₂.poleExp * L₂ s) * (h₁ s hs) + g₁.holoNum.eval s * (h₂ s hs)
private theorem poly_eq_of_eval_eq_away_one {K : Type*} [Field K] [CharZero K]
    {P Q : Polynomial K} (h : ∀ s : K, s ≠ 1 → P.eval s = Q.eval s) : P = Q := by
  classical
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let f : ℕ → K := fun n => 1 + ((n + 1 : ℕ) : K)
  have hinj : Function.Injective f := fun m n hmn =>
    Nat.succ.inj (Nat.cast_injective (add_left_cancel hmn))
  have hmem : ∀ n : ℕ, f n ∈ (P - Q).roots.toFinset := by
    intro n
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub]
    have hfn : f n ≠ 1 := by
      dsimp [f]
      intro h1
      have hz : ((n + 1 : ℕ) : K) = 0 := by linear_combination h1
      exact Nat.succ_ne_zero n (Nat.cast_eq_zero.mp hz)
    change (P - Q).eval (f n) = 0
    rw [eval_sub, h (f n) hfn, sub_self]
  have hcard : (P - Q).roots.toFinset.card + 1 ≤ (P - Q).roots.toFinset.card := by
    have himg := Finset.card_image_of_injective (Finset.range ((P - Q).roots.toFinset.card + 1))
      hinj
    rw [Finset.card_range] at himg
    rw [← himg]
    exact Finset.card_le_card fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      exact hmem n
  omega
/-- **Punctured Pole-Order and Residue Uniqueness**: over a characteristic-zero field $K$, two
normalized punctured representations of $L : K \to K$ on $\{s \neq 1\}$ have identical pole order
and residue value at $s = 1$. -/
theorem puncturedGerm_unique {K : Type*} [Field K] [CharZero K]
    {g₁ g₂ : PoleGerm K} {L : K → K}
    (hg₁ : g₁.holoNum.eval 1 ≠ 0) (hg₂ : g₂.holoNum.eval 1 ≠ 0)
    (hp₁ : PuncturedGerm g₁ L) (hp₂ : PuncturedGerm g₂ L) :
    g₁.poleExp = g₂.poleExp ∧ g₁.holoNum.eval 1 = g₂.holoNum.eval 1 := by
  have hpoly : (X - 1) ^ g₂.poleExp * g₁.holoNum = (X - 1) ^ g₁.poleExp * g₂.holoNum := by
    apply poly_eq_of_eval_eq_away_one
    intro s hs
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one]
    linear_combination (s - 1) ^ g₁.poleExp * (hp₂ s hs) - (s - 1) ^ g₂.poleExp * (hp₁ s hs)
  have hexp : g₁.poleExp = g₂.poleExp :=
    exactPoleOrder_unique ⟨g₁.holoNum, hg₁, rfl⟩ ⟨g₂.holoNum, hg₂, hpoly.symm⟩
  rw [hexp] at hpoly
  have hne : ((X : Polynomial K) - 1) ^ g₂.poleExp ≠ 0 :=
    pow_ne_zero g₂.poleExp (by simpa using Polynomial.X_sub_C_ne_zero (1 : K))
  have hnum : g₁.holoNum = g₂.holoNum := mul_left_cancel₀ hne hpoly
  exact ⟨hexp, by rw [hnum]⟩

/-! ### Cohomological Hodge-Tate Weights, Steinberg Monodromy, and Strong Spinor Lift -/

/-- Canonical $\mathrm{GL}_4$ Hodge-Tate weight tuple $(k_1 + k_2 - 3, k_1 - 1, k_2 - 2, 0)$
attached to a genus-$2$ Siegel modular weight $(k_1, k_2) \in \mathbb{Z}^2$. -/
def siegelWeights (k₁ k₂ : ℤ) : Fin 4 → ℤ := ![k₁ + k₂ - 3, k₁ - 1, k₂ - 2, 0]
/-- Cohomological Siegel modular weight dominance condition $k_1 \ge k_2 \ge 3$. -/
def IsSiegelRegular (k₁ k₂ : ℤ) : Prop := 3 ≤ k₂ ∧ k₂ ≤ k₁
/-- Strict descending Hodge-Tate regularity $w_0 > w_1 > w_2 > w_3$ on `Fin 4 → ℤ`. -/
def IsStrictlyDesc (w : Fin 4 → ℤ) : Prop := w 1 < w 0 ∧ w 2 < w 1 ∧ w 3 < w 2
/-- Symplectic self-duality condition $w_0 + w_3 = w_1 + w_2$ on `Fin 4 → ℤ`. -/
def IsSymplecticWeight (w : Fin 4 → ℤ) : Prop := w 0 + w 3 = w 1 + w 2
/-- Induced $6$-tuple of twisted exterior-square Hodge-Tate weights $(w_i + w_j) - (w_0 + w_3)$. -/
def twistedHodge6 (w : Fin 4 → ℤ) : Fin 6 → ℤ :=
  ![w 0 + w 1 - (w 0 + w 3), w 0 + w 2 - (w 0 + w 3), w 0 + w 3 - (w 0 + w 3),
    w 1 + w 2 - (w 0 + w 3), w 1 + w 3 - (w 0 + w 3), w 2 + w 3 - (w 0 + w 3)]
/-- Every `siegelWeights k₁ k₂` satisfies symplectic self-duality $w_0 + w_3 = w_1 + w_2$. -/
theorem isSymplecticWeight_siegelWeights (k₁ k₂ : ℤ) :
    IsSymplecticWeight (siegelWeights k₁ k₂) := by
  dsimp [IsSymplecticWeight, siegelWeights]
  omega
/-- Strict descending regularity of `siegelWeights k₁ k₂` follows from `IsSiegelRegular k₁ k₂`. -/
theorem isStrictlyDesc_of_siegelRegular {k₁ k₂ : ℤ} (hk : IsSiegelRegular k₁ k₂) :
    IsStrictlyDesc (siegelWeights k₁ k₂) := by
  rcases hk with ⟨hk₂, hk₁₂⟩
  dsimp [IsStrictlyDesc, siegelWeights]
  omega
/-- Converse regularity: strict descending order forces $k_1 \ge k_2 \ge 3$. -/
theorem isSiegelRegular_of_strictlyDesc {k₁ k₂ : ℤ}
    (hw : IsStrictlyDesc (siegelWeights k₁ k₂)) : IsSiegelRegular k₁ k₂ := by
  dsimp [IsStrictlyDesc, siegelWeights] at hw
  dsimp [IsSiegelRegular]
  omega
/-- Equivalence `IsStrictlyDesc (siegelWeights k₁ k₂) ↔ IsSiegelRegular k₁ k₂` and boundary
sharpness at weights $(2, 2)$ and $(2, 3)$. -/
theorem siegelWeights_regular_iff_and_sharpness (k₁ k₂ : ℤ) :
    (IsStrictlyDesc (siegelWeights k₁ k₂) ↔ IsSiegelRegular k₁ k₂) ∧
      ¬ IsStrictlyDesc (siegelWeights 2 2) ∧ ¬ IsStrictlyDesc (siegelWeights 2 3) := by
  refine ⟨⟨isSiegelRegular_of_strictlyDesc, isStrictlyDesc_of_siegelRegular⟩, ?_, ?_⟩
  all_goals
    dsimp [IsStrictlyDesc, siegelWeights]
    omega
/-- Injectivity of `siegelWeights` recovering $(k_1, k_2)$ from its Hodge-Tate tuple. -/
theorem siegelWeights_injective {k₁ k₂ l₁ l₂ : ℤ}
    (h : siegelWeights k₁ k₂ = siegelWeights l₁ l₂) : k₁ = l₁ ∧ k₂ = l₂ := by
  have h1 : siegelWeights k₁ k₂ 1 = siegelWeights l₁ l₂ 1 := congrFun h 1
  have h2 : siegelWeights k₁ k₂ 2 = siegelWeights l₁ l₂ 2 := congrFun h 2
  dsimp [siegelWeights] at h1 h2
  omega
/-- Twisted exterior-square Hodge-Tate weights of `siegelWeights k₁ k₂` evaluate to
$(k_1 - 1, k_2 - 2, 0, 0, -(k_2 - 2), -(k_1 - 1))$ with total sum $0$. -/
theorem twistedHodge6_siegelWeights (k₁ k₂ : ℤ) :
    twistedHodge6 (siegelWeights k₁ k₂) =
      ![k₁ - 1, k₂ - 2, 0, 0, -(k₂ - 2), -(k₁ - 1)] ∧
      (∑ i : Fin 6, twistedHodge6 (siegelWeights k₁ k₂) i) = 0 := by
  refine ⟨?_, ?_⟩
  · refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      dsimp [twistedHodge6, siegelWeights]
      omega
  · rw [fin6_sum_eq]
    dsimp [twistedHodge6, siegelWeights]
    omega

/-- Principal symplectic nilpotent Jordan matrix $N_{\mathrm{St}} \in \mathfrak{sp}_4(R)$. -/
def steinbergNilp (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1; 0, 0, 0, 0]
/-- Semisimple Steinberg Frobenius matrix $\Phi(q, u) = \mathrm{diag}(q^3 u, q^2 u, q u, u)$. -/
def steinbergFrob {R : Type*} [CommRing R] (q u : Rˣ) : Matrix (Fin 4) (Fin 4) R :=
  spinorDiag (q ^ 3 * u) (q ^ 2 * u) (q ^ 3 * u ^ 2)
/-- Lie algebra $\mathfrak{sp}_4(R)$ membership $N_{\mathrm{St}}^{\mathsf{T}} J_4 + J_4
N_{\mathrm{St}} = 0$ and regular $4$-step Jordan nilpotency. -/
theorem steinbergNilp_sp4_and_jordan (R : Type*) [CommRing R] :
    (steinbergNilp R)ᵀ * symplecticForm4 R + symplecticForm4 R * steinbergNilp R = 0 ∧
      (steinbergNilp R ^ 3) 0 3 = -1 ∧ steinbergNilp R ^ 4 = 0 := by
  have hsq : steinbergNilp R ^ 2 = !![0, 0, 1, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rw [sq]
    refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      rw [mat4_mul_eq]
      simp [steinbergNilp]
  have hcube : steinbergNilp R ^ 3 = !![0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rw [pow_succ, hsq]
    refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      rw [mat4_mul_eq]
      simp [steinbergNilp]
  refine ⟨?_, by rw [hcube]
                 rfl, ?_⟩
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      rw [Matrix.add_apply, mat4_mul_eq, mat4_mul_eq]
      simp [steinbergNilp, symplecticForm4]
  · rw [pow_succ, hcube]
    refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      rw [mat4_mul_eq]
      simp [steinbergNilp]
/-- Weil-Deligne monodromy commutation $\Phi(q, u) N_{\mathrm{St}} = q N_{\mathrm{St}} \Phi(q, u)$
and symplectic similitude compatibility of `steinbergFrob q u`. -/
theorem steinbergFrob_monodromy {R : Type*} [CommRing R] (q u : Rˣ) :
    IsSymplecticSimilitude (steinbergFrob q u) (q.val ^ 3 * u.val ^ 2) ∧
      steinbergFrob q u * steinbergNilp R = q.val • (steinbergNilp R * steinbergFrob q u) := by
  refine ⟨?_, ?_⟩
  · have hval : ((q ^ 3 * u ^ 2 : Rˣ) : R) = q.val ^ 3 * u.val ^ 2 := by simp
    rw [← hval]
    exact isSymplecticSimilitude_spinorDiag (q ^ 3 * u) (q ^ 2 * u) (q ^ 3 * u ^ 2)
  · have hdiag : steinbergFrob q u =
        Matrix.diagonal ![q.val ^ 3 * u.val, q.val ^ 2 * u.val, q.val * u.val, u.val] := by
      dsimp [steinbergFrob, spinorDiag]
      congr 1
      refine vec4_ext (by simp) (by simp) ?_ ?_
      · have hv2 := (q ^ 2 * u).val_inv
        simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hv2
        change (q ^ 3 * u ^ 2 : Rˣ).val * (q ^ 2 * u).inv = q.val * u.val
        simp only [Units.val_mul, Units.val_pow_eq_pow_val]
        linear_combination (q.val * u.val) * hv2
      · have hv3 := (q ^ 3 * u).val_inv
        simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hv3
        change (q ^ 3 * u ^ 2 : Rˣ).val * (q ^ 3 * u).inv = u.val
        simp only [Units.val_mul, Units.val_pow_eq_pow_val]
        linear_combination u.val * hv3
    have h1 : q.val ^ 3 * u.val = q.val * (q.val ^ 2 * u.val) := by ring
    have h2 : q.val ^ 2 * u.val = q.val * (q.val * u.val) := by ring
    rw [hdiag]
    refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    all_goals simp [steinbergNilp, h1, h2]

/-- Pure-data local-global cohomological spinor transfer object combining Siegel modular weight
$(k_1, k_2)$, unramified Satake family, and Steinberg Weil-Deligne Frobenius parameters. -/
structure SpinorLift (R : Type*) [CommRing R] where
  /-- Dominant Siegel weight component $k_1 \in \mathbb{Z}$. -/
  firstWeight : ℤ
  /-- Minor Siegel weight component $k_2 \in \mathbb{Z}$. -/
  secondWeight : ℤ
  /-- Family of unramified Satake parameters indexed by $v \in \mathbb{N}$. -/
  localParam : ℕ → SpinorParam R
  /-- Local Steinberg Frobenius norm unit $q \in R^{\times}$. -/
  frobBase : Rˣ
  /-- Local Steinberg Frobenius twist unit $u \in R^{\times}$. -/
  frobTwist : Rˣ
/-- Extensionality for `SpinorLift R`. -/
@[scoped ext] theorem SpinorLift.ext {R : Type*} [CommRing R] {L₁ L₂ : SpinorLift R}
    (hk₁ : L₁.firstWeight = L₂.firstWeight) (hk₂ : L₁.secondWeight = L₂.secondWeight)
    (hl : L₁.localParam = L₂.localParam) (hq : L₁.frobBase = L₂.frobBase)
    (hu : L₁.frobTwist = L₂.frobTwist) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr
/-- Archimedean $\mathrm{GL}_4$ Hodge-Tate weights of `L : SpinorLift R`. -/
def SpinorLift.hodge {R : Type*} [CommRing R] (L : SpinorLift R) : Fin 4 → ℤ :=
  siegelWeights L.firstWeight L.secondWeight
/-- Motivic purity weight $k_1 + k_2 - 3$ of `L : SpinorLift R`. -/
def SpinorLift.motivicWeight {R : Type*} [CommRing R] (L : SpinorLift R) : ℤ :=
  L.firstWeight + L.secondWeight - 3
/-- Steinberg Frobenius matrix $\Phi(q, u) \in \mathrm{M}_4(R)$ attached to `L : SpinorLift R`. -/
def SpinorLift.frobMatrix {R : Type*} [CommRing R] (L : SpinorLift R) : Matrix (Fin 4) (Fin 4) R :=
  steinbergFrob L.frobBase L.frobTwist
/-- Local $\mathrm{GL}_4$ Euler polynomial of `L : SpinorLift R` at place index $v$. -/
noncomputable def SpinorLift.localPoly {R : Type*} [CommRing R] (L : SpinorLift R) (v : ℕ) :
    Polynomial R := (L.localParam v).eulerPoly
/-- Local degree-$6$ twisted exterior-square Euler polynomial of `L : SpinorLift R` at $v$. -/
noncomputable def SpinorLift.localExtPoly {R : Type*} [CommRing R] (L : SpinorLift R) (v : ℕ) :
    Polynomial R := (L.localParam v).extSq
/-- Cohomological Siegel regularity predicate $k_1 \ge k_2 \ge 3$ on `SpinorLift R`. -/
def IsRegularLift {R : Type*} [CommRing R] (L : SpinorLift R) : Prop :=
  IsSiegelRegular L.firstWeight L.secondWeight
/-- Strong $\mathrm{GL}_4$ transfer equivalence matching archimedean Hodge-Tate weights and every
unramified degree-$4$ Euler polynomial. -/
def TransferEquiv {R : Type*} [CommRing R] (L₁ L₂ : SpinorLift R) : Prop :=
  L₁.hodge = L₂.hodge ∧ ∀ v : ℕ, L₁.localPoly v = L₂.localPoly v
/-- Pointwise Weyl-group modification of the unramified family preserves `TransferEquiv`. -/
theorem transferEquiv_weylSwap {R : Type*} [CommRing R] (L : SpinorLift R) :
    TransferEquiv L
      ⟨L.firstWeight, L.secondWeight, fun v => weylSwap (L.localParam v),
        L.frobBase, L.frobTwist⟩ :=
  ⟨rfl, fun v => (weylGenerators_eulerPoly_eq (L.localParam v)).1.symm⟩
/-- **Global-to-Local Strong Spinor Transfer Rigidity**: over an integral domain, if
`TransferEquiv L₁ L₂` holds and place $v$ has nonzero spinor Hecke trace, then $(k_1, k_2)$, the
motivic weight, and the local $W(\mathrm{GSp}_4)$-orbit all match uniquely. -/
theorem transferEquiv_rigidity {R : Type*} [CommRing R] [IsDomain R]
    {L₁ L₂ : SpinorLift R} (heq : TransferEquiv L₁ L₂) {v : ℕ}
    (htr : spinorTrace (L₁.localParam v).alpha (L₁.localParam v).beta
      (L₁.localParam v).similitude ≠ 0) :
    L₁.firstWeight = L₂.firstWeight ∧ L₁.secondWeight = L₂.secondWeight ∧
      SpinorLift.motivicWeight L₁ = SpinorLift.motivicWeight L₂ ∧
      SpinorWeylOrbit (L₁.localParam v) (L₂.localParam v) := by
  obtain ⟨hk₁, hk₂⟩ := siegelWeights_injective heq.1
  refine ⟨hk₁, hk₂, ?_, (similitude_and_orbit_of_eulerPoly_eq htr (heq.2 v)).2⟩
  dsimp [SpinorLift.motivicWeight]
  rw [hk₁, hk₂]
/-- Regular cohomological lifts have strictly descending symplectically self-dual Hodge-Tate
weights, $(1 - X)$ exterior-square divisibility, and Steinberg monodromy compatibility. -/
theorem IsRegularLift.structural_properties {R : Type*} [CommRing R] {L : SpinorLift R}
    (hreg : IsRegularLift L) (v : ℕ) :
    IsStrictlyDesc (SpinorLift.hodge L) ∧ IsSymplecticWeight (SpinorLift.hodge L) ∧
      (1 - X) ∣ SpinorLift.localExtPoly L v ∧
      SpinorLift.frobMatrix L * steinbergNilp R =
        L.frobBase.val • (steinbergNilp R * SpinorLift.frobMatrix L) :=
  ⟨isStrictlyDesc_of_siegelRegular hreg,
    isSymplecticWeight_siegelWeights L.firstWeight L.secondWeight,
    one_sub_X_dvd_twistedExtPoly (L.localParam v).alpha (L.localParam v).beta
      (L.localParam v).similitude,
    (steinbergFrob_monodromy L.frobBase L.frobTwist).2⟩

/-! ### Concrete Ground Realizations over $\mathbb{Q}$ and $\mathbb{Q}[X]$ -/

/-- Invertible rational unit $2 \in \mathbb{Q}^{\times}$. -/
def ratUnitTwo : ℚˣ := ⟨2, 1 / 2, by norm_num, by norm_num⟩
/-- Invertible rational unit $3 \in \mathbb{Q}^{\times}$. -/
def ratUnitThree : ℚˣ := ⟨3, 1 / 3, by norm_num, by norm_num⟩
/-- Invertible rational unit $5 \in \mathbb{Q}^{\times}$. -/
def ratUnitFive : ℚˣ := ⟨5, 1 / 5, by norm_num, by norm_num⟩
/-- Concrete regular spinor Satake parameter $(2, 3, 5)$ over $\mathbb{Q}$. -/
def ratSpinor : SpinorParam ℚ := ⟨ratUnitTwo, ratUnitThree, ratUnitFive⟩
/-- Concrete cohomological spinor lift over $\mathbb{Q}$ of Siegel weight $(5, 3)$. -/
def ratLift : SpinorLift ℚ where
  firstWeight := 5
  secondWeight := 3
  localParam := fun v => ⟨ratUnitTwo ^ (v + 1), ratUnitThree ^ (v + 1), ratUnitFive ^ (v + 1)⟩
  frobBase := ratUnitTwo
  frobTwist := ratUnitThree
/-- Concrete general-type twisted exterior-square meromorphic germ over $\mathbb{Q}$. -/
noncomputable def ratGeneralGerm : PoleGerm ℚ := generalExtGerm (C (2 : ℚ) + X)
/-- Concrete Yoshida endoscopic twisted exterior-square meromorphic germ over $\mathbb{Q}$. -/
noncomputable def ratYoshidaGerm : PoleGerm ℚ := yoshidaExtGerm (C (3 : ℚ) + X)
/-- Invertible constant polynomial unit $2 \in (\mathbb{Q}[X])^{\times}$. -/
noncomputable def polyUnitTwo : (Polynomial ℚ)ˣ := Units.map C.toMonoidHom ratUnitTwo
/-- Invertible constant polynomial unit $3 \in (\mathbb{Q}[X])^{\times}$. -/
noncomputable def polyUnitThree : (Polynomial ℚ)ˣ := Units.map C.toMonoidHom ratUnitThree
/-- Invertible constant polynomial unit $5 \in (\mathbb{Q}[X])^{\times}$. -/
noncomputable def polyUnitFive : (Polynomial ℚ)ˣ := Units.map C.toMonoidHom ratUnitFive
/-- Concrete spinor Satake parameter $(2, 3, 5)$ over $\mathbb{Q}[X]$. -/
noncomputable def polySpinor : SpinorParam (Polynomial ℚ) :=
  ⟨polyUnitTwo, polyUnitThree, polyUnitFive⟩
/-- Concrete cohomological spinor lift over $\mathbb{Q}[X]$ of Siegel weight $(6, 4)$. -/
noncomputable def polyLift : SpinorLift (Polynomial ℚ) where
  firstWeight := 6
  secondWeight := 4
  localParam := fun v => ⟨polyUnitTwo ^ (v + 1), polyUnitThree ^ (v + 1), polyUnitFive ^ (v + 1)⟩
  frobBase := polyUnitThree
  frobTwist := polyUnitFive
/-- Concrete general-type meromorphic germ over $\mathbb{Q}[X]$. -/
noncomputable def polyGeneralGerm : PoleGerm (Polynomial ℚ) :=
  generalExtGerm (C (C (2 : ℚ)) + X)

/-- Ground verification of `ratUnitTwo`, `ratUnitThree`, `ratUnitFive`, and `ratSpinor`. -/
theorem ratSpinor_properties :
    ratSpinor.alpha = ratUnitTwo ∧ ratSpinor.beta = ratUnitThree ∧
      ratSpinor.similitude = ratUnitFive ∧
      (std5RootPoly ratSpinor.alpha ratSpinor.beta ratSpinor.similitude).eval 1 = 1 / 180 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  dsimp [ratSpinor, std5RootPoly, ratUnitTwo, ratUnitThree, ratUnitFive]
  norm_num
/-- Ground verification of `ratLift` Hodge-Tate weights $(5, 4, 1, 0)$, motivic weight $5$, and
Siegel regularity. -/
theorem ratLift_regular_and_hodge :
    SpinorLift.hodge ratLift = ![5, 4, 1, 0] ∧ SpinorLift.motivicWeight ratLift = 5 ∧
      IsRegularLift ratLift := by
  have hreg : IsRegularLift ratLift := by
    dsimp [IsRegularLift, IsSiegelRegular, ratLift]
    omega
  exact ⟨vec4_ext rfl rfl rfl rfl, rfl, hreg⟩
/-- Ground verification of the unramified parameter, Euler polynomial, and Frobenius fields of
`ratLift`. -/
theorem ratLift_local_and_frob :
    ratLift.localParam 0 = ratSpinor ∧
      SpinorLift.localPoly ratLift 0 = SpinorParam.eulerPoly ratSpinor ∧
      ratLift.frobBase = ratUnitTwo ∧ ratLift.frobTwist = ratUnitThree := by
  have hl : ratLift.localParam 0 = ratSpinor := by
    dsimp [ratLift, ratSpinor]
    rw [pow_one, pow_one, pow_one]
  exact ⟨hl, congrArg SpinorParam.eulerPoly hl, rfl, rfl⟩
/-- Ground verification separating the simple pole of `ratGeneralGerm` from the double pole of
`ratYoshidaGerm` over $\mathbb{Q}$. -/
theorem ratGerms_pole_separation :
    ratGeneralGerm.poleExp = 1 ∧ ratYoshidaGerm.poleExp = 2 ∧
      ExactPoleOrder ratGeneralGerm 1 ∧ ExactPoleOrder ratYoshidaGerm 2 :=
  ⟨rfl, rfl, (exactPoleOrder_generalExtGerm (by norm_num [eval_add, eval_C, eval_X])).1,
    (exactPoleOrder_yoshidaExtGerm (by norm_num [eval_add, eval_C, eval_X])).1⟩
/-- Ground verification of `polyUnitTwo`, `polyUnitThree`, `polyUnitFive`, and `polySpinor`. -/
theorem polySpinor_properties :
    polySpinor.alpha = polyUnitTwo ∧ polySpinor.beta = polyUnitThree ∧
      polySpinor.similitude = polyUnitFive ∧ polySpinor.toMatrix.det = C (25 : ℚ) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  dsimp [SpinorParam.toMatrix, polySpinor]
  rw [det_spinorDiag]
  change (C (5 : ℚ)) ^ 2 = C (25 : ℚ)
  rw [← C_pow]
  norm_num
/-- Ground verification of `polyLift` Hodge-Tate weights, Frobenius fields, and regularity. -/
theorem polyLift_properties :
    SpinorLift.hodge polyLift = ![7, 5, 2, 0] ∧ polyLift.frobBase = polyUnitThree ∧
      polyLift.frobTwist = polyUnitFive ∧ IsRegularLift polyLift := by
  have hreg : IsRegularLift polyLift := by
    dsimp [IsRegularLift, IsSiegelRegular, polyLift]
    omega
  exact ⟨vec4_ext rfl rfl rfl rfl, rfl, rfl, hreg⟩
/-- Ground verification of `polyGeneralGerm` and `polyLift.localParam` over $\mathbb{Q}[X]$. -/
theorem polyGeneralGerm_properties :
    polyLift.localParam 0 = polySpinor ∧ polyGeneralGerm.poleExp = 1 ∧
      ExactPoleOrder polyGeneralGerm 1 := by
  have hl : polyLift.localParam 0 = polySpinor := by
    dsimp [polyLift, polySpinor]
    rw [pow_one, pow_one, pow_one]
  have hne : (C (C (2 : ℚ)) + (X : Polynomial (Polynomial ℚ))).eval 1 ≠ 0 := by
    intro h0
    have hc0 : ((C (2 : ℚ) + 1 : Polynomial ℚ)).coeff 0 = 0 := by
      simpa only [eval_add, eval_C, eval_X, coeff_zero] using
        congrArg (fun p : Polynomial ℚ => p.coeff 0) h0
    norm_num at hc0
  exact ⟨hl, rfl, (exactPoleOrder_generalExtGerm hne).1⟩

end NumberTheory.Automorphic.SpinorGl4Transfr
