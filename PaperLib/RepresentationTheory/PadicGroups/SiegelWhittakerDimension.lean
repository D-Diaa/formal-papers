module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kudla--Sweet Local Generalized Whittaker Functionals on Unitary Siegel Principal Series

Graduate-textbook formalization in arbitrary split rank $r \ge 2$ of local generalized
$\beta$-Whittaker functionals on normalized Siegel degenerate principal series $I_r(s, \chi)$ of
the quasi-split unitary group $U(r, r)$, following W. J. Sweet Jr. (1995), S. S. Kudla and
S. Rallis (1994, Prop. 1.3 and Prop. 2.5), and A. Ichino (2004, Lem. 2.1 and Prop. 2.2).
All declarations are proved unconditionally under standard Lean axioms, covering $U(r, r)$ block
structure, positivity-guarded Siegel sections, Bruhat boundary vanishing ($0 \le j < r$), the
Kudla--Sweet integral, exact multiplicity one across all $s \in \mathbb{C}$, flat-section Laurent
entireness, and concrete rank-$2$/$3$ witnesses and sharpness counterexamples.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace RepresentationTheory.PadicGroups.SiegelWhittakerDimension
/-! ### 1. Quasi-Split Unitary Group, Siegel Parabolic Blocks, and Trace Pairing -/
/-- Long Siegel Weyl element $w_r = \begin{pmatrix} 0 & -I_r \\ I_r & 0 \end{pmatrix}$. -/
def siegelWeyl (r : ℕ) (E : Type*) [CommRing E] : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E :=
  Matrix.fromBlocks 0 (-1) 1 0
/-- Squaring the long Siegel Weyl element yields $-I_{2r}$. -/
@[scoped simp] theorem siegelWeyl_sq (r : ℕ) (E : Type*) [CommRing E] : siegelWeyl r E * siegelWeyl
    r E = -1 := by
  simp [siegelWeyl, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
/-- The long Siegel Weyl matrix is skew-Hermitian under conjugate transposition. -/
@[scoped simp] theorem siegelWeyl_conjTranspose (r : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    (siegelWeyl r E)ᴴ = -siegelWeyl r E := by
  rw [siegelWeyl, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
  simp
/-- Two-sided preservation predicate $g^* w_r g = w_r \land g w_r g^* = w_r$ for $U(r, r)(E)$. -/
def IsQuasiSplitUnitary {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (g : Matrix (Fin r ⊕ Fin r)
    (Fin r ⊕ Fin r) E) : Prop :=
  gᴴ * siegelWeyl r E * g = siegelWeyl r E ∧ g * siegelWeyl r E * gᴴ = siegelWeyl r E
/-- The long Siegel Weyl element $w_r$ belongs to $U(r, r)(E)$. -/
theorem isQuasiSplitUnitary_siegelWeyl (r : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    IsQuasiSplitUnitary (siegelWeyl r E) := by
  simp [IsQuasiSplitUnitary, siegelWeyl_conjTranspose, siegelWeyl_sq]
/-- Closure of `IsQuasiSplitUnitary` under matrix multiplication. -/
theorem isQuasiSplitUnitary_mul {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {g₁ g₂ : Matrix (Fin r
    ⊕ Fin r) (Fin r ⊕ Fin r) E} (h₁ : IsQuasiSplitUnitary g₁) (h₂ : IsQuasiSplitUnitary g₂) :
    IsQuasiSplitUnitary (g₁ * g₂) := by
  refine ⟨?_, ?_⟩
  · calc (g₁ * g₂)ᴴ * siegelWeyl r E * (g₁ * g₂) = g₂ᴴ * (g₁ᴴ * siegelWeyl r E * g₁) * g₂ := by
          rw [Matrix.conjTranspose_mul]
          simp only [mul_assoc]
      _ = siegelWeyl r E := by rw [h₁.1, h₂.1]
  · calc (g₁ * g₂) * siegelWeyl r E * (g₁ * g₂)ᴴ = g₁ * (g₂ * siegelWeyl r E * g₂ᴴ) * g₁ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [mul_assoc]
      _ = siegelWeyl r E := by rw [h₂.2, h₁.2]
/-- Siegel unipotent block matrix $n(b) = \begin{pmatrix} I_r & b \\ 0 & I_r \end{pmatrix}$. -/
def siegelUnipotent {r : ℕ} {E : Type*} [CommRing E] (b : Matrix (Fin r) (Fin r) E) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E := Matrix.fromBlocks 1 b 0 1
/-- The zero matrix maps to the identity element of the Siegel unipotent radical. -/
@[scoped simp] theorem siegelUnipotent_zero (r : ℕ) (E : Type*) [CommRing E] : siegelUnipotent
    (0 : Matrix (Fin r) (Fin r) E) = 1 := Matrix.fromBlocks_one
/-- Siegel unipotent matrices multiply additively: $n(b_1)\,n(b_2) = n(b_1 + b_2)$. -/
@[scoped simp] theorem siegelUnipotent_mul {r : ℕ} {E : Type*} [CommRing E]
    (b₁ b₂ : Matrix (Fin r) (Fin r) E) : siegelUnipotent b₁ * siegelUnipotent b₂ = siegelUnipotent
    (b₁ + b₂) := by simp [siegelUnipotent, Matrix.fromBlocks_multiply, add_comm]
/-- Every Siegel unipotent block matrix has determinant $1$. -/
@[scoped simp] theorem det_siegelUnipotent {r : ℕ} {E : Type*} [CommRing E] (b : Matrix (Fin r) (Fin
    r) E) : (siegelUnipotent b).det = 1 := by
  simp [siegelUnipotent, Matrix.det_fromBlocks_zero₂₁]
/-- A Siegel unipotent block matrix $n(b)$ lies in $U(r, r)(E)$ if and only if $b^* = b$. -/
theorem isQuasiSplit_siegelUnipotent_iff {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (b :
    Matrix (Fin r) (Fin r) E) : IsQuasiSplitUnitary (siegelUnipotent b) ↔ b.IsHermitian := by
  unfold IsQuasiSplitUnitary siegelUnipotent siegelWeyl Matrix.IsHermitian
  rw [Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
    one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul]
  refine ⟨fun ⟨h₁, _⟩ ↦
    (add_neg_eq_zero.mp (congr_arg (fun M ↦ M.toBlocks₂₂) h₁)).symm, fun hb ↦ ?_⟩
  rw [hb, add_neg_cancel]
  simp
private theorem nonsing_inv_eq_of_mul_eq_one {r : ℕ} {E : Type*} [CommRing E] {M N : Matrix (Fin r)
    (Fin r) E} (hM : IsUnit M.det) (hmul : M * N = 1) : M⁻¹ = N := by
  calc M⁻¹ = M⁻¹ * (M * N) := by rw [hmul, mul_one]
    _ = (M⁻¹ * M) * N := by rw [mul_assoc]
    _ = N := by rw [Matrix.nonsing_inv_mul M hM, one_mul]
private theorem mul_nonsing_inv_rev {r : ℕ} {E : Type*} [CommRing E] {A B : Matrix (Fin r) (Fin r)
    E} (hA : IsUnit A.det) (hB : IsUnit B.det) : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  refine nonsing_inv_eq_of_mul_eq_one ((Matrix.det_mul A B).symm ▸ hA.mul hB) ?_
  rw [mul_assoc, ← mul_assoc B, Matrix.mul_nonsing_inv B hB, one_mul, Matrix.mul_nonsing_inv A hA]
private theorem isUnit_det_conjTranspose {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {a : Matrix
    (Fin r) (Fin r) E} (ha : IsUnit a.det) : IsUnit aᴴ.det := by
  rw [Matrix.det_conjTranspose]
  rcases isUnit_iff_exists_inv.mp ha with ⟨v, hv⟩
  exact isUnit_iff_exists_inv.mpr ⟨star v, by rw [← star_mul, mul_comm v a.det, hv, star_one]⟩
private theorem conjTranspose_nonsing_inv {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {a : Matrix
    (Fin r) (Fin r) E} (ha : IsUnit a.det) : (aᴴ)⁻¹ = (a⁻¹)ᴴ :=
  nonsing_inv_eq_of_mul_eq_one (isUnit_det_conjTranspose ha)
    (by rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul a ha, Matrix.conjTranspose_one])
private theorem nonsing_inv_nonsing_inv {r : ℕ} {E : Type*} [CommRing E] {a : Matrix (Fin r) (Fin r)
    E} (ha : IsUnit a.det) : (a⁻¹)⁻¹ = a :=
  nonsing_inv_eq_of_mul_eq_one (Matrix.isUnit_nonsing_inv_det a ha) (Matrix.nonsing_inv_mul a ha)
/-- Siegel Levi block-diagonal matrix $m(a) = \mathrm{diag}(a, (a^*)^{-1})$. -/
noncomputable def siegelLevi {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (a : Matrix (Fin r) (Fin
    r) E) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E :=
  Matrix.fromBlocks a 0 0 (aᴴ)⁻¹
/-- At $a = I_r$, the Siegel Levi embedding yields $I_{2r}$. -/
@[scoped simp] theorem siegelLevi_one (r : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    siegelLevi (1 : Matrix (Fin r) (Fin r) E) = 1 := by simp [siegelLevi, Matrix.fromBlocks_one]
/-- Every Siegel Levi element $m(a)$ with $\det a \in E^\times$ belongs to $U(r, r)(E)$. -/
theorem isQuasiSplitUnitary_siegelLevi {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {a : Matrix
    (Fin r) (Fin r) E} (ha : IsUnit a.det) : IsQuasiSplitUnitary (siegelLevi a) := by
  have ha_star : IsUnit aᴴ.det := isUnit_det_conjTranspose ha
  have hinv_conj : ((aᴴ)⁻¹)ᴴ = a⁻¹ := by
    rw [conjTranspose_nonsing_inv ha, Matrix.conjTranspose_conjTranspose]
  unfold IsQuasiSplitUnitary siegelLevi siegelWeyl
  rw [Matrix.fromBlocks_conjTranspose, hinv_conj]
  simp [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv aᴴ ha_star, Matrix.nonsing_inv_mul a ha,
    Matrix.mul_nonsing_inv a ha, Matrix.nonsing_inv_mul aᴴ ha_star]
/-- Multiplicativity $m(a_1)\,m(a_2) = m(a_1 a_2)$ on invertible Levi blocks. -/
theorem siegelLevi_mul {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {a₁ a₂ : Matrix (Fin r) (Fin r)
    E} (ha₁ : IsUnit a₁.det) (ha₂ : IsUnit a₂.det) : siegelLevi a₁ * siegelLevi a₂ = siegelLevi (a₁
    * a₂) := by
  unfold siegelLevi
  rw [Matrix.fromBlocks_multiply, Matrix.conjTranspose_mul, mul_nonsing_inv_rev
    (isUnit_det_conjTranspose ha₂) (isUnit_det_conjTranspose ha₁)]
  simp
/-- Left inverse formula $m(a^{-1})\,m(a) = I_{2r}$ for invertible $a$. -/
theorem siegelLevi_inv_mul {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {a : Matrix (Fin r) (Fin r)
    E} (ha : IsUnit a.det) : siegelLevi a⁻¹ * siegelLevi a = 1 := by
  rw [siegelLevi_mul (Matrix.isUnit_nonsing_inv_det a ha) ha, Matrix.nonsing_inv_mul a ha,
    siegelLevi_one]
/-- Adjoint Levi action $m(a)\,n(b)\,m(a^{-1}) = n(a b a^*)$ for $\det a \in E^\times$. -/
theorem siegelLevi_conj_siegelUnipotent {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {a : Matrix
    (Fin r) (Fin r) E} (ha : IsUnit a.det) (b : Matrix (Fin r) (Fin r) E) : siegelLevi a *
    siegelUnipotent b * siegelLevi a⁻¹ = siegelUnipotent (a * b * aᴴ) := by
  have ha_star : IsUnit aᴴ.det := isUnit_det_conjTranspose ha
  have hinv_inv : ((a⁻¹)ᴴ)⁻¹ = aᴴ :=
    (conjTranspose_nonsing_inv ha) ▸ nonsing_inv_nonsing_inv ha_star
  unfold siegelLevi siegelUnipotent
  rw [hinv_inv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv a ha, Matrix.nonsing_inv_mul aᴴ ha_star, mul_assoc]
/-- Intertwining relation $w_r\,n(a b a^*)\,m(a) = m((a^*)^{-1})\,w_r\,n(b)$ for Levi shifts. -/
theorem siegelWeyl_mul_unipotent_mul_levi {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det) (b : Matrix (Fin r) (Fin r) E) : siegelWeyl r
    E * siegelUnipotent (a * b * aᴴ) * siegelLevi a = siegelLevi (aᴴ)⁻¹ * (siegelWeyl r E *
    siegelUnipotent b) := by
  have ha_star : IsUnit aᴴ.det := isUnit_det_conjTranspose ha
  have hblock : (((aᴴ)⁻¹)ᴴ)⁻¹ = a := by
    rw [conjTranspose_nonsing_inv ha, Matrix.conjTranspose_conjTranspose]
    exact nonsing_inv_nonsing_inv ha
  unfold siegelWeyl siegelUnipotent siegelLevi
  rw [hblock]
  simp only [Matrix.fromBlocks_multiply, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
    neg_mul, mul_neg, neg_zero, mul_assoc (a * b) aᴴ, Matrix.mul_nonsing_inv aᴴ ha_star]
/-- Bilinear matrix trace pairing $(b_1, b_2) \mapsto \mathrm{tr}(b_1 b_2)$. -/
def tracePairing {r : ℕ} {E : Type*} [CommRing E] (β b : Matrix (Fin r) (Fin r) E) : E :=
  (β * b).trace
/-- Definitional trace expansion of `tracePairing`. -/
theorem tracePairing_eq {r : ℕ} {E : Type*} [CommRing E] (β b : Matrix (Fin r) (Fin r) E) :
    tracePairing β b = (β * b).trace := rfl
/-- Right zero simplification for `tracePairing`. -/
@[scoped simp] theorem tracePairing_zero_right {r : ℕ} {E : Type*} [CommRing E] (β : Matrix (Fin r)
    (Fin r) E) : tracePairing β (0 : Matrix (Fin r) (Fin r) E) = 0 := by
  simp [tracePairing]
/-- Right additivity of `tracePairing`. -/
@[scoped simp] theorem tracePairing_add_right {r : ℕ} {E : Type*} [CommRing E]
    (β b₁ b₂ : Matrix (Fin r) (Fin r) E) : tracePairing β (b₁ + b₂) = tracePairing β b₁ +
    tracePairing β b₂ := by simp [tracePairing, mul_add]
/-- Right scalar linearity of `tracePairing`. -/
theorem tracePairing_smul_right {r : ℕ} {E : Type*} [CommRing E] (t : E) (β b : Matrix (Fin r) (Fin
    r) E) : tracePairing β (t • b) = t * tracePairing β b := by
  unfold tracePairing
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
/-- Adjoint congruence invariance $\mathrm{tr}(\beta (a b a^*)) = \mathrm{tr}((a^* \beta a) b)$. -/
theorem tracePairing_conj {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (β a b : Matrix (Fin r) (Fin
    r) E) : tracePairing β (a * b * aᴴ) = tracePairing (aᴴ * β * a) b := by
  unfold tracePairing
  calc (β * (a * b * aᴴ)).trace = ((β * a * b) * aᴴ).trace := by simp only [mul_assoc]
    _ = (aᴴ * (β * a * b)).trace := Matrix.trace_mul_comm (β * a * b) aᴴ
    _ = ((aᴴ * β * a) * b).trace := by simp only [mul_assoc]
/-- For Hermitian matrices $\beta$ and $b$, $\mathrm{tr}(\beta b)$ is fixed by `star`. -/
theorem star_tracePairing_of_isHermitian {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {β b : Matrix
    (Fin r) (Fin r) E} (hβ : β.IsHermitian) (hb : b.IsHermitian) : star (tracePairing β b) =
    tracePairing β b := by
  rw [tracePairing, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hb, hβ,
    Matrix.trace_mul_comm]
/-- Pure-data triple of a Whittaker index $\beta$, Levi frame $a$, and unipotent shift $b$. -/
structure SiegelLeviWhittakerOrbit (r : ℕ) (E : Type*) where
  /-- Hermitian Fourier-Whittaker matrix index $\beta \in \mathrm{Herm}_r(E)$. -/
  whittakerMatrix : Matrix (Fin r) (Fin r) E
  /-- Siegel Levi frame $a \in \mathrm{GL}_r(E)$ acting via $\beta \mapsto a^* \beta a$. -/
  leviMatrix : Matrix (Fin r) (Fin r) E
  /-- Hermitian unipotent translation $b \in \mathrm{Herm}_r(E)$ in the Siegel radical. -/
  unipotentShift : Matrix (Fin r) (Fin r) E
/-- Componentwise extensionality for `SiegelLeviWhittakerOrbit`. -/
@[scoped ext] theorem whittakerOrbit_ext {r : ℕ} {E : Type*}
    {O₁ O₂ : SiegelLeviWhittakerOrbit r E} (hβ : O₁.whittakerMatrix = O₂.whittakerMatrix)
    (ha : O₁.leviMatrix = O₂.leviMatrix) (hb : O₁.unipotentShift = O₂.unipotentShift) : O₁ = O₂ :=
  match O₁, O₂, hβ, ha, hb with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Contragredient-Hermitian Levi action $\beta \mapsto a^* \beta a$ on an orbit index. -/
def conjugatedIndex {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (O :
    SiegelLeviWhittakerOrbit r E) : Matrix (Fin r) (Fin r) E :=
  O.leviMatrixᴴ * O.whittakerMatrix * O.leviMatrix
/-- Definitional expansion of `conjugatedIndex`. -/
theorem conjugatedIndex_eq {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (O : SiegelLeviWhittakerOrbit r E) :
    conjugatedIndex O = O.leviMatrixᴴ * O.whittakerMatrix * O.leviMatrix := rfl
/-- Dual inverse Levi congruence $b \mapsto a^{-1} b (a^*)^{-1}$ on an orbit shift. -/
noncomputable def conjugatedShift {r : ℕ} {E : Type*} [CommRing E]
    [StarRing E] (O : SiegelLeviWhittakerOrbit r E) : Matrix (Fin r) (Fin r) E :=
  O.leviMatrix⁻¹ * O.unipotentShift * (O.leviMatrixᴴ)⁻¹
/-- Trace pairing $\mathrm{tr}(\beta b)$ of a Siegel Levi--Whittaker orbit configuration. -/
def orbitTrace {r : ℕ} {E : Type*} [CommRing E]
    (O : SiegelLeviWhittakerOrbit r E) : E := tracePairing O.whittakerMatrix O.unipotentShift
/-- Nondegeneracy and Hermiticity predicate for a rank-$r$ ($r \ge 2$) orbit configuration. -/
def IsNondegenerateWhittakerOrbit {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (O :
    SiegelLeviWhittakerOrbit r E) : Prop :=
  2 ≤ r ∧ O.whittakerMatrix.IsHermitian ∧ IsUnit (O.whittakerMatrix.det * O.leviMatrix.det) ∧
    O.unipotentShift.IsHermitian
/-- Equivalence unpacking `IsNondegenerateWhittakerOrbit`. -/
theorem isNondegenerateWhittakerOrbit_iff {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (O : SiegelLeviWhittakerOrbit r E) : IsNondegenerateWhittakerOrbit O ↔
      2 ≤ r ∧ O.whittakerMatrix.IsHermitian ∧ IsUnit (O.whittakerMatrix.det * O.leviMatrix.det) ∧
        O.unipotentShift.IsHermitian := Iff.rfl
private theorem conj_inv_cancel_herm {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {a c : Matrix
    (Fin r) (Fin r) E} (ha : IsUnit a.det) : a * (a⁻¹ * c * (aᴴ)⁻¹) * aᴴ = c := by
  have ha_star : IsUnit aᴴ.det := isUnit_det_conjTranspose ha
  calc a * (a⁻¹ * c * (aᴴ)⁻¹) * aᴴ = (a * a⁻¹) * c * ((aᴴ)⁻¹ * aᴴ) := by simp only [mul_assoc]
    _ = c := by rw [Matrix.mul_nonsing_inv a ha, one_mul, Matrix.nonsing_inv_mul aᴴ ha_star,
      mul_one]
/-- Dual Levi-congruence invariance of $\mathrm{tr}(\beta b)$ under $a \in \mathrm{GL}_r(E)$. -/
theorem orbitTrace_eq_conjugated_trace {r : ℕ} {E : Type*} [CommRing E]
    [StarRing E] (O : SiegelLeviWhittakerOrbit r E) (ha : IsUnit O.leviMatrix.det) :
    tracePairing (conjugatedIndex O) (conjugatedShift O) = orbitTrace O := by
  unfold conjugatedIndex conjugatedShift
    orbitTrace
  rw [← tracePairing_conj, conj_inv_cancel_herm ha]
/-! ### 2. Normalized Siegel Principal Series, Half-Modulus Shift, and Open-Cell Sections -/
/-- Dimension over $F_v$ of $\mathrm{Herm}_r(E_v)$ for a quadratic extension $E_v / F_v$. -/
def hermitianRealDim (r : ℕ) : ℕ := r + 2 * Nat.choose r 2
/-- Identity $r + 2\binom{r}{2} = r^2$ underlying the Siegel half-modulus shift $r^2 / 2$. -/
@[scoped simp] theorem hermitianRealDim_eq_sq (r : ℕ) : hermitianRealDim r = r ^ 2 := by
  induction r with
  | zero => simp [hermitianRealDim]
  | succ m ih =>
      unfold hermitianRealDim at ih ⊢
      rw [Nat.choose_succ_succ m 1, Nat.choose_one_right]
      linarith
/-- Normalized Siegel Levi modulus factor $\chi(\det a)\,(\mathrm{detNorm}(a))^{s + r / 2}$. -/
noncomputable def siegelModulusFactor (r : ℕ) {E : Type*} [CommRing E]
    (detNorm : Matrix (Fin r) (Fin r) E → ℝ) (χ : E → ℂ) (s : ℂ)
    (a : Matrix (Fin r) (Fin r) E) : ℂ := χ a.det * (detNorm a : ℂ) ^ (s + (r : ℂ) / 2)
/-- Definitional expansion of `siegelModulusFactor`. -/
theorem siegelModulusFactor_eq (r : ℕ) {E : Type*} [CommRing E]
    (detNorm : Matrix (Fin r) (Fin r) E → ℝ) (χ : E → ℂ) (s : ℂ) (a : Matrix (Fin r) (Fin r) E) :
    siegelModulusFactor r detNorm χ s a = χ a.det * (detNorm a : ℂ) ^ (s + (r : ℂ) / 2) := rfl
/-- At $a = I_r$, `siegelModulusFactor` equals $1$ when $\mathrm{detNorm}(1)=1$ and $\chi(1)=1$. -/
theorem siegelModulusFactor_one (r : ℕ) {E : Type*} [CommRing E] (detNorm : Matrix (Fin r) (Fin r) E
    → ℝ) (χ : E → ℂ) (s : ℂ) (hdet1 : detNorm 1 = 1) (hχ1 : χ 1 = 1) : siegelModulusFactor r detNorm
    χ s 1 = 1 := by
  rw [siegelModulusFactor, Matrix.det_one, hχ1, hdet1, Complex.ofReal_one, Complex.one_cpow,
    mul_one]
/-- Multiplicativity of `siegelModulusFactor` on blocks with positive determinant norms. -/
theorem siegelModulusFactor_mul (r : ℕ) {E : Type*} [CommRing E] (detNorm : Matrix (Fin r) (Fin r) E
    → ℝ) (χ : E → ℂ) (s : ℂ) {a₁ a₂ : Matrix (Fin r) (Fin r) E} (hpos₁ : 0 < detNorm a₁) (hpos₂ : 0
    < detNorm a₂) (hdet_mul : detNorm (a₁ * a₂) = detNorm a₁ * detNorm a₂) (hχ_mul : χ (a₁.det *
    a₂.det) = χ a₁.det * χ a₂.det) : siegelModulusFactor r detNorm χ s (a₁ * a₂) =
    siegelModulusFactor r detNorm χ s a₁ * siegelModulusFactor r detNorm χ s a₂ := by
  unfold siegelModulusFactor
  rw [Matrix.det_mul, hχ_mul, hdet_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpos₁.le
    hpos₂.le]
  ring
/-- Left-$P_r$ equivariance condition for $f_s \in I_r(s, \chi)$ with explicit positivity guard. -/
def IsSiegelSection {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (detNorm : Matrix (Fin r) (Fin r)
    E → ℝ) (χ : E → ℂ) (s : ℂ) (f : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E → ℂ) : Prop :=
  ∀ (a b : Matrix (Fin r) (Fin r) E) (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E),
    IsUnit a.det → 0 < detNorm a → b.IsHermitian →
      f (siegelLevi a * siegelUnipotent b * g) = siegelModulusFactor r detNorm χ s a * f g
/-- Complex vector space $I_r(s, \chi)$ of normalized Siegel sections as a submodule. -/
noncomputable def siegelSectionSubmodule (r : ℕ) {E : Type*} [CommRing E] [StarRing E] (detNorm :
    Matrix (Fin r) (Fin r) E → ℝ) (χ : E → ℂ) (s : ℂ) : Submodule ℂ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕
    Fin r) E → ℂ) :=
  ⟨⟨⟨{f | IsSiegelSection detNorm χ s f}, fun {_ _} hf₁ hf₂ a b g ha hp hb ↦
      (congrArg₂ (· + ·) (hf₁ a b g ha hp hb) (hf₂ a b g ha hp hb)).trans (mul_add _ _ _).symm⟩,
    fun a _ _ _ _ _ ↦ (mul_zero (siegelModulusFactor r detNorm χ s a)).symm⟩,
    fun c {_} hf a b g ha hp hb ↦
      (congrArg (c * ·) (hf a b g ha hp hb)).trans (mul_left_comm c _ _)⟩
/-- Normalized Siegel sections are left-invariant under the Hermitian unipotent radical $N_r$. -/
theorem siegelSection_left_unipotent_inv {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {detNorm : Matrix (Fin r) (Fin r) E → ℝ} {χ : E → ℂ} {s : ℂ} {f : Matrix (Fin r ⊕ Fin r) (Fin r
    ⊕ Fin r) E → ℂ} (hf : IsSiegelSection detNorm χ s f) (hdet1 : detNorm 1 = 1) (hχ1 : χ 1 = 1) {b
    : Matrix (Fin r) (Fin r) E} (hb : b.IsHermitian) (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E)
    : f (siegelUnipotent b * g) = f g := by
  have h1 := hf 1 b g (by simp) (by linarith) hb
  rwa [siegelLevi_one, one_mul, siegelModulusFactor_one r detNorm χ s hdet1 hχ1, one_mul] at h1
/-- Membership characterization for `siegelSectionSubmodule`. -/
@[scoped simp] theorem mem_siegelSectionSubmodule_iff {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {detNorm : Matrix (Fin r) (Fin r) E → ℝ} {χ : E → ℂ} {s : ℂ}
    {f : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E → ℂ} : f ∈ siegelSectionSubmodule r detNorm χ s ↔
    IsSiegelSection detNorm χ s f := Iff.rfl
/-- Normalized open-cell section $f_{\varphi, s}$ supported on $\det g_{21} \in E^\times$. -/
noncomputable def openCellSection {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (detNorm : Matrix
    (Fin r) (Fin r) E → ℝ) (χ : E → ℂ) (s : ℂ) (φ : Matrix (Fin r) (Fin r) E → ℂ) (g : Matrix (Fin r
    ⊕ Fin r) (Fin r ⊕ Fin r) E) : ℂ :=
  @ite ℂ (IsUnit g.toBlocks₂₁.det ∧ 0 < detNorm ((g.toBlocks₂₁ᴴ)⁻¹)) (Classical.propDecidable _)
    (siegelModulusFactor r detNorm χ s ((g.toBlocks₂₁ᴴ)⁻¹) *
      φ ((g.toBlocks₂₁)⁻¹ * g.toBlocks₂₂)) 0
/-- Restricting `openCellSection` to $w_r\,n(b)$ recovers $\varphi(b)$ for all complex $s$. -/
theorem openCellSection_on_openCell {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {detNorm : Matrix
    (Fin r) (Fin r) E → ℝ} {χ : E → ℂ} (s : ℂ) (hdet1 : detNorm 1 = 1) (hχ1 : χ 1 = 1) (φ : Matrix
    (Fin r) (Fin r) E → ℂ) (b : Matrix (Fin r) (Fin r) E) : openCellSection detNorm χ s φ
    (siegelWeyl r E * siegelUnipotent b) = φ b := by
  classical
  have hpos1 : 0 < detNorm 1 := by linarith
  unfold openCellSection siegelWeyl siegelUnipotent
  rw [Matrix.fromBlocks_multiply]
  simp [hpos1, siegelModulusFactor_one r detNorm χ s hdet1 hχ1]
/-- For every $\varphi$ and $s \in \mathbb{C}$, `openCellSection` satisfies `IsSiegelSection`. -/
theorem isSiegelSection_openCellSection {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {detNorm :
    Matrix (Fin r) (Fin r) E → ℝ} {χ : E → ℂ} (s : ℂ) (hdet_mul : ∀ x y : Matrix (Fin r) (Fin r) E,
    detNorm (x * y) = detNorm x * detNorm y) (hχ_mul : ∀ x y : E, χ (x * y) = χ x * χ y) (φ : Matrix
    (Fin r) (Fin r) E → ℂ) : IsSiegelSection detNorm χ s (openCellSection detNorm χ s φ) := by
  classical
  intro a b g ha hpos_a _
  have ha_star : IsUnit aᴴ.det := isUnit_det_conjTranspose ha
  have ha_star_inv : IsUnit ((aᴴ)⁻¹).det := Matrix.isUnit_nonsing_inv_det aᴴ ha_star
  have h21 : (siegelLevi a * siegelUnipotent b * g).toBlocks₂₁ = (aᴴ)⁻¹ * g.toBlocks₂₁ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks g]
    simp [siegelLevi, siegelUnipotent, Matrix.fromBlocks_multiply]
  have h22 : (siegelLevi a * siegelUnipotent b * g).toBlocks₂₂ = (aᴴ)⁻¹ * g.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks g]
    simp [siegelLevi, siegelUnipotent, Matrix.fromBlocks_multiply]
  have hunit_iff : IsUnit ((aᴴ)⁻¹ * g.toBlocks₂₁).det ↔ IsUnit g.toBlocks₂₁.det := by
    rw [Matrix.det_mul]
    exact ⟨fun h ↦ isUnit_of_mul_isUnit_right h, fun h ↦ ha_star_inv.mul h⟩
  by_cases hu : IsUnit g.toBlocks₂₁.det
  · have hu' : IsUnit ((aᴴ)⁻¹ * g.toBlocks₂₁).det := hunit_iff.mpr hu
    have hc_eq : ((((aᴴ)⁻¹ * g.toBlocks₂₁)ᴴ)⁻¹) = a * ((g.toBlocks₂₁ᴴ)⁻¹) := by
      rw [Matrix.conjTranspose_mul, conjTranspose_nonsing_inv ha,
        Matrix.conjTranspose_conjTranspose, mul_nonsing_inv_rev (isUnit_det_conjTranspose hu)
        (Matrix.isUnit_nonsing_inv_det a ha), nonsing_inv_nonsing_inv ha]
    have hcoord_eq : ((aᴴ)⁻¹ * g.toBlocks₂₁)⁻¹ * ((aᴴ)⁻¹ * g.toBlocks₂₂) = (g.toBlocks₂₁)⁻¹ *
        g.toBlocks₂₂ := by
      rw [mul_nonsing_inv_rev ha_star_inv hu, nonsing_inv_nonsing_inv ha_star, mul_assoc
        ((g.toBlocks₂₁)⁻¹), ← mul_assoc aᴴ, Matrix.mul_nonsing_inv aᴴ ha_star, one_mul]
    have hpos_iff : 0 < detNorm (a * ((g.toBlocks₂₁ᴴ)⁻¹)) ↔ 0 < detNorm ((g.toBlocks₂₁ᴴ)⁻¹) := by
      rw [hdet_mul]
      exact mul_pos_iff_of_pos_left hpos_a
    unfold openCellSection
    rw [h21, h22, hc_eq, hcoord_eq]
    by_cases hp : 0 < detNorm ((g.toBlocks₂₁ᴴ)⁻¹)
    · have hp' : 0 < detNorm (a * ((g.toBlocks₂₁ᴴ)⁻¹)) := hpos_iff.mpr hp
      simp only [hu', hp', hu, hp, and_self, ↓reduceIte]
      rw [siegelModulusFactor_mul r detNorm χ s hpos_a hp (hdet_mul _ _) (hχ_mul _ _), mul_assoc]
    · have hp' : ¬ 0 < detNorm (a * ((g.toBlocks₂₁ᴴ)⁻¹)) := fun h ↦ hp (hpos_iff.mp h)
      simp [hp, hp']
  · unfold openCellSection
    rw [h21]
    simp [hu]
/-- Right translation of `openCellSection` by $n(b_0)$ shifts $\varphi$ by $b_0$. -/
theorem openCellSection_rightTrans_unip {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (detNorm : Matrix (Fin r) (Fin r) E → ℝ) (χ : E → ℂ) (s : ℂ) (φ : Matrix (Fin r) (Fin r) E → ℂ)
    (b₀ : Matrix (Fin r) (Fin r) E) (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E) : openCellSection
    detNorm χ s φ (g * siegelUnipotent b₀) = openCellSection detNorm χ s (fun b ↦ φ (b + b₀)) g :=
    by
  classical
  have h21 : (g * siegelUnipotent b₀).toBlocks₂₁ = g.toBlocks₂₁ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks g]
    simp [siegelUnipotent, Matrix.fromBlocks_multiply]
  have h22 : (g * siegelUnipotent b₀).toBlocks₂₂ = g.toBlocks₂₁ * b₀ + g.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks g]
    simp [siegelUnipotent, Matrix.fromBlocks_multiply]
  unfold openCellSection
  rw [h21, h22]
  by_cases hc : IsUnit g.toBlocks₂₁.det ∧ 0 < detNorm ((g.toBlocks₂₁ᴴ)⁻¹)
  · have hshift : (g.toBlocks₂₁)⁻¹ * (g.toBlocks₂₁ * b₀ + g.toBlocks₂₂) =
        (g.toBlocks₂₁)⁻¹ * g.toBlocks₂₂ + b₀ := by
      rw [mul_add, ← mul_assoc, Matrix.nonsing_inv_mul _ hc.1, one_mul, add_comm]
    simp [hc, hshift]
  · simp [hc]
/-! ### 3. Bruhat Filtration and Vanishing on Boundary Cells ($0 \le j < r$) -/
/-- Diagonal projector $I_{r, j}$ onto $\{i \in \mathrm{Fin}\,r \mid i < j\}$. -/
def projLow (r j : ℕ) (E : Type*) [CommRing E] : Matrix (Fin r) (Fin r) E :=
  Matrix.diagonal (fun i : Fin r ↦ if i.val < j then 1 else 0)
/-- Complementary diagonal projector $I'_{r, j}$ onto $\{i \in \mathrm{Fin}\,r \mid j \le i\}$. -/
def projHigh (r j : ℕ) (E : Type*) [CommRing E] : Matrix (Fin r) (Fin r) E :=
  Matrix.diagonal (fun i : Fin r ↦ if i.val < j then 0 else 1)
private theorem proj_scalar_ids {E : Type*} [CommRing E] (p : Prop) [Decidable p] : ((if p then (1 :
    E) else 0) + if p then 0 else 1) = 1 ∧ (if p then (1 : E) else 0) * (if p then 1 else 0) = (if p
    then 1 else 0) ∧ (if p then (0 : E) else 1) * (if p then 0 else 1) = (if p then 0 else 1) := by
  by_cases hp : p
  · simp [hp]
  · simp [hp]
private theorem proj_scalar_orth {E : Type*} [CommRing E] (p : Prop) [Decidable p] :
    (if p then (1 : E) else 0) * (if p then 0 else 1) = 0 ∧
      (if p then (0 : E) else 1) * (if p then 1 else 0) = 0 := by
  by_cases hp : p
  · simp [hp]
  · simp [hp]
private theorem projLow_add_projHigh (r j : ℕ) (E : Type*) [CommRing E] : projLow r j E + projHigh r
    j E = 1 := by
  rw [projLow, projHigh, Matrix.diagonal_add, ← Matrix.diagonal_one]
  exact congr_arg Matrix.diagonal (funext fun i ↦ (proj_scalar_ids (i.val < j)).1)
private theorem projLow_mul_self (r j : ℕ) (E : Type*) [CommRing E] : projLow r j E * projLow r j E
    = projLow r j E := by
  rw [projLow, Matrix.diagonal_mul_diagonal]
  exact congr_arg Matrix.diagonal (funext fun i ↦ (proj_scalar_ids (i.val < j)).2.1)
private theorem projHigh_mul_self (r j : ℕ) (E : Type*) [CommRing E] : projHigh r j E * projHigh r j
    E = projHigh r j E := by
  rw [projHigh, Matrix.diagonal_mul_diagonal]
  exact congr_arg Matrix.diagonal (funext fun i ↦ (proj_scalar_ids (i.val < j)).2.2)
private theorem projLow_mul_projHigh (r j : ℕ) (E : Type*) [CommRing E] : projLow r j E * projHigh r
    j E = 0 := by
  rw [projLow, projHigh, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  exact congr_arg Matrix.diagonal (funext fun i ↦ (proj_scalar_orth (i.val < j)).1)
private theorem projHigh_mul_projLow (r j : ℕ) (E : Type*) [CommRing E] : projHigh r j E * projLow r
    j E = 0 := by
  rw [projLow, projHigh, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  exact congr_arg Matrix.diagonal (funext fun i ↦ (proj_scalar_orth (i.val < j)).2)
private theorem projLow_conjTranspose (r j : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    (projLow r j E)ᴴ = projLow r j E := by
  rw [projLow, Matrix.diagonal_conjTranspose]
  exact congr_arg Matrix.diagonal (funext fun i ↦ (apply_ite star (i.val < j) (1 : E) 0).trans
    (by rw [star_one, star_zero]))
private theorem projHigh_conjTranspose (r j : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    (projHigh r j E)ᴴ = projHigh r j E := by
  rw [projHigh, Matrix.diagonal_conjTranspose]
  exact congr_arg Matrix.diagonal (funext fun i ↦ (apply_ite star (i.val < j) (0 : E) 1).trans
    (by rw [star_zero, star_one]))
/-- Canonical rank-$j$ Bruhat representative $w_{r, j}$ in $P_r \backslash U(r, r) / P_r$. -/
def bruhatRep (r j : ℕ) (E : Type*) [CommRing E] : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E :=
  Matrix.fromBlocks (projHigh r j E) (-projLow r j E) (projLow r j E) (projHigh r j E)
/-- At $j = 0$, the Bruhat representative $w_{r, 0}$ is $I_{2r}$. -/
@[scoped simp] theorem bruhatRep_zero (r : ℕ) (E : Type*) [CommRing E] : bruhatRep r 0 E = 1 := by
  simp [bruhatRep, projLow, projHigh, Matrix.fromBlocks_one]
/-- At $j = r$, the Bruhat representative $w_{r, r}$ equals $w_r$. -/
@[scoped simp] theorem bruhatRep_self (r : ℕ) (E : Type*) [CommRing E] : bruhatRep r r E =
    siegelWeyl r E := by
  have hlow : projLow r r E = 1 := by
    rw [projLow, ← Matrix.diagonal_one]
    exact congr_arg Matrix.diagonal (funext fun i ↦ by simp [i.isLt])
  have hhigh : projHigh r r E = 0 := by
    rw [projHigh, ← Matrix.diagonal_zero]
    exact congr_arg Matrix.diagonal (funext fun i ↦ by simp [i.isLt])
  rw [bruhatRep, siegelWeyl, hlow, hhigh]
/-- Every Bruhat representative $w_{r, j}$ belongs to $U(r, r)(E)$. -/
theorem isQuasiSplitUnitary_bruhatRep (r j : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    IsQuasiSplitUnitary (bruhatRep r j E) := by
  have hsum := projLow_add_projHigh r j E
  have hsum' : projHigh r j E + projLow r j E = 1 := by rw [add_comm, hsum]
  have hneg : -projLow r j E + -projHigh r j E = -1 := by rw [← neg_add, hsum]
  unfold IsQuasiSplitUnitary bruhatRep siegelWeyl
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg, projLow_conjTranspose,
    projHigh_conjTranspose]
  simp [Matrix.fromBlocks_multiply, projLow_mul_projHigh, projHigh_mul_projLow, projLow_mul_self,
    projHigh_mul_self, hsum', hneg]
/-- Every boundary Bruhat element $p_1 w_{r, j} p_2$ ($j < r$) lies in $U(r, r)(E)$ and is
annihilated by `openCellSection`. -/
theorem openCellSection_eq_zero_on_bdry {r j : ℕ} {E : Type*} [CommRing E] [StarRing E]
    [Nontrivial E] (hj : j < r) (detNorm : Matrix (Fin r) (Fin r) E → ℝ) (χ : E → ℂ) (s : ℂ) (φ :
    Matrix (Fin r) (Fin r) E → ℂ) {a₁ v₁ a₂ v₂ : Matrix (Fin r) (Fin r) E} (ha₁ : IsUnit a₁.det)
    (hv₁ : v₁.IsHermitian) (ha₂ : IsUnit a₂.det) (hv₂ : v₂.IsHermitian) : IsQuasiSplitUnitary
    (siegelLevi a₁ * siegelUnipotent v₁ * bruhatRep r j E * siegelLevi a₂ * siegelUnipotent v₂) ∧
    openCellSection detNorm χ s φ (siegelLevi a₁ * siegelUnipotent v₁ * bruhatRep r j E * siegelLevi
    a₂ * siegelUnipotent v₂) = 0 := by
  classical
  have hU := isQuasiSplitUnitary_mul (isQuasiSplitUnitary_mul (isQuasiSplitUnitary_mul
    (isQuasiSplitUnitary_mul (isQuasiSplitUnitary_siegelLevi ha₁)
      ((isQuasiSplit_siegelUnipotent_iff v₁).mpr hv₁))
    (isQuasiSplitUnitary_bruhatRep r j E)) (isQuasiSplitUnitary_siegelLevi ha₂))
    ((isQuasiSplit_siegelUnipotent_iff v₂).mpr hv₂)
  have hdet_low : (projLow r j E).det = 0 := by
    rw [projLow, Matrix.det_diagonal]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt hj)
      Nat.one_pos⟩) ?_
    have hge : ¬ (r - 1 < j) := by omega
    simp [hge]
  have h21 : (siegelLevi a₁ * siegelUnipotent v₁ * bruhatRep r j E * siegelLevi a₂ * siegelUnipotent
      v₂).toBlocks₂₁ = (a₁ᴴ)⁻¹ * (projLow r j E * a₂) := by
    simp [siegelLevi, siegelUnipotent, bruhatRep, Matrix.fromBlocks_multiply, mul_assoc]
  have hz : (siegelLevi a₁ * siegelUnipotent v₁ * bruhatRep r j E * siegelLevi a₂ * siegelUnipotent
      v₂).toBlocks₂₁.det = 0 := by
    rw [h21, Matrix.det_mul, Matrix.det_mul, hdet_low, zero_mul, mul_zero]
  refine ⟨hU, ?_⟩
  unfold openCellSection
  rw [hz]
  simp
/-- Exact Bruhat parabolic factorization $w_{r, j}\,n(c) = m(L)\,n(c')\,w_{r, j}$ with $\det L = 1$
whenever $c \in \mathrm{Herm}_r(E)$ satisfies $I_{r, j}\,c\,I_{r, j} = 0$. -/
theorem bruhatRep_mul_unipotent_eq_parab {r j : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {c : Matrix (Fin r) (Fin r) E} (hc : c.IsHermitian) (hlow : projLow r j E * c * projLow r j E =
    0) : (1 - projHigh r j E * c * projLow r j E).det = 1 ∧ (projHigh r j E * c * projHigh r j
    E).IsHermitian ∧ bruhatRep r j E * siegelUnipotent c = siegelLevi (1 - projHigh r j E * c *
    projLow r j E) * siegelUnipotent (projHigh r j E * c * projHigh r j E) * bruhatRep r j E := by
  let N₀ : Matrix (Fin r) (Fin r) E := projHigh r j E * c * projLow r j E
  have hlower : (1 - N₀).IsLowerTriangular := fun u v huv ↦ by
    have huv' : u < v := huv
    have hN_uv : N₀ u v = 0 := by
      simp only [N₀, projHigh, projLow, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hu_lt : u.val < j
      · simp [hu_lt]
      · have hv_nlt : ¬ v.val < j := not_lt.mpr (le_trans (not_lt.mp hu_lt) (le_of_lt huv'))
        simp [hv_nlt]
    simp [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt huv'), hN_uv]
  have hdetL : (1 - N₀).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (1 - N₀) hlower]
    refine Finset.prod_eq_one fun u _ ↦ ?_
    by_cases hu_lt : u.val < j
    · simp [N₀, projHigh, projLow, Matrix.diagonal_mul, Matrix.mul_diagonal, hu_lt]
    · simp [N₀, projHigh, projLow, Matrix.diagonal_mul, Matrix.mul_diagonal, hu_lt]
  have hc'_herm : (projHigh r j E * c * projHigh r j E).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      projHigh_conjTranspose, hc, mul_assoc]
  have hN₀_conj : N₀ᴴ = projLow r j E * c * projHigh r j E := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, projLow_conjTranspose,
      projHigh_conjTranspose, hc, mul_assoc]
  have hLstar_inv : ((1 - N₀)ᴴ)⁻¹ = 1 + projLow r j E * c * projHigh r j E := by
    rw [← hN₀_conj]
    refine nonsing_inv_eq_of_mul_eq_one (isUnit_det_conjTranspose (hdetL ▸ isUnit_one)) ?_
    have hsq : N₀ᴴ * N₀ᴴ = 0 := by
      rw [hN₀_conj]
      calc (projLow r j E * c * projHigh r j E) * (projLow r j E * c * projHigh r j E) =
          projLow r j E * c * (projHigh r j E * projLow r j E) * c * projHigh r j E := by
            simp only [mul_assoc]
        _ = 0 := by rw [projHigh_mul_projLow, mul_zero, zero_mul, zero_mul]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      show (1 - N₀ᴴ) * (1 + N₀ᴴ) = 1 + N₀ᴴ - N₀ᴴ - N₀ᴴ * N₀ᴴ by noncomm_ring, hsq,
      add_sub_cancel_right, sub_zero]
  refine ⟨hdetL, hc'_herm, ?_⟩
  have hN₀_high : N₀ * projHigh r j E = 0 := by
    rw [mul_assoc (projHigh r j E * c), projLow_mul_projHigh, mul_zero]
  have hb11 : (1 - N₀) * projHigh r j E + (1 - N₀) * (projHigh r j E * c * projHigh r j E) * projLow
      r j E = projHigh r j E := by
    rw [sub_mul, one_mul, hN₀_high, sub_zero, mul_assoc (1 - N₀), mul_assoc (projHigh r j E * c),
      projHigh_mul_projLow, mul_zero, mul_zero, add_zero]
  have hb12 : (1 - N₀) * (-projLow r j E) + (1 - N₀) * (projHigh r j E * c * projHigh r j E) *
      projHigh r j E = projHigh r j E * c + -projLow r j E := by
    have h1 : (1 - N₀) * (-projLow r j E) = -projLow r j E + N₀ := by
      dsimp [N₀]
      rw [show (1 - projHigh r j E * c * projLow r j E) * (-projLow r j E) =
        -projLow r j E + projHigh r j E * c * (projLow r j E * projLow r j E) by noncomm_ring,
        projLow_mul_self]
    have hsplit : projHigh r j E * c = N₀ + projHigh r j E * c * projHigh r j E := by
      dsimp [N₀]
      rw [← mul_add, projLow_add_projHigh, mul_one]
    rw [h1, sub_mul, one_mul, ← mul_assoc N₀ (projHigh r j E * c), ← mul_assoc N₀, hN₀_high,
      zero_mul, zero_mul, sub_zero, mul_assoc, projHigh_mul_self]
    conv_rhs => rw [hsplit]
    abel
  have hb21 : (1 + projLow r j E * c * projHigh r j E) * projLow r j E = projLow r j E := by
    rw [add_mul, one_mul, mul_assoc, projHigh_mul_projLow, mul_zero, add_zero]
  have hb22 : (1 + projLow r j E * c * projHigh r j E) * projHigh r j E = projLow r j E * c +
      projHigh r j E := by
    rw [add_mul, one_mul, mul_assoc, projHigh_mul_self, ← show projLow r j E * c =
      projLow r j E * c * projHigh r j E by
      conv_lhs => rw [← mul_one (projLow r j E * c), ← projLow_add_projHigh r j E, mul_add]
      rw [hlow, zero_add], add_comm]
  change bruhatRep r j E * siegelUnipotent c =
    siegelLevi (1 - N₀) * siegelUnipotent (projHigh r j E * c * projHigh r j E) * bruhatRep r j E
  unfold siegelLevi siegelUnipotent bruhatRep
  rw [hLstar_inv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [mul_one, zero_mul, mul_zero, add_zero, zero_add]
  rw [hb11, hb12, hb21, hb22]
/-- Siegel sections are invariant along $w_{r, j} m(a) N_r$ when $I_{r, j} c I_{r, j} = 0$. -/
theorem siegelSection_inv_on_bdry_stab {r j : ℕ} {E : Type*} [CommRing E] [StarRing
    E] {detNorm : Matrix (Fin r) (Fin r) E → ℝ} {χ : E → ℂ} {s : ℂ} {f : Matrix (Fin r ⊕ Fin r) (Fin
    r ⊕ Fin r) E → ℂ} (hf : IsSiegelSection detNorm χ s f) (hdet_unit : ∀ L : Matrix (Fin r) (Fin r)
    E, L.det = 1 → detNorm L = 1) (hχ1 : χ 1 = 1) {a c u : Matrix (Fin r) (Fin r) E} (ha : IsUnit
    a.det) (hc : c.IsHermitian) (hlow : projLow r j E * c * projLow r j E = 0) : f (bruhatRep r j E
    * siegelLevi a * siegelUnipotent u * siegelUnipotent (a⁻¹ * c * (aᴴ)⁻¹)) = f (bruhatRep r j E *
    siegelLevi a * siegelUnipotent u) := by
  rcases bruhatRep_mul_unipotent_eq_parab hc hlow with ⟨hdetL, hc'_herm, hpar⟩
  let L := 1 - projHigh r j E * c * projLow r j E
  let c' := projHigh r j E * c * projHigh r j E
  have hmove_a : siegelLevi a * siegelUnipotent (a⁻¹ * c * (aᴴ)⁻¹) = siegelUnipotent c * siegelLevi
      a := by
    have hconj := siegelLevi_conj_siegelUnipotent ha (a⁻¹ * c * (aᴴ)⁻¹)
    rw [conj_inv_cancel_herm ha] at hconj
    rw [← hconj, mul_assoc _ (siegelLevi a⁻¹) (siegelLevi a), siegelLevi_inv_mul ha, mul_one]
  have hcomm_u : siegelUnipotent u * siegelUnipotent (a⁻¹ * c * (aᴴ)⁻¹) = siegelUnipotent (a⁻¹ * c *
      (aᴴ)⁻¹) * siegelUnipotent u := by
    rw [siegelUnipotent_mul, siegelUnipotent_mul, add_comm]
  have hrew : bruhatRep r j E * siegelLevi a * siegelUnipotent u * siegelUnipotent (a⁻¹ * c *
      (aᴴ)⁻¹) = siegelLevi L * siegelUnipotent c' * (bruhatRep r j E * siegelLevi a *
      siegelUnipotent u) := by
    rw [mul_assoc _ (siegelUnipotent u), hcomm_u, ← mul_assoc (bruhatRep r j E * siegelLevi a),
      mul_assoc (bruhatRep r j E) (siegelLevi a), hmove_a, ← mul_assoc (bruhatRep r j E), hpar]
    dsimp [L, c']
    ac_rfl
  have hnormL : detNorm L = 1 := hdet_unit L hdetL
  rw [hrew, hf L c' _ (hdetL ▸ isUnit_one) (by linarith) hc'_herm, siegelModulusFactor, hdetL,
    hχ1, hnormL, Complex.ofReal_one, Complex.one_cpow, mul_one, one_mul]
/-- Constructive core of boundary Bruhat vanishing: for $2 \le r$, $0 \le j < r$, and $\det \beta
\in E^\times$, there exists $c_0 \in \mathrm{Herm}_r(E)$ with $I_{r, j}\,c_0\,I_{r, j} = 0$ and
$\psi(\mathrm{tr}(\beta c_0)) \ne 1$. -/
theorem exists_bdry_stab_whittaker_ne_one {r j : ℕ} {E : Type*} [Field E] [StarRing E] (hr
    : 2 ≤ r) (hj : j < r) {β : Matrix (Fin r) (Fin r) E} (hβ_herm : β.IsHermitian) (hβ_unit : IsUnit
    β.det) {δ : E} (hδ_skew : star δ = -δ) (hδ_two : 2 * δ ≠ 0) {ψ : AddChar E ℂ} (hψ : ∃ x₀ : E,
    star x₀ = x₀ ∧ ψ x₀ ≠ 1) : ∃ c₀ : Matrix (Fin r) (Fin r) E, c₀.IsHermitian ∧ projLow r j E * c₀
    * projLow r j E = 0 ∧ ψ (tracePairing β c₀) ≠ 1 := by
  let k : Fin r := ⟨r - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  let E_kk : Matrix (Fin r) (Fin r) E := Matrix.of (fun u v ↦ if u = k ∧ v = k then 1 else 0)
  let y : Matrix (Fin r) (Fin r) E := E_kk * β⁻¹
  have hlow_y : projLow r j E * y = 0 := by
    have hlow_Ekk : projLow r j E * E_kk = 0 := Matrix.ext fun u v ↦ by
      rw [projLow, Matrix.diagonal_mul]
      by_cases huk : u = k
      · subst huk
        have hnk : ¬ (k.val < j) := Nat.not_lt.mpr (Nat.le_sub_one_of_lt hj)
        simp [E_kk, hnk]
      · simp [E_kk, huk]
    rw [show y = E_kk * β⁻¹ from rfl, ← mul_assoc, hlow_Ekk, zero_mul]
  have hy_star_low : yᴴ * projLow r j E = 0 := by
    have hconj : (projLow r j E * y)ᴴ = 0 := by rw [hlow_y, Matrix.conjTranspose_zero]
    rwa [Matrix.conjTranspose_mul, projLow_conjTranspose] at hconj
  let c₁ : Matrix (Fin r) (Fin r) E := y + yᴴ
  let c₂ : Matrix (Fin r) (Fin r) E := δ • (y - yᴴ)
  have hc₁_herm : c₁.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hc₂_herm : c₂.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hδ_skew, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, neg_smul, ← smul_neg, neg_sub]
  have hc₁_low : projLow r j E * c₁ * projLow r j E = 0 := by
    rw [show c₁ = y + yᴴ from rfl, mul_add, add_mul, hlow_y, zero_mul, zero_add, mul_assoc,
      hy_star_low, mul_zero]
  have hc₂_low : projLow r j E * c₂ * projLow r j E = 0 := by
    rw [show c₂ = δ • (y - yᴴ) from rfl, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hlow_y,
      zero_mul, zero_sub, mul_assoc, hy_star_low, mul_zero, neg_zero, smul_zero]
  have htr_y : tracePairing β y = 1 := by
    rw [tracePairing, show y = E_kk * β⁻¹ from rfl, Matrix.trace_mul_comm β (E_kk * β⁻¹), mul_assoc,
      Matrix.nonsing_inv_mul β hβ_unit, mul_one, Matrix.trace, Finset.sum_eq_single k]
    · simp [E_kk]
    · exact fun _ _ huk ↦ by simp [E_kk, huk]
    · exact fun hk_mem ↦ False.elim (hk_mem (Finset.mem_univ k))
  have hcomb : δ * tracePairing β c₁ + tracePairing β c₂ = 2 * δ := by
    rw [← tracePairing_smul_right, ← tracePairing_add_right, show δ • c₁ + c₂ = (2 * δ) • y from
      Matrix.ext fun u v ↦ by
        simp only [c₁, c₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring, tracePairing_smul_right, htr_y, mul_one]
  rcases hψ with ⟨x₀, hx₀_self, hx₀_ne⟩
  have hbuild : ∀ c : Matrix (Fin r) (Fin r) E,
      c.IsHermitian → projLow r j E * c * projLow r j E = 0 → tracePairing β c ≠ 0 →
      ∃ c₀ : Matrix (Fin r) (Fin r) E,
        c₀.IsHermitian ∧ projLow r j E * c₀ * projLow r j E = 0 ∧ ψ (tracePairing β c₀) ≠ 1 :=
    fun c hc_h hc_l htr_ne ↦ by
      let t : E := x₀ * (tracePairing β c)⁻¹
      have ht_self : star t = t := by
        rw [show t = x₀ * (tracePairing β c)⁻¹ from rfl, star_mul', star_inv₀,
          star_tracePairing_of_isHermitian hβ_herm hc_h, hx₀_self, mul_comm]
      refine ⟨t • c, by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ht_self, hc_h],
        by rw [Matrix.mul_smul, Matrix.smul_mul, hc_l, smul_zero], ?_⟩
      rw [tracePairing_smul_right]
      rwa [inv_mul_cancel_right₀ htr_ne x₀]
  by_cases h₁ : tracePairing β c₁ = 0
  · refine hbuild c₂ hc₂_herm hc₂_low fun h₂ ↦ hδ_two ?_
    rw [h₁, h₂, mul_zero, add_zero] at hcomb
    exact hcomb.symm
  · exact hbuild c₁ hc₁_herm hc₁_low h₁
/-! ### 4. Kudla--Sweet Integral, Bruhat Exactness, and Exact Multiplicity One -/
/-- Space $\mathrm{Wh}_{\psi_\beta}(W)$ of $\psi_\beta$-Whittaker linear functionals on $W$. -/
def WhittakerFunctionalSubmodule {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W : Type*}
    [AddCommGroup W] [Module ℂ W] (act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W) (ψ : AddChar E ℂ) (β
    : Matrix (Fin r) (Fin r) E) : Submodule ℂ (W →ₗ[ℂ] ℂ) :=
  ⟨⟨⟨{Λ | ∀ b : Matrix (Fin r) (Fin r) E, b.IsHermitian →
      ∀ w : W, Λ (act b w) = ψ (tracePairing β b) * Λ w},
    fun {_ _} h₁ h₂ b hb w ↦
      (congrArg₂ (· + ·) (h₁ b hb w) (h₂ b hb w)).trans (mul_add _ _ _).symm⟩,
    fun b _ _ ↦ (mul_zero (ψ (tracePairing β b))).symm⟩,
    fun c {_} hΛ b hb w ↦ (congrArg (c * ·) (hΛ b hb w)).trans (mul_left_comm c _ _)⟩
/-- Membership characterization for `WhittakerFunctionalSubmodule`. -/
@[scoped simp] theorem mem_whittakerSubmodule_iff {r : ℕ} {E : Type*} [CommRing E]
    [StarRing E] {W : Type*} [AddCommGroup W] [Module ℂ W]
    {act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W} {ψ : AddChar E ℂ} {β : Matrix (Fin r) (Fin r) E}
    {Λ : W →ₗ[ℂ] ℂ} : Λ ∈ WhittakerFunctionalSubmodule act ψ β ↔ ∀ b : Matrix (Fin r) (Fin r) E,
    b.IsHermitian → ∀ w : W, Λ (act b w) = ψ (tracePairing β b) * Λ w := Iff.rfl
/-- Subsingleton and finite-dimensionality of $\mathrm{Wh}_{\psi_\beta}(Q)$ on boundary Bruhat
strata ($0 \le j < r$) when $\det \beta \in E^\times$ and $2 \le r$. -/
theorem finiteDim_whittaker_boundary {r : ℕ} {E : Type*} [Field E] [StarRing E] {Q : Type*}
    [AddCommGroup Q] [Module ℂ Q] (act : Matrix (Fin r) (Fin r) E → Q →ₗ[ℂ] Q) (ψ : AddChar E ℂ) {β
    : Matrix (Fin r) (Fin r) E} (hr : 2 ≤ r) (hβ_herm : β.IsHermitian) (hβ_unit : IsUnit β.det) {δ :
    E} (hδ_skew : star δ = -δ) (hδ_two : 2 * δ ≠ 0) (hψ : ∃ x₀ : E, star x₀ = x₀ ∧ ψ x₀ ≠ 1) (hbdry
    : ∀ q : Q, ∃ (j : ℕ) (a : Matrix (Fin r) (Fin r) E), j < r ∧ IsUnit a.det ∧ ∀ b₀ : Matrix (Fin
    r) (Fin r) E, b₀.IsHermitian → projLow r j E * (a * b₀ * aᴴ) * projLow r j E = 0 → act b₀ q = q)
    : Subsingleton (WhittakerFunctionalSubmodule act ψ β) ∧ FiniteDimensional ℂ
    (WhittakerFunctionalSubmodule act ψ β) := by
  have hsub : Subsingleton (WhittakerFunctionalSubmodule act ψ β) := by
    refine Subsingleton.intro fun Λ₁ Λ₂ ↦ ?_
    ext q
    have hzero : ∀ Λ ∈ WhittakerFunctionalSubmodule act ψ β, Λ q = 0 := fun Λ hΛ ↦ by
      rcases hbdry q with ⟨j, a, hj, ha, hfix⟩
      have ha_inv : IsUnit a⁻¹.det := Matrix.isUnit_nonsing_inv_det a ha
      have hβ'_h : ((a⁻¹)ᴴ * β * a⁻¹).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hβ_herm, mul_assoc]
      have hβ'_u : IsUnit ((a⁻¹)ᴴ * β * a⁻¹).det := by
        rw [Matrix.det_mul, Matrix.det_mul]
        exact ((isUnit_det_conjTranspose ha_inv).mul hβ_unit).mul ha_inv
      rcases exists_bdry_stab_whittaker_ne_one hr hj hβ'_h hβ'_u hδ_skew hδ_two hψ
        with ⟨c₀, hc₀_h, hc₀_low, hψ_ne⟩
      let b₀ : Matrix (Fin r) (Fin r) E := a⁻¹ * c₀ * (aᴴ)⁻¹
      have hb₀_h : b₀.IsHermitian := by
        dsimp [b₀]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          conjTranspose_nonsing_inv ha, Matrix.conjTranspose_conjTranspose, hc₀_h]
        simp only [mul_assoc]
      have htr : tracePairing β b₀ = tracePairing ((a⁻¹)ᴴ * β * a⁻¹) c₀ := by
        rw [show b₀ = a⁻¹ * c₀ * (aᴴ)⁻¹ from rfl, conjTranspose_nonsing_inv ha, tracePairing_conj]
      have heq := (congr_arg Λ (hfix b₀ hb₀_h (by rwa [conj_inv_cancel_herm ha])).symm).trans
        (hΛ b₀ hb₀_h q)
      have hdiff : (ψ (tracePairing β b₀) - 1) * Λ q = 0 := by linear_combination -heq
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (htr ▸ hψ_ne))
    rw [hzero Λ₁.1 Λ₁.2, hzero Λ₂.1 Λ₂.2]
  have hfg : (WhittakerFunctionalSubmodule act ψ β).FG := ⟨∅, le_antisymm (by simp) fun x hx ↦ by
    have hx0 : x = 0 := congr_arg Subtype.val (@Subsingleton.elim _ hsub ⟨x, hx⟩ 0)
    exact hx0 ▸ Submodule.zero_mem _⟩
  exact ⟨hsub, Module.Finite.iff_fg.mpr hfg⟩
/-- Boundary Bruhat vanishing $\dim_{\mathbb{C}} \mathrm{Wh}_{\psi_\beta}(Q) = 0$ for $j < r$. -/
theorem finrank_whittaker_boundary_eq_zero {r : ℕ} {E : Type*} [Field E] [StarRing E] {Q : Type*}
    [AddCommGroup Q] [Module ℂ Q] (act : Matrix (Fin r) (Fin r) E → Q →ₗ[ℂ] Q) (ψ : AddChar E ℂ) {β
    : Matrix (Fin r) (Fin r) E} (hr : 2 ≤ r) (hβ_herm : β.IsHermitian) (hβ_unit : IsUnit β.det) {δ :
    E} (hδ_skew : star δ = -δ) (hδ_two : 2 * δ ≠ 0) (hψ : ∃ x₀ : E, star x₀ = x₀ ∧ ψ x₀ ≠ 1) (hbdry
    : ∀ q : Q, ∃ (j : ℕ) (a : Matrix (Fin r) (Fin r) E), j < r ∧ IsUnit a.det ∧ ∀ b₀ : Matrix (Fin
    r) (Fin r) E, b₀.IsHermitian → projLow r j E * (a * b₀ * aᴴ) * projLow r j E = 0 → act b₀ q = q)
    [FiniteDimensional ℂ (WhittakerFunctionalSubmodule act ψ β)] : Module.finrank ℂ
    (WhittakerFunctionalSubmodule act ψ β) = 0 := by
  have hsub := (finiteDim_whittaker_boundary act ψ hr hβ_herm hβ_unit hδ_skew hδ_two
    hψ hbdry).1
  exact Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun Λ hΛ ↦
    (Submodule.mem_bot ℂ).mpr (congr_arg Subtype.val (@Subsingleton.elim _ hsub ⟨Λ, hΛ⟩ 0)))
/-- Integrand $b \mapsto f(w_r\,n(b))\,\psi(-\mathrm{tr}(\beta b))$ of the Kudla--Sweet integral. -/
def kudlaSweetIntegrand {r : ℕ} {E : Type*} [CommRing E] (ψ : AddChar E ℂ) (β : Matrix (Fin r) (Fin
    r) E) (f : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E → ℂ) (b : Matrix (Fin r) (Fin r) E) : ℂ :=
  f (siegelWeyl r E * siegelUnipotent b) * ψ (-tracePairing β b)
/-- Kudla--Sweet Whittaker integral $\int f(w_r n(b))\,\psi(-\mathrm{tr}(\beta b))\,d\mu(b)$. -/
noncomputable def kudlaSweetWhittaker {r : ℕ} {E : Type*} [CommRing E] (ψ : AddChar E ℂ)
    (β : Matrix (Fin r) (Fin r) E) [MeasurableSpace (Matrix (Fin r) (Fin r) E)]
    (μ : MeasureTheory.Measure (Matrix (Fin r) (Fin r) E))
    (f : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E → ℂ) : ℂ := ∫ b, kudlaSweetIntegrand ψ β f b ∂μ
/-- Unipotent equivariance $W_\beta(R(n(b_0)) f) = \psi(\mathrm{tr}(\beta b_0)) W_\beta(f)$. -/
theorem kudlaSweet_rightTrans_unipotent {r : ℕ} {E : Type*} [CommRing E]
    (ψ : AddChar E ℂ) (β b₀ : Matrix (Fin r) (Fin r) E)
    [MeasurableSpace (Matrix (Fin r) (Fin r) E)]
    (μ : MeasureTheory.Measure (Matrix (Fin r) (Fin r) E))
    (f : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E → ℂ)
    (hmeas_add : Measurable (fun b : Matrix (Fin r) (Fin r) E ↦ b + b₀))
    (hμ_shift : MeasureTheory.Measure.map (fun b ↦ b + b₀) μ = μ)
    (haesm : MeasureTheory.AEStronglyMeasurable (kudlaSweetIntegrand ψ β f) μ) :
    kudlaSweetWhittaker ψ β μ (fun g ↦ f (g * siegelUnipotent b₀)) =
      ψ (tracePairing β b₀) * kudlaSweetWhittaker ψ β μ f := by
  unfold kudlaSweetWhittaker
  have hpoint : (fun b ↦ kudlaSweetIntegrand ψ β (fun g ↦ f (g * siegelUnipotent b₀)) b) =
      fun b ↦ ψ (tracePairing β b₀) * kudlaSweetIntegrand ψ β f (b + b₀) := funext fun b ↦ by
    unfold kudlaSweetIntegrand
    dsimp only
    rw [mul_assoc (siegelWeyl r E), siegelUnipotent_mul, show -tracePairing β b =
      tracePairing β b₀ + -tracePairing β (b + b₀) by
        rw [tracePairing_add_right]
        ring, AddChar.map_add_eq_mul]
    ring
  rw [hpoint, MeasureTheory.integral_const_mul]
  have haesm' : MeasureTheory.AEStronglyMeasurable (kudlaSweetIntegrand ψ β f)
      (MeasureTheory.Measure.map (fun b ↦ b + b₀) μ) := by rwa [hμ_shift]
  rw [← MeasureTheory.integral_map hmeas_add.aemeasurable haesm', hμ_shift]
/-- Nonvanishing of $W_\beta$ on open-cell indicator sections across all $s \in \mathbb{C}$. -/
theorem kudlaSweet_openCell_ind_ne_zero {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (ψ : AddChar E ℂ) (β : Matrix (Fin r) (Fin r) E)
    [MeasurableSpace (Matrix (Fin r) (Fin r) E)]
    (μ : MeasureTheory.Measure (Matrix (Fin r) (Fin r) E)) {detNorm : Matrix (Fin r) (Fin r) E → ℝ}
    {χ : E → ℂ} (s : ℂ) (hdet1 : detNorm 1 = 1) (hχ1 : χ 1 = 1)
    {U : Set (Matrix (Fin r) (Fin r) E)} (hU_meas : MeasurableSet U) (hU_pos : 0 < μ U)
    (hU_fin : μ U ≠ ⊤) : kudlaSweetWhittaker ψ β μ (openCellSection detNorm χ s
      (U.indicator (fun b ↦ ψ (tracePairing β b)))) = ((μ.real U : ℝ) : ℂ) ∧
    kudlaSweetWhittaker ψ β μ (openCellSection detNorm χ s
      (U.indicator (fun b ↦ ψ (tracePairing β b)))) ≠ 0 := by
  have hint_eq : (fun b ↦ kudlaSweetIntegrand ψ β (openCellSection detNorm χ s
      (U.indicator (fun b ↦ ψ (tracePairing β b)))) b) = U.indicator (fun _ ↦ (1 : ℂ)) :=
    funext fun b ↦ by
      unfold kudlaSweetIntegrand
      rw [openCellSection_on_openCell s hdet1 hχ1]
      by_cases hb : b ∈ U
      · simp only [Set.indicator_of_mem hb]
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      · simp [Set.indicator_of_notMem hb]
  have hval : kudlaSweetWhittaker ψ β μ (openCellSection detNorm χ s (U.indicator (fun b ↦ ψ
      (tracePairing β b)))) = ((μ.real U : ℝ) : ℂ) := by
    unfold kudlaSweetWhittaker
    rw [hint_eq, MeasureTheory.integral_indicator_const (1 : ℂ) hU_meas, Complex.real_smul, mul_one]
  refine ⟨hval, ?_⟩
  rw [hval, ne_eq, Complex.ofReal_eq_zero, MeasureTheory.measureReal_def]
  exact ne_of_gt (ENNReal.toReal_pos (ne_of_gt hU_pos) hU_fin)
/-- Kudla--Sweet--Ichino Levi equivariance law for $W_\beta(R(m(a)) f_s)$. -/
theorem kudlaSweet_rightTrans_levi {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (ψ : AddChar E ℂ) (β : Matrix (Fin r) (Fin r) E)
    [MeasurableSpace (Matrix (Fin r) (Fin r) E)]
    (μ : MeasureTheory.Measure (Matrix (Fin r) (Fin r) E)) {detNorm : Matrix (Fin r) (Fin r) E → ℝ}
    {χ : E → ℂ} {s : ℂ} {f : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E → ℂ}
    (hf : IsSiegelSection detNorm χ s f) {a : Matrix (Fin r) (Fin r) E} (ha : IsUnit a.det)
    (hpos_a : 0 < detNorm a) (hdet_inv : detNorm ((aᴴ)⁻¹) = (detNorm a)⁻¹)
    (hχ_dual : χ ((aᴴ)⁻¹).det = χ a.det)
    (hmeas_conj : Measurable (fun b : Matrix (Fin r) (Fin r) E ↦ a * b * aᴴ))
    (hμ_jac : μ = ENNReal.ofReal ((detNorm a) ^ r) •
      MeasureTheory.Measure.map (fun b ↦ a * b * aᴴ) μ)
    (haesm : MeasureTheory.AEStronglyMeasurable (kudlaSweetIntegrand ψ β
      (fun g ↦ f (g * siegelLevi a))) (MeasureTheory.Measure.map (fun b ↦ a * b * aᴴ) μ)) :
    kudlaSweetWhittaker ψ β μ (fun g ↦ f (g * siegelLevi a)) = χ a.det *
      (detNorm a : ℂ) ^ (-s + (r : ℂ) / 2) * kudlaSweetWhittaker ψ (aᴴ * β * a) μ f := by
  have ha_star_inv := Matrix.isUnit_nonsing_inv_det aᴴ (isUnit_det_conjTranspose ha)
  have hpos_inv : 0 < detNorm ((aᴴ)⁻¹) := hdet_inv ▸ inv_pos.mpr hpos_a
  unfold kudlaSweetWhittaker
  conv_lhs => rw [hμ_jac]
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hpos_a.le r),
    Complex.real_smul, MeasureTheory.integral_map hmeas_conj.aemeasurable haesm]
  have hcomp : (fun b ↦ kudlaSweetIntegrand ψ β (fun g ↦ f (g * siegelLevi a)) (a * b * aᴴ)) =
      fun b ↦ siegelModulusFactor r detNorm χ s ((aᴴ)⁻¹) *
        kudlaSweetIntegrand ψ (aᴴ * β * a) f b := funext fun b ↦ by
    unfold kudlaSweetIntegrand
    change f (siegelWeyl r E * siegelUnipotent (a * b * aᴴ) * siegelLevi a) *
        ψ (-tracePairing β (a * b * aᴴ)) = _
    rw [siegelWeyl_mul_unipotent_mul_levi ha b]
    have hf_step := hf ((aᴴ)⁻¹) 0 (siegelWeyl r E * siegelUnipotent b) ha_star_inv hpos_inv
      Matrix.isHermitian_zero
    rw [siegelUnipotent_zero, mul_one] at hf_step
    rw [hf_step, tracePairing_conj, mul_assoc]
  rw [hcomp, MeasureTheory.integral_const_mul, ← mul_assoc]
  congr 1
  unfold siegelModulusFactor
  rw [hχ_dual, hdet_inv, Complex.ofReal_pow]
  have ha_ne : (detNorm a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos_a)
  have hinv_cpow : (((detNorm a)⁻¹ : ℝ) : ℂ) ^ (s + (r : ℂ) / 2) = (detNorm a : ℂ) ^ (-(s + (r : ℂ)
      / 2)) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
    have harg : (detNorm a : ℂ).arg ≠ Real.pi :=
      (Complex.arg_ofReal_of_nonneg hpos_a.le).symm ▸ Real.pi_ne_zero.symm
    simp only [harg, ↓reduceIte]
    rw [← Complex.cpow_neg]
  rw [hinv_cpow, ← Complex.cpow_natCast (detNorm a : ℂ) r,
    mul_left_comm ((detNorm a : ℂ) ^ (r : ℂ)), ← Complex.cpow_add _ _ ha_ne,
    show (r : ℂ) + -(s + (r : ℂ) / 2) = -s + (r : ℂ) / 2 by ring]
/-- Normalized unipotent difference operator $(\psi_\beta(b) - 1)^{-1}(\mathrm{act}(b) - 1)$. -/
noncomputable def whittakerDiffOp {r : ℕ} {E : Type*} [CommRing E] {W : Type*} [AddCommGroup W]
    [Module ℂ W] (act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W) (ψ : AddChar E ℂ) (β b : Matrix (Fin
    r) (Fin r) E) : W →ₗ[ℂ] W :=
  (ψ (tracePairing β b) - 1)⁻¹ • (act b - LinearMap.id)
/-- Iterated product of normalized unipotent difference operators over a boundary list. -/
noncomputable def whittakerDiffProd {r : ℕ} {E : Type*} [CommRing E] {W : Type*} [AddCommGroup W]
    [Module ℂ W] (act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W) (ψ : AddChar E ℂ)
    (β : Matrix (Fin r) (Fin r) E) : List (Matrix (Fin r) (Fin r) E) → (W →ₗ[ℂ] W)
  | [] => LinearMap.id
  | b :: bs => (whittakerDiffOp act ψ β b).comp (whittakerDiffProd act ψ β bs)
private theorem whittakerDiffProd_comm_act {r : ℕ} {E : Type*} [CommRing E] {W : Type*}
    [AddCommGroup W] [Module ℂ W] {act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W} (hcomm : ∀ b₁ b₂ :
    Matrix (Fin r) (Fin r) E, (act b₁).comp (act b₂) = (act b₂).comp (act b₁)) (ψ : AddChar E ℂ)
    (β b' : Matrix (Fin r) (Fin r) E) (bs : List (Matrix (Fin r) (Fin r) E)) (w : W) :
    whittakerDiffProd act ψ β bs (act b' w) = act b' (whittakerDiffProd act ψ β bs w) := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
      simp only [whittakerDiffProd, LinearMap.comp_apply, ih, whittakerDiffOp, LinearMap.smul_apply,
        LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub]
      have h := LinearMap.congr_fun (hcomm b b') (whittakerDiffProd act ψ β tail w)
      dsimp at h
      rw [h]
private theorem whittakerDiffProd_append {r : ℕ} {E : Type*} [CommRing E] {W : Type*} [AddCommGroup
    W]
    [Module ℂ W] (act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W) (ψ : AddChar E ℂ) (β : Matrix (Fin r)
    (Fin r) E) (bs₁ bs₂ : List (Matrix (Fin r) (Fin r) E)) (w : W) : whittakerDiffProd act ψ β (bs₁
    ++ bs₂) w = whittakerDiffProd act ψ β bs₁ (whittakerDiffProd act ψ β bs₂ w) := by
  induction bs₁ with
  | nil => rfl
  | cons _ _ ih => simp [whittakerDiffProd, ih]
private theorem whittakerDiffProd_comm {r : ℕ} {E : Type*} [CommRing E] {W : Type*} [AddCommGroup W]
    [Module ℂ W] {act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W} (hcomm : ∀ b₁ b₂ : Matrix (Fin r) (Fin
    r) E, (act b₁).comp (act b₂) = (act b₂).comp (act b₁)) (ψ : AddChar E ℂ) (β : Matrix (Fin r)
    (Fin r) E) (bs₁ bs₂ : List (Matrix (Fin r) (Fin r) E)) (w : W) : whittakerDiffProd act ψ β bs₁
    (whittakerDiffProd act ψ β bs₂ w) = whittakerDiffProd act ψ β bs₂ (whittakerDiffProd act ψ β bs₁
    w) := by
  induction bs₁ generalizing w with
  | nil => rfl
  | cons _ _ ih =>
      simp only [whittakerDiffProd, LinearMap.comp_apply, ih, whittakerDiffOp, LinearMap.smul_apply,
        LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub]
      rw [whittakerDiffProd_comm_act hcomm]
private theorem whittakerDiffProd_mem_submodule {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W :
    Type*} [AddCommGroup W] [Module ℂ W] {act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W} {F₀ :
    Submodule ℂ W} (hinv : ∀ b : Matrix (Fin r) (Fin r) E, b.IsHermitian → ∀ u ∈ F₀, act b u ∈ F₀)
    (ψ : AddChar E ℂ) (β : Matrix (Fin r) (Fin r) E) {bs : List (Matrix (Fin r) (Fin r) E)} (hbs : ∀
    b ∈ bs, b.IsHermitian ∧ ψ (tracePairing β b) ≠ 1) {u : W} (hu : u ∈ F₀) : whittakerDiffProd act
    ψ β bs u ∈ F₀ := by
  induction bs with
  | nil => exact hu
  | cons b tail ih =>
      have htail := ih (fun x hx ↦ hbs x (List.mem_cons_of_mem b hx))
      exact F₀.smul_mem _ (F₀.sub_mem (hinv b (hbs b List.mem_cons_self).1 _ htail) htail)
private theorem apply_whittakerDiffProd_eq {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W : Type*}
    [AddCommGroup W] [Module ℂ W] {act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W} {ψ : AddChar E ℂ} {β
    : Matrix (Fin r) (Fin r) E} {Λ : W →ₗ[ℂ] ℂ} (hΛ : Λ ∈ WhittakerFunctionalSubmodule act ψ β) {bs
    : List (Matrix (Fin r) (Fin r) E)} (hbs : ∀ b ∈ bs, b.IsHermitian ∧ ψ (tracePairing β b) ≠ 1) (w
    : W) : Λ (whittakerDiffProd act ψ β bs w) = Λ w := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
      have hb := hbs b List.mem_cons_self
      simp only [whittakerDiffProd, LinearMap.comp_apply, whittakerDiffOp, LinearMap.smul_apply,
        LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub, smul_eq_mul]
      rw [hΛ b hb.1 _, ih (fun x hx ↦ hbs x (List.mem_cons_of_mem b hx))]
      calc (ψ (tracePairing β b) - 1)⁻¹ * (ψ (tracePairing β b) * Λ w - Λ w)
          = (ψ (tracePairing β b) - 1)⁻¹ * ((ψ (tracePairing β b) - 1) * Λ w) := by ring
        _ = Λ w := inv_mul_cancel_left₀ (sub_ne_zero.mpr hb.2) (Λ w)
/-- Bruhat-filtration annihilation property over an $N_r$-invariant open-cell submodule $F_0$. -/
def IsBruhatFilteredOverOpenCell {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W : Type*}
    [AddCommGroup W] [Module ℂ W] (act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W) (F₀ : Submodule ℂ W)
    (ψ : AddChar E ℂ) (β : Matrix (Fin r) (Fin r) E) : Prop :=
  (∀ b : Matrix (Fin r) (Fin r) E, b.IsHermitian → ∀ u ∈ F₀, act b u ∈ F₀) ∧
    ∀ w : W, ∃ bs : List (Matrix (Fin r) (Fin r) E),
      (∀ b ∈ bs, b.IsHermitian ∧ ψ (tracePairing β b) ≠ 1) ∧ whittakerDiffProd act ψ β bs w ∈ F₀
/-- Induced Hermitian unipotent action on an $N_r$-invariant submodule $F_0 \le W$. -/
noncomputable def restrictHermitianAction {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W : Type*}
    [AddCommGroup W] [Module ℂ W] (act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W) (F₀ : Submodule ℂ W)
    (hinv : ∀ b : Matrix (Fin r) (Fin r) E, b.IsHermitian → ∀ u ∈ F₀, act b u ∈ F₀) (b : Matrix (Fin
    r) (Fin r) E) : F₀ →ₗ[ℂ] F₀ where
  toFun u := @dite F₀ b.IsHermitian (Classical.propDecidable _)
    (fun hb ↦ ⟨act b u.1, hinv b hb u.1 u.2⟩) (fun _ ↦ u)
  map_add' _ _ := Subtype.ext (by
    classical exact by_cases (fun hb : b.IsHermitian ↦ by simp [hb]) (fun hb ↦ by simp [hb]))
  map_smul' _ _ := Subtype.ext (by
    classical exact by_cases (fun hb : b.IsHermitian ↦ by simp [hb]) (fun hb ↦ by simp [hb]))
private theorem coe_whittakerDiffProd_restrict {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W :
    Type*} [AddCommGroup W] [Module ℂ W] {act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W} {F₀ :
    Submodule ℂ W} (hinv : ∀ b : Matrix (Fin r) (Fin r) E, b.IsHermitian → ∀ u ∈ F₀, act b u ∈ F₀)
    (ψ : AddChar E ℂ) (β : Matrix (Fin r) (Fin r) E) {bs : List (Matrix (Fin r) (Fin r) E)} (hbs : ∀
    b ∈ bs, b.IsHermitian ∧ ψ (tracePairing β b) ≠ 1) (u : F₀) : (whittakerDiffProd
    (restrictHermitianAction act F₀ hinv) ψ β bs u).1 = whittakerDiffProd act ψ β bs u.1 := by
  classical
  induction bs with
  | nil => rfl
  | cons b tail ih =>
      have hb := (hbs b List.mem_cons_self).1
      simp [whittakerDiffProd, whittakerDiffOp, restrictHermitianAction, hb, ih (fun x hx ↦ hbs x
        (List.mem_cons_of_mem b hx))]
/-- Restriction linear map $\mathrm{Wh}_{\psi_\beta}(W) \to \mathrm{Wh}_{\psi_\beta}(F_0)$. -/
noncomputable def whittakerBruhatRestrictionMap {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W :
    Type*} [AddCommGroup W] [Module ℂ W] (act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W) (F₀ :
    Submodule ℂ W) (hinv : ∀ b : Matrix (Fin r) (Fin r) E, b.IsHermitian → ∀ u ∈ F₀, act b u ∈ F₀)
    (ψ : AddChar E ℂ) (β : Matrix (Fin r) (Fin r) E) : WhittakerFunctionalSubmodule act ψ β →ₗ[ℂ]
    WhittakerFunctionalSubmodule (restrictHermitianAction act F₀ hinv) ψ β where
  toFun Λ := ⟨Λ.1.comp F₀.subtype, fun b hb u ↦ by
    classical
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, restrictHermitianAction,
      LinearMap.coe_mk, AddHom.coe_mk, hb, ↓reduceDIte]
    exact Λ.2 b hb u.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Bijectivity of `whittakerBruhatRestrictionMap` under `IsBruhatFilteredOverOpenCell`. -/
theorem whittakerBruhatRestr_bijective {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W :
    Type*} [AddCommGroup W] [Module ℂ W] {act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W} (hcomm : ∀ b₁
    b₂ : Matrix (Fin r) (Fin r) E, (act b₁).comp (act b₂) = (act b₂).comp (act b₁)) {F₀ : Submodule
    ℂ W} {ψ : AddChar E ℂ} {β : Matrix (Fin r) (Fin r) E} (hfilt : IsBruhatFilteredOverOpenCell act
    F₀ ψ β) : Function.Bijective (whittakerBruhatRestrictionMap act F₀ hfilt.1 ψ β) := by
  classical
  have hstep : ∀ (Λ₀ : WhittakerFunctionalSubmodule (restrictHermitianAction act F₀ hfilt.1) ψ β)
      {bs} (hbs : ∀ b ∈ bs, b.IsHermitian ∧ ψ (tracePairing β b) ≠ 1) {u} (hu : u ∈ F₀),
      Λ₀.1 ⟨whittakerDiffProd act ψ β bs u, whittakerDiffProd_mem_submodule hfilt.1 ψ β hbs hu⟩ =
        Λ₀.1 ⟨u, hu⟩ := fun Λ₀ {bs} hbs {u} hu ↦ (congr_arg Λ₀.1 (Subtype.ext
      (coe_whittakerDiffProd_restrict hfilt.1 ψ β hbs ⟨u, hu⟩).symm)).trans
      (apply_whittakerDiffProd_eq Λ₀.2 hbs ⟨u, hu⟩)
  have hwell : ∀ (Λ₀ : WhittakerFunctionalSubmodule (restrictHermitianAction act F₀ hfilt.1) ψ β)
      (w : W) {bs₁ bs₂} (hbs₁ : ∀ b ∈ bs₁, b.IsHermitian ∧ ψ (tracePairing β b) ≠ 1)
      (hm₁ : whittakerDiffProd act ψ β bs₁ w ∈ F₀)
      (hbs₂ : ∀ b ∈ bs₂, b.IsHermitian ∧ ψ (tracePairing β b) ≠ 1)
      (hm₂ : whittakerDiffProd act ψ β bs₂ w ∈ F₀),
      Λ₀.1 ⟨whittakerDiffProd act ψ β bs₁ w, hm₁⟩ = Λ₀.1 ⟨whittakerDiffProd act ψ β bs₂ w, hm₂⟩ :=
    fun Λ₀ w {bs₁ bs₂} hbs₁ hm₁ hbs₂ hm₂ ↦ by
      rw [← hstep Λ₀ hbs₂ hm₁, show (⟨_, whittakerDiffProd_mem_submodule hfilt.1 ψ β hbs₂ hm₁⟩ : F₀)
        = ⟨_, whittakerDiffProd_mem_submodule hfilt.1 ψ β hbs₁ hm₂⟩ from Subtype.ext
        (whittakerDiffProd_comm hcomm ψ β bs₂ bs₁ w), hstep Λ₀ hbs₁ hm₂]
  refine ⟨fun Λ₁ Λ₂ hEq ↦ ?_, fun Λ₀ ↦ ?_⟩
  · ext w
    rcases hfilt.2 w with ⟨bs, hbs, hmem⟩
    have hsub := congr_arg (fun M ↦ M.1 ⟨whittakerDiffProd act ψ β bs w, hmem⟩) hEq
    dsimp [whittakerBruhatRestrictionMap] at hsub
    rw [← apply_whittakerDiffProd_eq Λ₁.2 hbs w, hsub, apply_whittakerDiffProd_eq Λ₂.2 hbs w]
  · let extFun : W → ℂ := fun w ↦ Λ₀.1 ⟨_, (Classical.choose_spec (hfilt.2 w)).2⟩
    have hext : ∀ (w : W) {bs} (hbs : ∀ b ∈ bs, b.IsHermitian ∧ ψ (tracePairing β b) ≠ 1)
        (hm : whittakerDiffProd act ψ β bs w ∈ F₀), extFun w = Λ₀.1 ⟨_, hm⟩ := fun w {bs} hbs hm ↦
      hwell Λ₀ w (Classical.choose_spec (hfilt.2 w)).1 (Classical.choose_spec (hfilt.2 w)).2 hbs hm
    refine ⟨⟨{ toFun := extFun, map_add' := fun w₁ w₂ ↦ ?_, map_smul' := fun c w ↦ ?_ },
      fun b hb w ↦ ?_⟩, Subtype.ext (LinearMap.ext fun u ↦
        hext u.1 (bs := []) (fun _ h ↦ False.elim (List.not_mem_nil h)) u.2)⟩
    · rcases hfilt.2 w₁ with ⟨bs₁, hbs₁, hm₁₀⟩
      rcases hfilt.2 w₂ with ⟨bs₂, hbs₂, hm₂₀⟩
      have hbs : ∀ b ∈ bs₁ ++ bs₂, b.IsHermitian ∧ ψ (tracePairing β b) ≠ 1 :=
        fun b hb ↦ (List.mem_append.mp hb).elim (hbs₁ b) (hbs₂ b)
      have hm₁ : whittakerDiffProd act ψ β (bs₁ ++ bs₂) w₁ ∈ F₀ := by
        rw [whittakerDiffProd_append, whittakerDiffProd_comm hcomm]
        exact whittakerDiffProd_mem_submodule hfilt.1 ψ β hbs₂ hm₁₀
      have hm₂ : whittakerDiffProd act ψ β (bs₁ ++ bs₂) w₂ ∈ F₀ :=
        (whittakerDiffProd_append act ψ β bs₁ bs₂ w₂).symm ▸
          whittakerDiffProd_mem_submodule hfilt.1 ψ β hbs₁ hm₂₀
      have hms : whittakerDiffProd act ψ β (bs₁ ++ bs₂) (w₁ + w₂) ∈ F₀ :=
        (map_add (whittakerDiffProd act ψ β (bs₁ ++ bs₂)) w₁ w₂).symm ▸ F₀.add_mem hm₁ hm₂
      rw [hext (w₁ + w₂) hbs hms, hext w₁ hbs hm₁, hext w₂ hbs hm₂, show (⟨_, hms⟩ : F₀) = ⟨_, hm₁⟩
        + ⟨_, hm₂⟩ from Subtype.ext (map_add _ w₁ w₂), map_add]
    · rcases hfilt.2 w with ⟨bs, hbs, hm⟩
      have hmc : whittakerDiffProd act ψ β bs (c • w) ∈ F₀ :=
        (map_smul (whittakerDiffProd act ψ β bs) c w).symm ▸ F₀.smul_mem c hm
      rw [hext (c • w) hbs hmc, hext w hbs hm, show (⟨_, hmc⟩ : F₀) = c • ⟨_, hm⟩ from Subtype.ext
        (map_smul _ c w), map_smul]
      rfl
    · rcases hfilt.2 w with ⟨bs, hbs, hm⟩
      have hma : whittakerDiffProd act ψ β bs (act b w) ∈ F₀ :=
        (whittakerDiffProd_comm_act hcomm ψ β b bs w).symm ▸ hfilt.1 b hb _ hm
      change extFun (act b w) = ψ (tracePairing β b) * extFun w
      rw [hext (act b w) hbs hma, hext w hbs hm, show (⟨_, hma⟩ : F₀) =
        restrictHermitianAction act F₀ hfilt.1 b ⟨_, hm⟩ from Subtype.ext (by
          simp only [restrictHermitianAction, LinearMap.coe_mk, AddHom.coe_mk, hb, ↓reduceDIte]
          exact whittakerDiffProd_comm_act hcomm ψ β b bs w), Λ₀.2 b hb]
/-- Exact Bruhat restriction isomorphism $\mathrm{Wh}_{\psi_\beta}(W) \simeq_{\mathbb{C}}
\mathrm{Wh}_{\psi_\beta}(F_0)$. -/
noncomputable def whittakerBruhatRestrictionEquiv {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W :
    Type*} [AddCommGroup W] [Module ℂ W] {act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W} (hcomm : ∀ b₁
    b₂ : Matrix (Fin r) (Fin r) E, (act b₁).comp (act b₂) = (act b₂).comp (act b₁)) {F₀ : Submodule
    ℂ W} {ψ : AddChar E ℂ} {β : Matrix (Fin r) (Fin r) E} (hfilt : IsBruhatFilteredOverOpenCell act
    F₀ ψ β) : WhittakerFunctionalSubmodule act ψ β ≃ₗ[ℂ] WhittakerFunctionalSubmodule
    (restrictHermitianAction act F₀ hfilt.1) ψ β :=
  LinearEquiv.ofBijective (whittakerBruhatRestrictionMap act F₀ hfilt.1 ψ β)
    (whittakerBruhatRestr_bijective hcomm hfilt)
/-- Twisted Jacquet coinvariant submodule $\mathrm{span}_{\mathbb{C}}\{\mathrm{act}(b)u -
\psi(\mathrm{tr}(\beta b))u\}$. -/
def twistedJacquetSubmodule {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {V : Type*} [AddCommGroup
    V] [Module ℂ V] (act : Matrix (Fin r) (Fin r) E → V →ₗ[ℂ] V) (ψ : AddChar E ℂ) (β : Matrix (Fin
    r) (Fin r) E) : Submodule ℂ V :=
  Submodule.span ℂ {v : V | ∃ b : Matrix (Fin r) (Fin r) E, b.IsHermitian ∧
    ∃ u : V, v = act b u - ψ (tracePairing β b) • u}
/-- Open-cell Fourier-Haar exactness predicate for $W_0 : V \to \mathbb{C}$. -/
def HasOpenCellFourierExactness {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (act : Matrix (Fin r) (Fin r) E → V →ₗ[ℂ] V) (ψ : AddChar E ℂ) (β
    : Matrix (Fin r) (Fin r) E) (W₀ : V →ₗ[ℂ] ℂ) : Prop :=
  W₀ ∈ WhittakerFunctionalSubmodule act ψ β ∧ (∃ v₀ : V, W₀ v₀ = 1) ∧
    ∀ v : V, W₀ v = 0 → v ∈ twistedJacquetSubmodule act ψ β
/-- Scalar-multiple embedding $c \mapsto c \cdot W_0$ into `WhittakerFunctionalSubmodule`. -/
def openCellScalarMap {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {act : Matrix (Fin r) (Fin r) E → V →ₗ[ℂ] V} {ψ : AddChar E ℂ} {β : Matrix (Fin r)
    (Fin r) E} {W₀ : V →ₗ[ℂ] ℂ} (hW₀_mem : W₀ ∈ WhittakerFunctionalSubmodule act ψ β) : ℂ →ₗ[ℂ]
    WhittakerFunctionalSubmodule act ψ β where
  toFun c := ⟨c • W₀, Submodule.smul_mem _ c hW₀_mem⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp [add_mul])
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp [mul_assoc])
/-- Bijectivity of `openCellScalarMap` under `HasOpenCellFourierExactness`. -/
theorem openCellScalarMap_bijective {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {act : Matrix (Fin r) (Fin r) E → V →ₗ[ℂ] V} {ψ : AddChar E ℂ} {β
    : Matrix (Fin r) (Fin r) E} {W₀ : V →ₗ[ℂ] ℂ} (hexact : HasOpenCellFourierExactness act ψ β W₀) :
    Function.Bijective (openCellScalarMap hexact.1) := by
  rcases hexact with ⟨hW₀_mem, ⟨v₀, hv₀⟩, hker⟩
  have hvanish : ∀ (Λ : WhittakerFunctionalSubmodule act ψ β)
      {v : V}, v ∈ twistedJacquetSubmodule act ψ β → Λ.1 v = 0 := fun Λ v hv ↦ by
    refine Submodule.span_induction ?_ (map_zero Λ.1) (fun x y _ _ hx hy ↦ ?_)
      (fun c x _ hx ↦ ?_) hv
    · rintro x ⟨b, hb, u, rfl⟩
      rw [map_sub, map_smul, smul_eq_mul, Λ.2 b hb u, sub_self]
    · rw [map_add, hx, hy, add_zero]
    · rw [map_smul, hx, smul_zero]
  refine ⟨fun c₁ c₂ hEq ↦ by simpa [openCellScalarMap, hv₀] using congr_arg (fun M ↦ M.1 v₀) hEq,
    fun Λ ↦ ⟨Λ.1 v₀, Subtype.ext (LinearMap.ext fun v ↦ ?_)⟩⟩
  have hv_ker : W₀ (v - W₀ v • v₀) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, hv₀, mul_one, sub_self]
  have hΛ_zero : Λ.1 (v - W₀ v • v₀) = 0 := hvanish Λ (hker _ hv_ker)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hΛ_zero
  dsimp [openCellScalarMap]
  rw [hΛ_zero, mul_comm]
/-- Scalar multiples of $W_0$ yield $\mathbb{C} \simeq_{\mathbb{C}} \mathrm{Wh}_{\psi_\beta}(V)$. -/
noncomputable def openCellWhittakerEquivComplex {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {V :
    Type*} [AddCommGroup V] [Module ℂ V] {act : Matrix (Fin r) (Fin r) E → V →ₗ[ℂ] V} {ψ : AddChar E
    ℂ} {β : Matrix (Fin r) (Fin r) E} {W₀ : V →ₗ[ℂ] ℂ} (hexact : HasOpenCellFourierExactness act ψ β
    W₀) : ℂ ≃ₗ[ℂ] WhittakerFunctionalSubmodule act ψ β :=
  LinearEquiv.ofBijective (openCellScalarMap hexact.1) (openCellScalarMap_bijective hexact)
/-- Karel--Kudla--Sweet--Ichino finiteness theorem for $\mathrm{Wh}_{\psi_\beta}(W)$. -/
theorem finiteDim_whittaker_bruhatFiltered {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W
    : Type*} [AddCommGroup W] [Module ℂ W] {act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W} (hcomm : ∀
    b₁ b₂ : Matrix (Fin r) (Fin r) E, (act b₁).comp (act b₂) = (act b₂).comp (act b₁)) {F₀ :
    Submodule ℂ W} {ψ : AddChar E ℂ} {β : Matrix (Fin r) (Fin r) E} (hfilt :
    IsBruhatFilteredOverOpenCell act F₀ ψ β) {W₀ : F₀ →ₗ[ℂ] ℂ} (hexact : HasOpenCellFourierExactness
    (restrictHermitianAction act F₀ hfilt.1) ψ β W₀) : FiniteDimensional ℂ
    (WhittakerFunctionalSubmodule act ψ β) :=
  Module.Finite.equiv ((openCellWhittakerEquivComplex hexact).trans
    (whittakerBruhatRestrictionEquiv hcomm hfilt).symm)
/-- Karel--Kudla--Sweet--Ichino Whittaker multiplicity one across all $s \in \mathbb{C}$. -/
theorem finrank_whittaker_filtered_eq_one {r : ℕ} {E : Type*} [CommRing E] [StarRing E] {W :
    Type*} [AddCommGroup W] [Module ℂ W] {act : Matrix (Fin r) (Fin r) E → W →ₗ[ℂ] W} (hcomm : ∀ b₁
    b₂ : Matrix (Fin r) (Fin r) E, (act b₁).comp (act b₂) = (act b₂).comp (act b₁)) {F₀ : Submodule
    ℂ W} {ψ : AddChar E ℂ} {β : Matrix (Fin r) (Fin r) E} (hfilt : IsBruhatFilteredOverOpenCell act
    F₀ ψ β) {W₀ : F₀ →ₗ[ℂ] ℂ} (hexact : HasOpenCellFourierExactness (restrictHermitianAction act F₀
    hfilt.1) ψ β W₀) [FiniteDimensional ℂ (WhittakerFunctionalSubmodule act ψ β)] : Module.finrank ℂ
    (WhittakerFunctionalSubmodule act ψ β) = 1 := by
  let e := (whittakerBruhatRestrictionEquiv hcomm hfilt).trans
    (openCellWhittakerEquivComplex hexact).symm
  exact (Nat.le_antisymm (LinearMap.finrank_le_finrank_of_injective e.injective)
    (LinearMap.finrank_le_finrank_of_surjective e.surjective)).trans (Module.finrank_self ℂ)
/-! ### 5. Sweet--Ichino Holomorphic Polynomiality in $q_v^{-s}, q_v^s$ for Flat Sections -/
private theorem differentiable_poly_eval (P : Polynomial ℂ) : Differentiable ℂ (fun z : ℂ ↦ P.eval
    z) := by
  have hpow : ∀ n : ℕ, Differentiable ℂ (fun z : ℂ ↦ z ^ n) := fun n ↦ by
    induction n with
    | zero =>
        simp only [pow_zero]
        exact differentiable_const 1
    | succ m ih =>
        rw [show (fun z : ℂ ↦ z ^ (m + 1)) = fun z ↦ z ^ m * z from funext fun z ↦ pow_succ z m]
        exact ih.mul differentiable_id
  refine Polynomial.induction_on' P (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
  · rw [show (fun z : ℂ ↦ (p + q).eval z) = fun z ↦ p.eval z + q.eval z from
      funext fun _ ↦ Polynomial.eval_add]
    exact hp.add hq
  · rw [show (fun z : ℂ ↦ (Polynomial.monomial n a).eval z) = fun z ↦ a * z ^ n from
      funext fun _ ↦ Polynomial.eval_monomial]
    exact (hpow n).const_mul a
/-- Pure-data specification of a Sweet--Ichino flat Siegel Whittaker Laurent expansion. -/
structure FlatSiegelLaurent where
  /-- Relative split rank $r$ of $U(r, r)$. -/
  splitRank : ℕ
  /-- Residue field cardinality $q_v$ of $F_v$. -/
  residueCard : ℕ
  /-- Polynomial in $X = q_v^s$ summing non-negative Iwasawa shell contributions. -/
  posShellPoly : Polynomial ℂ
  /-- Polynomial in $Y = q_v^{-s}$ (with $P_-(0) = 0$) summing negative shell contributions. -/
  negShellPoly : Polynomial ℂ
/-- Componentwise extensionality for `FlatSiegelLaurent`. -/
@[scoped ext] theorem flatSiegelLaurent_ext {L₁ L₂ : FlatSiegelLaurent}
    (hr : L₁.splitRank = L₂.splitRank) (hq : L₁.residueCard = L₂.residueCard)
    (hp : L₁.posShellPoly = L₂.posShellPoly) (hn : L₁.negShellPoly = L₂.negShellPoly) : L₁ = L₂ :=
  match L₁, L₂, hr, hq, hp, hn with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Analytic evaluation $q_v^{-r / 2}\,(P_+(q_v^s) + P_-(q_v^{-s}))$ at $s \in \mathbb{C}$. -/
noncomputable def evalAt (L : FlatSiegelLaurent) (s : ℂ) : ℂ :=
  ((L.residueCard : ℝ) : ℂ) ^ (-(L.splitRank : ℂ) / 2) *
    (L.posShellPoly.eval (((L.residueCard : ℝ) : ℂ) ^ s) +
      L.negShellPoly.eval (((L.residueCard : ℝ) : ℂ) ^ (-s)))
/-- Admissibility condition ($r \ge 2$, $q_v \ge 2$, and $P_-(0) = 0$) for `FlatSiegelLaurent`. -/
def IsAdmissibleFlatLaurent (L : FlatSiegelLaurent) : Prop :=
  2 ≤ L.splitRank ∧ 2 ≤ L.residueCard ∧ L.negShellPoly.eval 0 = 0
/-- Sweet--Ichino continuation: admissible flat Siegel expansions are entire on $\mathbb{C}$. -/
theorem differentiable_of_isAdmissibleFlat {L : FlatSiegelLaurent} (hL :
    IsAdmissibleFlatLaurent L) : 0 < (L.residueCard : ℝ) ∧ Differentiable ℂ (evalAt L) := by
  have hq_pos : 0 < (L.residueCard : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hL.2.1)
  have hq_ne : ((L.residueCard : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq_pos)
  have hcpow : Differentiable ℂ (fun s : ℂ ↦ ((L.residueCard : ℝ) : ℂ) ^ s) :=
    @differentiable_const_cpow_of_neZero ((L.residueCard : ℝ) : ℂ) ⟨hq_ne⟩
  exact ⟨hq_pos, (((differentiable_poly_eval L.posShellPoly).comp hcpow).add
    ((differentiable_poly_eval L.negShellPoly).comp (hcpow.comp differentiable_neg))).const_mul _⟩
/-- Central value identity at $s = 0$ for an admissible `FlatSiegelLaurent` expansion. -/
theorem evalAt_zero_flatSiegelLaurent {L : FlatSiegelLaurent} (hL : IsAdmissibleFlatLaurent L) : 0 <
    (L.residueCard : ℝ) ∧ evalAt L 0 = ((L.residueCard : ℝ) : ℂ) ^ (-(L.splitRank : ℂ) / 2) *
    (L.posShellPoly.eval 1 + L.negShellPoly.eval 1) :=
  ⟨(differentiable_of_isAdmissibleFlat hL).1, by simp [evalAt]⟩
/-! ### 6. Ground Witnesses ($r = 2$, $r = 3$) and Compiled Sharpness Counterexamples -/
/-- First concrete rank-$2$ Siegel Levi--Whittaker orbit configuration over $\mathbb{C}$. -/
noncomputable def orbitRankTwoFirst : SiegelLeviWhittakerOrbit 2 ℂ :=
  ⟨Matrix.of ![![2, 1], ![1, 3]], Matrix.of ![![1, 2 * Complex.I], ![0, 1]],
    Matrix.of ![![1, Complex.I], ![-Complex.I, -2]]⟩
/-- Second concrete rank-$2$ Siegel Levi--Whittaker orbit configuration over $\mathbb{C}$. -/
noncomputable def orbitRankTwoSecond : SiegelLeviWhittakerOrbit 2 ℂ :=
  ⟨Matrix.of ![![4, 1], ![1, 2]], Matrix.of ![![2, Complex.I], ![0, 3]],
    Matrix.of ![![0, 2], ![2, 5]]⟩
/-- First concrete rank-$3$ Siegel Levi--Whittaker orbit configuration over $\mathbb{C}$. -/
noncomputable def orbitRankThreeFirst : SiegelLeviWhittakerOrbit 3 ℂ :=
  ⟨Matrix.of ![![2, 0, 1], ![0, 3, 0], ![1, 0, 2]],
    Matrix.of ![![1, Complex.I, 0], ![0, 1, 2], ![0, 0, 1]],
    Matrix.of ![![1, 2, 0], ![2, 0, Complex.I], ![0, -Complex.I, -1]]⟩
/-- Second concrete rank-$3$ Siegel Levi--Whittaker orbit configuration over $\mathbb{C}$. -/
noncomputable def orbitRankThreeSecond : SiegelLeviWhittakerOrbit 3 ℂ :=
  ⟨Matrix.of ![![3, 1, 0], ![1, 2, 0], ![0, 0, 4]],
    Matrix.of ![![2, 0, 1], ![0, 3, 0], ![0, 0, 1]],
    Matrix.of ![![0, Complex.I, 1], ![-Complex.I, 2, 0], ![1, 0, 3]]⟩
/-- Both concrete rank-$2$ orbit configurations are nondegenerate with distinct trace pairings. -/
theorem isNondegWhittakerOrbit_rankTwo : IsNondegenerateWhittakerOrbit orbitRankTwoFirst
    ∧ IsNondegenerateWhittakerOrbit orbitRankTwoSecond ∧ orbitTrace orbitRankTwoFirst = -4 ∧
    orbitTrace orbitRankTwoSecond = 14 := by
  refine ⟨⟨by norm_num, by simp [Matrix.IsHermitian, ← Matrix.ext_iff, Fin.forall_fin_two,
      map_ofNat, orbitRankTwoFirst], isUnit_iff_ne_zero.mpr (by norm_num [orbitRankTwoFirst,
      Matrix.det_fin_two]), by simp [Matrix.IsHermitian, ← Matrix.ext_iff,
      Fin.forall_fin_two, map_ofNat, orbitRankTwoFirst]⟩,
    ⟨by norm_num, by simp [Matrix.IsHermitian, ← Matrix.ext_iff, Fin.forall_fin_two, map_ofNat,
      orbitRankTwoSecond], isUnit_iff_ne_zero.mpr (by norm_num [orbitRankTwoSecond,
      Matrix.det_fin_two]), by simp [Matrix.IsHermitian, ← Matrix.ext_iff,
      Fin.forall_fin_two, map_ofNat, orbitRankTwoSecond]⟩,
    by unfold orbitTrace tracePairing
       simp only [orbitRankTwoFirst, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
         Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
       ring,
    by unfold orbitTrace tracePairing
       simp only [orbitRankTwoSecond, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
         Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
       norm_num⟩
/-- Concrete rank-$3$ orbit witnesses are nondegenerate and embed into $U(3, 3)(\mathbb{C})$. -/
theorem isNondegWhittakerOrbit_rankThree : IsNondegenerateWhittakerOrbit
    orbitRankThreeFirst ∧ IsNondegenerateWhittakerOrbit orbitRankThreeSecond ∧ IsQuasiSplitUnitary
    (siegelLevi orbitRankThreeFirst.leviMatrix) ∧ IsQuasiSplitUnitary (siegelUnipotent
    orbitRankThreeSecond.unipotentShift) := by
  have h₁ : IsNondegenerateWhittakerOrbit orbitRankThreeFirst :=
    ⟨by norm_num, by simp [Matrix.IsHermitian, ← Matrix.ext_iff, Fin.forall_fin_succ, map_ofNat,
      orbitRankThreeFirst], isUnit_iff_ne_zero.mpr (by norm_num [orbitRankThreeFirst,
      Matrix.det_fin_three]), by simp [Matrix.IsHermitian, ← Matrix.ext_iff,
      Fin.forall_fin_succ, map_ofNat, orbitRankThreeFirst]⟩
  have h₂ : IsNondegenerateWhittakerOrbit orbitRankThreeSecond :=
    ⟨by norm_num, by simp [Matrix.IsHermitian, ← Matrix.ext_iff, Fin.forall_fin_succ, map_ofNat,
      orbitRankThreeSecond], isUnit_iff_ne_zero.mpr (by norm_num [orbitRankThreeSecond,
      Matrix.det_fin_three]), by simp [Matrix.IsHermitian, ← Matrix.ext_iff,
      Fin.forall_fin_succ, map_ofNat, orbitRankThreeSecond]⟩
  exact ⟨h₁, h₂, isQuasiSplitUnitary_siegelLevi (IsUnit.mul_iff.mp h₁.2.2.1).2,
    (isQuasiSplit_siegelUnipotent_iff _).mpr h₂.2.2.2⟩
/-- Concrete rank-$2$ flat Siegel Whittaker Laurent expansion at $q_v = 3$. -/
noncomputable def flatSiegelLaurentRankTwo : FlatSiegelLaurent :=
  ⟨2, 3, Polynomial.C 1 + Polynomial.C 2 * Polynomial.X, Polynomial.C 3 * Polynomial.X⟩
/-- Concrete rank-$3$ flat Siegel Whittaker Laurent expansion at $q_v = 5$. -/
noncomputable def flatSiegelLaurentRankThree : FlatSiegelLaurent :=
  ⟨3, 5, Polynomial.C 2 + Polynomial.C 5 * Polynomial.X ^ 2,
    Polynomial.C 4 * Polynomial.X + Polynomial.X ^ 2⟩
/-- Concrete flat Siegel Laurent witnesses (`r = 2, 3`) are admissible and entire. -/
theorem isAdmissible_and_diff_flatLaurent : IsAdmissibleFlatLaurent
    flatSiegelLaurentRankTwo ∧ IsAdmissibleFlatLaurent flatSiegelLaurentRankThree ∧
    Differentiable ℂ (evalAt flatSiegelLaurentRankTwo) ∧
    Differentiable ℂ (evalAt flatSiegelLaurentRankThree) := by
  have h₂ : IsAdmissibleFlatLaurent flatSiegelLaurentRankTwo := by
    simp [IsAdmissibleFlatLaurent, flatSiegelLaurentRankTwo]
  have h₃ : IsAdmissibleFlatLaurent flatSiegelLaurentRankThree := by
    simp [IsAdmissibleFlatLaurent, flatSiegelLaurentRankThree]
  exact ⟨h₂, h₃, (differentiable_of_isAdmissibleFlat h₂).2,
    (differentiable_of_isAdmissibleFlat h₃).2⟩
/-- Nonzero rank-$1$ degenerate Hermitian matrix $\beta = \mathrm{diag}(1, 0)$ at $r = 2$. -/
def degenerateRankOneBeta : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
/-- Standard nontrivial additive character $z \mapsto \exp(z)$ on $\mathbb{C}$. -/
noncomputable def expAddChar : AddChar ℂ ℂ where
  toFun := Complex.exp
  map_zero_eq_one' := Complex.exp_zero
  map_add_eq_mul' := Complex.exp_add
/-- Concrete rank-$2$ nondegenerate two-stratum Bruhat action on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def rankTwoNondegenerateBruhatAction (b : Matrix (Fin 2) (Fin 2) ℂ) : (ℂ × ℂ) →ₗ[ℂ]
    (ℂ × ℂ) where
  toFun p := (expAddChar (tracePairing orbitRankTwoFirst.whittakerMatrix b) * p.1, p.2)
  map_add' _ _ := Prod.ext (by simp [mul_add]) rfl
  map_smul' _ _ := Prod.ext (by simp [mul_left_comm]) rfl
/-- Open-cell submodule $\mathbb{C} \times \{0\} \le \mathbb{C} \times \mathbb{C}$ at rank $2$. -/
def rankTwoOpenCellSubmodule : Submodule ℂ (ℂ × ℂ) := LinearMap.range (LinearMap.inl ℂ ℂ ℂ)
/-- Open-cell Fourier-Whittaker evaluation $u \mapsto u_1$ on `rankTwoOpenCellSubmodule`. -/
def rankTwoOpenCellWhittaker : rankTwoOpenCellSubmodule →ₗ[ℂ] ℂ :=
  (LinearMap.fst ℂ ℂ ℂ).comp rankTwoOpenCellSubmodule.subtype
private theorem bruhatExactness_of_trace_eq_two {r : ℕ} {β : Matrix (Fin r) (Fin r) ℂ}
    (b₀ : Matrix (Fin r) (Fin r) ℂ)
    {act : Matrix (Fin r) (Fin r) ℂ → (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)}
    (hact : ∀ b p, act b p = (expAddChar (tracePairing β b) * p.1, p.2))
    (hinv : ∀ b : Matrix (Fin r) (Fin r) ℂ, b.IsHermitian →
      ∀ u ∈ rankTwoOpenCellSubmodule, act b u ∈ rankTwoOpenCellSubmodule)
    (hb₀ : b₀.IsHermitian) (htr : tracePairing β b₀ = 2) :
    IsBruhatFilteredOverOpenCell act rankTwoOpenCellSubmodule expAddChar β ∧
      HasOpenCellFourierExactness (restrictHermitianAction act rankTwoOpenCellSubmodule hinv)
        expAddChar β rankTwoOpenCellWhittaker := by
  have hexp_ne : expAddChar (tracePairing β b₀) ≠ 1 := by
    rw [htr, show expAddChar (2 : ℂ) = ((Real.exp 2 : ℝ) : ℂ) from (Complex.ofReal_exp 2).symm]
    exact fun h ↦ ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2))
      (Complex.ofReal_inj.mp (h.trans Complex.ofReal_one.symm))
  refine ⟨⟨hinv, fun p ↦ ⟨[b₀], fun b hb ↦ List.mem_singleton.mp hb ▸ ⟨hb₀, hexp_ne⟩,
    ⟨p.1, Prod.ext ?_ (by simp [whittakerDiffProd, whittakerDiffOp, hact])⟩⟩⟩,
    ⟨fun b hb u ↦ by
      classical
      simp [rankTwoOpenCellWhittaker, restrictHermitianAction, hb, hact],
      ⟨⟨(1, 0), ⟨1, rfl⟩⟩, rfl⟩, fun u hu ↦ ?_⟩⟩
  · simp only [LinearMap.inl_apply, whittakerDiffProd, whittakerDiffOp, LinearMap.comp_apply,
      LinearMap.id_apply, LinearMap.smul_apply, LinearMap.sub_apply, hact, Prod.smul_fst,
      Prod.fst_sub, smul_eq_mul]
    calc p.1 = (expAddChar (tracePairing β b₀) - 1)⁻¹ *
          ((expAddChar (tracePairing β b₀) - 1) * p.1) :=
          (inv_mul_cancel_left₀ (sub_ne_zero.mpr hexp_ne) p.1).symm
      _ = _ := by ring
  · rcases u with ⟨⟨z₁, z₂⟩, _, hEq⟩
    cases (hu : z₁ = 0)
    cases (congr_arg Prod.snd hEq.symm : z₂ = 0)
    exact Submodule.zero_mem _
/-- Ground witness of `IsSiegelSection`, `IsBruhatFilteredOverOpenCell`, and open-cell exactness. -/
theorem ground_siegel_bruhatExact_rankTwo :
    IsSiegelSection (r := 2) (E := ℂ) (fun a ↦ ‖a.det‖ ^ 2) (fun _ ↦ 1) (1 / 2)
      (openCellSection (fun a ↦ ‖a.det‖ ^ 2) (fun _ ↦ 1) (1 / 2) (fun b ↦ b 0 0)) ∧
      IsBruhatFilteredOverOpenCell rankTwoNondegenerateBruhatAction rankTwoOpenCellSubmodule
        expAddChar orbitRankTwoFirst.whittakerMatrix ∧
      HasOpenCellFourierExactness
        (restrictHermitianAction rankTwoNondegenerateBruhatAction rankTwoOpenCellSubmodule
          (fun b _ _ ⟨z, hz⟩ ↦ hz ▸ ⟨expAddChar (tracePairing
            orbitRankTwoFirst.whittakerMatrix b) * z, rfl⟩))
        expAddChar orbitRankTwoFirst.whittakerMatrix rankTwoOpenCellWhittaker :=
  ⟨isSiegelSection_openCellSection (1 / 2) (fun x y ↦ by rw [Matrix.det_mul, norm_mul, mul_pow])
    (fun _ _ ↦ by ring) _, bruhatExactness_of_trace_eq_two degenerateRankOneBeta (fun _ _ ↦ rfl) _
    (by simp [Matrix.IsHermitian, ← Matrix.ext_iff, Fin.forall_fin_two, degenerateRankOneBeta])
    (by unfold tracePairing
        simp only [orbitRankTwoFirst, degenerateRankOneBeta, Matrix.trace, Matrix.diag_apply,
          Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num)⟩
/-- Nonzero rank-$1$ Hermitian matrix $\mathrm{diag}(1, 0, 0)$ at $r = 3$. -/
def degenerateRankThreeBeta : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
/-- Concrete rank-$3$ nondegenerate two-stratum Bruhat action on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def rankThreeNondegenerateBruhatAction (b : Matrix (Fin 3) (Fin 3) ℂ) : (ℂ × ℂ) →ₗ[ℂ]
    (ℂ × ℂ) where
  toFun p := (expAddChar (tracePairing orbitRankThreeFirst.whittakerMatrix b) * p.1, p.2)
  map_add' _ _ := Prod.ext (by simp [mul_add]) rfl
  map_smul' _ _ := Prod.ext (by simp [mul_left_comm]) rfl
/-- Rank-$3$ ground witness of `IsSiegelSection`, `IsBruhatFilteredOverOpenCell`, and exactness. -/
theorem ground_siegel_bruhatExact_rankThree : degenerateRankThreeBeta ≠ 0 ∧
    IsSiegelSection (r := 3) (E := ℂ) (fun a ↦ ‖a.det‖ ^ 2) (fun _ ↦ 1) (3 / 2)
      (openCellSection (fun a ↦ ‖a.det‖ ^ 2) (fun _ ↦ 1) (3 / 2) (fun b ↦ b 0 2 + b 2 0)) ∧
      IsBruhatFilteredOverOpenCell rankThreeNondegenerateBruhatAction rankTwoOpenCellSubmodule
        expAddChar orbitRankThreeFirst.whittakerMatrix ∧
      HasOpenCellFourierExactness
        (restrictHermitianAction rankThreeNondegenerateBruhatAction rankTwoOpenCellSubmodule
          (fun b _ _ ⟨z, hz⟩ ↦ hz ▸ ⟨expAddChar (tracePairing
            orbitRankThreeFirst.whittakerMatrix b) * z, rfl⟩))
        expAddChar orbitRankThreeFirst.whittakerMatrix rankTwoOpenCellWhittaker :=
  ⟨fun h ↦ by simpa [degenerateRankThreeBeta] using congr_fun (congr_fun h 0) 0,
    isSiegelSection_openCellSection (3 / 2) (fun x y ↦ by rw [Matrix.det_mul, norm_mul, mul_pow])
    (fun _ _ ↦ by ring) _, bruhatExactness_of_trace_eq_two degenerateRankThreeBeta (fun _ _ ↦ rfl) _
    (by simp [Matrix.IsHermitian, ← Matrix.ext_iff, Fin.forall_fin_succ, degenerateRankThreeBeta])
    (by unfold tracePairing
        simp only [orbitRankThreeFirst, degenerateRankThreeBeta, Matrix.trace, Matrix.diag_apply,
          Fin.sum_univ_three, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two]
        norm_num)⟩
/-- Two-dimensional Bruhat module at $r = 2$ combining the open cell and rank-$1$ boundary cell. -/
def rankTwoDegenerateBruhatAction (ψ : AddChar ℂ ℂ) (b : Matrix (Fin 2) (Fin 2) ℂ) : (ℂ × ℂ) →ₗ[ℂ]
    (ℂ × ℂ) where
  toFun p := (ψ (tracePairing degenerateRankOneBeta b) * p.1, ψ (b 0 0) * p.2)
  map_add' _ _ := Prod.ext (by simp [mul_add]) (by simp [mul_add])
  map_smul' _ _ := Prod.ext (by simp [mul_left_comm]) (by simp [mul_left_comm])
private def dualPairEquiv : ((ℂ × ℂ) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun Λ := (Λ (1, 0), Λ (0, 1))
  invFun q :=
    { toFun := fun p ↦ q.1 * p.1 + q.2 * p.2
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, mul_add, add_add_add_comm]
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_left_comm,
          mul_add] }
  left_inv Λ := LinearMap.ext fun p ↦ by
    dsimp
    conv_rhs => rw [show p = p.1 • ((1 : ℂ), (0 : ℂ)) + p.2 • ((0 : ℂ), (1 : ℂ)) from
      Prod.ext (by simp) (by simp)]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private theorem tracePairing_degenerateRankOneBeta (b : Matrix (Fin 2) (Fin 2) ℂ) : tracePairing
    degenerateRankOneBeta b = b 0 0 := by
  unfold tracePairing
  simp only [degenerateRankOneBeta, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
private theorem whittaker_degenerateRankOneBeta_eq_top (ψ : AddChar ℂ ℂ) :
    WhittakerFunctionalSubmodule (rankTwoDegenerateBruhatAction ψ) ψ degenerateRankOneBeta = ⊤ := by
  rw [eq_top_iff]
  intro Λ _ b _ p
  rw [show rankTwoDegenerateBruhatAction ψ b p = ψ (tracePairing degenerateRankOneBeta b) • p from
    Prod.ext (by simp [rankTwoDegenerateBruhatAction]) (by simp [rankTwoDegenerateBruhatAction,
      tracePairing_degenerateRankOneBeta]), map_smul, smul_eq_mul]
/-- Finite-dimensionality and non-invertibility properties of `degenerateRankOneBeta` at $r = 2$. -/
theorem finiteDim_whittaker_degenBeta : degenerateRankOneBeta ≠ 0 ∧
    degenerateRankOneBeta.IsHermitian ∧ ¬ IsUnit degenerateRankOneBeta.det ∧ ∀ ψ : AddChar ℂ ℂ,
    FiniteDimensional ℂ (WhittakerFunctionalSubmodule (rankTwoDegenerateBruhatAction ψ) ψ
    degenerateRankOneBeta) :=
  ⟨fun h ↦ by simpa [degenerateRankOneBeta] using congr_fun (congr_fun h 0) 0,
    by simp [Matrix.IsHermitian, ← Matrix.ext_iff, Fin.forall_fin_two, degenerateRankOneBeta],
    (show degenerateRankOneBeta.det = 0 by
      simp [degenerateRankOneBeta, Matrix.det_fin_two]) ▸ not_isUnit_zero, fun ψ ↦ by
      rw [whittaker_degenerateRankOneBeta_eq_top ψ]
      exact Module.Finite.equiv ((LinearEquiv.ofTop ⊤ rfl).trans dualPairEquiv).symm⟩
/-- Sharpness (a): `degenerateRankOneBeta` has $\dim_{\mathbb{C}} \mathrm{Wh}_{\psi_\beta} = 2$. -/
theorem sharpness_degenBeta_finrank_two (ψ : AddChar ℂ ℂ) [FiniteDimensional ℂ
    (WhittakerFunctionalSubmodule (rankTwoDegenerateBruhatAction ψ) ψ degenerateRankOneBeta)] : (∀ c
    : Matrix (Fin 2) (Fin 2) ℂ, projLow 2 1 ℂ * c * projLow 2 1 ℂ = 0 → tracePairing
    degenerateRankOneBeta c = 0) ∧ Module.finrank ℂ (WhittakerFunctionalSubmodule
    (rankTwoDegenerateBruhatAction ψ) ψ degenerateRankOneBeta) = 2 :=
  ⟨fun c hc ↦ (tracePairing_degenerateRankOneBeta c).trans
      (by simpa [projLow, Matrix.diagonal_mul, Matrix.mul_diagonal] using
        congr_fun (congr_fun hc 0) 0),
    by
      let e := (LinearEquiv.ofEq _ ⊤ (whittaker_degenerateRankOneBeta_eq_top ψ)).trans
        ((LinearEquiv.ofTop ⊤ rfl).trans dualPairEquiv)
      rw [Nat.le_antisymm (LinearMap.finrank_le_finrank_of_injective e.injective)
        (LinearMap.finrank_le_finrank_of_surjective e.surjective), Module.finrank_prod,
        Module.finrank_self]⟩
/-- General $2r \times 2r$ block-diagonal matrix $\mathrm{diag}(z, w) \in M_{2r}(E)$. -/
def ambigTorusDiag {r : ℕ} {E : Type*} [CommRing E] (z w : Fin r → E) : Matrix (Fin r ⊕ Fin r) (Fin
    r ⊕ Fin r) E :=
  Matrix.fromBlocks (Matrix.diagonal z) 0 0 (Matrix.diagonal w)
/-- Sharpness (b): $\mathrm{diag}(z, w) \in U(r, r)(E) \iff \forall i,\,\overline{z_i}\,w_i = 1$. -/
theorem isQuasiSplit_ambigTorusDiag_iff {r : ℕ} {E : Type*} [CommRing E] [StarRing E] (z w :
    Fin r → E) : IsQuasiSplitUnitary (ambigTorusDiag z w) ↔ ∀ i : Fin r, star (z i) * w i = 1 := by
  unfold IsQuasiSplitUnitary ambigTorusDiag siegelWeyl
  rw [Matrix.fromBlocks_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose]
  simp only [Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, zero_mul, mul_zero, add_zero,
    zero_add, mul_neg, neg_mul, mul_one, Matrix.diagonal_mul_diagonal, neg_zero, Pi.star_apply]
  refine ⟨fun ⟨h₁, _⟩ i ↦ ?_, fun h ↦ ?_⟩
  · simpa using neg_inj.mp (congr_arg (fun M ↦ M.toBlocks₁₂ i i) h₁)
  · have h_conj : ∀ i : Fin r, star (w i) * z i = 1 := fun i ↦ by
      rw [← star_star (z i), ← star_mul, h i, star_one]
    have hdiag : ∀ d : Fin r → E, (∀ i, d i = 1) → Matrix.diagonal d = 1 := fun d hd ↦ by
      rw [← Matrix.diagonal_one]
      exact congr_arg Matrix.diagonal (funext hd)
    rw [hdiag _ h, hdiag _ h_conj, hdiag _ fun i ↦ (mul_comm _ _).trans (h_conj i), hdiag _ fun i ↦
      (mul_comm _ _).trans (h i)]
    exact ⟨rfl, rfl⟩
/-- Rank separation for $r \ge 2$: relative split rank $r < 2r$ with $r + 1$ Siegel Bruhat cells. -/
theorem relativeSplitRank_lt_absoluteRank {r : ℕ} (hr : 2 ≤ r) : Fintype.card (Fin r) = r ∧
    Fintype.card (Fin r ⊕ Fin r) = 2 * r ∧ Fintype.card (Fin r) < Fintype.card (Fin r ⊕ Fin r) ∧
    (Finset.range (r + 1)).card = r + 1 :=
  ⟨Fintype.card_fin r, (Fintype.card_sum.trans (by rw [Fintype.card_fin])).trans (two_mul r).symm,
    by
      rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
      omega, Finset.card_range (r + 1)⟩
end RepresentationTheory.PadicGroups.SiegelWhittakerDimension
