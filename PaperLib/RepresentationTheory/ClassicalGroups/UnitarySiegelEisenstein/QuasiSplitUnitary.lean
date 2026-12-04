module

public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Quasi-Split Unitary Groups, Siegel Parabolic, and Bruhat Rank Stratification

This module develops foundational algebraic infrastructure for the quasi-split unitary group
$\mathrm{U}(n, n)$ over an involutive commutative ring $(E, \star)$, its Siegel parabolic
subgroup $P_S = N_S \rtimes M_S$, its Bruhat Weyl representatives $w_r$, and the Bruhat rank
stratification into $n + 1$ pairwise disjoint double cosets $P_S w_r P_S$. All theorems are
proved unconditionally from standard Lean axioms.

## Main declarations

* **Split skew-Hermitian form and quasi-split unitary group**: `splitSkewForm`, `unitaryGroupNN`,
  `mem_unitaryGroupNN_iff`, `unitaryGroupNN_inv_val`, `unitaryGroupNN_blocks_iff`,
  `unitaryGroupNN_inv_blocks`.
* **Hermitian matrices and trace pairing**: `HermitianMat`, `hermCongruence`, `hermTracePairing`,
  `hermTracePairing_comm`, `star_hermTracePairing`, `hermTracePairing_congruence`.
* **Siegel parabolic and Levi decomposition**: `glConjTransposeInv`, `siegelLeviHom`,
  `upperUnipotentGL`, `siegelUnipotent`, `siegelUnipotentHom`,
  `siegelLeviHom_conj_siegelUnipotent`, `siegelParabolic`, `existsUnique_siegelParabolic_decomp`,
  `siegelUnipotentSubgroup`, `siegelUnipotentSubgroup_normal`.
* **Bruhat Weyl representatives and rank stratification**: `diagProj`, `bruhatWeyl`,
  `bruhatWeyl_mul_unipotent_mul_levi`, `bruhatDoubleCoset`, `existsUnique_openBruhatCell_decomp`,
  `bruhatRank`, `bruhatRank_doubleCoset`, `bruhatRank_bruhatWeyl`, `bruhatDoubleCoset_disjoint`.

## References

* Daniel Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997
  (DOI: `10.1017/cbo9780511609572`).
* Nicolas Bourbaki, *Lie groups and Lie algebras. Chapters 1–3*, Springer-Verlag, Berlin, 1998
  (ISBN: `3-540-64242-0`).
* Atsushi Ichino, *A regularized Siegel-Weil formula for unitary groups*, 2004
  (DOI: `10.1007/s00209-003-0580-5`).
* Stephen S. Kudla and Stephen Rallis, *Degenerate principal series and invariant distributions*,
  1990 (DOI: `10.1007/bf02764727`).
-/

public section

open Matrix

namespace PaperLib.UnitarySiegelEisenstein

/-! ### Section 1: Quasi-Split Unitary Group `U(n, n)` and Siegel Parabolic `P_S` -/

section SplitSkewForm

variable (n : ℕ) (E : Type*) [CommRing E]

/-- The standard split skew-Hermitian form $J_n = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$
on $E^n \oplus E^n$. -/
def splitSkewForm : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem splitSkewForm_def :
    splitSkewForm n E = Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) E) 1 (-1) 0 := by
  rfl

@[simp] theorem splitSkewForm_toBlocks₁₁ : (splitSkewForm n E).toBlocks₁₁ = 0 := by
  simp [splitSkewForm_def]

@[simp] theorem splitSkewForm_toBlocks₁₂ : (splitSkewForm n E).toBlocks₁₂ = 1 := by
  simp [splitSkewForm_def]

@[simp] theorem splitSkewForm_toBlocks₂₁ : (splitSkewForm n E).toBlocks₂₁ = -1 := by
  simp [splitSkewForm_def]

@[simp] theorem splitSkewForm_toBlocks₂₂ : (splitSkewForm n E).toBlocks₂₂ = 0 := by
  simp [splitSkewForm_def]

/-- The split skew-Hermitian form satisfies $J_n^{\mathrm{H}} = -J_n$. -/
@[simp] theorem conjTranspose_splitSkewForm [StarRing E] :
    (splitSkewForm n E)ᴴ = -splitSkewForm n E := by
  rw [splitSkewForm_def, fromBlocks_conjTranspose, fromBlocks_neg]
  simp

/-- The split skew-Hermitian form is skew-involutive: $J_n^2 = -I_{2n}$. -/
@[simp] theorem splitSkewForm_mul_self :
    splitSkewForm n E * splitSkewForm n E = -1 := by
  rw [splitSkewForm_def, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp

/-- The split skew-Hermitian form is a unit in $M_{2n}(E)$. -/
theorem isUnit_splitSkewForm : IsUnit (splitSkewForm n E) :=
  ⟨⟨splitSkewForm n E, -splitSkewForm n E,
    by rw [Matrix.mul_neg, splitSkewForm_mul_self, neg_neg],
    by rw [Matrix.neg_mul, splitSkewForm_mul_self, neg_neg]⟩, rfl⟩

/-- The determinant of the split skew-Hermitian form is a unit in $E$. -/
theorem isUnit_det_splitSkewForm : IsUnit (splitSkewForm n E).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_splitSkewForm n E)

end SplitSkewForm

section UnitaryGroupNN

variable (n : ℕ) (E : Type*) [CommRing E] [StarRing E]

/-- The quasi-split unitary group
$\mathrm{U}(n, n)(E) = \mathrm{U}(J_n) \le \mathrm{GL}_{2n}(E)$. -/
abbrev unitaryGroupNN : Subgroup (GL (Fin n ⊕ Fin n) E) :=
  UnitarySimilitude.U (splitSkewForm n E)

variable {n E}

@[grind =] theorem mem_unitaryGroupNN_iff {g : GL (Fin n ⊕ Fin n) E} :
    g ∈ unitaryGroupNN n E ↔
      g.val * splitSkewForm n E * g.valᴴ = splitSkewForm n E :=
  UnitarySimilitude.mem_U_iff

/-- Defining identity $g J_n g^{\mathrm{H}} = J_n$ for $g \in \mathrm{U}(n, n)(E)$. -/
theorem unitaryGroupNN_mul_form_mul_conjTranspose (g : unitaryGroupNN n E) :
    g.1.val * splitSkewForm n E * g.1.valᴴ = splitSkewForm n E :=
  mem_unitaryGroupNN_iff.mp g.2

/-- Explicit inverse formula $g^{-1} = -J_n g^{\mathrm{H}} J_n$ in $\mathrm{U}(n, n)(E)$. -/
theorem unitaryGroupNN_inv_val (g : unitaryGroupNN n E) :
    (g⁻¹).1.val = -(splitSkewForm n E * g.1.valᴴ * splitSkewForm n E) := by
  have hmul : g.1.val * (-(splitSkewForm n E * g.1.valᴴ * splitSkewForm n E)) = 1 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      unitaryGroupNN_mul_form_mul_conjTranspose g, splitSkewForm_mul_self, neg_neg]
  have h1 := congrArg (fun M => (g⁻¹).1.val * M) hmul
  simpa [Matrix.mul_assoc, Subgroup.coe_inv] using h1.symm

/-- Dual unitary identity $g^{\mathrm{H}} J_n g = J_n$ for $g \in \mathrm{U}(n, n)(E)$. -/
theorem unitaryGroupNN_conjTranspose_mul_form_mul (g : unitaryGroupNN n E) :
    g.1.valᴴ * splitSkewForm n E * g.1.val = splitSkewForm n E := by
  have hinv : (g⁻¹).1.val * g.1.val = 1 := by
    change (g.1⁻¹ : GL _ E).val * g.1.val = 1
    exact Units.inv_mul g.1
  rw [unitaryGroupNN_inv_val g] at hinv
  have hmul := congrArg (fun M => splitSkewForm n E * M) hinv
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, splitSkewForm_mul_self,
    Matrix.neg_mul, neg_neg, Matrix.one_mul, Matrix.mul_one] at hmul
  exact hmul

/-- Block characterization of membership in $\mathrm{U}(n, n)(E)$ for
$g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
theorem unitaryGroupNN_blocks_iff {g : GL (Fin n ⊕ Fin n) E} :
    g ∈ unitaryGroupNN n E ↔
      let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := g.val
      M.toBlocks₁₁ * M.toBlocks₁₂ᴴ = M.toBlocks₁₂ * M.toBlocks₁₁ᴴ ∧
      M.toBlocks₁₁ * M.toBlocks₂₂ᴴ - M.toBlocks₁₂ * M.toBlocks₂₁ᴴ = 1 ∧
      M.toBlocks₂₁ * M.toBlocks₂₂ᴴ = M.toBlocks₂₂ * M.toBlocks₂₁ᴴ := by
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := g.val
  set A := M.toBlocks₁₁; set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁; set D := M.toBlocks₂₂
  have hM : M = Matrix.fromBlocks A B C D := (fromBlocks_toBlocks M).symm
  rw [mem_unitaryGroupNN_iff]
  change M * splitSkewForm n E * Mᴴ = splitSkewForm n E ↔ _
  rw [hM, splitSkewForm_def, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    zero_add, add_zero, fromBlocks_inj, sub_eq_add_neg]
  constructor
  · rintro ⟨h11, h12, _, h22⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h11))
    · simpa [sub_eq_add_neg, add_comm] using h12
    · exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h22))
  · rintro ⟨h11, h12, h22⟩
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂] at h11 h12 h22
    have h21 : -(D * Aᴴ) + C * Bᴴ = -1 := by
      have h12' := congrArg Matrix.conjTranspose h12
      simp only [conjTranspose_add, conjTranspose_neg, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_one] at h12'
      have hneg := congrArg Neg.neg h12'
      simpa [neg_add, add_comm] using hneg
    refine ⟨?_, ?_, h21, ?_⟩
    · rw [h11, neg_add_cancel]
    · simpa [add_comm] using h12
    · rw [h22, neg_add_cancel]

/-- Block equations for $g^{\mathrm{H}} J_n g = J_n$ with
$g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
theorem unitaryGroupNN_conjTranspose_blocks (g : unitaryGroupNN n E) :
    let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := g.1.val
    M.toBlocks₁₁ᴴ * M.toBlocks₂₁ = M.toBlocks₂₁ᴴ * M.toBlocks₁₁ ∧
    M.toBlocks₁₁ᴴ * M.toBlocks₂₂ - M.toBlocks₂₁ᴴ * M.toBlocks₁₂ = 1 ∧
    M.toBlocks₁₂ᴴ * M.toBlocks₂₂ = M.toBlocks₂₂ᴴ * M.toBlocks₁₂ := by
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := g.1.val
  set A := M.toBlocks₁₁; set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁; set D := M.toBlocks₂₂
  have hM : M = Matrix.fromBlocks A B C D := (fromBlocks_toBlocks M).symm
  have h := unitaryGroupNN_conjTranspose_mul_form_mul g
  change Mᴴ * splitSkewForm n E * M = splitSkewForm n E at h
  rw [hM, splitSkewForm_def, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    zero_add, add_zero, fromBlocks_inj] at h
  rcases h with ⟨h11, h12, _, h22⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h11))
  · simpa [sub_eq_add_neg, add_comm] using h12
  · exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h22))

/-- The inverse of a block matrix in $\mathrm{U}(n, n)(E)$ has blocks
$\begin{pmatrix} D^{\mathrm{H}} & -B^{\mathrm{H}} \\ -C^{\mathrm{H}} & A^{\mathrm{H}}
\end{pmatrix}$. -/
theorem unitaryGroupNN_inv_blocks (g : unitaryGroupNN n E) :
    (g⁻¹).1.val =
      Matrix.fromBlocks (g.1.val.toBlocks₂₂)ᴴ (-(g.1.val.toBlocks₁₂)ᴴ)
        (-(g.1.val.toBlocks₂₁)ᴴ) (g.1.val.toBlocks₁₁)ᴴ := by
  rw [unitaryGroupNN_inv_val g]
  have hM : g.1.val = Matrix.fromBlocks g.1.val.toBlocks₁₁ g.1.val.toBlocks₁₂
      g.1.val.toBlocks₂₁ g.1.val.toBlocks₂₂ := (fromBlocks_toBlocks _).symm
  conv_lhs => rw [hM]
  rw [splitSkewForm_def, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_neg]
  simp

end UnitaryGroupNN

section HermitianMat

variable (n : ℕ) (E : Type*) [CommRing E] [StarRing E]

/-- The additive subgroup of $n \times n$ Hermitian matrices over $(E, \star)$. -/
def HermitianMat : AddSubgroup (Matrix (Fin n) (Fin n) E) where
  carrier := { B | B.IsHermitian }
  zero_mem' := Matrix.isHermitian_zero
  add_mem' ha hb := ha.add hb
  neg_mem' ha := ha.neg

variable {n E}

theorem hermitianMat_def :
    (HermitianMat n E : Set (Matrix (Fin n) (Fin n) E)) = { B | B.IsHermitian } := by
  rfl

@[simp, grind =] theorem mem_hermitianMat_iff {B : Matrix (Fin n) (Fin n) E} :
    B ∈ HermitianMat n E ↔ B.IsHermitian := by
  rfl

@[simp] theorem hermitianMat_conjTranspose (B : HermitianMat n E) : B.1ᴴ = B.1 :=
  (mem_hermitianMat_iff.mp B.2).eq

/-- Congruence action $B \mapsto a B a^{\mathrm{H}}$ on Hermitian matrices. -/
def hermCongruence (a : Matrix (Fin n) (Fin n) E) (B : HermitianMat n E) : HermitianMat n E :=
  ⟨a * B.1 * aᴴ, by
    rw [mem_hermitianMat_iff]
    change (a * B.1 * aᴴ)ᴴ = a * B.1 * aᴴ
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hermitianMat_conjTranspose B]⟩

@[simp] theorem hermCongruence_coe (a : Matrix (Fin n) (Fin n) E) (B : HermitianMat n E) :
    (hermCongruence a B : Matrix (Fin n) (Fin n) E) = a * B.1 * aᴴ := by
  rfl

@[simp] theorem hermCongruence_one (B : HermitianMat n E) :
    hermCongruence (1 : Matrix (Fin n) (Fin n) E) B = B := by
  ext i j; simp

theorem hermCongruence_mul (a b : Matrix (Fin n) (Fin n) E) (B : HermitianMat n E) :
    hermCongruence (a * b) B = hermCongruence a (hermCongruence b B) := by
  ext i j
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

@[simp] theorem hermCongruence_zero (a : Matrix (Fin n) (Fin n) E) :
    hermCongruence a (0 : HermitianMat n E) = 0 := by
  ext i j; simp

theorem hermCongruence_add (a : Matrix (Fin n) (Fin n) E) (B₁ B₂ : HermitianMat n E) :
    hermCongruence a (B₁ + B₂) = hermCongruence a B₁ + hermCongruence a B₂ := by
  ext i j
  simp [Matrix.mul_add, Matrix.add_mul]

/-- The Hermitian trace pairing $\langle \beta, b \rangle = \mathrm{tr}(\beta b)$. -/
def hermTracePairing (β b : HermitianMat n E) : E :=
  (β.1 * b.1).trace

theorem hermTracePairing_def (β b : HermitianMat n E) :
    hermTracePairing β b = (β.1 * b.1).trace := by
  rfl

/-- The Hermitian trace pairing is symmetric: $\mathrm{tr}(\beta b) = \mathrm{tr}(b \beta)$. -/
theorem hermTracePairing_comm (β b : HermitianMat n E) :
    hermTracePairing β b = hermTracePairing b β := by
  rw [hermTracePairing_def, hermTracePairing_def]
  exact Matrix.trace_mul_comm β.1 b.1

/-- The Hermitian trace pairing takes self-adjoint values:
$\mathrm{tr}(\beta b)^\star = \mathrm{tr}(\beta b)$. -/
@[simp] theorem star_hermTracePairing (β b : HermitianMat n E) :
    star (hermTracePairing β b) = hermTracePairing β b := by
  rw [hermTracePairing_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    hermitianMat_conjTranspose β, hermitianMat_conjTranspose b, Matrix.trace_mul_comm]

/-- Adjointness of congruence under the Hermitian trace pairing:
$\mathrm{tr}(\beta (a b a^{\mathrm{H}})) = \mathrm{tr}((a^{\mathrm{H}} \beta a) b)$. -/
theorem hermTracePairing_congruence (a : Matrix (Fin n) (Fin n) E) (β b : HermitianMat n E) :
    hermTracePairing β (hermCongruence a b) = hermTracePairing (hermCongruence aᴴ β) b := by
  simp only [hermTracePairing_def, hermCongruence_coe, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

@[simp] theorem hermTracePairing_zero_right (β : HermitianMat n E) :
    hermTracePairing β 0 = 0 := by
  simp [hermTracePairing_def]

theorem hermTracePairing_add_right (β b₁ b₂ : HermitianMat n E) :
    hermTracePairing β (b₁ + b₂) = hermTracePairing β b₁ + hermTracePairing β b₂ := by
  simp [hermTracePairing_def, Matrix.mul_add, Matrix.trace_add]

theorem hermTracePairing_add_left (β₁ β₂ b : HermitianMat n E) :
    hermTracePairing (β₁ + β₂) b = hermTracePairing β₁ b + hermTracePairing β₂ b := by
  simp [hermTracePairing_def, Matrix.add_mul, Matrix.trace_add]

end HermitianMat

section SiegelParabolic

variable (n : ℕ) (E : Type*) [CommRing E] [StarRing E]

/-- The involutive automorphism $a \mapsto (a^{-1})^{\mathrm{H}}$ on $\mathrm{GL}_n(E)$. -/
def glConjTransposeInv : GL (Fin n) E →* GL (Fin n) E where
  toFun a :=
    { val := a⁻¹.valᴴ
      inv := a.valᴴ
      val_inv := by rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
      inv_val := by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one] }
  map_one' := by
    apply Units.ext
    simp
  map_mul' a b := by
    apply Units.ext
    simp [_root_.mul_inv_rev, Matrix.conjTranspose_mul]

@[simp] theorem glConjTransposeInv_coe (a : GL (Fin n) E) :
    (glConjTransposeInv n E a).val = (a⁻¹.val)ᴴ := by
  rfl

theorem glConjTransposeInv_inv_coe (a : GL (Fin n) E) :
    ((glConjTransposeInv n E a)⁻¹).val = a.valᴴ := by
  rfl

@[simp] theorem glConjTransposeInv_involutive (a : GL (Fin n) E) :
    glConjTransposeInv n E (glConjTransposeInv n E a) = a := by
  apply Units.ext
  rw [glConjTransposeInv_coe, glConjTransposeInv_inv_coe, conjTranspose_conjTranspose]

private def blockDiagGL (a d : GL (Fin n) E) : GL (Fin n ⊕ Fin n) E where
  val := Matrix.fromBlocks a.val 0 0 d.val
  inv := Matrix.fromBlocks a⁻¹.val 0 0 d⁻¹.val
  val_inv := by rw [fromBlocks_multiply, ← fromBlocks_one]; simp
  inv_val := by rw [fromBlocks_multiply, ← fromBlocks_one]; simp

/-- The Siegel Levi embedding $m : \mathrm{GL}_n(E) \hookrightarrow \mathrm{U}(n, n)(E)$,
$a \mapsto \mathrm{diag}(a, (a^{-1})^{\mathrm{H}})$. -/
def siegelLeviHom : GL (Fin n) E →* unitaryGroupNN n E where
  toFun a :=
    ⟨blockDiagGL n E a (glConjTransposeInv n E a), by
      rw [mem_unitaryGroupNN_iff]
      change Matrix.fromBlocks a.val 0 0 (a⁻¹.val)ᴴ * splitSkewForm n E *
        (Matrix.fromBlocks a.val 0 0 (a⁻¹.val)ᴴ)ᴴ = splitSkewForm n E
      rw [splitSkewForm_def, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
      simp [← Matrix.conjTranspose_mul]⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) E) 0 0 (1⁻¹ : GL (Fin n) E).valᴴ = 1
    simp [← fromBlocks_one]
  map_mul' a b := by
    apply Subtype.ext; apply Units.ext
    change Matrix.fromBlocks (a * b).val 0 0 ((a * b)⁻¹).valᴴ =
      Matrix.fromBlocks a.val 0 0 (a⁻¹.val)ᴴ * Matrix.fromBlocks b.val 0 0 (b⁻¹.val)ᴴ
    rw [fromBlocks_multiply]
    simp [_root_.mul_inv_rev, Matrix.conjTranspose_mul]

@[simp] theorem siegelLeviHom_coe (a : GL (Fin n) E) :
    (siegelLeviHom n E a).1.val = Matrix.fromBlocks a.val 0 0 (a⁻¹.val)ᴴ := by
  rfl

theorem siegelLeviHom_apply_blocks (a : GL (Fin n) E) :
    (siegelLeviHom n E a).1.val.toBlocks₁₁ = a.val ∧
    (siegelLeviHom n E a).1.val.toBlocks₁₂ = 0 ∧
    (siegelLeviHom n E a).1.val.toBlocks₂₁ = 0 ∧
    (siegelLeviHom n E a).1.val.toBlocks₂₂ = (a⁻¹.val)ᴴ := by
  simp [siegelLeviHom_coe]

/-- The Siegel Levi homomorphism is injective. -/
theorem siegelLeviHom_injective : Function.Injective (siegelLeviHom n E) := by
  intro a₁ a₂ h
  have h1 := congrArg (fun g : unitaryGroupNN n E => g.1.val.toBlocks₁₁) h
  simpa [siegelLeviHom_coe] using Units.ext h1

omit [StarRing E] in
/-- Upper-triangular unipotent unit $u(B) = \begin{pmatrix} I_n & B \\ 0 & I_n \end{pmatrix}$ in
$\mathrm{GL}_{2n}(E)$. -/
def upperUnipotentGL (B : Matrix (Fin n) (Fin n) E) : GL (Fin n ⊕ Fin n) E where
  val := Matrix.fromBlocks 1 B 0 1
  inv := Matrix.fromBlocks 1 (-B) 0 1
  val_inv := by rw [fromBlocks_multiply, ← fromBlocks_one]; simp
  inv_val := by rw [fromBlocks_multiply, ← fromBlocks_one]; simp

omit [StarRing E] in
@[simp] theorem upperUnipotentGL_coe (B : Matrix (Fin n) (Fin n) E) :
    (upperUnipotentGL n E B).val = Matrix.fromBlocks 1 B 0 1 := by
  rfl

/-- An upper-triangular unipotent matrix $u(B)$ lies in $\mathrm{U}(n, n)(E)$ if and only if
$B$ is Hermitian. -/
theorem siegelUnipotent_mem_iff_isHermitian (B : Matrix (Fin n) (Fin n) E) :
    upperUnipotentGL n E B ∈ unitaryGroupNN n E ↔ B.IsHermitian := by
  rw [unitaryGroupNN_blocks_iff]
  simp [Matrix.IsHermitian, eq_comm]

variable {n E}

/-- The Siegel unipotent element $u(b) = \begin{pmatrix} I_n & b \\ 0 & I_n \end{pmatrix}
\in \mathrm{U}(n, n)(E)$ for Hermitian $b$. -/
def siegelUnipotent (b : HermitianMat n E) : unitaryGroupNN n E :=
  ⟨upperUnipotentGL n E b.1,
    (siegelUnipotent_mem_iff_isHermitian n E b.1).mpr (mem_hermitianMat_iff.mp b.2)⟩

@[simp] theorem siegelUnipotent_coe (b : HermitianMat n E) :
    (siegelUnipotent b).1.val = Matrix.fromBlocks 1 b.1 0 1 := by
  rfl

@[simp] theorem siegelUnipotent_zero :
    siegelUnipotent (0 : HermitianMat n E) = 1 := by
  apply Subtype.ext; apply Units.ext
  change Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) E) 0 0 1 = 1
  exact fromBlocks_one

theorem siegelUnipotent_add (b₁ b₂ : HermitianMat n E) :
    siegelUnipotent (b₁ + b₂) = siegelUnipotent b₁ * siegelUnipotent b₂ := by
  apply Subtype.ext; apply Units.ext
  change Matrix.fromBlocks 1 (b₁.1 + b₂.1) 0 1 =
    Matrix.fromBlocks 1 b₁.1 0 1 * Matrix.fromBlocks 1 b₂.1 0 1
  rw [fromBlocks_multiply]; simp [add_comm]

theorem siegelUnipotent_neg (b : HermitianMat n E) :
    siegelUnipotent (-b) = (siegelUnipotent b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← siegelUnipotent_add, neg_add_cancel, siegelUnipotent_zero]

/-- The Siegel unipotent embedding is injective. -/
theorem siegelUnipotent_injective : Function.Injective (siegelUnipotent (n := n) (E := E)) := by
  intro b₁ b₂ h
  have h1 := congrArg (fun g : unitaryGroupNN n E => g.1.val.toBlocks₁₂) h
  exact Subtype.ext (by simpa [siegelUnipotent_coe] using h1)

variable (n E)

/-- The Siegel unipotent radical as a group homomorphism from
`Multiplicative (HermitianMat n E)`. -/
def siegelUnipotentHom : Multiplicative (HermitianMat n E) →* unitaryGroupNN n E where
  toFun x := siegelUnipotent (Multiplicative.toAdd x)
  map_one' := siegelUnipotent_zero
  map_mul' x y := siegelUnipotent_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)

@[simp] theorem siegelUnipotentHom_apply (b : HermitianMat n E) :
    siegelUnipotentHom n E (Multiplicative.ofAdd b) = siegelUnipotent b := by
  rfl

variable {n E}

/-- Levi conjugation on the Siegel unipotent radical:
$m(a)\,u(b)\,m(a)^{-1} = u(a b a^{\mathrm{H}})$. -/
theorem siegelLeviHom_conj_siegelUnipotent (a : GL (Fin n) E) (b : HermitianMat n E) :
    siegelLeviHom n E a * siegelUnipotent b * (siegelLeviHom n E a)⁻¹ =
      siegelUnipotent (hermCongruence a.val b) := by
  apply Subtype.ext; apply Units.ext
  have hinv : ((siegelLeviHom n E a)⁻¹).1.val = Matrix.fromBlocks a⁻¹.val 0 0 a.valᴴ := by
    rw [← map_inv, siegelLeviHom_coe]; simp
  change (siegelLeviHom n E a).1.val * (siegelUnipotent b).1.val *
      ((siegelLeviHom n E a)⁻¹).1.val = Matrix.fromBlocks 1 (a.val * b.1 * a.valᴴ) 0 1
  rw [siegelLeviHom_coe, siegelUnipotent_coe, hinv, fromBlocks_multiply, fromBlocks_multiply]
  simp [← Matrix.conjTranspose_mul, Matrix.mul_assoc]

variable (n E)

/-- The Siegel parabolic subgroup $P_S \le \mathrm{U}(n, n)(E)$ of block upper-triangular
elements. -/
def siegelParabolic : Subgroup (unitaryGroupNN n E) where
  carrier := { g | g.1.val.toBlocks₂₁ = 0 }
  one_mem' := by
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E).toBlocks₂₁ = 0
    rw [← fromBlocks_one]
    simp only [toBlocks_fromBlocks₂₁]
  mul_mem' {g₁ g₂} h₁ h₂ := by
    have hg₁ : g₁.1.val = Matrix.fromBlocks g₁.1.val.toBlocks₁₁
        g₁.1.val.toBlocks₁₂ 0 g₁.1.val.toBlocks₂₂ := by
      rw [← h₁]; exact (fromBlocks_toBlocks _).symm
    have hg₂ : g₂.1.val = Matrix.fromBlocks g₂.1.val.toBlocks₁₁
        g₂.1.val.toBlocks₁₂ 0 g₂.1.val.toBlocks₂₂ := by
      rw [← h₂]; exact (fromBlocks_toBlocks _).symm
    change (g₁.1.val * g₂.1.val).toBlocks₂₁ = 0
    rw [hg₁, hg₂, fromBlocks_multiply]; simp
  inv_mem' {g} hg := by
    have hg' : g.1.val.toBlocks₂₁ = 0 := hg
    change (g⁻¹).1.val.toBlocks₂₁ = 0
    rw [unitaryGroupNN_inv_blocks g]; simp [hg']

variable {n E}

@[simp, grind =] theorem mem_siegelParabolic_iff {g : unitaryGroupNN n E} :
    g ∈ siegelParabolic n E ↔ g.1.val.toBlocks₂₁ = 0 := by
  rfl

theorem siegelLeviHom_mem_siegelParabolic (a : GL (Fin n) E) :
    siegelLeviHom n E a ∈ siegelParabolic n E := by
  simp [mem_siegelParabolic_iff, siegelLeviHom_coe]

theorem siegelUnipotent_mem_siegelParabolic (b : HermitianMat n E) :
    siegelUnipotent b ∈ siegelParabolic n E := by
  simp [mem_siegelParabolic_iff, siegelUnipotent_coe]

/-- Exact Levi decomposition of the Siegel parabolic subgroup: every $p \in P_S$ decomposes
uniquely as $p = u(b)\, m(a)$ with $b \in \mathrm{Herm}_n(E)$ and $a \in \mathrm{GL}_n(E)$. -/
theorem existsUnique_siegelParabolic_decomp (p : siegelParabolic n E) :
    ∃! ba : HermitianMat n E × GL (Fin n) E,
      (p : unitaryGroupNN n E) = siegelUnipotent ba.1 * siegelLeviHom n E ba.2 := by
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := p.1.1.val
  set A := M.toBlocks₁₁; set B := M.toBlocks₁₂; set D := M.toBlocks₂₂
  have hC : M.toBlocks₂₁ = 0 := mem_siegelParabolic_iff.mp p.2
  have hblk := unitaryGroupNN_blocks_iff.mp p.1.2
  have hblk' := unitaryGroupNN_conjTranspose_blocks p.1
  have hAB : A * Bᴴ = B * Aᴴ := hblk.1
  have hAD_raw : A * Dᴴ - B * M.toBlocks₂₁ᴴ = 1 := hblk.2.1
  have hAD'raw : Aᴴ * D - M.toBlocks₂₁ᴴ * B = 1 := hblk'.2.1
  have hAD : A * Dᴴ = 1 := by simpa [hC] using hAD_raw
  have hAHD : Aᴴ * D = 1 := by simpa [hC] using hAD'raw
  have hDA : Dᴴ * A = 1 := by
    have h2 := congrArg Matrix.conjTranspose hAHD
    simpa [Matrix.conjTranspose_mul] using h2
  let a : GL (Fin n) E := ⟨A, Dᴴ, hAD, hDA⟩
  have ha_inv_H : (a⁻¹.val)ᴴ = D := by
    change (Dᴴ)ᴴ = D; exact conjTranspose_conjTranspose D
  have hbH : (B * Aᴴ).IsHermitian := by
    change (B * Aᴴ)ᴴ = B * Aᴴ
    rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, hAB]
  let b : HermitianMat n E := ⟨B * Aᴴ, mem_hermitianMat_iff.mpr hbH⟩
  refine ⟨(b, a), ?_, ?_⟩
  · apply Subtype.ext; apply Units.ext
    change M = Matrix.fromBlocks 1 b.1 0 1 * Matrix.fromBlocks a.val 0 0 (a⁻¹.val)ᴴ
    rw [fromBlocks_multiply, ha_inv_H]
    have hM : M = Matrix.fromBlocks A B 0 D := by rw [← hC]; exact (fromBlocks_toBlocks M).symm
    rw [hM]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj, and_true]
    refine ⟨rfl, ?_⟩
    change B = (B * Aᴴ) * D
    rw [Matrix.mul_assoc, hAHD, Matrix.mul_one]
  · rintro ⟨b', a'⟩ hEq
    have hmat : M = Matrix.fromBlocks a'.val (b'.1 * (a'⁻¹.val)ᴴ) 0 (a'⁻¹.val)ᴴ := by
      have h1 := congrArg (fun g : unitaryGroupNN n E => g.1.val) hEq
      simpa [siegelUnipotent_coe, siegelLeviHom_coe, fromBlocks_multiply] using h1
    have ha' : a' = a := by
      apply Units.ext
      have h11 := congrArg Matrix.toBlocks₁₁ hmat
      simpa [A, a] using h11.symm
    subst ha'
    have hb' : b' = b := by
      apply Subtype.ext
      have h12 := congrArg Matrix.toBlocks₁₂ hmat
      simp only [toBlocks_fromBlocks₁₂] at h12
      have hmul := congrArg (· * a.valᴴ) h12
      rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Units.mul_inv,
        conjTranspose_one, Matrix.mul_one] at hmul
      exact hmul.symm
    exact Prod.ext hb' rfl

variable (n E)

/-- The Siegel unipotent radical $N_S \le P_S$. -/
def siegelUnipotentSubgroup : Subgroup (siegelParabolic n E) where
  carrier := { p | ∃ b : HermitianMat n E, (p : unitaryGroupNN n E) = siegelUnipotent b }
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro p₁ p₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
    exact ⟨b₁ + b₂, by simp [h₁, h₂, siegelUnipotent_add]⟩
  inv_mem' := by
    rintro p ⟨b, h⟩
    exact ⟨-b, by simp [h, siegelUnipotent_neg]⟩

@[grind =] theorem mem_siegelUnipotentSubgroup_iff {p : siegelParabolic n E} :
    p ∈ siegelUnipotentSubgroup n E ↔
      ∃ b : HermitianMat n E, (p : unitaryGroupNN n E) = siegelUnipotent b := by
  rfl

/-- The Siegel unipotent radical $N_S$ is a normal subgroup of the Siegel parabolic $P_S$. -/
theorem siegelUnipotentSubgroup_normal : (siegelUnipotentSubgroup n E).Normal := by
  constructor
  rintro u hu p
  rcases (mem_siegelUnipotentSubgroup_iff n E).mp hu with ⟨b, hu⟩
  rcases (existsUnique_siegelParabolic_decomp p).exists with ⟨⟨b₀, a⟩, hp⟩
  rw [mem_siegelUnipotentSubgroup_iff]
  refine ⟨hermCongruence a.val b, ?_⟩
  change (p : unitaryGroupNN n E) * (u : unitaryGroupNN n E) * (p : unitaryGroupNN n E)⁻¹ = _
  rw [hp, hu, _root_.mul_inv_rev]
  calc siegelUnipotent b₀ * siegelLeviHom n E a * siegelUnipotent b *
        ((siegelLeviHom n E a)⁻¹ * (siegelUnipotent b₀)⁻¹)
      = siegelUnipotent b₀ * (siegelLeviHom n E a * siegelUnipotent b *
          (siegelLeviHom n E a)⁻¹) * (siegelUnipotent b₀)⁻¹ := by group
    _ = siegelUnipotent b₀ * siegelUnipotent (hermCongruence a.val b) *
          siegelUnipotent (-b₀) := by
          rw [siegelLeviHom_conj_siegelUnipotent, siegelUnipotent_neg]
    _ = siegelUnipotent (b₀ + hermCongruence a.val b + (-b₀)) := by
          rw [← siegelUnipotent_add, ← siegelUnipotent_add]
    _ = siegelUnipotent (hermCongruence a.val b) := by
          congr 1; abel

end SiegelParabolic

/-! ### Section 2: Bruhat Weyl Representatives `w_r` and Rank Stratification -/

section BruhatWeyl

variable (n r : ℕ) (E : Type*) [CommRing E]

/-- The diagonal rank-$r$ projection matrix $e_r = \mathrm{diag}(1, \dots, 1, 0, \dots, 0)$
on $E^n$. -/
def diagProj : Matrix (Fin n) (Fin n) E :=
  Matrix.diagonal (fun i : Fin n => if i.val < r then (1 : E) else 0)

theorem diagProj_def :
    diagProj n r E = Matrix.diagonal (fun i : Fin n => if i.val < r then (1 : E) else 0) := by
  rfl

@[simp] theorem diagProj_zero : diagProj n 0 E = 0 := by
  ext i j; simp [diagProj_def, Matrix.diagonal]

@[simp] theorem diagProj_self : diagProj n n E = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [diagProj_def]
  · simp [diagProj_def, hij]

@[simp] theorem diagProj_conjTranspose [StarRing E] : (diagProj n r E)ᴴ = diagProj n r E := by
  ext i j
  rw [conjTranspose_apply, diagProj_def, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij; split_ifs <;> simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

@[simp] theorem diagProj_mul_self : diagProj n r E * diagProj n r E = diagProj n r E := by
  rw [diagProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

@[simp] theorem diagProj_mul_one_sub : diagProj n r E * (1 - diagProj n r E) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, diagProj_mul_self, sub_self]

@[simp] theorem one_sub_mul_diagProj : (1 - diagProj n r E) * diagProj n r E = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, diagProj_mul_self, sub_self]

@[simp] theorem one_sub_diagProj_mul_self :
    (1 - diagProj n r E) * (1 - diagProj n r E) = 1 - diagProj n r E := by
  rw [Matrix.sub_mul, Matrix.one_mul, diagProj_mul_one_sub, sub_zero]

/-- The Bruhat Weyl representative
$w_r = \begin{pmatrix} I - e_r & -e_r \\ e_r & I - e_r \end{pmatrix}$ in $\mathrm{U}(n, n)(E)$. -/
def bruhatWeyl [StarRing E] : unitaryGroupNN n E :=
  let e := diagProj n r E
  ⟨{ val := Matrix.fromBlocks (1 - e) (-e) e (1 - e)
     inv := Matrix.fromBlocks (1 - e) e (-e) (1 - e)
     val_inv := by
       rw [fromBlocks_multiply, ← fromBlocks_one]
       have h1 : (1 - e) * (1 - e) + (-e) * (-e) = 1 := by
         rw [one_sub_diagProj_mul_self, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
           diagProj_mul_self, sub_add_cancel]
       have h2 : (1 - e) * e + (-e) * (1 - e) = 0 := by
         rw [one_sub_mul_diagProj, Matrix.neg_mul, diagProj_mul_one_sub, neg_zero, add_zero]
       have h3 : e * (1 - e) + (1 - e) * (-e) = 0 := by
         rw [diagProj_mul_one_sub, Matrix.mul_neg, one_sub_mul_diagProj, neg_zero, add_zero]
       have h4 : e * e + (1 - e) * (1 - e) = 1 := by
         rw [diagProj_mul_self, one_sub_diagProj_mul_self, add_sub_cancel]
       rw [h1, h2, h3, h4]
     inv_val := by
       rw [fromBlocks_multiply, ← fromBlocks_one]
       have h1 : (1 - e) * (1 - e) + e * e = 1 := by
         rw [one_sub_diagProj_mul_self, diagProj_mul_self, sub_add_cancel]
       have h2 : (1 - e) * (-e) + e * (1 - e) = 0 := by
         rw [Matrix.mul_neg, one_sub_mul_diagProj, diagProj_mul_one_sub, neg_zero, add_zero]
       have h3 : (-e) * (1 - e) + (1 - e) * e = 0 := by
         rw [Matrix.neg_mul, diagProj_mul_one_sub, one_sub_mul_diagProj, neg_zero, add_zero]
       have h4 : (-e) * (-e) + (1 - e) * (1 - e) = 1 := by
         rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, diagProj_mul_self,
           one_sub_diagProj_mul_self, add_sub_cancel]
       rw [h1, h2, h3, h4] },
   by
     rw [mem_unitaryGroupNN_iff]
     change Matrix.fromBlocks (1 - e) (-e) e (1 - e) * splitSkewForm n E *
       (Matrix.fromBlocks (1 - e) (-e) e (1 - e))ᴴ = splitSkewForm n E
     rw [splitSkewForm_def, fromBlocks_conjTranspose, conjTranspose_sub, conjTranspose_one,
       conjTranspose_neg, diagProj_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
     simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
       zero_add, add_zero, neg_neg, fromBlocks_inj]
     refine ⟨?_, ?_, ?_, ?_⟩
     · rw [diagProj_mul_one_sub, one_sub_mul_diagProj, neg_zero, add_zero]
     · rw [diagProj_mul_self, one_sub_diagProj_mul_self, add_sub_cancel]
     · rw [one_sub_diagProj_mul_self, diagProj_mul_self]; abel
     · rw [one_sub_mul_diagProj, diagProj_mul_one_sub, neg_zero, add_zero]⟩

@[simp] theorem bruhatWeyl_coe [StarRing E] :
    (bruhatWeyl n r E).1.val =
      Matrix.fromBlocks (1 - diagProj n r E) (-diagProj n r E)
        (diagProj n r E) (1 - diagProj n r E) := by
  rfl

theorem bruhatWeyl_toBlocks₂₁ [StarRing E] :
    (bruhatWeyl n r E).1.val.toBlocks₂₁ = diagProj n r E := by
  simp [bruhatWeyl_coe]

@[simp] theorem bruhatWeyl_zero [StarRing E] : bruhatWeyl n 0 E = 1 := by
  apply Subtype.ext; apply Units.ext
  change Matrix.fromBlocks (1 - diagProj n 0 E) (-diagProj n 0 E)
    (diagProj n 0 E) (1 - diagProj n 0 E) = 1
  simp [← fromBlocks_one]

/-- The long Weyl element $w_n$ satisfies $w_n = -J_n$. -/
theorem bruhatWeyl_self_coe [StarRing E] :
    (bruhatWeyl n n E).1.val = -splitSkewForm n E := by
  rw [bruhatWeyl_coe, diagProj_self, splitSkewForm_def, fromBlocks_neg]
  simp

/-- Intertwining identity
$w_n u(b) m(a) = m((a^{-1})^{\mathrm{H}}) w_n u(a^{-1} b (a^{-1})^{\mathrm{H}})$
for the long Weyl element $w_n$. -/
theorem bruhatWeyl_mul_unipotent_mul_levi [StarRing E] (a : GL (Fin n) E)
    (b : HermitianMat n E) :
    bruhatWeyl n n E * siegelUnipotent b * siegelLeviHom n E a =
      siegelLeviHom n E (glConjTransposeInv n E a) * bruhatWeyl n n E *
        siegelUnipotent (hermCongruence a⁻¹.val b) := by
  apply Subtype.ext; apply Units.ext
  change (bruhatWeyl n n E).1.val * (siegelUnipotent b).1.val *
      (siegelLeviHom n E a).1.val =
    (siegelLeviHom n E (glConjTransposeInv n E a)).1.val *
      (bruhatWeyl n n E).1.val * (siegelUnipotent (hermCongruence a⁻¹.val b)).1.val
  rw [bruhatWeyl_self_coe, splitSkewForm_def, fromBlocks_neg, siegelUnipotent_coe,
    siegelLeviHom_coe, siegelLeviHom_coe, siegelUnipotent_coe, glConjTransposeInv_coe,
    glConjTransposeInv_inv_coe, hermCongruence_coe, conjTranspose_conjTranspose]
  simp only [neg_zero, neg_neg, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- The Bruhat double coset $P_S w_r P_S \subseteq \mathrm{U}(n, n)(E)$. -/
def bruhatDoubleCoset [StarRing E] : Set (unitaryGroupNN n E) :=
  { g | ∃ p₁ ∈ siegelParabolic n E, ∃ p₂ ∈ siegelParabolic n E,
      g = p₁ * bruhatWeyl n r E * p₂ }

@[grind =] theorem mem_bruhatDoubleCoset_iff [StarRing E] {g : unitaryGroupNN n E} :
    g ∈ bruhatDoubleCoset n r E ↔
      ∃ p₁ ∈ siegelParabolic n E, ∃ p₂ ∈ siegelParabolic n E,
        g = p₁ * bruhatWeyl n r E * p₂ := by
  rfl

variable {n E}

/-- Open Bruhat cell factorization: every $g \in \mathrm{U}(n, n)(E)$ with invertible lower-left
block $C$ factors uniquely as $g = u(b_1)\, m(a)\, w_n\, u(b_2)$. -/
theorem existsUnique_openBruhatCell_decomp [StarRing E]
    (g : unitaryGroupNN n E) (hC : IsUnit g.1.val.toBlocks₂₁.det) :
    ∃! t : HermitianMat n E × GL (Fin n) E × HermitianMat n E,
      g = siegelUnipotent t.1 * siegelLeviHom n E t.2.1 *
        bruhatWeyl n n E * siegelUnipotent t.2.2 := by
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := g.1.val
  set A := M.toBlocks₁₁; set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁; set D := M.toBlocks₂₂
  have hM : M = Matrix.fromBlocks A B C D := (fromBlocks_toBlocks M).symm
  let c : GL (Fin n) E := Matrix.nonsingInvUnit C hC
  have hc_val : c.val = C := rfl
  let a : GL (Fin n) E := glConjTransposeInv n E c
  have ha_inv_H : (a⁻¹.val)ᴴ = C := by
    change (c.valᴴ)ᴴ = C; exact conjTranspose_conjTranspose C
  have hblk := unitaryGroupNN_blocks_iff.mp g.2
  have hblk' := unitaryGroupNN_conjTranspose_blocks g
  have hAC : Aᴴ * C = Cᴴ * A := hblk'.1
  have hCD : C * Dᴴ = D * Cᴴ := hblk.2.2
  have hADBC : Aᴴ * D - Cᴴ * B = 1 := hblk'.2.1
  have hb₁H : (A * c⁻¹.val).IsHermitian := by
    change (A * c⁻¹.val)ᴴ = A * c⁻¹.val
    rw [Matrix.conjTranspose_mul]
    calc (c⁻¹.val)ᴴ * Aᴴ
        = (c⁻¹.val)ᴴ * Aᴴ * (C * c⁻¹.val) := by
          rw [← hc_val, Units.mul_inv, Matrix.mul_one]
      _ = (c⁻¹.val)ᴴ * (Aᴴ * C) * c⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = (c⁻¹.val)ᴴ * (Cᴴ * A) * c⁻¹.val := by rw [hAC]
      _ = ((c⁻¹.val)ᴴ * c.valᴴ) * A * c⁻¹.val := by simp only [hc_val, Matrix.mul_assoc]
      _ = A * c⁻¹.val := by
          rw [← Matrix.conjTranspose_mul, Units.mul_inv, conjTranspose_one, Matrix.one_mul]
  have hb₂H : (c⁻¹.val * D).IsHermitian := by
    change (c⁻¹.val * D)ᴴ = c⁻¹.val * D
    rw [Matrix.conjTranspose_mul]
    calc Dᴴ * (c⁻¹.val)ᴴ
        = (c⁻¹.val * C) * Dᴴ * (c⁻¹.val)ᴴ := by
          rw [← hc_val, Units.inv_mul, Matrix.one_mul]
      _ = c⁻¹.val * (C * Dᴴ) * (c⁻¹.val)ᴴ := by simp only [Matrix.mul_assoc]
      _ = c⁻¹.val * (D * Cᴴ) * (c⁻¹.val)ᴴ := by rw [hCD]
      _ = c⁻¹.val * D * (c.valᴴ * (c⁻¹.val)ᴴ) := by simp only [hc_val, Matrix.mul_assoc]
      _ = c⁻¹.val * D := by
          rw [← Matrix.conjTranspose_mul, Units.inv_mul, conjTranspose_one, Matrix.mul_one]
  let b₁ : HermitianMat n E := ⟨A * c⁻¹.val, mem_hermitianMat_iff.mpr hb₁H⟩
  let b₂ : HermitianMat n E := ⟨c⁻¹.val * D, mem_hermitianMat_iff.mpr hb₂H⟩
  have hB : A * c⁻¹.val * D - (c⁻¹.val)ᴴ = B := by
    have hmul : Cᴴ * (A * c⁻¹.val * D - (c⁻¹.val)ᴴ) = Cᴴ * B := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hAC,
        Matrix.mul_assoc Aᴴ C c⁻¹.val, ← hc_val, Units.mul_inv, Matrix.mul_one]
      have hcH : c.valᴴ * (c⁻¹.val)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, Units.inv_mul, conjTranspose_one]
      rw [hcH]
      exact sub_eq_of_eq_add' (eq_add_of_sub_eq hADBC)
    have hleft := congrArg ((c⁻¹.val)ᴴ * ·) hmul
    have hcH' : (c⁻¹.val)ᴴ * Cᴴ = 1 := by
      rw [← hc_val, ← Matrix.conjTranspose_mul, Units.mul_inv, conjTranspose_one]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcH', Matrix.one_mul, Matrix.one_mul] at hleft
    exact hleft
  refine ⟨(b₁, a, b₂), ?_, ?_⟩
  · apply Subtype.ext; apply Units.ext
    change M = (siegelUnipotent b₁).1.val * (siegelLeviHom n E a).1.val *
      (bruhatWeyl n n E).1.val * (siegelUnipotent b₂).1.val
    rw [siegelUnipotent_coe, siegelLeviHom_coe, bruhatWeyl_self_coe, splitSkewForm_def,
      fromBlocks_neg, siegelUnipotent_coe, ha_inv_H]
    simp only [neg_zero, neg_neg, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, add_zero, zero_add]
    rw [hM, fromBlocks_inj]
    refine ⟨?_, ?_, rfl, ?_⟩
    · change A = A * c⁻¹.val * C
      rw [Matrix.mul_assoc, ← hc_val, Units.inv_mul, Matrix.mul_one]
    · change B = A * c⁻¹.val * C * (c⁻¹.val * D) + -(a.val)
      have h1 : A * c⁻¹.val * C * (c⁻¹.val * D) = A * c⁻¹.val * D := by
        rw [Matrix.mul_assoc A c⁻¹.val C, ← hc_val, Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [h1, ← sub_eq_add_neg]
      exact hB.symm
    · change D = C * (c⁻¹.val * D)
      rw [← Matrix.mul_assoc, ← hc_val, Units.mul_inv, Matrix.one_mul]
  · rintro ⟨b₁', a', b₂'⟩ hEq
    have hmat : M = Matrix.fromBlocks (b₁'.1 * (a'⁻¹.val)ᴴ)
        (b₁'.1 * ((a'⁻¹.val)ᴴ * b₂'.1) + -(a'.val))
        (a'⁻¹.val)ᴴ ((a'⁻¹.val)ᴴ * b₂'.1) := by
      have h1 := congrArg (fun x : unitaryGroupNN n E => x.1.val) hEq
      simpa [siegelUnipotent_coe, siegelLeviHom_coe, bruhatWeyl_self_coe, splitSkewForm_def,
        fromBlocks_neg, fromBlocks_multiply, Matrix.mul_assoc] using h1
    have ha'_inv : (a'⁻¹.val)ᴴ = C := (congrArg Matrix.toBlocks₂₁ hmat).symm
    have ha' : a' = a := by
      have h1 : a'⁻¹.val = Cᴴ := by
        have h2 := congrArg Matrix.conjTranspose ha'_inv
        simpa using h2
      have h2 : a'⁻¹ = a⁻¹ := Units.ext (by rw [h1, glConjTransposeInv_inv_coe, hc_val])
      exact inv_injective h2
    subst ha'
    have hb₁' : b₁' = b₁ := by
      apply Subtype.ext
      have h11 : A = b₁'.1 * C := by
        have h := congrArg Matrix.toBlocks₁₁ hmat
        rw [toBlocks_fromBlocks₁₁, ha_inv_H] at h
        exact h
      have hmul := congrArg (· * c⁻¹.val) h11
      rw [Matrix.mul_assoc, ← hc_val, Units.mul_inv, Matrix.mul_one] at hmul
      exact hmul.symm
    have hb₂' : b₂' = b₂ := by
      apply Subtype.ext
      have h22 : D = C * b₂'.1 := by
        have h := congrArg Matrix.toBlocks₂₂ hmat
        rw [toBlocks_fromBlocks₂₂, ha_inv_H] at h
        exact h
      have hmul := congrArg (c⁻¹.val * ·) h22
      rw [← Matrix.mul_assoc, ← hc_val, Units.inv_mul, Matrix.one_mul] at hmul
      exact hmul.symm
    exact Prod.ext hb₁' (Prod.ext rfl hb₂')

end BruhatWeyl

section BruhatRank

variable {n : ℕ} {E : Type*} [Field E] [StarRing E]

/-- The Bruhat rank invariant $\mathrm{rk}(g) = \mathrm{rank}(C)$ of $g \in \mathrm{U}(n, n)(E)$. -/
noncomputable def bruhatRank (g : unitaryGroupNN n E) : ℕ :=
  g.1.val.toBlocks₂₁.rank

theorem bruhatRank_def (g : unitaryGroupNN n E) :
    bruhatRank g = g.1.val.toBlocks₂₁.rank := by
  rfl

/-- The Bruhat rank of any element of $\mathrm{U}(n, n)(E)$ is at most $n$. -/
theorem bruhatRank_le (g : unitaryGroupNN n E) : bruhatRank g ≤ n := by
  simpa [bruhatRank_def] using Matrix.rank_le_height g.1.val.toBlocks₂₁

/-- Left multiplication by the Siegel parabolic preserves the Bruhat rank. -/
theorem bruhatRank_mul_siegelParabolic_left {p : unitaryGroupNN n E}
    (hp : p ∈ siegelParabolic n E) (g : unitaryGroupNN n E) :
    bruhatRank (p * g) = bruhatRank g := by
  rcases (existsUnique_siegelParabolic_decomp ⟨p, hp⟩).exists with ⟨⟨b, a⟩, hba⟩
  have h21 : (p * g).1.val.toBlocks₂₁ = (a⁻¹.val)ᴴ * g.1.val.toBlocks₂₁ := by
    have hpmat : p.1.val = Matrix.fromBlocks a.val (b.1 * (a⁻¹.val)ᴴ) 0 (a⁻¹.val)ᴴ := by
      have h1 := congrArg (fun x : unitaryGroupNN n E => x.1.val) hba
      simpa [siegelUnipotent_coe, siegelLeviHom_coe, fromBlocks_multiply] using h1
    have hgmat : g.1.val = Matrix.fromBlocks g.1.val.toBlocks₁₁
        g.1.val.toBlocks₁₂ g.1.val.toBlocks₂₁ g.1.val.toBlocks₂₂ := (fromBlocks_toBlocks _).symm
    change (p.1.val * g.1.val).toBlocks₂₁ = _
    rw [hpmat, hgmat, fromBlocks_multiply]; simp
  rw [bruhatRank_def, h21]
  have hdet : IsUnit ((a⁻¹.val)ᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ⟨glConjTransposeInv n E a, rfl⟩
  exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet

/-- Right multiplication by the Siegel parabolic preserves the Bruhat rank. -/
theorem bruhatRank_mul_siegelParabolic_right (g : unitaryGroupNN n E) {p : unitaryGroupNN n E}
    (hp : p ∈ siegelParabolic n E) :
    bruhatRank (g * p) = bruhatRank g := by
  rcases (existsUnique_siegelParabolic_decomp ⟨p, hp⟩).exists with ⟨⟨b, a⟩, hba⟩
  have h21 : (g * p).1.val.toBlocks₂₁ = g.1.val.toBlocks₂₁ * a.val := by
    have hpmat : p.1.val = Matrix.fromBlocks a.val (b.1 * (a⁻¹.val)ᴴ) 0 (a⁻¹.val)ᴴ := by
      have h1 := congrArg (fun x : unitaryGroupNN n E => x.1.val) hba
      simpa [siegelUnipotent_coe, siegelLeviHom_coe, fromBlocks_multiply] using h1
    have hgmat : g.1.val = Matrix.fromBlocks g.1.val.toBlocks₁₁
        g.1.val.toBlocks₁₂ g.1.val.toBlocks₂₁ g.1.val.toBlocks₂₂ := (fromBlocks_toBlocks _).symm
    change (g.1.val * p.1.val).toBlocks₂₁ = _
    rw [hpmat, hgmat, fromBlocks_multiply]; simp
  rw [bruhatRank_def, h21]
  have hdet : IsUnit a.val.det := (Matrix.isUnit_iff_isUnit_det _).mp ⟨a, rfl⟩
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet

/-- Double-coset invariance of the Bruhat rank under $P_S \times P_S$. -/
theorem bruhatRank_doubleCoset {p₁ p₂ : unitaryGroupNN n E}
    (hp₁ : p₁ ∈ siegelParabolic n E) (hp₂ : p₂ ∈ siegelParabolic n E) (g : unitaryGroupNN n E) :
    bruhatRank (p₁ * g * p₂) = bruhatRank g := by
  rw [bruhatRank_mul_siegelParabolic_right _ hp₂, bruhatRank_mul_siegelParabolic_left hp₁]

omit [StarRing E] in
private lemma rank_diagProj (r : ℕ) (hr : r ≤ n) :
    (diagProj n r E).rank = r := by
  classical
  have hrange : LinearMap.range (diagProj n r E).mulVecLin =
      Submodule.span E
        (Set.range (fun i : { i : Fin n // i.val < r } =>
          (Pi.single i.1 (1 : E) : Fin n → E))) := by
    ext v
    simp only [LinearMap.mem_range, diagProj_def]
    constructor
    · rintro ⟨x, rfl⟩
      have hvec :
          (Matrix.diagonal (fun i : Fin n => if i.val < r then (1 : E) else 0)).mulVecLin x =
          ∑ i : { i : Fin n // i.val < r }, x i.1 • (Pi.single i.1 (1 : E) : Fin n → E) := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Finset.sum_apply,
          Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hj : j.val < r
        · rw [ite_eq_left_iff.mpr (fun h => absurd hj h), one_mul, Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro b _ hbj
            have : j ≠ b.1 := fun h => hbj (Subtype.ext h.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hj), zero_mul, Finset.sum_eq_zero]
          intro b _
          have : j ≠ b.1 := fun h => hj (h ▸ b.2)
          simp [this]
      rw [hvec]
      exact Submodule.sum_mem _
        (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · intro hv
      refine ⟨v, ?_⟩
      have hzero : ∀ j : Fin n, ¬ j.val < r → v j = 0 := by
        intro j hj
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, rfl⟩
          have : j ≠ i.1 := fun h => hj (h ▸ i.2)
          simp [this]
        · simp
        · intro x y _ _ hx hy; simp [hx, hy]
        · intro c x _ hx; simp [hx]
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
      by_cases hj : j.val < r
      · simp [hj]
      · simp [hj, hzero j hj]
  rw [Matrix.rank, hrange]
  have hli :
      LinearIndependent E (fun i : { i : Fin n // i.val < r } =>
        (Pi.single i.1 (1 : E) : Fin n → E)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg i.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro b _ hbi
      have : i.1 ≠ b.1 := fun h => hbi (Subtype.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [finrank_span_eq_card hli]
  have hcard : Fintype.card { i : Fin n // i.val < r } = r := by
    let e : { i : Fin n // i.val < r } ≃ Fin r :=
      { toFun := fun i => ⟨i.1.val, i.2⟩
        invFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt hr⟩, k.isLt⟩
        left_inv := fun i => by ext; rfl
        right_inv := fun k => by ext; rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  exact hcard

/-- The Bruhat Weyl representative $w_r$ has Bruhat rank $r$ for $0 \le r \le n$. -/
@[simp] theorem bruhatRank_bruhatWeyl {r : ℕ} (hr : r ≤ n) :
    bruhatRank (bruhatWeyl n r E) = r := by
  rw [bruhatRank_def, bruhatWeyl_toBlocks₂₁]
  exact rank_diagProj r hr

/-- Every element of the Bruhat double coset $P_S w_r P_S$ has Bruhat rank $r$. -/
theorem bruhatRank_eq_of_mem_bruhatDoubleCoset {r : ℕ} (hr : r ≤ n) {g : unitaryGroupNN n E}
    (hg : g ∈ bruhatDoubleCoset n r E) : bruhatRank g = r := by
  rcases hg with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
  rw [bruhatRank_doubleCoset hp₁ hp₂, bruhatRank_bruhatWeyl hr]

/-- The $n + 1$ Bruhat double cosets $P_S w_r P_S$ ($0 \le r \le n$) are pairwise disjoint. -/
theorem bruhatDoubleCoset_disjoint {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n) (hne : r₁ ≠ r₂) :
    Disjoint (bruhatDoubleCoset n r₁ E) (bruhatDoubleCoset n r₂ E) := by
  rw [Set.disjoint_left]
  intro g hg₁ hg₂
  exact hne ((bruhatRank_eq_of_mem_bruhatDoubleCoset hr₁ hg₁).symm.trans
    (bruhatRank_eq_of_mem_bruhatDoubleCoset hr₂ hg₂))

end BruhatRank

/-! ### Section 3: Concrete Non-Vacuity Witnesses in `U(1, 1)(ℂ)` -/

section ConcreteWitnesses

/-- Concrete witness: the $n = 1$ Bruhat Weyl representatives
$w_0, w_1 \in \mathrm{U}(1, 1)(\mathbb{C})$ have distinct Bruhat ranks $0$ and $1$,
and their double cosets are disjoint. -/
private theorem witness_U11_bruhatRank_and_disjoint :
    bruhatWeyl 1 0 ℂ = 1 ∧
    bruhatRank (bruhatWeyl 1 0 ℂ) = 0 ∧
    bruhatRank (bruhatWeyl 1 1 ℂ) = 1 ∧
    Disjoint (bruhatDoubleCoset 1 0 ℂ) (bruhatDoubleCoset 1 1 ℂ) :=
  ⟨bruhatWeyl_zero 1 ℂ,
   bruhatRank_bruhatWeyl (Nat.zero_le 1),
   bruhatRank_bruhatWeyl (le_refl 1),
   bruhatDoubleCoset_disjoint (Nat.zero_le 1) (le_refl 1) Nat.zero_ne_one⟩

/-- Concrete witness: Levi conjugation in $\mathrm{U}(1, 1)(\mathbb{C})$ by $a = 2 I_1$ scales the
Hermitian matrix $b = I_1$ by $4$. -/
private theorem witness_U11_levi_conjugation :
    let a : GL (Fin 1) ℂ :=
      ⟨(2 : ℂ) • 1, ((2 : ℂ)⁻¹) • 1,
        by simp [smul_smul],
        by simp [smul_smul]⟩
    let b : HermitianMat 1 ℂ := ⟨1, mem_hermitianMat_iff.mpr Matrix.isHermitian_one⟩
    siegelLeviHom 1 ℂ a * siegelUnipotent b * (siegelLeviHom 1 ℂ a)⁻¹ =
      siegelUnipotent ⟨(4 : ℂ) • 1, mem_hermitianMat_iff.mpr (by
        change ((4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ = (4 : ℂ) • 1
        simp)⟩ := by
  intro a b
  rw [siegelLeviHom_conj_siegelUnipotent]
  congr 1
  ext i j
  simp only [a, b, hermCongruence_coe, Matrix.mul_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_ofNat, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

end ConcreteWitnesses

end PaperLib.UnitarySiegelEisenstein
