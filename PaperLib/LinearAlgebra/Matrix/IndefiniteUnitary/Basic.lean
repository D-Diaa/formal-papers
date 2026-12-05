module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Split Indefinite Unitary Groups $\mathrm{U}(n, n)$ and $\mathrm{SU}(n, n)$

This module develops the split indefinite unitary group $\mathrm{U}(n, n; R)$ and special
indefinite unitary group $\mathrm{SU}(n, n; R)$ associated with the off-diagonal hyperbolic
Hermitian form $\sigma_n = \mathrm{fromBlocks}\,0\,1\,1\,0$ on `(Fin n ⊕ Fin n) → R`, together with
its maximal compact subgroup $K_n = \mathrm{U}(n, n; R) \cap \mathrm{U}(2n; R)$ and the Cayley
isomorphism $K_n \simeq \mathrm{U}(n) \times \mathrm{U}(n)$ over $\mathbb{C}$.

## Main declarations

- `PaperLib.Matrix.splitHyperbolicForm`, `PaperLib.Matrix.det_splitHyperbolicForm`,
  `PaperLib.Matrix.det_fromBlocks_symm`: split
  hyperbolic Gram matrix $\sigma_n$, determinant $(-1)^n$, and block-symmetric determinant
  factorization `(fromBlocks α β β α).det = (α + β).det * (α - β).det`.
- `PaperLib.Matrix.hyperbolicUnitaryGroup`, `PaperLib.Matrix.HyperbolicUnitaryGroup.detHom`: group
  $\mathrm{U}(n, n; R)$ with inverse $\sigma_n g^{\mathrm{H}} \sigma_n$, block equations, unitary
  determinant homomorphism, and LCH second-countable topological group instances.
- `PaperLib.Matrix.specialHyperbolicUnitaryGroup`: subgroup $\mathrm{SU}(n, n; R) \le
  \mathrm{U}(n, n; R)$ cut out by $\det g = 1$, containing $\sigma_n$ when $n$ is even.
- `PaperLib.Matrix.hyperbolicCompactSubgroup`,
  `PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd`,
  `PaperLib.Matrix.hyperbolicCompactContinuousMulEquivUnitaryProd`: subgroup $K_n =
  \mathrm{U}(n, n; R) \cap \mathrm{U}(2n; R)$, its block-symmetric characterization, Cayley
  topological group isomorphism $K_n(\mathbb{C}) \simeq \mathrm{U}(n) \times \mathrm{U}(n)$, and
  `CompactSpace`.
- `PaperLib.Matrix.splitHyperbolicForm_mem_specialHyperbolicUnitaryGroup_two`,
  `PaperLib.Matrix.diag_i_one_i_one_mem_hyperbolicCompactSubgroup_two`,
  `PaperLib.Matrix.specialHyperbolicUnitaryGroup_two_ne_top`: explicit $n = 2$ witnesses.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. The split hyperbolic Hermitian form and block-symmetric determinants -/

section SplitHyperbolicForm

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The split hyperbolic Gram matrix $\sigma_n = \mathrm{fromBlocks}\,0\,1\,1\,0$ on
`Fin n ⊕ Fin n`. -/
def splitHyperbolicForm : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks 0 1 1 0

/-- Definitional unfolding of `PaperLib.Matrix.splitHyperbolicForm` as
`Matrix.fromBlocks 0 1 1 0`. -/
theorem splitHyperbolicForm_def : splitHyperbolicForm n R = Matrix.fromBlocks 0 1 1 0 := by rfl

variable {n R}

@[simp, grind =] theorem splitHyperbolicForm_apply_inl_inl (i j : Fin n) :
    splitHyperbolicForm n R (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem splitHyperbolicForm_apply_inl_inr (i j : Fin n) :
    splitHyperbolicForm n R (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by
  simp [splitHyperbolicForm_def, Matrix.one_apply]

@[simp, grind =] theorem splitHyperbolicForm_apply_inr_inl (i j : Fin n) :
    splitHyperbolicForm n R (Sum.inr i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [splitHyperbolicForm_def, Matrix.one_apply]

@[simp, grind =] theorem splitHyperbolicForm_apply_inr_inr (i j : Fin n) :
    splitHyperbolicForm n R (Sum.inr i) (Sum.inr j) = 0 := by rfl

@[simp, grind =] theorem toBlocks₁₁_splitHyperbolicForm :
    (splitHyperbolicForm n R).toBlocks₁₁ = 0 := by rfl

@[simp, grind =] theorem toBlocks₁₂_splitHyperbolicForm :
    (splitHyperbolicForm n R).toBlocks₁₂ = 1 := by rfl

@[simp, grind =] theorem toBlocks₂₁_splitHyperbolicForm :
    (splitHyperbolicForm n R).toBlocks₂₁ = 1 := by rfl

@[simp, grind =] theorem toBlocks₂₂_splitHyperbolicForm :
    (splitHyperbolicForm n R).toBlocks₂₂ = 0 := by rfl

/-- The split hyperbolic form is symmetric. -/
@[simp, grind =] theorem splitHyperbolicForm_transpose :
    (splitHyperbolicForm n R)ᵀ = splitHyperbolicForm n R := by
  simp [splitHyperbolicForm_def, fromBlocks_transpose]

/-- Over a star ring, the split hyperbolic form is Hermitian. -/
@[simp, grind =] theorem splitHyperbolicForm_conjTranspose [StarRing R] :
    (splitHyperbolicForm n R)ᴴ = splitHyperbolicForm n R := by
  simp [splitHyperbolicForm_def, fromBlocks_conjTranspose]

/-- The split hyperbolic form is involutive: $\sigma_n^2 = I_{2n}$. -/
@[simp, grind =] theorem splitHyperbolicForm_mul_self :
    splitHyperbolicForm n R * splitHyperbolicForm n R = 1 := by
  rw [splitHyperbolicForm_def, fromBlocks_multiply]; simp [← fromBlocks_one]

/-- Left-multiplication by `splitHyperbolicForm n R` twice cancels. -/
@[simp] theorem splitHyperbolicForm_mul_cancel_left (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    splitHyperbolicForm n R * (splitHyperbolicForm n R * A) = A := by
  rw [← Matrix.mul_assoc, splitHyperbolicForm_mul_self, Matrix.one_mul]

/-- Right-multiplication by `splitHyperbolicForm n R` twice cancels. -/
@[simp] theorem splitHyperbolicForm_mul_cancel_right
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    A * splitHyperbolicForm n R * splitHyperbolicForm n R = A := by
  rw [Matrix.mul_assoc, splitHyperbolicForm_mul_self, Matrix.mul_one]

/-- The split hyperbolic form is a unit in the matrix ring. -/
theorem isUnit_splitHyperbolicForm : IsUnit (splitHyperbolicForm n R) :=
  isUnit_iff_exists.mpr
    ⟨splitHyperbolicForm n R, splitHyperbolicForm_mul_self, splitHyperbolicForm_mul_self⟩

/-- The nonsingular inverse of `splitHyperbolicForm n R` is itself. -/
@[simp] theorem inv_splitHyperbolicForm : (splitHyperbolicForm n R)⁻¹ = splitHyperbolicForm n R :=
  inv_eq_right_inv splitHyperbolicForm_mul_self

/-- Determinant of a block-symmetric $2 \times 2$ block matrix:
$\det (\mathrm{fromBlocks}\,\alpha\,\beta\,\beta\,\alpha) = \det(\alpha + \beta)
\det(\alpha - \beta)$ over any commutative ring. -/
theorem det_fromBlocks_symm {m : Type*} [Fintype m] [DecidableEq m] (α β : Matrix m m R) :
    (fromBlocks α β β α).det = (α + β).det * (α - β).det := by
  let L : Matrix (m ⊕ m) (m ⊕ m) R :=
    fromBlocks (1 : Matrix m m R) (1 : Matrix m m R) 0 (1 : Matrix m m R)
  let U : Matrix (m ⊕ m) (m ⊕ m) R :=
    fromBlocks (1 : Matrix m m R) (-1 : Matrix m m R) 0 (1 : Matrix m m R)
  have hL : L.det = 1 := by simp [L, det_fromBlocks_zero₂₁]
  have hU : U.det = 1 := by simp [U, det_fromBlocks_zero₂₁]
  have hprod : L * fromBlocks α β β α * U = fromBlocks (α + β) 0 β (α - β) := by
    simp only [L, U, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.mul_neg, zero_add, add_zero, fromBlocks_inj]
    exact ⟨trivial, by abel, trivial, by abel⟩
  calc (fromBlocks α β β α).det
      = (L * fromBlocks α β β α * U).det := by rw [det_mul, det_mul, hL, hU, one_mul, mul_one]
    _ = (fromBlocks (α + β) 0 β (α - β)).det := by rw [hprod]
    _ = (α + β).det * (α - β).det := det_fromBlocks_zero₁₂ (α + β) β (α - β)

/-- The determinant of the split hyperbolic form $\sigma_n$ is $(-1)^n$. -/
@[simp, grind =] theorem det_splitHyperbolicForm :
    (splitHyperbolicForm n R).det = (-1 : R) ^ n := by
  rw [splitHyperbolicForm_def, det_fromBlocks_symm, zero_add, zero_sub, det_one, one_mul,
    det_neg, Fintype.card_fin, det_one, mul_one]

end SplitHyperbolicForm

/-! ### 2. The split indefinite unitary group $\mathrm{U}(n, n; R)$ and $\mathrm{SU}(n, n; R)$ -/

section HyperbolicUnitaryGroup

variable (n : ℕ) (R : Type*) [CommRing R] [StarRing R]

/-- The split indefinite unitary group $\mathrm{U}(n, n; R)$ as the submonoid of matrices on
`Fin n ⊕ Fin n` satisfying $g \sigma_n g^{\mathrm{H}} = \sigma_n$. -/
def hyperbolicUnitaryGroup : Submonoid (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) where
  carrier := {g | g * splitHyperbolicForm n R * gᴴ = splitHyperbolicForm n R}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, conjTranspose_mul] at *
    calc g * h * splitHyperbolicForm n R * (hᴴ * gᴴ)
        = g * (h * splitHyperbolicForm n R * hᴴ) * gᴴ := by simp only [Matrix.mul_assoc]
      _ = g * splitHyperbolicForm n R * gᴴ := by rw [hh]
      _ = splitHyperbolicForm n R := hg

/-- Definitional unfolding of the carrier of `Matrix.hyperbolicUnitaryGroup`. -/
theorem hyperbolicUnitaryGroup_def :
    (hyperbolicUnitaryGroup n R : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)) =
      {g | g * splitHyperbolicForm n R * gᴴ = splitHyperbolicForm n R} := by rfl

variable {n R}

@[simp, grind =] theorem mem_hyperbolicUnitaryGroup_iff
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} :
    g ∈ hyperbolicUnitaryGroup n R ↔
      g * splitHyperbolicForm n R * gᴴ = splitHyperbolicForm n R := by rfl

/-- Right-inverse relation for elements of $\mathrm{U}(n, n; R)$:
$g (\sigma_n g^{\mathrm{H}} \sigma_n) = 1$. -/
theorem mul_hyperbolicInv_eq_one {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hg : g ∈ hyperbolicUnitaryGroup n R) :
    g * (splitHyperbolicForm n R * gᴴ * splitHyperbolicForm n R) = 1 := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mem_hyperbolicUnitaryGroup_iff.mp hg,
    splitHyperbolicForm_mul_self]

/-- Left-inverse relation for elements of $\mathrm{U}(n, n; R)$ over a commutative star ring:
$(\sigma_n g^{\mathrm{H}} \sigma_n) g = 1$. -/
theorem hyperbolicInv_mul_eq_one {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hg : g ∈ hyperbolicUnitaryGroup n R) :
    (splitHyperbolicForm n R * gᴴ * splitHyperbolicForm n R) * g = 1 :=
  mul_eq_one_comm.mp (mul_hyperbolicInv_eq_one hg)

/-- Over a commutative star ring, the row and column conventions for $\mathrm{U}(n, n; R)$
coincide: $g \in \mathrm{U}(n, n; R) \iff g^{\mathrm{H}} \sigma_n g = \sigma_n$. -/
theorem mem_hyperbolicUnitaryGroup_iff' {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} :
    g ∈ hyperbolicUnitaryGroup n R ↔
      gᴴ * splitHyperbolicForm n R * g = splitHyperbolicForm n R := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · calc gᴴ * splitHyperbolicForm n R * g
        = splitHyperbolicForm n R *
            ((splitHyperbolicForm n R * gᴴ * splitHyperbolicForm n R) * g) := by
          simp only [← Matrix.mul_assoc, splitHyperbolicForm_mul_self, Matrix.one_mul]
      _ = splitHyperbolicForm n R := by rw [hyperbolicInv_mul_eq_one hg, Matrix.mul_one]
  · have hleft : (splitHyperbolicForm n R * gᴴ * splitHyperbolicForm n R) * g = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, hg,
        splitHyperbolicForm_mul_self]
    calc g * splitHyperbolicForm n R * gᴴ
        = (g * (splitHyperbolicForm n R * gᴴ * splitHyperbolicForm n R)) *
            splitHyperbolicForm n R := by
          simp only [Matrix.mul_assoc, splitHyperbolicForm_mul_self, Matrix.mul_one]
      _ = splitHyperbolicForm n R := by rw [mul_eq_one_comm.mp hleft, Matrix.one_mul]

/-- Membership in $\mathrm{U}(n, n; R)$ is invariant under conjugate transpose. -/
theorem conjTranspose_mem_hyperbolicUnitaryGroup_iff
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} :
    gᴴ ∈ hyperbolicUnitaryGroup n R ↔ g ∈ hyperbolicUnitaryGroup n R := by
  rw [mem_hyperbolicUnitaryGroup_iff, conjTranspose_conjTranspose,
    ← mem_hyperbolicUnitaryGroup_iff']

variable (n R) in
/-- The split hyperbolic form $\sigma_n$ itself lies in $\mathrm{U}(n, n; R)$. -/
theorem splitHyperbolicForm_mem_hyperbolicUnitaryGroup :
    splitHyperbolicForm n R ∈ hyperbolicUnitaryGroup n R := by
  rw [mem_hyperbolicUnitaryGroup_iff, splitHyperbolicForm_conjTranspose,
    splitHyperbolicForm_mul_self,
    Matrix.one_mul]

/-- Block characterization of membership in $\mathrm{U}(n, n; R)$ for
$\mathrm{fromBlocks}\,g_{11}\,g_{12}\,g_{21}\,g_{22}$. -/
theorem mem_hyperbolicUnitaryGroup_iff_blocks {g₁₁ g₁₂ g₂₁ g₂₂ : Matrix (Fin n) (Fin n) R} :
    fromBlocks g₁₁ g₁₂ g₂₁ g₂₂ ∈ hyperbolicUnitaryGroup n R ↔
      g₁₂ * g₂₁ᴴ + g₁₁ * g₂₂ᴴ = 1 ∧
        g₁₁ * g₁₂ᴴ + g₁₂ * g₁₁ᴴ = 0 ∧ g₂₂ * g₂₁ᴴ + g₂₁ * g₂₂ᴴ = 0 := by
  rw [mem_hyperbolicUnitaryGroup_iff, splitHyperbolicForm_def, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, fromBlocks_inj]
  refine ⟨fun ⟨h11, h12, _, h22⟩ ↦ ⟨h12, by rwa [add_comm], h22⟩, fun ⟨h12, h11, h22⟩ ↦ ?_⟩
  refine ⟨by rwa [add_comm], h12, ?_, h22⟩
  simpa only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_one, add_comm] using congrArg conjTranspose h12

/-- Dual column-block characterization of membership in $\mathrm{U}(n, n; R)$ via
$g^{\mathrm{H}} \sigma_n g = \sigma_n$. -/
theorem mem_hyperbolicUnitaryGroup_iff_blocks' {g₁₁ g₁₂ g₂₁ g₂₂ : Matrix (Fin n) (Fin n) R} :
    fromBlocks g₁₁ g₁₂ g₂₁ g₂₂ ∈ hyperbolicUnitaryGroup n R ↔
      g₂₁ᴴ * g₁₂ + g₁₁ᴴ * g₂₂ = 1 ∧
        g₁₁ᴴ * g₂₁ + g₂₁ᴴ * g₁₁ = 0 ∧ g₂₂ᴴ * g₁₂ + g₁₂ᴴ * g₂₂ = 0 := by
  rw [← conjTranspose_mem_hyperbolicUnitaryGroup_iff, fromBlocks_conjTranspose,
    mem_hyperbolicUnitaryGroup_iff_blocks]
  simp [conjTranspose_conjTranspose]

/-- Every matrix in $\mathrm{U}(n, n; R)$ has unitary determinant in $R$. -/
theorem det_mem_unitary_of_mem_hyperbolicUnitaryGroup
    {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} (hg : g ∈ hyperbolicUnitaryGroup n R) :
    g.det ∈ unitary R := by
  have hinv := congrArg det (mul_hyperbolicInv_eq_one hg)
  have hdet : (splitHyperbolicForm n R * gᴴ * splitHyperbolicForm n R).det = star g.det := by
    rw [det_mul, det_mul, det_conjTranspose, mul_comm _ (star g.det), mul_assoc, ← det_mul,
      splitHyperbolicForm_mul_self, det_one, mul_one]
  rw [det_mul, hdet, det_one] at hinv
  exact Unitary.mem_iff.mpr ⟨mul_comm (star g.det) g.det ▸ hinv, hinv⟩

/-- Inversion on `hyperbolicUnitaryGroup n R` given by $g^{-1} = \sigma_n g^{\mathrm{H}}
\sigma_n$. -/
instance instInvHyperbolicUnitaryGroup : Inv (hyperbolicUnitaryGroup n R) where
  inv g := ⟨splitHyperbolicForm n R * g.1ᴴ * splitHyperbolicForm n R,
    mul_mem (mul_mem (splitHyperbolicForm_mem_hyperbolicUnitaryGroup n R)
      (conjTranspose_mem_hyperbolicUnitaryGroup_iff.mpr g.2))
      (splitHyperbolicForm_mem_hyperbolicUnitaryGroup n R)⟩

/-- Group structure on `hyperbolicUnitaryGroup n R` over any commutative star ring. -/
instance instGroupHyperbolicUnitaryGroup : Group (hyperbolicUnitaryGroup n R) where
  inv_mul_cancel g := Subtype.ext (hyperbolicInv_mul_eq_one g.2)

namespace HyperbolicUnitaryGroup

/-- Function coercion from `hyperbolicUnitaryGroup n R` to matrix entries. -/
instance instCoeFun :
    CoeFun (hyperbolicUnitaryGroup n R) fun _ ↦ (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → R where
  coe g := g.1

theorem ext_iff {g h : hyperbolicUnitaryGroup n R} : g = h ↔ ∀ i j, g i j = h i j :=
  Subtype.ext_iff.trans Matrix.ext_iff.symm

@[ext] theorem ext {g h : hyperbolicUnitaryGroup n R} (H : ∀ i j, g i j = h i j) : g = h :=
  ext_iff.mpr H

theorem coe_one :
    ((1 : hyperbolicUnitaryGroup n R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = 1 := by rfl

theorem coe_mul (g h : hyperbolicUnitaryGroup n R) :
    ((g * h : hyperbolicUnitaryGroup n R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) *
        (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) := by rfl

@[simp, grind =] theorem coe_inv (g : hyperbolicUnitaryGroup n R) :
    ((g⁻¹ : hyperbolicUnitaryGroup n R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      splitHyperbolicForm n R * (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)ᴴ *
        splitHyperbolicForm n R := by rfl

@[simp] theorem one_apply (i j : Fin n ⊕ Fin n) :
    (1 : hyperbolicUnitaryGroup n R) i j =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) i j := by rfl

@[simp] theorem mul_apply (g h : hyperbolicUnitaryGroup n R) (i j : Fin n ⊕ Fin n) :
    (g * h) i j = ((g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) *
      (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)) i j := by rfl

@[simp] theorem inv_apply (g : hyperbolicUnitaryGroup n R) (i j : Fin n ⊕ Fin n) :
    (g⁻¹ : hyperbolicUnitaryGroup n R) i j =
      (splitHyperbolicForm n R * (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)ᴴ *
        splitHyperbolicForm n R) i j := by rfl

/-- The determinant homomorphism $\det : \mathrm{U}(n, n; R) \to \mathrm{U}(1; R)$. -/
def detHom : hyperbolicUnitaryGroup n R →* unitary R where
  toFun g := ⟨g.1.det, det_mem_unitary_of_mem_hyperbolicUnitaryGroup g.2⟩
  map_one' := Subtype.ext det_one
  map_mul' g h := Subtype.ext (det_mul g.1 h.1)

@[simp, grind =] theorem coe_detHom (g : hyperbolicUnitaryGroup n R) :
    (detHom g : R) = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).det := by rfl

end HyperbolicUnitaryGroup

variable (n R) in
/-- The special split indefinite unitary group $\mathrm{SU}(n, n; R) \le \mathrm{U}(n, n; R)$. -/
def specialHyperbolicUnitaryGroup : Subgroup (hyperbolicUnitaryGroup n R) where
  carrier := {g : hyperbolicUnitaryGroup n R | g.1.det = 1}
  one_mem' := det_one
  mul_mem' {g h} hg hh := by change (g.1 * h.1).det = 1; rw [det_mul, hg, hh, mul_one]
  inv_mem' {g} hg := by
    have hmul : (g.1 * (g⁻¹ : hyperbolicUnitaryGroup n R).1).det = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, det_one]
    rwa [det_mul, hg, one_mul] at hmul

variable (n R) in
/-- Definitional unfolding of the carrier of `Matrix.specialHyperbolicUnitaryGroup`. -/
theorem specialHyperbolicUnitaryGroup_def :
    (specialHyperbolicUnitaryGroup n R : Set (hyperbolicUnitaryGroup n R)) =
      {g : hyperbolicUnitaryGroup n R |
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).det = 1} := by rfl

@[simp, grind =] theorem mem_specialHyperbolicUnitaryGroup_iff {g : hyperbolicUnitaryGroup n R} :
    g ∈ specialHyperbolicUnitaryGroup n R ↔
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).det = 1 := by rfl

/-- `specialHyperbolicUnitaryGroup n R` is the kernel of `HyperbolicUnitaryGroup.detHom`. -/
theorem specialHyperbolicUnitaryGroup_eq_ker_detHom :
    specialHyperbolicUnitaryGroup n R = (HyperbolicUnitaryGroup.detHom (n := n) (R := R)).ker := by
  ext g; simp [MonoidHom.mem_ker, Subtype.ext_iff]

/-- When $n$ is even, $\sigma_n$ has determinant $1$ and belongs to $\mathrm{SU}(n, n; R)$. -/
theorem splitHyperbolicForm_mem_specialHyperbolicUnitaryGroup_of_even (hn : Even n) :
    (⟨splitHyperbolicForm n R, splitHyperbolicForm_mem_hyperbolicUnitaryGroup n R⟩ :
      hyperbolicUnitaryGroup n R) ∈ specialHyperbolicUnitaryGroup n R := by
  rw [mem_specialHyperbolicUnitaryGroup_iff, det_splitHyperbolicForm]; exact hn.neg_one_pow

end HyperbolicUnitaryGroup

/-! ### 3. Topological group and LCH instances on $\mathrm{U}(n, n)$ and $\mathrm{SU}(n, n)$ -/

section Topology

variable {n : ℕ} {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R]

/-- Inversion $g \mapsto \sigma_n g^{\mathrm{H}} \sigma_n$ on `hyperbolicUnitaryGroup n R` is
continuous over any topological star semiring. -/
instance instContinuousInvHyperbolicUnitaryGroup [IsTopologicalSemiring R] [ContinuousStar R] :
    ContinuousInv (hyperbolicUnitaryGroup n R) where
  continuous_inv := continuous_induced_rng.mpr <| by
    change Continuous fun g : hyperbolicUnitaryGroup n R ↦
      splitHyperbolicForm n R * (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)ᴴ *
        splitHyperbolicForm n R
    fun_prop

/-- `hyperbolicUnitaryGroup n R` is a topological group over any topological star semiring. -/
instance instIsTopologicalGroupHyperbolicUnitaryGroup
    [IsTopologicalSemiring R] [ContinuousStar R] :
    IsTopologicalGroup (hyperbolicUnitaryGroup n R) where

variable (n R) in
/-- Over a $T_1$ topological star semiring, $\mathrm{U}(n, n; R)$ is closed in the matrix space. -/
theorem isClosed_hyperbolicUnitaryGroup
    [IsTopologicalSemiring R] [ContinuousStar R] [T1Space R] :
    IsClosed (hyperbolicUnitaryGroup n R : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)) := by
  have : T1Space (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :=
    inferInstanceAs (T1Space ((Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → R))
  exact isClosed_singleton.preimage
    (f := fun g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R ↦ g * splitHyperbolicForm n R * gᴴ)
    (by fun_prop)

/-- Closed embedding of `hyperbolicUnitaryGroup n R` into the ambient matrix space. -/
theorem HyperbolicUnitaryGroup.isClosedEmbedding_val
    [IsTopologicalSemiring R] [ContinuousStar R] [T1Space R] :
    Topology.IsClosedEmbedding
      ((↑) : hyperbolicUnitaryGroup n R → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :=
  (isClosed_hyperbolicUnitaryGroup n R).isClosedEmbedding_subtypeVal

/-- Over a locally compact $T_1$ topological star semiring, $\mathrm{U}(n, n; R)$ is locally
compact. -/
instance instLocallyCompactSpaceHyperbolicUnitaryGroup
    [IsTopologicalSemiring R] [ContinuousStar R] [T1Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace (hyperbolicUnitaryGroup n R) := by
  have : LocallyCompactSpace (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :=
    inferInstanceAs (LocallyCompactSpace ((Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → R))
  exact HyperbolicUnitaryGroup.isClosedEmbedding_val.locallyCompactSpace

/-- Over a second-countable space $R$, $\mathrm{U}(n, n; R)$ is second-countable. -/
instance instSecondCountableTopologyHyperbolicUnitaryGroup [SecondCountableTopology R] :
    SecondCountableTopology (hyperbolicUnitaryGroup n R) := by
  have : SecondCountableTopology (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :=
    inferInstanceAs (SecondCountableTopology ((Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → R))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

variable (n R) in
/-- Over a $T_1$ topological star ring, $\mathrm{SU}(n, n; R)$ is closed in
$\mathrm{U}(n, n; R)$. -/
theorem isClosed_specialHyperbolicUnitaryGroup [IsTopologicalRing R] [T1Space R] :
    IsClosed (specialHyperbolicUnitaryGroup n R : Set (hyperbolicUnitaryGroup n R)) :=
  isClosed_singleton.preimage (f := fun g : hyperbolicUnitaryGroup n R ↦ g.1.det)
    (continuous_subtype_val.matrix_det)

/-- Over a locally compact $T_1$ topological star ring, $\mathrm{SU}(n, n; R)$ is locally
compact. -/
instance instLocallyCompactSpaceSpecialHyperbolicUnitaryGroup
    [IsTopologicalRing R] [ContinuousStar R] [T1Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace (specialHyperbolicUnitaryGroup n R) :=
  (isClosed_specialHyperbolicUnitaryGroup n R).isClosedEmbedding_subtypeVal.locallyCompactSpace

end Topology

/-! ### 4. Maximal compact subgroup $K_n = \mathrm{U}(n, n) \cap \mathrm{U}(2n)$ and Cayley map -/

section CompactSubgroup

variable (n : ℕ) (R : Type*) [CommRing R] [StarRing R]

/-- The subgroup $K_n = \mathrm{U}(n, n; R) \cap \mathrm{U}(2n; R)$ of `hyperbolicUnitaryGroup n R`
consisting of elements whose underlying matrix is also unitary. -/
def hyperbolicCompactSubgroup : Subgroup (hyperbolicUnitaryGroup n R) where
  carrier := {g : hyperbolicUnitaryGroup n R | g.1 ∈ unitaryGroup (Fin n ⊕ Fin n) R}
  one_mem' := one_mem (unitaryGroup (Fin n ⊕ Fin n) R)
  mul_mem' {g h} hg hh := by
    change g.1 * h.1 ∈ unitaryGroup (Fin n ⊕ Fin n) R; exact mul_mem hg hh
  inv_mem' {g} hg := by
    have hmul : g.1 * (g⁻¹ : hyperbolicUnitaryGroup n R).1 = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    have hunit : g.1ᴴ * g.1 = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hg
    have hinv : (g⁻¹ : hyperbolicUnitaryGroup n R).1 = g.1ᴴ := by
      calc (g⁻¹ : hyperbolicUnitaryGroup n R).1
          = (g.1ᴴ * g.1) * (g⁻¹ : hyperbolicUnitaryGroup n R).1 := by rw [hunit, Matrix.one_mul]
        _ = g.1ᴴ * (g.1 * (g⁻¹ : hyperbolicUnitaryGroup n R).1) := by rw [Matrix.mul_assoc]
        _ = g.1ᴴ := by rw [hmul, Matrix.mul_one]
    change (g⁻¹ : hyperbolicUnitaryGroup n R).1 ∈ unitaryGroup (Fin n ⊕ Fin n) R
    rw [hinv, mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact hunit

/-- Definitional unfolding of the carrier of `Matrix.hyperbolicCompactSubgroup`. -/
theorem hyperbolicCompactSubgroup_def :
    (hyperbolicCompactSubgroup n R : Set (hyperbolicUnitaryGroup n R)) =
      {g : hyperbolicUnitaryGroup n R |
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) ∈
          unitaryGroup (Fin n ⊕ Fin n) R} := by rfl

variable {n R}

@[simp, grind =] theorem mem_hyperbolicCompactSubgroup_iff {g : hyperbolicUnitaryGroup n R} :
    g ∈ hyperbolicCompactSubgroup n R ↔
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) ∈ unitaryGroup (Fin n ⊕ Fin n) R := by rfl

/-- Alternative characterization of `hyperbolicCompactSubgroup n R` via $g g^{\mathrm{H}} = 1$. -/
theorem mem_hyperbolicCompactSubgroup_iff_mul_conjTranspose {g : hyperbolicUnitaryGroup n R} :
    g ∈ hyperbolicCompactSubgroup n R ↔
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) *
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)ᴴ = 1 := by
  rw [mem_hyperbolicCompactSubgroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]

variable (n R) in
/-- The split hyperbolic form $\sigma_n$ belongs to
$K_n = \mathrm{U}(n, n; R) \cap \mathrm{U}(2n; R)$. -/
theorem splitHyperbolicForm_mem_hyperbolicCompactSubgroup :
    (⟨splitHyperbolicForm n R, splitHyperbolicForm_mem_hyperbolicUnitaryGroup n R⟩ :
      hyperbolicUnitaryGroup n R) ∈ hyperbolicCompactSubgroup n R := by
  rw [mem_hyperbolicCompactSubgroup_iff_mul_conjTranspose, splitHyperbolicForm_conjTranspose,
    splitHyperbolicForm_mul_self]

/-- Every element of $K_n = \mathrm{U}(n, n; R) \cap \mathrm{U}(2n; R)$ commutes with $\sigma_n$. -/
theorem mul_splitHyperbolicForm_comm_of_mem_hyperbolicCompactSubgroup
    {g : hyperbolicUnitaryGroup n R} (hg : g ∈ hyperbolicCompactSubgroup n R) :
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) * splitHyperbolicForm n R =
      splitHyperbolicForm n R * (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) := by
  have hU : g.1ᴴ * g.1 = 1 := by
    simpa only [star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp (mem_hyperbolicCompactSubgroup_iff.mp hg)
  calc g.1 * splitHyperbolicForm n R
      = g.1 * splitHyperbolicForm n R * (g.1ᴴ * g.1) := by rw [hU, Matrix.mul_one]
    _ = (g.1 * splitHyperbolicForm n R * g.1ᴴ) * g.1 := by simp only [Matrix.mul_assoc]
    _ = splitHyperbolicForm n R * g.1 := by rw [mem_hyperbolicUnitaryGroup_iff.mp g.2]

/-- Block characterization of `fromBlocks g₁₁ g₁₂ g₂₁ g₂₂` lying in $K_n$. -/
theorem fromBlocks_mem_hyperbolicCompactSubgroup_iff
    {g₁₁ g₁₂ g₂₁ g₂₂ : Matrix (Fin n) (Fin n) R}
    (hg : fromBlocks g₁₁ g₁₂ g₂₁ g₂₂ ∈ hyperbolicUnitaryGroup n R) :
    (⟨fromBlocks g₁₁ g₁₂ g₂₁ g₂₂, hg⟩ : hyperbolicUnitaryGroup n R) ∈
        hyperbolicCompactSubgroup n R ↔
      g₁₁ = g₂₂ ∧ g₁₂ = g₂₁ ∧ g₁₁ * g₁₁ᴴ + g₁₂ * g₁₂ᴴ = 1 ∧ g₁₁ * g₁₂ᴴ + g₁₂ * g₁₁ᴴ = 0 := by
  constructor
  · intro hk
    have hcomm := mul_splitHyperbolicForm_comm_of_mem_hyperbolicCompactSubgroup hk
    change fromBlocks g₁₁ g₁₂ g₂₁ g₂₂ * splitHyperbolicForm n R =
      splitHyperbolicForm n R * fromBlocks g₁₁ g₁₂ g₂₁ g₂₂ at hcomm
    rw [splitHyperbolicForm_def, fromBlocks_multiply, fromBlocks_multiply] at hcomm
    simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul, Matrix.one_mul,
      add_zero, zero_add, fromBlocks_inj] at hcomm
    rcases hcomm with ⟨h12, h11, _, _⟩; subst h11 h12
    have hU := mem_hyperbolicCompactSubgroup_iff_mul_conjTranspose.mp hk
    change fromBlocks g₁₁ g₁₂ g₁₂ g₁₁ * (fromBlocks g₁₁ g₁₂ g₁₂ g₁₁)ᴴ = 1 at hU
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hU
    exact ⟨rfl, rfl, hU.1, hU.2.1⟩
  · rintro ⟨rfl, rfl, h1, h2⟩
    rw [mem_hyperbolicCompactSubgroup_iff_mul_conjTranspose]
    change fromBlocks g₁₁ g₁₂ g₁₂ g₁₁ * (fromBlocks g₁₁ g₁₂ g₁₂ g₁₁)ᴴ = 1
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    exact ⟨h1, h2, add_comm (g₁₁ * g₁₂ᴴ) _ ▸ h2, add_comm (g₁₁ * g₁₁ᴴ) _ ▸ h1⟩

/-- Existential block-symmetric characterization of
$K_n = \mathrm{U}(n, n; R) \cap \mathrm{U}(2n; R)$. -/
theorem mem_hyperbolicCompactSubgroup_iff_blocks {g : hyperbolicUnitaryGroup n R} :
    g ∈ hyperbolicCompactSubgroup n R ↔
      ∃ α β : Matrix (Fin n) (Fin n) R,
        (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = fromBlocks α β β α ∧
          α * αᴴ + β * βᴴ = 1 ∧ α * βᴴ + β * αᴴ = 0 := by
  constructor
  · intro hk
    have hM := fromBlocks_toBlocks g.1
    have hg' : fromBlocks g.1.toBlocks₁₁ g.1.toBlocks₁₂ g.1.toBlocks₂₁ g.1.toBlocks₂₂ ∈
        hyperbolicUnitaryGroup n R := hM.symm ▸ g.2
    have heq_sub : (⟨fromBlocks g.1.toBlocks₁₁ g.1.toBlocks₁₂ g.1.toBlocks₂₁ g.1.toBlocks₂₂,
        hg'⟩ : hyperbolicUnitaryGroup n R) = g := Subtype.ext hM
    obtain ⟨h11, h12, hnorm, horth⟩ :=
      (fromBlocks_mem_hyperbolicCompactSubgroup_iff hg').mp (heq_sub.symm ▸ hk)
    refine ⟨g.1.toBlocks₁₁, g.1.toBlocks₁₂, ?_, hnorm, horth⟩
    nth_rw 1 [← hM]; rw [← h11, ← h12]
  · rintro ⟨α, β, hg_eq, hnorm, horth⟩
    have hg' : fromBlocks α β β α ∈ hyperbolicUnitaryGroup n R := hg_eq ▸ g.2
    have heq_sub : (⟨fromBlocks α β β α, hg'⟩ : hyperbolicUnitaryGroup n R) = g :=
      Subtype.ext hg_eq.symm
    exact heq_sub ▸ (fromBlocks_mem_hyperbolicCompactSubgroup_iff hg').mpr ⟨rfl, rfl, hnorm, horth⟩

/-- Block-symmetric matrix $\mathrm{fromBlocks}\,\alpha\,\beta\,\beta\,\alpha$ belongs to
$\mathrm{U}(n, n; R)$ whenever $\alpha \alpha^{\mathrm{H}} + \beta \beta^{\mathrm{H}} = 1$ and
$\alpha \beta^{\mathrm{H}} + \beta \alpha^{\mathrm{H}} = 0$. -/
theorem fromBlocks_symm_mem_hyperbolicUnitaryGroup {α β : Matrix (Fin n) (Fin n) R}
    (h1 : α * αᴴ + β * βᴴ = 1) (h2 : α * βᴴ + β * αᴴ = 0) :
    fromBlocks α β β α ∈ hyperbolicUnitaryGroup n R :=
  mem_hyperbolicUnitaryGroup_iff_blocks.mpr ⟨add_comm (β * βᴴ) _ ▸ h1, h2, h2⟩

/-- Canonical decomposition of any $k \in K_n$ into its upper-left and upper-right blocks. -/
theorem coe_eq_fromBlocks_toBlocks_of_mem_hyperbolicCompactSubgroup
    {g : hyperbolicUnitaryGroup n R} (hg : g ∈ hyperbolicCompactSubgroup n R) :
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) =
      fromBlocks g.1.toBlocks₁₁ g.1.toBlocks₁₂ g.1.toBlocks₁₂ g.1.toBlocks₁₁ := by
  obtain ⟨α, β, heq, _, _⟩ := mem_hyperbolicCompactSubgroup_iff_blocks.mp hg
  rw [heq, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]

/-- For $g \in K_n$, the sum $\alpha + \beta$ of its top blocks is unitary. -/
theorem toBlocks_add_mem_unitaryGroup_of_mem_hyperbolicCompactSubgroup
    {g : hyperbolicUnitaryGroup n R} (hg : g ∈ hyperbolicCompactSubgroup n R) :
    g.1.toBlocks₁₁ + g.1.toBlocks₁₂ ∈ unitaryGroup (Fin n) R := by
  obtain ⟨α, β, heq, h1, h2⟩ := mem_hyperbolicCompactSubgroup_iff_blocks.mp hg
  change g.1 = fromBlocks α β β α at heq
  rw [heq, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, mem_unitaryGroup_iff,
    star_eq_conjTranspose, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  rw [show α * αᴴ + α * βᴴ + (β * αᴴ + β * βᴴ) = (α * αᴴ + β * βᴴ) + (α * βᴴ + β * αᴴ) by abel,
    h1, h2, add_zero]

/-- For $g \in K_n$, the difference $\alpha - \beta$ of its top blocks is unitary. -/
theorem toBlocks_sub_mem_unitaryGroup_of_mem_hyperbolicCompactSubgroup
    {g : hyperbolicUnitaryGroup n R} (hg : g ∈ hyperbolicCompactSubgroup n R) :
    g.1.toBlocks₁₁ - g.1.toBlocks₁₂ ∈ unitaryGroup (Fin n) R := by
  obtain ⟨α, β, heq, h1, h2⟩ := mem_hyperbolicCompactSubgroup_iff_blocks.mp hg
  change g.1 = fromBlocks α β β α at heq
  rw [heq, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, mem_unitaryGroup_iff,
    star_eq_conjTranspose, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  rw [show α * αᴴ - α * βᴴ - (β * αᴴ - β * βᴴ) = (α * αᴴ + β * βᴴ) - (α * βᴴ + β * αᴴ) by abel,
    h1, h2, sub_zero]

end CompactSubgroup

/-! ### 5. The Cayley isomorphism $K_n(\mathbb{C}) \simeq \mathrm{U}(n) \times \mathrm{U}(n)$ -/

section CayleyComplex

private lemma half_smul_add_add_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (2 : ℂ)⁻¹ • (A + B) + (2 : ℂ)⁻¹ • (A - B) = A := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ A, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

private lemma half_smul_add_sub_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (2 : ℂ)⁻¹ • (A + B) - (2 : ℂ)⁻¹ • (A - B) = B := by
  rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℂ B, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

private lemma inv_cayley_blocks_relations {n : ℕ} (U V : unitaryGroup (Fin n) ℂ) :
    ((2 : ℂ)⁻¹ • (U.1 + V.1)) * ((2 : ℂ)⁻¹ • (U.1 + V.1))ᴴ +
      ((2 : ℂ)⁻¹ • (U.1 - V.1)) * ((2 : ℂ)⁻¹ • (U.1 - V.1))ᴴ = 1 ∧
    ((2 : ℂ)⁻¹ • (U.1 + V.1)) * ((2 : ℂ)⁻¹ • (U.1 - V.1))ᴴ +
      ((2 : ℂ)⁻¹ • (U.1 - V.1)) * ((2 : ℂ)⁻¹ • (U.1 + V.1))ᴴ = 0 := by
  set α := (2 : ℂ)⁻¹ • (U.1 + V.1); set β := (2 : ℂ)⁻¹ • (U.1 - V.1)
  have hU : (α + β) * (α + β)ᴴ = 1 := by
    rw [half_smul_add_add_sub]; exact star_eq_conjTranspose U.1 ▸ mem_unitaryGroup_iff.mp U.2
  have hV : (α - β) * (α - β)ᴴ = 1 := by
    rw [half_smul_add_sub_sub]; exact star_eq_conjTranspose V.1 ▸ mem_unitaryGroup_iff.mp V.2
  have h1 : (2 : ℂ) • (α * αᴴ + β * βᴴ) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [two_smul, show α * αᴴ + β * βᴴ + (α * αᴴ + β * βᴴ) =
      (α + β) * (α + β)ᴴ + (α - β) * (α - β)ᴴ by
        simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
          Matrix.mul_add, Matrix.mul_sub]; abel, hU, hV, two_smul]
  have h2 : (2 : ℂ) • (α * βᴴ + β * αᴴ) = 0 := by
    rw [two_smul, show α * βᴴ + β * αᴴ + (α * βᴴ + β * αᴴ) =
      (α + β) * (α + β)ᴴ - (α - β) * (α - β)ᴴ by
        simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
          Matrix.mul_add, Matrix.mul_sub]; abel, hU, hV, sub_self]
  exact ⟨by simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using
      congrArg ((2 : ℂ)⁻¹ • ·) h1,
    by simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using
      congrArg ((2 : ℂ)⁻¹ • ·) h2⟩

variable (n : ℕ)

/-- The Cayley multiplicative isomorphism $K_n(\mathbb{C}) \simeq \mathrm{U}(n) \times
\mathrm{U}(n)$ sending $\mathrm{fromBlocks}\,\alpha\,\beta\,\beta\,\alpha \mapsto
(\alpha + \beta, \alpha - \beta)$. -/
noncomputable def hyperbolicCompactMulEquivUnitaryProd :
    hyperbolicCompactSubgroup n ℂ ≃* unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ where
  toFun k :=
    (⟨k.1.1.toBlocks₁₁ + k.1.1.toBlocks₁₂,
        toBlocks_add_mem_unitaryGroup_of_mem_hyperbolicCompactSubgroup k.2⟩,
      ⟨k.1.1.toBlocks₁₁ - k.1.1.toBlocks₁₂,
        toBlocks_sub_mem_unitaryGroup_of_mem_hyperbolicCompactSubgroup k.2⟩)
  invFun p :=
    let α := (2 : ℂ)⁻¹ • (p.1.1 + p.2.1); let β := (2 : ℂ)⁻¹ • (p.1.1 - p.2.1)
    have hrel := inv_cayley_blocks_relations p.1 p.2
    have hg := fromBlocks_symm_mem_hyperbolicUnitaryGroup hrel.1 hrel.2
    ⟨⟨fromBlocks α β β α, hg⟩,
      (fromBlocks_mem_hyperbolicCompactSubgroup_iff hg).mpr ⟨rfl, rfl, hrel.1, hrel.2⟩⟩
  left_inv k := by
    apply Subtype.ext; apply Subtype.ext
    have hk := coe_eq_fromBlocks_toBlocks_of_mem_hyperbolicCompactSubgroup k.2
    set α := k.1.1.toBlocks₁₁; set β := k.1.1.toBlocks₁₂
    change fromBlocks ((2 : ℂ)⁻¹ • ((α + β) + (α - β))) ((2 : ℂ)⁻¹ • ((α + β) - (α - β)))
      ((2 : ℂ)⁻¹ • ((α + β) - (α - β))) ((2 : ℂ)⁻¹ • ((α + β) + (α - β))) = k.1.1
    rw [smul_add (2 : ℂ)⁻¹ (α + β) (α - β), half_smul_add_add_sub,
      smul_sub (2 : ℂ)⁻¹ (α + β) (α - β), half_smul_add_sub_sub]
    exact hk.symm
  right_inv p := Prod.ext (Subtype.ext <| half_smul_add_add_sub p.1.1 p.2.1)
    (Subtype.ext <| half_smul_add_sub_sub p.1.1 p.2.1)
  map_mul' k₁ k₂ := by
    have h₁ := coe_eq_fromBlocks_toBlocks_of_mem_hyperbolicCompactSubgroup k₁.2
    have h₂ := coe_eq_fromBlocks_toBlocks_of_mem_hyperbolicCompactSubgroup k₂.2
    set α₁ := k₁.1.1.toBlocks₁₁; set β₁ := k₁.1.1.toBlocks₁₂
    set α₂ := k₂.1.1.toBlocks₁₁; set β₂ := k₂.1.1.toBlocks₁₂
    have hmul : (k₁ * k₂ : hyperbolicCompactSubgroup n ℂ).1.1 =
        fromBlocks (α₁ * α₂ + β₁ * β₂) (α₁ * β₂ + β₁ * α₂)
          (β₁ * α₂ + α₁ * β₂) (β₁ * β₂ + α₁ * α₂) := by
      change k₁.1.1 * k₂.1.1 = _; rw [h₁, h₂, fromBlocks_multiply]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (k₁ * k₂).1.1.toBlocks₁₁ + (k₁ * k₂).1.1.toBlocks₁₂ = (α₁ + β₁) * (α₂ + β₂)
      rw [hmul, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add]; abel
    · change (k₁ * k₂).1.1.toBlocks₁₁ - (k₁ * k₂).1.1.toBlocks₁₂ = (α₁ - β₁) * (α₂ - β₂)
      rw [hmul, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub]; abel

variable {n}

@[simp, grind =] theorem coe_fst_hyperbolicCompactMulEquivUnitaryProd
    (k : hyperbolicCompactSubgroup n ℂ) :
    ((hyperbolicCompactMulEquivUnitaryProd n k).1 : Matrix (Fin n) (Fin n) ℂ) =
      ((k : hyperbolicUnitaryGroup n ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁ +
      ((k : hyperbolicUnitaryGroup n ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₂ := by
  rfl

@[simp, grind =] theorem coe_snd_hyperbolicCompactMulEquivUnitaryProd
    (k : hyperbolicCompactSubgroup n ℂ) :
    ((hyperbolicCompactMulEquivUnitaryProd n k).2 : Matrix (Fin n) (Fin n) ℂ) =
      ((k : hyperbolicUnitaryGroup n ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₁ -
      ((k : hyperbolicUnitaryGroup n ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ).toBlocks₁₂ := by
  rfl

@[simp, grind =] theorem coe_hyperbolicCompactMulEquivUnitaryProd_symm
    (p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ) :
    ((((hyperbolicCompactMulEquivUnitaryProd n).symm p : hyperbolicCompactSubgroup n ℂ) :
      hyperbolicUnitaryGroup n ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
      fromBlocks
        ((2 : ℂ)⁻¹ • ((p.1 : Matrix (Fin n) (Fin n) ℂ) + (p.2 : Matrix (Fin n) (Fin n) ℂ)))
        ((2 : ℂ)⁻¹ • ((p.1 : Matrix (Fin n) (Fin n) ℂ) - (p.2 : Matrix (Fin n) (Fin n) ℂ)))
        ((2 : ℂ)⁻¹ • ((p.1 : Matrix (Fin n) (Fin n) ℂ) - (p.2 : Matrix (Fin n) (Fin n) ℂ)))
        ((2 : ℂ)⁻¹ • ((p.1 : Matrix (Fin n) (Fin n) ℂ) + (p.2 : Matrix (Fin n) (Fin n) ℂ))) := by
  rfl

variable (n) in
/-- Topological group isomorphism $K_n(\mathbb{C}) \simeq_{\mathrm{top}} \mathrm{U}(n) \times
\mathrm{U}(n)$ upgrading `PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd`. -/
noncomputable def hyperbolicCompactContinuousMulEquivUnitaryProd :
    hyperbolicCompactSubgroup n ℂ ≃ₜ* unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ where
  __ := hyperbolicCompactMulEquivUnitaryProd n
  continuous_toFun := by
    have hM : Continuous (fun k : hyperbolicCompactSubgroup n ℂ ↦ k.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h11 := continuous_matrix fun i j ↦ hM.matrix_elem (Sum.inl i) (Sum.inl j)
    have h12 := continuous_matrix fun i j ↦ hM.matrix_elem (Sum.inl i) (Sum.inr j)
    exact Continuous.prodMk ((h11.add h12).subtype_mk _) ((h11.sub h12).subtype_mk _)
  continuous_invFun := by
    have hU : Continuous (fun p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hV : Continuous (fun p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ ↦ p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hα := (hU.add hV).const_smul (2 : ℂ)⁻¹
    have hβ := (hU.sub hV).const_smul (2 : ℂ)⁻¹
    exact ((Continuous.matrix_fromBlocks hα hβ hβ hα).subtype_mk _).subtype_mk _

@[simp] theorem coe_toMulEquiv_hyperbolicCompactContinuousMulEquivUnitaryProd :
    ((hyperbolicCompactContinuousMulEquivUnitaryProd n :
      hyperbolicCompactSubgroup n ℂ ≃* unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ)) =
      hyperbolicCompactMulEquivUnitaryProd n := by rfl

@[simp] theorem hyperbolicCompactContinuousMulEquivUnitaryProd_apply
    (k : hyperbolicCompactSubgroup n ℂ) :
    hyperbolicCompactContinuousMulEquivUnitaryProd n k =
      hyperbolicCompactMulEquivUnitaryProd n k := by rfl

@[simp] theorem hyperbolicCompactContinuousMulEquivUnitaryProd_symm_apply
    (p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ) :
    (hyperbolicCompactContinuousMulEquivUnitaryProd n).symm p =
      (hyperbolicCompactMulEquivUnitaryProd n).symm p := by rfl

/-- Over $\mathbb{C}$, the maximal compact subgroup $K_n = \mathrm{U}(n, n) \cap \mathrm{U}(2n)$ is
a compact space, being homeomorphic to $\mathrm{U}(n) \times \mathrm{U}(n)$. -/
instance instCompactSpaceHyperbolicCompactSubgroup :
    CompactSpace (hyperbolicCompactSubgroup n ℂ) :=
  (hyperbolicCompactContinuousMulEquivUnitaryProd n).toHomeomorph.symm.compactSpace

end CayleyComplex

/-! ### 6. Nondegenerate $n = 2$ witnesses in $\mathrm{U}(2, 2)$ and $K_2$ -/

section RankTwoWitnesses

/-- For $n = 2$, the split hyperbolic form $\sigma_2$ lies in both $\mathrm{SU}(2, 2; R)$ and
$K_2(R)$. -/
theorem splitHyperbolicForm_mem_specialHyperbolicUnitaryGroup_two (R : Type*) [CommRing R]
    [StarRing R] :
    (⟨splitHyperbolicForm 2 R, splitHyperbolicForm_mem_hyperbolicUnitaryGroup 2 R⟩ :
      hyperbolicUnitaryGroup 2 R) ∈ specialHyperbolicUnitaryGroup 2 R ∧
    (⟨splitHyperbolicForm 2 R, splitHyperbolicForm_mem_hyperbolicUnitaryGroup 2 R⟩ :
      hyperbolicUnitaryGroup 2 R) ∈ hyperbolicCompactSubgroup 2 R :=
  ⟨splitHyperbolicForm_mem_specialHyperbolicUnitaryGroup_of_even ⟨1, rfl⟩,
    splitHyperbolicForm_mem_hyperbolicCompactSubgroup 2 R⟩

private lemma diagonal_i_one_mul_conjTranspose :
    (diagonal ![Complex.I, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
      (diagonal ![Complex.I, 1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- The diagonal matrix $\mathrm{fromBlocks}\,(\mathrm{diag}(i, 1))\,0\,0\,(\mathrm{diag}(i, 1))$
belongs to $\mathrm{U}(2, 2; \mathbb{C})$. -/
theorem diag_i_one_i_one_mem_hyperbolicUnitaryGroup_two :
    (fromBlocks (diagonal ![Complex.I, 1]) 0 0 (diagonal ![Complex.I, 1]) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) ∈ hyperbolicUnitaryGroup 2 ℂ := by
  refine fromBlocks_symm_mem_hyperbolicUnitaryGroup ?_ (by simp)
  rw [diagonal_i_one_mul_conjTranspose, conjTranspose_zero, Matrix.mul_zero, add_zero]

private lemma det_diag_i_one_i_one_two :
    (fromBlocks (diagonal ![Complex.I, 1]) 0 0 (diagonal ![Complex.I, 1]) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).det = -1 := by
  rw [det_fromBlocks_zero₂₁, det_diagonal, Fin.prod_univ_two]; simp

/-- The matrix $\mathrm{fromBlocks}\,(\mathrm{diag}(i, 1))\,0\,0\,(\mathrm{diag}(i, 1))$ belongs to
the maximal compact subgroup $K_2 \le \mathrm{U}(2, 2; \mathbb{C})$ and has determinant $-1$. -/
theorem diag_i_one_i_one_mem_hyperbolicCompactSubgroup_two :
    (⟨fromBlocks (diagonal ![Complex.I, 1]) 0 0 (diagonal ![Complex.I, 1]),
      diag_i_one_i_one_mem_hyperbolicUnitaryGroup_two⟩ :
      hyperbolicUnitaryGroup 2 ℂ) ∈ hyperbolicCompactSubgroup 2 ℂ ∧
    (fromBlocks (diagonal ![Complex.I, 1]) 0 0 (diagonal ![Complex.I, 1]) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).det = -1 := by
  refine ⟨?_, det_diag_i_one_i_one_two⟩
  rw [fromBlocks_mem_hyperbolicCompactSubgroup_iff]
  refine ⟨rfl, rfl, ?_, by simp⟩
  rw [diagonal_i_one_mul_conjTranspose, conjTranspose_zero, Matrix.mul_zero, add_zero]

/-- The special indefinite unitary group $\mathrm{SU}(2, 2; \mathbb{C})$ is a proper subgroup of
$\mathrm{U}(2, 2; \mathbb{C})$. -/
theorem specialHyperbolicUnitaryGroup_two_ne_top : specialHyperbolicUnitaryGroup 2 ℂ ≠ ⊤ := by
  intro htop
  let g : hyperbolicUnitaryGroup 2 ℂ :=
    ⟨fromBlocks (diagonal ![Complex.I, 1]) 0 0 (diagonal ![Complex.I, 1]),
      diag_i_one_i_one_mem_hyperbolicUnitaryGroup_two⟩
  have hg : g ∈ specialHyperbolicUnitaryGroup 2 ℂ := htop ▸ Subgroup.mem_top g
  rw [mem_specialHyperbolicUnitaryGroup_iff] at hg
  change (fromBlocks (diagonal ![Complex.I, 1]) 0 0 (diagonal ![Complex.I, 1]) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).det = 1 at hg
  rw [det_diag_i_one_i_one_two] at hg; norm_num at hg

end RankTwoWitnesses

end PaperLib.Matrix
