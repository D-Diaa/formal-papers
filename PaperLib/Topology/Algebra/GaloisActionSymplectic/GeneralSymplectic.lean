module

public import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# The General Symplectic Group, Multiplier Split Exact Sequence, and Profinite Structure

For a commutative ring $R$ and finite index type $l$, this module develops matrix symplectic
similitudes relative to `Matrix.J`, Siegel block matrices, `PaperLib.GLGeneralSymplectic` inside
`GL (l ⊕ l) R`, its split exact sequence with `TauCeti.GLSymplectic` and $R^\times$, ring
functoriality, nontrivial witnesses over $\mathbb{Z}/5\mathbb{Z}$ and $\mathbb{Q}$, and its
closed, compact, and profinite topological group structure.

## Main declarations

- `PaperLib.SymplecticMatrix.IsSymplecticSimilitude`: predicate $A J A^{\mathsf{T}} = c \cdot J$ on
  $\mathrm{M}_{l \oplus l}(R)$, with
  `PaperLib.SymplecticMatrix.isSymplecticSimilitude_def`,
  `PaperLib.SymplecticMatrix.isSymplecticSimilitude_iff`,
  `PaperLib.SymplecticMatrix.isSymplecticSimilitude_one_iff`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.one`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.mul`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.neg`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.map`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.entry_inr_inl`, and
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.eq_of_nonempty`.
- `PaperLib.SymplecticMatrix.siegelDiag`: Siegel block matrix $\mathrm{diag}(c \cdot I_l, I_l)$,
  with `PaperLib.SymplecticMatrix.siegelDiag_def`,
  `PaperLib.SymplecticMatrix.siegelDiag_one`,
  `PaperLib.SymplecticMatrix.siegelDiag_mul`,
  `PaperLib.SymplecticMatrix.siegelDiag_transpose`,
  `PaperLib.SymplecticMatrix.map_siegelDiag`,
  `PaperLib.SymplecticMatrix.det_siegelDiag`,
  `PaperLib.SymplecticMatrix.isSymplecticSimilitude_siegelDiag`, and
  `PaperLib.SymplecticMatrix.siegelDiag_transpose_mul_J_mul`.
- `PaperLib.SymplecticMatrix.isSymplecticSimilitude_unit_iff_siegelDiag_mul_mem`,
  `PaperLib.SymplecticMatrix.isSymplecticSimilitude_unit_iff_transpose`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.mul_inv_smul_neg_J_mul_transpose_mul_J`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.inv_smul_neg_J_mul_transpose_mul_J_mul`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.inv_eq`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.units_inv`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.det_eq_pow`,
  `PaperLib.SymplecticMatrix.IsSymplecticSimilitude.isUnit_det`: Siegel
  factorization, transpose symmetry, inverse $u^{-1}(-J A^{\mathsf{T}} J)$, and $\det(A) = u^{|l|}$.
- `PaperLib.GLGeneralSymplectic`, `PaperLib.GLGeneralSymplectic.siegelUnit`,
  `PaperLib.GLGeneralSymplectic.siegelSection`, `PaperLib.GLGeneralSymplectic.multiplier`,
  `PaperLib.GLGeneralSymplectic.map`: general symplectic subgroup, split exact sequence and unique
  semidirect decomposition (`PaperLib.GLGeneralSymplectic.ker_multiplier`,
  `PaperLib.GLGeneralSymplectic.normal_GLSymplectic_subgroupOf`,
  `PaperLib.GLGeneralSymplectic.siegelSection_inv_mul_mem_GLSymplectic`,
  `PaperLib.GLGeneralSymplectic.siegelSection_mul_inclusion_eq_iff`,
  `PaperLib.GLGeneralSymplectic.existsUnique_siegelSection_mul_inclusion_eq`,
  `PaperLib.GLGeneralSymplectic.det_eq_multiplier_pow`), ring functoriality extending
  `TauCeti.GLSymplectic.map` (`PaperLib.GLGeneralSymplectic.map_inclusion_le_of_GLSymplectic`,
  `PaperLib.GLGeneralSymplectic.map_comp_inclusion_le_of_GLSymplectic`), and witnesses
  (`PaperLib.GLGeneralSymplectic.zmodFiveSiegelTwo`,
  `PaperLib.GLGeneralSymplectic.ratDiagScaleInlZero`).
- `PaperLib.isClosed_GLGeneralSymplectic`,
  `PaperLib.GLGeneralSymplectic.continuousSiegelSection`,
  `PaperLib.GLGeneralSymplectic.continuousMultiplier`, `PaperLib.GLGeneralSymplectic.continuousMap`,
  `PaperLib.SymplecticMatrix.instT1Space`, `PaperLib.SymplecticMatrix.instCompactSpace`,
  `PaperLib.SymplecticMatrix.instTotallyDisconnectedSpace`,
  `PaperLib.SymplecticMatrix.instTotallyDisconnectedSpaceMulOpposite`,
  `PaperLib.SymplecticMatrix.instTotallyDisconnectedSpaceUnits`,
  `PaperLib.GeneralLinearGroup.compactSpace`,
  `PaperLib.GeneralLinearGroup.totallyDisconnectedSpace`,
  `PaperLib.GLGeneralSymplectic.instCompactSpace`, `PaperLib.GLGeneralSymplectic.compactSpace`,
  `PaperLib.GLGeneralSymplectic.totallyDisconnectedSpace`,
  `PaperLib.GLSymplectic.instCompactSpace`, `PaperLib.GLSymplectic.compactSpace`,
  `PaperLib.GLSymplectic.totallyDisconnectedSpace`: topological and profinite group structure.

## References

- Larry C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics 39,
  American Mathematical Society, Providence, RI, 2001, DOI: 10.1090/gsm/039.
- Max-Albert Knus, Alexander Merkurjev, Markus Rost, and Jean-Pierre Tignol, *The Book of
  Involutions*, American Mathematical Society Colloquium Publications 44, American Mathematical
  Society, Providence, RI, 1998, DOI: 10.1090/coll/044.
- Richard Elman, Nikita Karpenko, and Alexander Merkurjev, *The Algebraic and Geometric Theory of
  Quadratic Forms*, American Mathematical Society Colloquium Publications 56, American Mathematical
  Society, Providence, RI, 2008, DOI: 10.1090/coll/056.
- John S. Wilson, *Profinite Groups*, Clarendon Press, Oxford, 1998,
  DOI: 10.1093/oso/9780198500827.001.0001.
-/

public section

namespace PaperLib

namespace SymplecticMatrix

open Matrix Set Topology

section JEntries

variable {l : Type*} [DecidableEq l] {R : Type*} [CommRing R]

/-- The `(Sum.inr i, Sum.inl i)` entry of the standard symplectic matrix `Matrix.J l R` is `1`. -/
@[simp, grind =]
theorem J_inr_inl (i : l) : J l R (Sum.inr i) (Sum.inl i) = 1 := by simp [J]

/-- The `(Sum.inl i, Sum.inr i)` entry of the standard symplectic matrix `Matrix.J l R` is `-1`. -/
@[simp, grind =]
theorem J_inl_inr (i : l) : J l R (Sum.inl i) (Sum.inr i) = -1 := by simp [J]

end JEntries

section Similitude

/-- $A \in \mathrm{M}_{l \oplus l}(R)$ is a symplectic similitude of multiplier $c \in R$:
$A J A^{\mathsf{T}} = c \cdot J$. -/
@[expose] def IsSymplecticSimilitude (l : Type*) [DecidableEq l] [Fintype l] (R : Type*)
    [CommRing R]
    (c : R) (A : Matrix (l ⊕ l) (l ⊕ l) R) : Prop := A * J l R * Aᵀ = c • J l R

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- Definitional equality unfolding `PaperLib.SymplecticMatrix.IsSymplecticSimilitude`. -/
theorem isSymplecticSimilitude_def (c : R) (A : Matrix (l ⊕ l) (l ⊕ l) R) :
    IsSymplecticSimilitude l R c A = (A * J l R * Aᵀ = c • J l R) := rfl

/-- Logical equivalence unfolding `PaperLib.SymplecticMatrix.IsSymplecticSimilitude`. -/
theorem isSymplecticSimilitude_iff {c : R} {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    IsSymplecticSimilitude l R c A ↔ A * J l R * Aᵀ = c • J l R := Iff.rfl

/-- Symplectic similitudes of multiplier $1$ are the elements of `Matrix.symplecticGroup`. -/
@[simp, grind =]
theorem isSymplecticSimilitude_one_iff {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    IsSymplecticSimilitude l R 1 A ↔ A ∈ symplecticGroup l R := by
  rw [isSymplecticSimilitude_iff, one_smul, SymplecticGroup.mem_iff]

/-- The identity matrix is a symplectic similitude of multiplier $1$. -/
theorem IsSymplecticSimilitude.one : IsSymplecticSimilitude l R 1 (1 : Matrix (l ⊕ l) (l ⊕ l) R) :=
  isSymplecticSimilitude_one_iff.mpr (Submonoid.one_mem _)

/-- Multiplying symplectic similitudes of multipliers $c_1$ and $c_2$ gives multiplier $c_1 c_2$. -/
theorem IsSymplecticSimilitude.mul {c₁ c₂ : R} {A B : Matrix (l ⊕ l) (l ⊕ l) R}
    (hA : IsSymplecticSimilitude l R c₁ A) (hB : IsSymplecticSimilitude l R c₂ B) :
    IsSymplecticSimilitude l R (c₁ * c₂) (A * B) := by
  rw [isSymplecticSimilitude_iff] at hA hB ⊢
  calc
    (A * B) * J l R * (A * B)ᵀ = A * (B * J l R * Bᵀ) * Aᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    _ = A * (c₂ • J l R) * Aᵀ := by rw [hB]
    _ = c₂ • (A * J l R * Aᵀ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = c₂ • (c₁ • J l R) := by rw [hA]
    _ = (c₁ * c₂) • J l R := by rw [smul_smul, mul_comm]

/-- Negating a symplectic similitude preserves its multiplier. -/
theorem IsSymplecticSimilitude.neg {c : R} {A : Matrix (l ⊕ l) (l ⊕ l) R}
    (hA : IsSymplecticSimilitude l R c A) : IsSymplecticSimilitude l R c (-A) := by
  rw [isSymplecticSimilitude_iff] at hA ⊢
  simpa only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hA

/-- Entrywise $f : R \to+* S$ maps multiplier-$c$ similitudes to multiplier-$f(c)$ similitudes. -/
theorem IsSymplecticSimilitude.map {S : Type*} [CommRing S] (f : R →+* S) {c : R}
    {A : Matrix (l ⊕ l) (l ⊕ l) R} (hA : IsSymplecticSimilitude l R c A) :
    IsSymplecticSimilitude l S (f c) (A.map f) := by
  rw [isSymplecticSimilitude_iff] at hA ⊢
  have hmap : (A * J l R * Aᵀ).map f = (c • J l R).map f := congrArg (Matrix.map · f) hA
  have hsmul : (c • J l R).map f = f c • J l S := by
    ext x y; rw [← map_J l f]; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rwa [Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, hsmul] at hmap

/-- For a symplectic similitude $A$ of multiplier $c$, every `(Sum.inr i, Sum.inl i)` entry of
$A J A^{\mathsf{T}}$ recovers $c$. -/
theorem IsSymplecticSimilitude.entry_inr_inl {c : R} {A : Matrix (l ⊕ l) (l ⊕ l) R}
    (hA : IsSymplecticSimilitude l R c A) (i : l) :
    (A * J l R * Aᵀ) (Sum.inr i) (Sum.inl i) = c := by
  rw [isSymplecticSimilitude_iff.mp hA, Matrix.smul_apply, J_inr_inl, smul_eq_mul, mul_one]

/-- Over a nonempty index type $l$, the multiplier of a symplectic similitude is unique. -/
theorem IsSymplecticSimilitude.eq_of_nonempty [Nonempty l] {c₁ c₂ : R}
    {A : Matrix (l ⊕ l) (l ⊕ l) R} (h₁ : IsSymplecticSimilitude l R c₁ A)
    (h₂ : IsSymplecticSimilitude l R c₂ A) : c₁ = c₂ := by
  obtain ⟨i⟩ := ‹Nonempty l›; rw [← h₁.entry_inr_inl i, ← h₂.entry_inr_inl i]

end Similitude

section SiegelDiag

/-- Siegel block-diagonal matrix $\mathrm{diag}(c \cdot I_l, I_l)$ in `Matrix (l ⊕ l) (l ⊕ l) R`. -/
@[expose] def siegelDiag (l : Type*) [DecidableEq l] {R : Type*} [CommRing R] (c : R) :
    Matrix (l ⊕ l) (l ⊕ l) R := Matrix.fromBlocks (c • (1 : Matrix l l R)) 0 0 1

section Basic

variable {l : Type*} [DecidableEq l] {R : Type*} [CommRing R]

/-- Definitional equality unfolding `PaperLib.SymplecticMatrix.siegelDiag`. -/
theorem siegelDiag_def (c : R) :
    siegelDiag l c = Matrix.fromBlocks (c • (1 : Matrix l l R)) 0 0 1 := rfl

/-- `PaperLib.SymplecticMatrix.siegelDiag l 1` is the identity matrix. -/
@[simp, grind =]
theorem siegelDiag_one : siegelDiag l (1 : R) = 1 := by
  rw [siegelDiag_def, one_smul, fromBlocks_one]

/-- Every Siegel block-diagonal matrix `PaperLib.SymplecticMatrix.siegelDiag l c` is symmetric. -/
@[simp, grind =]
theorem siegelDiag_transpose (c : R) : (siegelDiag l c)ᵀ = siegelDiag l c := by
  simp [siegelDiag_def, fromBlocks_transpose]

/-- Applying a ring homomorphism entrywise to `PaperLib.SymplecticMatrix.siegelDiag l c` gives
`PaperLib.SymplecticMatrix.siegelDiag l (f c)`. -/
@[simp, grind =]
theorem map_siegelDiag {S : Type*} [CommRing S] (f : R →+* S) (c : R) :
    (siegelDiag l c).map f = siegelDiag l (f c) := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [siegelDiag_def, hij]

end Basic

section Fintype

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- Multiplying two Siegel block-diagonal matrices multiplies their scaling parameters. -/
@[simp, grind =]
theorem siegelDiag_mul (c₁ c₂ : R) :
    siegelDiag l c₁ * siegelDiag l c₂ = siegelDiag l (c₁ * c₂) := by
  simp [siegelDiag_def, fromBlocks_multiply, smul_smul, mul_comm]

/-- The determinant of `PaperLib.SymplecticMatrix.siegelDiag l c` equals $c^{|l|}$. -/
@[simp, grind =]
theorem det_siegelDiag (c : R) : (siegelDiag l c).det = c ^ Fintype.card l := by
  rw [siegelDiag_def, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, det_one, mul_one]

/-- Every `PaperLib.SymplecticMatrix.siegelDiag l c` ($c \in R$) is a symplectic similitude of
multiplier $c$. -/
theorem isSymplecticSimilitude_siegelDiag (c : R) :
    IsSymplecticSimilitude l R c (siegelDiag l c) := by
  rw [isSymplecticSimilitude_iff, siegelDiag_transpose, siegelDiag_def, J, fromBlocks_multiply,
    fromBlocks_multiply]; ext (i | i) (j | j) <;> simp

/-- Transposed identity $(D_c)^{\mathsf{T}} J D_c = c \cdot J$ for `D_c = siegelDiag l c`. -/
theorem siegelDiag_transpose_mul_J_mul (c : R) :
    (siegelDiag l c)ᵀ * J l R * siegelDiag l c = c • J l R := by
  simpa only [isSymplecticSimilitude_iff, siegelDiag_transpose] using
    isSymplecticSimilitude_siegelDiag (l := l) c

end Fintype

end SiegelDiag

section UnitMultiplier

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- For $u \in R^\times$, $A$ is a symplectic similitude of multiplier $u$ if and only if
$\mathrm{siegelDiag}(l, u^{-1}) \cdot A \in \mathrm{Sp}(l \oplus l, R)$. -/
theorem isSymplecticSimilitude_unit_iff_siegelDiag_mul_mem {u : Rˣ}
    {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    IsSymplecticSimilitude l R (u : R) A ↔ siegelDiag l (↑u⁻¹ : R) * A ∈ symplecticGroup l R := by
  rw [← isSymplecticSimilitude_one_iff]
  refine ⟨fun hA ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Units.inv_mul] using (isSymplecticSimilitude_siegelDiag (l := l) (↑u⁻¹ : R)).mul hA
  · simpa only [mul_one, ← Matrix.mul_assoc, siegelDiag_mul, Units.mul_inv, siegelDiag_one,
      Matrix.one_mul] using (isSymplecticSimilitude_siegelDiag (l := l) (u : R)).mul h

/-- Right-inverse identity $A \cdot (u^{-1} (-J A^{\mathsf{T}} J)) = 1$ for a symplectic
similitude $A$ of unit multiplier $u \in R^\times$. -/
theorem IsSymplecticSimilitude.mul_inv_smul_neg_J_mul_transpose_mul_J {u : Rˣ}
    {A : Matrix (l ⊕ l) (l ⊕ l) R} (hA : IsSymplecticSimilitude l R (u : R) A) :
    A * ((↑u⁻¹ : R) • ((-J l R) * Aᵀ * J l R)) = 1 := by
  calc
    A * ((↑u⁻¹ : R) • ((-J l R) * Aᵀ * J l R))
      = (↑u⁻¹ : R) • (-(A * J l R * Aᵀ) * J l R) := by
          simp only [Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = (↑u⁻¹ : R) • (-((u : R) • J l R) * J l R) := by rw [isSymplecticSimilitude_iff.mp hA]
    _ = ((↑u⁻¹ : R) * (u : R)) • (-(J l R * J l R)) := by
          simp only [Matrix.neg_mul, Matrix.smul_mul, smul_neg, smul_smul]
    _ = 1 := by rw [Units.inv_mul, J_squared, neg_neg, one_smul]

/-- Left-inverse identity $(u^{-1} (-J A^{\mathsf{T}} J)) \cdot A = 1$ for a symplectic
similitude $A$ of unit multiplier $u \in R^\times$. -/
theorem IsSymplecticSimilitude.inv_smul_neg_J_mul_transpose_mul_J_mul {u : Rˣ}
    {A : Matrix (l ⊕ l) (l ⊕ l) R} (hA : IsSymplecticSimilitude l R (u : R) A) :
    ((↑u⁻¹ : R) • ((-J l R) * Aᵀ * J l R)) * A = 1 :=
  mul_eq_one_comm.mp hA.mul_inv_smul_neg_J_mul_transpose_mul_J

/-- Explicit nonsingular inverse formula $A^{-1} = u^{-1} (-J A^{\mathsf{T}} J)$ for a symplectic
similitude $A$ of unit multiplier $u \in R^\times$. -/
theorem IsSymplecticSimilitude.inv_eq {u : Rˣ} {A : Matrix (l ⊕ l) (l ⊕ l) R}
    (hA : IsSymplecticSimilitude l R (u : R) A) : A⁻¹ = (↑u⁻¹ : R) • ((-J l R) * Aᵀ * J l R) :=
  inv_eq_left_inv hA.inv_smul_neg_J_mul_transpose_mul_J_mul

private lemma transpose_mul_J_mul_of_isSymplecticSimilitude {u : Rˣ}
    {A : Matrix (l ⊕ l) (l ⊕ l) R} (hA : IsSymplecticSimilitude l R (u : R) A) :
    Aᵀ * J l R * A = (u : R) • J l R := by
  have hleft := congrArg (fun X ↦ (u : R) • (J l R * X))
    hA.inv_smul_neg_J_mul_transpose_mul_J_mul
  rw [Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv,
    one_smul] at hleft
  have hJ : J l R * ((-J l R) * Aᵀ * J l R * A) = Aᵀ * J l R * A := by
    calc
      J l R * ((-J l R) * Aᵀ * J l R * A)
        = (J l R * (-J l R)) * (Aᵀ * J l R * A) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * J l R * A := by rw [J_mul_neg_J, Matrix.one_mul]
  rwa [hJ] at hleft

/-- For $u \in R^\times$, $A J A^{\mathsf{T}} = u \cdot J \iff A^{\mathsf{T}} J A = u \cdot J$. -/
theorem isSymplecticSimilitude_unit_iff_transpose {u : Rˣ} {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    IsSymplecticSimilitude l R (u : R) A ↔ Aᵀ * J l R * A = (u : R) • J l R := by
  refine ⟨transpose_mul_J_mul_of_isSymplecticSimilitude, fun h ↦ ?_⟩
  have hAt : IsSymplecticSimilitude l R (u : R) Aᵀ := by
    rwa [isSymplecticSimilitude_iff, transpose_transpose]
  simpa only [isSymplecticSimilitude_iff, transpose_transpose] using
    transpose_mul_J_mul_of_isSymplecticSimilitude hAt

/-- If $M \in \mathrm{GL}_{l \oplus l}(R)$ is a symplectic similitude of unit multiplier
$u \in R^\times$, then $M^{-1}$ is a symplectic similitude of multiplier $u^{-1}$. -/
theorem IsSymplecticSimilitude.units_inv {M : GL (l ⊕ l) R} {u : Rˣ}
    (hM : IsSymplecticSimilitude l R (u : R) (M : Matrix (l ⊕ l) (l ⊕ l) R)) :
    IsSymplecticSimilitude l R (↑u⁻¹ : R) ((M⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) := by
  rw [isSymplecticSimilitude_iff]
  set A : Matrix (l ⊕ l) (l ⊕ l) R := (M : Matrix (l ⊕ l) (l ⊕ l) R)
  set B : Matrix (l ⊕ l) (l ⊕ l) R := ((M⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)
  have hBA : B * A = 1 := Units.inv_mul M
  calc
    B * J l R * Bᵀ = (↑u⁻¹ : R) • ((u : R) • (B * J l R * Bᵀ)) := by
      rw [smul_smul, Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : R) • (B * ((u : R) • J l R) * Bᵀ) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = (↑u⁻¹ : R) • (B * (A * J l R * Aᵀ) * Bᵀ) := by rw [isSymplecticSimilitude_iff.mp hM]
    _ = (↑u⁻¹ : R) • ((B * A) * J l R * (B * A)ᵀ) := by
      simp only [transpose_mul, Matrix.mul_assoc]
    _ = (↑u⁻¹ : R) • J l R := by rw [hBA, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- A symplectic similitude $A$ of unit multiplier $u \in R^\times$ has $\det(A) = u^{|l|}$. -/
theorem IsSymplecticSimilitude.det_eq_pow {u : Rˣ} {A : Matrix (l ⊕ l) (l ⊕ l) R}
    (hA : IsSymplecticSimilitude l R (u : R) A) : A.det = (u : R) ^ Fintype.card l := by
  have hS : siegelDiag l (↑u⁻¹ : R) * A ∈ symplecticGroup l R :=
    isSymplecticSimilitude_unit_iff_siegelDiag_mul_mem.mp hA
  have hfact : A = siegelDiag l (u : R) * (siegelDiag l (↑u⁻¹ : R) * A) := by
    rw [← Matrix.mul_assoc, siegelDiag_mul, Units.mul_inv, siegelDiag_one, Matrix.one_mul]
  rw [congrArg Matrix.det hfact, det_mul, det_siegelDiag, SymplecticGroup.det_eq_one hS, mul_one]

/-- Every symplectic similitude $A$ of unit multiplier $u \in R^\times$ has unit determinant. -/
theorem IsSymplecticSimilitude.isUnit_det {u : Rˣ} {A : Matrix (l ⊕ l) (l ⊕ l) R}
    (hA : IsSymplecticSimilitude l R (u : R) A) : IsUnit A.det := hA.det_eq_pow ▸ u.isUnit.pow _

end UnitMultiplier

section Witnesses

/-- Negative witness on the nontrivial ring $\mathbb{Z}$: scaling only the `(Sum.inl 0)` coordinate
by $2$ in `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ` is not a symplectic similitude for any
multiplier $c \in \mathbb{Z}$. -/
theorem not_isSymplecticSimilitude_int_diag (c : ℤ) :
    ¬ IsSymplecticSimilitude (Fin 2) ℤ c
        (Matrix.diagonal fun x : Fin 2 ⊕ Fin 2 ↦ if x = Sum.inl 0 then 2 else 1) := by
  intro h
  have h0 := h.entry_inr_inl 0
  have h1 := h.entry_inr_inl 1
  have hc0 :
      ((Matrix.diagonal fun x : Fin 2 ⊕ Fin 2 ↦ if x = Sum.inl 0 then (2 : ℤ) else 1) *
          J (Fin 2) ℤ *
        (Matrix.diagonal fun x : Fin 2 ⊕ Fin 2 ↦ if x = Sum.inl 0 then (2 : ℤ) else 1)ᵀ)
        (Sum.inr 0) (Sum.inl 0) = 2 := by
    simp [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hc1 :
      ((Matrix.diagonal fun x : Fin 2 ⊕ Fin 2 ↦ if x = Sum.inl 0 then (2 : ℤ) else 1) *
          J (Fin 2) ℤ *
        (Matrix.diagonal fun x : Fin 2 ⊕ Fin 2 ↦ if x = Sum.inl 0 then (2 : ℤ) else 1)ᵀ)
        (Sum.inr 1) (Sum.inl 1) = 1 := by
    simp [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hc0] at h0
  rw [hc1] at h1
  omega

/-- Non-vacuity and non-tautology witnesses for `PaperLib.SymplecticMatrix.IsSymplecticSimilitude`
on the nontrivial ring $\mathbb{Z}$: `PaperLib.SymplecticMatrix.siegelDiag (Fin 2) 2` is a
symplectic similitude of multiplier $2$, whereas scaling only the `Sum.inl 0` coordinate by $2$ is
not a symplectic similitude for any multiplier. -/
theorem exists_isSymplecticSimilitude_and_not_isSymplecticSimilitude_int :
    (∃ (c : ℤ) (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ),
        IsSymplecticSimilitude (Fin 2) ℤ c A) ∧
      (∃ A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ,
        ∀ c : ℤ, ¬ IsSymplecticSimilitude (Fin 2) ℤ c A) :=
  ⟨⟨2, siegelDiag (Fin 2) 2, isSymplecticSimilitude_siegelDiag 2⟩,
    ⟨Matrix.diagonal fun x : Fin 2 ⊕ Fin 2 ↦ if x = Sum.inl 0 then 2 else 1,
      not_isSymplecticSimilitude_int_diag⟩⟩

end Witnesses

end SymplecticMatrix

open Matrix Set Topology
open SymplecticMatrix
open TauCeti (GLSymplectic)

/-- The **general symplectic group** $\mathrm{GSp}(l \oplus l, R) \le \mathrm{GL}_{l \oplus l}(R)$
of invertible matrices $M$ admitting $u \in R^\times$ with $M J M^{\mathsf{T}} = u \cdot J$. -/
@[expose] def GLGeneralSymplectic (l : Type*) [DecidableEq l] [Fintype l] (R : Type*) [CommRing R] :
    Subgroup (GL (l ⊕ l) R) where
  carrier :=
    {M | ∃ u : Rˣ, IsSymplecticSimilitude l R (u : R) (M : Matrix (l ⊕ l) (l ⊕ l) R)}
  mul_mem' := fun ⟨ua, ha⟩ ⟨ub, hb⟩ ↦
    ⟨ua * ub, by simpa only [Units.val_mul] using ha.mul hb⟩
  one_mem' := ⟨1, by simpa only [Units.val_one] using IsSymplecticSimilitude.one⟩
  inv_mem' := fun ⟨u, hM⟩ ↦ ⟨u⁻¹, hM.units_inv⟩

namespace GLGeneralSymplectic

section Membership

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- Membership in `GLGeneralSymplectic` via $\exists u \in R^\times,\; M J M^{\mathsf{T}} = u J$. -/
theorem mem_iff {M : GL (l ⊕ l) R} : M ∈ GLGeneralSymplectic l R ↔
    ∃ u : Rˣ, IsSymplecticSimilitude l R (u : R) (M : Matrix (l ⊕ l) (l ⊕ l) R) := Iff.rfl

/-- Membership in `GLGeneralSymplectic` via $\exists u \in R^\times,\; M^{\mathsf{T}} J M = u J$. -/
theorem mem_iff' {M : GL (l ⊕ l) R} : M ∈ GLGeneralSymplectic l R ↔
    ∃ u : Rˣ, (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R) =
      (u : R) • J l R := by
  simp only [mem_iff, isSymplecticSimilitude_unit_iff_transpose]

/-- `TauCeti.GLSymplectic` is contained in `PaperLib.GLGeneralSymplectic` as the subgroup of
elements of multiplier $1$. -/
theorem le_of_GLSymplectic : GLSymplectic l R ≤ GLGeneralSymplectic l R := fun _ hM ↦
  ⟨1, by simpa only [Units.val_one, isSymplecticSimilitude_one_iff] using
    GLSymplectic.mem_iff_mem_symplecticGroup.mp hM⟩

/-- When $l$ is empty, `TauCeti.GLSymplectic l R` is the full group `GL (l ⊕ l) R`. -/
theorem GLSymplectic_eq_top_of_isEmpty [IsEmpty l] : GLSymplectic l R = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ GLSymplectic.mem_iff.mpr (Matrix.ext fun x ↦ isEmptyElim x)

/-- When $l$ is empty, `PaperLib.GLGeneralSymplectic l R` is the full group `GL (l ⊕ l) R`. -/
theorem eq_top_of_isEmpty [IsEmpty l] : GLGeneralSymplectic l R = ⊤ :=
  eq_top_iff.mpr (GLSymplectic_eq_top_of_isEmpty (l := l) (R := R) ▸ le_of_GLSymplectic)

end Membership

section SiegelSection

/-- The Siegel diagonal unit $\mathrm{diag}(u \cdot I_l, I_l) \in \mathrm{GL}_{l \oplus l}(R)$
associated with $u \in R^\times$. -/
@[expose] def siegelUnit (l : Type*) [DecidableEq l] [Fintype l] {R : Type*} [CommRing R] (u : Rˣ) :
    GL (l ⊕ l) R where
  val := siegelDiag l (u : R)
  inv := siegelDiag l (↑u⁻¹ : R)
  val_inv := by rw [siegelDiag_mul, Units.mul_inv, siegelDiag_one]
  inv_val := by rw [siegelDiag_mul, Units.inv_mul, siegelDiag_one]

section SiegelUnitLemmas

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- Definitional equality unfolding `PaperLib.GLGeneralSymplectic.siegelUnit`. -/
theorem siegelUnit_def (u : Rˣ) : siegelUnit l u =
    ⟨siegelDiag l (u : R), siegelDiag l (↑u⁻¹ : R),
      by rw [siegelDiag_mul, Units.mul_inv, siegelDiag_one],
      by rw [siegelDiag_mul, Units.inv_mul, siegelDiag_one]⟩ := rfl

/-- The underlying matrix of `siegelUnit l u` is `SymplecticMatrix.siegelDiag l (u : R)`. -/
@[simp, grind =]
theorem coe_siegelUnit (u : Rˣ) :
    (siegelUnit l u : Matrix (l ⊕ l) (l ⊕ l) R) = SymplecticMatrix.siegelDiag l (u : R) := rfl

/-- The underlying matrix of `(siegelUnit l u)⁻¹` is `SymplecticMatrix.siegelDiag l (↑u⁻¹ : R)`. -/
@[simp, grind =]
theorem coe_siegelUnit_inv (u : Rˣ) :
    (((siegelUnit l u)⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      SymplecticMatrix.siegelDiag l (↑u⁻¹ : R) := rfl

/-- Every Siegel diagonal unit lies in `PaperLib.GLGeneralSymplectic l R`. -/
theorem siegelUnit_mem (u : Rˣ) : siegelUnit l u ∈ GLGeneralSymplectic l R :=
  ⟨u, SymplecticMatrix.isSymplecticSimilitude_siegelDiag (u : R)⟩

end SiegelUnitLemmas

/-- The canonical multiplicative section $s : R^\times \to \mathrm{GSp}(l \oplus l, R)$ sending
$u \in R^\times$ to $\mathrm{diag}(u \cdot I_l, I_l)$. -/
@[expose] def siegelSection (l : Type*) [DecidableEq l] [Fintype l] (R : Type*) [CommRing R] :
    Rˣ →* GLGeneralSymplectic l R where
  toFun u := ⟨siegelUnit l u, siegelUnit_mem u⟩
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' _ _ := Subtype.ext (Units.ext (by simp))

section SiegelSectionLemmas

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- Definitional equality unfolding `PaperLib.GLGeneralSymplectic.siegelSection`. -/
theorem siegelSection_def (u : Rˣ) :
    siegelSection l R u = ⟨siegelUnit l u, siegelUnit_mem u⟩ := rfl

/-- Coercing `siegelSection l R u` to `GL (l ⊕ l) R` recovers `siegelUnit l u`. -/
@[simp, grind =]
theorem coe_siegelSection (u : Rˣ) : (siegelSection l R u : GL (l ⊕ l) R) = siegelUnit l u := rfl

/-- The underlying matrix of `siegelSection l R u` is `SymplecticMatrix.siegelDiag l (u : R)`. -/
@[simp]
theorem coe_matrix_siegelSection (u : Rˣ) :
    ((siegelSection l R u : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      SymplecticMatrix.siegelDiag l (u : R) := rfl

end SiegelSectionLemmas

end SiegelSection

section Multiplier

/-- For nonempty $l$, the **similitude multiplier character** $\mu : \mathrm{GSp}(l \oplus l, R) \to
R^\times$ assigning to $M$ the unique $u \in R^\times$ with $M J M^{\mathsf{T}} = u \cdot J$. -/
@[expose] noncomputable def multiplier (l : Type*) [DecidableEq l] [Fintype l] [Nonempty l]
    (R : Type*) [CommRing R] : GLGeneralSymplectic l R →* Rˣ where
  toFun M := Classical.choose M.2
  map_one' :=
    Units.ext ((Classical.choose_spec (1 : GLGeneralSymplectic l R).2).eq_of_nonempty
      SymplecticMatrix.IsSymplecticSimilitude.one)
  map_mul' M N :=
    Units.ext ((Classical.choose_spec (M * N).2).eq_of_nonempty
      ((Classical.choose_spec M.2).mul (Classical.choose_spec N.2)))

section Nonempty

variable {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l] {R : Type*} [CommRing R]

/-- Definitional equality unfolding `PaperLib.GLGeneralSymplectic.multiplier`. -/
theorem multiplier_def (M : GLGeneralSymplectic l R) :
    multiplier l R M = Classical.choose M.2 := rfl

/-- Every $M \in \mathrm{GSp}(l \oplus l, R)$ has similitude multiplier `multiplier l R M`. -/
theorem isSymplecticSimilitude_multiplier (M : GLGeneralSymplectic l R) :
    SymplecticMatrix.IsSymplecticSimilitude l R (multiplier l R M : R)
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) := Classical.choose_spec M.2

/-- Defining equation $M J M^{\mathsf{T}} = \mu(M) \cdot J$ on $\mathrm{GSp}(l \oplus l, R)$. -/
theorem mul_J_mul_transpose_eq_multiplier (M : GLGeneralSymplectic l R) :
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = (multiplier l R M : R) • J l R :=
  isSymplecticSimilitude_multiplier M

/-- Transposed equation $M^{\mathsf{T}} J M = \mu(M) \cdot J$ on $\mathrm{GSp}(l \oplus l, R)$. -/
theorem transpose_mul_J_mul_eq_multiplier (M : GLGeneralSymplectic l R) :
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * J l R *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) = (multiplier l R M : R) • J l R :=
  SymplecticMatrix.isSymplecticSimilitude_unit_iff_transpose.mp
    (isSymplecticSimilitude_multiplier M)

/-- Entry formula expressing `(multiplier l R M : R)` as the `(Sum.inr i, Sum.inl i)` entry of
$M J M^{\mathsf{T}}$. -/
theorem coe_multiplier_eq_entry (M : GLGeneralSymplectic l R) (i : l) :
    (multiplier l R M : R) =
      (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ) (Sum.inr i) (Sum.inl i) :=
  ((isSymplecticSimilitude_multiplier M).entry_inr_inl i).symm

/-- Entry formula expressing `(↑(multiplier l R M)⁻¹ : R)` as the `(Sum.inr i, Sum.inl i)` entry
of $M^{-1} J (M^{-1})^{\mathsf{T}}$. -/
theorem coe_inv_multiplier_eq_entry (M : GLGeneralSymplectic l R) (i : l) :
    (↑(multiplier l R M)⁻¹ : R) =
      ((((M : GL (l ⊕ l) R)⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R *
        ((((M : GL (l ⊕ l) R)⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ))
        (Sum.inr i) (Sum.inl i) := by
  rw [← map_inv, coe_multiplier_eq_entry M⁻¹ i, Subgroup.coe_inv]

/-- `multiplier l R M = u` holds if and only if $M$ has similitude multiplier $u$. -/
@[simp]
theorem multiplier_eq_iff {M : GLGeneralSymplectic l R} {u : Rˣ} : multiplier l R M = u ↔
    SymplecticMatrix.IsSymplecticSimilitude l R (u : R)
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) :=
  ⟨fun h ↦ h ▸ isSymplecticSimilitude_multiplier M,
    fun hu ↦ Units.ext ((isSymplecticSimilitude_multiplier M).eq_of_nonempty hu)⟩

/-- Evaluating `multiplier` on `siegelSection l R u` recovers $u$. -/
@[simp, grind =]
theorem multiplier_siegelSection (u : Rˣ) : multiplier l R (siegelSection l R u) = u := by
  rw [multiplier_eq_iff, coe_matrix_siegelSection]
  exact SymplecticMatrix.isSymplecticSimilitude_siegelDiag _

/-- The Siegel section splits the multiplier character: $\mu \circ s = \mathrm{id}_{R^\times}$. -/
theorem multiplier_comp_siegelSection :
    (multiplier l R).comp (siegelSection l R) = MonoidHom.id Rˣ :=
  MonoidHom.ext multiplier_siegelSection

/-- When $l$ is nonempty, $\mu : \mathrm{GSp}(l \oplus l, R) \to R^\times$ is surjective. -/
theorem surjective_multiplier : Function.Surjective (multiplier l R) :=
  Function.RightInverse.surjective multiplier_siegelSection

/-- When $l$ is nonempty, $s : R^\times \to \mathrm{GSp}(l \oplus l, R)$ is injective. -/
theorem injective_siegelSection : Function.Injective (siegelSection l R) :=
  Function.LeftInverse.injective multiplier_siegelSection

/-- An element of $\mathrm{GSp}(l \oplus l, R)$ lies in `TauCeti.GLSymplectic l R` if and only if
its multiplier is $1$. -/
@[grind =]
theorem mem_GLSymplectic_iff_multiplier_eq_one {M : GLGeneralSymplectic l R} :
    (M : GL (l ⊕ l) R) ∈ GLSymplectic l R ↔ multiplier l R M = 1 := by simp

/-- The kernel of $\mu : \mathrm{GSp}(l \oplus l, R) \to R^\times$ is
`(GLSymplectic l R).subgroupOf (GLGeneralSymplectic l R)`. -/
theorem ker_multiplier :
    (multiplier l R).ker = (GLSymplectic l R).subgroupOf (GLGeneralSymplectic l R) := by
  ext M; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_GLSymplectic_iff_multiplier_eq_one]

/-- Semidirect factorization: `(siegelSection l R (multiplier l R M))⁻¹ * M` lies in
`TauCeti.GLSymplectic l R`. -/
theorem siegelSection_inv_mul_mem_GLSymplectic (M : GLGeneralSymplectic l R) :
    (((siegelSection l R (multiplier l R M))⁻¹ * M : GLGeneralSymplectic l R) : GL (l ⊕ l) R) ∈
      GLSymplectic l R := by
  rw [mem_GLSymplectic_iff_multiplier_eq_one, map_mul, map_inv, multiplier_siegelSection,
    inv_mul_cancel]

/-- Over nonempty $l$, $s_l(v) \cdot N = M$ in $\mathrm{GSp}(l \oplus l, R)$ holds iff
$v = \mu(M)$ and $N = s_l(\mu(M))^{-1} M \in \mathrm{Sp}(l \oplus l, R)$. -/
theorem siegelSection_mul_inclusion_eq_iff {M : GLGeneralSymplectic l R} {v : Rˣ}
    {N : GLSymplectic l R} :
    siegelSection l R v * Subgroup.inclusion le_of_GLSymplectic N = M ↔
      v = multiplier l R M ∧
        N = ⟨((siegelSection l R (multiplier l R M))⁻¹ * M : GLGeneralSymplectic l R),
          siegelSection_inv_mul_mem_GLSymplectic M⟩ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hv : v = multiplier l R M := by
      have hμ := congrArg (multiplier l R) h
      have hN : multiplier l R (Subgroup.inclusion le_of_GLSymplectic N) = 1 :=
        mem_GLSymplectic_iff_multiplier_eq_one.mp N.2
      rwa [map_mul, multiplier_siegelSection, hN, mul_one] at hμ
    subst hv
    exact ⟨rfl, Subtype.ext (congrArg Subtype.val (inv_mul_eq_iff_eq_mul.mpr h.symm)).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact mul_inv_cancel_left (siegelSection l R (multiplier l R M)) M

/-- Every $M \in \mathrm{GSp}(l \oplus l, R)$ over nonempty $l$ decomposes uniquely as
$s_l(v) \cdot N$ with $(v, N) \in R^\times \times \mathrm{Sp}(l \oplus l, R)$. -/
theorem existsUnique_siegelSection_mul_inclusion_eq (M : GLGeneralSymplectic l R) :
    ∃! p : Rˣ × GLSymplectic l R,
      siegelSection l R p.1 * Subgroup.inclusion le_of_GLSymplectic p.2 = M := by
  refine ⟨(multiplier l R M, ⟨((siegelSection l R (multiplier l R M))⁻¹ * M :
      GLGeneralSymplectic l R), siegelSection_inv_mul_mem_GLSymplectic M⟩),
    siegelSection_mul_inclusion_eq_iff.mpr ⟨rfl, rfl⟩, fun ⟨v, N⟩ hp ↦ ?_⟩
  exact Prod.ext (siegelSection_mul_inclusion_eq_iff.mp hp).1
    (siegelSection_mul_inclusion_eq_iff.mp hp).2

/-- Unit determinant formula $\det(M) = \mu(M)^{|l|}$ in $R^\times$. -/
theorem det_eq_multiplier_pow (M : GLGeneralSymplectic l R) :
    Matrix.GeneralLinearGroup.det (M : GL (l ⊕ l) R) = multiplier l R M ^ Fintype.card l := by
  ext; rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_pow_eq_pow_val]
  exact (isSymplecticSimilitude_multiplier M).det_eq_pow

end Nonempty

/-- For every finite index type $l$, `TauCeti.GLSymplectic l R` is normal inside
`PaperLib.GLGeneralSymplectic l R`. -/
theorem normal_GLSymplectic_subgroupOf {l : Type*} [DecidableEq l] [Fintype l]
    {R : Type*} [CommRing R] :
    ((GLSymplectic l R).subgroupOf (GLGeneralSymplectic l R)).Normal := by
  by_cases h : Nonempty l
  · rw [← ker_multiplier]; exact MonoidHom.normal_ker _
  · have : IsEmpty l := not_nonempty_iff.mp h
    rw [GLSymplectic_eq_top_of_isEmpty, Subgroup.top_subgroupOf]; infer_instance

end Multiplier

section Map

variable {l : Type*} [DecidableEq l] [Fintype l] {R S : Type*} [CommRing R] [CommRing S]

/-- A ring homomorphism $f : R \to+* S$ maps `PaperLib.GLGeneralSymplectic l R` into
`PaperLib.GLGeneralSymplectic l S`. -/
theorem map_mem (f : R →+* S) {M : GL (l ⊕ l) R} (hM : M ∈ GLGeneralSymplectic l R) :
    Matrix.GeneralLinearGroup.map f M ∈ GLGeneralSymplectic l S := by
  obtain ⟨u, hu⟩ := hM
  have hcoe : (Matrix.GeneralLinearGroup.map f M : Matrix (l ⊕ l) (l ⊕ l) S) =
      (M : Matrix (l ⊕ l) (l ⊕ l) R).map f := by ext i j; simp
  refine ⟨Units.map f.toMonoidHom u, ?_⟩
  rw [Units.coe_map, hcoe]; exact hu.map f

/-- Group homomorphism $\mathrm{GSp}(l \oplus l, R) \to \mathrm{GSp}(l \oplus l, S)$ induced by a
ring homomorphism $f : R \to+* S$. -/
@[expose] def map (f : R →+* S) : GLGeneralSymplectic l R →* GLGeneralSymplectic l S where
  toFun M := ⟨Matrix.GeneralLinearGroup.map f M, map_mem f M.2⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map f))
  map_mul' M N := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map f) M.1 N.1)

/-- Definitional equality unfolding `PaperLib.GLGeneralSymplectic.map`. -/
theorem map_def (f : R →+* S) (M : GLGeneralSymplectic l R) :
    map f M = ⟨Matrix.GeneralLinearGroup.map f M, map_mem f M.2⟩ := rfl

/-- Coercing `GLGeneralSymplectic.map f M` to `GL (l ⊕ l) S` agrees with
`Matrix.GeneralLinearGroup.map f`. -/
@[simp, grind =]
theorem coe_map (f : R →+* S) (M : GLGeneralSymplectic l R) :
    (map f M : GL (l ⊕ l) S) = Matrix.GeneralLinearGroup.map f (M : GL (l ⊕ l) R) := rfl

/-- Applying `GLGeneralSymplectic.map` to `RingHom.id R` yields the identity homomorphism. -/
@[simp]
theorem map_id : map (l := l) (RingHom.id R) = MonoidHom.id (GLGeneralSymplectic l R) :=
  MonoidHom.ext fun _ ↦ Subtype.ext (Matrix.GeneralLinearGroup.ext fun _ _ ↦ by simp)

/-- `GLGeneralSymplectic.map` is covariant with respect to ring-homomorphism composition. -/
@[simp]
theorem map_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) :
    map (l := l) (g.comp f) = (map g).comp (map f) :=
  MonoidHom.ext fun _ ↦ Subtype.ext (Matrix.GeneralLinearGroup.ext fun _ _ ↦ by simp)

/-- `GLGeneralSymplectic.map` extends `TauCeti.GLSymplectic.map` along subgroup inclusion. -/
@[simp, grind =]
theorem map_inclusion_le_of_GLSymplectic (f : R →+* S) (N : GLSymplectic l R) :
    map f (Subgroup.inclusion le_of_GLSymplectic N) =
      Subgroup.inclusion le_of_GLSymplectic (GLSymplectic.map l f N) :=
  Subtype.ext (by simp only [coe_map, Subgroup.coe_inclusion, GLSymplectic.coe_map])

/-- Homomorphism identity expressing that `PaperLib.GLGeneralSymplectic.map` extends
`TauCeti.GLSymplectic.map`. -/
theorem map_comp_inclusion_le_of_GLSymplectic (f : R →+* S) :
    (map (l := l) f).comp (Subgroup.inclusion le_of_GLSymplectic) =
      (Subgroup.inclusion le_of_GLSymplectic).comp (GLSymplectic.map l f) :=
  MonoidHom.ext (map_inclusion_le_of_GLSymplectic f)

/-- Ring functoriality commutes with `PaperLib.GLGeneralSymplectic.siegelSection`. -/
@[simp, grind =]
theorem map_siegelSection (f : R →+* S) (u : Rˣ) :
    map f (siegelSection l R u) = siegelSection l S (Units.map f.toMonoidHom u) :=
  Subtype.ext (Units.ext (by simp))

/-- Ring functoriality is compatible with `PaperLib.GLGeneralSymplectic.multiplier`. -/
@[simp, grind =]
theorem multiplier_map [Nonempty l] (f : R →+* S) (M : GLGeneralSymplectic l R) :
    multiplier l S (map f M) = Units.map f.toMonoidHom (multiplier l R M) := by
  have hcoe : ((map f M : GL (l ⊕ l) S) : Matrix (l ⊕ l) (l ⊕ l) S) =
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).map f := by ext i j; simp
  rw [multiplier_eq_iff, Units.coe_map, hcoe]; exact (isSymplecticSimilitude_multiplier M).map f

end Map

section Witnesses

/-- Element $\mathrm{diag}(2, 1) \in \mathrm{GSp}_2(\mathbb{Z}/5\mathbb{Z})$ of multiplier $2$. -/
@[expose] def zmodFiveSiegelTwo : GLGeneralSymplectic (Fin 1) (ZMod 5) :=
  siegelSection (Fin 1) (ZMod 5) ⟨2, 3, by decide, by decide⟩

/-- The similitude multiplier of `zmodFiveSiegelTwo` in $(\mathbb{Z}/5\mathbb{Z})^\times$ is $2$. -/
@[simp]
theorem multiplier_zmodFiveSiegelTwo :
    multiplier (Fin 1) (ZMod 5) zmodFiveSiegelTwo = ⟨2, 3, by decide, by decide⟩ :=
  multiplier_siegelSection _

/-- `zmodFiveSiegelTwo` lies in $\mathrm{GSp}_2(\mathbb{Z}/5\mathbb{Z}) \setminus
\mathrm{Sp}_2(\mathbb{Z}/5\mathbb{Z})$. -/
theorem zmodFiveSiegelTwo_not_mem_GLSymplectic :
    (zmodFiveSiegelTwo : GL (Fin 1 ⊕ Fin 1) (ZMod 5)) ∉ GLSymplectic (Fin 1) (ZMod 5) := by
  rw [mem_GLSymplectic_iff_multiplier_eq_one, multiplier_zmodFiveSiegelTwo]; decide

/-- Strict inclusion `GLSymplectic (Fin 1) (ZMod 5) < GLGeneralSymplectic (Fin 1) (ZMod 5)`. -/
theorem GLSymplectic_lt_zmodFive :
    GLSymplectic (Fin 1) (ZMod 5) < GLGeneralSymplectic (Fin 1) (ZMod 5) :=
  lt_of_le_of_ne le_of_GLSymplectic fun h ↦
    zmodFiveSiegelTwo_not_mem_GLSymplectic (h.symm ▸ zmodFiveSiegelTwo.2)

/-- Diagonal unit in $\mathrm{GL}(\mathrm{Fin}\, 2 \oplus \mathrm{Fin}\, 2, \mathbb{Q})$ scaling
`Sum.inl 0` by $2$ and fixing all remaining coordinates. -/
@[expose] def ratDiagScaleInlZero : GL (Fin 2 ⊕ Fin 2) ℚ where
  val := Matrix.diagonal fun x ↦ if x = Sum.inl 0 then 2 else 1
  inv := Matrix.diagonal fun x ↦ if x = Sum.inl 0 then (2⁻¹ : ℚ) else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext x; split_ifs <;> norm_num
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext x; split_ifs <;> norm_num

/-- `ratDiagScaleInlZero` lies outside `PaperLib.GLGeneralSymplectic (Fin 2) ℚ`. -/
theorem ratDiagScaleInlZero_not_mem : ratDiagScaleInlZero ∉ GLGeneralSymplectic (Fin 2) ℚ := by
  rintro ⟨u, hu⟩
  have h0 := hu.entry_inr_inl 0; have h1 := hu.entry_inr_inl 1
  have hc0 :
      ((ratDiagScaleInlZero : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) * J (Fin 2) ℚ *
        (ratDiagScaleInlZero : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ)ᵀ)
        (Sum.inr 0) (Sum.inl 0) = 2 := by
    simp [ratDiagScaleInlZero, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hc1 :
      ((ratDiagScaleInlZero : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) * J (Fin 2) ℚ *
        (ratDiagScaleInlZero : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ)ᵀ)
        (Sum.inr 1) (Sum.inl 1) = 1 := by
    simp [ratDiagScaleInlZero, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have htwo_eq_one : (2 : ℚ) = 1 := by rw [← hc0, h0, ← h1, hc1]
  norm_num at htwo_eq_one

/-- Strict subgroup inclusion $\mathrm{GSp}_4(\mathbb{Q}) < \top$ in `GL (Fin 2 ⊕ Fin 2) ℚ`. -/
theorem lt_top_rat_finTwo : GLGeneralSymplectic (Fin 2) ℚ < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦ ratDiagScaleInlZero_not_mem (h ▸ Subgroup.mem_top _)

end Witnesses

end GLGeneralSymplectic

end PaperLib

namespace PaperLib

section TopologicalInstances

open Matrix Set Topology

namespace SymplecticMatrix

/-- Matrices over a `T₁` topological space form a `T₁` space in the entrywise product topology. -/
scoped instance instT1Space {m n R : Type*} [TopologicalSpace R] [T1Space R] :
    T1Space (Matrix m n R) := inferInstanceAs (T1Space (m → n → R))

/-- Matrices over a compact space form a compact space in the entrywise product topology. -/
scoped instance instCompactSpace {m n R : Type*} [TopologicalSpace R] [CompactSpace R] :
    CompactSpace (Matrix m n R) := inferInstanceAs (CompactSpace (m → n → R))

/-- Matrices over a totally disconnected space form a totally disconnected space. -/
scoped instance instTotallyDisconnectedSpace {m n R : Type*} [TopologicalSpace R]
    [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (Matrix m n R) :=
  inferInstanceAs (TotallyDisconnectedSpace (m → n → R))

/-- The multiplicative opposite of a totally disconnected space is totally disconnected. -/
scoped instance instTotallyDisconnectedSpaceMulOpposite {α : Type*} [TopologicalSpace α]
    [TotallyDisconnectedSpace α] : TotallyDisconnectedSpace αᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The unit group of a topological monoid over a totally disconnected space is totally
disconnected via `Units.isEmbedding_embedProduct`. -/
scoped instance instTotallyDisconnectedSpaceUnits {M : Type*} [Monoid M] [TopologicalSpace M]
    [TotallyDisconnectedSpace M] : TotallyDisconnectedSpace Mˣ :=
  Units.isEmbedding_embedProduct.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

end SymplecticMatrix

section GLSpaces

open scoped SymplecticMatrix

/-- Over a compact `T₁` topological commutative ring $R$, `GL n R` is compact. -/
theorem GeneralLinearGroup.compactSpace (n : Type*) [DecidableEq n] [Fintype n]
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T1Space R] : CompactSpace (GL n R) := inferInstance

/-- `GL n R` is totally disconnected over a totally disconnected commutative ring $R$. -/
theorem GeneralLinearGroup.totallyDisconnectedSpace (n : Type*) [DecidableEq n] [Fintype n]
    (R : Type*) [CommRing R] [TopologicalSpace R] [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (GL n R) := inferInstance

end GLSpaces

end TopologicalInstances

open Matrix Set Topology
open SymplecticMatrix
open scoped SymplecticMatrix
open TauCeti (GLSymplectic)

/-- `PaperLib.GLGeneralSymplectic l R` is closed in `GL (l ⊕ l) R` when $R$ is a `T₁` ring. -/
theorem isClosed_GLGeneralSymplectic (l : Type*) [Fintype l] [DecidableEq l]
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] :
    IsClosed ((GLGeneralSymplectic l R : Subgroup (GL (l ⊕ l) R)) : Set (GL (l ⊕ l) R)) := by
  by_cases hne : Nonempty l
  · obtain ⟨i⟩ := hne
    let cFn : GL (l ⊕ l) R → R := fun M ↦
      ((M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ)
        (Sum.inr i) (Sum.inl i)
    let dFn : GL (l ⊕ l) R → R := fun M ↦
      (((M⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R *
        ((M⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ) (Sum.inr i) (Sum.inl i)
    have hcont_lhs :
        Continuous fun M : GL (l ⊕ l) R ↦
          (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ :=
      (Units.continuous_val.matrix_mul continuous_const).matrix_mul
        Units.continuous_val.matrix_transpose
    have hcont_c : Continuous cFn := hcont_lhs.matrix_elem (Sum.inr i) (Sum.inl i)
    have hcont_d : Continuous dFn :=
      ((Units.continuous_coe_inv.matrix_mul (continuous_const (y := J l R))).matrix_mul
        Units.continuous_coe_inv.matrix_transpose).matrix_elem (Sum.inr i) (Sum.inl i)
    have hset :
        ((GLGeneralSymplectic l R : Subgroup (GL (l ⊕ l) R)) : Set (GL (l ⊕ l) R)) =
          {M : GL (l ⊕ l) R |
              (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ =
                cFn M • J l R} ∩
            {M : GL (l ⊕ l) R | cFn M * dFn M = 1} := by
      ext M
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe, GLGeneralSymplectic.mem_iff]
      refine ⟨?_, fun ⟨hsim, hunit⟩ ↦
        ⟨⟨cFn M, dFn M, hunit, mul_comm (cFn M) (dFn M) ▸ hunit⟩, hsim⟩⟩
      rintro ⟨u, hu⟩
      have hc : cFn M = (u : R) := hu.entry_inr_inl i
      have hd : dFn M = (↑u⁻¹ : R) := hu.units_inv.entry_inr_inl i
      exact ⟨hc.symm ▸ hu, by rw [hc, hd, Units.mul_inv]⟩
    rw [hset]
    exact (isClosed_eq hcont_lhs (hcont_c.smul continuous_const)).inter
      (isClosed_eq (hcont_c.mul hcont_d) continuous_const)
  · have : IsEmpty l := not_nonempty_iff.mp hne
    rw [GLGeneralSymplectic.eq_top_of_isEmpty, Subgroup.coe_top]; exact isClosed_univ

namespace GLSymplectic

/-- Over a compact `T₁` topological commutative ring $R$, `TauCeti.GLSymplectic l R` is compact. -/
scoped instance instCompactSpace {l : Type*} [DecidableEq l] [Fintype l]
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T1Space R] : CompactSpace (TauCeti.GLSymplectic l R) :=
  isCompact_iff_compactSpace.mp (TauCeti.isClosed_GLSymplectic l R).isCompact

/-- Compactness of `TauCeti.GLSymplectic l R` over a compact `T₁` topological commutative ring. -/
theorem compactSpace (l : Type*) [DecidableEq l] [Fintype l]
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T1Space R] : CompactSpace (TauCeti.GLSymplectic l R) := inferInstance

/-- `TauCeti.GLSymplectic l R` is totally disconnected over a totally disconnected ring $R$. -/
theorem totallyDisconnectedSpace (l : Type*) [DecidableEq l] [Fintype l]
    (R : Type*) [CommRing R] [TopologicalSpace R] [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (TauCeti.GLSymplectic l R) := inferInstance

end GLSymplectic

namespace GLGeneralSymplectic

section ContinuousMaps

variable (l : Type*) [DecidableEq l] [Fintype l]
  (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Continuity of `siegelUnit l : Rˣ → GL (l ⊕ l) R`. -/
theorem continuous_siegelUnit : Continuous (siegelUnit l : Rˣ → GL (l ⊕ l) R) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact ((Units.continuous_val.smul (continuous_const (y := (1 : Matrix l l R))) :
        Continuous fun u : Rˣ ↦ (u : R) • (1 : Matrix l l R))).matrix_fromBlocks
      continuous_const continuous_const continuous_const
  · exact ((Units.continuous_coe_inv.smul (continuous_const (y := (1 : Matrix l l R))) :
        Continuous fun u : Rˣ ↦ (↑u⁻¹ : R) • (1 : Matrix l l R))).matrix_fromBlocks
      continuous_const continuous_const continuous_const

/-- Continuity of the Siegel section $s : R^\times \to \mathrm{GSp}(l \oplus l, R)$. -/
theorem continuous_siegelSection : Continuous (siegelSection l R) :=
  continuous_induced_rng.mpr (continuous_siegelUnit l R)

/-- The Siegel section bundled as a continuous monoid homomorphism
$R^\times \to_{\mathrm{t}*} \mathrm{GSp}(l \oplus l, R)$. -/
@[expose] def continuousSiegelSection : Rˣ →ₜ* GLGeneralSymplectic l R where
  __ := siegelSection l R
  continuous_toFun := continuous_siegelSection l R

/-- Underlying monoid homomorphism of `PaperLib.GLGeneralSymplectic.continuousSiegelSection`. -/
theorem toMonoidHom_continuousSiegelSection :
    (continuousSiegelSection l R).toMonoidHom = siegelSection l R := rfl

/-- Pointwise evaluation of `continuousSiegelSection l R` agrees with `siegelSection l R`. -/
@[simp, grind =]
theorem continuousSiegelSection_apply (u : Rˣ) :
    continuousSiegelSection l R u = siegelSection l R u := rfl

/-- Continuity of $\mu : \mathrm{GSp}(l \oplus l, R) \to R^\times$ for nonempty $l$. -/
theorem continuous_multiplier [Nonempty l] : Continuous (multiplier l R) := by
  obtain ⟨i⟩ := ‹Nonempty l›
  have hM : Continuous fun M : GLGeneralSymplectic l R ↦
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) :=
    Units.continuous_val.comp continuous_subtype_val
  have hMinv : Continuous fun M : GLGeneralSymplectic l R ↦
      (((M : GL (l ⊕ l) R)⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) :=
    Units.continuous_coe_inv.comp continuous_subtype_val
  have hfwd : Continuous fun M : GLGeneralSymplectic l R ↦
      (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ) (Sum.inr i) (Sum.inl i) :=
    ((hM.matrix_mul continuous_const).matrix_mul hM.matrix_transpose).matrix_elem
      (Sum.inr i) (Sum.inl i)
  have hrev : Continuous fun M : GLGeneralSymplectic l R ↦
      ((((M : GL (l ⊕ l) R)⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R *
        (((M : GL (l ⊕ l) R)⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ)
        (Sum.inr i) (Sum.inl i) :=
    ((hMinv.matrix_mul continuous_const).matrix_mul hMinv.matrix_transpose).matrix_elem
      (Sum.inr i) (Sum.inl i)
  exact Units.continuous_iff.mpr
    ⟨hfwd.congr fun M ↦ (coe_multiplier_eq_entry M i).symm,
      hrev.congr fun M ↦ (coe_inv_multiplier_eq_entry M i).symm⟩

/-- For nonempty $l$, the multiplier character bundled as a continuous monoid homomorphism
$\mathrm{GSp}(l \oplus l, R) \to_{\mathrm{t}*} R^\times$. -/
@[expose] noncomputable def continuousMultiplier [Nonempty l] : GLGeneralSymplectic l R →ₜ* Rˣ where
  __ := multiplier l R
  continuous_toFun := continuous_multiplier l R

/-- Underlying monoid homomorphism of `PaperLib.GLGeneralSymplectic.continuousMultiplier`. -/
theorem toMonoidHom_continuousMultiplier [Nonempty l] :
    (continuousMultiplier l R).toMonoidHom = multiplier l R := rfl

/-- Pointwise evaluation of `continuousMultiplier l R` agrees with `multiplier l R`. -/
@[simp, grind =]
theorem continuousMultiplier_apply [Nonempty l] (M : GLGeneralSymplectic l R) :
    continuousMultiplier l R M = multiplier l R M := rfl

end ContinuousMaps

section ContinuousFunctoriality

variable {l : Type*} [DecidableEq l] [Fintype l]
  {R S : Type*} [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]

/-- A continuous ring homomorphism $f : R \to+* S$ induces a continuous homomorphism
$\mathrm{GSp}(l \oplus l, R) \to \mathrm{GSp}(l \oplus l, S)$. -/
theorem continuous_map (f : R →+* S) (hf : Continuous f) : Continuous (map (l := l) f) :=
  continuous_induced_rng.mpr (hf.generalLinearGroup_map.comp continuous_subtype_val)

/-- Continuous monoid homomorphism $\mathrm{GSp}(l \oplus l, R) \to_{\mathrm{t}*}
\mathrm{GSp}(l \oplus l, S)$ induced by a continuous $f : R \to+* S$. -/
@[expose] def continuousMap (f : R →+* S) (hf : Continuous f) :
    GLGeneralSymplectic l R →ₜ* GLGeneralSymplectic l S where
  __ := map f
  continuous_toFun := continuous_map f hf

/-- Underlying monoid homomorphism of `PaperLib.GLGeneralSymplectic.continuousMap`. -/
theorem toMonoidHom_continuousMap (f : R →+* S) (hf : Continuous f) :
    (continuousMap (l := l) f hf).toMonoidHom = map f := rfl

/-- Pointwise evaluation of `continuousMap f hf` agrees with `map f`. -/
@[simp, grind =]
theorem continuousMap_apply (f : R →+* S) (hf : Continuous f) (M : GLGeneralSymplectic l R) :
    continuousMap f hf M = map f M := rfl

end ContinuousFunctoriality

section Profinite

/-- `PaperLib.GLGeneralSymplectic l R` is compact over a compact `T₁` topological ring $R$. -/
scoped instance instCompactSpace {l : Type*} [DecidableEq l] [Fintype l]
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T1Space R] : CompactSpace (GLGeneralSymplectic l R) :=
  isCompact_iff_compactSpace.mp (isClosed_GLGeneralSymplectic l R).isCompact

/-- Compactness of `PaperLib.GLGeneralSymplectic l R` over a compact `T₁` topological ring. -/
theorem compactSpace (l : Type*) [DecidableEq l] [Fintype l]
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T1Space R] : CompactSpace (GLGeneralSymplectic l R) := inferInstance

/-- `PaperLib.GLGeneralSymplectic l R` is totally disconnected over a totally disconnected ring. -/
theorem totallyDisconnectedSpace (l : Type*) [DecidableEq l] [Fintype l]
    (R : Type*) [CommRing R] [TopologicalSpace R] [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (GLGeneralSymplectic l R) := inferInstance

end Profinite

end GLGeneralSymplectic

end PaperLib
