module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.LinearAlgebra.Grassmannian.OpenTorus
public import PaperLib.LinearAlgebra.Grassmannian.PluckerChart
public import PaperLib.LinearAlgebra.Grassmannian.PluckerEquivariance
public import PaperLib.LinearAlgebra.Matrix.PascalMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

/-!
# The Totally Nonnegative Grassmannian and Postnikov's Boundary-Measurement Chart Map

This module develops the Plücker-nonnegative matrix locus `Matrix.IsPluckerNonneg`, projective
Plücker sign-coherence `Matrix.IsPluckerSignCoherent`, the subspace totally nonnegative
Grassmannian `Grassmannian.IsTotallyNonneg` and `Grassmannian.TotallyNonnegGrassmannian` over
linearly ordered fields, and Postnikov's top-cell boundary-measurement chart map
$\psi(A) = (\mathrm{Id}_n \mid \omega_0 D_n A)$ (`Matrix.postnikovMatrix`,
`Matrix.postnikovGrassmannian`), proved unconditionally under standard Lean axioms.

Over any commutative ring $R$, every maximal $n \times n$ minor of `Matrix.postnikovMatrix A`
equals an order-reversed minor of $A$ with exact sign $+1$
(`Matrix.pluckerMinor_postnikovMatrix_postnikovColFinset`, `Matrix.pluckerMinor_postnikovMatrix`).
Consequently, over any partially ordered commutative ring, `Matrix.postnikovMatrix A` is
Plücker-nonnegative if and only if $A$ is totally nonnegative
(`Matrix.isPluckerNonneg_postnikovMatrix_iff`), and over any linearly ordered field $K$, the
injective Grassmannian chart map `Matrix.postnikovGrassmannian` identifies $n \times n$ totally
nonnegative matrices with their image in $\mathrm{Gr}^{\ge 0}(n, 2n)$
(`Matrix.isTotallyNonneg_postnikovGrassmannian_iff`).

## Main declarations

- `Matrix.IsPluckerNonneg`, `Matrix.IsPluckerSignCoherent`,
  `Matrix.IsPluckerNonneg.mul_of_det_nonneg`, `Matrix.isPluckerNonneg_mul_iff_of_det_pos`,
  `Matrix.isPluckerSignCoherent_iff_exists_generalLinearGroup_mul`: Plücker-nonnegative matrices,
  projective Plücker sign-coherence, and left $\mathrm{GL}_k$ scaling laws.
- `Grassmannian.IsTotallyNonneg`, `Grassmannian.TotallyNonnegGrassmannian`,
  `Grassmannian.isTotallyNonneg_iff_pluckerMinor_sign`,
  `Matrix.IsPluckerNonneg.isTotallyNonneg_toGrassmannian`: the subspace totally nonnegative
  Grassmannian $\mathrm{Gr}^{\ge 0}(k, \iota)$ and its basis-independent sign characterization.
- `Matrix.longestPermMatrix`, `Matrix.postnikovMatrix`, `Matrix.det_longestPermMatrix`,
  `Matrix.det_submatrix_rev_left`, `Matrix.det_altSignDiag`,
  `Matrix.postnikovMatrix_eq_pluckerChartLift`, `Matrix.inPluckerChart_postnikovMatrix`,
  `Matrix.postnikovMatrix_injective`: the longest permutation matrix $\omega_0$, determinant and
  row-scaling identities for the alternating sign diagonal $D_n$ (`Matrix.altSignDiag` from
  `PaperLib.LinearAlgebra.Matrix.PascalMatrix`), and Postnikov's block chart lift
  $\psi(A) = (\mathrm{Id}_n \mid \omega_0 D_n A)$.
- `Matrix.postnikovColFinset`, `Matrix.postnikovRevFinset`, `Matrix.postnikovLeftOmitted`,
  `Matrix.postnikovRightSelected`, `Matrix.pluckerMinor_postnikovMatrix_postnikovColFinset`,
  `Matrix.pluckerMinor_postnikovMatrix`: exact maximal-minor identity between $\psi(A)$ and $A$
  over an arbitrary commutative ring.
- `Matrix.isPluckerNonneg_postnikovMatrix_iff`, `Matrix.postnikovGrassmannian`,
  `Matrix.postnikovGrassmannian_injective`, `Matrix.isTotallyNonneg_postnikovGrassmannian_iff`,
  `Grassmannian.postnikovPositiveWitness24`,
  `Grassmannian.not_isTotallyNonneg_postnikovGrassmannian_indefiniteSym2`: equivalence between
  total nonnegativity of $A$ and Plücker-nonnegativity of $\psi(A)$ and concrete separation
  witnesses in $\mathrm{Gr}(2, 4)$ over $\mathbb{R}$.

## Source correspondence

- `\label{sec:gr-totally-nonneg}`:
  - `\label{def:gr-tnn-plucker-nonneg}`: `Matrix.IsPluckerNonneg`,
    `Matrix.IsPluckerSignCoherent`, `Grassmannian.IsTotallyNonneg`,
    `Grassmannian.TotallyNonnegGrassmannian`.
  - `\label{prop:gr-tnn-scaling-and-subspace}`:
    `Matrix.isPluckerNonneg_iff_strictMono`, `Matrix.isPluckerNonneg_iff_det_submatrix`,
    `Matrix.isPluckerNonneg_iff_plucker`, `Matrix.IsPluckerNonneg.mul_of_det_nonneg`,
    `Matrix.isPluckerNonneg_mul_iff_of_det_pos`,
    `Matrix.isPluckerSignCoherent_iff_exists_generalLinearGroup_mul`,
    `Grassmannian.exists_matrix_rowSpan_eq_pi`, `Grassmannian.linearIndependent_row_of_rowSpan_eq`,
    `Grassmannian.isTotallyNonneg_iff_pluckerMinor_sign`,
    `Matrix.IsPluckerNonneg.isTotallyNonneg_toGrassmannian`.
  - `\label{def:gr-tnn-postnikov-matrix}`: `Matrix.longestPermMatrix`,
    `Matrix.postnikovLeftEmb`, `Matrix.postnikovRightEmb`, `Matrix.postnikovMatrix`,
    `Matrix.postnikovGrassmannian`.
  - `\label{prop:gr-tnn-postnikov-chart}`: `Matrix.longestPermMatrix_mul`,
    `Matrix.longestPermMatrix_mul_self`, `Matrix.det_longestPermMatrix`,
    `Matrix.det_submatrix_rev_left`, `Matrix.altSignDiag_apply_self`,
    `Matrix.altSignDiag_mul_apply`, `Matrix.det_altSignDiag`, `Matrix.isUnit_det_altSignDiag`,
    `Matrix.postnikovMatrix_eq_pluckerChartLift`, `Matrix.isPluckerNormalized_postnikovMatrix`,
    `Matrix.inPluckerChart_postnikovMatrix`, `Matrix.postnikovMatrix_injective`,
    `Matrix.postnikovGrassmannian_injective`.
  - `\label{thm:gr-tnn-postnikov-minor}`: `Matrix.postnikovColFinset`,
    `Matrix.postnikovRevFinset`, `Matrix.postnikovLeftOmitted`, `Matrix.postnikovRightSelected`,
    `Matrix.card_postnikovLeftOmitted_eq_card_postnikovRightSelected`,
    `Matrix.pluckerMinor_postnikovMatrix_postnikovColFinset`,
    `Matrix.pluckerMinor_postnikovMatrix`.
  - `\label{thm:gr-tnn-postnikov-iff}`: `Matrix.isPluckerNonneg_postnikovMatrix_iff`,
    `Matrix.isTotallyNonneg_postnikovGrassmannian_iff`,
    `Matrix.IsTotallyNonneg.isTotallyNonneg_postnikovGrassmannian`.
  - `\label{prop:gr-tnn-witnesses}`: `Matrix.postnikovUpperUnipotent2`,
    `Matrix.isTotallyNonneg_postnikovUpperUnipotent2`,
    `Grassmannian.postnikovPositiveWitness24`,
    `Grassmannian.exists_totallyNonnegGrassmannian_nonIdentity_real`,
    `Matrix.postnikovIndefiniteSym2`, `Matrix.not_isTotallyNonneg_postnikovIndefiniteSym2`,
    `Grassmannian.not_isTotallyNonneg_postnikovGrassmannian_indefiniteSym2`.
-/

public section

open scoped Matrix BigOperators

namespace Matrix

private theorem strictMono_fin_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    f = id := by
  have h1 := Finset.orderEmbOfFin_unique (f := f) (Finset.card_fin k)
    (fun _ ↦ Finset.mem_univ _) hf
  have h2 := Finset.orderEmbOfFin_unique (f := id) (Finset.card_fin k)
    (fun _ ↦ Finset.mem_univ _) (strictMono_id (α := Fin k))
  exact h1.trans h2.symm

/-! ### 1. Plücker-nonnegative and Plücker-sign-coherent matrices -/

section PluckerNonneg

variable {k : ℕ} {ι R : Type*} [LinearOrder ι] [CommRing R] [PartialOrder R]

/-- A `(Fin k × ι)`-matrix `A` over a partially ordered commutative ring is
**Plücker-nonnegative** if all maximal $k \times k$ minors indexed by strictly increasing column
tuples `I : Fin k ↪o ι` are nonnegative. -/
def IsPluckerNonneg (A : Matrix (Fin k) ι R) : Prop :=
  ∀ I : Fin k ↪o ι, 0 ≤ A.pluckerMinor I

theorem isPluckerNonneg_def (A : Matrix (Fin k) ι R) :
    A.IsPluckerNonneg = ∀ I : Fin k ↪o ι, 0 ≤ A.pluckerMinor I := by rfl

@[simp, grind =]
theorem isPluckerNonneg_iff {A : Matrix (Fin k) ι R} :
    A.IsPluckerNonneg ↔ ∀ I : Fin k ↪o ι, 0 ≤ A.pluckerMinor I := by rfl

/-- Every ordered maximal minor of a Plücker-nonnegative matrix is nonnegative. -/
theorem IsPluckerNonneg.pluckerMinor_nonneg {A : Matrix (Fin k) ι R}
    (hA : A.IsPluckerNonneg) (I : Fin k ↪o ι) : 0 ≤ A.pluckerMinor I := hA I

/-- Every strictly increasing column tuple gives a nonnegative maximal minor of a
Plücker-nonnegative matrix. -/
theorem IsPluckerNonneg.pluckerMinor_nonneg_of_strictMono {A : Matrix (Fin k) ι R}
    (hA : A.IsPluckerNonneg) {I : Fin k → ι} (hI : StrictMono I) : 0 ≤ A.pluckerMinor I :=
  hA (OrderEmbedding.ofStrictMono I hI)

/-- Equivalence between `Matrix.IsPluckerNonneg` and nonnegativity of `Matrix.pluckerMinor` on all
strictly increasing column maps `I : Fin k → ι`. -/
theorem isPluckerNonneg_iff_strictMono {A : Matrix (Fin k) ι R} :
    A.IsPluckerNonneg ↔ ∀ I : Fin k → ι, StrictMono I → 0 ≤ A.pluckerMinor I :=
  ⟨fun hA _ hI ↦ hA.pluckerMinor_nonneg_of_strictMono hI, fun h I ↦ h I I.strictMono⟩

/-- Equivalence between `Matrix.IsPluckerNonneg` and nonnegativity of `(A.submatrix id I).det` for
all strictly increasing column maps `I : Fin k → ι`. -/
theorem isPluckerNonneg_iff_det_submatrix {A : Matrix (Fin k) ι R} :
    A.IsPluckerNonneg ↔ ∀ I : Fin k → ι, StrictMono I → 0 ≤ (A.submatrix id I).det := by
  simp_rw [isPluckerNonneg_iff_strictMono, pluckerMinor_def, pluckerSubmatrix_def]

/-- Equivalence between `Matrix.IsPluckerNonneg` and nonnegativity of all exterior-power Plücker
coordinates `TauCeti.plucker A.row I` indexed by `Set.powersetCard ι k`. -/
theorem isPluckerNonneg_iff_plucker {A : Matrix (Fin k) ι R} :
    A.IsPluckerNonneg ↔ ∀ I : Set.powersetCard ι k, 0 ≤ TauCeti.plucker A.row I := by
  rw [isPluckerNonneg_iff]
  refine ⟨fun hA I ↦ ?_, fun h I ↦ ?_⟩
  · rw [← pluckerMinor_ofFinEmbEquiv_symm]; exact hA _
  · have hI := h (Set.powersetCard.ofFinEmbEquiv I)
    rwa [← pluckerMinor_ofFinEmbEquiv_symm, Equiv.symm_apply_apply] at hI

/-- Any `(Fin 0 × ι)`-matrix is Plücker-nonnegative whenever `0 ≤ (1 : R)`. -/
theorem isPluckerNonneg_fin_zero [ZeroLEOneClass R] (A : Matrix (Fin 0) ι R) :
    A.IsPluckerNonneg := fun I ↦ by
  rw [pluckerMinor_def, det_isEmpty]; exact zero_le_one

/-- The zero `(Fin k × ι)`-matrix is Plücker-nonnegative whenever `0 ≤ (1 : R)`. -/
theorem IsPluckerNonneg.zero [ZeroLEOneClass R] :
    (0 : Matrix (Fin k) ι R).IsPluckerNonneg := by
  rcases k with _ | m
  · exact isPluckerNonneg_fin_zero 0
  · intro I; simp [pluckerMinor_def]

/-- Restricting columns along a strictly increasing map preserves `Matrix.IsPluckerNonneg`. -/
theorem IsPluckerNonneg.submatrix {ι' : Type*} [LinearOrder ι'] {A : Matrix (Fin k) ι R}
    (hA : A.IsPluckerNonneg) {f : ι' → ι} (hf : StrictMono f) :
    (A.submatrix id f).IsPluckerNonneg := by
  rw [isPluckerNonneg_iff_det_submatrix] at hA ⊢
  intro I hI; simpa [submatrix_submatrix] using hA (f ∘ I) (hf.comp hI)

/-- Every rectangular totally nonnegative `(Fin k × ι)`-matrix is Plücker-nonnegative. -/
theorem IsTotallyNonnegRect.isPluckerNonneg {A : Matrix (Fin k) ι R}
    (hA : A.IsTotallyNonnegRect) : A.IsPluckerNonneg := by
  rw [isPluckerNonneg_iff_det_submatrix]; exact fun _ hI ↦ hA strictMono_id hI

/-- On square `(Fin k × Fin k)`-matrices, `Matrix.IsPluckerNonneg` is equivalent to `0 ≤ A.det`. -/
theorem isPluckerNonneg_self_iff (A : Matrix (Fin k) (Fin k) R) :
    A.IsPluckerNonneg ↔ 0 ≤ A.det := by
  refine ⟨fun hA ↦ ?_, fun hdet I ↦ ?_⟩
  · simpa [pluckerMinor_id] using hA (OrderIso.refl (Fin k)).toOrderEmbedding
  · simpa [strictMono_fin_eq_id I.strictMono, pluckerMinor_id] using hdet

/-- Left multiplication by a $k \times k$ matrix with nonnegative determinant preserves
`Matrix.IsPluckerNonneg`. -/
theorem IsPluckerNonneg.mul_of_det_nonneg [IsOrderedRing R] {A : Matrix (Fin k) ι R}
    (hA : A.IsPluckerNonneg) {g : Matrix (Fin k) (Fin k) R} (hg : 0 ≤ g.det) :
    (g * A).IsPluckerNonneg := fun I ↦ by
  rw [pluckerMinor_mul]; exact mul_nonneg hg (hA I)

/-- Scalar multiplication by a nonnegative element preserves `Matrix.IsPluckerNonneg`. -/
theorem IsPluckerNonneg.smul [IsOrderedRing R] {A : Matrix (Fin k) ι R}
    (hA : A.IsPluckerNonneg) {c : R} (hc : 0 ≤ c) : (c • A).IsPluckerNonneg := fun I ↦ by
  rw [pluckerMinor_def, pluckerSubmatrix_smul, det_smul, Fintype.card_fin]
  exact mul_nonneg (pow_nonneg hc k) (hA I)

/-- A `(Fin k × ι)`-matrix `A` is **projectively Plücker sign-coherent** if either all ordered
maximal minors of `A` are nonnegative or all ordered maximal minors of `A` are nonpositive. -/
def IsPluckerSignCoherent (A : Matrix (Fin k) ι R) : Prop :=
  (∀ I : Fin k ↪o ι, 0 ≤ A.pluckerMinor I) ∨ (∀ I : Fin k ↪o ι, A.pluckerMinor I ≤ 0)

theorem isPluckerSignCoherent_def (A : Matrix (Fin k) ι R) :
    A.IsPluckerSignCoherent =
      ((∀ I : Fin k ↪o ι, 0 ≤ A.pluckerMinor I) ∨ (∀ I : Fin k ↪o ι, A.pluckerMinor I ≤ 0)) := by
  rfl

@[simp, grind =]
theorem isPluckerSignCoherent_iff {A : Matrix (Fin k) ι R} :
    A.IsPluckerSignCoherent ↔
      (∀ I : Fin k ↪o ι, 0 ≤ A.pluckerMinor I) ∨ (∀ I : Fin k ↪o ι, A.pluckerMinor I ≤ 0) := by
  rfl

/-- Every Plücker-nonnegative matrix is projectively Plücker sign-coherent. -/
theorem IsPluckerNonneg.isPluckerSignCoherent {A : Matrix (Fin k) ι R}
    (hA : A.IsPluckerNonneg) : A.IsPluckerSignCoherent := Or.inl hA

end PluckerNonneg

private def rowZeroNegGL (m : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin (m + 1)) R where
  val := Matrix.diagonal (Function.update 1 0 (-1))
  inv := Matrix.diagonal (Function.update 1 0 (-1))
  val_inv := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin (m + 1)) (α := R) using 2
    ext i; by_cases hi : i = 0 <;> simp [hi]
  inv_val := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin (m + 1)) (α := R) using 2
    ext i; by_cases hi : i = 0 <;> simp [hi]

private theorem det_rowZeroNegGL (m : ℕ) (R : Type*) [CommRing R] :
    (rowZeroNegGL m R : Matrix (Fin (m + 1)) (Fin (m + 1)) R).det = -1 := by
  change (Matrix.diagonal (Function.update (1 : Fin (m + 1) → R) 0 (-1))).det = -1
  rw [det_diagonal, Fin.prod_univ_succ]; simp

section PluckerLinearOrder

variable {k : ℕ} {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Left multiplication by a $k \times k$ matrix with strictly positive determinant preserves and
reflects `Matrix.IsPluckerNonneg`. -/
theorem isPluckerNonneg_mul_iff_of_det_pos {A : Matrix (Fin k) ι R}
    {g : Matrix (Fin k) (Fin k) R} (hg : 0 < g.det) :
    (g * A).IsPluckerNonneg ↔ A.IsPluckerNonneg := by
  simp_rw [isPluckerNonneg_iff, pluckerMinor_mul, mul_nonneg_iff_of_pos_left hg]

/-- Over a linearly ordered commutative ring, left multiplication by any $k \times k$ matrix with
nonzero determinant preserves `Matrix.IsPluckerSignCoherent`. -/
theorem IsPluckerSignCoherent.mul_of_det_ne_zero {A : Matrix (Fin k) ι R}
    (hA : A.IsPluckerSignCoherent) {g : Matrix (Fin k) (Fin k) R} (hg : g.det ≠ 0) :
    (g * A).IsPluckerSignCoherent := by
  rcases lt_or_gt_of_ne hg with hlt | hgt <;> rcases hA with hpos | hneg
  · exact Or.inr fun I ↦ by
      rw [pluckerMinor_mul]; exact mul_nonpos_of_nonpos_of_nonneg hlt.le (hpos I)
  · exact Or.inl fun I ↦ by
      rw [pluckerMinor_mul]; exact mul_nonneg_of_nonpos_of_nonpos hlt.le (hneg I)
  · exact Or.inl fun I ↦ by
      rw [pluckerMinor_mul]; exact mul_nonneg hgt.le (hpos I)
  · exact Or.inr fun I ↦ by
      rw [pluckerMinor_mul]; exact mul_nonpos_of_nonneg_of_nonpos hgt.le (hneg I)

/-- Over a linearly ordered commutative ring, `A : Matrix (Fin k) ι R` is projectively Plücker
sign-coherent if and only if some left $\mathrm{GL}_k(R)$-translate of `A` is
Plücker-nonnegative. -/
theorem isPluckerSignCoherent_iff_exists_generalLinearGroup_mul {A : Matrix (Fin k) ι R} :
    A.IsPluckerSignCoherent ↔
      ∃ g : Matrix.GeneralLinearGroup (Fin k) R,
        ((g : Matrix (Fin k) (Fin k) R) * A).IsPluckerNonneg := by
  constructor
  · rintro (hpos | hneg)
    · exact ⟨1, by simpa using hpos⟩
    · rcases k with _ | m
      · exact ⟨1, isPluckerNonneg_fin_zero _⟩
      · refine ⟨rowZeroNegGL m R, fun I ↦ ?_⟩
        have hI := hneg I
        rw [pluckerMinor_mul, det_rowZeroNegGL]; linarith
  · rintro ⟨g, hg⟩
    have hA :
        A = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin k) R) : Matrix (Fin k) (Fin k) R) *
          ((g : Matrix (Fin k) (Fin k) R) * A) := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [hA]
    exact hg.isPluckerSignCoherent.mul_of_det_ne_zero
      (Matrix.GeneralLinearGroup.det g⁻¹).ne_zero

end PluckerLinearOrder

end Matrix

/-! ### 2. Subspace totally nonnegative Grassmannian -/

namespace Grassmannian

section RowSpanHelpers

variable {K : Type*} [Field K] {k : ℕ} {ι : Type*}

/-- Every point `W : Grassmannian K k (ι → K)` is the row span of a `(Fin k × ι)`-matrix over `K`
with linearly independent rows. -/
theorem exists_matrix_rowSpan_eq_pi (W : Grassmannian K k (ι → K)) :
    ∃ A : Matrix (Fin k) ι K,
      LinearIndependent K A.row ∧ Submodule.span K (Set.range A.row) = W.submodule := by
  let b : Module.Basis (Fin k) K W.submodule :=
    (Module.finBasis K W.submodule).reindex (finCongr W.finrank_submodule)
  let A : Matrix (Fin k) ι K := Matrix.of fun i j ↦ (b i : ι → K) j
  have hrow : A.row = fun i ↦ (b i : ι → K) := by ext i j; rfl
  refine ⟨A, ?_, ?_⟩
  · rw [hrow]; exact b.linearIndependent.map' W.submodule.subtype W.submodule.ker_subtype
  · have hrange : Set.range (fun i : Fin k ↦ (b i : ι → K)) =
        W.submodule.subtype '' Set.range b := by ext x; simp
    rw [hrow, hrange, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Any `(Fin k × ι)`-matrix whose rows span a point `W : Grassmannian K k (ι → K)` automatically
has linearly independent rows. -/
theorem linearIndependent_row_of_rowSpan_eq {W : Grassmannian K k (ι → K)}
    {A : Matrix (Fin k) ι K} (hspan : Submodule.span K (Set.range A.row) = W.submodule) :
    LinearIndependent K A.row := by
  obtain ⟨B, hlinB, hspanB⟩ := W.exists_matrix_rowSpan_eq_pi
  obtain ⟨g, hBA⟩ :=
    Matrix.exists_generalLinearGroup_mul_eq_of_rowSpan_eq hlinB (hspanB.trans hspan.symm)
  let G : Matrix (Fin k) (Fin k) K := g
  let Ginv : Matrix (Fin k) (Fin k) K := (g⁻¹ : Matrix.GeneralLinearGroup (Fin k) K)
  have hG : Ginv * G = 1 := by simp [G, Ginv]
  have hAB : A = Ginv * B := by rw [hBA, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  have hvec : ∀ (d : Fin k → K) (M : Matrix (Fin k) ι K),
      (∑ r : Fin k, d r • M.row r) = d ᵥ* M := fun d M ↦ by
    ext col; simp [Matrix.vecMul, dotProduct]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcB : ∑ j : Fin k, (c ᵥ* Ginv) j • B.row j = 0 := by
    rw [hvec, Matrix.vecMul_vecMul, ← hAB, ← hvec]; exact hc
  have hd : c ᵥ* Ginv = 0 := funext (Fintype.linearIndependent_iff.mp hlinB _ hcB)
  have hc0 : c = 0 := by
    calc c = c ᵥ* (1 : Matrix (Fin k) (Fin k) K) := (Matrix.vecMul_one c).symm
      _ = (c ᵥ* Ginv) ᵥ* G := by rw [← hG, ← Matrix.vecMul_vecMul]
      _ = 0 := by rw [hd, Matrix.zero_vecMul]
  exact congrFun hc0

end RowSpanHelpers

section TotallyNonnegSubspace

variable {K : Type*} [Field K] [PartialOrder K] {k : ℕ} {ι : Type*} [LinearOrder ι]

/-- A point `W : Grassmannian K k (ι → K)` belongs to the **totally nonnegative Grassmannian**
$\mathrm{Gr}^{\ge 0}(k, \iota)$ if `W` is the row span of a Plücker-nonnegative `(Fin k × ι)`
matrix over `K`. -/
def IsTotallyNonneg (W : Grassmannian K k (ι → K)) : Prop :=
  ∃ A : Matrix (Fin k) ι K, Submodule.span K (Set.range A.row) = W.submodule ∧ A.IsPluckerNonneg

theorem isTotallyNonneg_def (W : Grassmannian K k (ι → K)) :
    W.IsTotallyNonneg =
      ∃ A : Matrix (Fin k) ι K,
        Submodule.span K (Set.range A.row) = W.submodule ∧ A.IsPluckerNonneg := by rfl

@[simp, grind =]
theorem isTotallyNonneg_iff {W : Grassmannian K k (ι → K)} :
    W.IsTotallyNonneg ↔
      ∃ A : Matrix (Fin k) ι K,
        Submodule.span K (Set.range A.row) = W.submodule ∧ A.IsPluckerNonneg := by rfl

end TotallyNonnegSubspace

/-- The **totally nonnegative Grassmannian** $\mathrm{Gr}^{\ge 0}(k, \iota)$ over an ordered field
`K`, realized as the subtype of `Grassmannian K k (ι → K)` cut out by
`Grassmannian.IsTotallyNonneg`. -/
@[expose]
def TotallyNonnegGrassmannian (K : Type*) [Field K] [PartialOrder K] (k : ℕ) (ι : Type*)
    [LinearOrder ι] : Type _ :=
  {W : Grassmannian K k (ι → K) // W.IsTotallyNonneg}

section TotallyNonnegGrassmannianAPI

variable {K : Type*} [Field K] [PartialOrder K] {k : ℕ} {ι : Type*} [LinearOrder ι]

/-- Underlying point in `Grassmannian K k (ι → K)` of a point in
`Grassmannian.TotallyNonnegGrassmannian K k ι`. -/
def TotallyNonnegGrassmannian.toGrassmannian
    (W : TotallyNonnegGrassmannian K k ι) : Grassmannian K k (ι → K) := W.1

theorem TotallyNonnegGrassmannian.toGrassmannian_def
    (W : TotallyNonnegGrassmannian K k ι) : W.toGrassmannian = W.1 := by rfl

/-- Coercion from `Grassmannian.TotallyNonnegGrassmannian` to `Grassmannian`. -/
instance TotallyNonnegGrassmannian.instCoeOutGrassmannian :
    CoeOut (TotallyNonnegGrassmannian K k ι) (Grassmannian K k (ι → K)) where
  coe := TotallyNonnegGrassmannian.toGrassmannian

/-- Every point of `Grassmannian.TotallyNonnegGrassmannian` satisfies
`Grassmannian.IsTotallyNonneg`. -/
theorem TotallyNonnegGrassmannian.isTotallyNonneg
    (W : TotallyNonnegGrassmannian K k ι) : W.toGrassmannian.IsTotallyNonneg := W.2

/-- Extensionality for `Grassmannian.TotallyNonnegGrassmannian`. -/
@[ext]
theorem TotallyNonnegGrassmannian.ext {W₁ W₂ : TotallyNonnegGrassmannian K k ι}
    (h : W₁.toGrassmannian = W₂.toGrassmannian) : W₁ = W₂ := Subtype.ext h

/-- `SetLike` structure identifying a point in `Grassmannian.TotallyNonnegGrassmannian K k ι` with
its underlying $k$-dimensional subspace in `ι → K`. -/
instance TotallyNonnegGrassmannian.instSetLike :
    SetLike (TotallyNonnegGrassmannian K k ι) (ι → K) where
  coe W := (W.toGrassmannian : Set (ι → K))
  coe_injective _ _ h := TotallyNonnegGrassmannian.ext (SetLike.coe_injective h)

end TotallyNonnegGrassmannianAPI

section TotallyNonnegLinearOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {k : ℕ} {ι : Type*} [LinearOrder ι]

/-- Basis-independent characterization of `Grassmannian.IsTotallyNonneg` in terms of
`Matrix.IsPluckerSignCoherent`: for any `(Fin k × ι)`-matrix `A` whose rows span `W`, `W` is totally
nonnegative if and only if `A` is projectively Plücker sign-coherent. -/
theorem isTotallyNonneg_iff_isPluckerSignCoherent {W : Grassmannian K k (ι → K)}
    {A : Matrix (Fin k) ι K} (hspan : Submodule.span K (Set.range A.row) = W.submodule) :
    W.IsTotallyNonneg ↔ A.IsPluckerSignCoherent := by
  rw [Matrix.isPluckerSignCoherent_iff_exists_generalLinearGroup_mul]
  constructor
  · rintro ⟨B, hspanB, hB⟩
    have hlinB : LinearIndependent K B.row := linearIndependent_row_of_rowSpan_eq hspanB
    obtain ⟨g, rfl⟩ :=
      Matrix.exists_generalLinearGroup_mul_eq_of_rowSpan_eq hlinB (hspanB.trans hspan.symm)
    exact ⟨g, hB⟩
  · rintro ⟨g, hg⟩
    refine ⟨(g : Matrix (Fin k) (Fin k) K) * A, ?_, hg⟩
    rw [Matrix.rowSpan_mul_eq _ (Matrix.GeneralLinearGroup.det g).isUnit, hspan]

/-- Basis-independent Plücker-sign characterization of `Grassmannian.IsTotallyNonneg`: for any
matrix `A : Matrix (Fin k) ι K` spanning `W`, `W` belongs to $\mathrm{Gr}^{\ge 0}(k, \iota)$ if and
only if either all ordered maximal minors of `A` are nonnegative or all ordered maximal minors of
`A` are nonpositive. -/
theorem isTotallyNonneg_iff_pluckerMinor_sign {W : Grassmannian K k (ι → K)}
    {A : Matrix (Fin k) ι K} (hspan : Submodule.span K (Set.range A.row) = W.submodule) :
    W.IsTotallyNonneg ↔
      (∀ I : Fin k ↪o ι, 0 ≤ A.pluckerMinor I) ∨ (∀ I : Fin k ↪o ι, A.pluckerMinor I ≤ 0) := by
  rw [isTotallyNonneg_iff_isPluckerSignCoherent hspan, Matrix.isPluckerSignCoherent_iff]

end TotallyNonnegLinearOrderedField

end Grassmannian

namespace Matrix

/-- If `A : Matrix (Fin k) ι K` lies in a Plücker chart `A.InPluckerChart I` and is
Plücker-nonnegative, then its row-span point `hA.toGrassmannian` belongs to the totally nonnegative
Grassmannian. -/
theorem IsPluckerNonneg.isTotallyNonneg_toGrassmannian
    {K : Type*} [Field K] [PartialOrder K] {k : ℕ} {ι : Type*} [LinearOrder ι]
    {I : Fin k → ι} {A : Matrix (Fin k) ι K}
    (hchart : A.InPluckerChart I) (hA : A.IsPluckerNonneg) :
    hchart.toGrassmannian.IsTotallyNonneg :=
  ⟨A, hchart.toGrassmannian_submodule.symm, hA⟩

/-! ### 3. Longest permutation matrix $\omega_0$, alternating sign diagonal $D_n$, and $\psi(A)$ -/

section PostnikovMatrix

/-- The $n \times n$ **longest permutation matrix** $\omega_0$ reversing `Fin n` via `Fin.rev`,
with entries $(\omega_0)_{i, j} = \delta_{n - 1 - i, j}$. -/
def longestPermMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

theorem longestPermMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    longestPermMatrix n R = Matrix.of fun i j ↦ if i.rev = j then 1 else 0 := by rfl

@[simp, grind =]
theorem longestPermMatrix_apply {n : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin n) :
    longestPermMatrix n R i j = if i.rev = j then 1 else 0 := by rfl

/-- `Matrix.longestPermMatrix n R` is obtained from the identity matrix by reversing rows along
`Fin.rev`. -/
theorem longestPermMatrix_eq_submatrix_one (n : ℕ) (R : Type*) [Zero R] [One R] :
    longestPermMatrix n R = (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id := by
  ext i j; simp [Matrix.one_apply]

/-- Left multiplication by `Matrix.longestPermMatrix n R` reverses the rows of any matrix. -/
theorem longestPermMatrix_mul {n : ℕ} {κ R : Type*} [Semiring R] (M : Matrix (Fin n) κ R) :
    longestPermMatrix n R * M = M.submatrix Fin.rev id := by
  ext i j; simp [Matrix.mul_apply]

/-- Right multiplication by `Matrix.longestPermMatrix n R` reverses the columns of any matrix. -/
theorem mul_longestPermMatrix {n : ℕ} {κ R : Type*} [Semiring R] (M : Matrix κ (Fin n) R) :
    M * longestPermMatrix n R = M.submatrix id Fin.rev := by
  ext i j
  have hrev : ∀ k : Fin n, (k.rev = j) ↔ (k = j.rev) :=
    fun k ↦ ⟨fun h ↦ by simpa using congrArg Fin.rev h, fun h ↦ by subst h; simp⟩
  simp [Matrix.mul_apply, hrev]

/-- `Matrix.longestPermMatrix` is symmetric. -/
@[simp]
theorem longestPermMatrix_transpose (n : ℕ) (R : Type*) [Zero R] [One R] :
    (longestPermMatrix n R)ᵀ = longestPermMatrix n R := by
  ext i j
  have hrev : (j.rev = i) ↔ (i.rev = j) :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  simp [hrev]

/-- `Matrix.longestPermMatrix` is an involution: $\omega_0^2 = \mathrm{Id}_n$. -/
@[simp]
theorem longestPermMatrix_mul_self (n : ℕ) (R : Type*) [Semiring R] :
    longestPermMatrix n R * longestPermMatrix n R = 1 := by
  rw [longestPermMatrix_mul]; ext i j; simp [Matrix.one_apply]

private theorem add_choose_two_eq (n : ℕ) :
    n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  rcases n with _ | m
  · rfl
  · have hring : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [Nat.add_sub_cancel, hring, Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]

/-- Determinant of the longest permutation matrix:
$\det(\omega_0) = (-1)^{n(n - 1)/2}$. -/
@[simp]
theorem det_longestPermMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (longestPermMatrix n R).det = (-1 : R) ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [det_succ_row_zero, Finset.sum_eq_single (Fin.last m)]
    · have hsub :
          (longestPermMatrix (m + 1) R).submatrix Fin.succ (Fin.last m).succAbove =
            longestPermMatrix m R := by
        ext a b; simp [Fin.succAbove_last, Fin.rev_succ]
      rw [Fin.val_last, longestPermMatrix_apply, Fin.rev_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, hsub, ih,
        ← pow_add, add_choose_two_eq, Nat.add_sub_cancel]
    · intro j _ hj
      have hj' : (0 : Fin (m + 1)).rev ≠ j := by simpa [Fin.rev_zero] using hj.symm
      rw [longestPermMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj'), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Reversing the rows of any $k \times k$ matrix multiplies its determinant by
$(-1)^{k(k - 1)/2}$. -/
theorem det_submatrix_rev_left {k : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin k) (Fin k) R) :
    (M.submatrix Fin.rev id).det = (-1 : R) ^ (k * (k - 1) / 2) * M.det := by
  rw [← longestPermMatrix_mul, det_mul, det_longestPermMatrix]

/-- The determinant of `Matrix.longestPermMatrix n R` is a unit in any commutative ring. -/
theorem isUnit_det_longestPermMatrix (n : ℕ) (R : Type*) [CommRing R] :
    IsUnit (longestPermMatrix n R).det := by
  rw [det_longestPermMatrix]; exact IsUnit.pow _ isUnit_neg_one

/-- Diagonal entry of the alternating sign diagonal matrix `Matrix.altSignDiag`. -/
theorem altSignDiag_apply_self {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    altSignDiag n R i i = (-1 : R) ^ (i : ℕ) := by simp

/-- Left multiplication by `Matrix.altSignDiag n R` multiplies row `i` by `(-1) ^ (i : ℕ)`. -/
@[simp]
theorem altSignDiag_mul_apply {n : ℕ} {κ R : Type*} [CommRing R]
    (M : Matrix (Fin n) κ R) (i : Fin n) (j : κ) :
    (altSignDiag n R * M) i j = (-1 : R) ^ (i : ℕ) * M i j := by
  simp [altSignDiag_def, diagonal_mul]

/-- Determinant of the alternating sign diagonal matrix:
$\det(D_n) = (-1)^{n(n - 1)/2}$. -/
@[simp]
theorem det_altSignDiag (n : ℕ) (R : Type*) [CommRing R] :
    (altSignDiag n R).det = (-1 : R) ^ (n * (n - 1) / 2) := by
  rw [altSignDiag_def, det_diagonal]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← pow_add, Nat.add_comm _ m, add_choose_two_eq, Nat.add_sub_cancel]

/-- The determinant of `Matrix.altSignDiag n R` is a unit in any commutative ring. -/
theorem isUnit_det_altSignDiag (n : ℕ) (R : Type*) [CommRing R] :
    IsUnit (altSignDiag n R).det := by
  rw [det_altSignDiag]; exact IsUnit.pow _ isUnit_neg_one

/-- Entry formula for the signed row-reversed right block $\omega_0 D_n A$: row `i` is
$(-1)^{n - 1 - i}$ times row `i.rev` of `A`. -/
@[simp]
theorem longestPermMatrix_mul_altSignDiag_mul_apply {n : ℕ} {κ R : Type*} [CommRing R]
    (A : Matrix (Fin n) κ R) (i : Fin n) (j : κ) :
    (longestPermMatrix n R * altSignDiag n R * A) i j = (-1 : R) ^ (i.rev : ℕ) * A i.rev j := by
  rw [Matrix.mul_assoc, longestPermMatrix_mul, submatrix_apply, id_eq, altSignDiag_mul_apply]

/-- Strictly increasing inclusion of the left block `Fin n` into `{0, \dots, n - 1} \subseteq
\mathrm{Fin}(2n)`. -/
def postnikovLeftEmb (n : ℕ) : Fin n ↪o Fin (2 * n) :=
  Fin.castLEOrderEmb (by omega)

@[simp, grind =]
theorem postnikovLeftEmb_apply {n : ℕ} (i : Fin n) :
    (postnikovLeftEmb n i : ℕ) = i.1 := by rfl

/-- Strictly increasing inclusion of the right block `Fin n` into `{n, \dots, 2n - 1} \subseteq
\mathrm{Fin}(2n)` given by `j ↦ n + j`. -/
def postnikovRightEmb (n : ℕ) : Fin n ↪o Fin (2 * n) where
  toFun j := ⟨n + j.1, by omega⟩
  inj' a b h := by ext; have hv := congrArg Fin.val h; dsimp at hv; omega
  map_rel_iff' := by
    intro a b; change n + a.1 ≤ n + b.1 ↔ a ≤ b; rw [Fin.le_iff_val_le_val]; omega

@[simp, grind =]
theorem postnikovRightEmb_apply {n : ℕ} (j : Fin n) :
    (postnikovRightEmb n j : ℕ) = n + j.1 := by rfl

/-- **Postnikov's boundary-measurement chart matrix**
$\psi(A) = (\mathrm{Id}_n \mid \omega_0 D_n A) \in R^{n \times 2n}$ associated to an $n \times n$
matrix `A`. -/
def postnikovMatrix {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin (2 * n)) R :=
  Matrix.of fun i j ↦
    if hj : j.1 < n then (1 : Matrix (Fin n) (Fin n) R) i ⟨j.1, hj⟩
    else (longestPermMatrix n R * altSignDiag n R * A) i ⟨j.1 - n, by omega⟩

theorem postnikovMatrix_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    postnikovMatrix A =
      Matrix.of fun i j ↦
        if hj : j.1 < n then (1 : Matrix (Fin n) (Fin n) R) i ⟨j.1, hj⟩
        else (longestPermMatrix n R * altSignDiag n R * A) i ⟨j.1 - n, by omega⟩ := by rfl

theorem postnikovMatrix_apply_of_lt {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) {j : Fin (2 * n)} (hj : j.1 < n) :
    postnikovMatrix A i j = (1 : Matrix (Fin n) (Fin n) R) i ⟨j.1, hj⟩ := by
  simp [postnikovMatrix_def, hj]

theorem postnikovMatrix_apply_of_le {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) {j : Fin (2 * n)} (hj : n ≤ j.1) :
    postnikovMatrix A i j =
      (longestPermMatrix n R * altSignDiag n R * A) i ⟨j.1 - n, by omega⟩ := by
  have hnot : ¬ j.1 < n := by omega
  simp [postnikovMatrix_def, hnot]

@[simp, grind =]
theorem postnikovMatrix_postnikovLeftEmb {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i c : Fin n) :
    postnikovMatrix A i (postnikovLeftEmb n c) = (1 : Matrix (Fin n) (Fin n) R) i c := by
  have hlt : (postnikovLeftEmb n c : ℕ) < n := by simp [c.2]
  rw [postnikovMatrix_apply_of_lt A i hlt]; congr 1

@[simp, grind =]
theorem postnikovMatrix_postnikovRightEmb {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i c : Fin n) :
    postnikovMatrix A i (postnikovRightEmb n c) = (-1 : R) ^ (i.rev : ℕ) * A i.rev c := by
  have hge : n ≤ (postnikovRightEmb n c : ℕ) := by simp
  rw [postnikovMatrix_apply_of_le A i hge]
  have hsub : (⟨(postnikovRightEmb n c : ℕ) - n, by omega⟩ : Fin n) = c := by ext; simp
  rw [hsub, longestPermMatrix_mul_altSignDiag_mul_apply]

/-- Bridge identifying `Matrix.postnikovMatrix A` with `Matrix.pluckerChartLift` of
$\omega_0 D_n A$ along `finSumFinEquiv` and `2 * n = n + n`. -/
theorem postnikovMatrix_eq_pluckerChartLift {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    postnikovMatrix A =
      (pluckerChartLift (longestPermMatrix n R * altSignDiag n R * A)).submatrix id
        (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm := by
  ext i j
  by_cases hj : j.1 < n
  · have heq :
        (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm j = Sum.inl ⟨j.1, hj⟩ := by
      apply (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).injective; ext; simp
    rw [postnikovMatrix_apply_of_lt A i hj, submatrix_apply, id_eq, heq, pluckerChartLift_apply_inl]
  · have hge : n ≤ j.1 := by omega
    have heq :
        (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm j =
          Sum.inr ⟨j.1 - n, by omega⟩ := by
      apply (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).injective; ext; simp; omega
    rw [postnikovMatrix_apply_of_le A i hge, submatrix_apply, id_eq, heq,
      pluckerChartLift_apply_inr]

/-- The initial $n \times n$ submatrix of `Matrix.postnikovMatrix A` is the identity matrix. -/
@[simp]
theorem pluckerSubmatrix_postnikovMatrix_left {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (postnikovMatrix A).pluckerSubmatrix (postnikovLeftEmb n) = 1 := by
  ext i j; rw [pluckerSubmatrix_apply, postnikovMatrix_postnikovLeftEmb]

/-- `Matrix.postnikovMatrix A` is Plücker-normalized on the initial $n$ columns
`Matrix.postnikovLeftEmb n`. -/
theorem isPluckerNormalized_postnikovMatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (postnikovMatrix A).IsPluckerNormalized (postnikovLeftEmb n) := by
  rw [isPluckerNormalized_iff, pluckerSubmatrix_postnikovMatrix_left]

/-- The initial Plücker minor of `Matrix.postnikovMatrix A` equals $1$. -/
@[simp]
theorem pluckerMinor_postnikovMatrix_left {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (postnikovMatrix A).pluckerMinor (postnikovLeftEmb n) = 1 :=
  (isPluckerNormalized_postnikovMatrix A).pluckerMinor_eq_one

/-- `Matrix.postnikovMatrix A` lies in the initial Plücker chart `Matrix.postnikovLeftEmb n`. -/
theorem inPluckerChart_postnikovMatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (postnikovMatrix A).InPluckerChart (postnikovLeftEmb n) :=
  (isPluckerNormalized_postnikovMatrix A).inPluckerChart

/-- `Matrix.postnikovMatrix` is injective over any commutative ring. -/
theorem postnikovMatrix_injective {n : ℕ} {R : Type*} [CommRing R] :
    Function.Injective (postnikovMatrix (n := n) (R := R)) := by
  intro A₁ A₂ h; ext i j
  have hentry := congrFun (congrFun h i.rev) (postnikovRightEmb n j)
  simp only [postnikovMatrix_postnikovRightEmb, Fin.rev_rev] at hentry
  have hmul := congrArg (fun x ↦ (-1 : R) ^ (i : ℕ) * x) hentry
  simpa [← mul_assoc, ← pow_add, ← two_mul, pow_mul] using hmul

end PostnikovMatrix

/-! ### 4. Postnikov's exact maximal-minor identity -/

section PostnikovMinorIdentity

/-- Column subset of `Fin (2 * n)` obtained by retaining `Iᶜ` in the left block `{0, \dots, n - 1}`
and selecting `J` in the right block `{n, \dots, 2n - 1}`. -/
def postnikovColFinset {n : ℕ} (I J : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  Iᶜ.map (postnikovLeftEmb n).toEmbedding ∪ J.map (postnikovRightEmb n).toEmbedding

theorem postnikovColFinset_def {n : ℕ} (I J : Finset (Fin n)) :
    postnikovColFinset I J =
      Iᶜ.map (postnikovLeftEmb n).toEmbedding ∪ J.map (postnikovRightEmb n).toEmbedding := by rfl

private theorem disjoint_postnikovColFinset_parts {n : ℕ} (I J : Finset (Fin n)) :
    Disjoint (Iᶜ.map (postnikovLeftEmb n).toEmbedding)
      (J.map (postnikovRightEmb n).toEmbedding) := by
  rw [Finset.disjoint_left]; intro x hxL hxR
  rcases Finset.mem_map.mp hxL with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp hxR with ⟨b, _, hEq⟩
  have hv := congrArg Fin.val hEq
  simp only [RelEmbedding.coe_toEmbedding, postnikovRightEmb_apply, postnikovLeftEmb_apply] at hv
  omega

/-- Whenever `I.card = J.card`, `Matrix.postnikovColFinset I J` has cardinality `n`. -/
@[simp]
theorem card_postnikovColFinset {n : ℕ} {I J : Finset (Fin n)} (hIJ : I.card = J.card) :
    (postnikovColFinset I J).card = n := by
  rw [postnikovColFinset_def, Finset.card_union_of_disjoint (disjoint_postnikovColFinset_parts I J),
    Finset.card_map, Finset.card_map, Finset.card_compl, Fintype.card_fin, ← hIJ]
  have hle : I.card ≤ n := by simpa using I.card_le_univ
  omega

/-- Reversed row index subset $\mathrm{Inv}(I) = \{n - 1 - i \mid i \in I\} \subseteq
\mathrm{Fin}\,n$. -/
def postnikovRevFinset {n : ℕ} (I : Finset (Fin n)) : Finset (Fin n) :=
  I.map ⟨Fin.rev, Fin.rev_injective⟩

theorem postnikovRevFinset_def {n : ℕ} (I : Finset (Fin n)) :
    postnikovRevFinset I = I.map ⟨Fin.rev, Fin.rev_injective⟩ := by rfl

@[simp]
theorem card_postnikovRevFinset {n : ℕ} (I : Finset (Fin n)) :
    (postnikovRevFinset I).card = I.card := Finset.card_map _

@[simp]
theorem postnikovRevFinset_involutive {n : ℕ} (I : Finset (Fin n)) :
    postnikovRevFinset (postnikovRevFinset I) = I := by
  ext x; simp [postnikovRevFinset_def, Fin.rev_eq_iff]

/-- Set of indices in `{0, \dots, n - 1}` omitted from the range of a column selection
`cols : Fin n ↪o Fin (2 * n)`. -/
def postnikovLeftOmitted {n : ℕ} (cols : Fin n ↪o Fin (2 * n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ postnikovLeftEmb n i ∉ Set.range cols

@[simp, grind =]
theorem mem_postnikovLeftOmitted_iff {n : ℕ} {cols : Fin n ↪o Fin (2 * n)} {i : Fin n} :
    i ∈ postnikovLeftOmitted cols ↔ postnikovLeftEmb n i ∉ Set.range cols := by
  simp [postnikovLeftOmitted]

/-- Set of indices in `{0, \dots, n - 1}` whose right-shifted column `n + j` belongs to the range
of `cols : Fin n ↪o Fin (2 * n)`. -/
def postnikovRightSelected {n : ℕ} (cols : Fin n ↪o Fin (2 * n)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ postnikovRightEmb n j ∈ Set.range cols

@[simp, grind =]
theorem mem_postnikovRightSelected_iff {n : ℕ} {cols : Fin n ↪o Fin (2 * n)} {j : Fin n} :
    j ∈ postnikovRightSelected cols ↔ postnikovRightEmb n j ∈ Set.range cols := by
  simp [postnikovRightSelected]

/-- Every $n$-column selection `cols : Fin n ↪o Fin (2 * n)` is reconstructed as
`Matrix.postnikovColFinset (postnikovLeftOmitted cols) (postnikovRightSelected cols)`. -/
theorem postnikovColFinset_leftOmitted_rightSelected {n : ℕ} (cols : Fin n ↪o Fin (2 * n)) :
    postnikovColFinset (postnikovLeftOmitted cols) (postnikovRightSelected cols) =
      Finset.univ.map cols.toEmbedding := by
  ext x
  by_cases hx : x.1 < n
  · have hxL : postnikovLeftEmb n ⟨x.1, hx⟩ = x := by ext; simp
    have hnotR : x ∉ (postnikovRightSelected cols).map (postnikovRightEmb n).toEmbedding := by
      intro hmem; rcases Finset.mem_map.mp hmem with ⟨b, _, hb⟩
      have hv := congrArg Fin.val hb
      simp only [RelEmbedding.coe_toEmbedding, postnikovRightEmb_apply] at hv; omega
    simp only [postnikovColFinset_def, Finset.mem_union, hnotR, or_false, Finset.mem_map,
      Finset.mem_compl, mem_postnikovLeftOmitted_iff, not_not, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha, fun hr ↦ ⟨⟨x.1, hx⟩, by simpa [hxL] using hr, hxL⟩⟩
  · have hge : n ≤ x.1 := by omega
    have hxR : postnikovRightEmb n ⟨x.1 - n, by omega⟩ = x := by ext; simp; omega
    have hnotL : x ∉ (postnikovLeftOmitted cols)ᶜ.map (postnikovLeftEmb n).toEmbedding := by
      intro hmem; rcases Finset.mem_map.mp hmem with ⟨a, _, ha⟩
      have hv := congrArg Fin.val ha
      simp only [RelEmbedding.coe_toEmbedding, postnikovLeftEmb_apply] at hv; omega
    simp only [postnikovColFinset_def, Finset.mem_union, hnotL, false_or, Finset.mem_map,
      mem_postnikovRightSelected_iff, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨b, hb, hEq⟩ ↦ hEq ▸ hb,
      fun hr ↦ ⟨⟨x.1 - n, by omega⟩, by simpa [hxR] using hr, hxR⟩⟩

/-- For every $n$-column selection `cols : Fin n ↪o Fin (2 * n)`, the number of omitted left
columns equals the number of selected right columns. -/
theorem card_postnikovLeftOmitted_eq_card_postnikovRightSelected {n : ℕ}
    (cols : Fin n ↪o Fin (2 * n)) :
    (postnikovLeftOmitted cols).card = (postnikovRightSelected cols).card := by
  have hcard := congrArg Finset.card (postnikovColFinset_leftOmitted_rightSelected cols)
  rw [postnikovColFinset_def,
    Finset.card_union_of_disjoint (disjoint_postnikovColFinset_parts _ _),
    Finset.card_map, Finset.card_map, Finset.card_map, Finset.card_compl, Finset.card_univ,
    Fintype.card_fin] at hcard
  have hle : (postnikovLeftOmitted cols).card ≤ n := by
    simpa using (postnikovLeftOmitted cols).card_le_univ
  omega

private theorem sign_eq_signAux {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  rcases n with _ | _ | m
  · exact Subsingleton.elim σ 1 ▸ by simp
  · have h1 : σ = 1 := Equiv.ext fun x ↦ by ext; omega
    subst h1; simp
  · let s : Equiv.Perm (Fin (m + 2)) →* ℤˣ :=
      MonoidHom.mk' Equiv.Perm.signAux Equiv.Perm.signAux_mul
    have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
    have hs : Function.Surjective s := fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, by simp [s]⟩
      · exact ⟨Equiv.swap 0 1, Equiv.Perm.signAux_swap h01⟩
    exact (DFunLike.congr_fun (Equiv.Perm.eq_sign_of_surjective_hom hs) σ).symm

private theorem sum_fin_rev_val (k : ℕ) :
    (∑ b : Fin k, (b.rev : ℕ)) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.rev_zero, Fin.val_last]
    have htail : (∑ i : Fin m, ((i.succ).rev : ℕ)) = ∑ i : Fin m, (i.rev : ℕ) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.rev_succ]
    rw [htail, ih, add_choose_two_eq, Nat.add_sub_cancel]

private theorem card_filter_lt_compl_orderEmb {n : ℕ} (I : Finset (Fin n)) (b : Fin I.card) :
    (Finset.univ.filter fun a : Fin Iᶜ.card ↦
      I.orderEmbOfFin rfl b < Iᶜ.orderEmbOfFin rfl a).card =
      ((I.orderEmbOfFin rfl b).rev : ℕ) - (b.rev : ℕ) := by
  let iEmb := I.orderEmbOfFin rfl
  let iComplEmb := Iᶜ.orderEmbOfFin rfl
  change (Finset.univ.filter fun a : Fin Iᶜ.card ↦ iEmb b < iComplEmb a).card =
    ((iEmb b).rev : ℕ) - (b.rev : ℕ)
  have hcardC :
      (Finset.univ.filter fun a : Fin Iᶜ.card ↦ iEmb b < iComplEmb a).card =
        (Iᶜ.filter fun r : Fin n ↦ iEmb b < r).card := by
    refine Finset.card_bij (fun a _ ↦ iComplEmb a)
      (fun a ha ↦ Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem Iᶜ rfl a, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h ↦ iComplEmb.injective h) fun r hr ↦ ?_
    have hrC : r ∈ ((Iᶜ : Finset (Fin n)) : Set (Fin n)) :=
      Finset.mem_coe.mpr (Finset.mem_filter.mp hr).1
    rw [← Finset.range_orderEmbOfFin Iᶜ rfl] at hrC
    rcases hrC with ⟨a, rfl⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp hr).2⟩, rfl⟩
  have hcardI :
      (Finset.Ioi b).card = (I.filter fun r : Fin n ↦ iEmb b < r).card := by
    refine Finset.card_bij (fun c _ ↦ iEmb c)
      (fun c hc ↦ Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem I rfl c, iEmb.strictMono (Finset.mem_Ioi.mp hc)⟩)
      (fun _ _ _ _ h ↦ iEmb.injective h) fun r hr ↦ ?_
    have hrI : r ∈ (I : Set (Fin n)) := Finset.mem_coe.mpr (Finset.mem_filter.mp hr).1
    rw [← Finset.range_orderEmbOfFin I rfl] at hrI
    rcases hrI with ⟨c, rfl⟩
    exact ⟨c, Finset.mem_Ioi.mpr (iEmb.lt_iff_lt.mp (Finset.mem_filter.mp hr).2), rfl⟩
  have hunion :
      (Iᶜ.filter fun r : Fin n ↦ iEmb b < r) ∪ (I.filter fun r : Fin n ↦ iEmb b < r) =
        Finset.Ioi (iEmb b) := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_Ioi]; tauto
  have hsum := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_left),
    ← hcardC, ← hcardI, Fin.card_Ioi, Fin.card_Ioi] at hsum
  have hb1 : (iEmb b : ℕ) < n := (iEmb b).2
  have hb2 : (b : ℕ) < I.card := b.2
  have hrev1 : ((iEmb b).rev : ℕ) = n - ((iEmb b : ℕ) + 1) := Fin.val_rev (iEmb b)
  have hrev2 : (b.rev : ℕ) = I.card - ((b : ℕ) + 1) := Fin.val_rev b
  omega

private noncomputable def splitRowEquiv {n : ℕ} (I : Finset (Fin n)) :
    Fin Iᶜ.card ⊕ Fin I.card ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (Iᶜ.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro (a₁ | b₁) (a₂ | b₂) h
      · exact congrArg Sum.inl ((Iᶜ.orderEmbOfFin rfl).injective h)
      · exfalso; dsimp only [Sum.elim_inl, Sum.elim_inr] at h
        exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl a₁)
          (h ▸ Finset.orderEmbOfFin_mem I rfl b₂)
      · exfalso; dsimp only [Sum.elim_inl, Sum.elim_inr] at h
        exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl a₂)
          (h ▸ Finset.orderEmbOfFin_mem I rfl b₁)
      · exact congrArg Sum.inr ((I.orderEmbOfFin rfl).injective h)
    · simp only [Fintype.card_sum, Finset.card_compl, Fintype.card_fin]
      have hle : I.card ≤ n := by simpa using I.card_le_univ
      omega

private theorem card_compl_add_card {n : ℕ} (I : Finset (Fin n)) :
    Iᶜ.card + I.card = n := by
  rw [Finset.card_compl, Fintype.card_fin]
  have hle : I.card ≤ n := by simpa using I.card_le_univ
  omega

private theorem sign_splitRowPerm {n : ℕ} (I : Finset (Fin n)) :
    (Equiv.Perm.sign
        ((finSumFinEquiv.trans (finCongr (card_compl_add_card I))).symm.trans
          (splitRowEquiv I)) : ℤ) =
      (-1 : ℤ) ^ (∑ b : Fin I.card, (((I.orderEmbOfFin rfl b).rev : ℕ) - (b.rev : ℕ))) := by
  let e : Fin Iᶜ.card ⊕ Fin I.card ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (card_compl_add_card I))
  let σ : Equiv.Perm (Fin n) := e.symm.trans (splitRowEquiv I)
  have hσ : ∀ u, σ (e u) = splitRowEquiv I u := fun u ↦ by simp [σ]
  have he_inl : ∀ a : Fin Iᶜ.card, (e (Sum.inl a) : ℕ) = a.1 := fun a ↦ by simp [e]
  have he_inr : ∀ b : Fin I.card, (e (Sum.inr b) : ℕ) = Iᶜ.card + b.1 := fun b ↦ by simp [e]
  rw [sign_eq_signAux]
  have hprod :
      (Equiv.Perm.signAux σ : ℤ) =
        (-1 : ℤ) ^ ((Equiv.Perm.finPairsLT n).filter fun x ↦ σ x.1 ≤ σ x.2).card := by
    change (Units.coeHom ℤ) (Equiv.Perm.signAux σ) = _
    rw [Equiv.Perm.signAux, map_prod]
    simp only [apply_ite (Units.coeHom ℤ), map_one, Finset.prod_ite, Finset.prod_const]
    norm_num
  rw [hprod]; congr 1
  let Sprod : Finset (Fin I.card × Fin Iᶜ.card) :=
    Finset.univ.filter fun p ↦ I.orderEmbOfFin rfl p.1 < Iᶜ.orderEmbOfFin rfl p.2
  have hbij :
      Sprod.card = ((Equiv.Perm.finPairsLT n).filter fun x ↦ σ x.1 ≤ σ x.2).card := by
    refine Finset.card_bij (fun p _ ↦ (⟨e (Sum.inr p.1), e (Sum.inl p.2)⟩ : Σ _ : Fin n, Fin n))
      (fun ⟨b, a⟩ hp ↦ ?_) (fun ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h ↦ ?_) (fun ⟨x₁, x₂⟩ hx ↦ ?_)
    · have hlt : I.orderEmbOfFin rfl b < Iᶜ.orderEmbOfFin rfl a := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
      exact ⟨by rw [Fin.lt_def, he_inl, he_inr]; omega, by rw [hσ, hσ]; exact hlt.le⟩
    · rcases Sigma.mk.inj_iff.mp h with ⟨h₁, h₂⟩
      rw [heq_eq_eq] at h₂
      exact Prod.ext (Sum.inr_injective (e.injective h₁)) (Sum.inl_injective (e.injective h₂))
    · rcases Finset.mem_filter.mp hx with ⟨hpair, hle⟩
      have hxlt : x₂ < x₁ := Equiv.Perm.mem_finPairsLT.mp hpair
      obtain ⟨u₁, rfl⟩ := e.surjective x₁; obtain ⟨u₂, rfl⟩ := e.surjective x₂
      rw [hσ, hσ] at hle
      rcases u₁ with a₁ | b₁ <;> rcases u₂ with a₂ | b₂
      · exfalso; rw [Fin.lt_def, he_inl, he_inl, ← Fin.lt_def] at hxlt
        exact not_le_of_gt ((Iᶜ.orderEmbOfFin rfl).strictMono hxlt) hle
      · exfalso; rw [Fin.lt_def, he_inl, he_inr] at hxlt; omega
      · refine ⟨(b₁, a₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle ?_⟩, rfl⟩
        exact fun heq ↦ Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl a₂)
          (heq ▸ Finset.orderEmbOfFin_mem I rfl b₁)
      · exfalso; rw [Fin.lt_def, he_inr, he_inr] at hxlt
        exact not_le_of_gt ((I.orderEmbOfFin rfl).strictMono (by rw [Fin.lt_def]; omega)) hle
  rw [← hbij]
  let Ssigma : Finset (Σ _ : Fin I.card, Fin Iᶜ.card) :=
    Finset.univ.sigma fun b : Fin I.card ↦
      Finset.univ.filter fun a : Fin Iᶜ.card ↦
        I.orderEmbOfFin rfl b < Iᶜ.orderEmbOfFin rfl a
  have hsigmaBij : Sprod.card = Ssigma.card := by
    refine Finset.card_bij (fun p _ ↦ (⟨p.1, p.2⟩ : Σ _ : Fin I.card, Fin Iᶜ.card))
      (fun ⟨b, a⟩ hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp hp).2⟩⟩)
      (fun ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h ↦ by
        rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h₂⟩; rw [heq_eq_eq] at h₂; exact Prod.ext rfl h₂)
      (fun ⟨b, a⟩ hp ↦ ⟨(b, a), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, rfl⟩)
  rw [hsigmaBij, Finset.card_sigma]
  exact Finset.sum_congr rfl fun b _ ↦ card_filter_lt_compl_orderEmb I b

private theorem postnikov_sign_exponent_even {n : ℕ} (I : Finset (Fin n)) :
    (∑ b : Fin I.card, (((I.orderEmbOfFin rfl b).rev : ℕ) - (b.rev : ℕ))) +
      (∑ b : Fin I.card, ((I.orderEmbOfFin rfl b).rev : ℕ)) +
      I.card * (I.card - 1) / 2 =
    2 * (∑ b : Fin I.card, ((I.orderEmbOfFin rfl b).rev : ℕ)) := by
  rw [← sum_fin_rev_val I.card, add_assoc,
    add_comm (∑ b : Fin I.card, ((I.orderEmbOfFin rfl b).rev : ℕ)), ← add_assoc]
  have hsubAdd :
      (∑ b : Fin I.card, (((I.orderEmbOfFin rfl b).rev : ℕ) - (b.rev : ℕ))) +
        (∑ b : Fin I.card, (b.rev : ℕ)) =
      ∑ b : Fin I.card, ((I.orderEmbOfFin rfl b).rev : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ Nat.sub_add_cancel ?_
    have hleIoi : (Finset.Ioi b).card ≤ (Finset.Ioi (I.orderEmbOfFin rfl b)).card := by
      rw [← Finset.card_map (I.orderEmbOfFin rfl).toEmbedding]
      refine Finset.card_le_card fun r hr ↦ ?_
      rcases Finset.mem_map.mp hr with ⟨c, hc, rfl⟩
      exact Finset.mem_Ioi.mpr ((I.orderEmbOfFin rfl).strictMono (Finset.mem_Ioi.mp hc))
    rw [Fin.card_Ioi, Fin.card_Ioi] at hleIoi
    have hb1 : (I.orderEmbOfFin rfl b : ℕ) < n := (I.orderEmbOfFin rfl b).2
    have hb2 : (b : ℕ) < I.card := b.2
    have hrev1 := Fin.val_rev (I.orderEmbOfFin rfl b)
    have hrev2 := Fin.val_rev b
    omega
  rw [hsubAdd, two_mul]

/-- **Postnikov's Exact Maximal-Minor Identity (forward subset form)**: for any subsets
`I, J : Finset (Fin n)` of equal cardinality `I.card = J.card`, the maximal minor of
`Matrix.postnikovMatrix A` on `Matrix.postnikovColFinset I J` equals the minor of `A` on the
reversed row subset `Matrix.postnikovRevFinset I` and column subset `J` with exact sign $+1$. -/
theorem pluckerMinor_postnikovMatrix_postnikovColFinset {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {I J : Finset (Fin n)} (hIJ : I.card = J.card)
    (hS : (postnikovColFinset I J).card = n := card_postnikovColFinset hIJ)
    (hI : (postnikovRevFinset I).card = J.card := (card_postnikovRevFinset I).trans hIJ) :
    (postnikovMatrix A).pluckerMinor ((postnikovColFinset I J).orderEmbOfFin hS) =
      (A.submatrix ((postnikovRevFinset I).orderEmbOfFin hI) (J.orderEmbOfFin rfl)).det := by
  let e : Fin Iᶜ.card ⊕ Fin I.card ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (card_compl_add_card I))
  have he_inl : ∀ a : Fin Iᶜ.card, (e (Sum.inl a) : ℕ) = a.1 := fun a ↦ by simp [e]
  have he_inr : ∀ b : Fin I.card, (e (Sum.inr b) : ℕ) = Iᶜ.card + b.1 := fun b ↦ by simp [e]
  let jCast : Fin I.card ≃o Fin J.card := Fin.castOrderIso hIJ
  let colSum : Fin Iᶜ.card ⊕ Fin I.card → Fin (2 * n) :=
    Sum.elim (postnikovLeftEmb n ∘ Iᶜ.orderEmbOfFin rfl)
      (postnikovRightEmb n ∘ J.orderEmbOfFin rfl ∘ jCast)
  have hcolEq : colSum ∘ e.symm = ⇑((postnikovColFinset I J).orderEmbOfFin hS) := by
    refine Finset.orderEmbOfFin_unique hS (fun x ↦ ?_) (fun x₁ x₂ hx ↦ ?_)
    · obtain ⟨u, rfl⟩ := e.surjective x
      simp only [Function.comp_apply, Equiv.symm_apply_apply, colSum, postnikovColFinset_def,
        Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding]
      rcases u with a | b
      · exact Or.inl ⟨Iᶜ.orderEmbOfFin rfl a, Finset.orderEmbOfFin_mem Iᶜ rfl a, rfl⟩
      · exact Or.inr ⟨J.orderEmbOfFin rfl (jCast b),
          Finset.orderEmbOfFin_mem J rfl (jCast b), rfl⟩
    · obtain ⟨u₁, rfl⟩ := e.surjective x₁; obtain ⟨u₂, rfl⟩ := e.surjective x₂
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases u₁ with a₁ | b₁ <;> rcases u₂ with a₂ | b₂
      · rw [Fin.lt_def, he_inl, he_inl, ← Fin.lt_def] at hx
        exact (postnikovLeftEmb n).strictMono ((Iᶜ.orderEmbOfFin rfl).strictMono hx)
      · simp only [colSum, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
        rw [Fin.lt_def, postnikovLeftEmb_apply, postnikovRightEmb_apply]
        have hlt : (Iᶜ.orderEmbOfFin rfl a₁ : ℕ) < n := (Iᶜ.orderEmbOfFin rfl a₁).2
        omega
      · exfalso; rw [Fin.lt_def, he_inl, he_inr] at hx; omega
      · rw [Fin.lt_def, he_inr, he_inr] at hx
        exact (postnikovRightEmb n).strictMono
          ((J.orderEmbOfFin rfl).strictMono (jCast.strictMono (by rw [Fin.lt_def]; omega)))
  let M : Matrix (Fin n) (Fin n) R :=
    (postnikovMatrix A).submatrix id ((postnikovColFinset I J).orderEmbOfFin hS)
  change M.det = _
  let σ : Equiv.Perm (Fin n) := e.symm.trans (splitRowEquiv I)
  have hdetσ : (M.submatrix (splitRowEquiv I) e).det = (Equiv.Perm.sign σ : R) * M.det := by
    have hsub : M.submatrix (splitRowEquiv I) e = (M.submatrix σ id).submatrix e e := by
      ext u v; simp [σ]
    rw [hsub, det_submatrix_equiv_self, det_permute]
  have hMdet : M.det = (Equiv.Perm.sign σ : R) * (M.submatrix (splitRowEquiv I) e).det := by
    rw [hdetσ, ← mul_assoc]
    have hsq : ((Equiv.Perm.sign σ : R) * (Equiv.Perm.sign σ : R)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_mul]
  let U : Matrix (Fin Iᶜ.card) (Fin I.card) R :=
    Matrix.of fun a b ↦
      postnikovMatrix A (Iᶜ.orderEmbOfFin rfl a)
        (postnikovRightEmb n (J.orderEmbOfFin rfl (jCast b)))
  let D : Matrix (Fin I.card) (Fin I.card) R :=
    Matrix.of fun a b ↦
      (-1 : R) ^ ((I.orderEmbOfFin rfl a).rev : ℕ) *
        A (I.orderEmbOfFin rfl a).rev (J.orderEmbOfFin rfl (jCast b))
  have hblocks : M.submatrix (splitRowEquiv I) e = Matrix.fromBlocks 1 U 0 D := by
    have hcole : ⇑((postnikovColFinset I J).orderEmbOfFin hS) ∘ ⇑e = colSum := by
      rw [← hcolEq, Function.comp_assoc]; ext u; simp
    ext (a | a) (b | b)
    · simp only [M, submatrix_apply, id_eq, splitRowEquiv, Equiv.ofBijective_apply, Sum.elim_inl,
        fromBlocks_apply₁₁]
      change postnikovMatrix A (Iᶜ.orderEmbOfFin rfl a)
        ((⇑((postnikovColFinset I J).orderEmbOfFin hS) ∘ ⇑e) (Sum.inl b)) = _
      rw [hcole]; simp [colSum, Matrix.one_apply, (Iᶜ.orderEmbOfFin rfl).injective.eq_iff]
    · simp only [M, submatrix_apply, id_eq, splitRowEquiv, Equiv.ofBijective_apply, Sum.elim_inl,
        fromBlocks_apply₁₂]
      change postnikovMatrix A (Iᶜ.orderEmbOfFin rfl a)
        ((⇑((postnikovColFinset I J).orderEmbOfFin hS) ∘ ⇑e) (Sum.inr b)) = _
      rw [hcole]; rfl
    · simp only [M, submatrix_apply, id_eq, splitRowEquiv, Equiv.ofBijective_apply, Sum.elim_inr,
        fromBlocks_apply₂₁]
      change postnikovMatrix A (I.orderEmbOfFin rfl a)
        ((⇑((postnikovColFinset I J).orderEmbOfFin hS) ∘ ⇑e) (Sum.inl b)) = 0
      rw [hcole]
      simp only [colSum, Sum.elim_inl, Function.comp_apply, postnikovMatrix_postnikovLeftEmb,
        Matrix.one_apply, ite_eq_right_iff]
      exact fun heq ↦ absurd (heq ▸ Finset.orderEmbOfFin_mem I rfl a)
        (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl b))
    · simp only [M, submatrix_apply, id_eq, splitRowEquiv, Equiv.ofBijective_apply, Sum.elim_inr,
        fromBlocks_apply₂₂]
      change postnikovMatrix A (I.orderEmbOfFin rfl a)
        ((⇑((postnikovColFinset I J).orderEmbOfFin hS) ∘ ⇑e) (Sum.inr b)) = _
      rw [hcole]; dsimp only [colSum, Sum.elim_inr, Function.comp_apply, D, of_apply]
      rw [postnikovMatrix_postnikovRightEmb]
  have hD :
      D = Matrix.diagonal (fun a : Fin I.card ↦ (-1 : R) ^ ((I.orderEmbOfFin rfl a).rev : ℕ)) *
        A.submatrix (Fin.rev ∘ I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl ∘ jCast) := by
    ext a b; simp [D, diagonal_mul]
  have hrevEq :
      Fin.rev ∘ ⇑(I.orderEmbOfFin rfl) ∘ Fin.rev =
        ⇑((postnikovRevFinset I).orderEmbOfFin (card_postnikovRevFinset I)) := by
    refine Finset.orderEmbOfFin_unique (card_postnikovRevFinset I)
      (fun a ↦ by simp [postnikovRevFinset_def, Finset.orderEmbOfFin_mem]) fun a₁ a₂ ha ↦ ?_
    simp only [Function.comp_apply, Fin.rev_lt_rev]
    exact (I.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr ha)
  have hjCastDet :
      (A.submatrix (Fin.rev ∘ ⇑(I.orderEmbOfFin rfl) ∘ Fin.rev)
        (J.orderEmbOfFin rfl ∘ jCast)).det =
      (A.submatrix ((postnikovRevFinset I).orderEmbOfFin hI) (J.orderEmbOfFin rfl)).det := by
    rw [hrevEq]
    have hcastRowEq :
        (fun a : Fin I.card ↦ (postnikovRevFinset I).orderEmbOfFin hI (jCast a)) =
          ⇑((postnikovRevFinset I).orderEmbOfFin (card_postnikovRevFinset I)) :=
      Finset.orderEmbOfFin_unique (card_postnikovRevFinset I)
        (fun a ↦ Finset.orderEmbOfFin_mem _ hI (jCast a))
        (((postnikovRevFinset I).orderEmbOfFin hI).strictMono.comp jCast.strictMono)
    have hsubEq :
        A.submatrix ((postnikovRevFinset I).orderEmbOfFin (card_postnikovRevFinset I))
          (J.orderEmbOfFin rfl ∘ jCast) =
        (A.submatrix ((postnikovRevFinset I).orderEmbOfFin hI)
          (J.orderEmbOfFin rfl)).submatrix jCast.toEquiv jCast.toEquiv := by
      ext a b; simp [congrFun hcastRowEq.symm a]
    rw [hsubEq, det_submatrix_equiv_self]
  have hDdet :
      D.det =
        (-1 : R) ^ (∑ b : Fin I.card, ((I.orderEmbOfFin rfl b).rev : ℕ)) *
          ((-1 : R) ^ (I.card * (I.card - 1) / 2) *
            (A.submatrix ((postnikovRevFinset I).orderEmbOfFin hI) (J.orderEmbOfFin rfl)).det) := by
    rw [hD, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]; congr 1
    have hrevSub :
        A.submatrix (Fin.rev ∘ I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl ∘ jCast) =
          (A.submatrix (Fin.rev ∘ ⇑(I.orderEmbOfFin rfl) ∘ Fin.rev)
            (J.orderEmbOfFin rfl ∘ jCast)).submatrix Fin.rev id := by ext a b; simp
    rw [hrevSub, det_submatrix_rev_left, hjCastDet]
  have hsignR :
      (Equiv.Perm.sign σ : R) =
        (-1 : R) ^ (∑ b : Fin I.card, (((I.orderEmbOfFin rfl b).rev : ℕ) - (b.rev : ℕ))) := by
    simpa [σ, e] using congrArg (Int.cast (R := R)) (sign_splitRowPerm I)
  rw [hMdet, hblocks, det_fromBlocks_zero₂₁, det_one, one_mul, hDdet, hsignR,
    ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, postnikov_sign_exponent_even I,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Postnikov's Exact Maximal-Minor Identity**: for every strictly increasing column selection
`cols : Fin n ↪o Fin (2 * n)` of `Matrix.postnikovMatrix A`, the corresponding maximal minor equals
the minor of `A` on rows `Matrix.postnikovRevFinset (postnikovLeftOmitted cols)` and columns
`Matrix.postnikovRightSelected cols` with exact sign $+1$. -/
theorem pluckerMinor_postnikovMatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (cols : Fin n ↪o Fin (2 * n))
    (hI : (postnikovRevFinset (postnikovLeftOmitted cols)).card =
      (postnikovRightSelected cols).card :=
      (card_postnikovRevFinset _).trans
        (card_postnikovLeftOmitted_eq_card_postnikovRightSelected cols)) :
    (postnikovMatrix A).pluckerMinor cols =
      (A.submatrix
        ((postnikovRevFinset (postnikovLeftOmitted cols)).orderEmbOfFin hI)
        ((postnikovRightSelected cols).orderEmbOfFin rfl)).det := by
  have hIJ := card_postnikovLeftOmitted_eq_card_postnikovRightSelected cols
  have hS := card_postnikovColFinset hIJ
  have hcolsEq :
      (cols : Fin n → Fin (2 * n)) =
        ⇑((postnikovColFinset (postnikovLeftOmitted cols)
          (postnikovRightSelected cols)).orderEmbOfFin hS) := by
    refine Finset.orderEmbOfFin_unique (f := cols) hS (fun x ↦ ?_) cols.strictMono
    rw [postnikovColFinset_leftOmitted_rightSelected]
    exact Finset.mem_map_of_mem cols.toEmbedding (Finset.mem_univ x)
  rw [hcolsEq]
  exact pluckerMinor_postnikovMatrix_postnikovColFinset A hIJ hS hI

end PostnikovMinorIdentity

/-! ### 5. Main equivalence between total nonnegativity and the totally nonnegative Grassmannian -/

section MainEquivalence

/-- **Postnikov's Total-Nonnegativity Equivalence (matrix form)**: over any partially ordered
commutative ring, `Matrix.postnikovMatrix A` is Plücker-nonnegative if and only if `A` is totally
nonnegative (`Matrix.IsTotallyNonneg`). -/
theorem isPluckerNonneg_postnikovMatrix_iff {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (A : Matrix (Fin n) (Fin n) R) :
    (postnikovMatrix A).IsPluckerNonneg ↔ A.IsTotallyNonneg := by
  constructor
  · intro hP k rows cols hrows hcols
    let I' : Finset (Fin n) := Finset.univ.map ⟨rows, hrows.injective⟩
    let J : Finset (Fin n) := Finset.univ.map ⟨cols, hcols.injective⟩
    let I : Finset (Fin n) := postnikovRevFinset I'
    have hI' : I'.card = k := by simp [I']
    have hJ : J.card = k := by simp [J]
    have hIJ : I.card = J.card := by simp [I, hI', hJ]
    have hrevI : postnikovRevFinset I = I' := postnikovRevFinset_involutive I'
    have hIcard : (postnikovRevFinset I).card = J.card := (card_postnikovRevFinset I).trans hIJ
    let eJ : Fin k ≃o Fin J.card := Fin.castOrderIso hJ.symm
    have hr₁ := Finset.orderEmbOfFin_unique (f := rows) hI'
      (fun x ↦ Finset.mem_map_of_mem ⟨rows, hrows.injective⟩ (Finset.mem_univ x)) hrows
    have hr₂ := Finset.orderEmbOfFin_unique
      (f := fun a : Fin k ↦ (postnikovRevFinset I).orderEmbOfFin hIcard (eJ a)) hI'
      (fun a ↦ hrevI ▸ Finset.orderEmbOfFin_mem _ hIcard (eJ a))
      (((postnikovRevFinset I).orderEmbOfFin hIcard).strictMono.comp eJ.strictMono)
    have hc₁ := Finset.orderEmbOfFin_unique (f := cols) hJ
      (fun x ↦ Finset.mem_map_of_mem ⟨cols, hcols.injective⟩ (Finset.mem_univ x)) hcols
    have hc₂ := Finset.orderEmbOfFin_unique
      (f := fun a : Fin k ↦ J.orderEmbOfFin rfl (eJ a)) hJ
      (fun a ↦ Finset.orderEmbOfFin_mem J rfl (eJ a))
      ((J.orderEmbOfFin rfl).strictMono.comp eJ.strictMono)
    have hsub :
        A.submatrix rows cols =
          (A.submatrix ((postnikovRevFinset I).orderEmbOfFin hIcard)
            (J.orderEmbOfFin rfl)).submatrix eJ.toEquiv eJ.toEquiv := by
      ext a b
      have ha := congrFun (hr₁.trans hr₂.symm) a
      have hb := congrFun (hc₁.trans hc₂.symm) b
      simpa [submatrix_apply] using congrArg₂ A ha hb
    rw [hsub, det_submatrix_equiv_self,
      ← pluckerMinor_postnikovMatrix_postnikovColFinset A hIJ (card_postnikovColFinset hIJ) hIcard]
    exact hP _
  · intro hA cols
    rw [pluckerMinor_postnikovMatrix A cols]
    exact hA ((postnikovRevFinset (postnikovLeftOmitted cols)).orderEmbOfFin _).strictMono
      ((postnikovRightSelected cols).orderEmbOfFin rfl).strictMono

/-- **Postnikov's Grassmannian chart map** sending an $n \times n$ matrix `A` over a field `K` to
the row span of `Matrix.postnikovMatrix A` in `Grassmannian K n (Fin (2 * n) → K)`. -/
def postnikovGrassmannian {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) :
    Grassmannian K n (Fin (2 * n) → K) :=
  (inPluckerChart_postnikovMatrix A).toGrassmannian

theorem postnikovGrassmannian_def {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) :
    postnikovGrassmannian A = (inPluckerChart_postnikovMatrix A).toGrassmannian := by rfl

@[simp]
theorem postnikovGrassmannian_submodule {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) :
    (postnikovGrassmannian A).submodule = Submodule.span K (Set.range (postnikovMatrix A).row) :=
  (inPluckerChart_postnikovMatrix A).toGrassmannian_submodule

/-- `Matrix.postnikovGrassmannian` is injective over any field `K`. -/
theorem postnikovGrassmannian_injective {n : ℕ} {K : Type*} [Field K] :
    Function.Injective (postnikovGrassmannian (n := n) (K := K)) := by
  intro A₁ A₂ h
  have hnorm :=
    pluckerChartRowSpan_injective_on_isPluckerNormalized (K := K) (k := n) (postnikovLeftEmb n)
  have hEq :
      (⟨postnikovMatrix A₁, isPluckerNormalized_postnikovMatrix A₁⟩ :
        {B : Matrix (Fin n) (Fin (2 * n)) K // B.IsPluckerNormalized (postnikovLeftEmb n)}) =
      ⟨postnikovMatrix A₂, isPluckerNormalized_postnikovMatrix A₂⟩ := hnorm h
  exact postnikovMatrix_injective (Subtype.mk.inj hEq)

/-- **Postnikov's Total-Nonnegativity Equivalence (Grassmannian form)**: over any linearly ordered
field `K`, the subspace `Matrix.postnikovGrassmannian A` lies in the totally nonnegative
Grassmannian $\mathrm{Gr}^{\ge 0}(n, 2n)$ if and only if `A` is totally nonnegative. -/
theorem isTotallyNonneg_postnikovGrassmannian_iff {n : ℕ} {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix (Fin n) (Fin n) K) :
    (postnikovGrassmannian A).IsTotallyNonneg ↔ A.IsTotallyNonneg := by
  rw [Grassmannian.isTotallyNonneg_iff_pluckerMinor_sign
      (postnikovGrassmannian_submodule A).symm,
    ← isPluckerNonneg_iff, isPluckerNonneg_postnikovMatrix_iff]
  refine ⟨fun h ↦ h.elim id fun hneg ↦ ?_, Or.inl⟩
  have h1 : (postnikovMatrix A).pluckerMinor (postnikovLeftEmb n) ≤ 0 := hneg (postnikovLeftEmb n)
  rw [pluckerMinor_postnikovMatrix_left] at h1
  exact absurd h1 (not_le_of_gt zero_lt_one)

/-- Every totally nonnegative $n \times n$ matrix over a linearly ordered field defines a point of
the totally nonnegative Grassmannian via `Matrix.postnikovGrassmannian`. -/
theorem IsTotallyNonneg.isTotallyNonneg_postnikovGrassmannian {n : ℕ} {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsTotallyNonneg) : (postnikovGrassmannian A).IsTotallyNonneg :=
  (isTotallyNonneg_postnikovGrassmannian_iff A).mpr hA

end MainEquivalence

/-! ### 6. Concrete nontrivial witnesses on $\mathrm{Gr}(2, 4)$ over $\mathbb{R}$ -/

section Witnesses

/-- Upper unipotent $2 \times 2$ real matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
noncomputable def postnikovUpperUnipotent2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0

theorem postnikovUpperUnipotent2_def :
    postnikovUpperUnipotent2 =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (1 : ℝ) else if j = 1 then 1 else 0 := by rfl

/-- `Matrix.postnikovUpperUnipotent2` is totally nonnegative over $\mathbb{R}$. -/
theorem isTotallyNonneg_postnikovUpperUnipotent2 :
    postnikovUpperUnipotent2.IsTotallyNonneg := by
  intro k rows cols hrows hcols
  have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective rows hrows.injective
  interval_cases k
  · simp
  · rw [det_unique, submatrix_apply, postnikovUpperUnipotent2_def, of_apply]
    split_ifs <;> norm_num
  · rw [strictMono_fin_eq_id hrows, strictMono_fin_eq_id hcols, submatrix_id_id, det_fin_two]
    norm_num [postnikovUpperUnipotent2_def]

/-- `Matrix.postnikovMatrix Matrix.postnikovUpperUnipotent2` is Plücker-nonnegative. -/
theorem isPluckerNonneg_postnikovMatrix_upperUnipotent2 :
    (postnikovMatrix postnikovUpperUnipotent2).IsPluckerNonneg :=
  (isPluckerNonneg_postnikovMatrix_iff _).mpr isTotallyNonneg_postnikovUpperUnipotent2

/-- Entrywise positive symmetric $2 \times 2$ real matrix
$\begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$ of determinant $-3 < 0$. -/
noncomputable def postnikovIndefiniteSym2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 2

theorem postnikovIndefiniteSym2_def :
    postnikovIndefiniteSym2 = Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 2 := by rfl

/-- Despite having strictly positive entries, `Matrix.postnikovIndefiniteSym2` is not totally
nonnegative because its $2 \times 2$ determinant is $-3 < 0$. -/
theorem not_isTotallyNonneg_postnikovIndefiniteSym2 :
    ¬ postnikovIndefiniteSym2.IsTotallyNonneg := by
  intro h
  have hdet : 0 ≤ (postnikovIndefiniteSym2.submatrix (id : Fin 2 → Fin 2) id).det :=
    h strictMono_id strictMono_id
  rw [submatrix_id_id, det_fin_two] at hdet
  norm_num [postnikovIndefiniteSym2_def] at hdet

/-- `Matrix.postnikovMatrix Matrix.postnikovIndefiniteSym2` is not Plücker-nonnegative. -/
theorem not_isPluckerNonneg_postnikovMatrix_indefiniteSym2 :
    ¬ (postnikovMatrix postnikovIndefiniteSym2).IsPluckerNonneg := by
  rw [isPluckerNonneg_postnikovMatrix_iff]; exact not_isTotallyNonneg_postnikovIndefiniteSym2

end Witnesses

end Matrix

namespace Grassmannian

/-- Concrete point in `Grassmannian.TotallyNonnegGrassmannian ℝ 2 (Fin 4)` arising from the upper
unipotent matrix `Matrix.postnikovUpperUnipotent2`, with non-identity right block. -/
noncomputable def postnikovPositiveWitness24 : TotallyNonnegGrassmannian ℝ 2 (Fin 4) :=
  ⟨Matrix.postnikovGrassmannian Matrix.postnikovUpperUnipotent2,
    Matrix.isTotallyNonneg_postnikovUpperUnipotent2.isTotallyNonneg_postnikovGrassmannian⟩

/-- Non-vacuity witness: there exists a totally nonnegative $2 \times 2$ real matrix different from
`0` and `1` whose Postnikov image lies in `Grassmannian.TotallyNonnegGrassmannian ℝ 2 (Fin 4)`. -/
theorem exists_totallyNonnegGrassmannian_nonIdentity_real :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A ≠ 0 ∧ A ≠ 1 ∧ A.IsTotallyNonneg ∧
        (Matrix.postnikovGrassmannian A).IsTotallyNonneg := by
  refine ⟨Matrix.postnikovUpperUnipotent2, ?_, ?_,
    Matrix.isTotallyNonneg_postnikovUpperUnipotent2,
    Matrix.isTotallyNonneg_postnikovUpperUnipotent2.isTotallyNonneg_postnikovGrassmannian⟩
  · intro h0; have h00 := congrFun (congrFun h0 0) 0
    norm_num [Matrix.postnikovUpperUnipotent2_def] at h00
  · intro h1; have h01 := congrFun (congrFun h1 0) 1
    norm_num [Matrix.postnikovUpperUnipotent2_def, Matrix.one_apply] at h01

/-- Negative separation witness: the Postnikov Grassmannian point of the entrywise positive matrix
`Matrix.postnikovIndefiniteSym2` does not belong to $\mathrm{Gr}^{\ge 0}(2, 4)$. -/
theorem not_isTotallyNonneg_postnikovGrassmannian_indefiniteSym2 :
    ¬ (Matrix.postnikovGrassmannian Matrix.postnikovIndefiniteSym2).IsTotallyNonneg := by
  rw [Matrix.isTotallyNonneg_postnikovGrassmannian_iff]
  exact Matrix.not_isTotallyNonneg_postnikovIndefiniteSym2

end Grassmannian
