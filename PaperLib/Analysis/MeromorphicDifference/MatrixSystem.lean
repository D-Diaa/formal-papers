module

public import PaperLib.RingTheory.DifferenceRing.Operator
public import TauCeti.Algebra.OreExtension.Degree

/-!
# Fundamental Matrix Solutions, Difference Companion Matrices, and Linear Difference Closure

This module develops (under standard Lean axioms) algebraic foundations for first-order matrix
difference systems and
higher-order linear difference operators over difference rings and difference fields modeled on
canonical ring endomorphisms $\tau : R \to R$ and shift Ore extensions
$K[X; \tau, 0]$ (`TauCeti.OreExtension τ.toEqLocusFieldAlgHom 0`):

- **Fundamental matrix solutions (`RingHom.HasFundamentalMatrixSolution`)**:
  solvability of $\tau(Y) = A Y$ with $Y \in \mathrm{GL}_\iota(R)$, identity and empty-index cases,
  bijective reindexing invariance, difference gauge equivalence $A \mapsto \tau(P) A P^{-1}$ and
  constant-matrix similarity over `τ.eqLocusS (RingHom.id R)` and `τ.eqLocus (RingHom.id R)`,
  difference-homomorphism functoriality and ring-isomorphism invariance, diagonal and
  block-diagonal closure, field-level invertibility necessity, and the characteristic-zero
  $2 I_2$ obstruction over $(F, \mathrm{id}_F)$.
- **Difference companion matrices and Casorati bridge (`RingHom.diffCompanionMatrix`)**:
  the $n \times n$ companion matrix of an Ore difference operator $P \in K[X; \tau, 0]$, its
  determinant $(-1)^{m+1} p_0 / p_{m+1}$ and invertibility criterion, identification of a companion
  fundamental matrix with the Casorati matrix `τ.casoratiMatrix` of its top row, explicit
  sum-of-iterates evaluation of `AlgHom.shiftEndAlgHom`, and identification of
  `LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom P)` with `τ.linearDiffKer`.
- **Linear difference closure (`RingHom.IsNontrivialDiffEq`,
  `RingHom.IsLinearlyDifferenceClosed`)**:
  general deductions over any difference field $(K, \tau)$ in which every invertible square matrix
  admits a fundamental matrix solution, yielding arbitrary finite-index solvability,
  finite-dimensionality (`finite_ker_shiftEndAlgHom`) and exact homogeneous kernel rank/dimension
  $\dim_{K^\tau} \ker(P) = \deg(P)$ (and $\dim_{K^\tau} \mathrm{linearDiffKer}(a) = m$), linear
  difference closure when $\tau$ is inversive, surjectivity of every nonzero scalar operator,
  solvability of inhomogeneous vector systems $\tau(v) = A v + b$, and a negative witness over
  $(\mathbb{Q}, \mathrm{id})$.

## Main declarations

- `RingHom.HasFundamentalMatrixSolution`,
  `RingHom.hasFundamentalMatrixSolution_iff_generalLinearGroup`,
  `RingHom.hasFundamentalMatrixSolution_reindex_iff`,
  `RingHom.hasFundamentalMatrixSolution_gauge_iff`,
  `RingHom.hasFundamentalMatrixSolution_conj_of_map_eq`,
  `RingHom.hasFundamentalMatrixSolution_conj_of_mem_eqLocusS`,
  `RingHom.hasFundamentalMatrixSolution_conj_of_mem_eqLocus`,
  `RingHom.HasFundamentalMatrixSolution.map_hom`,
  `RingHom.hasFundamentalMatrixSolution_iff_of_ringEquiv`,
  `RingHom.hasFundamentalMatrixSolution_diagonal`,
  `RingHom.HasFundamentalMatrixSolution.fromBlocks_zero`,
  `RingHom.HasFundamentalMatrixSolution.isUnit_of_field`,
  `RingHom.not_hasFundamentalMatrixSolution_id_two_smul_one`,
  `RingHom.exists_isUnit_not_hasFundamentalMatrixSolution`: fundamental matrix solution API.
- `RingHom.diffCompanionMatrix`, `RingHom.det_diffCompanionMatrix`,
  `RingHom.isUnit_diffCompanionMatrix`,
  `RingHom.casoratiMatrix_row_zero_eq_of_mapMatrix_eq_diffCompanionMatrix_mul`,
  `RingHom.shiftEndAlgHom_apply_eq_sum`, `RingHom.shiftEndAlgHom_apply_eq_sum_range`,
  `RingHom.shiftEndAlgHom_row_zero_eq_zero_of_mapMatrix_eq_diffCompanionMatrix_mul`,
  `RingHom.ker_shiftEndAlgHom_eq_linearDiffKer`, `RingHom.finite_ker_shiftEndAlgHom`:
  difference companion matrices and Casorati bridge.
- `RingHom.IsNontrivialDiffEq`, `RingHom.IsLinearlyDifferenceClosed`,
  `RingHom.hasFundamentalMatrixSolution_of_fintype`,
  `RingHom.rank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution`,
  `RingHom.finrank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution`,
  `RingHom.finrank_linearDiffKer_eq_of_hasFundamentalMatrixSolution`,
  `RingHom.isLinearlyDifferenceClosed_of_isInversive_of_hasFundamentalMatrixSolution`,
  `RingHom.IsLinearlyDifferenceClosed.exists_shiftEndAlgHom_eq`,
  `RingHom.exists_map_vec_eq_mulVec_add_of_isInversive_of_hasFundamentalMatrixSolution`,
  `RingHom.not_isLinearlyDifferenceClosed_id_rat`: linear difference closure and general deductions.
-/

@[expose] public section

open TauCeti

namespace RingHom

/-! ### Fundamental matrix solutions of first-order difference systems -/

section FundamentalMatrixSemiring

variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]

/-- Over a semiring $R$ equipped with a ring endomorphism $\tau : R \to R$ and a finite index
type $\iota$ with decidable equality, a square matrix $A \in M_\iota(R)$ admits a fundamental
matrix solution if there exists an invertible matrix $Y \in M_\iota(R)$ satisfying
$\tau(Y) = A Y$. -/
def HasFundamentalMatrixSolution (τ : R →+* R) (A : Matrix ι ι R) : Prop :=
  ∃ Y : Matrix ι ι R, IsUnit Y ∧ τ.mapMatrix Y = A * Y

/-- Definitional equality for `RingHom.HasFundamentalMatrixSolution`. -/
theorem hasFundamentalMatrixSolution_def (τ : R →+* R) (A : Matrix ι ι R) :
    τ.HasFundamentalMatrixSolution A =
      ∃ Y : Matrix ι ι R, IsUnit Y ∧ τ.mapMatrix Y = A * Y :=
  rfl

/-- A matrix `A` has a fundamental matrix solution for `τ` iff there exists an invertible matrix
`Y` satisfying `τ.mapMatrix Y = A * Y`. -/
@[simp, grind =]
theorem hasFundamentalMatrixSolution_iff (τ : R →+* R) (A : Matrix ι ι R) :
    τ.HasFundamentalMatrixSolution A ↔
      ∃ Y : Matrix ι ι R, IsUnit Y ∧ τ.mapMatrix Y = A * Y :=
  Iff.rfl

/-- Characterization of `RingHom.HasFundamentalMatrixSolution` via entrywise `Matrix.map`. -/
theorem hasFundamentalMatrixSolution_iff_map (τ : R →+* R) (A : Matrix ι ι R) :
    τ.HasFundamentalMatrixSolution A ↔
      ∃ Y : Matrix ι ι R, IsUnit Y ∧ Y.map τ = A * Y :=
  Iff.rfl

/-- Characterization of `RingHom.HasFundamentalMatrixSolution` via elements of
`Matrix.GeneralLinearGroup`. -/
theorem hasFundamentalMatrixSolution_iff_generalLinearGroup (τ : R →+* R) (A : Matrix ι ι R) :
    τ.HasFundamentalMatrixSolution A ↔
      ∃ Y : Matrix.GeneralLinearGroup ι R, τ.mapMatrix Y.1 = A * Y.1 :=
  ⟨fun ⟨_, hY, heq⟩ ↦ ⟨hY.unit, heq⟩, fun ⟨Y, heq⟩ ↦ ⟨Y.1, Y.isUnit, heq⟩⟩

/-- The identity matrix $1_\iota \in M_\iota(R)$ admits $1_\iota$ as a fundamental matrix
solution. -/
theorem hasFundamentalMatrixSolution_one (τ : R →+* R) :
    τ.HasFundamentalMatrixSolution (1 : Matrix ι ι R) :=
  ⟨1, isUnit_one, by rw [map_one, one_mul]⟩

/-- Over any empty index type $\iota$, every $\iota \times \iota$ matrix admits a fundamental
matrix solution unconditionally. -/
theorem hasFundamentalMatrixSolution_of_isEmpty [IsEmpty ι] (τ : R →+* R) (A : Matrix ι ι R) :
    τ.HasFundamentalMatrixSolution A :=
  ⟨1, isUnit_one, Matrix.ext fun i ↦ isEmptyElim i⟩

/-- Every $0 \times 0$ matrix over $(R, \tau)$ admits a fundamental matrix solution. -/
theorem hasFundamentalMatrixSolution_fin_zero (τ : R →+* R) (A : Matrix (Fin 0) (Fin 0) R) :
    τ.HasFundamentalMatrixSolution A :=
  hasFundamentalMatrixSolution_of_isEmpty τ A

/-- Reindexing along a bijection $e : \iota \simeq \kappa$ preserves
`RingHom.HasFundamentalMatrixSolution`. -/
theorem hasFundamentalMatrixSolution_reindex_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (τ : R →+* R) (e : ι ≃ κ) (A : Matrix ι ι R) :
    τ.HasFundamentalMatrixSolution (Matrix.reindex e e A) ↔
      τ.HasFundamentalMatrixSolution A := by
  let φ : Matrix ι ι R ≃+* Matrix κ κ R := (Matrix.reindexAlgEquiv ℕ R e).toRingEquiv
  have hφ : ∀ M : Matrix ι ι R, φ M = Matrix.reindex e e M := fun _ ↦ rfl
  have hmap : ∀ M : Matrix ι ι R, τ.mapMatrix (φ M) = φ (τ.mapMatrix M) := fun M ↦ by
    ext i j; simp [hφ]
  refine ⟨fun ⟨Z, hZu, hZ⟩ ↦ ⟨φ.symm Z, hZu.map φ.symm, φ.injective ?_⟩,
    fun ⟨Y, hYu, hY⟩ ↦ ⟨φ Y, hYu.map φ, by rw [hmap, hY, map_mul, hφ A]⟩⟩
  rw [← hmap, φ.apply_symm_apply, hZ, ← hφ A, map_mul, φ.apply_symm_apply]

/-- Difference gauge transformation: if $Y$ solves $\tau(Y) = A Y$ and $P \in \mathrm{GL}_\iota(R)$,
then $Z = P Y$ solves $\tau(Z) = (\tau(P) A P^{-1}) Z$. -/
theorem HasFundamentalMatrixSolution.gauge_transform {τ : R →+* R} {A : Matrix ι ι R}
    (hA : τ.HasFundamentalMatrixSolution A) (P : Matrix.GeneralLinearGroup ι R) :
    τ.HasFundamentalMatrixSolution (τ.mapMatrix P.1 * A * (P⁻¹).1) := by
  rcases hA with ⟨Y, hYu, hY⟩
  refine ⟨P.1 * Y, P.isUnit.mul hYu, ?_⟩
  rw [map_mul, hY, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (P⁻¹).1, Units.inv_mul,
    Matrix.one_mul, ← Matrix.mul_assoc]

/-- Equivalence of `RingHom.HasFundamentalMatrixSolution` under difference gauge transformation
$A \mapsto \tau(P) A P^{-1}$ for $P \in \mathrm{GL}_\iota(R)$. -/
theorem hasFundamentalMatrixSolution_gauge_iff (τ : R →+* R) (P : Matrix.GeneralLinearGroup ι R)
    (A : Matrix ι ι R) :
    τ.HasFundamentalMatrixSolution (τ.mapMatrix P.1 * A * (P⁻¹).1) ↔
      τ.HasFundamentalMatrixSolution A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.gauge_transform P⟩
  have hback := h.gauge_transform P⁻¹
  have hinv_map : τ.mapMatrix (P⁻¹).1 * τ.mapMatrix P.1 = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hsimp : τ.mapMatrix (P⁻¹).1 * (τ.mapMatrix P.1 * A * (P⁻¹).1) * (P⁻¹⁻¹).1 = A := by
    rw [inv_inv, Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul,
      Matrix.mul_one, ← Matrix.mul_assoc, hinv_map, Matrix.one_mul]
  rwa [hsimp] at hback

/-- Functoriality of `RingHom.HasFundamentalMatrixSolution` along a difference semiring
homomorphism $f : R \to S$ satisfying $f \circ \tau_R = \tau_S \circ f$. -/
theorem HasFundamentalMatrixSolution.map_hom {S : Type*} [Semiring S]
    {τR : R →+* R} {τS : S →+* S} {f : R →+* S} (hf : f.comp τR = τS.comp f)
    {A : Matrix ι ι R} (hA : τR.HasFundamentalMatrixSolution A) :
    τS.HasFundamentalMatrixSolution (f.mapMatrix A) := by
  rcases hA with ⟨Y, hYu, hY⟩
  refine ⟨f.mapMatrix Y, hYu.map f.mapMatrix, ?_⟩
  have hcomm : τS.mapMatrix (f.mapMatrix Y) = f.mapMatrix (τR.mapMatrix Y) :=
    Matrix.ext fun i j ↦ (RingHom.congr_fun hf (Y i j)).symm
  rw [hcomm, hY, map_mul]

/-- Invariance of `RingHom.HasFundamentalMatrixSolution` along a difference ring isomorphism
$e : R \simeq_{+\cdot} S$ satisfying $e \circ \tau_R = \tau_S \circ e$. -/
theorem hasFundamentalMatrixSolution_iff_of_ringEquiv {S : Type*} [Semiring S]
    {τR : R →+* R} {τS : S →+* S} (e : R ≃+* S)
    (he : (e : R →+* S).comp τR = τS.comp (e : R →+* S)) (A : Matrix ι ι R) :
    τS.HasFundamentalMatrixSolution ((e : R →+* S).mapMatrix A) ↔
      τR.HasFundamentalMatrixSolution A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_hom he⟩
  have hsymm : (e.symm : S →+* R).comp τS = τR.comp (e.symm : S →+* R) := by
    ext s; apply e.injective
    simpa [RingHom.comp_apply] using (RingHom.congr_fun he (e.symm s)).symm
  have hback := h.map_hom hsymm
  have hA : (e.symm : S →+* R).mapMatrix ((e : R →+* S).mapMatrix A) = A := by ext i j; simp
  rwa [hA] at hback

/-- Diagonal system criterion: if for each $i \in \iota$ there exists a unit $u_i \in R^\times$
satisfying $\tau(u_i) = d_i u_i$, then $\mathrm{diag}(d)$ admits the invertible diagonal
fundamental matrix solution $\mathrm{diag}(u)$. -/
theorem hasFundamentalMatrixSolution_diagonal (τ : R →+* R) (d : ι → R)
    (hy : ∀ i : ι, ∃ u : Rˣ, τ u.1 = d i * u.1) :
    τ.HasFundamentalMatrixSolution (Matrix.diagonal d) := by
  choose u hu using hy
  let Y : Matrix ι ι R := Matrix.diagonal fun i ↦ (u i).1
  let Yinv : Matrix ι ι R := Matrix.diagonal fun i ↦ ((u i)⁻¹).1
  have hmul1 : Y * Yinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := ι) (α := R) with i
    exact Units.mul_inv (u i)
  have hmul2 : Yinv * Y = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := ι) (α := R) with i
    exact Units.inv_mul (u i)
  refine ⟨Y, ⟨⟨Y, Yinv, hmul1, hmul2⟩, rfl⟩, Matrix.ext fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simp [Y, hu i]
  · simp [Y, hij]

/-- Block-diagonal direct sum closure: if $A_1 \in M_{\iota_1}(R)$ and $A_2 \in M_{\iota_2}(R)$
admit fundamental matrix solutions over $(R, \tau)$, then so does
$\mathrm{fromBlocks}\;A_1\;0\;0\;A_2 \in M_{\iota_1 \oplus \iota_2}(R)$. -/
theorem HasFundamentalMatrixSolution.fromBlocks_zero {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {τ : R →+* R} {A₁ : Matrix ι₁ ι₁ R} {A₂ : Matrix ι₂ ι₂ R}
    (h₁ : τ.HasFundamentalMatrixSolution A₁) (h₂ : τ.HasFundamentalMatrixSolution A₂) :
    τ.HasFundamentalMatrixSolution (Matrix.fromBlocks A₁ 0 0 A₂) := by
  rcases (hasFundamentalMatrixSolution_iff_generalLinearGroup τ A₁).mp h₁ with ⟨Y₁, hY₁⟩
  rcases (hasFundamentalMatrixSolution_iff_generalLinearGroup τ A₂).mp h₂ with ⟨Y₂, hY₂⟩
  let Y : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R := Matrix.fromBlocks Y₁.1 0 0 Y₂.1
  let Yinv : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R := Matrix.fromBlocks (Y₁⁻¹).1 0 0 (Y₂⁻¹).1
  have hY_unit : IsUnit Y :=
    ⟨⟨Y, Yinv, by simp [Y, Yinv, Matrix.fromBlocks_multiply],
      by simp [Y, Yinv, Matrix.fromBlocks_multiply]⟩, rfl⟩
  refine ⟨Y, hY_unit, ?_⟩
  rw [RingHom.mapMatrix_apply, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero τ),
    Matrix.map_zero _ (map_zero τ), ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    hY₁, hY₂]
  simp [Y, Matrix.fromBlocks_multiply]

/-- Transfer of universal `Fin m` fundamental matrix solvability to any finite decidable index
type $\iota$. -/
theorem hasFundamentalMatrixSolution_of_fintype {τ : R →+* R}
    (hfund : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) R),
      IsUnit A → τ.HasFundamentalMatrixSolution A)
    {A : Matrix ι ι R} (hA : IsUnit A) :
    τ.HasFundamentalMatrixSolution A := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← hasFundamentalMatrixSolution_reindex_iff τ e A]
  exact hfund (Fintype.card ι) (Matrix.reindex e e A)
    (hA.map (Matrix.reindexAlgEquiv ℕ R e).toRingEquiv)

/-- Similarity invariance of `RingHom.HasFundamentalMatrixSolution` over any semiring $R$ under
conjugation by an invertible matrix $P \in \mathrm{GL}_\iota(R)$ whose entries are fixed by
$\tau$. -/
theorem hasFundamentalMatrixSolution_conj_of_map_eq (τ : R →+* R)
    (P : Matrix.GeneralLinearGroup ι R) (hP : ∀ i j, τ (P.1 i j) = P.1 i j)
    (A : Matrix ι ι R) :
    τ.HasFundamentalMatrixSolution (P.1 * A * (P⁻¹).1) ↔
      τ.HasFundamentalMatrixSolution A := by
  have hmapP : τ.mapMatrix P.1 = P.1 := Matrix.ext fun i j ↦ hP i j
  simpa [hmapP] using hasFundamentalMatrixSolution_gauge_iff τ P A

/-- Similarity invariance of `RingHom.HasFundamentalMatrixSolution` over any semiring $R$ under
conjugation by an invertible matrix $P \in \mathrm{GL}_\iota(R)$ with entries in the fixed
subsemiring `τ.eqLocusS (RingHom.id R)`. -/
theorem hasFundamentalMatrixSolution_conj_of_mem_eqLocusS (τ : R →+* R)
    (P : Matrix.GeneralLinearGroup ι R)
    (hP : ∀ i j, P.1 i j ∈ τ.eqLocusS (RingHom.id R)) (A : Matrix ι ι R) :
    τ.HasFundamentalMatrixSolution (P.1 * A * (P⁻¹).1) ↔
      τ.HasFundamentalMatrixSolution A :=
  hasFundamentalMatrixSolution_conj_of_map_eq τ P hP A

end FundamentalMatrixSemiring

section FundamentalMatrixRing

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

/-- Similarity invariance of `RingHom.HasFundamentalMatrixSolution` under conjugation by an
invertible matrix $P \in \mathrm{GL}_\iota(R)$ with entries in the fixed subring
`τ.eqLocus (RingHom.id R)`. -/
theorem hasFundamentalMatrixSolution_conj_of_mem_eqLocus (τ : R →+* R)
    (P : Matrix.GeneralLinearGroup ι R)
    (hP : ∀ i j, P.1 i j ∈ τ.eqLocus (RingHom.id R)) (A : Matrix ι ι R) :
    τ.HasFundamentalMatrixSolution (P.1 * A * (P⁻¹).1) ↔
      τ.HasFundamentalMatrixSolution A :=
  hasFundamentalMatrixSolution_conj_of_map_eq τ P hP A

end FundamentalMatrixRing

section FundamentalMatrixField

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Over any field $F$ with endomorphism $\tau : F \to F$, every matrix $A \in M_\iota(F)$
admitting a fundamental matrix solution is invertible (`IsUnit A`). -/
theorem HasFundamentalMatrixSolution.isUnit_of_field {τ : F →+* F} {A : Matrix ι ι F}
    (hA : τ.HasFundamentalMatrixSolution A) : IsUnit A := by
  rcases hA with ⟨Y, hYu, hY⟩
  have hYdet : Y.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Y).mp hYu).ne_zero
  have hτdet : τ Y.det ≠ 0 := (map_ne_zero τ).mpr hYdet
  have hdet_eq : τ Y.det = A.det * Y.det := by
    rw [RingHom.map_det, hY, Matrix.det_mul]
  rw [hdet_eq] at hτdet
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hτdet))

/-- Over any field $F$ of characteristic zero with identity endomorphism $\mathrm{id}_F$, the
invertible $2 \times 2$ matrix $2 I_2 \in \mathrm{GL}_2(F)$ admits no fundamental matrix
solution. -/
theorem not_hasFundamentalMatrixSolution_id_two_smul_one [CharZero F] :
    IsUnit ((2 : F) • (1 : Matrix (Fin 2) (Fin 2) F)) ∧
      ¬ (RingHom.id F).HasFundamentalMatrixSolution ((2 : F) • (1 : Matrix (Fin 2) (Fin 2) F)) := by
  let A : Matrix (Fin 2) (Fin 2) F := (2 : F) • 1
  have hAu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp only [A, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    norm_num
  refine ⟨hAu, ?_⟩
  rintro ⟨Y, hYu, hY⟩
  have hdet : Y.det = 4 * Y.det := by
    have h := congrArg Matrix.det hY
    simp only [RingHom.mapMatrix_apply, Matrix.det_mul, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_one, mul_one] at h
    have hpow : (2 : F) ^ 2 = 4 := by norm_num
    rw [hpow] at h
    simpa [Matrix.map_id] using h
  have hmul : (3 : F) * Y.det = 0 := by linear_combination -hdet
  have hY0 : Y.det = 0 := (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact ((Matrix.isUnit_iff_isUnit_det Y).mp hYu).ne_zero hY0

/-- Nontrivial witness over $(\mathbb{Q}, \mathrm{id}_{\mathbb{Q}})$ and $\mathrm{Fin}\;2$:
the invertible matrix $2 I_2 \in \mathrm{GL}_2(\mathbb{Q})$ does not admit a fundamental matrix
solution. -/
theorem exists_isUnit_not_hasFundamentalMatrixSolution :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ,
      IsUnit A ∧ ¬ (RingHom.id ℚ).HasFundamentalMatrixSolution A :=
  ⟨(2 : ℚ) • 1, not_hasFundamentalMatrixSolution_id_two_smul_one⟩

end FundamentalMatrixField

/-! ### Difference companion matrices, shift Ore evaluation, and Casorati bridge -/

section DifferenceCompanionAndClosure

variable {K : Type*} [Field K]

/-- The $n \times n$ difference companion matrix associated to a shift Ore operator
$P \in K[X; \tau, 0]$: rows $i$ with $i + 1 < n$ carry the superdiagonal shift entry $1$ at
column $i + 1$, and the final row $n - 1$ carries $-p_j / p_n$. -/
noncomputable def diffCompanionMatrix (τ : K →+* K)
    (P : OreExtension τ.toEqLocusFieldAlgHom 0) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
    else -(P.coeff j / P.coeff n)

/-- Definitional equality for `RingHom.diffCompanionMatrix`. -/
theorem diffCompanionMatrix_def (τ : K →+* K)
    (P : OreExtension τ.toEqLocusFieldAlgHom 0) (n : ℕ) :
    τ.diffCompanionMatrix P n =
      Matrix.of fun (i j : Fin n) ↦
        if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
        else -(P.coeff j / P.coeff n) :=
  rfl

/-- Evaluation of `RingHom.diffCompanionMatrix` on any non-final row $i$ with $i + 1 < n$. -/
theorem diffCompanionMatrix_apply_of_lt (τ : K →+* K)
    (P : OreExtension τ.toEqLocusFieldAlgHom 0) {n : ℕ} {i : Fin n} (hi : (i : ℕ) + 1 < n)
    (j : Fin n) :
    τ.diffCompanionMatrix P n i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
  simp [diffCompanionMatrix_def, hi]

/-- Evaluation of `RingHom.diffCompanionMatrix` on the last row `Fin.last m` yields
`-(P.coeff j / P.coeff (m + 1))`. -/
@[simp, grind =]
theorem diffCompanionMatrix_apply_last (τ : K →+* K)
    (P : OreExtension τ.toEqLocusFieldAlgHom 0) (m : ℕ) (j : Fin (m + 1)) :
    τ.diffCompanionMatrix P (m + 1) (Fin.last m) j = -(P.coeff j / P.coeff (m + 1)) := by
  simp [diffCompanionMatrix_def]

/-- The determinant of the $(m + 1) \times (m + 1)$ difference companion matrix
`τ.diffCompanionMatrix P (m + 1)` equals $(-1)^{m + 1} p_0 / p_{m + 1}$. -/
theorem det_diffCompanionMatrix (τ : K →+* K)
    (P : OreExtension τ.toEqLocusFieldAlgHom 0) (m : ℕ) :
    (τ.diffCompanionMatrix P (m + 1)).det =
      (-1 : K) ^ (m + 1) * (P.coeff 0 / P.coeff (m + 1)) := by
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last m)]
  · have hminor :
        (τ.diffCompanionMatrix P (m + 1)).submatrix (Fin.last m).succAbove Fin.succ = 1 := by
      ext r c
      have hr : ((Fin.last m).succAbove r : ℕ) = (r : ℕ) := by simp [Fin.succAbove_last]
      have hlt : ((Fin.last m).succAbove r : ℕ) + 1 < m + 1 := by
        rw [hr]; exact Nat.succ_lt_succ r.isLt
      rw [Matrix.submatrix_apply, diffCompanionMatrix_apply_of_lt τ P hlt, hr, Fin.val_succ,
        Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hval : (c : ℕ) ≠ (r : ℕ) := fun h ↦ hrc (Fin.ext h.symm)
        simp [hrc, hval]
    rw [hminor, Matrix.det_one, mul_one, Fin.val_last, diffCompanionMatrix_apply_last,
      Fin.val_zero, pow_succ]
    ring
  · intro i _ hi
    have hlt : (i : ℕ) + 1 < m + 1 := by
      have hne : (i : ℕ) ≠ m := fun h ↦ hi (Fin.ext h)
      omega
    rw [diffCompanionMatrix_apply_of_lt τ P hlt]
    simp
  · exact fun h ↦ absurd (Finset.mem_univ (Fin.last m)) h

/-- If the constant coefficient $p_0$ and degree-$(m + 1)$ coefficient $p_{m + 1}$ of $P$ are
both nonzero, then the companion matrix `τ.diffCompanionMatrix P (m + 1)` is invertible. -/
theorem isUnit_diffCompanionMatrix (τ : K →+* K)
    {P : OreExtension τ.toEqLocusFieldAlgHom 0} {m : ℕ}
    (hp0 : P.coeff 0 ≠ 0) (hpn : P.coeff (m + 1) ≠ 0) :
    IsUnit (τ.diffCompanionMatrix P (m + 1)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_diffCompanionMatrix]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (div_ne_zero hp0 hpn)

/-- Any matrix $Y$ solving the companion difference system
$\tau(Y) = M_P Y$ coincides with the Casorati matrix `τ.casoratiMatrix (Y 0)` of its top row. -/
theorem casoratiMatrix_row_zero_eq_of_mapMatrix_eq_diffCompanionMatrix_mul (τ : K →+* K)
    {P : OreExtension τ.toEqLocusFieldAlgHom 0} {m : ℕ}
    {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hY : τ.mapMatrix Y = τ.diffCompanionMatrix P (m + 1) * Y) :
    τ.casoratiMatrix (Y 0) = Y := by
  have hiter : ∀ (k : ℕ) (hk : k < m + 1) (j : Fin (m + 1)),
      (τ^[k]) (Y 0 j) = Y ⟨k, hk⟩ j := by
    intro k
    induction k with
    | zero => intro hk j; rfl
    | succ k ih =>
      intro hk j
      have hk' : k < m + 1 := Nat.lt_of_succ_lt hk
      rw [Function.iterate_succ_apply', ih hk' j]
      have hentry : τ (Y ⟨k, hk'⟩ j) = (τ.diffCompanionMatrix P (m + 1) * Y) ⟨k, hk'⟩ j := by
        simpa [RingHom.mapMatrix_apply] using congrArg (fun M ↦ M ⟨k, hk'⟩ j) hY
      rw [hentry, Matrix.mul_apply, Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin (m + 1))]
      · rw [diffCompanionMatrix_apply_of_lt τ P hk]; simp
      · intro l _ hl
        rw [diffCompanionMatrix_apply_of_lt τ P hk]
        have hne : (l : ℕ) ≠ k + 1 := fun h ↦ hl (Fin.ext h)
        simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ (⟨k + 1, hk⟩ : Fin (m + 1))) h
  ext i j
  rw [casoratiMatrix_apply]
  exact hiter i.val i.isLt j

private lemma toEqLocusFieldAlgHom_pow_apply (τ : K →+* K) (k : ℕ) (y : K) :
    ((τ.toEqLocusFieldAlgHom.toLinearMap :
      Module.End (τ.eqLocusField (RingHom.id K)) K) ^ k) y = (τ^[k]) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, AlgHom.toLinearMap_apply, toEqLocusFieldAlgHom_apply,
      Function.iterate_succ_apply']

/-- Explicit evaluation of `AlgHom.shiftEndAlgHom` on a shift Ore operator $P \in K[X; \tau, 0]$
as a sum over its coefficient support:
$P(y) = \sum_{j \in \mathrm{supp}(P)} p_j \tau^j(y)$. -/
theorem shiftEndAlgHom_apply_eq_sum (τ : K →+* K)
    (P : OreExtension τ.toEqLocusFieldAlgHom 0) (y : K) :
    τ.toEqLocusFieldAlgHom.shiftEndAlgHom P y =
      ∑ j ∈ P.toFinsupp.support, P.coeff j * (τ^[j]) y := by
  conv_lhs => rw [← OreExtension.sum_monomial_eq P]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow, AlgHom.shiftEndAlgHom_C,
    AlgHom.shiftEndAlgHom_X, mul_apply_eq_comp, LinearMap.mulLeft_apply,
    toEqLocusFieldAlgHom_pow_apply]

/-- Explicit range evaluation of `AlgHom.shiftEndAlgHom` for any operator $P$ with
$\mathrm{natDegree}(P) \le n$: $P(y) = \sum_{j=0}^n p_j \tau^j(y)$. -/
theorem shiftEndAlgHom_apply_eq_sum_range (τ : K →+* K)
    {P : OreExtension τ.toEqLocusFieldAlgHom 0} {n : ℕ} (hdeg : P.natDegree ≤ n) (y : K) :
    τ.toEqLocusFieldAlgHom.shiftEndAlgHom P y =
      ∑ j ∈ Finset.range (n + 1), P.coeff j * (τ^[j]) y := by
  rw [shiftEndAlgHom_apply_eq_sum]
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j _ hj ↦ ?_)
  · have hne : P.coeff j ≠ 0 := by
      simpa [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hj
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((OreExtension.le_natDegree_of_ne_zero hne).trans hdeg))
  · have hz : P.coeff j = 0 := by
      simpa [OreExtension.coeff_def] using Finsupp.notMem_support_iff.mp hj
    simp [hz]

/-- Every entry in the top row of a matrix $Y$ solving the companion difference system
$\tau(Y) = M_P Y$ (with $\mathrm{natDegree}(P) \le m + 1$ and $p_{m + 1} \ne 0$) lies in the
kernel of $P$. -/
theorem shiftEndAlgHom_row_zero_eq_zero_of_mapMatrix_eq_diffCompanionMatrix_mul (τ : K →+* K)
    {P : OreExtension τ.toEqLocusFieldAlgHom 0} {m : ℕ}
    (hdeg : P.natDegree ≤ m + 1) (hpn : P.coeff (m + 1) ≠ 0)
    {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hY : τ.mapMatrix Y = τ.diffCompanionMatrix P (m + 1) * Y) (j : Fin (m + 1)) :
    τ.toEqLocusFieldAlgHom.shiftEndAlgHom P (Y 0 j) = 0 := by
  have hcas := casoratiMatrix_row_zero_eq_of_mapMatrix_eq_diffCompanionMatrix_mul τ hY
  have hrow : ∀ i : Fin (m + 1), (τ^[i.val]) (Y 0 j) = Y i j := fun i ↦ by
    simpa [casoratiMatrix_apply] using congrArg (fun M ↦ M i j) hcas
  have htop : (τ^[m + 1]) (Y 0 j) =
      ∑ l : Fin (m + 1), -(P.coeff l / P.coeff (m + 1)) * (τ^[l.val]) (Y 0 j) := by
    have hrowm : (τ^[m]) (Y 0 j) = Y (Fin.last m) j := by simpa using hrow (Fin.last m)
    rw [Function.iterate_succ_apply', hrowm]
    have hlast : τ (Y (Fin.last m) j) =
        (τ.diffCompanionMatrix P (m + 1) * Y) (Fin.last m) j := by
      simpa [RingHom.mapMatrix_apply] using congrArg (fun M ↦ M (Fin.last m) j) hY
    rw [hlast, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [diffCompanionMatrix_apply_last, hrow l]
  rw [shiftEndAlgHom_apply_eq_sum_range τ hdeg, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range,
    htop, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hcancel : P.coeff (m + 1) * (-(P.coeff l / P.coeff (m + 1)) * (τ^[l.val]) (Y 0 j)) =
      -(P.coeff l * (τ^[l.val]) (Y 0 j)) := by
    field_simp [hpn]
  rw [hcancel, add_neg_cancel]

/-- For every nonzero shift Ore operator $P \in K[X; \tau, 0]$, the kernel of its action
`AlgHom.shiftEndAlgHom` on $K$ coincides with the monic solution submodule `τ.linearDiffKer`
obtained by dividing lower coefficients by $P.\mathrm{leadingCoeff}$. -/
theorem ker_shiftEndAlgHom_eq_linearDiffKer (τ : K →+* K)
    {P : OreExtension τ.toEqLocusFieldAlgHom 0} (hP : P ≠ 0) :
    LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom P) =
      τ.linearDiffKer (fun r : Fin P.natDegree ↦ P.coeff r / P.leadingCoeff) := by
  have hlc : P.leadingCoeff ≠ 0 := OreExtension.leadingCoeff_eq_zero.not.mpr hP
  ext y
  rw [LinearMap.mem_ker, mem_linearDiffKer_iff, shiftEndAlgHom_apply_eq_sum_range τ le_rfl,
    Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, ← OreExtension.leadingCoeff_def]
  have hfac :
      (∑ r : Fin P.natDegree, P.coeff r * (τ^[r.val]) y) + P.leadingCoeff * (τ^[P.natDegree]) y =
        P.leadingCoeff *
          ((τ^[P.natDegree]) y +
            ∑ r : Fin P.natDegree, (P.coeff r / P.leadingCoeff) * (τ^[r.val]) y) := by
    rw [mul_add, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    field_simp [hlc]
  rw [hfac, mul_eq_zero]
  simp [hlc]

/-- A linear difference equation $P(y) = f$ over $(K, \tau)$ is nontrivial if either $f \ne 0$ and
$P \ne 0$ (nonzero inhomogeneous equation), or $f = 0$ and $P$ has at least two nonzero
coefficients (non-monomial homogeneous equation). -/
def IsNontrivialDiffEq (τ : K →+* K)
    (P : OreExtension τ.toEqLocusFieldAlgHom 0) (f : K) : Prop :=
  (f ≠ 0 ∧ P ≠ 0) ∨ (f = 0 ∧ 2 ≤ P.toFinsupp.support.card)

/-- Definitional equality for `RingHom.IsNontrivialDiffEq`. -/
theorem isNontrivialDiffEq_def (τ : K →+* K)
    (P : OreExtension τ.toEqLocusFieldAlgHom 0) (f : K) :
    τ.IsNontrivialDiffEq P f =
      ((f ≠ 0 ∧ P ≠ 0) ∨ (f = 0 ∧ 2 ≤ P.toFinsupp.support.card)) :=
  rfl

/-- Characterization of `RingHom.IsNontrivialDiffEq` as either an inhomogeneous equation with
`f ≠ 0` and `P ≠ 0`, or a homogeneous equation with `P` supported on at least two degrees. -/
@[simp, grind =]
theorem isNontrivialDiffEq_iff (τ : K →+* K)
    (P : OreExtension τ.toEqLocusFieldAlgHom 0) (f : K) :
    τ.IsNontrivialDiffEq P f ↔
      (f ≠ 0 ∧ P ≠ 0) ∨ (f = 0 ∧ 2 ≤ P.toFinsupp.support.card) :=
  Iff.rfl

/-- A difference field $(K, \tau)$ is linearly difference closed if every nontrivial linear
difference equation $P(y) = f$ with $P \in K[X; \tau, 0]$ and $f \in K$ admits a nonzero
solution $y \in K \setminus \{0\}$. -/
def IsLinearlyDifferenceClosed (τ : K →+* K) : Prop :=
  ∀ (P : OreExtension τ.toEqLocusFieldAlgHom 0) (f : K),
    τ.IsNontrivialDiffEq P f →
      ∃ y : K, y ≠ 0 ∧ τ.toEqLocusFieldAlgHom.shiftEndAlgHom P y = f

/-- Definitional equality for `RingHom.IsLinearlyDifferenceClosed`. -/
theorem isLinearlyDifferenceClosed_def (τ : K →+* K) :
    τ.IsLinearlyDifferenceClosed =
      ∀ (P : OreExtension τ.toEqLocusFieldAlgHom 0) (f : K),
        τ.IsNontrivialDiffEq P f →
          ∃ y : K, y ≠ 0 ∧ τ.toEqLocusFieldAlgHom.shiftEndAlgHom P y = f :=
  rfl

/-- Unfolding `RingHom.IsLinearlyDifferenceClosed` as universal existence of nonzero solutions
for nontrivial linear difference equations over `(K, τ)`. -/
@[simp, grind =]
theorem isLinearlyDifferenceClosed_iff (τ : K →+* K) :
    τ.IsLinearlyDifferenceClosed ↔
      ∀ (P : OreExtension τ.toEqLocusFieldAlgHom 0) (f : K),
        τ.IsNontrivialDiffEq P f →
          ∃ y : K, y ≠ 0 ∧ τ.toEqLocusFieldAlgHom.shiftEndAlgHom P y = f :=
  Iff.rfl

/-- Every nonzero shift Ore operator $P \in K[X; \tau, 0]$ has finite-dimensional homogeneous
kernel over the fixed subfield $K^\tau$. -/
theorem finite_ker_shiftEndAlgHom (τ : K →+* K)
    {P : OreExtension τ.toEqLocusFieldAlgHom 0} (hP : P ≠ 0) :
    Module.Finite (τ.eqLocusField (RingHom.id K))
      (LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom P)) := by
  rw [ker_shiftEndAlgHom_eq_linearDiffKer τ hP]
  exact τ.instFiniteLinearDiffKer _

/-- If every invertible matrix over $(K, \tau)$ admits a fundamental matrix solution, then every
nonzero shift Ore operator $P \in K[X; \tau, 0]$ with nonzero constant term $p_0 \ne 0$ has
homogeneous kernel rank over $K^\tau$ equal to $\mathrm{natDegree}(P)$. -/
theorem rank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution {τ : K →+* K}
    (hfund : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) K),
      IsUnit A → τ.HasFundamentalMatrixSolution A)
    {P : OreExtension τ.toEqLocusFieldAlgHom 0} (hP : P ≠ 0) (hp0 : P.coeff 0 ≠ 0) :
    Module.rank (τ.eqLocusField (RingHom.id K))
      (LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom P)) = (P.natDegree : Cardinal) := by
  have hrank : ∀ (n : ℕ) (hn : P.natDegree = n),
      Module.rank (τ.eqLocusField (RingHom.id K))
        (τ.linearDiffKer (fun r : Fin n ↦ P.coeff r / P.leadingCoeff)) = (n : Cardinal) := by
    intro n hn
    rw [τ.rank_linearDiffKer_eq_iff]
    cases n with
    | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp⟩
    | succ m =>
      have hpn : P.coeff (m + 1) ≠ 0 := by
        rw [← hn, ← OreExtension.leadingCoeff_def]
        exact OreExtension.leadingCoeff_eq_zero.not.mpr hP
      obtain ⟨Y, hYu, hY⟩ :=
        hfund (m + 1) (τ.diffCompanionMatrix P (m + 1)) (isUnit_diffCompanionMatrix τ hp0 hpn)
      have hcas := casoratiMatrix_row_zero_eq_of_mapMatrix_eq_diffCompanionMatrix_mul τ hY
      refine ⟨Y 0, fun j ↦ ?_, ?_⟩
      · have hker : Y 0 j ∈ LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom P) :=
          LinearMap.mem_ker.mpr
            (shiftEndAlgHom_row_zero_eq_zero_of_mapMatrix_eq_diffCompanionMatrix_mul τ
              hn.le hpn hY j)
        rw [ker_shiftEndAlgHom_eq_linearDiffKer τ hP, mem_linearDiffKer_iff,
          Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k / P.leadingCoeff * (τ^[k]) (Y 0 j)),
          hn] at hker
        rwa [mem_linearDiffKer_iff,
          Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k / P.leadingCoeff * (τ^[k]) (Y 0 j))]
      · rw [casorati_def, hcas]
        exact ((Matrix.isUnit_iff_isUnit_det Y).mp hYu).ne_zero
  rw [ker_shiftEndAlgHom_eq_linearDiffKer τ hP]
  exact hrank P.natDegree rfl

/-- If every invertible matrix over $(K, \tau)$ admits a fundamental matrix solution, then every
nonzero shift Ore operator $P \in K[X; \tau, 0]$ with nonzero constant term $p_0 \ne 0$ has
homogeneous kernel dimension over $K^\tau$ equal to $\mathrm{natDegree}(P)$. -/
theorem finrank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution {τ : K →+* K}
    (hfund : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) K),
      IsUnit A → τ.HasFundamentalMatrixSolution A)
    {P : OreExtension τ.toEqLocusFieldAlgHom 0} (hP : P ≠ 0) (hp0 : P.coeff 0 ≠ 0) :
    Module.finrank (τ.eqLocusField (RingHom.id K))
      (LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom P)) = P.natDegree := by
  rw [Module.finrank, rank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution hfund hP hp0,
    Cardinal.toNat_natCast]

/-- If every invertible matrix over $(K, \tau)$ admits a fundamental matrix solution, then every
monic order-$m$ linear difference equation with nonzero trailing coefficient (when $m > 0$) has
solution-space dimension over $K^\tau$ equal to $m$. -/
theorem finrank_linearDiffKer_eq_of_hasFundamentalMatrixSolution {τ : K →+* K}
    (hfund : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) K),
      IsUnit A → τ.HasFundamentalMatrixSolution A)
    {m : ℕ} (a : Fin m → K) (ha0 : ∀ h : 0 < m, a ⟨0, h⟩ ≠ 0) :
    Module.finrank (τ.eqLocusField (RingHom.id K)) (τ.linearDiffKer a) = m := by
  let P : OreExtension τ.toEqLocusFieldAlgHom 0 := τ.monicShiftOreOp a
  have hcoeff : ∀ k : ℕ, P.coeff k =
      (if k = m then 1 else 0) + ∑ r : Fin m, if (r : ℕ) = k then a r else 0 := fun k ↦ by
    dsimp only [P]
    rw [monicShiftOreOp_def, OreExtension.coeff_add, OreExtension.X_pow_eq_monomial,
      OreExtension.coeff_monomial, OreExtension.finsetSum_coeff]
    simp only [OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial,
      eq_comm (a := m) (b := k)]
  have hpm : P.coeff m = 1 := by
    rw [hcoeff]
    have hsum : (∑ r : Fin m, if (r : ℕ) = m then a r else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [Nat.ne_of_lt r.isLt]
    simp [hsum]
  have hP : P ≠ 0 := fun h0 ↦ by
    rw [h0, OreExtension.coeff_zero] at hpm
    exact zero_ne_one hpm
  have hdeg : P.natDegree = m := by
    refine le_antisymm (OreExtension.natDegree_le_iff.mpr fun k hk ↦ ?_)
      (OreExtension.le_natDegree_of_ne_zero (by rw [hpm]; exact one_ne_zero))
    rw [hcoeff]
    have hkm : k ≠ m := Nat.ne_of_gt hk
    have hsum : (∑ r : Fin m, if (r : ℕ) = k then a r else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [Nat.ne_of_lt (r.isLt.trans hk)]
    simp [hkm, hsum]
  have hp0 : P.coeff 0 ≠ 0 := by
    cases m with
    | zero => rw [hpm]; exact one_ne_zero
    | succ m' =>
      rw [hcoeff]
      have hsum :
          (∑ r : Fin (m' + 1), if (r : ℕ) = 0 then a r else 0) = a ⟨0, Nat.succ_pos m'⟩ := by
        rw [Finset.sum_eq_single (⟨0, Nat.succ_pos m'⟩ : Fin (m' + 1))]
        · simp
        · intro r _ hr
          have hne : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
          simp [hne]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      simpa [hsum] using ha0 (Nat.succ_pos m')
  rw [← ker_shiftEndAlgHom_monicShiftOreOp τ a]
  exact (finrank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution hfund hP hp0).trans hdeg

private lemma exists_factor_X_pow (τ : K →+* K)
    {P : OreExtension τ.toEqLocusFieldAlgHom 0} (hP : P ≠ 0) :
    ∃ (r : ℕ) (Q : OreExtension τ.toEqLocusFieldAlgHom 0),
      P = Q * OreExtension.X ^ r ∧ Q ≠ 0 ∧ Q.coeff 0 ≠ 0 ∧
        (2 ≤ P.toFinsupp.support.card → 1 ≤ Q.natDegree) := by
  have hne : P.toFinsupp.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hz ↦
    hP (OreExtension.toFinsupp_injective (by simpa using hz))
  let r : ℕ := P.toFinsupp.support.min' hne
  have hr_mem : r ∈ P.toFinsupp.support := Finset.min'_mem _ hne
  have hr_le : ∀ j ∈ P.toFinsupp.support, r ≤ j := fun j hj ↦ Finset.min'_le _ j hj
  let Q : OreExtension τ.toEqLocusFieldAlgHom 0 :=
    ∑ j ∈ P.toFinsupp.support, OreExtension.monomial (j - r) (P.coeff j)
  have hQ_coeff : ∀ k : ℕ, Q.coeff k = P.coeff (k + r) := fun k ↦ by
    simp only [Q, OreExtension.finsetSum_coeff, OreExtension.coeff_monomial]
    by_cases hmem : k + r ∈ P.toFinsupp.support
    · rw [Finset.sum_eq_single (k + r)]
      · simp
      · intro j hj hjk
        have hle : r ≤ j := hr_le j hj
        have hsub : j - r ≠ k := fun h ↦ hjk (by omega)
        simp [hsub]
      · exact fun h ↦ absurd hmem h
    · have hz : P.coeff (k + r) = 0 := by
        simpa [OreExtension.coeff_def] using Finsupp.notMem_support_iff.mp hmem
      rw [hz]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hle : r ≤ j := hr_le j hj
      have hsub : j - r ≠ k := fun h ↦ hmem (by rwa [show k + r = j by omega])
      simp [hsub]
  have hQ0 : Q.coeff 0 ≠ 0 := by
    rw [hQ_coeff, Nat.zero_add]
    simpa [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hr_mem
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ0 (by simp [h0])
  have hfac : P = Q * OreExtension.X ^ r := by
    rw [Finset.sum_mul]
    conv_lhs => rw [← OreExtension.sum_monomial_eq P]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : r ≤ j := hr_le j hj
    rw [← OreExtension.C_mul_X_pow_eq_monomial, ← OreExtension.C_mul_X_pow_eq_monomial,
      mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  refine ⟨r, Q, hfac, hQ_ne, hQ0, fun hcard ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.toFinsupp.support.card)
  have hex : ∃ j ∈ P.toFinsupp.support, j ≠ r :=
    if h : a = r then ⟨b, hb, fun hb' ↦ hab (h.trans hb'.symm)⟩ else ⟨a, ha, h⟩
  obtain ⟨j, hj, hjr⟩ := hex
  have hlt : r < j := lt_of_le_of_ne (hr_le j hj) hjr.symm
  have hQj : Q.coeff (j - r) ≠ 0 := by
    rw [hQ_coeff, Nat.sub_add_cancel (le_of_lt hlt)]
    simpa [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hj
  exact (by omega : 1 ≤ j - r).trans (OreExtension.le_natDegree_of_ne_zero hQj)

/-- If $(K, \tau)$ is an inversive difference field in which every invertible square matrix admits
a fundamental matrix solution, then $(K, \tau)$ is linearly difference closed. -/
theorem isLinearlyDifferenceClosed_of_isInversive_of_hasFundamentalMatrixSolution {τ : K →+* K}
    (hinv : τ.IsInversive)
    (hfund : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) K),
      IsUnit A → τ.HasFundamentalMatrixSolution A) :
    τ.IsLinearlyDifferenceClosed := by
  intro P f hnt
  have hP : P ≠ 0 := by
    rcases hnt with ⟨_, hP⟩ | ⟨_, hcard⟩
    · exact hP
    · intro h0; simp [h0] at hcard
  obtain ⟨r, Q, rfl, hQ, hQ0, hQdeg⟩ := exists_factor_X_pow τ hP
  have hpull : ∀ z : K, z ≠ 0 → τ.toEqLocusFieldAlgHom.shiftEndAlgHom Q z = f →
      ∃ y : K, y ≠ 0 ∧ τ.toEqLocusFieldAlgHom.shiftEndAlgHom (Q * OreExtension.X ^ r) y = f := by
    intro z hz hQz
    obtain ⟨y, hy⟩ := hinv.surjective.iterate r z
    refine ⟨y, fun hy0 ↦ hz ?_, ?_⟩
    · rw [← hy, hy0, iterate_map_zero]
    · rw [map_mul, map_pow, AlgHom.shiftEndAlgHom_X, mul_apply_eq_comp,
        toEqLocusFieldAlgHom_pow_apply, hy, hQz]
  rcases hnt with ⟨hf, _⟩ | ⟨rfl, hcard⟩
  · let L : OreExtension τ.toEqLocusFieldAlgHom 0 :=
      OreExtension.C f * OreExtension.X - OreExtension.C (τ f)
    have hL_coeff : ∀ k : ℕ, L.coeff k =
        (if k = 1 then f else 0) - (if k = 0 then τ f else 0) := fun k ↦ by
      simp only [L, OreExtension.coeff_sub, OreExtension.coeff_C_mul, OreExtension.coeff_X,
        OreExtension.coeff_C, mul_ite, mul_one, mul_zero]
    have hL1 : L.coeff 1 = f := by simp [hL_coeff]
    have hL_ne : L ≠ 0 := fun h0 ↦ hf (by simpa [h0] using hL1.symm)
    have hL_deg : L.natDegree = 1 := by
      refine le_antisymm (OreExtension.natDegree_le_iff.mpr fun k hk ↦ ?_)
        (OreExtension.le_natDegree_of_ne_zero (by rw [hL1]; exact hf))
      rw [hL_coeff]
      have h1 : k ≠ 1 := Nat.ne_of_gt hk
      have h0 : k ≠ 0 := by omega
      simp [h1, h0]
    have hτinj : Function.Injective τ.toEqLocusFieldAlgHom := τ.injective
    have hLQ_ne : L * Q ≠ 0 := by
      have := OreExtension.noZeroDivisors
        (δ := (0 : SigmaDerivation τ.toEqLocusFieldAlgHom)) hτinj
      exact mul_ne_zero hL_ne hQ
    have hLQ_deg : (L * Q).natDegree = Q.natDegree + 1 := by
      rw [OreExtension.natDegree_mul hτinj hL_ne hQ, hL_deg, Nat.add_comm]
    have hLQ0 : (L * Q).coeff 0 ≠ 0 := by
      have hcoeff0 : (L * Q).coeff 0 = -(τ f * Q.coeff 0) := by
        simp [L, sub_mul, mul_assoc, OreExtension.coeff_sub, OreExtension.coeff_C_mul,
          OreExtension.coeff_X_mul_zero]
      rw [hcoeff0]
      exact neg_ne_zero.mpr (mul_ne_zero ((map_ne_zero τ).mpr hf) hQ0)
    have hdimQ := finrank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution hfund hQ hQ0
    have hdimLQ : Module.finrank (τ.eqLocusField (RingHom.id K))
        (LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom (L * Q))) = Q.natDegree + 1 := by
      rw [finrank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution hfund hLQ_ne hLQ0, hLQ_deg]
    have hsub : LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom Q) ≤
        LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom (L * Q)) := fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [map_mul, mul_apply_eq_comp, hx, map_zero]
    have hnotle : ¬ LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom (L * Q)) ≤
        LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom Q) := fun hle ↦ by
      have heq := le_antisymm hle hsub
      rw [heq, hdimQ] at hdimLQ
      omega
    obtain ⟨z, hzLQ, hzQ⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    let w : K := τ.toEqLocusFieldAlgHom.shiftEndAlgHom Q z
    have hw_ne : w ≠ 0 := by simpa [w, LinearMap.mem_ker] using hzQ
    have hLw_eq : f * τ w - τ f * w = 0 := by
      rw [LinearMap.mem_ker, map_mul, mul_apply_eq_comp] at hzLQ
      simpa [L, w, map_sub, map_mul, AlgHom.shiftEndAlgHom_C, AlgHom.shiftEndAlgHom_X,
        mul_apply_eq_comp, LinearMap.mulLeft_apply] using hzLQ
    have hfix : τ (w / f) = w / f := by
      rw [map_div₀, div_eq_div_iff ((map_ne_zero τ).mpr hf) hf]
      linear_combination hLw_eq
    let c : τ.eqLocusField (RingHom.id K) := ⟨w / f, hfix⟩
    have hQz' : τ.toEqLocusFieldAlgHom.shiftEndAlgHom Q (c⁻¹ • z) = f := by
      rw [map_smul]
      change (w / f)⁻¹ * w = f
      field_simp [hw_ne, hf]
    exact hpull (c⁻¹ • z) (fun h0 ↦ hf (by simpa [h0] using hQz'.symm)) hQz'
  · have hpos : 0 < Module.finrank (τ.eqLocusField (RingHom.id K))
        (LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom Q)) := by
      rw [finrank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution hfund hQ hQ0]
      exact hQdeg hcard
    have := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨z, hz⟩, hzne⟩ :=
      exists_ne (0 : LinearMap.ker (τ.toEqLocusFieldAlgHom.shiftEndAlgHom Q))
    exact hpull z (fun h0 ↦ hzne (Subtype.ext h0)) (LinearMap.mem_ker.mp hz)

/-- Surjectivity of every nonzero shift Ore operator $P \in K[X; \tau, 0]$ over a linearly
difference closed difference field $(K, \tau)$. -/
theorem IsLinearlyDifferenceClosed.exists_shiftEndAlgHom_eq {τ : K →+* K}
    (hclosed : τ.IsLinearlyDifferenceClosed)
    {P : OreExtension τ.toEqLocusFieldAlgHom 0} (hP : P ≠ 0) (f : K) :
    ∃ y : K, τ.toEqLocusFieldAlgHom.shiftEndAlgHom P y = f := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  · obtain ⟨y, _, hy⟩ := hclosed P f (Or.inl ⟨hf, hP⟩)
    exact ⟨y, hy⟩

private lemma ore_X_sub_one_ne_zero (τ : K →+* K) :
    (OreExtension.X - 1 : OreExtension τ.toEqLocusFieldAlgHom 0) ≠ 0 := by
  intro h0
  have h1 : (OreExtension.X - 1 : OreExtension τ.toEqLocusFieldAlgHom 0).coeff 1 = 1 := by
    simp [OreExtension.coeff_sub, OreExtension.coeff_X, ← OreExtension.C_one]
  rw [h0, OreExtension.coeff_zero] at h1
  exact zero_ne_one h1

/-- Solvability of inhomogeneous first-order vector difference systems $\tau(v) = A v + b$ over an
inversive difference field $(K, \tau)$ in which every invertible square matrix admits a fundamental
matrix solution, proved by variation of constants $v = Y w$. -/
theorem exists_map_vec_eq_mulVec_add_of_isInversive_of_hasFundamentalMatrixSolution {τ : K →+* K}
    (hinv : τ.IsInversive)
    (hfund : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) K),
      IsUnit A → τ.HasFundamentalMatrixSolution A)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K} (hA : IsUnit A) (b : ι → K) :
    ∃ v : ι → K, (fun i ↦ τ (v i)) = A.mulVec v + b := by
  have hclosed :=
    isLinearlyDifferenceClosed_of_isInversive_of_hasFundamentalMatrixSolution hinv hfund
  obtain ⟨Y, hY⟩ := (hasFundamentalMatrixSolution_iff_generalLinearGroup τ A).mp
    (hasFundamentalMatrixSolution_of_fintype hfund hA)
  let M : Matrix.GeneralLinearGroup ι K := hA.unit * Y
  have hex_w : ∀ i : ι, ∃ wi : K, τ wi = wi + (M⁻¹).1.mulVec b i := fun i ↦ by
    obtain ⟨wi, hwi⟩ :=
      hclosed.exists_shiftEndAlgHom_eq (ore_X_sub_one_ne_zero τ) ((M⁻¹).1.mulVec b i)
    refine ⟨wi, ?_⟩
    have hsub : τ wi - wi = (M⁻¹).1.mulVec b i := by
      simpa [map_sub, AlgHom.shiftEndAlgHom_X] using hwi
    linear_combination hsub
  choose w hw using hex_w
  refine ⟨Y.1.mulVec w, funext fun i ↦ ?_⟩
  have hshift_mulVec : τ (Y.1.mulVec w i) = ((τ.mapMatrix Y.1).mulVec (fun j ↦ τ (w j))) i := by
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hAY : A * Y.1 = M.1 := rfl
  have hMinv : M.1.mulVec ((M⁻¹).1.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  change τ (Y.1.mulVec w i) = A.mulVec (Y.1.mulVec w) i + b i
  rw [hshift_mulVec, hY, hAY, show (fun j ↦ τ (w j)) = w + (M⁻¹).1.mulVec b from funext hw,
    Matrix.mulVec_add, hMinv, ← hAY, Matrix.mulVec_mulVec, Pi.add_apply]

/-- Negative witness: the trivial difference field $(\mathbb{Q}, \mathrm{id}_{\mathbb{Q}})$ is
not linearly difference closed, since $(X - 1)(y) = 1$ has no solution in $\mathbb{Q}$. -/
theorem not_isLinearlyDifferenceClosed_id_rat :
    ¬ (RingHom.id ℚ).IsLinearlyDifferenceClosed := by
  intro hclosed
  obtain ⟨y, _, hy⟩ := hclosed (OreExtension.X - 1) 1
    (Or.inl ⟨one_ne_zero, ore_X_sub_one_ne_zero (RingHom.id ℚ)⟩)
  have h0 : (RingHom.id ℚ).toEqLocusFieldAlgHom.shiftEndAlgHom (OreExtension.X - 1) y = 0 := by
    simp [map_sub, AlgHom.shiftEndAlgHom_X]
  rw [h0] at hy
  exact zero_ne_one hy

end DifferenceCompanionAndClosure

end RingHom
