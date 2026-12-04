module

public import PaperLib.RepresentationTheory.Character.CharacterVariety.ParabolicIrreducibility
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# $\mathrm{SL}_3$ Trace Coordinates, Unitarizability, and Lawton Relative Character Polynomials

Trace identities on $\mathrm{SL}_3(A)$ over a commutative ring $A$, irreducibility, unitarizability,
and contragredient duality for $\mathrm{SL}_n$ representations, relative slice trace coordinates
$(X, Y, Z, \tilde{Z})$ (four of Lawton's nine $F_2$ trace coordinates) for pairs of matrices in
$\mathrm{SL}_3(A)$, Lawton's relative character polynomial and real discriminant for
$(3, k, 3)$-type $\mathrm{SL}_3(\mathbb{C})$ representations, its three singular loci, and the
standard unitary cyclic-phase generator triple.

## Main declarations

- `PaperLib.CharacterVariety.sl3Trace`, `PaperLib.CharacterVariety.sl3Trace_one`,
  `PaperLib.CharacterVariety.sl3Trace_mul_comm`, `PaperLib.CharacterVariety.sl3Trace_conj`,
  `PaperLib.CharacterVariety.sl3Trace_transpose`,
  `PaperLib.CharacterVariety.two_mul_sl3Trace_inv`,
  `PaperLib.CharacterVariety.det_one_sub_eq_sl3Trace_inv_sub_sl3Trace`,
  `PaperLib.CharacterVariety.sl3Trace_inv_eq_self_of_eigenvalue_one`: matrix trace on
  $\mathrm{SL}_3(A)$ and $3 \times 3$ adjugate/characteristic identities.
- `PaperLib.CharacterVariety.IsUnitarizableRep`,
  `PaperLib.CharacterVariety.IsIrreducibleMatrixRep`,
  `PaperLib.CharacterVariety.contragredientSL`, `PaperLib.CharacterVariety.contragredientRep`,
  `PaperLib.CharacterVariety.isUnitarizableRep_conjBy_iff`,
  `PaperLib.CharacterVariety.isIrreducibleMatrixRep_conjBy_iff`,
  `PaperLib.CharacterVariety.contragredientSL_mem_su_iff`,
  `PaperLib.CharacterVariety.isUnitarizableRep_contragredientRep_iff`: unitarizability, matrix
  irreducibility, and contragredient duality on $\mathrm{SL}_n$.
- `PaperLib.CharacterVariety.sl3PairX`, `PaperLib.CharacterVariety.sl3PairY`,
  `PaperLib.CharacterVariety.sl3PairZ`, `PaperLib.CharacterVariety.sl3PairZtilde`:
  conjugation-invariant relative slice trace coordinates (four of Lawton's nine $F_2$ trace
  coordinates) for pairs in $\mathrm{SL}_3(A)$, their contragredient symmetries, and the unitary
  conjugation identities.
- `PaperLib.CharacterVariety.lawtonRelPoly`, `PaperLib.CharacterVariety.lawtonDisc`,
  `PaperLib.CharacterVariety.lawtonRealDisc`,
  `PaperLib.CharacterVariety.lawtonRelPoly_quadratic_factor`,
  `PaperLib.CharacterVariety.lawtonRealDisc_eq_lawtonDisc`,
  `PaperLib.CharacterVariety.lawtonSing1`, `PaperLib.CharacterVariety.lawtonSing2`,
  `PaperLib.CharacterVariety.lawtonSing3`: Lawton's $(3, k, 3)$-type relative character polynomial,
  discriminant factorization, real discriminant, and singular points.
- `PaperLib.CharacterVariety.cyclicPhaseM0`, `PaperLib.CharacterVariety.cyclicPhaseM1`,
  `PaperLib.CharacterVariety.cyclicPhaseMInf`, `PaperLib.CharacterVariety.cyclicPhaseRep`:
  standard unitary cyclic-phase generator triple in $\mathrm{SU}(3)$, its trace coordinates, and
  membership on the $(3, k, 3)$-type Lawton relative character variety.
-/

public section

namespace PaperLib.CharacterVariety

open Matrix

/-! ### Basic $\mathrm{SL}_3(A)$ trace identities -/

section SL3TraceIdentities

variable {A : Type*} [CommRing A]

/-- The matrix trace of an element of $\mathrm{SL}_3(A)$. -/
def sl3Trace (M : SpecialLinearGroup (Fin 3) A) : A :=
  Matrix.trace (M : Matrix (Fin 3) (Fin 3) A)

/-- Definitional unfolding of `PaperLib.CharacterVariety.sl3Trace`. -/
theorem sl3Trace_def (M : SpecialLinearGroup (Fin 3) A) :
    sl3Trace M = Matrix.trace (M : Matrix (Fin 3) (Fin 3) A) := by
  rfl

private lemma matrix_three_trace_eq (M : Matrix (Fin 3) (Fin 3) A) :
    Matrix.trace M = M 0 0 + M 1 1 + M 2 2 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]

/-- The trace of the identity matrix in $\mathrm{SL}_3(A)$ is $3$. -/
@[simp, grind =] theorem sl3Trace_one :
    sl3Trace (1 : SpecialLinearGroup (Fin 3) A) = 3 := by
  rw [sl3Trace_def, SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Matrix trace on $\mathrm{SL}_3(A)$ is symmetric in products:
$\mathrm{tr}(MN) = \mathrm{tr}(NM)$. -/
theorem sl3Trace_mul_comm (M N : SpecialLinearGroup (Fin 3) A) :
    sl3Trace (M * N) = sl3Trace (N * M) := by
  simp only [sl3Trace_def, SpecialLinearGroup.coe_mul]
  exact Matrix.trace_mul_comm (M : Matrix (Fin 3) (Fin 3) A) (N : Matrix (Fin 3) (Fin 3) A)

/-- Matrix trace on $\mathrm{SL}_3(A)$ is invariant under conjugation. -/
@[simp, grind =] theorem sl3Trace_conj (g M : SpecialLinearGroup (Fin 3) A) :
    sl3Trace (g * M * g⁻¹) = sl3Trace M := by
  rw [sl3Trace_mul_comm (g * M) g⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Matrix trace on $\mathrm{SL}_3(A)$ is invariant under transposition. -/
@[simp, grind =] theorem sl3Trace_transpose (M : SpecialLinearGroup (Fin 3) A) :
    sl3Trace M.transpose = sl3Trace M := by
  rw [sl3Trace_def, sl3Trace_def, SpecialLinearGroup.coe_transpose, Matrix.trace_transpose]

/-- For every $M \in \mathrm{SL}_3(A)$,
$2\,\mathrm{tr}(M^{-1}) = \mathrm{tr}(M)^2 - \mathrm{tr}(M^2)$. -/
theorem two_mul_sl3Trace_inv (M : SpecialLinearGroup (Fin 3) A) :
    2 * sl3Trace M⁻¹ =
      sl3Trace M ^ 2 - Matrix.trace ((M : Matrix (Fin 3) (Fin 3) A) ^ 2) := by
  simp only [sl3Trace_def, SpecialLinearGroup.coe_inv, sq]
  rw [matrix_three_trace_eq, matrix_three_trace_eq, matrix_three_trace_eq,
    Matrix.adjugate_fin_three]
  simp [Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- For every $M \in \mathrm{SL}_3(A)$, $\det(I - M) = \mathrm{tr}(M^{-1}) - \mathrm{tr}(M)$. -/
theorem det_one_sub_eq_sl3Trace_inv_sub_sl3Trace (M : SpecialLinearGroup (Fin 3) A) :
    Matrix.det ((1 : Matrix (Fin 3) (Fin 3) A) - (M : Matrix (Fin 3) (Fin 3) A)) =
      sl3Trace M⁻¹ - sl3Trace M := by
  have hdet : Matrix.det (M : Matrix (Fin 3) (Fin 3) A) = 1 := M.prop
  rw [Matrix.det_fin_three] at hdet
  simp only [sl3Trace_def, SpecialLinearGroup.coe_inv]
  rw [Matrix.det_fin_three, matrix_three_trace_eq, matrix_three_trace_eq,
    Matrix.adjugate_fin_three]
  simp [Matrix.sub_apply]
  linear_combination -hdet

/-- If $M \in \mathrm{SL}_3(A)$ satisfies $\det(I - M) = 0$, then
$\mathrm{tr}(M^{-1}) = \mathrm{tr}(M)$. -/
theorem sl3Trace_inv_eq_self_of_det_one_sub_eq_zero (M : SpecialLinearGroup (Fin 3) A)
    (h1 : Matrix.det ((1 : Matrix (Fin 3) (Fin 3) A) - (M : Matrix (Fin 3) (Fin 3) A)) = 0) :
    sl3Trace M⁻¹ = sl3Trace M :=
  sub_eq_zero.mp ((det_one_sub_eq_sl3Trace_inv_sub_sl3Trace M).symm.trans h1)

/-- If $M \in \mathrm{SL}_3(K)$ over a field $K$ has $1$ as an eigenvalue ($\det(I - M) = 0$), then
$\mathrm{tr}(M^{-1}) = \mathrm{tr}(M)$. -/
theorem sl3Trace_inv_eq_self_of_eigenvalue_one {K : Type*} [Field K]
    (M : SpecialLinearGroup (Fin 3) K)
    (h1 : Matrix.det ((1 : Matrix (Fin 3) (Fin 3) K) - (M : Matrix (Fin 3) (Fin 3) K)) = 0) :
    sl3Trace M⁻¹ = sl3Trace M :=
  sl3Trace_inv_eq_self_of_det_one_sub_eq_zero M h1

private lemma coe_inv_eq_conjTranspose_of_mem_su {n : ℕ}
    {M : SpecialLinearGroup (Fin n) ℂ}
    (hM : (M : Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ) :
    ((M⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (M : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  have hu : (M : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin n) ℂ :=
    specialUnitaryGroup_le_unitaryGroup hM
  have hmul : (M : Matrix (Fin n) (Fin n) ℂ) * (M : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hu
  have hleft :
      ((M⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (M : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  calc ((M⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      = ((M⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * 1 :=
        (mul_one _).symm
    _ = ((M⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          ((M : Matrix (Fin n) (Fin n) ℂ) * (M : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
        rw [hmul]
    _ = (((M⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          (M : Matrix (Fin n) (Fin n) ℂ)) * (M : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [Matrix.mul_assoc]
    _ = (M : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [hleft, one_mul]

private lemma inv_mem_su_of_mem_su {n : ℕ}
    {M : SpecialLinearGroup (Fin n) ℂ}
    (hM : (M : Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ) :
    ((M⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      specialUnitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, M⁻¹.prop⟩
  rw [coe_inv_eq_conjTranspose_of_mem_su hM, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  simpa only [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff'.mp (specialUnitaryGroup_le_unitaryGroup hM)

/-- For $M \in \mathrm{SU}(3)$, the complex conjugate of $\mathrm{tr}(M)$ equals
$\mathrm{tr}(M^{-1})$. -/
theorem star_sl3Trace_of_mem_su {M : SpecialLinearGroup (Fin 3) ℂ}
    (hM : (M : Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ) :
    star (sl3Trace M) = sl3Trace M⁻¹ := by
  rw [sl3Trace_def, sl3Trace_def, coe_inv_eq_conjTranspose_of_mem_su hM,
    ← Matrix.trace_conjTranspose]

end SL3TraceIdentities

/-! ### Linear representations, unitarizability, irreducibility, and contragredient duality -/

section MatrixRepresentations

/-- A representation $\rho : \Gamma \to \mathrm{SL}_n(\mathbb{C})$ is *unitarizable* if it is
conjugate in $\mathrm{SL}_n(\mathbb{C})$ to a representation taking values in $\mathrm{SU}(n)$. -/
def IsUnitarizableRep {Γ : Type*} [Group Γ] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) ℂ) : Prop :=
  ∃ g : SpecialLinearGroup (Fin n) ℂ,
    ∀ γ : Γ, ((PaperLib.MonoidHom.conjBy g ρ γ : SpecialLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ

/-- Definitional unfolding of `PaperLib.CharacterVariety.IsUnitarizableRep`. -/
theorem isUnitarizableRep_def {Γ : Type*} [Group Γ] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) ℂ) :
    IsUnitarizableRep ρ ↔
      ∃ g : SpecialLinearGroup (Fin n) ℂ,
        ∀ γ : Γ, ((PaperLib.MonoidHom.conjBy g ρ γ : SpecialLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ :=
  Iff.rfl

/-- Characterization of `PaperLib.CharacterVariety.IsUnitarizableRep`. -/
theorem isUnitarizableRep_iff {Γ : Type*} [Group Γ] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) ℂ) :
    IsUnitarizableRep ρ ↔
      ∃ g : SpecialLinearGroup (Fin n) ℂ,
        ∀ γ : Γ, ((g * ρ γ * g⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
          specialUnitaryGroup (Fin n) ℂ := by
  simp only [isUnitarizableRep_def, PaperLib.MonoidHom.conjBy_apply]

/-- Unitarizability is invariant under conjugation in $\mathrm{SL}_n(\mathbb{C})$. -/
@[simp] theorem isUnitarizableRep_conjBy_iff {Γ : Type*} [Group Γ] {n : ℕ}
    (h : SpecialLinearGroup (Fin n) ℂ) (ρ : Γ →* SpecialLinearGroup (Fin n) ℂ) :
    IsUnitarizableRep (PaperLib.MonoidHom.conjBy h ρ) ↔ IsUnitarizableRep ρ := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g * h, fun γ ↦ ?_⟩
    rw [PaperLib.MonoidHom.conjBy_mul]
    exact hg γ
  · rintro ⟨g, hg⟩
    refine ⟨g * h⁻¹, fun γ ↦ ?_⟩
    rw [← PaperLib.MonoidHom.conjBy_mul, mul_assoc, inv_mul_cancel, mul_one]
    exact hg γ

/-- Any representation taking values directly in $\mathrm{SU}(n)$ is unitarizable. -/
theorem isUnitarizableRep_of_mem_su {Γ : Type*} [Group Γ] {n : ℕ}
    {ρ : Γ →* SpecialLinearGroup (Fin n) ℂ}
    (hρ : ∀ γ : Γ, (ρ γ : Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ) :
    IsUnitarizableRep ρ :=
  ⟨1, fun γ ↦ by simpa using hρ γ⟩

/-- A matrix representation $\rho : \Gamma \to \mathrm{SL}_n(K)$ over a field $K$ is *irreducible*
if the only $\rho(\Gamma)$-invariant $K$-subspaces of $K^n$ are $\{0\}$ and $K^n$. -/
def IsIrreducibleMatrixRep {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) K) : Prop :=
  ∀ W : Submodule K (Fin n → K),
    (∀ γ : Γ, ∀ v ∈ W, (ρ γ : Matrix (Fin n) (Fin n) K).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Definitional unfolding of `PaperLib.CharacterVariety.IsIrreducibleMatrixRep`. -/
theorem isIrreducibleMatrixRep_def {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) K) :
    IsIrreducibleMatrixRep ρ ↔
      ∀ W : Submodule K (Fin n → K),
        (∀ γ : Γ, ∀ v ∈ W, (ρ γ : Matrix (Fin n) (Fin n) K).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

/-- Characterization of `PaperLib.CharacterVariety.IsIrreducibleMatrixRep`. -/
theorem isIrreducibleMatrixRep_iff {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) K) :
    IsIrreducibleMatrixRep ρ ↔
      ∀ W : Submodule K (Fin n → K),
        (∀ γ : Γ, ∀ v ∈ W, (ρ γ : Matrix (Fin n) (Fin n) K).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

private lemma isIrreducibleMatrixRep_conjBy_of {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    {g : SpecialLinearGroup (Fin n) K} {ρ : Γ →* SpecialLinearGroup (Fin n) K}
    (hρ : IsIrreducibleMatrixRep ρ) :
    IsIrreducibleMatrixRep (PaperLib.MonoidHom.conjBy g ρ) := by
  intro W hW
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := SpecialLinearGroup.toLin' g
  have he : ∀ v, e v = (g : Matrix (Fin n) (Fin n) K).mulVec v := fun _ ↦ rfl
  have hes :
      ∀ v, e.symm v =
        ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec v := by
    intro v
    have hmul :
        (g : Matrix (Fin n) (Fin n) K) *
          ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    apply e.injective
    rw [e.apply_symm_apply, he, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  let W' : Submodule K (Fin n → K) := W.map e.symm.toLinearMap
  have hW' : ∀ γ : Γ, ∀ v ∈ W', (ρ γ : Matrix (Fin n) (Fin n) K).mulVec v ∈ W' := by
    intro γ v hv
    rcases hv with ⟨w, hw, rfl⟩
    refine ⟨((PaperLib.MonoidHom.conjBy g ρ γ : SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K).mulVec w,
      hW γ w hw, ?_⟩
    rw [PaperLib.MonoidHom.conjBy_apply]
    change e.symm
      (((g * ρ γ * g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec w) =
      (ρ γ : Matrix (Fin n) (Fin n) K).mulVec (e.symm w)
    rw [hes, hes, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    simp only [SpecialLinearGroup.coe_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hg :
        ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (g : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    rw [hg, one_mul]
  rcases hρ W' hW' with hbot | htop
  · left
    ext w
    simp only [Submodule.mem_bot]
    constructor
    · intro hw
      have hmem : e.symm w ∈ W' := ⟨w, hw, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact (map_eq_zero_iff e.symm e.symm.injective).mp hmem
    · rintro rfl
      exact W.zero_mem
  · right
    ext w
    simp only [Submodule.mem_top, iff_true]
    have hmem : e.symm w ∈ W' := by rw [htop]; trivial
    rcases hmem with ⟨u, hu, huw⟩
    have hEq : u = w := e.symm.injective huw
    exact hEq ▸ hu

/-- Matrix irreducibility is invariant under conjugation in $\mathrm{SL}_n(K)$. -/
@[simp] theorem isIrreducibleMatrixRep_conjBy_iff {Γ K : Type*} [Group Γ] [Field K] {n : ℕ}
    (g : SpecialLinearGroup (Fin n) K) (ρ : Γ →* SpecialLinearGroup (Fin n) K) :
    IsIrreducibleMatrixRep (PaperLib.MonoidHom.conjBy g ρ) ↔ IsIrreducibleMatrixRep ρ := by
  refine ⟨fun h ↦ ?_, isIrreducibleMatrixRep_conjBy_of⟩
  have h' := isIrreducibleMatrixRep_conjBy_of (g := g⁻¹) h
  rw [← PaperLib.MonoidHom.conjBy_mul, inv_mul_cancel, PaperLib.MonoidHom.conjBy_one] at h'
  exact h'

private lemma specialLinearGroup_transpose_mul {A : Type*} [CommRing A] {n : ℕ}
    (M N : SpecialLinearGroup (Fin n) A) :
    (M * N).transpose = N.transpose * M.transpose := by
  apply Subtype.ext
  change ((M * N).transpose : Matrix (Fin n) (Fin n) A) =
    ((N.transpose * M.transpose : SpecialLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A)
  rw [SpecialLinearGroup.coe_transpose, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_transpose,
    SpecialLinearGroup.coe_transpose, Matrix.transpose_mul]

private lemma specialLinearGroup_transpose_transpose {A : Type*} [CommRing A] {n : ℕ}
    (M : SpecialLinearGroup (Fin n) A) :
    M.transpose.transpose = M := by
  apply Subtype.ext
  change (M.transpose.transpose : Matrix (Fin n) (Fin n) A) = (M : Matrix (Fin n) (Fin n) A)
  rw [SpecialLinearGroup.coe_transpose, SpecialLinearGroup.coe_transpose,
    Matrix.transpose_transpose]

private lemma specialLinearGroup_transpose_one {A : Type*} [CommRing A] {n : ℕ} :
    (1 : SpecialLinearGroup (Fin n) A).transpose = 1 := by
  apply Subtype.ext
  change ((1 : SpecialLinearGroup (Fin n) A).transpose : Matrix (Fin n) (Fin n) A) =
    ((1 : SpecialLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A)
  rw [SpecialLinearGroup.coe_transpose, SpecialLinearGroup.coe_one, Matrix.transpose_one]

private lemma specialLinearGroup_transpose_inv {A : Type*} [CommRing A] {n : ℕ}
    (M : SpecialLinearGroup (Fin n) A) :
    M⁻¹.transpose = M.transpose⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← specialLinearGroup_transpose_mul, mul_inv_cancel, specialLinearGroup_transpose_one]

/-- The contragredient involution $M \mapsto (M^{-1})^{\mathsf{T}}$ as a group automorphism of
$\mathrm{SL}_n(A)$. -/
def contragredientSL {A : Type*} [CommRing A] {n : ℕ} :
    SpecialLinearGroup (Fin n) A ≃* SpecialLinearGroup (Fin n) A where
  toFun M := M⁻¹.transpose
  invFun M := M⁻¹.transpose
  left_inv M := by
    dsimp only
    rw [specialLinearGroup_transpose_inv, specialLinearGroup_transpose_transpose, inv_inv]
  right_inv M := by
    dsimp only
    rw [specialLinearGroup_transpose_inv, specialLinearGroup_transpose_transpose, inv_inv]
  map_mul' M N := by
    rw [_root_.mul_inv_rev, specialLinearGroup_transpose_mul]

/-- Pointwise formula for `PaperLib.CharacterVariety.contragredientSL`:
$M \mapsto (M^{-1})^{\mathsf{T}}$. -/
theorem contragredientSL_apply {A : Type*} [CommRing A] {n : ℕ}
    (M : SpecialLinearGroup (Fin n) A) :
    contragredientSL M = M⁻¹.transpose := by
  rfl

/-- The inverse of `PaperLib.CharacterVariety.contragredientSL` is itself. -/
@[simp] theorem contragredientSL_symm {A : Type*} [CommRing A] {n : ℕ} :
    (contragredientSL (A := A) (n := n)).symm = contragredientSL := by
  rfl

/-- Applying `PaperLib.CharacterVariety.contragredientSL` twice returns the original matrix. -/
@[simp] theorem contragredientSL_contragredientSL {A : Type*} [CommRing A] {n : ℕ}
    (M : SpecialLinearGroup (Fin n) A) :
    contragredientSL (contragredientSL M) = M :=
  contragredientSL.left_inv M

/-- `PaperLib.CharacterVariety.contragredientSL` is an involution on $\mathrm{SL}_n(A)$. -/
theorem contragredientSL_involutive {A : Type*} [CommRing A] {n : ℕ} :
    Function.Involutive (contragredientSL (A := A) (n := n)) :=
  contragredientSL_contragredientSL

private lemma contragredientSL_mem_su_of_mem_su {n : ℕ}
    {M : SpecialLinearGroup (Fin n) ℂ}
    (hM : (M : Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ) :
    ((contragredientSL M : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      specialUnitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, (contragredientSL M).prop⟩
  rw [contragredientSL_apply, SpecialLinearGroup.coe_transpose,
    coe_inv_eq_conjTranspose_of_mem_su hM, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose]
  have hct : (((M : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᵀ)ᴴ = (M : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hu : (M : Matrix (Fin n) (Fin n) ℂ) * (M : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (specialUnitaryGroup_le_unitaryGroup hM)
  rw [hct, ← Matrix.transpose_mul, hu, Matrix.transpose_one]

/-- An element $M \in \mathrm{SL}_n(\mathbb{C})$ lies in $\mathrm{SU}(n)$ if and only if its
contragredient $(M^{-1})^{\mathsf{T}}$ lies in $\mathrm{SU}(n)$. -/
@[simp] theorem contragredientSL_mem_su_iff {n : ℕ}
    (M : SpecialLinearGroup (Fin n) ℂ) :
    ((contragredientSL M : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
        specialUnitaryGroup (Fin n) ℂ ↔
      (M : Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ := by
  refine ⟨fun h ↦ ?_, contragredientSL_mem_su_of_mem_su⟩
  simpa only [contragredientSL_contragredientSL] using contragredientSL_mem_su_of_mem_su h

/-- The contragredient representation $\rho^*(\gamma) = (\rho(\gamma)^{-1})^{\mathsf{T}}$. -/
def contragredientRep {Γ A : Type*} [Group Γ] [CommRing A] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) A) : Γ →* SpecialLinearGroup (Fin n) A :=
  contragredientSL.toMonoidHom.comp ρ

/-- Definitional unfolding of `PaperLib.CharacterVariety.contragredientRep`. -/
theorem contragredientRep_def {Γ A : Type*} [Group Γ] [CommRing A] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) A) :
    contragredientRep ρ = contragredientSL.toMonoidHom.comp ρ := by
  rfl

/-- Pointwise evaluation of `PaperLib.CharacterVariety.contragredientRep`. -/
@[simp, grind =] theorem contragredientRep_apply {Γ A : Type*} [Group Γ] [CommRing A] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) A) (γ : Γ) :
    contragredientRep ρ γ = contragredientSL (ρ γ) := by
  rfl

/-- Applying `PaperLib.CharacterVariety.contragredientRep` twice returns the original
representation. -/
@[simp] theorem contragredientRep_contragredientRep {Γ A : Type*} [Group Γ] [CommRing A] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) A) :
    contragredientRep (contragredientRep ρ) = ρ := by
  ext γ
  simp

/-- `PaperLib.CharacterVariety.contragredientRep` is an involution on
$\mathrm{SL}_n(A)$-representations. -/
theorem contragredientRep_involutive {Γ A : Type*} [Group Γ] [CommRing A] {n : ℕ} :
    Function.Involutive
      (contragredientRep : (Γ →* SpecialLinearGroup (Fin n) A) → _) :=
  contragredientRep_contragredientRep

/-- The contragredient representation has the same kernel as the original representation. -/
@[simp] theorem ker_contragredientRep {Γ A : Type*} [Group Γ] [CommRing A] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) A) :
    (contragredientRep ρ).ker = ρ.ker := by
  ext γ
  simp only [_root_.MonoidHom.mem_ker, contragredientRep_apply]
  exact map_eq_one_iff contragredientSL contragredientSL.injective

/-- Contragredient duality intertwines conjugation by $g$ with conjugation by
`contragredientSL g`. -/
theorem contragredientRep_conjBy {Γ A : Type*} [Group Γ] [CommRing A] {n : ℕ}
    (g : SpecialLinearGroup (Fin n) A) (ρ : Γ →* SpecialLinearGroup (Fin n) A) :
    contragredientRep (PaperLib.MonoidHom.conjBy g ρ) =
      PaperLib.MonoidHom.conjBy (contragredientSL g) (contragredientRep ρ) := by
  ext γ
  simp [map_mul, map_inv]

/-- A complex $\mathrm{SL}_n(\mathbb{C})$-representation is unitarizable if and only if its
contragredient representation is unitarizable. -/
@[simp] theorem isUnitarizableRep_contragredientRep_iff {Γ : Type*} [Group Γ] {n : ℕ}
    (ρ : Γ →* SpecialLinearGroup (Fin n) ℂ) :
    IsUnitarizableRep (contragredientRep ρ) ↔ IsUnitarizableRep ρ := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨contragredientSL g, fun γ ↦ ?_⟩
    have hγ := hg γ
    rw [← contragredientSL_mem_su_iff]
    have heq :
        contragredientSL (PaperLib.MonoidHom.conjBy (contragredientSL g) ρ γ) =
          PaperLib.MonoidHom.conjBy g (contragredientRep ρ) γ := by
      change contragredientRep (PaperLib.MonoidHom.conjBy (contragredientSL g) ρ) γ = _
      rw [contragredientRep_conjBy, contragredientSL_contragredientSL]
    rw [heq]
    exact hγ
  · rintro ⟨g, hg⟩
    refine ⟨contragredientSL g, fun γ ↦ ?_⟩
    rw [← contragredientRep_conjBy, contragredientRep_apply, contragredientSL_mem_su_iff]
    exact hg γ

end MatrixRepresentations

/-! ### Global trace coordinates for pairs in $\mathrm{SL}_3(A)$ -/

section SL3PairCoordinates

variable {A : Type*} [CommRing A]

/-- First global trace coordinate $X(M_0, M_1) = \mathrm{tr}(M_1 M_0^{-1})$ on
$\mathrm{SL}_3(A)^2$. -/
def sl3PairX (M₀ M₁ : SpecialLinearGroup (Fin 3) A) : A :=
  sl3Trace (M₁ * M₀⁻¹)

/-- Definitional unfolding of `PaperLib.CharacterVariety.sl3PairX`. -/
theorem sl3PairX_def (M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairX M₀ M₁ = sl3Trace (M₁ * M₀⁻¹) := by
  rfl

/-- Second global trace coordinate $Y(M_0, M_1) = \mathrm{tr}(M_1^{-1} M_0)$ on
$\mathrm{SL}_3(A)^2$. -/
def sl3PairY (M₀ M₁ : SpecialLinearGroup (Fin 3) A) : A :=
  sl3Trace (M₁⁻¹ * M₀)

/-- Definitional unfolding of `PaperLib.CharacterVariety.sl3PairY`. -/
theorem sl3PairY_def (M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairY M₀ M₁ = sl3Trace (M₁⁻¹ * M₀) := by
  rfl

/-- Third global trace coordinate $Z(M_0, M_1) = \mathrm{tr}(M_1 M_0 M_1^{-1} M_0^{-1})$ on
$\mathrm{SL}_3(A)^2$. -/
def sl3PairZ (M₀ M₁ : SpecialLinearGroup (Fin 3) A) : A :=
  sl3Trace (M₁ * M₀ * M₁⁻¹ * M₀⁻¹)

/-- Definitional unfolding of `PaperLib.CharacterVariety.sl3PairZ`. -/
theorem sl3PairZ_def (M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairZ M₀ M₁ = sl3Trace (M₁ * M₀ * M₁⁻¹ * M₀⁻¹) := by
  rfl

/-- Fourth global trace coordinate $\tilde{Z}(M_0, M_1) = \mathrm{tr}(M_0 M_1 M_0^{-1} M_1^{-1})$
on $\mathrm{SL}_3(A)^2$. -/
def sl3PairZtilde (M₀ M₁ : SpecialLinearGroup (Fin 3) A) : A :=
  sl3Trace (M₀ * M₁ * M₀⁻¹ * M₁⁻¹)

/-- Definitional unfolding of `PaperLib.CharacterVariety.sl3PairZtilde`. -/
theorem sl3PairZtilde_def (M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairZtilde M₀ M₁ = sl3Trace (M₀ * M₁ * M₀⁻¹ * M₁⁻¹) := by
  rfl

/-- `PaperLib.CharacterVariety.sl3PairX` is invariant under simultaneous conjugation. -/
@[simp, grind =] theorem sl3PairX_conj (g M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairX (g * M₀ * g⁻¹) (g * M₁ * g⁻¹) = sl3PairX M₀ M₁ := by
  rw [sl3PairX_def, sl3PairX_def,
    show (g * M₁ * g⁻¹) * (g * M₀ * g⁻¹)⁻¹ = g * (M₁ * M₀⁻¹) * g⁻¹ by group,
    sl3Trace_conj]

/-- `PaperLib.CharacterVariety.sl3PairY` is invariant under simultaneous conjugation. -/
@[simp, grind =] theorem sl3PairY_conj (g M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairY (g * M₀ * g⁻¹) (g * M₁ * g⁻¹) = sl3PairY M₀ M₁ := by
  rw [sl3PairY_def, sl3PairY_def,
    show (g * M₁ * g⁻¹)⁻¹ * (g * M₀ * g⁻¹) = g * (M₁⁻¹ * M₀) * g⁻¹ by group,
    sl3Trace_conj]

/-- `PaperLib.CharacterVariety.sl3PairZ` is invariant under simultaneous conjugation. -/
@[simp, grind =] theorem sl3PairZ_conj (g M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairZ (g * M₀ * g⁻¹) (g * M₁ * g⁻¹) = sl3PairZ M₀ M₁ := by
  rw [sl3PairZ_def, sl3PairZ_def,
    show (g * M₁ * g⁻¹) * (g * M₀ * g⁻¹) * (g * M₁ * g⁻¹)⁻¹ * (g * M₀ * g⁻¹)⁻¹ =
      g * (M₁ * M₀ * M₁⁻¹ * M₀⁻¹) * g⁻¹ by group,
    sl3Trace_conj]

/-- `PaperLib.CharacterVariety.sl3PairZtilde` is invariant under simultaneous conjugation. -/
@[simp, grind =] theorem sl3PairZtilde_conj (g M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairZtilde (g * M₀ * g⁻¹) (g * M₁ * g⁻¹) = sl3PairZtilde M₀ M₁ := by
  rw [sl3PairZtilde_def, sl3PairZtilde_def,
    show (g * M₀ * g⁻¹) * (g * M₁ * g⁻¹) * (g * M₀ * g⁻¹)⁻¹ * (g * M₁ * g⁻¹)⁻¹ =
      g * (M₀ * M₁ * M₀⁻¹ * M₁⁻¹) * g⁻¹ by group,
    sl3Trace_conj]

private lemma sl3Trace_contragredientSL (M : SpecialLinearGroup (Fin 3) A) :
    sl3Trace (contragredientSL M) = sl3Trace M⁻¹ := by
  rw [contragredientSL_apply, sl3Trace_transpose]

/-- Contragredient duality maps `sl3PairX` to `sl3PairY`. -/
@[simp] theorem sl3PairX_contragredientSL (M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairX (contragredientSL M₀) (contragredientSL M₁) = sl3PairY M₀ M₁ := by
  rw [sl3PairX_def, sl3PairY_def, ← map_inv, ← map_mul, sl3Trace_contragredientSL,
    _root_.mul_inv_rev, inv_inv, sl3Trace_mul_comm]

/-- Contragredient duality maps `sl3PairY` to `sl3PairX`. -/
@[simp] theorem sl3PairY_contragredientSL (M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairY (contragredientSL M₀) (contragredientSL M₁) = sl3PairX M₀ M₁ := by
  rw [sl3PairY_def, sl3PairX_def, ← map_inv, ← map_mul, sl3Trace_contragredientSL,
    _root_.mul_inv_rev, inv_inv, sl3Trace_mul_comm]

/-- Contragredient duality maps `sl3PairZ` to `sl3PairZtilde`. -/
@[simp] theorem sl3PairZ_contragredientSL (M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairZ (contragredientSL M₀) (contragredientSL M₁) = sl3PairZtilde M₀ M₁ := by
  rw [sl3PairZ_def, sl3PairZtilde_def, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
    sl3Trace_contragredientSL]
  congr 1
  group

/-- Contragredient duality maps `sl3PairZtilde` to `sl3PairZ`. -/
@[simp] theorem sl3PairZtilde_contragredientSL (M₀ M₁ : SpecialLinearGroup (Fin 3) A) :
    sl3PairZtilde (contragredientSL M₀) (contragredientSL M₁) = sl3PairZ M₀ M₁ := by
  rw [sl3PairZtilde_def, sl3PairZ_def, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
    sl3Trace_contragredientSL]
  congr 1
  group

/-- For $M_0, M_1 \in \mathrm{SU}(3)$, $\overline{X(M_0, M_1)} = Y(M_0, M_1)$. -/
theorem star_sl3PairX_eq_sl3PairY_of_su {M₀ M₁ : SpecialLinearGroup (Fin 3) ℂ}
    (h₀ : (M₀ : Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ)
    (h₁ : (M₁ : Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ) :
    star (sl3PairX M₀ M₁) = sl3PairY M₀ M₁ := by
  have hprod :
      ((M₁ * M₀⁻¹ : SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) ∈
        specialUnitaryGroup (Fin 3) ℂ := by
    rw [SpecialLinearGroup.coe_mul]
    exact Submonoid.mul_mem _ h₁ (inv_mem_su_of_mem_su h₀)
  rw [sl3PairX_def, sl3PairY_def, star_sl3Trace_of_mem_su hprod, _root_.mul_inv_rev, inv_inv,
    sl3Trace_mul_comm]

/-- For $M_0, M_1 \in \mathrm{SU}(3)$, $\overline{Z(M_0, M_1)} = \tilde{Z}(M_0, M_1)$. -/
theorem star_sl3PairZ_eq_sl3PairZtilde_of_su {M₀ M₁ : SpecialLinearGroup (Fin 3) ℂ}
    (h₀ : (M₀ : Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ)
    (h₁ : (M₁ : Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ) :
    star (sl3PairZ M₀ M₁) = sl3PairZtilde M₀ M₁ := by
  have hcomm :
      ((M₁ * M₀ * M₁⁻¹ * M₀⁻¹ : SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) ∈
        specialUnitaryGroup (Fin 3) ℂ := by
    simp only [SpecialLinearGroup.coe_mul]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ h₁ h₀) (inv_mem_su_of_mem_su h₁))
      (inv_mem_su_of_mem_su h₀)
  rw [sl3PairZ_def, sl3PairZtilde_def, star_sl3Trace_of_mem_su hcomm]
  congr 1
  group

/-- For any unitarizable representation $\rho : \Gamma \to \mathrm{SL}_3(\mathbb{C})$ and any
$\gamma_0, \gamma_1 \in \Gamma$, $\overline{X(\rho(\gamma_0), \rho(\gamma_1))} =
Y(\rho(\gamma_0), \rho(\gamma_1))$. -/
theorem star_sl3PairX_eq_sl3PairY_of_isUnitarizableRep {Γ : Type*} [Group Γ]
    {ρ : Γ →* SpecialLinearGroup (Fin 3) ℂ} (hρ : IsUnitarizableRep ρ) (γ₀ γ₁ : Γ) :
    star (sl3PairX (ρ γ₀) (ρ γ₁)) = sl3PairY (ρ γ₀) (ρ γ₁) := by
  rcases hρ with ⟨g, hg⟩
  have hX : sl3PairX (PaperLib.MonoidHom.conjBy g ρ γ₀)
      (PaperLib.MonoidHom.conjBy g ρ γ₁) = sl3PairX (ρ γ₀) (ρ γ₁) := by
    simp [PaperLib.MonoidHom.conjBy_apply]
  have hY : sl3PairY (PaperLib.MonoidHom.conjBy g ρ γ₀)
      (PaperLib.MonoidHom.conjBy g ρ γ₁) = sl3PairY (ρ γ₀) (ρ γ₁) := by
    simp [PaperLib.MonoidHom.conjBy_apply]
  rw [← hX, ← hY]
  exact star_sl3PairX_eq_sl3PairY_of_su (hg γ₀) (hg γ₁)

/-- For any unitarizable representation $\rho : \Gamma \to \mathrm{SL}_3(\mathbb{C})$ and any
$\gamma_0, \gamma_1 \in \Gamma$, $\overline{Z(\rho(\gamma_0), \rho(\gamma_1))} =
\tilde{Z}(\rho(\gamma_0), \rho(\gamma_1))$. -/
theorem star_sl3PairZ_eq_sl3PairZtilde_of_isUnitarizableRep {Γ : Type*} [Group Γ]
    {ρ : Γ →* SpecialLinearGroup (Fin 3) ℂ} (hρ : IsUnitarizableRep ρ) (γ₀ γ₁ : Γ) :
    star (sl3PairZ (ρ γ₀) (ρ γ₁)) = sl3PairZtilde (ρ γ₀) (ρ γ₁) := by
  rcases hρ with ⟨g, hg⟩
  have hZ : sl3PairZ (PaperLib.MonoidHom.conjBy g ρ γ₀)
      (PaperLib.MonoidHom.conjBy g ρ γ₁) = sl3PairZ (ρ γ₀) (ρ γ₁) := by
    simp [PaperLib.MonoidHom.conjBy_apply]
  have hZt : sl3PairZtilde (PaperLib.MonoidHom.conjBy g ρ γ₀)
      (PaperLib.MonoidHom.conjBy g ρ γ₁) = sl3PairZtilde (ρ γ₀) (ρ γ₁) := by
    simp [PaperLib.MonoidHom.conjBy_apply]
  rw [← hZ, ← hZt]
  exact star_sl3PairZ_eq_sl3PairZtilde_of_su (hg γ₀) (hg γ₁)

end SL3PairCoordinates

/-! ### Lawton relative character polynomial, discriminant, and singular points -/

section LawtonRelativeCharacterVariety

/-- Lawton's defining polynomial $P_t(X, Y, Z)$ for the $(3, k, 3)$-type $\mathrm{SL}_3(\mathbb{C})$
relative character variety at spectral parameter $t \in \mathbb{R}$. -/
noncomputable def lawtonRelPoly (t : ℝ) (X Y Z : ℂ) : ℂ :=
  2 * (2 * Complex.cos (2 * Real.pi * t) + Complex.cos (4 * Real.pi * t)) * (X * Y - Z) +
    4 * Complex.cos (6 * Real.pi * t) + X ^ 3 - X * Y * (Z + 3) + Y ^ 3 + Z ^ 2 + 5

/-- Definitional unfolding of `PaperLib.CharacterVariety.lawtonRelPoly`. -/
theorem lawtonRelPoly_def (t : ℝ) (X Y Z : ℂ) :
    lawtonRelPoly t X Y Z =
      2 * (2 * Complex.cos (2 * Real.pi * t) + Complex.cos (4 * Real.pi * t)) * (X * Y - Z) +
        4 * Complex.cos (6 * Real.pi * t) + X ^ 3 - X * Y * (Z + 3) + Y ^ 3 + Z ^ 2 + 5 := by
  rfl

/-- The discriminant $\Delta_t(X, Y)$ of `PaperLib.CharacterVariety.lawtonRelPoly` viewed as a
monic quadratic polynomial in $Z$. -/
noncomputable def lawtonDisc (t : ℝ) (X Y : ℂ) : ℂ :=
  (4 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) + X * Y) ^ 2 -
    4 * (2 * X * Y * (2 * Complex.cos (2 * Real.pi * t) + Complex.cos (4 * Real.pi * t)) +
      4 * Complex.cos (6 * Real.pi * t) + X ^ 3 - 3 * X * Y + Y ^ 3 + 5)

/-- Definitional unfolding of `PaperLib.CharacterVariety.lawtonDisc`. -/
theorem lawtonDisc_def (t : ℝ) (X Y : ℂ) :
    lawtonDisc t X Y =
      (4 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) + X * Y) ^ 2 -
        4 * (2 * X * Y * (2 * Complex.cos (2 * Real.pi * t) + Complex.cos (4 * Real.pi * t)) +
          4 * Complex.cos (6 * Real.pi * t) + X ^ 3 - 3 * X * Y + Y ^ 3 + 5) := by
  rfl

/-- The real discriminant $D_t(A, B)$ obtained by restricting $\Delta_t(X, Y)$ to the real slice
$X = A + iB$, $Y = A - iB$. -/
noncomputable def lawtonRealDisc (t A B : ℝ) : ℝ :=
  -8 * Real.cos (2 * Real.pi * t) * (A ^ 2 + B ^ 2 - 1) -
    4 * Real.cos (4 * Real.pi * t) * (A ^ 2 + B ^ 2 - 2) -
    8 * Real.cos (6 * Real.pi * t) + 2 * Real.cos (8 * Real.pi * t) +
    A ^ 4 - 8 * A ^ 3 + 12 * A ^ 2 + 2 * (A * (A + 12) + 6) * B ^ 2 + B ^ 4 - 10

/-- Definitional unfolding of `PaperLib.CharacterVariety.lawtonRealDisc`. -/
theorem lawtonRealDisc_def (t A B : ℝ) :
    lawtonRealDisc t A B =
      -8 * Real.cos (2 * Real.pi * t) * (A ^ 2 + B ^ 2 - 1) -
        4 * Real.cos (4 * Real.pi * t) * (A ^ 2 + B ^ 2 - 2) -
        8 * Real.cos (6 * Real.pi * t) + 2 * Real.cos (8 * Real.pi * t) +
        A ^ 4 - 8 * A ^ 3 + 12 * A ^ 2 + 2 * (A * (A + 12) + 6) * B ^ 2 + B ^ 4 - 10 := by
  rfl

/-- Symmetry of `PaperLib.CharacterVariety.lawtonRelPoly` in $(X, Y)$. -/
theorem lawtonRelPoly_comm (t : ℝ) (X Y Z : ℂ) :
    lawtonRelPoly t Y X Z = lawtonRelPoly t X Y Z := by
  rw [lawtonRelPoly_def, lawtonRelPoly_def]
  ring

/-- Symmetry of `PaperLib.CharacterVariety.lawtonDisc` in $(X, Y)$. -/
theorem lawtonDisc_comm (t : ℝ) (X Y : ℂ) :
    lawtonDisc t Y X = lawtonDisc t X Y := by
  rw [lawtonDisc_def, lawtonDisc_def]
  ring

/-- Completing the square in $Z$ shows that `PaperLib.CharacterVariety.lawtonDisc` is the
discriminant of `PaperLib.CharacterVariety.lawtonRelPoly` as a monic quadratic in $Z$. -/
theorem lawtonRelPoly_quadratic_factor (t : ℝ) (X Y Z : ℂ) :
    lawtonRelPoly t X Y Z =
      (Z - (2 * Complex.cos (2 * Real.pi * t) + Complex.cos (4 * Real.pi * t) + X * Y / 2)) ^ 2 -
        lawtonDisc t X Y / 4 := by
  rw [lawtonRelPoly_def, lawtonDisc_def]
  ring

private lemma complex_cos_four_pi (t : ℝ) :
    Complex.cos (4 * Real.pi * t) = 2 * Complex.cos (2 * Real.pi * t) ^ 2 - 1 := by
  have h : (4 * Real.pi * t : ℂ) = 2 * (2 * Real.pi * t : ℂ) := by ring
  rw [h, Complex.cos_two_mul]

private lemma complex_cos_six_pi (t : ℝ) :
    Complex.cos (6 * Real.pi * t) =
      4 * Complex.cos (2 * Real.pi * t) ^ 3 - 3 * Complex.cos (2 * Real.pi * t) := by
  have h : (6 * Real.pi * t : ℂ) = 3 * (2 * Real.pi * t : ℂ) := by ring
  rw [h, Complex.cos_three_mul]

private lemma complex_cos_eight_pi (t : ℝ) :
    Complex.cos (8 * Real.pi * t) =
      8 * Complex.cos (2 * Real.pi * t) ^ 4 - 8 * Complex.cos (2 * Real.pi * t) ^ 2 + 1 := by
  have h : (8 * Real.pi * t : ℂ) = 2 * (4 * Real.pi * t : ℂ) := by ring
  rw [h, Complex.cos_two_mul, complex_cos_four_pi]
  ring

private lemma complex_sin_sq_pi (t : ℝ) :
    Complex.sin (Real.pi * t) ^ 2 = (1 - Complex.cos (2 * Real.pi * t)) / 2 := by
  have h : (2 * Real.pi * t : ℂ) = 2 * (Real.pi * t : ℂ) := by ring
  rw [h, Complex.cos_two_mul']
  have hsc := Complex.sin_sq_add_cos_sq (Real.pi * t : ℂ)
  linear_combination hsc / 2

/-- Along the conjugate-pair slice $X = A + iB$, $Y = A - iB$ with $A, B \in \mathbb{R}$, the
complex discriminant `PaperLib.CharacterVariety.lawtonDisc` agrees with the real discriminant
`PaperLib.CharacterVariety.lawtonRealDisc`. -/
theorem lawtonRealDisc_eq_lawtonDisc (t A B : ℝ) :
    (lawtonRealDisc t A B : ℂ) =
      lawtonDisc t (A + Complex.I * B) (A - Complex.I * B) := by
  rw [lawtonRealDisc_def, lawtonDisc_def]
  push_cast
  rw [complex_cos_four_pi, complex_cos_six_pi, complex_cos_eight_pi]
  ring_nf
  rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
  ring

/-- First singular point $(X_1, Y_1, Z_1)$ on the Lawton relative character surface. -/
noncomputable def lawtonSing1 (t : ℝ) : ℂ × ℂ × ℂ :=
  (4 * Complex.sin (Real.pi * t) ^ 2,
   4 * Complex.sin (Real.pi * t) ^ 2,
   -2 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) + 3)

/-- Definitional unfolding of `PaperLib.CharacterVariety.lawtonSing1`. -/
theorem lawtonSing1_def (t : ℝ) :
    lawtonSing1 t =
      (4 * Complex.sin (Real.pi * t) ^ 2,
       4 * Complex.sin (Real.pi * t) ^ 2,
       -2 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) + 3) := by
  rfl

/-- Second singular point $(X_2, Y_2, Z_2)$ on the Lawton relative character surface. -/
noncomputable def lawtonSing2 (t : ℝ) : ℂ × ℂ × ℂ :=
  (-2 * Complex.I * ((Real.sqrt 3 : ℂ) - Complex.I) * Complex.sin (Real.pi * t) ^ 2,
   2 * Complex.I * ((Real.sqrt 3 : ℂ) + Complex.I) * Complex.sin (Real.pi * t) ^ 2,
   -2 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) + 3)

/-- Definitional unfolding of `PaperLib.CharacterVariety.lawtonSing2`. -/
theorem lawtonSing2_def (t : ℝ) :
    lawtonSing2 t =
      (-2 * Complex.I * ((Real.sqrt 3 : ℂ) - Complex.I) * Complex.sin (Real.pi * t) ^ 2,
       2 * Complex.I * ((Real.sqrt 3 : ℂ) + Complex.I) * Complex.sin (Real.pi * t) ^ 2,
       -2 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) + 3) := by
  rfl

/-- Third singular point $(X_3, Y_3, Z_3)$ on the Lawton relative character surface, obtained by
swapping the $X$ and $Y$ coordinates of `PaperLib.CharacterVariety.lawtonSing2`. -/
noncomputable def lawtonSing3 (t : ℝ) : ℂ × ℂ × ℂ :=
  (2 * Complex.I * ((Real.sqrt 3 : ℂ) + Complex.I) * Complex.sin (Real.pi * t) ^ 2,
   -2 * Complex.I * ((Real.sqrt 3 : ℂ) - Complex.I) * Complex.sin (Real.pi * t) ^ 2,
   -2 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) + 3)

/-- Definitional unfolding of `PaperLib.CharacterVariety.lawtonSing3`. -/
theorem lawtonSing3_def (t : ℝ) :
    lawtonSing3 t =
      (2 * Complex.I * ((Real.sqrt 3 : ℂ) + Complex.I) * Complex.sin (Real.pi * t) ^ 2,
       -2 * Complex.I * ((Real.sqrt 3 : ℂ) - Complex.I) * Complex.sin (Real.pi * t) ^ 2,
       -2 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) + 3) := by
  rfl

/-- The first singular point `PaperLib.CharacterVariety.lawtonSing1` lies on the zero locus of
`PaperLib.CharacterVariety.lawtonRelPoly`. -/
theorem lawtonRelPoly_sing1 (t : ℝ) :
    lawtonRelPoly t (lawtonSing1 t).1 (lawtonSing1 t).2.1 (lawtonSing1 t).2.2 = 0 := by
  rw [lawtonSing1_def, lawtonRelPoly_def]
  dsimp only
  rw [complex_sin_sq_pi, complex_cos_four_pi, complex_cos_six_pi]
  ring

private lemma lawton_cube_root_symm (t : ℝ) (ω X Y Z : ℂ) (hω : ω ^ 3 = 1) :
    lawtonRelPoly t (ω * X) (ω ^ 2 * Y) Z = lawtonRelPoly t X Y Z := by
  rw [lawtonRelPoly_def, lawtonRelPoly_def]
  have hmul : (ω * X) * (ω ^ 2 * Y) = X * Y := by
    calc (ω * X) * (ω ^ 2 * Y) = ω ^ 3 * (X * Y) := by ring
      _ = X * Y := by rw [hω, one_mul]
  have hx3 : (ω * X) ^ 3 = X ^ 3 := by
    calc (ω * X) ^ 3 = ω ^ 3 * X ^ 3 := by ring
      _ = X ^ 3 := by rw [hω, one_mul]
  have hy3 : (ω ^ 2 * Y) ^ 3 = Y ^ 3 := by
    calc (ω ^ 2 * Y) ^ 3 = (ω ^ 3) ^ 2 * Y ^ 3 := by ring
      _ = Y ^ 3 := by rw [hω, one_pow, one_mul]
  rw [hmul, hx3, hy3]

private lemma lawton_disc_cube_root_symm (t : ℝ) (ω X Y : ℂ) (hω : ω ^ 3 = 1) :
    lawtonDisc t (ω * X) (ω ^ 2 * Y) = lawtonDisc t X Y := by
  rw [lawtonDisc_def, lawtonDisc_def]
  have h1 : ω * X * (ω ^ 2 * Y) = X * Y := by
    calc ω * X * (ω ^ 2 * Y) = ω ^ 3 * (X * Y) := by ring
      _ = X * Y := by rw [hω, one_mul]
  have h2 : (ω * X) ^ 3 = X ^ 3 := by
    calc (ω * X) ^ 3 = ω ^ 3 * X ^ 3 := by ring
      _ = X ^ 3 := by rw [hω, one_mul]
  have h3 : (ω ^ 2 * Y) ^ 3 = Y ^ 3 := by
    calc (ω ^ 2 * Y) ^ 3 = (ω ^ 3) ^ 2 * Y ^ 3 := by ring
      _ = Y ^ 3 := by rw [hω, one_pow, one_mul]
  calc
      (4 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) +
          ω * X * (ω ^ 2 * Y)) ^ 2 -
        4 * (2 * (ω * X) * (ω ^ 2 * Y) *
              (2 * Complex.cos (2 * Real.pi * t) + Complex.cos (4 * Real.pi * t)) +
            4 * Complex.cos (6 * Real.pi * t) + (ω * X) ^ 3 -
            3 * (ω * X) * (ω ^ 2 * Y) + (ω ^ 2 * Y) ^ 3 + 5)
      = (4 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) +
            ω * X * (ω ^ 2 * Y)) ^ 2 -
          4 * (2 * (ω * X * (ω ^ 2 * Y)) *
                (2 * Complex.cos (2 * Real.pi * t) + Complex.cos (4 * Real.pi * t)) +
              4 * Complex.cos (6 * Real.pi * t) + (ω * X) ^ 3 -
              3 * (ω * X * (ω ^ 2 * Y)) + (ω ^ 2 * Y) ^ 3 + 5) := by ring
    _ = (4 * Complex.cos (2 * Real.pi * t) + 2 * Complex.cos (4 * Real.pi * t) + X * Y) ^ 2 -
          4 * (2 * X * Y * (2 * Complex.cos (2 * Real.pi * t) + Complex.cos (4 * Real.pi * t)) +
            4 * Complex.cos (6 * Real.pi * t) + X ^ 3 - 3 * X * Y + Y ^ 3 + 5) := by
          rw [h1, h2, h3]; ring

private lemma sing2_as_cube_root (t : ℝ) :
    let ω : ℂ := (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2
    ω ^ 3 = 1 ∧
      (lawtonSing2 t).1 = ω * (lawtonSing1 t).1 ∧
      (lawtonSing2 t).2.1 = ω ^ 2 * (lawtonSing1 t).2.1 := by
  intro ω
  have hs3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    have hpow :
        ((-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 3 =
          (-1 - 3 * Complex.I * (Real.sqrt 3 : ℂ) -
            3 * Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 -
            Complex.I ^ 2 * Complex.I * (Real.sqrt 3 : ℂ) ^ 2 * (Real.sqrt 3 : ℂ)) / 8 := by
      ring
    rw [hpow, Complex.I_sq, hs3]
    ring
  refine ⟨hω3, ?_, ?_⟩
  · rw [lawtonSing2_def, lawtonSing1_def]
    dsimp only [ω]
    linear_combination 2 * Complex.sin (Real.pi * t) ^ 2 * Complex.I_sq
  · rw [lawtonSing2_def, lawtonSing1_def]
    dsimp only [ω]
    have hsq :
        ((-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2 =
          (1 + 2 * Complex.I * (Real.sqrt 3 : ℂ) +
            Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by
      ring
    rw [hsq, Complex.I_sq, hs3]
    linear_combination 2 * Complex.sin (Real.pi * t) ^ 2 * Complex.I_sq

/-- The second singular point `PaperLib.CharacterVariety.lawtonSing2` lies on the zero locus of
`PaperLib.CharacterVariety.lawtonRelPoly`. -/
theorem lawtonRelPoly_sing2 (t : ℝ) :
    lawtonRelPoly t (lawtonSing2 t).1 (lawtonSing2 t).2.1 (lawtonSing2 t).2.2 = 0 := by
  rcases sing2_as_cube_root t with ⟨hω, hX, hY⟩
  have hZ : (lawtonSing2 t).2.2 = (lawtonSing1 t).2.2 := rfl
  rw [hX, hY, hZ, lawton_cube_root_symm _ _ _ _ _ hω]
  exact lawtonRelPoly_sing1 t

/-- The third singular point `PaperLib.CharacterVariety.lawtonSing3` lies on the zero locus of
`PaperLib.CharacterVariety.lawtonRelPoly`. -/
theorem lawtonRelPoly_sing3 (t : ℝ) :
    lawtonRelPoly t (lawtonSing3 t).1 (lawtonSing3 t).2.1 (lawtonSing3 t).2.2 = 0 := by
  have h1 : (lawtonSing3 t).1 = (lawtonSing2 t).2.1 := rfl
  have h2 : (lawtonSing3 t).2.1 = (lawtonSing2 t).1 := rfl
  have h3 : (lawtonSing3 t).2.2 = (lawtonSing2 t).2.2 := rfl
  rw [h1, h2, h3, lawtonRelPoly_comm]
  exact lawtonRelPoly_sing2 t

/-- The discriminant `PaperLib.CharacterVariety.lawtonDisc` vanishes at
`PaperLib.CharacterVariety.lawtonSing1`. -/
theorem lawtonDisc_sing1 (t : ℝ) :
    lawtonDisc t (lawtonSing1 t).1 (lawtonSing1 t).2.1 = 0 := by
  rw [lawtonSing1_def, lawtonDisc_def]
  dsimp only
  rw [complex_sin_sq_pi, complex_cos_four_pi, complex_cos_six_pi]
  ring

/-- The discriminant `PaperLib.CharacterVariety.lawtonDisc` vanishes at
`PaperLib.CharacterVariety.lawtonSing2`. -/
theorem lawtonDisc_sing2 (t : ℝ) :
    lawtonDisc t (lawtonSing2 t).1 (lawtonSing2 t).2.1 = 0 := by
  rcases sing2_as_cube_root t with ⟨hω, hX, hY⟩
  rw [hX, hY, lawton_disc_cube_root_symm _ _ _ _ hω]
  exact lawtonDisc_sing1 t

/-- The discriminant `PaperLib.CharacterVariety.lawtonDisc` vanishes at
`PaperLib.CharacterVariety.lawtonSing3`. -/
theorem lawtonDisc_sing3 (t : ℝ) :
    lawtonDisc t (lawtonSing3 t).1 (lawtonSing3 t).2.1 = 0 := by
  have h1 : (lawtonSing3 t).1 = (lawtonSing2 t).2.1 := rfl
  have h2 : (lawtonSing3 t).2.1 = (lawtonSing2 t).1 := rfl
  rw [h1, h2, lawtonDisc_comm]
  exact lawtonDisc_sing2 t

end LawtonRelativeCharacterVariety

/-! ### Standard unitary cyclic-phase generator triple in $\mathrm{SU}(3)$ -/

section CyclicPhaseTriple

private lemma starRingEnd_exp_two_pi_I (t : ℝ) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * t)) =
      Complex.exp (-(2 * Real.pi * Complex.I * t)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma starRingEnd_exp_neg_two_pi_I (t : ℝ) :
    starRingEnd ℂ (Complex.exp (-(2 * Real.pi * Complex.I * t))) =
      Complex.exp (2 * Real.pi * Complex.I * t) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma exp_neg_mul_exp (t : ℝ) :
    Complex.exp (-(2 * Real.pi * Complex.I * t)) *
      Complex.exp (2 * Real.pi * Complex.I * t) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma exp_mul_exp_neg (t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * t) *
      Complex.exp (-(2 * Real.pi * Complex.I * t)) = 1 := by
  rw [mul_comm, exp_neg_mul_exp]

/-- Standard cyclic permutation matrix
$M_0 = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}
\in \mathrm{SL}_3(\mathbb{C})$. -/
def cyclicPhaseM0 : SpecialLinearGroup (Fin 3) ℂ :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by
    rw [Matrix.det_fin_three]
    simp⟩

/-- Definitional unfolding of `PaperLib.CharacterVariety.cyclicPhaseM0`. -/
theorem cyclicPhaseM0_def :
    cyclicPhaseM0 =
      (⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by
        rw [Matrix.det_fin_three]
        simp⟩ : SpecialLinearGroup (Fin 3) ℂ) := by
  rfl

/-- Underlying matrix of `PaperLib.CharacterVariety.cyclicPhaseM0`. -/
@[simp] theorem coe_cyclicPhaseM0 :
    (cyclicPhaseM0 : Matrix (Fin 3) (Fin 3) ℂ) = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  rfl

/-- Standard diagonal phase matrix
$M_1(t) = \mathrm{diag}(1, e^{-2\pi i t}, e^{2\pi i t}) \in \mathrm{SL}_3(\mathbb{C})$. -/
noncomputable def cyclicPhaseM1 (t : ℝ) : SpecialLinearGroup (Fin 3) ℂ :=
  ⟨Matrix.diagonal ![1, Complex.exp (-2 * Real.pi * Complex.I * t),
      Complex.exp (2 * Real.pi * Complex.I * t)], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp [exp_neg_mul_exp]⟩

/-- Definitional unfolding of `PaperLib.CharacterVariety.cyclicPhaseM1`. -/
theorem cyclicPhaseM1_def (t : ℝ) :
    cyclicPhaseM1 t =
      (⟨Matrix.diagonal ![1, Complex.exp (-2 * Real.pi * Complex.I * t),
          Complex.exp (2 * Real.pi * Complex.I * t)], by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        simp [← Complex.exp_add]⟩ : SpecialLinearGroup (Fin 3) ℂ) := by
  rfl

/-- Underlying matrix of `PaperLib.CharacterVariety.cyclicPhaseM1`. -/
@[simp] theorem coe_cyclicPhaseM1 (t : ℝ) :
    (cyclicPhaseM1 t : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal ![1, Complex.exp (-2 * Real.pi * Complex.I * t),
        Complex.exp (2 * Real.pi * Complex.I * t)] := by
  rfl

/-- Standard complementary generator
$M_\infty(t) = \begin{pmatrix} 0 & e^{2\pi i t} & 0 \\ 0 & 0 & e^{-2\pi i t} \\ 1 & 0 & 0
\end{pmatrix} \in \mathrm{SL}_3(\mathbb{C})$. -/
noncomputable def cyclicPhaseMInf (t : ℝ) : SpecialLinearGroup (Fin 3) ℂ :=
  ⟨!![0, Complex.exp (2 * Real.pi * Complex.I * t), 0;
      0, 0, Complex.exp (-2 * Real.pi * Complex.I * t);
      1, 0, 0], by
    rw [Matrix.det_fin_three]
    simp [exp_mul_exp_neg]⟩

/-- Definitional unfolding of `PaperLib.CharacterVariety.cyclicPhaseMInf`. -/
theorem cyclicPhaseMInf_def (t : ℝ) :
    cyclicPhaseMInf t =
      (⟨!![0, Complex.exp (2 * Real.pi * Complex.I * t), 0;
          0, 0, Complex.exp (-2 * Real.pi * Complex.I * t);
          1, 0, 0], by
        rw [Matrix.det_fin_three]
        simp [← Complex.exp_add]⟩ : SpecialLinearGroup (Fin 3) ℂ) := by
  rfl

/-- Underlying matrix of `PaperLib.CharacterVariety.cyclicPhaseMInf`. -/
@[simp] theorem coe_cyclicPhaseMInf (t : ℝ) :
    (cyclicPhaseMInf t : Matrix (Fin 3) (Fin 3) ℂ) =
      !![0, Complex.exp (2 * Real.pi * Complex.I * t), 0;
         0, 0, Complex.exp (-2 * Real.pi * Complex.I * t);
         1, 0, 0] := by
  rfl

/-- `PaperLib.CharacterVariety.cyclicPhaseM0` lies in $\mathrm{SU}(3)$. -/
theorem cyclicPhaseM0_mem_su :
    (cyclicPhaseM0 : Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, cyclicPhaseM0.prop⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- `PaperLib.CharacterVariety.cyclicPhaseM1` lies in $\mathrm{SU}(3)$ for every
$t \in \mathbb{R}$. -/
theorem cyclicPhaseM1_mem_su (t : ℝ) :
    (cyclicPhaseM1 t : Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, (cyclicPhaseM1 t).prop⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, starRingEnd_exp_two_pi_I,
      starRingEnd_exp_neg_two_pi_I, exp_neg_mul_exp, exp_mul_exp_neg]

/-- `PaperLib.CharacterVariety.cyclicPhaseMInf` lies in $\mathrm{SU}(3)$ for every
$t \in \mathbb{R}$. -/
theorem cyclicPhaseMInf_mem_su (t : ℝ) :
    (cyclicPhaseMInf t : Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, (cyclicPhaseMInf t).prop⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, starRingEnd_exp_two_pi_I,
      starRingEnd_exp_neg_two_pi_I, exp_neg_mul_exp, exp_mul_exp_neg]

/-- The cyclic-phase triple satisfies the monodromy relation $M_\infty(t) M_1(t) M_0 = I$. -/
theorem cyclicPhaseMInf_mul_M1_mul_M0 (t : ℝ) :
    cyclicPhaseMInf t * cyclicPhaseM1 t * cyclicPhaseM0 = 1 := by
  ext i j
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one, coe_cyclicPhaseMInf,
    coe_cyclicPhaseM1, coe_cyclicPhaseM0]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct,
      exp_neg_mul_exp, exp_mul_exp_neg]

/-- `PaperLib.CharacterVariety.cyclicPhaseM0` has order dividing $3$: $M_0^3 = I$. -/
theorem cyclicPhaseM0_cube : cyclicPhaseM0 ^ 3 = 1 := by
  rw [pow_succ, pow_two]
  ext i j
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one, coe_cyclicPhaseM0]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- `PaperLib.CharacterVariety.cyclicPhaseMInf` has order dividing $3$: $M_\infty(t)^3 = I$. -/
theorem cyclicPhaseMInf_cube (t : ℝ) : cyclicPhaseMInf t ^ 3 = 1 := by
  rw [pow_succ, pow_two]
  ext i j
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one, coe_cyclicPhaseMInf]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, exp_neg_mul_exp, exp_mul_exp_neg]

private lemma coe_cyclicPhaseM0_inv :
    ((cyclicPhaseM0⁻¹ : SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  rw [coe_inv_eq_conjTranspose_of_mem_su cyclicPhaseM0_mem_su, coe_cyclicPhaseM0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

private lemma coe_cyclicPhaseM1_inv (t : ℝ) :
    (((cyclicPhaseM1 t)⁻¹ : SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I * t),
        Complex.exp (-2 * Real.pi * Complex.I * t)] := by
  rw [coe_inv_eq_conjTranspose_of_mem_su (cyclicPhaseM1_mem_su t), coe_cyclicPhaseM1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, starRingEnd_exp_two_pi_I, starRingEnd_exp_neg_two_pi_I]

/-- The $X$-coordinate of the cyclic-phase pair $(M_0, M_1(t))$ vanishes identically. -/
theorem sl3PairX_cyclicPhase (t : ℝ) :
    sl3PairX cyclicPhaseM0 (cyclicPhaseM1 t) = 0 := by
  rw [sl3PairX_def, sl3Trace_def, SpecialLinearGroup.coe_mul, coe_cyclicPhaseM1,
    coe_cyclicPhaseM0_inv, matrix_three_trace_eq]
  simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The $Y$-coordinate of the cyclic-phase pair $(M_0, M_1(t))$ vanishes identically. -/
theorem sl3PairY_cyclicPhase (t : ℝ) :
    sl3PairY cyclicPhaseM0 (cyclicPhaseM1 t) = 0 := by
  rw [sl3PairY_def, sl3Trace_def, SpecialLinearGroup.coe_mul, coe_cyclicPhaseM1_inv,
    coe_cyclicPhaseM0, matrix_three_trace_eq]
  simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The $Z$-coordinate of the cyclic-phase pair $(M_0, M_1(t))$ equals
$2 e^{-2\pi i t} + e^{4\pi i t}$. -/
theorem sl3PairZ_cyclicPhase (t : ℝ) :
    sl3PairZ cyclicPhaseM0 (cyclicPhaseM1 t) =
      2 * Complex.exp (-2 * Real.pi * Complex.I * t) +
        Complex.exp (4 * Real.pi * Complex.I * t) := by
  rw [sl3PairZ_def, sl3Trace_def]
  simp only [SpecialLinearGroup.coe_mul, coe_cyclicPhaseM0, coe_cyclicPhaseM1,
    coe_cyclicPhaseM0_inv, coe_cyclicPhaseM1_inv]
  rw [matrix_three_trace_eq]
  have h4 : Complex.exp (2 * Real.pi * Complex.I * t) *
      Complex.exp (2 * Real.pi * Complex.I * t) =
      Complex.exp (4 * Real.pi * Complex.I * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : 2 * Complex.exp (-2 * Real.pi * Complex.I * t) =
      Complex.exp (-2 * Real.pi * Complex.I * t) +
        Complex.exp (-2 * Real.pi * Complex.I * t) := by ring
  rw [h2]
  simp [Matrix.mul_apply, Fin.sum_univ_three, h4]

/-- The $\tilde{Z}$-coordinate of the cyclic-phase pair $(M_0, M_1(t))$ equals
$2 e^{2\pi i t} + e^{-4\pi i t}$. -/
theorem sl3PairZtilde_cyclicPhase (t : ℝ) :
    sl3PairZtilde cyclicPhaseM0 (cyclicPhaseM1 t) =
      2 * Complex.exp (2 * Real.pi * Complex.I * t) +
        Complex.exp (-4 * Real.pi * Complex.I * t) := by
  rw [← star_sl3PairZ_eq_sl3PairZtilde_of_su cyclicPhaseM0_mem_su (cyclicPhaseM1_mem_su t),
    sl3PairZ_cyclicPhase]
  have h4 :
      starRingEnd ℂ (Complex.exp (4 * Real.pi * Complex.I * t)) =
        Complex.exp (-4 * Real.pi * Complex.I * t) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp only [Complex.star_def, map_add, map_mul, map_ofNat, neg_mul,
    starRingEnd_exp_neg_two_pi_I, h4]

/-- The trace coordinates $(0, 0, Z(M_0, M_1(t)))$ of the cyclic-phase pair satisfy Lawton's
relative character equation $P_t(0, 0, Z) = 0$. -/
theorem lawtonRelPoly_cyclicPhase (t : ℝ) :
    lawtonRelPoly t 0 0 (sl3PairZ cyclicPhaseM0 (cyclicPhaseM1 t)) = 0 := by
  rw [sl3PairZ_cyclicPhase, lawtonRelPoly_def]
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)
  set wi : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * t))
  have hwi : w * wi = 1 := exp_mul_exp_neg t
  have hwn : Complex.exp (-2 * Real.pi * Complex.I * t) = wi := by
    dsimp only [wi]; congr 1; ring
  have hw2 : Complex.exp (4 * Real.pi * Complex.I * t) = w ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hc2 : Complex.cos (2 * Real.pi * t) = (w + wi) / 2 := by
    rw [Complex.cos]
    apply congrArg (· / 2)
    congr 1
    · dsimp only [w]; congr 1; ring
    · dsimp only [wi]; congr 1; ring
  have hc4 : Complex.cos (4 * Real.pi * t) = (w ^ 2 + wi ^ 2) / 2 := by
    rw [Complex.cos]
    apply congrArg (· / 2)
    congr 1
    · dsimp only [w]; rw [sq, ← Complex.exp_add]; congr 1; ring
    · dsimp only [wi]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hc6 : Complex.cos (6 * Real.pi * t) = (w ^ 3 + wi ^ 3) / 2 := by
    rw [Complex.cos]
    apply congrArg (· / 2)
    congr 1
    · dsimp only [w]
      rw [pow_succ, pow_two, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    · dsimp only [wi]
      rw [pow_succ, pow_two, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [hwn, hw2, hc2, hc4, hc6]
  linear_combination -(4 + w * wi + 1) * hwi

/-- The canonical representation of the rank-$2$ free group $F_2 \to \mathrm{SL}_3(\mathbb{C})$
sending the two generators to $(M_0, M_1(t))$. -/
noncomputable def cyclicPhaseRep (t : ℝ) : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 3) ℂ :=
  FreeGroup.lift ![cyclicPhaseM0, cyclicPhaseM1 t]

/-- Definitional unfolding of `PaperLib.CharacterVariety.cyclicPhaseRep`. -/
theorem cyclicPhaseRep_def (t : ℝ) :
    cyclicPhaseRep t = FreeGroup.lift ![cyclicPhaseM0, cyclicPhaseM1 t] := by
  rfl

/-- Evaluation of `PaperLib.CharacterVariety.cyclicPhaseRep` on the first free generator. -/
@[simp] theorem cyclicPhaseRep_of_zero (t : ℝ) :
    cyclicPhaseRep t (FreeGroup.of 0) = cyclicPhaseM0 := by
  simp [cyclicPhaseRep_def]

/-- Evaluation of `PaperLib.CharacterVariety.cyclicPhaseRep` on the second free generator. -/
@[simp] theorem cyclicPhaseRep_of_one (t : ℝ) :
    cyclicPhaseRep t (FreeGroup.of 1) = cyclicPhaseM1 t := by
  simp [cyclicPhaseRep_def]

/-- `PaperLib.CharacterVariety.cyclicPhaseRep` is a unitarizable
$\mathrm{SL}_3(\mathbb{C})$-representation of the rank-$2$ free group for every
$t \in \mathbb{R}$. -/
theorem isUnitarizableRep_cyclicPhaseRep (t : ℝ) :
    IsUnitarizableRep (cyclicPhaseRep t) := by
  apply isUnitarizableRep_of_mem_su
  intro γ
  refine FreeGroup.induction_on γ ?_ ?_ ?_ ?_
  · rw [map_one, SpecialLinearGroup.coe_one]
    exact Submonoid.one_mem _
  · intro i
    fin_cases i
    · change ((cyclicPhaseRep t (FreeGroup.of 0) : SpecialLinearGroup (Fin 3) ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ
      rw [cyclicPhaseRep_of_zero]
      exact cyclicPhaseM0_mem_su
    · change ((cyclicPhaseRep t (FreeGroup.of 1) : SpecialLinearGroup (Fin 3) ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ
      rw [cyclicPhaseRep_of_one]
      exact cyclicPhaseM1_mem_su t
  · intro i hi
    rw [map_inv]
    exact inv_mem_su_of_mem_su hi
  · intro x y hx hy
    rw [map_mul, SpecialLinearGroup.coe_mul]
    exact Submonoid.mul_mem _ hx hy

end CyclicPhaseTriple

end PaperLib.CharacterVariety
