module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Quasi-Split `SU(2, 1)` Heisenberg Unipotent Subgroup and Frobenius Adjoint Factors

We construct the concrete `3 × 3` matrix models underlying the non-split quasi-split rank-one
Gindikin-Karpelevich and Langlands-Shahidi intertwining evaluations for `SU(2, 1)` over quadratic
extensions under standard Lean axioms, following K. F. Lai (1980, Section 3), W. Casselman (1980,
Section 3), and F. Shahidi (1981, Section 2):

1. Over any commutative ring `E` with ring endomorphism `σ : E →+* E`, we define the `σ`-conjugate
   transpose `sigmaConjTranspose`, the anti-diagonal Hermitian form `antiDiagHermitian`, the upper
   and opposite Heisenberg unipotent matrices `unitaryHeisenberg` and `oppositeHeisenberg`, the
   special unitary subgroup `specialUnitaryAntiDiag`, and (when `σ` is involutive) the two-step
   nilpotent Heisenberg subgroup `unitaryHeisenbergSubgroup` cut out by `u * σ u + v + σ v = 0`.
2. We prove the exact group commutator formula in `SL₃(E)` witnessing the central `2α` root space,
   sharpness when `σ = RingHom.id E`, nontriviality whenever `σ x ≠ x`, non-commutativity of
   `unitaryHeisenbergSubgroup` over `ℂ`, and the Archimedean (`one_sub_norm_eq_iwasawa_sum`) and
   ultrametric (`ultrametric_max_oppositeHeisenberg`) bottom-row Iwasawa norm identities.
3. On the dual Lie algebra `𝔤𝔩₃(ℂ)`, we construct the pinned Frobenius Lie involution
   `pinnedFrobInvolution`, prove it swaps the simple root vectors `e₀₁ ↔ e₁₂` and acts by `-1` on
   `e₀₂ = ⁅e₀₁, e₁₂⁆` by Lie bracket skew-symmetry, evaluate the `2 × 2` (`r₁`) and `1 × 1` (`r₂`)
   Frobenius-twisted adjoint characteristic determinants, prove the exact `m = 2` Shahidi Euler
   ratio identity for the `BC₁` factor `bc1Factor`, and establish sharpness of the `2α` factor
   (`not_bc1_su21_eq_r1_only`).

## Main definitions

* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.sigmaConjTranspose`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.antiDiagHermitian`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.unitaryHeisenberg`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.oppositeHeisenberg`: `σ`-conjugate transpose,
  anti-diagonal Hermitian form `J`, and upper/lower Heisenberg unipotent `3 × 3` matrices.
* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.unitaryHeisenbergSL`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.specialUnitaryAntiDiag`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.unitaryHeisenbergSubgroup`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.weylInvolutionSL`: bundled `SL₃(E)` elements,
  quasi-split unitary subgroup `SU(J, σ)`, Heisenberg subgroup `N_σ`, and Weyl element `w₀ = -J`.
* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.pinnedFrobInvolution`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.frobAdjointR1`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.frobAdjointR2`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.shahidiEulerR1`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.shahidiEulerR2`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.bc1Factor`: dual Lie Frobenius involution,
  Frobenius-twisted `r₁`/`r₂` adjoint matrices, local Shahidi Euler factors, and `BC₁` factor.

## Main results

* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.commutator_unitaryHeisenbergSL`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.commutator_unitaryHeisenbergSL_id`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.not_comm_unitaryHeisenbergSubgroup_complex`:
  exact `2α` commutator, abelian collapse at `σ = id`, and concrete non-abelian witness over `ℂ`.
* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.one_sub_norm_eq_iwasawa_sum`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.ultrametric_max_oppositeHeisenberg`:
  Archimedean and ultrametric bottom-row Iwasawa height identities along `u * σ u + v + σ v = 0`.
* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.pinnedFrobInvolution_rootVecs`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.shahidi_su21_euler_ratio_eq_bc1`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.not_bc1_su21_eq_r1_only`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.exists_heisenbergUnipotent_witness`:
  Frobenius `-1` eigenvalue on `e₀₂`, Shahidi `m = 2` factorization, and `r₂` sharpness.

## References

* S. G. Gindikin and F. I. Karpelevich, *Plancherel measure for symmetric Riemannian spaces of
  non-positive curvature*, Dokl. Akad. Nauk SSSR 145 (1962), 252-255.
* K. F. Lai, *Tamagawa number of reductive algebraic groups*, Duke Math. J. 47 (1980), 59-65.
* W. Casselman, *The unramified principal series of p-adic groups I: The spherical function*,
  Compositio Math. 40 (1980), 387-406.
* F. Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), 297-355.
-/

@[expose] public section

namespace AutomorphicForm.GindikinKarpelevich.UnitaryRankOne

/-! ### Section 1: Quasi-Split `SU(2, 1)` Heisenberg Subgroup and Opposite Iwasawa Norm -/

@[simp]
private lemma fin3_vec_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl

@[simp]
private lemma fin3_vec_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl

@[simp]
private lemma fin3_vec_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private lemma matrix3_ext {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
    · exact h02
  · fin_cases j
    · exact h10
    · exact h11
    · exact h12
  · fin_cases j
    · exact h20
    · exact h21
    · exact h22

private lemma of_fin3_mul {R : Type*} [Semiring R]
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ : R) :
    Matrix.of ![![a₀₀, a₀₁, a₀₂], ![a₁₀, a₁₁, a₁₂], ![a₂₀, a₂₁, a₂₂]] *
      Matrix.of ![![b₀₀, b₀₁, b₀₂], ![b₁₀, b₁₁, b₁₂], ![b₂₀, b₂₁, b₂₂]] =
    Matrix.of
      ![![a₀₀ * b₀₀ + a₀₁ * b₁₀ + a₀₂ * b₂₀,
          a₀₀ * b₀₁ + a₀₁ * b₁₁ + a₀₂ * b₂₁,
          a₀₀ * b₀₂ + a₀₁ * b₁₂ + a₀₂ * b₂₂],
        ![a₁₀ * b₀₀ + a₁₁ * b₁₀ + a₁₂ * b₂₀,
          a₁₀ * b₀₁ + a₁₁ * b₁₁ + a₁₂ * b₂₁,
          a₁₀ * b₀₂ + a₁₁ * b₁₂ + a₁₂ * b₂₂],
        ![a₂₀ * b₀₀ + a₂₁ * b₁₀ + a₂₂ * b₂₀,
          a₂₀ * b₀₁ + a₂₁ * b₁₁ + a₂₂ * b₂₁,
          a₂₀ * b₀₂ + a₂₁ * b₁₂ + a₂₂ * b₂₂]] := by
  have hmul : ∀ (i j : Fin 3) (M N : Fin 3 → Fin 3 → R),
      (Matrix.of M * Matrix.of N) i j = M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j :=
    fun i j M N ↦ Fin.sum_univ_three fun k ↦ M i k * N k j
  exact matrix3_ext (hmul 0 0 _ _) (hmul 0 1 _ _) (hmul 0 2 _ _)
    (hmul 1 0 _ _) (hmul 1 1 _ _) (hmul 1 2 _ _)
    (hmul 2 0 _ _) (hmul 2 1 _ _) (hmul 2 2 _ _)

private lemma one_eq_of_fin3 {R : Type*} [Semiring R] :
    (1 : Matrix (Fin 3) (Fin 3) R) = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] :=
  matrix3_ext rfl (Matrix.one_apply_ne (by decide)) (Matrix.one_apply_ne (by decide))
    (Matrix.one_apply_ne (by decide)) rfl (Matrix.one_apply_ne (by decide))
    (Matrix.one_apply_ne (by decide)) (Matrix.one_apply_ne (by decide)) rfl

section HeisenbergGroup

open scoped commutatorElement

variable {E : Type*} [CommRing E]

/-- The `σ`-conjugate transpose `M^†` of an `m × n` matrix over `E`, with `(i, j)`-entry
`σ (M j i)`. -/
def sigmaConjTranspose {m n : Type*} (σ : E →+* E) (M : Matrix m n E) : Matrix n m E :=
  M.transpose.map σ

/-- Entrywise formula for `sigmaConjTranspose`. -/
@[simp]
theorem sigmaConjTranspose_apply {m n : Type*} (σ : E →+* E) (M : Matrix m n E) (i : n) (j : m) :
    sigmaConjTranspose σ M i j = σ (M j i) := rfl

/-- `sigmaConjTranspose` preserves the identity matrix. -/
@[simp]
theorem sigmaConjTranspose_one {n : Type*} [DecidableEq n] (σ : E →+* E) :
    sigmaConjTranspose σ (1 : Matrix n n E) = 1 := by
  ext i j
  by_cases h : j = i
  · subst h
    simp [sigmaConjTranspose]
  · rw [sigmaConjTranspose_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), map_zero]

/-- `sigmaConjTranspose` reverses matrix multiplication over a commutative ring `E`. -/
theorem sigmaConjTranspose_mul {l m n : Type*} [Fintype m] (σ : E →+* E)
    (A : Matrix l m E) (B : Matrix m n E) :
    sigmaConjTranspose σ (A * B) = sigmaConjTranspose σ B * sigmaConjTranspose σ A := by
  ext i k
  simp only [sigmaConjTranspose_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The `3 × 3` anti-diagonal Hermitian form matrix defining `SU(2, 1)`. -/
def antiDiagHermitian (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]

/-- `antiDiagHermitian E` is an involution (`J * J = 1`). -/
@[simp]
theorem antiDiagHermitian_mul_self :
    antiDiagHermitian E * antiDiagHermitian E = (1 : Matrix (Fin 3) (Fin 3) E) := by
  rw [antiDiagHermitian, of_fin3_mul, one_eq_of_fin3]
  simp

/-- `antiDiagHermitian E` is fixed by `sigmaConjTranspose σ`. -/
@[simp]
theorem sigmaConjTranspose_antiDiagHermitian (σ : E →+* E) :
    sigmaConjTranspose σ (antiDiagHermitian E) = antiDiagHermitian E :=
  matrix3_ext (by simp [antiDiagHermitian]) (by simp [antiDiagHermitian])
    (by simp [antiDiagHermitian]) (by simp [antiDiagHermitian]) (by simp [antiDiagHermitian])
    (by simp [antiDiagHermitian]) (by simp [antiDiagHermitian]) (by simp [antiDiagHermitian])
    (by simp [antiDiagHermitian])

/-- `antiDiagHermitian E` has determinant `-1`. -/
@[simp]
theorem det_antiDiagHermitian : (antiDiagHermitian E).det = -1 := by
  rw [Matrix.det_fin_three]
  simp [antiDiagHermitian]

/-- Concrete upper-unitriangular Heisenberg matrix with rows `[1, -σ u, v]`, `[0, 1, u]`,
`[0, 0, 1]`. -/
def unitaryHeisenberg (σ : E →+* E) (u v : E) : Matrix (Fin 3) (Fin 3) E :=
  Matrix.of ![![1, -σ u, v], ![0, 1, u], ![0, 0, 1]]

/-- Concrete opposite lower-unitriangular Heisenberg matrix with rows `[1, 0, 0]`, `[u, 1, 0]`,
`[v, -σ u, 1]`. -/
def oppositeHeisenberg (σ : E →+* E) (u v : E) : Matrix (Fin 3) (Fin 3) E :=
  Matrix.of ![![1, 0, 0], ![u, 1, 0], ![v, -σ u, 1]]

/-- At `(0, 0)`, `unitaryHeisenberg σ 0 0 = 1`. -/
@[simp]
theorem unitaryHeisenberg_zero_zero (σ : E →+* E) :
    unitaryHeisenberg σ (0 : E) (0 : E) = 1 := by
  rw [unitaryHeisenberg, one_eq_of_fin3]
  simp

/-- At `(0, 0)`, `oppositeHeisenberg σ 0 0 = 1`. -/
@[simp]
theorem oppositeHeisenberg_zero_zero (σ : E →+* E) :
    oppositeHeisenberg σ (0 : E) (0 : E) = 1 := by
  rw [oppositeHeisenberg, one_eq_of_fin3]
  simp

/-- Two-step Heisenberg multiplication law:
`n_σ(u₁, v₁) * n_σ(u₂, v₂) = n_σ(u₁ + u₂, v₁ + v₂ - σ(u₁) * u₂)`. -/
theorem unitaryHeisenberg_mul (σ : E →+* E) (u₁ v₁ u₂ v₂ : E) :
    unitaryHeisenberg σ u₁ v₁ * unitaryHeisenberg σ u₂ v₂ =
      unitaryHeisenberg σ (u₁ + u₂) (v₁ + v₂ - σ u₁ * u₂) := by
  rw [unitaryHeisenberg, unitaryHeisenberg, unitaryHeisenberg, of_fin3_mul]
  simp only [map_add, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  refine matrix3_ext rfl ?_ ?_ rfl rfl ?_ rfl rfl rfl
  · simp only [Matrix.of_apply, fin3_vec_zero, fin3_vec_one]
    ring
  · simp only [Matrix.of_apply, fin3_vec_zero, fin3_vec_two]
    ring
  · simp only [Matrix.of_apply, fin3_vec_one, fin3_vec_two]
    ring

/-- Every Heisenberg unipotent matrix has determinant `1`. -/
@[simp]
theorem det_unitaryHeisenberg (σ : E →+* E) (u v : E) :
    (unitaryHeisenberg σ u v).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [unitaryHeisenberg]

/-- `unitaryHeisenberg σ u v` bundled as an element of `SL₃(E)`. -/
def unitaryHeisenbergSL (σ : E →+* E) (u v : E) : Matrix.SpecialLinearGroup (Fin 3) E :=
  ⟨unitaryHeisenberg σ u v, det_unitaryHeisenberg σ u v⟩

/-- Coercion of `unitaryHeisenbergSL σ u v` to `Matrix (Fin 3) (Fin 3) E`. -/
@[simp]
theorem coe_unitaryHeisenbergSL (σ : E →+* E) (u v : E) :
    (unitaryHeisenbergSL σ u v : Matrix (Fin 3) (Fin 3) E) = unitaryHeisenberg σ u v := rfl

/-- Identity law for `unitaryHeisenbergSL`: `unitaryHeisenbergSL σ 0 0 = 1`. -/
@[simp]
theorem unitaryHeisenbergSL_zero_zero (σ : E →+* E) :
    unitaryHeisenbergSL σ (0 : E) (0 : E) = 1 := by
  ext i j
  rw [coe_unitaryHeisenbergSL, unitaryHeisenberg_zero_zero]
  rfl

/-- Group multiplication law in `SL₃(E)` for `unitaryHeisenbergSL`. -/
theorem unitaryHeisenbergSL_mul (σ : E →+* E) (u₁ v₁ u₂ v₂ : E) :
    unitaryHeisenbergSL σ u₁ v₁ * unitaryHeisenbergSL σ u₂ v₂ =
      unitaryHeisenbergSL σ (u₁ + u₂) (v₁ + v₂ - σ u₁ * u₂) :=
  Subtype.ext (unitaryHeisenberg_mul σ u₁ v₁ u₂ v₂)

/-- Group inverse formula in `SL₃(E)` for `unitaryHeisenbergSL`:
`n_σ(u, v)⁻¹ = n_σ(-u, -v - σ(u) * u)`. -/
theorem unitaryHeisenbergSL_inv (σ : E →+* E) (u v : E) :
    (unitaryHeisenbergSL σ u v)⁻¹ = unitaryHeisenbergSL σ (-u) (-v - σ u * u) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [unitaryHeisenbergSL_mul, add_neg_cancel,
    show v + (-v - σ u * u) - σ u * (-u) = 0 by ring, unitaryHeisenbergSL_zero_zero]

/-- Exact commutator formula in `SL₃(E)` witnessing the `2α` root space:
`⁅n_σ(u₁, v₁), n_σ(u₂, v₂)⁆ = n_σ(0, u₁ * σ(u₂) - u₂ * σ(u₁))`. -/
theorem commutator_unitaryHeisenbergSL (σ : E →+* E) (u₁ v₁ u₂ v₂ : E) :
    ⁅unitaryHeisenbergSL σ u₁ v₁, unitaryHeisenbergSL σ u₂ v₂⁆ =
      unitaryHeisenbergSL σ 0 (u₁ * σ u₂ - u₂ * σ u₁) := by
  rw [commutatorElement_def, unitaryHeisenbergSL_mul, unitaryHeisenbergSL_inv,
    unitaryHeisenbergSL_inv, unitaryHeisenbergSL_mul,
    show u₁ + u₂ + -u₁ = u₂ by ring, unitaryHeisenbergSL_mul]
  congr 1
  · ring
  · rw [map_add]
    ring

/-- Sharpness of nontriviality of `σ`: when `σ = RingHom.id E`, the Heisenberg commutator
collapses identically to `1`, so the `2α` root commutator vanishes without quadratic conjugation. -/
theorem commutator_unitaryHeisenbergSL_id (u₁ v₁ u₂ v₂ : E) :
    ⁅unitaryHeisenbergSL (RingHom.id E) u₁ v₁, unitaryHeisenbergSL (RingHom.id E) u₂ v₂⁆ = 1 := by
  rw [commutator_unitaryHeisenbergSL, RingHom.id_apply, RingHom.id_apply,
    show u₁ * u₂ - u₂ * u₁ = 0 by ring, unitaryHeisenbergSL_zero_zero]

/-- Whenever `σ x ≠ x`, the Heisenberg commutator `⁅n_σ(1, 0), n_σ(x, 0)⁆` is nontrivial. -/
theorem commutator_unitaryHeisenbergSL_ne_one_of_ne (σ : E →+* E) {x : E} (hx : σ x ≠ x) :
    ⁅unitaryHeisenbergSL σ 1 0, unitaryHeisenbergSL σ x 0⁆ ≠ 1 := by
  rw [commutator_unitaryHeisenbergSL]
  intro heq
  have h02 : (unitaryHeisenbergSL σ 0 (1 * σ x - x * σ 1) : Matrix (Fin 3) (Fin 3) E) 0 2 =
      (1 : Matrix (Fin 3) (Fin 3) E) 0 2 :=
    congr_fun (congr_fun (congr_arg Subtype.val heq) 0) 2
  simp only [coe_unitaryHeisenbergSL, unitaryHeisenberg, map_one, one_mul, mul_one,
    Matrix.of_apply, fin3_vec_zero, fin3_vec_two] at h02
  have h1 : (1 : Matrix (Fin 3) (Fin 3) E) 0 2 = 0 := Matrix.one_apply_ne (by decide)
  rw [h1] at h02
  exact hx (sub_eq_zero.mp h02)

/-- Hermitian form preservation criterion: when `σ` is involutive,
`n_σ(u, v)^† * J * n_σ(u, v) = J` if and only if `u * σ u + v + σ v = 0`. -/
theorem sigmaConjTranspose_unitaryHeisenberg_mul_antiDiag {σ : E →+* E}
    (hσ : Function.Involutive σ) (u v : E) :
    sigmaConjTranspose σ (unitaryHeisenberg σ u v) * antiDiagHermitian E *
        unitaryHeisenberg σ u v = antiDiagHermitian E ↔
      u * σ u + v + σ v = 0 := by
  have hdag : sigmaConjTranspose σ (unitaryHeisenberg σ u v) =
      Matrix.of ![![1, 0, 0], ![-u, 1, 0], ![σ v, σ u, 1]] :=
    matrix3_ext (by simp [unitaryHeisenberg]) (by simp [unitaryHeisenberg])
      (by simp [unitaryHeisenberg]) (by simp [unitaryHeisenberg, hσ u])
      (by simp [unitaryHeisenberg]) (by simp [unitaryHeisenberg])
      (by simp [unitaryHeisenberg]) (by simp [unitaryHeisenberg]) (by simp [unitaryHeisenberg])
  have hprod : sigmaConjTranspose σ (unitaryHeisenberg σ u v) * antiDiagHermitian E *
      unitaryHeisenberg σ u v =
      Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, u * σ u + v + σ v]] := by
    rw [hdag, antiDiagHermitian, unitaryHeisenberg, of_fin3_mul, of_fin3_mul]
    simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    refine matrix3_ext rfl rfl rfl rfl rfl ?_ rfl ?_ ?_
    · simp only [Matrix.of_apply, fin3_vec_one, fin3_vec_two]
      ring
    · simp only [Matrix.of_apply, fin3_vec_two, fin3_vec_one]
      ring
    · simp only [Matrix.of_apply, fin3_vec_two]
      ring
  rw [hprod]
  refine ⟨fun hmat ↦ ?_, fun hrel ↦ by rw [hrel, antiDiagHermitian]⟩
  simpa [antiDiagHermitian] using congr_fun (congr_fun hmat 2) 2

/-- The quasi-split special unitary subgroup `SU(J, σ) ≤ SL₃(E)` preserving `antiDiagHermitian E`.
-/
def specialUnitaryAntiDiag (σ : E →+* E) : Subgroup (Matrix.SpecialLinearGroup (Fin 3) E) where
  carrier := {g | sigmaConjTranspose σ (g : Matrix (Fin 3) (Fin 3) E) *
    antiDiagHermitian E * (g : Matrix (Fin 3) (Fin 3) E) = antiDiagHermitian E}
  one_mem' := by
    change sigmaConjTranspose σ 1 * antiDiagHermitian E * 1 = antiDiagHermitian E
    rw [sigmaConjTranspose_one, one_mul, mul_one]
  mul_mem' := by
    intro a b ha hb
    let A : Matrix (Fin 3) (Fin 3) E := a
    let B : Matrix (Fin 3) (Fin 3) E := b
    have ha' : sigmaConjTranspose σ A * antiDiagHermitian E * A = antiDiagHermitian E := ha
    have hb' : sigmaConjTranspose σ B * antiDiagHermitian E * B = antiDiagHermitian E := hb
    change sigmaConjTranspose σ (A * B) * antiDiagHermitian E * (A * B) = antiDiagHermitian E
    rw [sigmaConjTranspose_mul]
    calc
      sigmaConjTranspose σ B * sigmaConjTranspose σ A * antiDiagHermitian E * (A * B) =
          sigmaConjTranspose σ B * (sigmaConjTranspose σ A * antiDiagHermitian E * A) * B := by
        simp only [Matrix.mul_assoc]
      _ = sigmaConjTranspose σ B * antiDiagHermitian E * B := by rw [ha']
      _ = antiDiagHermitian E := hb'
  inv_mem' := by
    intro g hg
    let A : Matrix (Fin 3) (Fin 3) E := g
    let B : Matrix (Fin 3) (Fin 3) E := (g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) E)
    have hg' : sigmaConjTranspose σ A * antiDiagHermitian E * A = antiDiagHermitian E := hg
    have hAB : A * B = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hdag : sigmaConjTranspose σ B * sigmaConjTranspose σ A = 1 := by
      rw [← sigmaConjTranspose_mul, hAB, sigmaConjTranspose_one]
    change sigmaConjTranspose σ B * antiDiagHermitian E * B = antiDiagHermitian E
    calc
      sigmaConjTranspose σ B * antiDiagHermitian E * B =
          sigmaConjTranspose σ B * (sigmaConjTranspose σ A * antiDiagHermitian E * A) * B := by
        rw [hg']
      _ = (sigmaConjTranspose σ B * sigmaConjTranspose σ A) * antiDiagHermitian E * (A * B) := by
        simp only [Matrix.mul_assoc]
      _ = antiDiagHermitian E := by rw [hdag, hAB, one_mul, mul_one]

/-- Membership criterion for `specialUnitaryAntiDiag σ`. -/
@[simp]
theorem mem_specialUnitaryAntiDiag_iff {σ : E →+* E}
    {g : Matrix.SpecialLinearGroup (Fin 3) E} :
    g ∈ specialUnitaryAntiDiag σ ↔
      sigmaConjTranspose σ (g : Matrix (Fin 3) (Fin 3) E) *
        antiDiagHermitian E * (g : Matrix (Fin 3) (Fin 3) E) = antiDiagHermitian E :=
  Iff.rfl

/-- The Heisenberg unipotent subgroup `N_σ ≤ SL₃(E)` cut out by `u * σ u + v + σ v = 0`. -/
def unitaryHeisenbergSubgroup (σ : E →+* E) (hσ : Function.Involutive σ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) E) where
  carrier := {g | ∃ u v : E, u * σ u + v + σ v = 0 ∧ g = unitaryHeisenbergSL σ u v}
  one_mem' := ⟨0, 0, by simp, (unitaryHeisenbergSL_zero_zero σ).symm⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, v₁, h₁, rfl⟩ ⟨u₂, v₂, h₂, rfl⟩
    refine ⟨u₁ + u₂, v₁ + v₂ - σ u₁ * u₂, ?_, unitaryHeisenbergSL_mul σ u₁ v₁ u₂ v₂⟩
    simp only [map_add, map_sub, map_mul, hσ u₁]
    linear_combination h₁ + h₂
  inv_mem' := by
    rintro _ ⟨u, v, h, rfl⟩
    refine ⟨-u, -v - σ u * u, ?_, unitaryHeisenbergSL_inv σ u v⟩
    simp only [map_neg, map_sub, map_mul, hσ u]
    linear_combination -h

/-- Every element of `unitaryHeisenbergSubgroup σ hσ` belongs to `specialUnitaryAntiDiag σ`. -/
theorem unitaryHeisenbergSubgroup_le_specialUnitaryAntiDiag (σ : E →+* E)
    (hσ : Function.Involutive σ) :
    unitaryHeisenbergSubgroup σ hσ ≤ specialUnitaryAntiDiag σ := by
  rintro _ ⟨u, v, hrel, rfl⟩
  rw [mem_specialUnitaryAntiDiag_iff, coe_unitaryHeisenbergSL]
  exact (sigmaConjTranspose_unitaryHeisenberg_mul_antiDiag hσ u v).mpr hrel

/-- The longest Weyl element `w₀ = -J` in `SL₃(R)`. -/
def weylInvolutionSL (R : Type*) [CommRing R] : Matrix.SpecialLinearGroup (Fin 3) R :=
  ⟨-antiDiagHermitian R, by
    rw [Matrix.det_neg, Fintype.card_fin, det_antiDiagHermitian]
    norm_num⟩

/-- `weylInvolutionSL E` belongs to `specialUnitaryAntiDiag σ`. -/
theorem weylInvolutionSL_mem_specialUnitaryAntiDiag (σ : E →+* E) :
    weylInvolutionSL E ∈ specialUnitaryAntiDiag σ := by
  rw [mem_specialUnitaryAntiDiag_iff]
  change sigmaConjTranspose σ (-antiDiagHermitian E) * antiDiagHermitian E *
    (-antiDiagHermitian E) = antiDiagHermitian E
  have hneg : sigmaConjTranspose σ (-antiDiagHermitian E) = -antiDiagHermitian E := by
    ext i j
    rw [sigmaConjTranspose_apply, Matrix.neg_apply, map_neg, ← sigmaConjTranspose_apply,
      sigmaConjTranspose_antiDiagHermitian, Matrix.neg_apply]
  rw [hneg]
  simp only [neg_mul, mul_neg, neg_neg, antiDiagHermitian_mul_self, one_mul]

/-- Conjugating `unitaryHeisenberg σ u v` by `-J` produces `oppositeHeisenberg σ u v`. -/
theorem weylInvolution_conj_unitaryHeisenberg (σ : E →+* E) (u v : E) :
    (-antiDiagHermitian E) * unitaryHeisenberg σ u v * (-antiDiagHermitian E) =
      oppositeHeisenberg σ u v := by
  simp only [neg_mul, mul_neg, neg_neg]
  rw [antiDiagHermitian, unitaryHeisenberg, oppositeHeisenberg, of_fin3_mul, of_fin3_mul]
  simp

/-- Over `ℂ` with complex conjugation, `unitaryHeisenbergSubgroup` is genuinely non-abelian:
two explicit elements of `N_conj` fail to commute. -/
theorem not_comm_unitaryHeisenbergSubgroup_complex :
    ∃ g₁ g₂ : unitaryHeisenbergSubgroup (starRingEnd ℂ) star_involutive,
      g₁ * g₂ ≠ g₂ * g₁ := by
  let g₁_sl := unitaryHeisenbergSL (starRingEnd ℂ) 1 (-((2 : ℂ)⁻¹))
  let g₂_sl := unitaryHeisenbergSL (starRingEnd ℂ) Complex.I (-((2 : ℂ)⁻¹))
  have hrel₁ : (1 : ℂ) * (starRingEnd ℂ) 1 + -((2 : ℂ)⁻¹) + (starRingEnd ℂ) (-((2 : ℂ)⁻¹)) = 0 := by
    simp only [map_one, map_neg, map_inv₀, map_ofNat]
    norm_num
  have hrel₂ : Complex.I * (starRingEnd ℂ) Complex.I + -((2 : ℂ)⁻¹) +
      (starRingEnd ℂ) (-((2 : ℂ)⁻¹)) = 0 := by
    simp only [Complex.conj_I, map_neg, map_inv₀, map_ofNat, mul_neg, Complex.I_mul_I]
    norm_num
  refine ⟨⟨g₁_sl, 1, -((2 : ℂ)⁻¹), hrel₁, rfl⟩,
    ⟨g₂_sl, Complex.I, -((2 : ℂ)⁻¹), hrel₂, rfl⟩, fun hcomm ↦ ?_⟩
  have hmat : ((g₁_sl * g₂_sl : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)
      0 2 =
      ((g₂_sl * g₁_sl : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) 0 2 :=
    congr_fun (congr_fun (congr_arg (fun x ↦ (x.1 : Matrix (Fin 3) (Fin 3) ℂ)) hcomm) 0) 2
  rw [unitaryHeisenbergSL_mul, unitaryHeisenbergSL_mul] at hmat
  simp only [coe_unitaryHeisenbergSL, unitaryHeisenberg, map_one, Complex.conj_I,
    one_mul, mul_one, Matrix.of_apply, fin3_vec_zero, fin3_vec_two] at hmat
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero (by linear_combination -hmat)

/-- Archimedean bottom-row norm polynomial identity on `N_σ`: when `u * σ u + v + σ v = 0`,
`(1 - v) * (1 - σ v) = 1 + u * σ u + v * σ v`. -/
theorem one_sub_norm_eq_iwasawa_sum (σ : E →+* E) {u v : E} (hrel : u * σ u + v + σ v = 0) :
    (1 - v) * (1 - σ v) = 1 + u * σ u + v * σ v := by
  linear_combination -hrel

/-- Ultrametric bottom-row Iwasawa height reduction on `N_σ`: for any `σ`-invariant ultrametric
multiplicative seminorm `ν : E → ℝ`, the relation `u * σ u + v + σ v = 0` collapses
`max 1 (max (ν u) (ν v))` to `max 1 (ν v)`. -/
theorem ultrametric_max_oppositeHeisenberg (σ : E →+* E) (ν : E → ℝ)
    (hnonneg : ∀ x, 0 ≤ ν x) (hneg : ∀ x, ν (-x) = ν x)
    (hinv : ∀ x, ν (σ x) = ν x) (hultra : ∀ x y, ν (x + y) ≤ max (ν x) (ν y))
    (hmul : ∀ x y, ν (x * y) = ν x * ν y) {u v : E} (hrel : u * σ u + v + σ v = 0) :
    max 1 (max (ν u) (ν v)) = max 1 (ν v) := by
  have hprod_eq : u * σ u = -(v + σ v) := by linear_combination hrel
  have hsq : ν u * ν u ≤ ν v := by
    calc
      ν u * ν u = ν u * ν (σ u) := by rw [hinv u]
      _ = ν (u * σ u) := (hmul u (σ u)).symm
      _ = ν (v + σ v) := by rw [hprod_eq, hneg]
      _ ≤ ν v := (hultra v (σ v)).trans_eq (by rw [hinv v, max_self])
  by_cases hv : ν v ≤ 1
  · have hu : ν u ≤ 1 := by
      by_contra! hu_gt
      linarith [hsq, one_lt_mul_of_lt_of_le hu_gt hu_gt.le]
    rw [max_eq_left hv, max_eq_left (max_le hu hv)]
  · push Not at hv
    have hu_le_v : ν u ≤ ν v := by
      by_contra! huv
      linarith [hsq, mul_lt_mul_of_pos_right (hv.trans huv) ((hnonneg v).trans_lt huv)]
    rw [max_eq_right hu_le_v]

end HeisenbergGroup

/-! ### Section 2: Dual `𝔤𝔩₃(ℂ)` Frobenius Lie Involution and Shahidi `BC₁` Identity -/

section ShahidiSU21

/-- Simple root vector `e₀₁ ∈ 𝔤𝔩₃(ℂ)`. -/
def rootVecAlpha1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]

/-- Simple root vector `e₁₂ ∈ 𝔤𝔩₃(ℂ)`. -/
def rootVecAlpha2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]

/-- Highest root vector `e₀₂ = ⁅e₀₁, e₁₂⁆ ∈ 𝔤𝔩₃(ℂ)`. -/
def rootVecTwoAlpha : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]

/-- Pinning matrix `J_pin` with rows `[0, 0, 1]`, `[0, -1, 0]`, `[1, 0, 0]` inducing the pinned
outer automorphism of `𝔤𝔩₃(ℂ)`. -/
def frobPinningMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]]

/-- `frobPinningMatrix` is an involution (`J_pin * J_pin = 1`). -/
@[simp]
theorem frobPinningMatrix_mul_self :
    frobPinningMatrix * frobPinningMatrix = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [frobPinningMatrix, of_fin3_mul, one_eq_of_fin3]
  norm_num

/-- Pinned Frobenius Lie involution `θ_Frob(X) = -J_pin * X^T * J_pin` on `𝔤𝔩₃(ℂ)`. -/
def pinnedFrobInvolution (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  -(frobPinningMatrix * X.transpose * frobPinningMatrix)

/-- Matrix Lie bracket `⁅e₀₁, e₁₂⁆ = e₀₂` in `𝔤𝔩₃(ℂ)`. -/
@[simp]
theorem lie_rootVecAlpha1_rootVecAlpha2 :
    ⁅rootVecAlpha1, rootVecAlpha2⁆ = rootVecTwoAlpha := by
  rw [Ring.lie_def, rootVecAlpha1, rootVecAlpha2, rootVecTwoAlpha, of_fin3_mul, of_fin3_mul]
  exact matrix3_ext (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `pinnedFrobInvolution` is a Lie algebra endomorphism of `𝔤𝔩₃(ℂ)`. -/
theorem pinnedFrobInvolution_lie (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
    pinnedFrobInvolution ⁅X, Y⁆ = ⁅pinnedFrobInvolution X, pinnedFrobInvolution Y⁆ := by
  simp only [pinnedFrobInvolution, Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul]
  have hcancel : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ,
      frobPinningMatrix * A * frobPinningMatrix * (frobPinningMatrix * B * frobPinningMatrix) =
        frobPinningMatrix * (A * B) * frobPinningMatrix :=
    fun A B ↦ by
      calc
        frobPinningMatrix * A * frobPinningMatrix *
            (frobPinningMatrix * B * frobPinningMatrix) =
            frobPinningMatrix * A * (frobPinningMatrix * frobPinningMatrix) *
              B * frobPinningMatrix := by
          simp only [Matrix.mul_assoc]
        _ = frobPinningMatrix * A * B * frobPinningMatrix := by
          rw [frobPinningMatrix_mul_self, mul_one]
        _ = frobPinningMatrix * (A * B) * frobPinningMatrix := by
          simp only [Matrix.mul_assoc]
  rw [neg_mul_neg, neg_mul_neg, hcancel X.transpose Y.transpose, hcancel Y.transpose X.transpose,
    mul_sub, sub_mul, neg_sub]

/-- `pinnedFrobInvolution` swaps `e₀₁ ↔ e₁₂` and acts by `-1` on `e₀₂ = ⁅e₀₁, e₁₂⁆`. -/
theorem pinnedFrobInvolution_rootVecs :
    pinnedFrobInvolution rootVecAlpha1 = rootVecAlpha2 ∧
      pinnedFrobInvolution rootVecAlpha2 = rootVecAlpha1 ∧
      pinnedFrobInvolution rootVecTwoAlpha = -rootVecTwoAlpha := by
  have ht1 : rootVecAlpha1.transpose = Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]] :=
    matrix3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have ht2 : rootVecAlpha2.transpose = Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]] :=
    matrix3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 : pinnedFrobInvolution rootVecAlpha1 = rootVecAlpha2 := by
    rw [pinnedFrobInvolution, ht1, frobPinningMatrix, rootVecAlpha2, of_fin3_mul, of_fin3_mul]
    exact matrix3_ext (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : pinnedFrobInvolution rootVecAlpha2 = rootVecAlpha1 := by
    rw [pinnedFrobInvolution, ht2, frobPinningMatrix, rootVecAlpha1, of_fin3_mul, of_fin3_mul]
    exact matrix3_ext (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hskew : ⁅rootVecAlpha2, rootVecAlpha1⁆ = -⁅rootVecAlpha1, rootVecAlpha2⁆ := by
    simp only [Ring.lie_def, neg_sub]
  refine ⟨h1, h2, ?_⟩
  rw [← lie_rootVecAlpha1_rootVecAlpha2, pinnedFrobInvolution_lie, h1, h2,
    hskew, lie_rootVecAlpha1_rootVecAlpha2]

/-- `2 × 2` Frobenius-twisted adjoint matrix `r₁(γ)` with rows `[0, γ]`, `[γ, 0]`. -/
def frobAdjointR1 (γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, γ], ![γ, 0]]

/-- `1 × 1` Frobenius-twisted adjoint matrix `r₂(γ)` with entry `-γ^2`. -/
def frobAdjointR2 (γ : ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of ![![-γ ^ 2]]

/-- Characteristic polynomial determinant of `r₁(γ)`: `det(I₂ - X • r₁(γ)) = 1 - γ^2 * X^2`. -/
@[simp]
theorem det_one_sub_smul_frobAdjointR1 (γ X : ℂ) :
    (1 - X • frobAdjointR1 γ).det = 1 - γ ^ 2 * X ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [frobAdjointR1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

/-- Entrywise evaluation of `frobAdjointR2 γ` at `(0, 0)`. -/
@[simp]
theorem frobAdjointR2_apply_zero (γ : ℂ) : frobAdjointR2 γ 0 0 = -γ ^ 2 := rfl

/-- Characteristic polynomial determinant of `r₂(γ)`: `det(I₁ - Y • r₂(γ)) = 1 + γ^2 * Y`. -/
theorem det_one_sub_smul_frobAdjointR2 (γ Y : ℂ) :
    (1 - Y • frobAdjointR2 γ).det = 1 + γ ^ 2 * Y := by
  rw [Matrix.det_fin_one]
  simp only [frobAdjointR2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.of_apply, Matrix.cons_val_zero]
  ring

/-- Local Shahidi Euler factor `L(s, γ, r₁, q₀) = det(I₂ - q₀^(-s) • r₁(γ))⁻¹`. -/
noncomputable def shahidiEulerR1 (q₀ γ s : ℂ) : ℂ :=
  ((1 - (q₀ ^ (-s)) • frobAdjointR1 γ).det)⁻¹

/-- Definitional unfolding theorem for `shahidiEulerR1`. -/
theorem shahidiEulerR1_def (q₀ γ s : ℂ) :
    shahidiEulerR1 q₀ γ s = (1 - γ ^ 2 * (q₀ ^ (-s)) ^ 2)⁻¹ := by
  rw [shahidiEulerR1, det_one_sub_smul_frobAdjointR1]

/-- Local Shahidi Euler factor `L(s, γ, r₂, q₀) = det(I₁ - q₀^(-s) • r₂(γ))⁻¹`. -/
noncomputable def shahidiEulerR2 (q₀ γ s : ℂ) : ℂ :=
  ((1 - (q₀ ^ (-s)) • frobAdjointR2 γ).det)⁻¹

/-- Definitional unfolding theorem for `shahidiEulerR2`. -/
theorem shahidiEulerR2_def (q₀ γ s : ℂ) :
    shahidiEulerR2 q₀ γ s = (1 + γ ^ 2 * q₀ ^ (-s))⁻¹ := by
  rw [shahidiEulerR2, det_one_sub_smul_frobAdjointR2]

/-- Rational Gindikin-Karpelevich-Lai `BC₁` factor
`c_{BC₁}(q, d₁, m₂, z) = (1 - q ^ (-d₁) * z) * (1 + q ^ (-(d₁ + m₂)) * z) / (1 - z ^ 2)`. -/
noncomputable def bc1Factor (q : ℂ) (d₁ m₂ : ℕ) (z : ℂ) : ℂ :=
  (1 - q ^ (-(d₁ : ℤ)) * z) * (1 + q ^ (-((d₁ + m₂ : ℕ) : ℤ)) * z) / (1 - z ^ 2)

/-- Definitional equation for `bc1Factor`. -/
theorem bc1Factor_def (q : ℂ) (d₁ m₂ : ℕ) (z : ℂ) :
    bc1Factor q d₁ m₂ z =
      (1 - q ^ (-(d₁ : ℤ)) * z) * (1 + q ^ (-((d₁ + m₂ : ℕ) : ℤ)) * z) / (1 - z ^ 2) :=
  rfl

/-- At `z = 0`, `bc1Factor q d₁ m₂ 0 = 1`. -/
@[simp]
theorem bc1Factor_zero (q : ℂ) (d₁ m₂ : ℕ) : bc1Factor q d₁ m₂ 0 = 1 := by
  simp [bc1Factor]

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by simp [← h] at hw)

private lemma one_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 :=
  fun h ↦ hw.ne (by simp [eq_neg_of_add_eq_zero_right h])

private lemma norm_inv_pow_mul_lt_one {q : ℝ} (hq : 1 < q) (n : ℕ) {Z : ℂ} (hZ : ‖Z‖ < 1) :
    ‖((q : ℂ)⁻¹) ^ n * Z‖ < 1 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_of_nonneg hq_pos.le, inv_pow]
  exact (mul_le_of_le_one_left (norm_nonneg Z)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hq.le))).trans_lt hZ

/-- **Algebraic Shahidi `m = 2` Euler-factor factorization for `SU(2, 1)`:** for `0 < q`, setting
`Z = γ^2 * q^(-2s)` and `z = -Z`, the product `(L(s, r₁)/L(s+1, r₁)) * (L(2s, r₂)/L(2s+1, r₂))`
equals `bc1Factor q 1 1 z`. -/
theorem shahidi_su21_euler_ratio_eq_bc1 {q : ℝ} (hq : 0 < q) (γ s : ℂ) :
    (shahidiEulerR1 (q : ℂ) γ s / shahidiEulerR1 (q : ℂ) γ (s + 1)) *
        (shahidiEulerR2 (q : ℂ) γ (2 * s) / shahidiEulerR2 (q : ℂ) γ (2 * s + 1)) =
      bc1Factor (q : ℂ) 1 1 (-(γ ^ 2 * (q : ℂ) ^ (-(2 * s)))) := by
  have hq_c : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  let Z : ℂ := γ ^ 2 * (q : ℂ) ^ (-(2 * s))
  have hZ_sq : γ ^ 2 * ((q : ℂ) ^ (-s)) ^ 2 = Z := by
    dsimp only [Z]
    rw [show -(2 * s) = -s + -s by ring, Complex.cpow_add _ _ hq_c]
    ring
  have hZ_s1 : γ ^ 2 * ((q : ℂ) ^ (-(s + 1))) ^ 2 = (q : ℂ) ^ (-2 : ℤ) * Z := by
    rw [show -(s + 1) = -1 + -s by ring, Complex.cpow_add _ _ hq_c, mul_pow,
      Complex.cpow_neg_one, inv_pow, zpow_neg, zpow_ofNat]
    linear_combination ((q : ℂ) ^ 2)⁻¹ * hZ_sq
  have hZ_2s1 : γ ^ 2 * (q : ℂ) ^ (-(2 * s + 1)) = (q : ℂ) ^ (-1 : ℤ) * Z := by
    dsimp only [Z]
    rw [show -(2 * s + 1) = -1 + -(2 * s) by ring, Complex.cpow_add _ _ hq_c,
      Complex.cpow_neg_one, zpow_neg, zpow_one]
    ring
  rw [shahidiEulerR1_def, shahidiEulerR1_def, shahidiEulerR2_def, shahidiEulerR2_def,
    hZ_sq, hZ_s1, hZ_2s1, inv_div_inv, inv_div_inv, div_mul_div_comm, bc1Factor_def]
  change ((1 - (q : ℂ) ^ (-2 : ℤ) * Z) * (1 + (q : ℂ) ^ (-1 : ℤ) * Z)) /
      ((1 - Z) * (1 + Z)) =
    ((1 - (q : ℂ) ^ (-(1 : ℕ) : ℤ) * -Z) * (1 + (q : ℂ) ^ (-((1 + 1 : ℕ) : ℤ)) * -Z)) /
      (1 - (-Z) ^ 2)
  have hexp1 : (-(1 : ℕ) : ℤ) = (-1 : ℤ) := rfl
  have hexp2 : (-((1 + 1 : ℕ) : ℤ)) = (-2 : ℤ) := rfl
  rw [hexp1, hexp2]
  congr 1
  · ring
  · ring

/-- **Algebraic sharpness of the `2α` root factor `r₂`:** for `1 < q`, `Z ≠ 0`, and `‖Z‖ < 1`,
omitting the `r₂` factor strictly alters the `SU(2, 1)` intertwining factor. -/
theorem not_bc1_su21_eq_r1_only {q : ℝ} (hq : 1 < q) {Z : ℂ} (hZ0 : Z ≠ 0) (hZ1 : ‖Z‖ < 1) :
    bc1Factor (q : ℂ) 1 1 (-Z) ≠ (1 - (q : ℂ) ^ (-2 : ℤ) * Z) / (1 - Z) := by
  have hq_ne1 : (q : ℂ) ≠ 1 := fun h1 ↦ hq.ne' (Complex.ofReal_injective (by simpa using h1))
  let a : ℂ := (q : ℂ)⁻¹
  have hq1_eq : (q : ℂ) ^ (-(1 : ℕ) : ℤ) = a := by simp [a]
  have hq2_eq : (q : ℂ) ^ (-2 : ℤ) = a ^ 2 := by
    simp only [a, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  have h1Z := one_sub_ne_zero_of_norm_lt_one hZ1
  have h1aZ := one_add_ne_zero_of_norm_lt_one hZ1
  have h1Z2 : 1 - Z ^ 2 ≠ 0 := by
    rw [show 1 - Z ^ 2 = (1 - Z) * (1 + Z) by ring]
    exact mul_ne_zero h1Z h1aZ
  have h1q2Z : 1 - a ^ 2 * Z ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one (norm_inv_pow_mul_lt_one hq 2 hZ1)
  intro heq
  have hdiff := sub_eq_zero.mpr heq
  rw [bc1Factor_def, show (-((1 + 1 : ℕ) : ℤ)) = (-2 : ℤ) from rfl, hq1_eq, hq2_eq, neg_sq,
    ← mul_div_mul_right (1 - a ^ 2 * Z) (1 - Z) h1aZ,
    show (1 - Z) * (1 + Z) = 1 - Z ^ 2 by ring, div_sub_div_same,
    show (1 - a * -Z) * (1 + a ^ 2 * -Z) - (1 - a ^ 2 * Z) * (1 + Z) =
      (1 - a ^ 2 * Z) * (a - 1) * Z by ring,
    div_eq_zero_iff] at hdiff
  exact hdiff.elim
    (mul_ne_zero (mul_ne_zero h1q2Z (sub_ne_zero.mpr (inv_ne_one.mpr hq_ne1))) hZ0) h1Z2

/-- Unconditional joint non-vacuity witness for the Heisenberg subgroup, pinned Frobenius Lie
involution, Shahidi `m = 2` Euler-factor ratio at `(q, γ, s) = (2, 1, 1)`, and `r₂` sharpness. -/
theorem exists_heisenbergUnipotent_witness :
    (∃ g₁ g₂ : unitaryHeisenbergSubgroup (starRingEnd ℂ) star_involutive, g₁ * g₂ ≠ g₂ * g₁) ∧
      pinnedFrobInvolution ⁅rootVecAlpha1, rootVecAlpha2⁆ = -rootVecTwoAlpha ∧
      (shahidiEulerR1 2 1 1 / shahidiEulerR1 2 1 2) *
          (shahidiEulerR2 2 1 2 / shahidiEulerR2 2 1 3) = (9 / 8 : ℂ) ∧
      bc1Factor 2 1 1 (-(4⁻¹ : ℂ)) ≠
        (1 - (2 : ℂ) ^ (-2 : ℤ) * (4⁻¹ : ℂ)) / (1 - (4⁻¹ : ℂ)) := by
  have hfrob : pinnedFrobInvolution ⁅rootVecAlpha1, rootVecAlpha2⁆ = -rootVecTwoAlpha := by
    rw [lie_rootVecAlpha1_rootVecAlpha2, pinnedFrobInvolution_rootVecs.2.2]
  have heuler : (shahidiEulerR1 2 1 1 / shahidiEulerR1 2 1 2) *
      (shahidiEulerR2 2 1 2 / shahidiEulerR2 2 1 3) = (9 / 8 : ℂ) := by
    have hsh := shahidi_su21_euler_ratio_eq_bc1 (q := 2) (by norm_num) 1 1
    have hcpow : ((2 : ℝ) : ℂ) ^ (-(2 * (1 : ℂ))) = (4⁻¹ : ℂ) := by
      rw [show -(2 * (1 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
      norm_num
    rw [hcpow, bc1Factor_def] at hsh
    norm_num at hsh ⊢
    exact hsh
  have hsharp : bc1Factor 2 1 1 (-(4⁻¹ : ℂ)) ≠
      (1 - (2 : ℂ) ^ (-2 : ℤ) * (4⁻¹ : ℂ)) / (1 - (4⁻¹ : ℂ)) := by
    have h := not_bc1_su21_eq_r1_only (q := 2) (by norm_num)
      (Z := (4⁻¹ : ℂ)) (by norm_num) (by norm_num)
    simpa using h
  exact ⟨not_comm_unitaryHeisenbergSubgroup_complex, hfrob, heuler, hsharp⟩

end ShahidiSU21

end AutomorphicForm.GindikinKarpelevich.UnitaryRankOne

end
