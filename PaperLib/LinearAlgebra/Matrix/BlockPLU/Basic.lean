module

public import Mathlib.Data.Finset.Sort
public import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Block `LU` Factorizations, Triangular Complements, and Composition Rankings

Let `M : Matrix m m R` be a square matrix over a commutative ring whose indices are ranked by a map
`b : m → α` into a linear order. A *unit-lower block `LU` factorization* (`Matrix.IsUnitBlockLU`)
writes `M = L * U` with `L` block lower unitriangular (`L.BlockUnitriangular (toDual ∘ b)`) and `U`
block upper triangular (`U.BlockTriangular b`), while a *general block `LU` factorization*
(`Matrix.IsGeneralBlockLU`) drops the identity normalization on the diagonal blocks of `L`.

Building on `Matrix.exists_blockLDU_iff` and the leading-block product identities in
`TauCeti.LinearAlgebra.Matrix.LDU` and `TauCeti.LinearAlgebra.Matrix.Block`, this module proves:

1. **Nonsingular characterization and uniqueness**: when `IsUnit M.det`, general block `LU`
   existence, unit-lower block `LU` existence (`Matrix.HasBlockLU`), and invertibility of every
   leading block minor `(M.toSquareBlockProp fun j ↦ b j ≤ b i).det` are mutually equivalent, the
   factors `(L, U)` of `M.IsUnitBlockLU b L U` are unique (`Matrix.eq_of_isUnitBlockLU`), and
   `Matrix.HasBlockLU` is invariant under right multiplication by invertible block upper-triangular
   matrices and composition with strictly monotone order embeddings.
2. **Scalar `LU` specialization and submodule complementation**: specializing to `b = id` on a
   linear order gives `Matrix.IsUnitLU`, `Matrix.IsLU`, `Matrix.HasLU`, monotone coarsening
   (`Matrix.HasLU.hasBlockLU_of_monotone`), and the direct-sum decomposition
   `IsCompl (Matrix.strictUpperTriangularSubmodule m R) (Matrix.lowerTriangularSubmodule m R)`.
3. **Composition rankings and monotone multiplicity extraction**: for `k : Fin s → ℕ` with
   `∑ r, k r = p`, cumulative sums `Matrix.partPrefix` and `Matrix.partStrictPrefix` define the
   monotone block map `Matrix.partitionBlockIndex` with fiber sizes `k r` and sublevel sets
   `{j | j.1 < partPrefix k r}`; conversely, every monotone map `ρ : Fin p → α` factors through
   its sorted distinct values `Matrix.distinctValues ρ` and positive multiplicities
   `Matrix.rankMultiplicity ρ` as `ρ j = distinctValues ρ (partitionBlockIndex ... j)`.

## Main declarations

* `Matrix.IsUnitBlockLU`, `Matrix.IsGeneralBlockLU`, `Matrix.HasBlockLU`: unit-lower and general
  block `LU` factorizations and factorizability predicate.
* `Matrix.hasBlockLU_iff_forall_isUnit_det`, `Matrix.exists_isGeneralBlockLU_iff_hasBlockLU`,
  `Matrix.eq_of_isUnitBlockLU`, `Matrix.existsUnique_isUnitBlockLU`, `Matrix.HasBlockLU.lower`,
  `Matrix.HasBlockLU.upper`: leading-minor equivalence, uniqueness, and canonical factor extraction.
* `Matrix.IsUnitLU`, `Matrix.IsLU`, `Matrix.HasLU`, `Matrix.hasLU_iff_forall_isUnit_det`,
  `Matrix.exists_isLU_iff_hasLU`, `Matrix.eq_of_isUnitLU`, `Matrix.HasLU.hasBlockLU_of_monotone`:
  scalar `LU` specialization and monotone ranking coarsening.
* `Matrix.strictUpperTriangularSubmodule`, `Matrix.lowerTriangularSubmodule`,
  `Matrix.isCompl_strictUpperTriangularSubmodule_lowerTriangularSubmodule`: direct-sum submodule
  decomposition of `Matrix m m R` into strictly upper-triangular and lower-triangular matrices.
* `Matrix.partPrefix`, `Matrix.partStrictPrefix`, `Matrix.partitionBlockIndex`,
  `Matrix.distinctValues`, `Matrix.rankMultiplicity`,
  `Matrix.apply_eq_distinctValues_partitionBlockIndex`,
  `Matrix.exists_partitionBlockIndex_of_monotone`:
  composition block rankings and canonical multiplicity extraction for monotone rankings.
-/

public section

open OrderDual

namespace Matrix

/-! ### 1. Unit-lower and general block `LU` predicates -/

section BlockLUDefs

section UnitBlockLU

variable {m R α : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R] [LT α]

/-- A square matrix `M` has *unit-lower block `LU` factorization* `(L, U)` with respect to a
ranking `b : m → α` when `L` is block lower unitriangular (`L.BlockUnitriangular (toDual ∘ b)`),
`U` is block upper triangular (`U.BlockTriangular b`), and `M = L * U`. -/
def IsUnitBlockLU (b : m → α) (M L U : Matrix m m R) : Prop :=
  L.BlockUnitriangular (toDual ∘ b) ∧ U.BlockTriangular b ∧ M = L * U

theorem isUnitBlockLU_def (b : m → α) (M L U : Matrix m m R) :
    M.IsUnitBlockLU b L U =
      (L.BlockUnitriangular (toDual ∘ b) ∧ U.BlockTriangular b ∧ M = L * U) := by rfl

@[simp, grind =]
theorem isUnitBlockLU_iff {b : m → α} {M L U : Matrix m m R} :
    M.IsUnitBlockLU b L U ↔
      L.BlockUnitriangular (toDual ∘ b) ∧ U.BlockTriangular b ∧ M = L * U := by rfl

theorem IsUnitBlockLU.blockUnitriangular_lower {b : m → α} {M L U : Matrix m m R}
    (h : M.IsUnitBlockLU b L U) : L.BlockUnitriangular (toDual ∘ b) := h.1

theorem IsUnitBlockLU.blockTriangular_upper {b : m → α} {M L U : Matrix m m R}
    (h : M.IsUnitBlockLU b L U) : U.BlockTriangular b := h.2.1

theorem IsUnitBlockLU.eq_mul {b : m → α} {M L U : Matrix m m R}
    (h : M.IsUnitBlockLU b L U) : M = L * U := h.2.2

/-- A square matrix `M` *admits a block `LU` factorization* for a ranking `b : m → α` when there
exist `L` and `U` forming a unit-lower block `LU` factorization `M.IsUnitBlockLU b L U`. -/
def HasBlockLU (b : m → α) (M : Matrix m m R) : Prop :=
  ∃ L U, M.IsUnitBlockLU b L U

theorem hasBlockLU_def (b : m → α) (M : Matrix m m R) :
    M.HasBlockLU b = ∃ L U, M.IsUnitBlockLU b L U := by rfl

@[grind =]
theorem hasBlockLU_iff {b : m → α} {M : Matrix m m R} :
    M.HasBlockLU b ↔ ∃ L U, M.IsUnitBlockLU b L U := by rfl

theorem IsUnitBlockLU.hasBlockLU {b : m → α} {M L U : Matrix m m R}
    (h : M.IsUnitBlockLU b L U) : M.HasBlockLU b := ⟨L, U, h⟩

end UnitBlockLU

section GeneralBlockLU

variable {m R α : Type*} [Fintype m] [NonUnitalNonAssocSemiring R] [LT α]

/-- A square matrix `M` has *general block `LU` factorization* `(L, U)` with respect to a ranking
`b : m → α` (without identity normalization on the diagonal blocks of `L`) when `L` is block lower
triangular (`L.BlockTriangular (toDual ∘ b)`), `U` is block upper triangular
(`U.BlockTriangular b`), and `M = L * U`. -/
def IsGeneralBlockLU (b : m → α) (M L U : Matrix m m R) : Prop :=
  L.BlockTriangular (toDual ∘ b) ∧ U.BlockTriangular b ∧ M = L * U

theorem isGeneralBlockLU_def (b : m → α) (M L U : Matrix m m R) :
    M.IsGeneralBlockLU b L U =
      (L.BlockTriangular (toDual ∘ b) ∧ U.BlockTriangular b ∧ M = L * U) := by rfl

@[simp, grind =]
theorem isGeneralBlockLU_iff {b : m → α} {M L U : Matrix m m R} :
    M.IsGeneralBlockLU b L U ↔
      L.BlockTriangular (toDual ∘ b) ∧ U.BlockTriangular b ∧ M = L * U := by rfl

theorem IsGeneralBlockLU.blockTriangular_lower {b : m → α} {M L U : Matrix m m R}
    (h : M.IsGeneralBlockLU b L U) : L.BlockTriangular (toDual ∘ b) := h.1

theorem IsGeneralBlockLU.blockTriangular_upper {b : m → α} {M L U : Matrix m m R}
    (h : M.IsGeneralBlockLU b L U) : U.BlockTriangular b := h.2.1

theorem IsGeneralBlockLU.eq_mul {b : m → α} {M L U : Matrix m m R}
    (h : M.IsGeneralBlockLU b L U) : M = L * U := h.2.2

end GeneralBlockLU

/-- Every unit-lower block `LU` factorization is a general block `LU` factorization. -/
theorem IsUnitBlockLU.isGeneralBlockLU {m R α : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring R] [LT α] {b : m → α} {M L U : Matrix m m R}
    (h : M.IsUnitBlockLU b L U) : M.IsGeneralBlockLU b L U :=
  ⟨h.1.blockTriangular, h.2.1, h.2.2⟩

/-- The identity matrix has trivial unit-lower block `LU` factorization `(1, 1)`. -/
theorem isUnitBlockLU_one {m R α : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    [Preorder α] (b : m → α) : (1 : Matrix m m R).IsUnitBlockLU b 1 1 :=
  ⟨blockUnitriangular_one, blockTriangular_one, (Matrix.mul_one 1).symm⟩

/-- The identity matrix admits a block `LU` factorization for any preorder ranking. -/
@[simp]
theorem hasBlockLU_one {m R α : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    [Preorder α] (b : m → α) : (1 : Matrix m m R).HasBlockLU b :=
  ⟨1, 1, isUnitBlockLU_one b⟩

/-- Ring homomorphisms preserve unit-lower block `LU` factorizations entrywise. -/
theorem IsUnitBlockLU.map {m R S α : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    [NonAssocSemiring S] [LT α] {b : m → α} {M L U : Matrix m m R}
    (h : M.IsUnitBlockLU b L U) (f : R →+* S) :
    (M.map f).IsUnitBlockLU b (L.map f) (U.map f) :=
  ⟨h.1.map f, h.2.1.map f, by rw [h.2.2, Matrix.map_mul]⟩

/-- Composing the ranking with a strictly monotone map leaves `BlockTriangular` unchanged. -/
theorem blockTriangular_comp_iff_of_strictMono {m R α β : Type*} [Zero R] [LinearOrder α]
    [Preorder β] {M : Matrix m m R} {b : m → α} {κ : α → β} (hκ : StrictMono κ) :
    M.BlockTriangular (κ ∘ b) ↔ M.BlockTriangular b :=
  ⟨fun h _ _ hij ↦ h (hκ hij), fun h _ _ hij ↦ h (hκ.lt_iff_lt.mp hij)⟩

/-- Composing the ranking with a strictly monotone map leaves `BlockUnitriangular` unchanged. -/
theorem blockUnitriangular_comp_iff_of_strictMono {m R α β : Type*} [DecidableEq m] [Zero R]
    [One R] [LinearOrder α] [Preorder β] {M : Matrix m m R} {b : m → α} {κ : α → β}
    (hκ : StrictMono κ) :
    M.BlockUnitriangular (κ ∘ b) ↔ M.BlockUnitriangular b := by
  rw [blockUnitriangular_iff, blockUnitriangular_iff, blockTriangular_comp_iff_of_strictMono hκ]
  exact and_congr_right' (forall₂_congr fun i j ↦ by simp [hκ.injective.eq_iff])

/-- Composing the ranking with a strictly monotone map leaves `IsUnitBlockLU` unchanged. -/
theorem isUnitBlockLU_comp_iff_of_strictMono {m R α β : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring R] [LinearOrder α] [Preorder β] {b : m → α} {κ : α → β} (hκ : StrictMono κ)
    {M L U : Matrix m m R} :
    M.IsUnitBlockLU (κ ∘ b) L U ↔ M.IsUnitBlockLU b L U := by
  have hdual : StrictMono (toDual ∘ κ ∘ ofDual) := fun _ _ h ↦
    toDual_lt_toDual.mpr (hκ (ofDual_lt_ofDual.mp h))
  have hcomp : toDual ∘ (κ ∘ b) = (toDual ∘ κ ∘ ofDual) ∘ (toDual ∘ b) := rfl
  rw [isUnitBlockLU_iff, isUnitBlockLU_iff, hcomp,
    blockUnitriangular_comp_iff_of_strictMono hdual,
    blockTriangular_comp_iff_of_strictMono hκ]

/-- Composing the ranking with a strictly monotone map leaves `HasBlockLU` unchanged. -/
theorem hasBlockLU_comp_iff_of_strictMono {m R α β : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring R] [LinearOrder α] [Preorder β] {b : m → α} {κ : α → β} (hκ : StrictMono κ)
    {M : Matrix m m R} :
    M.HasBlockLU (κ ∘ b) ↔ M.HasBlockLU b := by
  simp only [hasBlockLU_iff, isUnitBlockLU_comp_iff_of_strictMono hκ]

end BlockLUDefs

/-! ### 2. Nonsingular equivalence, uniqueness, right-multiplication invariance, and extraction -/

section BlockLUCommRing

variable {m R α : Type*} [Fintype m] [DecidableEq m] [CommRing R] [LinearOrder α]
  {b : m → α} {M : Matrix m m R}

/-- If every leading block minor `(M.toSquareBlockProp fun j ↦ b j ≤ b i).det` is a unit, then `M`
admits a unit-lower block `LU` factorization. -/
theorem hasBlockLU_of_forall_isUnit_det
    (hminors : ∀ i : m, IsUnit (M.toSquareBlockProp fun j ↦ b j ≤ b i).det) :
    M.HasBlockLU b := by
  obtain ⟨L, D, U₀, hL, hD, -, hU₀, -, hM⟩ := (exists_blockLDU_iff M).mp hminors
  exact ⟨L, D * U₀, hL, hD.mul hU₀.blockTriangular, by rw [hM, Matrix.mul_assoc]⟩

/-- For a nonsingular matrix `M` (`IsUnit M.det`), any general block `LU` factorization forces
every leading block minor of `M` to be a unit. -/
theorem IsGeneralBlockLU.isUnit_det_toSquareBlockProp_le {L U : Matrix m m R}
    (hLU : M.IsGeneralBlockLU b L U) (hM : IsUnit M.det) (i : m) :
    IsUnit (M.toSquareBlockProp fun j ↦ b j ≤ b i).det := by
  rcases hLU with ⟨hL, hU, rfl⟩
  rw [det_mul] at hM
  have hLdet : IsUnit L.det := isUnit_of_mul_isUnit_left hM
  have hUdet : IsUnit U.det := isUnit_of_mul_isUnit_right hM
  have hp : ∀ ⦃k j : m⦄, b j ≤ b k → b k ≤ b i → b j ≤ b i := fun _ _ h₁ h₂ ↦ h₁.trans h₂
  rw [hL.toSquareBlockProp_mul_of_toDual hp U, det_mul]
  exact (hL.isUnit_det_toSquareBlockProp_of_toDual hLdet hp).mul
    (hU.isUnit_det_toSquareBlockProp hUdet hp)

/-- **Leading-block-minor characterization of `HasBlockLU`**: a nonsingular matrix `M`
(`IsUnit M.det`) admits a unit-lower block `LU` factorization if and only if every leading block
minor `(M.toSquareBlockProp fun j ↦ b j ≤ b i).det` is a unit. -/
theorem hasBlockLU_iff_forall_isUnit_det (hM : IsUnit M.det) :
    M.HasBlockLU b ↔ ∀ i : m, IsUnit (M.toSquareBlockProp fun j ↦ b j ≤ b i).det :=
  ⟨fun ⟨_, _, hLU⟩ i ↦ hLU.isGeneralBlockLU.isUnit_det_toSquareBlockProp_le hM i,
    hasBlockLU_of_forall_isUnit_det⟩

/-- **Equivalence of general and unit-lower block `LU`**: a nonsingular matrix `M` (`IsUnit M.det`)
admits a general block `LU` factorization if and only if it admits a unit-lower block `LU`
factorization (`M.HasBlockLU b`). -/
theorem exists_isGeneralBlockLU_iff_hasBlockLU (hM : IsUnit M.det) :
    (∃ L U, M.IsGeneralBlockLU b L U) ↔ M.HasBlockLU b :=
  ⟨fun ⟨_, _, hLU⟩ ↦ hasBlockLU_of_forall_isUnit_det
      (hLU.isUnit_det_toSquareBlockProp_le hM),
    fun ⟨L, U, hLU⟩ ↦ ⟨L, U, hLU.isGeneralBlockLU⟩⟩

/-- **Right-multiplication invariance of `HasBlockLU`**: multiplying on the right by an invertible
block upper-triangular matrix `Q` preserves `HasBlockLU`. -/
theorem hasBlockLU_mul_right_iff {Q : Matrix m m R} (hQ : Q.BlockTriangular b)
    (hQdet : IsUnit Q.det) :
    (M * Q).HasBlockLU b ↔ M.HasBlockLU b := by
  let _ : Invertible Q := Q.invertibleOfIsUnitDet hQdet
  have hQinv : Q⁻¹.BlockTriangular b := blockTriangular_inv_of_blockTriangular hQ
  refine ⟨fun ⟨L, U, hL, hU, hMQ⟩ ↦ ⟨L, U * Q⁻¹, hL, hU.mul hQinv, ?_⟩,
    fun ⟨L, U, hL, hU, hM⟩ ↦ ⟨L, U * Q, hL, hU.mul hQ, ?_⟩⟩
  · calc
      M = (M * Q) * Q⁻¹ := (mul_nonsing_inv_cancel_right Q M hQdet).symm
      _ = L * (U * Q⁻¹) := by rw [hMQ, Matrix.mul_assoc]
  · rw [hM, Matrix.mul_assoc]

/-- A matrix that is simultaneously block lower unitriangular and block upper triangular for the
same ranking `b` is the identity matrix. -/
theorem eq_one_of_blockUnitriangular_toDual_of_blockTriangular {ι S β : Type*} [DecidableEq ι]
    [Zero S] [One S] [LinearOrder β] {b' : ι → β} {Z : Matrix ι ι S}
    (hlow : Z.BlockUnitriangular (toDual ∘ b')) (hup : Z.BlockTriangular b') :
    Z = 1 := by
  ext i j
  rcases lt_trichotomy (b' i) (b' j) with hij | hij | hij
  · rw [hlow.blockTriangular (toDual_lt_toDual.mpr hij),
      one_apply_ne fun h ↦ hij.ne (congrArg b' h)]
  · exact hlow.apply_of_eq (congrArg toDual hij)
  · rw [hup hij, one_apply_ne fun h ↦ hij.ne' (congrArg b' h)]

/-- **Uniqueness of unit-lower block `LU` factorization**: for a nonsingular matrix `M`
(`IsUnit M.det`), any two unit-lower block `LU` factorizations of `M` coincide. -/
theorem eq_of_isUnitBlockLU (hM : IsUnit M.det) {L₁ U₁ L₂ U₂ : Matrix m m R}
    (h₁ : M.IsUnitBlockLU b L₁ U₁) (h₂ : M.IsUnitBlockLU b L₂ U₂) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  rcases h₁ with ⟨hL₁, hU₁, hM₁⟩
  rcases h₂ with ⟨hL₂, hU₂, hM₂⟩
  have hU₁det : IsUnit U₁.det := by
    rwa [hM₁, det_mul, hL₁.det_eq_one, one_mul] at hM
  let _ : Invertible U₁ := U₁.invertibleOfIsUnitDet hU₁det
  have hU₁inv : U₁⁻¹.BlockTriangular b := blockTriangular_inv_of_blockTriangular hU₁
  have hZeq : L₂⁻¹ * L₁ = U₂ * U₁⁻¹ := by
    calc
      L₂⁻¹ * L₁ = L₂⁻¹ * (L₁ * U₁) * U₁⁻¹ := by
        rw [Matrix.mul_assoc L₂⁻¹, mul_nonsing_inv_cancel_right U₁ _ hU₁det]
      _ = L₂⁻¹ * (L₂ * U₂) * U₁⁻¹ := by rw [← hM₁, hM₂]
      _ = U₂ * U₁⁻¹ := by rw [nonsing_inv_mul_cancel_left L₂ U₂ hL₂.isUnit_det]
  have hZone : L₂⁻¹ * L₁ = 1 :=
    eq_one_of_blockUnitriangular_toDual_of_blockTriangular (hL₂.inv.mul hL₁)
      (hZeq ▸ hU₂.mul hU₁inv)
  have hL : L₁ = L₂ := by
    calc
      L₁ = L₂ * (L₂⁻¹ * L₁) := (mul_nonsing_inv_cancel_left L₂ L₁ hL₂.isUnit_det).symm
      _ = L₂ := by rw [hZone, Matrix.mul_one]
  subst hL
  refine ⟨rfl, ?_⟩
  calc
    U₁ = L₁⁻¹ * (L₁ * U₁) := (nonsing_inv_mul_cancel_left L₁ U₁ hL₁.isUnit_det).symm
    _ = L₁⁻¹ * (L₁ * U₂) := by rw [← hM₁, hM₂]
    _ = U₂ := nonsing_inv_mul_cancel_left L₁ U₂ hL₁.isUnit_det

/-- **Existence and uniqueness of unit-lower block `LU` factorization**: when `IsUnit M.det` and
`M.HasBlockLU b`, there exists a unique pair `(L, U)` satisfying `M.IsUnitBlockLU b L U`. -/
theorem existsUnique_isUnitBlockLU (hM : IsUnit M.det) (hLU : M.HasBlockLU b) :
    ∃! p : Matrix m m R × Matrix m m R, M.IsUnitBlockLU b p.1 p.2 := by
  obtain ⟨L, U, h⟩ := hLU
  exact ⟨(L, U), h, fun ⟨L', U'⟩ h' ↦ Prod.ext (eq_of_isUnitBlockLU hM h' h).1
    (eq_of_isUnitBlockLU hM h' h).2⟩

/-- The canonical block lower-unitriangular factor `L` attached to `h : M.HasBlockLU b`. -/
noncomputable def HasBlockLU.lower (h : M.HasBlockLU b) : Matrix m m R :=
  h.choose

/-- The canonical block upper-triangular factor `U` attached to `h : M.HasBlockLU b`. -/
noncomputable def HasBlockLU.upper (h : M.HasBlockLU b) : Matrix m m R :=
  h.choose_spec.choose

/-- The canonical factors `(h.lower, h.upper)` form a unit-lower block `LU` factorization of `M`. -/
theorem HasBlockLU.isUnitBlockLU (h : M.HasBlockLU b) :
    M.IsUnitBlockLU b h.lower h.upper :=
  h.choose_spec.choose_spec

theorem HasBlockLU.blockUnitriangular_lower (h : M.HasBlockLU b) :
    h.lower.BlockUnitriangular (toDual ∘ b) :=
  h.isUnitBlockLU.blockUnitriangular_lower

theorem HasBlockLU.blockTriangular_upper (h : M.HasBlockLU b) :
    h.upper.BlockTriangular b :=
  h.isUnitBlockLU.blockTriangular_upper

theorem HasBlockLU.mul_lower_upper (h : M.HasBlockLU b) :
    h.lower * h.upper = M :=
  h.isUnitBlockLU.eq_mul.symm

/-- For nonsingular `M`, `h.lower` equals the lower factor of any `M.IsUnitBlockLU b L U`. -/
theorem HasBlockLU.lower_eq (h : M.HasBlockLU b) (hM : IsUnit M.det) {L U : Matrix m m R}
    (h' : M.IsUnitBlockLU b L U) : h.lower = L :=
  (eq_of_isUnitBlockLU hM h.isUnitBlockLU h').1

/-- For nonsingular `M`, `h.upper` equals the upper factor of any `M.IsUnitBlockLU b L U`. -/
theorem HasBlockLU.upper_eq (h : M.HasBlockLU b) (hM : IsUnit M.det) {L U : Matrix m m R}
    (h' : M.IsUnitBlockLU b L U) : h.upper = U :=
  (eq_of_isUnitBlockLU hM h.isUnitBlockLU h').2

end BlockLUCommRing

/-! ### 3. Scalar `LU` specialization (`b = id`) and triangular direct-sum decomposition -/

section ScalarLU

section Defs

variable {m R : Type*} [Fintype m] [LinearOrder m]

/-- Scalar *unit-lower `LU` factorization* (`b = id`): `L` is lower triangular with ones on the
main diagonal, `U` is upper triangular, and `M = L * U`. -/
def IsUnitLU [NonAssocSemiring R] (M L U : Matrix m m R) : Prop :=
  M.IsUnitBlockLU id L U

theorem isUnitLU_def [NonAssocSemiring R] (M L U : Matrix m m R) :
    M.IsUnitLU L U = M.IsUnitBlockLU id L U := by rfl

theorem isUnitLU_iff_isUnitBlockLU [NonAssocSemiring R] {M L U : Matrix m m R} :
    M.IsUnitLU L U ↔ M.IsUnitBlockLU id L U := by rfl

@[simp, grind =]
theorem isUnitLU_iff [NonAssocSemiring R] {M L U : Matrix m m R} :
    M.IsUnitLU L U ↔
      L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ M = L * U := by
  rw [isUnitLU_iff_isUnitBlockLU, isUnitBlockLU_iff, blockUnitriangular_iff]
  refine ⟨fun ⟨⟨hL, hdiag⟩, hU, hM⟩ ↦ ⟨hL, fun i ↦ by simpa using hdiag rfl, hU, hM⟩,
    fun ⟨hL, hdiag, hU, hM⟩ ↦ ⟨⟨hL, fun i j hij ↦ ?_⟩, hU, hM⟩⟩
  obtain rfl : i = j := toDual.injective hij
  simpa using hdiag i

/-- Scalar *general `LU` factorization* (`b = id`): `L` is lower triangular, `U` is upper
triangular, and `M = L * U`. -/
def IsLU [NonUnitalNonAssocSemiring R] (M L U : Matrix m m R) : Prop :=
  M.IsGeneralBlockLU id L U

theorem isLU_def [NonUnitalNonAssocSemiring R] (M L U : Matrix m m R) :
    M.IsLU L U = M.IsGeneralBlockLU id L U := by rfl

theorem isLU_iff_isGeneralBlockLU [NonUnitalNonAssocSemiring R] {M L U : Matrix m m R} :
    M.IsLU L U ↔ M.IsGeneralBlockLU id L U := by rfl

@[simp, grind =]
theorem isLU_iff [NonUnitalNonAssocSemiring R] {M L U : Matrix m m R} :
    M.IsLU L U ↔ L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ M = L * U := by
  rw [isLU_iff_isGeneralBlockLU, isGeneralBlockLU_iff]
  rfl

/-- Scalar `LU` factorizability (`b = id`): existence of a unit-lower `LU` factorization. -/
def HasLU [NonAssocSemiring R] (M : Matrix m m R) : Prop :=
  ∃ L U, M.IsUnitLU L U

theorem hasLU_def [NonAssocSemiring R] (M : Matrix m m R) :
    M.HasLU = ∃ L U, M.IsUnitLU L U := by rfl

theorem hasLU_iff_hasBlockLU [NonAssocSemiring R] {M : Matrix m m R} :
    M.HasLU ↔ M.HasBlockLU id := by
  rw [hasLU_def, hasBlockLU_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ isUnitLU_iff_isUnitBlockLU

@[grind =]
theorem hasLU_iff [NonAssocSemiring R] {M : Matrix m m R} :
    M.HasLU ↔ ∃ L U, M.IsUnitLU L U := by rfl

@[simp]
theorem hasLU_one [NonAssocSemiring R] : (1 : Matrix m m R).HasLU :=
  hasLU_iff_hasBlockLU.mpr (hasBlockLU_one id)

end Defs

section CommRing

variable {m R : Type*} [Fintype m] [LinearOrder m] [CommRing R] {M : Matrix m m R}

/-- If every leading principal minor `(M.toSquareBlockProp fun j ↦ j ≤ i).det` is a unit, then `M`
admits a unit-lower `LU` factorization. -/
theorem hasLU_of_forall_isUnit_det
    (hminors : ∀ i : m, IsUnit (M.toSquareBlockProp fun j ↦ j ≤ i).det) :
    M.HasLU :=
  hasLU_iff_hasBlockLU.mpr (hasBlockLU_of_forall_isUnit_det hminors)

/-- For nonsingular `M` (`IsUnit M.det`), `M.HasLU` holds if and only if every leading principal
minor `(M.toSquareBlockProp fun j ↦ j ≤ i).det` is a unit. -/
theorem hasLU_iff_forall_isUnit_det (hM : IsUnit M.det) :
    M.HasLU ↔ ∀ i : m, IsUnit (M.toSquareBlockProp fun j ↦ j ≤ i).det :=
  hasLU_iff_hasBlockLU.trans (hasBlockLU_iff_forall_isUnit_det hM)

/-- For nonsingular `M` (`IsUnit M.det`), general `LU` existence and unit-lower `LU` existence
(`M.HasLU`) are equivalent. -/
theorem exists_isLU_iff_hasLU (hM : IsUnit M.det) :
    (∃ L U, M.IsLU L U) ↔ M.HasLU :=
  (exists_congr fun _ ↦ exists_congr fun _ ↦ isLU_iff_isGeneralBlockLU).trans
    ((exists_isGeneralBlockLU_iff_hasBlockLU hM).trans hasLU_iff_hasBlockLU.symm)

/-- **Uniqueness of unit-lower `LU` factorization** for nonsingular `M`. -/
theorem eq_of_isUnitLU (hM : IsUnit M.det) {L₁ U₁ L₂ U₂ : Matrix m m R}
    (h₁ : M.IsUnitLU L₁ U₁) (h₂ : M.IsUnitLU L₂ U₂) :
    L₁ = L₂ ∧ U₁ = U₂ :=
  eq_of_isUnitBlockLU hM (isUnitLU_iff_isUnitBlockLU.mp h₁) (isUnitLU_iff_isUnitBlockLU.mp h₂)

/-- **Monotone coarsening**: for nonsingular `M` (`IsUnit M.det`) and any monotone block ranking
`b : m → α`, scalar `LU` factorizability `M.HasLU` implies block `LU` factorizability
`M.HasBlockLU b`. -/
theorem HasLU.hasBlockLU_of_monotone {α : Type*} [LinearOrder α] (hLU : M.HasLU)
    (hM : IsUnit M.det) {b : m → α} (hb : Monotone b) :
    M.HasBlockLU b := by
  obtain ⟨L, U, hL, -, hU, hMeq⟩ :=
    hasLU_iff.mp hLU |>.imp fun L h ↦ h.imp fun U h' ↦ isUnitLU_iff.mp h'
  refine (exists_isGeneralBlockLU_iff_hasBlockLU hM).mp ⟨L, U, ?_, ?_, hMeq⟩
  · intro i j hij
    exact hL (lt_of_not_ge fun hji ↦ (hb hji).not_gt (toDual_lt_toDual.mp hij))
  · intro i j hij
    exact hU (lt_of_not_ge fun hij' ↦ (hb hij').not_gt hij)

end CommRing

section SubmoduleDirectSum

/-- The `R`-submodule of strictly upper-triangular matrices `{A | ∀ i j, j ≤ i → A i j = 0}`. -/
def strictUpperTriangularSubmodule (m R : Type*) [Preorder m] [Semiring R] :
    Submodule R (Matrix m m R) where
  carrier := {A | ∀ i j, j ≤ i → A i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hA hB i j hji := by rw [Matrix.add_apply, hA i j hji, hB i j hji, add_zero]
  smul_mem' c _ hA i j hji := by rw [Matrix.smul_apply, hA i j hji, smul_zero]

theorem strictUpperTriangularSubmodule_def (m R : Type*) [Preorder m] [Semiring R] :
    (strictUpperTriangularSubmodule m R : Set (Matrix m m R)) =
      {A | ∀ i j, j ≤ i → A i j = 0} := by rfl

@[simp, grind =]
theorem mem_strictUpperTriangularSubmodule {m R : Type*} [Preorder m] [Semiring R]
    {A : Matrix m m R} :
    A ∈ strictUpperTriangularSubmodule m R ↔ ∀ i j, j ≤ i → A i j = 0 := by rfl

/-- The `R`-submodule of lower-triangular matrices `{A | A.IsLowerTriangular}`. -/
def lowerTriangularSubmodule (m R : Type*) [LT m] [Semiring R] :
    Submodule R (Matrix m m R) where
  carrier := {A | A.IsLowerTriangular}
  zero_mem' := blockTriangular_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA i j hij := by rw [Matrix.smul_apply, hA hij, smul_zero]

theorem lowerTriangularSubmodule_def (m R : Type*) [LT m] [Semiring R] :
    (lowerTriangularSubmodule m R : Set (Matrix m m R)) = {A | A.IsLowerTriangular} := by rfl

@[simp, grind =]
theorem mem_lowerTriangularSubmodule {m R : Type*} [LT m] [Semiring R] {A : Matrix m m R} :
    A ∈ lowerTriangularSubmodule m R ↔ A.IsLowerTriangular := by rfl

/-- **Triangular direct-sum decomposition**: over any ring `R` and linearly ordered index type `m`,
`Matrix m m R` is the internal direct sum of strictly upper-triangular matrices and
lower-triangular matrices. -/
theorem isCompl_strictUpperTriangularSubmodule_lowerTriangularSubmodule
    (m R : Type*) [LinearOrder m] [Ring R] :
    IsCompl (strictUpperTriangularSubmodule m R) (lowerTriangularSubmodule m R) := by
  refine ⟨Submodule.disjoint_def.mpr fun A hSU hL ↦ ?_, codisjoint_iff.mpr ?_⟩
  · ext i j
    rcases le_or_gt j i with hji | hij
    · exact hSU i j hji
    · exact hL hij
  · rw [eq_top_iff]
    intro A _
    refine Submodule.mem_sup.mpr ⟨Matrix.of fun i j ↦ if i < j then A i j else 0,
      fun i j hji ↦ by simp [not_lt.mpr hji],
      Matrix.of fun i j ↦ if j ≤ i then A i j else 0,
      fun i j hij ↦ by simp [not_le.mpr (toDual_lt_toDual.mp hij)], ?_⟩
    ext i j
    rcases lt_or_ge i j with hij | hji
    · simp [hij, not_le.mpr hij]
    · simp [hji, not_lt.mpr hji]

end SubmoduleDirectSum

end ScalarLU

/-! ### 4. Composition / partition rankings and monotone multiplicity extraction -/

section PartitionRanking

section PrefixDefs

variable {s p : ℕ}

/-- Cumulative inclusive partial sum `∑ q ≤ r, k q` of block sizes `k : Fin s → ℕ`. -/
def partPrefix (k : Fin s → ℕ) (r : Fin s) : ℕ :=
  ∑ q ∈ Finset.univ.filter (· ≤ r), k q

theorem partPrefix_def (k : Fin s → ℕ) (r : Fin s) :
    partPrefix k r = ∑ q ∈ Finset.univ.filter (· ≤ r), k q := by rfl

/-- Cumulative strict partial sum `∑ q < r, k q` of block sizes `k : Fin s → ℕ`. -/
def partStrictPrefix (k : Fin s → ℕ) (r : Fin s) : ℕ :=
  ∑ q ∈ Finset.univ.filter (· < r), k q

theorem partStrictPrefix_def (k : Fin s → ℕ) (r : Fin s) :
    partStrictPrefix k r = ∑ q ∈ Finset.univ.filter (· < r), k q := by rfl

/-- `partStrictPrefix k r + k r = partPrefix k r`. -/
@[simp, grind =]
theorem partStrictPrefix_add_apply (k : Fin s → ℕ) (r : Fin s) :
    partStrictPrefix k r + k r = partPrefix k r := by
  have hfilter : Finset.univ.filter (· ≤ r) = insert r (Finset.univ.filter (· < r)) := by
    ext q
    simp [le_iff_eq_or_lt, eq_comm]
  have hnotmem : r ∉ Finset.univ.filter (· < r) := by simp
  rw [partPrefix_def, partStrictPrefix_def, hfilter, Finset.sum_insert hnotmem, add_comm]

theorem partStrictPrefix_le_partPrefix (k : Fin s → ℕ) (r : Fin s) :
    partStrictPrefix k r ≤ partPrefix k r := by
  rw [← partStrictPrefix_add_apply k r]
  exact Nat.le_add_right _ _

/-- If `q < r`, the inclusive prefix up to `q` is at most the strict prefix before `r`. -/
theorem partPrefix_le_partStrictPrefix_of_lt (k : Fin s → ℕ) {q r : Fin s} (hqr : q < r) :
    partPrefix k q ≤ partStrictPrefix k r :=
  Finset.sum_le_sum_of_subset fun _ hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans_lt hqr⟩

/-- `partPrefix k` is monotone. -/
theorem monotone_partPrefix (k : Fin s → ℕ) : Monotone (partPrefix k) := by
  intro q r hqr
  rcases hqr.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (partPrefix_le_partStrictPrefix_of_lt k hlt).trans (partStrictPrefix_le_partPrefix k r)

/-- Every prefix sum `partPrefix k r` is bounded above by the total sum `∑ q, k q`. -/
theorem partPrefix_le_sum (k : Fin s → ℕ) (r : Fin s) :
    partPrefix k r ≤ ∑ q, k q :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- For every `j : Fin p`, when `∑ r, k r = p`, some block `r : Fin s` satisfies
`j.1 < partPrefix k r`. -/
theorem exists_lt_partPrefix (k : Fin s → ℕ) (hk : ∑ r, k r = p) (j : Fin p) :
    (Finset.univ.filter fun r : Fin s ↦ j.1 < partPrefix k r).Nonempty := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hk
      have hj := j.isLt
      omega
    · exact hpos
  let rmax : Fin s := ⟨s - 1, by omega⟩
  have hmax : partPrefix k rmax = p := by
    rw [← hk, partPrefix_def]
    congr 1
    ext q
    simp [rmax, Fin.le_iff_val_le_val, Nat.le_sub_one_of_lt q.isLt]
  refine ⟨rmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [hmax]
  exact j.isLt

/-- Given block sizes `k : Fin s → ℕ` summing to `p`, `partitionBlockIndex k hk : Fin p → Fin s`
sends each index `j : Fin p` to the unique block `r : Fin s` such that
`partStrictPrefix k r ≤ j.1 ∧ j.1 < partPrefix k r`. -/
def partitionBlockIndex (k : Fin s → ℕ) (hk : ∑ r, k r = p) (j : Fin p) : Fin s :=
  (Finset.univ.filter fun r : Fin s ↦ j.1 < partPrefix k r).min' (exists_lt_partPrefix k hk j)

theorem partitionBlockIndex_def (k : Fin s → ℕ) (hk : ∑ r, k r = p) (j : Fin p) :
    partitionBlockIndex k hk j =
      (Finset.univ.filter fun r : Fin s ↦ j.1 < partPrefix k r).min'
        (exists_lt_partPrefix k hk j) := by rfl

theorem partStrictPrefix_le_partitionBlockIndex (k : Fin s → ℕ) (hk : ∑ r, k r = p)
    (j : Fin p) : partStrictPrefix k (partitionBlockIndex k hk j) ≤ j.1 := by
  set r := partitionBlockIndex k hk j
  by_contra! hlt
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
  · have hemp : Finset.univ.filter (· < r) = ∅ := by
      ext q
      simp [Fin.lt_def, hr0]
    rw [partStrictPrefix_def, hemp, Finset.sum_empty] at hlt
    exact Nat.not_lt_zero _ hlt
  · let r' : Fin s := ⟨r.1 - 1, by omega⟩
    have hfilt : Finset.univ.filter (· < r) = Finset.univ.filter (· ≤ r') := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_iff_val_le_val,
        r']
      omega
    have hr'mem : r' ∈ Finset.univ.filter (fun q : Fin s ↦ j.1 < partPrefix k q) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rwa [partPrefix_def, ← hfilt, ← partStrictPrefix_def]
    have hle : r ≤ r' := Finset.min'_le _ _ hr'mem
    rw [Fin.le_iff_val_le_val] at hle
    dsimp [r'] at hle
    omega

theorem lt_partPrefix_partitionBlockIndex (k : Fin s → ℕ) (hk : ∑ r, k r = p) (j : Fin p) :
    j.1 < partPrefix k (partitionBlockIndex k hk j) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (exists_lt_partPrefix k hk j))).2

/-- Characterization of `partitionBlockIndex k hk j = r` as the unique half-open prefix interval
containing `j.1`. -/
theorem partitionBlockIndex_eq_iff (k : Fin s → ℕ) (hk : ∑ r, k r = p) {j : Fin p} {r : Fin s} :
    partitionBlockIndex k hk j = r ↔ partStrictPrefix k r ≤ j.1 ∧ j.1 < partPrefix k r := by
  refine ⟨?_, fun ⟨hge, hlt⟩ ↦ ?_⟩
  · intro heq
    rw [← heq]
    exact ⟨partStrictPrefix_le_partitionBlockIndex k hk j,
      lt_partPrefix_partitionBlockIndex k hk j⟩
  · have hge' := partStrictPrefix_le_partitionBlockIndex k hk j
    have hlt' := lt_partPrefix_partitionBlockIndex k hk j
    rcases lt_trichotomy (partitionBlockIndex k hk j) r with h | h | h
    · exact False.elim ((hlt'.trans_le (partPrefix_le_partStrictPrefix_of_lt k h)).not_ge hge)
    · exact h
    · exact False.elim ((hlt.trans_le (partPrefix_le_partStrictPrefix_of_lt k h)).not_ge hge')

/-- Sublevel equivalence: `partitionBlockIndex k hk j ≤ r` holds if and only if
`j.1 < partPrefix k r`. -/
@[simp, grind =]
theorem partitionBlockIndex_le_iff (k : Fin s → ℕ) (hk : ∑ r, k r = p) {j : Fin p} {r : Fin s} :
    partitionBlockIndex k hk j ≤ r ↔ j.1 < partPrefix k r := by
  refine ⟨fun hle ↦
      (lt_partPrefix_partitionBlockIndex k hk j).trans_le (monotone_partPrefix k hle),
    fun hlt ↦ le_of_not_gt fun hgt ↦ ?_⟩
  exact ((hlt.trans_le (partPrefix_le_partStrictPrefix_of_lt k hgt)).trans_le
    (partStrictPrefix_le_partitionBlockIndex k hk j)).false

/-- `partitionBlockIndex k hk` is monotone. -/
theorem monotone_partitionBlockIndex (k : Fin s → ℕ) (hk : ∑ r, k r = p) :
    Monotone (partitionBlockIndex k hk) := fun i j hij ↦ by
  rw [partitionBlockIndex_le_iff]
  exact Nat.lt_of_le_of_lt hij (lt_partPrefix_partitionBlockIndex k hk j)

/-- The fiber of `partitionBlockIndex k hk` over block `r` has cardinality `k r`. -/
@[simp]
theorem card_filter_partitionBlockIndex_eq (k : Fin s → ℕ) (hk : ∑ r, k r = p) (r : Fin s) :
    (Finset.univ.filter fun j : Fin p ↦ partitionBlockIndex k hk j = r).card = k r := by
  have hbij : (Finset.univ.filter fun j : Fin p ↦ partitionBlockIndex k hk j = r).card =
      (Finset.Ico (partStrictPrefix k r) (partPrefix k r)).card := by
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ ?_)
      (fun j₁ _ j₂ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        partitionBlockIndex_eq_iff] at hj
      exact Finset.mem_Ico.mpr hj
    · rw [Finset.mem_Ico] at hm
      have hmp : m < p := hm.2.trans_le ((partPrefix_le_sum k r).trans hk.le)
      exact ⟨⟨m, hmp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (partitionBlockIndex_eq_iff k hk).mpr hm⟩, rfl⟩
  rw [hbij, Nat.card_Ico, ← partStrictPrefix_add_apply k r, Nat.add_sub_cancel_left]

/-- The sublevel finset `{j : Fin p | partitionBlockIndex k hk j ≤ r}` equals
`{j : Fin p | j.1 < partPrefix k r}`. -/
theorem filter_partitionBlockIndex_le_eq (k : Fin s → ℕ) (hk : ∑ r, k r = p) (r : Fin s) :
    Finset.univ.filter (fun j : Fin p ↦ partitionBlockIndex k hk j ≤ r) =
      Finset.univ.filter (fun j : Fin p ↦ j.1 < partPrefix k r) := by
  ext j
  simp

/-- The sublevel set `{j : Fin p | partitionBlockIndex k hk j ≤ r}` equals
`{j : Fin p | j.1 < partPrefix k r}`. -/
theorem setOf_partitionBlockIndex_le_eq (k : Fin s → ℕ) (hk : ∑ r, k r = p) (r : Fin s) :
    {j : Fin p | partitionBlockIndex k hk j ≤ r} = {j : Fin p | j.1 < partPrefix k r} := by
  ext j
  simp

/-- `partitionBlockIndex k hk` is surjective if and only if every block size `k r` is positive. -/
theorem surjective_partitionBlockIndex_iff (k : Fin s → ℕ) (hk : ∑ r, k r = p) :
    Function.Surjective (partitionBlockIndex k hk) ↔ ∀ r : Fin s, 0 < k r := by
  refine ⟨fun hsurj r ↦ ?_, fun hpos r ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := hsurj r
    rw [← card_filter_partitionBlockIndex_eq k hk, Finset.card_pos]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · have hcard : 0 <
        (Finset.univ.filter fun j : Fin p ↦ partitionBlockIndex k hk j = r).card := by
      rw [card_filter_partitionBlockIndex_eq]
      exact hpos r
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩

end PrefixDefs

section MonotoneExtraction

variable {p : ℕ} {α : Type*} [LinearOrder α]

/-- The strictly increasing enumeration `Fin (Finset.univ.image ρ).card ↪o α` of the distinct
values of a ranking `ρ : Fin p → α`, constructed via `Finset.orderEmbOfFin`. -/
def distinctValues (ρ : Fin p → α) : Fin (Finset.univ.image ρ).card ↪o α :=
  (Finset.univ.image ρ).orderEmbOfFin rfl

theorem distinctValues_def (ρ : Fin p → α) :
    distinctValues ρ = (Finset.univ.image ρ).orderEmbOfFin rfl := by rfl

theorem strictMono_distinctValues (ρ : Fin p → α) :
    StrictMono (distinctValues ρ) :=
  (distinctValues ρ).strictMono

/-- The multiplicity `{j : Fin p | ρ j = distinctValues ρ r}.card` of the `r`-th distinct value of
`ρ : Fin p → α`. -/
def rankMultiplicity (ρ : Fin p → α) (r : Fin (Finset.univ.image ρ).card) : ℕ :=
  (Finset.univ.filter fun j : Fin p ↦ ρ j = distinctValues ρ r).card

theorem rankMultiplicity_def (ρ : Fin p → α) (r : Fin (Finset.univ.image ρ).card) :
    rankMultiplicity ρ r =
      (Finset.univ.filter fun j : Fin p ↦ ρ j = distinctValues ρ r).card := by rfl

/-- Every distinct value in the image of `ρ` occurs with positive multiplicity. -/
theorem rankMultiplicity_pos (ρ : Fin p → α) (r : Fin (Finset.univ.image ρ).card) :
    0 < rankMultiplicity ρ r := by
  have hmem : distinctValues ρ r ∈ Finset.univ.image ρ := Finset.orderEmbOfFin_mem _ rfl r
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
  rw [rankMultiplicity_def, Finset.card_pos]
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

/-- The multiplicities `rankMultiplicity ρ` sum to `p`. -/
theorem sum_rankMultiplicity (ρ : Fin p → α) :
    ∑ r, rankMultiplicity ρ r = p := by
  have hbij : ∑ x ∈ Finset.univ.image ρ, (Finset.univ.filter fun j : Fin p ↦ ρ j = x).card =
      (Finset.univ : Finset (Fin p)).card :=
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.univ.image ρ) ρ
      |> Eq.trans <| by
        congr 1
        ext j
        simp
  rw [Finset.card_univ, Fintype.card_fin] at hbij
  refine Eq.trans ?_ hbij
  refine Finset.sum_bij (fun r _ ↦ distinctValues ρ r)
    (fun r _ ↦ Finset.orderEmbOfFin_mem _ rfl r)
    (fun r₁ _ r₂ _ h ↦ (distinctValues ρ).injective h)
    (fun x hx ↦ ?_)
    (fun _ _ ↦ rfl)
  have hrange : x ∈ Set.range (distinctValues ρ) := by
    rw [distinctValues_def, Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨r, rfl⟩ := hrange
  exact ⟨r, Finset.mem_univ _, rfl⟩

private lemma partStrictPrefix_rankMultiplicity_eq (ρ : Fin p → α)
    (r : Fin (Finset.univ.image ρ).card) :
    partStrictPrefix (rankMultiplicity ρ) r =
      (Finset.univ.filter fun l : Fin p ↦ ρ l < distinctValues ρ r).card := by
  rw [partStrictPrefix_def]
  have hdisj :
      (Finset.univ.filter fun q : Fin (Finset.univ.image ρ).card ↦ q < r).biUnion
        (fun q ↦ Finset.univ.filter fun l : Fin p ↦ ρ l = distinctValues ρ q) =
      Finset.univ.filter fun l : Fin p ↦ ρ l < distinctValues ρ r := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨q, hqr, hql⟩ ↦ hql ▸ (distinctValues ρ).lt_iff_lt.mpr hqr, fun hlt ↦ ?_⟩
    have hmem : ρ l ∈ Set.range (distinctValues ρ) := by
      rw [distinctValues_def, Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem ρ (Finset.mem_univ l)
    obtain ⟨q, hq⟩ := hmem
    exact ⟨q, (distinctValues ρ).lt_iff_lt.mp (hq.symm ▸ hlt), hq.symm⟩
  rw [← hdisj, Finset.card_biUnion]
  · rfl
  · intro q₁ _ q₂ _ hne
    refine Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ hne <| (distinctValues ρ).injective ?_
    exact (Finset.mem_filter.mp hl₁).2.symm.trans (Finset.mem_filter.mp hl₂).2

private lemma partPrefix_rankMultiplicity_eq (ρ : Fin p → α)
    (r : Fin (Finset.univ.image ρ).card) :
    partPrefix (rankMultiplicity ρ) r =
      (Finset.univ.filter fun l : Fin p ↦ ρ l ≤ distinctValues ρ r).card := by
  rw [← partStrictPrefix_add_apply, partStrictPrefix_rankMultiplicity_eq, rankMultiplicity_def,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext l
    simp [le_iff_lt_or_eq]
  · exact Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦
      (Finset.mem_filter.mp hl₁).2.ne (Finset.mem_filter.mp hl₂).2

/-- **Canonical factorization of a monotone map on `Fin p`**: every monotone map `ρ : Fin p → α`
equals the composition of its strictly increasing distinct values `distinctValues ρ` with the
composition ranking `partitionBlockIndex (rankMultiplicity ρ) (sum_rankMultiplicity ρ)`. -/
theorem apply_eq_distinctValues_partitionBlockIndex {ρ : Fin p → α} (hρ : Monotone ρ)
    (j : Fin p) :
    ρ j =
      distinctValues ρ (partitionBlockIndex (rankMultiplicity ρ) (sum_rankMultiplicity ρ) j) := by
  have hmem : ρ j ∈ Set.range (distinctValues ρ) := by
    rw [distinctValues_def, Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem ρ (Finset.mem_univ j)
  obtain ⟨r, hr⟩ := hmem
  have hpart : partitionBlockIndex (rankMultiplicity ρ) (sum_rankMultiplicity ρ) j = r := by
    rw [partitionBlockIndex_eq_iff, partStrictPrefix_rankMultiplicity_eq,
      partPrefix_rankMultiplicity_eq]
    refine ⟨?_, ?_⟩
    · have hsub : (Finset.univ.filter fun l : Fin p ↦ ρ l < distinctValues ρ r) ⊆
          Finset.univ.filter fun l : Fin p ↦ l < j := fun l hl ↦ by
        rw [Finset.mem_filter] at hl ⊢
        refine ⟨Finset.mem_univ _, lt_of_not_ge fun hjl ↦ ?_⟩
        exact hl.2.not_ge (hr ▸ hρ hjl)
      have hcard : (Finset.univ.filter fun l : Fin p ↦ l < j).card = j.1 := by
        have hij : Finset.univ.filter (fun l : Fin p ↦ l < j) = Finset.Iio j := by
          ext l
          simp
        rw [hij, Fin.card_Iio]
      exact (Finset.card_le_card hsub).trans_eq hcard
    · have hsub : (Finset.univ.filter fun l : Fin p ↦ l ≤ j) ⊆
          Finset.univ.filter fun l : Fin p ↦ ρ l ≤ distinctValues ρ r := fun l hl ↦ by
        rw [Finset.mem_filter] at hl ⊢
        exact ⟨Finset.mem_univ _, hr ▸ hρ hl.2⟩
      have hcard : (Finset.univ.filter fun l : Fin p ↦ l ≤ j).card = j.1 + 1 := by
        have hij : Finset.univ.filter (fun l : Fin p ↦ l ≤ j) = Finset.Iic j := by
          ext l
          simp
        rw [hij, Fin.card_Iic]
      have hle := Finset.card_le_card hsub
      omega
  rw [hpart, hr]

/-- For any monotone map `ρ : Fin p → α`, block triangularity with respect to `ρ` coincides with
block triangularity with respect to
`partitionBlockIndex (rankMultiplicity ρ) (sum_rankMultiplicity ρ)`. -/
theorem blockTriangular_iff_partitionBlockIndex_of_monotone {R : Type*} [Zero R]
    {ρ : Fin p → α} (hρ : Monotone ρ) {M : Matrix (Fin p) (Fin p) R} :
    M.BlockTriangular ρ ↔
      M.BlockTriangular (partitionBlockIndex (rankMultiplicity ρ) (sum_rankMultiplicity ρ)) := by
  have heq : ρ = distinctValues ρ ∘
      partitionBlockIndex (rankMultiplicity ρ) (sum_rankMultiplicity ρ) :=
    funext (apply_eq_distinctValues_partitionBlockIndex hρ)
  nth_rw 1 [heq]
  exact blockTriangular_comp_iff_of_strictMono (strictMono_distinctValues ρ)

/-- For any monotone map `ρ : Fin p → α`, `HasBlockLU ρ` coincides with
`HasBlockLU (partitionBlockIndex (rankMultiplicity ρ) (sum_rankMultiplicity ρ))`. -/
theorem hasBlockLU_iff_partitionBlockIndex_of_monotone {R : Type*} [NonAssocSemiring R]
    {ρ : Fin p → α} (hρ : Monotone ρ) {M : Matrix (Fin p) (Fin p) R} :
    M.HasBlockLU ρ ↔
      M.HasBlockLU (partitionBlockIndex (rankMultiplicity ρ) (sum_rankMultiplicity ρ)) := by
  have heq : ρ = distinctValues ρ ∘
      partitionBlockIndex (rankMultiplicity ρ) (sum_rankMultiplicity ρ) :=
    funext (apply_eq_distinctValues_partitionBlockIndex hρ)
  nth_rw 1 [heq]
  exact hasBlockLU_comp_iff_of_strictMono (strictMono_distinctValues ρ)

/-- **Distinct-value multiplicity extraction**: any monotone map `ρ : Fin p → α` (in particular
`ρ : Fin p → ℤ`) admits strictly increasing distinct values
`κ : Fin (Finset.univ.image ρ).card → α` and positive multiplicities
`k : Fin (Finset.univ.image ρ).card → ℕ` summing to `p` such that
`ρ j = κ (partitionBlockIndex k hk j)` and both `BlockTriangular` and `HasBlockLU` agree for `ρ`
and `partitionBlockIndex k hk`. -/
theorem exists_partitionBlockIndex_of_monotone {R : Type*} [NonAssocSemiring R] {ρ : Fin p → α}
    (hρ : Monotone ρ) :
    ∃ (κ : Fin (Finset.univ.image ρ).card → α) (k : Fin (Finset.univ.image ρ).card → ℕ)
      (hk : ∑ r, k r = p),
      StrictMono κ ∧ (∀ r, 0 < k r) ∧ (∀ j, ρ j = κ (partitionBlockIndex k hk j)) ∧
      (∀ M : Matrix (Fin p) (Fin p) R,
        (M.BlockTriangular ρ ↔ M.BlockTriangular (partitionBlockIndex k hk)) ∧
          (M.HasBlockLU ρ ↔ M.HasBlockLU (partitionBlockIndex k hk))) :=
  ⟨distinctValues ρ, rankMultiplicity ρ, sum_rankMultiplicity ρ, strictMono_distinctValues ρ,
    rankMultiplicity_pos ρ, apply_eq_distinctValues_partitionBlockIndex hρ, fun _ ↦
      ⟨blockTriangular_iff_partitionBlockIndex_of_monotone hρ,
        hasBlockLU_iff_partitionBlockIndex_of_monotone hρ⟩⟩

end MonotoneExtraction

end PartitionRanking

end Matrix
