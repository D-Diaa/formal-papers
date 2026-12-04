module

public import PaperLib.Analysis.OperatorAlgebras.CocommutativeWoronowicz
public import PaperLib.Order.Partition.BipartitePairing
public import PaperLib.Order.Partition.GramMatrix
public import PaperLib.Order.Partition.Join
public import PaperLib.Order.Partition.Noncrossing
public import PaperLib.Order.Partition.Pairing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import PaperLib.Analysis.OperatorAlgebras.CompactQuantumGroups.ClassicalEasiness
import PaperLib.Analysis.OperatorAlgebras.CompactQuantumGroups.FreeQuantumEasiness

/-!
# Partition Vectors, Weingarten Calculus, and Brauer–Banica Easiness

This module develops the partition-vector and Weingarten integration calculus for Woronowicz
compact matrix quantum groups `(A, u)` together with the pair-contraction fixed-vector theorems and
the four canonical Brauer–Schur–Weyl and Banica–Speicher Tannakian easiness theorems:

1. **Partition Kronecker vectors, join-Gram matrices, and Moore–Penrose Weingarten matrices**:
   defines `PartUniv k`, `partKronecker`, `partVector`, `partGramMatrix`, and the Moore–Penrose
   `weingartenMatrix`, proves the exact inner-product formula
   `⟪partVector N π, partVector N σ⟫_ℂ = (N : ℂ) ^ #(π ⊔ σ).parts` via
   `PaperLib.Order.Partition.GramMatrix` and `PaperLib.Order.Partition.Join`, proves the
   unconditional orthogonal-projection factorization onto `span {partVector N π | π ∈ S}`, shows
   `weingartenMatrix N S = (partGramMatrix N S)⁻¹` whenever `IsUnit (partGramMatrix N S).det`, and
   derives the **Quantum Weingarten Formula** (`quantum_weingarten_formula` and
   `quantum_weingarten_formula_inv`).
2. **Pair-contraction identities and fixed-vector invariance (under standard Lean axioms)**:
   defines the four fundamental pairing categories (`brauerPairings`, `matchingPairings`,
   `ncPairings`, `ncMatchingPairings`), proves noncrossing and commutative pair-contraction
   identities in arbitrary unital complex `*`-algebras (providing both sphere monomial contractions
   and matrix-row contractions), and deduces
   `partVector N π ∈ W.fixedSpace (W.coloredTensorCorep c)` for `U_N^+`, `O_N^+`, `U_N`, and `O_N`.
3. **Brauer–Schur–Weyl and Banica–Speicher Tannakian easiness (under standard Lean axioms)**:
   proves the four canonical Tannakian easiness theorems `isEasy_classicalOrthogonal`,
   `isEasy_classicalUnitary`, `isEasy_freeOrthogonal`, and `isEasy_freeUnitary` unconditionally
   from `ClassicalEasiness` and `FreeQuantumEasiness`.

## Main declarations

- `CStarAlgebra.PartUniv`, `CStarAlgebra.partKronecker`, `CStarAlgebra.partVector`,
  `CStarAlgebra.inner_partVector`, `CStarAlgebra.partGramMatrix`, `CStarAlgebra.gramOrthEquiv`,
  `CStarAlgebra.weingartenMatrix`, `CStarAlgebra.weingartenMatrix_eq_inv_of_isUnit_det`: partition
  Kronecker vectors, join-Gram matrix, and Moore–Penrose Weingarten matrix.
- `CStarAlgebra.WoronowiczAlgebra.IsEasy`,
  `CStarAlgebra.WoronowiczAlgebra.quantum_weingarten_formula`,
  `CStarAlgebra.WoronowiczAlgebra.quantum_weingarten_formula_inv`: easiness predicate and
  unconditional / invertible-Gram Quantum Weingarten Formulas.
- `CStarAlgebra.brauerPairings`, `CStarAlgebra.matchingPairings`, `CStarAlgebra.ncPairings`,
  `CStarAlgebra.ncMatchingPairings`, `CStarAlgebra.coloredTupleProd`,
  `CStarAlgebra.sum_partKronecker_coloredTupleProd_ncMatching`,
  `CStarAlgebra.sum_partKronecker_coloredTupleProd_ncPairing`,
  `CStarAlgebra.sum_partKronecker_coloredTupleProd_matching_comm`,
  `CStarAlgebra.sum_partKronecker_coloredTupleProd_pairing_comm`: pairing categories and sphere
  pair-contraction identities.
- `CStarAlgebra.ClassicalUnitaryWoronowicz`, `CStarAlgebra.ClassicalOrthogonalWoronowicz`,
  `CStarAlgebra.partVector_mem_fixedSpace_freeUnitary`,
  `CStarAlgebra.partVector_mem_fixedSpace_freeOrthogonal`,
  `CStarAlgebra.partVector_mem_fixedSpace_classicalUnitary`,
  `CStarAlgebra.partVector_mem_fixedSpace_classicalOrthogonal`: fixed-vector invariance for the four
  basic rotation quantum groups.
- `CStarAlgebra.isEasy_classicalOrthogonal`, `CStarAlgebra.isEasy_classicalUnitary`,
  `CStarAlgebra.isEasy_freeOrthogonal`, `CStarAlgebra.isEasy_freeUnitary`: Tannakian easiness
  theorems for `O_N`, `U_N`, `O_N^+`, and `U_N^+` proved under standard Lean axioms.
-/

@[expose] public section

open Finset Function Set PaperLib
open scoped CStarAlgebra InnerProductSpace Matrix

namespace CStarAlgebra

universe u

/-! ### 1. Partition Kronecker vectors, join-Gram matrices, and Quantum Weingarten Formula -/

section WeingartenCalculus

/-- Finite set partitions of `{0, …, k - 1}` (`Finset.univ : Finset (Fin k)`). -/
abbrev PartUniv (k : ℕ) : Type :=
  Finpartition (Finset.univ : Finset (Fin k))

/-- Partition Kronecker indicator `δ_π(i) ∈ {0, 1}` in `ℂ` of `π : PartUniv k` at a tuple
`i : Fin k → α` over any alphabet `α`. -/
noncomputable def partKronecker {k : ℕ} {α : Type*} (π : PartUniv k) (i : Fin k → α) : ℂ :=
  Setoid.kroneckerDelta π.toSetoid (fun a : ↥(Finset.univ : Finset (Fin k)) ↦ i a.1)

theorem partKronecker_eq_ite {k : ℕ} {α : Type*} [DecidableEq α] (π : PartUniv k)
    (i : Fin k → α) :
    partKronecker π i = if ∀ a b : Fin k, π.SameBlock a b → i a = i b then 1 else 0 := by
  classical
  rw [partKronecker, Setoid.kroneckerDelta_def]
  have hiff : (π.toSetoid ≤ Setoid.ker fun a : ↥(Finset.univ : Finset (Fin k)) ↦ i a.1) ↔
      ∀ a b : Fin k, π.SameBlock a b → i a = i b :=
    ⟨fun h a b hab ↦ @h ⟨a, mem_univ a⟩ ⟨b, mem_univ b⟩ hab,
      fun h a b hab ↦ h a.1 b.1 hab⟩
  exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
theorem partKronecker_const {k : ℕ} {α : Type*} (π : PartUniv k) (c : α) :
    partKronecker π (fun _ : Fin k ↦ c) = 1 :=
  Setoid.kroneckerDelta_of_le_ker fun _ _ _ ↦ rfl

@[simp]
theorem star_partKronecker {k : ℕ} {α : Type*} (π : PartUniv k) (i : Fin k → α) :
    star (partKronecker π i) = partKronecker π i := by
  classical
  rw [partKronecker, Setoid.kroneckerDelta_def]
  split_ifs <;> simp

/-- Partition Kronecker vector `ξ_π ∈ EuclideanSpace ℂ (Fin k → Fin N)` with coordinates
`(ξ_π)_i = δ_π(i)`. -/
noncomputable def partVector (N : ℕ) {k : ℕ} (π : PartUniv k) :
    EuclideanSpace ℂ (Fin k → Fin N) :=
  WithLp.toLp 2 (fun i : Fin k → Fin N ↦ partKronecker π i)

@[simp]
theorem partVector_apply (N : ℕ) {k : ℕ} (π : PartUniv k) (i : Fin k → Fin N) :
    partVector N π i = partKronecker π i :=
  rfl

/-- Inner-product formula `⟪ξ_π, ξ_σ⟫_ℂ = N^{|π ⊔ σ|}` on `EuclideanSpace ℂ (Fin k → Fin N)`. -/
theorem inner_partVector (N : ℕ) {k : ℕ} (π σ : PartUniv k) :
    ⟪partVector N π, partVector N σ⟫_ℂ = (N : ℂ) ^ #(π ⊔ σ).parts := by
  let U := (Finset.univ : Finset (Fin k))
  let e : (Fin k → Fin N) ≃ (↥U → Fin N) :=
    { toFun := fun i a ↦ i a.1
      invFun := fun f r ↦ f ⟨r, mem_univ r⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [PiLp.inner_apply]
  have hsum : (∑ i : Fin k → Fin N, ⟪partVector N π i, partVector N σ i⟫_ℂ) =
      ∑ f : ↥U → Fin N, Setoid.kroneckerDelta (R := ℂ) π.toSetoid f *
        Setoid.kroneckerDelta (R := ℂ) σ.toSetoid f := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply', ← Complex.star_def, partVector_apply, partVector_apply,
      star_partKronecker]
    rfl
  rw [hsum, Setoid.sum_kroneckerDelta_mul, Setoid.gramMatrix_apply, Fintype.card_fin,
    ← Finpartition.toSetoid_sup, ← Setoid.numClasses_def, Finpartition.numClasses_toSetoid]

/-- Partition join-Gram matrix `G_{k,N}(S)_{π, σ} = N^{|π ⊔ σ|}` indexed by
`S : Finset (PartUniv k)`. -/
noncomputable def partGramMatrix (N : ℕ) {k : ℕ} (S : Finset (PartUniv k)) :
    Matrix S S ℂ :=
  Matrix.of fun π σ ↦ (N : ℂ) ^ #(π.1 ⊔ σ.1).parts

@[simp]
theorem partGramMatrix_apply (N : ℕ) {k : ℕ} (S : Finset (PartUniv k)) (π σ : S) :
    partGramMatrix N S π σ = (N : ℂ) ^ #(π.1 ⊔ σ.1).parts :=
  rfl

/-- Synthesis operator `T_S : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)` sending
`w ↦ ∑_{π ∈ S} w_π ξ_π`. -/
noncomputable def partSpanCLM (N : ℕ) {k : ℕ} (S : Finset (PartUniv k)) :
    EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N) :=
  WoronowiczAlgebra.scalarMatrixCLM (Matrix.of fun i (π : S) ↦ partKronecker π.1 i)

@[simp]
theorem partSpanCLM_single (N : ℕ) {k : ℕ} (S : Finset (PartUniv k)) (π : S) :
    partSpanCLM N S (EuclideanSpace.single π (1 : ℂ)) = partVector N π.1 := by
  ext i
  rw [partSpanCLM, WoronowiczAlgebra.scalarMatrixCLM_apply, Fintype.sum_eq_single π]
  · simp [partVector_apply]
  · intro σ hσ
    have h0 : (EuclideanSpace.single π (1 : ℂ)) σ = 0 := by
      simp [hσ]
    rw [Matrix.of_apply, h0, mul_zero]

theorem range_partSpanCLM (N : ℕ) {k : ℕ} (S : Finset (PartUniv k)) :
    LinearMap.range (partSpanCLM N S).toLinearMap =
      Submodule.span ℂ (partVector N '' (S : Set (PartUniv k))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    have hw : w = ∑ π : S, w π • EuclideanSpace.single π (1 : ℂ) := by
      ext σ
      have hsum := map_sum (WithLp.linearEquiv 2 ℂ (S → ℂ))
        (fun π : S ↦ w π • EuclideanSpace.single π (1 : ℂ)) Finset.univ
      change w σ = (WithLp.linearEquiv 2 ℂ (S → ℂ)
        (∑ π : S, w π • EuclideanSpace.single π (1 : ℂ))) σ
      rw [hsum, Finset.sum_apply]
      simp [Pi.single_apply]
    change partSpanCLM N S w ∈ _
    rw [hw, map_sum]
    refine Submodule.sum_mem _ fun π _ ↦ ?_
    rw [map_smul, partSpanCLM_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨π.1, π.2, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨π, hπ, rfl⟩
    exact ⟨EuclideanSpace.single ⟨π, hπ⟩ (1 : ℂ), partSpanCLM_single N S ⟨π, hπ⟩⟩

@[simp]
theorem adjoint_partSpanCLM_apply (N : ℕ) {k : ℕ} (S : Finset (PartUniv k))
    (ξ : EuclideanSpace ℂ (Fin k → Fin N)) (π : S) :
    (partSpanCLM N S).adjoint ξ π = ⟪partVector N π.1, ξ⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right (partSpanCLM N S)
    (EuclideanSpace.single π (1 : ℂ)) ξ
  rw [partSpanCLM_single, EuclideanSpace.inner_single_left, map_one, one_mul] at h
  exact h

theorem adjoint_comp_partSpanCLM (N : ℕ) {k : ℕ} (S : Finset (PartUniv k)) :
    (partSpanCLM N S).adjoint.comp (partSpanCLM N S) =
      WoronowiczAlgebra.scalarMatrixCLM (partGramMatrix N S) := by
  rw [← WoronowiczAlgebra.scalarMatrixCLM_clmToMatrix
    ((partSpanCLM N S).adjoint.comp (partSpanCLM N S))]
  congr 1
  ext π σ
  simp only [WoronowiczAlgebra.clmToMatrix_apply, ContinuousLinearMap.comp_apply,
    partSpanCLM_single, adjoint_partSpanCLM_apply, inner_partVector, partGramMatrix_apply]

private lemma ker_adjoint_comp_eq_ker {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (T : H₁ →L[ℂ] H₂) :
    LinearMap.ker (T.adjoint.comp T).toLinearMap = LinearMap.ker T.toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hin : ⟪T x, T x⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right]
  exact inner_self_eq_zero.mp hin

/-- Linear automorphism of `(ker T_S)ᗮ` induced by the Gram operator `T_S† ∘ T_S`. -/
noncomputable def gramOrthEquiv (N : ℕ) {k : ℕ} (S : Finset (PartUniv k)) :
    (LinearMap.ker (partSpanCLM N S).toLinearMap)ᗮ ≃ₗ[ℂ]
      (LinearMap.ker (partSpanCLM N S).toLinearMap)ᗮ :=
  let T := partSpanCLM N S
  let G := T.adjoint.comp T
  let K := LinearMap.ker T.toLinearMap
  have hGK : ∀ u ∈ Kᗮ, G u ∈ Kᗮ := fun u _ v hv ↦ by
    change ⟪v, T.adjoint (T u)⟫_ℂ = 0
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hv0 : T v = 0 := hv
    rw [hv0, inner_zero_left]
  let gRes : Kᗮ →ₗ[ℂ] Kᗮ :=
    { toFun := fun u ↦ ⟨G u.1, hGK u.1 u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add G u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul G c u.1) }
  have hinj : Injective gRes := fun u v huv ↦ by
    have hdiff : G (u.1 - v.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val huv
    have hmemK : u.1 - v.1 ∈ K := by
      change u.1 - v.1 ∈ LinearMap.ker T.toLinearMap
      rw [← ker_adjoint_comp_eq_ker T]
      exact hdiff
    have hmemPerp : u.1 - v.1 ∈ Kᗮ := Kᗮ.sub_mem u.2 v.2
    have h0 : u.1 - v.1 = 0 := inner_self_eq_zero.mp (hmemPerp (u.1 - v.1) hmemK)
    exact Subtype.ext (sub_eq_zero.mp h0)
  LinearEquiv.ofBijective gRes ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma gramOrthEquiv_apply_coe (N : ℕ) {k : ℕ} (S : Finset (PartUniv k))
    (u : (LinearMap.ker (partSpanCLM N S).toLinearMap)ᗮ) :
    ((gramOrthEquiv N S u : (LinearMap.ker (partSpanCLM N S).toLinearMap)ᗮ) :
        EuclideanSpace ℂ S) =
      ((partSpanCLM N S).adjoint.comp (partSpanCLM N S)) u.1 :=
  rfl

/-- Moore–Penrose pseudoinverse operator `W_S : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S` of the
Gram operator `T_S† ∘ T_S`. -/
noncomputable def weingartenOp (N : ℕ) {k : ℕ} (S : Finset (PartUniv k)) :
    EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  let K := LinearMap.ker (partSpanCLM N S).toLinearMap
  LinearMap.toContinuousLinearMap
    (Kᗮ.subtype.comp ((gramOrthEquiv N S).symm.toLinearMap.comp
      Kᗮ.orthogonalProjectionOnto.toLinearMap))

private lemma gram_weingartenOp_of_mem_orth (N : ℕ) {k : ℕ} (S : Finset (PartUniv k))
    {x : EuclideanSpace ℂ S} (hx : x ∈ (LinearMap.ker (partSpanCLM N S).toLinearMap)ᗮ) :
    ((partSpanCLM N S).adjoint.comp (partSpanCLM N S)) (weingartenOp N S x) = x := by
  let K := LinearMap.ker (partSpanCLM N S).toLinearMap
  have hproj : Kᗮ.orthogonalProjectionOnto x = ⟨x, hx⟩ := by
    apply Subtype.ext
    change Kᗮ.starProjection x = x
    exact Submodule.starProjection_eq_self_iff.mpr hx
  have hw : weingartenOp N S x = ((gramOrthEquiv N S).symm ⟨x, hx⟩ : Kᗮ) := by
    change ((gramOrthEquiv N S).symm (Kᗮ.orthogonalProjectionOnto x) : Kᗮ).1 = _
    rw [hproj]
  rw [hw, ← gramOrthEquiv_apply_coe N S ((gramOrthEquiv N S).symm ⟨x, hx⟩),
    LinearEquiv.apply_symm_apply]

/-- **Weingarten Matrix** `W_{k,N}(S) ∈ M_S(ℂ)` defined as the standard-basis matrix of the
Moore–Penrose pseudoinverse `weingartenOp N S` (agreeing with `(partGramMatrix N S)⁻¹` whenever
`partGramMatrix N S` is invertible). -/
noncomputable def weingartenMatrix (N : ℕ) {k : ℕ} (S : Finset (PartUniv k)) :
    Matrix S S ℂ :=
  WoronowiczAlgebra.clmToMatrix (weingartenOp N S)

/-- Unconditional Moore–Penrose projection identity:
`T_S ∘ W_S ∘ T_S†` equals the orthogonal projection onto `span {ξ_π | π ∈ S}`. -/
theorem partSpanCLM_comp_weingartenOp_comp_adjoint (N : ℕ) {k : ℕ} (S : Finset (PartUniv k)) :
    (partSpanCLM N S).comp ((weingartenOp N S).comp (partSpanCLM N S).adjoint) =
      (Submodule.span ℂ (partVector N '' (S : Set (PartUniv k)))).starProjection := by
  let T := partSpanCLM N S
  let K := LinearMap.ker T.toLinearMap
  let R := LinearMap.range T.toLinearMap
  have hR : Submodule.span ℂ (partVector N '' (S : Set (PartUniv k))) = R :=
    (range_partSpanCLM N S).symm
  rw [hR]
  apply ContinuousLinearMap.ext
  intro y
  have hy_perp : T.adjoint y ∈ Kᗮ := fun v hv ↦ by
    change ⟪v, T.adjoint y⟫_ℂ = 0
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hv0 : T v = 0 := hv
    rw [hv0, inner_zero_left]
  have hGW : (T.adjoint.comp T) (weingartenOp N S (T.adjoint y)) = T.adjoint y :=
    gram_weingartenOp_of_mem_orth N S hy_perp
  let p := T (weingartenOp N S (T.adjoint y))
  have hp_mem : p ∈ R := ⟨weingartenOp N S (T.adjoint y), rfl⟩
  have hsub_perp : y - p ∈ Rᗮ := by
    rintro _ ⟨x, rfl⟩
    change ⟪T x, y - p⟫_ℂ = 0
    have hTp : T.adjoint p = (T.adjoint.comp T) (weingartenOp N S (T.adjoint y)) := rfl
    rw [← ContinuousLinearMap.adjoint_inner_right, map_sub, hTp, hGW, sub_self, inner_zero_right]
  have hy_eq : y = p + (y - p) := (add_sub_cancel p y).symm
  change p = R.starProjection y
  have hp_proj : R.starProjection p = p := Submodule.starProjection_eq_self_iff.mpr hp_mem
  have hq_proj : R.starProjection (y - p) = 0 := by
    rw [Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hsub_perp, ZeroMemClass.coe_zero]
  conv_rhs => rw [hy_eq, map_add, hp_proj, hq_proj, add_zero]

/-- Equality `weingartenMatrix N S = (partGramMatrix N S)⁻¹` whenever `partGramMatrix N S` has
invertible determinant. -/
theorem weingartenMatrix_eq_inv_of_isUnit_det {N k : ℕ} {S : Finset (PartUniv k)}
    (hdet : IsUnit (partGramMatrix N S).det) :
    weingartenMatrix N S = (partGramMatrix N S)⁻¹ := by
  let T := partSpanCLM N S
  let G := T.adjoint.comp T
  let K := LinearMap.ker T.toLinearMap
  have hG_mat : WoronowiczAlgebra.clmToMatrix G = partGramMatrix N S := by
    change WoronowiczAlgebra.clmToMatrix ((partSpanCLM N S).adjoint.comp (partSpanCLM N S)) = _
    rw [adjoint_comp_partSpanCLM, WoronowiczAlgebra.clmToMatrix_scalarMatrixCLM]
  have hinv_mul : (partGramMatrix N S)⁻¹ * partGramMatrix N S = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hK_bot : K = ⊥ := by
    change LinearMap.ker T.toLinearMap = ⊥
    rw [← ker_adjoint_comp_eq_ker T, eq_bot_iff]
    intro x hx
    have hGx : G x = 0 := hx
    have hmat0 : WoronowiczAlgebra.scalarMatrixCLM (partGramMatrix N S) x = 0 := by
      rw [← adjoint_comp_partSpanCLM]; exact hGx
    have hx_eq : WoronowiczAlgebra.scalarMatrixCLM
        ((partGramMatrix N S)⁻¹ * partGramMatrix N S) x = 0 := by
      rw [WoronowiczAlgebra.scalarMatrixCLM_mul, ContinuousLinearMap.comp_apply, hmat0, map_zero]
    rw [hinv_mul, WoronowiczAlgebra.scalarMatrixCLM_one, ContinuousLinearMap.id_apply] at hx_eq
    exact hx_eq
  have hKperp_top : Kᗮ = ⊤ := by
    rw [hK_bot, Submodule.bot_orthogonal_eq_top]
  have hGW_id : G.comp (weingartenOp N S) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ S) := by
    apply ContinuousLinearMap.ext
    intro y
    have hy_perp : y ∈ Kᗮ := hKperp_top ▸ Submodule.mem_top
    exact gram_weingartenOp_of_mem_orth N S hy_perp
  have hprod : partGramMatrix N S * weingartenMatrix N S = 1 := by
    rw [← hG_mat, weingartenMatrix, ← WoronowiczAlgebra.clmToMatrix_comp, hGW_id,
      WoronowiczAlgebra.clmToMatrix_id]
  calc weingartenMatrix N S
      = ((partGramMatrix N S)⁻¹ * partGramMatrix N S) * weingartenMatrix N S := by
          rw [hinv_mul, Matrix.one_mul]
    _ = (partGramMatrix N S)⁻¹ * (partGramMatrix N S * weingartenMatrix N S) := by
          rw [Matrix.mul_assoc]
    _ = (partGramMatrix N S)⁻¹ := by
          rw [hprod, Matrix.mul_one]

/-- Matrix-element formula for the orthogonal projection onto `span {ξ_π | π ∈ S}`. -/
theorem starProjection_partVector_span_single (N : ℕ) {k : ℕ} (S : Finset (PartUniv k))
    (i j : Fin k → Fin N) :
    ⟪EuclideanSpace.single i (1 : ℂ),
        (Submodule.span ℂ (partVector N '' (S : Set (PartUniv k)))).starProjection
          (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
      ∑ π : S, ∑ σ : S, partKronecker π.1 i * partKronecker σ.1 j * weingartenMatrix N S π σ := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  have hproj := congrArg
    (fun L : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N) ↦
      L (EuclideanSpace.single j (1 : ℂ)) i)
    (partSpanCLM_comp_weingartenOp_comp_adjoint N S).symm
  rw [hproj]
  dsimp only [ContinuousLinearMap.comp_apply]
  have hadj : (partSpanCLM N S).adjoint (EuclideanSpace.single j (1 : ℂ)) =
      WithLp.toLp 2 (fun σ : S ↦ partKronecker σ.1 j) := by
    ext σ
    rw [adjoint_partSpanCLM_apply, EuclideanSpace.inner_single_right, partVector_apply]
    change 1 * star (partKronecker σ.1 j) = partKronecker σ.1 j
    rw [star_partKronecker, one_mul]
  have hw : weingartenOp N S = WoronowiczAlgebra.scalarMatrixCLM (weingartenMatrix N S) :=
    (WoronowiczAlgebra.scalarMatrixCLM_clmToMatrix _).symm
  rw [hadj, hw, partSpanCLM, WoronowiczAlgebra.scalarMatrixCLM_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [WoronowiczAlgebra.scalarMatrixCLM_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

namespace WoronowiczAlgebra

/-- **Banica–Speicher Easiness**: a Woronowicz algebra `W` of matrix size `N` is **easy** with
respect to an assignment `D : (k : ℕ) → (Fin k → Bool) → Finset (PartUniv k)` of partition families
if for every `k` and coloring `c`, the fixed-vector space `W.fixedSpace (W.coloredTensorCorep c)`
equals the linear span of `{partVector N π | π ∈ D k c}`. -/
def IsEasy {N : ℕ} (W : WoronowiczAlgebra.{u} N)
    (D : (k : ℕ) → (Fin k → Bool) → Finset (PartUniv k)) : Prop :=
  ∀ (k : ℕ) (c : Fin k → Bool),
    W.fixedSpace (W.coloredTensorCorep c) =
      Submodule.span ℂ (partVector N '' (D k c : Set (PartUniv k)))

/-- **Quantum Weingarten Formula (Unconditional)**: for any easy Woronowicz algebra `W` with
partition category `D`, every Haar moment of colored matrix coordinates evaluates to the Weingarten
sum over `π, σ ∈ D k c`. -/
theorem quantum_weingarten_formula {N : ℕ} {W : WoronowiczAlgebra.{u} N}
    {D : (k : ℕ) → (Fin k → Bool) → Finset (PartUniv k)} (hEasy : W.IsEasy D)
    {k : ℕ} (c : Fin k → Bool) (i j : Fin k → Fin N) :
    W.haarState (W.coloredProd c i j) =
      ∑ π : D k c, ∑ σ : D k c,
        partKronecker π.1 i * partKronecker σ.1 j * weingartenMatrix N (D k c) π σ := by
  have hcorep := W.haarState_corep_eq_inner_starProjection
    (W.isCorepresentation_coloredTensorCorep c) i j
  have hlhs : W.coloredTensorCorep c i j = W.coloredProd c i j := rfl
  rw [← hlhs, hcorep, hEasy k c, starProjection_partVector_span_single]

/-- **Quantum Weingarten Formula (Invertible Gram Matrix Form)**: when `partGramMatrix N (D k c)` is
invertible (`IsUnit det`), `W_{k,N}` equals `(partGramMatrix N (D k c))⁻¹`. -/
theorem quantum_weingarten_formula_inv {N : ℕ} {W : WoronowiczAlgebra.{u} N}
    {D : (k : ℕ) → (Fin k → Bool) → Finset (PartUniv k)} (hEasy : W.IsEasy D)
    {k : ℕ} (c : Fin k → Bool)
    (hdet : IsUnit (partGramMatrix N (D k c)).det) (i j : Fin k → Fin N) :
    W.haarState (W.coloredProd c i j) =
      ∑ π : D k c, ∑ σ : D k c,
        partKronecker π.1 i * partKronecker σ.1 j * (partGramMatrix N (D k c))⁻¹ π σ := by
  rw [W.quantum_weingarten_formula hEasy c i j, weingartenMatrix_eq_inv_of_isUnit_det hdet]

end WoronowiczAlgebra

end WeingartenCalculus

/-! ### 2. Pairing categories, pair-contraction identities, and fixed-vector invariance -/

section PairContractions

/-- All pair partitions `𝒫₂(k)` (partition category of `O_N`). -/
def brauerPairings (k : ℕ) (_ : Fin k → Bool) : Finset (PartUniv k) :=
  Finset.univ.filter fun π : PartUniv k ↦ π.IsPairing

/-- Color-alternating (matching / walled-Brauer) pair partitions `𝒫₂(k, c)` (partition category of
`U_N`). -/
def matchingPairings (k : ℕ) (c : Fin k → Bool) : Finset (PartUniv k) :=
  Finset.univ.filter fun π : PartUniv k ↦ π.IsBipartitePairing c

/-- Noncrossing pair partitions `NC₂(k)` (partition category of `O_N^+`). -/
def ncPairings (k : ℕ) (_ : Fin k → Bool) : Finset (PartUniv k) :=
  Finset.univ.filter fun π : PartUniv k ↦ π.IsNoncrossing ∧ π.IsPairing

/-- Noncrossing color-alternating pair partitions `NC₂(k, c)` (partition category of `U_N^+`). -/
def ncMatchingPairings (k : ℕ) (c : Fin k → Bool) : Finset (PartUniv k) :=
  Finset.univ.filter fun π : PartUniv k ↦ π.IsNoncrossing ∧ π.IsBipartitePairing c

/-- Ordered noncommutative product `g 0 * g 1 * ⋯ * g (k - 1)` in a monoid `B`. -/
def finOrderedProd {B : Type*} [Monoid B] : {k : ℕ} → (Fin k → B) → B
  | 0, _ => 1
  | _ + 1, g => g 0 * finOrderedProd (g ∘ Fin.succ)

@[simp]
theorem finOrderedProd_zero {B : Type*} [Monoid B] (g : Fin 0 → B) :
    finOrderedProd g = 1 :=
  rfl

@[simp]
theorem finOrderedProd_succ {B : Type*} [Monoid B] {k : ℕ} (g : Fin (k + 1) → B) :
    finOrderedProd g = g 0 * finOrderedProd (g ∘ Fin.succ) :=
  rfl

theorem finOrderedProd_eq_prod_of_comm {B : Type*} [CommMonoid B] {k : ℕ} (g : Fin k → B) :
    finOrderedProd g = ∏ t : Fin k, g t := by
  induction k with
  | zero => simp
  | succ k ih => rw [finOrderedProd_succ, Fin.prod_univ_succ, ih]; rfl

theorem WoronowiczAlgebra.coloredProd_eq_finOrderedProd {N : ℕ} (W : WoronowiczAlgebra.{u} N)
    {k : ℕ} (c : Fin k → Bool) (i j : Fin k → Fin N) :
    W.coloredProd c i j = finOrderedProd (fun t ↦ W.coloredCoord (c t) (i t) (j t)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [WoronowiczAlgebra.coloredProd_succ, finOrderedProd_succ, ih]
    rfl

/-- Ordered colored monomial `x_{j_0}^{c_0} ⋯ x_{j_{k-1}}^{c_{k-1}}` of a tuple `x : Fin N → B` in
a `*`-monoid `B`, with `false ↦ x_r` and `true ↦ star (x_r)`. -/
def coloredTupleProd {B : Type*} [Monoid B] [Star B] {k N : ℕ}
    (c : Fin k → Bool) (x : Fin N → B) (j : Fin k → Fin N) : B :=
  finOrderedProd (fun t : Fin k ↦ if c t then star (x (j t)) else x (j t))

@[simp]
theorem coloredTupleProd_zero {B : Type*} [Monoid B] [Star B] {N : ℕ}
    (c : Fin 0 → Bool) (x : Fin N → B) (j : Fin 0 → Fin N) :
    coloredTupleProd c x j = 1 :=
  rfl

@[simp]
theorem coloredTupleProd_succ {B : Type*} [Monoid B] [Star B] {k N : ℕ}
    (c : Fin (k + 1) → Bool) (x : Fin N → B) (j : Fin (k + 1) → Fin N) :
    coloredTupleProd c x j =
      (if c 0 then star (x (j 0)) else x (j 0)) *
        coloredTupleProd (c ∘ Fin.succ) x (j ∘ Fin.succ) :=
  rfl

/-! #### Noncrossing pair contraction via adjacent-pair deletion -/

private def skipAdj' : {m : ℕ} → Fin (m + 1) → Fin m → Fin (m + 2)
  | 0, _, r => Fin.elim0 r
  | _ + 1, p, r =>
    Fin.cases (fun t ↦ t.succ.succ)
      (fun q ↦ Fin.cons 0 (fun t ↦ (skipAdj' q t).succ)) p r

private lemma val_skipAdj' {m : ℕ} (p : Fin (m + 1)) (r : Fin m) :
    (skipAdj' p r).val = if r.val < p.val then r.val else r.val + 2 := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · simp [skipAdj']
    · refine Fin.cases ?_ (fun t ↦ ?_) r
      · simp [skipAdj']
      · simp only [skipAdj', Fin.cases_succ, Fin.cons_succ, Fin.val_succ, ih q t]
        split_ifs with h₁ h₂ <;> omega

private lemma strictMono_skipAdj' {m : ℕ} (p : Fin (m + 1)) : StrictMono (skipAdj' p) := by
  intro r₁ r₂ hlt
  rw [Fin.lt_def, val_skipAdj', val_skipAdj']
  have hlt' : r₁.val < r₂.val := hlt
  split_ifs <;> omega

private lemma skipAdj'_ne_castSucc {m : ℕ} (p : Fin (m + 1)) (r : Fin m) :
    skipAdj' p r ≠ p.castSucc := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_skipAdj', Fin.val_castSucc] at hv
  split_ifs at hv <;> omega

private lemma skipAdj'_ne_succ {m : ℕ} (p : Fin (m + 1)) (r : Fin m) :
    skipAdj' p r ≠ p.succ := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_skipAdj', Fin.val_succ] at hv
  split_ifs at hv <;> omega

private lemma exists_skipAdj'_of_ne {m : ℕ} (p : Fin (m + 1)) {x : Fin (m + 2)}
    (hx₁ : x ≠ p.castSucc) (hx₂ : x ≠ p.succ) :
    ∃ r : Fin m, skipAdj' p r = x := by
  have hv₁ : x.val ≠ p.val := fun h ↦ hx₁ (Fin.ext h)
  have hv₂ : x.val ≠ p.val + 1 := fun h ↦ hx₂ (Fin.ext h)
  by_cases hlt : x.val < p.val
  · refine ⟨⟨x.val, by omega⟩, Fin.ext ?_⟩
    rw [val_skipAdj']; simp [hlt]
  · refine ⟨⟨x.val - 2, by omega⟩, Fin.ext ?_⟩
    rw [val_skipAdj']
    have hge : ¬ (x.val - 2 < p.val) := by omega
    simp only [hge, ↓reduceIte]
    omega

private def extendAdj' {α : Type*} :
    {m : ℕ} → Fin (m + 1) → (Fin m → α) → α → (Fin (m + 2) → α)
  | 0, _, _, r => fun _ ↦ r
  | _ + 1, p, j', r =>
    Fin.cases (Fin.cons r (Fin.cons r j'))
      (fun q ↦ Fin.cons (j' 0) (extendAdj' q (j' ∘ Fin.succ) r)) p

private lemma extendAdj'_castSucc {α : Type*} {m : ℕ} (p : Fin (m + 1))
    (j' : Fin m → α) (r : α) :
    extendAdj' p j' r p.castSucc = r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · rfl
    · simp only [extendAdj', Fin.cases_succ, Fin.castSucc_succ, Fin.cons_succ]
      exact ih q (j' ∘ Fin.succ)

private lemma extendAdj'_succ {α : Type*} {m : ℕ} (p : Fin (m + 1))
    (j' : Fin m → α) (r : α) :
    extendAdj' p j' r p.succ = r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · rfl
    · simp only [extendAdj', Fin.cases_succ, Fin.cons_succ]
      exact ih q (j' ∘ Fin.succ)

private lemma extendAdj'_skipAdj' {α : Type*} {m : ℕ} (p : Fin (m + 1))
    (j' : Fin m → α) (r : α) (t : Fin m) :
    extendAdj' p j' r (skipAdj' p t) = j' t := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · rfl
    · refine Fin.cases ?_ (fun s ↦ ?_) t
      · rfl
      · simp only [skipAdj', extendAdj', Fin.cases_succ, Fin.cons_succ]
        exact ih q (j' ∘ Fin.succ) s

private lemma extendAdj'_comp_eq {α : Type*} {m : ℕ} (p : Fin (m + 1))
    {j : Fin (m + 2) → α} (hj : j p.castSucc = j p.succ) :
    extendAdj' p (j ∘ skipAdj' p) (j p.castSucc) = j := by
  funext x
  by_cases hx₁ : x = p.castSucc
  · subst hx₁; exact extendAdj'_castSucc p _ _
  · by_cases hx₂ : x = p.succ
    · subst hx₂; rw [extendAdj'_succ, hj]
    · obtain ⟨t, rfl⟩ := exists_skipAdj'_of_ne p hx₁ hx₂
      exact extendAdj'_skipAdj' p _ _ t

private lemma sum_finOrderedProd_extendAdj' {B : Type*} [Ring B] [Algebra ℂ B]
    {m N : ℕ} (p : Fin (m + 1)) (F : Fin (m + 2) → Fin N → B) (z : ℂ)
    (hpair : ∑ r : Fin N, F p.castSucc r * F p.succ r = z • (1 : B))
    (j' : Fin m → Fin N) :
    (∑ r : Fin N, finOrderedProd (fun t ↦ F t (extendAdj' p j' r t))) =
      z • finOrderedProd (fun t ↦ F (skipAdj' p t) (j' t)) := by
  induction m with
  | zero =>
    have hp : p = 0 := Fin.eq_zero p
    subst hp
    simp only [finOrderedProd_succ, finOrderedProd_zero, mul_one] at hpair ⊢
    simpa [extendAdj'] using hpair
  | succ m ih =>
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · have hterm (r : Fin N) :
          finOrderedProd (fun t ↦ F t (extendAdj' 0 j' r t)) =
            (F 0 r * F 1 r) * finOrderedProd (fun t ↦ F (skipAdj' 0 t) (j' t)) := by
        rw [finOrderedProd_succ, finOrderedProd_succ, mul_assoc]
        rfl
      have hpair' : ∑ r : Fin N, F 0 r * F 1 r = z • (1 : B) := by simpa using hpair
      simp_rw [hterm, ← Finset.sum_mul]
      rw [hpair', smul_mul_assoc, one_mul]
    · have hterm (r : Fin N) :
          finOrderedProd (fun t ↦ F t (extendAdj' q.succ j' r t)) =
            F 0 (j' 0) *
              finOrderedProd (fun t ↦ F t.succ (extendAdj' q (j' ∘ Fin.succ) r t)) := by
        rw [finOrderedProd_succ]
        rfl
      simp_rw [hterm, ← Finset.mul_sum]
      have hsub := ih q (fun t r ↦ F t.succ r) (by simpa using hpair) (j' ∘ Fin.succ)
      rw [hsub, mul_smul_comm]
      rfl

private noncomputable def pullSkipAdj {m : ℕ} (p : Fin (m + 1)) (π : PartUniv (m + 2))
    (_ : {p.castSucc, p.succ} ∈ π.parts) : PartUniv m :=
  Finpartition.ofSubtypeSetoid Finset.univ
    { r := fun a b ↦ π.SameBlock (skipAdj' p a.1) (skipAdj' p b.1)
      iseqv := ⟨fun _ ↦ π.sameBlock_refl (mem_univ _), fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }

private lemma sameBlock_pullSkipAdj_iff {m : ℕ} (p : Fin (m + 1)) (π : PartUniv (m + 2))
    (hpair : {p.castSucc, p.succ} ∈ π.parts) (a b : Fin m) :
    (pullSkipAdj p π hpair).SameBlock a b ↔ π.SameBlock (skipAdj' p a) (skipAdj' p b) :=
  Finpartition.sameBlock_ofSubtypeSetoid_iff (a := ⟨a, mem_univ a⟩) (b := ⟨b, mem_univ b⟩)

private lemma isNoncrossing_pullSkipAdj {m : ℕ} (p : Fin (m + 1)) {π : PartUniv (m + 2)}
    (hnc : π.IsNoncrossing) (hpair : {p.castSucc, p.succ} ∈ π.parts) :
    (pullSkipAdj p π hpair).IsNoncrossing := by
  rw [Finpartition.isNoncrossing_iff_sameBlock] at hnc ⊢
  intro a _ b _ c _ d _ hab hbc hcd hac hbd
  rw [sameBlock_pullSkipAdj_iff] at hac hbd ⊢
  exact hnc _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
    (strictMono_skipAdj' p hab) (strictMono_skipAdj' p hbc) (strictMono_skipAdj' p hcd) hac hbd

private lemma not_sameBlock_skipAdj'_adj {m : ℕ} (p : Fin (m + 1)) {π : PartUniv (m + 2)}
    (hpair : {p.castSucc, p.succ} ∈ π.parts) (a : Fin m) :
    ¬ π.SameBlock (skipAdj' p a) p.castSucc ∧ ¬ π.SameBlock (skipAdj' p a) p.succ := by
  have hnot_mem : skipAdj' p a ∉ ({p.castSucc, p.succ} : Finset (Fin (m + 2))) := by
    simp [skipAdj'_ne_castSucc, skipAdj'_ne_succ]
  refine ⟨fun h ↦ hnot_mem ?_, fun h ↦ hnot_mem ?_⟩
  · rcases (π.sameBlock_iff _ _).mp h with ⟨B, hB, haB, hpB⟩
    exact (π.eq_of_mem_parts hB hpair hpB (mem_insert_self _ _)) ▸ haB
  · rcases (π.sameBlock_iff _ _).mp h with ⟨B, hB, haB, hpB⟩
    exact (π.eq_of_mem_parts hB hpair hpB (mem_insert_of_mem (mem_singleton_self _))) ▸ haB

private lemma isPairing_pullSkipAdj {m : ℕ} (p : Fin (m + 1)) {π : PartUniv (m + 2)}
    (hP : π.IsPairing) (hpair : {p.castSucc, p.succ} ∈ π.parts) :
    (pullSkipAdj p π hpair).IsPairing := by
  let π' := pullSkipAdj p π hpair
  rw [Finpartition.isPairing_iff]
  intro B' hB'
  obtain ⟨a, haB'⟩ := π'.nonempty_of_mem_parts hB'
  obtain ⟨y, hy_er, hxy⟩ := hP.exists_partner (mem_univ (skipAdj' p a))
  have hy_ne1 : y ≠ p.castSucc := fun h ↦
    (not_sameBlock_skipAdj'_adj p hpair a).1
      ((π.sameBlock_iff _ _).mpr ⟨_, hxy, mem_insert_self _ _,
        h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
  have hy_ne2 : y ≠ p.succ := fun h ↦
    (not_sameBlock_skipAdj'_adj p hpair a).2
      ((π.sameBlock_iff _ _).mpr ⟨_, hxy, mem_insert_self _ _,
        h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
  obtain ⟨b, rfl⟩ := exists_skipAdj'_of_ne p hy_ne1 hy_ne2
  have hab_ne : a ≠ b := fun h ↦ (Finset.mem_erase.mp hy_er).1 (congrArg (skipAdj' p) h.symm)
  have hB'_eq : B' = {a, b} := by
    ext z
    have hzB' : z ∈ B' ↔ π'.SameBlock a z :=
      ⟨fun hz ↦ (π'.sameBlock_iff a z).mpr ⟨B', hB', haB', hz⟩,
        fun h ↦ by
          rcases (π'.sameBlock_iff a z).mp h with ⟨C, hC, haC, hzC⟩
          exact π'.eq_of_mem_parts hB' hC haB' haC ▸ hzC⟩
    rw [hzB', sameBlock_pullSkipAdj_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases (π.sameBlock_iff _ _).mp h with ⟨C, hC, haC, hzC⟩
      have hC_eq : C = {skipAdj' p a, skipAdj' p b} :=
        π.eq_of_mem_parts hC hxy haC (mem_insert_self _ _)
      have hz_mem : skipAdj' p z ∈ ({skipAdj' p a, skipAdj' p b} : Finset _) := hC_eq ▸ hzC
      rcases Finset.mem_insert.mp hz_mem with h1 | h2
      · exact Or.inl ((strictMono_skipAdj' p).injective h1)
      · exact Or.inr ((strictMono_skipAdj' p).injective (Finset.mem_singleton.mp h2))
    · rcases h with rfl | rfl
      · exact π.sameBlock_refl (mem_univ _)
      · exact (π.sameBlock_iff _ _).mpr
          ⟨_, hxy, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
  rw [hB'_eq, Finset.card_pair hab_ne]

private lemma mem_parts_of_mem_pullSkipAdj {m : ℕ} (p : Fin (m + 1)) {π : PartUniv (m + 2)}
    (hP : π.IsPairing) (hpair : {p.castSucc, p.succ} ∈ π.parts)
    {a b : Fin m} (hab : {a, b} ∈ (pullSkipAdj p π hpair).parts) :
    {skipAdj' p a, skipAdj' p b} ∈ π.parts := by
  have hcard : #({a, b} : Finset (Fin m)) = 2 :=
    Finpartition.isPairing_iff.mp (isPairing_pullSkipAdj p hP hpair) {a, b} hab
  have hab_ne : a ≠ b := by rintro rfl; simp at hcard
  have hsame : π.SameBlock (skipAdj' p a) (skipAdj' p b) :=
    (sameBlock_pullSkipAdj_iff p π hpair a b).mp
      (((pullSkipAdj p π hpair).sameBlock_iff a b).mpr
        ⟨{a, b}, hab, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩)
  rcases (π.sameBlock_iff _ _).mp hsame with ⟨C, hC, haC, hbC⟩
  have hcardC : #C = 2 := Finpartition.isPairing_iff.mp hP C hC
  have hne' : skipAdj' p a ≠ skipAdj' p b := fun h ↦ hab_ne ((strictMono_skipAdj' p).injective h)
  have hsub : ({skipAdj' p a, skipAdj' p b} : Finset _) ⊆ C := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact haC
    · exact Finset.mem_singleton.mp hz' ▸ hbC
  have heq : {skipAdj' p a, skipAdj' p b} = C :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardC, Finset.card_pair hne'])
  exact heq.symm ▸ hC

private lemma partKronecker_extendAdj' {m : ℕ} {α : Type*} (p : Fin (m + 1))
    {π : PartUniv (m + 2)} (hpair : {p.castSucc, p.succ} ∈ π.parts)
    (j' : Fin m → α) (r : α) :
    partKronecker π (extendAdj' p j' r) = partKronecker (pullSkipAdj p π hpair) j' := by
  classical
  rw [partKronecker_eq_ite, partKronecker_eq_ite]
  have hiff : (∀ x y : Fin (m + 2), π.SameBlock x y →
        extendAdj' p j' r x = extendAdj' p j' r y) ↔
      ∀ a b : Fin m, (pullSkipAdj p π hpair).SameBlock a b → j' a = j' b := by
    refine ⟨fun h a b hab ↦ ?_, fun h x y hxy ↦ ?_⟩
    · rw [← extendAdj'_skipAdj' p j' r a, ← extendAdj'_skipAdj' p j' r b]
      exact h _ _ ((sameBlock_pullSkipAdj_iff p π hpair a b).mp hab)
    · by_cases hx1 : x = p.castSucc
      · subst hx1
        have hy_mem : y ∈ ({p.castSucc, p.succ} : Finset _) := by
          rcases (π.sameBlock_iff _ _).mp hxy with ⟨B, hB, hxB, hyB⟩
          exact (π.eq_of_mem_parts hB hpair hxB (mem_insert_self _ _)) ▸ hyB
        rcases Finset.mem_insert.mp hy_mem with rfl | hy2
        · rfl
        · rw [Finset.mem_singleton.mp hy2, extendAdj'_castSucc, extendAdj'_succ]
      · by_cases hx2 : x = p.succ
        · subst hx2
          have hy_mem : y ∈ ({p.castSucc, p.succ} : Finset _) := by
            rcases (π.sameBlock_iff _ _).mp hxy with ⟨B, hB, hxB, hyB⟩
            exact (π.eq_of_mem_parts hB hpair hxB
              (mem_insert_of_mem (mem_singleton_self _))) ▸ hyB
          rcases Finset.mem_insert.mp hy_mem with rfl | hy2
          · rw [extendAdj'_succ, extendAdj'_castSucc]
          · rw [Finset.mem_singleton.mp hy2]
        · obtain ⟨a, rfl⟩ := exists_skipAdj'_of_ne p hx1 hx2
          have hy1 : y ≠ p.castSucc := fun hy ↦
            (not_sameBlock_skipAdj'_adj p hpair a).1 (hy ▸ hxy)
          have hy2 : y ≠ p.succ := fun hy ↦
            (not_sameBlock_skipAdj'_adj p hpair a).2 (hy ▸ hxy)
          obtain ⟨b, rfl⟩ := exists_skipAdj'_of_ne p hy1 hy2
          rw [extendAdj'_skipAdj', extendAdj'_skipAdj']
          exact h a b ((sameBlock_pullSkipAdj_iff p π hpair a b).mpr hxy)
  exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma exists_adj_pair_of_nc_pairing {m : ℕ} {π : PartUniv (m + 2)}
    (hnc : π.IsNoncrossing) (hP : π.IsPairing) :
    ∃ p : Fin (m + 1), {p.castSucc, p.succ} ∈ π.parts := by
  obtain ⟨B, hB, h1 | ⟨a, haB, b, hbB, hab, hadj⟩⟩ :=
    hnc.exists_mem_parts_card_eq_one_or_adjacent Finset.univ_nonempty
  · have h2 := Finpartition.isPairing_iff.mp hP B hB
    omega
  · have hb_val : b.val = a.val + 1 := by
      by_contra hne
      have hlt : a.val + 1 < b.val := by
        have : a.val < b.val := hab
        omega
      let z : Fin (m + 2) := ⟨a.val + 1, by omega⟩
      have hz_val : z.val = a.val + 1 := rfl
      rcases hadj z (mem_univ z) with hza | hbz
      · have : z.val ≤ a.val := hza; omega
      · have : b.val ≤ z.val := hbz; omega
    let p : Fin (m + 1) := ⟨a.val, by omega⟩
    have ha_eq : a = p.castSucc := Fin.ext rfl
    have hb_eq : b = p.succ := Fin.ext hb_val
    have hcard : #B = 2 := Finpartition.isPairing_iff.mp hP B hB
    have hsub : ({p.castSucc, p.succ} : Finset (Fin (m + 2))) ⊆ B := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ha_eq ▸ haB
      · exact (Finset.mem_singleton.mp hz').trans hb_eq.symm ▸ hbB
    have hne : p.castSucc ≠ p.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    have heq : {p.castSucc, p.succ} = B :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])
    exact ⟨p, heq.symm ▸ hB⟩

private lemma partKronecker_eq_zero_of_sameBlock_ne {k : ℕ} {β : Type*} {π : PartUniv k}
    {a b : Fin k} (hab : π.SameBlock a b) {j : Fin k → β} (hne : j a ≠ j b) :
    partKronecker π j = 0 := by
  rw [partKronecker, Setoid.kroneckerDelta_of_not_le_ker]
  intro hle
  exact hne (@hle ⟨a, mem_univ a⟩ ⟨b, mem_univ b⟩ hab)

/-- **Unified Noncrossing Pair-Contraction Master Theorem**: in any unital `ℂ`-algebra `B`, if
every pair block `{a, b} ∈ π.parts` (`a < b`) of a noncrossing pairing `π` contracts to
`(if i a = i b then 1 else 0)`, then summing `δ_π(j) • finOrderedProd (F · (j ·))` over
`j : Fin k → Fin N` yields `δ_π(i) • 1`. -/
theorem sum_partKronecker_finOrderedProd_of_nc {B : Type*} [Ring B] [Algebra ℂ B]
    {α : Type*} [DecidableEq α] {k N : ℕ} (F : Fin k → Fin N → B) (i : Fin k → α)
    {π : PartUniv k} (hnc : π.IsNoncrossing) (hP : π.IsPairing)
    (hcon : ∀ a b : Fin k, a < b → {a, b} ∈ π.parts →
      ∑ r : Fin N, F a r * F b r = (if i a = i b then (1 : ℂ) else 0) • (1 : B)) :
    (∑ j : Fin k → Fin N, partKronecker π j • finOrderedProd (fun t ↦ F t (j t))) =
      partKronecker π i • (1 : B) := by
  suffices hmain : ∀ (n : ℕ) (F' : Fin n → Fin N → B) (i' : Fin n → α) (π' : PartUniv n),
      π'.IsNoncrossing → π'.IsPairing →
      (∀ a b : Fin n, a < b → {a, b} ∈ π'.parts →
        ∑ r : Fin N, F' a r * F' b r = (if i' a = i' b then (1 : ℂ) else 0) • (1 : B)) →
      (∑ j : Fin n → Fin N, partKronecker π' j • finOrderedProd (fun t ↦ F' t (j t))) =
        partKronecker π' i' • (1 : B) from
    hmain k F i π hnc hP hcon
  intro n
  refine Nat.strongRecOn n fun n ih F' i' π' hnc' hP' hcon' ↦ ?_
  rcases n with _ | _ | m
  · have huniq : Unique (Fin 0 → Fin N) := ⟨⟨Fin.elim0⟩, fun f ↦ funext fun x ↦ Fin.elim0 x⟩
    rw [Fintype.sum_unique]
    have hk1 : partKronecker π' (default : Fin 0 → Fin N) = 1 :=
      Setoid.kroneckerDelta_of_le_ker fun a ↦ Fin.elim0 a.1
    have hk2 : partKronecker π' i' = 1 :=
      Setoid.kroneckerDelta_of_le_ker fun a ↦ Fin.elim0 a.1
    simp [hk1, hk2]
  · exfalso
    have hev := hP'.even_card
    simp at hev
  · obtain ⟨p, hpair⟩ := exists_adj_pair_of_nc_pairing hnc' hP'
    let π₀ := pullSkipAdj p π' hpair
    have hnc₀ : π₀.IsNoncrossing := isNoncrossing_pullSkipAdj p hnc' hpair
    have hP₀ : π₀.IsPairing := isPairing_pullSkipAdj p hP' hpair
    have hsame_adj : π'.SameBlock p.castSucc p.succ :=
      (π'.sameBlock_iff _ _).mpr
        ⟨_, hpair, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
    let eAdj : (Fin m → Fin N) × Fin N ≃
        {j : Fin (m + 2) → Fin N // j p.castSucc = j p.succ} :=
      { toFun := fun qr ↦ ⟨extendAdj' p qr.1 qr.2,
          (extendAdj'_castSucc p qr.1 qr.2).trans (extendAdj'_succ p qr.1 qr.2).symm⟩
        invFun := fun j ↦ (j.1 ∘ skipAdj' p, j.1 p.castSucc)
        left_inv := fun ⟨j', r⟩ ↦ Prod.ext (funext (extendAdj'_skipAdj' p j' r))
          (extendAdj'_castSucc p j' r)
        right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (extendAdj'_comp_eq p hj) }
    have hsum_split :
        (∑ j : Fin (m + 2) → Fin N,
            partKronecker π' j • finOrderedProd (fun t ↦ F' t (j t))) =
          ∑ j' : Fin m → Fin N, ∑ r : Fin N,
            partKronecker π₀ j' •
              finOrderedProd (fun t ↦ F' t (extendAdj' p j' r t)) := by
      classical
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (m + 2) → Fin N ↦ j p.castSucc = j p.succ)]
      have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) → Fin N ↦
            ¬ j p.castSucc = j p.succ),
            partKronecker π' j • finOrderedProd (fun t ↦ F' t (j t))) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne_j : j p.castSucc ≠ j p.succ := (Finset.mem_filter.mp hj).2
        rw [partKronecker_eq_zero_of_sameBlock_ne hsame_adj hne_j, zero_smul]
      rw [h2, add_zero, ← Finset.sum_coe_sort
        (Finset.univ.filter fun j : Fin (m + 2) → Fin N ↦ j p.castSucc = j p.succ)]
      let eSub : {j : Fin (m + 2) → Fin N // j p.castSucc = j p.succ} ≃
          ↥(Finset.univ.filter fun j : Fin (m + 2) → Fin N ↦ j p.castSucc = j p.succ) :=
        { toFun := fun j ↦ ⟨j.1, Finset.mem_filter.mpr ⟨mem_univ _, j.2⟩⟩
          invFun := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← (eAdj.trans eSub).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      change partKronecker π' (extendAdj' p j' r) •
          finOrderedProd (fun t ↦ F' t (extendAdj' p j' r t)) = _
      rw [partKronecker_extendAdj' p hpair j' r]
    let z : ℂ := if i' p.castSucc = i' p.succ then 1 else 0
    have hp_sum : ∑ r : Fin N, F' p.castSucc r * F' p.succ r = z • (1 : B) :=
      hcon' p.castSucc p.succ Fin.castSucc_lt_succ hpair
    rw [hsum_split]
    have hinner (j' : Fin m → Fin N) :
        (∑ r : Fin N, partKronecker π₀ j' •
            finOrderedProd (fun t ↦ F' t (extendAdj' p j' r t))) =
          z • (partKronecker π₀ j' • finOrderedProd (fun t ↦ F' (skipAdj' p t) (j' t))) := by
      rw [← Finset.smul_sum, sum_finOrderedProd_extendAdj' p F' z hp_sum j', smul_comm]
    simp_rw [hinner, ← Finset.smul_sum]
    have hih := ih m (by omega) (fun t r ↦ F' (skipAdj' p t) r) (i' ∘ skipAdj' p) π₀ hnc₀ hP₀
      (fun a b hab hab_mem ↦
        hcon' (skipAdj' p a) (skipAdj' p b) (strictMono_skipAdj' p hab)
          (mem_parts_of_mem_pullSkipAdj p hP' hpair hab_mem))
    rw [hih, smul_smul]
    congr 1
    by_cases hij : i' p.castSucc = i' p.succ
    · have hz1 : z = 1 := by simp [z, hij]
      have hi_ext : extendAdj' p (i' ∘ skipAdj' p) (i' p.castSucc) = i' :=
        extendAdj'_comp_eq p hij
      rw [hz1, one_mul, ← partKronecker_extendAdj' p hpair (i' ∘ skipAdj' p) (i' p.castSucc),
        hi_ext]
    · have hz0 : z = 0 := by simp [z, hij]
      rw [hz0, zero_mul, partKronecker_eq_zero_of_sameBlock_ne hsame_adj hij]

/-! #### Commutative pair contraction over arbitrary pairings -/

/-- **Unified Commutative Pair-Contraction Master Theorem**: in any commutative unital `ℂ`-algebra
`B`, if every pair block `{a, b} ∈ π.parts` (`a < b`) of a pairing `π` contracts to
`(if i a = i b then 1 else 0)`, then summing `δ_π(j) • finOrderedProd (F · (j ·))` over
`j : Fin k → Fin N` yields `δ_π(i) • 1`. -/
theorem sum_partKronecker_finOrderedProd_of_comm {B : Type*} [CommRing B] [Algebra ℂ B]
    {α : Type*} [DecidableEq α] {k N : ℕ} (F : Fin k → Fin N → B) (i : Fin k → α)
    {π : PartUniv k} (hP : π.IsPairing)
    (hcon : ∀ a b : Fin k, a < b → {a, b} ∈ π.parts →
      ∑ r : Fin N, F a r * F b r = (if i a = i b then (1 : ℂ) else 0) • (1 : B)) :
    (∑ j : Fin k → Fin N, partKronecker π j • finOrderedProd (fun t ↦ F t (j t))) =
      partKronecker π i • (1 : B) := by
  classical
  let U := (Finset.univ : Finset (Fin k))
  let P_pred : (Fin k → Fin N) → Prop := fun j ↦ π.toSetoid ≤ Setoid.ker (fun a : ↥U ↦ j a.1)
  have hev : (∑ j : Fin k → Fin N, partKronecker π j • finOrderedProd (fun t ↦ F t (j t))) =
      ∑ j : {j : Fin k → Fin N // P_pred j}, ∏ t ∈ U, F t (j.1 t) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P_pred]
    have h0 : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ P_pred j),
          partKronecker π j • finOrderedProd (fun t ↦ F t (j t))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hn : ¬ P_pred j := (Finset.mem_filter.mp hj).2
      rw [partKronecker, Setoid.kroneckerDelta_of_not_le_ker hn, zero_smul]
    rw [h0, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter P_pred)]
    let eSub : {j : Fin k → Fin N // P_pred j} ≃ ↥(Finset.univ.filter P_pred) :=
      { toFun := fun j ↦ ⟨j.1, Finset.mem_filter.mpr ⟨mem_univ _, j.2⟩⟩
        invFun := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← eSub.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change partKronecker π j.1 • finOrderedProd (fun t ↦ F t (j.1 t)) = ∏ t ∈ U, F t (j.1 t)
    rw [partKronecker, Setoid.kroneckerDelta_of_le_ker j.2, one_smul,
      finOrderedProd_eq_prod_of_comm]
  let eParts : {j : Fin k → Fin N // P_pred j} ≃ (π.parts → Fin N) :=
    { toFun := fun j C ↦ j.1 (π.partRep C.2)
      invFun := fun f ↦ ⟨fun t ↦ f ⟨π.part t, π.part_mem.mpr (mem_univ t)⟩, fun a b hab ↦
        congrArg f (Subtype.ext ((π.sameBlock_iff_part_eq (mem_univ b.1)).mp hab))⟩
      left_inv := fun j ↦ Subtype.ext <| funext fun t ↦ by
        have hrep : π.SameBlock (π.partRep (π.part_mem.mpr (mem_univ t))) t :=
          (π.sameBlock_iff _ _).mpr ⟨π.part t, π.part_mem.mpr (mem_univ t),
            π.partRep_mem _, π.mem_part (mem_univ t)⟩
        exact @j.2 ⟨_, mem_univ _⟩ ⟨t, mem_univ t⟩ hrep
      right_inv := fun f ↦ funext fun C ↦ congrArg f (Subtype.ext (π.part_partRep C.2)) }
  have hpart_prod (j : {j : Fin k → Fin N // P_pred j}) :
      ∏ t ∈ U, F t (j.1 t) = ∏ C : π.parts, ∏ t ∈ C.1, F t (eParts j C) := by
    have hunion : π.parts.biUnion id = U := by
      rw [← Finset.sup_eq_biUnion, π.sup_parts]
    have hdisj : (π.parts : Set (Finset (Fin k))).PairwiseDisjoint id := π.supIndep.pairwiseDisjoint
    rw [← hunion, Finset.prod_biUnion hdisj, ← Finset.prod_coe_sort π.parts]
    refine Finset.prod_congr rfl fun C _ ↦ Finset.prod_congr rfl fun t ht ↦ ?_
    have hrep : π.SameBlock (π.partRep C.2) t :=
      (π.sameBlock_iff _ _).mpr ⟨C.1, C.2, π.partRep_mem C.2, ht⟩
    have hj_eq : j.1 (π.partRep C.2) = j.1 t :=
      @j.2 ⟨π.partRep C.2, mem_univ _⟩ ⟨t, mem_univ _⟩ hrep
    have heval : eParts j C = j.1 (π.partRep C.2) := rfl
    rw [heval, hj_eq]
  rw [hev]
  simp_rw [hpart_prod]
  rw [← eParts.symm.sum_comp]
  have hsymm_eq :
      (∑ f : π.parts → Fin N, ∏ C : π.parts, ∏ t ∈ C.1, F t (eParts (eParts.symm f) C)) =
        ∏ C : π.parts, ∑ r : Fin N, ∏ t ∈ C.1, F t r := by
    simp_rw [Equiv.apply_symm_apply]
    exact (Fintype.prod_sum fun (C : π.parts) (r : Fin N) ↦ ∏ t ∈ C.1, F t r).symm
  rw [hsymm_eq]
  have hblock (C : π.parts) :
      (∑ r : Fin N, ∏ t ∈ C.1, F t r) =
        (if ∀ x ∈ C.1, ∀ y ∈ C.1, i x = i y then (1 : ℂ) else 0) • (1 : B) := by
    have hne : C.1.Nonempty := π.nonempty_of_mem_parts C.2
    have hcard : #C.1 = 2 := Finpartition.isPairing_iff.mp hP C.1 C.2
    let a := C.1.min' hne
    let b := C.1.max' hne
    have ha : a ∈ C.1 := C.1.min'_mem hne
    have hb : b ∈ C.1 := C.1.max'_mem hne
    have hab_ne : a ≠ b := by
      intro heq
      have hsub : C.1 ⊆ {a} := fun z hz ↦ Finset.mem_singleton.mpr
        (le_antisymm ((C.1.le_max' z hz).trans_eq heq.symm) (C.1.min'_le z hz))
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_singleton] at hle
      omega
    have hab_lt : a < b := lt_of_le_of_ne (C.1.min'_le b hb) hab_ne
    have hC_eq : C.1 = {a, b} := (Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact ha
        · exact Finset.mem_singleton.mp hz' ▸ hb)
      (by rw [hcard, Finset.card_pair hab_ne])).symm
    have hprod_r (r : Fin N) : ∏ t ∈ C.1, F t r = F a r * F b r := by
      rw [hC_eq, Finset.prod_pair hab_ne]
    simp_rw [hprod_r]
    rw [hcon a b hab_lt (hC_eq ▸ C.2)]
    congr 1
    have hiff : (∀ x ∈ C.1, ∀ y ∈ C.1, i x = i y) ↔ i a = i b := by
      rw [hC_eq]
      refine ⟨fun h ↦ h a (mem_insert_self _ _) b (mem_insert_of_mem (mem_singleton_self _)),
        fun h x hx y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · rfl
      · rw [Finset.mem_singleton.mp hy']; exact h
      · rw [Finset.mem_singleton.mp hx']; exact h.symm
      · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy']
    exact ite_congr (propext hiff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp_rw [hblock]
  by_cases hall : ∀ x y : Fin k, π.SameBlock x y → i x = i y
  · have hC1 (C : π.parts) : ∀ x ∈ C.1, ∀ y ∈ C.1, i x = i y :=
      fun x hx y hy ↦ hall x y ((π.sameBlock_iff x y).mpr ⟨C.1, C.2, hx, hy⟩)
    have hkr : partKronecker π i = 1 :=
      Setoid.kroneckerDelta_of_le_ker fun a b hab ↦ hall a.1 b.1 hab
    rw [hkr, one_smul]
    refine Finset.prod_eq_one fun C _ ↦ ?_
    split_ifs with hcond
    · exact one_smul ℂ (1 : B)
    · exact False.elim (hcond (hC1 C))
  · have hkr : partKronecker π i = 0 :=
      Setoid.kroneckerDelta_of_not_le_ker fun hle ↦
        hall fun x y hxy ↦ @hle ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩ hxy
    rw [hkr, zero_smul]
    push Not at hall
    obtain ⟨x, y, hxy, hne⟩ := hall
    rcases (π.sameBlock_iff x y).mp hxy with ⟨C, hC, hxC, hyC⟩
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨C, hC⟩ : π.parts)) ?_
    have hnot : ¬ ∀ u ∈ C, ∀ v ∈ C, i u = i v := fun h ↦ hne (h x hxC y hyC)
    simp [hnot]

/-! #### Sphere pair-contraction identities -/

/-- **Free Complex Sphere Contraction**: if `∑ x_r x_r^* = 1` and `∑ x_r^* x_r = 1`, then
`∑_j δ_π(j) • x_j^c = 1` for every `π ∈ ncMatchingPairings k c`. -/
theorem sum_partKronecker_coloredTupleProd_ncMatching {B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] {k N : ℕ} {c : Fin k → Bool} {x : Fin N → B}
    (hrow : ∑ r : Fin N, x r * star (x r) = 1)
    (hcol : ∑ r : Fin N, star (x r) * x r = 1)
    {π : PartUniv k} (hπ : π ∈ ncMatchingPairings k c) :
    (∑ j : Fin k → Fin N, partKronecker π j • coloredTupleProd c x j) = 1 := by
  obtain ⟨hnc, hbp⟩ := (Finset.mem_filter.mp hπ).2
  have h := sum_partKronecker_finOrderedProd_of_nc
    (fun t r ↦ if c t then star (x r) else x r) (fun _ : Fin k ↦ ()) hnc hbp.isPairing
    (fun a b _ hab ↦ by
      simp only [↓reduceIte, one_smul]
      have hne := hbp.color_ne_of_mem_parts hab
      cases hca : c a <;> cases hcb : c b
      · exact False.elim (hne (hca.trans hcb.symm))
      · simpa [hca, hcb] using hrow
      · simpa [hca, hcb] using hcol
      · exact False.elim (hne (hca.trans hcb.symm)))
  simpa [coloredTupleProd] using h

/-- **Free Real Sphere Contraction**: if `x_r^* = x_r` and `∑ x_r^2 = 1`, then
`∑_j δ_π(j) • x_j^c = 1` for every `π ∈ ncPairings k c`. -/
theorem sum_partKronecker_coloredTupleProd_ncPairing {B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] {k N : ℕ} {c : Fin k → Bool} {x : Fin N → B}
    (hsa : ∀ r : Fin N, star (x r) = x r) (hsq : ∑ r : Fin N, x r * x r = 1)
    {π : PartUniv k} (hπ : π ∈ ncPairings k c) :
    (∑ j : Fin k → Fin N, partKronecker π j • coloredTupleProd c x j) = 1 := by
  obtain ⟨hnc, hP⟩ := (Finset.mem_filter.mp hπ).2
  have h := sum_partKronecker_finOrderedProd_of_nc
    (fun t r ↦ if c t then star (x r) else x r) (fun _ : Fin k ↦ ()) hnc hP
    (fun _ _ _ _ ↦ by
      simp only [↓reduceIte, one_smul, hsa, ite_self]
      exact hsq)
  simpa [coloredTupleProd] using h

/-- **Classical Complex Sphere Contraction**: in a commutative `*`-algebra, if `∑ x_r^* x_r = 1`,
then `∑_j δ_π(j) • x_j^c = 1` for every `π ∈ matchingPairings k c`. -/
theorem sum_partKronecker_coloredTupleProd_matching_comm {B : Type*} [CommRing B] [StarRing B]
    [Algebra ℂ B] {k N : ℕ} {c : Fin k → Bool} {x : Fin N → B}
    (hcol : ∑ r : Fin N, star (x r) * x r = 1)
    {π : PartUniv k} (hπ : π ∈ matchingPairings k c) :
    (∑ j : Fin k → Fin N, partKronecker π j • coloredTupleProd c x j) = 1 := by
  have hbp := (Finset.mem_filter.mp hπ).2
  have h := sum_partKronecker_finOrderedProd_of_comm
    (fun t r ↦ if c t then star (x r) else x r) (fun _ : Fin k ↦ ()) hbp.isPairing
    (fun a b _ hab ↦ by
      simp only [↓reduceIte, one_smul]
      have hne := hbp.color_ne_of_mem_parts hab
      cases hca : c a <;> cases hcb : c b
      · exact False.elim (hne (hca.trans hcb.symm))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [mul_comm] using hcol
      · simpa [hca, hcb] using hcol
      · exact False.elim (hne (hca.trans hcb.symm)))
  simpa [coloredTupleProd] using h

/-- **Classical Real Sphere Contraction**: in a commutative `*`-algebra, if `x_r^* = x_r` and
`∑ x_r^2 = 1`, then `∑_j δ_π(j) • x_j^c = 1` for every `π ∈ brauerPairings k c`. -/
theorem sum_partKronecker_coloredTupleProd_pairing_comm {B : Type*} [CommRing B] [StarRing B]
    [Algebra ℂ B] {k N : ℕ} {c : Fin k → Bool} {x : Fin N → B}
    (hsa : ∀ r : Fin N, star (x r) = x r) (hsq : ∑ r : Fin N, x r * x r = 1)
    {π : PartUniv k} (hπ : π ∈ brauerPairings k c) :
    (∑ j : Fin k → Fin N, partKronecker π j • coloredTupleProd c x j) = 1 := by
  have hP := (Finset.mem_filter.mp hπ).2
  have h := sum_partKronecker_finOrderedProd_of_comm
    (fun t r ↦ if c t then star (x r) else x r) (fun _ : Fin k ↦ ()) hP
    (fun _ _ _ _ ↦ by
      simp only [↓reduceIte, one_smul, hsa, ite_self]
      exact hsq)
  simpa [coloredTupleProd] using h

/-! #### Classical unitary/orthogonal Woronowicz abbreviations and fixed-vector invariance -/

/-- Canonical commutative Woronowicz algebra `C(U_N, ℂ)` of the classical unitary group `U_N`. -/
noncomputable abbrev ClassicalUnitaryWoronowicz (N : ℕ) : WoronowiczAlgebra.{0} N :=
  ClassicalMatrixWoronowicz (⊤ : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))

/-- Canonical commutative Woronowicz algebra `C(O_N, ℂ)` of the classical orthogonal group `O_N`. -/
noncomputable abbrev ClassicalOrthogonalWoronowicz (N : ℕ) : WoronowiczAlgebra.{0} N :=
  ClassicalMatrixWoronowicz (realOrthogonalSubgroup N)

/-- Every noncrossing matching pairing vector `ξ_π` (`π ∈ ncMatchingPairings k c`) belongs to
`Fix(u^{⊗ c})` in any biunitary Woronowicz algebra (in particular `FreeUnitaryWoronowicz N`). -/
theorem partVector_mem_fixedSpace_of_isBiunitary {N : ℕ} (W : WoronowiczAlgebra.{u} N)
    (hbi : IsBiunitaryMatrix W.u) {k : ℕ} {c : Fin k → Bool} {π : PartUniv k}
    (hπ : π ∈ ncMatchingPairings k c) :
    partVector N π ∈ W.fixedSpace (W.coloredTensorCorep c) := by
  obtain ⟨hnc, hbp⟩ := (Finset.mem_filter.mp hπ).2
  obtain ⟨_, hrow, _, hrow_star⟩ := isBiunitaryMatrix_iff.mp hbi
  intro i
  simp only [partVector_apply, WoronowiczAlgebra.coloredTensorCorep_apply,
    W.coloredProd_eq_finOrderedProd]
  exact sum_partKronecker_finOrderedProd_of_nc
    (fun t r ↦ W.coloredCoord (c t) (i t) r) i hnc hbp.isPairing
    (fun a b _ hab ↦ by
      have hne := hbp.color_ne_of_mem_parts hab
      cases hca : c a <;> cases hcb : c b
      · exact False.elim (hne (hca.trans hcb.symm))
      · simp only [WoronowiczAlgebra.coloredCoord_def, Bool.false_eq_true, ↓reduceIte]
        rw [hrow (i a) (i b)]
        split_ifs <;> simp
      · simp only [WoronowiczAlgebra.coloredCoord_def, Bool.false_eq_true, ↓reduceIte]
        rw [hrow_star (i a) (i b)]
        split_ifs <;> simp
      · exact False.elim (hne (hca.trans hcb.symm)))

/-- Fixed-vector invariance for `FreeUnitaryWoronowicz N` (`U_N^+`). -/
theorem partVector_mem_fixedSpace_freeUnitary (N : ℕ) {k : ℕ} {c : Fin k → Bool}
    {π : PartUniv k} (hπ : π ∈ ncMatchingPairings k c) :
    partVector N π ∈
      (FreeUnitaryWoronowicz N).fixedSpace ((FreeUnitaryWoronowicz N).coloredTensorCorep c) :=
  partVector_mem_fixedSpace_of_isBiunitary (FreeUnitaryWoronowicz N)
    (FreeUnitaryAlgebra.isBiunitaryMatrix_u N) hπ

/-- Fixed-vector invariance for `FreeOrthogonalWoronowicz N` (`O_N^+`). -/
theorem partVector_mem_fixedSpace_freeOrthogonal (N : ℕ) {k : ℕ} {c : Fin k → Bool}
    {π : PartUniv k} (hπ : π ∈ ncPairings k c) :
    partVector N π ∈
      (FreeOrthogonalWoronowicz N).fixedSpace
        ((FreeOrthogonalWoronowicz N).coloredTensorCorep c) := by
  obtain ⟨hnc, hP⟩ := (Finset.mem_filter.mp hπ).2
  have horth : IsOrthogonalCoordMatrix (FreeOrthogonalWoronowicz N).u :=
    FreeOrthogonalAlgebra.isOrthogonalCoordMatrix_u N
  have hrow (p q : Fin N) :
      ∑ r : Fin N, (FreeOrthogonalWoronowicz N).u p r * (FreeOrthogonalWoronowicz N).u q r =
        if p = q then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun horth.2.2 p) q
  intro i
  simp only [partVector_apply, WoronowiczAlgebra.coloredTensorCorep_apply,
    WoronowiczAlgebra.coloredProd_eq_finOrderedProd]
  exact sum_partKronecker_finOrderedProd_of_nc
    (fun t r ↦ (FreeOrthogonalWoronowicz N).coloredCoord (c t) (i t) r) i hnc hP
    (fun a b _ _ ↦ by
      have hcoord (b_col : Bool) (p r : Fin N) :
          (FreeOrthogonalWoronowicz N).coloredCoord b_col p r =
            (FreeOrthogonalWoronowicz N).u p r := by
        cases b_col
        · rfl
        · exact horth.1 p r
      simp_rw [hcoord, hrow]
      split_ifs <;> simp)

/-- Fixed-vector invariance for `ClassicalUnitaryWoronowicz N` (`U_N`). -/
theorem partVector_mem_fixedSpace_classicalUnitary (N : ℕ) {k : ℕ} {c : Fin k → Bool}
    {π : PartUniv k} (hπ : π ∈ matchingPairings k c) :
    partVector N π ∈
      (ClassicalUnitaryWoronowicz N).fixedSpace
        ((ClassicalUnitaryWoronowicz N).coloredTensorCorep c) := by
  let G_top : Subgroup (Matrix.unitaryGroup (Fin N) ℂ) := ⊤
  have hbp := (Finset.mem_filter.mp hπ).2
  have hrow (p q : Fin N) :
      ∑ r : Fin N, classicalCoord G_top p r * star (classicalCoord G_top q r) =
        if p = q then (1 : C(G_top, ℂ)) else 0 := by
    ext g
    have hu := congrFun (congrFun (Unitary.mem_iff.mp g.1.2).2 p) q
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hu
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    change (∑ r : Fin N, g.1.1 p r * star (g.1.1 q r)) =
      (if p = q then (1 : C(G_top, ℂ)) else 0) g
    rw [hu]
    split_ifs <;> rfl
  intro i
  simp only [partVector_apply, WoronowiczAlgebra.coloredTensorCorep_apply,
    WoronowiczAlgebra.coloredProd_eq_finOrderedProd]
  exact sum_partKronecker_finOrderedProd_of_comm (B := C(G_top, ℂ))
    (fun t r ↦ (ClassicalUnitaryWoronowicz N).coloredCoord (c t) (i t) r) i hbp.isPairing
    (fun a b _ hab ↦ by
      have hne := hbp.color_ne_of_mem_parts hab
      cases hca : c a <;> cases hcb : c b
      · exact False.elim (hne (hca.trans hcb.symm))
      · change ∑ r : Fin N, classicalCoord G_top (i a) r * star (classicalCoord G_top (i b) r) = _
        rw [hrow (i a) (i b)]
        split_ifs <;> simp
      · change ∑ r : Fin N, star (classicalCoord G_top (i a) r) * classicalCoord G_top (i b) r = _
        have hcomm : (∑ r : Fin N, star (classicalCoord G_top (i a) r) *
              classicalCoord G_top (i b) r) =
            ∑ r : Fin N, classicalCoord G_top (i b) r * star (classicalCoord G_top (i a) r) :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hcomm, hrow (i b) (i a)]
        by_cases heq : i a = i b
        · simp [heq]
        · simp [heq, Ne.symm heq]
      · exact False.elim (hne (hca.trans hcb.symm)))

/-- Fixed-vector invariance for `ClassicalOrthogonalWoronowicz N` (`O_N`). -/
theorem partVector_mem_fixedSpace_classicalOrthogonal (N : ℕ) {k : ℕ} {c : Fin k → Bool}
    {π : PartUniv k} (hπ : π ∈ brauerPairings k c) :
    partVector N π ∈
      (ClassicalOrthogonalWoronowicz N).fixedSpace
        ((ClassicalOrthogonalWoronowicz N).coloredTensorCorep c) := by
  let G_orth := realOrthogonalSubgroup N
  have hP := (Finset.mem_filter.mp hπ).2
  have hsa (p r : Fin N) :
      star (classicalCoord G_orth p r) = classicalCoord G_orth p r :=
    ContinuousMap.ext fun g ↦ g.2 p r
  have hrow (p q : Fin N) :
      ∑ r : Fin N, classicalCoord G_orth p r * classicalCoord G_orth q r =
        if p = q then (1 : C(G_orth, ℂ)) else 0 := by
    ext g
    have hu := congrFun (congrFun (Unitary.mem_iff.mp g.1.2).2 p) q
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hu
    have hstar_g (r : Fin N) : star (g.1.1 q r) = g.1.1 q r := g.2 q r
    simp_rw [hstar_g] at hu
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    change (∑ r : Fin N, g.1.1 p r * g.1.1 q r) = (if p = q then (1 : C(G_orth, ℂ)) else 0) g
    rw [hu]
    split_ifs <;> rfl
  intro i
  simp only [partVector_apply, WoronowiczAlgebra.coloredTensorCorep_apply,
    WoronowiczAlgebra.coloredProd_eq_finOrderedProd]
  exact sum_partKronecker_finOrderedProd_of_comm (B := C(G_orth, ℂ))
    (fun t r ↦ (ClassicalOrthogonalWoronowicz N).coloredCoord (c t) (i t) r) i hP
    (fun a b _ _ ↦ by
      have hcoord (b_col : Bool) (p r : Fin N) :
          (ClassicalOrthogonalWoronowicz N).coloredCoord b_col p r = classicalCoord G_orth p r := by
        cases b_col
        · rfl
        · exact hsa p r
      simp_rw [hcoord, hrow]
      split_ifs <;> simp)

end PairContractions

/-! ### 3. Brauer–Schur–Weyl and Banica–Speicher Tannakian easiness -/

section TannakianEasiness

open PaperLib.CStarAlgebra

private lemma classicalPartVec_eq_partVector (N : ℕ) {k : ℕ} (π : PartUniv k) :
    classicalPartVec N π = partVector N π := by
  ext i
  rw [classicalPartVec_apply, partVector_apply, partKronecker]

private lemma invPartVec_eq_partVector (N : ℕ) {k : ℕ} (π : PartUniv k) :
    invPartVec N π = partVector N π := by
  ext i
  rw [invPartVec_apply, partVector_apply, partKronecker]

private lemma map_finOrderedProd {A B : Type*} [Monoid A] [Monoid B] {F : Type*}
    [FunLike F A B] [MonoidHomClass F A B] (f : F) {k : ℕ} (g : Fin k → A) :
    f (finOrderedProd g) = finOrderedProd (fun t ↦ f (g t)) := by
  induction k with
  | zero => exact map_one f
  | succ k ih => rw [finOrderedProd_succ, finOrderedProd_succ, map_mul, ih]; rfl

/-- **Brauer's Orthogonal Schur–Weyl Duality / Easiness of `O_N`**
(R. Brauer, *On algebras which are connected with the semisimple continuous groups*, Ann. of Math.
(2) **38** (1937), 857–872; T. Banica and R. Speicher, *Liberation of orthogonal Lie groups*, Adv.
Math. **222** (2009), 1461–1501): the classical orthogonal Woronowicz algebra
`ClassicalOrthogonalWoronowicz N` (`C(O_N)`) is easy with partition category `brauerPairings`
(`𝒫₂`). -/
theorem isEasy_classicalOrthogonal (N : ℕ) :
    (ClassicalOrthogonalWoronowicz N).IsEasy brauerPairings := by
  intro k c
  refine le_antisymm ?_ ?_
  · intro ξ hξ
    have hinv : ∀ (g : Matrix.orthogonalGroup (Fin N) ℝ) (i : Fin k → Fin N),
        (∑ j : Fin k → Fin N, ξ j * ∏ t : Fin k, ((g.1 (i t) (j t) : ℝ) : ℂ)) = ξ i := by
      intro g i
      let gC : Matrix (Fin N) (Fin N) ℂ := g.1.map (algebraMap ℝ ℂ)
      have hgU : gC ∈ Matrix.unitaryGroup (Fin N) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        ext p q
        have hmul := congrFun (congrFun (Unitary.mem_iff.mp g.2).2 p) q
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          star_trivial, Matrix.one_apply] at hmul
        simp only [gC, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.map_apply, Complex.coe_algebraMap, Complex.star_def, Complex.conj_ofReal,
          Matrix.one_apply]
        have hmulC := congrArg Complex.ofReal hmul
        split_ifs at hmulC ⊢ <;> simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hmulC
      have hgR : (⟨gC, hgU⟩ : Matrix.unitaryGroup (Fin N) ℂ) ∈ realOrthogonalSubgroup N :=
        fun p q ↦ by simp [gC]
      let pt : realOrthogonalSubgroup N := ⟨⟨gC, hgU⟩, hgR⟩
      let ev : (ClassicalOrthogonalWoronowicz N).A →⋆ₐ[ℂ] ℂ :=
        ContinuousMap.evalStarAlgHom ℂ ℂ pt
      have heval := congrArg ev (hξ i)
      rw [map_sum, map_smul, map_one, smul_eq_mul, mul_one] at heval
      rw [← heval]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, WoronowiczAlgebra.coloredTensorCorep_apply,
        WoronowiczAlgebra.coloredProd_eq_finOrderedProd, map_finOrderedProd,
        finOrderedProd_eq_prod_of_comm]
      refine congrArg (ξ j * ·) (Finset.prod_congr rfl fun t _ ↦ ?_)
      cases c t
      · rfl
      · change ((g.1 (i t) (j t) : ℝ) : ℂ) = star ((g.1 (i t) (j t) : ℝ) : ℂ)
        simp
    have hmem := mem_span_brauerPairings_of_orthogonalGroup_invariant N k ξ hinv
    have himg : classicalPartVec N '' {π : PartUniv k | π.IsPairing} =
        partVector N '' (brauerPairings k c : Set (PartUniv k)) := by
      ext v
      simp [brauerPairings, classicalPartVec_eq_partVector]
    rwa [himg] at hmem
  · rw [Submodule.span_le]
    rintro _ ⟨π, hπ, rfl⟩
    exact partVector_mem_fixedSpace_classicalOrthogonal N hπ

/-- **Brauer's Unitary Schur–Weyl Duality / Easiness of `U_N`**
(R. Brauer, *On algebras which are connected with the semisimple continuous groups*, Ann. of Math.
(2) **38** (1937), 857–872; B. Collins and P. Śniady, *Integration with respect to the Haar measure
on unitary, orthogonal and symplectic group*, Commun. Math. Phys. **264** (2006), 773–795): the
classical unitary Woronowicz algebra `ClassicalUnitaryWoronowicz N` (`C(U_N)`) is easy with
partition category `matchingPairings` (`𝒫₂(·, c)`). -/
theorem isEasy_classicalUnitary (N : ℕ) :
    (ClassicalUnitaryWoronowicz N).IsEasy matchingPairings := by
  intro k c
  refine le_antisymm ?_ ?_
  · intro ξ hξ
    have hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (i : Fin k → Fin N),
        (∑ j : Fin k → Fin N,
          ξ j * ∏ t : Fin k, if c t then star (U.1 (i t) (j t)) else U.1 (i t) (j t)) = ξ i := by
      intro U i
      let G_top : Subgroup (Matrix.unitaryGroup (Fin N) ℂ) := ⊤
      let pt : G_top := ⟨U, trivial⟩
      let ev : (ClassicalUnitaryWoronowicz N).A →⋆ₐ[ℂ] ℂ :=
        ContinuousMap.evalStarAlgHom ℂ ℂ pt
      have heval := congrArg ev (hξ i)
      rw [map_sum, map_smul, map_one, smul_eq_mul, mul_one] at heval
      rw [← heval]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, WoronowiczAlgebra.coloredTensorCorep_apply,
        WoronowiczAlgebra.coloredProd_eq_finOrderedProd, map_finOrderedProd,
        finOrderedProd_eq_prod_of_comm]
      refine congrArg (ξ j * ·) (Finset.prod_congr rfl fun t _ ↦ ?_)
      cases c t <;> rfl
    have hmem := mem_span_matchingPairings_of_unitaryGroup_invariant N k c ξ hinv
    have himg : classicalPartVec N '' {π : PartUniv k | π.IsBipartitePairing c} =
        partVector N '' (matchingPairings k c : Set (PartUniv k)) := by
      ext v
      simp [matchingPairings, classicalPartVec_eq_partVector]
    rwa [himg] at hmem
  · rw [Submodule.span_le]
    rintro _ ⟨π, hπ, rfl⟩
    exact partVector_mem_fixedSpace_classicalUnitary N hπ

/-- **Banica–Speicher Free Orthogonal Easiness of `O_N^+`**
(T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*, C. R. Acad. Sci.
Paris Sér. I Math. **322** (1996), 241–244; T. Banica and R. Speicher, *Liberation of orthogonal Lie
groups*, Adv. Math. **222** (2009), 1461–1501): Wang's universal free orthogonal Woronowicz algebra
`FreeOrthogonalWoronowicz N` (`C(O_N^+)`) is easy with partition category `ncPairings` (`NC₂`). -/
theorem isEasy_freeOrthogonal (N : ℕ) :
    (FreeOrthogonalWoronowicz N).IsEasy ncPairings := by
  intro k c
  refine le_antisymm ?_ ?_
  · refine (freeOrthogonal_fixedSpace_le_invPartSpan N c).trans_eq ?_
    rw [invPartSpan_def]
    congr 1
    ext v
    simp [ncPairings, mem_invPairings, isInvPairing_unit_iff, invPartVec_eq_partVector]
  · rw [Submodule.span_le]
    rintro _ ⟨π, hπ, rfl⟩
    exact partVector_mem_fixedSpace_freeOrthogonal N hπ

/-- **Banica Free Unitary Easiness of `U_N^+`**
(T. Banica, *Le groupe quantique compact libre U(n)*, Commun. Math. Phys. **190** (1997), 143–172):
Wang's universal free unitary Woronowicz algebra `FreeUnitaryWoronowicz N` (`C(U_N^+)`) is easy with
partition category `ncMatchingPairings` (`NC₂(·, c)`). -/
theorem isEasy_freeUnitary (N : ℕ) :
    (FreeUnitaryWoronowicz N).IsEasy ncMatchingPairings := by
  intro k c
  refine le_antisymm ?_ ?_
  · refine (freeUnitary_fixedSpace_le_invPartSpan N c).trans_eq ?_
    rw [invPartSpan_def]
    congr 1
    ext v
    simp only [Set.mem_image, Finset.mem_coe, mem_invPairings, isInvPairing_bool_iff,
      invPartVec_eq_partVector, ncMatchingPairings, Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [Submodule.span_le]
    rintro _ ⟨π, hπ, rfl⟩
    exact partVector_mem_fixedSpace_freeUnitary N hπ

end TannakianEasiness

end CStarAlgebra
