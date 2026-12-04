module

public import PaperLib.Combinatorics.AssociationScheme.TranslationFourier
public import PaperLib.InformationTheory.Coding.RankMetricCode.Basic
public import PaperLib.InformationTheory.Coding.SumRankMetric.Basic
public import PaperLib.InformationTheory.Coding.SumRankMetric.LinearizedPolynomial
public import TauCeti.InformationTheory.Coding.EuclideanDual

import PaperLib.FieldTheory.Finite.NormalBasis
import PaperLib.InformationTheory.Coding.RankMetric
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianInversion
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Delsarte--Gabidulin Rank-Metric Codes, Singleton Bound, Duality, and MacWilliams Identities

Matrix rank metric, basis-expansion isometry, Delsarte's Singleton bound, Moore matrix criterion,
Gabidulin MRD optimality, MRD duality, Ravagnani--Delsarte MacWilliams identities, and concrete
witnesses under standard Lean axioms.
-/

public section

open scoped Matrix

namespace PaperLib.InformationTheory.LindbladGabidulinDelsarte

/-! ### 1. Matrix Rank Metric, Minimum Rank Distance, and Basis-Expansion Isometry -/

section RankMetricIsometry

/-- The rank distance `(A - B).rank` between two `m × n` matrices over a commutative ring `R`. -/
@[expose] noncomputable def matrixRankDistance {m n R : Type*} [Fintype n] [CommRing R]
    (A B : Matrix m n R) : ℕ := (A - B).rank

/-- Definitional unfolding of `matrixRankDistance`. -/
@[grind =] theorem matrixRankDistance_def {m n R : Type*} [Fintype n] [CommRing R]
    (A B : Matrix m n R) : matrixRankDistance A B = (A - B).rank := rfl

/-- Rank distance from a matrix to itself vanishes over any nontrivial commutative ring. -/
theorem matrixRankDistance_self {m n R : Type*} [Fintype n] [CommRing R] [Nontrivial R]
    (A : Matrix m n R) : matrixRankDistance A A = 0 := by
  rw [matrixRankDistance_def, sub_self, Matrix.rank_zero]

/-- Symmetry of the matrix rank distance over any commutative ring. -/
theorem matrixRankDistance_comm {m n R : Type*} [Fintype n] [CommRing R] (A B : Matrix m n R) :
    matrixRankDistance A B = matrixRankDistance B A := by
  rw [matrixRankDistance_def, matrixRankDistance_def, ← neg_sub, Matrix.rank_neg]

/-- Triangle inequality for the matrix rank distance over a field. -/
theorem matrixRankDistance_triangle {m n F : Type*} [Fintype n] [Field F] (A B D : Matrix m n F) :
    matrixRankDistance A D ≤ matrixRankDistance A B + matrixRankDistance B D := by
  rw [matrixRankDistance_def, matrixRankDistance_def, matrixRankDistance_def,
    show A - D = (A - B) + (B - D) by abel]
  exact Matrix.rank_add_le (A - B) (B - D)

/-- Separability of the matrix rank distance: `matrixRankDistance A B = 0` iff `A = B`. -/
theorem matrixRankDistance_eq_zero_iff {m n F : Type*} [Fintype n] [Field F]
    {A B : Matrix m n F} : matrixRankDistance A B = 0 ↔ A = B := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ matrixRankDistance_self A⟩
  have hbot : LinearMap.range (A - B).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  rw [← sub_eq_zero]; exact Matrix.ext_of_mulVec_single fun j ↦ by
    have hm : (A - B).mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule F (m → F)) :=
      hbot ▸ ⟨Pi.single j 1, rfl⟩
    simpa [Matrix.mulVecLin_apply] using (Submodule.mem_bot F).mp hm

/-- Matrix transposition preserves `matrixRankDistance`. -/
theorem matrixRankDistance_transpose {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A B : Matrix m n F) : matrixRankDistance Aᵀ Bᵀ = matrixRankDistance A B := by
  rw [matrixRankDistance_def, matrixRankDistance_def, ← Matrix.transpose_sub, Matrix.rank_transpose]

/-- Basis-expansion rank-metric isometry mapping `x - y` to `matrixRankDistance`. -/
theorem matrixRankDistance_basisCoordMatrix {F E μ ν : Type*} [Field F] [AddCommGroup E]
    [Module F E] [Finite μ] [Fintype ν] (γ : Module.Basis μ F E) (x y : ν → E) :
    matrixRankDistance (PaperLib.Module.Basis.coordMatrixEquiv γ ν x)
        (PaperLib.Module.Basis.coordMatrixEquiv γ ν y) =
      PaperLib.Submodule.vecRankWeight F (x - y) := by
  rw [matrixRankDistance_def, ← map_sub, PaperLib.Module.Basis.rank_coordMatrixEquiv γ]

/-- Basis-expansion rank-metric isometry expressed directly via
`PaperLib.Submodule.vecRankDist`. -/
theorem matrixRankDistance_basisCoordMatrix_eq_vecRankDist {F E μ ν : Type*} [Field F]
    [AddCommGroup E] [Module F E] [Finite μ] [Fintype ν] (γ : Module.Basis μ F E)
    (x y : ν → E) :
    matrixRankDistance (PaperLib.Module.Basis.coordMatrixEquiv γ ν x)
        (PaperLib.Module.Basis.coordMatrixEquiv γ ν y) =
      PaperLib.Submodule.vecRankDist F x y := matrixRankDistance_basisCoordMatrix γ x y

/-- The minimum rank distance of `C ⊆ Matrix m n R` (`0` if `C` is subsingleton). -/
@[expose] noncomputable def minRankDist {m n R : Type*} [Fintype n] [CommRing R]
    (C : Set (Matrix m n R)) : ℕ := sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = d}

/-- Definitional unfolding of `minRankDist`. -/
theorem minRankDist_def {m n R : Type*} [Fintype n] [CommRing R] (C : Set (Matrix m n R)) :
    minRankDist C = sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = d} := rfl

/-- Any subsingleton code has minimum rank distance `0`. -/
theorem minRankDist_of_subsingleton {m n R : Type*} [Fintype n] [CommRing R]
    {C : Set (Matrix m n R)} (hC : C.Subsingleton) : minRankDist C = 0 := by
  have hemp : {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = d} = ∅ :=
    Set.eq_empty_of_forall_notMem fun d ⟨A, hA, B, hB, hne, _⟩ ↦ hne (hC hA hB)
  rw [minRankDist_def, hemp, Nat.sInf_empty]

/-- Every nontrivial matrix code over a field has positive minimum rank distance. -/
theorem minRankDist_pos {m n F : Type*} [Fintype n] [Field F] {C : Set (Matrix m n F)}
    (hC : C.Nontrivial) : 1 ≤ minRankDist C := by
  obtain ⟨A, hA, B, hB, hAB⟩ := hC
  refine le_csInf ⟨(A - B).rank, A, hA, B, hB, hAB, rfl⟩ fun d ⟨X, _, Y, _, hXY, hd⟩ ↦ ?_
  by_contra! hlt
  exact hXY (matrixRankDistance_eq_zero_iff.mp (by rw [matrixRankDistance_def]; omega))

/-- `C` is a `PaperLib.RankMetric.IsCode (minRankDist C) C`. -/
theorem isCode_minRankDist {m n F : Type*} [Fintype n] [Field F] (C : Set (Matrix m n F)) :
    PaperLib.RankMetric.IsCode (minRankDist C) C :=
  PaperLib.RankMetric.isCode_iff.mpr fun A hA B hB hAB ↦ Nat.sInf_le ⟨A, hA, B, hB, hAB, rfl⟩

/-- For a nontrivial code `C`, `d ≤ minRankDist C` iff `PaperLib.RankMetric.IsCode d C`. -/
theorem le_minRankDist_iff {m n F : Type*} [Fintype n] [Field F] {C : Set (Matrix m n F)}
    (hC : C.Nontrivial) {d : ℕ} : d ≤ minRankDist C ↔ PaperLib.RankMetric.IsCode d C := by
  obtain ⟨A, hA, B, hB, hAB⟩ := hC
  exact ⟨fun hd ↦ PaperLib.RankMetric.IsCode.anti hd (isCode_minRankDist C),
    fun hc ↦ le_csInf ⟨(A - B).rank, A, hA, B, hB, hAB, rfl⟩ fun k ⟨X, hX, Y, hY, hXY, hk⟩ ↦
      hk ▸ PaperLib.RankMetric.isCode_iff.mp hc X hX Y hY hXY⟩

/-- Minimum rank distance of a nontrivial code is bounded above by `min |m| |n|`. -/
theorem minRankDist_le_card {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    {C : Set (Matrix m n F)} (hC : C.Nontrivial) :
    minRankDist C ≤ min (Fintype.card m) (Fintype.card n) := by
  obtain ⟨A, hA, B, hB, hAB⟩ := hC
  exact (PaperLib.RankMetric.isCode_iff.mp (isCode_minRankDist C) A hA B hB hAB).trans
    (le_min (Matrix.rank_le_card_height (A - B)) (Matrix.rank_le_card_width (A - B)))

/-- For a linear code `C`, `minRankDist C` equals the infimum of ranks of nonzero elements. -/
theorem minRankDist_submodule_eq_sInf_rank {m n F : Type*} [Fintype n] [Field F]
    (C : Submodule F (Matrix m n F)) :
    minRankDist (C : Set (Matrix m n F)) = sInf {d : ℕ | ∃ X ∈ C, X ≠ 0 ∧ X.rank = d} := by
  rw [minRankDist_def]; congr 1; ext d; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun ⟨A, hA, B, hB, hAB, hd⟩ ↦ ⟨A - B, C.sub_mem hA hB, sub_ne_zero.mpr hAB, hd⟩,
    fun ⟨X, hX, hX0, hd⟩ ↦ ⟨X, hX, 0, C.zero_mem, hX0, by simpa using hd⟩⟩

/-- Every nonzero matrix in a linear code `C` has rank at least `minRankDist C`. -/
theorem minRankDist_le_rank_of_mem {m n F : Type*} [Fintype n] [Field F]
    {C : Submodule F (Matrix m n F)} {X : Matrix m n F} (hX : X ∈ C) (hX0 : X ≠ 0) :
    minRankDist (C : Set (Matrix m n F)) ≤ X.rank :=
  (PaperLib.RankMetric.isCode_iff.mp
    (isCode_minRankDist (C : Set (Matrix m n F))) X hX 0 C.zero_mem hX0).trans_eq (by simp)

/-- Matrix transposition preserves `minRankDist`. -/
theorem minRankDist_transpose {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (C : Set (Matrix m n F)) : minRankDist (Matrix.transpose '' C) = minRankDist C := by
  rw [minRankDist_def, minRankDist_def]; congr 1; ext d; simp only [Set.mem_ofPred_eq,
    Set.mem_image]
  exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hne, hd⟩ ↦ ⟨A, hA, B, hB, fun h ↦
      hne (congrArg Matrix.transpose h), by rwa [← Matrix.transpose_sub,
        Matrix.rank_transpose] at hd⟩,
    fun ⟨A, hA, B, hB, hAB, hd⟩ ↦ ⟨Aᵀ, ⟨A, hA, rfl⟩, Bᵀ, ⟨B, hB, rfl⟩, fun h ↦
      hAB (Matrix.transpose_injective h), by rwa [← Matrix.transpose_sub, Matrix.rank_transpose]⟩⟩

private lemma natCard_submodule_eq_card_pow_finrank {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] (C : Submodule F V) :
    Nat.card C = Fintype.card F ^ Module.finrank F C := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := C), Nat.card_eq_fintype_card]

end RankMetricIsometry

/-! ### 2. Delsarte's Rank-Metric Singleton Bound -/

section SingletonBound

private lemma isCode_transpose_iff {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    {d : ℕ} {C : Set (Matrix m n F)} :
    PaperLib.RankMetric.IsCode d (Matrix.transpose '' C) ↔ PaperLib.RankMetric.IsCode d C := by
  simp only [PaperLib.RankMetric.isCode_iff]
  refine ⟨fun h A hA B hB hAB ↦ ?_, fun h ↦ by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne; rw [← Matrix.transpose_sub, Matrix.rank_transpose]
    exact h A hA B hB fun h' ↦ hne (congrArg Matrix.transpose h')⟩
  have hr := h Aᵀ ⟨A, hA, rfl⟩ Bᵀ ⟨B, hB, rfl⟩ fun h' ↦ hAB (Matrix.transpose_injective h')
  rwa [← Matrix.transpose_sub, Matrix.rank_transpose] at hr

/-- **Delsarte's rank-metric Singleton bound** (cardinality form). -/
theorem rankMetric_singletonBound {F m n : Type*} [Field F] [Fintype F] [Fintype m]
    [Fintype n] {C : Set (Matrix m n F)} (hC : C.Nontrivial) :
    Nat.card C ≤ Fintype.card F ^
      (max (Fintype.card m) (Fintype.card n) *
        (min (Fintype.card m) (Fintype.card n) - minRankDist C + 1)) := by
  rcases le_total (Fintype.card m) (Fintype.card n) with hmn | hnm
  · rw [max_eq_right hmn, min_eq_left hmn]
    simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using
      PaperLib.RankMetric.ncard_le_singletonBound (m := m) (n := n) (F := F) (minRankDist_pos hC)
        (by rw [Nat.card_eq_fintype_card]; exact (minRankDist_le_card hC).trans (min_le_left _ _))
        (isCode_minRankDist C)
  · rw [max_eq_left hnm, min_eq_right hnm]
    have hbd := PaperLib.RankMetric.ncard_le_singletonBound
      (m := n) (n := m) (F := F) (minRankDist_pos hC)
      (by rw [Nat.card_eq_fintype_card]; exact (minRankDist_le_card hC).trans (min_le_right _ _))
      (isCode_transpose_iff.mpr (isCode_minRankDist C))
    rw [Set.ncard_image_of_injective C Matrix.transpose_injective] at hbd
    simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using hbd

/-- Specialization of `rankMetric_singletonBound` when `Fintype.card n ≤ Fintype.card m`. -/
theorem rankMetric_singletonBound_of_card_le {F m n : Type*} [Field F] [Fintype F]
    [Fintype m] [Fintype n] {C : Set (Matrix m n F)} (hC : C.Nontrivial)
    (hnm : Fintype.card n ≤ Fintype.card m) :
    Nat.card C ≤ Fintype.card F ^ (Fintype.card m * (Fintype.card n - minRankDist C + 1)) := by
  simpa only [max_eq_left hnm, min_eq_right hnm] using rankMetric_singletonBound hC

private def transposeLinearEquiv (F m n : Type*) [CommRing F] :
    Matrix m n F ≃ₗ[F] Matrix n m F where
  toFun := Matrix.transpose; invFun := Matrix.transpose
  left_inv _ := Matrix.transpose_transpose _; right_inv _ := Matrix.transpose_transpose _
  map_add' _ _ := Matrix.transpose_add _ _; map_smul' _ _ := Matrix.transpose_smul _ _

private lemma finrank_le_card_mul_sub_of_card_le {F a b : Type*} [Field F] [Fintype a]
    [Fintype b] {D : Submodule F (Matrix a b F)} (hD : D ≠ ⊥) :
    Module.finrank F D ≤ Fintype.card b *
      (Fintype.card a - minRankDist (D : Set (Matrix a b F)) + 1) := by
  classical
  obtain ⟨X₀, hX₀, hX₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have hDnt : (D : Set (Matrix a b F)).Nontrivial := ⟨X₀, hX₀, 0, D.zero_mem, hX₀0⟩
  set d := minRankDist (D : Set (Matrix a b F)); have hd1 := minRankDist_pos hDnt
  have hda := (minRankDist_le_card hDnt).trans (min_le_left _ _)
  obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset a))
    (n := Fintype.card a - d + 1) (by rw [Finset.card_univ]; omega)
  let proj : D →ₗ[F] Matrix I b F :=
    { toFun := fun X ↦ X.1.submatrix Subtype.val id, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective proj := by
    rw [injective_iff_map_eq_zero]; intro X hX; by_contra hX0
    have hr := PaperLib.RankMetric.rank_le_ncard_of_rows_eq_zero X.1 (I : Set a)ᶜ fun i hi j ↦ by
      simp only [Set.mem_compl_iff, not_not, Finset.mem_coe] at hi
      exact congr_fun (congr_fun hX ⟨i, hi⟩) j
    have hcompl : ((I : Set a)ᶜ : Set a).ncard = d - 1 := by
      rw [Set.ncard_compl, Set.ncard_coe_finset, hIcard, Nat.card_eq_fintype_card]; omega
    have hdle := minRankDist_le_rank_of_mem X.2 fun h ↦ hX0 (Subtype.ext h); omega
  have hfin_le := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_coe, hIcard,
    mul_comm] at hfin_le

/-- **Delsarte's rank-metric Singleton bound** (`F`-linear dimension form over any field `F`). -/
theorem rankMetric_singletonBound_finrank {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤ max (Fintype.card m) (Fintype.card n) *
      (min (Fintype.card m) (Fintype.card n) - minRankDist (C : Set (Matrix m n F)) + 1) := by
  rcases le_total (Fintype.card m) (Fintype.card n) with hmn | hnm
  · rw [max_eq_right hmn, min_eq_left hmn]; exact finrank_le_card_mul_sub_of_card_le hC
  · rw [max_eq_left hnm, min_eq_right hnm]
    let e := transposeLinearEquiv F m n; let CT : Submodule F (Matrix n m F) := C.map e.toLinearMap
    have hCT_bot : CT ≠ ⊥ := fun hbot ↦ by
      obtain ⟨X, hXC, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
      have heX : e X ∈ CT := ⟨X, hXC, rfl⟩
      rw [hbot, Submodule.mem_bot] at heX; exact hX0 (e.injective (heX.trans (map_zero e).symm))
    have hfin_eq := (Submodule.equivMapOfInjective e.toLinearMap e.injective C).finrank_eq.symm
    have hset_eq : (CT : Set (Matrix n m F)) = Matrix.transpose '' (C : Set (Matrix m n F)) := by
      ext X; simp [CT, e, transposeLinearEquiv]
    change Module.finrank F CT = Module.finrank F C at hfin_eq
    rw [← hfin_eq, ← minRankDist_transpose (C : Set (Matrix m n F)), ← hset_eq]
    exact finrank_le_card_mul_sub_of_card_le hCT_bot

/-- Specialization of `rankMetric_singletonBound_finrank` when
`Fintype.card n ≤ Fintype.card m`. -/
theorem rankMetric_singletonBound_finrank_of_card_le {F m n : Type*} [Field F]
    [Fintype m] [Fintype n] {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥)
    (hnm : Fintype.card n ≤ Fintype.card m) :
    Module.finrank F C ≤ Fintype.card m *
      (Fintype.card n - minRankDist (C : Set (Matrix m n F)) + 1) := by
  simpa only [max_eq_left hnm, min_eq_right hnm] using rankMetric_singletonBound_finrank hC

/-- Any `PaperLib.RankMetric.IsMRDCode d C` has exact minimum rank distance `minRankDist C = d`. -/
theorem isMRDCode_minRankDist_eq {F m n : Type*} [Field F] [Finite F] [Finite m]
    [Fintype n] {d : ℕ} {C : Set (Matrix m n F)} (hC : PaperLib.RankMetric.IsMRDCode d C) :
    minRankDist C = d := by
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite m
  rcases (PaperLib.RankMetric.isMRDCode_iff).mp hC with ⟨hd1, hdm, hmn, hcode, hcard⟩
  simp only [Nat.card_eq_fintype_card] at hdm hmn hcard
  have hcard_ge : 2 ≤ C.ncard := hcard.symm ▸
    Nat.one_lt_pow (Nat.mul_ne_zero (by omega) (by omega)) Fintype.one_lt_card
  have hCnt : C.Nontrivial := (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega)).1
  have hd_le := (le_minRankDist_iff hCnt).mpr hcode; have hbd := rankMetric_singletonBound hCnt
  rw [max_eq_right hmn, min_eq_left hmn, Nat.card_coe_set_eq, hcard] at hbd
  have hmin_le := (minRankDist_le_card hCnt).trans (min_le_left _ _)
  have hsub := Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hbd)
    (by omega : 0 < Fintype.card n)
  omega

end SingletonBound

/-! ### 3. Moore Matrix Nonsingularity and Gabidulin MRD Optimality -/

section MooreAndGabidulin

/-- The `k × n` Frobenius Moore matrix over `E` with `(i, j)`-entry `g j ^ (|F| ^ i)`. -/
@[expose] def frobeniusMooreMatrix (F E : Type*) [Fintype F] [Field E]
    (k : ℕ) {n : Type*} (g : n → E) : Matrix (Fin k) n E :=
  Matrix.of fun i j ↦ g j ^ (Fintype.card F ^ i.val)

/-- Definitional unfolding of `frobeniusMooreMatrix`. -/
theorem frobeniusMooreMatrix_def (F E : Type*) [Fintype F] [Field E]
    (k : ℕ) {n : Type*} (g : n → E) :
    frobeniusMooreMatrix F E k g = Matrix.of fun i j ↦ g j ^ (Fintype.card F ^ i.val) := rfl

/-- Entrywise evaluation of `frobeniusMooreMatrix`. -/
@[simp, grind =] theorem frobeniusMooreMatrix_apply (F E : Type*) [Fintype F] [Field E]
    (k : ℕ) {n : Type*} (g : n → E) (i : Fin k) (j : n) :
    frobeniusMooreMatrix F E k g i j = g j ^ (Fintype.card F ^ i.val) := rfl

private lemma mem_range_algebraMap_of_pow_card_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {u : E} (hu : u ^ Fintype.card F = u) :
    u ∈ Set.range (algebraMap F E) := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  let S : Finset E := Finset.univ.image (algebraMap F E)
  let f : Polynomial E := Polynomial.X ^ Fintype.card F - Polynomial.X
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : Polynomial E ↦ p.coeff (Fintype.card F)) h0
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero] at hc
    by_cases h1 : 1 = Fintype.card F <;> simp_all
  have hf_deg : f.natDegree ≤ Fintype.card F := (Polynomial.natDegree_sub_le _ _).trans (by
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega)
  have hroot (y : E) (hy : y ^ Fintype.card F = y) : y ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hy, sub_self]
  have hS_sub : S ⊆ f.roots.toFinset := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
    exact hroot _ (by rw [← map_pow, FiniteField.pow_card])
  by_contra huS
  have huS' : u ∉ S := fun h ↦ by rcases Finset.mem_image.mp h with ⟨c, _, rfl⟩; exact huS ⟨c, rfl⟩
  have h1 : Fintype.card F + 1 ≤ (insert u S).card := by
    rw [Finset.card_insert_of_notMem huS',
      Finset.card_image_of_injective _ (RingHom.injective (algebraMap F E)), Finset.card_univ]
  have h2 := (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hroot u hu, hS_sub⟩)).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
  omega

private lemma ker_evalLinearMap_X_sub_C_pow_pred {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {ζ : E} (hζ : ζ ≠ 0) :
    LinearMap.ker (PaperLib.LinearizedPolynomial.evalLinearMap (F := F) (K := E)
      (q := Fintype.card F) (TauCeti.OreExtension.X -
        TauCeti.OreExtension.C (ζ ^ (Fintype.card F - 1)))) = Submodule.span F {ζ} := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hev (x : E) :
      PaperLib.LinearizedPolynomial.evalLinearMap (F := F) (K := E) (q := Fintype.card F)
        (TauCeti.OreExtension.X - TauCeti.OreExtension.C (ζ ^ (Fintype.card F - 1))) x =
      x ^ Fintype.card F - ζ ^ (Fintype.card F - 1) * x := by
    rw [map_sub, LinearMap.sub_apply, PaperLib.LinearizedPolynomial.evalLinearMap_X,
      PaperLib.LinearizedPolynomial.evalLinearMap_C, AlgHom.toLinearMap_apply,
      PaperLib.LinearizedPolynomial.frobeniusAlgHom_apply]; rfl
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun x hx ↦ ?_)
  · rw [LinearMap.mem_ker, hev, sub_eq_zero] at hx
    have hq_pow : (x / ζ) ^ Fintype.card F = x / ζ := by
      rw [div_pow, hx, show ζ ^ Fintype.card F = ζ ^ (Fintype.card F - 1) * ζ by
        rw [← pow_succ, Nat.sub_add_cancel hq]]
      have hζq1 : ζ ^ (Fintype.card F - 1) ≠ 0 := pow_ne_zero _ hζ; field_simp [hζq1, hζ]
    obtain ⟨c, hc⟩ := mem_range_algebraMap_of_pow_card_eq hq_pow
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, hc, div_mul_cancel₀ x hζ]⟩
  · rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, LinearMap.mem_ker, hev, ← pow_succ,
      Nat.sub_add_cancel hq, sub_self]

private lemma natDegree_qPoly_X_sub_C {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (a : E) : (TauCeti.OreExtension.X - TauCeti.OreExtension.C a :
      PaperLib.LinearizedPolynomial.QPoly F E (Fintype.card F)).natDegree = 1 := by
  refine le_antisymm (TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_)
    (TauCeti.OreExtension.le_natDegree_of_ne_zero (n := 1) (by
      rw [TauCeti.OreExtension.coeff_sub, TauCeti.OreExtension.coeff_X,
        TauCeti.OreExtension.coeff_C]; simp))
  rw [TauCeti.OreExtension.coeff_sub, TauCeti.OreExtension.coeff_X, TauCeti.OreExtension.coeff_C]
  simp [show i ≠ 1 by omega, show i ≠ 0 by omega]

private lemma linearIndependent_card_le_natDegree_of_evalLinearMap_eq_zero {F E : Type*}
    [Field F] [Fintype F] [Field E] [Algebra F E] :
    ∀ {m : ℕ} {P : PaperLib.LinearizedPolynomial.QPoly F E (Fintype.card F)}, P ≠ 0 →
      ∀ {v : Fin m → E}, LinearIndependent F v →
      (∀ j : Fin m, PaperLib.LinearizedPolynomial.evalLinearMap P (v j) = 0) → m ≤ P.natDegree
  | 0, _, _, _, _, _ => Nat.zero_le _
  | m + 1, P, hP0, v, hv, hker => by
    let q : ℕ := Fintype.card F; have hq : 1 ≤ q := Fintype.card_pos
    let ζ : E := v 0; have hζ : ζ ≠ 0 := hv.ne_zero 0
    let B : PaperLib.LinearizedPolynomial.QPoly F E q :=
      TauCeti.OreExtension.X - TauCeti.OreExtension.C (ζ ^ (q - 1))
    obtain ⟨Q, rfl⟩ := (PaperLib.LinearizedPolynomial.isRightDvd_iff B P).mp
      ((PaperLib.LinearizedPolynomial.isRightDvd_X_sub_C_pow_pred_iff hζ hq P).mpr (hker 0))
    have hdegP : (Q * B).natDegree = Q.natDegree + 1 := by
      rw [TauCeti.OreExtension.natDegree_mul PaperLib.LinearizedPolynomial.frobeniusAlgHom_injective
        (left_ne_zero_of_mul hP0) (right_ne_zero_of_mul hP0), natDegree_qPoly_X_sub_C]
    let w : Fin m → E := fun i ↦ PaperLib.LinearizedPolynomial.evalLinearMap B (v i.succ)
    have hw_li : LinearIndependent F w := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hmap :
          PaperLib.LinearizedPolynomial.evalLinearMap B (∑ j : Fin m, c j • v j.succ) = 0 := by
        rw [map_sum]; simp_rw [map_smul]; exact hc
      have hmem : (∑ j : Fin m, c j • v j.succ) ∈ Submodule.span F {ζ} := by
        rw [← ker_evalLinearMap_X_sub_C_pow_pred hζ]; exact hmap
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
      have hcons : ∑ k : Fin (m + 1), (Fin.cons (-a) c : Fin (m + 1) → F) k • v k = 0 := by
        rw [Fin.sum_univ_succ]; change (-a) • ζ + ∑ j : Fin m, c j • v j.succ = 0
        rw [neg_smul, ← ha, neg_add_cancel]
      simpa using Fintype.linearIndependent_iff.mp hv (Fin.cons (-a) c) hcons i.succ
    have hm_le := linearIndependent_card_le_natDegree_of_evalLinearMap_eq_zero
      (left_ne_zero_of_mul hP0) hw_li fun j ↦ by
      dsimp only [w]; rw [← PaperLib.LinearizedPolynomial.evalLinearMap_mul]; exact hker j.succ
    omega

private lemma finite_ker_evalLinearMap {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {P : PaperLib.LinearizedPolynomial.QPoly F E (Fintype.card F)} (hP0 : P ≠ 0) :
    Module.Finite F (LinearMap.ker (PaperLib.LinearizedPolynomial.evalLinearMap P)) := by
  let K := LinearMap.ker (PaperLib.LinearizedPolynomial.evalLinearMap P); by_contra hnot
  have hle_rank : ((P.natDegree + 1 : ℕ) : Cardinal) ≤ Module.rank F K :=
    (by simp : ((P.natDegree + 1 : ℕ) : Cardinal) ≤ Cardinal.aleph0).trans
      (not_lt.mp fun hlt ↦ hnot (Module.rank_lt_aleph0_iff.mp hlt))
  obtain ⟨u, hu_li⟩ := exists_linearIndependent_of_le_rank hle_rank
  have hle := linearIndependent_card_le_natDegree_of_evalLinearMap_eq_zero hP0
    (hu_li.map' K.subtype K.ker_subtype) fun j ↦ (u j).2; omega

/-- Root-space dimension bound: for `1 ≤ k` and nonzero `P ∈ degreeLt F E |F| k`,
`Module.finrank F (LinearMap.ker (PaperLib.LinearizedPolynomial.evalLinearMap P)) ≤ k - 1`. -/
theorem finrank_ker_qLinearizedEval_le {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {k : ℕ} (hk : 1 ≤ k)
    {P : PaperLib.LinearizedPolynomial.QPoly F E (Fintype.card F)}
    (hP_mem : P ∈ PaperLib.LinearizedPolynomial.degreeLt F E (Fintype.card F) k) (hP0 : P ≠ 0) :
    Module.finrank F (LinearMap.ker (PaperLib.LinearizedPolynomial.evalLinearMap P)) ≤ k - 1 := by
  have _ := finite_ker_evalLinearMap hP0
  let b := Module.finBasis F (LinearMap.ker (PaperLib.LinearizedPolynomial.evalLinearMap P))
  have hle := linearIndependent_card_le_natDegree_of_evalLinearMap_eq_zero hP0
    (b.linearIndependent.map' (LinearMap.ker _).subtype (LinearMap.ker _).ker_subtype)
    fun j ↦ (b j).2
  have hdeg := (PaperLib.LinearizedPolynomial.mem_degreeLt_iff.mp hP_mem).resolve_left hP0; omega

/-- Lower bound on the image dimension of a nonzero `|F|`-linearized evaluation map. -/
theorem finrank_range_qLinearizedEval_ge {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {k : ℕ} (hk : 1 ≤ k)
    {P : PaperLib.LinearizedPolynomial.QPoly F E (Fintype.card F)}
    (hP_mem : P ∈ PaperLib.LinearizedPolynomial.degreeLt F E (Fintype.card F) k) (hP0 : P ≠ 0) :
    Module.finrank F E - (k - 1) ≤
      Module.finrank F (LinearMap.range (PaperLib.LinearizedPolynomial.evalLinearMap P)) := by
  have hrn :=
    LinearMap.finrank_range_add_finrank_ker (PaperLib.LinearizedPolynomial.evalLinearMap P)
  have hker := finrank_ker_qLinearizedEval_le hk hP_mem hP0; omega

/-- **Moore matrix determinant criterion**: `(frobeniusMooreMatrix F E k g).det ≠ 0` iff `g` is
`F`-linearly independent. -/
theorem mooreMatrix_det_ne_zero_iff {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {k : ℕ} (g : Fin k → E) :
    (frobeniusMooreMatrix F E k g).det ≠ 0 ↔ LinearIndependent F g := by
  classical
  constructor
  · intro hdet
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    rw [Fintype.linearIndependent_iff]; intro c hc j
    let v : Fin k → E := fun r ↦ algebraMap F E (c r)
    have hv0 : (frobeniusMooreMatrix F E k g).mulVec v = 0 := by
      ext i; simp only [Matrix.mulVec, dotProduct, frobeniusMooreMatrix_apply, Pi.zero_apply, v]
      let φ := PaperLib.LinearizedPolynomial.frobeniusAlgHom F E (Fintype.card F)
      have hsum : φ^[i.val] (∑ r : Fin k, algebraMap F E (c r) * g r) =
          ∑ r : Fin k, φ^[i.val] (algebraMap F E (c r) * g r) := by
        induction i.val with
        | zero => simp | succ n ih => simp only [Function.iterate_succ_apply']; rw [ih, map_sum]
      rw [← show φ^[i.val] (∑ r : Fin k, algebraMap F E (c r) * g r) = 0 by
        rw [PaperLib.LinearizedPolynomial.frobeniusAlgHom_iterate_apply,
          show ∑ r : Fin k, algebraMap F E (c r) * g r = 0 by simpa [Algebra.smul_def] using hc,
          zero_pow (pow_ne_zero _ Fintype.card_ne_zero)], hsum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [PaperLib.LinearizedPolynomial.frobeniusAlgHom_iterate_apply, mul_pow, ← map_pow,
          FiniteField.pow_card_pow, mul_comm]
    exact (algebraMap F E).injective
      (by simpa [v] using congrFun (hinj (hv0.trans (Matrix.mulVec_zero _).symm)) j)
  · intro hg; rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Matrix.det_fin_zero]; exact one_ne_zero
    · by_contra hdet0
      have hnotu : ¬ IsUnit (frobeniusMooreMatrix F E k g) := by
        rw [Matrix.isUnit_iff_isUnit_det]; simpa [isUnit_iff_ne_zero] using hdet0
      obtain ⟨f₁, f₂, hfeq, hfne⟩ :=
        Function.not_injective_iff.mp (mt Matrix.vecMul_injective_iff_isUnit.mp hnotu)
      let f : Fin k → E := f₁ - f₂; have hf0 : f ≠ 0 := sub_ne_zero.mpr hfne
      have hvecmul : (frobeniusMooreMatrix F E k g).vecMul f = 0 := by
        simp only [f, Matrix.sub_vecMul, hfeq, sub_self]
      let P : PaperLib.LinearizedPolynomial.QPoly F E (Fintype.card F) :=
        ∑ i : Fin k, TauCeti.OreExtension.monomial i.1 (f i)
      have hcoeff (i : Fin k) : P.coeff i.1 = f i := by
        simp only [P, TauCeti.OreExtension.finsetSum_coeff, TauCeti.OreExtension.coeff_monomial]
        exact (Finset.sum_eq_single i (fun r _ hri ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (Fin.ext h) hri) fun hm ↦ absurd (Finset.mem_univ i) hm).trans (by simp)
      have hP0 : P ≠ 0 := fun h0 ↦ hf0 (funext fun i ↦ by
        rw [← hcoeff i, h0, TauCeti.OreExtension.coeff_zero]; rfl)
      have hP_deg : P.natDegree < k :=
        (TauCeti.OreExtension.natDegree_le_iff.mpr fun j hj ↦ by
          simp only [P, TauCeti.OreExtension.finsetSum_coeff, TauCeti.OreExtension.coeff_monomial]
          exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr (by omega)).trans_lt
          (Nat.sub_lt hk zero_lt_one)
      have hP_eval (j : Fin k) : PaperLib.LinearizedPolynomial.evalLinearMap P (g j) = 0 := by
        have hMj := congrFun hvecmul j
        simp only [Matrix.vecMul, dotProduct, frobeniusMooreMatrix_apply, Pi.zero_apply] at hMj
        rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ ↦
          PaperLib.LinearizedPolynomial.evalLinearMap_monomial (F := F) i.1 (f i) (g j), hMj]
      have hle := linearIndependent_card_le_natDegree_of_evalLinearMap_eq_zero hP0 hg hP_eval; omega

/-- Unit characterization of square Moore matrices. -/
theorem mooreMatrix_isUnit_iff {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k : ℕ} (g : Fin k → E) : IsUnit (frobeniusMooreMatrix F E k g) ↔ LinearIndependent F g :=
  (Matrix.isUnit_iff_isUnit_det _).trans (isUnit_iff_ne_zero.trans (mooreMatrix_det_ne_zero_iff g))

/-- The `E`-linear evaluation map from `PaperLib.LinearizedPolynomial.degreeLt F E |F| k` to
`ν → E`. -/
@[expose] noncomputable def gabidulinEvalMap (F E : Type*) [Field F] [Fintype F] [Field E]
    [Algebra F E] {ν : Type*} (g : ν → E) (k : ℕ) :
    PaperLib.LinearizedPolynomial.degreeLt F E (Fintype.card F) k →ₗ[E] (ν → E) where
  toFun P j := PaperLib.LinearizedPolynomial.evalLinearMap P.1 (g j)
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp [PaperLib.LinearizedPolynomial.evalLinearMap_smul]

/-- Pointwise evaluation formula for `gabidulinEvalMap`. -/
@[simp, grind =] theorem gabidulinEvalMap_apply (F E : Type*) [Field F] [Fintype F] [Field E]
    [Algebra F E] {ν : Type*} (g : ν → E) (k : ℕ)
    (P : PaperLib.LinearizedPolynomial.degreeLt F E (Fintype.card F) k) (j : ν) :
    gabidulinEvalMap F E g k P j = PaperLib.LinearizedPolynomial.evalLinearMap P.1 (g j) := rfl

/-- The `F`-linear matrix Gabidulin code in `Matrix μ ν F`. -/
@[expose] noncomputable def matrixGabidulinCode {F E μ ν : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite μ] (γ : Module.Basis μ F E) (g : ν → E) (k : ℕ) :
    Submodule F (Matrix μ ν F) :=
  ((LinearMap.range (gabidulinEvalMap F E g k)).restrictScalars F).map
    (PaperLib.Module.Basis.coordMatrixEquiv γ ν).toLinearMap

/-- Membership characterization for `matrixGabidulinCode`. -/
@[grind =] theorem mem_matrixGabidulinCode_iff {F E μ ν : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Finite μ] (γ : Module.Basis μ F E) (g : ν → E) (k : ℕ)
    (M : Matrix μ ν F) :
    M ∈ matrixGabidulinCode γ g k ↔
      ∃ P ∈ PaperLib.LinearizedPolynomial.degreeLt F E (Fintype.card F) k,
        PaperLib.Module.Basis.coordMatrixEquiv γ ν
          (fun j ↦ PaperLib.LinearizedPolynomial.evalLinearMap P (g j)) = M := by
  simp only [matrixGabidulinCode, Submodule.mem_map, Submodule.restrictScalars_mem,
    LinearMap.mem_range, LinearEquiv.coe_coe, Subtype.exists]
  exact ⟨fun ⟨_, ⟨P, hP, h1⟩, h2⟩ ↦ ⟨P, hP, by
      change (PaperLib.Module.Basis.coordMatrixEquiv γ ν)
        (gabidulinEvalMap F E g k ⟨P, hP⟩) = M; rw [h1, h2]⟩,
    fun ⟨P, hP, h⟩ ↦ ⟨_, ⟨P, hP, rfl⟩, h⟩⟩

private lemma injective_gabidulinEvalMap {F E ν : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Fintype ν] {g : ν → E} (hg : LinearIndependent F g) {k : ℕ}
    (hkn : k ≤ Fintype.card ν) : Function.Injective (gabidulinEvalMap F E g k) := by
  rw [injective_iff_map_eq_zero]; intro ⟨P, hP⟩ hzero; by_contra hne
  have hP0 : P ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hdeg := (PaperLib.LinearizedPolynomial.mem_degreeLt_iff.mp hP).resolve_left hP0
  have hle := linearIndependent_card_le_natDegree_of_evalLinearMap_eq_zero hP0
    (hg.comp _ (Fintype.equivFin ν).symm.injective) fun j ↦
    congrFun hzero ((Fintype.equivFin ν).symm j); omega

private lemma finrank_matrixGabidulinCode {F E μ ν : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Fintype μ] [Fintype ν] (γ : Module.Basis μ F E) {g : ν → E}
    (hg : LinearIndependent F g) {k : ℕ} (hkn : k ≤ Fintype.card ν) :
    Module.finrank F (matrixGabidulinCode γ g k) = Fintype.card μ * k := by
  have hE : Module.finrank E (LinearMap.range (gabidulinEvalMap F E g k)) = k := by
    rw [LinearMap.finrank_range_of_inj (injective_gabidulinEvalMap hg hkn),
      PaperLib.LinearizedPolynomial.finrank_degreeLt]
  have hmul := Module.finrank_mul_finrank F E (LinearMap.range (gabidulinEvalMap F E g k))
  change Module.finrank F E * Module.finrank E (LinearMap.range (gabidulinEvalMap F E g k)) =
    Module.finrank F ((LinearMap.range (gabidulinEvalMap F E g k)).restrictScalars F) at hmul
  have hmap := (Submodule.equivMapOfInjective
    (PaperLib.Module.Basis.coordMatrixEquiv γ ν).toLinearMap
    (PaperLib.Module.Basis.coordMatrixEquiv γ ν).injective
    ((LinearMap.range (gabidulinEvalMap F E g k)).restrictScalars F)).finrank_eq.symm
  change Module.finrank F (matrixGabidulinCode γ g k) = _ at hmap
  rw [hmap, ← hmul, Module.finrank_eq_card_basis γ, hE]

private lemma finrank_map_add_finrank_inf_ker {F M N : Type*} [Field F] [AddCommGroup M]
    [Module F M] [AddCommGroup N] [Module F N] (f : M →ₗ[F] N) (W : Submodule F M)
    [Module.Finite F W] :
    Module.finrank F (W.map f) + Module.finrank F ↥(W ⊓ LinearMap.ker f) = Module.finrank F W := by
  let g := f.domRestrict W
  have hrng : LinearMap.range g = W.map f := by
    ext y; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
      exists_prop, Submodule.mem_map, g]
  let e : LinearMap.ker g ≃ₗ[F] ↥(W ⊓ LinearMap.ker f) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker g; rwa [hrng, e.finrank_eq] at hrn

/-- **Gabidulin's MRD Theorem**: `matrixGabidulinCode γ g k` has `F`-dimension `|μ| * k`, minimum
rank distance `|ν| - k + 1`, attains the Singleton bound, and its transpose is MRD. -/
theorem gabidulinCode_isMaximumRankDistance {F E μ ν : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Fintype μ] [Fintype ν] (γ : Module.Basis μ F E) {g : ν → E}
    (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ν) :
    Module.finrank F (matrixGabidulinCode γ g k) = Fintype.card μ * k ∧
      minRankDist (matrixGabidulinCode γ g k : Set (Matrix μ ν F)) = Fintype.card ν - k + 1 ∧
      PaperLib.RankMetric.IsCode (Fintype.card ν - k + 1)
        (matrixGabidulinCode γ g k : Set (Matrix μ ν F)) ∧
      (matrixGabidulinCode γ g k : Set (Matrix μ ν F)).ncard =
        Fintype.card F ^ (Fintype.card μ * (Fintype.card ν - (Fintype.card ν - k + 1) + 1)) ∧
      PaperLib.RankMetric.IsMRDCode (Fintype.card ν - k + 1)
        (Matrix.transpose '' (matrixGabidulinCode γ g k : Set (Matrix μ ν F))) := by
  have _ : Module.Finite F E := Module.Finite.of_basis γ
  have hnm : Fintype.card ν ≤ Fintype.card μ := by
    simpa only [Module.finrank_eq_card_basis γ] using hg.fintype_card_le_finrank
  have hfinC := finrank_matrixGabidulinCode γ hg hkn; have hmu_pos : 0 < Fintype.card μ := by omega
  have hC_bot : matrixGabidulinCode γ g k ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfinC; have := Nat.mul_pos hmu_pos hk1; omega
  have hcode : PaperLib.RankMetric.IsCode (Fintype.card ν - k + 1)
      (matrixGabidulinCode γ g k : Set (Matrix μ ν F)) := by
    rw [PaperLib.RankMetric.isCode_submodule_iff]; intro M hM hM0
    obtain ⟨P, hP_mem, rfl⟩ := (mem_matrixGabidulinCode_iff γ g k M).mp hM
    have hP0 : P ≠ 0 := by
      rintro rfl; apply hM0; simp only [map_zero, LinearMap.zero_apply]
      exact (PaperLib.Module.Basis.coordMatrixEquiv γ ν).map_zero
    let W : Submodule F E := Submodule.span F (Set.range g)
    have _ : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range g)
    have hW_dim : Module.finrank F W = Fintype.card ν := finrank_span_eq_card hg
    let v : ν → E := fun j ↦ PaperLib.LinearizedPolynomial.evalLinearMap P (g j)
    have hsupp : PaperLib.Submodule.vecRankSupport F v =
        W.map (PaperLib.LinearizedPolynomial.evalLinearMap P) := by
      rw [PaperLib.Submodule.vecRankSupport_def, LinearMap.map_span, ← Set.range_comp]; rfl
    have hrn :=
      finrank_map_add_finrank_inf_ker (PaperLib.LinearizedPolynomial.evalLinearMap P) W
    have _ := finite_ker_evalLinearMap hP0
    have hinf_le := (Submodule.finrank_mono (inf_le_right : W ⊓ LinearMap.ker _ ≤ _)).trans
      (finrank_ker_qLinearizedEval_le hk1 hP_mem hP0)
    rw [PaperLib.Module.Basis.rank_coordMatrixEquiv γ v,
      PaperLib.Submodule.vecRankWeight_def, hsupp]; omega
  obtain ⟨M, hM, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_bot
  have hC_nt : (matrixGabidulinCode γ g k : Set (Matrix μ ν F)).Nontrivial :=
    ⟨M, hM, 0, (matrixGabidulinCode γ g k).zero_mem, hM0⟩
  have hdist_ge := (le_minRankDist_iff hC_nt).mpr hcode
  have hbd := rankMetric_singletonBound_finrank_of_card_le hC_bot hnm; rw [hfinC] at hbd
  have hsub_le := Nat.le_of_mul_le_mul_left hbd hmu_pos
  have hdist_le_n := (minRankDist_le_card hC_nt).trans (min_le_right _ _)
  have hsub_exp : Fintype.card ν - (Fintype.card ν - k + 1) + 1 = k := by omega
  have hncard_C : (matrixGabidulinCode γ g k : Set (Matrix μ ν F)).ncard =
      Fintype.card F ^ (Fintype.card μ * k) := by
    rw [← Nat.card_coe_set_eq]
    exact (natCard_submodule_eq_card_pow_finrank (matrixGabidulinCode γ g k)).trans (by rw [hfinC])
  refine ⟨hfinC, by omega, hcode, by rwa [hsub_exp], ?_⟩
  rw [PaperLib.RankMetric.isMRDCode_iff, isCode_transpose_iff,
    Set.ncard_image_of_injective _ Matrix.transpose_injective, hncard_C,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsub_exp]
  exact ⟨by omega, by omega, hnm, hcode, rfl⟩

/-- When `|μ| ≤ |ν|`, `matrixGabidulinCode γ g k` directly satisfies
`PaperLib.RankMetric.IsMRDCode`. -/
theorem gabidulinCode_isMRDCode_of_card_le {F E μ ν : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Fintype μ] [Fintype ν] (γ : Module.Basis μ F E) {g : ν → E}
    (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ν)
    (hmn : Fintype.card μ ≤ Fintype.card ν) :
    PaperLib.RankMetric.IsMRDCode (Fintype.card ν - k + 1)
      (matrixGabidulinCode γ g k : Set (Matrix μ ν F)) := by
  obtain ⟨_, _, hcode, hncard, _⟩ := gabidulinCode_isMaximumRankDistance γ hg hk1 hkn
  have _ : Module.Finite F E := Module.Finite.of_basis γ
  have hnm : Fintype.card ν ≤ Fintype.card μ := by
    simpa only [Module.finrank_eq_card_basis γ] using hg.fintype_card_le_finrank
  rw [PaperLib.RankMetric.isMRDCode_iff, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact ⟨by omega, by omega, hmn, hcode, by rw [hncard, le_antisymm hmn hnm]⟩

end MooreAndGabidulin

/-! ### 4. MRD Duality -/

section MRDDuality

private lemma dual_isMRDCode_aux {F m n : Type*} [Field F] [Finite F] [Fintype m] [Fintype n]
    {D : Submodule F (Matrix m n F)} (hmn : Fintype.card m ≤ Fintype.card n) (hDtop : D ≠ ⊤)
    (hDmrd : PaperLib.RankMetric.IsMRDCode (minRankDist (D : Set (Matrix m n F)))
      (D : Set (Matrix m n F))) :
    PaperLib.RankMetric.IsMRDCode (Fintype.card m - minRankDist (D : Set (Matrix m n F)) + 2)
      (PaperLib.RankMetric.delsarteDual F D : Set (Matrix m n F)) := by
  let _ := Fintype.ofFinite F
  rcases (PaperLib.RankMetric.isMRDCode_submodule_iff D).mp hDmrd with ⟨hd1, hdm, _, _, hdim⟩
  simp only [Nat.card_eq_fintype_card, Module.finrank_self, one_mul] at hdm hdim
  have hd_gt : 1 < minRankDist (D : Set (Matrix m n F)) := by
    by_contra! hdle
    rw [le_antisymm hdle hd1, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card m)] at hdim
    exact hDtop (Submodule.eq_top_of_finrank_eq (by
      rw [hdim, Module.finrank_matrix, Module.finrank_self, mul_one, mul_comm]))
  set k := Fintype.card m - minRankDist (D : Set (Matrix m n F)) + 1
  simpa only [show k + 1 = Fintype.card m - minRankDist (D : Set (Matrix m n F)) + 2 by omega]
    using PaperLib.RankMetric.isMRDCode_delsarteDual (F₀ := F) (by omega : 1 ≤ k)
      (by omega : k < Fintype.card m) hmn D (by
        rwa [show Fintype.card m - k + 1 = minRankDist (D : Set (Matrix m n F)) by omega])

/-- Dual minimum rank distance formula for a proper MRD code `C : Submodule F (Matrix m n F)`. -/
theorem rankMetric_dualCode_minRankDist_eq {F m n : Type*} [Field F] [Finite F] [Fintype m]
    [Fintype n] {C : Submodule F (Matrix m n F)}
    (hC : PaperLib.RankMetric.IsMRDCode (minRankDist (C : Set (Matrix m n F)))
      (C : Set (Matrix m n F)))
    (htop : C ≠ ⊤) :
    minRankDist (PaperLib.RankMetric.delsarteDual F C : Set (Matrix m n F)) =
      Fintype.card m - minRankDist (C : Set (Matrix m n F)) + 2 := by
  have hmn : Fintype.card m ≤ Fintype.card n := by
    simpa only [Nat.card_eq_fintype_card] using ((PaperLib.RankMetric.isMRDCode_iff).mp hC).2.2.1
  exact isMRDCode_minRankDist_eq (dual_isMRDCode_aux hmn htop hC)

/-- **Delsarte's MRD Duality Theorem**: for a proper nonzero linear code `C` with `|m| ≤ |n|`,
`C` is MRD iff `PaperLib.RankMetric.delsarteDual F C` is MRD. -/
theorem rankMetric_dualCode_isMRD_iff {F m n : Type*} [Field F] [Finite F] [Fintype m]
    [Fintype n] {C : Submodule F (Matrix m n F)} (hmn : Fintype.card m ≤ Fintype.card n)
    (hbot : C ≠ ⊥) (htop : C ≠ ⊤) :
    PaperLib.RankMetric.IsMRDCode (minRankDist (C : Set (Matrix m n F))) (C : Set (Matrix m n F)) ↔
      PaperLib.RankMetric.IsMRDCode
        (minRankDist (PaperLib.RankMetric.delsarteDual F C : Set (Matrix m n F)))
        (PaperLib.RankMetric.delsarteDual F C : Set (Matrix m n F)) := by
  have hfwd : ∀ D : Submodule F (Matrix m n F), D ≠ ⊤ →
      PaperLib.RankMetric.IsMRDCode (minRankDist (D : Set (Matrix m n F)))
        (D : Set (Matrix m n F)) →
      PaperLib.RankMetric.IsMRDCode
        (minRankDist (PaperLib.RankMetric.delsarteDual F D : Set (Matrix m n F)))
        (PaperLib.RankMetric.delsarteDual F D : Set (Matrix m n F)) := fun D hDt hDm ↦ by
    have hdm := dual_isMRDCode_aux hmn hDt hDm; rwa [← isMRDCode_minRankDist_eq hdm] at hdm
  refine ⟨hfwd C htop, fun hdual ↦ ?_⟩
  have hsum := PaperLib.RankMetric.finrank_add_finrank_delsarteDual F C
  rw [Module.finrank_self, one_mul] at hsum
  have htop_dim : Module.finrank F (Matrix m n F) = Fintype.card m * Fintype.card n := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one]
  have hdual_top : PaperLib.RankMetric.delsarteDual F C ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, htop_dim] at hsum; exact hbot (Submodule.finrank_eq_zero.mp (by omega))
  simpa only [PaperLib.RankMetric.delsarteDual_delsarteDual] using
    hfwd (PaperLib.RankMetric.delsarteDual F C) hdual_top hdual

/-- Combined MRD duality statement giving both `IsMRDCode` on `delsarteDual F C` and the exact
dual minimum rank distance formula. -/
theorem rankMetric_dualCode_isMRD_and_minRankDist {F m n : Type*} [Field F] [Finite F]
    [Fintype m] [Fintype n] {C : Submodule F (Matrix m n F)}
    (hC : PaperLib.RankMetric.IsMRDCode (minRankDist (C : Set (Matrix m n F)))
      (C : Set (Matrix m n F)))
    (htop : C ≠ ⊤) :
    PaperLib.RankMetric.IsMRDCode
        (minRankDist (PaperLib.RankMetric.delsarteDual F C : Set (Matrix m n F)))
        (PaperLib.RankMetric.delsarteDual F C : Set (Matrix m n F)) ∧
      minRankDist (PaperLib.RankMetric.delsarteDual F C : Set (Matrix m n F)) =
        Fintype.card m - minRankDist (C : Set (Matrix m n F)) + 2 := by
  let _ := Fintype.ofFinite F
  rcases (PaperLib.RankMetric.isMRDCode_iff).mp hC with ⟨hd1, hdm, hmn, _, hcard⟩
  simp only [Nat.card_eq_fintype_card] at hdm hmn hcard
  have hC_bot : C ≠ ⊥ := fun hbot ↦ by
    have hlt : 1 < (C : Set (Matrix m n F)).ncard := hcard.symm ▸
      Nat.one_lt_pow (Nat.mul_ne_zero (by omega) (by omega)) Fintype.one_lt_card
    rw [hbot, Submodule.bot_coe, Set.ncard_singleton] at hlt; omega
  exact ⟨(rankMetric_dualCode_isMRD_iff hmn hC_bot htop).mp hC,
    rankMetric_dualCode_minRankDist_eq hC htop⟩

/-- Symmetric transpose form of **Delsarte's MRD Duality Theorem** when `|n| ≤ |m|`. -/
theorem rankMetric_dualCode_isMRD_iff_transpose {F m n : Type*} [Field F] [Finite F]
    [Fintype m] [Fintype n] {C : Submodule F (Matrix m n F)}
    (hnm : Fintype.card n ≤ Fintype.card m) (hbot : C ≠ ⊥) (htop : C ≠ ⊤) :
    PaperLib.RankMetric.IsMRDCode (minRankDist (C : Set (Matrix m n F)))
        (Matrix.transpose '' (C : Set (Matrix m n F))) ↔
      PaperLib.RankMetric.IsMRDCode
        (minRankDist (PaperLib.RankMetric.delsarteDual F C : Set (Matrix m n F)))
        (Matrix.transpose '' (PaperLib.RankMetric.delsarteDual F C : Set (Matrix m n F))) := by
  let e := transposeLinearEquiv F m n; let CT : Submodule F (Matrix n m F) := C.map e.toLinearMap
  have htp_symm (A B : Matrix m n F) :
      PaperLib.RankMetric.tracePairing F (e.toLinearMap A) (e.toLinearMap B) =
        PaperLib.RankMetric.tracePairing F A B := by
    change PaperLib.RankMetric.tracePairing F Aᵀ Bᵀ = PaperLib.RankMetric.tracePairing F A B
    simp only [PaperLib.RankMetric.tracePairing_apply]; congr 1; rw [Finset.sum_comm]; rfl
  have hCT_set : (CT : Set (Matrix n m F)) = Matrix.transpose '' (C : Set (Matrix m n F)) := by
    ext X; simp [CT, e, transposeLinearEquiv]
  have hdual_eq : PaperLib.RankMetric.delsarteDual F CT =
      (PaperLib.RankMetric.delsarteDual F C).map e.toLinearMap := by
    ext Y; simp only [PaperLib.RankMetric.mem_delsarteDual_iff, Submodule.mem_map, CT]; constructor
    · intro hY; refine ⟨Yᵀ, fun X hXC ↦ ?_, Matrix.transpose_transpose Y⟩
      have h0 := hY (e.toLinearMap X) ⟨X, hXC, rfl⟩
      rwa [show Y = e.toLinearMap Yᵀ from (Matrix.transpose_transpose Y).symm, htp_symm] at h0
    · rintro ⟨Z, hZ, rfl⟩ _ ⟨X, hXC, rfl⟩; rw [htp_symm]; exact hZ X hXC
  have hdual_set : (PaperLib.RankMetric.delsarteDual F CT : Set (Matrix n m F)) =
      Matrix.transpose '' (PaperLib.RankMetric.delsarteDual F C : Set (Matrix m n F)) := by
    rw [hdual_eq]; ext X; simp [e, transposeLinearEquiv]
  have hCT_bot : CT ≠ ⊥ := fun h ↦ by
    obtain ⟨X, hXC, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hmem : e X ∈ CT := ⟨X, hXC, rfl⟩
    rw [h, Submodule.mem_bot] at hmem; exact hX0 (e.injective (hmem.trans (map_zero e).symm))
  have hCT_top : CT ≠ ⊤ := fun h ↦ htop (eq_top_iff.mpr fun X _ ↦ by
    obtain ⟨Y, hYC, hYX⟩ := h ▸ (Submodule.mem_top : e X ∈ ⊤); rwa [← e.injective hYX])
  simpa only [hCT_set, hdual_set, minRankDist_transpose] using
    rankMetric_dualCode_isMRD_iff hnm hCT_bot hCT_top

end MRDDuality

/-! ### 5. Column Subcodes, Rank-Weight Distribution, and MacWilliams Identities -/

section RavagnaniMacWilliams

/-- The `F`-submodule of `m × n` matrices whose column space is contained in `V ≤ (m → F)`. -/
@[expose] def colAmbient {F m n : Type*} [Field F] [Fintype n] (V : Submodule F (m → F)) :
    Submodule F (Matrix m n F) where
  carrier := {X | LinearMap.range X.mulVecLin ≤ V}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq, Matrix.mulVecLin_add]
    exact (LinearMap.range_add_le _ _).trans (sup_le hX hY)
  smul_mem' c {X} hX := by
    rw [Set.mem_ofPred_eq]; rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]; exact V.smul_mem c (hX ⟨v, rfl⟩)

/-- Membership in `colAmbient V` means `LinearMap.range X.mulVecLin ≤ V`. -/
@[simp, grind =]
theorem mem_colAmbient_iff {F m n : Type*} [Field F] [Fintype n]
    {V : Submodule F (m → F)} {X : Matrix m n F} :
    X ∈ colAmbient V ↔ LinearMap.range X.mulVecLin ≤ V := Iff.rfl

/-- Membership in `colAmbient V` holds iff every column of `X` belongs to `V`. -/
theorem mem_colAmbient_iff_forall_col {F m n : Type*} [Field F] [Fintype n]
    {V : Submodule F (m → F)} {X : Matrix m n F} :
    X ∈ colAmbient V ↔ ∀ j : n, X.col j ∈ V := by
  rw [mem_colAmbient_iff, Matrix.range_mulVecLin, Submodule.span_le]
  simp only [Set.range_subset_iff]; rfl

/-- Column subcode `colSubcode C V := C ⊓ colAmbient V`. -/
@[expose] def colSubcode {F m n : Type*} [Field F] [Fintype n]
    (C : Submodule F (Matrix m n F)) (V : Submodule F (m → F)) : Submodule F (Matrix m n F) :=
  C ⊓ colAmbient V

/-- Membership characterization for `colSubcode`. -/
@[simp, grind =]
theorem mem_colSubcode_iff {F m n : Type*} [Field F] [Fintype n]
    {C : Submodule F (Matrix m n F)} {V : Submodule F (m → F)} {X : Matrix m n F} :
    X ∈ colSubcode C V ↔ X ∈ C ∧ LinearMap.range X.mulVecLin ≤ V := Iff.rfl

private def colAmbientEquivPi {F m n : Type*} [Field F] [Fintype n]
    (V : Submodule F (m → F)) : colAmbient (n := n) V ≃ₗ[F] (n → V) where
  toFun X j := ⟨X.1.col j, mem_colAmbient_iff_forall_col.mp X.2 j⟩
  invFun f :=
    ⟨Matrix.of fun i j ↦ (f j : m → F) i, mem_colAmbient_iff_forall_col.mpr fun j ↦ (f j).2⟩
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  right_inv _ := funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
  map_add' _ _ := funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)

private lemma finrank_colAmbient {F m n : Type*} [Field F] [Finite m] [Fintype n]
    (V : Submodule F (m → F)) :
    Module.finrank F (colAmbient (n := n) V) = Fintype.card n * Module.finrank F V := by
  rw [(colAmbientEquivPi V).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

private lemma delsarteDual_colAmbient {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (V : Submodule F (m → F)) :
    PaperLib.RankMetric.delsarteDual F (colAmbient (n := n) V) =
      colAmbient (n := n) (Submodule.euclideanDual V) := by
  classical
  ext Y; rw [PaperLib.RankMetric.mem_delsarteDual_iff, mem_colAmbient_iff_forall_col]; constructor
  · intro hY j; rw [Submodule.mem_euclideanDual]; intro v hv
    let X : Matrix m n F := Matrix.of fun i k ↦ if k = j then v i else 0
    have hX : X ∈ colAmbient (n := n) V := by
      rw [mem_colAmbient_iff_forall_col]; intro k; by_cases hk : k = j
      · subst hk; convert hv using 1; ext i; simp [X]
      · convert V.zero_mem using 1; ext i; simp [X, hk]
    have htp := hY X hX; rw [PaperLib.RankMetric.tracePairing_apply, Finset.sum_comm] at htp
    rw [Finset.sum_eq_single j (fun k _ hk ↦ Finset.sum_eq_zero fun i _ ↦ by simp [X, hk])
      fun hj ↦ absurd (Finset.mem_univ j) hj] at htp
    simpa [X, dotProduct, Matrix.col, Algebra.trace_algebraMap] using htp
  · intro hY X hX; rw [mem_colAmbient_iff_forall_col] at hX
    rw [PaperLib.RankMetric.tracePairing_apply, Finset.sum_comm, Finset.sum_eq_zero fun k _ ↦ by
      simpa [dotProduct, Matrix.col] using (Submodule.mem_euclideanDual.mp (hY k)) (X.col k) (hX k),
      map_zero]

private lemma delsarteDual_inf {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (U W : Submodule F (Matrix m n F)) :
    PaperLib.RankMetric.delsarteDual F (U ⊓ W) =
      PaperLib.RankMetric.delsarteDual F U ⊔ PaperLib.RankMetric.delsarteDual F W := by
  have hsup (A B : Submodule F (Matrix m n F)) :
      PaperLib.RankMetric.delsarteDual F (A ⊔ B) =
        PaperLib.RankMetric.delsarteDual F A ⊓ PaperLib.RankMetric.delsarteDual F B := by
    ext Y; simp only [PaperLib.RankMetric.mem_delsarteDual_iff, Submodule.mem_inf]
    refine ⟨fun h ↦ ⟨fun X hX ↦ h X (Submodule.mem_sup_left hX),
      fun X hX ↦ h X (Submodule.mem_sup_right hX)⟩, fun ⟨hA, hB⟩ X hX ↦ ?_⟩
    rcases Submodule.mem_sup.mp hX with ⟨a, ha, b, hb, rfl⟩
    rw [map_add, LinearMap.add_apply, hA a ha, hB b hb, add_zero]
  rw [show U ⊓ W = PaperLib.RankMetric.delsarteDual F
      (PaperLib.RankMetric.delsarteDual F U ⊔ PaperLib.RankMetric.delsarteDual F W) by
    rw [hsup, PaperLib.RankMetric.delsarteDual_delsarteDual,
      PaperLib.RankMetric.delsarteDual_delsarteDual],
    PaperLib.RankMetric.delsarteDual_delsarteDual]

/-- **Column-subcode Delsarte dual dimension formula** (Ravagnani 2016), proved directly from
`PaperLib.RankMetric.tracePairing` and `Submodule.euclideanDual`. -/
theorem finrank_colSubcode_delsarteDual {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (C : Submodule F (Matrix m n F)) (V : Submodule F (m → F)) :
    Module.finrank F (colSubcode C (Submodule.euclideanDual V)) +
        Fintype.card n * Module.finrank F V =
      Module.finrank F C +
        Module.finrank F (colSubcode (PaperLib.RankMetric.delsarteDual F C) V) := by
  let A : Submodule F (Matrix m n F) := colAmbient (n := n) (Submodule.euclideanDual V)
  have hA_dual : PaperLib.RankMetric.delsarteDual F A = colAmbient (n := n) V := by
    dsimp only [A]; rw [delsarteDual_colAmbient, Submodule.euclideanDual_euclideanDual]
  have hsum1 := PaperLib.RankMetric.finrank_add_finrank_delsarteDual F (C ⊓ A)
  have hsumC := PaperLib.RankMetric.finrank_add_finrank_delsarteDual F C
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (PaperLib.RankMetric.delsarteDual F C)
    (PaperLib.RankMetric.delsarteDual F A)
  rw [Module.finrank_self, one_mul] at hsum1 hsumC
  rw [← delsarteDual_inf C A, hA_dual, finrank_colAmbient] at hgrass
  change Module.finrank F (PaperLib.RankMetric.delsarteDual F (C ⊓ A)) +
    Module.finrank F (colSubcode (PaperLib.RankMetric.delsarteDual F C) V) =
    Module.finrank F (PaperLib.RankMetric.delsarteDual F C) +
      Fintype.card n * Module.finrank F V at hgrass
  change Module.finrank F (colSubcode C (Submodule.euclideanDual V)) +
    Module.finrank F (PaperLib.RankMetric.delsarteDual F (C ⊓ A)) = _ at hsum1
  omega

/-- The rank-weight distribution `r ↦ Nat.card {X : C // X.1.rank = r}` of a linear code `C`. -/
@[expose] noncomputable def rankWeightDistribution {F m n : Type*} [Field F] [Fintype n]
    (C : Submodule F (Matrix m n F)) (r : ℕ) : ℕ := Nat.card {X : C // X.1.rank = r}

/-- Definitional unfolding of `rankWeightDistribution`. -/
theorem rankWeightDistribution_def {F m n : Type*} [Field F] [Fintype n]
    (C : Submodule F (Matrix m n F)) (r : ℕ) :
    rankWeightDistribution C r = Nat.card {X : C // X.1.rank = r} := rfl

/-- Every linear matrix code contains exactly one matrix of rank `0` (namely `0`). -/
@[simp, grind =]
theorem rankWeightDistribution_zero {F m n : Type*} [Field F] [Fintype n]
    (C : Submodule F (Matrix m n F)) : rankWeightDistribution C 0 = 1 := by
  rw [rankWeightDistribution_def]
  have h0 : ∀ X : {X : C // X.1.rank = 0}, X = ⟨0, by simp⟩ := fun ⟨X, hX⟩ ↦
    Subtype.ext (Subtype.ext ((matrixRankDistance_eq_zero_iff (A := X.1) (B := 0)).mp
      (by simpa [matrixRankDistance_def] using hX)))
  exact @Nat.card_unique {X : C // X.1.rank = 0} ⟨⟨0, by simp⟩⟩
    ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩

/-- No matrix in `Matrix m n F` has rank strictly exceeding `min |m| |n|`. -/
@[simp]
theorem rankWeightDistribution_eq_zero_of_lt {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (C : Submodule F (Matrix m n F)) {r : ℕ} (hr : min (Fintype.card m) (Fintype.card n) < r) :
    rankWeightDistribution C r = 0 := by
  rw [rankWeightDistribution_def]
  exact @Nat.card_of_isEmpty {X : C // X.1.rank = r} ⟨fun ⟨X, hX⟩ ↦ by
    have := Matrix.rank_le_card_height X.1; have := Matrix.rank_le_card_width X.1; omega⟩

/-- No matrix in `Matrix m n F` has rank strictly exceeding `Fintype.card m`. -/
theorem rankWeightDistribution_eq_zero_of_card_left_lt {F m n : Type*} [Field F]
    [Fintype m] [Fintype n] (C : Submodule F (Matrix m n F)) {r : ℕ} (hr : Fintype.card m < r) :
    rankWeightDistribution C r = 0 :=
  rankWeightDistribution_eq_zero_of_lt C (lt_of_le_of_lt (min_le_left _ _) hr)

/-- Any nonzero rank strictly below the minimum rank distance has multiplicity `0`. -/
theorem rankWeightDistribution_eq_zero_of_lt_minRankDist {F m n : Type*} [Field F] [Fintype n]
    (C : Submodule F (Matrix m n F)) {r : ℕ} (hr0 : 0 < r)
    (hr : r < minRankDist (C : Set (Matrix m n F))) :
    rankWeightDistribution C r = 0 := by
  rw [rankWeightDistribution_def]
  exact @Nat.card_of_isEmpty {X : C // X.1.rank = r} ⟨fun ⟨X, hX⟩ ↦ by
    have hge := minRankDist_le_rank_of_mem X.2 (fun h0 ↦ by simp [h0] at hX; omega); omega⟩

/-- Summing `rankWeightDistribution C r` over `0 ≤ r ≤ min |m| |n|` yields `Nat.card C`. -/
@[simp]
theorem sum_rankWeightDistribution {F m n : Type*} [Field F] [Finite F] [Fintype m]
    [Fintype n] (C : Submodule F (Matrix m n F)) :
    ∑ r ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1),
        rankWeightDistribution C r = Nat.card C := by
  classical
  have : Finite C := Module.finite_of_finite F; let _ := Fintype.ofFinite C
  have hcardC : Fintype.card C = (Finset.univ : Finset C).card := Finset.card_univ.symm
  rw [Nat.card_eq_fintype_card, hcardC, Finset.card_eq_sum_card_fiberwise
    (f := fun X : C ↦ X.1.rank) (t := Finset.range (min (Fintype.card m) (Fintype.card n) + 1))
    fun X _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (le_min (Matrix.rank_le_card_height X.1) (Matrix.rank_le_card_width X.1)))]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [rankWeightDistribution_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Summing `rankWeightDistribution C r` over `0 ≤ r ≤ |m|` also yields `Nat.card C`. -/
theorem sum_rankWeightDistribution_left {F m n : Type*} [Field F] [Finite F]
    [Fintype m] [Fintype n] (C : Submodule F (Matrix m n F)) :
    ∑ r ∈ Finset.range (Fintype.card m + 1), rankWeightDistribution C r = Nat.card C := by
  rw [← sum_rankWeightDistribution C]
  exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _)))
    fun r _ hnr ↦ rankWeightDistribution_eq_zero_of_lt C
      (not_lt.mp (Finset.mem_range.not.mp hnr))).symm

/-- **Subspace-containment count lemma**: the number of `(Fintype.card m - u)`-dimensional
subspaces `W ≤ (m → F)` containing `S` equals `qBinom |F| (|m| - finrank F S) u`. -/
theorem natCard_subspace_le_and_finrank_eq {F m : Type*} [Field F] [Fintype F] [Fintype m]
    (S : Submodule F (m → F)) {u : ℕ} (hu : u ≤ Fintype.card m) :
    Nat.card {W : Submodule F (m → F) // Module.finrank F W = Fintype.card m - u ∧ S ≤ W} =
      qBinom (Fintype.card F) (Fintype.card m - Module.finrank F S) u := by
  set M := Fintype.card m; set r := Module.finrank F S
  have hrM : r ≤ M := by
    simpa only [r, M, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le S
  rcases le_or_gt u (M - r) with hur | hru
  · rw [Nat.card_congr { toFun := fun ⟨W, hW⟩ ↦ ⟨W, hW.2, le_top, by omega⟩
                         invFun := fun ⟨W, hW⟩ ↦ ⟨W, by omega, hW.1⟩
                         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        (β := {W : Submodule F (m → F) //
          S ≤ W ∧ W ≤ (⊤ : Submodule F (m → F)) ∧ Module.finrank F W = r + (M - u - r)}),
      Submodule.natCard_le_and_le_and_finrank_eq (u := S) (a := ⊤) le_top (M - u - r),
      Nat.card_eq_fintype_card, finrank_top, Module.finrank_fintype_fun_eq_card]
    change qBinom (Fintype.card F) (M - r) (M - u - r) = qBinom (Fintype.card F) (M - r) u
    rw [show M - u - r = (M - r) - u by omega]; exact qBinom_symm (Fintype.card F) hur
  · have : IsEmpty {W : Submodule F (m → F) // Module.finrank F W = M - u ∧ S ≤ W} :=
      ⟨fun ⟨W, hW⟩ ↦ by have hle := Submodule.finrank_mono hW.2; omega⟩
    rw [Nat.card_of_isEmpty, qBinom_eq_zero_of_lt (Fintype.card F) hru]

private lemma finite_submodule_fun {F m : Type*} [Semiring F] [Finite F] [Finite m] :
    Finite (Submodule F (m → F)) :=
  Finite.of_injective (SetLike.coe : Submodule F (m → F) → Set (m → F)) SetLike.coe_injective

private lemma natCard_colSubcode_sum_eq {F m n : Type*} [Field F] [Fintype F]
    [Fintype m] [Fintype n] (D : Submodule F (Matrix m n F)) {w : ℕ}
    (hw : w ≤ Fintype.card m)
    [Fintype {W : Submodule F (m → F) // Module.finrank F W = Fintype.card m - w}] :
    ∑ W : {W : Submodule F (m → F) // Module.finrank F W = Fintype.card m - w},
        Nat.card (colSubcode D W.1) =
      ∑ r ∈ Finset.range (Fintype.card m + 1),
        rankWeightDistribution D r * qBinom (Fintype.card F) (Fintype.card m - r) w := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  have hcard_col (W : {W : Submodule F (m → F) // Module.finrank F W = Fintype.card m - w}) :
      Nat.card (colSubcode D W.1) =
        ∑ X : D, if LinearMap.range X.1.mulVecLin ≤ W.1 then 1 else 0 := by
    have heq : Nat.card (colSubcode D W.1) =
        Nat.card {X : D // LinearMap.range X.1.mulVecLin ≤ W.1} := Nat.card_congr
      { toFun := fun ⟨M, hM⟩ ↦ ⟨⟨M, (mem_colSubcode_iff.mp hM).1⟩, (mem_colSubcode_iff.mp hM).2⟩
        invFun := fun ⟨X, hX⟩ ↦ ⟨X.1, mem_colSubcode_iff.mpr ⟨X.2, hX⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp_rw [hcard_col]; rw [Finset.sum_comm]
  have hinner (X : D) :
      (∑ W : {W : Submodule F (m → F) // Module.finrank F W = Fintype.card m - w},
          if LinearMap.range X.1.mulVecLin ≤ W.1 then 1 else 0) =
        qBinom (Fintype.card F) (Fintype.card m - X.1.rank) w := by
    rw [← Finset.card_filter, ← Fintype.card_subtype, Fintype.card_congr
        { toFun := fun ⟨W, hW⟩ ↦ ⟨W.1, W.2, hW⟩, invFun := fun ⟨W, hW, hle⟩ ↦ ⟨⟨W, hW⟩, hle⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
        (β := {W : Submodule F (m → F) //
          Module.finrank F W = Fintype.card m - w ∧ LinearMap.range X.1.mulVecLin ≤ W}),
      ← Nat.card_eq_fintype_card,
      natCard_subspace_le_and_finrank_eq (LinearMap.range X.1.mulVecLin) hw]; rfl
  simp_rw [hinner]; rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset D))
    (t := Finset.range (Fintype.card m + 1)) (g := fun X : D ↦ X.1.rank)
    (f := fun X : D ↦ qBinom (Fintype.card F) (Fintype.card m - X.1.rank) w)
    (fun X _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Matrix.rank_le_card_height X.1)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ qBinom (Fintype.card F) (Fintype.card m - r) w)
      fun X hX ↦ congrArg (fun d ↦ qBinom (Fintype.card F) (Fintype.card m - d) w)
        (Finset.mem_filter.mp hX).2, Finset.sum_const, smul_eq_mul, rankWeightDistribution_def,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private def subspaceFinrankDualEquiv {F m : Type*} [Field F] [Fintype m] {u : ℕ}
    (hu : u ≤ Fintype.card m) :
    {V : Submodule F (m → F) // Module.finrank F V = u} ≃
      {W : Submodule F (m → F) // Module.finrank F W = Fintype.card m - u} where
  toFun V := ⟨Submodule.euclideanDual V.1, by
    have h := Submodule.finrank_add_finrank_euclideanDual V.1; rw [V.2] at h; omega⟩
  invFun W := ⟨Submodule.euclideanDual W.1, by
    have h := Submodule.finrank_add_finrank_euclideanDual W.1; rw [W.2] at h; omega⟩
  left_inv V := Subtype.ext (Submodule.euclideanDual_euclideanDual V.1)
  right_inv W := Subtype.ext (Submodule.euclideanDual_euclideanDual W.1)

/-- **Ravagnani's binomial-moment MacWilliams identity** (Ravagnani 2016). -/
theorem ravagnani_macWilliams_qBinom_identity {F m n : Type*} [Field F] [Fintype F]
    [Fintype m] [Fintype n] (C : Submodule F (Matrix m n F)) {u : ℕ}
    (hu : u ≤ Fintype.card m) :
    Nat.card C *
        ∑ s ∈ Finset.range (Fintype.card m + 1),
          rankWeightDistribution (PaperLib.RankMetric.delsarteDual F C) s *
            qBinom (Fintype.card F) (Fintype.card m - s) (Fintype.card m - u) =
      Fintype.card F ^ (Fintype.card n * u) *
        ∑ r ∈ Finset.range (Fintype.card m + 1),
          rankWeightDistribution C r * qBinom (Fintype.card F) (Fintype.card m - r) u := by
  classical
  have _ : Finite (Submodule F (m → F)) := finite_submodule_fun (F := F) (m := m)
  let _ : Fintype (Submodule F (m → F)) := Fintype.ofFinite _
  have hpow (V : {V : Submodule F (m → F) // Module.finrank F V = u}) :
      Nat.card (colSubcode C (Submodule.euclideanDual V.1)) *
          Fintype.card F ^ (Fintype.card n * u) =
        Nat.card C * Nat.card (colSubcode (PaperLib.RankMetric.delsarteDual F C) V.1) := by
    have hrav := finrank_colSubcode_delsarteDual C V.1; rw [V.2] at hrav
    have hpow_eq := congrArg (fun k ↦ Fintype.card F ^ k) hrav; simp only [pow_add] at hpow_eq
    simpa only [← natCard_submodule_eq_card_pow_finrank] using hpow_eq
  have hsum_eq := Finset.sum_congr (rfl : (Finset.univ : Finset
    {V : Submodule F (m → F) // Module.finrank F V = u}) = Finset.univ) fun V _ ↦ hpow V
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_eq
  let eSub : {V : Submodule F (m → F) // Module.finrank F V = u} ≃
      {V : Submodule F (m → F) // Module.finrank F V = Fintype.card m - (Fintype.card m - u)} :=
    ⟨fun V ↦ ⟨V.1, by omega⟩, fun V ↦ ⟨V.1, by omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [(Fintype.sum_equiv (subspaceFinrankDualEquiv (F := F) (m := m) hu)
        (fun V ↦ Nat.card (colSubcode C (Submodule.euclideanDual V.1)))
        (fun W ↦ Nat.card (colSubcode C W.1)) fun _ ↦ rfl).trans (natCard_colSubcode_sum_eq C hu),
      (Fintype.sum_equiv eSub
        (fun V ↦ Nat.card (colSubcode (PaperLib.RankMetric.delsarteDual F C) V.1))
        (fun V ↦ Nat.card (colSubcode (PaperLib.RankMetric.delsarteDual F C) V.1))
        fun _ ↦ rfl).trans
        (natCard_colSubcode_sum_eq (PaperLib.RankMetric.delsarteDual F C) (w := Fintype.card m - u)
          (Nat.sub_le (Fintype.card m) u))] at hsum_eq; rw [← hsum_eq, mul_comm]

/-- Vanishing of `AssociationScheme.delsarteMatrixP` when `n < k`. -/
theorem delsarteMatrixP_eq_zero_of_lt {R : Type*} [CommRing R] (b c : R) {n k : ℕ} (r : ℕ)
    (hk : n < k) : AssociationScheme.delsarteMatrixP b c n r k = 0 := by
  rw [AssociationScheme.delsarteMatrixP_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases le_or_gt j n with hjn | hnj
  · rw [qBinom_eq_zero_of_lt b (by omega : n - j < k - j), mul_zero, zero_mul, zero_mul]
  · rw [qBinom_eq_zero_of_lt b (by omega : n - r < j), mul_zero, zero_mul]

private lemma sum_range_sub_qBinom_eq_Icc {R : Type*} [CommRing R] (b : R) (M : ℕ)
    (a : ℕ → R) {j : ℕ} (hj : j ≤ M) :
    ∑ s ∈ Finset.range (M + 1), a s * qBinom b (M - s) j =
      ∑ t ∈ Finset.Icc j M, qBinom b t j * a (M - t) := by
  rw [← (Finset.sum_subset (Finset.range_mono (by omega : M - j + 1 ≤ M + 1)) fun s hs hns ↦ by
    simp only [Finset.mem_range, not_lt] at hs hns
    rw [qBinom_eq_zero_of_lt b (by omega : M - s < j), mul_zero])]
  refine Finset.sum_nbij (fun s ↦ M - s)
    (fun s hs ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hs)); omega,
      Nat.sub_le M s⟩))
    (fun s₁ hs₁ s₂ hs₂ h ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hs₁))
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hs₂)); dsimp at h; omega)
    (fun t ht ↦ ⟨M - t, Finset.mem_coe.mpr (Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp ht; omega)), by have := Finset.mem_Icc.mp ht; dsimp; omega⟩)
    (fun s hs ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hs))
      rw [show M - (M - s) = s by omega, mul_comm])

/-- **Delsarte--Ravagnani explicit MacWilliams rank-distribution identity** over any commutative
ring `R`. -/
theorem delsarte_macWilliams_rankWeightDistribution_ring {R : Type*} [CommRing R]
    {F m n : Type*} [Field F] [Fintype F] [Fintype m] [Fintype n]
    (C : Submodule F (Matrix m n F)) (k : ℕ) :
    (Nat.card C : R) * (rankWeightDistribution (PaperLib.RankMetric.delsarteDual F C) k : R) =
      ∑ r ∈ Finset.range (Fintype.card m + 1),
        (rankWeightDistribution C r : R) *
          AssociationScheme.delsarteMatrixP (Fintype.card F : R)
            ((Fintype.card F : R) ^ Fintype.card n) (Fintype.card m) r k := by
  set M := Fintype.card m; set b : R := (Fintype.card F : R)
  set c : R := (Fintype.card F : R) ^ Fintype.card n
  rcases lt_or_ge M k with hMk | hkM
  · rw [rankWeightDistribution_eq_zero_of_card_left_lt _ hMk, Nat.cast_zero, mul_zero]
    exact (Finset.sum_eq_zero fun r _ ↦ by
      rw [delsarteMatrixP_eq_zero_of_lt b c r hMk, mul_zero]).symm
  · let f₁ : ℕ → R := fun t ↦
      (Nat.card C : R) * (rankWeightDistribution (PaperLib.RankMetric.delsarteDual F C) (M - t) : R)
    let f₂ : ℕ → R := fun t ↦ ∑ r ∈ Finset.range (M + 1),
      (rankWeightDistribution C r : R) * AssociationScheme.delsarteMatrixP b c M r (M - t)
    let g : ℕ → R := fun j ↦ ∑ r ∈ Finset.range (M + 1),
      (rankWeightDistribution C r : R) * (qBinom b (M - r) (M - j) * c ^ (M - j))
    have hqb (x y : ℕ) : ((qBinom (Fintype.card F) x y : ℕ) : R) = qBinom b x y := by
      simpa only [Nat.cast_id, eq_natCast] using
        RingHom.map_qBinom (Nat.castRingHom R) (Fintype.card F) x y
    have h₁ : ∀ j ∈ Finset.Icc (M - k) M, g j = ∑ t ∈ Finset.Icc j M, qBinom b t j * f₁ t := by
      intro j hj; have hjM := (Finset.mem_Icc.mp hj).2
      have hcast := congrArg (Nat.cast : ℕ → R)
        (ravagnani_macWilliams_qBinom_identity C (u := M - j) (Nat.sub_le M j))
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, hqb,
        show Fintype.card m - (M - j) = j by dsimp only [M]; omega] at hcast
      rw [← sum_range_sub_qBinom_eq_Icc b M (fun s ↦ (Nat.card C : R) *
          (rankWeightDistribution (PaperLib.RankMetric.delsarteDual F C) s : R)) hjM,
        show g j = (Fintype.card F : R) ^ (Fintype.card n * (M - j)) * ∑ r ∈ Finset.range (M + 1),
          (rankWeightDistribution C r : R) * qBinom b (M - r) (M - j) from by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [show (Fintype.card F : R) ^ (Fintype.card n * (M - j)) = c ^ (M - j) by
              dsimp only [c]; rw [← pow_mul]]; ring,
        ← hcast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have h₂ : ∀ j ∈ Finset.Icc (M - k) M, g j = ∑ t ∈ Finset.Icc j M, qBinom b t j * f₂ t := by
      intro j hj; have hjM := (Finset.mem_Icc.mp hj).2
      rw [← sum_range_sub_qBinom_eq_Icc b M (fun s ↦ ∑ r ∈ Finset.range (M + 1),
        (rankWeightDistribution C r : R) * AssociationScheme.delsarteMatrixP b c M r s) hjM]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_congr rfl (g := fun s ↦ (rankWeightDistribution C r : R) *
            (qBinom b (M - s) j * AssociationScheme.delsarteMatrixP b c M r s)) fun s _ ↦ by ring,
        ← Finset.mul_sum, AssociationScheme.delsarteMatrixP_qBinom_sum b c r hjM]
    have heq := (GaussianBinomial.eq_sum_Icc_neg_one_pow_qBinom_mul_of_eq_sum_Icc_qBinom_mul
        b (Nat.sub_le M k) h₁).trans
      (GaussianBinomial.eq_sum_Icc_neg_one_pow_qBinom_mul_of_eq_sum_Icc_qBinom_mul
        b (Nat.sub_le M k) h₂).symm
    dsimp only [f₁, f₂] at heq; rwa [show M - (M - k) = k by omega] at heq

/-- **Delsarte--Ravagnani explicit MacWilliams rank-distribution identity** over `ℝ`. -/
theorem delsarte_macWilliams_rankWeightDistribution {F m n : Type*} [Field F] [Fintype F]
    [Fintype m] [Fintype n] (C : Submodule F (Matrix m n F)) (k : ℕ) :
    (Nat.card C : ℝ) * (rankWeightDistribution (PaperLib.RankMetric.delsarteDual F C) k : ℝ) =
      ∑ r ∈ Finset.range (Fintype.card m + 1),
        (rankWeightDistribution C r : ℝ) *
          AssociationScheme.delsarteMatrixP (Fintype.card F : ℝ)
            ((Fintype.card F : ℝ) ^ Fintype.card n) (Fintype.card m) r k :=
  delsarte_macWilliams_rankWeightDistribution_ring C k

end RavagnaniMacWilliams

/-! ### 6. Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

private lemma rankWeightDistribution_eq_card_sub_one_of_minRankDist_eq_card {F m n : Type*}
    [Field F] [Finite F] [Fintype m] [Fintype n] (C : Submodule F (Matrix m n F))
    (hm : 1 ≤ Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (hd : minRankDist (C : Set (Matrix m n F)) = Fintype.card m) :
    rankWeightDistribution C (Fintype.card m) = Nat.card C - 1 := by
  have hsum := sum_rankWeightDistribution C; rw [min_eq_left hmn] at hsum
  obtain ⟨M', hM⟩ : ∃ M', Fintype.card m = M' + 1 := Nat.exists_eq_add_one.mpr (by omega)
  rw [hM, Finset.sum_range_succ, Finset.sum_range_succ', rankWeightDistribution_zero,
    Finset.sum_eq_zero fun r hr ↦ rankWeightDistribution_eq_zero_of_lt_minRankDist C
      (Nat.succ_pos r) (hd ▸ hM ▸ Nat.succ_lt_succ (Finset.mem_range.mp hr)), zero_add,
        ← hM] at hsum
  omega

/-- **Concrete `GF(2^3)` Gabidulin MRD, duality, and Ravagnani rank-distribution witness**. -/
private theorem exists_gf2Cube_gabidulin_mrd_dual_ravagnani_witness :
    ∃ (γ : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3))
      (C : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))),
      (frobeniusMooreMatrix (ZMod 2) (GaloisField 2 3) 3 γ).det ≠ 0 ∧
      Module.finrank (ZMod 2) C = 6 ∧
      minRankDist (C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 2 ∧
      PaperLib.RankMetric.IsMRDCode 2 (C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) ∧
      PaperLib.RankMetric.IsMRDCode 3
        (PaperLib.RankMetric.delsarteDual (ZMod 2) C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) ∧
      Module.finrank (ZMod 2) (PaperLib.RankMetric.delsarteDual (ZMod 2) C) = 3 ∧
      minRankDist
        (PaperLib.RankMetric.delsarteDual (ZMod 2) C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 3 ∧
      (rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) 0 = 1 ∧
        rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) 1 = 0 ∧
        rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) 2 = 0 ∧
        rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) 3 = 7) ∧
      (rankWeightDistribution C 0 = 1 ∧ rankWeightDistribution C 1 = 0 ∧
        rankWeightDistribution C 2 = 49 ∧ rankWeightDistribution C 3 = 14) ∧
      (Nat.card C * ∑ s ∈ Finset.range 4,
        rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) s *
          qBinom 2 (3 - s) (3 - 1) =
        2 ^ (3 * 1) * ∑ r ∈ Finset.range 4, rankWeightDistribution C r * qBinom 2 (3 - r) 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨α, hα⟩ := FiniteField.exists_isNormalElement (ZMod 2) (GaloisField 2 3)
  let γ : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
    (hα.basis (ZMod 2)).reindex (finCongr (GaloisField.finrank 2 (by decide : 3 ≠ 0)))
  let C : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) := matrixGabidulinCode γ γ 2
  obtain ⟨hfinC, hdistC, _, _, _⟩ :=
    gabidulinCode_isMaximumRankDistance γ γ.linearIndependent (k := 2) (by decide) (by simp)
  rw [Fintype.card_fin] at hfinC hdistC
  have hfinC : Module.finrank (ZMod 2) C = 6 := hfinC
  have hdistC : minRankDist (C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 2 := hdistC
  have hmrdC : PaperLib.RankMetric.IsMRDCode 2 (C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) := by
    simpa only [Fintype.card_fin] using gabidulinCode_isMRDCode_of_card_le γ γ.linearIndependent
      (k := 2) (by decide) (by simp) le_rfl
  have hmrdC_min :
      PaperLib.RankMetric.IsMRDCode (minRankDist (C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))))
        (C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) := by rwa [hdistC]
  have hC_top : C ≠ ⊤ := fun htop ↦ by
    have h' := hfinC; rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self,
      Fintype.card_fin] at h'; omega
  obtain ⟨hmrd_dual_min, hdist_dual⟩ :=
    rankMetric_dualCode_isMRD_and_minRankDist hmrdC_min hC_top
  have hdist_dual : minRankDist
      (PaperLib.RankMetric.delsarteDual (ZMod 2) C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) =
        3 := by
    simpa only [Fintype.card_fin, hdistC] using hdist_dual
  have hmrd_dual : PaperLib.RankMetric.IsMRDCode 3
      (PaperLib.RankMetric.delsarteDual (ZMod 2) C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) := by
    rwa [hdist_dual] at hmrd_dual_min
  have hfin_dual : Module.finrank (ZMod 2) (PaperLib.RankMetric.delsarteDual (ZMod 2) C) = 3 := by
    have hsum := PaperLib.RankMetric.finrank_add_finrank_delsarteDual (ZMod 2) C
    rw [hfinC, Module.finrank_self, one_mul, Fintype.card_fin] at hsum; omega
  have hcard_dual : Nat.card (PaperLib.RankMetric.delsarteDual (ZMod 2) C) = 8 := by
    rw [natCard_submodule_eq_card_pow_finrank, hfin_dual, ZMod.card]; norm_num
  have hwd0 := rankWeightDistribution_zero (PaperLib.RankMetric.delsarteDual (ZMod 2) C)
  have hwd1 := rankWeightDistribution_eq_zero_of_lt_minRankDist
    (PaperLib.RankMetric.delsarteDual (ZMod 2) C) (r := 1) (by omega) (by rw [hdist_dual]; omega)
  have hwd2 := rankWeightDistribution_eq_zero_of_lt_minRankDist
    (PaperLib.RankMetric.delsarteDual (ZMod 2) C) (r := 2) (by omega) (by rw [hdist_dual]; omega)
  have hwd3 : rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) 3 = 7 := by
    simpa only [Fintype.card_fin, hcard_dual] using
      rankWeightDistribution_eq_card_sub_one_of_minRankDist_eq_card
        (PaperLib.RankMetric.delsarteDual (ZMod 2) C) (by simp) le_rfl (by rwa [Fintype.card_fin])
  have hmw (k : ℕ) : (8 : ℤ) * (rankWeightDistribution C k : ℤ) =
      AssociationScheme.delsarteMatrixP (2 : ℤ) 8 3 0 k +
        7 * AssociationScheme.delsarteMatrixP (2 : ℤ) 8 3 3 k := by
    have hid := delsarte_macWilliams_rankWeightDistribution_ring (R := ℤ)
      (PaperLib.RankMetric.delsarteDual (ZMod 2) C) k
    rw [PaperLib.RankMetric.delsarteDual_delsarteDual, hcard_dual, Fintype.card_fin,
      ZMod.card] at hid
    simpa [Int.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero,
      hwd0, hwd1, hwd2, hwd3] using hid
  have hd2 : AssociationScheme.delsarteMatrixP (2 : ℤ) 8 3 0 2 +
      7 * AssociationScheme.delsarteMatrixP (2 : ℤ) 8 3 3 2 = 392 := by decide
  have hd3 : AssociationScheme.delsarteMatrixP (2 : ℤ) 8 3 0 3 +
      7 * AssociationScheme.delsarteMatrixP (2 : ℤ) 8 3 3 3 = 112 := by decide
  exact ⟨γ, C, (mooreMatrix_det_ne_zero_iff (F := ZMod 2) (E := GaloisField 2 3) γ).mpr
      γ.linearIndependent, hfinC, hdistC, hmrdC, hmrd_dual, hfin_dual,
    hdist_dual, ⟨hwd0, hwd1, hwd2, hwd3⟩, ⟨rankWeightDistribution_zero C,
      rankWeightDistribution_eq_zero_of_lt_minRankDist C (r := 1) (by omega)
        (by rw [hdistC]; omega),
      by have := hmw 2; omega, by have := hmw 3; omega⟩,
    by simpa only [Fintype.card_fin, ZMod.card] using
      ravagnani_macWilliams_qBinom_identity C (u := 1) (by simp)⟩

private lemma exists_fin_two_not_isMRD_aux (F : Type*) [Field F] [Finite F] :
    let C : Submodule F (Matrix (Fin 2) (Fin 2) F) :=
      Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)}
    C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank F C = 1 ∧
      minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 ∧
      ¬ PaperLib.RankMetric.IsMRDCode 2 (C : Set (Matrix (Fin 2) (Fin 2) F)) := by
  intro C; have hfin : Module.finrank F C = 1 := finrank_span_singleton one_ne_zero
  have hbot : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hfin; omega
  have htop : C ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at hfin
    omega
  have hdist : minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 := by
    rw [minRankDist_submodule_eq_sInf_rank, show {d : ℕ | ∃ X ∈ C, X ≠ 0 ∧ X.rank = d} = {2} by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
      · rintro ⟨X, hX, hX0, rfl⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hX
        have hunit : IsUnit ((c • (1 : Matrix (Fin 2) (Fin 2) F)).det) := by
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
          exact (isUnit_iff_ne_zero.mpr fun hc ↦ hX0 (by simp [hc])).pow 2
        simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hunit.ne_zero
      · rintro rfl; exact ⟨1, Submodule.subset_span (Set.mem_singleton _), one_ne_zero, by
          simp [Fintype.card_fin]⟩, csInf_singleton]
  refine ⟨hbot, htop, hfin, hdist, fun hmrd ↦ ?_⟩
  have hdim := ((PaperLib.RankMetric.isMRDCode_submodule_iff C).mp hmrd).2.2.2.2
  simp only [hfin, Module.finrank_self, Nat.card_eq_fintype_card, Fintype.card_fin] at hdim; omega

/-- **Negative `Fin 2` non-MRD counterexample and dual rank-weight distribution check**. -/
theorem exists_fin_two_not_isMRD_and_zmod2_rankWeightDistribution.{u} :
    (∀ (F : Type u) [Field F] [Finite F], ∃ C : Submodule F (Matrix (Fin 2) (Fin 2) F),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank F C = 1 ∧
        minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 ∧
        ¬ PaperLib.RankMetric.IsMRDCode 2 (C : Set (Matrix (Fin 2) (Fin 2) F))) ∧
    (let C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
      Submodule.span (ZMod 2) {(1 : Matrix (Fin 2) (Fin 2) (ZMod 2))}
     ¬ PaperLib.RankMetric.IsMRDCode 2 (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) ∧
       rankWeightDistribution C 0 = 1 ∧ rankWeightDistribution C 1 = 0 ∧
       rankWeightDistribution C 2 = 1 ∧
       rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) 0 = 1 ∧
       rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) 1 = 3 ∧
       rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) 2 = 4) := by
  refine ⟨fun F _ _ ↦ ⟨_, exists_fin_two_not_isMRD_aux F⟩, ?_⟩; dsimp only
  let C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Submodule.span (ZMod 2) {(1 : Matrix (Fin 2) (Fin 2) (ZMod 2))}
  obtain ⟨_, _, hfin, hdist, hnot_mrd⟩ := exists_fin_two_not_isMRD_aux (ZMod 2)
  have hcardC : Nat.card C = 2 := by
    rw [natCard_submodule_eq_card_pow_finrank, hfin, ZMod.card]; norm_num
  have hw0 := rankWeightDistribution_zero C
  have hw1 : rankWeightDistribution C 1 = 0 :=
    rankWeightDistribution_eq_zero_of_lt_minRankDist C (by omega) (by rw [hdist]; omega)
  have hw2 : rankWeightDistribution C 2 = 1 := by
    simpa only [Fintype.card_fin, hcardC] using
      rankWeightDistribution_eq_card_sub_one_of_minRankDist_eq_card C (by simp) le_rfl
        (by rw [Fintype.card_fin]; exact hdist)
  have hmw (k : ℕ) : (2 : ℤ) * (rankWeightDistribution
      (PaperLib.RankMetric.delsarteDual (ZMod 2) C) k : ℤ) = AssociationScheme.delsarteMatrixP
        (2 : ℤ) 4 2 0 k + AssociationScheme.delsarteMatrixP (2 : ℤ) 4 2 2 k := by
    have hid := delsarte_macWilliams_rankWeightDistribution_ring (R := ℤ) C k
    rw [hcardC, Fintype.card_fin, ZMod.card] at hid
    simpa [Int.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, hw0, hw1, hw2] using hid
  have hd1 : AssociationScheme.delsarteMatrixP (2 : ℤ) 4 2 0 1 +
      AssociationScheme.delsarteMatrixP (2 : ℤ) 4 2 2 1 = 6 := by decide
  have hd2 : AssociationScheme.delsarteMatrixP (2 : ℤ) 4 2 0 2 +
      AssociationScheme.delsarteMatrixP (2 : ℤ) 4 2 2 2 = 8 := by decide
  have hr1 : rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) 1 = 3 := by
    have := hmw 1; omega
  have hr2 : rankWeightDistribution (PaperLib.RankMetric.delsarteDual (ZMod 2) C) 2 = 4 := by
    have := hmw 2; omega
  exact ⟨hnot_mrd, hw0, hw1, hw2, rankWeightDistribution_zero _, hr1, hr2⟩

/-- **Positive `Fin 2` proper optimal witness** over any field `F` with an irreducible quadratic. -/
theorem exists_proper_fin_two_of_no_root {F : Type*} [Field F] {a b : F}
    (hno : ∀ t : F, t ^ 2 + b * t - a ≠ 0) :
    ∃ C : Submodule F (Matrix (Fin 2) (Fin 2) F),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank F C = 2 ∧
        minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 ∧
        PaperLib.RankMetric.IsCode 2 (C : Set (Matrix (Fin 2) (Fin 2) F)) := by
  let J : Matrix (Fin 2) (Fin 2) F := !![0, 1; a, b]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) F := fun k ↦ if k = 0 then 1 else J
  let C : Submodule F (Matrix (Fin 2) (Fin 2) F) := Submodule.span F (Set.range B)
  have hB_li : LinearIndependent F B := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h00 := congrFun (congrFun hc 0) 0; have h01 := congrFun (congrFun hc 0) 1
    rw [Fin.sum_univ_two] at h00 h01
    fin_cases k <;> first | simpa [B, J] using h00 | simpa [B, J] using h01
  have hfin : Module.finrank F C = 2 := (finrank_span_eq_card hB_li).trans (Fintype.card_fin 2)
  have hC_bot : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hfin; omega
  have hC_top : C ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at hfin; omega
  have hrdist : minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 := by
    rw [minRankDist_submodule_eq_sInf_rank, show {d : ℕ | ∃ M ∈ C, M ≠ 0 ∧ M.rank = d} = {2} by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
      · rintro ⟨M, hM, hM0, rfl⟩
        rw [show C = Submodule.span F (Set.range B) from rfl,
          Submodule.mem_span_range_iff_exists_fun] at hM; obtain ⟨c, rfl⟩ := hM
        rw [Fin.sum_univ_two] at hM0 ⊢; set x := c 0; set y := c 1
        have hxy : x ≠ 0 ∨ y ≠ 0 := not_and_or.mp fun ⟨hx, hy⟩ ↦ hM0 (by simp [hx, hy])
        have hdet : (x • B 0 + y • B 1).det ≠ 0 := by
          rw [Matrix.det_fin_two, show (x • B 0 + y • B 1) 0 0 = x by simp [B, J],
            show (x • B 0 + y • B 1) 0 1 = y by simp [B, J],
            show (x • B 0 + y • B 1) 1 0 = y * a by simp [B, J, smul_eq_mul],
            show (x • B 0 + y • B 1) 1 1 = x + y * b by simp [B, J, smul_eq_mul]]
          by_cases hy0 : y = 0
          · rw [hy0]; have hx0 := hxy.resolve_right (not_not.mpr hy0)
            simpa using mul_ne_zero hx0 hx0
          · intro heq; apply hno (x / y)
            have hmul : y ^ 2 * ((x / y) ^ 2 + b * (x / y) - a) =
                x * (x + y * b) - y * (y * a) := by field_simp [hy0]
            rw [heq] at hmul; exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hy0)
        simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
      · rintro rfl; refine ⟨B 0, Submodule.subset_span ⟨0, rfl⟩, fun h0 ↦ ?_, by simp [B]⟩
        have h00 : (B 0) 0 0 = 0 := congrFun (congrFun h0 0) 0; simp [B] at h00, csInf_singleton]
  obtain ⟨M, hMC, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_bot
  exact ⟨C, hC_bot, hC_top, hfin, hrdist,
    (le_minRankDist_iff ⟨M, hMC, 0, C.zero_mem, hM0⟩).mp hrdist.ge⟩

/-- **Positive `Fin 2` proper MRD witness** over a finite field `F` with an irreducible
quadratic `t^2 + b * t - a`. -/
theorem exists_proper_isMRD_fin_two_of_no_root {F : Type*} [Field F] [Finite F] {a b : F}
    (hno : ∀ t : F, t ^ 2 + b * t - a ≠ 0) :
    ∃ C : Submodule F (Matrix (Fin 2) (Fin 2) F),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank F C = 2 ∧
        minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 ∧
        PaperLib.RankMetric.IsMRDCode 2 (C : Set (Matrix (Fin 2) (Fin 2) F)) := by
  obtain ⟨C, hbot, htop, hfin, hrdist, hcode⟩ := exists_proper_fin_two_of_no_root hno
  refine ⟨C, hbot, htop, hfin, hrdist, (PaperLib.RankMetric.isMRDCode_submodule_iff C).mpr ?_⟩
  simp only [Module.finrank_self, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨by decide, le_rfl, le_rfl, (PaperLib.RankMetric.isCode_submodule_iff C).mp hcode,
    by rw [hfin]⟩

/-- Unconditional concrete `Fin 2` proper MRD witness over `ZMod 2` using `t^2 + t + 1 ≠ 0`. -/
theorem exists_proper_isMRD_fin_two_zmod_two :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank (ZMod 2) C = 2 ∧
        minRankDist (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) = 2 ∧
        PaperLib.RankMetric.IsMRDCode 2 (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
  exists_proper_isMRD_fin_two_of_no_root (F := ZMod 2) (a := 1) (b := 1) (by decide)

end ConcreteWitnesses

end PaperLib.InformationTheory.LindbladGabidulinDelsarte
