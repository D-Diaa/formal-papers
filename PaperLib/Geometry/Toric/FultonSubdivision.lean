module

public import Mathlib.GroupTheory.Perm.Sign
public import PaperLib.Geometry.Toric.LatticeConeChain

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fulton Unimodular Star-Subdivision of Simplicial Lattice Cones

standard Lean axioms Fulton stellar subdivision of nondegenerate ordered simplicial lattice
cones
`C : LatticeCone n n` into positively oriented nonsingular (`|det| = 1`) lattice cones, with the
cocycle chain identity in `ConeChain n n` and the boundary-preserving inner/outer decomposition
under unimodular proper facets (instantiated on `dedekindCone`).

## Main declarations

- `TauCeti.Toric.LatticeCone.dualCoordRat_vec`, `TauCeti.Toric.LatticeCone.dualCoordRat_zsmul`,
  `TauCeti.Toric.LatticeCone.eq_zero_of_forall_dualCoordRat_eq_zero`,
  `TauCeti.Toric.LatticeCone.eq_of_sum_mul_vec_eq`,
  `TauCeti.Toric.LatticeCone.exists_primitive_mem_fundamentalParallelepiped_of_one_lt_natAbs_det`,
  `TauCeti.Toric.LatticeCone.exists_int_dualCoordRat_of_dualCoordRat_eq_zero`,
  `TauCeti.Toric.LatticeCone.dualCoordRat_pos_of_mem_fundamentalParallelepiped`.
- `TauCeti.Toric.LatticeCone.replaceRay`, `TauCeti.Toric.LatticeCone.det_replaceRay`,
  `TauCeti.Toric.LatticeCone.natAbs_det_replaceRay_lt`,
  `TauCeti.Toric.LatticeCone.permuteRays`, `TauCeti.Toric.LatticeCone.det_permuteRays`,
  `TauCeti.Toric.LatticeCone.prependRay`, `TauCeti.Toric.LatticeCone.isSalientCone_prependRay`,
  `TauCeti.Toric.LatticeCone.deleteRay_zero_prependRay`,
  `TauCeti.Toric.LatticeCone.deleteRay_succ_prependRay`.
- `TauCeti.Toric.IsAlternatingConeCocycle`, `TauCeti.Toric.coneCocycleRelSubgroup`,
  `TauCeti.Toric.evalConeChain`, `TauCeti.Toric.IsAlternatingConeCocycle.eq_sum_of_sub_mem`,
  `TauCeti.Toric.IsAlternatingConeCocycle.eq_outer_add_inner_of_sub_mem`,
  `TauCeti.Toric.coneBoundary_prependRay`,
  `TauCeti.Toric.sub_sum_replaceRay_mem_coneCocycleRelSubgroup`,
  `TauCeti.Toric.IsAlternatingConeCocycle.sum_replaceRay_eq`.
- `TauCeti.Toric.exists_unimodular_subdivision_preserving`,
  `TauCeti.Toric.exists_unimodular_subdivision`,
  `TauCeti.Toric.exists_unimodular_inner_outer_subdivision`,
  `TauCeti.Toric.dualBasisRat_self_of_det_eq_one_of_deleteRay_eq`,
  `TauCeti.Toric.dualBasisRat_ne_of_isNonsingular_of_deleteRay_eq`,
  `TauCeti.Toric.exists_unimodular_inner_outer_subdivision_dedekindCone`,
  `TauCeti.Toric.dedekind_outer_vec_det_eq_one`,
  `TauCeti.Toric.dedekind_outer_dualCoordRat_dvd`.
-/

@[expose] public section

namespace TauCeti.Toric

open Matrix

/-! ### 1. Dual coordinate helpers and primitive points in the fundamental parallelepiped -/

namespace LatticeCone

section DualHelpers

variable {n m d : ℕ}

theorem dualCoordRat_vec {C : LatticeCone n n} (hC : C.IsNondegenerate) (j i : Fin n) :
    C.dualCoordRat (C.vec j) i = if i = j then 1 else 0 := by
  simpa [dualCoordRat_def] using sum_dualBasisRat_mul_vec hC i j

theorem dualCoordRat_zsmul (C : LatticeCone n n) (a : ℤ) (v : Fin n → ℤ) (i : Fin n) :
    C.dualCoordRat (a • v) i = (a : ℚ) * C.dualCoordRat v i := by
  simp [dualCoordRat_def, mul_left_comm, Finset.mul_sum]

@[simp]
theorem dualCoordRat_neg (C : LatticeCone n n) (v : Fin n → ℤ) (i : Fin n) :
    C.dualCoordRat (-v) i = -C.dualCoordRat v i := by
  simp [dualCoordRat_def, Finset.sum_neg_distrib]

/-- A vector in `ℤ^n` with all rational dual coordinates zero vanishes when `C` is
nondegenerate. -/
theorem eq_zero_of_forall_dualCoordRat_eq_zero {C : LatticeCone n n} (hC : C.IsNondegenerate)
    {v : Fin n → ℤ} (hv : ∀ i, C.dualCoordRat v i = 0) : v = 0 :=
  funext fun r ↦ Int.cast_injective (α := ℚ) <| by
    have hsum := sum_dualCoordRat_smul_vec hC v r
    simp [hv] at hsum; exact hsum.symm

/-- Two rational covectors that pair identically with all rays of a nondegenerate `n`-cone `C`
are equal. -/
theorem eq_of_sum_mul_vec_eq {C : LatticeCone n n} (hC : C.IsNondegenerate) {u v : Fin n → ℚ}
    (h : ∀ j : Fin n,
      (∑ r : Fin n, u r * (C.vec j r : ℚ)) = ∑ r : Fin n, v r * (C.vec j r : ℚ)) :
    u = v := by
  have hdet : IsUnit C.ratMatrix.det := by
    rw [det_ratMatrix, isUnit_iff_ne_zero]; exact Int.cast_ne_zero.2 hC
  have hvm : vecMul u C.ratMatrix = vecMul v C.ratMatrix :=
    funext fun j ↦ by simpa [Matrix.vecMul, dotProduct] using h j
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet] using
    congrArg (fun x ↦ vecMul x C.ratMatrix⁻¹) hvm

/-- Any nondegenerate `n`-cone with `1 < |det C|` contains a primitive lattice point in its
fundamental parallelepiped `P_C ∩ ℤ^n`. -/
theorem exists_primitive_mem_fundamentalParallelepiped_of_one_lt_natAbs_det
    {C : LatticeCone n n} (hC : C.IsNondegenerate) (hdet : 1 < C.det.natAbs) :
    ∃ v₀ : Fin n → ℤ, IsPrimitiveLatticeVector v₀ ∧ v₀ ∈ C.fundamentalParallelepiped := by
  have hcard : 1 < (C.fundamentalParallelepipedFinset hC).card := by
    simpa [card_fundamentalParallelepipedFinset hC] using hdet
  obtain ⟨m, hm, hm0⟩ := Finset.exists_mem_ne hcard 0
  have hmf := (mem_fundamentalParallelepipedFinset_iff hC m).1 hm
  obtain ⟨k, v₀, hk, hv₀, hmv⟩ := TauCeti.exists_eq_zsmul_isPrimitive hm0
  refine ⟨v₀, isPrimitiveLatticeVector_iff_isPrimitive.2 hv₀, fun i ↦ ?_⟩
  have hmi := hmf i; rw [hmv, dualCoordRat_zsmul] at hmi
  have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have h0 : 0 ≤ C.dualCoordRat v₀ i := nonneg_of_mul_nonneg_right hmi.1 (by positivity)
  exact ⟨h0, lt_of_le_of_lt (le_mul_of_one_le_left h0 hkQ) hmi.2⟩

private theorem vec_eq_of_deleteRay_eq {A B : LatticeCone n (m + 1)} {j : Fin (m + 1)}
    (hdel : A.deleteRay j = B.deleteRay j) {k : Fin (m + 1)} (hkj : k ≠ j) :
    A.vec k = B.vec k := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
  simpa [deleteRay_vec] using congrArg (fun D : LatticeCone n m ↦ D.vec l) hdel

private theorem dualCoordRat_basis_change {C σ : LatticeCone n n} (hσ : σ.IsNondegenerate)
    (v : Fin n → ℤ) (r : Fin n) :
    C.dualCoordRat v r = ∑ k : Fin n, σ.dualCoordRat v k * C.dualCoordRat (σ.vec k) r := by
  calc C.dualCoordRat v r
      = ∑ x : Fin n, C.dualBasisRat r x *
          ∑ k : Fin n, σ.dualCoordRat v k * (σ.vec k x : ℚ) := by
        rw [dualCoordRat_def]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [(sum_dualCoordRat_smul_vec hσ v x).symm]
    _ = ∑ k : Fin n, σ.dualCoordRat v k * C.dualCoordRat (σ.vec k) r := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp_rw [dualCoordRat_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- If the `j`-th proper facet `C.deleteRay j` extends to a nonsingular cone and a lattice point
`m` lies on the `j`-th facet hyperplane `C.dualCoordRat m j = 0`, then every dual coordinate of
`m` with respect to `C` is an integer. -/
theorem exists_int_dualCoordRat_of_dualCoordRat_eq_zero
    {C : LatticeCone (d + 1) (d + 1)} (hC : C.IsNondegenerate) (j : Fin (d + 1))
    (hE : ∃ E : LatticeCone (d + 1) (d + 1), E.deleteRay j = C.deleteRay j ∧ E.IsNonsingular)
    {m : Fin (d + 1) → ℤ} (hmj : C.dualCoordRat m j = 0) (i : Fin (d + 1)) :
    ∃ z : ℤ, C.dualCoordRat m i = (z : ℚ) := by
  obtain ⟨E, hEj, hEns⟩ := hE
  have hE_nd := hEns.isNondegenerate
  have hEq : E.dualCoordRat m i = C.dualCoordRat m i := by
    rw [dualCoordRat_basis_change hC m i]
    have hkill : (∑ k : Fin (d + 1), C.dualCoordRat m k * E.dualCoordRat (C.vec k) i) =
        ∑ k : Fin (d + 1), C.dualCoordRat m k * E.dualCoordRat (E.vec k) i :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : k = j
        · subst hk; simp [hmj]
        · rw [vec_eq_of_deleteRay_eq hEj.symm hk]
    rw [hkill]; simp_rw [dualCoordRat_vec hE_nd]; simp
  have htop : E.sublattice = ⊤ := ((isNonsingular_tfae hE_nd).out 1 3).1 hEns
  obtain ⟨z, hz⟩ :=
    (mem_sublattice_iff_forall_dualCoordRat_int hE_nd m).1 (htop.symm ▸ trivial) i
  exact ⟨z, hEq ▸ hz⟩

/-- If the `j`-th facet of `C` extends to a nonsingular cone, then every nonzero lattice point in
`C.fundamentalParallelepiped` has strictly positive `j`-th dual coordinate. -/
theorem dualCoordRat_pos_of_mem_fundamentalParallelepiped
    {C : LatticeCone (d + 1) (d + 1)} (hC : C.IsNondegenerate) (j : Fin (d + 1))
    (hE : ∃ E : LatticeCone (d + 1) (d + 1), E.deleteRay j = C.deleteRay j ∧ E.IsNonsingular)
    {m : Fin (d + 1) → ℤ} (hm : m ∈ C.fundamentalParallelepiped) (hm0 : m ≠ 0) :
    0 < C.dualCoordRat m j := by
  refine lt_of_le_of_ne (hm j).1 fun h0 ↦ hm0 (eq_zero_of_forall_dualCoordRat_eq_zero hC fun i ↦ ?_)
  obtain ⟨z, hz⟩ := exists_int_dualCoordRat_of_dualCoordRat_eq_zero hC j hE h0.symm i
  have hmi := hm i; rw [hz] at hmi
  have hz0 : z = 0 := by
    have : (0 : ℤ) ≤ z := by exact_mod_cast hmi.1
    have : z < (1 : ℤ) := by exact_mod_cast hmi.2
    omega
  rw [hz, hz0, Int.cast_zero]

end DualHelpers

/-! ### 2. Ray replacement, ray permutations, and prepending a ray -/

section StellarOperations

variable {n m : ℕ}

/-- Replaces the `i`-th primitive ray of `C` with the primitive vector `v`. -/
def replaceRay (C : LatticeCone n m) (i : Fin m) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) : LatticeCone n m where
  vec := Function.update C.vec i v
  primitive j := by
    by_cases hj : j = i
    · simpa [hj] using hv
    · simpa [Function.update_of_ne hj] using C.primitive j

theorem replaceRay_def (C : LatticeCone n m) (i : Fin m) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) :
    (C.replaceRay i v hv).vec = Function.update C.vec i v := rfl

@[simp, grind =]
theorem replaceRay_vec_apply (C : LatticeCone n m) (i : Fin m) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) (j : Fin m) :
    (C.replaceRay i v hv).vec j = if j = i then v else C.vec j := by
  simp [replaceRay, Function.update_apply]

theorem replaceRay_vec_self (C : LatticeCone n m) (i : Fin m) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) : (C.replaceRay i v hv).vec i = v := by simp

theorem replaceRay_vec_of_ne (C : LatticeCone n m) {i j : Fin m} (hji : j ≠ i) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) : (C.replaceRay i v hv).vec j = C.vec j := by simp [hji]

theorem deleteRay_replaceRay_self (C : LatticeCone n (m + 1)) (j : Fin (m + 1))
    (v : Fin n → ℤ) (hv : IsPrimitiveLatticeVector v) :
    (C.replaceRay j v hv).deleteRay j = C.deleteRay j := by
  ext i r; simp [deleteRay_vec, Fin.succAbove_ne j i]

theorem generatorMatrix_replaceRay (C : LatticeCone n m) (i : Fin m) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) :
    (C.replaceRay i v hv).generatorMatrix = C.generatorMatrix.updateCol i v := by
  ext r j; by_cases hj : j = i <;> simp [hj]

/-- Determinant scaling law under ray replacement:
`det (C.replaceRay i v) = C.dualCoordRat v i * det C` over `ℚ`. -/
theorem det_replaceRay {C : LatticeCone n n} (hC : C.IsNondegenerate) (i : Fin n)
    (v : Fin n → ℤ) (hv : IsPrimitiveLatticeVector v) :
    ((C.replaceRay i v hv).det : ℚ) = C.dualCoordRat v i * (C.det : ℚ) := by
  have hcr := congrArg (Int.cast : ℤ → ℚ) (Matrix.cramer_apply C.generatorMatrix v i)
  rw [← generatorMatrix_replaceRay C i v hv, ← det_def, Matrix.cramer_eq_adjugate_mulVec] at hcr
  rw [← hcr]
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, dualCoordRat_def,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← det_mul_dualBasisRat hC i r]; ring

theorem det_replaceRay_pos {C : LatticeCone n n} (hC : 0 < C.det) {i : Fin n} {v : Fin n → ℤ}
    (hv : IsPrimitiveLatticeVector v) (ht : 0 < C.dualCoordRat v i) :
    0 < (C.replaceRay i v hv).det := by
  have hposQ : (0 : ℚ) < ((C.replaceRay i v hv).det : ℚ) := by
    rw [det_replaceRay hC.ne' i v hv]; exact mul_pos ht (by exact_mod_cast hC)
  exact_mod_cast hposQ

theorem isNondegenerate_replaceRay_iff {C : LatticeCone n n} (hC : C.IsNondegenerate)
    (i : Fin n) (v : Fin n → ℤ) (hv : IsPrimitiveLatticeVector v) :
    (C.replaceRay i v hv).IsNondegenerate ↔ C.dualCoordRat v i ≠ 0 := by
  rw [isNondegenerate_iff, ← Int.cast_ne_zero (α := ℚ), det_replaceRay hC i v hv, mul_ne_zero_iff]
  exact and_iff_left (Int.cast_ne_zero.2 hC)

theorem orientationSign_replaceRay {C : LatticeCone n n} (hC : C.IsNondegenerate) {i : Fin n}
    {v : Fin n → ℤ} (hv : IsPrimitiveLatticeVector v) (ht : 0 < C.dualCoordRat v i) :
    (C.replaceRay i v hv).orientationSign = C.orientationSign := by
  rcases lt_or_gt_of_ne hC with hneg | hpos
  · have hrepZ : (C.replaceRay i v hv).det < 0 := by
      have : ((C.replaceRay i v hv).det : ℚ) < 0 := by
        rw [det_replaceRay hC i v hv]; exact mul_neg_of_pos_of_neg ht (by exact_mod_cast hneg)
      exact_mod_cast this
    rw [orientationSign_def, orientationSign_def, Int.sign_eq_neg_one_of_neg hrepZ,
      Int.sign_eq_neg_one_of_neg hneg]
  · rw [orientationSign_def, orientationSign_def,
      Int.sign_eq_one_of_pos (det_replaceRay_pos hpos hv ht), Int.sign_eq_one_of_pos hpos]

theorem natAbs_det_replaceRay_lt {C : LatticeCone n n} (hC : C.IsNondegenerate) {i : Fin n}
    {v : Fin n → ℤ} (hv : IsPrimitiveLatticeVector v) (h0 : 0 ≤ C.dualCoordRat v i)
    (h1 : C.dualCoordRat v i < 1) :
    (C.replaceRay i v hv).det.natAbs < C.det.natAbs := by
  have habs : |((C.replaceRay i v hv).det : ℚ)| < |(C.det : ℚ)| := by
    rw [det_replaceRay hC i v hv, abs_mul, abs_of_nonneg h0]
    simpa using mul_lt_mul_of_pos_right h1 (abs_pos.2 (Int.cast_ne_zero.2 hC))
  have habsZ : |(C.replaceRay i v hv).det| < |C.det| := by exact_mod_cast habs
  exact Int.ofNat_lt.1 (by simpa only [Int.natCast_natAbs] using habsZ)

/-- Permutes the ordered rays of `C` via `σ : Equiv.Perm (Fin m)`. -/
def permuteRays (C : LatticeCone n m) (σ : Equiv.Perm (Fin m)) : LatticeCone n m where
  vec i := C.vec (σ i)
  primitive i := C.primitive (σ i)

theorem permuteRays_def (C : LatticeCone n m) (σ : Equiv.Perm (Fin m)) :
    C.permuteRays σ = ⟨fun i ↦ C.vec (σ i), fun i ↦ C.primitive (σ i)⟩ := rfl

@[simp, grind =]
theorem permuteRays_vec (C : LatticeCone n m) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (C.permuteRays σ).vec i = C.vec (σ i) := rfl

@[simp] theorem permuteRays_one (C : LatticeCone n m) : C.permuteRays 1 = C := by ext i r; simp

theorem permuteRays_mul (C : LatticeCone n m) (σ τ : Equiv.Perm (Fin m)) :
    C.permuteRays (σ * τ) = (C.permuteRays σ).permuteRays τ := by ext i r; simp

theorem generatorMatrix_permuteRays (C : LatticeCone n m) (σ : Equiv.Perm (Fin m)) :
    (C.permuteRays σ).generatorMatrix = C.generatorMatrix.submatrix id σ := by ext r j; simp

@[simp]
theorem det_permuteRays (C : LatticeCone n n) (σ : Equiv.Perm (Fin n)) :
    (C.permuteRays σ).det = (Equiv.Perm.sign σ : ℤ) * C.det := by
  rw [det_def, generatorMatrix_permuteRays, Matrix.det_permute', det_def]; rfl

theorem isNondegenerate_permuteRays_iff (C : LatticeCone n n) (σ : Equiv.Perm (Fin n)) :
    (C.permuteRays σ).IsNondegenerate ↔ C.IsNondegenerate := by
  rw [isNondegenerate_iff, isNondegenerate_iff, det_permuteRays, mul_ne_zero_iff]
  exact and_iff_right (Units.ne_zero _)

/-- Prepends a primitive ray `v` at slot `0` in front of the ordered rays of `C`. -/
def prependRay (C : LatticeCone n m) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) : LatticeCone n (m + 1) where
  vec := Fin.cons v C.vec
  primitive := Fin.cases hv C.primitive

theorem prependRay_def (C : LatticeCone n m) (v : Fin n → ℤ) (hv : IsPrimitiveLatticeVector v) :
    (C.prependRay v hv).vec = Fin.cons v C.vec := rfl

@[simp] theorem prependRay_vec_zero (C : LatticeCone n m) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) : (C.prependRay v hv).vec 0 = v := rfl

@[simp] theorem prependRay_vec_succ (C : LatticeCone n m) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) (i : Fin m) :
    (C.prependRay v hv).vec i.succ = C.vec i := rfl

@[simp] theorem deleteRay_zero_prependRay (C : LatticeCone n m) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) : (C.prependRay v hv).deleteRay 0 = C := by
  ext i r; simp [deleteRay_vec]

theorem deleteRay_succ_prependRay (C : LatticeCone n m) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) (k : Fin m) :
    (C.prependRay v hv).deleteRay k.succ =
      (C.replaceRay k v hv).permuteRays k.cycleRange.symm := by
  have : NeZero m := ⟨(Fin.pos k).ne'⟩
  ext i r
  simp only [deleteRay_vec, permuteRays_vec]
  by_cases hi0 : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext hi0
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 (Fin.zero_le k)),
      Fin.castSucc_zero, prependRay_vec_zero, Fin.cycleRange_symm_zero, replaceRay_vec_self]
  · by_cases hik : (i : ℕ) ≤ (k : ℕ)
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 (Fin.le_def.2 hik))]
      let j : Fin m := ⟨(i : ℕ) - 1, by omega⟩
      have hj_lt : j < k := Fin.lt_def.2 (by dsimp [j]; omega)
      have hcast : i.castSucc = j.succ := Fin.ext (by
        rw [Fin.val_castSucc, Fin.val_succ]; dsimp [j]; omega)
      have hij : j + 1 = i := Fin.ext (by
        have hlt : (j : ℕ) + 1 < m := by dsimp [j]; omega
        rw [Fin.val_add_one_of_lt' hlt]; dsimp [j]; omega)
      have hcyc : k.cycleRange.symm i = j := k.cycleRange.symm_apply_eq.2 <| by
        rw [Fin.cycleRange_of_lt hj_lt]; exact hij.symm
      rw [hcast, prependRay_vec_succ, hcyc, replaceRay_vec_of_ne _ hj_lt.ne]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 (Fin.lt_def.2 (by omega))),
        prependRay_vec_succ]
      have hgt : k < i := Fin.lt_def.2 (by omega)
      have hcyc : k.cycleRange.symm i = i :=
        k.cycleRange.symm_apply_eq.2 (Fin.cycleRange_of_gt hgt).symm
      rw [hcyc, replaceRay_vec_of_ne _ hgt.ne']

/-- Prepending a primitive lattice vector with nonnegative dual coordinates in a nondegenerate
`n`-cone produces a salient `(n + 1)`-cone. -/
theorem isSalientCone_prependRay {C : LatticeCone n n} (hC : C.IsNondegenerate) {v : Fin n → ℤ}
    (hv : IsPrimitiveLatticeVector v) (hnonneg : ∀ i, 0 ≤ C.dualCoordRat v i) :
    (C.prependRay v hv).IsSalientCone := by
  intro a ha hsum
  have hpair (k : Fin n) : a 0 * C.dualCoordRat v k + a k.succ = 0 := by
    have hdot :
        ∑ r : Fin n, C.dualBasisRat k r *
          (∑ j : Fin (n + 1), a j * ((C.prependRay v hv).vec j r : ℚ)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrArg (C.dualBasisRat k r * ·) (congrFun hsum r)
    rw [← hdot]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Fin.sum_univ_succ]
    simp only [prependRay_vec_zero, prependRay_vec_succ]
    have hfirst : (∑ r : Fin n, C.dualBasisRat k r * (a 0 * (v r : ℚ))) =
        a 0 * C.dualCoordRat v k := by
      rw [dualCoordRat_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hrest :
        (∑ i : Fin n, ∑ r : Fin n, C.dualBasisRat k r * (a i.succ * (C.vec i r : ℚ))) =
          a k.succ := by
      have hinner (i : Fin n) :
          (∑ r : Fin n, C.dualBasisRat k r * (a i.succ * (C.vec i r : ℚ))) =
            a i.succ * (if k = i then 1 else 0) := by
        rw [← sum_dualBasisRat_mul_vec hC k i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      simp_rw [hinner]; simp
    rw [hfirst, hrest]
  have ha0k (k : Fin n) : a 0 * C.dualCoordRat v k = 0 :=
    le_antisymm (by linarith [hpair k, ha k.succ]) (mul_nonneg (ha 0) (hnonneg k))
  have hak (k : Fin n) : a k.succ = 0 := by linarith [hpair k, ha0k k]
  refine Fin.cases ?_ hak
  by_contra hne
  exact hv.1 (eq_zero_of_forall_dualCoordRat_eq_zero hC fun k ↦
    (mul_eq_zero.1 (ha0k k)).resolve_left hne)

end StellarOperations

end LatticeCone

/-! ### 3. Alternating cone cocycles and the stellar subdivision chain identity -/

section CocycleChain

/-- An `M`-valued function on `n`-cones in `ℤ^n` is an *alternating cone cocycle* when it
vanishes on degenerate cones, transforms by `Equiv.Perm.sign σ` under ray permutations, and
vanishes on the boundary of every salient `(n + 1)`-cone. -/
def IsAlternatingConeCocycle {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : LatticeCone n n → M) : Prop :=
  (∀ C : LatticeCone n n, ¬ C.IsNondegenerate → F C = 0) ∧
  (∀ (C : LatticeCone n n) (σ : Equiv.Perm (Fin n)),
    F (C.permuteRays σ) = (Equiv.Perm.sign σ : ℤ) • F C) ∧
  (∀ E : LatticeCone n (n + 1), E.IsSalientCone →
    (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) • F (E.deleteRay k)) = 0)

theorem isAlternatingConeCocycle_iff {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : LatticeCone n n → M) :
    IsAlternatingConeCocycle F ↔
      (∀ C : LatticeCone n n, ¬ C.IsNondegenerate → F C = 0) ∧
      (∀ (C : LatticeCone n n) (σ : Equiv.Perm (Fin n)),
        F (C.permuteRays σ) = (Equiv.Perm.sign σ : ℤ) • F C) ∧
      (∀ E : LatticeCone n (n + 1), E.IsSalientCone →
        (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) • F (E.deleteRay k)) = 0) :=
  Iff.rfl

/-- Non-vacuity and non-tautology witness for `IsAlternatingConeCocycle` on `ℤ²`. -/
theorem exists_isAlternatingConeCocycle_and_not :
    (∃ F : LatticeCone 2 2 → ℤ, IsAlternatingConeCocycle F ∧ F (LatticeCone.standard 2) ≠ 0) ∧
      (∃ F : LatticeCone 2 2 → ℤ, ¬ IsAlternatingConeCocycle F) := by
  let F : LatticeCone 2 2 → ℤ := fun C ↦ |C.vec 1 0| - |C.vec 0 0|
  refine ⟨⟨F, ⟨fun C hC ↦ ?_, fun C σ ↦ ?_, fun E _ ↦ ?_⟩, by simp [F]⟩,
    ⟨fun _ ↦ 1, fun h ↦ ?_⟩⟩
  · rw [LatticeCone.isNondegenerate_iff, not_not, LatticeCone.det_def, Matrix.det_fin_two] at hC
    simp only [LatticeCone.generatorMatrix_apply] at hC
    have hdet : C.vec 0 0 * C.vec 1 1 = C.vec 1 0 * C.vec 0 1 := by linarith
    have hcop (j : Fin 2) : IsCoprime (C.vec j 0) (C.vec j 1) :=
      Int.isCoprime_iff_gcd_eq_one.2 ((C.primitive j).2 _ fun r ↦ by
        fin_cases r <;> [exact Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _);
          exact Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)])
    have hd01 : C.vec 0 0 ∣ C.vec 1 0 := (hcop 0).dvd_of_dvd_mul_right ⟨C.vec 1 1, hdet.symm⟩
    have hd10 : C.vec 1 0 ∣ C.vec 0 0 := (hcop 1).dvd_of_dvd_mul_right ⟨C.vec 0 1, hdet⟩
    rcases Int.associated_iff.1 (associated_of_dvd_dvd hd01 hd10) with heq | heq <;> simp [F, heq]
  · have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · left; exact Equiv.ext fun i ↦ by fin_cases i <;> simp [h0, h1]
      · right; exact Equiv.ext fun i ↦ by fin_cases i <;> simp [h0, h1]
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    rcases hσ with rfl | rfl
    · simp [F]
    · simp [F, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  · have h21 : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := by decide
    simp [F, Fin.sum_univ_three, h21]
  · have hdeg : ¬ (⟨fun _ ↦ Pi.single 0 1, fun _ ↦ isPrimitive_stdBasis 0⟩ :
        LatticeCone 2 2).IsNondegenerate := by
      rw [LatticeCone.isNondegenerate_iff, LatticeCone.det_def, Matrix.det_fin_two]; simp
    have h0 := h.1 _ hdeg; norm_num at h0

/-- The subgroup of `ConeChain n n` generated by degenerate cones, alternating ray-permutation
relations, and boundaries of salient `(n + 1)`-cones. -/
noncomputable def coneCocycleRelSubgroup (n : ℕ) : AddSubgroup (ConeChain n n) :=
  AddSubgroup.closure
    ({c : ConeChain n n | ∃ C : LatticeCone n n, ¬ C.IsNondegenerate ∧ c = Finsupp.single C 1} ∪
     {c : ConeChain n n | ∃ (C : LatticeCone n n) (σ : Equiv.Perm (Fin n)),
       c = Finsupp.single (C.permuteRays σ) 1 -
         ((Equiv.Perm.sign σ : ℤ) • Finsupp.single C 1)} ∪
     {c : ConeChain n n | ∃ E : LatticeCone n (n + 1), E.IsSalientCone ∧
       c = coneBoundary (Finsupp.single E 1)})

/-- Evaluates a cone chain in `ConeChain n n` along a cone function `F : LatticeCone n n → M`. -/
noncomputable def evalConeChain {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : LatticeCone n n → M) : ConeChain n n →+ M :=
  Finsupp.liftAddHom fun C ↦ zmultiplesHom M (F C)

@[simp]
theorem evalConeChain_single_one {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : LatticeCone n n → M) (C : LatticeCone n n) :
    evalConeChain F (Finsupp.single C (1 : ℤ)) = F C := by simp [evalConeChain]

theorem IsAlternatingConeCocycle.evalConeChain_eq_zero_of_mem {n : ℕ} {M : Type*}
    [AddCommGroup M] {F : LatticeCone n n → M} (hF : IsAlternatingConeCocycle F)
    {c : ConeChain n n} (hc : c ∈ coneCocycleRelSubgroup n) :
    evalConeChain F c = 0 := by
  refine AddSubgroup.closure_induction ?_ (map_zero _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ ha ↦ by rw [map_neg, ha, neg_zero]) hc
  rintro x ((⟨C, hC, rfl⟩ | ⟨C, σ, rfl⟩) | ⟨E, hE, rfl⟩)
  · simp [hF.1 C hC]
  · rw [map_sub, map_zsmul, evalConeChain_single_one, evalConeChain_single_one, hF.2.1 C σ,
      sub_self]
  · rw [coneBoundary_single_one, map_sum]; simp_rw [map_zsmul, evalConeChain_single_one]
    exact hF.2.2 E hE

theorem IsAlternatingConeCocycle.eq_sum_of_sub_mem {n : ℕ} {M : Type*} [AddCommGroup M]
    {F : LatticeCone n n → M} (hF : IsAlternatingConeCocycle F)
    {C : LatticeCone n n} {cones : List (LatticeCone n n)}
    (hsub : Finsupp.single C (1 : ℤ) - (cones.map fun D ↦ Finsupp.single D (1 : ℤ)).sum ∈
      coneCocycleRelSubgroup n) :
    F C = (cones.map F).sum := by
  have hev := hF.evalConeChain_eq_zero_of_mem hsub
  rw [map_sub, evalConeChain_single_one, map_list_sum, List.map_map,
    show (List.map (evalConeChain F ∘ fun D ↦ Finsupp.single D (1 : ℤ)) cones) = cones.map F from
      List.map_congr_left fun D _ ↦ evalConeChain_single_one F D] at hev
  exact sub_eq_zero.1 hev

/-- Outer + inner cocycle evaluation identity from a `coneCocycleRelSubgroup` witness. -/
theorem IsAlternatingConeCocycle.eq_outer_add_inner_of_sub_mem {n : ℕ} {M : Type*}
    [AddCommGroup M] {F : LatticeCone n n → M} (hF : IsAlternatingConeCocycle F)
    {C : LatticeCone n n} {outer : Fin n → LatticeCone n n}
    {inner : List (LatticeCone n n)}
    (hsub : Finsupp.single C (1 : ℤ) -
        ((∑ j : Fin n, Finsupp.single (outer j) (1 : ℤ)) +
          (inner.map fun D ↦ Finsupp.single D (1 : ℤ)).sum) ∈
      coneCocycleRelSubgroup n) :
    F C = (∑ j : Fin n, F (outer j)) + (inner.map F).sum := by
  have hev := hF.evalConeChain_eq_zero_of_mem hsub
  rw [map_sub, map_add, evalConeChain_single_one, map_sum, map_list_sum, List.map_map] at hev
  simp_rw [evalConeChain_single_one] at hev
  rw [show (List.map (evalConeChain F ∘ fun D ↦ Finsupp.single D (1 : ℤ)) inner) = inner.map F from
    List.map_congr_left fun D _ ↦ evalConeChain_single_one F D] at hev
  exact sub_eq_zero.1 hev

/-- Boundary of `C.prependRay v hv` in `ConeChain n n`. -/
theorem coneBoundary_prependRay {n : ℕ} (C : LatticeCone n n) (v : Fin n → ℤ)
    (hv : IsPrimitiveLatticeVector v) :
    coneBoundary (Finsupp.single (C.prependRay v hv) (1 : ℤ)) =
      Finsupp.single C (1 : ℤ) + ∑ k : Fin n, (-1 : ℤ) ^ ((k : ℕ) + 1) •
        Finsupp.single ((C.replaceRay k v hv).permuteRays k.cycleRange.symm) (1 : ℤ) := by
  rw [coneBoundary_single_one, Fin.sum_univ_succ, LatticeCone.deleteRay_zero_prependRay]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [LatticeCone.deleteRay_succ_prependRay]

/-- Stellar subdivision chain relation in `coneCocycleRelSubgroup n` for a nondegenerate `n`-cone
`C` and a primitive ray `v` with nonnegative dual coordinates. -/
theorem sub_sum_replaceRay_mem_coneCocycleRelSubgroup {n : ℕ} {C : LatticeCone n n}
    (hC : C.IsNondegenerate) {v : Fin n → ℤ} (hv : IsPrimitiveLatticeVector v)
    (hnonneg : ∀ i, 0 ≤ C.dualCoordRat v i) :
    Finsupp.single C (1 : ℤ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < C.dualCoordRat v i),
          Finsupp.single (C.replaceRay i v hv) (1 : ℤ) ∈
      coneCocycleRelSubgroup n := by
  let S := coneCocycleRelSubgroup n
  have hbd : coneBoundary (Finsupp.single (C.prependRay v hv) (1 : ℤ)) ∈ S :=
    AddSubgroup.subset_closure <| Or.inr ⟨C.prependRay v hv,
      LatticeCone.isSalientCone_prependRay hC hv hnonneg, rfl⟩
  rw [coneBoundary_prependRay] at hbd
  have hperm (k : Fin n) :
      ((-1 : ℤ) ^ ((k : ℕ) + 1) •
        Finsupp.single ((C.replaceRay k v hv).permuteRays k.cycleRange.symm) (1 : ℤ)) +
      Finsupp.single (C.replaceRay k v hv) (1 : ℤ) ∈ S := by
    have hgen : Finsupp.single ((C.replaceRay k v hv).permuteRays k.cycleRange.symm) (1 : ℤ) -
        ((Equiv.Perm.sign k.cycleRange.symm : ℤ) •
          Finsupp.single (C.replaceRay k v hv) (1 : ℤ)) ∈ S :=
      AddSubgroup.subset_closure <| Or.inl (Or.inr ⟨C.replaceRay k v hv, k.cycleRange.symm, rfl⟩)
    rw [show ((Equiv.Perm.sign k.cycleRange.symm : ℤˣ) : ℤ) = (-1 : ℤ) ^ (k : ℕ) by
      rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange]; simp] at hgen
    have hsmul := S.zsmul_mem hgen ((-1 : ℤ) ^ ((k : ℕ) + 1))
    have hexp : (-1 : ℤ) ^ ((k : ℕ) + 1) * (-1 : ℤ) ^ (k : ℕ) = -1 := by
      rw [← pow_add, show (k : ℕ) + 1 + (k : ℕ) = 2 * (k : ℕ) + 1 by omega, pow_add, pow_mul]
      norm_num
    rwa [smul_sub, smul_smul, hexp, neg_one_smul, sub_neg_eq_add] at hsmul
  have hsum_perm :
      (∑ k : Fin n, (-1 : ℤ) ^ ((k : ℕ) + 1) •
        Finsupp.single ((C.replaceRay k v hv).permuteRays k.cycleRange.symm) (1 : ℤ)) +
      ∑ k : Fin n, Finsupp.single (C.replaceRay k v hv) (1 : ℤ) ∈ S := by
    rw [← Finset.sum_add_distrib]; exact S.sum_mem fun k _ ↦ hperm k
  have hfull : Finsupp.single C (1 : ℤ) - ∑ k : Fin n, Finsupp.single (C.replaceRay k v hv) 1 ∈
      S := by
    have hdiff := S.sub_mem hbd hsum_perm
    rwa [show (Finsupp.single C (1 : ℤ) + ∑ k : Fin n, (-1 : ℤ) ^ ((k : ℕ) + 1) •
          Finsupp.single ((C.replaceRay k v hv).permuteRays k.cycleRange.symm) (1 : ℤ)) -
        ((∑ k : Fin n, (-1 : ℤ) ^ ((k : ℕ) + 1) •
          Finsupp.single ((C.replaceRay k v hv).permuteRays k.cycleRange.symm) (1 : ℤ)) +
          ∑ k : Fin n, Finsupp.single (C.replaceRay k v hv) (1 : ℤ)) =
        Finsupp.single C (1 : ℤ) - ∑ k : Fin n, Finsupp.single (C.replaceRay k v hv) (1 : ℤ) by
      abel] at hdiff
  have hdeg :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ 0 < C.dualCoordRat v k),
        Finsupp.single (C.replaceRay k v hv) (1 : ℤ) ∈ S := by
    refine S.sum_mem fun k hk ↦ AddSubgroup.subset_closure <| Or.inl (Or.inl
      ⟨C.replaceRay k v hv, ?_, rfl⟩)
    rw [LatticeCone.isNondegenerate_replaceRay_iff hC]
    exact not_ne_iff.2 (le_antisymm (not_lt.1 (Finset.mem_filter.1 hk).2) (hnonneg k))
  have hres := S.add_mem hfull hdeg
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin n ↦ 0 < C.dualCoordRat v k)
    (fun k : Fin n ↦ Finsupp.single (C.replaceRay k v hv) (1 : ℤ))).symm
  rwa [show (Finsupp.single C (1 : ℤ) - ∑ k : Fin n, Finsupp.single (C.replaceRay k v hv) 1) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ 0 < C.dualCoordRat v k),
        Finsupp.single (C.replaceRay k v hv) (1 : ℤ) =
      Finsupp.single C (1 : ℤ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < C.dualCoordRat v i),
          Finsupp.single (C.replaceRay i v hv) (1 : ℤ) by
    conv_lhs => rw [hpart]
    abel] at hres

/-- Stellar subdivision additivity for any alternating cone cocycle `F`. -/
theorem IsAlternatingConeCocycle.sum_replaceRay_eq {n : ℕ} {M : Type*} [AddCommGroup M]
    {F : LatticeCone n n → M} (hF : IsAlternatingConeCocycle F)
    {C : LatticeCone n n} (hC : C.IsNondegenerate) {v : Fin n → ℤ}
    (hv : IsPrimitiveLatticeVector v) (hnonneg : ∀ i, 0 ≤ C.dualCoordRat v i) :
    F C = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < C.dualCoordRat v i),
      F (C.replaceRay i v hv) := by
  have hev := hF.evalConeChain_eq_zero_of_mem
    (sub_sum_replaceRay_mem_coneCocycleRelSubgroup hC hv hnonneg)
  rw [map_sub, evalConeChain_single_one, map_sum] at hev
  simp_rw [evalConeChain_single_one] at hev; exact sub_eq_zero.1 hev

end CocycleChain

/-! ### 4. Fulton unimodular subdivision and boundary-preserving inner/outer decomposition -/

section FultonSubdivision

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem list_sum_finRange_flatMap {α : Type*} [AddCommMonoid α] {d : ℕ}
    (f : Fin d → List α) : ((List.finRange d).flatMap f).sum = ∑ j : Fin d, (f j).sum := by
  rw [list_sum_flatMap, ← Multiset.sum_coe]; rfl

private theorem sub_flatMap_mem {α : Type*} {n : ℕ} (S : Finset α)
    (g : α → LatticeCone n n) (f : {x // x ∈ S} → List (LatticeCone n n))
    (hf : ∀ i : {x // x ∈ S}, Finsupp.single (g i.1) (1 : ℤ) -
      ((f i).map fun D ↦ Finsupp.single D (1 : ℤ)).sum ∈ coneCocycleRelSubgroup n) :
    (∑ i ∈ S, Finsupp.single (g i) (1 : ℤ)) -
      ((S.attach.toList.flatMap f).map fun D ↦ Finsupp.single D (1 : ℤ)).sum ∈
        coneCocycleRelSubgroup n := by
  have hflat : ((S.attach.toList.flatMap f).map fun D ↦ Finsupp.single D (1 : ℤ)).sum =
      ∑ i ∈ S.attach, ((f i).map fun D ↦ Finsupp.single D (1 : ℤ)).sum := by
    rw [List.map_flatMap, list_sum_flatMap, ← Multiset.sum_coe]
    change (Multiset.map (fun i ↦ ((f i).map fun D ↦ Finsupp.single D (1 : ℤ)).sum)
      (S.attach.toList : Multiset _)).sum = _
    rw [Finset.coe_toList]; rfl
  rw [hflat, ← Finset.sum_attach S fun i ↦ Finsupp.single (g i) (1 : ℤ), ← Finset.sum_sub_distrib]
  exact (coneCocycleRelSubgroup n).sum_mem fun i _ ↦ hf i

/-- Generic Fulton unimodular subdivision preserving any predicate `P` that is stable under
positive-coordinate stellar replacement from the fundamental parallelepiped. -/
theorem exists_unimodular_subdivision_preserving
    {n : ℕ} (P : LatticeCone n n → Prop)
    (hP_step : ∀ (σ : LatticeCone n n), σ.IsNondegenerate →
      ∀ (v : Fin n → ℤ) (hv : IsPrimitiveLatticeVector v),
      v ∈ σ.fundamentalParallelepiped → P σ →
      ∀ i : Fin n, 0 < σ.dualCoordRat v i → P (σ.replaceRay i v hv))
    {C : LatticeCone n n} (hC : C.IsNondegenerate) (hPC : P C) :
    ∃ cones : List (LatticeCone n n),
      (∀ D ∈ cones, D.det = C.orientationSign) ∧ (∀ D ∈ cones, P D) ∧
      Finsupp.single C (1 : ℤ) - (cones.map fun D ↦ Finsupp.single D (1 : ℤ)).sum ∈
        coneCocycleRelSubgroup n := by
  classical
  let Motive : ℕ → Prop := fun k ↦
    ∀ σ : LatticeCone n n, σ.IsNondegenerate → σ.det.natAbs = k → P σ →
      ∃ cones : List (LatticeCone n n),
        (∀ D ∈ cones, D.det = σ.orientationSign) ∧ (∀ D ∈ cones, P D) ∧
        Finsupp.single σ (1 : ℤ) - (cones.map fun D ↦ Finsupp.single D (1 : ℤ)).sum ∈
          coneCocycleRelSubgroup n
  have hind : ∀ k : ℕ, Motive k := fun k ↦ Nat.strongRecOn k fun k ih σ hσ hk hPσ ↦ by
    rcases eq_or_lt_of_le (hk ▸ Int.natAbs_pos.2 hσ : 1 ≤ k) with hk1 | hk_gt
    · refine ⟨[σ], fun D hD ↦ ?_, fun D hD ↦ (List.mem_singleton.1 hD) ▸ hPσ, by simp⟩
      obtain rfl := List.mem_singleton.1 hD
      have hsign := Int.sign_mul_natAbs D.det
      rw [hk.trans hk1.symm, Nat.cast_one, mul_one] at hsign
      exact hsign.symm.trans (LatticeCone.orientationSign_def D).symm
    · obtain ⟨v₀, hv₀, hv₀P⟩ :=
        LatticeCone.exists_primitive_mem_fundamentalParallelepiped_of_one_lt_natAbs_det
          hσ (hk ▸ hk_gt)
      let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < σ.dualCoordRat v₀ i
      have hchild : ∀ i ∈ S, ∃ cones_i : List (LatticeCone n n),
          (∀ D ∈ cones_i, D.det = σ.orientationSign) ∧ (∀ D ∈ cones_i, P D) ∧
          Finsupp.single (σ.replaceRay i v₀ hv₀) (1 : ℤ) -
            (cones_i.map fun D ↦ Finsupp.single D (1 : ℤ)).sum ∈ coneCocycleRelSubgroup n := by
        intro i hi
        have hti : 0 < σ.dualCoordRat v₀ i := (Finset.mem_filter.1 hi).2
        obtain ⟨cones_i, hdet_i, hP_i, hch_i⟩ := ih _
          (hk ▸ LatticeCone.natAbs_det_replaceRay_lt hσ hv₀ (hv₀P i).1 (hv₀P i).2)
          (σ.replaceRay i v₀ hv₀)
          ((LatticeCone.isNondegenerate_replaceRay_iff hσ i v₀ hv₀).2 hti.ne') rfl
          (hP_step σ hσ v₀ hv₀ hv₀P hPσ i hti)
        exact ⟨cones_i, fun D hD ↦ (hdet_i D hD).trans
          (LatticeCone.orientationSign_replaceRay hσ hv₀ hti), hP_i, hch_i⟩
      choose f hf_det hf_P hf_ch using fun i : {x // x ∈ S} ↦ hchild i.1 i.2
      refine ⟨S.attach.toList.flatMap f,
        fun D hD ↦ by obtain ⟨i, _, hDi⟩ := List.mem_flatMap.1 hD; exact hf_det i D hDi,
        fun D hD ↦ by obtain ⟨i, _, hDi⟩ := List.mem_flatMap.1 hD; exact hf_P i D hDi, ?_⟩
      have hcomb := (coneCocycleRelSubgroup n).add_mem
        (sub_sum_replaceRay_mem_coneCocycleRelSubgroup hσ hv₀ fun i ↦ (hv₀P i).1)
        (sub_flatMap_mem S (fun i ↦ σ.replaceRay i v₀ hv₀) f hf_ch)
      dsimp only [S] at hcomb; rwa [sub_add_sub_cancel] at hcomb
  exact hind C.det.natAbs C hC rfl hPC

/-- Unconditional Fulton unimodular subdivision of an arbitrary nondegenerate `n`-cone `C` into
nonsingular cones of the same orientation inside `|C|`. -/
theorem exists_unimodular_subdivision {n : ℕ} {C : LatticeCone n n} (hC : C.IsNondegenerate) :
    ∃ cones : List (LatticeCone n n),
      (∀ D ∈ cones, D.det = C.orientationSign) ∧
      (∀ D ∈ cones, ∀ r j : Fin n, 0 ≤ C.dualCoordRat (D.vec r) j) ∧
      Finsupp.single C (1 : ℤ) - (cones.map fun D ↦ Finsupp.single D (1 : ℤ)).sum ∈
        coneCocycleRelSubgroup n := by
  refine exists_unimodular_subdivision_preserving
    (fun σ ↦ ∀ r j : Fin n, 0 ≤ C.dualCoordRat (σ.vec r) j)
    (fun σ hσ v hv hvP hPσ i _ r j ↦ ?_) hC fun r j ↦ ?_
  · by_cases hri : r = i
    · subst hri; rw [LatticeCone.replaceRay_vec_self, LatticeCone.dualCoordRat_basis_change hσ]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hvP k).1 (hPσ k j)
    · rw [LatticeCone.replaceRay_vec_of_ne _ hri]; exact hPσ r j
  · rw [LatticeCone.dualCoordRat_vec hC]; split_ifs <;> norm_num

private def HasTwoPosRays {n : ℕ} (C σ : LatticeCone n n) (r : Fin n) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ 0 < C.dualCoordRat (σ.vec a) r ∧ 0 < C.dualCoordRat (σ.vec b) r

private theorem dualCoordRat_replaceRay_pos {n : ℕ} {C σ : LatticeCone n n}
    (hσ : σ.IsNondegenerate) (hnn : ∀ k r : Fin n, 0 ≤ C.dualCoordRat (σ.vec k) r)
    {v : Fin n → ℤ} (hv : IsPrimitiveLatticeVector v) (hvP : v ∈ σ.fundamentalParallelepiped)
    {r k a : Fin n} (hk : 0 < σ.dualCoordRat v k) (ha : 0 < C.dualCoordRat (σ.vec a) r) :
    0 < C.dualCoordRat ((σ.replaceRay k v hv).vec a) r := by
  by_cases hak : a = k
  · subst hak; rw [LatticeCone.replaceRay_vec_self, LatticeCone.dualCoordRat_basis_change hσ v r]
    exact lt_of_lt_of_le (mul_pos hk ha) <| Finset.single_le_sum
      (f := fun m ↦ σ.dualCoordRat v m * C.dualCoordRat (σ.vec m) r)
      (fun m _ ↦ mul_nonneg (hvP m).1 (hnn m r)) (Finset.mem_univ a)
  · rw [LatticeCone.replaceRay_vec_of_ne _ hak]; exact ha

private theorem hasTwoPosRays_replaceRay {n : ℕ} {C σ : LatticeCone n n}
    (hσ : σ.IsNondegenerate) (hnn : ∀ k r : Fin n, 0 ≤ C.dualCoordRat (σ.vec k) r)
    {v : Fin n → ℤ} (hv : IsPrimitiveLatticeVector v) (hvP : v ∈ σ.fundamentalParallelepiped)
    {r k : Fin n} (htwo : HasTwoPosRays C σ r) (hk : 0 < σ.dualCoordRat v k) :
    HasTwoPosRays C (σ.replaceRay k v hv) r := by
  obtain ⟨a, b, hab, ha, hb⟩ := htwo
  exact ⟨a, b, hab, dualCoordRat_replaceRay_pos hσ hnn hv hvP hk ha,
    dualCoordRat_replaceRay_pos hσ hnn hv hvP hk hb⟩

private theorem exists_inner_subdivision_of_hasTwoPosRays {n : ℕ} {C τ : LatticeCone n n}
    (hτ : 0 < τ.det) (hnn : ∀ k r : Fin n, 0 ≤ C.dualCoordRat (τ.vec k) r)
    (htwo : ∀ r : Fin n, HasTwoPosRays C τ r) :
    ∃ cones : List (LatticeCone n n),
      (∀ D ∈ cones, D.det = 1 ∧ (∀ k r : Fin n, 0 ≤ C.dualCoordRat (D.vec k) r) ∧
        (∀ r : Fin n, HasTwoPosRays C D r)) ∧
      Finsupp.single τ (1 : ℤ) - (cones.map fun D ↦ Finsupp.single D (1 : ℤ)).sum ∈
        coneCocycleRelSubgroup n := by
  have horig : τ.orientationSign = 1 := by
    rw [LatticeCone.orientationSign_def, Int.sign_eq_one_of_pos hτ]
  have hstep : ∀ (σ : LatticeCone n n), σ.IsNondegenerate →
      ∀ (v : Fin n → ℤ) (hv : IsPrimitiveLatticeVector v), v ∈ σ.fundamentalParallelepiped →
      ((∀ k r : Fin n, 0 ≤ C.dualCoordRat (σ.vec k) r) ∧ (∀ r : Fin n, HasTwoPosRays C σ r)) →
      ∀ i : Fin n, 0 < σ.dualCoordRat v i →
      (∀ k r : Fin n, 0 ≤ C.dualCoordRat ((σ.replaceRay i v hv).vec k) r) ∧
        (∀ r : Fin n, HasTwoPosRays C (σ.replaceRay i v hv) r) := by
    intro σ hσ v hv hvP ⟨hσ_nn, hσ_two⟩ i hi
    refine ⟨fun k r ↦ ?_, fun r ↦ hasTwoPosRays_replaceRay hσ hσ_nn hv hvP (hσ_two r) hi⟩
    by_cases hki : k = i
    · subst hki; rw [LatticeCone.replaceRay_vec_self, LatticeCone.dualCoordRat_basis_change hσ v r]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hvP m).1 (hσ_nn m r)
    · rw [LatticeCone.replaceRay_vec_of_ne _ hki]; exact hσ_nn k r
  obtain ⟨cones, hdet, hP, hch⟩ := exists_unimodular_subdivision_preserving
    (fun σ ↦ (∀ k r : Fin n, 0 ≤ C.dualCoordRat (σ.vec k) r) ∧ (∀ r : Fin n, HasTwoPosRays C σ r))
    hstep hτ.ne' ⟨hnn, htwo⟩
  exact ⟨cones, fun D hD ↦ ⟨(hdet D hD).trans horig, (hP D hD).1, (hP D hD).2⟩, hch⟩

private theorem exists_boundary_branch_subdivision
    {d : ℕ} {C : LatticeCone (d + 1) (d + 1)} (hC : C.IsNondegenerate) (j : Fin (d + 1))
    (hEj : ∃ E : LatticeCone (d + 1) (d + 1), E.deleteRay j = C.deleteRay j ∧ E.IsNonsingular)
    {σ : LatticeCone (d + 1) (d + 1)} (hσ : 0 < σ.det) (hσ_del : σ.deleteRay j = C.deleteRay j)
    (hσ_pos : ∀ r : Fin (d + 1), 0 < C.dualCoordRat (σ.vec j) r) :
    ∃ (D₀ : LatticeCone (d + 1) (d + 1)) (inner_j : List (LatticeCone (d + 1) (d + 1))),
      D₀.det = 1 ∧ D₀.deleteRay j = C.deleteRay j ∧
      (∀ r : Fin (d + 1), 0 < C.dualCoordRat (D₀.vec j) r) ∧
      (∀ D ∈ inner_j, D.det = 1 ∧ (∀ k r : Fin (d + 1), 0 ≤ C.dualCoordRat (D.vec k) r) ∧
        (∀ r : Fin (d + 1), HasTwoPosRays C D r)) ∧
      Finsupp.single σ (1 : ℤ) -
          (Finsupp.single D₀ (1 : ℤ) + (inner_j.map fun D ↦ Finsupp.single D (1 : ℤ)).sum) ∈
        coneCocycleRelSubgroup (d + 1) := by
  classical
  let Motive : ℕ → Prop := fun m ↦
    ∀ σ : LatticeCone (d + 1) (d + 1), 0 < σ.det → σ.det.natAbs = m →
      σ.deleteRay j = C.deleteRay j → (∀ r : Fin (d + 1), 0 < C.dualCoordRat (σ.vec j) r) →
      ∃ (D₀ : LatticeCone (d + 1) (d + 1)) (inner_j : List (LatticeCone (d + 1) (d + 1))),
        D₀.det = 1 ∧ D₀.deleteRay j = C.deleteRay j ∧
        (∀ r : Fin (d + 1), 0 < C.dualCoordRat (D₀.vec j) r) ∧
        (∀ D ∈ inner_j, D.det = 1 ∧ (∀ k r : Fin (d + 1), 0 ≤ C.dualCoordRat (D.vec k) r) ∧
          (∀ r : Fin (d + 1), HasTwoPosRays C D r)) ∧
        Finsupp.single σ (1 : ℤ) -
            (Finsupp.single D₀ (1 : ℤ) + (inner_j.map fun D ↦ Finsupp.single D (1 : ℤ)).sum) ∈
          coneCocycleRelSubgroup (d + 1)
  have hind : ∀ m : ℕ, Motive m := fun m ↦ Nat.strongRecOn m fun m ih σ hσ hm hdel hpos ↦ by
    rcases eq_or_lt_of_le (hm ▸ Int.natAbs_pos.2 hσ.ne' : 1 ≤ m) with hm1 | hm_gt
    · exact ⟨σ, [], by have : σ.det.natAbs = 1 := hm.trans hm1.symm; omega, hdel, hpos,
        fun _ hD ↦ by simp at hD, by simp⟩
    · obtain ⟨u, hu, huP⟩ :=
        LatticeCone.exists_primitive_mem_fundamentalParallelepiped_of_one_lt_natAbs_det
          hσ.ne' (hm ▸ hm_gt)
      have hEσ : ∃ E : LatticeCone (d + 1) (d + 1), E.deleteRay j = σ.deleteRay j ∧
          E.IsNonsingular := by obtain ⟨E, hE1, hE2⟩ := hEj; exact ⟨E, hE1.trans hdel.symm, hE2⟩
      have huj : 0 < σ.dualCoordRat u j :=
        LatticeCone.dualCoordRat_pos_of_mem_fundamentalParallelepiped hσ.ne' j hEσ huP hu.1
      have hσ_vec (k : Fin (d + 1)) (hkj : k ≠ j) : σ.vec k = C.vec k :=
        LatticeCone.vec_eq_of_deleteRay_eq hdel hkj
      have hσ_nn (k r : Fin (d + 1)) : 0 ≤ C.dualCoordRat (σ.vec k) r := by
        by_cases hkj : k = j
        · exact hkj ▸ (hpos r).le
        · rw [hσ_vec k hkj, LatticeCone.dualCoordRat_vec hC]; split_ifs <;> norm_num
      have hu_pos (r : Fin (d + 1)) : 0 < C.dualCoordRat u r := by
        rw [LatticeCone.dualCoordRat_basis_change hσ.ne' u r]
        exact lt_of_lt_of_le (mul_pos huj (hpos r)) <| Finset.single_le_sum
          (f := fun k ↦ σ.dualCoordRat u k * C.dualCoordRat (σ.vec k) r)
          (fun k _ ↦ mul_nonneg (huP k).1 (hσ_nn k r)) (Finset.mem_univ j)
      let S : Finset (Fin (d + 1)) := Finset.univ.filter fun k ↦ 0 < σ.dualCoordRat u k
      let σj := σ.replaceRay j u hu
      obtain ⟨D₀, inner_tail, hD₀_det, hD₀_del, hD₀_pos, htail_ok, htail_ch⟩ :=
        ih _ (hm ▸ LatticeCone.natAbs_det_replaceRay_lt hσ.ne' hu (huP j).1 (huP j).2) σj
          (LatticeCone.det_replaceRay_pos hσ hu huj) rfl
          ((LatticeCone.deleteRay_replaceRay_self σ j u hu).trans hdel)
          (fun r ↦ by rw [LatticeCone.replaceRay_vec_self]; exact hu_pos r)
      have hother (k : {x // x ∈ S.erase j}) : ∃ cones_k : List (LatticeCone (d + 1) (d + 1)),
          (∀ D ∈ cones_k, D.det = 1 ∧ (∀ a r : Fin (d + 1), 0 ≤ C.dualCoordRat (D.vec a) r) ∧
            (∀ r : Fin (d + 1), HasTwoPosRays C D r)) ∧
          Finsupp.single (σ.replaceRay k.1 u hu) (1 : ℤ) -
            (cones_k.map fun D ↦ Finsupp.single D (1 : ℤ)).sum ∈
            coneCocycleRelSubgroup (d + 1) := by
        have hkj : k.1 ≠ j := (Finset.mem_erase.1 k.2).1
        have huk : 0 < σ.dualCoordRat u k.1 := (Finset.mem_filter.1 (Finset.mem_erase.1 k.2).2).2
        refine exists_inner_subdivision_of_hasTwoPosRays
          (LatticeCone.det_replaceRay_pos hσ hu huk) (fun a r ↦ ?_) (fun r ↦ ?_)
        · by_cases hak : a = k.1
          · subst hak; rw [LatticeCone.replaceRay_vec_self]; exact (hu_pos r).le
          · rw [LatticeCone.replaceRay_vec_of_ne _ hak]; exact hσ_nn a r
        · by_cases hrj : r = j
          · rw [hrj]
            exact ⟨j, k.1, hkj.symm,
              by rw [LatticeCone.replaceRay_vec_of_ne _ hkj.symm]; exact hpos j,
              by rw [LatticeCone.replaceRay_vec_self]; exact hu_pos j⟩
          · exact hasTwoPosRays_replaceRay hσ.ne' hσ_nn hu huP
              ⟨r, j, hrj, by rw [hσ_vec r hrj, LatticeCone.dualCoordRat_vec hC]; simp, hpos r⟩ huk
      choose f hf_ok hf_ch using hother
      refine ⟨D₀, inner_tail ++ (S.erase j).attach.toList.flatMap f, hD₀_det, hD₀_del, hD₀_pos,
        fun D hD ↦ ?_, ?_⟩
      · rcases List.mem_append.1 hD with hD | hD
        · exact htail_ok D hD
        · obtain ⟨k, _, hDk⟩ := List.mem_flatMap.1 hD; exact hf_ok k D hDk
      · have hstep := sub_sum_replaceRay_mem_coneCocycleRelSubgroup hσ.ne' hu fun k ↦ (huP k).1
        rw [(Finset.add_sum_erase S (fun k ↦ Finsupp.single (σ.replaceRay k u hu) (1 : ℤ))
          (Finset.mem_filter.2 ⟨Finset.mem_univ j, huj⟩)).symm] at hstep
        have hcomb := (coneCocycleRelSubgroup (d + 1)).add_mem hstep
          ((coneCocycleRelSubgroup (d + 1)).add_mem htail_ch
            (sub_flatMap_mem (S.erase j) (fun k ↦ σ.replaceRay k u hu) f hf_ch))
        rw [show ((inner_tail ++ (S.erase j).attach.toList.flatMap f).map
              fun D ↦ Finsupp.single D (1 : ℤ)).sum =
            (inner_tail.map fun D ↦ Finsupp.single D (1 : ℤ)).sum +
              (((S.erase j).attach.toList.flatMap f).map fun D ↦ Finsupp.single D (1 : ℤ)).sum by
          simp]
        rwa [show (Finsupp.single σ (1 : ℤ) - (Finsupp.single σj (1 : ℤ) +
              ∑ k ∈ S.erase j, Finsupp.single (σ.replaceRay k u hu) (1 : ℤ))) +
            ((Finsupp.single σj (1 : ℤ) - (Finsupp.single D₀ (1 : ℤ) +
              (inner_tail.map fun D ↦ Finsupp.single D (1 : ℤ)).sum)) +
            ((∑ k ∈ S.erase j, Finsupp.single (σ.replaceRay k u hu) (1 : ℤ)) -
              (((S.erase j).attach.toList.flatMap f).map
                fun D ↦ Finsupp.single D (1 : ℤ)).sum)) =
            Finsupp.single σ (1 : ℤ) - (Finsupp.single D₀ (1 : ℤ) +
              ((inner_tail.map fun D ↦ Finsupp.single D (1 : ℤ)).sum +
                (((S.erase j).attach.toList.flatMap f).map
                  fun D ↦ Finsupp.single D (1 : ℤ)).sum)) by abel] at hcomb
  exact hind σ.det.natAbs σ hσ rfl hσ_del hσ_pos

/-- Fulton unimodular inner/outer subdivision of a nondegenerate cone `C` with `1 < C.det` whose
every proper facet extends to a unimodular basis. Every outer cone `outer j` has `det = 1`, shares
`C.deleteRay j`, and has `j`-th ray strictly inside `|C|`; every inner cone `D ∈ inner` has
`det = 1`, lies in `|C|`, has at least two rays strictly off every boundary hyperplane of `C`, and
therefore shares no dual hyperplane with `C`. -/
theorem exists_unimodular_inner_outer_subdivision
    {d : ℕ} {C : LatticeCone (d + 1) (d + 1)} (hdet : 1 < C.det)
    (hfacets : ∀ j : Fin (d + 1),
      ∃ E : LatticeCone (d + 1) (d + 1), E.deleteRay j = C.deleteRay j ∧ E.IsNonsingular) :
    ∃ (outer : Fin (d + 1) → LatticeCone (d + 1) (d + 1))
      (inner : List (LatticeCone (d + 1) (d + 1))),
      (∀ j : Fin (d + 1), (outer j).det = 1 ∧ (outer j).deleteRay j = C.deleteRay j ∧
        (∀ r : Fin (d + 1), 0 < C.dualCoordRat ((outer j).vec j) r)) ∧
      (∀ D ∈ inner, D.det = 1 ∧
        (∀ k r : Fin (d + 1), 0 ≤ C.dualCoordRat (D.vec k) r) ∧
        (∀ r : Fin (d + 1), ∃ a b : Fin (d + 1), a ≠ b ∧
          0 < C.dualCoordRat (D.vec a) r ∧ 0 < C.dualCoordRat (D.vec b) r) ∧
        (∀ k r : Fin (d + 1), ¬ ∃ c : ℚ, D.dualBasisRat k = c • C.dualBasisRat r)) ∧
      Finsupp.single C (1 : ℤ) -
          ((∑ j : Fin (d + 1), Finsupp.single (outer j) (1 : ℤ)) +
            (inner.map fun D ↦ Finsupp.single D (1 : ℤ)).sum) ∈
        coneCocycleRelSubgroup (d + 1) := by
  have hC_pos : 0 < C.det := by omega
  have hC : C.IsNondegenerate := hC_pos.ne'
  obtain ⟨v₀, hv₀, hv₀P⟩ :=
    LatticeCone.exists_primitive_mem_fundamentalParallelepiped_of_one_lt_natAbs_det hC (by omega)
  have hv₀_pos (r : Fin (d + 1)) : 0 < C.dualCoordRat v₀ r :=
    LatticeCone.dualCoordRat_pos_of_mem_fundamentalParallelepiped hC r (hfacets r) hv₀P hv₀.1
  have hstep0 := sub_sum_replaceRay_mem_coneCocycleRelSubgroup hC hv₀ fun r ↦ (hv₀_pos r).le
  rw [Finset.filter_true_of_mem fun i _ ↦ hv₀_pos i] at hstep0
  choose outer inner_fn houter_det houter_del houter_pos hinner_ok hbranch_ch using
    fun j : Fin (d + 1) ↦ exists_boundary_branch_subdivision hC j (hfacets j)
      (LatticeCone.det_replaceRay_pos hC_pos hv₀ (hv₀_pos j))
      (LatticeCone.deleteRay_replaceRay_self C j v₀ hv₀)
      (fun r ↦ by rw [LatticeCone.replaceRay_vec_self]; exact hv₀_pos r)
  let inner : List (LatticeCone (d + 1) (d + 1)) := (List.finRange (d + 1)).flatMap inner_fn
  refine ⟨outer, inner, fun j ↦ ⟨houter_det j, houter_del j, houter_pos j⟩, fun D hD ↦ ?_, ?_⟩
  · obtain ⟨j, _, hDj⟩ := List.mem_flatMap.1 hD
    obtain ⟨hD_det, hD_nn, hD_two⟩ := hinner_ok j D hDj
    refine ⟨hD_det, hD_nn, hD_two, fun k r ⟨c, hc⟩ ↦ ?_⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hD_two r
    have hD_nd : D.IsNondegenerate := by rw [LatticeCone.isNondegenerate_iff, hD_det]; norm_num
    have hcontra {x : Fin (d + 1)} (hxk : x ≠ k) (hx : 0 < C.dualCoordRat (D.vec x) r) : False := by
      have h0 := LatticeCone.sum_dualBasisRat_mul_vec hD_nd k x
      rw [ite_eq_right hxk.symm] at h0
      have hmul : c * C.dualCoordRat (D.vec x) r = 0 := by
        rw [LatticeCone.dualCoordRat_def, Finset.mul_sum]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
        have hci := congrFun hc i
        simp only [Pi.smul_apply, smul_eq_mul] at hci; rw [hci, mul_assoc]
      rcases mul_eq_zero.1 hmul with rfl | hx0
      · have h1 := LatticeCone.sum_dualBasisRat_mul_vec hD_nd k k
        rw [Finset.sum_eq_zero fun i _ ↦ by
          have hci := congrFun hc i; simp only [zero_smul, Pi.zero_apply] at hci
          rw [hci, zero_mul]] at h1
        norm_num at h1
      · exact hx.ne' hx0
    rcases (by by_contra hcon; push Not at hcon; exact hab (hcon.1.trans hcon.2.symm) :
        a ≠ k ∨ b ≠ k) with hak | hbk
    · exact hcontra hak ha
    · exact hcontra hbk hb
  · have hflat : (inner.map fun D ↦ Finsupp.single D (1 : ℤ)).sum =
        ∑ j : Fin (d + 1), ((inner_fn j).map fun D ↦ Finsupp.single D (1 : ℤ)).sum := by
      rw [List.map_flatMap]
      exact list_sum_finRange_flatMap fun j ↦ (inner_fn j).map fun D ↦ Finsupp.single D (1 : ℤ)
    have hsum_branch :
        (∑ j : Fin (d + 1), Finsupp.single (C.replaceRay j v₀ hv₀) (1 : ℤ)) -
          ((∑ j : Fin (d + 1), Finsupp.single (outer j) (1 : ℤ)) +
            (inner.map fun D ↦ Finsupp.single D (1 : ℤ)).sum) ∈
          coneCocycleRelSubgroup (d + 1) := by
      rw [hflat, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact (coneCocycleRelSubgroup (d + 1)).sum_mem fun j _ ↦ hbranch_ch j
    simpa [sub_add_sub_cancel] using (coneCocycleRelSubgroup (d + 1)).add_mem hstep0 hsum_branch

end FultonSubdivision

/-! ### 5. Outer cone dual basis formulas and `dedekindCone` instantiation -/

section OuterDualBasis

/-- For any unimodular outer cone `D` (`D.det = 1`) sharing the `j`-th facet `C.deleteRay j` of a
nondegenerate cone `C`, the `j`-th dual basis vector of `D` equals `(det C) • C.dualBasisRat j`. -/
theorem dualBasisRat_self_of_det_eq_one_of_deleteRay_eq {d : ℕ}
    {C D : LatticeCone (d + 1) (d + 1)} (hC : C.IsNondegenerate) (hD : D.det = 1)
    {j : Fin (d + 1)} (hdel : D.deleteRay j = C.deleteRay j) :
    D.dualBasisRat j = (C.det : ℚ) • C.dualBasisRat j := by
  have hD_nd : D.IsNondegenerate := by rw [LatticeCone.isNondegenerate_iff, hD]; norm_num
  have hDvec : ∀ i ≠ j, D.vec i = C.vec i := fun i hij ↦ LatticeCone.vec_eq_of_deleteRay_eq hdel hij
  have hself : D.dualCoordRat (C.vec j) j = (C.det : ℚ) := by
    have hC_eq : C = D.replaceRay j (C.vec j) (C.primitive j) := by
      ext i r; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hDvec i hij]
    have hdetC : (C.det : ℚ) = D.dualCoordRat (C.vec j) j * (D.det : ℚ) := by
      conv_lhs => rw [hC_eq]; exact LatticeCone.det_replaceRay hD_nd j (C.vec j) (C.primitive j)
    rw [hD, Int.cast_one, mul_one] at hdetC; exact hdetC.symm
  refine LatticeCone.eq_of_sum_mul_vec_eq hC fun l ↦ ?_
  by_cases hlj : l = j
  · subst hlj
    refine hself.trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      LatticeCone.sum_dualBasisRat_mul_vec hC, ↓reduceIte, mul_one]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      LatticeCone.sum_dualBasisRat_mul_vec hC, ite_eq_right (Ne.symm hlj), mul_zero]
    rw [← hDvec l hlj, LatticeCone.sum_dualBasisRat_mul_vec hD_nd, ite_eq_right (Ne.symm hlj)]

/-- For `i ≠ j` and any nonsingular cone `D` sharing `C.deleteRay j`, `D.dualBasisRat i` decomposes
in the dual basis of `C` as `C.dualBasisRat i + (c : ℚ) • C.dualBasisRat j` for an integer `c`. -/
theorem dualBasisRat_ne_of_isNonsingular_of_deleteRay_eq {d : ℕ}
    {C D : LatticeCone (d + 1) (d + 1)} (hC : C.IsNondegenerate) (hD : D.IsNonsingular)
    {j i : Fin (d + 1)} (hij : i ≠ j) (hdel : D.deleteRay j = C.deleteRay j) :
    ∃ c : ℤ, D.dualBasisRat i = C.dualBasisRat i + (c : ℚ) • C.dualBasisRat j ∧
      D.dualCoordRat (C.vec j) i = (c : ℚ) := by
  have hD_nd := hD.isNondegenerate
  have htop : D.sublattice = ⊤ := ((LatticeCone.isNonsingular_tfae hD_nd).out 1 3).1 hD
  obtain ⟨c, hc⟩ := (LatticeCone.mem_sublattice_iff_forall_dualCoordRat_int hD_nd (C.vec j)).1
    (htop.symm ▸ trivial) i
  refine ⟨c, LatticeCone.eq_of_sum_mul_vec_eq hC fun l ↦ ?_, hc⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, LatticeCone.sum_dualBasisRat_mul_vec hC]
  by_cases hlj : l = j
  · subst hlj
    simpa [ite_eq_right hij, LatticeCone.dualCoordRat_def] using hc
  · rw [← LatticeCone.vec_eq_of_deleteRay_eq hdel hlj, LatticeCone.sum_dualBasisRat_mul_vec hD_nd,
      ite_eq_right (Ne.symm hlj)]
    simp

/-- Specialization of `exists_unimodular_inner_outer_subdivision` to `dedekindCone q p hq hp h0`
for `2 ≤ q`. -/
theorem exists_unimodular_inner_outer_subdivision_dedekindCone {d q : ℕ} (hq : 1 ≤ q)
    (p : Fin d → ℤ) (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (h0 : d = 0 → q = 1)
    (hq2 : 2 ≤ q) :
    let C := dedekindCone q p hq hp h0
    ∃ (outer : Fin (d + 1) → LatticeCone (d + 1) (d + 1))
      (inner : List (LatticeCone (d + 1) (d + 1))),
      (∀ j : Fin (d + 1), (outer j).det = 1 ∧ (outer j).deleteRay j = C.deleteRay j ∧
        (∀ r : Fin (d + 1), 0 < C.dualCoordRat ((outer j).vec j) r)) ∧
      (∀ D ∈ inner, D.det = 1 ∧
        (∀ k r : Fin (d + 1), 0 ≤ C.dualCoordRat (D.vec k) r) ∧
        (∀ r : Fin (d + 1), ∃ a b : Fin (d + 1), a ≠ b ∧
          0 < C.dualCoordRat (D.vec a) r ∧ 0 < C.dualCoordRat (D.vec b) r) ∧
        (∀ k r : Fin (d + 1), ¬ ∃ c : ℚ, D.dualBasisRat k = c • C.dualBasisRat r)) ∧
      Finsupp.single C (1 : ℤ) -
          ((∑ j : Fin (d + 1), Finsupp.single (outer j) (1 : ℤ)) +
            (inner.map fun D ↦ Finsupp.single D (1 : ℤ)).sum) ∈
        coneCocycleRelSubgroup (d + 1) := by
  refine exists_unimodular_inner_outer_subdivision ?_
    (exists_unimodular_extension_deleteRay_dedekindCone q p hq hp h0)
  rw [det_dedekindCone]; exact_mod_cast hq2

/-- For a unimodular outer cone `D` (`D.det = 1`) sharing the `j`-th facet of
`C = dedekindCone q p hq hp h0`, the `j`-th ray `b = D.vec j` satisfies `b_d = 1` when
`j = Fin.last d` and `q * b_{j'} - p_{j'} * b_d = 1` when `j = j'.castSucc`. -/
theorem dedekind_outer_vec_det_eq_one {d q : ℕ} (hq : 1 ≤ q) (p : Fin d → ℤ)
    (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (h0 : d = 0 → q = 1)
    {D : LatticeCone (d + 1) (d + 1)} (hD : D.det = 1) {j : Fin (d + 1)}
    (hdel : D.deleteRay j = (dedekindCone q p hq hp h0).deleteRay j) :
    Fin.lastCases (D.vec (Fin.last d) (Fin.last d) = 1)
      (fun j' ↦ (q : ℤ) * D.vec j'.castSucc j'.castSucc - p j' * D.vec j'.castSucc (Fin.last d) = 1)
      j := by
  let C := dedekindCone q p hq hp h0
  have hC := isNondegenerate_dedekindCone q p hq hp h0
  have hD_eq : D = C.replaceRay j (D.vec j) (D.primitive j) := by
    ext l r; by_cases hlj : l = j
    · subst hlj; simp
    · simp [hlj, LatticeCone.vec_eq_of_deleteRay_eq hdel hlj, C]
  have hdetQ : (1 : ℚ) = C.dualCoordRat (D.vec j) j * (q : ℚ) := by
    have h1 : (D.det : ℚ) = C.dualCoordRat (D.vec j) j * (C.det : ℚ) := by
      conv_lhs => rw [hD_eq]; exact LatticeCone.det_replaceRay hC j (D.vec j) (D.primitive j)
    rw [hD, det_dedekindCone] at h1; simpa using h1
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsumZ : (∑ r : Fin (d + 1), dedekindDualRay q p j r * D.vec j r) = 1 :=
    Int.cast_injective (α := ℚ) <| by
      have hdual : C.dualCoordRat (D.vec j) j * (q : ℚ) =
          ∑ r : Fin (d + 1), (dedekindDualRay q p j r : ℚ) * (D.vec j r : ℚ) := by
        rw [LatticeCone.dualCoordRat_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [dualBasisRat_dedekindCone q p hq hp h0 j r, div_mul_eq_mul_div, div_mul_cancel₀ _ hq0]
      simpa using (hdetQ.trans hdual).symm
  clear hD_eq hdetQ hdel; revert hsumZ
  refine Fin.lastCases (fun hsumZ ↦ by simpa [dedekindDualRay_last, Pi.single_apply] using hsumZ)
    (fun j' hsumZ ↦ ?_) j
  rw [Fin.sum_univ_castSucc] at hsumZ
  simp only [dedekindDualRay_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.single_apply] at hsumZ
  rw [Finset.sum_eq_single j' (fun l _ hlj' ↦ by simp [hlj'])
    (fun hj' ↦ absurd (Finset.mem_univ j') hj')] at hsumZ
  simpa [mul_comm, sub_eq_add_neg, neg_mul] using hsumZ

/-- Mod-`q` congruence for the off-diagonal coefficient `c` in
`D.dualBasisRat i = C.dualBasisRat i + (c : ℚ) • C.dualBasisRat j` (`i ≠ j`) when
`C = dedekindCone q p hq hp h0` and `D` is a nonsingular cone sharing `C.deleteRay j`: setting
`p_ext := Fin.lastCases (-1) p`, we have `q ∣ p_ext j * c + p_ext i`. -/
theorem dedekind_outer_dualCoordRat_dvd {d q : ℕ} (hq : 1 ≤ q) (p : Fin d → ℤ)
    (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (h0 : d = 0 → q = 1)
    {D : LatticeCone (d + 1) (d + 1)} (hD : D.IsNonsingular) {j i : Fin (d + 1)}
    (hij : i ≠ j) (hdel : D.deleteRay j = (dedekindCone q p hq hp h0).deleteRay j)
    {c : ℤ} (hc : D.dualCoordRat ((dedekindCone q p hq hp h0).vec j) i = (c : ℚ)) :
    (q : ℤ) ∣ Fin.lastCases (-1 : ℤ) p j * c + Fin.lastCases (-1 : ℤ) p i := by
  have hD_nd := hD.isNondegenerate
  have hint : ∀ i' r : Fin (d + 1), ∃ z : ℤ, D.dualBasisRat i' r = (z : ℚ) :=
    ((LatticeCone.isNonsingular_tfae hD_nd).out 1 6).1 hD
  choose u hu using hint i
  have hpair_ne (l : Fin (d + 1)) (hlj : l ≠ j) :
      (∑ r : Fin (d + 1), u r * dedekindRay q p l r) = if i = l then 1 else 0 :=
    Int.cast_injective (α := ℚ) <| by
      have h1 := LatticeCone.sum_dualBasisRat_mul_vec hD_nd i l
      simp_rw [hu, LatticeCone.vec_eq_of_deleteRay_eq hdel hlj] at h1
      simpa [dedekindCone_vec] using h1
  have hc_sum : (∑ r : Fin (d + 1), u r * dedekindRay q p j r) = c :=
    Int.cast_injective (α := ℚ) <| by
      rw [LatticeCone.dualCoordRat_def] at hc; simp_rw [hu, dedekindCone_vec] at hc; simpa using hc
  have hcast_eq : ∀ {l' : Fin d}, l'.castSucc ≠ j →
      u l'.castSucc = if i = l'.castSucc then 1 else 0 := fun {l'} hlj ↦ by
    simpa [dedekindRay_castSucc, Pi.single_apply] using hpair_ne l'.castSucc hlj
  clear hdel hc; revert hij hpair_ne hc_sum hcast_eq
  refine Fin.lastCases (fun hij _ hc_sum hcast_eq ↦ ?_)
    (fun j' hij hpair_ne hc_sum hcast_eq ↦ ?_) j
  · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hij
    rw [Fin.sum_univ_castSucc] at hc_sum
    have hlast' : (∑ l' : Fin d, u l'.castSucc * p l') + u (Fin.last d) * (q : ℤ) = c := by
      simpa [dedekindRay_last, Fin.snoc_castSucc, Fin.snoc_last] using hc_sum
    have hsum_i' : (∑ l' : Fin d, u l'.castSucc * p l') = p i' := by
      simp_rw [fun l' : Fin d ↦ show u l'.castSucc = if i' = l' then 1 else 0 by
        simpa [Fin.castSucc_inj] using hcast_eq (Fin.castSucc_ne_last l')]; simp
    rw [hsum_i'] at hlast'
    exact ⟨-u (Fin.last d), by simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; linarith⟩
  · have hcj : u j'.castSucc = c := by
      simpa [dedekindRay_castSucc, Pi.single_apply] using hc_sum
    have hlast := hpair_ne (Fin.last d) (Fin.castSucc_ne_last j').symm
    rw [Fin.sum_univ_castSucc] at hlast
    have hlast' : (∑ l' : Fin d, u l'.castSucc * p l') + u (Fin.last d) * (q : ℤ) =
        if i = Fin.last d then 1 else 0 := by
      simpa [dedekindRay_last, Fin.snoc_castSucc, Fin.snoc_last] using hlast
    rw [← Finset.add_sum_erase Finset.univ (fun l' : Fin d ↦ u l'.castSucc * p l')
      (Finset.mem_univ j'), hcj] at hlast'
    have h_erase :
        (∑ l' ∈ Finset.univ.erase j', u l'.castSucc * p l') =
          Fin.lastCases 0 (fun i' ↦ p i') i := by
      refine (Finset.sum_congr rfl fun l' hl' ↦ by
        rw [hcast_eq (by simpa [Fin.castSucc_inj] using (Finset.mem_erase.1 hl').1)]).trans ?_
      refine Fin.lastCases (by simp [(Fin.castSucc_ne_last _).symm]) (fun i' hi'_ne ↦ ?_) i hij
      have hi'_ne' : i' ≠ j' := fun h ↦ hi'_ne (congrArg Fin.castSucc h)
      simp only [Fin.lastCases_castSucc, Fin.castSucc_inj]
      rw [Finset.sum_eq_single i' (fun l' _ hli' ↦ by simp [Ne.symm hli'])
        (fun hi' ↦ absurd (Finset.mem_erase.2 ⟨hi'_ne', Finset.mem_univ i'⟩) hi')]; simp
    rw [h_erase] at hlast'; revert hlast'
    refine Fin.lastCases (fun _ hlast' ↦ ?_) (fun i' _ hlast' ↦ ?_) i hij
    · simp only [Fin.lastCases_last, ↓reduceIte] at hlast'
      exact ⟨-u (Fin.last d), by simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; linarith⟩
    · simp only [Fin.lastCases_castSucc, ite_eq_right (Fin.castSucc_ne_last i')] at hlast'
      exact ⟨-u (Fin.last d), by simp only [Fin.lastCases_castSucc]; linarith⟩

/-- Non-vacuity witness for `exists_unimodular_inner_outer_subdivision_dedekindCone` on `ℤ²`. -/
theorem exists_unimodular_inner_outer_subdivision_dedekindTwo :
    ∃ (outer : Fin 2 → LatticeCone 2 2) (inner : List (LatticeCone 2 2)),
      (∀ j : Fin 2, (outer j).det = 1 ∧
        (outer j).deleteRay j = (dedekindCone 2 (fun _ : Fin 1 ↦ 1) (by omega)
          (fun _ ↦ isCoprime_one_left) (fun h ↦ by cases h)).deleteRay j) ∧
      (∀ D ∈ inner, D.det = 1) := by
  obtain ⟨outer, inner, houter, hinner, -⟩ :=
    exists_unimodular_inner_outer_subdivision_dedekindCone (d := 1) (q := 2) (by omega)
      (fun _ ↦ 1) (fun _ ↦ isCoprime_one_left) (fun h ↦ by cases h) (by omega)
  exact ⟨outer, inner, fun j ↦ ⟨(houter j).1, (houter j).2.1⟩, fun D hD ↦ (hinner D hD).1⟩

end OuterDualBasis

end TauCeti.Toric
