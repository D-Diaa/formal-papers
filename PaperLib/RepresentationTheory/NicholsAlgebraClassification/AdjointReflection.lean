module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsQuotient

/-!
# Braided Adjoint Action, Quantum Serre Relations, and Lusztig–Heckenberger Reflection

In `FreeAlgebra R I` equipped with `NicholsAlgebra.rowTwist` and `NicholsAlgebra.colTwist` of
`q : Matrix I I R`, the left braided adjoint operator `NicholsAlgebra.braidedAdjoint q i` sends
`u ↦ x_i * u - σ_i(u) * x_i`. Iterating on `x_j` yields the braided root vectors
`NicholsAlgebra.rootVector q i j m`, which descend along `NicholsAlgebra.mk q` to
`NicholsAlgebra.nicholsRootVector q i j m` in `NicholsAlgebra q` and expand via Gaussian
$q$-binomial coefficients (`NicholsAlgebra.iterate_braidedAdjoint_eq_sum_of_rowTwist`,
`NicholsAlgebra.rootVector_eq_sum`).

Differentiating `rootVector q i j m` under `NicholsAlgebra.skewDeriv` gives the
Rosso–Andruskiewitsch–Schneider formulas: for `k ≠ i` and `m ≥ 1`, `∂_k` annihilates
`rootVector q i j m`, while for `i ≠ j`, `∂_i` maps `rootVector q i j (m + 1)` to
`NicholsAlgebra.serreFactor q i j m • rootVector q i j m` where
`serreFactor q i j m = [m + 1]_{q_{i,i}} (1 - q_{i,i}^m q_{i,j} q_{j,i})`. Over any commutative
ring `R`, `nicholsRootVector q i j (m + 1) = 0` iff the cumulative product
`NicholsAlgebra.serreProd q i j m` vanishes. Over an integral domain, when `q` is `i`-admissible
at `j ≠ i` (`NicholsAlgebra.IsAdmissibleAt`), `NicholsAlgebra.rootStringLen q i j + 1`
(`= 1 - NicholsAlgebra.braidedCartanInt q i j`) is the minimal vanishing quantum Serre degree.

Over any commutative group `G`, for `i : I` and `c : I → ℤ` with `c i = 2`, Heckenberger's
reflection `NicholsAlgebra.reflectBraiding i c` is involutive, preserves twist equivalence
(`NicholsAlgebra.isTwistEquiv_reflectBraiding_iff`) with cocycle equivariance
(`NicholsAlgebra.reflectBraiding_twistBy`), and over `Kˣ` for an integral domain `K`
unconditionally preserves `i`-admissibility, root-string lengths, and row `i` of the braided Cartan
matrix (`NicholsAlgebra.braidedCartanInt_reflectBraiding`).

## Main declarations

- `NicholsAlgebra.braidedAdjoint`, `NicholsAlgebra.rootVector`,
  `NicholsAlgebra.nicholsBraidedAdjoint`, `NicholsAlgebra.nicholsRootVector`,
  `NicholsAlgebra.rowTwist_rootVector`, `NicholsAlgebra.colTwist_rootVector`,
  `NicholsAlgebra.iterate_braidedAdjoint_eq_sum_of_rowTwist`, `NicholsAlgebra.rootVector_eq_sum`:
  left braided adjoint operators, iterated braided root vectors, homogeneity, braiding eigenvalues,
  and Gaussian $q$-binomial expansion.
- `NicholsAlgebra.serreFactor`, `NicholsAlgebra.serreProd`,
  `NicholsAlgebra.skewDeriv_rootVector_of_ne`, `NicholsAlgebra.skewDeriv_rootVector_self_succ`,
  `NicholsAlgebra.iteratedSkewDeriv_cons_replicate_rootVector_succ`,
  `NicholsAlgebra.algebraMapInv_iteratedSkewDeriv_rootVector_succ_of_ne`,
  `NicholsAlgebra.rootVector_succ_mem_nicholsRadical_iff`,
  `NicholsAlgebra.nicholsRootVector_succ_eq_zero_iff`: Rosso–Andruskiewitsch–Schneider
  skew-derivation formulas and characteristic-free quantum Serre criterion.
- `NicholsAlgebra.IsAdmissibleAt`, `NicholsAlgebra.rootStringLen`,
  `NicholsAlgebra.braidedCartanInt`, `NicholsAlgebra.braidedCartanMatrix`,
  `NicholsAlgebra.nicholsRootVector_rootStringLen_succ_eq_zero`,
  `NicholsAlgebra.nicholsRootVector_ne_zero_of_le_rootStringLen`,
  `NicholsAlgebra.isLeast_nicholsRootVector_eq_zero`: admissibility, root-string lengths, braided
  Cartan integers, and minimal quantum Serre degree over integral domains.
- `NicholsAlgebra.reflectBraiding`, `NicholsAlgebra.reflectBraiding_reflectBraiding`,
  `NicholsAlgebra.reflectTwist`, `NicholsAlgebra.reflectBraiding_twistBy`,
  `NicholsAlgebra.IsTwistEquiv.reflectBraiding`, `NicholsAlgebra.isTwistEquiv_reflectBraiding_iff`,
  `NicholsAlgebra.isAdmissibleAt_reflectBraiding`, `NicholsAlgebra.rootStringLen_reflectBraiding`,
  `NicholsAlgebra.braidedCartanInt_reflectBraiding`: Heckenberger's reflected diagonal braiding,
  involutivity, twist functoriality, and unconditional row preservation of braided Cartan integers.
-/

@[expose] public section

open scoped Matrix

namespace NicholsAlgebra

/-! ### 1. Left braided adjoint operators, iterated root vectors, and $q$-binomial expansion -/

section BraidedAdjoint

variable {I R : Type*} [CommRing R]

/-- Left braided adjoint operator $\mathrm{ad}_c(x_i)$ on `FreeAlgebra R I` sending
`u ↦ x_i * u - σ_i(u) * x_i`. -/
def braidedAdjoint (q : Matrix I I R) (i : I) : FreeAlgebra R I →ₗ[R] FreeAlgebra R I :=
  LinearMap.mulLeft R (FreeAlgebra.ι R i) -
    (LinearMap.mulRight R (FreeAlgebra.ι R i)).comp (rowTwist q i).toLinearMap

theorem braidedAdjoint_def (q : Matrix I I R) (i : I) : braidedAdjoint q i =
    LinearMap.mulLeft R (FreeAlgebra.ι R i) -
      (LinearMap.mulRight R (FreeAlgebra.ι R i)).comp (rowTwist q i).toLinearMap := rfl

@[simp, grind =] theorem braidedAdjoint_apply (q : Matrix I I R) (i : I) (u : FreeAlgebra R I) :
    braidedAdjoint q i u = FreeAlgebra.ι R i * u - rowTwist q i u * FreeAlgebra.ι R i := rfl

/-- `braidedAdjoint q i` vanishes on `1 : FreeAlgebra R I`. -/
@[grind =] theorem braidedAdjoint_one (q : Matrix I I R) (i : I) :
    braidedAdjoint q i 1 = 0 := by simp

/-- `braidedAdjoint q i` vanishes on scalars `algebraMap R (FreeAlgebra R I) r`. -/
@[grind =] theorem braidedAdjoint_algebraMap (q : Matrix I I R) (i : I) (r : R) :
    braidedAdjoint q i (algebraMap R (FreeAlgebra R I) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, braidedAdjoint_one, smul_zero]

/-- Evaluation of `braidedAdjoint q i` on a generator `FreeAlgebra.ι R j`. -/
theorem braidedAdjoint_ι (q : Matrix I I R) (i j : I) : braidedAdjoint q i (FreeAlgebra.ι R j) =
    FreeAlgebra.ι R i * FreeAlgebra.ι R j - q i j • (FreeAlgebra.ι R j * FreeAlgebra.ι R i) := by
  rw [braidedAdjoint_apply, rowTwist_ι, Algebra.smul_mul_assoc]

/-- Self-commutator identity $\mathrm{ad}_c(x_i)(x_i) = (1 - q_{i,i}) x_i^2$. -/
theorem braidedAdjoint_ι_self (q : Matrix I I R) (i : I) :
    braidedAdjoint q i (FreeAlgebra.ι R i) = (1 - q i i) • (FreeAlgebra.ι R i ^ 2) := by
  rw [braidedAdjoint_ι, sub_smul, one_smul, sq]

/-- Every element in the image of `braidedAdjoint q i` lies in `ker(algebraMapInv)`. -/
@[grind =] theorem algebraMapInv_braidedAdjoint (q : Matrix I I R) (i : I) (u : FreeAlgebra R I) :
    FreeAlgebra.algebraMapInv (braidedAdjoint q i u) = 0 := by
  have hi : FreeAlgebra.algebraMapInv (FreeAlgebra.ι R i) = 0 := by simp [FreeAlgebra.algebraMapInv]
  rw [braidedAdjoint_apply, map_sub, map_mul, map_mul, hi, zero_mul, mul_zero, sub_zero]

/-- Equivariance $\sigma_k(\mathrm{ad}_c(x_i)(u)) = q_{k,i} \, \mathrm{ad}_c(x_i)(\sigma_k(u))$. -/
theorem rowTwist_braidedAdjoint (q : Matrix I I R) (k i : I) (u : FreeAlgebra R I) :
    rowTwist q k (braidedAdjoint q i u) = q k i • braidedAdjoint q i (rowTwist q k u) := by
  rw [braidedAdjoint_apply, braidedAdjoint_apply, map_sub, map_mul, map_mul, rowTwist_ι,
    rowTwist_comm, smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- Equivariance $\tau_k(\mathrm{ad}_c(x_i)(u)) = q_{i,k} \, \mathrm{ad}_c(x_i)(\tau_k(u))$. -/
theorem colTwist_braidedAdjoint (q : Matrix I I R) (k i : I) (u : FreeAlgebra R I) :
    colTwist q k (braidedAdjoint q i u) = q i k • braidedAdjoint q i (colTwist q k u) := by
  rw [braidedAdjoint_apply, braidedAdjoint_apply, map_sub, map_mul, map_mul, colTwist_ι,
    rowTwist_colTwist_comm, smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- Iterated equivariance of `(braidedAdjoint q i)^[m]` under `rowTwist q k`. -/
theorem rowTwist_iterate_braidedAdjoint (q : Matrix I I R) (k i : I) (m : ℕ)
    (u : FreeAlgebra R I) : rowTwist q k ((braidedAdjoint q i)^[m] u) =
      (q k i ^ m) • (braidedAdjoint q i)^[m] (rowTwist q k u) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rowTwist_braidedAdjoint, ih,
      LinearMap.map_smul, smul_smul, pow_succ']

/-- Iterated equivariance of `(braidedAdjoint q i)^[m]` under `colTwist q k`. -/
theorem colTwist_iterate_braidedAdjoint (q : Matrix I I R) (k i : I) (m : ℕ)
    (u : FreeAlgebra R I) : colTwist q k ((braidedAdjoint q i)^[m] u) =
      (q i k ^ m) • (braidedAdjoint q i)^[m] (colTwist q k u) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', colTwist_braidedAdjoint, ih,
      LinearMap.map_smul, smul_smul, pow_succ']

/-- Eigenvalue scaling $\sigma_i(\mathrm{ad}_c(x_i)^m(u)) = q_{i,i}^m \lambda \,
\mathrm{ad}_c(x_i)^m(u)$ whenever `rowTwist q i u = lam • u`. -/
theorem rowTwist_iterate_braidedAdjoint_of_eq_smul {q : Matrix I I R} {i : I}
    {u : FreeAlgebra R I} {lam : R} (hu : rowTwist q i u = lam • u) (m : ℕ) :
    rowTwist q i ((braidedAdjoint q i)^[m] u) =
      (q i i ^ m * lam) • (braidedAdjoint q i)^[m] u := by
  rw [rowTwist_iterate_braidedAdjoint, hu, ← pow_apply_eq_iterate, map_smul, pow_apply_eq_iterate,
    smul_smul]

/-- Iterated braided root vector $y_{i,j}^{(m)} = \mathrm{ad}_c(x_i)^m(x_j)$ in
`FreeAlgebra R I`. -/
def rootVector (q : Matrix I I R) (i j : I) (m : ℕ) : FreeAlgebra R I :=
  (braidedAdjoint q i)^[m] (FreeAlgebra.ι R j)

theorem rootVector_def (q : Matrix I I R) (i j : I) (m : ℕ) :
    rootVector q i j m = (braidedAdjoint q i)^[m] (FreeAlgebra.ι R j) := rfl

@[simp, grind =] theorem rootVector_zero (q : Matrix I I R) (i j : I) :
    rootVector q i j 0 = FreeAlgebra.ι R j := rfl

/-- Step recurrence $y_{i,j}^{(m + 1)} = \mathrm{ad}_c(x_i)(y_{i,j}^{(m)})$ for `rootVector`. -/
@[grind =] theorem rootVector_succ (q : Matrix I I R) (i j : I) (m : ℕ) :
    rootVector q i j (m + 1) = braidedAdjoint q i (rootVector q i j m) :=
  Function.iterate_succ_apply' (braidedAdjoint q i) m (FreeAlgebra.ι R j)

/-- First braided commutator $y_{i,j}^{(1)} = x_i x_j - q_{i,j} x_j x_i$ in `FreeAlgebra R I`. -/
theorem rootVector_one (q : Matrix I I R) (i j : I) : rootVector q i j 1 =
    FreeAlgebra.ι R i * FreeAlgebra.ι R j - q i j • (FreeAlgebra.ι R j * FreeAlgebra.ι R i) := by
  rw [rootVector_succ, rootVector_zero, braidedAdjoint_ι]

/-- Every iterated braided root vector lies in `ker(algebraMapInv)`. -/
@[grind =] theorem algebraMapInv_rootVector (q : Matrix I I R) (i j : I) (m : ℕ) :
    FreeAlgebra.algebraMapInv (rootVector q i j m) = 0 := by
  cases m with
  | zero => simp [FreeAlgebra.algebraMapInv]
  | succ m => rw [rootVector_succ, algebraMapInv_braidedAdjoint]

@[simp, grind =] theorem rowTwist_rootVector_apply (q : Matrix I I R) (k i j : I) (m : ℕ) :
    rowTwist q k (rootVector q i j m) = (q k i ^ m * q k j) • rootVector q i j m := by
  rw [rootVector_def, rowTwist_iterate_braidedAdjoint, rowTwist_ι, ← pow_apply_eq_iterate,
    map_smul, pow_apply_eq_iterate, smul_smul]

/-- Diagonal-direction row braiding eigenvalue $\sigma_i(y_{i,j}^{(m)}) = q_{i,i}^m q_{i,j}
y_{i,j}^{(m)}$. -/
theorem rowTwist_rootVector (q : Matrix I I R) (i j : I) (m : ℕ) :
    rowTwist q i (rootVector q i j m) = (q i i ^ m * q i j) • rootVector q i j m :=
  rowTwist_rootVector_apply q i i j m

/-- Column braiding eigenvalue $\tau_k(y_{i,j}^{(m)}) = q_{i,k}^m q_{j,k} y_{i,j}^{(m)}$. -/
@[simp, grind =] theorem colTwist_rootVector (q : Matrix I I R) (k i j : I) (m : ℕ) :
    colTwist q k (rootVector q i j m) = (q i k ^ m * q j k) • rootVector q i j m := by
  rw [rootVector_def, colTwist_iterate_braidedAdjoint, colTwist_ι, ← pow_apply_eq_iterate,
    map_smul, pow_apply_eq_iterate, smul_smul]

/-- `braidedAdjoint q i` maps `homogeneousSubmodule R I n` into
`homogeneousSubmodule R I (n + 1)`. -/
theorem braidedAdjoint_mem_homogeneousSubmodule (q : Matrix I I R) (i : I) {n : ℕ}
    {u : FreeAlgebra R I} (hu : u ∈ FreeAlgebra.homogeneousSubmodule R I n) :
    braidedAdjoint q i u ∈ FreeAlgebra.homogeneousSubmodule R I (n + 1) := by
  rw [braidedAdjoint_apply]
  refine sub_mem ?_ ?_
  · rw [Nat.add_comm n 1, ← FreeAlgebra.homogeneousSubmodule_mul]
    exact Submodule.mul_mem_mul (FreeAlgebra.ι_mem_homogeneousSubmodule_one R I i) hu
  · rw [← FreeAlgebra.homogeneousSubmodule_mul]
    exact Submodule.mul_mem_mul (rowTwist_mem_homogeneousSubmodule q i hu)
      (FreeAlgebra.ι_mem_homogeneousSubmodule_one R I i)

/-- The `m`-th braided root vector `rootVector q i j m` is homogeneous of degree `m + 1`. -/
theorem rootVector_mem_homogeneousSubmodule (q : Matrix I I R) (i j : I) (m : ℕ) :
    rootVector q i j m ∈ FreeAlgebra.homogeneousSubmodule R I (m + 1) := by
  induction m with
  | zero => exact FreeAlgebra.ι_mem_homogeneousSubmodule_one R I j
  | succ m ih => rw [rootVector_succ]; exact braidedAdjoint_mem_homogeneousSubmodule q i ih

/-- `nicholsRadical q` is invariant under `braidedAdjoint q i`. -/
theorem braidedAdjoint_mem_nicholsRadical {q : Matrix I I R} (i : I) {u : FreeAlgebra R I}
    (hu : u ∈ nicholsRadical q) : braidedAdjoint q i u ∈ nicholsRadical q := by
  rw [braidedAdjoint_apply]
  exact (nicholsRadical q).sub_mem (mul_mem_nicholsRadical_left _ hu)
    (mul_mem_nicholsRadical_right (rowTwist_mem_nicholsRadical i hu) _)

/-- Left braided adjoint operator $\mathrm{ad}_c(\bar{x}_i)$ descended to `NicholsAlgebra q`,
sending `x ↦ ι q i * x - nicholsRowTwist q i x * ι q i`. -/
noncomputable def nicholsBraidedAdjoint (q : Matrix I I R) (i : I) :
    NicholsAlgebra q →ₗ[R] NicholsAlgebra q where
  toFun x := ι q i * x - nicholsRowTwist q i x * ι q i
  map_add' x y := by rw [mul_add, map_add, add_mul]; abel
  map_smul' r x := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, map_smul, Algebra.smul_mul_assoc, smul_sub]

@[simp, grind =]
theorem nicholsBraidedAdjoint_apply (q : Matrix I I R) (i : I) (x : NicholsAlgebra q) :
    nicholsBraidedAdjoint q i x = ι q i * x - nicholsRowTwist q i x * ι q i := rfl

/-- `NicholsAlgebra.mk q` intertwines `braidedAdjoint q i` and `nicholsBraidedAdjoint q i`. -/
@[grind =] theorem mk_braidedAdjoint (q : Matrix I I R) (i : I) (u : FreeAlgebra R I) :
    mk q (braidedAdjoint q i u) = nicholsBraidedAdjoint q i (mk q u) := by
  rw [braidedAdjoint_apply, map_sub, map_mul, map_mul, mk_ι, ← nicholsRowTwist_mk,
    nicholsBraidedAdjoint_apply]

/-- `NicholsAlgebra.mk q` intertwines `(braidedAdjoint q i)^[m]` and
`(nicholsBraidedAdjoint q i)^[m]`. -/
theorem mk_iterate_braidedAdjoint (q : Matrix I I R) (i : I) (m : ℕ) (u : FreeAlgebra R I) :
    mk q ((braidedAdjoint q i)^[m] u) = (nicholsBraidedAdjoint q i)^[m] (mk q u) :=
  Function.Semiconj.iterate_right (mk_braidedAdjoint q i) m u

/-- Iterated braided root vector $\bar{y}_{i,j}^{(m)} = \mathrm{ad}_c(\bar{x}_i)^m(\bar{x}_j)$ in
`NicholsAlgebra q`. -/
noncomputable def nicholsRootVector (q : Matrix I I R) (i j : I) (m : ℕ) : NicholsAlgebra q :=
  (nicholsBraidedAdjoint q i)^[m] (ι q j)

theorem nicholsRootVector_def (q : Matrix I I R) (i j : I) (m : ℕ) :
    nicholsRootVector q i j m = (nicholsBraidedAdjoint q i)^[m] (ι q j) := rfl

@[simp, grind =] theorem nicholsRootVector_zero (q : Matrix I I R) (i j : I) :
    nicholsRootVector q i j 0 = ι q j := rfl

/-- Step recurrence $\bar{y}_{i,j}^{(m + 1)} = \mathrm{ad}_c(\bar{x}_i)(\bar{y}_{i,j}^{(m)})$ for
`nicholsRootVector`. -/
@[grind =] theorem nicholsRootVector_succ (q : Matrix I I R) (i j : I) (m : ℕ) :
    nicholsRootVector q i j (m + 1) = nicholsBraidedAdjoint q i (nicholsRootVector q i j m) :=
  Function.iterate_succ_apply' (nicholsBraidedAdjoint q i) m (ι q j)

/-- First braided commutator $\bar{y}_{i,j}^{(1)} = \bar{x}_i \bar{x}_j - q_{i,j} \bar{x}_j
\bar{x}_i$ in `NicholsAlgebra q`. -/
theorem nicholsRootVector_one (q : Matrix I I R) (i j : I) :
    nicholsRootVector q i j 1 = ι q i * ι q j - q i j • (ι q j * ι q i) := by
  rw [nicholsRootVector_succ, nicholsRootVector_zero, nicholsBraidedAdjoint_apply,
    nicholsRowTwist_ι, Algebra.smul_mul_assoc]

@[simp, grind =] theorem mk_rootVector (q : Matrix I I R) (i j : I) (m : ℕ) :
    mk q (rootVector q i j m) = nicholsRootVector q i j m := by
  rw [rootVector_def, mk_iterate_braidedAdjoint, mk_ι, nicholsRootVector_def]

@[simp, grind =]
theorem nicholsRowTwist_nicholsRootVector (q : Matrix I I R) (k i j : I) (m : ℕ) :
    nicholsRowTwist q k (nicholsRootVector q i j m) =
      (q k i ^ m * q k j) • nicholsRootVector q i j m := by
  rw [← mk_rootVector, nicholsRowTwist_mk, rowTwist_rootVector_apply, map_smul, mk_rootVector]

@[simp, grind =]
theorem nicholsColTwist_nicholsRootVector (q : Matrix I I R) (k i j : I) (m : ℕ) :
    nicholsColTwist q k (nicholsRootVector q i j m) =
      (q i k ^ m * q j k) • nicholsRootVector q i j m := by
  rw [← mk_rootVector, nicholsColTwist_mk, colTwist_rootVector, map_smul, mk_rootVector]

/-- Gaussian $q$-binomial expansion of `(braidedAdjoint q i)^[m] u` for any `u : FreeAlgebra R I`
satisfying `rowTwist q i u = lam • u`:
$\mathrm{ad}_c(x_i)^m(u) = \sum_{s = 0}^m (-1)^s \binom{m}{s}_{q_{i,i}} q_{i,i}^{\binom{s}{2}}
\lambda^s \, x_i^{m - s} u x_i^s$. -/
theorem iterate_braidedAdjoint_eq_sum_of_rowTwist {q : Matrix I I R} {i : I}
    {u : FreeAlgebra R I} {lam : R} (hu : rowTwist q i u = lam • u) (m : ℕ) :
    (braidedAdjoint q i)^[m] u = ∑ s ∈ Finset.range (m + 1),
        ((-1 : R) ^ s * QAnalogue.qBinom (q i i) m s * q i i ^ s.choose 2 * lam ^ s) •
          (FreeAlgebra.ι R i ^ (m - s) * u * FreeAlgebra.ι R i ^ s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', braidedAdjoint_apply,
      rowTwist_iterate_braidedAdjoint_of_eq_smul hu m, Algebra.smul_mul_assoc, ih]
    have hleft : FreeAlgebra.ι R i * ∑ s ∈ Finset.range (m + 1),
          ((-1 : R) ^ s * QAnalogue.qBinom (q i i) m s * q i i ^ s.choose 2 * lam ^ s) •
            (FreeAlgebra.ι R i ^ (m - s) * u * FreeAlgebra.ι R i ^ s) =
        ∑ t ∈ Finset.range (m + 2),
          ((-1 : R) ^ t * QAnalogue.qBinom (q i i) m t * q i i ^ t.choose 2 * lam ^ t) •
            (FreeAlgebra.ι R i ^ (m + 1 - t) * u * FreeAlgebra.ι R i ^ t) := by
      rw [Finset.mul_sum, Finset.sum_range_succ _ (m + 1),
        QAnalogue.qBinom_eq_zero_of_lt (q i i) (Nat.lt_succ_self m)]
      simp only [mul_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Algebra.mul_smul_comm, show m + 1 - s = m - s + 1 by
        simp only [Finset.mem_range] at hs; omega, pow_succ', ← mul_assoc, ← mul_assoc]
    let g : ℕ → FreeAlgebra R I := fun t ↦ match t with
      | 0 => 0
      | s + 1 => ((-1 : R) ^ (s + 1) * (q i i ^ (m - s) * QAnalogue.qBinom (q i i) m s) *
          q i i ^ (s + 1).choose 2 * lam ^ (s + 1)) •
          (FreeAlgebra.ι R i ^ (m + 1 - (s + 1)) * u * FreeAlgebra.ι R i ^ (s + 1))
    have hright : -((q i i ^ m * lam) • ((∑ s ∈ Finset.range (m + 1),
          ((-1 : R) ^ s * QAnalogue.qBinom (q i i) m s * q i i ^ s.choose 2 * lam ^ s) •
            (FreeAlgebra.ι R i ^ (m - s) * u * FreeAlgebra.ι R i ^ s)) * FreeAlgebra.ι R i)) =
        ∑ t ∈ Finset.range (m + 2), g t := by
      rw [Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib,
        Finset.sum_range_succ' g (m + 1)]; simp only [g, add_zero]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hexp : m + s.choose 2 = (m - s) + (s + 1).choose 2 := by
        simp only [Finset.mem_range] at hs
        have hch : (s + 1).choose 2 = s + s.choose 2 := by
          simpa [Nat.choose_one_right] using Nat.choose_succ_succ s 1
        omega
      rw [Algebra.smul_mul_assoc, smul_smul, ← neg_smul]; congr 1
      · have hpow :
            q i i ^ m * q i i ^ s.choose 2 = q i i ^ (m - s) * q i i ^ (s + 1).choose 2 := by
          rw [← pow_add, ← pow_add, hexp]
        rw [show -((q i i ^ m * lam) * ((-1 : R) ^ s * QAnalogue.qBinom (q i i) m s *
            q i i ^ s.choose 2 * lam ^ s)) = -((-1 : R) ^ s) * QAnalogue.qBinom (q i i) m s *
              (q i i ^ m * q i i ^ s.choose 2) * (lam * lam ^ s) by ring,
          hpow, pow_succ (-1 : R) s, pow_succ' lam s]; ring
      · rw [Nat.succ_sub_succ_eq_sub, mul_assoc, ← pow_succ]
    rw [sub_eq_add_neg, hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    cases t with
    | zero => simp [g]
    | succ s => simp only [g, ← add_smul]; congr 1; rw [QAnalogue.qBinom_succ_succ']; ring

/-- Gaussian $q$-binomial expansion of `rootVector q i j m` in `FreeAlgebra R I`. -/
theorem rootVector_eq_sum (q : Matrix I I R) (i j : I) (m : ℕ) :
    rootVector q i j m = ∑ s ∈ Finset.range (m + 1),
        ((-1 : R) ^ s * QAnalogue.qBinom (q i i) m s * q i i ^ s.choose 2 * q i j ^ s) •
          (FreeAlgebra.ι R i ^ (m - s) * FreeAlgebra.ι R j * FreeAlgebra.ι R i ^ s) :=
  iterate_braidedAdjoint_eq_sum_of_rowTwist (rowTwist_ι q i j) m

/-- Gaussian $q$-binomial expansion of `nicholsRootVector q i j m` in `NicholsAlgebra q`. -/
theorem nicholsRootVector_eq_sum (q : Matrix I I R) (i j : I) (m : ℕ) :
    nicholsRootVector q i j m = ∑ s ∈ Finset.range (m + 1),
        ((-1 : R) ^ s * QAnalogue.qBinom (q i i) m s * q i i ^ s.choose 2 * q i j ^ s) •
          (ι q i ^ (m - s) * ι q j * ι q i ^ s) := by
  rw [← mk_rootVector, rootVector_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, map_mul, map_mul, map_pow, map_pow, mk_ι, mk_ι]

end BraidedAdjoint

/-! ### 2. Skew-derivation formula, quantum Serre criterion, and braided Cartan integers -/

section QuantumSerre

variable {I R : Type*} [CommRing R]

/-- Serre annihilation factor $\gamma_{i,j}^{(m)}(q) = [m + 1]_{q_{i,i}}
(1 - q_{i,i}^m q_{i,j} q_{j,i})$ in `R`. -/
def serreFactor (q : Matrix I I R) (i j : I) (m : ℕ) : R :=
  QAnalogue.qInt (q i i) (m + 1) * (1 - q i i ^ m * mutualBraiding q i j)

theorem serreFactor_def (q : Matrix I I R) (i j : I) (m : ℕ) : serreFactor q i j m =
    QAnalogue.qInt (q i i) (m + 1) * (1 - q i i ^ m * mutualBraiding q i j) := rfl

@[simp, grind =] theorem serreFactor_zero (q : Matrix I I R) (i j : I) :
    serreFactor q i j 0 = 1 - mutualBraiding q i j := by
  rw [serreFactor_def, QAnalogue.qInt_one_right, pow_zero, one_mul, one_mul]

/-- Twist-equivalent diagonal braiding matrices have identical Serre annihilation factors. -/
theorem IsTwistEquiv.serreFactor_eq {q q' : Matrix I I R} (h : IsTwistEquiv q q')
    (i j : I) (m : ℕ) : serreFactor q i j m = serreFactor q' i j m := by
  rw [serreFactor_def, serreFactor_def, h.1 i, h.2 i j]

/-- Cumulative Serre product $\Gamma_{i,j}^{(m)}(q) = \prod_{s = 0}^m \gamma_{i,j}^{(s)}(q)$. -/
def serreProd (q : Matrix I I R) (i j : I) (m : ℕ) : R :=
  ∏ s ∈ Finset.range (m + 1), serreFactor q i j s

theorem serreProd_def (q : Matrix I I R) (i j : I) (m : ℕ) :
    serreProd q i j m = ∏ s ∈ Finset.range (m + 1), serreFactor q i j s := rfl

@[simp, grind =] theorem serreProd_zero (q : Matrix I I R) (i j : I) :
    serreProd q i j 0 = 1 - mutualBraiding q i j := by
  rw [serreProd_def, Finset.range_one, Finset.prod_singleton, serreFactor_zero]

/-- Multiplicative step recurrence for `serreProd`. -/
theorem serreProd_succ (q : Matrix I I R) (i j : I) (m : ℕ) :
    serreProd q i j (m + 1) = serreProd q i j m * serreFactor q i j (m + 1) := by
  rw [serreProd_def, serreProd_def, Finset.prod_range_succ]

/-- Twist-equivalent diagonal braiding matrices have identical cumulative Serre products. -/
theorem IsTwistEquiv.serreProd_eq {q q' : Matrix I I R} (h : IsTwistEquiv q q')
    (i j : I) (m : ℕ) : serreProd q i j m = serreProd q' i j m := by
  rw [serreProd_def, serreProd_def]; exact Finset.prod_congr rfl fun s _ ↦ h.serreFactor_eq i j s

/-- Rosso–Andruskiewitsch–Schneider off-direction skew-derivation vanishing: for `k ≠ i` and
`1 ≤ m`, `∂_k(ad_c(x_i)^m(x_j)) = 0`. -/
theorem skewDeriv_rootVector_of_ne (q : Matrix I I R) {k i j : I} (hk : k ≠ i)
    {m : ℕ} (hm : 1 ≤ m) : skewDeriv q k (rootVector q i j m) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  clear hm
  induction m with
  | zero =>
    rw [rootVector_one, map_sub, map_smul, skewDeriv_mul, skewDeriv_mul,
      skewDeriv_ι_of_ne q hk.symm, colTwist_ι q k i, colTwist_ι q k j]
    classical
    by_cases hjk : j = k
    · subst j; simp
    · simp [skewDeriv_ι_of_ne q hjk]
  | succ m ih =>
    rw [rootVector_succ, braidedAdjoint_apply, rowTwist_rootVector q i j (m + 1),
      Algebra.smul_mul_assoc, map_sub, map_smul, skewDeriv_mul, skewDeriv_mul,
      skewDeriv_ι_of_ne q hk.symm, ih]; simp

/-- Rosso–Andruskiewitsch–Schneider diagonal-direction skew-derivation formula: for `i ≠ j` and
`m : ℕ`, $\partial_i(\mathrm{ad}_c(x_i)^{m + 1}(x_j)) = \gamma_{i,j}^{(m)}(q) \,
\mathrm{ad}_c(x_i)^m(x_j)$. -/
theorem skewDeriv_rootVector_self_succ (q : Matrix I I R) {i j : I} (hij : i ≠ j) (m : ℕ) :
    skewDeriv q i (rootVector q i j (m + 1)) = serreFactor q i j m • rootVector q i j m := by
  induction m with
  | zero =>
    rw [rootVector_one, map_sub, map_smul, skewDeriv_mul, skewDeriv_mul, skewDeriv_ι_self,
      skewDeriv_ι_of_ne q hij.symm, colTwist_ι q i i, colTwist_ι q i j, serreFactor_zero,
      rootVector_zero, mutualBraiding_def]; simp [smul_smul, sub_smul]
  | succ n ih =>
    let y := rootVector q i j (n + 1); let y₀ := rootVector q i j n
    have hy_def : y = FreeAlgebra.ι R i * y₀ - (q i i ^ n * q i j) • (y₀ * FreeAlgebra.ι R i) := by
      change rootVector q i j (n + 1) = _
      rw [rootVector_succ, braidedAdjoint_apply, rowTwist_rootVector q i j n,
        Algebra.smul_mul_assoc]
    change skewDeriv q i (rootVector q i j (n + 2)) = serreFactor q i j (n + 1) • y
    rw [rootVector_succ, braidedAdjoint_apply, rowTwist_rootVector q i j (n + 1),
      Algebra.smul_mul_assoc, map_sub, map_smul, skewDeriv_mul, skewDeriv_mul, skewDeriv_ι_self,
      colTwist_ι q i i, colTwist_rootVector q i i j (n + 1), one_mul, mul_one]
    change (y + (q i i • FreeAlgebra.ι R i) * skewDeriv q i y) - (q i i ^ (n + 1) * q i j) •
        (skewDeriv q i y * FreeAlgebra.ι R i + (q i i ^ (n + 1) * q j i) • y) =
      serreFactor q i j (n + 1) • y
    rw [ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Algebra.smul_mul_assoc,
      smul_add, smul_smul, smul_smul]
    have hcollect : (y + (q i i * serreFactor q i j n) • (FreeAlgebra.ι R i * y₀)) -
          ((q i i ^ (n + 1) * q i j * serreFactor q i j n) • (y₀ * FreeAlgebra.ι R i) +
            (q i i ^ (n + 1) * q i j * (q i i ^ (n + 1) * q j i)) • y) =
        ((1 - q i i ^ (n + 1) * q i i ^ (n + 1) * mutualBraiding q i j) +
          q i i * serreFactor q i j n) • y := by
      rw [show q i i ^ (n + 1) * q i j * serreFactor q i j n =
            (q i i * serreFactor q i j n) * (q i i ^ n * q i j) by rw [pow_succ']; ring,
        show q i i ^ (n + 1) * q i j * (q i i ^ (n + 1) * q j i) =
            q i i ^ (n + 1) * q i i ^ (n + 1) * mutualBraiding q i j by
          rw [mutualBraiding_def]; ring,
        ← smul_smul (q i i * serreFactor q i j n)]
      simp only [hy_def, add_smul, sub_smul, one_smul, smul_sub]; abel
    rw [hcollect]; congr 1
    rw [serreFactor_def, serreFactor_def,
      show (1 - q i i ^ (n + 1) * q i i ^ (n + 1) * mutualBraiding q i j) +
          q i i * (QAnalogue.qInt (q i i) (n + 1) * (1 - q i i ^ n * mutualBraiding q i j)) =
          (1 + q i i * QAnalogue.qInt (q i i) (n + 1)) - q i i ^ (n + 1) *
            mutualBraiding q i j * (QAnalogue.qInt (q i i) (n + 1) + q i i ^ (n + 1)) by
        rw [pow_succ' (q i i) n]; ring,
      ← QAnalogue.qInt_succ', ← QAnalogue.qInt_succ]; ring

/-- Descended off-direction skew-derivation vanishing on `NicholsAlgebra q`. -/
theorem nicholsSkewDeriv_nicholsRootVector_of_ne (q : Matrix I I R) {k i j : I} (hk : k ≠ i)
    {m : ℕ} (hm : 1 ≤ m) : nicholsSkewDeriv q k (nicholsRootVector q i j m) = 0 := by
  rw [← mk_rootVector, nicholsSkewDeriv_mk, skewDeriv_rootVector_of_ne q hk hm, map_zero]

/-- Descended diagonal-direction skew-derivation formula on `NicholsAlgebra q` for `i ≠ j`. -/
theorem nicholsSkewDeriv_nicholsRootVector_self_succ (q : Matrix I I R) {i j : I} (hij : i ≠ j)
    (m : ℕ) : nicholsSkewDeriv q i (nicholsRootVector q i j (m + 1)) =
      serreFactor q i j m • nicholsRootVector q i j m := by
  rw [← mk_rootVector, nicholsSkewDeriv_mk, skewDeriv_rootVector_self_succ q hij m, map_smul,
    mk_rootVector]

/-- Iterating `∂_i` `m + 1` times on `rootVector q i j (m + 1)` (`i ≠ j`) leaves
`serreProd q i j m • FreeAlgebra.ι R j`. -/
theorem iteratedSkewDeriv_replicate_rootVector_succ (q : Matrix I I R) {i j : I} (hij : i ≠ j)
    (m : ℕ) : iteratedSkewDeriv q (List.replicate (m + 1) i) (rootVector q i j (m + 1)) =
      serreProd q i j m • FreeAlgebra.ι R j := by
  induction m with
  | zero =>
    rw [List.replicate_one, iteratedSkewDeriv_cons_apply, iteratedSkewDeriv_nil,
      LinearMap.id_apply, skewDeriv_rootVector_self_succ q hij 0, rootVector_zero, serreProd_zero,
      serreFactor_zero]
  | succ m ih =>
    rw [List.replicate_succ', iteratedSkewDeriv_concat_apply,
      skewDeriv_rootVector_self_succ q hij (m + 1), map_smul, ih, smul_smul, mul_comm,
      ← serreProd_succ]

/-- Evaluating `iteratedSkewDeriv` along `j :: List.replicate (m + 1) i` on
`rootVector q i j (m + 1)` (`i ≠ j`) yields the scalar `serreProd q i j m`. -/
@[grind =]
theorem iteratedSkewDeriv_cons_replicate_rootVector_succ (q : Matrix I I R) {i j : I}
    (hij : i ≠ j) (m : ℕ) :
    iteratedSkewDeriv q (j :: List.replicate (m + 1) i) (rootVector q i j (m + 1)) =
      algebraMap R (FreeAlgebra R I) (serreProd q i j m) := by
  rw [iteratedSkewDeriv_cons_apply, iteratedSkewDeriv_replicate_rootVector_succ q hij m,
    map_smul, skewDeriv_ι_self, Algebra.algebraMap_eq_smul_one]

/-- Applying `FreeAlgebra.algebraMapInv` after `iteratedSkewDeriv` along
`j :: List.replicate (m + 1) i` on `rootVector q i j (m + 1)` (`i ≠ j`) extracts
`serreProd q i j m`. -/
@[grind =]
theorem algebraMapInv_iteratedSkewDeriv_cons_replicate_rootVector_succ (q : Matrix I I R)
    {i j : I} (hij : i ≠ j) (m : ℕ) :
    FreeAlgebra.algebraMapInv
      (iteratedSkewDeriv q (j :: List.replicate (m + 1) i) (rootVector q i j (m + 1))) =
      serreProd q i j m := by
  rw [iteratedSkewDeriv_cons_replicate_rootVector_succ q hij m,
    FreeAlgebra.algebraMap_leftInverse]

/-- For `i ≠ j`, `FreeAlgebra.algebraMapInv` of `iteratedSkewDeriv q w (rootVector q i j (m + 1))`
vanishes for every word `w ≠ j :: List.replicate (m + 1) i`. -/
theorem algebraMapInv_iteratedSkewDeriv_rootVector_succ_of_ne (q : Matrix I I R) {i j : I}
    (hij : i ≠ j) {m : ℕ} {w : List I} (hw : w ≠ j :: List.replicate (m + 1) i) :
    FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w (rootVector q i j (m + 1))) = 0 := by
  classical
  induction m generalizing w with
  | zero =>
    induction w using List.reverseRecOn with
    | nil => rw [iteratedSkewDeriv_nil, LinearMap.id_apply, algebraMapInv_rootVector]
    | append_singleton rest k _ =>
      rw [iteratedSkewDeriv_concat_apply]
      by_cases hki : k = i
      · subst k
        have hrest : rest ≠ List.replicate 1 j := fun hr ↦
          hw (by simpa [List.replicate_one] using congrArg (· ++ [i]) hr)
        rw [skewDeriv_rootVector_self_succ q hij 0, map_smul, map_smul, rootVector_zero,
          ← pow_one (FreeAlgebra.ι R j), algebraMapInv_iteratedSkewDeriv_ι_pow_of_ne q hrest,
          smul_zero]
      · rw [skewDeriv_rootVector_of_ne q hki (Nat.succ_pos 0), map_zero, map_zero]
  | succ n ih =>
    induction w using List.reverseRecOn with
    | nil => rw [iteratedSkewDeriv_nil, LinearMap.id_apply, algebraMapInv_rootVector]
    | append_singleton rest k _ =>
      rw [iteratedSkewDeriv_concat_apply]
      by_cases hki : k = i
      · subst k
        have hrest : rest ≠ j :: List.replicate (n + 1) i := fun hr ↦
          hw (by rw [hr, List.cons_append, ← List.replicate_succ'])
        rw [skewDeriv_rootVector_self_succ q hij (n + 1), map_smul, map_smul, ih hrest, smul_zero]
      · rw [skewDeriv_rootVector_of_ne q hki (Nat.succ_pos (n + 1)), map_zero, map_zero]

/-- Characteristic-free quantum Serre membership criterion in `FreeAlgebra R I`: for `i ≠ j` and
`m : ℕ`, `rootVector q i j (m + 1) ∈ nicholsRadical q ↔ serreProd q i j m = 0`. -/
theorem rootVector_succ_mem_nicholsRadical_iff (q : Matrix I I R) {i j : I} (hij : i ≠ j)
    (m : ℕ) : rootVector q i j (m + 1) ∈ nicholsRadical q ↔ serreProd q i j m = 0 := by
  classical
  rw [mem_nicholsRadical_iff]
  refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · have hw := h (j :: List.replicate (m + 1) i)
    rwa [algebraMapInv_iteratedSkewDeriv_cons_replicate_rootVector_succ q hij m] at hw
  · by_cases hw : w = j :: List.replicate (m + 1) i
    · rw [hw, algebraMapInv_iteratedSkewDeriv_cons_replicate_rootVector_succ q hij m, h]
    · exact algebraMapInv_iteratedSkewDeriv_rootVector_succ_of_ne q hij hw

/-- Characteristic-free quantum Serre vanishing criterion in `NicholsAlgebra q`: for `i ≠ j` and
`m : ℕ`, `nicholsRootVector q i j (m + 1) = 0 ↔ serreProd q i j m = 0`. -/
@[simp, grind =] theorem nicholsRootVector_succ_eq_zero_iff (q : Matrix I I R) {i j : I}
    (hij : i ≠ j) (m : ℕ) : nicholsRootVector q i j (m + 1) = 0 ↔ serreProd q i j m = 0 := by
  rw [← mk_rootVector, mk_eq_zero_iff, rootVector_succ_mem_nicholsRadical_iff q hij m]

/-- Explicit braided commutation equivalence in `NicholsAlgebra q`: for `i ≠ j`,
`ι q i * ι q j = q i j • (ι q j * ι q i) ↔ mutualBraiding q i j = 1`. -/
theorem mul_ι_eq_smul_comm_iff (q : Matrix I I R) {i j : I} (hij : i ≠ j) :
    ι q i * ι q j = q i j • (ι q j * ι q i) ↔ mutualBraiding q i j = 1 := by
  rw [← sub_eq_zero, ← nicholsRootVector_one, nicholsRootVector_succ_eq_zero_iff q hij 0,
    serreProd_zero, sub_eq_zero, eq_comm]

/-- `q : Matrix I I R` is `i`-admissible at `j` when `i = j` or `∃ m, serreFactor q i j m = 0`. -/
def IsAdmissibleAt (q : Matrix I I R) (i j : I) : Prop :=
  i = j ∨ ∃ m : ℕ, serreFactor q i j m = 0

theorem isAdmissibleAt_def (q : Matrix I I R) (i j : I) :
    IsAdmissibleAt q i j = (i = j ∨ ∃ m : ℕ, serreFactor q i j m = 0) := rfl

@[simp, grind =] theorem isAdmissibleAt_iff {q : Matrix I I R} {i j : I} :
    IsAdmissibleAt q i j ↔ i = j ∨ ∃ m : ℕ, serreFactor q i j m = 0 := Iff.rfl

/-- Every diagonal braiding matrix is `i`-admissible at `i` itself. -/
theorem isAdmissibleAt_self (q : Matrix I I R) (i : I) : IsAdmissibleAt q i i := Or.inl rfl

/-- Off-diagonal characterization of `IsAdmissibleAt` for `i ≠ j`. -/
theorem isAdmissibleAt_of_ne_iff {q : Matrix I I R} {i j : I} (hij : i ≠ j) :
    IsAdmissibleAt q i j ↔ ∃ m : ℕ, serreFactor q i j m = 0 := by simp [hij]

/-- Twist-equivalent diagonal braiding matrices have identical admissibility relations. -/
theorem IsTwistEquiv.isAdmissibleAt_iff {q q' : Matrix I I R} (h : IsTwistEquiv q q')
    (i j : I) : IsAdmissibleAt q i j ↔ IsAdmissibleAt q' i j := by
  simp only [NicholsAlgebra.isAdmissibleAt_iff, h.serreFactor_eq i j]

/-- Root-string length $m_{i,j}$ of `j` in direction `i` for `q : Matrix I I R`: the least `m : ℕ`
with `serreFactor q i j m = 0` when `i ≠ j` and `IsAdmissibleAt q i j`, and `0` otherwise. -/
noncomputable def rootStringLen (q : Matrix I I R) (i j : I) : ℕ := by
  classical
  exact if h : i ≠ j ∧ ∃ m : ℕ, serreFactor q i j m = 0 then Nat.find h.2 else 0

@[simp, grind =] theorem rootStringLen_self (q : Matrix I I R) (i : I) :
    rootStringLen q i i = 0 := by classical simp [rootStringLen]

/-- `rootStringLen q i j` defaults to `0` when `q` is not `i`-admissible at `j`. -/
theorem rootStringLen_of_not_isAdmissibleAt {q : Matrix I I R} {i j : I}
    (h : ¬ IsAdmissibleAt q i j) : rootStringLen q i j = 0 := by
  classical
  rw [rootStringLen]; split_ifs with hc
  · exact False.elim (h (Or.inr hc.2))
  · rfl

/-- When `i ≠ j` and `IsAdmissibleAt q i j`, `serreFactor q i j` vanishes at
`rootStringLen q i j`. -/
theorem serreFactor_rootStringLen_eq_zero {q : Matrix I I R} {i j : I} (hij : i ≠ j)
    (hadm : IsAdmissibleAt q i j) : serreFactor q i j (rootStringLen q i j) = 0 := by
  classical
  rw [rootStringLen]; split_ifs with hcond
  · exact Nat.find_spec hcond.2
  · exact False.elim (hcond ⟨hij, (isAdmissibleAt_of_ne_iff hij).mp hadm⟩)

/-- Minimality of `rootStringLen`: for `s < rootStringLen q i j`, `serreFactor q i j s ≠ 0`. -/
theorem serreFactor_ne_zero_of_lt_rootStringLen {q : Matrix I I R} {i j : I} {s : ℕ}
    (hs : s < rootStringLen q i j) : serreFactor q i j s ≠ 0 := by
  classical
  rw [rootStringLen] at hs; split_ifs at hs with hcond
  · exact Nat.find_min hcond.2 hs
  · omega

/-- Minimality characterization of `rootStringLen`: if `i ≠ j`, `serreFactor q i j m = 0`, and
`∀ s < m, serreFactor q i j s ≠ 0`, then `IsAdmissibleAt q i j` and `rootStringLen q i j = m`. -/
theorem rootStringLen_eq_of_serreFactor_eq_zero {q : Matrix I I R} {i j : I} (hij : i ≠ j)
    {m : ℕ} (hz : serreFactor q i j m = 0) (hmin : ∀ s < m, serreFactor q i j s ≠ 0) :
    IsAdmissibleAt q i j ∧ rootStringLen q i j = m := by
  have hadm : IsAdmissibleAt q i j := Or.inr ⟨m, hz⟩
  refine ⟨hadm, le_antisymm ?_ ?_⟩
  · by_contra hlt; exact serreFactor_ne_zero_of_lt_rootStringLen (not_le.mp hlt) hz
  · by_contra hgt
    exact hmin (rootStringLen q i j) (not_le.mp hgt) (serreFactor_rootStringLen_eq_zero hij hadm)

/-- Equivalence characterization of `rootStringLen q i j = m` for admissible pairs `i ≠ j`. -/
theorem rootStringLen_eq_iff {q : Matrix I I R} {i j : I} (hij : i ≠ j)
    (hadm : IsAdmissibleAt q i j) {m : ℕ} : rootStringLen q i j = m ↔
      serreFactor q i j m = 0 ∧ ∀ s < m, serreFactor q i j s ≠ 0 := by
  refine ⟨fun hm ↦ ?_, fun ⟨hz, hmin⟩ ↦ (rootStringLen_eq_of_serreFactor_eq_zero hij hz hmin).2⟩
  subst hm; exact ⟨serreFactor_rootStringLen_eq_zero hij hadm,
    fun _ hs ↦ serreFactor_ne_zero_of_lt_rootStringLen hs⟩

/-- Twist-equivalent diagonal braiding matrices have identical root-string lengths. -/
theorem IsTwistEquiv.rootStringLen_eq {q q' : Matrix I I R} (h : IsTwistEquiv q q') (i j : I) :
    rootStringLen q i j = rootStringLen q' i j := by
  classical simp only [rootStringLen, h.serreFactor_eq i j]

/-- Braided Cartan integer $c_{i,j}(q) \in \mathbb{Z}$, equal to `2` for `i = j` and to
`-(rootStringLen q i j : ℤ)` for `i ≠ j`. -/
noncomputable def braidedCartanInt (q : Matrix I I R) (i j : I) : ℤ := by
  classical
  exact if i = j then 2 else -(rootStringLen q i j : ℤ)

@[simp, grind =] theorem braidedCartanInt_self (q : Matrix I I R) (i : I) :
    braidedCartanInt q i i = 2 := by classical simp [braidedCartanInt]

/-- Off-diagonal evaluation `braidedCartanInt q i j = -(rootStringLen q i j : ℤ)` for `i ≠ j`. -/
theorem braidedCartanInt_of_ne (q : Matrix I I R) {i j : I} (hij : i ≠ j) :
    braidedCartanInt q i j = -(rootStringLen q i j : ℤ) := by
  classical simp [braidedCartanInt, hij]

/-- Off-diagonal braided Cartan integers are nonpositive (`≤ 0`). -/
theorem braidedCartanInt_nonpos_of_ne (q : Matrix I I R) {i j : I} (hij : i ≠ j) :
    braidedCartanInt q i j ≤ 0 := by rw [braidedCartanInt_of_ne q hij]; omega

/-- Direct evaluation of `braidedCartanInt q i j = -(m : ℤ)` from a minimal Serre root `m`. -/
theorem braidedCartanInt_eq_neg_of_serreFactor_eq_zero {q : Matrix I I R} {i j : I} (hij : i ≠ j)
    {m : ℕ} (hz : serreFactor q i j m = 0) (hmin : ∀ s < m, serreFactor q i j s ≠ 0) :
    braidedCartanInt q i j = -(m : ℤ) := by
  rw [braidedCartanInt_of_ne q hij, (rootStringLen_eq_of_serreFactor_eq_zero hij hz hmin).2]

/-- Twist-equivalent diagonal braiding matrices have identical braided Cartan integers. -/
theorem IsTwistEquiv.braidedCartanInt_eq {q q' : Matrix I I R} (h : IsTwistEquiv q q')
    (i j : I) : braidedCartanInt q i j = braidedCartanInt q' i j := by
  classical simp only [braidedCartanInt, h.rootStringLen_eq i j]

/-- Braided Cartan matrix $C(q) = (c_{i,j}(q))_{i,j \in I} \in \mathbb{Z}^{I \times I}$. -/
noncomputable def braidedCartanMatrix (q : Matrix I I R) : Matrix I I ℤ :=
  Matrix.of (braidedCartanInt q)

theorem braidedCartanMatrix_def (q : Matrix I I R) :
    braidedCartanMatrix q = Matrix.of (braidedCartanInt q) := rfl

@[simp, grind =] theorem braidedCartanMatrix_apply (q : Matrix I I R) (i j : I) :
    braidedCartanMatrix q i j = braidedCartanInt q i j := rfl

/-- Twist-equivalent diagonal braiding matrices have identical braided Cartan matrices. -/
theorem IsTwistEquiv.braidedCartanMatrix_eq {q q' : Matrix I I R} (h : IsTwistEquiv q q') :
    braidedCartanMatrix q = braidedCartanMatrix q' := Matrix.ext fun i j ↦ h.braidedCartanInt_eq i j

/-- Quantum Serre relation in `NicholsAlgebra q`: when `i ≠ j` and `IsAdmissibleAt q i j`,
`nicholsRootVector q i j (rootStringLen q i j + 1) = 0`. -/
theorem nicholsRootVector_rootStringLen_succ_eq_zero {q : Matrix I I R} {i j : I}
    (hij : i ≠ j) (hadm : IsAdmissibleAt q i j) :
    nicholsRootVector q i j (rootStringLen q i j + 1) = 0 := by
  rw [nicholsRootVector_succ_eq_zero_iff q hij, serreProd_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self _))
    (serreFactor_rootStringLen_eq_zero hij hadm)

/-- Over an integral domain `R`, every iterated braided root vector `nicholsRootVector q i j s`
below the quantum Serre bound (`s ≤ rootStringLen q i j`) is nonzero in `NicholsAlgebra q`. -/
theorem nicholsRootVector_ne_zero_of_le_rootStringLen [IsDomain R] (q : Matrix I I R) {i j : I}
    {s : ℕ} (hs : s ≤ rootStringLen q i j) : nicholsRootVector q i j s ≠ 0 := by
  cases s with
  | zero => rw [nicholsRootVector_zero]; exact ι_ne_zero q j
  | succ r =>
    have hij : i ≠ j := by rintro rfl; rw [rootStringLen_self] at hs; omega
    rw [Ne, nicholsRootVector_succ_eq_zero_iff q hij r, serreProd_def, Finset.prod_eq_zero_iff]
    rintro ⟨t, ht, htz⟩; rw [Finset.mem_range] at ht
    exact serreFactor_ne_zero_of_lt_rootStringLen (by omega : t < rootStringLen q i j) htz

/-- Over an integral domain `R`, when `q` is `i`-admissible at `j ≠ i`, `rootStringLen q i j + 1`
is the least `s : ℕ` for which `nicholsRootVector q i j s = 0` in `NicholsAlgebra q`. -/
theorem isLeast_nicholsRootVector_eq_zero [IsDomain R] {q : Matrix I I R} {i j : I}
    (hij : i ≠ j) (hadm : IsAdmissibleAt q i j) :
    IsLeast {s : ℕ | nicholsRootVector q i j s = 0} (rootStringLen q i j + 1) := by
  refine ⟨nicholsRootVector_rootStringLen_succ_eq_zero hij hadm, fun s hs ↦ ?_⟩
  by_contra hlt
  exact nicholsRootVector_ne_zero_of_le_rootStringLen q (by omega : s ≤ rootStringLen q i j) hs

/-- Concrete `2 × 2` diagonal braiding `[[-1, 2], [3, 5]]` over `ℚ` witnessing asymmetric
admissibility: `0`-admissible at `1` (`c_{0,1} = -1`), yet not `1`-admissible at `0`. -/
def sampleAsymmetricAdmissibleBraiding : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => -1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 5

/-- Non-vacuity and non-tautology witness on `Fin 2` over `ℚ`:
`sampleAsymmetricAdmissibleBraiding` is `0`-admissible at `1` with braided Cartan integer `-1`,
and is not `1`-admissible at `0`. -/
theorem isAdmissibleAt_and_not_isAdmissibleAt_sample :
    IsAdmissibleAt sampleAsymmetricAdmissibleBraiding 0 1 ∧
      braidedCartanInt sampleAsymmetricAdmissibleBraiding 0 1 = -1 ∧
      ¬ IsAdmissibleAt sampleAsymmetricAdmissibleBraiding 1 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hz01 : serreFactor sampleAsymmetricAdmissibleBraiding 0 1 1 = 0 := by
    rw [serreFactor_def, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, mutualBraiding_def]
    norm_num [sampleAsymmetricAdmissibleBraiding]
  have hmin01 : ∀ s < 1, serreFactor sampleAsymmetricAdmissibleBraiding 0 1 s ≠ 0 := by
    intro s hs; obtain rfl : s = 0 := by omega
    rw [serreFactor_zero, mutualBraiding_def]; norm_num [sampleAsymmetricAdmissibleBraiding]
  have hqpos : ∀ n : ℕ, (0 : ℚ) < QAnalogue.qInt (5 : ℚ) (n + 1) := fun n ↦ by
    induction n with
    | zero => rw [QAnalogue.qInt_one_right]; norm_num
    | succ k ih => rw [QAnalogue.qInt_succ]; exact add_pos ih (by positivity)
  refine ⟨(rootStringLen_eq_of_serreFactor_eq_zero h01 hz01 hmin01).1,
    braidedCartanInt_eq_neg_of_serreFactor_eq_zero h01 hz01 hmin01, ?_⟩
  rw [isAdmissibleAt_of_ne_iff h01.symm]; rintro ⟨m, hm⟩
  rw [serreFactor_def, mutualBraiding_def] at hm
  have h5 : sampleAsymmetricAdmissibleBraiding 1 1 = 5 := rfl
  have hm10 : sampleAsymmetricAdmissibleBraiding 1 0 * sampleAsymmetricAdmissibleBraiding 0 1 =
      6 := by norm_num [sampleAsymmetricAdmissibleBraiding]
  rw [h5, hm10] at hm
  have hpow : (1 : ℚ) ≤ (5 : ℚ) ^ m := one_le_pow₀ (by norm_num)
  exact mul_ne_zero (ne_of_gt (hqpos m)) (by linarith) hm

end QuantumSerre

/-! ### 3. Heckenberger's reflected diagonal braiding and Cartan row preservation -/

section ReflectionGroup

variable {I G : Type*} [CommGroup G]

/-- Heckenberger's `i`-reflected diagonal braiding $\mathcal{R}_i^{(c)}(q)$ of `q : Matrix I I G`
along an integer row `c : I → ℤ`, defined entrywise by
`q j k * q i i ^ (c j * c k) * (q i k) ^ (-c j) * (q j i) ^ (-c k)`. -/
def reflectBraiding (i : I) (c : I → ℤ) (q : Matrix I I G) : Matrix I I G :=
  Matrix.of fun j k ↦ q j k * q i i ^ (c j * c k) * (q i k) ^ (-c j) * (q j i) ^ (-c k)

theorem reflectBraiding_def (i : I) (c : I → ℤ) (q : Matrix I I G) : reflectBraiding i c q =
    Matrix.of fun j k ↦ q j k * q i i ^ (c j * c k) * (q i k) ^ (-c j) * (q j i) ^ (-c k) := rfl

@[simp, grind =]
theorem reflectBraiding_apply (i : I) (c : I → ℤ) (q : Matrix I I G) (j k : I) :
    reflectBraiding i c q j k =
      q j k * q i i ^ (c j * c k) * (q i k) ^ (-c j) * (q j i) ^ (-c k) := rfl

/-- When `c i = 2`, Heckenberger's `i`-reflection fixes the pivot diagonal entry `q i i`. -/
@[grind =] theorem reflectBraiding_self_self {i : I} {c : I → ℤ} (hc : c i = 2)
    (q : Matrix I I G) : reflectBraiding i c q i i = q i i := by
  rw [reflectBraiding_apply, hc]; nth_rw 1 [← zpow_one (q i i)]
  rw [← zpow_add, ← zpow_add, ← zpow_add,
    show (1 : ℤ) + (2 : ℤ) * 2 + -(2 : ℤ) + -(2 : ℤ) = 1 by ring, zpow_one]

/-- Row-`i` entry $\mathcal{R}_i^{(c)}(q)_{i,k} = q_{i,i}^{c_k} q_{i,k}^{-1}$ under `c i = 2`. -/
theorem reflectBraiding_self_left {i : I} {c : I → ℤ} (hc : c i = 2) (q : Matrix I I G)
    (k : I) : reflectBraiding i c q i k = q i i ^ c k * (q i k)⁻¹ := by
  rw [reflectBraiding_apply, hc]
  calc
    q i k * q i i ^ (2 * c k) * q i k ^ (-(2 : ℤ)) * q i i ^ (-c k)
        = (q i i ^ (2 * c k) * q i i ^ (-c k)) * (q i k ^ (1 : ℤ) * q i k ^ (-(2 : ℤ))) := by
          rw [zpow_one]; simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = q i i ^ c k * (q i k)⁻¹ := by
          rw [← zpow_add, ← zpow_add, show 2 * c k + -c k = c k by ring,
            show (1 : ℤ) + -(2 : ℤ) = -1 by ring, zpow_neg_one]

/-- Column-`i` entry $\mathcal{R}_i^{(c)}(q)_{j,i} = q_{i,i}^{c_j} q_{j,i}^{-1}$ under `c i = 2`. -/
theorem reflectBraiding_self_right {i : I} {c : I → ℤ} (hc : c i = 2) (q : Matrix I I G)
    (j : I) : reflectBraiding i c q j i = q i i ^ c j * (q j i)⁻¹ := by
  rw [reflectBraiding_apply, hc]
  calc
    q j i * q i i ^ (c j * 2) * q i i ^ (-c j) * q j i ^ (-(2 : ℤ))
        = (q i i ^ (c j * 2) * q i i ^ (-c j)) * (q j i ^ (1 : ℤ) * q j i ^ (-(2 : ℤ))) := by
          rw [zpow_one]; simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = q i i ^ c j * (q j i)⁻¹ := by
          rw [← zpow_add, ← zpow_add, show c j * 2 + -c j = c j by ring,
            show (1 : ℤ) + -(2 : ℤ) = -1 by ring, zpow_neg_one]

/-- Reflected diagonal entry formula
$\mathcal{R}_i^{(c)}(q)_{j,j} = q_{j,j} \, q_{i,i}^{c_j^2} \, m_{i,j}(q)^{-c_j}$. -/
theorem reflectBraiding_diag (i : I) (c : I → ℤ) (q : Matrix I I G) (j : I) :
    reflectBraiding i c q j j = q j j * q i i ^ (c j ^ 2) * (mutualBraiding q i j) ^ (-c j) := by
  rw [reflectBraiding_apply, sq, mutualBraiding_def, mul_zpow, mul_assoc]

/-- Reflected mutual braiding formula
$m_{j,k}(\mathcal{R}_i^{(c)}(q)) = m_{j,k}(q) \, q_{i,i}^{2 c_j c_k} \, m_{i,k}(q)^{-c_j} \,
m_{i,j}(q)^{-c_k}$. -/
theorem mutualBraiding_reflectBraiding (i : I) (c : I → ℤ) (q : Matrix I I G) (j k : I) :
    mutualBraiding (reflectBraiding i c q) j k = mutualBraiding q j k * q i i ^ (2 * c j * c k) *
      (mutualBraiding q i k) ^ (-c j) * (mutualBraiding q i j) ^ (-c k) := by
  rw [mutualBraiding_def, reflectBraiding_apply, reflectBraiding_apply, mutualBraiding_def,
    mutualBraiding_def, mutualBraiding_def, mul_zpow, mul_zpow]
  calc
    q j k * q i i ^ (c j * c k) * q i k ^ (-c j) * q j i ^ (-c k) *
        (q k j * q i i ^ (c k * c j) * q i j ^ (-c k) * q k i ^ (-c j))
        = q j k * q k j * (q i i ^ (c j * c k) * q i i ^ (c k * c j)) *
            (q i k ^ (-c j) * q k i ^ (-c j)) * (q i j ^ (-c k) * q j i ^ (-c k)) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = q j k * q k j * q i i ^ (2 * c j * c k) *
          (q i k ^ (-c j) * q k i ^ (-c j)) * (q i j ^ (-c k) * q j i ^ (-c k)) := by
          rw [← zpow_add, show c j * c k + c k * c j = 2 * c j * c k by ring]

/-- Row-`i` reflected mutual braiding $m_{i,k}(\mathcal{R}_i^{(c)}(q)) = q_{i,i}^{2 c_k}
m_{i,k}(q)^{-1}$ under `c i = 2`. -/
theorem mutualBraiding_reflectBraiding_self_left {i : I} {c : I → ℤ} (hc : c i = 2)
    (q : Matrix I I G) (k : I) :
    mutualBraiding (reflectBraiding i c q) i k = q i i ^ (2 * c k) * (mutualBraiding q i k)⁻¹ := by
  rw [mutualBraiding_def, reflectBraiding_self_left hc, reflectBraiding_self_right hc,
    mutualBraiding_def, mul_inv]
  calc
    q i i ^ c k * (q i k)⁻¹ * (q i i ^ c k * (q k i)⁻¹)
        = (q i i ^ c k * q i i ^ c k) * ((q i k)⁻¹ * (q k i)⁻¹) := by
          simp only [mul_assoc, mul_left_comm]
    _ = q i i ^ (2 * c k) * ((q i k)⁻¹ * (q k i)⁻¹) := by
          rw [← zpow_add, show c k + c k = 2 * c k by ring]

/-- Column-`i` reflected mutual braiding $m_{j,i}(\mathcal{R}_i^{(c)}(q)) = q_{i,i}^{2 c_j}
m_{j,i}(q)^{-1}$ under `c i = 2`. -/
theorem mutualBraiding_reflectBraiding_self_right {i : I} {c : I → ℤ} (hc : c i = 2)
    (q : Matrix I I G) (j : I) :
    mutualBraiding (reflectBraiding i c q) j i = q i i ^ (2 * c j) * (mutualBraiding q j i)⁻¹ := by
  rw [mutualBraiding_symm, mutualBraiding_reflectBraiding_self_left hc, mutualBraiding_symm]

/-- Involutivity of Heckenberger's reflection: when `c i = 2`,
$\mathcal{R}_i^{(c)}(\mathcal{R}_i^{(c)}(q)) = q$. -/
@[simp] theorem reflectBraiding_reflectBraiding {i : I} {c : I → ℤ} (hc : c i = 2)
    (q : Matrix I I G) : reflectBraiding i c (reflectBraiding i c q) = q := by
  ext j k
  rw [reflectBraiding_apply, reflectBraiding_self_self hc, reflectBraiding_self_left hc,
    reflectBraiding_self_right hc, reflectBraiding_apply, mul_zpow, mul_zpow, inv_zpow, inv_zpow,
    ← zpow_mul, ← zpow_mul]
  calc
    q j k * q i i ^ (c j * c k) * q i k ^ (-c j) * q j i ^ (-c k) * q i i ^ (c j * c k) *
        (q i i ^ (c k * -c j) * (q i k ^ (-c j))⁻¹) * (q i i ^ (c j * -c k) * (q j i ^ (-c k))⁻¹)
        = q j k * (q i i ^ (c j * c k) * q i i ^ (c j * c k) *
            q i i ^ (c k * -c j) * q i i ^ (c j * -c k)) *
            (q i k ^ (-c j) * (q i k ^ (-c j))⁻¹) * (q j i ^ (-c k) * (q j i ^ (-c k))⁻¹) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = q j k := by
          rw [← zpow_add, ← zpow_add, ← zpow_add, mul_inv_cancel, mul_inv_cancel,
            show c j * c k + c j * c k + c k * -c j + c j * -c k = 0 by ring, zpow_zero,
            mul_one, mul_one, mul_one]

/-- Reflected antisymmetric 2-cocycle twist $\tau^{(i, c)}_{j,k} = \tau_{j,k} \tau_{i,k}^{-c_j}
\tau_{j,i}^{-c_k}$. -/
def reflectTwist (i : I) (c : I → ℤ) (τ : Matrix I I G) : Matrix I I G :=
  Matrix.of fun j k ↦ τ j k * (τ i k) ^ (-c j) * (τ j i) ^ (-c k)

theorem reflectTwist_def (i : I) (c : I → ℤ) (τ : Matrix I I G) : reflectTwist i c τ =
    Matrix.of fun j k ↦ τ j k * (τ i k) ^ (-c j) * (τ j i) ^ (-c k) := rfl

@[simp, grind =] theorem reflectTwist_apply (i : I) (c : I → ℤ) (τ : Matrix I I G) (j k : I) :
    reflectTwist i c τ j k = τ j k * (τ i k) ^ (-c j) * (τ j i) ^ (-c k) := rfl

/-- `reflectTwist i c` preserves `IsAntisymmTwist`. -/
theorem IsAntisymmTwist.reflectTwist {τ : Matrix I I G} (hτ : IsAntisymmTwist τ)
    (i : I) (c : I → ℤ) : IsAntisymmTwist (NicholsAlgebra.reflectTwist i c τ) := by
  rw [isAntisymmTwist_iff] at hτ ⊢
  refine ⟨fun k ↦ by rw [reflectTwist_apply, hτ.1 k, one_mul, ← mul_zpow, hτ.2 i k, one_zpow],
    fun j k ↦ ?_⟩
  rw [reflectTwist_apply, reflectTwist_apply]
  calc
    τ j k * τ i k ^ (-c j) * τ j i ^ (-c k) * (τ k j * τ i j ^ (-c k) * τ k i ^ (-c j))
        = (τ j k * τ k j) * (τ i k ^ (-c j) * τ k i ^ (-c j)) *
            (τ j i ^ (-c k) * τ i j ^ (-c k)) := by simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = 1 := by
          rw [← mul_zpow, ← mul_zpow, hτ.2 j k, hτ.2 i k, hτ.2 j i, one_zpow, one_zpow,
            mul_one, mul_one]

/-- Explicit cocycle equivariance of Heckenberger's reflection: for every antisymmetric 2-cocycle
twist `τ`, $\mathcal{R}_i^{(c)}(\tau \cdot q) = \tau^{(i, c)} \cdot \mathcal{R}_i^{(c)}(q)$. -/
theorem reflectBraiding_twistBy {τ : Matrix I I G} (hτ : IsAntisymmTwist τ)
    (i : I) (c : I → ℤ) (q : Matrix I I G) : reflectBraiding i c (twistBy τ q) =
      twistBy (reflectTwist i c τ) (reflectBraiding i c q) := by
  have hτi : τ i i = 1 := (isAntisymmTwist_iff.mp hτ).1 i
  ext j k
  rw [reflectBraiding_apply, twistBy_apply, twistBy_apply, twistBy_apply, twistBy_apply, hτi,
    one_mul, mul_zpow, mul_zpow, twistBy_apply, reflectTwist_apply, reflectBraiding_apply]
  simp only [mul_assoc, mul_left_comm]

/-- Heckenberger's reflection preserves twist equivalence of diagonal braiding matrices. -/
theorem IsTwistEquiv.reflectBraiding {q q' : Matrix I I G} (h : IsTwistEquiv q q')
    (i : I) (c : I → ℤ) :
    IsTwistEquiv (NicholsAlgebra.reflectBraiding i c q)
      (NicholsAlgebra.reflectBraiding i c q') := by
  rw [isTwistEquiv_iff] at h ⊢
  exact ⟨fun j ↦ by rw [reflectBraiding_diag, reflectBraiding_diag, h.1 j, h.1 i, h.2 i j],
    fun j k ↦ by
      rw [mutualBraiding_reflectBraiding, mutualBraiding_reflectBraiding, h.2 j k, h.1 i,
        h.2 i k, h.2 i j]⟩

/-- Twist functoriality equivalence: when `c i = 2`,
`IsTwistEquiv (reflectBraiding i c q) (reflectBraiding i c q') ↔ IsTwistEquiv q q'`. -/
theorem isTwistEquiv_reflectBraiding_iff {i : I} {c : I → ℤ} (hc : c i = 2)
    {q q' : Matrix I I G} :
    IsTwistEquiv (reflectBraiding i c q) (reflectBraiding i c q') ↔ IsTwistEquiv q q' :=
  ⟨fun h ↦ by
    have h' := h.reflectBraiding i c
    rwa [reflectBraiding_reflectBraiding hc, reflectBraiding_reflectBraiding hc] at h',
    fun h ↦ h.reflectBraiding i c⟩

end ReflectionGroup

section ReflectionDomain

variable {I K : Type*} [CommRing K] [IsDomain K]

private theorem reflectBraiding_serreFactor_rootStringLen {q : Matrix I I Kˣ} {i j : I}
    (hij : i ≠ j) (hadm : IsAdmissibleAt (valMatrix q) i j) {c : I → ℤ} (hc : c i = 2)
    (hcj : c j = braidedCartanInt (valMatrix q) i j) :
    serreFactor (valMatrix (reflectBraiding i c q)) i j (rootStringLen (valMatrix q) i j) = 0 ∧
      ∀ s < rootStringLen (valMatrix q) i j,
        serreFactor (valMatrix (reflectBraiding i c q)) i j s ≠ 0 := by
  let m₀ := rootStringLen (valMatrix q) i j
  let v : Kˣ := q i i; let μ : Kˣ := mutualBraiding q i j
  let μ' : Kˣ := mutualBraiding (reflectBraiding i c q) i j
  have hcj_eq : c j = -(m₀ : ℤ) := hcj.trans (braidedCartanInt_of_ne (valMatrix q) hij)
  have hv_refl : valMatrix (reflectBraiding i c q) i i = (v : K) := by
    rw [valMatrix_apply, reflectBraiding_self_self hc]
  have hμ'_eq : μ' = v ^ (2 * -(m₀ : ℤ)) * μ⁻¹ := by
    change mutualBraiding (reflectBraiding i c q) i j = _
    rw [mutualBraiding_reflectBraiding_self_left hc, hcj_eq]
  have hz_orig : QAnalogue.qInt (v : K) (m₀ + 1) * (1 - (v : K) ^ m₀ * (μ : K)) = 0 := by
    have hz := serreFactor_rootStringLen_eq_zero hij hadm
    rwa [serreFactor_def, valMatrix_apply, mutualBraiding_valMatrix] at hz
  have hmin_orig : ∀ s < m₀,
      QAnalogue.qInt (v : K) (s + 1) * (1 - (v : K) ^ s * (μ : K)) ≠ 0 := fun s hs ↦ by
    have hne := serreFactor_ne_zero_of_lt_rootStringLen hs
    rwa [serreFactor_def, valMatrix_apply, mutualBraiding_valMatrix] at hne
  by_cases hroot : (v : K) ^ m₀ * (μ : K) = 1
  · have hvu : v ^ (m₀ : ℤ) * μ = 1 := by
      ext; rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one]; exact hroot
    have hμ_inv : μ⁻¹ = v ^ (m₀ : ℤ) := inv_eq_of_mul_eq_one_left hvu
    have hμ'_same : μ' = μ := by
      rw [hμ'_eq, hμ_inv, ← zpow_add, show 2 * -(m₀ : ℤ) + (m₀ : ℤ) = -(m₀ : ℤ) by ring,
        zpow_neg, ← hμ_inv, inv_inv]
    have hsf_eq : ∀ s : ℕ, serreFactor (valMatrix (reflectBraiding i c q)) i j s =
        serreFactor (valMatrix q) i j s := fun s ↦ by
      rw [serreFactor_def, serreFactor_def, hv_refl, valMatrix_apply, mutualBraiding_valMatrix,
        mutualBraiding_valMatrix]
      change QAnalogue.qInt (v : K) (s + 1) * (1 - (v : K) ^ s * (μ' : K)) =
        QAnalogue.qInt (v : K) (s + 1) * (1 - (v : K) ^ s * (μ : K))
      rw [hμ'_same]
    exact ⟨(hsf_eq m₀).trans (serreFactor_rootStringLen_eq_zero hij hadm),
      fun s hs ↦ (hsf_eq s).symm ▸ serreFactor_ne_zero_of_lt_rootStringLen hs⟩
  · have hsub_ne : 1 - (v : K) ^ m₀ * (μ : K) ≠ 0 := fun h0 ↦ hroot (sub_eq_zero.mp h0).symm
    have hq_zero : QAnalogue.qInt (v : K) (m₀ + 1) = 0 :=
      (mul_eq_zero.mp hz_orig).resolve_right hsub_ne
    refine ⟨by rw [serreFactor_def, hv_refl, hq_zero, zero_mul], fun s hs ↦ ?_⟩
    rw [serreFactor_def, hv_refl, mutualBraiding_valMatrix]
    have hqs_ne : QAnalogue.qInt (v : K) (s + 1) ≠ 0 :=
      fun h0 ↦ hmin_orig s hs (by rw [h0, zero_mul])
    refine mul_ne_zero hqs_ne fun hsub' ↦ ?_
    have hval1 : (v : K) ^ s * (μ' : K) = 1 := (sub_eq_zero.mp hsub').symm
    have hu1 : v ^ (s : ℤ) * μ' = 1 := by
      ext; rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one]; exact hval1
    have hu2 : v ^ (2 * m₀ - s) * μ = 1 := by
      rw [hμ'_eq, ← mul_assoc, mul_inv_eq_one] at hu1
      rw [← hu1, ← zpow_natCast, ← mul_assoc, ← zpow_add, ← zpow_add,
        show ((2 * m₀ - s : ℕ) : ℤ) + (s : ℤ) + 2 * -(m₀ : ℤ) = 0 by omega, zpow_zero]
    by_cases hv1 : v = 1
    · rw [hv1, one_pow, one_mul] at hu2
      exact hroot (by rw [hv1, hu2, Units.val_one, one_pow, mul_one])
    · have hv_pow1 : v ^ (m₀ + 1) = 1 := by
        have hv_sub_ne : (1 : K) - (v : K) ≠ 0 := fun h0 ↦ hv1 (Units.ext (sub_eq_zero.mp h0).symm)
        have htel := QAnalogue.one_sub_mul_qInt (v : K) (m₀ + 1)
        rw [hq_zero, mul_zero] at htel
        ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact (sub_eq_zero.mp htel.symm).symm
      let t : ℕ := m₀ - 1 - s
      have ht_lt : t < m₀ := by omega
      rw [show 2 * m₀ - s = (m₀ + 1) + t by omega, pow_add, hv_pow1, one_mul] at hu2
      have hvt : (v : K) ^ t * (μ : K) = 1 := by
        simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val hu2
      exact hmin_orig t ht_lt (by rw [hvt, sub_self, mul_zero])

/-- Over an integral domain `K`, reflecting `q : Matrix I I Kˣ` at `i` along any integer row `c`
with `c i = 2` and `c j = braidedCartanInt (valMatrix q) i j` preserves `IsAdmissibleAt` at
`(i, j)`. -/
theorem isAdmissibleAt_reflectBraiding {q : Matrix I I Kˣ} {i j : I}
    (hadm : IsAdmissibleAt (valMatrix q) i j) {c : I → ℤ} (hc : c i = 2)
    (hcj : c j = braidedCartanInt (valMatrix q) i j) :
    IsAdmissibleAt (valMatrix (reflectBraiding i c q)) i j := by
  classical
  by_cases hij : i = j
  · subst hij; exact isAdmissibleAt_self _ _
  · exact (rootStringLen_eq_of_serreFactor_eq_zero hij
      (reflectBraiding_serreFactor_rootStringLen hij hadm hc hcj).1
      (reflectBraiding_serreFactor_rootStringLen hij hadm hc hcj).2).1

/-- Over an integral domain `K`, reflecting `q : Matrix I I Kˣ` at `i` along any integer row `c`
with `c i = 2` and `c j = braidedCartanInt (valMatrix q) i j` preserves `rootStringLen` at
`(i, j)`. -/
theorem rootStringLen_reflectBraiding {q : Matrix I I Kˣ} {i j : I}
    (hadm : IsAdmissibleAt (valMatrix q) i j) {c : I → ℤ} (hc : c i = 2)
    (hcj : c j = braidedCartanInt (valMatrix q) i j) :
    rootStringLen (valMatrix (reflectBraiding i c q)) i j = rootStringLen (valMatrix q) i j := by
  classical
  by_cases hij : i = j
  · subst hij; rw [rootStringLen_self, rootStringLen_self]
  · exact (rootStringLen_eq_of_serreFactor_eq_zero hij
      (reflectBraiding_serreFactor_rootStringLen hij hadm hc hcj).1
      (reflectBraiding_serreFactor_rootStringLen hij hadm hc hcj).2).2

/-- Unconditional preservation of row `i` of braided Cartan integers under Heckenberger's
reflection over `Kˣ` for an integral domain `K`: when `IsAdmissibleAt (valMatrix q) i j`,
`c i = 2`, and `c j = braidedCartanInt (valMatrix q) i j`, one has
`braidedCartanInt (valMatrix (reflectBraiding i c q)) i j = braidedCartanInt (valMatrix q) i j`. -/
theorem braidedCartanInt_reflectBraiding {q : Matrix I I Kˣ} {i j : I}
    (hadm : IsAdmissibleAt (valMatrix q) i j) {c : I → ℤ} (hc : c i = 2)
    (hcj : c j = braidedCartanInt (valMatrix q) i j) :
    braidedCartanInt (valMatrix (reflectBraiding i c q)) i j =
      braidedCartanInt (valMatrix q) i j := by
  classical
  by_cases hij : i = j
  · subst hij; rw [braidedCartanInt_self, braidedCartanInt_self]
  · rw [braidedCartanInt_of_ne _ hij, braidedCartanInt_of_ne _ hij,
      rootStringLen_reflectBraiding hadm hc hcj]

/-- Concrete odd-isotropic super braiding `[[-1, 1], [1/2, 2]]` on `Fin 2` over `ℚˣ`
($\mathfrak{sl}(2 \mid 1)$ chamber). -/
def sampleOddSuperBraiding : Matrix (Fin 2) (Fin 2) ℚˣ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => 1
    | 1, 0 => (Units.mk0 2 (by decide))⁻¹ | 1, 1 => Units.mk0 2 (by decide)

/-- Non-vacuity witness for `reflectBraiding` and `braidedCartanInt_reflectBraiding`: reflecting
`sampleOddSuperBraiding` at the odd isotropic vertex `0` changes the twist equivalence class
(`¬ IsTwistEquiv`) while preserving the braided Cartan integer `c_{0,1} = -1`. -/
theorem sampleOddSuperBraiding_reflect_not_twistEquiv_and_cartan_eq :
    IsAdmissibleAt (valMatrix sampleOddSuperBraiding) 0 1 ∧
      braidedCartanInt (valMatrix sampleOddSuperBraiding) 0 0 = 2 ∧
      braidedCartanInt (valMatrix sampleOddSuperBraiding) 0 1 = -1 ∧
      ¬ IsTwistEquiv
          (reflectBraiding 0 (braidedCartanInt (valMatrix sampleOddSuperBraiding) 0)
            sampleOddSuperBraiding) sampleOddSuperBraiding ∧
      braidedCartanInt
          (valMatrix (reflectBraiding 0 (braidedCartanInt (valMatrix sampleOddSuperBraiding) 0)
            sampleOddSuperBraiding)) 0 1 = -1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hz01 : serreFactor (valMatrix sampleOddSuperBraiding) 0 1 1 = 0 := by
    rw [serreFactor_def, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, valMatrix_apply,
      mutualBraiding_valMatrix, mutualBraiding_def]; norm_num [sampleOddSuperBraiding]
  have hmin01 : ∀ s < 1, serreFactor (valMatrix sampleOddSuperBraiding) 0 1 s ≠ 0 := by
    intro s hs; obtain rfl : s = 0 := by omega
    rw [serreFactor_zero, mutualBraiding_valMatrix, mutualBraiding_def]
    norm_num [sampleOddSuperBraiding]
  have hadm := (rootStringLen_eq_of_serreFactor_eq_zero h01 hz01 hmin01).1
  have hc0 : braidedCartanInt (valMatrix sampleOddSuperBraiding) 0 0 = 2 :=
    braidedCartanInt_self _ 0
  have hc1 : braidedCartanInt (valMatrix sampleOddSuperBraiding) 0 1 = -1 :=
    braidedCartanInt_eq_neg_of_serreFactor_eq_zero h01 hz01 hmin01
  refine ⟨hadm, hc0, hc1, fun htw ↦ ?_, ?_⟩
  · have hdiag1 := congrArg Units.val ((isTwistEquiv_iff.mp htw).1 1)
    rw [reflectBraiding_diag, hc1, mutualBraiding_def] at hdiag1
    norm_num [sampleOddSuperBraiding] at hdiag1
  · rw [braidedCartanInt_reflectBraiding hadm hc0 rfl]; exact hc1

end ReflectionDomain

end NicholsAlgebra
