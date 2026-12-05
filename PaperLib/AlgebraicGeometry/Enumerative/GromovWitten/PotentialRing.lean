module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import TauCeti.Algebra.Algebra.Frobenius.Basic

/-!
# Gromov–Witten Prepotentials, the WDVV Equations, and Quantum Cohomology

This module formalizes Dubrovin's Frobenius-manifold prepotential calculus and the
Kontsevich–Manin algebraic structure of genus-zero quantum cohomology over multivariate formal
power series rings `MvPowerSeries B R`.

Given a commutative ring `R`, a finite basis index type `B`, a Poincaré metric matrix
`η : Matrix B B R` (`IsPoincareMetric η`, i.e., `η.IsSymm ∧ IsUnit η.det`), and a formal
prepotential `Φ : MvPowerSeries B R`, the third formal partial derivatives
`gwThirdDeriv Φ i j k = ∂_i ∂_j ∂_k Φ` contract with `η⁻¹` to produce quantum structure
constants `gwStructureConst Φ η i j m` and a bilinear quantum product `quantumMul Φ η` on
`B → MvPowerSeries B R`. Pairwise commutativity of `MvPowerSeries.pderiv` gives full
$S_3$-permutation invariance of `gwThirdDeriv`, unconditional commutativity of `quantumMul`, and
Frobenius invariance of `poincarePairing η` under `IsPoincareMetric η`. Associativity of
`quantumMul` is equivalent to the Witten–Dijkgraaf–Verlinde–Verlinde (WDVV) quadratic PDE
system (`SatisfiesWDVV`), and unitality at `b₀ : B` is equivalent to the flat-identity equation
(`SatisfiesFlatIdentity`), equipping `QuantumCohomology Φ η b₀` with a commutative
`MvPowerSeries B R`-algebra structure and symmetric Frobenius functional `gwFrobeniusFunctional`.

## Main declarations

* `PaperLib.MvPowerSeries.pderiv_comm`: formal partial derivations on `MvPowerSeries σ R` commute
  pairwise over any commutative semiring `R`.
* `PaperLib.AlgebraicGeometry.gwThirdDeriv`,
  `PaperLib.AlgebraicGeometry.gwThirdDeriv_X_mul_X_mul_X`,
  `PaperLib.AlgebraicGeometry.IsPoincareMetric`, `PaperLib.AlgebraicGeometry.poincarePairing`,
  `PaperLib.AlgebraicGeometry.gwStructureConst`, `PaperLib.AlgebraicGeometry.quantumMul`,
  `PaperLib.AlgebraicGeometry.SatisfiesWDVV`, `PaperLib.AlgebraicGeometry.satisfiesWDVV_zero`,
  `PaperLib.AlgebraicGeometry.SatisfiesFlatIdentity`: third-derivative tensors, Poincaré metrics
  and pairings, quantum structure constants and product, and the WDVV and flat-identity PDE
  predicates.
* `PaperLib.AlgebraicGeometry.quantumMul_comm`,
  `PaperLib.AlgebraicGeometry.poincarePairing_quantumMul_single`,
  `PaperLib.AlgebraicGeometry.poincarePairing_quantumMul_assoc`,
  `PaperLib.AlgebraicGeometry.quantumMul_assoc_iff_satisfiesWDVV`,
  `PaperLib.AlgebraicGeometry.quantumMul_assoc_iff_single`,
  `PaperLib.AlgebraicGeometry.quantumMul_left_id_iff_satisfiesFlatIdentity`,
  `PaperLib.AlgebraicGeometry.quantumMul_id_iff_satisfiesFlatIdentity`: commutativity, Frobenius
  invariance, and two-way WDVV associativity and flat-identity equivalences.
* `PaperLib.AlgebraicGeometry.QuantumCohomology`,
  `PaperLib.AlgebraicGeometry.QuantumCohomology.nontrivial`,
  `PaperLib.AlgebraicGeometry.gwFrobeniusFunctional`,
  `PaperLib.AlgebraicGeometry.isSymmetricFrobeniusFunctional_gwFrobeniusFunctional`: bundled
  quantum cohomology commutative algebra, nontriviality witness, and `TauCeti` symmetric Frobenius
  functional.
* `PaperLib.AlgebraicGeometry.nonAssocPrepotential`,
  `PaperLib.AlgebraicGeometry.not_satisfiesWDVV_nonAssocPrepotential`,
  `PaperLib.AlgebraicGeometry.not_assoc_quantumMul_nonAssocPrepotential`: explicit separating
  witness on `Fin 2` over `ℚ` failing WDVV and associativity.
-/

public section

open scoped BigOperators

namespace PaperLib.MvPowerSeries

section PartialDerivComm

variable {σ R : Type*} [CommSemiring R]

/-- Formal partial derivations on `MvPowerSeries σ R` commute pairwise over any commutative
semiring `R`. -/
theorem pderiv_comm (i j : σ) (f : _root_.MvPowerSeries σ R) :
    _root_.MvPowerSeries.pderiv i (_root_.MvPowerSeries.pderiv j f) =
      _root_.MvPowerSeries.pderiv j (_root_.MvPowerSeries.pderiv i f) := by
  classical
  ext n
  simp only [_root_.MvPowerSeries.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply,
    add_assoc, add_comm (Finsupp.single j 1) (Finsupp.single i 1)]
  by_cases hij : j = i
  · subst hij; rfl
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), add_zero, add_zero]; ring

end PartialDerivComm

end PaperLib.MvPowerSeries

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Third-Derivative Tensor and $S_3$-Permutation Symmetry -/

section ThirdDeriv

variable {B R : Type*} [CommSemiring R]

/-- The third formal partial derivative tensor
$C_{ijk}(\Phi) = \partial_i \partial_j \partial_k \Phi$ of `Φ`. -/
@[expose] noncomputable def gwThirdDeriv (Φ : MvPowerSeries B R) (i j k : B) :
    MvPowerSeries B R :=
  MvPowerSeries.pderiv i (MvPowerSeries.pderiv j (MvPowerSeries.pderiv k Φ))

/-- Definitional unfolding of `gwThirdDeriv` as three iterated formal partial derivations. -/
theorem gwThirdDeriv_def (Φ : MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv Φ i j k =
      MvPowerSeries.pderiv i (MvPowerSeries.pderiv j (MvPowerSeries.pderiv k Φ)) :=
  rfl

/-- The third formal partial derivative tensor of `0` vanishes identically. -/
@[simp]
theorem gwThirdDeriv_zero (i j k : B) :
    gwThirdDeriv (0 : MvPowerSeries B R) i j k = 0 := by simp [gwThirdDeriv_def]

/-- Additivity of `gwThirdDeriv` in the prepotential. -/
@[simp]
theorem gwThirdDeriv_add (Φ Ψ : MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv (Φ + Ψ) i j k = gwThirdDeriv Φ i j k + gwThirdDeriv Ψ i j k := by
  simp [gwThirdDeriv_def]

/-- Scalar homogeneity of `gwThirdDeriv` with respect to `R`. -/
@[simp]
theorem gwThirdDeriv_smul (c : R) (Φ : MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv (c • Φ) i j k = c • gwThirdDeriv Φ i j k := by simp [gwThirdDeriv_def]

/-- Constant power series have vanishing third formal partial derivatives. -/
@[simp]
theorem gwThirdDeriv_C (r : R) (i j k : B) :
    gwThirdDeriv (MvPowerSeries.C r : MvPowerSeries B R) i j k = 0 := by simp [gwThirdDeriv_def]

/-- Multiplying a prepotential by a constant series `MvPowerSeries.C r` commutes with
`gwThirdDeriv`. -/
@[simp]
theorem gwThirdDeriv_C_mul (r : R) (Φ : MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv (MvPowerSeries.C r * Φ) i j k = MvPowerSeries.C r * gwThirdDeriv Φ i j k := by
  rw [← MvPowerSeries.smul_eq_C_mul, gwThirdDeriv_smul, MvPowerSeries.smul_eq_C_mul]

/-- Finite-sum linearity of `gwThirdDeriv`. -/
theorem gwThirdDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv (∑ a ∈ s, f a) i j k = ∑ a ∈ s, gwThirdDeriv (f a) i j k := by
  simp [gwThirdDeriv_def]

/-- Swapping the first two indices leaves `gwThirdDeriv` invariant. -/
theorem gwThirdDeriv_comm_left (Φ : MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv Φ i j k = gwThirdDeriv Φ j i k := by
  rw [gwThirdDeriv_def, gwThirdDeriv_def, PaperLib.MvPowerSeries.pderiv_comm]

/-- Swapping the last two indices leaves `gwThirdDeriv` invariant. -/
theorem gwThirdDeriv_comm_right (Φ : MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv Φ i j k = gwThirdDeriv Φ i k j := by
  rw [gwThirdDeriv_def, gwThirdDeriv_def, PaperLib.MvPowerSeries.pderiv_comm j k]

/-- Swapping the outer two indices leaves `gwThirdDeriv` invariant. -/
theorem gwThirdDeriv_comm_outer (Φ : MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv Φ i j k = gwThirdDeriv Φ k j i := by
  rw [gwThirdDeriv_comm_left, gwThirdDeriv_comm_right, gwThirdDeriv_comm_left]

/-- Cyclic rotation of the three indices leaves `gwThirdDeriv` invariant. -/
theorem gwThirdDeriv_rotate (Φ : MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv Φ i j k = gwThirdDeriv Φ j k i := by
  rw [gwThirdDeriv_comm_left, gwThirdDeriv_comm_right]

/-- A formal power series `Φ` satisfies the flat-identity equation at `b₀ : B` with respect to
`η : Matrix B B R` if $C_{b_0 j k}(\Phi) = \eta_{j k}$ for all `j, k : B`. -/
@[expose] def SatisfiesFlatIdentity (Φ : MvPowerSeries B R) (η : Matrix B B R) (b₀ : B) : Prop :=
  ∀ j k : B, gwThirdDeriv Φ b₀ j k = MvPowerSeries.C (η j k)

/-- Unfolding `SatisfiesFlatIdentity Φ η b₀` as the family of flat-identity third-derivative
equations over all `j, k : B`. -/
@[grind =]
theorem satisfiesFlatIdentity_iff {Φ : MvPowerSeries B R} {η : Matrix B B R} {b₀ : B} :
    SatisfiesFlatIdentity Φ η b₀ ↔
      ∀ j k : B, gwThirdDeriv Φ b₀ j k = MvPowerSeries.C (η j k) :=
  Iff.rfl

private lemma pderiv_ite_zero (p : Prop) [Decidable p] (i : B) (f : MvPowerSeries B R) :
    MvPowerSeries.pderiv i (if p then f else 0) = if p then MvPowerSeries.pderiv i f else 0 := by
  split_ifs <;> simp

private lemma pderiv₂_X_mul_X [DecidableEq B] (a b x y : B) :
    MvPowerSeries.pderiv a (MvPowerSeries.pderiv b
      (MvPowerSeries.X x * MvPowerSeries.X y : MvPowerSeries B R)) =
      (if a = x ∧ b = y then 1 else 0) + (if a = y ∧ b = x then 1 else 0) := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul, MvPowerSeries.pderiv_X, Pi.single_apply,
    mul_ite, mul_one, mul_zero, map_add, pderiv_ite_zero,
    @eq_comm _ y b, @eq_comm _ x b, @eq_comm _ x a, @eq_comm _ y a]
  split_ifs <;> simp_all [add_comm]

private lemma ite_and_distrib {α : Type*} [AddZeroClass α]
    (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    [Decidable (q ∧ p)] [Decidable (r ∧ p)] (v : α) :
    (if p then ((if q then v else 0) + if r then v else 0) else 0) =
      (if q ∧ p then v else 0) + (if r ∧ p then v else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

/-- Third partial derivative of a cubic monomial `X i * X j * X k` as a sum over all six
permutations of `(i, j, k)`. -/
theorem gwThirdDeriv_X_mul_X_mul_X [DecidableEq B] (i j k a b c : B) :
    gwThirdDeriv (MvPowerSeries.X i * MvPowerSeries.X j * MvPowerSeries.X k : MvPowerSeries B R)
        a b c =
      (if a = i ∧ b = j ∧ c = k then 1 else 0) + (if a = j ∧ b = i ∧ c = k then 1 else 0) +
      (if a = i ∧ b = k ∧ c = j then 1 else 0) + (if a = k ∧ b = i ∧ c = j then 1 else 0) +
      (if a = j ∧ b = k ∧ c = i then 1 else 0) +
      (if a = k ∧ b = j ∧ c = i then 1 else 0) := by
  rw [gwThirdDeriv_def, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul, MvPowerSeries.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
    @eq_comm _ k c, @eq_comm _ j c, @eq_comm _ i c]
  have hmul : MvPowerSeries.X k *
      ((if c = j then (MvPowerSeries.X i : MvPowerSeries B R) else 0) +
        if c = i then MvPowerSeries.X j else 0) =
      (if c = j then MvPowerSeries.X i * MvPowerSeries.X k else 0) +
        if c = i then MvPowerSeries.X j * MvPowerSeries.X k else 0 := by split_ifs <;> ring
  rw [hmul, map_add, map_add, map_add, map_add, pderiv_ite_zero, pderiv_ite_zero, pderiv_ite_zero,
    pderiv_ite_zero, pderiv_ite_zero, pderiv_ite_zero, pderiv₂_X_mul_X, pderiv₂_X_mul_X,
    pderiv₂_X_mul_X, ite_and_distrib, ite_and_distrib, ite_and_distrib]
  simp only [and_assoc]; ring

end ThirdDeriv

section ThirdDerivRing

variable {B R : Type*} [CommRing R]

/-- Negation compatibility of `gwThirdDeriv`. -/
@[simp]
theorem gwThirdDeriv_neg (Φ : MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv (-Φ) i j k = -gwThirdDeriv Φ i j k := by simp [gwThirdDeriv_def]

/-- Subtraction compatibility of `gwThirdDeriv`. -/
@[simp]
theorem gwThirdDeriv_sub (Φ Ψ : MvPowerSeries B R) (i j k : B) :
    gwThirdDeriv (Φ - Ψ) i j k = gwThirdDeriv Φ i j k - gwThirdDeriv Ψ i j k := by
  simp [gwThirdDeriv_def]

end ThirdDerivRing

/-! ### 2. Poincaré Metric Pairings, Quantum Product, and WDVV Equivalences -/

section PoincarePairing

variable {B R : Type*} [Fintype B] [CommSemiring R]

/-- Scalar-extended `MvPowerSeries B R`-bilinear Poincaré pairing induced by `η : Matrix B B R`,
sending `(u, v)` to $\sum_{i, j \in B} \eta_{ij} u_i v_j$. -/
@[expose] noncomputable def poincarePairing (η : Matrix B B R) :
    (B → MvPowerSeries B R) →ₗ[MvPowerSeries B R]
      (B → MvPowerSeries B R) →ₗ[MvPowerSeries B R] MvPowerSeries B R :=
  LinearMap.mk₂ (MvPowerSeries B R)
    (fun u v ↦ ∑ i, ∑ j, MvPowerSeries.C (η i j) * u i * v j)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Coordinate-sum expansion of the scalar-extended bilinear pairing `poincarePairing η`. -/
@[grind =]
theorem poincarePairing_apply (η : Matrix B B R) (u v : B → MvPowerSeries B R) :
    poincarePairing η u v = ∑ i, ∑ j, MvPowerSeries.C (η i j) * u i * v j := rfl

/-- Symmetry of `η` implies symmetry of the scalar-extended bilinear pairing
`poincarePairing η`. -/
theorem poincarePairing_comm {η : Matrix B B R} (hη : η.IsSymm)
    (u v : B → MvPowerSeries B R) :
    poincarePairing η u v = poincarePairing η v u := by
  rw [poincarePairing_apply, poincarePairing_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : η j i = η i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hη i) j
  rw [hij]; ring

/-- Pairing a left basis vector `Pi.single i 1` against `v` extracts row `i` of `η`. -/
theorem poincarePairing_single_left [DecidableEq B]
    (η : Matrix B B R) (i : B) (v : B → MvPowerSeries B R) :
    poincarePairing η (Pi.single i 1) v = ∑ j, MvPowerSeries.C (η i j) * v j := by
  rw [poincarePairing_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro m _ hmi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hmi]

/-- Pairing `u` against a right basis vector `Pi.single j 1` extracts column `j` of `η`. -/
theorem poincarePairing_single_right [DecidableEq B]
    (η : Matrix B B R) (u : B → MvPowerSeries B R) (j : B) :
    poincarePairing η u (Pi.single j 1) = ∑ i, MvPowerSeries.C (η i j) * u i := by
  rw [poincarePairing_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]

/-- Pairing standard basis vectors `Pi.single i 1` and `Pi.single j 1` under `poincarePairing η`
recovers the constant series `MvPowerSeries.C (η i j)`. -/
@[simp]
theorem poincarePairing_single_single [DecidableEq B] (η : Matrix B B R) (i j : B) :
    poincarePairing η (Pi.single i 1) (Pi.single j 1) = MvPowerSeries.C (η i j) := by
  rw [poincarePairing_single_left, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]

end PoincarePairing

section QuantumProduct

variable {B R : Type*} [Fintype B] [DecidableEq B] [CommRing R]

/-- A square matrix `η : Matrix B B R` is a Poincaré metric matrix when it is symmetric and its
determinant is a unit in `R`. -/
@[expose] def IsPoincareMetric (η : Matrix B B R) : Prop := η.IsSymm ∧ IsUnit η.det

/-- `IsPoincareMetric η` holds if and only if `η` is symmetric with unit determinant. -/
@[grind =]
theorem isPoincareMetric_iff {η : Matrix B B R} :
    IsPoincareMetric η ↔ η.IsSymm ∧ IsUnit η.det := Iff.rfl

/-- A Poincaré metric matrix is symmetric. -/
theorem IsPoincareMetric.isSymm {η : Matrix B B R} (hη : IsPoincareMetric η) : η.IsSymm := hη.1

/-- A Poincaré metric matrix has invertible determinant. -/
theorem IsPoincareMetric.isUnit_det {η : Matrix B B R} (hη : IsPoincareMetric η) :
    IsUnit η.det := hη.2

/-- Right-multiplying a Poincaré metric matrix by its nonsingular inverse gives `1`. -/
theorem IsPoincareMetric.mul_nonsing_inv {η : Matrix B B R} (hη : IsPoincareMetric η) :
    η * η⁻¹ = 1 := Matrix.mul_nonsing_inv η hη.isUnit_det

/-- Left-multiplying a Poincaré metric matrix by its nonsingular inverse gives `1`. -/
theorem IsPoincareMetric.nonsing_inv_mul {η : Matrix B B R} (hη : IsPoincareMetric η) :
    η⁻¹ * η = 1 := Matrix.nonsing_inv_mul η hη.isUnit_det

/-- The nonsingular inverse of a Poincaré metric matrix is symmetric. -/
theorem IsPoincareMetric.isSymm_inv {η : Matrix B B R} (hη : IsPoincareMetric η) :
    η⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hη.isSymm.eq]

/-- The identity matrix `1 : Matrix B B R` is a Poincaré metric matrix. -/
theorem isPoincareMetric_one : IsPoincareMetric (1 : Matrix B B R) :=
  ⟨Matrix.isSymm_one, by rw [Matrix.det_one]; exact isUnit_one⟩

private lemma pi_eq_sum_single (u : B → MvPowerSeries B R) :
    u = ∑ i, u i • Pi.single i 1 := by
  refine funext fun m ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
  · simp
  · intro i _ hmi; simp [Pi.single_eq_of_ne hmi.symm]

omit [Fintype B] in
private lemma bilinear_eq_of_single [Finite B]
    {M : Type*} [AddCommMonoid M] [Module (MvPowerSeries B R) M]
    {L₁ L₂ : (B → MvPowerSeries B R) →ₗ[MvPowerSeries B R]
      (B → MvPowerSeries B R) →ₗ[MvPowerSeries B R] M}
    (h : ∀ i j : B, L₁ (Pi.single i 1) (Pi.single j 1) = L₂ (Pi.single i 1) (Pi.single j 1))
    (u v : B → MvPowerSeries B R) : L₁ u v = L₂ u v := by
  have := Fintype.ofFinite B
  have hv : ∀ i : B, L₁ (Pi.single i 1) v = L₂ (Pi.single i 1) v := fun i ↦ by
    rw [pi_eq_sum_single v, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, h i j]
  rw [pi_eq_sum_single u, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hv i]

omit [Fintype B] in
private lemma assoc_of_single [Finite B] {M : Type*} [AddCommMonoid M]
    [Module (MvPowerSeries B R) M]
    (P : (B → MvPowerSeries B R) →ₗ[MvPowerSeries B R]
      (B → MvPowerSeries B R) →ₗ[MvPowerSeries B R] (B → MvPowerSeries B R))
    (Q : (B → MvPowerSeries B R) →ₗ[MvPowerSeries B R]
      (B → MvPowerSeries B R) →ₗ[MvPowerSeries B R] M)
    (h : ∀ i j k : B, Q (P (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1) =
      Q (Pi.single i 1) (P (Pi.single j 1) (Pi.single k 1)))
    (u v w : B → MvPowerSeries B R) : Q (P u v) w = Q u (P v w) := by
  have := Fintype.ofFinite B
  have hw : ∀ i j : B, Q (P (Pi.single i 1) (Pi.single j 1)) w =
      Q (Pi.single i 1) (P (Pi.single j 1) w) := fun i j ↦ by
    rw [pi_eq_sum_single w, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, map_smul, h i j k]
  exact bilinear_eq_of_single (L₁ := LinearMap.mk₂ (MvPowerSeries B R)
      (fun a b ↦ Q (P a b) w) (by simp) (by simp) (by simp) (by simp))
    (L₂ := LinearMap.mk₂ (MvPowerSeries B R)
      (fun a b ↦ Q a (P b w)) (by simp) (by simp) (by simp) (by simp)) hw u v

/-- Left nondegeneracy of `poincarePairing η` under `IsPoincareMetric η`: if `⟨u, v⟩_η = 0`
for every `v`, then `u = 0`. -/
theorem poincarePairing_eq_zero_left {η : Matrix B B R} (hη : IsPoincareMetric η)
    {u : B → MvPowerSeries B R} (hu : ∀ v, poincarePairing η u v = 0) : u = 0 := by
  refine funext fun m ↦ ?_
  have hj : ∀ j, ∑ i, MvPowerSeries.C (η i j) * u i = 0 := fun j ↦ by
    have h1 := hu (Pi.single j 1); rwa [poincarePairing_single_right] at h1
  have hm : ∑ j, (∑ i, MvPowerSeries.C (η i j) * u i) * MvPowerSeries.C (η⁻¹ j m) = 0 := by
    simp [hj]
  have hexp :
      ∑ j, (∑ i, MvPowerSeries.C (η i j) * u i) * MvPowerSeries.C (η⁻¹ j m) = u m := by
    calc
      ∑ j, (∑ i, MvPowerSeries.C (η i j) * u i) * MvPowerSeries.C (η⁻¹ j m)
          = ∑ i, u i * ∑ j, MvPowerSeries.C (η i j * η⁻¹ j m) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
      _ = ∑ i, u i * MvPowerSeries.C ((η * η⁻¹) i m) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← map_sum, Matrix.mul_apply]
      _ = ∑ i, u i * MvPowerSeries.C ((1 : Matrix B B R) i m) := by rw [hη.mul_nonsing_inv]
      _ = u m := by
            rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
            · simp
            · intro i _ him; simp [Matrix.one_apply_ne him]
  rw [← hexp, hm]; rfl

/-- Right nondegeneracy of `poincarePairing η` under `IsPoincareMetric η`: if `⟨u, v⟩_η = 0`
for every `u`, then `v = 0`. -/
theorem poincarePairing_eq_zero_right {η : Matrix B B R} (hη : IsPoincareMetric η)
    {v : B → MvPowerSeries B R} (hv : ∀ u, poincarePairing η u v = 0) : v = 0 :=
  poincarePairing_eq_zero_left hη fun u ↦ by rw [poincarePairing_comm hη.isSymm, hv]

private lemma eq_of_forall_poincarePairing_single_right {η : Matrix B B R}
    (hη : IsPoincareMetric η) {x y : B → MvPowerSeries B R}
    (h : ∀ l : B, poincarePairing η x (Pi.single l 1) = poincarePairing η y (Pi.single l 1)) :
    x = y := by
  refine sub_eq_zero.mp (poincarePairing_eq_zero_left hη fun v ↦ ?_)
  rw [pi_eq_sum_single v, map_sum]
  exact Finset.sum_eq_zero fun l _ ↦ by
    rw [map_smul, map_sub, LinearMap.sub_apply, h l, sub_self, smul_zero]

/-- Quantum structure constants
$A^m_{ij}(\Phi, \eta) = \sum_{k \in B} C_{ijk}(\Phi) (\eta^{-1})_{km}$. -/
@[expose] noncomputable def gwStructureConst (Φ : MvPowerSeries B R) (η : Matrix B B R)
    (i j m : B) : MvPowerSeries B R :=
  ∑ k, gwThirdDeriv Φ i j k * MvPowerSeries.C (η⁻¹ k m)

/-- Definitional expansion of `gwStructureConst Φ η i j m` as a contraction with `η⁻¹`. -/
theorem gwStructureConst_def (Φ : MvPowerSeries B R) (η : Matrix B B R) (i j m : B) :
    gwStructureConst Φ η i j m =
      ∑ k, gwThirdDeriv Φ i j k * MvPowerSeries.C (η⁻¹ k m) := rfl

/-- Symmetry of the quantum structure constants in their lower two indices:
$A^m_{ij}(\Phi, \eta) = A^m_{ji}(\Phi, \eta)$. -/
theorem gwStructureConst_comm (Φ : MvPowerSeries B R) (η : Matrix B B R) (i j m : B) :
    gwStructureConst Φ η i j m = gwStructureConst Φ η j i m := by
  rw [gwStructureConst_def, gwStructureConst_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [gwThirdDeriv_comm_left]

/-- The `MvPowerSeries B R`-bilinear quantum multiplication $\star_{\Phi, \eta}$ on
`B → MvPowerSeries B R`, defined coordinatewise by
$(u \star_{\Phi, \eta} v)_m = \sum_{i, j \in B} u_i v_j A^m_{ij}(\Phi, \eta)$. -/
@[expose] noncomputable def quantumMul (Φ : MvPowerSeries B R) (η : Matrix B B R) :
    (B → MvPowerSeries B R) →ₗ[MvPowerSeries B R]
      (B → MvPowerSeries B R) →ₗ[MvPowerSeries B R] (B → MvPowerSeries B R) :=
  LinearMap.mk₂ (MvPowerSeries B R)
    (fun u v m ↦ ∑ i, ∑ j, u i * v j * gwStructureConst Φ η i j m)
    (fun u₁ u₂ v ↦ funext fun m ↦ by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ funext fun m ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun u v₁ v₂ ↦ funext fun m ↦ by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ funext fun m ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Definitional formula for `quantumMul Φ η u v` as a coordinate function. -/
theorem quantumMul_def (Φ : MvPowerSeries B R) (η : Matrix B B R)
    (u v : B → MvPowerSeries B R) :
    quantumMul Φ η u v = fun m ↦ ∑ i, ∑ j, u i * v j * gwStructureConst Φ η i j m := rfl

/-- Coordinate `m` of the quantum product `quantumMul Φ η u v`. -/
@[grind =]
theorem quantumMul_apply (Φ : MvPowerSeries B R) (η : Matrix B B R)
    (u v : B → MvPowerSeries B R) (m : B) :
    quantumMul Φ η u v m = ∑ i, ∑ j, u i * v j * gwStructureConst Φ η i j m := rfl

/-- The quantum product of standard basis vectors `Pi.single i 1` and `Pi.single j 1` has
coordinates `gwStructureConst Φ η i j`. -/
@[simp]
theorem quantumMul_single_single (Φ : MvPowerSeries B R) (η : Matrix B B R) (i j : B) :
    quantumMul Φ η (Pi.single i 1) (Pi.single j 1) = fun m ↦ gwStructureConst Φ η i j m := by
  refine funext fun m ↦ ?_
  rw [quantumMul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Pi.single_eq_of_ne hai]

/-- Quantum multiplication `quantumMul Φ η` is unconditionally commutative. -/
theorem quantumMul_comm (Φ : MvPowerSeries B R) (η : Matrix B B R)
    (u v : B → MvPowerSeries B R) :
    quantumMul Φ η u v = quantumMul Φ η v u := by
  refine funext fun m ↦ ?_
  rw [quantumMul_apply, quantumMul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gwStructureConst_comm Φ η j i m]; ring

/-- Associativity of `quantumMul Φ η` on all vectors is equivalent to associativity on standard
basis vectors `Pi.single i 1`. -/
theorem quantumMul_assoc_iff_single (Φ : MvPowerSeries B R) (η : Matrix B B R) :
    (∀ u v w : B → MvPowerSeries B R,
      quantumMul Φ η (quantumMul Φ η u v) w = quantumMul Φ η u (quantumMul Φ η v w)) ↔
    ∀ i j k : B,
      quantumMul Φ η (quantumMul Φ η (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1) =
        quantumMul Φ η (Pi.single i 1) (quantumMul Φ η (Pi.single j 1) (Pi.single k 1)) :=
  ⟨fun h i j k ↦ h (Pi.single i 1) (Pi.single j 1) (Pi.single k 1),
    fun h u v w ↦ assoc_of_single (quantumMul Φ η) (quantumMul Φ η) h u v w⟩

/-- Under `IsPoincareMetric η`, pairing `e_i ⋆ e_j` against `e_k` recovers
`gwThirdDeriv Φ i j k`. -/
theorem poincarePairing_quantumMul_single (Φ : MvPowerSeries B R) {η : Matrix B B R}
    (hη : IsPoincareMetric η) (i j k : B) :
    poincarePairing η (quantumMul Φ η (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1) =
      gwThirdDeriv Φ i j k := by
  rw [poincarePairing_single_right, quantumMul_single_single]
  simp_rw [gwStructureConst_def, Finset.mul_sum]; rw [Finset.sum_comm]
  calc
    ∑ p, ∑ m, MvPowerSeries.C (η m k) * (gwThirdDeriv Φ i j p * MvPowerSeries.C (η⁻¹ p m))
        = ∑ p, gwThirdDeriv Φ i j p * ∑ m, MvPowerSeries.C (η⁻¹ p m * η m k) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [map_mul]; ring
    _ = ∑ p, gwThirdDeriv Φ i j p * MvPowerSeries.C ((η⁻¹ * η) p k) :=
          Finset.sum_congr rfl fun p _ ↦ by rw [← map_sum, Matrix.mul_apply]
    _ = ∑ p, gwThirdDeriv Φ i j p * MvPowerSeries.C ((1 : Matrix B B R) p k) := by
          rw [hη.nonsing_inv_mul]
    _ = gwThirdDeriv Φ i j k := by
          rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
          · simp
          · intro p _ hpk; simp [Matrix.one_apply_ne hpk]

/-- Under `IsPoincareMetric η`, `poincarePairing η` is unconditionally Frobenius-invariant:
$\langle u \star v, w \rangle_\eta = \langle u, v \star w \rangle_\eta$. -/
theorem poincarePairing_quantumMul_assoc (Φ : MvPowerSeries B R) {η : Matrix B B R}
    (hη : IsPoincareMetric η) (u v w : B → MvPowerSeries B R) :
    poincarePairing η (quantumMul Φ η u v) w = poincarePairing η u (quantumMul Φ η v w) :=
  assoc_of_single (quantumMul Φ η) (poincarePairing η) (fun i j k ↦ by
    rw [poincarePairing_comm hη.isSymm (Pi.single i 1),
      poincarePairing_quantumMul_single Φ hη i j k,
      poincarePairing_quantumMul_single Φ hη j k i, gwThirdDeriv_rotate]) u v w

/-- A formal power series `Φ` satisfies the Witten–Dijkgraaf–Verlinde–Verlinde (WDVV)
equations with respect to `η` when for all `i, j, k, l : B`,
$\sum_{p, q} C_{ijp}(\Phi) (\eta^{-1})_{pq} C_{qkl}(\Phi) =
 \sum_{p, q} C_{jkp}(\Phi) (\eta^{-1})_{pq} C_{qil}(\Phi)$. -/
@[expose] def SatisfiesWDVV (Φ : MvPowerSeries B R) (η : Matrix B B R) : Prop :=
  ∀ i j k l : B,
    ∑ p, ∑ q, gwThirdDeriv Φ i j p * MvPowerSeries.C (η⁻¹ p q) * gwThirdDeriv Φ q k l =
      ∑ p, ∑ q, gwThirdDeriv Φ j k p * MvPowerSeries.C (η⁻¹ p q) * gwThirdDeriv Φ q i l

/-- Unfolding `SatisfiesWDVV Φ η` as the quadratic WDVV system over all index quadruples. -/
@[grind =]
theorem satisfiesWDVV_iff {Φ : MvPowerSeries B R} {η : Matrix B B R} :
    SatisfiesWDVV Φ η ↔ ∀ i j k l : B,
      ∑ p, ∑ q, gwThirdDeriv Φ i j p * MvPowerSeries.C (η⁻¹ p q) * gwThirdDeriv Φ q k l =
        ∑ p, ∑ q,
          gwThirdDeriv Φ j k p * MvPowerSeries.C (η⁻¹ p q) * gwThirdDeriv Φ q i l :=
  Iff.rfl

/-- The zero prepotential satisfies the WDVV equations for every matrix `η`. -/
theorem satisfiesWDVV_zero (η : Matrix B B R) : SatisfiesWDVV (0 : MvPowerSeries B R) η := by
  rw [satisfiesWDVV_iff]
  intro i j k l
  simp

private lemma poincarePairing_quantumMul_triple_single (Φ : MvPowerSeries B R) {η : Matrix B B R}
    (hη : IsPoincareMetric η) (i j k l : B) :
    poincarePairing η
        (quantumMul Φ η (quantumMul Φ η (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1))
        (Pi.single l 1) =
      ∑ p, ∑ q,
        gwThirdDeriv Φ i j p * MvPowerSeries.C (η⁻¹ p q) * gwThirdDeriv Φ q k l := by
  have hij : quantumMul Φ η (Pi.single i 1) (Pi.single j 1) =
      ∑ q, gwStructureConst Φ η i j q • Pi.single q 1 := by
    rw [quantumMul_single_single]
    exact pi_eq_sum_single (fun m ↦ gwStructureConst Φ η i j m)
  rw [hij, map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  calc
    ∑ q, poincarePairing η (quantumMul Φ η (gwStructureConst Φ η i j q • Pi.single q 1)
        (Pi.single k 1)) (Pi.single l 1)
        = ∑ q, gwStructureConst Φ η i j q * gwThirdDeriv Φ q k l :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
              poincarePairing_quantumMul_single Φ hη q k l]
    _ = ∑ q, ∑ p,
          gwThirdDeriv Φ i j p * MvPowerSeries.C (η⁻¹ p q) * gwThirdDeriv Φ q k l :=
          Finset.sum_congr rfl fun q _ ↦ by rw [gwStructureConst_def, Finset.sum_mul]
    _ = ∑ p, ∑ q,
          gwThirdDeriv Φ i j p * MvPowerSeries.C (η⁻¹ p q) * gwThirdDeriv Φ q k l :=
          Finset.sum_comm

/-- **Two-way WDVV associativity theorem**: under `IsPoincareMetric η`, the quantum product
`quantumMul Φ η` is associative on `B → MvPowerSeries B R` if and only if `Φ` satisfies the
WDVV equations with respect to `η`. -/
theorem quantumMul_assoc_iff_satisfiesWDVV (Φ : MvPowerSeries B R) {η : Matrix B B R}
    (hη : IsPoincareMetric η) :
    (∀ u v w : B → MvPowerSeries B R,
      quantumMul Φ η (quantumMul Φ η u v) w = quantumMul Φ η u (quantumMul Φ η v w)) ↔
      SatisfiesWDVV Φ η := by
  rw [quantumMul_assoc_iff_single, satisfiesWDVV_iff]
  constructor
  · intro hassoc i j k l
    have hpair :
        poincarePairing η
            (quantumMul Φ η (quantumMul Φ η (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1))
            (Pi.single l 1) =
          poincarePairing η
            (quantumMul Φ η (quantumMul Φ η (Pi.single j 1) (Pi.single k 1)) (Pi.single i 1))
            (Pi.single l 1) := by
      rw [hassoc i j k, quantumMul_comm Φ η (Pi.single i 1)]
    rwa [poincarePairing_quantumMul_triple_single Φ hη i j k l,
      poincarePairing_quantumMul_triple_single Φ hη j k i l] at hpair
  · intro hwdvv i j k
    refine eq_of_forall_poincarePairing_single_right hη fun l ↦ ?_
    rw [quantumMul_comm Φ η (Pi.single i 1) (quantumMul Φ η (Pi.single j 1) (Pi.single k 1)),
      poincarePairing_quantumMul_triple_single Φ hη i j k l,
      poincarePairing_quantumMul_triple_single Φ hη j k i l]
    exact hwdvv i j k l

/-- **Two-way flat-identity theorem (left identity)**: under `IsPoincareMetric η`, the standard
basis vector `Pi.single b₀ 1` is a left identity for `quantumMul Φ η` if and only if `Φ`
satisfies the flat-identity equation at `b₀`. -/
theorem quantumMul_left_id_iff_satisfiesFlatIdentity (Φ : MvPowerSeries B R) {η : Matrix B B R}
    (hη : IsPoincareMetric η) (b₀ : B) :
    (∀ u : B → MvPowerSeries B R, quantumMul Φ η (Pi.single b₀ 1) u = u) ↔
      SatisfiesFlatIdentity Φ η b₀ := by
  rw [satisfiesFlatIdentity_iff]
  constructor
  · intro hid j k
    rw [← poincarePairing_quantumMul_single Φ hη b₀ j k, hid (Pi.single j 1),
      poincarePairing_single_single]
  · intro hflat u
    have hsingle : ∀ j : B, quantumMul Φ η (Pi.single b₀ 1) (Pi.single j 1) = Pi.single j 1 :=
      fun j ↦ eq_of_forall_poincarePairing_single_right hη fun k ↦ by
        rw [poincarePairing_quantumMul_single Φ hη b₀ j k, hflat j k,
          poincarePairing_single_single]
    rw [pi_eq_sum_single u, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hsingle j]

/-- **Two-way flat-identity theorem (two-sided identity)**: under `IsPoincareMetric η`, the
standard basis vector `Pi.single b₀ 1` is a two-sided identity for `quantumMul Φ η` if and only
if `Φ` satisfies the flat-identity equation at `b₀`. -/
theorem quantumMul_id_iff_satisfiesFlatIdentity (Φ : MvPowerSeries B R) {η : Matrix B B R}
    (hη : IsPoincareMetric η) (b₀ : B) :
    (∀ u : B → MvPowerSeries B R,
      quantumMul Φ η (Pi.single b₀ 1) u = u ∧ quantumMul Φ η u (Pi.single b₀ 1) = u) ↔
      SatisfiesFlatIdentity Φ η b₀ := by
  rw [← quantumMul_left_id_iff_satisfiesFlatIdentity Φ hη b₀]
  exact ⟨fun h u ↦ (h u).1, fun h u ↦ ⟨h u, by rw [quantumMul_comm, h u]⟩⟩

end QuantumProduct

/-! ### 3. Bundled Quantum Cohomology Symmetric Frobenius Algebra -/

/-- Bundled algebra carrier for big quantum cohomology $(\mathcal{R}_B^B, \star_{\Phi, \eta})$
attached to `Φ : MvPowerSeries B R`, `η : Matrix B B R`, and `b₀ : B`. -/
@[ext]
structure QuantumCohomology {B R : Type*}
    (Φ : MvPowerSeries B R) (η : Matrix B B R) (b₀ : B) where
  /-- Wrap a coordinate vector `B → MvPowerSeries B R` in `QuantumCohomology Φ η b₀`. -/
  ofVec ::
  /-- Underlying coordinate vector `B → MvPowerSeries B R`. -/
  toVec : B → MvPowerSeries B R

namespace QuantumCohomology

section CarrierOps

variable {B R : Type*} [CommRing R] (Φ : MvPowerSeries B R) (η : Matrix B B R) (b₀ : B)

/-- Zero element of `QuantumCohomology Φ η b₀`. -/
instance instZero : Zero (QuantumCohomology Φ η b₀) := ⟨⟨0⟩⟩

/-- Multiplicative identity `e_{b₀}` of `QuantumCohomology Φ η b₀`. -/
noncomputable instance instOne [DecidableEq B] : One (QuantumCohomology Φ η b₀) :=
  ⟨⟨Pi.single b₀ 1⟩⟩

/-- Coordinatewise addition on `QuantumCohomology Φ η b₀`. -/
noncomputable instance instAdd : Add (QuantumCohomology Φ η b₀) :=
  ⟨fun u v ↦ ⟨u.toVec + v.toVec⟩⟩

/-- Coordinatewise negation on `QuantumCohomology Φ η b₀`. -/
noncomputable instance instNeg : Neg (QuantumCohomology Φ η b₀) :=
  ⟨fun u ↦ ⟨-u.toVec⟩⟩

/-- Coordinatewise subtraction on `QuantumCohomology Φ η b₀`. -/
noncomputable instance instSub : Sub (QuantumCohomology Φ η b₀) :=
  ⟨fun u v ↦ ⟨u.toVec - v.toVec⟩⟩

/-- Scalar multiplication by `MvPowerSeries B R` on `QuantumCohomology Φ η b₀`. -/
noncomputable instance instSMul : SMul (MvPowerSeries B R) (QuantumCohomology Φ η b₀) :=
  ⟨fun c u ↦ ⟨c • u.toVec⟩⟩

/-- The underlying coordinate vector of `0 : QuantumCohomology Φ η b₀` is `0`. -/
@[simp, grind =] theorem zero_toVec : (0 : QuantumCohomology Φ η b₀).toVec = 0 := rfl

/-- The underlying coordinate vector of `1 : QuantumCohomology Φ η b₀` is `Pi.single b₀ 1`. -/
@[simp, grind =]
theorem one_toVec [DecidableEq B] :
    (1 : QuantumCohomology Φ η b₀).toVec = Pi.single b₀ 1 := rfl

/-- The underlying coordinate vector of `u + v` is `u.toVec + v.toVec`. -/
@[simp, grind =]
theorem add_toVec (u v : QuantumCohomology Φ η b₀) : (u + v).toVec = u.toVec + v.toVec := rfl

/-- The underlying coordinate vector of `-u` is `-u.toVec`. -/
@[simp, grind =] theorem neg_toVec (u : QuantumCohomology Φ η b₀) : (-u).toVec = -u.toVec := rfl

/-- The underlying coordinate vector of `u - v` is `u.toVec - v.toVec`. -/
@[simp, grind =]
theorem sub_toVec (u v : QuantumCohomology Φ η b₀) : (u - v).toVec = u.toVec - v.toVec := rfl

/-- The underlying coordinate vector of `c • u` is `c • u.toVec`. -/
@[simp, grind =]
theorem smul_toVec (c : MvPowerSeries B R) (u : QuantumCohomology Φ η b₀) :
    (c • u).toVec = c • u.toVec := rfl

/-- `QuantumCohomology Φ η b₀` is nontrivial whenever `R` is nontrivial, witnessed by
`0 ≠ 1`. -/
theorem nontrivial [Nontrivial R] : Nontrivial (QuantumCohomology Φ η b₀) := by
  classical
  refine ⟨⟨0, 1, fun h ↦ zero_ne_one (α := R) ?_⟩⟩
  simpa [MvPowerSeries.constantCoeff_one] using
    congrArg MvPowerSeries.constantCoeff (congrFun (congrArg toVec h) b₀)

end CarrierOps

section RingInst

variable {B R : Type*} [Fintype B] [DecidableEq B] [CommRing R]
  (Φ : MvPowerSeries B R) (η : Matrix B B R) (b₀ : B)

/-- Quantum multiplication $\star_{\Phi, \eta}$ on `QuantumCohomology Φ η b₀`. -/
noncomputable instance instMul : Mul (QuantumCohomology Φ η b₀) :=
  ⟨fun u v ↦ ⟨quantumMul Φ η u.toVec v.toVec⟩⟩

/-- The underlying coordinate vector of `u * v` is `quantumMul Φ η u.toVec v.toVec`. -/
@[simp, grind =]
theorem mul_toVec (u v : QuantumCohomology Φ η b₀) :
    (u * v).toVec = quantumMul Φ η u.toVec v.toVec := rfl

/-- Under `IsPoincareMetric η`, `SatisfiesWDVV Φ η`, and `SatisfiesFlatIdentity Φ η b₀`,
`QuantumCohomology Φ η b₀` is a commutative ring with unit `ofVec (Pi.single b₀ 1)`. -/
noncomputable instance instCommRing
    [Fact (IsPoincareMetric η)] [Fact (SatisfiesWDVV Φ η)]
    [Fact (SatisfiesFlatIdentity Φ η b₀)] :
    CommRing (QuantumCohomology Φ η b₀) where
  add_assoc _ _ _ := QuantumCohomology.ext (add_assoc _ _ _)
  zero_add _ := QuantumCohomology.ext (zero_add _)
  add_zero _ := QuantumCohomology.ext (add_zero _)
  nsmul n u := ⟨n • u.toVec⟩
  nsmul_zero u := QuantumCohomology.ext (zero_smul ℕ u.toVec)
  nsmul_succ n u := QuantumCohomology.ext (succ_nsmul u.toVec n)
  zsmul n u := ⟨n • u.toVec⟩
  zsmul_zero' u := QuantumCohomology.ext (zero_smul ℤ u.toVec)
  zsmul_succ' n u := QuantumCohomology.ext (SubNegMonoid.zsmul_succ' n u.toVec)
  zsmul_neg' n u := QuantumCohomology.ext (SubNegMonoid.zsmul_neg' n u.toVec)
  neg_add_cancel _ := QuantumCohomology.ext (neg_add_cancel _)
  add_comm _ _ := QuantumCohomology.ext (add_comm _ _)
  sub_eq_add_neg _ _ := QuantumCohomology.ext (sub_eq_add_neg _ _)
  left_distrib u v w := by ext1; simp [map_add]
  right_distrib u v w := by ext1; simp [map_add]
  zero_mul u := by ext1; simp
  mul_zero u := by ext1; simp
  mul_assoc u v w := by
    ext1
    exact (quantumMul_assoc_iff_satisfiesWDVV Φ Fact.out).mpr Fact.out u.toVec v.toVec w.toVec
  one_mul u := by
    ext1; exact (quantumMul_left_id_iff_satisfiesFlatIdentity Φ Fact.out b₀).mpr Fact.out u.toVec
  mul_one u := by
    ext1; exact ((quantumMul_id_iff_satisfiesFlatIdentity Φ Fact.out b₀).mpr Fact.out u.toVec).2
  mul_comm u v := by ext1; exact quantumMul_comm Φ η u.toVec v.toVec

/-- `MvPowerSeries B R`-algebra structure on `QuantumCohomology Φ η b₀` sending `c` to
`c • 1`. -/
noncomputable instance instAlgebra
    [Fact (IsPoincareMetric η)] [Fact (SatisfiesWDVV Φ η)]
    [Fact (SatisfiesFlatIdentity Φ η b₀)] :
    Algebra (MvPowerSeries B R) (QuantumCohomology Φ η b₀) where
  algebraMap :=
    { toFun := fun c ↦ ⟨c • Pi.single b₀ 1⟩
      map_one' := by ext1; simp
      map_mul' := fun c d ↦ by
        ext1; simp only [mul_toVec]
        rw [LinearMap.map_smul₂, map_smul,
          (quantumMul_left_id_iff_satisfiesFlatIdentity Φ Fact.out b₀).mpr Fact.out, mul_smul]
      map_zero' := by ext1; simp
      map_add' := fun c d ↦ by ext1; simp [add_smul] }
  commutes' c u := by ext1; exact quantumMul_comm Φ η _ _
  smul_def' c u := by
    ext1; simp only [mul_toVec, smul_toVec, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [LinearMap.map_smul₂,
      (quantumMul_left_id_iff_satisfiesFlatIdentity Φ Fact.out b₀).mpr Fact.out]

/-- The underlying coordinate vector of `algebraMap (MvPowerSeries B R) _ c` is
`c • Pi.single b₀ 1`. -/
@[simp, grind =]
theorem algebraMap_toVec
    [Fact (IsPoincareMetric η)] [Fact (SatisfiesWDVV Φ η)]
    [Fact (SatisfiesFlatIdentity Φ η b₀)]
    (c : MvPowerSeries B R) :
    (algebraMap (MvPowerSeries B R) (QuantumCohomology Φ η b₀) c).toVec =
      c • Pi.single b₀ 1 := rfl

end RingInst

end QuantumCohomology

section QuantumFrobenius

variable {B R : Type*} [Fintype B] [DecidableEq B] [CommRing R]
  (Φ : MvPowerSeries B R) (η : Matrix B B R) (b₀ : B)
  [Fact (IsPoincareMetric η)] [Fact (SatisfiesWDVV Φ η)]
  [Fact (SatisfiesFlatIdentity Φ η b₀)]

/-- The Frobenius trace-like `MvPowerSeries B R`-linear functional
$\varphi_{b_0}(u) = \langle e_{b_0}, u \rangle_\eta$ on `QuantumCohomology Φ η b₀`. -/
@[expose] noncomputable def gwFrobeniusFunctional :
    QuantumCohomology Φ η b₀ →ₗ[MvPowerSeries B R] MvPowerSeries B R where
  toFun u := poincarePairing η (Pi.single b₀ 1) u.toVec
  map_add' u v := by rw [QuantumCohomology.add_toVec, map_add]
  map_smul' c u := by rw [QuantumCohomology.smul_toVec, map_smul, RingHom.id_apply]

/-- Evaluating `gwFrobeniusFunctional Φ η b₀` on `u` pairs `Pi.single b₀ 1` with `u.toVec`. -/
@[simp, grind =]
theorem gwFrobeniusFunctional_apply (u : QuantumCohomology Φ η b₀) :
    gwFrobeniusFunctional Φ η b₀ u = poincarePairing η (Pi.single b₀ 1) u.toVec := rfl

/-- Evaluating `gwFrobeniusFunctional` on a quantum product `u * v` recovers the Poincaré pairing
`poincarePairing η u.toVec v.toVec`. -/
@[simp high]
theorem gwFrobeniusFunctional_mul (u v : QuantumCohomology Φ η b₀) :
    gwFrobeniusFunctional Φ η b₀ (u * v) = poincarePairing η u.toVec v.toVec := by
  rw [gwFrobeniusFunctional_apply, QuantumCohomology.mul_toVec,
    ← poincarePairing_quantumMul_assoc Φ Fact.out,
    (quantumMul_left_id_iff_satisfiesFlatIdentity Φ Fact.out b₀).mpr Fact.out]

/-- Under `IsPoincareMetric η`, `SatisfiesWDVV Φ η`, and `SatisfiesFlatIdentity Φ η b₀`,
`gwFrobeniusFunctional Φ η b₀` is a symmetric Frobenius functional on
`QuantumCohomology Φ η b₀`. -/
theorem isSymmetricFrobeniusFunctional_gwFrobeniusFunctional :
    (gwFrobeniusFunctional Φ η b₀).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun u hu ↦ QuantumCohomology.ext <| poincarePairing_eq_zero_left Fact.out fun v ↦ by
        have hv := hu ⟨v⟩; rwa [gwFrobeniusFunctional_mul] at hv,
      fun v hv ↦ QuantumCohomology.ext <| poincarePairing_eq_zero_right Fact.out fun u ↦ by
        have hu := hv ⟨u⟩; rwa [gwFrobeniusFunctional_mul] at hu⟩
  apply_mul_comm u v := by rw [mul_comm]

end QuantumFrobenius

/-! ### 4. Explicit Non-WDVV Witness on `Fin 2` over `ℚ` -/

section NonAssocWitness

/-- Explicit `[Nontrivial]` prepotential witness $\Phi(t_0, t_1) = t_0^2 t_1$ on `Fin 2` over `ℚ`
failing the WDVV equations with respect to the identity Poincaré metric
`1 : Matrix (Fin 2) (Fin 2) ℚ`. -/
@[expose] noncomputable def nonAssocPrepotential : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.X (0 : Fin 2) ^ 2 * MvPowerSeries.X (1 : Fin 2)

/-- Definitional formula for `nonAssocPrepotential` as `X 0 ^ 2 * X 1`. -/
theorem nonAssocPrepotential_def :
    nonAssocPrepotential =
      MvPowerSeries.X (0 : Fin 2) ^ 2 * MvPowerSeries.X (1 : Fin 2) := rfl

/-- The cubic series `nonAssocPrepotential` ($t_0^2 t_1$) violates `SatisfiesWDVV` with respect to
`1 : Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem not_satisfiesWDVV_nonAssocPrepotential :
    ¬ SatisfiesWDVV nonAssocPrepotential (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have hx : nonAssocPrepotential =
      MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    rw [nonAssocPrepotential_def]; ring
  have hc : ∀ i j k : Fin 2, MvPowerSeries.constantCoeff
      (gwThirdDeriv nonAssocPrepotential i j k) =
      if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 0)
        then 2 else 0 := fun i j k ↦ by
    rw [hx, gwThirdDeriv_X_mul_X_mul_X]
    fin_cases i <;> fin_cases j <;> fin_cases k
    · simp
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, and_self, true_or, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, and_false, add_zero,
        map_add, map_one]
      norm_num
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, and_self, true_or, or_true, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, and_false, add_zero,
        zero_add, map_add, map_one]
      norm_num
    · simp
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, and_self, or_true, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, and_false, add_zero,
        zero_add, map_add, map_one]
      norm_num
    · simp
    · simp
    · simp
  intro h
  have h0011 := congrArg MvPowerSeries.constantCoeff (h 0 0 1 1)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h0011
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simp only [Fin.isValue, inv_one, Matrix.one_apply, map_add, map_mul,
    MvPowerSeries.constantCoeff_C, hc, hne, hne.symm, and_self, and_false, false_and,
    or_false, false_or, ↓reduceIte] at h0011
  norm_num at h0011

/-- Consequently, `quantumMul nonAssocPrepotential 1` is not associative on `Fin 2` over `ℚ`. -/
theorem not_assoc_quantumMul_nonAssocPrepotential :
    ¬ ∀ u v w : Fin 2 → MvPowerSeries (Fin 2) ℚ,
      quantumMul nonAssocPrepotential (1 : Matrix (Fin 2) (Fin 2) ℚ)
        (quantumMul nonAssocPrepotential (1 : Matrix (Fin 2) (Fin 2) ℚ) u v) w =
      quantumMul nonAssocPrepotential (1 : Matrix (Fin 2) (Fin 2) ℚ) u
        (quantumMul nonAssocPrepotential (1 : Matrix (Fin 2) (Fin 2) ℚ) v w) := by
  rw [quantumMul_assoc_iff_satisfiesWDVV _ isPoincareMetric_one]
  exact not_satisfiesWDVV_nonAssocPrepotential

end NonAssocWitness

end PaperLib.AlgebraicGeometry
