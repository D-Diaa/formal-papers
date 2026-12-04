module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Grading, Exactness, and Twisted Functoriality of Adams Weight Spaces

This module develops the multiplicative, bilinear, homological, and Gysin-twisted compatibility
properties of Adams weight eigenspaces on algebras and modules over commutative rings, following
C. Kratzer (1980, §5) and C. Soulé (1985, §§1.4–1.5 and §2).

## Main declarations

* `AdamsAlgebraAction`, `algWeightSpace`, `weightZeroSubalgebra`, `mul_mem_algWeightSpace_add`,
  `instSetLikeGradedMonoidAlgWeightSpace`: multiplicative Adams actions on `R`-algebras, the
  weight-zero subalgebra `A^{(0)}`, and the grading law `A^{(i)} · A^{(j)} ⊆ A^{(i + j)}`.
* `AdamsModuleAction`, `modWeightSpace`, `AdamsBilinearHom`, `cauchyWeightComponent`,
  `bilin_eq_sum_cauchyWeightComponent`, `psi_bilin_eq_sum_pow_smul_cauchy`: Adams module actions,
  equivariant bilinear pairings, and Cauchy convolution of polynomial Adams expansions.
* `AdamsLinearHom`, `AdamsProjectorFamily`, `AdamsLinearHom.map_proj`,
  `exact_weightEigenspace_of_exact`, `gradedAlgebraOfProjectorFamily`: automatic projector
  commutation, exactness preservation on every weight eigenspace, and `GradedAlgebra` promotion.
* `AdamsTwistedHom`, `AdamsTwistedHom.map_mem_modWeightSpace_of_isUnit`,
  `AdamsTwistedHom.map_mem_modWeightSpace_torsionFree`,
  `AdamsTwistedHom.eq_zero_of_mem_modWeightSpace_lt`: Soulé's codimension-`d` twisted covariance
  shifting weight `j + d` into weight `j` and annihilating weights `< d`.
* `polyAdamsAction`, `polyGradedAlgebra`, `TruncatedChernAlgebra`, `truncatedChernGradedAlgebra`,
  `truncatedExp_mul`, `psi_unipotentExpClass_eq_pow`: concrete `GradedAlgebra` witnesses on
  `R[X]` and `ℚ[z] / (z^{N+1})` with the unipotent Adams power law `ψ^k(exp_N(z)) = exp_N(z)^k`.
* `nonMulAdamsAction_violates_gradedMul`, `parityLattice_not_mem_sup_weights`,
  `parityLattice_exact_fails_weight_one_exactness`: sharpness counterexamples over `ℤ`.

## References

* C. Kratzer, *λ-structure en K-théorie algébrique*, Comment. Math. Helv. 55 (1980), 233–254.
* C. Soulé, *Opérations en K-théorie algébrique*, Canad. J. Math. 37 (1985), 488–550.
-/

public section

open DirectSum Polynomial

namespace PaperLib.KTheory.AdamsProjector.GradedAlgebraCompat

/-! ### 1. Multiplicative Adams Actions on Algebras and Graded Monoid Structure -/

section AlgebraAction

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- A multiplicative Adams action on an `R`-algebra `A`: a family of `R`-algebra endomorphisms
`ψ^k : A →ₐ[R] A` satisfying `ψ^1 = id` and `(ψ^k) ∘ (ψ^m) = ψ^{k * m}` for all `k, m ≥ 1`. -/
@[ext]
structure AdamsAlgebraAction where
  /-- The `k`-th Adams algebra endomorphism `ψ^k : A →ₐ[R] A`. -/
  psi : ℕ → (A →ₐ[R] A)
  /-- Normalization `ψ^1 = id`. -/
  psi_one : psi 1 = AlgHom.id R A
  /-- Multiplicative semigroup composition law `(ψ^k) ∘ (ψ^m) = ψ^{k * m}` for `k, m ≥ 1`. -/
  psi_mul : ∀ {k m : ℕ}, 1 ≤ k → 1 ≤ m → (psi k).comp (psi m) = psi (k * m)

variable {R A}

@[simp]
theorem AdamsAlgebraAction.psi_one_apply (act : AdamsAlgebraAction R A) (x : A) :
    act.psi 1 x = x := by
  rw [act.psi_one]
  rfl

/-- Pointwise composition formula `ψ^k(ψ^m(x)) = ψ^{k * m}(x)` for `k, m ≥ 1`. -/
theorem AdamsAlgebraAction.psi_comp_apply (act : AdamsAlgebraAction R A) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (x : A) :
    act.psi k (act.psi m x) = act.psi (k * m) x :=
  AlgHom.congr_fun (act.psi_mul hk hm) x

/-- Any two positive-index Adams algebra operations `ψ^k` and `ψ^m` commute pointwise. -/
theorem AdamsAlgebraAction.psi_comm_apply (act : AdamsAlgebraAction R A) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (x : A) :
    act.psi k (act.psi m x) = act.psi m (act.psi k x) := by
  rw [act.psi_comp_apply hk hm, act.psi_comp_apply hm hk, Nat.mul_comm]

/-- Every Adams algebra operation fixes scalars in the image of `algebraMap R A`. -/
theorem AdamsAlgebraAction.psi_algebraMap (act : AdamsAlgebraAction R A) (k : ℕ) (r : R) :
    act.psi k (algebraMap R A r) = algebraMap R A r :=
  (act.psi k).commutes r

/-- The `j`-th Adams weight eigenspace submodule `A^{(j)} = {x : A | ∀ k ≥ 1, ψ^k(x) = k^j • x}`. -/
@[expose]
def algWeightSpace (act : AdamsAlgebraAction R A) (j : ℕ) : Submodule R A where
  carrier := {x : A | ∀ k : ℕ, 1 ≤ k → act.psi k x = (k : R) ^ j • x}
  add_mem' {x y} hx hy k hk := by rw [map_add, hx k hk, hy k hk, smul_add]
  zero_mem' k _ := by rw [map_zero, smul_zero]
  smul_mem' r x hx k hk := by rw [AlgHom.map_smul_of_tower, hx k hk, smul_comm]

/-- Membership characterization for `algWeightSpace`. -/
theorem mem_algWeightSpace_iff (act : AdamsAlgebraAction R A) (j : ℕ) (x : A) :
    x ∈ algWeightSpace act j ↔ ∀ k : ℕ, 1 ≤ k → act.psi k x = (k : R) ^ j • x := by
  exact Iff.rfl

/-- Equivalent characterization of `algWeightSpace` via natural-number power casts. -/
theorem mem_algWeightSpace_natCast_iff (act : AdamsAlgebraAction R A) (j : ℕ) (x : A) :
    x ∈ algWeightSpace act j ↔ ∀ k : ℕ, 1 ≤ k → act.psi k x = ((k ^ j : ℕ) : R) • x := by
  simp only [mem_algWeightSpace_iff, Nat.cast_pow]

/-- The multiplicative identity `1 : A` has Adams weight `0`. -/
theorem one_mem_algWeightSpace_zero (act : AdamsAlgebraAction R A) :
    (1 : A) ∈ algWeightSpace act 0 := by
  intro k _
  rw [map_one, pow_zero, one_smul]

/-- Every scalar `algebraMap R A r` lies in the Adams weight-`0` submodule `A^{(0)}`. -/
theorem algebraMap_mem_algWeightSpace_zero (act : AdamsAlgebraAction R A) (r : R) :
    algebraMap R A r ∈ algWeightSpace act 0 := by
  intro k _
  rw [act.psi_algebraMap, pow_zero, one_smul]

/-- Multiplicative grading law for Adams weight eigenspaces on algebras: if `x ∈ A^{(i)}` and
`y ∈ A^{(j)}`, then `x * y ∈ A^{(i + j)}`. -/
theorem mul_mem_algWeightSpace_add (act : AdamsAlgebraAction R A) {i j : ℕ} {x y : A}
    (hx : x ∈ algWeightSpace act i) (hy : y ∈ algWeightSpace act j) :
    x * y ∈ algWeightSpace act (i + j) := by
  intro k hk
  rw [map_mul, hx k hk, hy k hk, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    ← pow_add]

/-- The Adams weight-`0` fixed-point `R`-subalgebra `A^{(0)} = {x : A | ∀ k ≥ 1, ψ^k(x) = x}`. -/
def weightZeroSubalgebra (act : AdamsAlgebraAction R A) : Subalgebra R A where
  carrier := algWeightSpace act 0
  mul_mem' hx hy := by simpa using mul_mem_algWeightSpace_add act hx hy
  one_mem' := one_mem_algWeightSpace_zero act
  add_mem' hx hy := (algWeightSpace act 0).add_mem hx hy
  zero_mem' := (algWeightSpace act 0).zero_mem
  algebraMap_mem' r := algebraMap_mem_algWeightSpace_zero act r

/-- Membership characterization for `weightZeroSubalgebra`. -/
theorem mem_weightZeroSubalgebra_iff (act : AdamsAlgebraAction R A) (x : A) :
    x ∈ weightZeroSubalgebra act ↔ ∀ k : ℕ, 1 ≤ k → act.psi k x = x := by
  change x ∈ algWeightSpace act 0 ↔ _
  simp only [mem_algWeightSpace_iff, pow_zero, one_smul]

@[simp]
theorem weightZeroSubalgebra_toSubmodule (act : AdamsAlgebraAction R A) :
    (weightZeroSubalgebra act).toSubmodule = algWeightSpace act 0 := by
  rfl

/-- Powers of a weight-`j` element `x ∈ A^{(j)}` lie in `A^{(n * j)}`. -/
theorem pow_mem_algWeightSpace_mul (act : AdamsAlgebraAction R A) {j : ℕ} {x : A}
    (hx : x ∈ algWeightSpace act j) (n : ℕ) :
    x ^ n ∈ algWeightSpace act (n * j) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    exact one_mem_algWeightSpace_zero act
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_algWeightSpace_add act ih hx

/-- Scoped `SetLike.GradedOne` instance placing `1 : A` in Adams weight `0`. -/
scoped instance instSetLikeGradedOneAlgWeightSpace (act : AdamsAlgebraAction R A) :
    SetLike.GradedOne (algWeightSpace act) where
  one_mem := one_mem_algWeightSpace_zero act

/-- Scoped `SetLike.GradedMul` instance expressing `A^{(i)} · A^{(j)} ⊆ A^{(i + j)}`. -/
scoped instance instSetLikeGradedMulAlgWeightSpace (act : AdamsAlgebraAction R A) :
    SetLike.GradedMul (algWeightSpace act) where
  mul_mem {_ _ _ _} hx hy := mul_mem_algWeightSpace_add act hx hy

/-- Scoped `SetLike.GradedMonoid` structure on `algWeightSpace act : ℕ → Submodule R A`. -/
scoped instance instSetLikeGradedMonoidAlgWeightSpace (act : AdamsAlgebraAction R A) :
    SetLike.GradedMonoid (algWeightSpace act) where
  one_mem := one_mem_algWeightSpace_zero act
  mul_mem {_ _ _ _} hx hy := mul_mem_algWeightSpace_add act hx hy

end AlgebraAction

section CommAlgebraProd

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Finite products of homogeneous Adams weight elements have summed Adams weights. -/
theorem finsetProd_mem_algWeightSpace_sum (act : AdamsAlgebraAction R A) {ι : Type*}
    (s : Finset ι) (f : ι → A) (w : ι → ℕ)
    (hf : ∀ α ∈ s, f α ∈ algWeightSpace act (w α)) :
    (∏ α ∈ s, f α) ∈ algWeightSpace act (∑ α ∈ s, w α) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_algWeightSpace_zero act
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine mul_mem_algWeightSpace_add act (hf a (Finset.mem_insert_self a s)) ?_
    exact ih fun α hα ↦ hf α (Finset.mem_insert_of_mem hα)

end CommAlgebraProd

/-! ### 2. Adams Module Actions, Equivariant Bilinear Pairings, and Cauchy Convolution -/

section ModuleAction

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-linear Adams action on an `R`-module `M`: a family of `R`-linear endomorphisms
`ψ^k : M →ₗ[R] M` satisfying `ψ^1 = id` and `(ψ^k) ∘ (ψ^m) = ψ^{k * m}` for all `k, m ≥ 1`. -/
@[ext]
structure AdamsModuleAction where
  /-- The `k`-th Adams linear endomorphism `ψ^k : M →ₗ[R] M`. -/
  psi : ℕ → (M →ₗ[R] M)
  /-- Normalization `ψ^1 = id`. -/
  psi_one : psi 1 = LinearMap.id
  /-- Multiplicative semigroup composition law `(ψ^k) ∘ (ψ^m) = ψ^{k * m}` for `k, m ≥ 1`. -/
  psi_mul : ∀ {k m : ℕ}, 1 ≤ k → 1 ≤ m → (psi k).comp (psi m) = psi (k * m)

variable {R M}

@[simp]
theorem AdamsModuleAction.psi_one_apply (act : AdamsModuleAction R M) (x : M) :
    act.psi 1 x = x := by
  rw [act.psi_one]
  rfl

/-- Pointwise semigroup composition `ψ^k(ψ^m(x)) = ψ^{k * m}(x)` on an Adams module. -/
theorem AdamsModuleAction.psi_comp_apply (act : AdamsModuleAction R M) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (x : M) :
    act.psi k (act.psi m x) = act.psi (k * m) x :=
  LinearMap.congr_fun (act.psi_mul hk hm) x

/-- Commutativity of positive-index Adams module operations `ψ^k` and `ψ^m`. -/
theorem AdamsModuleAction.psi_comm_apply (act : AdamsModuleAction R M) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (x : M) :
    act.psi k (act.psi m x) = act.psi m (act.psi k x) := by
  rw [act.psi_comp_apply hk hm, act.psi_comp_apply hm hk, Nat.mul_comm]

/-- The `j`-th Adams weight eigenspace submodule `M^{(j)} = {x : M | ∀ k ≥ 1, ψ^k(x) = k^j • x}`. -/
@[expose]
def modWeightSpace (act : AdamsModuleAction R M) (j : ℕ) : Submodule R M where
  carrier := {x : M | ∀ k : ℕ, 1 ≤ k → act.psi k x = (k : R) ^ j • x}
  add_mem' {x y} hx hy k hk := by rw [map_add, hx k hk, hy k hk, smul_add]
  zero_mem' k _ := by rw [map_zero, smul_zero]
  smul_mem' r x hx k hk := by rw [map_smul, hx k hk, smul_comm]

/-- Membership characterization for `modWeightSpace`. -/
theorem mem_modWeightSpace_iff (act : AdamsModuleAction R M) (j : ℕ) (x : M) :
    x ∈ modWeightSpace act j ↔ ∀ k : ℕ, 1 ≤ k → act.psi k x = (k : R) ^ j • x := by
  exact Iff.rfl

/-- Underlying `AdamsModuleAction` of an `AdamsAlgebraAction` forgetting multiplicativity. -/
@[expose]
def AdamsAlgebraAction.toModuleAction {A : Type*} [Semiring A] [Algebra R A]
    (act : AdamsAlgebraAction R A) : AdamsModuleAction R A where
  psi k := (act.psi k).toLinearMap
  psi_one := by
    ext
    simp
  psi_mul {_ _} hk hm := by
    ext x
    exact act.psi_comp_apply hk hm x

@[simp]
theorem AdamsAlgebraAction.toModuleAction_psi_apply {A : Type*} [Semiring A] [Algebra R A]
    (act : AdamsAlgebraAction R A) (k : ℕ) (x : A) :
    act.toModuleAction.psi k x = act.psi k x := by
  rfl

/-- Definitional identification of `algWeightSpace` with `modWeightSpace` on `toModuleAction`. -/
theorem algWeightSpace_eq_modWeightSpace {A : Type*} [Semiring A] [Algebra R A]
    (act : AdamsAlgebraAction R A) (j : ℕ) :
    algWeightSpace act j = modWeightSpace act.toModuleAction j := by
  rfl

end ModuleAction

section BilinearPairing

variable {R M₁ M₂ M₃ : Type*} [CommSemiring R]
variable [AddCommMonoid M₁] [Module R M₁]
variable [AddCommMonoid M₂] [Module R M₂]
variable [AddCommMonoid M₃] [Module R M₃]

/-- An Adams-equivariant `R`-bilinear pairing `B : M₁ →ₗ[R] M₂ →ₗ[R] M₃` satisfying
`ψ^k_{M₃}(B x y) = B (ψ^k_{M₁} x) (ψ^k_{M₂} y)` for all `k ≥ 1` (Soulé 1985, §1.5). -/
@[ext]
structure AdamsBilinearHom (act₁ : AdamsModuleAction R M₁) (act₂ : AdamsModuleAction R M₂)
    (act₃ : AdamsModuleAction R M₃) where
  /-- Underlying `R`-bilinear map `M₁ →ₗ[R] M₂ →ₗ[R] M₃`. -/
  toBilin : M₁ →ₗ[R] M₂ →ₗ[R] M₃
  /-- Multiplicative equivariance `ψ^k(B x y) = B (ψ^k x) (ψ^k y)` for all `k ≥ 1`. -/
  map_psi : ∀ {k : ℕ}, 1 ≤ k → ∀ (x : M₁) (y : M₂),
    act₃.psi k (toBilin x y) = toBilin (act₁.psi k x) (act₂.psi k y)

/-- Algebra multiplication `LinearMap.mul R A` packaged as an `AdamsBilinearHom`. -/
@[expose]
def AdamsAlgebraAction.mulBilinearHom {A : Type*} [Semiring A] [Algebra R A]
    (act : AdamsAlgebraAction R A) :
    AdamsBilinearHom act.toModuleAction act.toModuleAction act.toModuleAction where
  toBilin := LinearMap.mul R A
  map_psi _ x y := map_mul (act.psi _) x y

@[simp]
theorem AdamsAlgebraAction.mulBilinearHom_apply {A : Type*} [Semiring A] [Algebra R A]
    (act : AdamsAlgebraAction R A) (x y : A) :
    act.mulBilinearHom.toBilin x y = x * y := by
  rfl

variable {act₁ : AdamsModuleAction R M₁} {act₂ : AdamsModuleAction R M₂}
variable {act₃ : AdamsModuleAction R M₃}

/-- Bilinear weight additivity: `B` maps `M₁^{(i)} × M₂^{(j)}` into `M₃^{(i + j)}`. -/
theorem AdamsBilinearHom.map_mem_modWeightSpace_add (B : AdamsBilinearHom act₁ act₂ act₃)
    {i j : ℕ} {x : M₁} {y : M₂}
    (hx : x ∈ modWeightSpace act₁ i) (hy : y ∈ modWeightSpace act₂ j) :
    B.toBilin x y ∈ modWeightSpace act₃ (i + j) := by
  intro k hk
  rw [B.map_psi hk x y, hx k hk, hy k hk, LinearMap.map_smul₂, map_smul, smul_smul, ← pow_add]

/-- The weight-`w` Cauchy convolution component `∑_{i + j = w, i ≤ N₁, j ≤ N₂} B(x_i, y_j)`. -/
def cauchyWeightComponent (B : AdamsBilinearHom act₁ act₂ act₃)
    (N₁ N₂ : ℕ) (xComp : ℕ → M₁) (yComp : ℕ → M₂) (w : ℕ) : M₃ :=
  ∑ p ∈ (Finset.antidiagonal w).filter (fun p ↦ p.1 ≤ N₁ ∧ p.2 ≤ N₂),
    B.toBilin (xComp p.1) (yComp p.2)

private lemma filter_product_range_eq_filter_antidiagonal (N₁ N₂ w : ℕ) :
    (Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)).filter (fun p ↦ p.1 + p.2 = w) =
      (Finset.antidiagonal w).filter (fun p ↦ p.1 ≤ N₁ ∧ p.2 ≤ N₂) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
  omega

/-- Above total degree `N₁ + N₂`, every Cauchy weight component vanishes identically. -/
theorem cauchyWeightComponent_eq_zero_of_gt (B : AdamsBilinearHom act₁ act₂ act₃)
    (N₁ N₂ : ℕ) (xComp : ℕ → M₁) (yComp : ℕ → M₂) {w : ℕ} (hw : N₁ + N₂ < w) :
    cauchyWeightComponent B N₁ N₂ xComp yComp w = 0 := by
  unfold cauchyWeightComponent
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
  omega

/-- Each Cauchy convolution component lies in the homogeneous submodule `M₃^{(w)}`. -/
theorem cauchyWeightComponent_mem_modWeightSpace (B : AdamsBilinearHom act₁ act₂ act₃)
    (N₁ N₂ : ℕ) (xComp : ℕ → M₁) (yComp : ℕ → M₂)
    (hx : ∀ i ≤ N₁, xComp i ∈ modWeightSpace act₁ i)
    (hy : ∀ j ≤ N₂, yComp j ∈ modWeightSpace act₂ j) (w : ℕ) :
    cauchyWeightComponent B N₁ N₂ xComp yComp w ∈ modWeightSpace act₃ w := by
  unfold cauchyWeightComponent
  refine Submodule.sum_mem (modWeightSpace act₃ w) fun p hp ↦ ?_
  rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
  rw [← hp.1]
  exact B.map_mem_modWeightSpace_add (hx p.1 hp.2.1) (hy p.2 hp.2.2)

/-- Cauchy convolution identity: if `x = ∑_{i=0}^{N₁} x_i` and `y = ∑_{j=0}^{N₂} y_j`, then
`B(x, y) = ∑_{w=0}^{N₁ + N₂} cauchyWeightComponent B N₁ N₂ xComp yComp w`. -/
theorem bilin_eq_sum_cauchyWeightComponent (B : AdamsBilinearHom act₁ act₂ act₃)
    {N₁ N₂ : ℕ} {x : M₁} {y : M₂} (xComp : ℕ → M₁) (yComp : ℕ → M₂)
    (hx_sum : x = ∑ i ∈ Finset.range (N₁ + 1), xComp i)
    (hy_sum : y = ∑ j ∈ Finset.range (N₂ + 1), yComp j) :
    B.toBilin x y =
      ∑ w ∈ Finset.range (N₁ + N₂ + 1), cauchyWeightComponent B N₁ N₂ xComp yComp w := by
  rw [hx_sum, hy_sum, LinearMap.map_sum₂]
  simp_rw [map_sum]
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
      p.1 + p.2 ∈ Finset.range (N₁ + N₂ + 1) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  unfold cauchyWeightComponent
  rw [filter_product_range_eq_filter_antidiagonal]

/-- Polynomial Adams expansion `ψ^k(B x y) = ∑_{w=0}^{N₁ + N₂} k^w • z_w` for `k ≥ 1`. -/
theorem psi_bilin_eq_sum_pow_smul_cauchy (B : AdamsBilinearHom act₁ act₂ act₃)
    {N₁ N₂ : ℕ} {x : M₁} {y : M₂} (xComp : ℕ → M₁) (yComp : ℕ → M₂)
    (hx_sum : x = ∑ i ∈ Finset.range (N₁ + 1), xComp i)
    (hy_sum : y = ∑ j ∈ Finset.range (N₂ + 1), yComp j)
    (hx_wt : ∀ i ≤ N₁, xComp i ∈ modWeightSpace act₁ i)
    (hy_wt : ∀ j ≤ N₂, yComp j ∈ modWeightSpace act₂ j) {k : ℕ} (hk : 1 ≤ k) :
    act₃.psi k (B.toBilin x y) =
      ∑ w ∈ Finset.range (N₁ + N₂ + 1),
        (k : R) ^ w • cauchyWeightComponent B N₁ N₂ xComp yComp w := by
  rw [bilin_eq_sum_cauchyWeightComponent B xComp yComp hx_sum hy_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦
    cauchyWeightComponent_mem_modWeightSpace B N₁ N₂ xComp yComp hx_wt hy_wt w k hk

end BilinearPairing

/-! ### 3. Functoriality, Complete Orthogonal Weight Projectors, and Exactness Preservation -/

section FunctorialityAndExactness

variable {R M N P : Type*} [CommSemiring R]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]

/-- An Adams-equivariant `R`-linear homomorphism commuting with all `ψ^k` (`k ≥ 1`). -/
@[ext]
structure AdamsLinearHom (actM : AdamsModuleAction R M) (actN : AdamsModuleAction R N) where
  /-- Underlying `R`-linear map `M →ₗ[R] N`. -/
  toLinearMap : M →ₗ[R] N
  /-- Equivariance `f (ψ^k_M x) = ψ^k_N (f x)` for all `k ≥ 1`. -/
  comm_psi : ∀ {k : ℕ}, 1 ≤ k → ∀ x : M,
    toLinearMap (actM.psi k x) = actN.psi k (toLinearMap x)

/-- Identity `AdamsLinearHom` on an `AdamsModuleAction`. -/
def AdamsLinearHom.id (actM : AdamsModuleAction R M) : AdamsLinearHom actM actM where
  toLinearMap := LinearMap.id
  comm_psi _ _ := by rfl

/-- Zero `AdamsLinearHom` between any two Adams modules. -/
def AdamsLinearHom.zero (actM : AdamsModuleAction R M) (actN : AdamsModuleAction R N) :
    AdamsLinearHom actM actN where
  toLinearMap := 0
  comm_psi _ _ := by simp

/-- Each positive-index Adams operation `ψ^m` (`m ≥ 1`) is itself an `AdamsLinearHom`. -/
def AdamsModuleAction.psiHom (actM : AdamsModuleAction R M) {m : ℕ} (hm : 1 ≤ m) :
    AdamsLinearHom actM actM where
  toLinearMap := actM.psi m
  comm_psi hk x := actM.psi_comm_apply hm hk x

variable {actM : AdamsModuleAction R M} {actN : AdamsModuleAction R N}
variable {actP : AdamsModuleAction R P}

/-- Composition of Adams-equivariant `R`-linear homomorphisms. -/
def AdamsLinearHom.comp (g : AdamsLinearHom actN actP) (f : AdamsLinearHom actM actN) :
    AdamsLinearHom actM actP where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  comm_psi hk x := by
    simp only [LinearMap.comp_apply]
    rw [f.comm_psi hk x, g.comm_psi hk (f.toLinearMap x)]

/-- Every `AdamsLinearHom` maps the `j`-th Adams weight eigenspace `M^{(j)}` into `N^{(j)}`. -/
theorem AdamsLinearHom.mapsTo_modWeightSpace (f : AdamsLinearHom actM actN) {j : ℕ} {x : M}
    (hx : x ∈ modWeightSpace actM j) :
    f.toLinearMap x ∈ modWeightSpace actN j := by
  intro k hk
  rw [← f.comm_psi hk x, hx k hk, map_smul]

/-- Induced `R`-linear map `f^{(j)} : M^{(j)} →ₗ[R] N^{(j)}` on Adams weight `j`. -/
@[expose]
def AdamsLinearHom.restrictWeight (f : AdamsLinearHom actM actN) (j : ℕ) :
    modWeightSpace actM j →ₗ[R] modWeightSpace actN j :=
  LinearMap.codRestrict (modWeightSpace actN j)
    (f.toLinearMap.comp (modWeightSpace actM j).subtype)
    (fun x ↦ f.mapsTo_modWeightSpace x.2)

@[simp]
theorem AdamsLinearHom.coe_restrictWeight_apply (f : AdamsLinearHom actM actN) (j : ℕ)
    (x : modWeightSpace actM j) :
    ((f.restrictWeight j x : modWeightSpace actN j) : N) = f.toLinearMap x := by
  rfl

@[simp]
theorem AdamsLinearHom.restrictWeight_id (j : ℕ) :
    (AdamsLinearHom.id actM).restrictWeight j = LinearMap.id := by
  ext
  rfl

@[simp]
theorem AdamsLinearHom.restrictWeight_comp (g : AdamsLinearHom actN actP)
    (f : AdamsLinearHom actM actN) (j : ℕ) :
    (g.comp f).restrictWeight j = (g.restrictWeight j).comp (f.restrictWeight j) := by
  ext
  rfl

@[simp]
theorem AdamsLinearHom.restrictWeight_zero (j : ℕ) :
    (AdamsLinearHom.zero actM actN).restrictWeight j = 0 := by
  ext
  rfl

/-- A complete orthogonal family of Adams weight projectors `P_j : M →ₗ[R] M` (`j : ℕ`). -/
structure AdamsProjectorFamily (actM : AdamsModuleAction R M) where
  /-- The `j`-th weight projector `P_j : M →ₗ[R] M`. -/
  proj : ℕ → (M →ₗ[R] M)
  /-- Image of `P_j` lies in `M^{(j)}`. -/
  proj_mem : ∀ (j : ℕ) (x : M), proj j x ∈ modWeightSpace actM j
  /-- `P_j` fixes every element of `M^{(j)}`. -/
  proj_id_on_weight : ∀ {j : ℕ} {x : M}, x ∈ modWeightSpace actM j → proj j x = x
  /-- `P_j` annihilates `M^{(i)}` whenever `i ≠ j`. -/
  proj_orthog_on_weight : ∀ {i j : ℕ} {x : M}, i ≠ j → x ∈ modWeightSpace actM i → proj j x = 0
  /-- Every element is a finite sum of its weight projections. -/
  complete : ∀ x : M, ∃ B : ℕ, ∑ j ∈ Finset.range (B + 1), proj j x = x

@[simp]
theorem AdamsProjectorFamily.proj_idem (projM : AdamsProjectorFamily actM) (j : ℕ) (x : M) :
    projM.proj j (projM.proj j x) = projM.proj j x :=
  projM.proj_id_on_weight (projM.proj_mem j x)

/-- Mutual orthogonality `P_j(P_i(x)) = 0` for distinct weights `i ≠ j`. -/
theorem AdamsProjectorFamily.proj_comp_orthog (projM : AdamsProjectorFamily actM) {i j : ℕ}
    (hij : i ≠ j) (x : M) : projM.proj j (projM.proj i x) = 0 :=
  projM.proj_orthog_on_weight hij (projM.proj_mem i x)

/-- Action of `P_j` on a finite sum `∑_{i=0}^B c_i` of homogeneous elements `c_i ∈ M^{(i)}`. -/
theorem AdamsProjectorFamily.proj_sum_homogeneous (projM : AdamsProjectorFamily actM) {B : ℕ}
    (c : ℕ → M) (hc : ∀ i ≤ B, c i ∈ modWeightSpace actM i) (j : ℕ) :
    projM.proj j (∑ i ∈ Finset.range (B + 1), c i) = if j ≤ B then c j else 0 := by
  rw [map_sum]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · exact projM.proj_id_on_weight (hc j hj)
    · exact fun i hi hij ↦
        projM.proj_orthog_on_weight hij (hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    · exact fun h_abs ↦ False.elim (h_abs (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact projM.proj_orthog_on_weight (by omega) (hc i hi_le)

/-- Support vanishing above a completeness cutoff: if `∑_{i=0}^B P_i(x) = x`, then `P_j(x) = 0`
for `j > B`. -/
theorem AdamsProjectorFamily.proj_eq_zero_of_sum_eq_of_gt (projM : AdamsProjectorFamily actM)
    {x : M} {B j : ℕ} (hsum : ∑ i ∈ Finset.range (B + 1), projM.proj i x = x) (hj : B < j) :
    projM.proj j x = 0 := by
  rw [← hsum, projM.proj_sum_homogeneous (fun i ↦ projM.proj i x) (fun i _ ↦ projM.proj_mem i x) j]
  split_ifs with hle
  · omega
  · rfl

/-- Automatic projector commutation: `f (P_M j x) = P_N j (f x)` for every `AdamsLinearHom`. -/
theorem AdamsLinearHom.map_proj (f : AdamsLinearHom actM actN) (projM : AdamsProjectorFamily actM)
    (projN : AdamsProjectorFamily actN) (j : ℕ) (x : M) :
    f.toLinearMap (projM.proj j x) = projN.proj j (f.toLinearMap x) := by
  obtain ⟨B, hB⟩ := projM.complete x
  have hfx : f.toLinearMap x = ∑ i ∈ Finset.range (B + 1), f.toLinearMap (projM.proj i x) := by
    rw [← map_sum, hB]
  rw [hfx, projN.proj_sum_homogeneous (fun i ↦ f.toLinearMap (projM.proj i x))
    (fun i _ ↦ f.mapsTo_modWeightSpace (projM.proj_mem i x)) j]
  split_ifs with hj
  · rfl
  · rw [projM.proj_eq_zero_of_sum_eq_of_gt hB (Nat.lt_of_not_ge hj), map_zero]

/-- Uniqueness of complete orthogonal Adams weight projectors on a given `AdamsModuleAction`. -/
theorem AdamsProjectorFamily.ext_proj (proj₁ proj₂ : AdamsProjectorFamily actM) (j : ℕ) (x : M) :
    proj₁.proj j x = proj₂.proj j x :=
  (AdamsLinearHom.id actM).map_proj proj₁ proj₂ j x

/-- Each `ψ^m` (`m ≥ 1`) commutes with `P_j` and scales `P_j(x)` by `m^j`. -/
theorem AdamsProjectorFamily.psi_proj_eq_pow_smul (projM : AdamsProjectorFamily actM) {m : ℕ}
    (hm : 1 ≤ m) (j : ℕ) (x : M) :
    projM.proj j (actM.psi m x) = (m : R) ^ j • projM.proj j x := by
  have hcomm := (actM.psiHom hm).map_proj projM projM j x
  change actM.psi m (projM.proj j x) = projM.proj j (actM.psi m x) at hcomm
  rw [← hcomm]
  exact projM.proj_mem j x m hm

/-- Projector Cauchy convolution formula: `P_w(B x y) = ∑_{i + j = w} B(P_i x, P_j y)`. -/
theorem proj_bilin_eq_cauchyWeightComponent (projM : AdamsProjectorFamily actM)
    (projN : AdamsProjectorFamily actN) (projP : AdamsProjectorFamily actP)
    (B : AdamsBilinearHom actM actN actP) (x : M) (y : N) (w : ℕ) :
    projP.proj w (B.toBilin x y) =
      ∑ p ∈ Finset.antidiagonal w, B.toBilin (projM.proj p.1 x) (projN.proj p.2 y) := by
  obtain ⟨N₁, hN₁⟩ := projM.complete x
  obtain ⟨N₂, hN₂⟩ := projN.complete y
  rw [bilin_eq_sum_cauchyWeightComponent B (fun i ↦ projM.proj i x) (fun j ↦ projN.proj j y)
      hN₁.symm hN₂.symm,
    projP.proj_sum_homogeneous
      (cauchyWeightComponent B N₁ N₂ (fun i ↦ projM.proj i x) (fun j ↦ projN.proj j y))
      (fun u _ ↦ cauchyWeightComponent_mem_modWeightSpace B N₁ N₂
        (fun i ↦ projM.proj i x) (fun j ↦ projN.proj j y)
        (fun i _ ↦ projM.proj_mem i x) (fun j _ ↦ projN.proj_mem j y) u) w]
  have hfull :
      cauchyWeightComponent B N₁ N₂ (fun i ↦ projM.proj i x) (fun j ↦ projN.proj j y) w =
        ∑ p ∈ Finset.antidiagonal w, B.toBilin (projM.proj p.1 x) (projN.proj p.2 y) := by
    unfold cauchyWeightComponent
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · rfl
    · by_cases hp₁ : p.1 ≤ N₁
      · rw [projN.proj_eq_zero_of_sum_eq_of_gt hN₂ (by omega), map_zero]
      · rw [projM.proj_eq_zero_of_sum_eq_of_gt hN₁ (by omega), LinearMap.map_zero₂]
  split_ifs with hw
  · exact hfull
  · rw [← hfull]
    symm
    exact cauchyWeightComponent_eq_zero_of_gt B N₁ N₂
      (fun i ↦ projM.proj i x) (fun j ↦ projN.proj j y) (Nat.lt_of_not_ge hw)

/-- Injectivity is preserved on every Adams weight eigenspace `M^{(j)} → N^{(j)}`. -/
theorem injective_restrictWeight_of_injective (f : AdamsLinearHom actM actN)
    (hf : Function.Injective f.toLinearMap) (j : ℕ) :
    Function.Injective (f.restrictWeight j) :=
  fun _ _ h ↦ Subtype.ext (hf (congr_arg Subtype.val h))

/-- Surjectivity is preserved on every Adams weight eigenspace under complete projectors. -/
theorem surjective_restrictWeight_of_surjective (projM : AdamsProjectorFamily actM)
    (projN : AdamsProjectorFamily actN) (f : AdamsLinearHom actM actN)
    (hf : Function.Surjective f.toLinearMap) (j : ℕ) :
    Function.Surjective (f.restrictWeight j) := by
  intro y
  obtain ⟨x, hx⟩ := hf (y : N)
  refine ⟨⟨projM.proj j x, projM.proj_mem j x⟩, Subtype.ext ?_⟩
  change f.toLinearMap (projM.proj j x) = (y : N)
  rw [f.map_proj projM projN j x, hx, projN.proj_id_on_weight y.2]

/-- Exactness preservation theorem: if `M →[f] N →[g] P` is exact and `M, N` carry complete
orthogonal weight projectors, then `M^{(j)} →[f^{(j)}] N^{(j)} →[g^{(j)}] P^{(j)}` is exact. -/
theorem exact_weightEigenspace_of_exact (projM : AdamsProjectorFamily actM)
    (projN : AdamsProjectorFamily actN) (f : AdamsLinearHom actM actN)
    (g : AdamsLinearHom actN actP) (hexact : Function.Exact f.toLinearMap g.toLinearMap)
    (j : ℕ) : Function.Exact (f.restrictWeight j) (g.restrictWeight j) := by
  intro y
  refine ⟨fun hgy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (hexact (y : N)).mp (congr_arg Subtype.val hgy)
    refine ⟨⟨projM.proj j x, projM.proj_mem j x⟩, Subtype.ext ?_⟩
    change f.toLinearMap (projM.proj j x) = (y : N)
    rw [f.map_proj projM projN j x, hx, projN.proj_id_on_weight y.2]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (hexact.apply_apply_eq_zero (x : M))

/-- Short exact sequence preservation on every Adams weight eigenspace. -/
theorem shortExact_weightEigenspace_of_shortExact (projM : AdamsProjectorFamily actM)
    (projN : AdamsProjectorFamily actN) (projP : AdamsProjectorFamily actP)
    (f : AdamsLinearHom actM actN) (g : AdamsLinearHom actN actP)
    (hinj : Function.Injective f.toLinearMap)
    (hexact : Function.Exact f.toLinearMap g.toLinearMap)
    (hsurj : Function.Surjective g.toLinearMap) (j : ℕ) :
    Function.Injective (f.restrictWeight j) ∧
      Function.Exact (f.restrictWeight j) (g.restrictWeight j) ∧
      Function.Surjective (g.restrictWeight j) :=
  ⟨injective_restrictWeight_of_injective f hinj j,
    exact_weightEigenspace_of_exact projM projN f g hexact j,
    surjective_restrictWeight_of_surjective projN projP g hsurj j⟩

end FunctorialityAndExactness

section InternalGrading

variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [Ring A] [Algebra R A]

/-- Any complete orthogonal `AdamsProjectorFamily` induces `DirectSum.IsInternal`. -/
theorem AdamsProjectorFamily.isInternal_modWeightSpace {actM : AdamsModuleAction R M}
    (projM : AdamsProjectorFamily actM) :
    DirectSum.IsInternal (modWeightSpace actM) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.mpr fun i ↦ Submodule.disjoint_def.mpr fun x hxi hx_sup ↦ ?_)
    (eq_top_iff.mpr fun x _ ↦ ?_)
  · have hsup_le : (⨆ (j : ℕ) (_ : j ≠ i), modWeightSpace actM j) ≤
        LinearMap.ker (projM.proj i) :=
      iSup₂_le fun _ hji _ hy ↦ LinearMap.mem_ker.mpr (projM.proj_orthog_on_weight hji hy)
    rw [← projM.proj_id_on_weight hxi, LinearMap.mem_ker.mp (hsup_le hx_sup)]
  · obtain ⟨B, hB⟩ := projM.complete x
    rw [← hB]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j (projM.proj_mem j x)

/-- Internal direct sum decomposition `DirectSum.IsInternal (algWeightSpace act)`. -/
theorem AdamsProjectorFamily.isInternal_algWeightSpace {act : AdamsAlgebraAction R A}
    (projA : AdamsProjectorFamily act.toModuleAction) :
    DirectSum.IsInternal (algWeightSpace act) :=
  projA.isInternal_modWeightSpace

/-- Any `AdamsAlgebraAction` admitting a complete orthogonal `AdamsProjectorFamily` endows `A`
with an internal `GradedAlgebra (algWeightSpace act)` structure (`A ≃ₐ[R] ⨁ j, A^{(j)}`). -/
@[instance_reducible]
noncomputable def gradedAlgebraOfProjectorFamily {act : AdamsAlgebraAction R A}
    (projA : AdamsProjectorFamily act.toModuleAction) :
    GradedAlgebra (algWeightSpace act) :=
  DirectSum.IsInternal.gradedAlgebra projA.isInternal_algWeightSpace

end InternalGrading

/-! ### 4. Soulé Codimension-`d` Transfer and Adams Twist Law -/

section TorsFreeHelper

private lemma eq_zero_of_two_pow_smul_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [NoZeroSMulDivisors ℕ M] {a b : ℕ} (hab : a ≠ b) {y : M}
    (h : (2 : R) ^ a • y = (2 : R) ^ b • y) : y = 0 := by
  have hnat : (2 ^ a : ℕ) • y = (2 ^ b : ℕ) • y := by
    have ha : ((2 : R) ^ a) • y = (2 ^ a : ℕ) • y := by
      change ((2 : ℕ) : R) ^ a • y = (2 ^ a : ℕ) • y
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    have hb : ((2 : R) ^ b) • y = (2 ^ b : ℕ) • y := by
      change ((2 : ℕ) : R) ^ b • y = (2 ^ b : ℕ) • y
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rw [← ha, ← hb]
    exact h
  have cancel_lt : ∀ {u v : ℕ}, u < v → (2 ^ u : ℕ) • y = (2 ^ v : ℕ) • y → y = 0 := by
    intro u v huv heq
    have hlt : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by decide : 1 < 2) huv
    have hadd : (2 ^ v - 2 ^ u) • y + (2 ^ u) • y = 0 + (2 ^ u) • y := by
      rw [← add_smul, Nat.sub_add_cancel (Nat.le_of_lt hlt), ← heq, zero_add]
    rcases eq_zero_or_eq_zero_of_smul_eq_zero (add_right_cancel hadd) with hbad | hy
    · omega
    · exact hy
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact cancel_lt hlt hnat
  · exact False.elim (hab rfl)
  · exact cancel_lt hgt hnat.symm

end TorsFreeHelper

section SouleTwist

variable {R M N P : Type*} [CommSemiring R]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]

/-- A `d`-twisted Adams-covariant `R`-linear transfer `g : M →ₗ[R] N` satisfying
`k^d • ψ^k_N(g x) = g(ψ^k_M x)` for all `k ≥ 1` (Soulé 1985, §2 and Theorem 3). -/
@[ext]
structure AdamsTwistedHom (actM : AdamsModuleAction R M) (actN : AdamsModuleAction R N)
    (d : ℕ) where
  /-- Underlying `R`-linear transfer map `M →ₗ[R] N`. -/
  toLinearMap : M →ₗ[R] N
  /-- Twisted Adams covariance `k^d • ψ^k_N(g x) = g(ψ^k_M x)` for all `k ≥ 1`. -/
  twisted_psi : ∀ {k : ℕ}, 1 ≤ k → ∀ x : M,
    (k : R) ^ d • actN.psi k (toLinearMap x) = toLinearMap (actM.psi k x)

variable {actM : AdamsModuleAction R M} {actN : AdamsModuleAction R N}
variable {actP : AdamsModuleAction R P}

/-- An untwisted `AdamsLinearHom` is canonically a `0`-twisted `AdamsTwistedHom`. -/
def AdamsLinearHom.toTwistedZero (f : AdamsLinearHom actM actN) : AdamsTwistedHom actM actN 0 where
  toLinearMap := f.toLinearMap
  twisted_psi hk x := by rw [pow_zero, one_smul, f.comm_psi hk x]

/-- Composing a `d₁`-twisted transfer with a `d₂`-twisted transfer yields twist `d₁ + d₂`. -/
def AdamsTwistedHom.comp {d₁ d₂ : ℕ} (g₂ : AdamsTwistedHom actN actP d₂)
    (g₁ : AdamsTwistedHom actM actN d₁) : AdamsTwistedHom actM actP (d₁ + d₂) where
  toLinearMap := g₂.toLinearMap.comp g₁.toLinearMap
  twisted_psi hk x := by
    simp only [LinearMap.comp_apply]
    rw [pow_add, mul_smul, g₂.twisted_psi hk (g₁.toLinearMap x), ← map_smul, g₁.twisted_psi hk x]

/-- Universal semiring identity: `x ∈ M^{(j + d)} → k^d • ψ^k_N(g x) = k^d • (k^j • g x)`. -/
theorem AdamsTwistedHom.pow_smul_psi_eq_of_mem_weight {d j : ℕ} (g : AdamsTwistedHom actM actN d)
    {x : M} (hx : x ∈ modWeightSpace actM (j + d)) {k : ℕ} (hk : 1 ≤ k) :
    (k : R) ^ d • actN.psi k (g.toLinearMap x) =
      (k : R) ^ d • ((k : R) ^ j • g.toLinearMap x) := by
  rw [g.twisted_psi hk x, hx k hk, map_smul, smul_smul, ← pow_add, Nat.add_comm]

/-- Soulé codimension-`d` weight-shift law under scalar regularity of positive integers on `N`. -/
theorem AdamsTwistedHom.map_mem_modWeightSpace_of_regular {d j : ℕ}
    (g : AdamsTwistedHom actM actN d)
    (hreg : ∀ k : ℕ, 1 ≤ k → Function.Injective (fun y : N ↦ (k : R) • y))
    {x : M} (hx : x ∈ modWeightSpace actM (j + d)) :
    g.toLinearMap x ∈ modWeightSpace actN j := by
  intro k hk
  have hpow_inj : ∀ m : ℕ, Function.Injective (fun y : N ↦ (k : R) ^ m • y) := by
    intro m
    induction m with
    | zero =>
      intro y₁ y₂ hy
      simpa using hy
    | succ m ih =>
      intro y₁ y₂ hy
      exact ih (hreg k hk (by simpa [pow_succ', smul_smul] using hy))
  exact hpow_inj d (g.pow_smul_psi_eq_of_mem_weight hx hk)

/-- Soulé codimension-`d` weight-shift law when positive integers are invertible in `R`:
`x ∈ M^{(j + d)} → g x ∈ N^{(j)}`. -/
theorem AdamsTwistedHom.map_mem_modWeightSpace_of_isUnit {d j : ℕ}
    (g : AdamsTwistedHom actM actN d) (hunit : ∀ k : ℕ, 1 ≤ k → IsUnit (k : R))
    {x : M} (hx : x ∈ modWeightSpace actM (j + d)) :
    g.toLinearMap x ∈ modWeightSpace actN j := by
  refine g.map_mem_modWeightSpace_of_regular (fun k hk y₁ y₂ hy ↦ ?_) hx
  obtain ⟨u, hu⟩ := hunit k hk
  dsimp at hy
  rw [← hu] at hy
  have hinv : (↑u⁻¹ : R) • (↑u : R) • y₁ = (↑u⁻¹ : R) • (↑u : R) • y₂ :=
    congr_arg (fun z : N ↦ (↑u⁻¹ : R) • z) hy
  rw [smul_smul, Units.inv_mul, one_smul, smul_smul, Units.inv_mul, one_smul] at hinv
  exact hinv

end SouleTwist

section SouleTwistTorsionFree

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N] [NoZeroSMulDivisors ℕ N]
variable {actM : AdamsModuleAction R M} {actN : AdamsModuleAction R N}

/-- Soulé codimension-`d` weight-shift law over `ℕ`-torsion-free target modules:
`x ∈ M^{(j + d)} → g x ∈ N^{(j)}`. -/
theorem AdamsTwistedHom.map_mem_modWeightSpace_torsionFree {d j : ℕ}
    (g : AdamsTwistedHom actM actN d) {x : M} (hx : x ∈ modWeightSpace actM (j + d)) :
    g.toLinearMap x ∈ modWeightSpace actN j := by
  refine g.map_mem_modWeightSpace_of_regular (fun k hk y₁ y₂ hy ↦ ?_) hx
  dsimp at hy
  have hsub : (k : R) • (y₁ - y₂) = 0 := by rw [smul_sub, hy, sub_self]
  rw [Nat.cast_smul_eq_nsmul] at hsub
  rcases eq_zero_or_eq_zero_of_smul_eq_zero hsub with rfl | hdiff
  · omega
  · exact sub_eq_zero.mp hdiff

/-- Low-weight annihilation theorem (Soulé 1985, §2): if `N` is `ℕ`-torsion-free and admits a
complete `AdamsProjectorFamily`, any `d`-twisted transfer vanishes on `M^{(i)}` for `i < d`. -/
theorem AdamsTwistedHom.eq_zero_of_mem_modWeightSpace_lt (projN : AdamsProjectorFamily actN)
    {d i : ℕ} (hi : i < d) (g : AdamsTwistedHom actM actN d) {x : M}
    (hx : x ∈ modWeightSpace actM i) : g.toLinearMap x = 0 := by
  have hproj_zero : ∀ j : ℕ, projN.proj j (g.toLinearMap x) = 0 := by
    intro j
    have h2 : 1 ≤ (2 : ℕ) := by decide
    have htw := congr_arg (projN.proj j) (g.twisted_psi h2 x)
    rw [map_smul, projN.psi_proj_eq_pow_smul h2 j (g.toLinearMap x), smul_smul, ← pow_add,
      hx 2 h2, map_smul, map_smul] at htw
    exact eq_zero_of_two_pow_smul_eq (by omega : d + j ≠ i) htw
  obtain ⟨B, hB⟩ := projN.complete (g.toLinearMap x)
  rw [← hB]
  exact Finset.sum_eq_zero fun j _ ↦ hproj_zero j

end SouleTwistTorsionFree

/-! ### 5. Concrete Graded Polynomial and Truncated Chern-Character Algebra Witnesses -/

section PolynomialWitness

/-- Multiplicative Adams action on `R[X]` sending `X` to `k • X`. -/
noncomputable def polyAdamsAction (R : Type*) [CommSemiring R] :
    AdamsAlgebraAction R R[X] where
  psi k := Polynomial.aeval ((k : R) • (Polynomial.X : R[X]))
  psi_one := by
    apply Polynomial.algHom_ext
    simp
  psi_mul {_ _} _ _ := by
    apply Polynomial.algHom_ext
    simp [smul_smul, mul_comm]

@[simp]
theorem polyAdamsAction_X (R : Type*) [CommSemiring R] (k : ℕ) :
    (polyAdamsAction R).psi k Polynomial.X = (k : R) • Polynomial.X := by
  simp [polyAdamsAction]

/-- On monomials `monomial j r = r X^j`, `polyAdamsAction` scales by `(k : R)^j`. -/
theorem polyAdamsAction_monomial (R : Type*) [CommSemiring R] (k j : ℕ) (r : R) :
    (polyAdamsAction R).psi k (Polynomial.monomial j r) =
      (k : R) ^ j • Polynomial.monomial j r := by
  simp only [polyAdamsAction, Polynomial.aeval_monomial, Polynomial.algebraMap_eq]
  rw [Algebra.smul_def, Polynomial.algebraMap_eq, mul_pow, ← mul_assoc,
    mul_comm (Polynomial.C r), ← Polynomial.C_pow, ← Polynomial.C_mul,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_monomial, smul_eq_mul]

/-- The `i`-th coefficient of `ψ^k(p)` in `R[X]` is `(k : R)^i * p.coeff i`. -/
theorem coeff_polyAdamsAction (R : Type*) [CommSemiring R] (k i : ℕ) (p : R[X]) :
    ((polyAdamsAction R).psi k p).coeff i = (k : R) ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [polyAdamsAction_monomial, Polynomial.smul_monomial, smul_eq_mul,
      Polynomial.coeff_monomial, Finsupp.single_apply,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with hni
    · subst hni
      rfl
    · rw [mul_zero]

/-- Every monomial `monomial j r` has Adams weight `j` under `polyAdamsAction R`. -/
theorem monomial_mem_polyWeightSpace (R : Type*) [CommSemiring R] (j : ℕ) (r : R) :
    Polynomial.monomial j r ∈ algWeightSpace (polyAdamsAction R) j :=
  fun k _ ↦ polyAdamsAction_monomial R k j r

/-- Over an `ℕ`-torsion-free commutative ring `R`, `R[X]^{(j)}` is the monomial line `R · X^j`. -/
theorem mem_polyWeightSpace_iff {R : Type*} [CommRing R] [NoZeroSMulDivisors ℕ R]
    (j : ℕ) (p : R[X]) :
    p ∈ algWeightSpace (polyAdamsAction R) j ↔ p = Polynomial.monomial j (p.coeff j) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ monomial_mem_polyWeightSpace R j (p.coeff j)⟩
  ext i
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hji
  · subst hji
    rfl
  · have h2 := congr_arg (Polynomial.lcoeff R i) (hp 2 (by decide : 1 ≤ 2))
    rw [map_smul, Polynomial.lcoeff_apply, Polynomial.lcoeff_apply, coeff_polyAdamsAction,
      ← smul_eq_mul] at h2
    exact eq_zero_of_two_pow_smul_eq (Ne.symm hji) h2

/-- Complete orthogonal Adams weight projector family on `R[X]`. -/
noncomputable def polyProjectorFamily (R : Type*) [CommRing R] [NoZeroSMulDivisors ℕ R] :
    AdamsProjectorFamily (polyAdamsAction R).toModuleAction where
  proj j := (Polynomial.monomial j).comp (Polynomial.lcoeff R j)
  proj_mem j p := monomial_mem_polyWeightSpace R j (p.coeff j)
  proj_id_on_weight {j p} hp := ((mem_polyWeightSpace_iff j p).mp hp).symm
  proj_orthog_on_weight {i j p} hij hp := by
    have hmem := (mem_polyWeightSpace_iff i p).mp hp
    simp only [LinearMap.comp_apply, Polynomial.lcoeff_apply]
    have hcoeff : p.coeff j = 0 := by
      conv_lhs => rw [hmem]
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with heq
      · exact False.elim (hij heq)
      · rfl
    rw [hcoeff, map_zero]
  complete p := ⟨p.natDegree, (Polynomial.as_sum_range p).symm⟩

/-- Internal `GradedAlgebra` decomposition of `R[X]` into its Adams weight eigenspaces `R · X^j`. -/
@[instance_reducible]
noncomputable def polyGradedAlgebra (R : Type*) [CommRing R] [NoZeroSMulDivisors ℕ R] :
    GradedAlgebra (algWeightSpace (polyAdamsAction R)) :=
  gradedAlgebraOfProjectorFamily (polyProjectorFamily R)

end PolynomialWitness

section TruncatedChernWitness

/-- Truncation ideal `(X^{N+1}) ⊆ ℚ[X]` for the degree-`N` truncated Chern-character ring. -/
@[expose]
noncomputable def chernIdeal (N : ℕ) : Ideal ℚ[X] :=
  Ideal.span {(Polynomial.X : ℚ[X]) ^ (N + 1)}

/-- The truncated Chern-character model algebra `ℚ[z] / (z^{N+1})` of nilpotency order `N`. -/
abbrev TruncatedChernAlgebra (N : ℕ) : Type :=
  ℚ[X] ⧸ chernIdeal N

/-- Canonical nilpotent weight-`1` Chern generator `z = [X] ∈ ℚ[z] / (z^{N+1})`. -/
@[expose]
noncomputable def chernGen (N : ℕ) : TruncatedChernAlgebra N :=
  Ideal.Quotient.mk (chernIdeal N) Polynomial.X

/-- Multiplicative Adams action on `TruncatedChernAlgebra N` induced by `ψ^k(z) = k • z`. -/
noncomputable def truncatedChernAction (N : ℕ) :
    AdamsAlgebraAction ℚ (TruncatedChernAlgebra N) where
  psi k := Ideal.quotientMapₐ (chernIdeal N) ((polyAdamsAction ℚ).psi k) <| by
    rw [chernIdeal, Ideal.span_le]
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    change ((polyAdamsAction ℚ).psi k) (Polynomial.X ^ (N + 1)) ∈ chernIdeal N
    rw [map_pow, polyAdamsAction_X, Algebra.smul_def, mul_pow, chernIdeal,
      Ideal.mem_span_singleton]
    exact ⟨algebraMap ℚ ℚ[X] (k : ℚ) ^ (N + 1), mul_comm _ _⟩
  psi_one := by
    ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [Ideal.Quotient.mkₐ_eq_mk]
  psi_mul {_ _} hk hm := by
    ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [AlgHom.comp_apply, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
    rw [(polyAdamsAction ℚ).psi_comp_apply hk hm p]

@[simp]
theorem truncatedChernAction_mk (N k : ℕ) (p : ℚ[X]) :
    (truncatedChernAction N).psi k (Ideal.Quotient.mk (chernIdeal N) p) =
      Ideal.Quotient.mk (chernIdeal N) ((polyAdamsAction ℚ).psi k p) := by
  rfl

/-- Each power `z^j = (chernGen N)^j` lies in weight `j` of `TruncatedChernAlgebra N`. -/
theorem chernGen_pow_mem_algWeightSpace (N j : ℕ) :
    chernGen N ^ j ∈ algWeightSpace (truncatedChernAction N) j := by
  have h1 : chernGen N ∈ algWeightSpace (truncatedChernAction N) 1 := fun k _ ↦ by
    rw [chernGen, truncatedChernAction_mk, polyAdamsAction_X, pow_one,
      ← Ideal.Quotient.mkₐ_eq_mk ℚ, map_smul, Ideal.Quotient.mkₐ_eq_mk]
  simpa using pow_mem_algWeightSpace_mul (truncatedChernAction N) h1 j

/-- Nilpotent truncation law: `(chernGen N)^j = 0` for all `j > N`. -/
theorem chernGen_pow_eq_zero_of_gt (N : ℕ) {j : ℕ} (hj : N < j) :
    chernGen N ^ j = 0 := by
  rw [chernGen, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, chernIdeal,
    Ideal.mem_span_singleton]
  exact ⟨Polynomial.X ^ (j - (N + 1)), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩

/-- Non-vanishing below the truncation threshold: `(chernGen N)^j ≠ 0` for every `j ≤ N`. -/
theorem chernGen_pow_ne_zero_of_le (N : ℕ) {j : ℕ} (hj : j ≤ N) :
    chernGen N ^ j ≠ 0 := by
  intro hzero
  rw [chernGen, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, chernIdeal,
    Ideal.mem_span_singleton] at hzero
  obtain ⟨q, hq⟩ := hzero
  have hcoeff := congr_arg (fun p : ℚ[X] ↦ p.coeff j) hq
  rw [Polynomial.coeff_X_pow_self, mul_comm, Polynomial.coeff_mul_X_pow'] at hcoeff
  split_ifs at hcoeff with hle
  · omega
  · exact one_ne_zero hcoeff

/-- Well-defined `j`-th rational coordinate functional on `TruncatedChernAlgebra N`. -/
noncomputable def truncatedChernCoord (N j : ℕ) : TruncatedChernAlgebra N →ₗ[ℚ] ℚ :=
  if hj : j ≤ N then
    Submodule.liftQ ((chernIdeal N).restrictScalars ℚ) (Polynomial.lcoeff ℚ j) <| by
      intro p hp
      change p ∈ chernIdeal N at hp
      rw [chernIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      change (Polynomial.X ^ (N + 1) * q).coeff j = 0
      rw [mul_comm, Polynomial.coeff_mul_X_pow']
      split_ifs with hle
      · omega
      · rfl
  else 0

@[simp]
theorem truncatedChernCoord_mk_of_le (N : ℕ) {j : ℕ} (hj : j ≤ N) (p : ℚ[X]) :
    truncatedChernCoord N j (Ideal.Quotient.mk (chernIdeal N) p) = p.coeff j := by
  simp only [truncatedChernCoord, hj, ↓reduceDIte]
  rfl

@[simp]
theorem truncatedChernCoord_of_gt (N : ℕ) {j : ℕ} (hj : N < j) (x : TruncatedChernAlgebra N) :
    truncatedChernCoord N j x = 0 := by
  have hnot : ¬ j ≤ N := by omega
  simp only [truncatedChernCoord, hnot, ↓reduceDIte, LinearMap.zero_apply]

private lemma mk_chernIdeal_eq_sum_range (N : ℕ) (p : ℚ[X]) :
    Ideal.Quotient.mk (chernIdeal N) p =
      ∑ j ∈ Finset.range (N + 1), (p.coeff j) • chernGen N ^ j := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_add, add_smul]
  | monomial m a =>
    by_cases hm : m ≤ N
    · rw [Finset.sum_eq_single m]
      · rw [Polynomial.coeff_monomial_same, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
          map_pow, chernGen, ← Polynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
          Algebra.smul_def]
      · intro j _ hjm
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with hmj
        · exact False.elim (hjm hmj.symm)
        · rw [zero_smul]
      · exact fun h_abs ↦ False.elim (h_abs (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    · have lhs_zero : Ideal.Quotient.mk (chernIdeal N) (Polynomial.monomial m a) = 0 := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← chernGen,
          chernGen_pow_eq_zero_of_gt N (by omega), mul_zero]
      rw [lhs_zero]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with hmj
      · omega
      · rw [zero_smul]

private lemma coeff_eq_zero_of_mem_truncatedWeight {N w i : ℕ} (hi : i ≤ N) (hiw : i ≠ w)
    {p : ℚ[X]}
    (hx : Ideal.Quotient.mk (chernIdeal N) p ∈ algWeightSpace (truncatedChernAction N) w) :
    p.coeff i = 0 := by
  have hc := congr_arg (truncatedChernCoord N i) (hx 2 (by decide : 1 ≤ 2))
  rw [truncatedChernAction_mk, map_smul, truncatedChernCoord_mk_of_le N hi,
    truncatedChernCoord_mk_of_le N hi, coeff_polyAdamsAction, ← smul_eq_mul] at hc
  exact eq_zero_of_two_pow_smul_eq hiw hc

/-- Complete orthogonal Adams weight projector family on `TruncatedChernAlgebra N`. -/
noncomputable def truncatedChernProjectorFamily (N : ℕ) :
    AdamsProjectorFamily (truncatedChernAction N).toModuleAction where
  proj j := (LinearMap.toSpanSingleton ℚ (TruncatedChernAlgebra N) (chernGen N ^ j)).comp
    (truncatedChernCoord N j)
  proj_mem j x :=
    Submodule.smul_mem (algWeightSpace (truncatedChernAction N) j)
      (truncatedChernCoord N j x) (chernGen_pow_mem_algWeightSpace N j)
  proj_id_on_weight {j x} hx := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmem : Ideal.Quotient.mk (chernIdeal N) p ∈
        algWeightSpace (truncatedChernAction N) j := hx
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
    by_cases hj : j ≤ N
    · rw [truncatedChernCoord_mk_of_le N hj]
      conv_rhs => rw [mk_chernIdeal_eq_sum_range N p]
      symm
      rw [Finset.sum_eq_single j]
      · exact fun i hi hij ↦ by
          rw [coeff_eq_zero_of_mem_truncatedWeight
            (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hij hmem, zero_smul]
      · exact fun h_abs ↦ False.elim (h_abs (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    · rw [truncatedChernCoord_of_gt N (by omega), zero_smul, mk_chernIdeal_eq_sum_range N p]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [coeff_eq_zero_of_mem_truncatedWeight hi_le (by omega) hmem, zero_smul]
  proj_orthog_on_weight {i j x} hij hx := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
    by_cases hj : j ≤ N
    · rw [truncatedChernCoord_mk_of_le N hj,
        coeff_eq_zero_of_mem_truncatedWeight hj hij.symm hx, zero_smul]
    · rw [truncatedChernCoord_of_gt N (by omega), zero_smul]
  complete x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨N, ?_⟩
    conv_rhs => rw [mk_chernIdeal_eq_sum_range N p]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      truncatedChernCoord_mk_of_le N hj_le]

/-- Internal `GradedAlgebra` structure on `TruncatedChernAlgebra N = ℚ[z] / (z^{N+1})`. -/
@[instance_reducible]
noncomputable def truncatedChernGradedAlgebra (N : ℕ) :
    GradedAlgebra (algWeightSpace (truncatedChernAction N)) :=
  gradedAlgebraOfProjectorFamily (truncatedChernProjectorFamily N)

/-- Truncated Chern exponential `exp_N(t z) = ∑_{j=0}^N (t^j / j!) z^j ∈ ℚ[z] / (z^{N+1})`. -/
@[expose]
noncomputable def truncatedExp (N : ℕ) (t : ℚ) : TruncatedChernAlgebra N :=
  ∑ j ∈ Finset.range (N + 1), (t ^ j / (Nat.factorial j : ℚ)) • chernGen N ^ j

/-- Canonical unipotent `K`-class `1 + u_N = exp_N(z) = ∑_{j=0}^N z^j / j!`. -/
@[expose]
noncomputable def unipotentExpClass (N : ℕ) : TruncatedChernAlgebra N :=
  truncatedExp N 1

@[simp]
theorem truncatedExp_zero (N : ℕ) : truncatedExp N 0 = 1 := by
  unfold truncatedExp
  rw [Finset.sum_range_succ']
  have htail : (∑ j ∈ Finset.range N,
      ((0 : ℚ) ^ (j + 1) / (Nat.factorial (j + 1) : ℚ)) • chernGen N ^ (j + 1)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp
  rw [htail, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_smul]

private lemma rat_inv_factorial_mul_eq_choose_div (i j : ℕ) :
    ((Nat.factorial i : ℚ)⁻¹ * (Nat.factorial j : ℚ)⁻¹) =
      ((Nat.choose (i + j) i : ℚ) / (Nat.factorial (i + j) : ℚ)) := by
  have hi : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hj : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hij : (Nat.factorial (i + j) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + j))
  have hid : ((i + j).choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) =
      ((i + j).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_symm_add ▸ Nat.add_choose_mul_factorial_mul_factorial i j)
  rw [eq_div_iff hij]
  calc
    (Nat.factorial i : ℚ)⁻¹ * (Nat.factorial j : ℚ)⁻¹ * (Nat.factorial (i + j) : ℚ)
        = ((i + j).choose i : ℚ) * ((Nat.factorial i : ℚ)⁻¹ * (Nat.factorial i : ℚ)) *
            ((Nat.factorial j : ℚ)⁻¹ * (Nat.factorial j : ℚ)) := by
          rw [← hid]
          ring
    _ = ((i + j).choose i : ℚ) := by rw [inv_mul_cancel₀ hi, inv_mul_cancel₀ hj, mul_one, mul_one]

/-- Exponential addition law `exp_N(s z) * exp_N(t z) = exp_N((s + t) z)` via Cauchy projectors. -/
theorem truncatedExp_mul (N : ℕ) (s t : ℚ) :
    truncatedExp N s * truncatedExp N t = truncatedExp N (s + t) := by
  let projC := truncatedChernProjectorFamily N
  have hproj_exp : ∀ (r : ℚ) {j : ℕ}, j ≤ N →
      projC.proj j (truncatedExp N r) = (r ^ j / (Nat.factorial j : ℚ)) • chernGen N ^ j := by
    intro r j hj
    unfold truncatedExp
    rw [projC.proj_sum_homogeneous _
      (fun i _ ↦ Submodule.smul_mem _ _ (chernGen_pow_mem_algWeightSpace N i)) j]
    split_ifs
    rfl
  have hdecomp : ∀ x : TruncatedChernAlgebra N,
      ∑ w ∈ Finset.range (N + 1), projC.proj w x = x := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    conv_rhs => rw [mk_chernIdeal_eq_sum_range N p]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [projC, truncatedChernProjectorFamily, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply,
      truncatedChernCoord_mk_of_le N (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [← hdecomp (truncatedExp N s * truncatedExp N t), ← hdecomp (truncatedExp N (s + t))]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_le : w ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hw)
  have hcauchy := proj_bilin_eq_cauchyWeightComponent projC projC projC
    (truncatedChernAction N).mulBilinearHom (truncatedExp N s) (truncatedExp N t) w
  simp only [AdamsAlgebraAction.mulBilinearHom_apply] at hcauchy
  rw [hcauchy, hproj_exp (s + t) hw_le]
  have hcongr :
      (∑ p ∈ Finset.antidiagonal w,
        projC.proj p.1 (truncatedExp N s) * projC.proj p.2 (truncatedExp N t)) =
      (∑ p ∈ Finset.antidiagonal w,
        ((w.choose p.1 : ℚ) * (s ^ p.1 * t ^ p.2)) / (Nat.factorial w : ℚ)) • chernGen N ^ w := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [hproj_exp s (by omega), hproj_exp t (by omega), Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, ← pow_add, hp]
    congr 1
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      s ^ p.1 * (Nat.factorial p.1 : ℚ)⁻¹ * (t ^ p.2 * (Nat.factorial p.2 : ℚ)⁻¹)
          = (s ^ p.1 * t ^ p.2) * ((Nat.factorial p.1 : ℚ)⁻¹ * (Nat.factorial p.2 : ℚ)⁻¹) := by
            ring
      _ = ((w.choose p.1 : ℚ) * (s ^ p.1 * t ^ p.2)) / (Nat.factorial w : ℚ) := by
            rw [rat_inv_factorial_mul_eq_choose_div, hp]
            ring
  rw [hcongr]
  congr 1
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, (Commute.all s t).add_pow' w]
  congr 1

/-- Natural-power law `(exp_N(z))^k = exp_N(k z)` in `TruncatedChernAlgebra N`. -/
theorem unipotentExpClass_pow (N k : ℕ) :
    unipotentExpClass N ^ k = truncatedExp N (k : ℚ) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, truncatedExp_zero]
  | succ m ih => rw [pow_succ, ih, unipotentExpClass, truncatedExp_mul, Nat.cast_succ]

/-- Kratzer–Soulé unipotent Adams power law `ψ^k(1 + u_N) = (1 + u_N)^k` in `ℚ[z] / (z^{N+1})`. -/
theorem psi_unipotentExpClass_eq_pow (N k : ℕ) :
    (truncatedChernAction N).psi k (unipotentExpClass N) = unipotentExpClass N ^ k := by
  rw [unipotentExpClass_pow]
  unfold unipotentExpClass truncatedExp
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, chernGen, ← map_pow, truncatedChernAction_mk, map_pow,
    polyAdamsAction_X, smul_pow, ← Ideal.Quotient.mkₐ_eq_mk ℚ, map_smul, map_pow,
    Ideal.Quotient.mkₐ_eq_mk, smul_smul, one_pow]
  congr 1
  ring

end TruncatedChernWitness

/-! ### 6. Sharpness Counterexamples -/

section Counterexamples

/-- Unital `ℤ`-linear Adams module action on `ℤ × ℤ` given by `ψ^k(a, b) = (b + k (a - b), b)`,
fixing `1 = (1, 1)` and scaling `(1, 0)` by `k`, yet failing to be multiplicative for `k ≥ 2`. -/
def nonMulAdamsAction : AdamsModuleAction ℤ (ℤ × ℤ) where
  psi k := (LinearMap.snd ℤ ℤ ℤ + (k : ℤ) • (LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ)).prod
    (LinearMap.snd ℤ ℤ ℤ)
  psi_one := by
    apply LinearMap.ext
    intro p
    ext
    · change p.2 + (1 : ℤ) * (p.1 - p.2) = p.1
      ring
    · rfl
  psi_mul {k m} _ _ := by
    apply LinearMap.ext
    intro p
    ext
    · change p.2 + (k : ℤ) * ((p.2 + (m : ℤ) * (p.1 - p.2)) - p.2) =
        p.2 + ((k * m : ℕ) : ℤ) * (p.1 - p.2)
      push_cast
      ring
    · rfl

/-- Sharpness Counterexample 1: `nonMulAdamsAction` satisfies `1 ∈ A^{(0)}` and `(1, 0) ∈ A^{(1)}`,
yet `(1, 0) * (1, 0) ∉ A^{(2)}`, proving `AlgHom` multiplicativity is indispensable. -/
theorem nonMulAdamsAction_violates_gradedMul :
    ((1, 1) : ℤ × ℤ) ∈ modWeightSpace nonMulAdamsAction 0 ∧
      ((1, 0) : ℤ × ℤ) ∈ modWeightSpace nonMulAdamsAction 1 ∧
      (((1, 0) : ℤ × ℤ) * (1, 0)) ∉ modWeightSpace nonMulAdamsAction 2 := by
  refine ⟨fun k _ ↦ ?_, fun k _ ↦ ?_, fun hmem ↦ ?_⟩
  · ext
    · change (1 : ℤ) + (k : ℤ) * (1 - 1) = (k : ℤ) ^ 0 * 1
      ring
    · change (1 : ℤ) = (k : ℤ) ^ 0 * 1
      ring
  · ext
    · change (0 : ℤ) + (k : ℤ) * (1 - 0) = (k : ℤ) ^ 1 * 1
      ring
    · change (0 : ℤ) = (k : ℤ) ^ 1 * 0
      ring
  · have h2 := congr_arg Prod.fst (hmem 2 (by decide : 1 ≤ 2))
    change (0 : ℤ) + (2 : ℤ) * (1 - 0) = (2 : ℤ) ^ 2 * 1 at h2
    omega

/-- Index-`2` mixed-weight parity sublattice `L = {(x, y) ∈ ℤ × ℤ | 2 ∣ (x + y)}`. -/
@[expose]
def parityLattice : Submodule ℤ (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | (2 : ℤ) ∣ p.1 + p.2}
  add_mem' {p q} := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by
    change (p.1 + q.1) + (p.2 + q.2) = 2 * (a + b)
    linarith⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' r p := fun ⟨a, ha⟩ ↦ ⟨r * a, by
    change r * p.1 + r * p.2 = 2 * (r * a)
    calc
      r * p.1 + r * p.2 = r * (p.1 + p.2) := by ring
      _ = r * (2 * a) := by rw [ha]
      _ = 2 * (r * a) := by ring⟩

/-- Integral Adams module action with mixed weights `1` and `3` (`ψ^k(x, y) = (k x, k^3 y)`) on
`parityLattice`. -/
def parityLatticeAction : AdamsModuleAction ℤ parityLattice where
  psi k := LinearMap.restrict
    (((k : ℤ) • LinearMap.fst ℤ ℤ ℤ).prod ((k : ℤ) ^ 3 • LinearMap.snd ℤ ℤ ℤ)) <| by
      intro p hp
      obtain ⟨a, ha⟩ := hp
      have hcube : (2 : ℤ) ∣ (k : ℤ) ^ 3 - (k : ℤ) := by
        rcases Int.even_or_odd (k : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
        · refine ⟨4 * m ^ 3 - m, ?_⟩
          rw [hm]
          ring
        · refine ⟨4 * m ^ 3 + 6 * m ^ 2 + 2 * m, ?_⟩
          rw [hm]
          ring
      obtain ⟨b, hb⟩ := hcube
      refine ⟨(k : ℤ) * a + b * p.2, ?_⟩
      change (k : ℤ) * p.1 + (k : ℤ) ^ 3 * p.2 = 2 * ((k : ℤ) * a + b * p.2)
      calc
        (k : ℤ) * p.1 + (k : ℤ) ^ 3 * p.2
            = (k : ℤ) * (p.1 + p.2) + ((k : ℤ) ^ 3 - (k : ℤ)) * p.2 := by ring
        _ = (k : ℤ) * (2 * a) + (2 * b) * p.2 := by rw [ha, hb]
        _ = 2 * ((k : ℤ) * a + b * p.2) := by ring
  psi_one := by
    ext p
    · change (1 : ℤ) * p.1.1 = p.1.1
      ring
    · change (1 : ℤ) ^ 3 * p.1.2 = p.1.2
      ring
  psi_mul {_ _} _ _ := by
    ext p
    · change (_ : ℤ) * ((_ : ℤ) * p.1.1) = (_ : ℤ) * p.1.1
      push_cast
      ring
    · change (_ : ℤ) ^ 3 * ((_ : ℤ) ^ 3 * p.1.2) = (_ : ℤ) ^ 3 * p.1.2
      push_cast
      ring

/-- Weight-`1` Adams module action `ψ^k(z) = k • z` on `ZMod 2`. -/
def zmodTwoWeightOneAction : AdamsModuleAction ℤ (ZMod 2) where
  psi k := (k : ℤ) • LinearMap.id
  psi_one := by
    ext
    simp
  psi_mul {_ _} _ _ := by
    ext
    simp [mul_smul]

/-- Surjective Adams-equivariant `ℤ`-linear quotient homomorphism `q : parityLattice → ZMod 2`. -/
def parityQuotientHom : AdamsLinearHom parityLatticeAction zmodTwoWeightOneAction where
  toLinearMap := ((Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.fst ℤ ℤ ℤ)).comp
    parityLattice.subtype
  comm_psi {_} _ p := by
    change (((_ : ℤ) * p.1.1 : ℤ) : ZMod 2) = (_ : ℤ) • (p.1.1 : ZMod 2)
    rw [zsmul_eq_mul, Int.cast_mul]

private lemma fst_even_of_mem_parityLattice_weight_one {p : parityLattice}
    (hp : p ∈ modWeightSpace parityLatticeAction 1) : (2 : ℤ) ∣ p.1.1 := by
  have h2 := congr_arg (fun q : parityLattice ↦ q.1.2) (hp 2 (by decide : 1 ≤ 2))
  change (2 : ℤ) ^ 3 * p.1.2 = (2 : ℤ) ^ 1 * p.1.2 at h2
  obtain ⟨a, ha⟩ := p.2
  exact ⟨a, by omega⟩

/-- Sharpness Counterexample 2a: without inverting `2` (or `3! = 6`), `(1, 1) ∈ parityLattice`
does not lie in `L^{(1)} ⊔ L^{(3)}`. -/
theorem parityLattice_not_mem_sup_weights :
    (⟨(1, 1), ⟨(1 : ℤ), by norm_num⟩⟩ : parityLattice) ∉
      modWeightSpace parityLatticeAction 1 ⊔ modWeightSpace parityLatticeAction 3 := by
  intro hmem
  rw [Submodule.mem_sup] at hmem
  obtain ⟨u, hu, v, hv, huv⟩ := hmem
  obtain ⟨a, ha⟩ := fst_even_of_mem_parityLattice_weight_one hu
  have hv_fst_zero : v.1.1 = 0 := by
    have h2 := congr_arg (fun q : parityLattice ↦ q.1.1) (hv 2 (by decide : 1 ≤ 2))
    change (2 : ℤ) * v.1.1 = (2 : ℤ) ^ 3 * v.1.1 at h2
    omega
  have hsum_fst : u.1.1 + v.1.1 = 1 := congr_arg (fun q : parityLattice ↦ q.1.1) huv
  omega

/-- Sharpness Counterexample 2b: `parityQuotientHom : parityLattice → ZMod 2` is surjective and
exact against `0`, yet its weight-`1` restriction `L^{(1)} → (ZMod 2)^{(1)}` fails to be
surjective or exact, showing complete weight projectors are essential. -/
theorem parityLattice_exact_fails_weight_one_exactness :
    Function.Surjective parityQuotientHom.toLinearMap ∧
      Function.Exact parityQuotientHom.toLinearMap
        (AdamsLinearHom.zero zmodTwoWeightOneAction zmodTwoWeightOneAction).toLinearMap ∧
      ¬ Function.Surjective (parityQuotientHom.restrictWeight 1) ∧
      ¬ Function.Exact (parityQuotientHom.restrictWeight 1)
        ((AdamsLinearHom.zero zmodTwoWeightOneAction zmodTwoWeightOneAction).restrictWeight 1) := by
  have hsurj : Function.Surjective parityQuotientHom.toLinearMap := by
    intro z
    fin_cases z
    · exact ⟨⟨(0, 0), ⟨0, by norm_num⟩⟩, rfl⟩
    · exact ⟨⟨(1, 1), ⟨1, by norm_num⟩⟩, rfl⟩
  have hexact : Function.Exact parityQuotientHom.toLinearMap
      (AdamsLinearHom.zero zmodTwoWeightOneAction zmodTwoWeightOneAction).toLinearMap :=
    fun z ↦ ⟨fun _ ↦ hsurj z, fun _ ↦ rfl⟩
  have hone_mem : (1 : ZMod 2) ∈ modWeightSpace zmodTwoWeightOneAction 1 := by
    intro k _
    change (k : ℤ) • (1 : ZMod 2) = (k : ℤ) ^ 1 • (1 : ZMod 2)
    rw [pow_one]
  have hnot_surj : ¬ Function.Surjective (parityQuotientHom.restrictWeight 1) := by
    intro hsurj₁
    obtain ⟨⟨p, hp⟩, hp_eq⟩ := hsurj₁ ⟨1, hone_mem⟩
    have hval : ((p.1.1 : ZMod 2)) = (1 : ZMod 2) := congr_arg Subtype.val hp_eq
    obtain ⟨a, ha⟩ := fst_even_of_mem_parityLattice_weight_one hp
    rw [ha, Int.cast_mul, Int.cast_ofNat] at hval
    have h2zero : (2 : ZMod 2) = 0 := rfl
    rw [h2zero, zero_mul] at hval
    exact zero_ne_one hval
  have hnot_exact : ¬ Function.Exact (parityQuotientHom.restrictWeight 1)
      ((AdamsLinearHom.zero zmodTwoWeightOneAction zmodTwoWeightOneAction).restrictWeight 1) :=
    fun hex₁ ↦ hnot_surj fun y ↦ (hex₁ y).mp rfl
  exact ⟨hsurj, hexact, hnot_surj, hnot_exact⟩

end Counterexamples

end PaperLib.KTheory.AdamsProjector.GradedAlgebraCompat
