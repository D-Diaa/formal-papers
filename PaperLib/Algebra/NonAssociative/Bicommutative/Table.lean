module

public import PaperLib.Algebra.NonAssociative.Bicommutative.SkjelbredSund
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Basis Cohomology and Finite-Dimensional Structure-Table Algebras

Coordinate representations of bicommutative 2-cocycles, 2-coboundaries, annihilators, and
automorphism actions with respect to a finite basis, together with the canonical coordinate-space
structure-table algebra `NonAssocAlgebra.TableAlgebra c` and its central-extension bridge:

1. **Basis bilinear forms and matrices** (`NonAssocAlgebra.BicommutativeAlgebra.basisDelta`,
   `NonAssocAlgebra.BicommutativeAlgebra.bilinMatrix`):
   the elementary basis forms $\Delta_{ij}(b_l, b_m) = \delta_{il}\delta_{jm}$, the linear
   equivalence `(A →ₗ[R] A →ₗ[R] R) ≃ₗ[R] Matrix ι ι R`, the congruence law
   `bilinMatrix b (autActBilin φ θ) = Pᵀ * bilinMatrix b θ * P`, and basis characterizations of
   `IsCocycle`, `coboundarySubmodule`, `cocycleAnnihilator`, and `NonAssocAlgebra.annihilator`.
2. **Coordinate structure-table algebras** (`NonAssocAlgebra.TableAlgebra`):
   the explicit algebra structure on `ι → R` determined by structure constants
   `c : ι → ι → ι → R`, its standard basis `stdBasis`, basis bicommutativity criteria
   (`basisMulRightComm`, `basisMulLeftComm`), nilpotency for strictly upper-triangular tables
   (`isNilpotent_of_strictUpper`), one-generation for triangular tables
   (`isOneGenerated_of_triangular`), matrix isomorphisms (`equivOfMatrix`, `equivOfBasis`), and
   the central-extension coordinate bridge (`extTable`, `centralExtEquivTableAlgebra`).
3. **Bounded-index integer table checks** (`NonAssocAlgebra.allFin`, `NonAssocAlgebra.sumFin`,
   `NonAssocAlgebra.anyFin`):
   lightweight structural recursion over `Fin n` used to verify bicommutativity, nilpotency, and
   one-generation of integer and polynomial structure-table families by kernel reduction.

## Main declarations

- `NonAssocAlgebra.BicommutativeAlgebra.basisDelta`,
  `NonAssocAlgebra.BicommutativeAlgebra.bilinMatrix`,
  `NonAssocAlgebra.BicommutativeAlgebra.bilinMatrix_autActBilin`,
  `NonAssocAlgebra.BicommutativeAlgebra.isCocycle_iff_basis`,
  `NonAssocAlgebra.BicommutativeAlgebra.mem_coboundarySubmodule_iff_basis`,
  `NonAssocAlgebra.BicommutativeAlgebra.mem_cocycleAnnihilator_iff_basis`.
- `NonAssocAlgebra.mem_annihilator_iff_basis`, `NonAssocAlgebra.TableAlgebra`,
  `NonAssocAlgebra.TableAlgebra.stdBasis`, `NonAssocAlgebra.TableAlgebra.finrank_eq`,
  `NonAssocAlgebra.TableAlgebra.basisMulRightComm`,
  `NonAssocAlgebra.TableAlgebra.basisMulLeftComm`,
  `NonAssocAlgebra.TableAlgebra.isBicommutative_of_basis`,
  `NonAssocAlgebra.TableAlgebra.isBicommutative_iff_basis`,
  `NonAssocAlgebra.TableAlgebra.mkBicommutativeRing`,
  `NonAssocAlgebra.TableAlgebra.isNilpotent_of_strictUpper`,
  `NonAssocAlgebra.TableAlgebra.isOneGenerated_of_triangular`,
  `NonAssocAlgebra.TableAlgebra.equivOfMatrix`, `NonAssocAlgebra.TableAlgebra.equivOfBasis`,
  `NonAssocAlgebra.TableAlgebra.extTable`,
  `NonAssocAlgebra.TableAlgebra.centralExtEquivTableAlgebra`.
- `NonAssocAlgebra.allFin`, `NonAssocAlgebra.sumFin`, `NonAssocAlgebra.anyFin`,
  `NonAssocAlgebra.allFin_eq_true`, `NonAssocAlgebra.anyFin_eq_true`.
-/

@[expose] public section

open PaperLib (BicommutativeRing BicommutativeAlgebra)

namespace NonAssocAlgebra

/-! ### 1. Basis bilinear forms, cocycle matrices, and basis criteria -/

namespace BicommutativeAlgebra

section BasisDelta
variable {ι R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Elementary bilinear form $\Delta_{ij}$ with respect to a basis `b`, given by
`(basisDelta b i j) x y = b.repr x i * b.repr y j`. -/
noncomputable def basisDelta (b : Module.Basis ι R A) (i j : ι) : A →ₗ[R] A →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ b.repr x i * b.repr y j)
    (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [mul_left_comm])

@[simp, grind =] theorem basisDelta_apply (b : Module.Basis ι R A) (i j : ι) (x y : A) :
    basisDelta b i j x y = b.repr x i * b.repr y j := rfl

@[grind =] theorem basisDelta_basis [DecidableEq ι] (b : Module.Basis ι R A) (i j l m : ι) :
    basisDelta b i j (b l) (b m) = if l = i ∧ m = j then 1 else 0 := by
  simp only [basisDelta_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hl : l = i <;> by_cases hm : m = j <;> simp [hl, hm]

end BasisDelta

section BilinMatrix
variable {ι R A : Type*} [Fintype ι] [CommRing R] [AddCommGroup A] [Module R A]

/-- Canonical `R`-linear equivalence identifying bilinear forms `A →ₗ[R] A →ₗ[R] R` with
`ι × ι` matrices over `R` via `(bilinMatrix b θ) i j = θ (b i) (b j)`. -/
noncomputable def bilinMatrix (b : Module.Basis ι R A) :
    (A →ₗ[R] A →ₗ[R] R) ≃ₗ[R] Matrix ι ι R where
  toFun θ := Matrix.of fun i j ↦ θ (b i) (b j)
  invFun M := LinearMap.mk₂ R
    (fun x y ↦ ∑ i : ι, ∑ j : ι, b.repr x i * M i j * b.repr y j)
    (fun x₁ x₂ y ↦ by
      simp only [map_add, Finsupp.coe_add, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun r x y ↦ by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun x y₁ y₂ ↦ by
      simp only [map_add, Finsupp.coe_add, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun r x y ↦ by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)
  left_inv θ := by
    ext x y
    dsimp only [LinearMap.mk₂_apply, Matrix.of_apply]
    have hx := (b.sum_repr x).symm
    have hy := (b.sum_repr y).symm
    conv_rhs => rw [hx, hy]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  right_inv M := by
    classical
    ext i j
    simp only [Matrix.of_apply, LinearMap.mk₂_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Ne.symm hkj]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hki]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem bilinMatrix_apply (b : Module.Basis ι R A) (θ : A →ₗ[R] A →ₗ[R] R)
    (i j : ι) : bilinMatrix b θ i j = θ (b i) (b j) := rfl

@[simp, grind =] theorem bilinMatrix_symm_apply (b : Module.Basis ι R A) (M : Matrix ι ι R)
    (x y : A) :
    (bilinMatrix b).symm M x y = ∑ i : ι, ∑ j : ι, b.repr x i * M i j * b.repr y j := rfl

/-- The matrix of `basisDelta b i j` is `Matrix.single i j 1`. -/
theorem bilinMatrix_basisDelta [DecidableEq ι] (b : Module.Basis ι R A) (i j : ι) :
    bilinMatrix b (basisDelta b i j) = Matrix.single i j (1 : R) := by
  ext l m
  simp only [bilinMatrix_apply, basisDelta_basis, Matrix.single_apply]
  by_cases hl : l = i
  · subst hl
    by_cases hm : m = j
    · subst hm; simp
    · simp [hm, Ne.symm hm]
  · simp [hl, Ne.symm hl]

end BilinMatrix

section BilinMatrixFintype
variable {ι R A : Type*} [Fintype ι] [CommRing R] [AddCommGroup A] [Module R A]

/-- Every bilinear form `θ` expands in the elementary `basisDelta b i j` basis. -/
theorem eq_sum_basisDelta (b : Module.Basis ι R A) (θ : A →ₗ[R] A →ₗ[R] R) :
    θ = ∑ i : ι, ∑ j : ι, θ (b i) (b j) • basisDelta b i j := by
  ext x y
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, basisDelta_apply, smul_eq_mul]
  have hx := (b.sum_repr x).symm
  have hy := (b.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end BilinMatrixFintype

section BilinMatrixBicommutative
variable {ι K A : Type*} [Fintype ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- Automorphism action on bilinear forms corresponds to matrix congruence `Pᵀ * M * P`. -/
theorem bilinMatrix_autActBilin [DecidableEq ι] (b : Module.Basis ι K A) (φ : A ≃ₙₐ[K] A)
    (θ : A →ₗ[K] A →ₗ[K] K) :
    let P := LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv φ).toLinearMap
    bilinMatrix b (autActBilin φ θ) = P.transpose * bilinMatrix b θ * P := by
  intro P
  ext i j
  simp only [bilinMatrix_apply, autActBilin_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hfi : φ (b i) = ∑ r : ι, P r i • b r := by
    conv_lhs => rw [← b.sum_repr (φ (b i))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [P, LinearMap.toMatrix_apply]
  have hfj : φ (b j) = ∑ s : ι, P s j • b s := by
    conv_lhs => rw [← b.sum_repr (φ (b j))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [P, LinearMap.toMatrix_apply]
  conv_lhs => rw [hfi, hfj]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

end BilinMatrixBicommutative

section CocycleCriteria
variable {ι R A : Type*} [Finite ι] [CommRing R] [NonUnitalNonAssocRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- A bilinear map `θ : A →ₗ[R] A →ₗ[R] R` is a cocycle iff the cocycle identities hold on
the basis `b`. -/
theorem isCocycle_iff_basis (b : Module.Basis ι R A) (θ : A →ₗ[R] A →ₗ[R] R) :
    IsCocycle R A R θ ↔
      (∀ i j k : ι, θ (b i * b j) (b k) = θ (b i * b k) (b j)) ∧
      (∀ i j k : ι, θ (b i) (b j * b k) = θ (b j) (b i * b k)) := by
  have := Fintype.ofFinite ι
  have hmul_expand : ∀ u v : A,
      u * v = ∑ i : ι, ∑ j : ι, (b.repr u i * b.repr v j) • (b i * b j) := fun u v ↦ by
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  refine ⟨fun h ↦ ⟨fun i j k ↦ h.1 (b i) (b j) (b k), fun i j k ↦ h.2 (b i) (b j) (b k)⟩,
    fun ⟨hR, hL⟩ ↦ ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩⟩
  · have hexpand : ∀ u v w : A, θ (u * v) w =
        ∑ i : ι, ∑ j : ι, ∑ k : ι,
          b.repr u i * b.repr v j * b.repr w k * θ (b i * b j) (b k) := fun u v w ↦ by
      rw [hmul_expand u v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexpand x y z, hexpand x z y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hR i j k]; ring
  · have hexpand : ∀ u v w : A, θ u (v * w) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι,
          b.repr u i * b.repr v j * b.repr w k * θ (b i) (b j * b k) := fun u v w ↦ by
      conv_lhs => rw [← b.sum_repr u]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmul_expand v w]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexpand x y z, hexpand y x z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hL i j k]; ring

end CocycleCriteria

/-- Basis characterization of coboundaries: `θ ∈ B²(A, R)` iff there exist scalars `c : ι → R`
such that `θ (b i) (b j) = ∑ k, c k * b.repr (b i * b j) k` for all `i, j`. -/
theorem mem_coboundarySubmodule_iff_basis {ι R A : Type*} [Fintype ι] [CommRing R]
    [NonUnitalNonAssocRing A] [BicommutativeRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A)
    (θ : cocycleSubmodule R A R) :
    θ ∈ coboundarySubmodule R A R ↔
      ∃ c : ι → R, ∀ i j : ι, θ.1 (b i) (b j) = ∑ k : ι, c k * b.repr (b i * b j) k := by
  rw [mem_coboundarySubmodule_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun k ↦ f (b k), fun i j ↦ ?_⟩
    rw [hf (b i) (b j)]
    conv_lhs => rw [← b.sum_repr (b i * b j)]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · rintro ⟨c, hc⟩
    classical
    refine ⟨b.constr R c, fun x y ↦ ?_⟩
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hr : (b.constr R c) (b j * b i) = ∑ k : ι, c k * b.repr (b j * b i) k := by
      conv_lhs => rw [← b.sum_repr (b j * b i)]
      simp only [map_sum, map_smul, Module.Basis.constr_basis, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hc j i, hr]

/-- Basis characterization of `cocycleAnnihilator θ`. -/
theorem mem_cocycleAnnihilator_iff_basis {ι R A : Type*} [Finite ι] [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] (b : Module.Basis ι R A) (θ : A →ₗ[R] A →ₗ[R] R)
    (x : A) :
    x ∈ cocycleAnnihilator θ ↔ ∀ j : ι, θ x (b j) = 0 ∧ θ (b j) x = 0 := by
  have := Fintype.ofFinite ι
  rw [mem_cocycleAnnihilator_iff]
  refine ⟨fun h j ↦ h (b j), fun h y ↦ ?_⟩
  rw [← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact ⟨Finset.sum_eq_zero fun j _ ↦ by rw [(h j).1, mul_zero],
    Finset.sum_eq_zero fun j _ ↦ by rw [(h j).2, mul_zero]⟩

end BicommutativeAlgebra

/-! ### 2. Finite-dimensional structure-table algebras and kernel check helpers -/

/-- Basis characterization of the two-sided annihilator `annihilator R A`. -/
theorem mem_annihilator_iff_basis {ι R A : Type*} [Finite ι] [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A) (x : A) :
    x ∈ annihilator R A ↔ ∀ j : ι, x * b j = 0 ∧ b j * x = 0 := by
  have := Fintype.ofFinite ι
  rw [mem_annihilator_iff]
  refine ⟨fun h j ↦ h (b j), fun h y ↦ ?_⟩
  rw [← b.sum_repr y]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact ⟨Finset.sum_eq_zero fun j _ ↦ by rw [(h j).1, smul_zero],
    Finset.sum_eq_zero fun j _ ↦ by rw [(h j).2, smul_zero]⟩

/-- Explicit structure-constants algebra on `ι → R` defined by `c : ι → ι → ι → R`, with
basis product `e_i * e_j = ∑ k, c i j k • e_k`. -/
structure TableAlgebra {ι R : Type*} (c : ι → ι → ι → R) where
  /-- Coordinate vector with respect to the standard basis. -/
  coords : ι → R

namespace TableAlgebra

@[ext] theorem ext {ι R : Type*} {c : ι → ι → ι → R} {x y : TableAlgebra c}
    (h : x.coords = y.coords) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

section Ring
variable {ι R : Type*} [Fintype ι] [CommRing R] {c : ι → ι → ι → R}

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (TableAlgebra c) where
  zero := ⟨0⟩
  add x y := ⟨x.coords + y.coords⟩
  neg x := ⟨-x.coords⟩
  sub x y := ⟨x.coords - y.coords⟩
  nsmul n x := ⟨n • x.coords⟩
  zsmul n x := ⟨n • x.coords⟩
  mul x y := ⟨fun k ↦ ∑ i : ι, ∑ j : ι, x.coords i * y.coords j * c i j k⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change (Int.ofNat (n + 1)) • x.coords = (Int.ofNat n) • x.coords + x.coords
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n) • x.coords = -((Int.ofNat (n + 1)) • x.coords)
    rw [Int.ofNat_eq_natCast, negSucc_zsmul, natCast_zsmul])
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  left_distrib x y z := by
    ext k
    change (∑ i : ι, ∑ j : ι, x.coords i * (y.coords j + z.coords j) * c i j k) =
      (∑ i : ι, ∑ j : ι, x.coords i * y.coords j * c i j k) +
      (∑ i : ι, ∑ j : ι, x.coords i * z.coords j * c i j k)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  right_distrib x y z := by
    ext k
    change (∑ i : ι, ∑ j : ι, (x.coords i + y.coords i) * z.coords j * c i j k) =
      (∑ i : ι, ∑ j : ι, x.coords i * z.coords j * c i j k) +
      (∑ i : ι, ∑ j : ι, y.coords i * z.coords j * c i j k)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  zero_mul y := ext (funext fun k ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    change (0 : R) * y.coords j * c i j k = 0
    rw [zero_mul, zero_mul])
  mul_zero x := ext (funext fun k ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    change x.coords i * (0 : R) * c i j k = 0
    rw [mul_zero, zero_mul])

instance instModule : Module R (TableAlgebra c) where
  smul r x := ⟨fun i ↦ r * x.coords i⟩
  one_smul x := ext (funext fun i ↦ one_mul (x.coords i))
  mul_smul r s x := ext (funext fun i ↦ mul_assoc r s (x.coords i))
  smul_zero r := ext (funext fun _ ↦ mul_zero r)
  smul_add r x y := ext (funext fun i ↦ mul_add r (x.coords i) (y.coords i))
  add_smul r s x := ext (funext fun i ↦ add_mul r s (x.coords i))
  zero_smul x := ext (funext fun i ↦ zero_mul (x.coords i))

@[simp, grind =] theorem coords_zero (i : ι) : (0 : TableAlgebra c).coords i = 0 := rfl

@[simp, grind =] theorem coords_add (x y : TableAlgebra c) (i : ι) :
    (x + y).coords i = x.coords i + y.coords i := rfl

@[simp, grind =] theorem coords_neg (x : TableAlgebra c) (i : ι) :
    (-x).coords i = -x.coords i := rfl

@[simp, grind =] theorem coords_sub (x y : TableAlgebra c) (i : ι) :
    (x - y).coords i = x.coords i - y.coords i := rfl

@[simp, grind =] theorem coords_smul (r : R) (x : TableAlgebra c) (i : ι) :
    (r • x).coords i = r * x.coords i := rfl

@[simp, grind =] theorem coords_mul (x y : TableAlgebra c) (k : ι) :
    (x * y).coords k = ∑ i : ι, ∑ j : ι, x.coords i * y.coords j * c i j k := rfl

instance instIsScalarTower : IsScalarTower R (TableAlgebra c) (TableAlgebra c) where
  smul_assoc r x y := by
    ext k
    change ((r • x) * y).coords k = r * (x * y).coords k
    simp only [coords_mul, coords_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

instance instSMulCommClass : SMulCommClass R (TableAlgebra c) (TableAlgebra c) where
  smul_comm r x y := by
    ext k
    change r * (x * y).coords k = (x * (r • y)).coords k
    simp only [coords_mul, coords_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Canonical `R`-linear equivalence identifying `TableAlgebra c` with `ι → R`. -/
def toFunLinearEquiv : TableAlgebra c ≃ₗ[R] (ι → R) where
  toFun := coords
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toFunLinearEquiv_apply (x : TableAlgebra c) :
    (toFunLinearEquiv (ι := ι) (R := R) (c := c)) x = x.coords := rfl

@[simp, grind =] theorem toFunLinearEquiv_symm_apply (v : ι → R) :
    (toFunLinearEquiv (ι := ι) (R := R) (c := c)).symm v = ⟨v⟩ := rfl

/-- Standard basis of `TableAlgebra c` indexed by `ι`. -/
noncomputable def stdBasis (c : ι → ι → ι → R) : Module.Basis ι R (TableAlgebra c) :=
  (Pi.basisFun R ι).map toFunLinearEquiv.symm

@[simp, grind =] theorem stdBasis_apply_coords [DecidableEq ι] (i j : ι) :
    (stdBasis c i).coords j = if j = i then 1 else 0 := by
  simp only [stdBasis, Module.Basis.map_apply, Pi.basisFun_apply, toFunLinearEquiv_symm_apply,
    Pi.single_apply]

@[simp, grind =] theorem stdBasis_repr_apply (x : TableAlgebra c) (i : ι) :
    (stdBasis c).repr x i = x.coords i := by
  change ((Pi.basisFun R ι).map (toFunLinearEquiv (c := c)).symm).repr x i = x.coords i
  rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  rfl

@[grind =] theorem stdBasis_mul_stdBasis (i j k : ι) :
    (stdBasis c i * stdBasis c j).coords k = c i j k := by
  classical
  simp only [coords_mul, stdBasis_apply_coords]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro a _ hai
    exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Dimension of `TableAlgebra c` over a field `K`. -/
theorem finrank_eq {K : Type*} [Field K] (d : ι → ι → ι → K) :
    Module.finrank K (TableAlgebra d) = Fintype.card ι :=
  Module.finrank_eq_card_basis (stdBasis d)

/-- Basis right-commutativity condition on structure constants `c`. -/
def basisMulRightComm (c : ι → ι → ι → R) : Prop :=
  ∀ i j k l : ι, (∑ r : ι, c i j r * c r k l) = ∑ r : ι, c i k r * c r j l

/-- Basis left-commutativity condition on structure constants `c`. -/
def basisMulLeftComm (c : ι → ι → ι → R) : Prop :=
  ∀ i j k l : ι, (∑ r : ι, c j k r * c i r l) = ∑ r : ι, c i k r * c j r l

/-- A structure-table algebra satisfies the bicommutative identities if `basisMulRightComm c`
and `basisMulLeftComm c` hold. -/
theorem isBicommutative_of_basis
    (hR : basisMulRightComm c) (hL : basisMulLeftComm c) :
    (∀ x y z : TableAlgebra c, (x * y) * z = (x * z) * y) ∧
      (∀ x y z : TableAlgebra c, x * (y * z) = y * (x * z)) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · ext l
    simp only [coords_mul]
    simp_rw [Finset.sum_mul]
    have hexpand : ∀ a b d : TableAlgebra c,
        (∑ r : ι, ∑ k : ι, ∑ i : ι, ∑ j : ι,
          a.coords i * b.coords j * c i j r * d.coords k * c r k l) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι,
          a.coords i * b.coords j * d.coords k * (∑ r : ι, c i j r * c r k l) := fun a b d ↦ by
      rw [Finset.sum_comm]
      calc ∑ k : ι, ∑ r : ι, ∑ i : ι, ∑ j : ι,
            a.coords i * b.coords j * c i j r * d.coords k * c r k l
          = ∑ k : ι, ∑ i : ι, ∑ j : ι, ∑ r : ι,
              a.coords i * b.coords j * c i j r * d.coords k * c r k l := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
        _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ r : ι,
              a.coords i * b.coords j * c i j r * d.coords k * c r k l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hexpand x y z, hexpand x z y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hR i j k l]; ring
  · ext l
    simp only [coords_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hexpand : ∀ a b d : TableAlgebra c,
        (∑ i : ι, ∑ r : ι, ∑ j : ι, ∑ k : ι,
          a.coords i * (b.coords j * d.coords k * c j k r) * c i r l) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι,
          a.coords i * b.coords j * d.coords k * (∑ r : ι, c j k r * c i r l) := fun a b d ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hexpand x y z, hexpand y x z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hL i j k l]; ring

/-- A structure-table algebra satisfies the bicommutative identities iff `basisMulRightComm c`
and `basisMulLeftComm c` hold. -/
theorem isBicommutative_iff_basis :
    ((∀ x y z : TableAlgebra c, (x * y) * z = (x * z) * y) ∧
      (∀ x y z : TableAlgebra c, x * (y * z) = y * (x * z))) ↔
      basisMulRightComm c ∧ basisMulLeftComm c := by
  refine ⟨fun ⟨hR, hL⟩ ↦ ⟨fun i j k l ↦ ?_, fun i j k l ↦ ?_⟩,
    fun ⟨hR, hL⟩ ↦ isBicommutative_of_basis hR hL⟩
  · classical
    have h := congrArg (TableAlgebra.coords · l)
      (hR (stdBasis c i) (stdBasis c j) (stdBasis c k))
    have hcalc : ∀ a b d : ι,
        ((stdBasis c a * stdBasis c b) * stdBasis c d).coords l =
          ∑ r : ι, c a b r * c r d l := fun a b d ↦ by
      rw [coords_mul]
      simp only [stdBasis_mul_stdBasis, stdBasis_apply_coords]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single d]
      · simp
      · intro s _ hsd; simp [hsd]
      · intro hd; exact (hd (Finset.mem_univ d)).elim
    rw [hcalc i j k, hcalc i k j] at h
    exact h
  · classical
    have h := congrArg (TableAlgebra.coords · l)
      (hL (stdBasis c i) (stdBasis c j) (stdBasis c k))
    have hcalc : ∀ a b d : ι,
        (stdBasis c a * (stdBasis c b * stdBasis c d)).coords l =
          ∑ r : ι, c b d r * c a r l := fun a b d ↦ by
      rw [coords_mul]
      simp only [stdBasis_mul_stdBasis, stdBasis_apply_coords]
      rw [Finset.sum_eq_single a]
      · simp
      · intro s _ hsa
        exact Finset.sum_eq_zero fun r _ ↦ by simp [hsa]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [hcalc i j k, hcalc j i k] at h
    exact h

/-- Construct a `BicommutativeRing (TableAlgebra c)` from `basisMulRightComm c` and
`basisMulLeftComm c`. -/
theorem mkBicommutativeRing (hR : basisMulRightComm c) (hL : basisMulLeftComm c) :
    BicommutativeRing (TableAlgebra c) :=
  BicommutativeAlgebra.mkOfIdentities
    (isBicommutative_of_basis hR hL).1 (isBicommutative_of_basis hR hL).2

/-- Equality of structure constants induces an algebra isomorphism `TableAlgebra c₁ ≃ₙₐ[R]
TableAlgebra c₂`. -/
def equivOfTableEq {c₁ c₂ : ι → ι → ι → R} (h : c₁ = c₂) :
    TableAlgebra c₁ ≃ₙₐ[R] TableAlgebra c₂ where
  toFun x := ⟨x.coords⟩
  invFun y := ⟨y.coords⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by ext k; simp [h]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem equivOfTableEq_apply_coords {c₁ c₂ : ι → ι → ι → R} (h : c₁ = c₂)
    (x : TableAlgebra c₁) (i : ι) : (equivOfTableEq h x).coords i = x.coords i := rfl

/-- Any algebra `A` with finite basis `b` is isomorphic to `TableAlgebra` with structure constants
`fun i j k ↦ b.repr (b i * b j) k`. -/
noncomputable def equivOfBasis {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (b : Module.Basis ι R A) :
    A ≃ₙₐ[R] TableAlgebra (fun i j k ↦ b.repr (b i * b j) k) :=
  let e : A ≃ₗ[R] TableAlgebra (fun i j k ↦ b.repr (b i * b j) k) :=
    b.equivFun.trans toFunLinearEquiv.symm
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := e.map_smul
    map_mul' := fun x y ↦ by
      ext k
      change (Finsupp.lapply k : (ι →₀ R) →ₗ[R] R) (b.repr (x * y)) =
        ∑ i : ι, ∑ j : ι, b.repr x i * b.repr y j * b.repr (b i * b j) k
      conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
        Finsupp.lapply_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }

@[simp, grind =] theorem equivOfBasis_apply_coords {A : Type*} [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (b : Module.Basis ι R A)
    (x : A) (i : ι) : (equivOfBasis b x).coords i = b.repr x i := rfl

@[simp, grind =] theorem equivOfBasis_basis {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (b : Module.Basis ι R A) (i : ι) :
    equivOfBasis b (b i) = stdBasis (fun i j k ↦ b.repr (b i * b j) k) i := by
  classical
  ext j
  simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

/-- Construct a non-unital algebra equivalence `TableAlgebra c ≃ₙₐ[R] TableAlgebra d` from
mutually inverse matrices `P : Matrix κ ι R` and `Q : Matrix ι κ R` satisfying the basis
multiplication compatibility condition. -/
def equivOfMatrix {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (c : ι → ι → ι → R) (d : κ → κ → κ → R) (P : Matrix κ ι R) (Q : Matrix ι κ R)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hmul : ∀ i j : ι, ∀ l : κ,
      (∑ a : κ, ∑ b : κ, P a i * P b j * d a b l) = ∑ k : ι, c i j k * P l k) :
    TableAlgebra c ≃ₙₐ[R] TableAlgebra d where
  toFun x := ⟨P.mulVec x.coords⟩
  invFun y := ⟨Q.mulVec y.coords⟩
  left_inv x := by
    ext i
    simp [Matrix.mulVec_mulVec, hQP]
  right_inv y := by
    ext l
    simp [Matrix.mulVec_mulVec, hPQ]
  map_add' x y := by
    ext l
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext l
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  map_mul' x y := by
    ext l
    simp only [Matrix.mulVec, dotProduct, coords_mul]
    have hlhs :
        (∑ k : ι, P l k * ∑ i : ι, ∑ j : ι, x.coords i * y.coords j * c i j k) =
          ∑ i : ι, ∑ j : ι, x.coords i * y.coords j * ∑ k : ι, c i j k * P l k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs :
        (∑ a : κ, ∑ b : κ,
            (∑ i : ι, P a i * x.coords i) * (∑ j : ι, P b j * y.coords j) * d a b l) =
          ∑ i : ι, ∑ j : ι, x.coords i * y.coords j *
            ∑ a : κ, ∑ b : κ, P a i * P b j * d a b l := by
      have hterm : ∀ a b : κ,
          (∑ i : ι, P a i * x.coords i) * (∑ j : ι, P b j * y.coords j) * d a b l =
            ∑ i : ι, ∑ j : ι, x.coords i * y.coords j * (P a i * P b j * d a b l) := fun a b ↦ by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm]
      rw [show (∑ a : κ, ∑ b : κ, ∑ i : ι, ∑ j : ι,
            x.coords i * y.coords j * (P a i * P b j * d a b l)) =
          ∑ a : κ, ∑ i : ι, ∑ b : κ, ∑ j : ι,
            x.coords i * y.coords j * (P a i * P b j * d a b l) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (∑ a : κ, ∑ b : κ, ∑ j : ι,
            x.coords i * y.coords j * (P a i * P b j * d a b l)) =
          ∑ a : κ, ∑ j : ι, ∑ b : κ,
            x.coords i * y.coords j * (P a i * P b j * d a b l) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmul i j l]

@[simp, grind =] theorem equivOfMatrix_apply_coords {κ : Type*} [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (c : ι → ι → ι → R) (d : κ → κ → κ → R)
    (P : Matrix κ ι R) (Q : Matrix ι κ R) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hmul : ∀ i j : ι, ∀ l : κ,
      (∑ a : κ, ∑ b : κ, P a i * P b j * d a b l) = ∑ k : ι, c i j k * P l k)
    (x : TableAlgebra c) (l : κ) :
    (equivOfMatrix c d P Q hPQ hQP hmul x).coords l = ∑ i : ι, P l i * x.coords i := rfl

@[simp, grind =] theorem equivOfMatrix_symm_apply_coords {κ : Type*} [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (c : ι → ι → ι → R) (d : κ → κ → κ → R)
    (P : Matrix κ ι R) (Q : Matrix ι κ R) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hmul : ∀ i j : ι, ∀ l : κ,
      (∑ a : κ, ∑ b : κ, P a i * P b j * d a b l) = ∑ k : ι, c i j k * P l k)
    (y : TableAlgebra d) (i : ι) :
    ((equivOfMatrix c d P Q hPQ hQP hmul).symm y).coords i = ∑ l : κ, Q i l * y.coords l := rfl

end Ring

section NilpotencyAndOneGen
variable {R : Type*} [CommRing R]

private def vanishBelow (n : ℕ) (c : Fin n → Fin n → Fin n → R) (d : ℕ) :
    Submodule R (TableAlgebra c) where
  carrier := {x | ∀ k : Fin n, k.val < d → x.coords k = 0}
  zero_mem' k _ := rfl
  add_mem' {x y} hx hy k hk := by change (x + y).coords k = 0; simp [hx k hk, hy k hk]
  smul_mem' r {x} hx k hk := by change (r • x).coords k = 0; simp [hx k hk]

/-- Any strictly upper-triangular structure-table algebra (`c i j k ≠ 0 → max i j < k`) over
any commutative ring is nilpotent (`lowerPower R (TableAlgebra c) (2^n) = ⊥`). -/
theorem isNilpotent_of_strictUpper {n : ℕ} (c : Fin n → Fin n → Fin n → R)
    (hc : ∀ i j k : Fin n, c i j k ≠ 0 → max i.val j.val < k.val) :
    NonAssocAlgebra.IsNilpotent R (TableAlgebra c) := by
  have hvanish : ∀ d m : ℕ, 2 ^ d ≤ m →
      NonAssocAlgebra.lowerPower R (TableAlgebra c) m ≤ vanishBelow n c d := by
    intro d
    induction d with
    | zero =>
      intro _ _ x _ k hk
      exact False.elim (Nat.not_lt_zero k.val hk)
    | succ d ih =>
      intro m hm
      have hm2 : 2 ≤ m := by
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      rw [NonAssocAlgebra.lowerPower_eq_iSup R (TableAlgebra c) hm2]
      refine iSup₂_le fun i hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      rw [NonAssocAlgebra.mulSubmodule_le_iff]
      intro a ha b hb k hk
      rw [coords_mul]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hcpq : c p q k = 0
      · simp [hcpq]
      · have hmax := hc p q k hcpq
        have hp_lt : p.val < d := by omega
        have hq_lt : q.val < d := by omega
        have hhalf : 2 ^ d ≤ i ∨ 2 ^ d ≤ m - i := by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        rcases hhalf with hi_ge | hj_ge
        · have hap : a.coords p = 0 := ih i hi_ge ha p hp_lt
          simp [hap]
        · have hbq : b.coords q = 0 := ih (m - i) hj_ge hb q hq_lt
          simp [hbq]
  refine ⟨2 ^ n, Nat.one_le_two_pow, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  ext k
  exact hvanish n (2 ^ n) le_rfl hx k k.isLt

/-- Any triangular structure-table algebra in which every higher basis vector `e_k` (`k > 0`)
appears with unit coefficient in some product `e_i * e_j` (`i, j < k`) with no higher components
`l > k` is one-generated by `e_0`. -/
theorem isOneGenerated_of_triangular {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin n → R)
    (hc : ∀ k : Fin n, 0 < k.val → ∃ i j : Fin n,
      i.val < k.val ∧ j.val < k.val ∧ c i j k = 1 ∧ ∀ l : Fin n, k.val < l.val → c i j l = 0) :
    NonAssocAlgebra.IsOneGenerated R (TableAlgebra c) := by
  let x₀ : TableAlgebra c := stdBasis c ⟨0, hn⟩
  let S : NonUnitalSubalgebra R (TableAlgebra c) := NonUnitalAlgebra.adjoin R {x₀}
  have hbasis : ∀ m : ℕ, ∀ k : Fin n, k.val ≤ m → stdBasis c k ∈ S := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
      subst hk0
      exact NonUnitalAlgebra.self_mem_adjoin_singleton R x₀
    | succ m ih =>
      intro k hk
      by_cases hk_le : k.val ≤ m
      · exact ih k hk_le
      · have hk_pos : 0 < k.val := by omega
        obtain ⟨i, j, hik, hjk, h1, h0⟩ := hc k hk_pos
        have hiS : stdBasis c i ∈ S := ih i (by omega)
        have hjS : stdBasis c j ∈ S := ih j (by omega)
        have hmulS : stdBasis c i * stdBasis c j ∈ S := S.mul_mem hiS hjS
        have hlowS : (∑ l : Fin n, if l.val < k.val then c i j l • stdBasis c l else 0) ∈ S :=
          S.sum_mem fun l _ ↦ by
            split_ifs with hl
            · exact S.smul_mem (c i j l) (ih l (by omega))
            · exact S.zero_mem
        have heq : stdBasis c k =
            stdBasis c i * stdBasis c j -
              ∑ l : Fin n, if l.val < k.val then c i j l • stdBasis c l else 0 := by
          apply eq_sub_of_add_eq'
          ext r
          simp only [coords_add, stdBasis_mul_stdBasis, stdBasis_apply_coords]
          have hsumr :
              (∑ l : Fin n, if l.val < k.val then c i j l • stdBasis c l else 0).coords r =
                if r.val < k.val then c i j r else 0 := by
            have hlin : (toFunLinearEquiv (R := R) (c := c))
                (∑ l : Fin n, if l.val < k.val then c i j l • stdBasis c l else 0) r =
                ∑ l : Fin n,
                  (if l.val < k.val then c i j l * (if r = l then 1 else 0) else 0) := by
              rw [map_sum]
              simp only [Finset.sum_apply, toFunLinearEquiv_apply]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              by_cases hl : l.val < k.val
              · simp [hl, stdBasis_apply_coords]
              · simp [hl]
            rw [toFunLinearEquiv_apply] at hlin
            rw [hlin, Finset.sum_eq_single r]
            · split_ifs with hlt hrr
              · simp
              · exfalso; exact hrr rfl
              · simp
            · intro l _ hlr
              split_ifs with hl hrl
              · exfalso; exact hlr hrl.symm
              · simp
              · simp
            · intro hr
              exact (hr (Finset.mem_univ r)).elim
          rw [hsumr]
          rcases lt_trichotomy r.val k.val with hlt | heqr | hgt
          · have hrne : r ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
            simp [hlt, hrne]
          · have hrk : r = k := Fin.ext heqr
            subst hrk
            simp [h1]
          · have hrne : r ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hgt
            have hnotlt : ¬ r.val < k.val := by omega
            simp [hnotlt, hrne, h0 r hgt]
        rw [heq]
        exact S.sub_mem hmulS hlowS
  refine ⟨x₀, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx_repr : x = ∑ k : Fin n, x.coords k • stdBasis c k := by
    ext r
    have h1 := (stdBasis c).sum_repr x
    conv_lhs => rw [← h1]
    simp [stdBasis_repr_apply]
  rw [hx_repr]
  exact S.sum_mem fun k _ ↦ S.smul_mem (x.coords k) (hbasis n k (Nat.le_of_lt k.isLt))

end NilpotencyAndOneGen

section CentralExtBridge
variable {R : Type*} [CommRing R]

/-- Extended structure constants on `Fin (n + s)` encoding the central extension of
`TableAlgebra c` by `s` basis elements with scalar cocycle matrices
`m : Fin s → Fin n → Fin n → R`. -/
def extTable {n s : ℕ} (c : Fin n → Fin n → Fin n → R) (m : Fin s → Fin n → Fin n → R)
    (i j k : Fin (n + s)) : R :=
  if hi : i.val < n then
    if hj : j.val < n then
      if hk : k.val < n then c ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
      else m ⟨k.val - n, by omega⟩ ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else 0
  else 0

/-- Canonical isomorphism identifying `BicommutativeAlgebra.CentralExt θ` over
`TableAlgebra c` with `TableAlgebra (extTable c m)` whenever `θ` has coordinate matrix `m`. -/
noncomputable def centralExtEquivTableAlgebra {n s : ℕ} {c : Fin n → Fin n → Fin n → R}
    {m : Fin s → Fin n → Fin n → R}
    {θ : TableAlgebra c →ₗ[R] TableAlgebra c →ₗ[R] (Fin s → R)}
    (hm : ∀ i j : Fin n, ∀ r : Fin s, θ (stdBasis c i) (stdBasis c j) r = m r i j) :
    BicommutativeAlgebra.CentralExt θ ≃ₙₐ[R] TableAlgebra (extTable c m) where
  toFun x := ⟨Fin.append x.fst.coords x.snd⟩
  invFun y := ⟨⟨fun i ↦ y.coords (Fin.castAdd s i)⟩, fun r ↦ y.coords (Fin.natAdd n r)⟩
  left_inv x := BicommutativeAlgebra.CentralExt.ext
    (by ext i; exact Fin.append_left x.fst.coords x.snd i)
    (funext fun r ↦ Fin.append_right x.fst.coords x.snd r)
  right_inv y := by
    ext k
    dsimp only
    by_cases hk : k.val < n
    · have hk' : k = Fin.castAdd s ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hk', Fin.append_left]
    · have hk' : k = Fin.natAdd n ⟨k.val - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [hk', Fin.append_right]
  map_add' x y := by
    ext k
    dsimp only [coords_add]
    by_cases hk : k.val < n
    · have hk' : k = Fin.castAdd s ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hk', Fin.append_left, Fin.append_left, Fin.append_left]
      simp [BicommutativeAlgebra.CentralExt.add_fst]
    · have hk' : k = Fin.natAdd n ⟨k.val - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [hk', Fin.append_right, Fin.append_right, Fin.append_right]
      simp [BicommutativeAlgebra.CentralExt.add_snd]
  map_smul' r x := by
    ext k
    dsimp only [coords_smul]
    by_cases hk : k.val < n
    · have hk' : k = Fin.castAdd s ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hk', Fin.append_left, Fin.append_left]
      simp [BicommutativeAlgebra.CentralExt.smul_fst]
    · have hk' : k = Fin.natAdd n ⟨k.val - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [hk', Fin.append_right, Fin.append_right]
      simp [BicommutativeAlgebra.CentralExt.smul_snd]
  map_mul' x y := by
    ext k
    dsimp only
    rw [coords_mul, Fin.sum_univ_add]
    have hkill_i : (∑ r : Fin s, ∑ q : Fin (n + s),
        Fin.append x.fst.coords x.snd (Fin.natAdd n r) *
          Fin.append y.fst.coords y.snd q *
          extTable c m (Fin.natAdd n r) q k) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [extTable]
    rw [hkill_i, add_zero]
    have hsplit_j : ∀ i : Fin n, (∑ q : Fin (n + s),
        Fin.append x.fst.coords x.snd (Fin.castAdd s i) *
          Fin.append y.fst.coords y.snd q *
          extTable c m (Fin.castAdd s i) q k) =
        ∑ j : Fin n, x.fst.coords i * y.fst.coords j *
          extTable c m (Fin.castAdd s i) (Fin.castAdd s j) k := fun i ↦ by
      rw [Fin.sum_univ_add]
      have hkill_j : (∑ r : Fin s,
          Fin.append x.fst.coords x.snd (Fin.castAdd s i) *
            Fin.append y.fst.coords y.snd (Fin.natAdd n r) *
            extTable c m (Fin.castAdd s i) (Fin.natAdd n r) k) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [extTable]
      rw [hkill_j, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_left]
    simp_rw [hsplit_j]
    by_cases hk : k.val < n
    · have hk' : k = Fin.castAdd s ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hk', Fin.append_left, BicommutativeAlgebra.CentralExt.mul_fst, coords_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [extTable, hk]
    · have hk' : k = Fin.natAdd n ⟨k.val - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [hk', Fin.append_right, BicommutativeAlgebra.CentralExt.mul_snd]
      have hx_repr : x.fst = ∑ i : Fin n, x.fst.coords i • stdBasis c i := by
        conv_lhs => rw [← (stdBasis c).sum_repr x.fst]
        simp_rw [stdBasis_repr_apply]
      have hy_repr : y.fst = ∑ j : Fin n, y.fst.coords j • stdBasis c j := by
        conv_lhs => rw [← (stdBasis c).sum_repr y.fst]
        simp_rw [stdBasis_repr_apply]
      conv_lhs => rw [hx_repr, hy_repr]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hm i j ⟨k.val - n, by omega⟩]
      simp [extTable]; ring

end CentralExtBridge

end TableAlgebra

/-! ### 3. Bounded-index structural decision helpers and integer-table lifts -/

/-- Structural conjunction over `Fin n`, reducing closed `Bool` checks by `rfl`. -/
def allFin : ∀ n : ℕ, (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p 0 && allFin n (fun i ↦ p i.succ)

/-- Lifting theorem from `allFin n p = true` to universal quantification over `Fin n`. -/
theorem allFin_eq_true : ∀ {n : ℕ} {p : Fin n → Bool},
    allFin n p = true → ∀ i : Fin n, p i = true
  | 0, _, _, i => Fin.elim0 i
  | n + 1, p, h, i => by
    simp only [allFin, Bool.and_eq_true] at h
    exact Fin.cases h.1 (fun j ↦ allFin_eq_true h.2 j) i

/-- Structural disjunction over `Fin n`, reducing closed `Bool` checks by `rfl`. -/
def anyFin : ∀ n : ℕ, (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p 0 || anyFin n (fun i ↦ p i.succ)

/-- Lifting theorem from `anyFin n p = true` to existential quantification over `Fin n`. -/
theorem anyFin_eq_true : ∀ {n : ℕ} {p : Fin n → Bool},
    anyFin n p = true → ∃ i : Fin n, p i = true
  | 0, _, h => by simp [anyFin] at h
  | n + 1, p, h => by
    simp only [anyFin, Bool.or_eq_true] at h
    rcases h with h0 | hsucc
    · exact ⟨0, h0⟩
    · obtain ⟨j, hj⟩ := anyFin_eq_true hsucc
      exact ⟨j.succ, hj⟩

/-- Structural sum over `Fin n` avoiding `Finset.univ` indirection during kernel reduction. -/
def sumFin {α : Type*} [Zero α] [Add α] : ∀ n : ℕ, (Fin n → α) → α
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i ↦ f i.succ)

/-- Equality between structural `sumFin` and `Finset.univ` sum `∑ i : Fin n, f i`. -/
theorem sumFin_eq_sum {α : Type*} [AddCommMonoid α] :
    ∀ {n : ℕ} (f : Fin n → α), sumFin n f = ∑ i : Fin n, f i
  | 0, _ => by simp [sumFin]
  | n + 1, f => by
    rw [sumFin, Fin.sum_univ_succ, sumFin_eq_sum]

namespace TableAlgebra

section KernelChecks

/-- Integer right-commutativity discrepancy between two structure tables `a` and `b`. -/
def rightBilDiff {n : ℕ} (a b : Fin n → Fin n → Fin n → ℤ) (i j k l : Fin n) : ℤ :=
  sumFin n (fun r ↦ a i j r * b r k l) - sumFin n (fun r ↦ a i k r * b r j l)

/-- Integer left-commutativity discrepancy between two structure tables `a` and `b`. -/
def leftBilDiff {n : ℕ} (a b : Fin n → Fin n → Fin n → ℤ) (i j k l : Fin n) : ℤ :=
  sumFin n (fun r ↦ a j k r * b i r l) - sumFin n (fun r ↦ a i k r * b j r l)

private theorem sum_add_three {n : ℕ} {R : Type*} [CommRing R]
    (a₀ a₁ a₂ b₀ b₁ b₂ : Fin n → R) (t₁ t₂ : R) :
    (∑ r : Fin n, (a₀ r + t₁ * a₁ r + t₂ * a₂ r) * (b₀ r + t₁ * b₁ r + t₂ * b₂ r)) =
      (∑ r : Fin n, a₀ r * b₀ r) +
        t₁ * (∑ r : Fin n, (a₀ r * b₁ r + a₁ r * b₀ r)) +
        t₂ * (∑ r : Fin n, (a₀ r * b₂ r + a₂ r * b₀ r)) +
        (t₁ * t₁) * (∑ r : Fin n, a₁ r * b₁ r) +
        (t₁ * t₂) * (∑ r : Fin n, (a₁ r * b₂ r + a₂ r * b₁ r)) +
        (t₂ * t₂) * (∑ r : Fin n, a₂ r * b₂ r) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private theorem sum_intCast_single_right {n : ℕ} {R : Type*} [CommRing R]
    (a b : Fin n → Fin n → Fin n → ℤ) (i j k l : Fin n)
    (h : rightBilDiff a b i j k l = 0) :
    (∑ r : Fin n, (a i j r : R) * (b r k l : R)) =
      ∑ r : Fin n, (a i k r : R) * (b r j l : R) := by
  have h1 := congrArg (Int.cast (R := R)) h
  simpa [rightBilDiff, sumFin_eq_sum, sub_eq_zero] using h1

private theorem sum_intCast_single_left {n : ℕ} {R : Type*} [CommRing R]
    (a b : Fin n → Fin n → Fin n → ℤ) (i j k l : Fin n)
    (h : leftBilDiff a b i j k l = 0) :
    (∑ r : Fin n, (a j k r : R) * (b i r l : R)) =
      ∑ r : Fin n, (a i k r : R) * (b j r l : R) := by
  have h1 := congrArg (Int.cast (R := R)) h
  simpa [leftBilDiff, sumFin_eq_sum, sub_eq_zero] using h1

private theorem sum_intCast_mul_diff_right {n : ℕ} {R : Type*} [CommRing R]
    (a₁ a₂ b₁ b₂ : Fin n → Fin n → Fin n → ℤ) (i j k l : Fin n)
    (h : rightBilDiff a₁ b₁ i j k l + rightBilDiff a₂ b₂ i j k l = 0) :
    (∑ r : Fin n, ((a₁ i j r : R) * (b₁ r k l : R) + (a₂ i j r : R) * (b₂ r k l : R))) =
      ∑ r : Fin n, ((a₁ i k r : R) * (b₁ r j l : R) + (a₂ i k r : R) * (b₂ r j l : R)) := by
  have hint := congrArg (Int.cast (R := R)) h
  simp only [rightBilDiff, sumFin_eq_sum, Int.cast_add, Int.cast_sub, Int.cast_sum,
    Int.cast_mul, Int.cast_zero] at hint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← sub_eq_zero]
  calc _ = ((∑ r, (a₁ i j r : R) * (b₁ r k l : R)) - ∑ r, (a₁ i k r : R) * (b₁ r j l : R)) +
        ((∑ r, (a₂ i j r : R) * (b₂ r k l : R)) - ∑ r, (a₂ i k r : R) * (b₂ r j l : R)) := by ring
    _ = 0 := hint

private theorem sum_intCast_mul_diff_left {n : ℕ} {R : Type*} [CommRing R]
    (a₁ a₂ b₁ b₂ : Fin n → Fin n → Fin n → ℤ) (i j k l : Fin n)
    (h : leftBilDiff a₁ b₁ i j k l + leftBilDiff a₂ b₂ i j k l = 0) :
    (∑ r : Fin n, ((a₁ j k r : R) * (b₁ i r l : R) + (a₂ j k r : R) * (b₂ i r l : R))) =
      ∑ r : Fin n, ((a₁ i k r : R) * (b₁ j r l : R) + (a₂ i k r : R) * (b₂ j r l : R)) := by
  have hint := congrArg (Int.cast (R := R)) h
  simp only [leftBilDiff, sumFin_eq_sum, Int.cast_add, Int.cast_sub, Int.cast_sum,
    Int.cast_mul, Int.cast_zero] at hint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← sub_eq_zero]
  calc _ = ((∑ r, (a₁ j k r : R) * (b₁ i r l : R)) - ∑ r, (a₁ i k r : R) * (b₁ j r l : R)) +
        ((∑ r, (a₂ j k r : R) * (b₂ i r l : R)) - ∑ r, (a₂ i k r : R) * (b₂ j r l : R)) := by ring
    _ = 0 := hint

private theorem sum_intCast_mul3_diff_right {n : ℕ} {R : Type*} [CommRing R]
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n → Fin n → Fin n → ℤ) (i j k l : Fin n)
    (h : rightBilDiff a₁ b₁ i j k l + rightBilDiff a₂ b₂ i j k l +
      rightBilDiff a₃ b₃ i j k l = 0) :
    ((∑ r : Fin n, (a₁ i j r : R) * (b₁ r k l : R)) +
      ∑ r : Fin n, ((a₂ i j r : R) * (b₂ r k l : R) + (a₃ i j r : R) * (b₃ r k l : R))) =
    ((∑ r : Fin n, (a₁ i k r : R) * (b₁ r j l : R)) +
      ∑ r : Fin n, ((a₂ i k r : R) * (b₂ r j l : R) + (a₃ i k r : R) * (b₃ r j l : R))) := by
  have hint := congrArg (Int.cast (R := R)) h
  simp only [rightBilDiff, sumFin_eq_sum, Int.cast_add, Int.cast_sub, Int.cast_sum,
    Int.cast_mul, Int.cast_zero] at hint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← sub_eq_zero]
  calc _ = ((∑ r, (a₁ i j r : R) * (b₁ r k l : R)) - ∑ r, (a₁ i k r : R) * (b₁ r j l : R)) +
        ((∑ r, (a₂ i j r : R) * (b₂ r k l : R)) - ∑ r, (a₂ i k r : R) * (b₂ r j l : R)) +
        ((∑ r, (a₃ i j r : R) * (b₃ r k l : R)) - ∑ r, (a₃ i k r : R) * (b₃ r j l : R)) := by ring
    _ = 0 := hint

private theorem sum_intCast_mul3_diff_left {n : ℕ} {R : Type*} [CommRing R]
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n → Fin n → Fin n → ℤ) (i j k l : Fin n)
    (h : leftBilDiff a₁ b₁ i j k l + leftBilDiff a₂ b₂ i j k l +
      leftBilDiff a₃ b₃ i j k l = 0) :
    ((∑ r : Fin n, (a₁ j k r : R) * (b₁ i r l : R)) +
      ∑ r : Fin n, ((a₂ j k r : R) * (b₂ i r l : R) + (a₃ j k r : R) * (b₃ i r l : R))) =
    ((∑ r : Fin n, (a₁ i k r : R) * (b₁ j r l : R)) +
      ∑ r : Fin n, ((a₂ i k r : R) * (b₂ j r l : R) + (a₃ i k r : R) * (b₃ j r l : R))) := by
  have hint := congrArg (Int.cast (R := R)) h
  simp only [leftBilDiff, sumFin_eq_sum, Int.cast_add, Int.cast_sub, Int.cast_sum,
    Int.cast_mul, Int.cast_zero] at hint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← sub_eq_zero]
  calc _ = ((∑ r, (a₁ j k r : R) * (b₁ i r l : R)) - ∑ r, (a₁ i k r : R) * (b₁ j r l : R)) +
        ((∑ r, (a₂ j k r : R) * (b₂ i r l : R)) - ∑ r, (a₂ i k r : R) * (b₂ j r l : R)) +
        ((∑ r, (a₃ j k r : R) * (b₃ i r l : R)) - ∑ r, (a₃ i k r : R) * (b₃ j r l : R)) := by ring
    _ = 0 := hint

/-- Certifies `basisMulRightComm` for an integer table cast to `[CommRing R]`. -/
theorem basisMulRightComm_int {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → Fin n → Fin n → ℤ)
    (h : allFin n (fun i ↦ allFin n (fun j ↦ allFin n (fun k ↦ allFin n (fun l ↦
      rightBilDiff c c i j k l == 0)))) = true) :
    basisMulRightComm (fun i j k ↦ (c i j k : R)) := fun i j k l ↦
  sum_intCast_single_right c c i j k l
    (beq_iff_eq.mp (allFin_eq_true (allFin_eq_true (allFin_eq_true (allFin_eq_true h i) j) k) l))

/-- Certifies `basisMulLeftComm` for an integer table cast to `[CommRing R]`. -/
theorem basisMulLeftComm_int {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → Fin n → Fin n → ℤ)
    (h : allFin n (fun i ↦ allFin n (fun j ↦ allFin n (fun k ↦ allFin n (fun l ↦
      leftBilDiff c c i j k l == 0)))) = true) :
    basisMulLeftComm (fun i j k ↦ (c i j k : R)) := fun i j k l ↦
  sum_intCast_single_left c c i j k l
    (beq_iff_eq.mp (allFin_eq_true (allFin_eq_true (allFin_eq_true (allFin_eq_true h i) j) k) l))

/-- Certifies `basisMulRightComm` for a 2-parameter table `c₀ + t₁ • c₁ + t₂ • c₂`. -/
theorem basisMulRightComm_biaffine {n : ℕ} {R : Type*} [CommRing R]
    (c₀ c₁ c₂ : Fin n → Fin n → Fin n → ℤ) (t₁ t₂ : R)
    (h : allFin n (fun i ↦ allFin n (fun j ↦ allFin n (fun k ↦ allFin n (fun l ↦
      (rightBilDiff c₀ c₀ i j k l == 0) &&
      (rightBilDiff c₀ c₁ i j k l + rightBilDiff c₁ c₀ i j k l == 0) &&
      (rightBilDiff c₀ c₂ i j k l + rightBilDiff c₂ c₀ i j k l == 0) &&
      (rightBilDiff c₁ c₁ i j k l == 0) &&
      (rightBilDiff c₁ c₂ i j k l + rightBilDiff c₂ c₁ i j k l == 0) &&
      (rightBilDiff c₂ c₂ i j k l == 0))))) = true) :
    basisMulRightComm (fun i j k ↦ (c₀ i j k : R) + t₁ * (c₁ i j k : R) + t₂ * (c₂ i j k : R)) :=
  fun i j k l ↦ by
    have hl := allFin_eq_true (allFin_eq_true (allFin_eq_true (allFin_eq_true h i) j) k) l
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    rw [sum_add_three, sum_add_three]
    rw [sum_intCast_single_right (R := R) c₀ c₀ i j k l hl.1.1.1.1.1,
      sum_intCast_mul_diff_right (R := R) c₀ c₁ c₁ c₀ i j k l hl.1.1.1.1.2,
      sum_intCast_mul_diff_right (R := R) c₀ c₂ c₂ c₀ i j k l hl.1.1.1.2,
      sum_intCast_single_right (R := R) c₁ c₁ i j k l hl.1.1.2,
      sum_intCast_mul_diff_right (R := R) c₁ c₂ c₂ c₁ i j k l hl.1.2,
      sum_intCast_single_right (R := R) c₂ c₂ i j k l hl.2]

/-- Certifies `basisMulLeftComm` for a 2-parameter table `c₀ + t₁ • c₁ + t₂ • c₂`. -/
theorem basisMulLeftComm_biaffine {n : ℕ} {R : Type*} [CommRing R]
    (c₀ c₁ c₂ : Fin n → Fin n → Fin n → ℤ) (t₁ t₂ : R)
    (h : allFin n (fun i ↦ allFin n (fun j ↦ allFin n (fun k ↦ allFin n (fun l ↦
      (leftBilDiff c₀ c₀ i j k l == 0) &&
      (leftBilDiff c₀ c₁ i j k l + leftBilDiff c₁ c₀ i j k l == 0) &&
      (leftBilDiff c₀ c₂ i j k l + leftBilDiff c₂ c₀ i j k l == 0) &&
      (leftBilDiff c₁ c₁ i j k l == 0) &&
      (leftBilDiff c₁ c₂ i j k l + leftBilDiff c₂ c₁ i j k l == 0) &&
      (leftBilDiff c₂ c₂ i j k l == 0))))) = true) :
    basisMulLeftComm (fun i j k ↦ (c₀ i j k : R) + t₁ * (c₁ i j k : R) + t₂ * (c₂ i j k : R)) :=
  fun i j k l ↦ by
    have hl := allFin_eq_true (allFin_eq_true (allFin_eq_true (allFin_eq_true h i) j) k) l
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    rw [sum_add_three, sum_add_three]
    rw [sum_intCast_single_left (R := R) c₀ c₀ i j k l hl.1.1.1.1.1,
      sum_intCast_mul_diff_left (R := R) c₀ c₁ c₁ c₀ i j k l hl.1.1.1.1.2,
      sum_intCast_mul_diff_left (R := R) c₀ c₂ c₂ c₀ i j k l hl.1.1.1.2,
      sum_intCast_single_left (R := R) c₁ c₁ i j k l hl.1.1.2,
      sum_intCast_mul_diff_left (R := R) c₁ c₂ c₂ c₁ i j k l hl.1.2,
      sum_intCast_single_left (R := R) c₂ c₂ i j k l hl.2]

/-- Certifies `basisMulRightComm` for a Laurent table `c₀ + t • c₁ + u • c₂` with `t * u = 1`. -/
theorem basisMulRightComm_laurent {n : ℕ} {R : Type*} [CommRing R]
    (c₀ c₁ c₂ : Fin n → Fin n → Fin n → ℤ) {t u : R} (htu : t * u = 1)
    (h : allFin n (fun i ↦ allFin n (fun j ↦ allFin n (fun k ↦ allFin n (fun l ↦
      (rightBilDiff c₀ c₀ i j k l + rightBilDiff c₁ c₂ i j k l +
        rightBilDiff c₂ c₁ i j k l == 0) &&
      (rightBilDiff c₀ c₁ i j k l + rightBilDiff c₁ c₀ i j k l == 0) &&
      (rightBilDiff c₀ c₂ i j k l + rightBilDiff c₂ c₀ i j k l == 0) &&
      (rightBilDiff c₁ c₁ i j k l == 0) &&
      (rightBilDiff c₂ c₂ i j k l == 0))))) = true) :
    basisMulRightComm (fun i j k ↦ (c₀ i j k : R) + t * (c₁ i j k : R) + u * (c₂ i j k : R)) :=
  fun i j k l ↦ by
    have hl := allFin_eq_true (allFin_eq_true (allFin_eq_true (allFin_eq_true h i) j) k) l
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    rw [sum_add_three, sum_add_three, htu, one_mul]
    have hc := sum_intCast_mul3_diff_right (R := R) c₀ c₁ c₂ c₀ c₂ c₁ i j k l hl.1.1.1.1
    have h01 := sum_intCast_mul_diff_right (R := R) c₀ c₁ c₁ c₀ i j k l hl.1.1.1.2
    have h02 := sum_intCast_mul_diff_right (R := R) c₀ c₂ c₂ c₀ i j k l hl.1.1.2
    have h11 := sum_intCast_single_right (R := R) c₁ c₁ i j k l hl.1.2
    have h22 := sum_intCast_single_right (R := R) c₂ c₂ i j k l hl.2
    calc _ = ((∑ r, (c₀ i j r : R) * (c₀ r k l : R)) +
          ∑ r, ((c₁ i j r : R) * (c₂ r k l : R) + (c₂ i j r : R) * (c₁ r k l : R))) +
          t * ∑ r, ((c₀ i j r : R) * (c₁ r k l : R) + (c₁ i j r : R) * (c₀ r k l : R)) +
          u * ∑ r, ((c₀ i j r : R) * (c₂ r k l : R) + (c₂ i j r : R) * (c₀ r k l : R)) +
          (t * t) * ∑ r, (c₁ i j r : R) * (c₁ r k l : R) +
          (u * u) * ∑ r, (c₂ i j r : R) * (c₂ r k l : R) := by ring
      _ = ((∑ r, (c₀ i k r : R) * (c₀ r j l : R)) +
          ∑ r, ((c₁ i k r : R) * (c₂ r j l : R) + (c₂ i k r : R) * (c₁ r j l : R))) +
          t * ∑ r, ((c₀ i k r : R) * (c₁ r j l : R) + (c₁ i k r : R) * (c₀ r j l : R)) +
          u * ∑ r, ((c₀ i k r : R) * (c₂ r j l : R) + (c₂ i k r : R) * (c₀ r j l : R)) +
          (t * t) * ∑ r, (c₁ i k r : R) * (c₁ r j l : R) +
          (u * u) * ∑ r, (c₂ i k r : R) * (c₂ r j l : R) := by rw [hc, h01, h02, h11, h22]
      _ = _ := by ring

/-- Certifies `basisMulLeftComm` for a Laurent table `c₀ + t • c₁ + u • c₂` with `t * u = 1`. -/
theorem basisMulLeftComm_laurent {n : ℕ} {R : Type*} [CommRing R]
    (c₀ c₁ c₂ : Fin n → Fin n → Fin n → ℤ) {t u : R} (htu : t * u = 1)
    (h : allFin n (fun i ↦ allFin n (fun j ↦ allFin n (fun k ↦ allFin n (fun l ↦
      (leftBilDiff c₀ c₀ i j k l + leftBilDiff c₁ c₂ i j k l +
        leftBilDiff c₂ c₁ i j k l == 0) &&
      (leftBilDiff c₀ c₁ i j k l + leftBilDiff c₁ c₀ i j k l == 0) &&
      (leftBilDiff c₀ c₂ i j k l + leftBilDiff c₂ c₀ i j k l == 0) &&
      (leftBilDiff c₁ c₁ i j k l == 0) &&
      (leftBilDiff c₂ c₂ i j k l == 0))))) = true) :
    basisMulLeftComm (fun i j k ↦ (c₀ i j k : R) + t * (c₁ i j k : R) + u * (c₂ i j k : R)) :=
  fun i j k l ↦ by
    have hl := allFin_eq_true (allFin_eq_true (allFin_eq_true (allFin_eq_true h i) j) k) l
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    rw [sum_add_three, sum_add_three, htu, one_mul]
    have hc := sum_intCast_mul3_diff_left (R := R) c₀ c₁ c₂ c₀ c₂ c₁ i j k l hl.1.1.1.1
    have h01 := sum_intCast_mul_diff_left (R := R) c₀ c₁ c₁ c₀ i j k l hl.1.1.1.2
    have h02 := sum_intCast_mul_diff_left (R := R) c₀ c₂ c₂ c₀ i j k l hl.1.1.2
    have h11 := sum_intCast_single_left (R := R) c₁ c₁ i j k l hl.1.2
    have h22 := sum_intCast_single_left (R := R) c₂ c₂ i j k l hl.2
    calc _ = ((∑ r, (c₀ j k r : R) * (c₀ i r l : R)) +
          ∑ r, ((c₁ j k r : R) * (c₂ i r l : R) + (c₂ j k r : R) * (c₁ i r l : R))) +
          t * ∑ r, ((c₀ j k r : R) * (c₁ i r l : R) + (c₁ j k r : R) * (c₀ i r l : R)) +
          u * ∑ r, ((c₀ j k r : R) * (c₂ i r l : R) + (c₂ j k r : R) * (c₀ i r l : R)) +
          (t * t) * ∑ r, (c₁ j k r : R) * (c₁ i r l : R) +
          (u * u) * ∑ r, (c₂ j k r : R) * (c₂ i r l : R) := by ring
      _ = ((∑ r, (c₀ i k r : R) * (c₀ j r l : R)) +
          ∑ r, ((c₁ i k r : R) * (c₂ j r l : R) + (c₂ i k r : R) * (c₁ j r l : R))) +
          t * ∑ r, ((c₀ i k r : R) * (c₁ j r l : R) + (c₁ i k r : R) * (c₀ j r l : R)) +
          u * ∑ r, ((c₀ i k r : R) * (c₂ j r l : R) + (c₂ i k r : R) * (c₀ j r l : R)) +
          (t * t) * ∑ r, (c₁ i k r : R) * (c₁ j r l : R) +
          (u * u) * ∑ r, (c₂ i k r : R) * (c₂ j r l : R) := by rw [hc, h01, h02, h11, h22]
      _ = _ := by ring

/-- Certifies `IsNilpotent R (TableAlgebra (c₀ + t₁ c₁ + t₂ c₂))` when each integer component
`c₀, c₁, c₂` is strictly upper-triangular. -/
theorem isNilpotent_biaffine {n : ℕ} {R : Type*} [CommRing R]
    (c₀ c₁ c₂ : Fin n → Fin n → Fin n → ℤ) (t₁ t₂ : R)
    (h : allFin n (fun i ↦ allFin n (fun j ↦ allFin n (fun k ↦
      decide (max i.val j.val < k.val) ||
        ((c₀ i j k == 0) && (c₁ i j k == 0) && (c₂ i j k == 0))))) = true) :
    NonAssocAlgebra.IsNilpotent R
      (TableAlgebra (fun i j k ↦ (c₀ i j k : R) + t₁ * (c₁ i j k : R) + t₂ * (c₂ i j k : R))) :=
  isNilpotent_of_strictUpper _ fun i j k hne ↦ by
    have hk := allFin_eq_true (allFin_eq_true (allFin_eq_true h i) j) k
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with hmax | ⟨⟨h0, h1⟩, h2⟩
    · exact hmax
    · exfalso; apply hne; simp [h0, h1, h2]

/-- Certifies `IsOneGenerated R (TableAlgebra (c₀ + t₁ c₁ + t₂ c₂))` when every `k > 0` admits
a parameter-independent triangular generator pair `(i, j)`. -/
theorem isOneGenerated_biaffine {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (c₀ c₁ c₂ : Fin n → Fin n → Fin n → ℤ) (t₁ t₂ : R)
    (h : allFin n (fun k ↦ decide (k.val == 0) ||
      anyFin n (fun i ↦ anyFin n (fun j ↦
        decide (i.val < k.val) && decide (j.val < k.val) &&
        (c₀ i j k == 1) && (c₁ i j k == 0) && (c₂ i j k == 0) &&
        allFin n (fun l ↦ !decide (k.val < l.val) ||
          ((c₀ i j l == 0) && (c₁ i j l == 0) && (c₂ i j l == 0)))))) = true) :
    NonAssocAlgebra.IsOneGenerated R
      (TableAlgebra (fun i j k ↦ (c₀ i j k : R) + t₁ * (c₁ i j k : R) + t₂ * (c₂ i j k : R))) :=
  isOneGenerated_of_triangular hn _ fun k hk_pos ↦ by
    have hk := allFin_eq_true h k
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    have hany := hk.resolve_left (by omega)
    obtain ⟨i, hi⟩ := anyFin_eq_true hany
    obtain ⟨j, hj⟩ := anyFin_eq_true hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
    refine ⟨i, j, hj.1.1.1.1.1, hj.1.1.1.1.2, ?_, fun l hl ↦ ?_⟩
    · simp [hj.1.1.1.2, hj.1.1.2, hj.1.2]
    · have hl_ok := allFin_eq_true hj.2 l
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.and_eq_true, beq_iff_eq] at hl_ok
      obtain ⟨⟨h0, h1⟩, h2⟩ := hl_ok.resolve_left (not_not.mpr hl)
      simp [h0, h1, h2]

end KernelChecks

end TableAlgebra

/-! ### 4. Domain-authentic benchmark witnesses on `TableAlgebra ℚ` -/

namespace BicommutativeAlgebra

/-- 3-dimensional filiform multiplication table `e₀² = e₁, e₁e₀ = e₂`. -/
def exampleFiliformTable (i j k : Fin 3) : ℤ :=
  if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then 1 else 0

/-- Benchmark positive witness: the 3-dimensional filiform table (`e₀² = e₁, e₁e₀ = e₂`)
yields a genuine non-associative, one-generated nilpotent bicommutative `ℚ`-algebra. -/
theorem example_filiform_bicommutative_nilpotent_oneGen :
    let c : Fin 3 → Fin 3 → Fin 3 → ℚ := fun i j k ↦ (exampleFiliformTable i j k : ℚ)
    Nonempty (BicommutativeRing (TableAlgebra c)) ∧
      IsNilpotent ℚ (TableAlgebra c) ∧
      IsOneGenerated ℚ (TableAlgebra c) ∧
      (TableAlgebra.stdBasis c (0 : Fin 3) * TableAlgebra.stdBasis c (0 : Fin 3)) *
          TableAlgebra.stdBasis c (0 : Fin 3) ≠
        TableAlgebra.stdBasis c (0 : Fin 3) *
          (TableAlgebra.stdBasis c (0 : Fin 3) * TableAlgebra.stdBasis c (0 : Fin 3)) := by
  have hR : TableAlgebra.basisMulRightComm
      (fun i j k ↦ (exampleFiliformTable i j k : ℚ)) :=
    TableAlgebra.basisMulRightComm_int exampleFiliformTable rfl
  have hL : TableAlgebra.basisMulLeftComm
      (fun i j k ↦ (exampleFiliformTable i j k : ℚ)) :=
    TableAlgebra.basisMulLeftComm_int exampleFiliformTable rfl
  have hc_eq : (fun i j k ↦ (exampleFiliformTable i j k : ℚ) +
        (0 : ℚ) * ((0 : Fin 3 → Fin 3 → Fin 3 → ℤ) i j k : ℚ) +
        (0 : ℚ) * ((0 : Fin 3 → Fin 3 → Fin 3 → ℤ) i j k : ℚ)) =
      (fun i j k ↦ (exampleFiliformTable i j k : ℚ)) := by
    ext i j k; simp
  refine ⟨⟨TableAlgebra.mkBicommutativeRing hR hL⟩, ?_, ?_, ?_⟩
  · rw [← hc_eq]
    exact TableAlgebra.isNilpotent_biaffine exampleFiliformTable 0 0 (0 : ℚ) 0 rfl
  · rw [← hc_eq]
    exact TableAlgebra.isOneGenerated_biaffine (by omega) exampleFiliformTable 0 0 (0 : ℚ) 0 rfl
  · intro h
    have hc := congrArg (fun x ↦ x.coords 2) h
    have h00 : (TableAlgebra.stdBasis (fun i j k ↦ (exampleFiliformTable i j k : ℚ)) 0 *
        TableAlgebra.stdBasis (fun i j k ↦ (exampleFiliformTable i j k : ℚ)) 0).coords =
        fun k : Fin 3 ↦ (exampleFiliformTable 0 0 k : ℚ) :=
      funext fun k ↦ TableAlgebra.stdBasis_mul_stdBasis 0 0 k
    rw [TableAlgebra.coords_mul, h00, Fin.sum_univ_three] at hc
    rw [TableAlgebra.coords_mul, h00, Fin.sum_univ_three] at hc
    norm_num [TableAlgebra.stdBasis_apply_coords, exampleFiliformTable, Fin.sum_univ_three] at hc

/-- Non-bicommutative 3-dimensional multiplication table `e₀² = e₁, e₀e₁ = e₂, e₁² = e₂`. -/
def exampleNonBicommTable (i j k : Fin 3) : ℚ :=
  if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 1 ∧ k = 2) then 1 else 0

/-- Benchmark negative witness: the multiplication table `e₀² = e₁, e₀e₁ = e₂, e₁² = e₂` fails
right-commutativity (`(e₀ * e₀) * e₁ = e₂ ≠ 0 = (e₀ * e₁) * e₀`). -/
theorem example_nonBicomm_not_basisMulRightComm :
    ¬ TableAlgebra.basisMulRightComm exampleNonBicommTable := by
  intro h
  have h0012 := h 0 0 1 2
  norm_num [exampleNonBicommTable, Fin.sum_univ_three] at h0012

end BicommutativeAlgebra

end NonAssocAlgebra
