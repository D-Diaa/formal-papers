/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.KoszulComplex.Basis

/-!
# Graded Koszul Cycles and Linear Syzygy Representation Matrices

Let `K` be a commutative ring, `A` a commutative `K`-algebra with an internal `ℕ`-grading
`𝒜 : ℕ → Submodule K A` (`[GradedAlgebra 𝒜]`), and `g : Fin m → A` a tuple of homogeneous
elements of degree `d` (`∀ k, g k ∈ 𝒜 d`). This module develops the linear algebra of homogeneous
first syzygies (`gradedMulMap`, `gradedSyzygySubmodule`, `gradedMulMatrix`, rank-nullity), graded
Koszul differentials and cycles (`gradedKoszulEmbed`, `gradedKoszulDiff`, `gradedKoszulCycle`,
`koszulAlternatingEulerChar`, `koszulPredictedDegree`), and the linear syzygy representation matrix
(`syzygyMatrix`, `evalBasisVec`, homogeneity, universal left-annihilation, maximal-minor vanishing
over domains, row dependence, change of basis).

## Main declarations

* `TauCeti.gradedMulMap`, `TauCeti.gradedSyzygySubmodule`, `TauCeti.gradedMulMatrix`,
  `TauCeti.gradedMulMatrix_eq_toMatrix`, `TauCeti.gradedSyzygySubmoduleEquivKerMulVec`,
  `TauCeti.finrank_pi_gradedPiece`, `TauCeti.finrank_gradedSyzygySubmodule_add_range`,
  `TauCeti.mul_finrank_le_finrank_gradedSyzygySubmodule_add`,
  `TauCeti.finrank_gradedSyzygySubmodule_eq_of_surjective`, `TauCeti.rank_gradedMulMatrix`,
  `TauCeti.finrank_gradedSyzygySubmodule_add_rank_gradedMulMatrix`.
* `TauCeti.gradedKoszulEmbed`, `TauCeti.gradedKoszulDiff`,
  `TauCeti.gradedKoszulEmbed_gradedKoszulDiff`, `TauCeti.gradedKoszulDiff_comp_eq_zero`,
  `TauCeti.gradedKoszulCycle`, `TauCeti.mem_gradedKoszulCycle_succ_iff_mem_ker_koszulDifferential`,
  `TauCeti.gradedKoszulCycleZeroEquiv`, `TauCeti.finrank_gradedKoszulCycle_zero`,
  `TauCeti.gradedKoszulCycleOneEquiv`, `TauCeti.finrank_gradedKoszulCycle_one`,
  `TauCeti.subsingleton_gradedKoszulCycle_of_lt`, `TauCeti.koszulAlternatingEulerChar`,
  `TauCeti.koszulAlternatingEulerChar_four`, `TauCeti.koszulPredictedDegree`,
  `TauCeti.koszulPredictedDegree_four`.
* `TauCeti.syzygyMatrix`, `TauCeti.isHomogeneous_syzygyMatrix_entry`,
  `TauCeti.isHomogeneous_det_submatrix_syzygyMatrix`, `TauCeti.evalBasisVec`,
  `TauCeti.evalBasisVec_ne_zero_iff`, `TauCeti.evalBasisVec_vecMul_syzygyMatrix_map`,
  `TauCeti.det_submatrix_syzygyMatrix_aeval_eq_zero`,
  `TauCeti.det_submatrix_syzygyMatrix_mem_ker_aeval`,
  `TauCeti.not_linearIndependent_row_syzygyMatrix_map`, `TauCeti.syzygyMatrix_eq_mul_map_C`,
  `TauCeti.syzygyMatrix_changeOfBasis`.
-/

public section

open Matrix
open scoped BigOperators

universe uK uA uB

namespace TauCeti

/-! ### 1. Graded Multiplication Map and First-Syzygy Submodule -/

section GradedSyzygy

variable {K : Type uK} {A : Type uA} [CommRing K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
variable {m d : ℕ} (g : Fin m → A) (hg : ∀ k, g k ∈ 𝒜 d) (ν : ℕ)

/-- The `K`-linear graded multiplication map `(Fin m → 𝒜 ν) →ₗ[K] 𝒜 (ν + d)` associated to
homogeneous elements `g : Fin m → A` of degree `d`, sending `h ↦ ∑ k, (h k : A) * g k`. -/
def gradedMulMap : (Fin m → 𝒜 ν) →ₗ[K] 𝒜 (ν + d) where
  toFun h :=
    ⟨∑ k : Fin m, (h k : A) * g k,
      Submodule.sum_mem _ fun k _ ↦ SetLike.mul_mem_graded (h k).2 (hg k)⟩
  map_add' _ _ := Subtype.ext <| by
    simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := Subtype.ext <| by
    simp only [Pi.smul_apply, SetLike.val_smul, Algebra.smul_mul_assoc, ← Finset.smul_sum,
      RingHom.id_apply]

theorem gradedMulMap_def (h : Fin m → 𝒜 ν) :
    gradedMulMap 𝒜 g hg ν h =
      ⟨∑ k : Fin m, (h k : A) * g k,
        Submodule.sum_mem _ fun k _ ↦ SetLike.mul_mem_graded (h k).2 (hg k)⟩ := (rfl)

@[simp, grind =]
theorem gradedMulMap_apply_coe (h : Fin m → 𝒜 ν) :
    (gradedMulMap 𝒜 g hg ν h : A) = ∑ k : Fin m, (h k : A) * g k := (rfl)

/-- The `K`-submodule of homogeneous first syzygies of degree `ν` for `g : Fin m → A` of degree
`d`, defined as `LinearMap.ker (gradedMulMap 𝒜 g hg ν)`. -/
def gradedSyzygySubmodule : Submodule K (Fin m → 𝒜 ν) := LinearMap.ker (gradedMulMap 𝒜 g hg ν)

theorem gradedSyzygySubmodule_def :
    gradedSyzygySubmodule 𝒜 g hg ν = LinearMap.ker (gradedMulMap 𝒜 g hg ν) := (rfl)

@[simp, grind =]
theorem mem_gradedSyzygySubmodule_iff {h : Fin m → 𝒜 ν} :
    h ∈ gradedSyzygySubmodule 𝒜 g hg ν ↔ ∑ k : Fin m, (h k : A) * g k = 0 := by
  rw [gradedSyzygySubmodule_def, LinearMap.mem_ker, Subtype.ext_iff, gradedMulMap_apply_coe,
    ZeroMemClass.coe_zero]

end GradedSyzygy

section GradedMulMatrix

variable {K : Type uK} {A : Type uA} [CommRing K] [CommRing A] [Algebra K A]
variable {𝒜 : ℕ → Submodule K A} [GradedAlgebra 𝒜]
variable {m d ν : ℕ} {ιν ινd : Type*}
variable (bν : Module.Basis ιν K (𝒜 ν)) (bνd : Module.Basis ινd K (𝒜 (ν + d)))
variable (g : Fin m → A) (hg : ∀ k, g k ∈ 𝒜 d)

/-- The matrix representing `gradedMulMap 𝒜 g hg ν` in bases `bν` of `𝒜 ν` and `bνd` of
`𝒜 (ν + d)`: its `(r, (k, j))`-entry is the `r`-th coordinate of `(bν j : A) * g k` in `bνd`. -/
noncomputable def gradedMulMatrix : Matrix ινd (Fin m × ιν) K :=
  Matrix.of fun r p ↦
    bνd.repr ⟨(bν p.2 : A) * g p.1, SetLike.mul_mem_graded (bν p.2).2 (hg p.1)⟩ r

theorem gradedMulMatrix_def :
    gradedMulMatrix bν bνd g hg =
      Matrix.of fun r p ↦
        bνd.repr ⟨(bν p.2 : A) * g p.1, SetLike.mul_mem_graded (bν p.2).2 (hg p.1)⟩ r := (rfl)

@[simp, grind =]
theorem gradedMulMatrix_apply (r : ινd) (p : Fin m × ιν) :
    gradedMulMatrix bν bνd g hg r p =
      bνd.repr ⟨(bν p.2 : A) * g p.1, SetLike.mul_mem_graded (bν p.2).2 (hg p.1)⟩ r := (rfl)

/-- `gradedMulMatrix bν bνd g hg` equals `LinearMap.toMatrix` of `gradedMulMap 𝒜 g hg ν` in the
product basis of `Fin m → 𝒜 ν` and the basis `bνd` of `𝒜 (ν + d)`. -/
theorem gradedMulMatrix_eq_toMatrix [Fintype ιν] [DecidableEq ιν] [Finite ινd] :
    LinearMap.toMatrix ((Pi.basis (fun _ : Fin m ↦ bν)).reindex (Equiv.sigmaEquivProd (Fin m) ιν))
        bνd (gradedMulMap 𝒜 g hg ν) =
      gradedMulMatrix bν bνd g hg := by
  ext r p
  rw [LinearMap.toMatrix_apply, gradedMulMatrix_apply]
  refine congrArg (fun x ↦ bνd.repr x r) (Subtype.ext ?_)
  rw [gradedMulMap_apply_coe]
  have hbasis : ((Pi.basis (fun _ : Fin m ↦ bν)).reindex (Equiv.sigmaEquivProd (Fin m) ιν)) p =
      Pi.single p.1 (bν p.2) := by simp
  rw [hbasis, Finset.sum_eq_single p.1]
  · simp
  · intro k _ hkp; simp [Pi.single_eq_of_ne hkp]
  · intro hnot; exact absurd (Finset.mem_univ p.1) hnot

private theorem gradedMulMatrix_mulVec_apply [Fintype ιν] (v : Fin m × ιν → K) (r : ινd) :
    (gradedMulMatrix bν bνd g hg *ᵥ v) r =
      bνd.repr (gradedMulMap 𝒜 g hg ν (fun k ↦ ∑ j : ιν, v (k, j) • bν j)) r := by
  have hsum : gradedMulMap 𝒜 g hg ν (fun k ↦ ∑ j : ιν, v (k, j) • bν j) =
      ∑ p : Fin m × ιν,
        v p • ⟨(bν p.2 : A) * g p.1, SetLike.mul_mem_graded (bν p.2).2 (hg p.1)⟩ := by
    apply Subtype.ext
    rw [gradedMulMap_apply_coe, Submodule.coe_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Submodule.coe_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Algebra.smul_mul_assoc]
  rw [hsum, ← bνd.coord_apply r, map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, bνd.coord_apply, smul_eq_mul, gradedMulMatrix_apply, mul_comm]

/-- Coordinate identification of `gradedSyzygySubmodule 𝒜 g hg ν` with
`LinearMap.ker (gradedMulMatrix bν bνd g hg).mulVecLin`. -/
noncomputable def gradedSyzygySubmoduleEquivKerMulVec [Fintype ιν] :
    gradedSyzygySubmodule 𝒜 g hg ν ≃ₗ[K] LinearMap.ker (gradedMulMatrix bν bνd g hg).mulVecLin where
  toFun h :=
    ⟨fun p ↦ bν.repr (h.1 p.1) p.2, by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext r
      rw [gradedMulMatrix_mulVec_apply, Pi.zero_apply,
        show (fun k ↦ ∑ j : ιν, bν.repr (h.1 k) j • bν j) = h.1 from
          funext fun k ↦ bν.sum_repr (h.1 k),
        show gradedMulMap 𝒜 g hg ν h.1 = 0 from
          Subtype.ext ((mem_gradedSyzygySubmodule_iff 𝒜 g hg ν).mp h.2),
        map_zero, Finsupp.zero_apply]⟩
  map_add' _ _ := by ext p; simp
  map_smul' _ _ := by ext p; simp
  invFun v :=
    ⟨fun k ↦ ∑ j : ιν, v.1 (k, j) • bν j, by
      rw [gradedSyzygySubmodule_def, LinearMap.mem_ker]
      exact bνd.repr.injective <| Finsupp.ext fun r ↦ by
        rw [← gradedMulMatrix_mulVec_apply bν bνd g hg v.1 r,
          show gradedMulMatrix bν bνd g hg *ᵥ v.1 = 0 from LinearMap.mem_ker.mp v.2,
          Pi.zero_apply, map_zero, Finsupp.zero_apply]⟩
  left_inv h := Subtype.ext (funext fun k ↦ bν.sum_repr (h.1 k))
  right_inv v := Subtype.ext <| funext fun p ↦ by
    change bν.repr (∑ j : ιν, v.1 (p.1, j) • bν j) p.2 = v.1 p
    rw [← bν.coord_apply p.2, map_sum, Finset.sum_eq_single p.2]
    · simp [Module.Basis.coord_apply, Module.Basis.repr_self]
    · intro j _ hjp
      rw [map_smul, bν.coord_apply, bν.repr_self, smul_eq_mul,
        Finsupp.single_eq_of_ne hjp.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ p.2) hnot

@[simp, grind =]
theorem gradedSyzygySubmoduleEquivKerMulVec_apply [Fintype ιν]
    (h : gradedSyzygySubmodule 𝒜 g hg ν) (p : Fin m × ιν) :
    (gradedSyzygySubmoduleEquivKerMulVec bν bνd g hg h : Fin m × ιν → K) p =
      bν.repr (h.1 p.1) p.2 := (rfl)

@[simp, grind =]
theorem gradedSyzygySubmoduleEquivKerMulVec_symm_apply [Fintype ιν]
    (v : LinearMap.ker (gradedMulMatrix bν bνd g hg).mulVecLin) (k : Fin m) :
    ((gradedSyzygySubmoduleEquivKerMulVec bν bνd g hg).symm v : Fin m → 𝒜 ν) k =
      ∑ j : ιν, v.1 (k, j) • bν j := (rfl)

end GradedMulMatrix

section RankNullity

variable {K : Type uK} {A : Type uA} [Field K] [CommRing A] [Algebra K A]

/-- The `K`-dimension of `Fin m → 𝒜 ν` is `m * finrank K (𝒜 ν)`. -/
theorem finrank_pi_gradedPiece (𝒜 : ℕ → Submodule K A) (m ν : ℕ) [Module.Finite K (𝒜 ν)] :
    Module.finrank K (Fin m → 𝒜 ν) = m * Module.finrank K (𝒜 ν) := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

section SyzygyDimensions

variable (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
variable {m d : ℕ} (g : Fin m → A) (hg : ∀ k, g k ∈ 𝒜 d) (ν : ℕ)

/-- **Rank-nullity for homogeneous first syzygies**: the dimensions of the syzygy space and the
image of `gradedMulMap` sum to `m * finrank K (𝒜 ν)`. -/
theorem finrank_gradedSyzygySubmodule_add_range [Module.Finite K (𝒜 ν)] :
    Module.finrank K (gradedSyzygySubmodule 𝒜 g hg ν) +
        Module.finrank K (LinearMap.range (gradedMulMap 𝒜 g hg ν)) =
      m * Module.finrank K (𝒜 ν) := by
  rw [gradedSyzygySubmodule_def, add_comm, LinearMap.finrank_range_add_finrank_ker,
    finrank_pi_gradedPiece]

/-- Dimension lower bound for homogeneous first syzygies:
`m * finrank K (𝒜 ν) ≤ finrank K (gradedSyzygySubmodule 𝒜 g hg ν) + finrank K (𝒜 (ν + d))`. -/
theorem mul_finrank_le_finrank_gradedSyzygySubmodule_add
    [Module.Finite K (𝒜 ν)] [Module.Finite K (𝒜 (ν + d))] :
    m * Module.finrank K (𝒜 ν) ≤
      Module.finrank K (gradedSyzygySubmodule 𝒜 g hg ν) + Module.finrank K (𝒜 (ν + d)) := by
  rw [← finrank_gradedSyzygySubmodule_add_range 𝒜 g hg ν]
  exact Nat.add_le_add_left (Submodule.finrank_le _) _

/-- When `gradedMulMap 𝒜 g hg ν` is surjective, the syzygy dimension satisfies
`finrank K (gradedSyzygySubmodule 𝒜 g hg ν) + finrank K (𝒜 (ν + d)) = m * finrank K (𝒜 ν)`. -/
theorem finrank_gradedSyzygySubmodule_eq_of_surjective [Module.Finite K (𝒜 ν)]
    (hsurj : Function.Surjective (gradedMulMap 𝒜 g hg ν)) :
    Module.finrank K (gradedSyzygySubmodule 𝒜 g hg ν) + Module.finrank K (𝒜 (ν + d)) =
      m * Module.finrank K (𝒜 ν) := by
  rw [← finrank_gradedSyzygySubmodule_add_range 𝒜 g hg ν, LinearMap.range_eq_top.mpr hsurj,
    finrank_top]

end SyzygyDimensions

section MulMatrixRank

variable {𝒜 : ℕ → Submodule K A} [GradedAlgebra 𝒜]
variable {m d ν : ℕ} {ιν ινd : Type*} [Fintype ιν] [Finite ινd]
variable (bν : Module.Basis ιν K (𝒜 ν)) (bνd : Module.Basis ινd K (𝒜 (ν + d)))
variable (g : Fin m → A) (hg : ∀ k, g k ∈ 𝒜 d)

/-- The matrix rank of `gradedMulMatrix bν bνd g hg` equals `finrank K (range (gradedMulMap ...))`.
-/
theorem rank_gradedMulMatrix :
    (gradedMulMatrix bν bνd g hg).rank =
      Module.finrank K (LinearMap.range (gradedMulMap 𝒜 g hg ν)) := by
  classical
  rw [← gradedMulMatrix_eq_toMatrix bν bνd g hg, LinearMap.rank_toMatrix]

/-- **Matrix rank-nullity for homogeneous syzygies**: the syzygy dimension plus the rank of
`gradedMulMatrix bν bνd g hg` equals `m * Fintype.card ιν`. -/
theorem finrank_gradedSyzygySubmodule_add_rank_gradedMulMatrix :
    Module.finrank K (gradedSyzygySubmodule 𝒜 g hg ν) + (gradedMulMatrix bν bνd g hg).rank =
      m * Fintype.card ιν := by
  have : Module.Finite K (𝒜 ν) := Module.Finite.of_basis bν
  rw [rank_gradedMulMatrix, finrank_gradedSyzygySubmodule_add_range,
    Module.finrank_eq_card_basis bν]

end MulMatrixRank

end RankNullity

/-! ### 2. Graded Koszul Differentials, Cycle Spaces, and Euler Characteristics -/

section GradedKoszulEmbed

variable {K : Type uK} {A : Type uA} [CommRing K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A)

/-- Canonical `K`-linear embedding of `Set.powersetCard (Fin m) p → 𝒜 ν` into
`⋀[A]^p (Fin m → A)` via `(Pi.basisFun A (Fin m)).exteriorPower p`. -/
noncomputable def gradedKoszulEmbed (m ν p : ℕ) :
    (Set.powersetCard (Fin m) p → 𝒜 ν) →ₗ[K] ⋀[A]^p (Fin m → A) where
  toFun c :=
    ∑ s : Set.powersetCard (Fin m) p, (c s : A) • (Pi.basisFun A (Fin m)).exteriorPower p s
  map_add' _ _ := by simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ smul_assoc r (c s : A) _

theorem gradedKoszulEmbed_def (m ν p : ℕ) (c : Set.powersetCard (Fin m) p → 𝒜 ν) :
    gradedKoszulEmbed 𝒜 m ν p c =
      ∑ s : Set.powersetCard (Fin m) p,
        (c s : A) • (Pi.basisFun A (Fin m)).exteriorPower p s := (rfl)

@[simp, grind =]
theorem exteriorPower_repr_gradedKoszulEmbed (m ν p : ℕ)
    (c : Set.powersetCard (Fin m) p → 𝒜 ν) (t : Set.powersetCard (Fin m) p) :
    ((Pi.basisFun A (Fin m)).exteriorPower p).repr (gradedKoszulEmbed 𝒜 m ν p c) t = (c t : A) := by
  rw [gradedKoszulEmbed_def, ← Module.Basis.coord_apply, map_sum, Finset.sum_eq_single t]
  · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_eq_same, mul_one]
  · intro s _ hst
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_eq_of_ne hst.symm, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ t) hnot

/-- The graded Koszul embedding `gradedKoszulEmbed 𝒜 m ν p` is injective. -/
theorem gradedKoszulEmbed_injective (m ν p : ℕ) :
    Function.Injective (gradedKoszulEmbed 𝒜 m ν p) := fun _ _ h ↦
  funext fun t ↦ Subtype.ext <| by
    simpa only [exteriorPower_repr_gradedKoszulEmbed] using
      congrArg (fun z ↦ ((Pi.basisFun A (Fin m)).exteriorPower p).repr z t) h

end GradedKoszulEmbed

section GradedKoszulDiff

variable {K : Type uK} {A : Type uA} [CommRing K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
variable {m d : ℕ} (g : Fin m → A) (hg : ∀ k, g k ∈ 𝒜 d)

/-- The `K`-linear graded `p`-th Koszul differential
`(Set.powersetCard (Fin m) (p + 1) → 𝒜 ν) →ₗ[K] (Set.powersetCard (Fin m) p → 𝒜 (ν + d))`,
restricting `TauCeti.koszulDifferential (Fintype.linearCombination A g) p` to degree
`ν + (p + 1) * d` under `gradedKoszulEmbed`. -/
noncomputable def gradedKoszulDiff (ν p : ℕ) :
    (Set.powersetCard (Fin m) (p + 1) → 𝒜 ν) →ₗ[K]
      (Set.powersetCard (Fin m) p → 𝒜 (ν + d)) where
  toFun c t :=
    ⟨∑ i : Fin m,
        if hi : i ∈ t.val then (0 : A)
        else ExteriorAlgebra.basisEraseSign i (insert i t.val) •
          ((c (Set.powersetCard.ofCard (s := insert i t.val)
            (by simp [Finset.card_insert_of_notMem hi, Set.powersetCard.card_eq])) : A) * g i),
      Submodule.sum_mem _ fun i _ ↦ by
        split_ifs with hi
        · exact Submodule.zero_mem _
        · rw [Units.smul_def]
          exact zsmul_mem (SetLike.mul_mem_graded (c _).2 (hg i)) _⟩
  map_add' _ _ := funext fun t ↦ Subtype.ext <| by
    simp only [Pi.add_apply, Submodule.coe_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp
    · rw [add_mul, smul_add]
  map_smul' _ _ := funext fun t ↦ Subtype.ext <| by
    simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp
    · rw [Algebra.smul_mul_assoc, smul_comm]

theorem gradedKoszulDiff_def (ν p : ℕ) (c : Set.powersetCard (Fin m) (p + 1) → 𝒜 ν)
    (t : Set.powersetCard (Fin m) p) :
    gradedKoszulDiff 𝒜 g hg ν p c t =
      ⟨∑ i : Fin m, if hi : i ∈ t.val then (0 : A)
        else ExteriorAlgebra.basisEraseSign i (insert i t.val) •
          ((c (Set.powersetCard.ofCard (s := insert i t.val)
            (by simp [Finset.card_insert_of_notMem hi, Set.powersetCard.card_eq])) : A) * g i),
        Submodule.sum_mem _ fun i _ ↦ by
          split_ifs with hi
          · exact Submodule.zero_mem _
          · rw [Units.smul_def]; exact zsmul_mem (SetLike.mul_mem_graded (c _).2 (hg i)) _⟩ :=
  (rfl)

@[simp, grind =]
theorem gradedKoszulDiff_apply_coe (ν p : ℕ) (c : Set.powersetCard (Fin m) (p + 1) → 𝒜 ν)
    (t : Set.powersetCard (Fin m) p) :
    (gradedKoszulDiff 𝒜 g hg ν p c t : A) =
      ∑ i : Fin m, if hi : i ∈ t.val then (0 : A)
        else ExteriorAlgebra.basisEraseSign i (insert i t.val) •
          ((c (Set.powersetCard.ofCard (s := insert i t.val)
            (by simp [Finset.card_insert_of_notMem hi, Set.powersetCard.card_eq])) : A) * g i) :=
  (rfl)

private theorem exteriorPower_repr_koszulDifferential_coord_of_mem {p : ℕ}
    (z : ⋀[A]^(p + 1) (Fin m → A)) {i : Fin m} {t : Set.powersetCard (Fin m) p}
    (hi : i ∈ t.val) :
    ((Pi.basisFun A (Fin m)).exteriorPower p).repr
        (koszulDifferential ((Pi.basisFun A (Fin m)).coord i) p z) t = 0 := by
  let b := Pi.basisFun A (Fin m)
  conv_lhs => rw [← (b.exteriorPower (p + 1)).sum_repr z]
  rw [← Module.Basis.coord_apply, map_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [map_smul, map_smul, Module.Basis.coord_apply, smul_eq_mul]
  by_cases his : i ∈ s.val
  · rw [b.koszulDifferential_coord_exteriorPower_basis_of_mem his, map_zsmul_unit,
      Module.Basis.repr_self, Finsupp.smul_apply]
    have hne : Set.powersetCard.ofCard (n := p) (s := s.val.erase i)
        (by simp [Finset.card_erase_of_mem his, Set.powersetCard.card_eq]) ≠ t := fun heq ↦ by
      have hval : s.val.erase i = t.val := by simpa using congrArg Subtype.val heq
      have : i ∈ s.val.erase i := hval ▸ hi
      simp at this
    rw [Finsupp.single_eq_of_ne hne.symm, smul_zero, mul_zero]
  · rw [b.koszulDifferential_coord_exteriorPower_basis_of_notMem his, map_zero,
      Finsupp.zero_apply, mul_zero]

/-- **Bridge to `TauCeti.koszulDifferential`**: under `gradedKoszulEmbed`, `gradedKoszulDiff`
coincides with the restriction of `TauCeti.koszulDifferential (Fintype.linearCombination A g) p` to
`Set.powersetCard (Fin m) (p + 1) → 𝒜 ν`. -/
theorem gradedKoszulEmbed_gradedKoszulDiff (ν p : ℕ)
    (c : Set.powersetCard (Fin m) (p + 1) → 𝒜 ν) :
    gradedKoszulEmbed 𝒜 m (ν + d) p (gradedKoszulDiff 𝒜 g hg ν p c) =
      koszulDifferential (Fintype.linearCombination A g) p
        (gradedKoszulEmbed 𝒜 m ν (p + 1) c) := by
  let b := Pi.basisFun A (Fin m)
  apply (b.exteriorPower p).repr.injective
  ext t
  rw [exteriorPower_repr_gradedKoszulEmbed, gradedKoszulDiff_apply_coe,
    b.koszulDifferential_eq_sum _ p, ← Module.Basis.coord_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hφ : Fintype.linearCombination A g (b i) = g i := by simp [b]
  rw [hφ, map_smul, Module.Basis.coord_apply, smul_eq_mul]
  by_cases hi : i ∈ t.val
  · simp only [hi, ↓reduceDIte]
    rw [exteriorPower_repr_koszulDifferential_coord_of_mem _ hi, mul_zero]
  · simp only [hi, ↓reduceDIte]
    let s : Set.powersetCard (Fin m) (p + 1) :=
      Set.powersetCard.ofCard (s := insert i t.val)
        (by simp [Finset.card_insert_of_notMem hi, Set.powersetCard.card_eq])
    have his : i ∈ s.val := Finset.mem_insert_self i t.val
    have ht_eq : t = Set.powersetCard.ofCard (s := s.val.erase i)
        (by simp [Finset.card_erase_of_mem his, Set.powersetCard.card_eq]) :=
      Subtype.ext (by simp [s, Finset.erase_insert hi])
    have hcoord := b.exteriorPower_basis_repr_koszulDifferential_coord
      (gradedKoszulEmbed 𝒜 m ν (p + 1) c) his
    rw [← ht_eq, exteriorPower_repr_gradedKoszulEmbed] at hcoord
    rw [hcoord, mul_comm (c _ : A), Units.smul_def, Units.smul_def, ← mul_smul_comm]
    rfl

/-- Consecutive graded Koszul differentials compose to zero. -/
@[simp]
theorem gradedKoszulDiff_comp_eq_zero (ν p : ℕ) :
    gradedKoszulDiff 𝒜 g hg (ν + d) p ∘ₗ gradedKoszulDiff 𝒜 g hg ν (p + 1) = 0 :=
  LinearMap.ext fun c ↦ gradedKoszulEmbed_injective 𝒜 m (ν + d + d) p <| by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
      gradedKoszulEmbed_gradedKoszulDiff, gradedKoszulEmbed_gradedKoszulDiff,
      koszulDifferential_koszulDifferential]

/-- The `p`-th graded Koszul cycle submodule `(Z_p(g))_{ν + p d}` inside
`Set.powersetCard (Fin m) p → 𝒜 ν`: `⊤` for `p = 0`, and
`LinearMap.ker (gradedKoszulDiff 𝒜 g hg ν p)` for `p + 1`. -/
noncomputable def gradedKoszulCycle (ν : ℕ) :
    (p : ℕ) → Submodule K (Set.powersetCard (Fin m) p → 𝒜 ν)
  | 0 => ⊤
  | p + 1 => LinearMap.ker (gradedKoszulDiff 𝒜 g hg ν p)

@[simp, grind =]
theorem gradedKoszulCycle_zero (ν : ℕ) : gradedKoszulCycle 𝒜 g hg ν 0 = ⊤ := (rfl)

@[simp, grind =]
theorem gradedKoszulCycle_succ (ν p : ℕ) :
    gradedKoszulCycle 𝒜 g hg ν (p + 1) = LinearMap.ker (gradedKoszulDiff 𝒜 g hg ν p) := (rfl)

/-- A homogeneous `(p + 1)`-chain belongs to `gradedKoszulCycle 𝒜 g hg ν (p + 1)` if and only if
its image under `gradedKoszulEmbed` lies in `LinearMap.ker (koszulDifferential ...)`. -/
theorem mem_gradedKoszulCycle_succ_iff_mem_ker_koszulDifferential (ν p : ℕ)
    {c : Set.powersetCard (Fin m) (p + 1) → 𝒜 ν} :
    c ∈ gradedKoszulCycle 𝒜 g hg ν (p + 1) ↔
      gradedKoszulEmbed 𝒜 m ν (p + 1) c ∈
        LinearMap.ker (koszulDifferential (Fintype.linearCombination A g) p) := by
  rw [gradedKoszulCycle_succ, LinearMap.mem_ker, LinearMap.mem_ker,
    ← gradedKoszulEmbed_gradedKoszulDiff 𝒜 g hg ν p c]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ gradedKoszulEmbed_injective 𝒜 m (ν + d) p (by rwa [map_zero])⟩

private def powersetCardOneEquiv (m : ℕ) : Set.powersetCard (Fin m) 1 ≃ Fin m where
  toFun s := s.val.min' (Finset.card_pos.mp (by rw [Set.powersetCard.card_eq]; omega))
  invFun k := ⟨{k}, Finset.card_singleton k⟩
  left_inv s := by obtain ⟨k, hk⟩ := Finset.card_eq_one.mp s.prop; exact Subtype.ext (by simp [hk])
  right_inv k := Finset.min'_singleton k

private theorem gradedKoszulDiff_zero_coe (ν : ℕ)
    (c : Set.powersetCard (Fin m) 1 → 𝒜 ν) (t : Set.powersetCard (Fin m) 0) :
    (gradedKoszulDiff 𝒜 g hg ν 0 c t : A) =
      ∑ k : Fin m, (c ⟨{k}, Finset.card_singleton k⟩ : A) * g k := by
  have ht : t.val = ∅ := Finset.card_eq_zero.mp t.prop
  rw [gradedKoszulDiff_apply_coe]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnot : k ∉ t.val := by simp [ht]
  simp only [hnot, ↓reduceDIte]
  rw [show ExteriorAlgebra.basisEraseSign k (insert k t.val) = 1 by
        simp [ht, Finset.filter_singleton], one_smul,
    show Set.powersetCard.ofCard (s := insert k t.val)
      (by simp [Finset.card_insert_of_notMem hnot, Set.powersetCard.card_eq]) =
      ⟨{k}, Finset.card_singleton k⟩ from Subtype.ext (by simp [ht])]

/-- Canonical `K`-linear equivalence identifying `LinearMap.ker (gradedKoszulDiff 𝒜 g hg ν 0)`
with `gradedSyzygySubmodule 𝒜 g hg ν`. -/
noncomputable def gradedKoszulCycleOneEquiv (ν : ℕ) :
    LinearMap.ker (gradedKoszulDiff 𝒜 g hg ν 0) ≃ₗ[K] gradedSyzygySubmodule 𝒜 g hg ν where
  toFun c :=
    ⟨fun k ↦ c.1 ⟨{k}, Finset.card_singleton k⟩, by
      rw [mem_gradedSyzygySubmodule_iff, ← gradedKoszulDiff_zero_coe 𝒜 g hg ν c.1 ⟨∅, rfl⟩]
      simp [LinearMap.mem_ker.mp c.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun h :=
    ⟨fun s ↦ h.1 (powersetCardOneEquiv m s), by
      rw [LinearMap.mem_ker]
      refine funext fun t ↦ Subtype.ext ?_
      rw [gradedKoszulDiff_zero_coe, Pi.zero_apply, ZeroMemClass.coe_zero]
      change ∑ k : Fin m,
        (h.1 (powersetCardOneEquiv m ((powersetCardOneEquiv m).symm k)) : A) * g k = 0
      simpa only [Equiv.apply_symm_apply] using (mem_gradedSyzygySubmodule_iff 𝒜 g hg ν).mp h.2⟩
  left_inv c := Subtype.ext <| funext fun s ↦
    congrArg c.1 ((powersetCardOneEquiv m).symm_apply_apply s)
  right_inv h := Subtype.ext <| funext fun k ↦
    congrArg h.1 ((powersetCardOneEquiv m).apply_symm_apply k)

@[simp, grind =]
theorem gradedKoszulCycleOneEquiv_apply (ν : ℕ)
    (c : LinearMap.ker (gradedKoszulDiff 𝒜 g hg ν 0)) (k : Fin m) :
    (gradedKoszulCycleOneEquiv 𝒜 g hg ν c : Fin m → 𝒜 ν) k =
      c.1 ⟨{k}, Finset.card_singleton k⟩ := (rfl)

@[simp, grind =]
theorem gradedKoszulCycleOneEquiv_symm_apply_singleton (ν : ℕ)
    (h : gradedSyzygySubmodule 𝒜 g hg ν) (k : Fin m) :
    ((gradedKoszulCycleOneEquiv 𝒜 g hg ν).symm h : Set.powersetCard (Fin m) 1 → 𝒜 ν)
        ⟨{k}, Finset.card_singleton k⟩ = h.1 k :=
  congrArg h.1 ((powersetCardOneEquiv m).apply_symm_apply k)

/-- The first graded Koszul cycle submodule has the same `K`-dimension as
`gradedSyzygySubmodule 𝒜 g hg ν`. -/
theorem finrank_gradedKoszulCycle_one (ν : ℕ) :
    Module.finrank K (gradedKoszulCycle 𝒜 g hg ν 1) =
      Module.finrank K (gradedSyzygySubmodule 𝒜 g hg ν) :=
  (gradedKoszulCycleOneEquiv 𝒜 g hg ν).finrank_eq

/-- Above homological degree `m`, the graded Koszul cycle submodule vanishes (`Subsingleton`). -/
theorem subsingleton_gradedKoszulCycle_of_lt (ν : ℕ) {p : ℕ} (hp : m < p) :
    Subsingleton (gradedKoszulCycle 𝒜 g hg ν p) := by
  have hempty : IsEmpty (Set.powersetCard (Fin m) p) := ⟨fun s ↦ by
    have hle : s.val.card ≤ Fintype.card (Fin m) := Finset.card_le_univ s.val
    rw [Set.powersetCard.card_eq, Fintype.card_fin] at hle
    omega⟩
  exact ⟨fun _ _ ↦ Subtype.ext (funext fun s ↦ hempty.elim s)⟩

end GradedKoszulDiff

section GradedKoszulZero

variable {K : Type uK} {A : Type uA} [CommRing K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) (m ν : ℕ)

/-- Canonical `K`-linear equivalence `(Set.powersetCard (Fin m) 0 → 𝒜 ν) ≃ₗ[K] 𝒜 ν` evaluating at
the unique empty `0`-subset. -/
def gradedKoszulCycleZeroEquiv : (Set.powersetCard (Fin m) 0 → 𝒜 ν) ≃ₗ[K] 𝒜 ν where
  toFun c := c ⟨∅, Finset.card_empty⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a _ := a
  left_inv c := funext fun s ↦ by
    rw [show s = ⟨∅, Finset.card_empty⟩ from Subtype.ext (Finset.card_eq_zero.mp s.prop)]
  right_inv _ := rfl

@[simp, grind =]
theorem gradedKoszulCycleZeroEquiv_apply (c : Set.powersetCard (Fin m) 0 → 𝒜 ν) :
    gradedKoszulCycleZeroEquiv 𝒜 m ν c = c ⟨∅, Finset.card_empty⟩ := (rfl)

@[simp, grind =]
theorem gradedKoszulCycleZeroEquiv_symm_apply (a : 𝒜 ν) (s : Set.powersetCard (Fin m) 0) :
    (gradedKoszulCycleZeroEquiv 𝒜 m ν).symm a s = a := (rfl)

/-- The `0`-th graded Koszul cycle submodule has the same `K`-dimension as `𝒜 ν`. -/
theorem finrank_gradedKoszulCycle_zero [GradedAlgebra 𝒜]
    {d : ℕ} (g : Fin m → A) (hg : ∀ k, g k ∈ 𝒜 d) :
    Module.finrank K (gradedKoszulCycle 𝒜 g hg ν 0) = Module.finrank K (𝒜 ν) := by
  rw [gradedKoszulCycle_zero, finrank_top]
  exact (gradedKoszulCycleZeroEquiv 𝒜 m ν).finrank_eq

end GradedKoszulZero

section EulerCharacteristic

/-- Alternating Euler characteristic `∑ p : Fin (m + 1), (-1) ^ p * dims p` of a sequence of
Koszul cycle dimensions `dims : Fin (m + 1) → ℕ`. -/
def koszulAlternatingEulerChar {m : ℕ} (dims : Fin (m + 1) → ℕ) : ℤ :=
  ∑ p : Fin (m + 1), (-1 : ℤ) ^ (p : ℕ) * (dims p : ℤ)

theorem koszulAlternatingEulerChar_def {m : ℕ} (dims : Fin (m + 1) → ℕ) :
    koszulAlternatingEulerChar dims =
      ∑ p : Fin (m + 1), (-1 : ℤ) ^ (p : ℕ) * (dims p : ℤ) := (rfl)

/-- Weighted alternating sum `∑ p : Fin m, (-1) ^ p * (p + 1) * dims (p + 1)` computing the
predicted implicit degree from the dimensions of Koszul cycle spaces. -/
def koszulPredictedDegree {m : ℕ} (dims : Fin (m + 1) → ℕ) : ℤ :=
  ∑ p : Fin m, (-1 : ℤ) ^ (p : ℕ) * ((p : ℕ) + 1 : ℤ) * (dims p.succ : ℤ)

theorem koszulPredictedDegree_def {m : ℕ} (dims : Fin (m + 1) → ℕ) :
    koszulPredictedDegree dims =
      ∑ p : Fin m, (-1 : ℤ) ^ (p : ℕ) * ((p : ℕ) + 1 : ℤ) * (dims p.succ : ℤ) := (rfl)

@[simp]
theorem koszulAlternatingEulerChar_four (d₀ d₁ d₂ d₃ : ℕ) :
    koszulAlternatingEulerChar ![d₀, d₁, d₂, d₃] = (d₀ : ℤ) - d₁ + d₂ - d₃ := by
  rw [koszulAlternatingEulerChar_def, Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

@[simp]
theorem koszulPredictedDegree_four (d₀ d₁ d₂ d₃ : ℕ) :
    koszulPredictedDegree ![d₀, d₁, d₂, d₃] = (d₁ : ℤ) - 2 * d₂ + 3 * d₃ := by
  rw [koszulPredictedDegree_def, Fin.sum_univ_three]
  have h2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end EulerCharacteristic

/-! ### 3. Linear Syzygy Representation Matrix and Universal Vanishing -/

section EvalBasisVec

variable {K : Type uK} {A : Type uA} [CommRing K] [CommRing A] [Algebra K A]
variable {S : Submodule K A} {ι : Type*} (b : Module.Basis ι K S)
variable {B : Type uB} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)

/-- The row vector `(φ (b r))_{r ∈ ι}` obtained by evaluating a `K`-basis `b` of a submodule
`S ≤ A` along a `K`-algebra homomorphism `φ : A →ₐ[K] B`. -/
noncomputable def evalBasisVec : ι → B := fun r ↦ φ (b r : A)

theorem evalBasisVec_def : evalBasisVec b φ = fun r ↦ φ (b r : A) := (rfl)

@[simp, grind =]
theorem evalBasisVec_apply (r : ι) : evalBasisVec b φ r = φ (b r : A) := (rfl)

/-- The evaluated basis vector `evalBasisVec b φ` is nonzero if and only if `φ` does not vanish
identically on `S`. -/
theorem evalBasisVec_ne_zero_iff : evalBasisVec b φ ≠ 0 ↔ ∃ a ∈ S, φ a ≠ 0 := by
  constructor
  · intro hne
    by_contra h
    push Not at h
    exact hne (funext fun r ↦ h (b r : A) (b r).2)
  · rintro ⟨a, ha, hφa⟩ hzero
    apply hφa
    have hrepr : (⟨a, ha⟩ : S) =
        ∑ r ∈ (b.repr ⟨a, ha⟩).support, b.repr ⟨a, ha⟩ r • b r := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.linearCombination_repr ⟨a, ha⟩).symm
    have ha_eq : a = ∑ r ∈ (b.repr ⟨a, ha⟩).support, b.repr ⟨a, ha⟩ r • (b r : A) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hrepr
    rw [ha_eq, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_smul, show φ (b r : A) = 0 from congrFun hzero r, smul_zero]

end EvalBasisVec

section SyzygyMatrix

variable {K : Type uK} {A : Type uA} [CommRing K] [CommRing A] [Algebra K A]
variable {𝒜 : ℕ → Submodule K A} [GradedAlgebra 𝒜]
variable {m d ν : ℕ} {g : Fin m → A} {hg : ∀ k, g k ∈ 𝒜 d} {ιA ιS : Type*}
variable (bA : Module.Basis ιA K (𝒜 ν))

section WithFamily

variable (syz : ιS → gradedSyzygySubmodule 𝒜 g hg ν)

/-- The `ιA × ιS` linear syzygy representation matrix over `MvPolynomial (Fin m) K` attached to a
`K`-basis `bA` of `𝒜 ν` and a syzygy family `syz`, with `(r, s)`-entry
`∑ k, C (bA.repr ((syz s).1 k) r) * X k`. -/
noncomputable def syzygyMatrix : Matrix ιA ιS (MvPolynomial (Fin m) K) :=
  Matrix.of fun r s ↦
    ∑ k : Fin m, MvPolynomial.C (bA.repr ((syz s).1 k) r) * MvPolynomial.X k

theorem syzygyMatrix_def :
    syzygyMatrix bA syz =
      Matrix.of fun r s ↦
        ∑ k : Fin m, MvPolynomial.C (bA.repr ((syz s).1 k) r) * MvPolynomial.X k := (rfl)

@[simp, grind =]
theorem syzygyMatrix_apply (r : ιA) (s : ιS) :
    syzygyMatrix bA syz r s =
      ∑ k : Fin m, MvPolynomial.C (bA.repr ((syz s).1 k) r) * MvPolynomial.X k := (rfl)

/-- Every entry of `syzygyMatrix bA syz` is a homogeneous linear form (degree `1`). -/
theorem isHomogeneous_syzygyMatrix_entry (r : ιA) (s : ιS) :
    (syzygyMatrix bA syz r s).IsHomogeneous 1 := by
  rw [syzygyMatrix_apply]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ _

/-- Every maximal minor `((syzygyMatrix bA syz).submatrix id e).det` is a homogeneous polynomial
of degree `Fintype.card ιA`. -/
theorem isHomogeneous_det_submatrix_syzygyMatrix [Fintype ιA] [DecidableEq ιA] (e : ιA → ιS) :
    ((syzygyMatrix bA syz).submatrix id e).det.IsHomogeneous (Fintype.card ιA) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hprod : (∏ i : ιA, (syzygyMatrix bA syz).submatrix id e (σ i) i).IsHomogeneous
      (Fintype.card ιA) := by
    rw [show Fintype.card ιA = ∑ _ : ιA, 1 by simp]
    exact MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦
      isHomogeneous_syzygyMatrix_entry bA syz (σ i) (e i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa only [h, one_smul] using hprod
  · simpa only [h, Units.neg_smul, one_smul] using hprod.neg

/-- **Universal Annihilation Identity**: for any commutative `K`-algebra `B` and `K`-algebra
homomorphism `φ : A →ₐ[K] B`, `evalBasisVec bA φ` annihilates the evaluated syzygy matrix
`(syzygyMatrix bA syz).map (MvPolynomial.aeval (fun k ↦ φ (g k)))` on the left. -/
theorem evalBasisVec_vecMul_syzygyMatrix_map [Fintype ιA]
    {B : Type uB} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) :
    evalBasisVec bA φ ᵥ*
        (syzygyMatrix bA syz).map (MvPolynomial.aeval (fun k ↦ φ (g k))) = 0 := by
  ext s
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, syzygyMatrix_apply,
    evalBasisVec_apply, Pi.zero_apply, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (k : Fin m) :
      (∑ r : ιA, φ (bA r : A) * (algebraMap K B (bA.repr ((syz s).1 k) r) * φ (g k))) =
        φ (((syz s).1 k : A)) * φ (g k) := by
    have hmul : (∑ r : ιA, φ (bA r : A) * (algebraMap K B (bA.repr ((syz s).1 k) r) * φ (g k))) =
        (∑ r : ιA, algebraMap K B (bA.repr ((syz s).1 k) r) * φ (bA r : A)) * φ (g k) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    congr 1
    have hrepr : ((syz s).1 k : A) = ∑ r : ιA, bA.repr ((syz s).1 k) r • (bA r : A) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (bA.sum_repr ((syz s).1 k)).symm
    rw [hrepr, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, Algebra.smul_def]
  simp_rw [hterm, ← map_mul, ← map_sum]
  rw [(mem_gradedSyzygySubmodule_iff 𝒜 g hg ν).mp (syz s).2, map_zero]

/-- **Universal Vanishing of Maximal Minors**: over any integral-domain `K`-algebra `B`, if
`evalBasisVec bA φ ≠ 0`, then every maximal minor `((syzygyMatrix bA syz).submatrix id e).det`
vanishes at `(φ (g 0), …, φ (g (m - 1)))`. -/
theorem det_submatrix_syzygyMatrix_aeval_eq_zero [Fintype ιA] [DecidableEq ιA]
    {B : Type uB} [CommRing B] [IsDomain B] [Algebra K B] (φ : A →ₐ[K] B)
    (hφ : evalBasisVec bA φ ≠ 0) (e : ιA → ιS) :
    MvPolynomial.aeval (fun k ↦ φ (g k)) (((syzygyMatrix bA syz).submatrix id e).det) = 0 := by
  let ψ : MvPolynomial (Fin m) K →+* B := (MvPolynomial.aeval (fun k ↦ φ (g k))).toRingHom
  let M : Matrix ιA ιA B := ((syzygyMatrix bA syz).submatrix id e).map ψ
  have hmap : MvPolynomial.aeval (fun k ↦ φ (g k)) (((syzygyMatrix bA syz).submatrix id e).det) =
      M.det := by
    change ψ (((syzygyMatrix bA syz).submatrix id e).det) = M.det
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  rw [hmap]
  have hvec : evalBasisVec bA φ ᵥ* M = 0 := by
    ext j
    simpa only [M, ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.vecMul, dotProduct,
      Matrix.map_apply, Matrix.submatrix_apply, id_eq, Pi.zero_apply] using
      congrFun (evalBasisVec_vecMul_syzygyMatrix_map bA syz φ) (e j)
  have hadj : M.det • evalBasisVec bA φ = 0 := by
    have hmul : (evalBasisVec bA φ ᵥ* M) ᵥ* M.adjugate = 0 := by rw [hvec, Matrix.zero_vecMul]
    rwa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hφ
  have hprod : M.det * evalBasisVec bA φ r = 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hadj r
  exact (mul_eq_zero.mp hprod).resolve_right hr

/-- Every maximal minor of `syzygyMatrix bA syz` lies in `RingHom.ker (MvPolynomial.aeval ...)`
whenever `B` is an integral domain and `∃ a ∈ 𝒜 ν, φ a ≠ 0`. -/
theorem det_submatrix_syzygyMatrix_mem_ker_aeval [Fintype ιA] [DecidableEq ιA]
    {B : Type uB} [CommRing B] [IsDomain B] [Algebra K B] (φ : A →ₐ[K] B)
    (hφ : ∃ a ∈ 𝒜 ν, φ a ≠ 0) (e : ιA → ιS) :
    ((syzygyMatrix bA syz).submatrix id e).det ∈
      RingHom.ker (MvPolynomial.aeval (fun k ↦ φ (g k))).toRingHom :=
  RingHom.mem_ker.mpr <|
    det_submatrix_syzygyMatrix_aeval_eq_zero bA syz φ ((evalBasisVec_ne_zero_iff bA φ).mpr hφ) e

/-- Whenever `φ : A →ₐ[K] B` is nonvanishing on `𝒜 ν`, the rows of the evaluated syzygy matrix
are linearly dependent over `B`. -/
theorem not_linearIndependent_row_syzygyMatrix_map [Finite ιA]
    {B : Type uB} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (hφ : ∃ a ∈ 𝒜 ν, φ a ≠ 0) :
    ¬ LinearIndependent B
        ((syzygyMatrix bA syz).map (MvPolynomial.aeval (fun k ↦ φ (g k)))).row := by
  have : Fintype ιA := Fintype.ofFinite ιA
  intro hli
  have hsum : ∑ r : ιA, evalBasisVec bA φ r •
      ((syzygyMatrix bA syz).map (MvPolynomial.aeval (fun k ↦ φ (g k)))).row r = 0 := by
    ext s
    have h0 := congrFun (evalBasisVec_vecMul_syzygyMatrix_map bA syz φ) s
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.vecMul,
      dotProduct, Pi.zero_apply] using h0
  exact (evalBasisVec_ne_zero_iff bA φ).mpr hφ
    (funext (Fintype.linearIndependent_iff.mp hli _ hsum))

/-- **Right-multiplication invariance of `syzygyMatrix`**: if `syz' s' = ∑ s, P s s' • syz s`,
then `syzygyMatrix bA syz' = syzygyMatrix bA syz * P.map MvPolynomial.C`. -/
theorem syzygyMatrix_eq_mul_map_C {ιS' : Type*} [Fintype ιS]
    (syz' : ιS' → gradedSyzygySubmodule 𝒜 g hg ν)
    (P : Matrix ιS ιS' K) (hP : ∀ s', syz' s' = ∑ s : ιS, P s s' • syz s) :
    syzygyMatrix bA syz' = syzygyMatrix bA syz * P.map MvPolynomial.C := by
  funext r s'
  simp only [syzygyMatrix_apply, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomp : (syz' s').1 k = ∑ s : ιS, P s s' • (syz s).1 k := by
    simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply] using
      congrFun (congrArg Subtype.val (hP s')) k
  rw [hcomp, ← bA.coord_apply r, map_sum, map_sum (MvPolynomial.C (σ := Fin m)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, bA.coord_apply, smul_eq_mul, map_mul]
  ring

end WithFamily

/-- **Change of syzygy basis**: changing between two `K`-bases `bS` and `bS'` of
`gradedSyzygySubmodule 𝒜 g hg ν` multiplies `syzygyMatrix` on the right by
`(bS.toMatrix bS').map MvPolynomial.C`. -/
theorem syzygyMatrix_changeOfBasis {ιS' : Type*} [Fintype ιS]
    (bS : Module.Basis ιS K (gradedSyzygySubmodule 𝒜 g hg ν))
    (bS' : Module.Basis ιS' K (gradedSyzygySubmodule 𝒜 g hg ν)) :
    syzygyMatrix bA bS' = syzygyMatrix bA bS * (bS.toMatrix bS').map MvPolynomial.C :=
  syzygyMatrix_eq_mul_map_C bA bS bS' (bS.toMatrix bS') fun s' ↦ by
    simpa only [Module.Basis.toMatrix_apply] using (bS.sum_repr (bS' s')).symm

end SyzygyMatrix

end TauCeti
