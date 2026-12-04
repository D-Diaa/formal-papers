/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Sym.NatCard
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.CoordinateFunctor
public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
public import TauCeti.Topology.VectorBundle.FiniteRank.CoordinateFunctor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates

/-!
# Symmetric Powers of Finite-Rank Vector Bundles in Coordinates

This module mirrors `TauCeti`'s coordinate-functor architecture for exterior powers to construct
the `j`th symmetric power functor `Sym^j` on finite-rank vector bundle cores and smooth/holomorphic
vector bundles:

1. **Coordinate basis and linear equivalence**: `SymmetricPower.finMultichooseEquiv` enumerates
   `Sym (Fin m) j` by `Fin (m.multichoose j)` via `Sym.natCard_sym_eq_multichoose`, inducing the
   coordinate basis `SymmetricPower.piBasis` and linear equivalence `SymmetricPower.piEquiv` of
   `Sym[R]^j (Fin m → R)` with `Fin (m.multichoose j) → R`, together with the universe-polymorphic
   homogeneous-submodule identification `SymmetricPower.homogeneousPiBasis` and
   `SymmetricPower.homogeneousPiEquiv`.
2. **Symmetric-power coordinate matrices and polynomial sum formula**:
   `LinearMap.symmetricPowerCoords` sends `g : (Fin m → R) →ₗ[R] (Fin n → R)` to its induced map
   on symmetric-power coordinates, satisfying functoriality (`_id`, `_comp`), intertwinement with
   `SymmetricPower.map` (`_eq_piEquiv`, `_piEquiv`), and the explicit finite polynomial sum
   formula `LinearMap.symmetricPowerCoords_eq_sum`.
3. **Continuous and analytic coordinate operators**: `ContinuousLinearMap.symmetricPowerCoords`
   lifts the construction to continuous linear operators over any `[NontriviallyNormedField 𝕜]`,
   proving continuity (`ContinuousLinearMap.continuous_symmetricPowerCoords`) and arbitrary
   regularity (`ContinuousLinearMap.contDiff_symmetricPowerCoords`).
4. **Coordinate functor, bundle functor, regularity, and low degrees**:
   `TauCeti.CoordinateFunctor.symmetricPower`, `TauCeti.FiniteRankBundleCore.symmetricPower`,
   regularity preservation `TauCeti.FiniteRankBundleCore.isContMDiff_symmetricPower_obj` and
   `TauCeti.FiniteRankBundleCore.contMDiff_totalSpaceMap_symmetricPower_map`, and low-degree
   identifications `TauCeti.FiniteRankBundleCore.symmetricPowerZeroIso` (`Sym^0 A ≅ trivial 𝕜 B 1`)
   and `TauCeti.FiniteRankBundleCore.symmetricPowerOneIso` (`Sym^1 A ≅ A`).
5. **Sharpness and rank witnesses**: `SymmetricPower.multichoose_two_two_ne` (`6 ≠ 5`) and concrete
   rank-`2` complex bundle witnesses showing `Sym^2 (Sym^2 E)` has rank `6 ≠ 5 = rank (Sym^4 E)`,
   together with positive rank witnesses for `Sym^0`, `Sym^1`, and `Sym^2`.

## Main declarations

* `SymmetricPower.finMultichooseEquiv`, `SymmetricPower.piBasis`, `SymmetricPower.piEquiv`,
  `SymmetricPower.homogeneousPiBasis`, `SymmetricPower.homogeneousPiEquiv`
* `LinearMap.symmetricPowerCoords`, `LinearMap.symmetricPowerCoords_id`,
  `LinearMap.symmetricPowerCoords_comp`, `LinearMap.symmetricPowerCoords_apply`,
  `LinearMap.symmetricPowerCoords_eq_sum`
* `ContinuousLinearMap.symmetricPowerCoords`,
  `ContinuousLinearMap.continuous_symmetricPowerCoords`,
  `ContinuousLinearMap.contDiff_symmetricPowerCoords`
* `TauCeti.CoordinateFunctor.symmetricPower`, `TauCeti.FiniteRankBundleCore.symmetricPower`,
  `TauCeti.FiniteRankBundleCore.isContMDiff_symmetricPower_obj`,
  `TauCeti.FiniteRankBundleCore.contMDiff_totalSpaceMap_symmetricPower_map`,
  `TauCeti.FiniteRankBundleCore.symmetricPowerZeroIso`,
  `TauCeti.FiniteRankBundleCore.symmetricPowerOneIso`,
  `TauCeti.FiniteRankBundleCore.symmetricPowerOneNatIso`
* `SymmetricPower.multichoose_two_two_ne`,
  `TauCeti.FiniteRankBundleCore.rank_symmetricPower_two_trivial_two`,
  `TauCeti.FiniteRankBundleCore.rank_symmetricPower_two_two_ne_four`
-/

@[expose] public section

open Bundle CategoryTheory Module
open scoped ContDiff Manifold TensorProduct

namespace SymmetricPower

/-! ### 1. Enumerating unordered tuples and coordinate bases -/

/-- An enumeration of the unordered `j`-tuples `Sym (Fin m) j` by `Fin (m.multichoose j)`. -/
noncomputable def finMultichooseEquiv (m j : ℕ) : Sym (Fin m) j ≃ Fin (m.multichoose j) := by
  classical
  exact Fintype.equivFinOfCardEq <| by
    rw [← Nat.card_eq_fintype_card, Sym.natCard_sym_eq_multichoose, Nat.card_eq_fintype_card,
      Fintype.card_fin]

/-- A chosen ordered representative of an unordered `j`-tuple over `Fin m`. The coordinate formulas
below are independent of this choice. -/
noncomputable def repOfSym {m j : ℕ} (s : Sym (Fin m) j) : Fin j → Fin m :=
  Function.surjInv Sym.ofFn_surjective s

/-- Applying `Sym.ofFn` to `repOfSym s` recovers `s`. -/
@[simp]
theorem ofFn_repOfSym {m j : ℕ} (s : Sym (Fin m) j) : Sym.ofFn (repOfSym s) = s :=
  Function.surjInv_eq Sym.ofFn_surjective s

section SymmetricPowerBasis

variable (R : Type) [CommRing R]

/-- The basis of `Sym[R]^j(Fin m → R)` by pure symmetric tensors of standard basis vectors,
indexed by `Fin (m.multichoose j)` through `SymmetricPower.finMultichooseEquiv`. -/
noncomputable def piBasis (m j : ℕ) : Basis (Fin (m.multichoose j)) R (Sym[R]^j(Fin m → R)) :=
  ((Pi.basisFun R (Fin m)).symmetricPower j).reindex (finMultichooseEquiv m j)

/-- The basis vector indexed by `s` is the pure symmetric tensor of the standard basis vectors
listed by `(finMultichooseEquiv m j).symm s`. -/
theorem piBasis_apply (m j : ℕ) (s : Fin (m.multichoose j)) :
    piBasis R m j s =
      tprodOfSym R (Pi.basisFun R (Fin m)) ((finMultichooseEquiv m j).symm s) := by
  rw [piBasis, Basis.reindex_apply, Basis.symmetricPower_apply]

/-- The coordinates of `Sym[R]^j(Fin m → R)` in the basis `SymmetricPower.piBasis`. -/
noncomputable def piEquiv (m j : ℕ) : Sym[R]^j(Fin m → R) ≃ₗ[R] (Fin (m.multichoose j) → R) :=
  (piBasis R m j).equivFun

/-- The coordinate indexed by `s` is the coefficient of the symmetric-power basis vector
enumerated by `s`. -/
theorem piEquiv_apply (m j : ℕ) (x : Sym[R]^j(Fin m → R)) (s : Fin (m.multichoose j)) :
    piEquiv R m j x s =
      ((Pi.basisFun R (Fin m)).symmetricPower j).repr x ((finMultichooseEquiv m j).symm s) := by
  rw [piEquiv, Basis.equivFun_apply, piBasis, Basis.repr_reindex_apply]

/-- The inverse of `piEquiv` sends the `s`th standard coordinate vector to `piBasis R m j s`. -/
@[simp]
theorem piEquiv_symm_apply_single (m j : ℕ) (s : Fin (m.multichoose j)) :
    (piEquiv R m j).symm (Pi.single s 1) = piBasis R m j s := by
  simp [piEquiv, Basis.equivFun_symm_apply, Pi.single_apply]

end SymmetricPowerBasis

section HomogeneousBasis

variable (R : Type*) [CommRing R]

/-- The monomial basis of the degree-`j` homogeneous component
`TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin m → R) j`, indexed by `Fin (m.multichoose j)`.
This agrees with `SymmetricPower.piBasis` when `R : Type` and works in every universe. -/
noncomputable def homogeneousPiBasis (m j : ℕ) :
    Basis (Fin (m.multichoose j)) R
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin m → R) j) :=
  ((Pi.basisFun R (Fin m)).symmetricAlgebraHomogeneous j).reindex (finMultichooseEquiv m j)

/-- The coordinate equivalence of `TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin m → R) j`
with `Fin (m.multichoose j) → R` in `SymmetricPower.homogeneousPiBasis`. -/
noncomputable def homogeneousPiEquiv (m j : ℕ) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin m → R) j ≃ₗ[R]
      (Fin (m.multichoose j) → R) :=
  (homogeneousPiBasis R m j).equivFun

/-- The coordinate indexed by `s` is the coefficient in the homogeneous monomial basis. -/
theorem homogeneousPiEquiv_apply (m j : ℕ)
    (x : TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin m → R) j)
    (s : Fin (m.multichoose j)) :
    homogeneousPiEquiv R m j x s =
      ((Pi.basisFun R (Fin m)).symmetricAlgebraHomogeneous j).repr x
        ((finMultichooseEquiv m j).symm s) := by
  rw [homogeneousPiEquiv, Basis.equivFun_apply, homogeneousPiBasis, Basis.repr_reindex_apply]

/-- The inverse of `homogeneousPiEquiv` sends `Pi.single s 1` to `homogeneousPiBasis R m j s`. -/
@[simp]
theorem homogeneousPiEquiv_symm_apply_single (m j : ℕ) (s : Fin (m.multichoose j)) :
    (homogeneousPiEquiv R m j).symm (Pi.single s 1) = homogeneousPiBasis R m j s := by
  simp [homogeneousPiEquiv, Basis.equivFun_symm_apply, Pi.single_apply]

/-- Functoriality on homogeneous components of the symmetric algebra. -/
noncomputable def homogeneousMap {m n : ℕ} (j : ℕ) (g : (Fin m → R) →ₗ[R] (Fin n → R)) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin m → R) j →ₗ[R]
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin n → R) j :=
  (SymmetricAlgebra.map R g).toLinearMap.restrict fun _ hx ↦
    TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule g hx

@[simp]
theorem coe_homogeneousMap_apply {m n : ℕ} (j : ℕ) (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (x : TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin m → R) j) :
    (homogeneousMap R j g x : SymmetricAlgebra R (Fin n → R)) = SymmetricAlgebra.map R g x :=
  (rfl)

end HomogeneousBasis

end SymmetricPower

/-! ### 2. Symmetric-power coordinate maps for linear maps -/

namespace LinearMap

open SymmetricPower TauCeti.SymmetricAlgebra TauCeti.SymmetricPower

section UniversePoly

variable {R : Type*} [CommRing R]

/-- The `j`th symmetric power of a linear map between coordinate spaces, in the coordinates
`SymmetricPower.homogeneousPiEquiv` (equivalently `SymmetricPower.piEquiv` over `Type`). -/
noncomputable def symmetricPowerCoords (j : ℕ) {m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R)) :
    (Fin (m.multichoose j) → R) →ₗ[R] (Fin (n.multichoose j) → R) :=
  (homogeneousPiEquiv R n j).toLinearMap ∘ₗ
    homogeneousMap R j g ∘ₗ (homogeneousPiEquiv R m j).symm.toLinearMap

@[simp]
theorem symmetricPowerCoords_id (j m : ℕ) :
    (LinearMap.id : (Fin m → R) →ₗ[R] (Fin m → R)).symmetricPowerCoords j = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [symmetricPowerCoords, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  have hid :
      homogeneousMap R j (LinearMap.id : (Fin m → R) →ₗ[R] (Fin m → R))
          ((homogeneousPiEquiv R m j).symm v) =
        (homogeneousPiEquiv R m j).symm v :=
    Subtype.ext (by simp)
  rw [hid, LinearEquiv.apply_symm_apply]

@[simp]
theorem symmetricPowerCoords_comp (j : ℕ) {l m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (f : (Fin l → R) →ₗ[R] (Fin m → R)) :
    (g ∘ₗ f).symmetricPowerCoords j = g.symmetricPowerCoords j ∘ₗ f.symmetricPowerCoords j := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [symmetricPowerCoords, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  congr 1
  apply Subtype.ext
  simp [← SymmetricAlgebra.map_comp_map]

/-- Single-column evaluation of `LinearMap.symmetricPowerCoords` as an explicit finite polynomial
in the matrix entries of `g`, summing over all ordered `j`-tuples in `Fin n` representing the
target unordered tuple. -/
theorem symmetricPowerCoords_single_apply (j : ℕ) {m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (t : Fin (m.multichoose j)) (s : Fin (n.multichoose j)) :
    g.symmetricPowerCoords j (Pi.single t 1) s =
      ∑ p ∈ Finset.univ.filter
          (fun p : Fin j → Fin n ↦ Sym.ofFn p = (finMultichooseEquiv n j).symm s),
        ∏ i : Fin j, g (Pi.single (repOfSym ((finMultichooseEquiv m j).symm t) i) 1) (p i) := by
  classical
  let σ : Sym (Fin m) j := (finMultichooseEquiv m j).symm t
  let τ : Sym (Fin n) j := (finMultichooseEquiv n j).symm s
  let p₀ : Fin j → Fin m := repOfSym σ
  have hp₀ : Sym.ofFn p₀ = σ := ofFn_repOfSym σ
  have hbasis_m :
      ((homogeneousPiBasis R m j t : homogeneousSubmodule R (Fin m → R) j) :
        SymmetricAlgebra R (Fin m → R)) =
        ∏ i : Fin j, SymmetricAlgebra.ι R (Fin m → R) (Pi.single (p₀ i) 1) := by
    rw [homogeneousPiBasis, Basis.reindex_apply, Basis.coe_symmetricAlgebraHomogeneous_apply]
    change ((σ : Multiset (Fin m)).map
      fun i ↦ SymmetricAlgebra.ι R (Fin m → R) (Pi.basisFun R (Fin m) i)).prod = _
    rw [← hp₀, Sym.coe_ofFn, ← List.prod_ofFn]
    simp only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, Pi.basisFun_apply]
    rfl
  have himage :
      SymmetricAlgebra.map R g (homogeneousPiBasis R m j t : SymmetricAlgebra R (Fin m → R)) =
        ∏ i : Fin j, SymmetricAlgebra.ι R (Fin n → R) (g (Pi.single (p₀ i) 1)) := by
    rw [hbasis_m, map_prod]
    simp [SymmetricAlgebra.map_apply_ι]
  have hpoly :
      SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin n))
          (SymmetricAlgebra.map R g
            (homogeneousPiBasis R m j t : SymmetricAlgebra R (Fin m → R))) =
        ∑ p : Fin j → Fin n,
          (∏ i : Fin j, g (Pi.single (p₀ i) 1) (p i)) •
            MvPolynomial.monomial (Sym.equivFinsuppDegree (Fin n) j (Sym.ofFn p)).1 1 := by
    rw [himage, map_prod]
    have hterm (i : Fin j) :
        SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin n))
            (SymmetricAlgebra.ι R (Fin n → R) (g (Pi.single (p₀ i) 1))) =
          ∑ k : Fin n, g (Pi.single (p₀ i) 1) k • MvPolynomial.X k := by
      rw [SymmetricAlgebra.equivMvPolynomial_ι]
      simp [Basis.constr_apply_fintype]
    simp_rw [hterm, Fintype.prod_sum, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    rw [← List.prod_ofFn]
    have hexp :
        (Sym.equivFinsuppDegree (Fin n) j (Sym.ofFn p)).1 =
          (List.ofFn p : Multiset (Fin n)).toFinsupp := by
      rw [Sym.coe_equivFinsuppDegree_apply, Sym.coe_ofFn]
    rw [hexp]
    simpa only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, Function.comp_def] using
      TauCeti.prod_map_X_eq_monomial (R := R) (List.ofFn p : Multiset (Fin n))
  have hrepr (y : homogeneousSubmodule R (Fin n → R) j) :
      ((Pi.basisFun R (Fin n)).symmetricAlgebraHomogeneous j).repr y τ =
        (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin n))
            (y : SymmetricAlgebra R (Fin n → R))).coeff
          (Sym.equivFinsuppDegree (Fin n) j τ).1 := by
    let b := (Pi.basisFun R (Fin n)).symmetricAlgebraHomogeneous j
    have hy : (y : SymmetricAlgebra R (Fin n → R)) =
        ∑ μ : Sym (Fin n) j, b.repr y μ • (b μ : SymmetricAlgebra R (Fin n → R)) := by
      conv_lhs => rw [← b.sum_repr y]
      push_cast
      rfl
    rw [hy, map_sum]
    dsimp only [b]
    simp_rw [map_smul, equivMvPolynomial_symmetricAlgebraHomogeneous_apply]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single τ]
    · simp
    · intro μ _ hμ
      have hne : (Sym.equivFinsuppDegree (Fin n) j μ).1 ≠
          (Sym.equivFinsuppDegree (Fin n) j τ).1 := by
        intro h
        exact hμ ((Sym.equivFinsuppDegree (Fin n) j).injective (Subtype.ext h))
      simp only [hne, ↓reduceIte]
    · intro hτ
      exact absurd (Finset.mem_univ τ) hτ
  rw [symmetricPowerCoords, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, homogeneousPiEquiv_symm_apply_single, homogeneousPiEquiv_apply]
  change ((Pi.basisFun R (Fin n)).symmetricAlgebraHomogeneous j).repr
      (homogeneousMap R j g (homogeneousPiBasis R m j t)) τ = _
  rw [hrepr, coe_homogeneousMap_apply, hpoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinj : (Sym.equivFinsuppDegree (Fin n) j (Sym.ofFn p)).1 =
      (Sym.equivFinsuppDegree (Fin n) j τ).1 ↔ Sym.ofFn p = τ := by
    rw [← Subtype.ext_iff, (Sym.equivFinsuppDegree (Fin n) j).apply_eq_iff_eq]
  simp only [hinj]
  rfl

/-- Explicit coordinate-by-coordinate polynomial evaluation of `LinearMap.symmetricPowerCoords`. -/
theorem symmetricPowerCoords_apply (j : ℕ) {m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (v : Fin (m.multichoose j) → R) (s : Fin (n.multichoose j)) :
    g.symmetricPowerCoords j v s =
      ∑ t : Fin (m.multichoose j), v t *
        ∑ p ∈ Finset.univ.filter
            (fun p : Fin j → Fin n ↦ Sym.ofFn p = (finMultichooseEquiv n j).symm s),
          ∏ i : Fin j, g (Pi.single (repOfSym ((finMultichooseEquiv m j).symm t) i) 1) (p i) := by
  have hv : v = ∑ t : Fin (m.multichoose j), v t • Pi.single t 1 := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    symmetricPowerCoords_single_apply]

/-- Explicit finite polynomial sum decomposition of `LinearMap.symmetricPowerCoords` as a sum
of rank-one operators whose entries are polynomials in the matrix entries of `g`. -/
theorem symmetricPowerCoords_eq_sum (j : ℕ) {m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R)) :
    g.symmetricPowerCoords j =
      ∑ t : Fin (m.multichoose j),
        (LinearMap.proj t).smulRight fun s ↦
          ∑ p ∈ Finset.univ.filter
              (fun p : Fin j → Fin n ↦ Sym.ofFn p = (finMultichooseEquiv n j).symm s),
            ∏ i : Fin j,
              g (Pi.single (repOfSym ((finMultichooseEquiv m j).symm t) i) 1) (p i) := by
  refine LinearMap.ext fun v ↦ funext fun s ↦ ?_
  rw [symmetricPowerCoords_apply, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [LinearMap.smulRight_apply]

end UniversePoly

section TypeZero

variable {R : Type} [CommRing R]

private theorem homogeneousPiEquiv_equivHomogeneous (m j : ℕ) (x : Sym[R]^j(Fin m → R)) :
    homogeneousPiEquiv R m j
        (equivHomogeneous (R := R) (M := Fin m → R) j x) =
      piEquiv R m j x := by
  suffices h :
      (homogeneousPiEquiv R m j).toLinearMap ∘ₗ
          (equivHomogeneous (R := R) (M := Fin m → R) j).toLinearMap =
        (piEquiv R m j).toLinearMap from
    LinearMap.congr_fun h x
  refine (piBasis R m j).ext fun s ↦ ?_
  have hpi : piEquiv R m j (piBasis R m j s) = Pi.single s 1 := by
    apply (piEquiv R m j).symm.injective
    simp
  have heq :
      equivHomogeneous (R := R) (M := Fin m → R) j (piBasis R m j s) =
        homogeneousPiBasis R m j s := by
    apply Subtype.ext
    rw [coe_equivHomogeneous_apply, piBasis, Basis.reindex_apply,
      toSymmetricAlgebra_symmetricPower_apply, homogeneousPiBasis, Basis.reindex_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heq, hpi]
  apply (homogeneousPiEquiv R m j).symm.injective
  simp

private theorem equivHomogeneous_piEquiv_symm (m j : ℕ) (v : Fin (m.multichoose j) → R) :
    equivHomogeneous (R := R) (M := Fin m → R) j ((piEquiv R m j).symm v) =
      (homogeneousPiEquiv R m j).symm v := by
  apply (homogeneousPiEquiv R m j).injective
  rw [homogeneousPiEquiv_equivHomogeneous, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

private theorem toSymmetricAlgebra_map {m n : ℕ} (j : ℕ) (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (x : Sym[R]^j(Fin m → R)) :
    toSymmetricAlgebra R (Fin n → R) j (SymmetricPower.map g x) =
      SymmetricAlgebra.map R g (toSymmetricAlgebra R (Fin m → R) j x) := by
  suffices h :
      toSymmetricAlgebra R (Fin n → R) j ∘ₗ SymmetricPower.map g =
        (SymmetricAlgebra.map R g).toLinearMap ∘ₗ toSymmetricAlgebra R (Fin m → R) j from
    LinearMap.congr_fun h x
  refine SymmetricPower.ext fun u ↦ ?_
  simp

/-- Over `Type`, `LinearMap.symmetricPowerCoords` agrees with conjugating `SymmetricPower.map`
by `SymmetricPower.piEquiv`. -/
theorem symmetricPowerCoords_eq_piEquiv (j : ℕ) {m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R)) :
    g.symmetricPowerCoords j =
      (piEquiv R n j).toLinearMap ∘ₗ SymmetricPower.map g ∘ₗ (piEquiv R m j).symm.toLinearMap := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [symmetricPowerCoords, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← equivHomogeneous_piEquiv_symm]
  have hmap :
      homogeneousMap R j g
          (equivHomogeneous (R := R) (M := Fin m → R) j ((piEquiv R m j).symm v)) =
        equivHomogeneous (R := R) (M := Fin n → R) j
          (SymmetricPower.map g ((piEquiv R m j).symm v)) := by
    apply Subtype.ext
    simp [toSymmetricAlgebra_map]
  rw [hmap, homogeneousPiEquiv_equivHomogeneous]

/-- The symmetric-power coordinate map corresponds to `SymmetricPower.map` under
`SymmetricPower.piEquiv`. -/
@[simp]
theorem symmetricPowerCoords_piEquiv (j : ℕ) {m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (x : Sym[R]^j(Fin m → R)) :
    g.symmetricPowerCoords j (piEquiv R m j x) = piEquiv R n j (SymmetricPower.map g x) := by
  rw [symmetricPowerCoords_eq_piEquiv]
  simp

/-- Inverse-coordinate intertwinement for `LinearMap.symmetricPowerCoords`. -/
theorem piEquiv_symm_symmetricPowerCoords (j : ℕ) {m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (v : Fin (m.multichoose j) → R) :
    (piEquiv R n j).symm (g.symmetricPowerCoords j v) =
      SymmetricPower.map g ((piEquiv R m j).symm v) := by
  rw [symmetricPowerCoords_eq_piEquiv]
  simp

end TypeZero

end LinearMap

/-! ### 3. Low-degree coordinate equivalences -/

namespace SymmetricPower

section LowDegreeLinear

variable {R : Type*} [CommRing R]

open TauCeti.SymmetricAlgebra

/-- The degree-zero coordinate space is the coordinate line, through
`TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv`. -/
noncomputable def piZeroEquiv (m : ℕ) : (Fin (m.multichoose 0) → R) ≃ₗ[R] (Fin 1 → R) :=
  (homogeneousPiEquiv R m 0).symm ≪≫ₗ
    homogeneousSubmoduleZeroEquiv R (Fin m → R) ≪≫ₗ
    (LinearEquiv.funUnique (Fin 1) R R).symm

/-- In degree zero, every symmetric-power coordinate map is the identity, read in
`SymmetricPower.piZeroEquiv`. -/
@[simp]
theorem piZeroEquiv_symmetricPowerCoords {m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (v : Fin (m.multichoose 0) → R) :
    piZeroEquiv n (g.symmetricPowerCoords 0 v) = piZeroEquiv m v := by
  have hnat :
      homogeneousSubmoduleZeroEquiv R (Fin n → R)
          (homogeneousMap R 0 g ((homogeneousPiEquiv R m 0).symm v)) =
        homogeneousSubmoduleZeroEquiv R (Fin m → R) ((homogeneousPiEquiv R m 0).symm v) := by
    obtain ⟨r, hr⟩ := (homogeneousSubmoduleZeroEquiv R (Fin m → R)).symm.surjective
      ((homogeneousPiEquiv R m 0).symm v)
    rw [← hr, LinearEquiv.apply_symm_apply]
    have hmap :
        homogeneousMap R 0 g ((homogeneousSubmoduleZeroEquiv R (Fin m → R)).symm r) =
          (homogeneousSubmoduleZeroEquiv R (Fin n → R)).symm r := by
      apply Subtype.ext
      simp
    rw [hmap, LinearEquiv.apply_symm_apply]
  simp only [piZeroEquiv, LinearEquiv.trans_apply, LinearMap.symmetricPowerCoords,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact congrArg (LinearEquiv.funUnique (Fin 1) R R).symm hnat

/-- The degree-one coordinate space is the original coordinate space, through
`TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv`. -/
noncomputable def piOneEquiv (m : ℕ) : (Fin (m.multichoose 1) → R) ≃ₗ[R] (Fin m → R) :=
  (homogeneousPiEquiv R m 1).symm ≪≫ₗ homogeneousSubmoduleOneEquiv R (Fin m → R)

/-- In degree one, the symmetric-power coordinate map of `g` is `g`, read in
`SymmetricPower.piOneEquiv`. -/
@[simp]
theorem piOneEquiv_symmetricPowerCoords {m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R))
    (v : Fin (m.multichoose 1) → R) :
    piOneEquiv n (g.symmetricPowerCoords 1 v) = g (piOneEquiv m v) := by
  have hnat :
      homogeneousSubmoduleOneEquiv R (Fin n → R)
          (homogeneousMap R 1 g ((homogeneousPiEquiv R m 1).symm v)) =
        g (homogeneousSubmoduleOneEquiv R (Fin m → R) ((homogeneousPiEquiv R m 1).symm v)) := by
    obtain ⟨u, hu⟩ := (homogeneousSubmoduleOneEquiv R (Fin m → R)).symm.surjective
      ((homogeneousPiEquiv R m 1).symm v)
    rw [← hu, LinearEquiv.apply_symm_apply]
    have hmap :
        homogeneousMap R 1 g ((homogeneousSubmoduleOneEquiv R (Fin m → R)).symm u) =
          (homogeneousSubmoduleOneEquiv R (Fin n → R)).symm (g u) := by
      apply Subtype.ext
      simp
    rw [hmap, LinearEquiv.apply_symm_apply]
  simp only [piOneEquiv, LinearEquiv.trans_apply, LinearMap.symmetricPowerCoords,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact hnat

end LowDegreeLinear

end SymmetricPower

/-! ### 4. Continuous and analytic coordinate operators -/

namespace ContinuousLinearMap

open SymmetricPower

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {l m n : ℕ}

/-- The `j`th symmetric power of a continuous linear operator between coordinate spaces, read in
the symmetric-power coordinates. -/
noncomputable def symmetricPowerCoords (j : ℕ) (g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
    (Fin (m.multichoose j) → 𝕜) →L[𝕜] (Fin (n.multichoose j) → 𝕜) :=
  ⟨(g : (Fin m → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).symmetricPowerCoords j, LinearMap.continuous_on_pi _⟩

@[simp]
theorem coe_symmetricPowerCoords (j : ℕ) (g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
    (g.symmetricPowerCoords j : (Fin (m.multichoose j) → 𝕜) →ₗ[𝕜] (Fin (n.multichoose j) → 𝕜)) =
      (g : (Fin m → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).symmetricPowerCoords j :=
  (rfl)

@[simp]
theorem symmetricPowerCoords_apply (j : ℕ) (g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜))
    (v : Fin (m.multichoose j) → 𝕜) :
    g.symmetricPowerCoords j v = (g : (Fin m → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).symmetricPowerCoords j v :=
  (rfl)

@[simp]
theorem symmetricPowerCoords_id (j m : ℕ) :
    (ContinuousLinearMap.id 𝕜 (Fin m → 𝕜)).symmetricPowerCoords j =
      ContinuousLinearMap.id 𝕜 (Fin (m.multichoose j) → 𝕜) :=
  coe_injective (LinearMap.symmetricPowerCoords_id j m)

@[simp]
theorem symmetricPowerCoords_comp (j : ℕ) (g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜))
    (f : (Fin l → 𝕜) →L[𝕜] (Fin m → 𝕜)) :
    (g.comp f).symmetricPowerCoords j =
      (g.symmetricPowerCoords j).comp (f.symmetricPowerCoords j) :=
  coe_injective (LinearMap.symmetricPowerCoords_comp j (g : (Fin m → 𝕜) →ₗ[𝕜] (Fin n → 𝕜))
    (f : (Fin l → 𝕜) →ₗ[𝕜] (Fin m → 𝕜)))

private theorem symmetricPowerCoords_eq_sum (j : ℕ) (g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
    g.symmetricPowerCoords j =
      ∑ t : Fin (m.multichoose j),
        smulRightL 𝕜 _ _ (proj t : (Fin (m.multichoose j) → 𝕜) →L[𝕜] 𝕜)
          fun s ↦
            ∑ p ∈ Finset.univ.filter
                (fun p : Fin j → Fin n ↦ Sym.ofFn p = (finMultichooseEquiv n j).symm s),
              ∏ i : Fin j,
                g (Pi.single (repOfSym ((finMultichooseEquiv m j).symm t) i) 1) (p i) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext s
  rw [symmetricPowerCoords_apply, LinearMap.symmetricPowerCoords_apply, sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [smulRightL_apply_apply, smulRight_apply, proj_apply]

/-- The symmetric-power coordinate operator depends continuously on the underlying operator. -/
theorem continuous_symmetricPowerCoords (j m n : ℕ) :
    Continuous (symmetricPowerCoords j : ((Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) → _) := by
  simp_rw [funext (symmetricPowerCoords_eq_sum j)]
  refine continuous_finsetSum _ fun t _ ↦ (smulRightL 𝕜 _ _
    (proj t : (Fin (m.multichoose j) → 𝕜) →L[𝕜] 𝕜)).continuous.comp' (continuous_pi fun s ↦ ?_)
  refine continuous_finsetSum _ fun p _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
  exact (continuous_apply _).comp
    (continuous_eval_const (F := (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) (Pi.single _ 1))

/-- The symmetric-power coordinate operator depends on the underlying operator by a `C^k` map for
every `k`, including analytic regularity, since its matrix entries are polynomials in the matrix
entries of the operator. -/
theorem contDiff_symmetricPowerCoords (j m n : ℕ) {k : WithTop ℕ∞} :
    ContDiff 𝕜 k (symmetricPowerCoords j : ((Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) → _) := by
  simp_rw [funext (symmetricPowerCoords_eq_sum j)]
  refine ContDiff.sum fun t _ ↦ ?_
  apply ContDiff.continuousLinearMap_comp
  refine contDiff_pi.2 fun s ↦ ContDiff.sum fun p _ ↦ contDiff_prod fun i _ ↦ ?_
  exact (contDiff_apply 𝕜 (F' := fun _ : Fin n ↦ 𝕜) _).comp
    (contDiff_id.clm_apply contDiff_const)

end ContinuousLinearMap

namespace SymmetricPower

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {m n : ℕ}

/-- `SymmetricPower.piZeroEquiv` as a continuous linear equivalence. -/
noncomputable def piZeroContinuousEquiv (m : ℕ) :
    (Fin (m.multichoose 0) → 𝕜) ≃L[𝕜] (Fin 1 → 𝕜) :=
  { toLinearEquiv := piZeroEquiv m
    continuous_toFun := (piZeroEquiv m).toLinearMap.continuous_on_pi
    continuous_invFun := (piZeroEquiv m).symm.toLinearMap.continuous_on_pi }

@[simp]
theorem coe_piZeroContinuousEquiv (m : ℕ) :
    (piZeroContinuousEquiv 𝕜 m : (Fin (m.multichoose 0) → 𝕜) ≃ₗ[𝕜] (Fin 1 → 𝕜)) =
      piZeroEquiv m :=
  (rfl)

variable {𝕜} in
/-- In degree zero, every symmetric-power coordinate operator is the identity on the coordinate
line. -/
theorem piZeroContinuousEquiv_comp_symmetricPowerCoords (g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
    (piZeroContinuousEquiv 𝕜 n : (Fin (n.multichoose 0) → 𝕜) →L[𝕜] (Fin 1 → 𝕜)).comp
        (g.symmetricPowerCoords 0) =
      piZeroContinuousEquiv 𝕜 m := by
  ext v : 1
  exact piZeroEquiv_symmetricPowerCoords (g : (Fin m → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) v

/-- `SymmetricPower.piOneEquiv` as a continuous linear equivalence. -/
noncomputable def piOneContinuousEquiv (m : ℕ) :
    (Fin (m.multichoose 1) → 𝕜) ≃L[𝕜] (Fin m → 𝕜) :=
  { toLinearEquiv := piOneEquiv m
    continuous_toFun := (piOneEquiv m).toLinearMap.continuous_on_pi
    continuous_invFun := (piOneEquiv m).symm.toLinearMap.continuous_on_pi }

@[simp]
theorem coe_piOneContinuousEquiv (m : ℕ) :
    (piOneContinuousEquiv 𝕜 m : (Fin (m.multichoose 1) → 𝕜) ≃ₗ[𝕜] (Fin m → 𝕜)) = piOneEquiv m :=
  (rfl)

variable {𝕜} in
/-- In degree one, the symmetric-power coordinate operator of `g` is `g`, read in
`SymmetricPower.piOneContinuousEquiv`. -/
theorem piOneContinuousEquiv_comp_symmetricPowerCoords (g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
    (piOneContinuousEquiv 𝕜 n : (Fin (n.multichoose 1) → 𝕜) →L[𝕜] (Fin n → 𝕜)).comp
        (g.symmetricPowerCoords 1) =
      g.comp (piOneContinuousEquiv 𝕜 m : (Fin (m.multichoose 1) → 𝕜) →L[𝕜] (Fin m → 𝕜)) := by
  ext v : 1
  exact piOneEquiv_symmetricPowerCoords (g : (Fin m → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) v

end SymmetricPower

/-! ### 5. Coordinate functor, finite-rank bundle cores, and regularity -/

namespace TauCeti

namespace CoordinateFunctor

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

/-- The `j`th symmetric power of coordinate spaces: `Fin n → 𝕜` is sent to the coordinate space
`Fin (n.multichoose j) → 𝕜` of its `j`th symmetric power, and operators to their symmetric-power
coordinate operators. -/
noncomputable def symmetricPower (j : ℕ) : CoordinateFunctor 𝕜 𝕜 where
  rank n := Nat.multichoose n j
  map g := g.symmetricPowerCoords j
  continuous_map m n := ContinuousLinearMap.continuous_symmetricPowerCoords j m n
  map_id n := ContinuousLinearMap.symmetricPowerCoords_id j n
  map_comp g f := ContinuousLinearMap.symmetricPowerCoords_comp j g f

@[simp]
theorem rank_symmetricPower (j n : ℕ) :
    (symmetricPower 𝕜 j).rank n = Nat.multichoose n j :=
  (rfl)

@[simp]
theorem map_symmetricPower (j : ℕ) {m n : ℕ} (g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
    (symmetricPower 𝕜 j).map g = g.symmetricPowerCoords j :=
  (rfl)

end CoordinateFunctor

namespace FiniteRankBundleCore

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable (B : Type u) [TopologicalSpace B]

variable (𝕜) in
/-- The `j`th symmetric power of finite-rank bundle cores: a bundle of rank `r` is sent to the
bundle of rank `r.multichoose j` whose fibres are the `j`th symmetric powers of the original
fibres. -/
noncomputable def symmetricPower (j : ℕ) :
    FiniteRankBundleCore 𝕜 B ⥤ FiniteRankBundleCore 𝕜 B :=
  (CoordinateFunctor.symmetricPower 𝕜 j).functor B

variable {B}

/-- Unfolding of the object map of `FiniteRankBundleCore.symmetricPower`. -/
theorem symmetricPower_obj (j : ℕ) (A : FiniteRankBundleCore 𝕜 B) :
    (symmetricPower 𝕜 B j).obj A = (CoordinateFunctor.symmetricPower 𝕜 j).mapCore A :=
  (rfl)

@[simp]
theorem rank_symmetricPower_obj (j : ℕ) (A : FiniteRankBundleCore 𝕜 B) :
    ((symmetricPower 𝕜 B j).obj A).rank = A.rank.multichoose j :=
  (rfl)

@[simp]
theorem localTriv_baseSet_symmetricPower_obj (j : ℕ) (A : FiniteRankBundleCore 𝕜 B) (i : B) :
    (((symmetricPower 𝕜 B j).obj A).core.localTriv i).baseSet = A.core.baseSet i :=
  (rfl)

/-- The transitions of a symmetric power are the symmetric-power coordinate maps of the
transitions. -/
@[simp]
theorem coordChange_symmetricPower_obj (j : ℕ) (A : FiniteRankBundleCore 𝕜 B) (i i' x : B) :
    ((symmetricPower 𝕜 B j).obj A).core.coordChange i i' x =
      (A.core.coordChange i i' x).symmetricPowerCoords j :=
  (rfl)

/-- On every fibre, the symmetric power of a bundle map is the symmetric-power coordinate map of
its fibre map. -/
@[simp]
theorem fiberMap_symmetricPower_map (j : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D)
    (x : B) :
    ((symmetricPower 𝕜 B j).map f).fiberMap x = (f.fiberMap x).symmetricPowerCoords j :=
  CoordinateFunctor.fiberMap_mapHom _ f x

/-- Symmetric powers commute strictly with pullback along continuous maps of base spaces. -/
@[simp]
theorem pullback_symmetricPower_obj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (j : ℕ) (A : FiniteRankBundleCore 𝕜 Y) (f : C(X, Y)) :
    ((symmetricPower 𝕜 Y j).obj A).pullback f = (symmetricPower 𝕜 X j).obj (A.pullback f) :=
  (rfl)

/-! ### Smooth and holomorphic regularity -/

section Manifold

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  [ChartedSpace HB B] {I : ModelWithCorners 𝕜 EB HB} {n : ℕ∞ω}

/-- The symmetric powers of a `C^n` core are `C^n`. For complex scalars at regularity `∞` (or `ω`),
this is the holomorphic structure on the symmetric powers of a holomorphic core. -/
instance isContMDiff_symmetricPower_obj (j : ℕ) (A : FiniteRankBundleCore 𝕜 B)
    [A.core.IsContMDiff I n] : ((symmetricPower 𝕜 B j).obj A).core.IsContMDiff I n :=
  (CoordinateFunctor.symmetricPower 𝕜 j).isContMDiff_mapCore A
    (ContinuousLinearMap.contDiff_symmetricPowerCoords j _ _)

/-- The symmetric powers of a bundle map between `C^n` cores with `C^n` map of total spaces have
`C^n` maps of total spaces. -/
theorem contMDiff_totalSpaceMap_symmetricPower_map [CompleteSpace 𝕜] (j : ℕ)
    {A D : FiniteRankBundleCore 𝕜 B}
    [VectorBundleCore.IsContMDiff A.core I n] [VectorBundleCore.IsContMDiff D.core I n]
    (f : A ⟶ D)
    (hf : ContMDiff (I.prod 𝓘(𝕜, Fin A.rank → 𝕜)) (I.prod 𝓘(𝕜, Fin D.rank → 𝕜)) n
      f.totalSpaceMap) :
    ContMDiff (I.prod 𝓘(𝕜, Fin ((symmetricPower 𝕜 B j).obj A).rank → 𝕜))
      (I.prod 𝓘(𝕜, Fin ((symmetricPower 𝕜 B j).obj D).rank → 𝕜)) n
      ((symmetricPower 𝕜 B j).map f).totalSpaceMap := by
  have : ((CoordinateFunctor.symmetricPower 𝕜 j).mapCore A).core.IsContMDiff I n :=
    isContMDiff_symmetricPower_obj j A
  have : ((CoordinateFunctor.symmetricPower 𝕜 j).mapCore D).core.IsContMDiff I n :=
    isContMDiff_symmetricPower_obj j D
  exact (CoordinateFunctor.symmetricPower 𝕜 j).contMDiff_totalSpaceMap_mapHom
    (ContinuousLinearMap.contDiff_symmetricPowerCoords j _ _) f hf

end Manifold

/-! ### Degree zero and degree one -/

/-- The degree-zero symmetric power of a bundle is the trivial line bundle. -/
noncomputable def symmetricPowerZeroIso (A : FiniteRankBundleCore 𝕜 B) :
    (symmetricPower 𝕜 B 0).obj A ≅ trivial 𝕜 B 1 where
  hom := constHom (A := (symmetricPower 𝕜 B 0).obj A) (D := trivial 𝕜 B 1)
    (fun _ ↦ Set.subset_univ _)
    (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank :
      (Fin (A.rank.multichoose 0) → 𝕜) →L[𝕜] (Fin 1 → 𝕜))
    fun _ _ _ _ _ ↦ (SymmetricPower.piZeroContinuousEquiv_comp_symmetricPowerCoords _).trans
      (ContinuousLinearMap.id_comp _).symm
  inv :=
    { operator := fun _ _ ↦ ContinuousMap.const _
        ((SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).symm :
          (Fin 1 → 𝕜) →L[𝕜] (Fin (A.rank.multichoose 0) → 𝕜))
      compatible := fun _ _ j j' x _ _ _ _ v ↦ by
        apply (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).injective
        have h := congrArg
          (fun T ↦ T ((SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).symm v))
          (SymmetricPower.piZeroContinuousEquiv_comp_symmetricPowerCoords
            (A.core.coordChange j j' x))
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
        exact h }
  hom_inv_id := hom_ext fun x ↦ by
    have hhom :
        (constHom (A := (symmetricPower 𝕜 B 0).obj A) (D := trivial 𝕜 B 1)
          (fun _ ↦ Set.subset_univ _)
          (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank :
            (Fin (A.rank.multichoose 0) → 𝕜) →L[𝕜] (Fin 1 → 𝕜))
          fun _ _ _ _ _ ↦ (SymmetricPower.piZeroContinuousEquiv_comp_symmetricPowerCoords _).trans
            (ContinuousLinearMap.id_comp _).symm).fiberMap x =
          (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank :
            (Fin (A.rank.multichoose 0) → 𝕜) →L[𝕜] (Fin 1 → 𝕜)) :=
      fiberMap_constHom _ _ _ x
    have hinv :
        ({ operator := fun _ _ ↦ ContinuousMap.const _
            ((SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).symm :
              (Fin 1 → 𝕜) →L[𝕜] (Fin (A.rank.multichoose 0) → 𝕜))
           compatible := fun _ _ j j' x _ _ _ _ v ↦ by
             apply (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).injective
             have h := congrArg
               (fun T ↦ T ((SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).symm v))
               (SymmetricPower.piZeroContinuousEquiv_comp_symmetricPowerCoords
                 (A.core.coordChange j j' x))
             simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
             exact h } : trivial 𝕜 B 1 ⟶ (symmetricPower 𝕜 B 0).obj A).fiberMap x =
          ((SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).symm :
            (Fin 1 → 𝕜) →L[𝕜] (Fin (A.rank.multichoose 0) → 𝕜)) := by
      rw [VectorBundleCore.CoordinateHom.fiberMap_def]
      rfl
    rw [fiberMap_comp, hhom, hinv, fiberMap_id]
    exact (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).coe_symm_comp_coe
  inv_hom_id := hom_ext fun x ↦ by
    have hhom :
        (constHom (A := (symmetricPower 𝕜 B 0).obj A) (D := trivial 𝕜 B 1)
          (fun _ ↦ Set.subset_univ _)
          (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank :
            (Fin (A.rank.multichoose 0) → 𝕜) →L[𝕜] (Fin 1 → 𝕜))
          fun _ _ _ _ _ ↦ (SymmetricPower.piZeroContinuousEquiv_comp_symmetricPowerCoords _).trans
            (ContinuousLinearMap.id_comp _).symm).fiberMap x =
          (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank :
            (Fin (A.rank.multichoose 0) → 𝕜) →L[𝕜] (Fin 1 → 𝕜)) :=
      fiberMap_constHom _ _ _ x
    have hinv :
        ({ operator := fun _ _ ↦ ContinuousMap.const _
            ((SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).symm :
              (Fin 1 → 𝕜) →L[𝕜] (Fin (A.rank.multichoose 0) → 𝕜))
           compatible := fun _ _ j j' x _ _ _ _ v ↦ by
             apply (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).injective
             have h := congrArg
               (fun T ↦ T ((SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).symm v))
               (SymmetricPower.piZeroContinuousEquiv_comp_symmetricPowerCoords
                 (A.core.coordChange j j' x))
             simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
             exact h } : trivial 𝕜 B 1 ⟶ (symmetricPower 𝕜 B 0).obj A).fiberMap x =
          ((SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).symm :
            (Fin 1 → 𝕜) →L[𝕜] (Fin (A.rank.multichoose 0) → 𝕜)) := by
      rw [VectorBundleCore.CoordinateHom.fiberMap_def]
      rfl
    rw [fiberMap_comp, hhom, hinv, fiberMap_id]
    exact (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).coe_comp_coe_symm

@[simp]
theorem fiberMap_symmetricPowerZeroIso_hom (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (symmetricPowerZeroIso A).hom.fiberMap x =
      (SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank :
        (Fin (A.rank.multichoose 0) → 𝕜) →L[𝕜] (Fin 1 → 𝕜)) :=
  fiberMap_constHom _ _ _ x

@[simp]
theorem fiberMap_symmetricPowerZeroIso_inv (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (symmetricPowerZeroIso A).inv.fiberMap x =
      ((SymmetricPower.piZeroContinuousEquiv 𝕜 A.rank).symm :
        (Fin 1 → 𝕜) →L[𝕜] (Fin (A.rank.multichoose 0) → 𝕜)) := by
  rw [VectorBundleCore.CoordinateHom.fiberMap_def]
  rfl

/-- Every bundle map acts as the identity on degree-zero symmetric powers. -/
@[reassoc (attr := simp)]
theorem symmetricPowerZeroIso_hom_naturality {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D) :
    (symmetricPower 𝕜 B 0).map f ≫ (symmetricPowerZeroIso D).hom =
      (symmetricPowerZeroIso A).hom :=
  hom_ext fun x ↦ by
    rw [fiberMap_comp, fiberMap_symmetricPower_map, fiberMap_symmetricPowerZeroIso_hom,
      fiberMap_symmetricPowerZeroIso_hom]
    exact SymmetricPower.piZeroContinuousEquiv_comp_symmetricPowerCoords _

/-- The degree-one symmetric power of a bundle is the bundle itself. -/
noncomputable def symmetricPowerOneIso (A : FiniteRankBundleCore 𝕜 B) :
    (symmetricPower 𝕜 B 1).obj A ≅ A :=
  constIso (fun _ ↦ rfl) (SymmetricPower.piOneContinuousEquiv 𝕜 A.rank)
    fun _ _ _ _ _ ↦ SymmetricPower.piOneContinuousEquiv_comp_symmetricPowerCoords _

@[simp]
theorem fiberMap_symmetricPowerOneIso_hom (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (symmetricPowerOneIso A).hom.fiberMap x =
      (SymmetricPower.piOneContinuousEquiv 𝕜 A.rank :
        (Fin (A.rank.multichoose 1) → 𝕜) →L[𝕜] (Fin A.rank → 𝕜)) :=
  fiberMap_constIso_hom _ _ _ x

@[simp]
theorem fiberMap_symmetricPowerOneIso_inv (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (symmetricPowerOneIso A).inv.fiberMap x =
      ((SymmetricPower.piOneContinuousEquiv 𝕜 A.rank).symm :
        (Fin A.rank → 𝕜) →L[𝕜] (Fin (A.rank.multichoose 1) → 𝕜)) :=
  fiberMap_constIso_inv _ _ _ x

/-- The identification of degree-one symmetric powers is natural in bundle maps. -/
@[reassoc]
theorem symmetricPowerOneIso_hom_naturality {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D) :
    (symmetricPower 𝕜 B 1).map f ≫ (symmetricPowerOneIso D).hom =
      (symmetricPowerOneIso A).hom ≫ f :=
  hom_ext fun x ↦ by
    rw [fiberMap_comp, fiberMap_comp, fiberMap_symmetricPower_map,
      fiberMap_symmetricPowerOneIso_hom, fiberMap_symmetricPowerOneIso_hom]
    exact SymmetricPower.piOneContinuousEquiv_comp_symmetricPowerCoords _

variable (𝕜 B) in
/-- The degree-one symmetric power functor is naturally isomorphic to the identity functor. -/
noncomputable def symmetricPowerOneNatIso :
    symmetricPower 𝕜 B 1 ≅ 𝟭 (FiniteRankBundleCore 𝕜 B) :=
  NatIso.ofComponents symmetricPowerOneIso symmetricPowerOneIso_hom_naturality

@[simp]
theorem symmetricPowerOneNatIso_app (A : FiniteRankBundleCore 𝕜 B) :
    (symmetricPowerOneNatIso 𝕜 B).app A = symmetricPowerOneIso A :=
  (rfl)

end FiniteRankBundleCore

end TauCeti

/-! ### 6. Sharpness and rank witnesses -/

namespace SymmetricPower

/-- Iterating `Sym^2` on a rank-`2` module yields rank `6`, whereas `Sym^4` yields rank `5`. -/
theorem multichoose_two_two_ne :
    Nat.multichoose (Nat.multichoose 2 2) 2 ≠ Nat.multichoose 2 4 := by
  simp_rw [Nat.multichoose_eq]
  decide

end SymmetricPower

namespace TauCeti.FiniteRankBundleCore

/-- The second symmetric power of the trivial rank-`2` complex bundle has rank `3`. -/
theorem rank_symmetricPower_two_trivial_two :
    ((symmetricPower ℂ ℂ 2).obj (FiniteRankBundleCore.trivial ℂ ℂ 2)).rank = 3 := by
  simp only [rank_symmetricPower_obj, rank_trivial, Nat.multichoose_eq]
  decide

/-- Applying `Sym^2` twice to the trivial rank-`2` complex bundle yields rank `6`. -/
theorem rank_symmetricPower_two_two_trivial_two :
    ((symmetricPower ℂ ℂ 2).obj
        ((symmetricPower ℂ ℂ 2).obj (FiniteRankBundleCore.trivial ℂ ℂ 2))).rank = 6 := by
  simp only [rank_symmetricPower_obj, rank_trivial, Nat.multichoose_eq]
  decide

/-- The fourth symmetric power of the trivial rank-`2` complex bundle has rank `5`. -/
theorem rank_symmetricPower_four_trivial_two :
    ((symmetricPower ℂ ℂ 4).obj (FiniteRankBundleCore.trivial ℂ ℂ 2)).rank = 5 := by
  simp only [rank_symmetricPower_obj, rank_trivial, Nat.multichoose_eq]
  decide

/-- Iterating `Sym^2` on the trivial rank-`2` complex bundle gives rank `6`, whereas `Sym^4` gives
rank `5`, so `Sym^2 ∘ Sym^2` is strictly larger than `Sym^4` on rank-`2` bundles. -/
theorem rank_symmetricPower_two_two_ne_four :
    ((symmetricPower ℂ ℂ 2).obj
        ((symmetricPower ℂ ℂ 2).obj (FiniteRankBundleCore.trivial ℂ ℂ 2))).rank ≠
      ((symmetricPower ℂ ℂ 4).obj (FiniteRankBundleCore.trivial ℂ ℂ 2)).rank := by
  rw [rank_symmetricPower_two_two_trivial_two, rank_symmetricPower_four_trivial_two]
  decide

end TauCeti.FiniteRankBundleCore
