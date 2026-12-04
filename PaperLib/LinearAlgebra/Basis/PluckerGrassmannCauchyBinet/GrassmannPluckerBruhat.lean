module

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import PaperLib.LinearAlgebra.Grassmannian.Decomposable
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import TauCeti.Topology.Grassmannian.Plucker

import PaperLib.LinearAlgebra.Matrix.RowEchelon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Plücker Coordinates, Cauchy–Binet Expansion, Quadratic Relations, and Schubert RREF Cells

This module develops four interconnected pillars of finite-dimensional multilinear and projective
linear algebra over commutative rings and fields under standard Lean axioms:

1. **Plücker coordinate functionals, exterior equivalence, and Plücker injectivity**:
   for every index tuple $I : \mathrm{Fin}\,k \to \mathrm{Fin}\,n$, the $R$-linear functional
   `LinearAlgebra.RadonPluckerIngleton.pluckerEval I` on $\bigwedge^k_R R^n$ evaluates pure
   $k$-vectors $v_0 \wedge \dots \wedge v_{k-1}$ to the $k \times k$ minor
   $\det(v_r(I_c))_{r,c}$. Restricting to strictly increasing $k$-subsets yields the canonical
   linear isomorphism `exteriorPowerEquivPowersetCard : ⋀[R]^k (Fin n → R) ≃ₗ[R] (powersetCard → R)`
   identifying pure wedges with `TauCeti.plucker`, lifting the canonical Plücker embedding
   `TauCeti.finiteGrassmannian.pluckerMap ∘ Grassmannian.equivFiniteGrassmannian` into
   $\mathbb{P}(\bigwedge^k_K K^n)$ with injectivity (`exteriorPluckerMap_injective`), recovering
   matrix row spans via `rowSpan_eq_annihilatorSubspace_ιMulti`, and characterizing row-span
   equality by projective Plücker proportionality (`rowSpan_eq_iff_exists_nonzero_smul_plucker`).
2. **Cauchy–Binet exterior minor expansion and Gram-determinant Pythagorean volume**:
   for $A \in M_{k \times n}(R)$ and $B \in M_{n \times k}(R)$,
   `LinearAlgebra.RadonPluckerIngleton.cauchyBinet_exteriorMinors_expansion` expands
   $\det(AB)$ over all $k$-element subsets of $\mathrm{Fin}\,n$, both as maximal minors and via
   `pluckerEval`. Specializing to $B = A^{\mathsf{T}}$ yields the Pythagorean volume identity
   $\det(AA^{\mathsf{T}}) = \sum_s (\det A_{\cdot, s})^2$ (`gramDet_eq_sum_sq_pluckerMinors`) and
   strict positivity / row-independence characterization via nonzero maximal minors
   (`gramDet_pos_iff_exists_nonzero_maximalMinor`,
   `linearIndependent_rows_iff_exists_nonzero_maximalMinor`).
3. **Quadratic Grassmann–Plücker exchange relations and decomposability converse**:
   `LinearAlgebra.RadonPluckerIngleton.SatisfiesPluckerQuadraticRels` formalizes the Sylvester–
   Grassmann–Plücker quadratic exchange identities on $\bigwedge^{m+1}_R R^n$. Every matrix
   (hence every decomposable $(m+1)$-vector) satisfies these relations over an arbitrary
   commutative ring (`LinearAlgebra.RadonPluckerIngleton.sylvesterGrassmannPlucker_quadraticRel`).
   Conversely, over any field $K$ (including characteristic $2$), every nonzero $(m+1)$-vector
   satisfying all quadratic Plücker relations is decomposable
   (`LinearAlgebra.RadonPluckerIngleton.isDecomposable_iff_satisfiesPluckerQuadraticRels`).
   We specialize to the four-dimensional Plücker quadric
   $p_{01} p_{23} - p_{02} p_{13} + p_{03} p_{12} = 0$ with positive and negative witnesses.
4. **Reduced-row-echelon Schubert cell decomposition and Gaussian $q$-binomial cardinality**:
   `LinearAlgebra.RadonPluckerIngleton.rrefGrassmannianEquiv` identifies
   $\mathrm{Gr}_K(k, K^n)$ with full-rank reduced row-echelon matrices. Using the canonical
   reversed-flag pivot cells `flagPivots` and `Module.Basis.grassmannianSchubertCell`, we prove
   the RREF leading-pivot characterization (`mem_flagPivots_revStdBasis_iff_rref_isLeadingEntry`,
   `mem_grassmannianSchubertCell_revStdBasis_iff_rref`), affine cell decomposition and Bruhat sum
   formula matching `qBinom` (`schubertRREF_cellDecomposition_cardFq`), and the explicit 6-cell
   witness for $\mathrm{Gr}_{\mathbb{F}_2}(2, \mathbb{F}_2^4)$ with cell sizes
   $1 + 2 + 4 + 4 + 8 + 16 = 35$ (`schubertRREF_bruhatCellSizes_zmod2_two_four`).
-/

public section

open scoped Matrix

namespace LinearAlgebra.RadonPluckerIngleton

/-! ### Section 1: Plücker Coordinate Functionals and Grassmannian Injectivity -/

section PluckerEval

variable {R : Type*} [CommRing R] {k n : ℕ}

/-- Column-selection linear map `(Fin n → R) →ₗ[R] (Fin k → R)` induced by `I : Fin k → Fin n`. -/
private def colSelectLinearMap (I : Fin k → Fin n) : (Fin n → R) →ₗ[R] (Fin k → R) where
  toFun v c := v (I c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The alternating `k`-multilinear minor functional associated with column indices `I`. -/
private def minorAlternatingMap (I : Fin k → Fin n) :
    AlternatingMap R (Fin n → R) R (Fin k) :=
  (Matrix.detRowAlternating (R := R) (n := Fin k)).compLinearMap (colSelectLinearMap I)

private theorem minorAlternatingMap_apply (I : Fin k → Fin n) (v : Fin k → Fin n → R) :
    minorAlternatingMap I v = (Matrix.of fun r c ↦ v r (I c)).det := by
  rfl

/-- The Plücker coordinate linear functional on `⋀[R]^k (Fin n → R)` attached to a column index
tuple `I : Fin k → Fin n`, sending a pure wedge `v₀ ∧ ⋯ ∧ v_{k-1}` to the `k × k` minor
`det (v r (I c))`. -/
noncomputable def pluckerEval (I : Fin k → Fin n) : ⋀[R]^k (Fin n → R) →ₗ[R] R :=
  exteriorPower.alternatingMapLinearEquiv (minorAlternatingMap I)

/-- Unfolding identity for `pluckerEval` as the exterior lift of the column-`I` minor
alternating map. -/
theorem pluckerEval_def (I : Fin k → Fin n) :
    pluckerEval (R := R) I =
      exteriorPower.alternatingMapLinearEquiv
        ((Matrix.detRowAlternating (R := R) (n := Fin k)).compLinearMap
          { toFun := fun v c ↦ v (I c)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }) := by
  rfl

/-- Evaluating `pluckerEval I` on a pure wedge `ιMulti R k v` returns the `k × k` column-`I`
determinant. -/
@[simp]
theorem pluckerEval_ιMulti (I : Fin k → Fin n) (v : Fin k → Fin n → R) :
    pluckerEval I (exteriorPower.ιMulti R k v) = (Matrix.of fun r c ↦ v r (I c)).det := by
  rw [pluckerEval, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, minorAlternatingMap_apply]

/-- Evaluating `pluckerEval` along the canonical strictly increasing enumeration of a `k`-subset
`s` agrees with `TauCeti.plucker` on pure wedges. -/
theorem pluckerEval_ofFinEmbEquiv_symm_ιMulti (s : Set.powersetCard (Fin n) k)
    (v : Fin k → Fin n → R) :
    pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s) (exteriorPower.ιMulti R k v) =
      TauCeti.plucker v s := by
  rw [pluckerEval_ιMulti, TauCeti.plucker_apply]

/-- On strictly increasing `k`-subsets, `pluckerEval` equals the coordinate in the standard
exterior-power basis `(Pi.basisFun R (Fin n)).exteriorPower k`. -/
theorem pluckerEval_ofFinEmbEquiv_symm_eq_basis_repr (s : Set.powersetCard (Fin n) k)
    (ω : ⋀[R]^k (Fin n → R)) :
    pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s) ω =
      ((Pi.basisFun R (Fin n)).exteriorPower k).repr ω s := by
  let f : ⋀[R]^k (Fin n → R) →ₗ[R] R :=
    pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s)
  let g : ⋀[R]^k (Fin n → R) →ₗ[R] R :=
    ((Pi.basisFun R (Fin n)).exteriorPower k).coord s
  have hfg : f = g := by
    apply exteriorPower.linearMap_ext
    ext v
    change pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s) (exteriorPower.ιMulti R k v) =
      ((Pi.basisFun R (Fin n)).exteriorPower k).repr (exteriorPower.ιMulti R k v) s
    rw [pluckerEval_ofFinEmbEquiv_symm_ιMulti, TauCeti.plucker_eq_repr_ιMulti]
  exact DFunLike.congr_fun hfg ω

/-- If the column tuple `I` is not injective, then `pluckerEval I` vanishes identically. -/
theorem pluckerEval_eq_zero_of_not_injective {I : Fin k → Fin n} (hI : ¬ Function.Injective I)
    (ω : ⋀[R]^k (Fin n → R)) :
    pluckerEval I ω = 0 := by
  have hzero : pluckerEval (R := R) I = 0 := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, pluckerEval_ιMulti, LinearMap.zero_apply]
    have hdup : ∃ c₁ c₂ : Fin k, c₁ ≠ c₂ ∧ I c₁ = I c₂ := by
      by_contra h
      push Not at h
      exact hI fun c₁ c₂ heq ↦ by_contra fun hne ↦ h c₁ c₂ hne heq
    rcases hdup with ⟨c₁, c₂, hne, heq⟩
    exact Matrix.det_zero_of_column_eq hne (fun r ↦ by simp [heq])
  exact DFunLike.congr_fun hzero ω

/-- Permuting the column tuple `I` by `σ : Equiv.Perm (Fin k)` multiplies `pluckerEval I ω` by
the sign of `σ`. -/
theorem pluckerEval_comp_perm (I : Fin k → Fin n) (σ : Equiv.Perm (Fin k))
    (ω : ⋀[R]^k (Fin n → R)) :
    pluckerEval (I ∘ σ) ω = (σ.sign : R) * pluckerEval I ω := by
  let f : ⋀[R]^k (Fin n → R) →ₗ[R] R := pluckerEval (I ∘ σ)
  let g : ⋀[R]^k (Fin n → R) →ₗ[R] R := (σ.sign : R) • pluckerEval I
  have hfg : f = g := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [f, g, LinearMap.compAlternatingMap_apply, LinearMap.smul_apply,
      pluckerEval_ιMulti, smul_eq_mul]
    have hsub : (Matrix.of fun r c ↦ v r ((I ∘ σ) c)) =
        (Matrix.of fun r c ↦ v r (I c)).submatrix id σ := rfl
    rw [hsub, Matrix.det_permute']
  exact DFunLike.congr_fun hfg ω

/-- Extensionality on `⋀[R]^k (Fin n → R)` via `pluckerEval` on strictly increasing `k`-subsets. -/
theorem pluckerEval_ext_powersetCard {ω₁ ω₂ : ⋀[R]^k (Fin n → R)} :
    ω₁ = ω₂ ↔
      ∀ s : Set.powersetCard (Fin n) k,
        pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s) ω₁ =
          pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s) ω₂ := by
  constructor
  · intro h s
    rw [h]
  · intro h
    apply ((Pi.basisFun R (Fin n)).exteriorPower k).repr.injective
    ext s
    rw [← pluckerEval_ofFinEmbEquiv_symm_eq_basis_repr,
      ← pluckerEval_ofFinEmbEquiv_symm_eq_basis_repr]
    exact h s

/-- Extensionality on `⋀[R]^k (Fin n → R)` via `pluckerEval` on all index tuples `I`. -/
theorem pluckerEval_ext {ω₁ ω₂ : ⋀[R]^k (Fin n → R)} :
    ω₁ = ω₂ ↔ ∀ I : Fin k → Fin n, pluckerEval I ω₁ = pluckerEval I ω₂ := by
  constructor
  · intro h I
    rw [h]
  · intro h
    exact pluckerEval_ext_powersetCard.mpr fun s ↦ h _

/-- Left multiplication of a `k × n` matrix `A` by a `k × k` matrix `M` scales all Plücker
coordinates by `M.det`. -/
theorem pluckerEval_ιMulti_mul (M : Matrix (Fin k) (Fin k) R) (A : Matrix (Fin k) (Fin n) R)
    (I : Fin k → Fin n) :
    pluckerEval I (exteriorPower.ιMulti R k (M * A).row) =
      M.det * pluckerEval I (exteriorPower.ιMulti R k A.row) := by
  rw [pluckerEval_ιMulti, pluckerEval_ιMulti, ← Matrix.det_mul]
  congr 1

end PluckerEval

section ExteriorEquiv

/-- Canonical `R`-linear isomorphism between `⋀[R]^k (Fin n → R)` and the space
`Set.powersetCard (Fin n) k → R` of Plücker coordinates indexed by `k`-element subsets. -/
noncomputable def exteriorPowerEquivPowersetCard (R : Type*) [CommRing R] (k n : ℕ) :
    ⋀[R]^k (Fin n → R) ≃ₗ[R] (Set.powersetCard (Fin n) k → R) :=
  ((Pi.basisFun R (Fin n)).exteriorPower k).equivFun

/-- Definitional unfolding of `exteriorPowerEquivPowersetCard`. -/
theorem exteriorPowerEquivPowersetCard_def (R : Type*) [CommRing R] (k n : ℕ) :
    exteriorPowerEquivPowersetCard R k n =
      ((Pi.basisFun R (Fin n)).exteriorPower k).equivFun := by
  rfl

/-- Evaluating `exteriorPowerEquivPowersetCard` on `ω` recovers `pluckerEval` on strictly
increasing `k`-subsets. -/
@[simp]
theorem exteriorPowerEquivPowersetCard_apply {R : Type*} [CommRing R] {k n : ℕ}
    (ω : ⋀[R]^k (Fin n → R)) (s : Set.powersetCard (Fin n) k) :
    exteriorPowerEquivPowersetCard R k n ω s =
      pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s) ω := by
  rw [exteriorPowerEquivPowersetCard_def, Module.Basis.equivFun_apply,
    pluckerEval_ofFinEmbEquiv_symm_eq_basis_repr]

/-- Applying `exteriorPowerEquivPowersetCard` to a pure wedge `ιMulti R k v` returns
`TauCeti.plucker v`. -/
@[simp]
theorem exteriorPowerEquivPowersetCard_ιMulti {R : Type*} [CommRing R] {k n : ℕ}
    (v : Fin k → Fin n → R) :
    exteriorPowerEquivPowersetCard R k n (exteriorPower.ιMulti R k v) = TauCeti.plucker v := by
  ext s
  rw [exteriorPowerEquivPowersetCard_apply, pluckerEval_ofFinEmbEquiv_symm_ιMulti]

/-- Applying the inverse `(exteriorPowerEquivPowersetCard R k n).symm` to `TauCeti.plucker v`
recovers `exteriorPower.ιMulti R k v`. -/
@[simp]
theorem exteriorPowerEquivPowersetCard_symm_plucker {R : Type*} [CommRing R] {k n : ℕ}
    (v : Fin k → Fin n → R) :
    (exteriorPowerEquivPowersetCard R k n).symm (TauCeti.plucker v) =
      exteriorPower.ιMulti R k v := by
  rw [← exteriorPowerEquivPowersetCard_ιMulti, LinearEquiv.symm_apply_apply]

end ExteriorEquiv

section PluckerGrassmannInjectivity

variable {K : Type*} [Field K] {k n : ℕ}

/-- Row-span recovery: for a `k × n` matrix `A` with linearly independent rows over a field `K`,
the row span of `A` equals the wedge annihilator subspace of `ιMulti K k A.row`. -/
theorem rowSpan_eq_annihilatorSubspace_ιMulti {A : Matrix (Fin k) (Fin n) K}
    (hA : LinearIndependent K A.row) :
    Submodule.span K (Set.range A.row) =
      exteriorPower.annihilatorSubspace (exteriorPower.ιMulti K k A.row) :=
  (exteriorPower.annihilatorSubspace_ιMulti_eq_span hA).symm

/-- Injectivity of the canonical Plücker map `TauCeti.finiteGrassmannian.pluckerMap` composed
with `Grassmannian.equivFiniteGrassmannian` on `Grassmannian K k (Fin n → K)`. -/
theorem pluckerMap_grassmannian_injective :
    Function.Injective
      (TauCeti.finiteGrassmannian.pluckerMap (𝕜 := K) (r := k) (N := n) ∘
        Grassmannian.equivFiniteGrassmannian K k n) :=
  TauCeti.finiteGrassmannian.pluckerMap_injective.comp
    (Grassmannian.equivFiniteGrassmannian K k n).injective

/-- Transporting `TauCeti.finiteGrassmannian.pluckerMap` along
`(exteriorPowerEquivPowersetCard K k n).symm` evaluates on any basis `(b_0, ..., b_{k-1})` of
`L.submodule` to `[b_0 ∧ ⋯ ∧ b_{k-1}]` in `Projectivization K (⋀[K]^k (Fin n → K))`. -/
theorem exteriorPluckerMap_eq_mk_of_basis (L : Grassmannian K k (Fin n → K))
    (bL : Module.Basis (Fin k) K L.submodule) :
    Projectivization.map (exteriorPowerEquivPowersetCard K k n).symm.toLinearMap
        (exteriorPowerEquivPowersetCard K k n).symm.injective
        (TauCeti.finiteGrassmannian.pluckerMap
          (Grassmannian.equivFiniteGrassmannian K k n L)) =
      Projectivization.mk K (exteriorPower.ιMulti K k (fun i ↦ (bL i : Fin n → K)))
        ((exteriorPower.ιMulti_ne_zero_iff _).mpr
          (bL.linearIndependent.map' L.submodule.subtype L.submodule.ker_subtype)) := by
  let V := Grassmannian.equivFiniteGrassmannian K k n L
  let bV : Module.Basis (Fin k) K V.1 :=
    bL.map (LinearEquiv.ofEq L.submodule V.1
      (Grassmannian.coe_equivFiniteGrassmannian_apply L).symm)
  have hcoe : (fun i : Fin k ↦ (bV i : Fin n → K)) = fun i ↦ (bL i : Fin n → K) := by
    ext i j
    rfl
  rw [TauCeti.finiteGrassmannian.pluckerMap_eq_mk V bV, Projectivization.map_mk]
  congr 1
  simp_rw [hcoe]
  exact exteriorPowerEquivPowersetCard_symm_plucker (fun i ↦ (bL i : Fin n → K))

/-- Injectivity of the lifted exterior Plücker embedding into
`Projectivization K (⋀[K]^k (Fin n → K))`. -/
theorem exteriorPluckerMap_injective :
    Function.Injective
      (Projectivization.map (exteriorPowerEquivPowersetCard K k n).symm.toLinearMap
          (exteriorPowerEquivPowersetCard K k n).symm.injective ∘
        TauCeti.finiteGrassmannian.pluckerMap (𝕜 := K) (r := k) (N := n) ∘
        Grassmannian.equivFiniteGrassmannian K k n) :=
  (Projectivization.map_injective _ (exteriorPowerEquivPowersetCard K k n).symm.injective).comp
    pluckerMap_grassmannian_injective

/-- Matrix-minor injectivity of the Plücker map: two full-rank `k × n` matrices over a field `K`
have the same row space if and only if their Plücker coordinate tuples agree up to a nonzero
scalar multiple. -/
theorem rowSpan_eq_iff_exists_nonzero_smul_plucker {A B : Matrix (Fin k) (Fin n) K}
    (hA : LinearIndependent K A.row) (hB : LinearIndependent K B.row) :
    Submodule.span K (Set.range A.row) = Submodule.span K (Set.range B.row) ↔
      ∃ c : K, c ≠ 0 ∧ ∀ I : Fin k → Fin n,
        pluckerEval I (exteriorPower.ιMulti K k A.row) =
          c * pluckerEval I (exteriorPower.ιMulti K k B.row) := by
  constructor
  · intro hspan
    have hmk := (TauCeti.mk_plucker_eq_mk_plucker_iff hA hB).mpr hspan
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨u, hu⟩
    have hω : (u : K) • exteriorPower.ιMulti K k B.row = exteriorPower.ιMulti K k A.row := by
      apply (exteriorPowerEquivPowersetCard K k n).injective
      rw [map_smul, exteriorPowerEquivPowersetCard_ιMulti,
        exteriorPowerEquivPowersetCard_ιMulti]
      simpa [Units.smul_def] using hu
    refine ⟨(u : K), u.ne_zero, fun I ↦ ?_⟩
    rw [← hω, map_smul, smul_eq_mul]
  · rintro ⟨c, hc, hpl⟩
    have hω : exteriorPower.ιMulti K k A.row = c • exteriorPower.ιMulti K k B.row := by
      rw [pluckerEval_ext]
      intro I
      rw [map_smul, smul_eq_mul]
      exact hpl I
    rw [rowSpan_eq_annihilatorSubspace_ιMulti hA, rowSpan_eq_annihilatorSubspace_ιMulti hB,
      hω, exteriorPower.annihilatorSubspace_smul hc]

end PluckerGrassmannInjectivity

/-! ### Section 2: Cauchy–Binet Exterior Minor Expansion and Gram Volume -/

section CauchyBinetGram

variable {R : Type*} [CommRing R] {k n : ℕ}

/-- **Cauchy–Binet formula**: for any `A : Matrix (Fin k) (Fin n) R` and
`B : Matrix (Fin n) (Fin k) R` over a commutative ring `R`, `(A * B).det` equals the sum over
all `k`-subsets of `Fin n` of the products of the corresponding `k × k` maximal minors. -/
theorem cauchyBinet_exteriorMinors_expansion (A : Matrix (Fin k) (Fin n) R)
    (B : Matrix (Fin n) (Fin k) R) :
    (A * B).det =
      ∑ s : Set.powersetCard (Fin n) k,
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
          (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  have hmul : A * B = Matrix.of A.row * (Matrix.of Bᵀ.row).transpose := by
    ext i j
    rfl
  rw [hmul, TauCeti.det_mul_transpose_eq_sum_plucker_mul]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg₂ (· * ·) ?_ ?_
  · rw [TauCeti.plucker_apply]
    rfl
  · rw [TauCeti.plucker_apply, ← Matrix.det_transpose]
    rfl

/-- Plücker-functional form of the Cauchy–Binet identity expressing `(A * B).det` as the inner
product of the Plücker coordinates of `A.row` and `Bᵀ.row`. -/
theorem cauchyBinet_pluckerEval_expansion (A : Matrix (Fin k) (Fin n) R)
    (B : Matrix (Fin n) (Fin k) R) :
    (A * B).det =
      ∑ s : Set.powersetCard (Fin n) k,
        pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s)
            (exteriorPower.ιMulti R k A.row) *
          pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s)
            (exteriorPower.ιMulti R k Bᵀ.row) := by
  rw [cauchyBinet_exteriorMinors_expansion]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hA : (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det =
      pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s)
        (exteriorPower.ιMulti R k A.row) := by
    rw [pluckerEval_ιMulti]
    rfl
  have hB : (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det =
      pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s)
        (exteriorPower.ιMulti R k Bᵀ.row) := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, pluckerEval_ιMulti]
    rfl
  rw [hA, hB]

/-- **Gram-determinant Pythagorean volume identity**: the determinant of the Gram matrix `A * Aᵀ`
equals the sum of squares of the maximal `k × k` minors of `A`. -/
theorem gramDet_eq_sum_sq_pluckerMinors (A : Matrix (Fin k) (Fin n) R) :
    (A * Aᵀ).det =
      ∑ s : Set.powersetCard (Fin n) k,
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ^ 2 := by
  rw [cauchyBinet_exteriorMinors_expansion]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hT : (Aᵀ.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det =
      (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]
  rw [hT, sq]

/-- Gram-determinant Pythagorean volume identity expressed in terms of `pluckerEval`. -/
theorem gramDet_eq_sum_sq_pluckerEval (A : Matrix (Fin k) (Fin n) R) :
    (A * Aᵀ).det =
      ∑ s : Set.powersetCard (Fin n) k,
        pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s)
          (exteriorPower.ιMulti R k A.row) ^ 2 := by
  rw [gramDet_eq_sum_sq_pluckerMinors]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [pluckerEval_ιMulti]
  rfl

end CauchyBinetGram

section GramOrdered

/-- Over any strictly ordered commutative ring, the Gram determinant `(A * Aᵀ).det` is strictly
positive if and only if at least one maximal `k × k` minor of `A` is nonzero. -/
theorem gramDet_pos_iff_exists_nonzero_maximalMinor {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {k n : ℕ} (A : Matrix (Fin k) (Fin n) R) :
    0 < (A * Aᵀ).det ↔
      ∃ s : Set.powersetCard (Fin n) k,
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ≠ 0 := by
  rw [gramDet_eq_sum_sq_pluckerMinors]
  constructor
  · intro hpos
    by_contra h
    push Not at h
    have hzero : (∑ s : Set.powersetCard (Fin n) k,
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ^ 2) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by simp [h s]
    linarith
  · rintro ⟨s, hs⟩
    have hs_pos : 0 < (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ^ 2 :=
      sq_pos_of_ne_zero hs
    have hrest : (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ^ 2 ≤
        ∑ t : Set.powersetCard (Fin n) k,
          (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm t)).det ^ 2 :=
      Finset.single_le_sum
        (fun t _ ↦ sq_nonneg (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm t)).det)
        (Finset.mem_univ s)
    exact lt_of_lt_of_le hs_pos hrest

/-- Over any strictly ordered commutative ring, the rows of `A : Matrix (Fin k) (Fin n) R` are
linearly independent if and only if at least one `k × k` maximal minor of `A` is nonzero. -/
theorem linearIndependent_rows_iff_exists_nonzero_maximalMinor {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {k n : ℕ} (A : Matrix (Fin k) (Fin n) R) :
    LinearIndependent R A.row ↔
      ∃ s : Set.powersetCard (Fin n) k,
        (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ≠ 0 :=
  Matrix.det_mul_transpose_pos_iff.symm.trans (gramDet_pos_iff_exists_nonzero_maximalMinor A)

end GramOrdered

/-! ### Section 3: Quadratic Grassmann–Plücker Relations and Decomposability Converse -/

section PluckerQuadraticRelations

/-- A vector `ω : ⋀[R]^(m + 1) (Fin n → R)` satisfies the quadratic Grassmann–Plücker exchange
relations if for every `m`-tuple `I` and `(m + 2)`-tuple `J` of indices in `Fin n`,
`∑ r, (-1)^r * p(I, J_r) * p(J \ {J_r}) = 0`. -/
def SatisfiesPluckerQuadraticRels {R : Type*} [CommRing R] {m n : ℕ}
    (ω : ⋀[R]^(m + 1) (Fin n → R)) : Prop :=
  ∀ (I : Fin m → Fin n) (J : Fin (m + 2) → Fin n),
    ∑ r : Fin (m + 2), (-1 : R) ^ (r : ℕ) *
      pluckerEval (Fin.snoc I (J r)) ω *
      pluckerEval (J ∘ r.succAbove) ω = 0

/-- Definitional unfolding lemma for `SatisfiesPluckerQuadraticRels`. -/
theorem satisfiesPluckerQuadraticRels_def {R : Type*} [CommRing R] {m n : ℕ}
    (ω : ⋀[R]^(m + 1) (Fin n → R)) :
    SatisfiesPluckerQuadraticRels ω =
      (∀ (I : Fin m → Fin n) (J : Fin (m + 2) → Fin n),
        ∑ r : Fin (m + 2), (-1 : R) ^ (r : ℕ) *
          pluckerEval (Fin.snoc I (J r)) ω *
          pluckerEval (J ∘ r.succAbove) ω = 0) := by
  rfl

/-- Characterization of `SatisfiesPluckerQuadraticRels`. -/
theorem satisfiesPluckerQuadraticRels_iff {R : Type*} [CommRing R] {m n : ℕ}
    {ω : ⋀[R]^(m + 1) (Fin n → R)} :
    SatisfiesPluckerQuadraticRels ω ↔
      ∀ (I : Fin m → Fin n) (J : Fin (m + 2) → Fin n),
        ∑ r : Fin (m + 2), (-1 : R) ^ (r : ℕ) *
          pluckerEval (Fin.snoc I (J r)) ω *
          pluckerEval (J ∘ r.succAbove) ω = 0 := by
  rfl

/-- The quadratic Grassmann–Plücker relations are homogeneous of degree `2` and hence invariant
under scalar multiplication. -/
theorem SatisfiesPluckerQuadraticRels.smul {R : Type*} [CommRing R] {m n : ℕ}
    {ω : ⋀[R]^(m + 1) (Fin n → R)} (hω : SatisfiesPluckerQuadraticRels ω) (c : R) :
    SatisfiesPluckerQuadraticRels (c • ω) := by
  intro I J
  have hterm : ∀ r : Fin (m + 2),
      (-1 : R) ^ (r : ℕ) * pluckerEval (Fin.snoc I (J r)) (c • ω) *
        pluckerEval (J ∘ r.succAbove) (c • ω) =
      (c * c) * ((-1 : R) ^ (r : ℕ) * pluckerEval (Fin.snoc I (J r)) ω *
        pluckerEval (J ∘ r.succAbove) ω) := by
    intro r
    simp only [map_smul, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hω I J, mul_zero]

/-- Over a domain, scaling by a nonzero scalar preserves and reflects
`SatisfiesPluckerQuadraticRels`. -/
theorem satisfiesPluckerQuadraticRels_smul_iff {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ}
    {c : R} (hc : c ≠ 0) {ω : ⋀[R]^(m + 1) (Fin n → R)} :
    SatisfiesPluckerQuadraticRels (c • ω) ↔ SatisfiesPluckerQuadraticRels ω := by
  constructor
  · intro h I J
    have h0 := h I J
    have hterm : ∀ r : Fin (m + 2),
        (-1 : R) ^ (r : ℕ) * pluckerEval (Fin.snoc I (J r)) (c • ω) *
          pluckerEval (J ∘ r.succAbove) (c • ω) =
        (c * c) * ((-1 : R) ^ (r : ℕ) * pluckerEval (Fin.snoc I (J r)) ω *
          pluckerEval (J ∘ r.succAbove) ω) := by
      intro r
      simp only [map_smul, smul_eq_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hc hc)
  · exact fun h ↦ h.smul c

/-- Laplace expansion along row `0` of a matrix with a repeated row gives the basic Cramer
annihilation identity used in the forward Grassmann–Plücker proof. -/
private theorem cramer_row_annihilation {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin n) R) (J : Fin (m + 2) → Fin n) (i : Fin (m + 1)) :
    ∑ r : Fin (m + 2),
      ((-1 : R) ^ (r : ℕ) * (Matrix.of fun a b ↦ A a (J (r.succAbove b))).det) *
        A i (J r) = 0 := by
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
    Matrix.of (Fin.cons (fun r ↦ A i (J r)) (fun a r ↦ A a (J r)))
  have hdet0 : M.det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by ext r; simp [M])
  have hlap := Matrix.det_succ_row_zero M
  rw [hdet0] at hlap
  have hterm : ∀ r : Fin (m + 2),
      ((-1 : R) ^ (r : ℕ) * (Matrix.of fun a b ↦ A a (J (r.succAbove b))).det) * A i (J r) =
        (-1 : R) ^ (r : ℕ) * M 0 r * (M.submatrix Fin.succ r.succAbove).det := by
    intro r
    have hM0 : M 0 r = A i (J r) := by simp [M]
    have hsub : M.submatrix Fin.succ r.succAbove =
        Matrix.of fun a b ↦ A a (J (r.succAbove b)) := by
      ext a b
      simp [M]
    rw [hM0, hsub]
    ring
  simp_rw [hterm]
  exact hlap.symm

/-- **Sylvester–Grassmann–Plücker quadratic exchange relations (forward direction)**:
over any commutative ring `R`, the maximal `(m + 1) × (m + 1)` minors of any
`(m + 1) × n` matrix `A` satisfy all quadratic Grassmann–Plücker exchange identities. -/
theorem sylvesterGrassmannPlucker_quadraticRel {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin n) R) (I : Fin m → Fin n) (J : Fin (m + 2) → Fin n) :
    ∑ r : Fin (m + 2), (-1 : R) ^ (r : ℕ) *
      pluckerEval (Fin.snoc I (J r)) (exteriorPower.ιMulti R (m + 1) A.row) *
      pluckerEval (J ∘ r.succAbove) (exteriorPower.ιMulti R (m + 1) A.row) = 0 := by
  let c : Fin (m + 2) → R := fun r ↦
    (-1 : R) ^ (r : ℕ) * (Matrix.of fun a b ↦ A a (J (r.succAbove b))).det
  let B0 : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun a b ↦ Fin.lastCases 0 (fun j ↦ A a (I j)) b
  have hcol : ∀ r : Fin (m + 2),
      (Matrix.of fun a b ↦ A a ((Fin.snoc I (J r) : Fin (m + 1) → Fin n) b)) =
        B0.updateCol (Fin.last m) (fun a ↦ A a (J r)) := by
    intro r
    ext a b
    refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · simp [B0]
    · simp [B0]
  let φ : (Fin (m + 1) → R) →ₗ[R] R :=
    { toFun := fun v ↦ (B0.updateCol (Fin.last m) v).det
      map_add' := fun u v ↦ Matrix.det_updateCol_add B0 (Fin.last m) u v
      map_smul' := fun s u ↦ by simp [Matrix.det_updateCol_smul] }
  have hsum :
      ∑ r : Fin (m + 2), (-1 : R) ^ (r : ℕ) *
        pluckerEval (Fin.snoc I (J r)) (exteriorPower.ιMulti R (m + 1) A.row) *
        pluckerEval (J ∘ r.succAbove) (exteriorPower.ιMulti R (m + 1) A.row) =
      ∑ r : Fin (m + 2), φ (c r • fun a ↦ A a (J r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.det_updateCol_smul,
      pluckerEval_ιMulti, Matrix.row_apply, Function.comp_apply, c]
    rw [hcol r]
    ring
  rw [hsum, ← map_sum]
  have hzero_col : (∑ r : Fin (m + 2), c r • fun a ↦ A a (J r)) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact cramer_row_annihilation A J i
  rw [hzero_col, map_zero]

/-- Every pure wedge `exteriorPower.ιMulti R (m + 1) v` over any commutative ring `R` satisfies
the quadratic Grassmann–Plücker relations. -/
theorem satisfiesPluckerQuadraticRels_ιMulti {R : Type*} [CommRing R] {m n : ℕ}
    (v : Fin (m + 1) → Fin n → R) :
    SatisfiesPluckerQuadraticRels (exteriorPower.ιMulti R (m + 1) v) :=
  fun I J ↦ sylvesterGrassmannPlucker_quadraticRel (Matrix.of v) I J

/-- Every decomposable `(m + 1)`-vector over a field satisfies the quadratic Grassmann–Plücker
relations. -/
theorem satisfiesPluckerQuadraticRels_of_isDecomposable {K : Type*} [Field K] {m n : ℕ}
    {ω : ⋀[K]^(m + 1) (Fin n → K)} (hω : exteriorPower.IsDecomposable ω) :
    SatisfiesPluckerQuadraticRels ω := by
  rcases (exteriorPower.isDecomposable_iff.mp hω).2 with ⟨v, rfl⟩
  exact satisfiesPluckerQuadraticRels_ιMulti v

/-- Determinant of the identity matrix with a single column replaced by `v` equals `v b₀`. -/
private theorem det_one_updateCol {R : Type*} [CommRing R] {k : ℕ}
    (b₀ : Fin k) (v : Fin k → R) :
    ((1 : Matrix (Fin k) (Fin k) R).updateCol b₀ v).det = v b₀ := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [Equiv.Perm.sign_one, Units.smul_def, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single b₀]
    · simp
    · intro i _ hne
      simp [Matrix.updateCol_ne hne]
    · intro h
      exact absurd (Finset.mem_univ b₀) h
  · intro τ _ hτ
    have hex : ∃ i : Fin k, i ≠ b₀ ∧ τ i ≠ i := by
      by_contra h
      push Not at h
      apply hτ
      refine Equiv.ext fun j ↦ ?_
      by_cases hj : j = b₀
      · rw [hj]
        by_contra hneq
        have hfix : τ (τ b₀) = τ b₀ := h (τ b₀) hneq
        exact hneq (τ.injective hfix)
      · exact h j hj
    rcases hex with ⟨i, hne, hτi⟩
    have hprod :
        (∏ j : Fin k, ((1 : Matrix (Fin k) (Fin k) R).updateCol b₀ v) (τ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [Matrix.updateCol_ne hne, Matrix.one_apply_ne hτi])
    rw [hprod, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin k))) h

/-- Number of entries of `β` lying outside `Set.range α`. -/
private def outsideCount {k n : ℕ} (α β : Fin k → Fin n) : ℕ :=
  (Finset.univ.filter fun a : Fin k ↦ β a ∉ Set.range α).card

private theorem outsideCount_comp_perm {k n : ℕ} (α β : Fin k → Fin n)
    (σ : Equiv.Perm (Fin k)) :
    outsideCount α (β ∘ σ) = outsideCount α β := by
  classical
  unfold outsideCount
  refine Finset.card_bij (fun a _ ↦ σ a) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ σ.injective h)
    (fun b hb ↦ ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ha ⊢
    exact ha
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hb ⊢
    simpa using hb

/-- Auxiliary helper: in the `d = 0` case, an injective `β` taking values in `Set.range α` is a
permutation of `α`. -/
private theorem exists_perm_of_outsideCount_zero {k n : ℕ} {α β : Fin k → Fin n}
    (hβ : Function.Injective β) (h0 : outsideCount α β = 0) :
    ∃ σ : Equiv.Perm (Fin k), β = α ∘ σ := by
  classical
  have hall : ∀ a : Fin k, β a ∈ Set.range α := by
    intro a
    by_contra ha
    have hmem : a ∈ Finset.univ.filter (fun x : Fin k ↦ β x ∉ Set.range α) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
    have hpos : 0 < outsideCount α β := Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  let f : Fin k → Fin k := fun a ↦ (hall a).choose
  have hf_eq : ∀ a, α (f a) = β a := fun a ↦ (hall a).choose_spec
  have hf_inj : Function.Injective f := fun a₁ a₂ h ↦
    hβ (by rw [← hf_eq a₁, ← hf_eq a₂, h])
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, funext fun a ↦ (hf_eq a).symm⟩

/-- Auxiliary helper: in the `d = 1` case, an injective `β` with exactly one entry outside
`Set.range α` agrees after permutation with a single-coordinate update of `α`. -/
private theorem exists_perm_update_of_outsideCount_one {k n : ℕ} {α β : Fin k → Fin n}
    (hβ : Function.Injective β) (h1 : outsideCount α β = 1) :
    ∃ (σ : Equiv.Perm (Fin k)) (b₀ : Fin k) (x : Fin n),
      β ∘ σ = Function.update α b₀ x := by
  classical
  have hcard : (Finset.univ.filter fun a : Fin k ↦ β a ∉ Set.range α).card = 1 := h1
  rcases Finset.card_eq_one.mp hcard with ⟨a₀, ha₀⟩
  have hin : ∀ a : Fin k, a ≠ a₀ → β a ∈ Set.range α := by
    intro a hne
    by_contra hout
    have hmem : a ∈ Finset.univ.filter (fun x : Fin k ↦ β x ∉ Set.range α) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hout⟩
    rw [ha₀, Finset.mem_singleton] at hmem
    exact hne hmem
  let g : ∀ a : Fin k, a ≠ a₀ → Fin k := fun a hne ↦ (hin a hne).choose
  have hg_eq : ∀ (a : Fin k) (hne : a ≠ a₀), α (g a hne) = β a := fun a hne ↦
    (hin a hne).choose_spec
  let T : Finset (Fin k) :=
    (Finset.univ.erase a₀).attach.image fun p ↦ g p.1 (Finset.ne_of_mem_erase p.2)
  have hT_card : T.card = (Finset.univ.erase a₀).card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro p₁ p₂ h
      dsimp only at h
      apply Subtype.ext
      apply hβ
      rw [← hg_eq p₁.1 (Finset.ne_of_mem_erase p₁.2),
        ← hg_eq p₂.1 (Finset.ne_of_mem_erase p₂.2), h]
  have hTc_card : Tᶜ.card = 1 := by
    have hcompl := Finset.card_compl T
    have herase : (Finset.univ.erase a₀).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_fin]
    have hkpos : 0 < k := Fin.pos a₀
    rw [hT_card, herase, Fintype.card_fin] at hcompl
    omega
  rcases Finset.card_eq_one.mp hTc_card with ⟨b₀, hb₀⟩
  have hb₀_notMem : b₀ ∉ T := by
    have hmem : b₀ ∈ Tᶜ := by rw [hb₀]; exact Finset.mem_singleton_self b₀
    exact Finset.mem_compl.mp hmem
  let f : Fin k → Fin k := fun a ↦ if h : a = a₀ then b₀ else g a h
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ h
    dsimp only [f] at h
    split_ifs at h with h₁ h₂ h₂
    · exact h₁.trans h₂.symm
    · have hmem : g a₂ h₂ ∈ T := by
        refine Finset.mem_image.mpr ⟨⟨a₂, Finset.mem_erase.mpr ⟨h₂, Finset.mem_univ _⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      rw [← h] at hmem
      exact absurd hmem hb₀_notMem
    · have hmem : g a₁ h₁ ∈ T := by
        refine Finset.mem_image.mpr ⟨⟨a₁, Finset.mem_erase.mpr ⟨h₁, Finset.mem_univ _⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      rw [h] at hmem
      exact absurd hmem hb₀_notMem
    · exact hβ (by rw [← hg_eq a₁ h₁, ← hg_eq a₂ h₂, h])
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨τ.symm, b₀, β a₀, funext fun b ↦ ?_⟩
  simp only [Function.comp_apply]
  by_cases hb : b = b₀
  · rw [hb]
    have hτa₀ : τ a₀ = b₀ := by simp [τ, f]
    have hsym : τ.symm b₀ = a₀ := by rw [← hτa₀, τ.symm_apply_apply]
    rw [hsym, Function.update_self]
  · rw [Function.update_of_ne hb]
    let a := τ.symm b
    have hτa : τ a = b := τ.apply_symm_apply b
    have hne : a ≠ a₀ := by
      intro ha
      have hτa₀ : τ a₀ = b₀ := by simp [τ, f]
      exact hb (by rw [← hτa, ha, hτa₀])
    have hga : g a hne = b := by
      have hf_eq_b : f a = b := hτa
      dsimp only [f] at hf_eq_b
      split_ifs at hf_eq_b with h'
      · exact absurd h' hne
      · exact hf_eq_b
    rw [← hga, hg_eq a hne, hga]

/-- Auxiliary helper: replacing the last coordinate of `β` (assumed outside `Set.range α`) by an
element of `Set.range α` strictly decreases `outsideCount`. -/
private theorem outsideCount_snoc_lt {m n : ℕ} {α β : Fin (m + 1) → Fin n}
    (hlast : β (Fin.last m) ∉ Set.range α) (j : Fin (m + 1)) :
    outsideCount α (Fin.snoc (α := fun _ ↦ Fin n) (fun i : Fin m ↦ β i.castSucc) (α j)) <
      outsideCount α β := by
  classical
  unfold outsideCount
  let γ : Fin (m + 1) → Fin n :=
    Fin.snoc (α := fun _ ↦ Fin n) (fun i : Fin m ↦ β i.castSucc) (α j)
  let Sβ := Finset.univ.filter fun a : Fin (m + 1) ↦ β a ∉ Set.range α
  let Sγ := Finset.univ.filter fun a : Fin (m + 1) ↦ γ a ∉ Set.range α
  have hsub : Sγ ⊆ Sβ.erase (Fin.last m) := by
    intro a ha
    have ha' : γ a ∉ Set.range α := (Finset.mem_filter.mp ha).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · intro hEq
      subst hEq
      exact ha' ⟨j, by simp [γ]⟩
    · revert ha'
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · intro _; exact hlast
      · intro ha' hmem
        have hγi : γ i.castSucc = β i.castSucc := by simp [γ]
        exact ha' (by rw [hγi]; exact hmem)
  have hmem_last : Fin.last m ∈ Sβ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hmem_last)

/-- Auxiliary helper: deleting any index `j.castSucc` from `Fin.snoc α x` leaves at most one
entry outside `Set.range α`. -/
private theorem outsideCount_snoc_succAbove_le_one {m n : ℕ} (α : Fin (m + 1) → Fin n)
    (x : Fin n) (j : Fin (m + 1)) :
    outsideCount α (Fin.snoc α x ∘ j.castSucc.succAbove) ≤ 1 := by
  classical
  unfold outsideCount
  have hsub :
      (Finset.univ.filter fun a : Fin (m + 1) ↦
        (Fin.snoc α x ∘ j.castSucc.succAbove) a ∉ Set.range α) ⊆ {Fin.last m} := by
    intro a ha
    rw [Finset.mem_singleton]
    by_contra hne
    have hlt : (a : ℕ) < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) (fun h ↦ hne (Fin.ext h))
    have hsucc_lt : (j.castSucc.succAbove a : ℕ) < m + 1 := by
      unfold Fin.succAbove
      split_ifs
      · simp only [Fin.val_castSucc]; omega
      · simp only [Fin.val_succ]; omega
    let u : Fin (m + 1) := ⟨(j.castSucc.succAbove a : ℕ), hsucc_lt⟩
    have hu : j.castSucc.succAbove a = u.castSucc := Fin.ext rfl
    have hmem : (Fin.snoc α x ∘ j.castSucc.succAbove) a ∈ Set.range α := by
      refine ⟨u, ?_⟩
      simp [Function.comp_apply, hu]
    exact (Finset.mem_filter.mp ha).2 hmem
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Grassmann–Plücker decomposability characterization (converse + equivalence)**:
over any field `K` (of arbitrary characteristic, including characteristic `2`), a nonzero
`(m + 1)`-vector `ω : ⋀[K]^(m + 1) (Fin n → K)` is decomposable if and only if it satisfies all
quadratic Grassmann–Plücker exchange relations. -/
theorem isDecomposable_iff_satisfiesPluckerQuadraticRels {K : Type*} [Field K] {m n : ℕ}
    {ω : ⋀[K]^(m + 1) (Fin n → K)} (hω : ω ≠ 0) :
    exteriorPower.IsDecomposable ω ↔ SatisfiesPluckerQuadraticRels ω := by
  classical
  constructor
  · exact satisfiesPluckerQuadraticRels_of_isDecomposable
  · intro hrel
    have hex_s₀ : ∃ s₀ : Set.powersetCard (Fin n) (m + 1),
        pluckerEval (Set.powersetCard.ofFinEmbEquiv.symm s₀) ω ≠ 0 := by
      by_contra h
      push Not at h
      apply hω
      rw [pluckerEval_ext_powersetCard]
      intro s
      rw [map_zero]
      exact h s
    rcases hex_s₀ with ⟨s₀, hs₀⟩
    let α : Fin (m + 1) → Fin n := Set.powersetCard.ofFinEmbEquiv.symm s₀
    let p₀ : K := pluckerEval α ω
    have hp₀ : p₀ ≠ 0 := hs₀
    let A : Matrix (Fin (m + 1)) (Fin n) K :=
      Matrix.of fun a j ↦ p₀⁻¹ * pluckerEval (Function.update α a j) ω
    have hA_sub : A.submatrix id α = 1 := by
      ext a b
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, A]
      by_cases hab : a = b
      · subst hab
        rw [Matrix.one_apply_eq, Function.update_eq_self]
        exact inv_mul_cancel₀ hp₀
      · rw [Matrix.one_apply_ne hab]
        have hnotinj : ¬ Function.Injective (Function.update α a (α b)) := by
          intro hinj
          have : a = b :=
            hinj (by simp [Function.update_self, Function.update_of_ne (Ne.symm hab)])
          exact hab this
        rw [pluckerEval_eq_zero_of_not_injective hnotinj, mul_zero]
    let ω' : ⋀[K]^(m + 1) (Fin n → K) := p₀ • exteriorPower.ιMulti K (m + 1) A.row
    have hrel' : SatisfiesPluckerQuadraticRels ω' :=
      (satisfiesPluckerQuadraticRels_ιMulti A.row).smul p₀
    have hω'_α : pluckerEval α ω' = p₀ := by
      simp only [ω', map_smul, pluckerEval_ιMulti, smul_eq_mul]
      have hmat : (Matrix.of fun r c ↦ A.row r (α c)) = A.submatrix id α := rfl
      rw [hmat, hA_sub, Matrix.det_one, mul_one]
    have hω'_update : ∀ (b₀ : Fin (m + 1)) (x : Fin n),
        pluckerEval (Function.update α b₀ x) ω' = pluckerEval (Function.update α b₀ x) ω := by
      intro b₀ x
      simp only [ω', map_smul, pluckerEval_ιMulti, smul_eq_mul]
      have hmat : (Matrix.of fun r c ↦ A.row r (Function.update α b₀ x c)) =
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K).updateCol b₀ (fun r ↦ A r x) := by
        ext r c
        by_cases hc : c = b₀
        · subst hc; simp
        · simp only [Matrix.of_apply, Matrix.row_apply, Function.update_of_ne hc,
            Matrix.updateCol_ne hc]
          have hrc := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) K ↦ M r c) hA_sub
          simpa [Matrix.submatrix_apply] using hrc
      rw [hmat, det_one_updateCol]
      simp only [A, Matrix.of_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hp₀, one_mul]
    have hagree : ∀ (d : ℕ) (β : Fin (m + 1) → Fin n),
        outsideCount α β = d → pluckerEval β ω = pluckerEval β ω' := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d IH =>
        intro β hd
        by_cases hβ : Function.Injective β
        · match d with
          | 0 =>
            rcases exists_perm_of_outsideCount_zero hβ hd with ⟨σ, rfl⟩
            rw [pluckerEval_comp_perm, pluckerEval_comp_perm, hω'_α]
          | 1 =>
            rcases exists_perm_update_of_outsideCount_one hβ hd with ⟨σ, b₀, x, hβσ⟩
            have hsign_ne : ((σ.sign : ℤ) : K) ≠ 0 := by
              rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
            have heq := hω'_update b₀ x
            rw [← hβσ, pluckerEval_comp_perm, pluckerEval_comp_perm] at heq
            exact mul_left_cancel₀ hsign_ne heq.symm
          | d' + 2 =>
            have hpos : 0 < outsideCount α β := by omega
            rcases Finset.card_pos.mp hpos with ⟨a₀, ha₀⟩
            have ha₀_out : β a₀ ∉ Set.range α := (Finset.mem_filter.mp ha₀).2
            let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap a₀ (Fin.last m)
            have hsign_ne : ((τ.sign : ℤ) : K) ≠ 0 := by
              rcases Int.units_eq_one_or τ.sign with h | h <;> simp [h]
            suffices hswap : pluckerEval (β ∘ τ) ω = pluckerEval (β ∘ τ) ω' by
              rw [pluckerEval_comp_perm, pluckerEval_comp_perm] at hswap
              exact mul_left_cancel₀ hsign_ne hswap
            let β' : Fin (m + 1) → Fin n := β ∘ τ
            have hβ'_cnt : outsideCount α β' = d' + 2 := by
              rw [outsideCount_comp_perm, hd]
            have hβ'_last : β' (Fin.last m) ∉ Set.range α := by
              simpa [β', τ] using ha₀_out
            let I : Fin m → Fin n := fun i ↦ β' i.castSucc
            let J : Fin (m + 2) → Fin n := Fin.snoc α (β' (Fin.last m))
            have h1 := hrel I J
            have h2 := hrel' I J
            rw [Fin.sum_univ_castSucc] at h1 h2
            have hcast : ∀ j : Fin (m + 1),
                (-1 : K) ^ (j.castSucc : ℕ) * pluckerEval (Fin.snoc I (J j.castSucc)) ω *
                  pluckerEval (J ∘ j.castSucc.succAbove) ω =
                (-1 : K) ^ (j.castSucc : ℕ) * pluckerEval (Fin.snoc I (J j.castSucc)) ω' *
                  pluckerEval (J ∘ j.castSucc.succAbove) ω' := by
              intro j
              have hJ_j : J j.castSucc = α j := by simp [J]
              have hc1 : outsideCount α (Fin.snoc I (J j.castSucc)) < d' + 2 := by
                rw [hJ_j, ← hβ'_cnt]
                exact outsideCount_snoc_lt hβ'_last j
              have hc2 : outsideCount α (J ∘ j.castSucc.succAbove) < d' + 2 :=
                lt_of_le_of_lt (outsideCount_snoc_succAbove_le_one α (β' (Fin.last m)) j)
                  (by omega)
              rw [IH _ hc1 _ rfl, IH _ hc2 _ rfl]
            have hsum_eq :
                ∑ j : Fin (m + 1), (-1 : K) ^ (j.castSucc : ℕ) *
                  pluckerEval (Fin.snoc I (J j.castSucc)) ω *
                  pluckerEval (J ∘ j.castSucc.succAbove) ω =
                ∑ j : Fin (m + 1), (-1 : K) ^ (j.castSucc : ℕ) *
                  pluckerEval (Fin.snoc I (J j.castSucc)) ω' *
                  pluckerEval (J ∘ j.castSucc.succAbove) ω' :=
              Finset.sum_congr rfl fun j _ ↦ hcast j
            have hlast_eq :
                (-1 : K) ^ (Fin.last (m + 1) : ℕ) *
                    pluckerEval (Fin.snoc I (J (Fin.last (m + 1)))) ω *
                    pluckerEval (J ∘ (Fin.last (m + 1)).succAbove) ω =
                (-1 : K) ^ (Fin.last (m + 1) : ℕ) *
                    pluckerEval (Fin.snoc I (J (Fin.last (m + 1)))) ω' *
                    pluckerEval (J ∘ (Fin.last (m + 1)).succAbove) ω' := by
              have hdiff := congrArg₂ (· - ·) h1 h2
              rw [hsum_eq] at hdiff
              simpa [sub_eq_zero] using hdiff
            have hsnoc_last : Fin.snoc I (J (Fin.last (m + 1))) = β' := by
              ext a
              refine Fin.lastCases ?_ (fun i ↦ ?_) a
              · simp [J]
              · simp [I]
            have hsucc_last : J ∘ (Fin.last (m + 1)).succAbove = α := by
              ext a
              simp [J, Fin.succAbove_last]
            rw [hsnoc_last, hsucc_last, hω'_α] at hlast_eq
            have hpow_ne : ((-1 : K) ^ (Fin.last (m + 1) : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
            have hmul_eq :
                ((-1 : K) ^ (Fin.last (m + 1) : ℕ) * p₀) * pluckerEval β' ω =
                ((-1 : K) ^ (Fin.last (m + 1) : ℕ) * p₀) * pluckerEval β' ω' := by
              calc
                ((-1 : K) ^ (Fin.last (m + 1) : ℕ) * p₀) * pluckerEval β' ω
                    = (-1 : K) ^ (Fin.last (m + 1) : ℕ) * pluckerEval β' ω * p₀ := by ring
                _ = (-1 : K) ^ (Fin.last (m + 1) : ℕ) * pluckerEval β' ω' * p₀ := hlast_eq
                _ = ((-1 : K) ^ (Fin.last (m + 1) : ℕ) * p₀) * pluckerEval β' ω' := by ring
            exact mul_left_cancel₀ (mul_ne_zero hpow_ne hp₀) hmul_eq
        · rw [pluckerEval_eq_zero_of_not_injective hβ, pluckerEval_eq_zero_of_not_injective hβ]
    have hω_eq : ω = p₀ • exteriorPower.ιMulti K (m + 1) A.row :=
      pluckerEval_ext.mpr fun β ↦ hagree (outsideCount α β) β rfl
    have hι_ne : exteriorPower.ιMulti K (m + 1) A.row ≠ 0 := by
      intro hz
      apply hω
      rw [hω_eq, hz, smul_zero]
    have hdec_ι : exteriorPower.IsDecomposable (exteriorPower.ιMulti K (m + 1) A.row) :=
      exteriorPower.isDecomposable_iff.mpr ⟨hι_ne, A.row, rfl⟩
    rw [hω_eq]
    exact hdec_ι.smul (Nat.succ_pos m) hp₀

/-- The four-dimensional Plücker quadric: every `ω : ⋀[R]^2 (Fin 4 → R)` satisfying the
quadratic Plücker relations obeys `p₀₁ p₂₃ - p₀₂ p₁₃ + p₀₃ p₁₂ = 0`. -/
theorem pluckerQuadric_fin_four {R : Type*} [CommRing R] {ω : ⋀[R]^2 (Fin 4 → R)}
    (hω : SatisfiesPluckerQuadraticRels ω) :
    pluckerEval ![0, 1] ω * pluckerEval ![2, 3] ω -
      pluckerEval ![0, 2] ω * pluckerEval ![1, 3] ω +
      pluckerEval ![0, 3] ω * pluckerEval ![1, 2] ω = 0 := by
  have h := hω ![0] ![1, 2, 3]
  rw [Fin.sum_univ_three] at h
  have h01 : Fin.snoc (![0] : Fin 1 → Fin 4) ((![1, 2, 3] : Fin 3 → Fin 4) 0) = ![0, 1] := by
    ext i; fin_cases i <;> rfl
  have h02 : Fin.snoc (![0] : Fin 1 → Fin 4) ((![1, 2, 3] : Fin 3 → Fin 4) 1) = ![0, 2] := by
    ext i; fin_cases i <;> rfl
  have h03 : Fin.snoc (![0] : Fin 1 → Fin 4) ((![1, 2, 3] : Fin 3 → Fin 4) 2) = ![0, 3] := by
    ext i; fin_cases i <;> rfl
  have h23 : ((![1, 2, 3] : Fin 3 → Fin 4) ∘ (0 : Fin 3).succAbove) = ![2, 3] := by
    ext i; fin_cases i <;> rfl
  have h13 : ((![1, 2, 3] : Fin 3 → Fin 4) ∘ (1 : Fin 3).succAbove) = ![1, 3] := by
    ext i; fin_cases i <;> rfl
  have h12 : ((![1, 2, 3] : Fin 3 → Fin 4) ∘ (2 : Fin 3).succAbove) = ![1, 2] := by
    ext i; fin_cases i <;> rfl
  rw [h01, h02, h03, h23, h13, h12] at h
  simpa [sub_eq_add_neg] using h

/-- Positive decomposability witness: `e₀ ∧ e₁` in `⋀[K]^2 (Fin 4 → K)` is decomposable and
satisfies all quadratic Grassmann–Plücker relations. -/
theorem stdDecomposable24_isDecomposable_and_plucker (K : Type*) [Field K] :
    exteriorPower.IsDecomposable (exteriorPower.stdDecomposable24 K) ∧
      SatisfiesPluckerQuadraticRels (exteriorPower.stdDecomposable24 K) := by
  have hdec := exteriorPower.isDecomposable_stdDecomposable24 K
  exact ⟨hdec, satisfiesPluckerQuadraticRels_of_isDecomposable hdec⟩

/-- Negative sharpness witness: `e₀ ∧ e₁ + e₂ ∧ e₃` in `⋀[K]^2 (Fin 4 → K)` violates the
four-dimensional Plücker quadric and is therefore not decomposable. -/
theorem stdIndecomposable24_not_plucker_and_not_isDecomposable (K : Type*) [Field K] :
    ¬ SatisfiesPluckerQuadraticRels (exteriorPower.stdIndecomposable24 K) ∧
      ¬ exteriorPower.IsDecomposable (exteriorPower.stdIndecomposable24 K) := by
  have hnotrel : ¬ SatisfiesPluckerQuadraticRels (exteriorPower.stdIndecomposable24 K) := by
    intro hrel
    have hq := pluckerQuadric_fin_four hrel
    rw [exteriorPower.stdIndecomposable24_def] at hq
    simp only [map_add, pluckerEval_ιMulti, Matrix.det_fin_two, Matrix.of_apply] at hq
    norm_num [Pi.single_apply] at hq
  exact ⟨hnotrel, exteriorPower.not_isDecomposable_stdIndecomposable24 K⟩

end PluckerQuadraticRelations

/-! ### Section 4: RREF Schubert Cell Decomposition and Gaussian `q`-Binomial Cardinality -/

section SchubertRREFCells

/-- Canonical bijection between full-rank `k × n` reduced row-echelon matrices over a field `K`
and `k`-planes in `Grassmannian K k (Fin n → K)`. -/
noncomputable def rrefGrassmannianEquiv (K : Type*) [Field K] (k n : ℕ) :
    {A : Matrix (Fin k) (Fin n) K // A.IsReducedRowEchelon ∧ ∀ i, A i ≠ 0} ≃
      Grassmannian K k (Fin n → K) :=
  (PaperLib.Matrix.reducedRowEchelonEquivSubspace K k n).trans
    (Grassmannian.equivSubmoduleFinrankEq K k (Fin n → K)).symm

/-- The subspace corresponding to a full-rank RREF matrix is its row span. -/
@[simp]
theorem submodule_rrefGrassmannianEquiv_apply {K : Type*} [Field K] {k n : ℕ}
    (A : {A : Matrix (Fin k) (Fin n) K // A.IsReducedRowEchelon ∧ ∀ i, A i ≠ 0}) :
    (rrefGrassmannianEquiv K k n A).submodule = Submodule.span K (Set.range A.1) := by
  rw [rrefGrassmannianEquiv, Equiv.trans_apply,
    Grassmannian.submodule_equivSubmoduleFinrankEq_symm_apply,
    PaperLib.Matrix.reducedRowEchelonEquivSubspace_apply]

/-- The row span of the canonical RREF matrix attached to `L : Grassmannian K k (Fin n → K)`
recovers `L.submodule`. -/
@[simp]
theorem span_range_rrefGrassmannianEquiv_symm_apply {K : Type*} [Field K] {k n : ℕ}
    (L : Grassmannian K k (Fin n → K)) :
    Submodule.span K (Set.range ((rrefGrassmannianEquiv K k n).symm L).1) = L.submodule := by
  rw [← submodule_rrefGrassmannianEquiv_apply, Equiv.apply_symm_apply]

private theorem mem_revStdBasis_flag_succ_of_eq_zero {K : Type*} [Field K] {n : ℕ}
    {v : Fin n → K} {j : Fin n} (hv : ∀ c : Fin n, c < j.rev → v c = 0) :
    v ∈ ((Pi.basisFun K (Fin n)).reindex Fin.revPerm).flag j.succ := by
  rw [Module.Basis.mem_flag_iff_repr_eq_zero]
  intro t ht
  have hrepr : ((Pi.basisFun K (Fin n)).reindex Fin.revPerm).repr v t = v t.rev := by simp
  rw [hrepr]
  apply hv
  have hlt : j < t := by
    rw [Fin.lt_def]
    rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at ht
    omega
  exact Fin.rev_lt_rev.mpr hlt

/-- Leading-pivot characterization of the reversed-flag Schubert cell: `L.submodule` has
canonical flag pivot set `Finset.univ.image α` with respect to the reversed standard basis
`(Pi.basisFun K (Fin n)).reindex Fin.revPerm` if and only if the unique full-rank RREF matrix of
`L` has leading entry in row `i` at column `(α i.rev).rev`. -/
theorem mem_flagPivots_revStdBasis_iff_rref_isLeadingEntry {K : Type*} [Field K] {k n : ℕ}
    (α : Fin k ↪o Fin n) (L : Grassmannian K k (Fin n → K)) :
    ((Pi.basisFun K (Fin n)).reindex Fin.revPerm).flagPivots L.submodule =
        Finset.univ.image α ↔
      ∀ i : Fin k, ((rrefGrassmannianEquiv K k n).symm L).1.IsLeadingEntry i (α i.rev).rev := by
  classical
  let revBasis := (Pi.basisFun K (Fin n)).reindex Fin.revPerm
  set A := ((rrefGrassmannianEquiv K k n).symm L).1
  have hRREF : A.IsReducedRowEchelon := ((rrefGrassmannianEquiv K k n).symm L).2.1
  have h0 : ∀ i, A i ≠ 0 := ((rrefGrassmannianEquiv K k n).symm L).2.2
  have hspan : Submodule.span K (Set.range A) = L.submodule :=
    span_range_rrefGrassmannianEquiv_symm_apply L
  rcases PaperLib.Matrix.IsRowEchelon.existsUnique_strictMono_isLeadingEntry
      hRREF.isRowEchelon h0 with
    ⟨p, ⟨hp_mono, hp_lead⟩, hp_uniq⟩
  let q : Fin k → Fin n := fun i ↦ (p i.rev).rev
  have hq_mono : StrictMono q := fun i j hij ↦
    Fin.rev_lt_rev.mpr (hp_mono (Fin.rev_lt_rev.mpr hij))
  have hq_inj : Function.Injective q := hq_mono.injective
  let S : Finset (Fin n) := Finset.univ.image q
  have hfp : revBasis.flagPivots L.submodule = S := by
    let e : Fin k ≃ S :=
      Equiv.ofBijective (fun i ↦ ⟨q i, Finset.mem_image_of_mem q (Finset.mem_univ i)⟩)
        ⟨fun i j h ↦ hq_inj (congrArg Subtype.val h), fun s ↦ by
          rcases Finset.mem_image.mp s.2 with ⟨i, _, hi⟩
          exact ⟨i, Subtype.ext hi⟩⟩
    let v : S → (Fin n → K) := fun s ↦ A (e.symm s).rev
    have hv_range : Set.range v = Set.range A := by
      ext w
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨(e.symm s).rev, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨e i.rev, by simp [v]⟩
    have hv_flag : ∀ s : S, v s ∈ revBasis.flag (s : Fin n).succ := by
      intro s
      have hs_eq : (s : Fin n) = (p (e.symm s).rev).rev :=
        (congrArg Subtype.val (e.apply_symm_apply s)).symm
      rw [hs_eq]
      exact mem_revStdBasis_flag_succ_of_eq_zero fun c hc ↦
        (hp_lead (e.symm s).rev).1 c (by simpa using hc)
    have hv_repr : ∀ s : S, ∀ t ∈ S,
        revBasis.repr (v s) t = Finsupp.single (s : Fin n) 1 t := by
      intro s t ht
      rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
      have hs_eq : (s : Fin n) = q (e.symm s) :=
        (congrArg Subtype.val (e.apply_symm_apply s)).symm
      have hrepr : revBasis.repr (v s) (q j) = (v s) (q j).rev := by simp [revBasis]
      rw [hrepr]
      change A (e.symm s).rev (p j.rev).rev.rev = Finsupp.single (s : Fin n) 1 (q j)
      rw [Fin.rev_rev,
        PaperLib.Matrix.IsReducedRowEchelon.apply_eq_ite_of_isLeadingEntry hRREF hp_lead,
        hs_eq, Finsupp.single_apply]
      by_cases h : e.symm s = j
      · subst h; simp
      · have hrev : (e.symm s).rev ≠ j.rev := fun h' ↦ h (Fin.rev_injective h')
        have hqne : q (e.symm s) ≠ q j := fun h' ↦ h (hq_inj h')
        simp [hrev, hqne]
    rw [← hspan, ← hv_range]
    exact revBasis.flagPivots_span_eq hv_flag hv_repr
  change revBasis.flagPivots L.submodule = Finset.univ.image α ↔ _
  rw [hfp]
  constructor
  · intro hS i
    have hq_eq_α : q = α := by
      have hcard_S : S.card = k := by
        rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
      have h1 : q = ⇑(S.orderEmbOfFin hcard_S) :=
        Finset.orderEmbOfFin_unique hcard_S
          (fun j ↦ Finset.mem_image_of_mem q (Finset.mem_univ j)) hq_mono
      have h2 : ⇑α = ⇑(S.orderEmbOfFin hcard_S) :=
        Finset.orderEmbOfFin_unique hcard_S
          (fun j ↦ by rw [hS]; exact Finset.mem_image_of_mem α (Finset.mem_univ j))
          α.strictMono
      exact h1.trans h2.symm
    have hpi : p i = (α i.rev).rev := by
      have hqi := congrFun hq_eq_α i.rev
      simpa [q] using congrArg Fin.rev hqi
    rw [← hpi]
    exact hp_lead i
  · intro hlead
    let p' : Fin k → Fin n := fun i ↦ (α i.rev).rev
    have hp'_mono : StrictMono p' := fun i j hij ↦
      Fin.rev_lt_rev.mpr (α.strictMono (Fin.rev_lt_rev.mpr hij))
    have hp_eq : p = p' := (hp_uniq p' ⟨hp'_mono, hlead⟩).symm
    have hq_eq : q = α := funext fun i ↦ by simp [q, hp_eq, p']
    simp [S, hq_eq]

/-- Bridge to canonical `Module.Basis.grassmannianSchubertCell`: a `k`-plane `L` in
`Grassmannian K k (Fin (k + m) → K)` lies in the reversed-basis Schubert cell attached to
`lam : YoungDiagram.BoxDiagram k m` iff its unique RREF matrix has leading pivot columns at
`(lam.pivotEmb i.rev).rev`. -/
theorem mem_grassmannianSchubertCell_revStdBasis_iff_rref {K : Type*} [Field K] {k m : ℕ}
    (lam : YoungDiagram.BoxDiagram k m) (L : Grassmannian K k (Fin (k + m) → K)) :
    L.submodule ∈ ((Pi.basisFun K (Fin (k + m))).reindex Fin.revPerm).grassmannianSchubertCell
        lam ↔
      ∀ i : Fin k,
        ((rrefGrassmannianEquiv K k (k + m)).symm L).1.IsLeadingEntry i
          (lam.pivotEmb i.rev).rev := by
  rw [Module.Basis.mem_grassmannianSchubertCell_iff, YoungDiagram.BoxDiagram.pivotFinset_eq_image]
  exact mem_flagPivots_revStdBasis_iff_rref_isLeadingEntry lam.pivotEmb L

private theorem image_univ_orderEmbedding_inj {k n : ℕ} {α β : Fin k ↪o Fin n}
    (h : Finset.univ.image α = Finset.univ.image β) : α = β :=
  Set.powersetCard.ofFinEmbEquiv.injective <| Subtype.ext <| by
    simpa [Set.powersetCard.ofFinEmbEquiv_apply, Finset.map_eq_image] using h

private noncomputable def flagCellGrassmannianEquiv (K : Type*) [Field K] {k n : ℕ}
    (α : Fin k ↪o Fin n) :
    {L : Grassmannian K k (Fin n → K) |
        ((Pi.basisFun K (Fin n)).reindex Fin.revPerm).flagPivots L.submodule =
          Finset.univ.image α} ≃
      (Fin (∑ i : Fin k, ((α i : ℕ) - (i : ℕ))) → K) :=
  let revBasis := (Pi.basisFun K (Fin n)).reindex Fin.revPerm
  let e₁ :
      {L : Grassmannian K k (Fin n → K) | revBasis.flagPivots L.submodule = Finset.univ.image α} ≃
        {W : Submodule K (Fin n → K) // revBasis.flagPivots W = Finset.univ.image α} :=
    { toFun := fun L ↦ ⟨L.1.submodule, L.2⟩
      invFun := fun W ↦
        have : FiniteDimensional K (Fin n → K) := inferInstance
        have hcard : Module.finrank K W.1 = k := by
          rw [← revBasis.card_flagPivots W.1, W.2,
            Finset.card_image_of_injective _ α.injective, Finset.card_univ, Fintype.card_fin]
        ⟨⟨W.1, inferInstance, hcard⟩, W.2⟩
      left_inv := fun _ ↦ Subtype.ext (Grassmannian.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  (e₁.trans (revBasis.flagCellEquiv (Finset.univ.image α))).trans
    (Equiv.arrowCongr
      (Fintype.equivFinOfCardEq
        (by rw [Fintype.card_coe]; exact StrictMono.card_echelonFreeEntries_image α.strictMono))
      (Equiv.refl K))

private noncomputable def grassmannianEquivSigmaRevFlagCell (K : Type*) [Field K] (k n : ℕ) :
    Grassmannian K k (Fin n → K) ≃
      Σ α : Fin k ↪o Fin n,
        {L : Grassmannian K k (Fin n → K) |
          ((Pi.basisFun K (Fin n)).reindex Fin.revPerm).flagPivots L.submodule =
            Finset.univ.image α} :=
  let revBasis := (Pi.basisFun K (Fin n)).reindex Fin.revPerm
  let idx (L : Grassmannian K k (Fin n → K)) : Fin k ↪o Fin n :=
    (revBasis.flagPivots L.submodule).orderEmbOfFin
      ((revBasis.card_flagPivots L.submodule).trans L.finrank_submodule)
  have hmem (L : Grassmannian K k (Fin n → K)) :
      revBasis.flagPivots L.submodule = Finset.univ.image (idx L) := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.range_orderEmbOfFin]
  { toFun := fun L ↦ ⟨idx L, ⟨L, hmem L⟩⟩
    invFun := fun p ↦ p.2.1
    left_inv := fun _ ↦ rfl
    right_inv := fun p ↦ by
      rcases p with ⟨α, ⟨L, hL⟩⟩
      have hidx : idx L = α := image_univ_orderEmbedding_inj ((hmem L).symm.trans hL)
      cases hidx
      rfl }

private theorem natCard_revFlagCell (F : Type*) [Field F] [Fintype F] {k n : ℕ}
    (α : Fin k ↪o Fin n) :
    Nat.card
        {L : Grassmannian F k (Fin n → F) |
          ((Pi.basisFun F (Fin n)).reindex Fin.revPerm).flagPivots L.submodule =
            Finset.univ.image α} =
      Fintype.card F ^ (∑ i : Fin k, ((α i : ℕ) - (i : ℕ))) := by
  rw [Nat.card_congr (flagCellGrassmannianEquiv F α), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]

/-- Over any finite field `F`, `Nat.card (Grassmannian F k (Fin n → F))` equals the Bruhat sum
of powers of `Fintype.card F` indexed by `Fin k ↪o Fin n`. -/
theorem natCard_grassmannian_eq_sum_schubertCell_pow (F : Type*) [Field F] [Fintype F]
    (k n : ℕ) :
    Nat.card (Grassmannian F k (Fin n → F)) =
      ∑ α : Fin k ↪o Fin n, Fintype.card F ^ (∑ i : Fin k, ((α i : ℕ) - (i : ℕ))) := by
  classical
  have h1 :
      Nat.card (Grassmannian F k (Fin n → F)) =
        Nat.card
          (Σ α : Fin k ↪o Fin n,
            {L : Grassmannian F k (Fin n → F) |
              ((Pi.basisFun F (Fin n)).reindex Fin.revPerm).flagPivots L.submodule =
                Finset.univ.image α}) :=
    Nat.card_congr (grassmannianEquivSigmaRevFlagCell F k n)
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, natCard_revFlagCell]

/-- **Schubert RREF cell decomposition and finite-field Grassmannian cardinality**:
over any finite field `F`, the reversed-flag Schubert cells
`C α = {L | ((Pi.basisFun F (Fin n)).reindex Fin.revPerm).flagPivots L.submodule = image α}`
(characterized on RREF matrices by `mem_flagPivots_revStdBasis_iff_rref_isLeadingEntry`) partition
`Grassmannian F k (Fin n → F)` into pairwise disjoint affine cells
`C α ≃ (Fin (∑ i, (α i - i)) → F)`, yielding both the Bruhat cell-sum formula and equality with
the Gaussian `q`-binomial coefficient `qBinom (Fintype.card F) n k`. -/
theorem schubertRREF_cellDecomposition_cardFq (F : Type*) [Field F] [Fintype F] (k n : ℕ) :
    let revBasis := (Pi.basisFun F (Fin n)).reindex Fin.revPerm
    let C : (Fin k ↪o Fin n) → Set (Grassmannian F k (Fin n → F)) :=
      fun α ↦ {L | revBasis.flagPivots L.submodule = Finset.univ.image α}
    Pairwise (fun α β : Fin k ↪o Fin n ↦ Disjoint (C α) (C β)) ∧
    (⋃ α : Fin k ↪o Fin n, C α) = Set.univ ∧
    (∀ α : Fin k ↪o Fin n,
        Nonempty (C α ≃ (Fin (∑ i : Fin k, ((α i : ℕ) - (i : ℕ))) → F))) ∧
    Nat.card (Grassmannian F k (Fin n → F)) =
      ∑ α : Fin k ↪o Fin n, Fintype.card F ^ (∑ i : Fin k, ((α i : ℕ) - (i : ℕ))) ∧
    Nat.card (Grassmannian F k (Fin n → F)) = qBinom (Fintype.card F) n k := by
  dsimp only
  refine ⟨fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hα hβ ↦
        hne (image_univ_orderEmbedding_inj (hα.symm.trans hβ)),
      Set.eq_univ_of_forall fun L ↦
        Set.mem_iUnion.mpr ⟨(grassmannianEquivSigmaRevFlagCell F k n L).1,
          (grassmannianEquivSigmaRevFlagCell F k n L).2.2⟩,
      fun α ↦ ⟨flagCellGrassmannianEquiv F α⟩,
      natCard_grassmannian_eq_sum_schubertCell_pow F k n, ?_⟩
  rw [Grassmannian.natCard_eq_qBinom, Nat.card_eq_fintype_card, Module.finrank_fin_fun]

/-- Combinatorial corollary: for any finite field `F`, the Gaussian `q`-binomial coefficient
`qBinom (Fintype.card F) n k` equals the Schubert dimension generating sum over
`Fin k ↪o Fin n`. -/
theorem qBinom_eq_sum_schubertDim_pow (F : Type*) [Field F] [Fintype F] (k n : ℕ) :
    qBinom (Fintype.card F) n k =
      ∑ α : Fin k ↪o Fin n, Fintype.card F ^ (∑ i : Fin k, ((α i : ℕ) - (i : ℕ))) := by
  have h := (schubertRREF_cellDecomposition_cardFq F k n).2.2.2
  exact h.2.symm.trans h.1

private def orderEmbPair {n : ℕ} (a b : Fin n) (hab : a < b) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a, b]
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hab)

private theorem image_univ_orderEmbPair {n : ℕ} (a b : Fin n) (hab : a < b) :
    Finset.univ.image (orderEmbPair a b hab) = ({a, b} : Finset (Fin n)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
    orderEmbPair, OrderEmbedding.coe_ofStrictMono, Finset.mem_insert, Finset.mem_singleton]
  simp [eq_comm]

private theorem natCard_revFlagCell_pair_zmod2 (a b : Fin 4) (hab : a < b) :
    Nat.card
        {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) |
          ((Pi.basisFun (ZMod 2) (Fin 4)).reindex Fin.revPerm).flagPivots L.submodule =
            ({a, b} : Finset (Fin 4))} =
      2 ^ ((a : ℕ) + ((b : ℕ) - 1)) := by
  rw [← image_univ_orderEmbPair a b hab, natCard_revFlagCell, ZMod.card, Fin.sum_univ_two]
  rfl

/-- Concrete 6-cell Schubert Bruhat decomposition witness for `Gr(2, 𝔽₂⁴)`:
the six `2`-element pivot subsets `{a, b} ⊆ Fin 4` yield explicit cell cardinalities
`1, 2, 4, 4, 8, 16`, whose sum equals `Nat.card (Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2)) = 35`. -/
theorem schubertRREF_bruhatCellSizes_zmod2_two_four :
    let revBasis := (Pi.basisFun (ZMod 2) (Fin 4)).reindex Fin.revPerm
    let cellCard (a b : Fin 4) : ℕ :=
      Nat.card {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) |
        revBasis.flagPivots L.submodule = ({a, b} : Finset (Fin 4))}
    cellCard 0 1 = 1 ∧ cellCard 0 2 = 2 ∧ cellCard 0 3 = 4 ∧
      cellCard 1 2 = 4 ∧ cellCard 1 3 = 8 ∧ cellCard 2 3 = 16 ∧
      cellCard 0 1 + cellCard 0 2 + cellCard 0 3 +
        cellCard 1 2 + cellCard 1 3 + cellCard 2 3 =
      Nat.card (Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2)) := by
  dsimp only
  have h01 : Nat.card {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) |
      ((Pi.basisFun (ZMod 2) (Fin 4)).reindex Fin.revPerm).flagPivots L.submodule = {0, 1}} = 1 :=
    (natCard_revFlagCell_pair_zmod2 0 1 (by decide)).trans (by decide)
  have h02 : Nat.card {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) |
      ((Pi.basisFun (ZMod 2) (Fin 4)).reindex Fin.revPerm).flagPivots L.submodule = {0, 2}} = 2 :=
    (natCard_revFlagCell_pair_zmod2 0 2 (by decide)).trans (by decide)
  have h03 : Nat.card {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) |
      ((Pi.basisFun (ZMod 2) (Fin 4)).reindex Fin.revPerm).flagPivots L.submodule = {0, 3}} = 4 :=
    (natCard_revFlagCell_pair_zmod2 0 3 (by decide)).trans (by decide)
  have h12 : Nat.card {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) |
      ((Pi.basisFun (ZMod 2) (Fin 4)).reindex Fin.revPerm).flagPivots L.submodule = {1, 2}} = 4 :=
    (natCard_revFlagCell_pair_zmod2 1 2 (by decide)).trans (by decide)
  have h13 : Nat.card {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) |
      ((Pi.basisFun (ZMod 2) (Fin 4)).reindex Fin.revPerm).flagPivots L.submodule = {1, 3}} = 8 :=
    (natCard_revFlagCell_pair_zmod2 1 3 (by decide)).trans (by decide)
  have h23 : Nat.card {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) |
      ((Pi.basisFun (ZMod 2) (Fin 4)).reindex Fin.revPerm).flagPivots L.submodule = {2, 3}} = 16 :=
    (natCard_revFlagCell_pair_zmod2 2 3 (by decide)).trans (by decide)
  refine ⟨h01, h02, h03, h12, h13, h23, ?_⟩
  rw [h01, h02, h03, h12, h13, h23, Grassmannian.natCard_two_fin_four_zmod_two]

end SchubertRREFCells

end LinearAlgebra.RadonPluckerIngleton

end
