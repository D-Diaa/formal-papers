/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Compact.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Fundamental Theorem of Weingarten Calculus

This module establishes the abstract Hilbert-space and matrix-theoretic foundations of the
Weingarten calculus on compact topological groups.

Given a compact topological group $G$ equipped with normalized Haar probability measure
$\mathrm{haarProb}\,G$, a continuous unitary matrix representation
$U : G \to \mathrm{U}(N)$, and multi-indices $i, j : \mathrm{Fin}\,d \to \mathrm{Fin}\,N$, the
$d$-fold Weingarten integral is
$$
\mathrm{Wg}(U, d; i, j)
  = \int_G \prod_{x=1}^d U(g)_{i_x, j_x} \, \mathrm{d}\mu_G(g).
$$
Acting on $(\mathbb{C}^N)^{\otimes d} \cong \ell^2(\mathrm{Fin}\,d \to \mathrm{Fin}\,N)$ via the
$d$-fold Kronecker tensor power representation $\pi^{\otimes d}$, the Haar average operator
$P = \int_G \pi^{\otimes d}(g)\,\mathrm{d}\mu_G(g)$ is the orthogonal projection onto the
invariant subspace $V^G$, and $\mathrm{Wg}(U, d; i, j) = \langle e_i, P e_j \rangle$.

Choosing any finite basis $\{a_x\}_{x \in \iota}$ of the invariant subspace $V^G$, the Gram matrix
$G_{x, y} = \langle a_x, a_y \rangle$ is invertible, and its inverse $W = G^{-1}$ is the Weingarten
matrix with respect to $\{a_x\}$. Comparing the two expressions for the orthogonal projection onto
$V^G$ yields the matrix factorization $P = A W A^*$ and the Fundamental Theorem of Weingarten
Calculus:
$$
\mathrm{Wg}(U, d; i, j)
  = \sum_{x, y \in \iota} A_{i, x} \, W_{x, y} \, \overline{A_{j, y}},
  \qquad A_{i, x} = \langle e_i, a_x \rangle.
$$

## Main declarations

* `Weingarten.integral_haarProb_of_finite`: finite-group specialization of normalized Haar
  integration to the normalized group average $|G|^{-1} \sum_{g \in G} f(g)$.
* `Weingarten.weingartenIntegral` and `Weingarten.hilbertWeingartenIntegral`: the $d$-fold
  Weingarten integral for unitary matrix representations and for finite-dimensional unitary
  Hilbert-space representations, identified via
  `Weingarten.hilbertWeingartenIntegral_eq_weingartenIntegral`.
* `Weingarten.kroneckerPowerMatrix` and `Weingarten.tensorPowerMatrixRep`: the $d$-fold Kronecker
  power representation on `EuclideanSpace ℂ (Fin d → Fin N)`, with unitarity and continuity proofs.
* `Weingarten.weingartenHaarProjector`: the Haar-averaged orthogonal projection onto the invariant
  subspace, with `Weingarten.weingartenIntegral_eq_inner_haarProjector`,
  `Weingarten.isSelfAdjoint_weingartenHaarProjector`, `Weingarten.range_weingartenHaarProjector`,
  and `Weingarten.weingartenHaarProjector_eq_starProjection`.
* `Weingarten.invariantCoordMatrix`, `Weingarten.invariantGramMatrix`,
  `Weingarten.weingartenMatrixOfBasis`, `Weingarten.weingartenIntegralMatrix_eq_mul`, and
  `Weingarten.weingartenIntegral_eq_sum_weingartenMatrix`: the coordinate matrix $A$, invertibility
  of the Gram matrix $G = A^* A$, the Weingarten matrix $W = G^{-1}$, and the Fundamental Theorem
  of Weingarten Calculus.
-/

open MeasureTheory TauCeti
open scoped InnerProductSpace Matrix

namespace Weingarten

/-! ### Normalized Haar Integration on Finite Discrete Groups -/

section FiniteHaar

/-- On a finite discrete group `G`, the integral against normalized Haar probability measure
equals the normalized finite sum `|G|⁻¹ • ∑ g : G, f g`. -/
public theorem integral_haarProb_of_finite {G V : Type*} [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (f : G → V) :
    ∫ g : G, f g ∂(haarProb G) = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, f g := by
  rw [integral_haarProb G f, Nat.card_eq_fintype_card]

end FiniteHaar

/-! ### Weingarten Integrals on Compact Groups -/

section WeingartenIntegral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The `d`-fold Weingarten integral of a unitary matrix representation
`U : G →* Matrix.unitaryGroup (Fin N) ℂ` at multi-indices `i j : Fin d → Fin N`, defined as the
normalized Haar integral of `∏ x : Fin d, (U g) (i x) (j x)`. -/
@[expose] public noncomputable def weingartenIntegral {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (d : ℕ) (i j : Fin d → Fin N) : ℂ :=
  ∫ g : G, ∏ x : Fin d, (U g : Matrix (Fin N) (Fin N) ℂ) (i x) (j x) ∂(haarProb G)

/-- Definitional unfolding of `weingartenIntegral`. -/
public theorem weingartenIntegral_def {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (d : ℕ) (i j : Fin d → Fin N) :
    weingartenIntegral U d i j =
      ∫ g : G, ∏ x : Fin d, (U g : Matrix (Fin N) (Fin N) ℂ) (i x) (j x) ∂(haarProb G) :=
  rfl

/-- The `d`-fold Weingarten integral of a continuous representation `π` on a finite-dimensional
complex inner product space `H` in an orthonormal basis `e : OrthonormalBasis (Fin N) ℂ H`. -/
@[expose] public noncomputable def hilbertWeingartenIntegral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (π : ContRepresentation ℂ G H) (e : OrthonormalBasis (Fin N) ℂ H)
    (d : ℕ) (i j : Fin d → Fin N) : ℂ :=
  ∫ g : G, ∏ x : Fin d, ⟪e (i x), π g (e (j x))⟫_ℂ ∂(haarProb G)

/-- Definitional unfolding of `hilbertWeingartenIntegral`. -/
public theorem hilbertWeingartenIntegral_def
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (π : ContRepresentation ℂ G H) (e : OrthonormalBasis (Fin N) ℂ H)
    (d : ℕ) (i j : Fin d → Fin N) :
    hilbertWeingartenIntegral π e d i j =
      ∫ g : G, ∏ x : Fin d, ⟪e (i x), π g (e (j x))⟫_ℂ ∂(haarProb G) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The unitary matrix representation `G →* Matrix.unitaryGroup (Fin N) ℂ` induced by a unitary
representation `π : ContRepresentation ℂ G H` in an orthonormal basis `e` via `e.repr`. -/
@[expose] public noncomputable def unitaryMatrixHomOfBasis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (π : ContRepresentation ℂ G H) (hunit : ContRepresentation.IsUnitary π)
    (e : OrthonormalBasis (Fin N) ℂ H) : G →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun g :=
    ⟨Matrix.of fun a b ↦ e.repr (π g (e b)) a, by
      rw [Matrix.mem_unitaryGroup_iff']
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.of_apply, OrthonormalBasis.repr_apply_apply, RCLike.star_def, Matrix.one_apply]
      have hinner :
          ∑ k : Fin N, starRingEnd ℂ ⟪e k, π g (e a)⟫_ℂ * ⟪e k, π g (e b)⟫_ℂ =
            ⟪π g (e a), π g (e b)⟫_ℂ := by
        simpa [mul_comm] using (e.sum_inner_mul_inner (π g (e a)) (π g (e b)))
      rw [hinner, hunit.inner_map_map g (e a) (e b), orthonormal_iff_ite.mp e.orthonormal a b]⟩
  map_one' := by
    refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
    simp [Matrix.one_apply]
  map_mul' g h := by
    refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.of_apply,
      OrthonormalBasis.repr_apply_apply, map_mul, mul_apply_eq_comp]
    have hexp := e.sum_repr (π h (e b))
    have hact : π g (π h (e b)) = ∑ k : Fin N, e.repr (π h (e b)) k • π g (e k) := by
      conv_lhs => rw [← hexp]
      simp [map_sum, map_smul]
    rw [hact, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, OrthonormalBasis.repr_apply_apply, mul_comm]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Entry evaluation of `unitaryMatrixHomOfBasis` in terms of `e.repr`. -/
@[simp]
public theorem unitaryMatrixHomOfBasis_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (π : ContRepresentation ℂ G H) (hunit : ContRepresentation.IsUnitary π)
    (e : OrthonormalBasis (Fin N) ℂ H) (g : G) (a b : Fin N) :
    (unitaryMatrixHomOfBasis π hunit e g : Matrix (Fin N) (Fin N) ℂ) a b =
      e.repr (π g (e b)) a := by
  simp [unitaryMatrixHomOfBasis]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- If `π` is continuous, the induced unitary matrix representation `unitaryMatrixHomOfBasis` is
continuous. -/
public theorem continuous_unitaryMatrixHomOfBasis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (π : ContRepresentation ℂ G H) (hπ : Continuous π)
    (hunit : ContRepresentation.IsUnitary π) (e : OrthonormalBasis (Fin N) ℂ H) :
    Continuous (unitaryMatrixHomOfBasis π hunit e) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp only [Matrix.of_apply, OrthonormalBasis.repr_apply_apply]
  have horb : Continuous fun g : G ↦ π g (e b) :=
    (ContinuousLinearMap.apply ℂ H (e b)).continuous.comp hπ
  exact continuous_const.inner horb

/-- The abstract Hilbert-space Weingarten integral in an orthonormal basis `e` equals the matrix
Weingarten integral of the induced unitary matrix homomorphism `unitaryMatrixHomOfBasis`. -/
public theorem hilbertWeingartenIntegral_eq_weingartenIntegral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (π : ContRepresentation ℂ G H) (hunit : ContRepresentation.IsUnitary π)
    (e : OrthonormalBasis (Fin N) ℂ H) (d : ℕ) (i j : Fin d → Fin N) :
    hilbertWeingartenIntegral π e d i j =
      weingartenIntegral (unitaryMatrixHomOfBasis π hunit e) d i j := by
  simp only [hilbertWeingartenIntegral_def, weingartenIntegral_def,
    unitaryMatrixHomOfBasis_apply, OrthonormalBasis.repr_apply_apply]

end WeingartenIntegral

/-! ### Kronecker Tensor Power Representation -/

section TensorPowerRep

/-- The `d`-fold Kronecker tensor power matrix `M(A)_{i, j} = ∏ x : Fin d, A (i x) (j x)` acting on
multi-indices `Fin d → Fin N`. -/
@[expose] public def kroneckerPowerMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (d : ℕ) :
    Matrix (Fin d → Fin N) (Fin d → Fin N) ℂ :=
  Matrix.of fun i j ↦ ∏ x : Fin d, A (i x) (j x)

/-- Entry evaluation of `kroneckerPowerMatrix`. -/
@[simp]
public theorem kroneckerPowerMatrix_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (d : ℕ)
    (i j : Fin d → Fin N) :
    kroneckerPowerMatrix A d i j = ∏ x : Fin d, A (i x) (j x) :=
  rfl

/-- The Kronecker tensor power of the identity matrix is the identity matrix. -/
@[simp]
public theorem kroneckerPowerMatrix_one (N d : ℕ) :
    kroneckerPowerMatrix (1 : Matrix (Fin N) (Fin N) ℂ) d = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hij
    simp only [kroneckerPowerMatrix_apply, Matrix.one_apply, hij, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

/-- The Kronecker tensor power is multiplicative in the matrix argument. -/
public theorem kroneckerPowerMatrix_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (d : ℕ) :
    kroneckerPowerMatrix (A * B) d = kroneckerPowerMatrix A d * kroneckerPowerMatrix B d := by
  ext i j
  simp only [kroneckerPowerMatrix_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Taking the conjugate transpose commutes with forming the Kronecker tensor power. -/
public theorem kroneckerPowerMatrix_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (d : ℕ) :
    kroneckerPowerMatrix Aᴴ d = (kroneckerPowerMatrix A d)ᴴ := by
  ext i j
  simp only [kroneckerPowerMatrix_apply, Matrix.conjTranspose_apply, star_prod]

/-- The Kronecker tensor power of a unitary matrix is unitary. -/
public theorem kroneckerPowerMatrix_mem_unitaryGroup {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin N) ℂ) (d : ℕ) :
    kroneckerPowerMatrix A d ∈ Matrix.unitaryGroup (Fin d → Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hA ⊢
  rw [Matrix.star_eq_conjTranspose] at hA ⊢
  rw [← kroneckerPowerMatrix_conjTranspose, ← kroneckerPowerMatrix_mul, hA,
    kroneckerPowerMatrix_one]

/-- The `d`-fold Kronecker tensor power representation of `G` on `EuclideanSpace ℂ (Fin d → Fin N)`
induced by a unitary matrix representation `U : G →* Matrix.unitaryGroup (Fin N) ℂ`. -/
@[expose] public noncomputable def tensorPowerMatrixRep {G : Type*} [Group G] {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (d : ℕ) :
    ContRepresentation ℂ G (EuclideanSpace ℂ (Fin d → Fin N)) :=
  .ofMonoidHom
    { toFun g := Matrix.toEuclideanCLM (n := Fin d → Fin N) (𝕜 := ℂ)
        (kroneckerPowerMatrix (U g : Matrix (Fin N) (Fin N) ℂ) d)
      map_one' := by simp
      map_mul' g h := by
        simp [kroneckerPowerMatrix_mul, map_mul, ContinuousLinearMap.mul_def] }

/-- Action operator of `tensorPowerMatrixRep` at `g : G`. -/
@[simp]
public theorem tensorPowerMatrixRep_apply {G : Type*} [Group G] {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (d : ℕ) (g : G) :
    tensorPowerMatrixRep U d g =
      Matrix.toEuclideanCLM (n := Fin d → Fin N) (𝕜 := ℂ)
        (kroneckerPowerMatrix (U g : Matrix (Fin N) (Fin N) ℂ) d) :=
  rfl

/-- Matrix entry of `tensorPowerMatrixRep U d g` in the standard orthonormal basis
`EuclideanSpace.single · 1`. -/
public theorem inner_single_tensorPowerMatrixRep_single {G : Type*} [Group G] {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (d : ℕ) (g : G) (i j : Fin d → Fin N) :
    ⟪EuclideanSpace.single i 1, tensorPowerMatrixRep U d g (EuclideanSpace.single j 1)⟫_ℂ =
      ∏ x : Fin d, (U g : Matrix (Fin N) (Fin N) ℂ) (i x) (j x) := by
  have hsingle : (EuclideanSpace.single j (1 : ℂ)) =
      WithLp.toLp 2 (Pi.single j (1 : ℂ)) := rfl
  have hinner : ⟪EuclideanSpace.single i (1 : ℂ),
      WithLp.toLp 2 (kroneckerPowerMatrix (U g : Matrix (Fin N) (Fin N) ℂ) d *ᵥ
        Pi.single j (1 : ℂ))⟫_ℂ =
      (kroneckerPowerMatrix (U g : Matrix (Fin N) (Fin N) ℂ) d *ᵥ Pi.single j (1 : ℂ)) i := by
    simpa [EuclideanSpace.basisFun_apply] using
      EuclideanSpace.basisFun_inner (𝕜 := ℂ) (ι := Fin d → Fin N)
        (WithLp.toLp 2 (kroneckerPowerMatrix (U g : Matrix (Fin N) (Fin N) ℂ) d *ᵥ
          Pi.single j (1 : ℂ))) i
  rw [tensorPowerMatrixRep_apply, hsingle, Matrix.toEuclideanCLM_toLp, hinner,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    kroneckerPowerMatrix_apply]

/-- The `d`-fold Kronecker tensor power representation `tensorPowerMatrixRep` is unitary. -/
public theorem isUnitary_tensorPowerMatrixRep {G : Type*} [Group G] {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (d : ℕ) :
    ContRepresentation.IsUnitary (tensorPowerMatrixRep U d) := by
  rw [ContRepresentation.isUnitary_iff_mem_unitary]
  intro g
  have hmem : kroneckerPowerMatrix (U g : Matrix (Fin N) (Fin N) ℂ) d ∈
      unitary (Matrix (Fin d → Fin N) (Fin d → Fin N) ℂ) :=
    kroneckerPowerMatrix_mem_unitaryGroup (U g).2 d
  rw [Unitary.mem_iff] at hmem ⊢
  rw [tensorPowerMatrixRep_apply, ← map_star, ← map_mul, hmem.1, map_one,
    ← map_mul, hmem.2, map_one]
  exact ⟨rfl, rfl⟩

/-- If `U` is continuous, then `tensorPowerMatrixRep U d` is continuous. -/
public theorem continuous_tensorPowerMatrixRep {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (hU : Continuous U) (d : ℕ) :
    Continuous (tensorPowerMatrixRep U d) := by
  have hval : Continuous fun g : G ↦ (U g : Matrix (Fin N) (Fin N) ℂ) :=
    continuous_subtype_val.comp hU
  have hkron : Continuous fun g : G ↦
      kroneckerPowerMatrix (U g : Matrix (Fin N) (Fin N) ℂ) d := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [kroneckerPowerMatrix_apply]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert x s hx ih =>
      simp only [Finset.prod_insert hx]
      exact ((continuous_apply_apply (i x) (j x)).comp hval).mul ih
  exact ((Matrix.toEuclideanCLM (n := Fin d → Fin N) (𝕜 := ℂ) :
    Matrix (Fin d → Fin N) (Fin d → Fin N) ℂ →ₗ[ℂ]
      EuclideanSpace ℂ (Fin d → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin d → Fin N))
    |>.continuous_of_finiteDimensional).comp hkron

end TensorPowerRep

/-! ### Haar Averaging Projector onto Tensor-Power Invariants -/

section HaarProjector

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The Haar average operator `∫ g, π^{\otimes d}(g) ∂(haarProb G)` on
`EuclideanSpace ℂ (Fin d → Fin N)`, which projects orthogonally onto the invariants of
`tensorPowerMatrixRep U d`. -/
@[expose] public noncomputable def weingartenHaarProjector {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (hU : Continuous U) (d : ℕ) :
    EuclideanSpace ℂ (Fin d → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin d → Fin N) :=
  (tensorPowerMatrixRep U d).haarAverageMap (continuous_tensorPowerMatrixRep U hU d)

/-- The Weingarten integral is the `(i, j)` matrix entry of `weingartenHaarProjector` in the
standard orthonormal basis. -/
public theorem weingartenIntegral_eq_inner_haarProjector {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (hU : Continuous U) (d : ℕ)
    (i j : Fin d → Fin N) :
    weingartenIntegral U d i j =
      ⟪EuclideanSpace.single i 1,
        weingartenHaarProjector U hU d (EuclideanSpace.single j 1)⟫_ℂ := by
  have horb : Continuous fun g : G ↦
      tensorPowerMatrixRep U d g (EuclideanSpace.single j 1) :=
    ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin d → Fin N))
      (EuclideanSpace.single j 1)).continuous).comp (continuous_tensorPowerMatrixRep U hU d)
  have hint : Integrable
      (fun g : G ↦ tensorPowerMatrixRep U d g (EuclideanSpace.single j 1)) (haarProb G) :=
    horb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [weingartenHaarProjector, ContRepresentation.haarAverageMap_apply]
  have hcomm : ⟪EuclideanSpace.single i 1,
      ∫ g : G, tensorPowerMatrixRep U d g (EuclideanSpace.single j 1) ∂(haarProb G)⟫_ℂ =
      ∫ g : G, ⟪EuclideanSpace.single i 1,
        tensorPowerMatrixRep U d g (EuclideanSpace.single j 1)⟫_ℂ ∂(haarProb G) :=
    ((innerSL ℂ (EuclideanSpace.single i (1 : ℂ))).integral_comp_comm hint).symm
  rw [hcomm, weingartenIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  exact (inner_single_tensorPowerMatrixRep_single U d g i j).symm

/-- `weingartenHaarProjector` is self-adjoint (`P† = P`). -/
public theorem isSelfAdjoint_weingartenHaarProjector {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (hU : Continuous U) (d : ℕ) :
    IsSelfAdjoint (weingartenHaarProjector U hU d) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  have horb (u : EuclideanSpace ℂ (Fin d → Fin N)) :
      Integrable (fun g : G ↦ tensorPowerMatrixRep U d g u) (haarProb G) :=
    (((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin d → Fin N)) u).continuous).comp
      (continuous_tensorPowerMatrixRep U hU d)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hinner (x u : EuclideanSpace ℂ (Fin d → Fin N)) :
      ⟪x, weingartenHaarProjector U hU d u⟫_ℂ =
        ∫ g : G, ⟪x, tensorPowerMatrixRep U d g u⟫_ℂ ∂(haarProb G) := by
    rw [weingartenHaarProjector, ContRepresentation.haarAverageMap_apply]
    exact ((innerSL ℂ x).integral_comp_comm (horb u)).symm
  change ⟪weingartenHaarProjector U hU d v, w⟫_ℂ = ⟪v, weingartenHaarProjector U hU d w⟫_ℂ
  rw [← inner_conj_symm, hinner w v, ← integral_conj]
  have hunit := isUnitary_tensorPowerMatrixRep U d
  have hpt : (fun g : G ↦ starRingEnd ℂ ⟪w, tensorPowerMatrixRep U d g v⟫_ℂ) =
      fun g : G ↦ ⟪v, tensorPowerMatrixRep U d g⁻¹ w⟫_ℂ := by
    ext g
    rw [hunit.inner_map_right g w v, inner_conj_symm]
  rw [hpt, integral_inv_eq_self (fun g : G ↦ ⟪v, tensorPowerMatrixRep U d g w⟫_ℂ) (haarProb G),
    ← hinner v w]

/-- `weingartenHaarProjector` is idempotent (`P ∘ P = P`). -/
@[simp]
public theorem weingartenHaarProjector_comp_self {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (hU : Continuous U) (d : ℕ) :
    (weingartenHaarProjector U hU d).comp (weingartenHaarProjector U hU d) =
      weingartenHaarProjector U hU d :=
  (tensorPowerMatrixRep U d).haarAverageMap_comp_self (continuous_tensorPowerMatrixRep U hU d)

/-- The range of `weingartenHaarProjector` is the invariant subspace
`(tensorPowerMatrixRep U d).invariants`. -/
@[simp]
public theorem range_weingartenHaarProjector {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (hU : Continuous U) (d : ℕ) :
    LinearMap.range (weingartenHaarProjector U hU d :
      EuclideanSpace ℂ (Fin d → Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin d → Fin N)) =
      (tensorPowerMatrixRep U d).invariants :=
  (tensorPowerMatrixRep U d).range_haarAverageMap (continuous_tensorPowerMatrixRep U hU d)

/-- `weingartenHaarProjector` coincides with the orthogonal projection `Submodule.starProjection`
onto `(tensorPowerMatrixRep U d).invariants`. -/
public theorem weingartenHaarProjector_eq_starProjection {N : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin N) ℂ) (hU : Continuous U) (d : ℕ) :
    weingartenHaarProjector U hU d = (tensorPowerMatrixRep U d).invariants.starProjection := by
  ext v
  have hmem : weingartenHaarProjector U hU d v ∈ (tensorPowerMatrixRep U d).invariants :=
    (tensorPowerMatrixRep U d).haarAverageMap_invariant (continuous_tensorPowerMatrixRep U hU d) v
  have horth : v - weingartenHaarProjector U hU d v ∈ ((tensorPowerMatrixRep U d).invariants)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hfix : weingartenHaarProjector U hU d u = u :=
      (tensorPowerMatrixRep U d).haarAverageMap_id (continuous_tensorPowerMatrixRep U hU d) hu
    have hsym : ∀ x y : EuclideanSpace ℂ (Fin d → Fin N),
        ⟪weingartenHaarProjector U hU d x, y⟫_ℂ = ⟪x, weingartenHaarProjector U hU d y⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_weingartenHaarProjector U hU d))
    calc ⟪u, v - weingartenHaarProjector U hU d v⟫_ℂ
        = ⟪weingartenHaarProjector U hU d u, v⟫_ℂ -
            ⟪u, weingartenHaarProjector U hU d v⟫_ℂ := by rw [hfix, inner_sub_right]
      _ = ⟪u, weingartenHaarProjector U hU d v⟫_ℂ -
            ⟪u, weingartenHaarProjector U hU d v⟫_ℂ := by rw [hsym u v]
      _ = 0 := sub_self _
  exact congrFun (congrArg WithLp.ofLp
    (Submodule.eq_starProjection_of_mem_orthogonal hmem horth).symm) _

end HaarProjector

/-! ### Basis of Invariants, Gram Matrix, and Fundamental Theorem of Weingarten Calculus -/

section FundamentalTheorem

variable {G : Type*} [Group G] {N d : ℕ} {U : G →* Matrix.unitaryGroup (Fin N) ℂ}
  {ι : Type*}

/-- The coordinate matrix `A` of a family `a : ι → (tensorPowerMatrixRep U d).invariants` in the
standard orthonormal basis of `EuclideanSpace ℂ (Fin d → Fin N)`, with entries
`A_{i, x} = ⟪EuclideanSpace.single i 1, a x⟫_ℂ`. -/
@[expose] public noncomputable def invariantCoordMatrix
    (a : ι → (tensorPowerMatrixRep U d).invariants) :
    Matrix (Fin d → Fin N) ι ℂ :=
  Matrix.of fun i x ↦ ⟪EuclideanSpace.single i 1, (a x : EuclideanSpace ℂ (Fin d → Fin N))⟫_ℂ

/-- Entry evaluation of `invariantCoordMatrix`. -/
@[simp]
public theorem invariantCoordMatrix_apply
    (a : ι → (tensorPowerMatrixRep U d).invariants) (i : Fin d → Fin N) (x : ι) :
    invariantCoordMatrix a i x =
      ⟪EuclideanSpace.single i 1, (a x : EuclideanSpace ℂ (Fin d → Fin N))⟫_ℂ :=
  rfl

/-- The `(i, x)` entry of `invariantCoordMatrix a` is the `i`-th coordinate of `a x`. -/
public theorem invariantCoordMatrix_eq_coord
    (a : ι → (tensorPowerMatrixRep U d).invariants) (i : Fin d → Fin N) (x : ι) :
    invariantCoordMatrix a i x = (a x : EuclideanSpace ℂ (Fin d → Fin N)) i := by
  simpa [EuclideanSpace.basisFun_apply] using
    EuclideanSpace.basisFun_inner (𝕜 := ℂ) (ι := Fin d → Fin N)
      (a x : EuclideanSpace ℂ (Fin d → Fin N)) i

/-- The Gram matrix `G_{x, y} = ⟪a x, a y⟫_ℂ` of a family of invariant vectors
`a : ι → (tensorPowerMatrixRep U d).invariants`. -/
@[expose] public noncomputable def invariantGramMatrix
    (a : ι → (tensorPowerMatrixRep U d).invariants) : Matrix ι ι ℂ :=
  Matrix.of fun x y ↦
    ⟪(a x : EuclideanSpace ℂ (Fin d → Fin N)), (a y : EuclideanSpace ℂ (Fin d → Fin N))⟫_ℂ

/-- Entry evaluation of `invariantGramMatrix`. -/
@[simp]
public theorem invariantGramMatrix_apply
    (a : ι → (tensorPowerMatrixRep U d).invariants) (x y : ι) :
    invariantGramMatrix a x y =
      ⟪(a x : EuclideanSpace ℂ (Fin d → Fin N)), (a y : EuclideanSpace ℂ (Fin d → Fin N))⟫_ℂ :=
  rfl

/-- `invariantGramMatrix a` is Hermitian. -/
public theorem isHermitian_invariantGramMatrix
    (a : ι → (tensorPowerMatrixRep U d).invariants) :
    (invariantGramMatrix a).IsHermitian := by
  ext x y
  simp [Matrix.conjTranspose_apply, inner_conj_symm]

/-- The Gram matrix factors as `Aᴴ * A` in terms of the coordinate matrix
`A = invariantCoordMatrix a`. -/
public theorem conjTranspose_mul_invariantCoordMatrix_eq_gramMatrix
    (a : ι → (tensorPowerMatrixRep U d).invariants) :
    (invariantCoordMatrix a)ᴴ * invariantCoordMatrix a = invariantGramMatrix a := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, invariantCoordMatrix_eq_coord,
    invariantGramMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]

section FiniteBasis

variable [Fintype ι] [DecidableEq ι]

/-- If `a : ι → (tensorPowerMatrixRep U d).invariants` is linearly independent, then its Gram matrix
`invariantGramMatrix a` is invertible (`IsUnit`). -/
public theorem isUnit_invariantGramMatrix
    {a : ι → (tensorPowerMatrixRep U d).invariants} (hli : LinearIndependent ℂ a) :
    IsUnit (invariantGramMatrix a) := by
  have hli_amb : LinearIndependent ℂ fun x : ι ↦ (a x : EuclideanSpace ℂ (Fin d → Fin N)) :=
    hli.map' (tensorPowerMatrixRep U d).invariants.subtype (Submodule.ker_subtype _)
  have hdet : (invariantGramMatrix a).det ≠ 0 := by
    change (Matrix.gram ℂ fun x : ι ↦ (a x : EuclideanSpace ℂ (Fin d → Fin N))).det ≠ 0
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli_amb
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- The Weingarten matrix `W = G⁻¹` associated to a family of invariant vectors `a`, defined as
the matrix inverse of `invariantGramMatrix a`. -/
@[expose] public noncomputable def weingartenMatrixOfBasis
    (a : ι → (tensorPowerMatrixRep U d).invariants) : Matrix ι ι ℂ :=
  (invariantGramMatrix a)⁻¹

/-- Definitional unfolding of `weingartenMatrixOfBasis`. -/
public theorem weingartenMatrixOfBasis_def
    (a : ι → (tensorPowerMatrixRep U d).invariants) :
    weingartenMatrixOfBasis a = (invariantGramMatrix a)⁻¹ :=
  rfl

/-- For a linearly independent family `a`,
`invariantGramMatrix a * weingartenMatrixOfBasis a = 1`. -/
public theorem invariantGramMatrix_mul_weingartenMatrixOfBasis
    {a : ι → (tensorPowerMatrixRep U d).invariants} (hli : LinearIndependent ℂ a) :
    invariantGramMatrix a * weingartenMatrixOfBasis a = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_invariantGramMatrix hli))

/-- For a linearly independent family `a`,
`weingartenMatrixOfBasis a * invariantGramMatrix a = 1`. -/
public theorem weingartenMatrixOfBasis_mul_invariantGramMatrix
    {a : ι → (tensorPowerMatrixRep U d).invariants} (hli : LinearIndependent ℂ a) :
    weingartenMatrixOfBasis a * invariantGramMatrix a = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_invariantGramMatrix hli))

/-- The Weingarten matrix `weingartenMatrixOfBasis a` is Hermitian. -/
public theorem isHermitian_weingartenMatrixOfBasis
    (a : ι → (tensorPowerMatrixRep U d).invariants) :
    (weingartenMatrixOfBasis a).IsHermitian := by
  rw [weingartenMatrixOfBasis_def, Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv,
    (isHermitian_invariantGramMatrix a).eq]

private theorem toEuclideanCLM_factorization_apply
    (a : ι → (tensorPowerMatrixRep U d).invariants)
    (v : EuclideanSpace ℂ (Fin d → Fin N)) :
    Matrix.toEuclideanCLM (n := Fin d → Fin N) (𝕜 := ℂ)
      (invariantCoordMatrix a * weingartenMatrixOfBasis a * (invariantCoordMatrix a)ᴴ) v =
      ∑ x : ι, (∑ y : ι, weingartenMatrixOfBasis a x y *
        ⟪(a y : EuclideanSpace ℂ (Fin d → Fin N)), v⟫_ℂ) •
          (a x : EuclideanSpace ℂ (Fin d → Fin N)) := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, invariantCoordMatrix_eq_coord,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply]
  have h1 : ∀ j : Fin d → Fin N,
      (∑ y : ι, (∑ x : ι, (a x : EuclideanSpace ℂ (Fin d → Fin N)) i *
        weingartenMatrixOfBasis a x y) * star ((a y : EuclideanSpace ℂ (Fin d → Fin N)) j)) * v j =
      ∑ x : ι, (a x : EuclideanSpace ℂ (Fin d → Fin N)) i *
        ∑ y : ι, weingartenMatrixOfBasis a x y *
          (v j * star ((a y : EuclideanSpace ℂ (Fin d → Fin N)) j)) := by
    intro j
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [← Finset.mul_sum, RCLike.star_def]

/-- Given any basis `a : ι → (tensorPowerMatrixRep U d).invariants` of the invariant subspace,
the matrix `A * W * Aᴴ` acts on `EuclideanSpace ℂ (Fin d → Fin N)` as `weingartenHaarProjector`. -/
public theorem toEuclideanCLM_weingartenFactorization_eq_projector
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hU : Continuous U) {a : ι → (tensorPowerMatrixRep U d).invariants}
    (hli : LinearIndependent ℂ a) (hspan : Submodule.span ℂ (Set.range a) = ⊤) :
    Matrix.toEuclideanCLM (n := Fin d → Fin N) (𝕜 := ℂ)
      (invariantCoordMatrix a * weingartenMatrixOfBasis a * (invariantCoordMatrix a)ᴴ) =
      weingartenHaarProjector U hU d := by
  let Q := Matrix.toEuclideanCLM (n := Fin d → Fin N) (𝕜 := ℂ)
    (invariantCoordMatrix a * weingartenMatrixOfBasis a * (invariantCoordMatrix a)ᴴ)
  let P := weingartenHaarProjector U hU d
  have hQ_basis : ∀ z : ι, Q (a z : EuclideanSpace ℂ (Fin d → Fin N)) =
      (a z : EuclideanSpace ℂ (Fin d → Fin N)) := by
    intro z
    rw [toEuclideanCLM_factorization_apply]
    have hcoeff : ∀ x : ι,
        (∑ y : ι, weingartenMatrixOfBasis a x y *
          ⟪(a y : EuclideanSpace ℂ (Fin d → Fin N)),
            (a z : EuclideanSpace ℂ (Fin d → Fin N))⟫_ℂ) =
          if x = z then (1 : ℂ) else 0 := by
      intro x
      have hmul := congrFun (congrFun (weingartenMatrixOfBasis_mul_invariantGramMatrix hli) x) z
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    simp_rw [hcoeff, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hQ_inv' : ∀ w' : (tensorPowerMatrixRep U d).invariants,
      Q (w' : EuclideanSpace ℂ (Fin d → Fin N)) = (w' : EuclideanSpace ℂ (Fin d → Fin N)) := by
    intro w'
    have hw' : w' ∈ Submodule.span ℂ (Set.range a) := by
      rw [hspan]
      trivial
    induction hw' using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨z, rfl⟩ := hu
      exact hQ_basis z
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      change Q ((u₁ : EuclideanSpace ℂ (Fin d → Fin N)) + (u₂ : EuclideanSpace ℂ (Fin d → Fin N))) =
        (u₁ : EuclideanSpace ℂ (Fin d → Fin N)) + (u₂ : EuclideanSpace ℂ (Fin d → Fin N))
      rw [map_add, ih₁, ih₂]
    | smul c u _ ih =>
      change Q (c • (u : EuclideanSpace ℂ (Fin d → Fin N))) =
        c • (u : EuclideanSpace ℂ (Fin d → Fin N))
      rw [map_smul, ih]
  have hQ_inv : ∀ w ∈ (tensorPowerMatrixRep U d).invariants, Q w = w :=
    fun w hw ↦ hQ_inv' ⟨w, hw⟩
  have hQ_orth : ∀ u ∈ ((tensorPowerMatrixRep U d).invariants)ᗮ, Q u = 0 := by
    intro u hu
    rw [toEuclideanCLM_factorization_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hinner : ∀ y : ι, ⟪(a y : EuclideanSpace ℂ (Fin d → Fin N)), u⟫_ℂ = 0 :=
      fun y ↦ Submodule.inner_right_of_mem_orthogonal (a y).2 hu
    simp [hinner]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv_mem : P v ∈ (tensorPowerMatrixRep U d).invariants :=
    (tensorPowerMatrixRep U d).haarAverageMap_invariant (continuous_tensorPowerMatrixRep U hU d) v
  have hv_orth : v - P v ∈ ((tensorPowerMatrixRep U d).invariants)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hfix : P u = u :=
      (tensorPowerMatrixRep U d).haarAverageMap_id (continuous_tensorPowerMatrixRep U hU d) hu
    have hsym : ∀ x y : EuclideanSpace ℂ (Fin d → Fin N), ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_weingartenHaarProjector U hU d)
    calc ⟪u, v - P v⟫_ℂ
        = ⟪P u, v⟫_ℂ - ⟪u, P v⟫_ℂ := by rw [hfix, inner_sub_right]
      _ = ⟪u, P v⟫_ℂ - ⟪u, P v⟫_ℂ := by rw [hsym u v]
      _ = 0 := sub_self _
  have hdecomp : v = P v + (v - P v) := (add_sub_cancel _ _).symm
  calc Q v = Q (P v + (v - P v)) := by rw [← hdecomp]
    _ = Q (P v) + Q (v - P v) := map_add Q _ _
    _ = P v + 0 := by rw [hQ_inv (P v) hv_mem, hQ_orth (v - P v) hv_orth]
    _ = P v := add_zero _

/-- Matrix factorization of the Weingarten matrix `P_mat = A * W * Aᴴ` for any basis `a` of the
invariant subspace. -/
public theorem weingartenIntegralMatrix_eq_mul
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hU : Continuous U) {a : ι → (tensorPowerMatrixRep U d).invariants}
    (hli : LinearIndependent ℂ a) (hspan : Submodule.span ℂ (Set.range a) = ⊤) :
    Matrix.of (fun i j ↦ weingartenIntegral U d i j) =
      invariantCoordMatrix a * weingartenMatrixOfBasis a * (invariantCoordMatrix a)ᴴ := by
  have hop := toEuclideanCLM_weingartenFactorization_eq_projector hU hli hspan
  ext i j
  have happly := congrArg (fun T ↦ ⟪EuclideanSpace.single i (1 : ℂ),
    T (EuclideanSpace.single j (1 : ℂ))⟫_ℂ) hop
  have hlhs : ⟪EuclideanSpace.single i (1 : ℂ),
      Matrix.toEuclideanCLM (n := Fin d → Fin N) (𝕜 := ℂ)
        (invariantCoordMatrix a * weingartenMatrixOfBasis a * (invariantCoordMatrix a)ᴴ)
        (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
      (invariantCoordMatrix a * weingartenMatrixOfBasis a * (invariantCoordMatrix a)ᴴ) i j := by
    have hsingle : (EuclideanSpace.single j (1 : ℂ)) =
        WithLp.toLp 2 (Pi.single j (1 : ℂ)) := rfl
    rw [hsingle, Matrix.toEuclideanCLM_toLp]
    simpa [EuclideanSpace.basisFun_apply] using
      EuclideanSpace.basisFun_inner (𝕜 := ℂ) (ι := Fin d → Fin N)
        (WithLp.toLp 2 ((invariantCoordMatrix a * weingartenMatrixOfBasis a *
          (invariantCoordMatrix a)ᴴ) *ᵥ Pi.single j (1 : ℂ))) i
  rw [Matrix.of_apply, weingartenIntegral_eq_inner_haarProjector U hU d i j, ← happly, hlhs]

/-- **Fundamental Theorem of Weingarten Calculus**: for any basis
`a : ι → (tensorPowerMatrixRep U d).invariants` of the invariant subspace, the `d`-fold Weingarten
integral expands as
`weingartenIntegral U d i j = ∑ x, ∑ y, A i x * W x y * star (A j y)`,
where `A = invariantCoordMatrix a` and `W = weingartenMatrixOfBasis a = (Aᴴ * A)⁻¹`. -/
public theorem weingartenIntegral_eq_sum_weingartenMatrix
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hU : Continuous U) {a : ι → (tensorPowerMatrixRep U d).invariants}
    (hli : LinearIndependent ℂ a) (hspan : Submodule.span ℂ (Set.range a) = ⊤)
    (i j : Fin d → Fin N) :
    weingartenIntegral U d i j =
      ∑ x : ι, ∑ y : ι,
        invariantCoordMatrix a i x * weingartenMatrixOfBasis a x y *
          star (invariantCoordMatrix a j y) := by
  have hmat := congrFun (congrFun (weingartenIntegralMatrix_eq_mul hU hli hspan) i) j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul] at hmat
  rw [hmat, Finset.sum_comm]

end FiniteBasis

end FundamentalTheorem

end Weingarten
