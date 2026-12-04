module

public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.DworkHypersurface
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.FiniteSymmetryInvariants
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.HypergeometricRigidity
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.OrthogonalDworkBridge
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.PicardLefschetz
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.SymplecticTransvection
public import PaperLib.NumberTheory.GaloisRepresentations.MoretBaillyExtension

import Mathlib.Tactic.LinearCombination

/-!
# The Dwork Calabi–Yau Pencil, Big Monodromy, and Potential Automorphy

This headline synthesis module unites the six Dwork-monodromy pillars with the Moret-Bailly
local-global splitting synthesis `MoretBaillyExtension`, formalizing the geometric,
hypergeometric, group-theoretic, and arithmetic bridge of M. Harris, N. Shepherd-Barron, and
R. Taylor (*A family of Calabi-Yau varieties and potential automorphy*, Ann. of Math. **171**,
2010, 779–813) together with L. Moret-Bailly (*Groupes de Picard et problèmes de Skolem I–II*,
Ann. Sci. École Norm. Sup. **22**, 1989, 161–195).

## Main Results

1. **Unification of the Dwork Pencil Geometry and Rank-`(N - 1)` Invariant Motive**:
   - `dworkPoly_eq_dworkSymPoly`, `eval_dworkPoly_eq_pointCountPoly`, and
     `dworkDiagAlgEquiv_fixes_dworkPoly`: exact definitional and evaluation bridges identifying
     the multivariate Dwork polynomial across `DworkHypersurface`, `FiniteSymmetryInvariants`,
     and `OrthogonalDworkBridge`.
   - `dworkMotiveRank` and `dwork_smooth_nodal_and_invariant_motive_package`: unifies the
     projective symmetry order `|G_N| = N^(N - 2)`, rank-`(N - 1)` Griffiths-graded invariant
     Jacobian piece, relative standard smoothness of dimension `N - 2` away from `t^N = 1`, and
     nondegenerate nodal Hessian determinant `N^(2N - 3)` at `t = 1`.
   - `dwork_finite_field_fermat_and_quadric_trace`: unifies finite-field Fermat vanishing of the
     primitive middle trace when `gcd(N, q - 1) = 1` with the `N = 2` quadratic-character trace.
2. **Hypergeometric Rigidity, Bilinear Autoduality, and Picard–Lefschetz Parity Dichotomy**:
   - `dworkInvariantBilinForm`: attaches a bilinear form on `Fin (N - 1) → R` to any `(N - 1)` by
     `(N - 1)` Gram matrix and proves full `A_0, A_∞, M_1` linear isometry invariance whenever
     `IsDworkInvariantForm N B` holds.
   - `isAlt_dworkInvariantBilinForm_of_odd`, `isSymm_dworkInvariantBilinForm_of_even`,
     `nondegenerate_dworkInvariantBilinForm`, and `exists_dwork_autodual_bilinForm_and_uniqueness`:
     upgrades Beukers–Heckman matrix rigidity to nondegenerate alternating (`Odd N`) vs.
     symmetric (`Even N`) autodual bilinear pairings unique up to `Kˣ`-scaling.
   - `dwork_conifold_parity_and_picardLefschetz_dichotomy`: bridges the hypergeometric conifold
     operator `M_1 = A_∞⁻¹ A_0` (`(M_1 - 1)^2 = 0, det = 1` for odd `N` vs. `M_1^2 = 1, det = -1`
     for even `N`) with abstract symplectic transvections and orthogonal reflections.
3. **Symplectic/Orthogonal Big Monodromy Generation and Cross-Half Moret-Bailly Bridge**:
   - `symplecticAut_eq_symplecticBilinGroup`, `symplecticBilinGroup_eq_bridgeSymplecticAut`, and
     `orthogonalBilinGroup_eq_orthogonalAut`: unifies the symplectic and orthogonal isometry
     subgroups across `SymplecticTransvection`, `PicardLefschetz`, and `OrthogonalDworkBridge`.
   - `dwork_symplectic_and_orthogonal_big_monodromy_generation` and
     `dwork_self_dual_intertwiner_torsors`: packages Dieudonné–Artin symplectic transvection
     generation, Cartan–Dieudonné orthogonal reflection generation, `SO ⊂ O` index `2`, connected
     root-graph irreducibility, and centralizer torsors of self-duality intertwiners.
   - `exists_moretBailly_skolem_preserving_dwork_monodromy` and
     `moretBailly_dwork_potential_automorphy_transfer`: cross-half capstone theorems combining
     Moret-Bailly totally real local-global Skolem splitting extensions and two-prime potential
     automorphy congruence transport with rank-`(N - 1)` Dwork monodromy representations and their
     `(-1)^N`-symmetric invariant pairings.
4. **Concrete Calabi–Yau Witnesses (`N = 3, 4, 5`) and Multi-Regime Sharpness Obstructions**:
   - `hesseCubic_three_synthesis_witness`, `quarticK3_four_synthesis_witness`, and
     `quinticThreefold_five_synthesis_witness`: concrete unconditional witnesses over `ℚ` for the
     Hesse elliptic curve (`N = 3`), quartic K3 (`N = 4`), and quintic threefold (`N = 5`).
   - `dwork_geometric_and_char_sharpness_obstructions` and
     `dwork_monodromy_generation_sharpness_obstructions`: sharpness counterexamples when `t = 1`,
     `p ∣ N`, `3 ∣ (q - 1)`, root-graph connectivity fails, `char(K) = 2`, `B(δ, δ) = 0`, or the
     reflection sign is flipped.
-/

@[expose] public section

open IntermediateField
open scoped Matrix
open NumberTheory.GaloisRepresentations.DworkHypersurface
open NumberTheory.GaloisRepresentations.FiniteSymmetryInvariants
open NumberTheory.GaloisRepresentations.HypergeometricRigidity
open NumberTheory.GaloisRepresentations.PicardLefschetz
open NumberTheory.GaloisRepresentations.GaloisDisjointness
open NumberTheory.GaloisRepresentations.LocalSplitting
open NumberTheory.GaloisRepresentations.PotentialAutomorphy
open NumberTheory.GaloisRepresentations.MoretBaillyExtension

namespace NumberTheory.GaloisRepresentations.DworkFamilyMonodromy

/-! ### 1. Unification of the Dwork Pencil Geometry and Rank-`(N - 1)` Invariant Motive -/

section PencilAndInvariantMotive

/-- Exact definitional equality between the homogeneous Dwork polynomial in `DworkHypersurface`
and the diagonal-symmetry Dwork polynomial in `FiniteSymmetryInvariants`. -/
theorem dworkPoly_eq_dworkSymPoly {R : Type*} [CommRing R] (N : ℕ) (t : R) :
    DworkHypersurface.dworkPoly N t = FiniteSymmetryInvariants.dworkSymPoly N t :=
  rfl

/-- Evaluating the multivariate `DworkHypersurface.dworkPoly N t` at a tuple `x : Fin N → R`
recovers the point-counting polynomial function `OrthogonalDworkBridge.dworkPoly N t x`. -/
theorem eval_dworkPoly_eq_pointCountPoly {R : Type*} [CommRing R] (N : ℕ) (t : R)
    (x : Fin N → R) :
    MvPolynomial.eval x (DworkHypersurface.dworkPoly N t) =
      OrthogonalDworkBridge.dworkPoly N t x :=
  DworkHypersurface.eval_dworkPoly N t x

/-- Every zero-sum diagonal scaling automorphism in `dworkZeroSumAddSubgroup N` preserves
`DworkHypersurface.dworkPoly N t`, and every coordinate permutation fixes it. -/
theorem dworkDiagAlgEquiv_fixes_dworkPoly {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) {a : Fin N → ZMod N} (ha : a ∈ dworkZeroSumAddSubgroup N)
    (σ : Equiv.Perm (Fin N)) (t : R) :
    dworkDiagAlgEquiv ζ hζ a (DworkHypersurface.dworkPoly N t) =
        DworkHypersurface.dworkPoly N t ∧
      MvPolynomial.rename σ (DworkHypersurface.dworkPoly N t) =
        DworkHypersurface.dworkPoly N t :=
  ⟨dworkDiagAlgEquiv_dworkSymPoly_of_mem ζ hζ ha t, rename_dworkPoly_perm N t σ⟩

/-- Rank `N - 1` of the `G_N`-invariant middle primitive Dwork motive for degree `N`. -/
def dworkMotiveRank (N : ℕ) : ℕ :=
  N - 1

@[simp]
theorem dworkMotiveRank_zero : dworkMotiveRank 0 = 0 :=
  rfl

@[simp]
theorem dworkMotiveRank_succ (n : ℕ) : dworkMotiveRank (n + 1) = n :=
  rfl

/-- Concrete rank `2` of the Hesse cubic elliptic Dwork motive (`N = 3`). -/
theorem dworkMotiveRank_three : dworkMotiveRank 3 = 2 :=
  rfl

/-- Concrete rank `3` of the quartic K3 Dwork motive (`N = 4`). -/
theorem dworkMotiveRank_four : dworkMotiveRank 4 = 3 :=
  rfl

/-- Concrete rank `4` of the quintic threefold Calabi–Yau Dwork motive (`N = 5`). -/
theorem dworkMotiveRank_five : dworkMotiveRank 5 = 4 :=
  rfl

/-- **Unified Dwork Smooth Fiber, Conifold Hessian, and Rank-`(N - 1)` Griffiths Motive Theorem.**
Over any field `K` with `(N : K) ≠ 0` (`2 ≤ N`) and primitive `N`-th root of unity `ζ`, the
projective Dwork group has order `N^(N - 2)`, the `H_N`-invariant Fermat Jacobian subspace has
dimension `dworkMotiveRank N = N - 1` with `1`-dimensional Griffiths pieces, every affine chart at
`1 - t^N ≠ 0` is locally standard smooth of relative dimension `N - 2`, and the `t = 1` canonical
node has invertible Hessian of determinant `N^(2N - 3)`. -/
theorem dwork_smooth_nodal_and_invariant_motive_package
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) {K : Type*} [Field K] (hNK : (N : K) ≠ 0)
    {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N)
    {t : K} (ht : IsUnit (1 - t ^ N)) :
    Nat.card (DworkProjectiveGroup N) = N ^ (N - 2) ∧
      Module.finrank K (fermatJacInvariantSubmodule ζ hprim.pow_eq_one) = dworkMotiveRank N ∧
      (∀ k : Fin (N - 1),
        Module.finrank K (fermatInvariantGradedPiece ζ hprim.pow_eq_one k) = 1) ∧
      RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (N - 2))
        (algebraMap K (MvPolynomial (Fin (N - 1)) K ⧸ Ideal.span {dworkAffineChartPoly N t})) ∧
      (dworkNodeHessian N K).det = (N : K) ^ (2 * N - 3) ∧
      IsUnit (dworkNodeHessian N K).det := by
  have hNu : IsUnit (N : K) := Ne.isUnit hNK
  exact ⟨card_dworkProjectiveGroup hN,
    finrank_fermatJacInvariantSubmodule hprim,
    finrank_fermatInvariantGradedPiece hprim,
    locally_isStandardSmoothOfRelativeDimension_dworkAffineChartQuotient hN t hNu ht,
    det_dworkNodeHessian hN K,
    (isUnit_det_dworkNodeHessian_iff hN K).mpr hNu⟩

/-- **Finite-Field Fermat Vanishing and `N = 2` Quadratic-Character Trace Synthesis.**
Over a finite field `Fq`, the `t = 0` Fermat fiber has projective point count `∑_{k=0}^{N-2} q^k`
and zero primitive trace whenever `gcd(N, q - 1) = 1`, while for `N = 2` and `char(Fq) ≠ 2` the
primitive trace at any parameter `t ∈ Fq` equals `quadraticChar Fq (t^2 - 1)`. -/
theorem dwork_finite_field_fermat_and_quadric_trace
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    (∀ {N : ℕ}, 2 ≤ N → Nat.Coprime N (Fintype.card Fq - 1) →
      OrthogonalDworkBridge.dworkPointCount N (0 : Fq) =
        ∑ k ∈ Finset.range (N - 1), Fintype.card Fq ^ k ∧
      OrthogonalDworkBridge.dworkPrimitiveTrace N (0 : Fq) = 0) ∧
    (ringChar Fq ≠ 2 → ∀ t : Fq,
      OrthogonalDworkBridge.dworkPrimitiveTrace 2 t = quadraticChar Fq (t ^ 2 - 1)) :=
  ⟨fun hN hCop =>
      ⟨OrthogonalDworkBridge.dworkPointCount_zero_of_coprime hN hCop,
        OrthogonalDworkBridge.dworkPrimitiveTrace_zero_of_coprime hN hCop⟩,
    fun hChar t => OrthogonalDworkBridge.dworkPrimitiveTrace_two_eq_quadraticChar hChar t⟩

end PencilAndInvariantMotive

/-! ### 2. Hypergeometric Rigidity, Bilinear Autoduality, and Picard–Lefschetz Dichotomy -/

section RigidityAndAutoduality

/-- Bilinear form on `Fin (N - 1) → R` attached to an `(N - 1) × (N - 1)` Dwork Gram matrix `B`. -/
def dworkInvariantBilinForm {N : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (N - 1)) (Fin (N - 1)) R) :
    LinearMap.BilinForm R (Fin (N - 1) → R) :=
  Matrix.toBilin' B

@[simp]
theorem dworkInvariantBilinForm_zero (N : ℕ) (R : Type*) [CommRing R] :
    dworkInvariantBilinForm (0 : Matrix (Fin (N - 1)) (Fin (N - 1)) R) = 0 :=
  map_zero Matrix.toBilin'

/-- Pointwise evaluation of `dworkInvariantBilinForm B` as `u ⬝ᵥ (B *ᵥ v)`. -/
@[scoped simp]
theorem dworkInvariantBilinForm_apply {N : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (N - 1)) (Fin (N - 1)) R) (u v : Fin (N - 1) → R) :
    dworkInvariantBilinForm B u v = u ⬝ᵥ (B *ᵥ v) :=
  Matrix.toBilin'_apply' B u v

/-- Helper identity rewriting `(A *ᵥ u) ⬝ᵥ (B *ᵥ (A *ᵥ v))` via `Aᵀ * B * A`. -/
private lemma mulVec_dotProduct_mulVec_eq {n : Type*} [Fintype n]
    {R : Type*} [CommRing R] (A B : Matrix n n R) (u v : n → R) :
    (A *ᵥ u) ⬝ᵥ (B *ᵥ (A *ᵥ v)) = u ⬝ᵥ ((Aᵀ * B * A) *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_mulVec]
  rw [← Matrix.dotProduct_mulVec]

/-- Any matrix satisfying `IsDworkInvariantForm N B` induces a bilinear form preserved
simultaneously by the local hypergeometric monodromy operators `A_0`, `A_∞`, and `M_1`. -/
theorem dworkInvariantBilinForm_preserves_monodromy {N : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin (N - 1)) (Fin (N - 1)) R} (hB : IsDworkInvariantForm N B)
    (u v : Fin (N - 1) → R) :
    dworkInvariantBilinForm B (Matrix.toLin' (dworkMatZero N R) u)
        (Matrix.toLin' (dworkMatZero N R) v) = dworkInvariantBilinForm B u v ∧
      dworkInvariantBilinForm B (Matrix.toLin' (dworkMatInfty N R) u)
        (Matrix.toLin' (dworkMatInfty N R) v) = dworkInvariantBilinForm B u v ∧
      dworkInvariantBilinForm B (Matrix.toLin' (dworkMatOne N R) u)
        (Matrix.toLin' (dworkMatOne N R) v) = dworkInvariantBilinForm B u v := by
  have hB1 : (dworkMatOne N R)ᵀ * B * dworkMatOne N R = B :=
    ((isDworkInvariantForm_iff_one_infty (N := N) (B := B)).mp hB).1
  refine ⟨?_, ?_, ?_⟩
  · simp only [dworkInvariantBilinForm_apply, Matrix.toLin'_apply]
    rw [mulVec_dotProduct_mulVec_eq, hB.1]
  · simp only [dworkInvariantBilinForm_apply, Matrix.toLin'_apply]
    rw [mulVec_dotProduct_mulVec_eq, hB.2]
  · simp only [dworkInvariantBilinForm_apply, Matrix.toLin'_apply]
    rw [mulVec_dotProduct_mulVec_eq, hB1]

/-- For odd `N ≥ 2` over a field `K` with `2 ≠ 0` and `(N : K) ≠ 0`, every Dwork-invariant Gram
matrix induces an alternating (`IsAlt`) symplectic bilinear pairing. -/
theorem isAlt_dworkInvariantBilinForm_of_odd {N : ℕ} (hN : 2 ≤ N) (hodd : Odd N)
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (hN0 : (N : K) ≠ 0)
    {B : Matrix (Fin (N - 1)) (Fin (N - 1)) K} (hB : IsDworkInvariantForm N B) :
    (dworkInvariantBilinForm B).IsAlt := by
  intro v
  rw [dworkInvariantBilinForm_apply]
  have hBT : Bᵀ = -B := hB.transpose_eq_neg_of_odd hN hodd hN0
  have hswap : v ⬝ᵥ (B *ᵥ v) = -(v ⬝ᵥ (B *ᵥ v)) := by
    calc v ⬝ᵥ (B *ᵥ v)
        = (v ᵥ* B) ⬝ᵥ v := Matrix.dotProduct_mulVec v B v
      _ = v ⬝ᵥ (v ᵥ* B) := dotProduct_comm (v ᵥ* B) v
      _ = v ⬝ᵥ (Bᵀ *ᵥ v) := by rw [Matrix.mulVec_transpose]
      _ = -(v ⬝ᵥ (B *ᵥ v)) := by rw [hBT, Matrix.neg_mulVec, dotProduct_neg]
  have hmul : (2 : K) * (v ⬝ᵥ (B *ᵥ v)) = 0 := by linear_combination hswap
  exact (mul_eq_zero.mp hmul).resolve_left h2

/-- For even `N ≥ 2` over a field `K` with `(N : K) ≠ 0`, every Dwork-invariant Gram matrix
induces a symmetric (`IsSymm`) orthogonal bilinear pairing. -/
theorem isSymm_dworkInvariantBilinForm_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    {K : Type*} [Field K] (hN0 : (N : K) ≠ 0)
    {B : Matrix (Fin (N - 1)) (Fin (N - 1)) K} (hB : IsDworkInvariantForm N B) :
    (dworkInvariantBilinForm B).IsSymm := by
  rw [dworkInvariantBilinForm, Matrix.isSymm_toBilin'_iff_isSymm]
  exact hB.transpose_eq_self_of_even hN heven hN0

/-- Every nonzero Dwork-invariant Gram matrix over a field `K` with `2 ≤ N` and `(N : K) ≠ 0`
induces a nondegenerate bilinear form on `Fin (N - 1) → K`. -/
theorem nondegenerate_dworkInvariantBilinForm {N : ℕ} (hN : 2 ≤ N)
    {K : Type*} [Field K] (hN0 : (N : K) ≠ 0)
    {B : Matrix (Fin (N - 1)) (Fin (N - 1)) K} (hB : IsDworkInvariantForm N B) (hBne : B ≠ 0) :
    (dworkInvariantBilinForm B).Nondegenerate :=
  Matrix.nondegenerate_toBilin'_iff.mpr <|
    Matrix.Nondegenerate.of_det_mem_nonZeroDivisors (hB.isUnit_det hN hN0 hBne).mem_nonZeroDivisors

/-- **Existence, Nondegeneracy, and Schur Scalar Uniqueness of the Autodual Dwork Pairing.**
Over any field `K` with `2 ≤ N` and `(N : K) ≠ 0`, there exists a nonzero Dwork-invariant Gram
matrix `B` whose induced bilinear form `dworkInvariantBilinForm B` is nondegenerate, satisfies
`Bᵀ = (-1)^N • B`, and is unique up to `Kˣ`-scaling among all nonzero invariant Gram matrices. -/
theorem exists_dwork_autodual_bilinForm_and_uniqueness {N : ℕ} (hN : 2 ≤ N)
    {K : Type*} [Field K] (hN0 : (N : K) ≠ 0) :
    ∃ B : Matrix (Fin (N - 1)) (Fin (N - 1)) K,
      IsDworkInvariantForm N B ∧
      B ≠ 0 ∧
      (dworkInvariantBilinForm B).Nondegenerate ∧
      Bᵀ = (-1 : K) ^ N • B ∧
      (∀ B' : Matrix (Fin (N - 1)) (Fin (N - 1)) K,
        IsDworkInvariantForm N B' → B' ≠ 0 → ∃ u : Kˣ, B' = (u : K) • B) := by
  obtain ⟨B, hB, hBdet, hBT⟩ := exists_dworkInvariantForm hN hN0
  have hBne : B ≠ 0 := by
    intro h0
    have _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
    have hd0 : B.det = 0 := by
      rw [h0]
      exact Matrix.det_zero
    exact hBdet.ne_zero hd0
  exact ⟨B, hB, hBne, nondegenerate_dworkInvariantBilinForm hN hN0 hB hBne, hBT,
    fun B' hB' hB'ne => hB.exists_units_smul_eq hN hN0 hBne hB' hB'ne⟩

/-- **Hypergeometric Conifold Monodromy and Picard–Lefschetz Parity Dichotomy.**
Links the hypergeometric conifold operator `M_1 = dworkMatOne N K` (rank-`1` variation, unipotent
of determinant `1` for odd `N`, involutive of determinant `-1` for even `N`) with the abstract
symplectic transvection vs. orthogonal reflection dichotomy of Picard–Lefschetz theory. -/
theorem dwork_conifold_parity_and_picardLefschetz_dichotomy
    {N : ℕ} (hN : 2 ≤ N) {K V₁ V₂ : Type*} [Field K] (h2 : (2 : K) ≠ 0) (hN0 : (N : K) ≠ 0)
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ω : LinearMap.BilinForm K V₁) (hω : ω.IsAlt) (δ₁ : V₁) (c : K)
    (B : LinearMap.BilinForm K V₂) (hB : B.IsSymm) (δ₂ : V₂) (hδ₂ : B δ₂ δ₂ ≠ 0) :
    dworkMatInfty N K * dworkMatOne N K = dworkMatZero N K ∧
      Module.finrank K (LinearMap.range (Matrix.toLin' (dworkMatOne N K - 1))) = 1 ∧
      (Odd N → (dworkMatOne N K).det = 1 ∧ (dworkMatOne N K - 1) ^ 2 = 0) ∧
      (Even N → (dworkMatOne N K).det = -1 ∧ dworkMatOne N K ^ 2 = 1) ∧
      (symplecticPLTransvection ω δ₁ c - LinearMap.id) ^ 2 = 0 ∧
      orthogonalPLReflection B δ₂ hδ₂ ^ 2 = 1 ∧
      LinearMap.det (orthogonalPLReflection B δ₂ hδ₂ : V₂ →ₗ[K] V₂) = -1 := by
  have hpl := picardLefschetz_parity_dichotomy h2 ω hω δ₁ c B hB δ₂ hδ₂
  exact ⟨dworkMatInfty_mul_dworkMatOne N K,
    finrank_range_dworkMatOne_sub_one hN hN0,
    fun hodd => ⟨det_dworkMatOne_of_odd hodd, dworkMatOne_sub_one_sq_eq_zero_of_odd hN hodd⟩,
    fun heven => ⟨det_dworkMatOne_of_even hN heven, dworkMatOne_sq_eq_one_of_even hN heven⟩,
    hpl.1.2.1, hpl.2.2.1, hpl.2.2.2.2⟩

end RigidityAndAutoduality

/-! ### 3. Big Monodromy Generation and the Cross-Half Moret-Bailly Potential Automorphy Bridge -/

section BigMonodromyAndPotentialAutomorphy

/-- Definitional unification of `SymplecticTransvection.SymplecticAut` and
`PicardLefschetz.symplecticBilinGroup`. -/
theorem symplecticAut_eq_symplecticBilinGroup {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (ω : LinearMap.BilinForm R V) :
    SymplecticTransvection.SymplecticAut ω = PicardLefschetz.symplecticBilinGroup ω :=
  rfl

/-- Definitional unification of `PicardLefschetz.symplecticBilinGroup` and
`OrthogonalDworkBridge.SymplecticAut`. -/
theorem symplecticBilinGroup_eq_bridgeSymplecticAut {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (ω : LinearMap.BilinForm R V) :
    PicardLefschetz.symplecticBilinGroup ω = OrthogonalDworkBridge.SymplecticAut ω :=
  rfl

/-- Definitional unification of `PicardLefschetz.orthogonalBilinGroup` and
`OrthogonalDworkBridge.OrthogonalAut`. -/
theorem orthogonalBilinGroup_eq_orthogonalAut {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (B : LinearMap.BilinForm K V) :
    PicardLefschetz.orthogonalBilinGroup B = OrthogonalDworkBridge.OrthogonalAut B :=
  rfl

/-- **Dieudonné–Artin Symplectic and Cartan–Dieudonné Orthogonal Big Monodromy Generation.**
Packages full transvection generation of `Sp(V₁, ω)` and `Sp_{2m}(K)`, connected root-graph
irreducibility of transvection monodromy subgroups, full reflection generation of `O(V₂, B)`,
and index-`2` inclusion `SO(V₂, B) ⊂ O(V₂, B)` over any field `K` of characteristic `≠ 2`. -/
theorem dwork_symplectic_and_orthogonal_big_monodromy_generation
    {K V₁ V₂ : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁] [Nontrivial V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] [Nontrivial V₂]
    (m : ℕ)
    {ω : LinearMap.BilinForm K V₁} (hAlt : ω.IsAlt) (hNondeg₁ : ω.Nondegenerate)
    {Γ : Finset V₁} (hSpan : Submodule.span K (Γ : Set V₁) = ⊤)
    (hConn : (SymplecticTransvection.nonOrthoGraph ω hAlt Γ).Connected)
    {B : LinearMap.BilinForm K V₂} (hSymm : B.IsSymm) (hNondeg₂ : B.Nondegenerate) :
    SymplecticTransvection.spTransvectionSubgroup ω hAlt = ⊤ ∧
      SymplecticTransvection.spTransvectionMatrixSubgroup m K = ⊤ ∧
      SymplecticTransvection.ActsIrreducibly
        (SymplecticTransvection.spTransvectionSubgroupOn ω hAlt (Γ : Set V₁)) ∧
      OrthogonalDworkBridge.reflectionSubgroup B = ⊤ ∧
      (OrthogonalDworkBridge.SpecialOrthogonalAut B).index = 2 := by
  have hIrr : SymplecticTransvection.ActsIrreducibly
      (SymplecticTransvection.spTransvectionSubgroupOn ω hAlt (Γ : Set V₁)) :=
    SymplecticTransvection.actsIrreducibly_of_connected_nonOrthoGraph hAlt hNondeg₁ hSpan hConn
      fun δ hδ => Subgroup.subset_closure ⟨δ, hδ, 1, rfl⟩
  exact ⟨SymplecticTransvection.spTransvectionSubgroup_eq_top hAlt hNondeg₁,
    SymplecticTransvection.spTransvectionMatrixSubgroup_eq_top m K,
    hIrr,
    OrthogonalDworkBridge.reflectionSubgroup_eq_top h2 hSymm hNondeg₂,
    OrthogonalDworkBridge.specialOrthogonalAut_index_eq_two h2 hSymm hNondeg₂⟩

/-- **Self-Duality Intertwiner Torsor Classification (Symplectic and Orthogonal Cases).**
Whenever two `Sp(ω)`-valued or `O(B)`-valued representations are conjugate by an isometry `A₀`,
their intertwiner sets are canonically bijective with the centralizer subgroups of the source
representations. -/
theorem dwork_self_dual_intertwiner_torsors
    {G R M : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    {ω B : LinearMap.BilinForm R M}
    {ρ_sp₁ ρ_sp₂ : G →* OrthogonalDworkBridge.SymplecticAut ω}
    (A_sp : OrthogonalDworkBridge.SymplecticAut ω)
    (hA_sp : A_sp ∈ OrthogonalDworkBridge.SymplecticIntertwinerSet ρ_sp₁ ρ_sp₂)
    {ρ_or₁ ρ_or₂ : G →* OrthogonalDworkBridge.OrthogonalAut B}
    (A_or : OrthogonalDworkBridge.OrthogonalAut B)
    (hA_or : A_or ∈ OrthogonalDworkBridge.OrthogonalIntertwinerSet ρ_or₁ ρ_or₂) :
    Nonempty (OrthogonalDworkBridge.SymplecticCentralizer ω ρ_sp₁ ≃
        OrthogonalDworkBridge.SymplecticIntertwinerSet ρ_sp₁ ρ_sp₂) ∧
      Nonempty (OrthogonalDworkBridge.OrthogonalCentralizer B ρ_or₁ ≃
        OrthogonalDworkBridge.OrthogonalIntertwinerSet ρ_or₁ ρ_or₂) :=
  ⟨⟨OrthogonalDworkBridge.symplecticIntertwinerEquivCentralizer A_sp hA_sp⟩,
    ⟨OrthogonalDworkBridge.orthogonalIntertwinerEquivCentralizer A_or hA_or⟩⟩

/-- **Cross-Half Capstone I: Totally Real Moret-Bailly Skolem Splitting Preserving Two-Prime
Rank-`(N - 1)` Dwork Monodromy Representations.**
Given any finite set `S` of primes, unit residues `a`, precisions `k`, finite Galois avoidance
field `L ≤ ℝ` over `ℚ`, and two rank-`(N - 1)` matrix representations `(ρ₁, ρ₂)` of `Gal(L/ℚ)`
(such as residual mod-`ℓ₁` and mod-`ℓ₂` Dwork monodromy representations) together with an
auxiliary character `χ`, constructs a totally real quadratic Galois extension `E = ℚ(√D) ≤ ℝ`
linearly disjoint from `L` that splits locally in `{z ∈ ℚ_[p] | ‖z‖ = 1}` at all `p ∈ S` while
simultaneously preserving the full images of `ρ₁`, `ρ₂`, `χ` and the irreducibility of `ρ₁`. -/
theorem exists_moretBailly_skolem_preserving_dwork_monodromy
    (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℤ) (ha : ∀ p ∈ S, ¬ (p : ℤ) ∣ a p) (k : ℕ → ℕ)
    (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {k₁ k₂ M_aux : Type*} [Field k₁] [Field k₂] [Group M_aux]
    (ρ₁ : Gal(L/ℚ) →* Matrix.GeneralLinearGroup (Fin (N - 1)) k₁)
    (ρ₂ : Gal(L/ℚ) →* Matrix.GeneralLinearGroup (Fin (N - 1)) k₂)
    (χ : Gal(L/ℚ) →* M_aux) :
    ∃ D : ℕ,
      let E : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt D⟯
      0 < D ∧ E.LinearDisjoint L ∧
      (baseChangeHom E ρ₁).range = ρ₁.range ∧
      (baseChangeHom E ρ₂).range = ρ₂.range ∧
      (baseChangeHom E χ).range = χ.range ∧
      (Representation.IsIrreducible (baseChangeRep E (matrixRepresentation ρ₁)) ↔
        Representation.IsIrreducible (matrixRepresentation ρ₁)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        IsLocallyTotallySplitIn (skolemQuadPoly D) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1}) := by
  obtain ⟨D, hD_pos, hgal, hdisj, hr₁, hr₂, hrχ, hloc⟩ :=
    exists_real_skolem_disjoint_two_prime_matrix_preservation S hS a ha k L ρ₁ ρ₂ χ
  have _ : IsGalois ℚ (ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ) := hgal
  exact ⟨D, hD_pos, hdisj, hr₁, hr₂, hrχ,
    isIrreducible_baseChangeRep_iff (matrixRepresentation ρ₁) hdisj, hloc⟩

universe u in
/-- **Cross-Half Capstone II: Solvable Potential Automorphy Congruence Transfer with Dwork
Autodual Pairing.**
Combines the solvable two-prime Moret-Bailly / HSBT congruence bridge over a linearly disjoint
solvable extension `F' / F` with the existence of a nondegenerate `(-1)^N`-symmetric invariant
Dwork pairing of rank `N - 1` (`2 ≤ N`, `(N : k₁) ≠ 0`). -/
theorem moretBailly_dwork_potential_automorphy_transfer
    {N : ℕ} (hN : 2 ≤ N)
    {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [FiniteDimensional F Ω] [IsGalois F Ω]
    {H₁ H₂ M_aux : Type u} [Group H₁] [Group H₂] [Group M_aux]
    (ρ_ker₁ : Gal(Ω/F) →* H₁) (ρ_ker₂ : Gal(Ω/F) →* H₂) (χ_aux : Gal(Ω/F) →* M_aux)
    {F' L : IntermediateField F Ω} [Normal F F'] [IsGalois F L] [Group.IsSolvable Gal(F'/F)]
    (hAvoid : residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux ≤ L)
    (hDisj : F'.LinearDisjoint L)
    {k₁ k₂ V₁ V₂ W₁ W₂ : Type u} [Field k₁] [Field k₂] (hNk₁ : (N : k₁) ≠ 0)
    [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
    [AddCommGroup W₁] [Module k₁ W₁] [AddCommGroup W₂] [Module k₂ W₂]
    (τ₁ : Representation k₁ Gal(L/F) V₁) (τ₂ : Representation k₂ Gal(L/F) V₂)
    (hIrr₁ : Representation.IsIrreducible τ₁) (hIrr₂ : Representation.IsIrreducible τ₂)
    (hSolv₂ : HasSolvableImage τ₂) (hCop₂ : HasCoprimeImageOrder τ₂)
    (r₁ : Representation k₁ Gal(Ω/F') W₁) (r₂ : Representation k₂ Gal(Ω/F') W₂)
    (e₁ : r₁.Equiv (restrictGalRep F' L τ₁)) (e₂ : r₂.Equiv (restrictGalRep F' L τ₂)) :
    F'.LinearDisjoint (residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux) ∧
      Group.IsSolvable Gal(compositumExtension L F'/L) ∧
      Representation.IsIrreducible r₁ ∧
      Representation.IsIrreducible r₂ ∧
      Nonempty (r₁.toHomUnits.range ≃* τ₁.toHomUnits.range) ∧
      HasSolvableImage r₂ ∧
      HasCoprimeImageOrder r₂ ∧
      (∃ B : Matrix (Fin (N - 1)) (Fin (N - 1)) k₁,
        IsDworkInvariantForm N B ∧ (dworkInvariantBilinForm B).Nondegenerate ∧
          Bᵀ = (-1 : k₁) ^ N • B) := by
  obtain ⟨hDisjKer, -, hSolvComp, hr₁Irr, hr₂Irr, he₁, -, hr₂Solv, hr₂Cop⟩ :=
    moretBailly_solvable_two_prime_potential_automorphy ρ_ker₁ ρ_ker₂ χ_aux hAvoid hDisj
      τ₁ τ₂ hIrr₁ hIrr₂ hSolv₂ hCop₂ r₁ r₂ e₁ e₂
  obtain ⟨B, hB, _, hBnondeg, hBT, _⟩ := exists_dwork_autodual_bilinForm_and_uniqueness hN hNk₁
  exact ⟨hDisjKer, hSolvComp, hr₁Irr, hr₂Irr, he₁, hr₂Solv, hr₂Cop,
    ⟨B, hB, hBnondeg, hBT⟩⟩

end BigMonodromyAndPotentialAutomorphy

/-! ### 4. Concrete Calabi–Yau Witnesses (`N = 3, 4, 5`) and Sharpness Obstructions -/

section ConcreteWitnessesAndSharpness

/-- **Concrete `N = 3` Hesse Cubic Elliptic Pencil Synthesis Witness over `ℚ`.**
Unifies projective symmetry order `|G_3| = 3`, standard smoothness at `t = 2`, nodal Hessian
determinant `27`, and the nondegenerate alternating hypergeometric Gram form `dworkGramThree ℚ`. -/
theorem hesseCubic_three_synthesis_witness :
    Nat.card (DworkProjectiveGroup 3) = 3 ∧
      (dworkNodeHessian 3 ℚ).det = 27 ∧
      RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
        (algebraMap ℚ (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {dworkAffineChartPoly 3 (2 : ℚ)})) ∧
      IsDworkInvariantForm 3 (dworkGramThree ℚ) ∧
      (dworkInvariantBilinForm (dworkGramThree ℚ)).IsAlt ∧
      (dworkInvariantBilinForm (dworkGramThree ℚ)).Nondegenerate := by
  have hB : IsDworkInvariantForm 3 (dworkGramThree ℚ) := isDworkInvariantForm_dworkGramThree ℚ
  have hBne : dworkGramThree ℚ ≠ 0 := by
    intro h0
    have h01 : dworkGramThree ℚ 0 1 = 0 := congrFun (congrFun h0 0) 1
    have hval : dworkGramThree ℚ 0 1 = 1 := rfl
    rw [hval] at h01
    exact one_ne_zero h01
  exact ⟨card_dworkProjectiveGroup_three,
    det_dworkNodeHessian_three ℚ,
    smooth_hesseCubic_rat_two.1,
    hB,
    isAlt_dworkInvariantBilinForm_of_odd (by decide) ⟨1, by ring⟩ (by norm_num) (by norm_num) hB,
    nondegenerate_dworkInvariantBilinForm (by decide) (by norm_num) hB hBne⟩

/-- **Concrete `N = 4` Dwork Quartic K3 Pencil Synthesis Witness over `ℚ`.**
Unifies projective symmetry order `|G_4| = 16`, standard smoothness at `t = 2`, nodal Hessian
determinant `1024`, the nondegenerate symmetric Gram form `dworkGramFour ℚ`, and the involutive
orthogonal Picard–Lefschetz matrix `quarticPLMatrix` of determinant `-1`. -/
theorem quarticK3_four_synthesis_witness :
    Nat.card (DworkProjectiveGroup 4) = 16 ∧
      (dworkNodeHessian 4 ℚ).det = 1024 ∧
      RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)
        (algebraMap ℚ (MvPolynomial (Fin 3) ℚ ⧸ Ideal.span {dworkAffineChartPoly 4 (2 : ℚ)})) ∧
      IsDworkInvariantForm 4 (dworkGramFour ℚ) ∧
      (dworkInvariantBilinForm (dworkGramFour ℚ)).IsSymm ∧
      (dworkInvariantBilinForm (dworkGramFour ℚ)).Nondegenerate ∧
      quarticPLMatrix.det = -1 := by
  have hB : IsDworkInvariantForm 4 (dworkGramFour ℚ) := isDworkInvariantForm_dworkGramFour ℚ
  have hBne : dworkGramFour ℚ ≠ 0 := by
    intro h0
    have h00 : dworkGramFour ℚ 0 0 = 0 := congrFun (congrFun h0 0) 0
    have hval : dworkGramFour ℚ 0 0 = 3 := rfl
    rw [hval] at h00
    norm_num at h00
  exact ⟨card_dworkProjectiveGroup_four,
    det_dworkNodeHessian_four ℚ,
    smooth_dworkQuarticK3_rat_two.1,
    hB,
    isSymm_dworkInvariantBilinForm_of_even (by decide) ⟨2, by ring⟩ (by norm_num) hB,
    nondegenerate_dworkInvariantBilinForm (by decide) (by norm_num) hB hBne,
    quarticPLMatrix_orthogonal_and_det_neg_one.2.2.2⟩

/-- **Concrete `N = 5` Calabi–Yau Quintic Threefold Pencil Synthesis Witness over `ℚ`.**
Unifies projective symmetry order `|G_5| = 125`, standard smoothness at `t = 2`, nodal Hessian
determinant `78125`, the nondegenerate alternating Gram form `dworkGramFive ℚ`, and the
unipotent `Sp_4(ℚ)` Picard–Lefschetz transvection `quinticPLMatrix`. -/
theorem quinticThreefold_five_synthesis_witness :
    Nat.card (DworkProjectiveGroup 5) = 125 ∧
      (dworkNodeHessian 5 ℚ).det = 78125 ∧
      RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
        (algebraMap ℚ (MvPolynomial (Fin 4) ℚ ⧸ Ideal.span {dworkAffineChartPoly 5 (2 : ℚ)})) ∧
      IsDworkInvariantForm 5 (dworkGramFive ℚ) ∧
      (dworkInvariantBilinForm (dworkGramFive ℚ)).IsAlt ∧
      (dworkInvariantBilinForm (dworkGramFive ℚ)).Nondegenerate ∧
      quinticPLMatrix ∈ Matrix.symplecticGroup (Fin 2) ℚ := by
  have hB : IsDworkInvariantForm 5 (dworkGramFive ℚ) := isDworkInvariantForm_dworkGramFive ℚ
  have hBne : dworkGramFive ℚ ≠ 0 := by
    intro h0
    have h01 : dworkGramFive ℚ 0 1 = 0 := congrFun (congrFun h0 0) 1
    have hval : dworkGramFive ℚ 0 1 = 1 := rfl
    rw [hval] at h01
    exact one_ne_zero h01
  exact ⟨card_dworkProjectiveGroup_five,
    det_dworkNodeHessian_five ℚ,
    smooth_dworkQuinticThreefold_rat_two.1,
    hB,
    isAlt_dworkInvariantBilinForm_of_odd (by decide) ⟨2, by ring⟩ (by norm_num) (by norm_num) hB,
    nondegenerate_dworkInvariantBilinForm (by decide) (by norm_num) hB hBne,
    quinticPLMatrix_mem_symplecticGroup⟩

/-- Standard basis vectors `(e_0, e_1)` form a hyperbolic pair for the `N = 3` Hesse cubic
symplectic pairing over `ℚ`. -/
theorem isHyperbolicPair_dworkGramThree :
    SymplecticTransvection.IsHyperbolicPair (dworkInvariantBilinForm (dworkGramThree ℚ))
      (Pi.single 0 1) (Pi.single 1 1) := by
  rw [SymplecticTransvection.isHyperbolicPair_iff, dworkInvariantBilinForm_apply]
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  rw [dotProduct, Fintype.sum_eq_single 0 (fun i hi ↦ by simp [Pi.single_eq_of_ne hi])]
  simp only [Pi.single_eq_same, one_mul]
  rfl

/-- Standard basis vectors `(e_0, e_1)` form a hyperbolic pair for the `N = 5` quintic threefold
symplectic pairing over `ℚ`. -/
theorem isHyperbolicPair_dworkGramFive :
    SymplecticTransvection.IsHyperbolicPair (dworkInvariantBilinForm (dworkGramFive ℚ))
      (Pi.single 0 1) (Pi.single 1 1) := by
  rw [SymplecticTransvection.isHyperbolicPair_iff, dworkInvariantBilinForm_apply]
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  rw [dotProduct, Fintype.sum_eq_single 0 (fun i hi ↦ by simp [Pi.single_eq_of_ne hi])]
  simp only [Pi.single_eq_same, one_mul]
  rfl

/-- Concrete singular-point witness `(1, 1, 1)` on the Hesse cubic conifold fiber `(N = 3, t = 1)`
over `ℚ`. -/
theorem isDworkSingularPoint_hesse_ones :
    IsDworkSingularPoint 3 (1 : ℚ) (fun _ ↦ 1) := by
  rw [isDworkSingularPoint_iff]
  exact ⟨(singular_ones_dworkPoly_one (by decide : 2 ≤ 3)).1,
    (singular_ones_dworkPoly_one (by decide : 2 ≤ 3)).2.2⟩

/-- Concrete singular-point witness `(1, 1, 1, 1, 1)` on the quintic threefold conifold fiber
`(N = 5, t = 1)` over `ℚ`. -/
theorem isDworkSingularPoint_quintic_ones :
    IsDworkSingularPoint 5 (1 : ℚ) (fun _ ↦ 1) := by
  rw [isDworkSingularPoint_iff]
  exact ⟨(singular_ones_dworkPoly_one (by decide : 2 ≤ 5)).1,
    (singular_ones_dworkPoly_one (by decide : 2 ≤ 5)).2.2⟩

/-- **Geometric, Characteristic-`p`, and Non-Coprime Finite-Field Sharpness Obstructions.**
Exhibits failure of Jacobian smoothness at the `t = 1` conifold fiber (`N = 5`), vanishing of the
nodal Hessian at `p = N = 5`, proper invariant augmentation-hyperplane reducibility and non-scalar
commutant at `p = N = 3`, and nonzero primitive Fermat trace `1 ≠ 0` at `N = 3` over `𝔽_7` where
`3 ∣ (7 - 1)`. -/
theorem dwork_geometric_and_char_sharpness_obstructions :
    Ideal.span
        (insert (dworkAffineChartPoly 5 (1 : ℚ))
          (Set.range fun k : Fin 4 ↦ MvPolynomial.pderiv k (dworkAffineChartPoly 5 (1 : ℚ)))) ≠
        ⊤ ∧
      dworkNodeHessian 5 (ZMod 5) = 0 ∧
      dworkAugmentationHyperplane 3 (ZMod 3) ≠ ⊥ ∧
      dworkAugmentationHyperplane 3 (ZMod 3) ≠ ⊤ ∧
      (¬ ∃ c : ZMod 3, dworkMatInfty 3 (ZMod 3) = c • 1) ∧
      OrthogonalDworkBridge.dworkPrimitiveTrace 3 (0 : ZMod 7) = 1 :=
  ⟨span_insert_dworkAffineChartPoly_one_ne_top (by decide : 1 ≤ 5),
    dworkNodeHessian_zmod_eq_zero 5,
    dwork_reducible_three_zmod_three.1,
    dwork_reducible_three_zmod_three.2.1,
    dwork_nonscalar_commutant_three_zmod_three.2.2,
    OrthogonalDworkBridge.dworkPrimitiveTrace_three_zero_zmod7⟩

/-- **Symplectic Connectivity, Characteristic-`2`, Isotropic, and Sign Sharpness Obstructions.**
Exhibits failure of `Sp_4(ℚ)` generation and irreducibility on the disconnected standard
symplectic basis, failure of orthogonal direct-sum complementation along `(1, 1) ∈ 𝔽_2^2`,
triviality of rank-`1` orthogonal perturbations along the isotropic vector `(1, 2) ∈ 𝔽_5^2`, and
non-isometry of the `+`-sign reflection on `(1, 1, 0) ∈ ℚ^3`. -/
theorem dwork_monodromy_generation_sharpness_obstructions :
    SymplecticTransvection.spTransvectionSubgroupOn
        (SymplecticTransvection.stdSymplecticForm 2 ℚ)
        (SymplecticTransvection.stdSymplecticForm_isAlt 2 ℚ)
        (SymplecticTransvection.disconnectedBasisFinset ℚ : Set _) ≠ ⊤ ∧
      ¬ IsCompl (ZMod 2 ∙ charTwoIsotropicCycle)
          (charTwoSymmForm.orthogonal (ZMod 2 ∙ charTwoIsotropicCycle)) ∧
      (∀ r : OrthogonalDworkBridge.OrthogonalAut (OrthogonalDworkBridge.stdDotBilin 2 (ZMod 5)),
        (∀ v : Fin 2 → ZMod 5, r.1 v - v ∈ ZMod 5 ∙ OrthogonalDworkBridge.zmod5IsotropicVec) →
          r = 1) ∧
      ¬ (∀ u v : Fin 3 → ℚ,
          quarticOrthogonalForm
              (unnormalizedPLPlusMap quarticOrthogonalForm quarticVanishingCycle u)
              (unnormalizedPLPlusMap quarticOrthogonalForm quarticVanishingCycle v) =
            quarticOrthogonalForm u v) :=
  ⟨(SymplecticTransvection.disconnectedBasisFinset_strict_subgroup_and_reducible ℚ).2.2.2.1,
    charTwoIsotropicReflection_sharpness.2.2.2.2.2.2,
    OrthogonalDworkBridge.zmod5_eq_one_of_sub_mem_isotropic_span,
    unnormalizedPLPlusMap_not_preserves_of_norm_two (by norm_num : (2 : ℚ) ≠ 0)
      quarticOrthogonalForm isSymm_quarticOrthogonalForm quarticVanishingCycle
      quarticVanishingCycle_norm_eq_two⟩

end ConcreteWitnessesAndSharpness

end NumberTheory.GaloisRepresentations.DworkFamilyMonodromy
