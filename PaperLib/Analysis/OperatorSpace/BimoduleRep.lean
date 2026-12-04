module

public import PaperLib.Analysis.OperatorSpace.SupportMapping
public import PaperLib.Analysis.OperatorSpace.WittstockExtension

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Hilbert-Space Bimodule Extraction and Matrix-State GNS Factorization

Reusable finite-dimensional Hilbert-space machinery for operator-space functional representations:
1. Positive-operator cone separation on self-adjoint finite-dimensional operators and extension of
   positive real functionals on `selfAdjoint (FinOp n)` to complex matrix states on
   `CStarMatrix (Fin n) (Fin n) ℂ`.
2. GNS vector factorization of matrix states via the left Kronecker action `OpMatrix.kronLeftCLM`.
3. Bimodule operator extraction and `U₁ × U₂` orthogonal-projection compression
   (`OpMatrix.exists_bimodule_inner_eq_of_bound`), shared by Effros–Ruan's and Winkler's
   functional representation theorems.

## Main declarations

- `OpMatrix.kronLeftCLM`: left Kronecker action `(A ⊗ I_m)` on `EuclideanSpace ℂ (Fin n × Fin m)`.
- `CStarMatrix.exists_unit_vector_of_state`: GNS unit-vector realization of a matrix state.
- `OpMatrix.exists_bimodule_inner_eq_of_bound`: bimodule compression and matrix-map extraction from
  a Kronecker-left quadratic bound.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix Topology

namespace OpMatrix

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Vertical concatenation of two complex matrices with the same column dimension. -/
def stackVert {k₁ k₂ n : ℕ} (A₁ : Matrix (Fin k₁) (Fin n) ℂ)
    (A₂ : Matrix (Fin k₂) (Fin n) ℂ) : Matrix (Fin (k₁ + k₂)) (Fin n) ℂ :=
  Matrix.of fun p j ↦ Fin.addCases (fun i ↦ A₁ i j) (fun i ↦ A₂ i j) p

/-- Definitional unfolding of `OpMatrix.stackVert`. -/
lemma stackVert_def {k₁ k₂ n : ℕ} (A₁ : Matrix (Fin k₁) (Fin n) ℂ)
    (A₂ : Matrix (Fin k₂) (Fin n) ℂ) :
    stackVert A₁ A₂ = Matrix.of fun p j ↦ Fin.addCases (fun i ↦ A₁ i j) (fun i ↦ A₂ i j) p := rfl

/-- Entrywise formula for `OpMatrix.stackVert`. -/
@[simp, grind =]
lemma stackVert_apply {k₁ k₂ n : ℕ} (A₁ : Matrix (Fin k₁) (Fin n) ℂ)
    (A₂ : Matrix (Fin k₂) (Fin n) ℂ) (p : Fin (k₁ + k₂)) (j : Fin n) :
    stackVert A₁ A₂ p j = Fin.addCases (fun i ↦ A₁ i j) (fun i ↦ A₂ i j) p := rfl

@[simp] lemma stackVert_conjTranspose_mul_self {k₁ k₂ n : ℕ} (A₁ : Matrix (Fin k₁) (Fin n) ℂ)
    (A₂ : Matrix (Fin k₂) (Fin n) ℂ) :
    (stackVert A₁ A₂)ᴴ * stackVert A₁ A₂ = A₁ᴴ * A₁ + A₂ᴴ * A₂ := by
  ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, stackVert, Fin.sum_univ_add]

@[simp] lemma opBimodule_stackVert_finBlockDiag {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {k₁ k₂ n : ℕ} (u₁ : Matrix (Fin k₁) (Fin k₁) V) (u₂ : Matrix (Fin k₂) (Fin k₂) V)
    (A₁ B₁ : Matrix (Fin k₁) (Fin n) ℂ) (A₂ B₂ : Matrix (Fin k₂) (Fin n) ℂ) :
    Matrix.opBimodule (stackVert A₁ A₂)ᴴ (Matrix.finBlockDiag u₁ u₂) (stackVert B₁ B₂) =
      Matrix.opBimodule A₁ᴴ u₁ B₁ + Matrix.opBimodule A₂ᴴ u₂ B₂ := by
  ext i j; simp [Matrix.opBimodule_apply, Fin.sum_univ_add, stackVert]

/-- Finite-dimensional Hilbert-space operators on `EuclideanSpace ℂ (Fin n)`. -/
abbrev FinOp (n : ℕ) :=
  EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)

/-- The Hermitian real part `(T + T†) / 2` of a finite-dimensional Hilbert-space operator. -/
def rePartOp {n : ℕ} (T : FinOp n) : FinOp n := (1 / 2 : ℂ) • (T + T.adjoint)

/-- The real part `(T + T†)/2` of an operator is self-adjoint. -/
lemma isSelfAdjoint_rePartOp {n : ℕ} (T : FinOp n) : IsSelfAdjoint (rePartOp T) := by
  rw [IsSelfAdjoint, rePartOp, star_smul, star_add, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint, add_comm]
  norm_num

/-- Real scalar multiples of the identity operator on `EuclideanSpace ℂ (Fin n)` are
self-adjoint. -/
lemma isSelfAdjoint_real_smul_one {n : ℕ} (r : ℝ) : IsSelfAdjoint (r • (1 : FinOp n)) := by
  rw [IsSelfAdjoint, star_smul, star_trivial, star_one]

private lemma rePartOp_I_smul {n : ℕ} (T : FinOp n) :
    rePartOp (Complex.I • T) = -rePartOp ((-Complex.I) • T) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change (1 / 2 : ℂ) • (Complex.I • T v + (Complex.I • T).adjoint v) =
    -((1 / 2 : ℂ) • ((-Complex.I) • T v + ((-Complex.I) • T).adjoint v))
  rw [← ContinuousLinearMap.star_eq_adjoint (Complex.I • T),
    ← ContinuousLinearMap.star_eq_adjoint ((-Complex.I) • T), star_smul, star_smul, star_neg,
    RCLike.star_def, Complex.conj_I, neg_neg]
  change (1 / 2 : ℂ) • (Complex.I • T v + (-Complex.I) • (star T) v) =
    -((1 / 2 : ℂ) • ((-Complex.I) • T v + Complex.I • (star T) v))
  module

private lemma rePartOp_neg_I_smul_I_smul {n : ℕ} (T : FinOp n) :
    rePartOp ((-Complex.I) • (Complex.I • T)) = rePartOp T := by
  rw [smul_smul]; norm_num

private lemma rePartOp_add {n : ℕ} (S T : FinOp n) :
    rePartOp (S + T) = rePartOp S + rePartOp T := by
  simp only [rePartOp, map_add, smul_add]; abel

private lemma rePartOp_real_smul {n : ℕ} (r : ℝ) (T : FinOp n) :
    rePartOp (r • T) = r • rePartOp T := by
  rw [rePartOp, rePartOp, ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_trivial,
    ContinuousLinearMap.star_eq_adjoint, ← smul_add, smul_comm]

/-- Extension of an `ℝ`-linear functional on `selfAdjoint (FinOp n)` to a `ℂ`-linear functional
on `FinOp n` via Cartesian decomposition `T = Re(T) + i Re(-i T)`. -/
def extendSelfAdjointOpFunctional {n : ℕ} (L : selfAdjoint (FinOp n) →ₗ[ℝ] ℝ) :
    FinOp n →ₗ[ℂ] ℂ where
  toFun T :=
    (L ⟨rePartOp T, isSelfAdjoint_rePartOp T⟩ : ℂ) +
      Complex.I * (L ⟨rePartOp ((-Complex.I) • T), isSelfAdjoint_rePartOp _⟩ : ℂ)
  map_add' S T := by
    have h1 : (⟨rePartOp (S + T), isSelfAdjoint_rePartOp _⟩ : selfAdjoint (FinOp n)) =
        ⟨rePartOp S, isSelfAdjoint_rePartOp S⟩ + ⟨rePartOp T, isSelfAdjoint_rePartOp T⟩ :=
      Subtype.ext (rePartOp_add S T)
    have h2 : (⟨rePartOp ((-Complex.I) • (S + T)), isSelfAdjoint_rePartOp _⟩ :
        selfAdjoint (FinOp n)) =
        ⟨rePartOp ((-Complex.I) • S), isSelfAdjoint_rePartOp _⟩ +
          ⟨rePartOp ((-Complex.I) • T), isSelfAdjoint_rePartOp _⟩ :=
      Subtype.ext (by simp [smul_add, rePartOp_add])
    rw [h1, h2, map_add, map_add]; push_cast; ring
  map_smul' c T := by
    have hc : c • T = c.re • T + c.im • (Complex.I • T) := by
      ext v i
      change c * (T v).ofLp i = c.re • (T v).ofLp i + c.im • (Complex.I * (T v).ofLp i)
      rw [Complex.real_smul, Complex.real_smul]
      calc c * (T v).ofLp i = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * (T v).ofLp i := by
            rw [Complex.re_add_im]
        _ = _ := by ring
    have hcI : (-Complex.I) • (c • T) =
        c.re • ((-Complex.I) • T) + c.im • ((-Complex.I) • (Complex.I • T)) := by
      rw [hc, smul_add, smul_comm (-Complex.I) c.re T, smul_comm (-Complex.I) c.im (Complex.I • T)]
    have h1 : (⟨rePartOp (c • T), isSelfAdjoint_rePartOp _⟩ : selfAdjoint (FinOp n)) =
        c.re • ⟨rePartOp T, isSelfAdjoint_rePartOp T⟩ -
          c.im • ⟨rePartOp ((-Complex.I) • T), isSelfAdjoint_rePartOp _⟩ := by
      apply Subtype.ext
      change rePartOp (c • T) = c.re • rePartOp T - c.im • rePartOp ((-Complex.I) • T)
      rw [hc, rePartOp_add, rePartOp_real_smul, rePartOp_real_smul, rePartOp_I_smul, smul_neg,
        sub_eq_add_neg]
    have h2 : (⟨rePartOp ((-Complex.I) • (c • T)), isSelfAdjoint_rePartOp _⟩ :
        selfAdjoint (FinOp n)) =
        c.re • ⟨rePartOp ((-Complex.I) • T), isSelfAdjoint_rePartOp _⟩ +
          c.im • ⟨rePartOp T, isSelfAdjoint_rePartOp T⟩ := by
      apply Subtype.ext
      change rePartOp ((-Complex.I) • (c • T)) =
        c.re • rePartOp ((-Complex.I) • T) + c.im • rePartOp T
      rw [hcI, rePartOp_add, rePartOp_real_smul, rePartOp_real_smul, rePartOp_neg_I_smul_I_smul]
    set a₁ : ℝ := L ⟨rePartOp T, isSelfAdjoint_rePartOp T⟩
    set a₂ : ℝ := L ⟨rePartOp ((-Complex.I) • T), isSelfAdjoint_rePartOp _⟩
    rw [h1, h2, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [RingHom.id_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul]
    calc ((c.re * a₁ : ℂ) - (c.im * a₂ : ℂ)) + Complex.I * ((c.re * a₂ : ℂ) + (c.im * a₁ : ℂ))
        = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * ((a₁ : ℂ) + Complex.I * (a₂ : ℂ)) := by
            ring_nf; simp [Complex.I_sq]; ring
      _ = c * ((a₁ : ℂ) + Complex.I * (a₂ : ℂ)) := by rw [Complex.re_add_im]

private lemma extendSelfAdjointOpFunctional_of_isSelfAdjoint {n : ℕ}
    (L : selfAdjoint (FinOp n) →ₗ[ℝ] ℝ) {T : FinOp n} (hT : IsSelfAdjoint T) :
    extendSelfAdjointOpFunctional L T = (L ⟨T, hT⟩ : ℂ) := by
  have hTadj : T.adjoint = T := by rw [← ContinuousLinearMap.star_eq_adjoint]; exact hT.star_eq
  have h1 : (⟨rePartOp T, isSelfAdjoint_rePartOp T⟩ : selfAdjoint (FinOp n)) = ⟨T, hT⟩ := by
    apply Subtype.ext; change (1 / 2 : ℂ) • (T + T.adjoint) = T
    rw [hTadj, ← two_smul ℂ T, smul_smul]; norm_num
  have h2 : (⟨rePartOp ((-Complex.I) • T), isSelfAdjoint_rePartOp _⟩ :
      selfAdjoint (FinOp n)) = 0 := by
    apply Subtype.ext
    change (1 / 2 : ℂ) • ((-Complex.I) • T + ((-Complex.I) • T).adjoint) = 0
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_neg, RCLike.star_def,
      Complex.conj_I, neg_neg, ContinuousLinearMap.star_eq_adjoint, hTadj, neg_smul,
      neg_add_cancel, smul_zero]
  change (L ⟨rePartOp T, _⟩ : ℂ) + Complex.I * (L ⟨rePartOp ((-Complex.I) • T), _⟩ : ℂ) = _
  rw [h1, h2, map_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- Pullback of a real linear functional `L : selfAdjoint (FinOp n) →ₗ[ℝ] ℝ` with `0 < L 1` to a
normalized complex linear functional on `CStarMatrix (Fin n) (Fin n) ℂ`. -/
def pullbackCStarState {n : ℕ} (L : selfAdjoint (FinOp n) →ₗ[ℝ] ℝ) :
    CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun M := extendSelfAdjointOpFunctional ((L 1)⁻¹ • L) M.toEuclideanCLM
  map_add' M N := by rw [CStarMatrix.toEuclideanCLM_add, map_add]
  map_smul' c M := by rw [CStarMatrix.toEuclideanCLM_smul, map_smul, RingHom.id_apply]

lemma pullbackCStarState_isState {n : ℕ} (L : selfAdjoint (FinOp n) →ₗ[ℝ] ℝ)
    (hL : ∀ H : selfAdjoint (FinOp n), 0 ≤ H.1 → 0 ≤ L H) (hL1 : 0 < L 1) :
    (∀ M, 0 ≤ M → 0 ≤ pullbackCStarState L M) ∧ pullbackCStarState L 1 = 1 := by
  refine ⟨fun M hM ↦ ?_, ?_⟩
  · have hT : 0 ≤ M.toEuclideanCLM := (CStarMatrix.toEuclideanCLM_nonneg_iff M).mpr hM
    have hsa := IsSelfAdjoint.of_nonneg hT
    change 0 ≤ extendSelfAdjointOpFunctional ((L 1)⁻¹ • L) M.toEuclideanCLM
    rw [extendSelfAdjointOpFunctional_of_isSelfAdjoint _ hsa]
    exact Complex.nonneg_iff.mpr
      ⟨mul_nonneg (inv_nonneg.mpr hL1.le) (hL ⟨M.toEuclideanCLM, hsa⟩ hT), rfl⟩
  · change extendSelfAdjointOpFunctional ((L 1)⁻¹ • L)
      (1 : CStarMatrix (Fin n) (Fin n) ℂ).toEuclideanCLM = 1
    rw [CStarMatrix.toEuclideanCLM_one,
      extendSelfAdjointOpFunctional_of_isSelfAdjoint _ (by simp [IsSelfAdjoint])]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    change (((L 1)⁻¹ * L 1 : ℝ) : ℂ) = 1
    rw [inv_mul_cancel₀ hL1.ne', Complex.ofReal_one]

lemma pullbackCStarState_re_eq {n : ℕ} (L : selfAdjoint (FinOp n) →ₗ[ℝ] ℝ) (hL1 : 0 < L 1)
    {M : CStarMatrix (Fin n) (Fin n) ℂ} (hsa : IsSelfAdjoint M.toEuclideanCLM) :
    L ⟨M.toEuclideanCLM, hsa⟩ = L 1 * (pullbackCStarState L M).re := by
  have heq : pullbackCStarState L M = (((L 1)⁻¹ * L ⟨M.toEuclideanCLM, hsa⟩ : ℝ) : ℂ) := by
    change extendSelfAdjointOpFunctional ((L 1)⁻¹ • L) M.toEuclideanCLM = _
    rw [extendSelfAdjointOpFunctional_of_isSelfAdjoint _ hsa]; simp [LinearMap.smul_apply]
  have hre : (pullbackCStarState L M).re = (L 1)⁻¹ * L ⟨M.toEuclideanCLM, hsa⟩ := by simp [heq]
  rw [hre]; field_simp [hL1.ne']

/-- The open cone of strictly positive self-adjoint operators `ε • 1 ≤ H` on
`EuclideanSpace ℂ (Fin n)`. -/
def posDefOpCone (n : ℕ) : Set (selfAdjoint (FinOp n)) :=
  { H | ∃ ε : ℝ, 0 < ε ∧ ε • (1 : FinOp n) ≤ H.1 }

lemma posDefOpCone_convex (n : ℕ) : Convex ℝ (posDefOpCone n) := by
  rintro H₁ ⟨ε₁, hε₁, h1⟩ H₂ ⟨ε₂, hε₂, h2⟩ a b ha hb hab
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  have hmin1 := (smul_le_smul_of_nonneg_right (min_le_left ε₁ ε₂) zero_le_one).trans h1
  have hmin2 := (smul_le_smul_of_nonneg_right (min_le_right ε₁ ε₂) zero_le_one).trans h2
  have hcomb : min ε₁ ε₂ • (1 : FinOp n) = a • (min ε₁ ε₂ • 1) + b • (min ε₁ ε₂ • 1) := by
    rw [← add_smul, hab, one_smul]
  rw [hcomb]
  exact add_le_add (smul_le_smul_of_nonneg_left hmin1 ha) (smul_le_smul_of_nonneg_left hmin2 hb)

lemma posDefOpCone_isOpen (n : ℕ) : IsOpen (posDefOpCone n) := by
  rw [Metric.isOpen_iff]; rintro H ⟨ε, hε, hH⟩
  refine ⟨ε / 2, half_pos hε, fun G hG ↦ ⟨ε / 2, half_pos hε, ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hG
  have hnorm : ‖H.1 - G.1‖ < ε / 2 := by
    rwa [show ‖H.1 - G.1‖ = ‖G - H‖ from by rw [norm_sub_rev]; rfl]
  have hdiff : H.1 - G.1 ≤ (ε / 2) • (1 : FinOp n) := by
    have hle1 := (H.2.sub G.2).le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at hle1
    exact hle1.trans (smul_le_smul_of_nonneg_right hnorm.le zero_le_one)
  have hsplit : (ε / 2) • (1 : FinOp n) = ε • 1 - (ε / 2) • 1 := by rw [← sub_smul]; ring_nf
  have hsub := sub_le_sub hH hdiff; rwa [← hsplit, sub_sub_cancel] at hsub

lemma add_pos_smul_one_mem_posDefOpCone {n : ℕ}
    {H : selfAdjoint (FinOp n)} (hH : 0 ≤ H.1) {ε : ℝ} (hε : 0 < ε) :
    H + ε • 1 ∈ posDefOpCone n :=
  ⟨ε, hε, by simpa using add_le_add hH (le_refl (ε • (1 : FinOp n)))⟩

lemma separate_posDefOpCone_pair {n : ℕ}
    {S : Set (selfAdjoint (FinOp n) × selfAdjoint (FinOp n))}
    (hS : Convex ℝ S) (hdisj : Disjoint ((posDefOpCone n) ×ˢ (posDefOpCone n)) S) :
    ∃ (L₁ L₂ : selfAdjoint (FinOp n) →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ x y, x ∈ posDefOpCone n → y ∈ posDefOpCone n → c < L₁ x + L₂ y) ∧
      (∀ z ∈ S, L₁ z.1 + L₂ z.2 ≤ c) := by
  have hKc : Convex ℝ ((posDefOpCone n) ×ˢ (posDefOpCone n)) := by
    rintro ⟨H₁, G₁⟩ ⟨h1, g1⟩ ⟨H₂, G₂⟩ ⟨h2, g2⟩ a b ha hb hab
    exact ⟨posDefOpCone_convex n h1 h2 ha hb hab, posDefOpCone_convex n g1 g2 ha hb hab⟩
  have hKo : IsOpen ((posDefOpCone n) ×ˢ (posDefOpCone n)) :=
    (posDefOpCone_isOpen n).prod (posDefOpCone_isOpen n)
  obtain ⟨L, u₀, hKL, hSL⟩ := _root_.geometric_hahn_banach_open hKc hKo hS hdisj
  let L₁ : selfAdjoint (FinOp n) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ -L (x, 0)
      map_add' := fun x y ↦ by
        rw [show (x + y, (0 : selfAdjoint (FinOp n))) = (x, 0) + (y, 0) from
          Prod.ext rfl (add_zero (0 : selfAdjoint (FinOp n))).symm, map_add, neg_add]
      map_smul' := fun r x ↦ by
        rw [show (r • x, (0 : selfAdjoint (FinOp n))) = r • (x, 0) from
          Prod.ext rfl (smul_zero r).symm, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul,
          mul_neg] }
  let L₂ : selfAdjoint (FinOp n) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ -L (0, y)
      map_add' := fun x y ↦ by
        rw [show ((0 : selfAdjoint (FinOp n)), x + y) = (0, x) + (0, y) from
          Prod.ext (add_zero (0 : selfAdjoint (FinOp n))).symm rfl, map_add, neg_add]
      map_smul' := fun r y ↦ by
        rw [show ((0 : selfAdjoint (FinOp n)), r • y) = r • (0, y) from
          Prod.ext (smul_zero r).symm rfl, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul,
          mul_neg] }
  have hsplit (x y : selfAdjoint (FinOp n)) : -L (x, y) = L₁ x + L₂ y := by
    rw [show (x, y) = (x, (0 : selfAdjoint (FinOp n))) + ((0 : selfAdjoint (FinOp n)), y) from
      Prod.ext (add_zero x).symm (zero_add y).symm, map_add, neg_add]
    rfl
  exact ⟨L₁, L₂, -u₀, fun x y hx hy ↦ by rw [← hsplit]; exact neg_lt_neg (hKL (x, y) ⟨hx, hy⟩),
    fun z hz ↦ by rw [← hsplit]; exact neg_le_neg (hSL z hz)⟩

lemma separate_posDefOpCone {n : ℕ} {S : Set (selfAdjoint (FinOp n))}
    (hS : Convex ℝ S) (hdisj : Disjoint (posDefOpCone n) S) :
    ∃ (L₁ : selfAdjoint (FinOp n) →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ x ∈ posDefOpCone n, c < L₁ x) ∧ (∀ z ∈ S, L₁ z ≤ c) := by
  obtain ⟨L, u₀, hKL, hSL⟩ := _root_.geometric_hahn_banach_open
    (posDefOpCone_convex n) (posDefOpCone_isOpen n) hS hdisj
  exact ⟨-L.toLinearMap, -u₀, fun x hx ↦ neg_lt_neg (hKL x hx), fun z hz ↦ neg_le_neg (hSL z hz)⟩

lemma ofMatrix_conjTranspose_mul_self_nonneg {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℂ) :
    0 ≤ CStarMatrix.ofMatrix (Aᴴ * A) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro z
  have hnorm (l : Fin k) : ((‖∑ i : Fin n, A l i * z i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, star (z i) * (star (A l i) * A l j) * z j := by
    have hsq : ((‖∑ i : Fin n, A l i * z i‖ ^ 2 : ℝ) : ℂ) =
        star (∑ i : Fin n, A l i * z i) * (∑ j : Fin n, A l j * z j) := by
      rw [Complex.ofReal_pow]; exact (Complex.conj_mul' _).symm
    rw [hsq, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [star_mul']; ring
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
        star (z i) * CStarMatrix.ofMatrix (Aᴴ * A) i j * z j) =
      ((∑ l : Fin k, ‖∑ i : Fin n, A l i * z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; simp_rw [hnorm]
    simp only [CStarMatrix.ofMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.mul_sum, Finset.sum_mul]
    have hswap (i : Fin n) : (∑ j : Fin n, ∑ l : Fin k,
        star (z i) * (star (A l i) * A l j) * z j) =
        ∑ l : Fin k, ∑ j : Fin n, star (z i) * (star (A l i) * A l j) * z j := Finset.sum_comm
    simp_rw [hswap]; rw [Finset.sum_comm]
  rw [hsum]
  exact Complex.nonneg_iff.mpr
    ⟨by simp only [Complex.ofReal_re]; exact Finset.sum_nonneg fun l _ ↦ sq_nonneg _, rfl⟩

lemma toOp_stackVert_smul {k₁ k₂ n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (X₁ : Matrix (Fin k₁) (Fin n) ℂ) (X₂ : Matrix (Fin k₂) (Fin n) ℂ) :
    (CStarMatrix.ofMatrix ((stackVert ((Real.sqrt a : ℂ) • X₁) ((Real.sqrt b : ℂ) • X₂))ᴴ *
      stackVert ((Real.sqrt a : ℂ) • X₁) ((Real.sqrt b : ℂ) • X₂))).toEuclideanCLM =
      a • (CStarMatrix.ofMatrix (X₁ᴴ * X₁)).toEuclideanCLM +
        b • (CStarMatrix.ofMatrix (X₂ᴴ * X₂)).toEuclideanCLM := by
  have hmat : (stackVert ((Real.sqrt a : ℂ) • X₁) ((Real.sqrt b : ℂ) • X₂))ᴴ *
        stackVert ((Real.sqrt a : ℂ) • X₁) ((Real.sqrt b : ℂ) • X₂) =
      (a : ℂ) • (X₁ᴴ * X₁) + (b : ℂ) • (X₂ᴴ * X₂) := by
    simp only [stackVert_conjTranspose_mul_self, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
  have hcm : CStarMatrix.ofMatrix ((stackVert ((Real.sqrt a : ℂ) • X₁)
        ((Real.sqrt b : ℂ) • X₂))ᴴ *
      stackVert ((Real.sqrt a : ℂ) • X₁) ((Real.sqrt b : ℂ) • X₂)) =
      a • CStarMatrix.ofMatrix (X₁ᴴ * X₁) + b • CStarMatrix.ofMatrix (X₂ᴴ * X₂) := by
    rw [hmat]; ext p q; simp [Complex.real_smul]
  rw [hcm, CStarMatrix.toEuclideanCLM_add, CStarMatrix.toEuclideanCLM_real_smul,
    CStarMatrix.toEuclideanCLM_real_smul]

lemma toOp_real_smul {k n : ℕ} (r : ℝ) (X : Matrix (Fin k) (Fin n) ℂ) :
    (CStarMatrix.ofMatrix (((r : ℂ) • X)ᴴ * ((r : ℂ) • X))).toEuclideanCLM =
      r ^ 2 • (CStarMatrix.ofMatrix (Xᴴ * X)).toEuclideanCLM := by
  have hmat : ((r : ℂ) • X)ᴴ * ((r : ℂ) • X) = ((r ^ 2 : ℝ) : ℂ) • (Xᴴ * X) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_smul, Matrix.smul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul,
      Finset.mul_sum]
    push_cast; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hcm : CStarMatrix.ofMatrix (((r : ℂ) • X)ᴴ * ((r : ℂ) • X)) =
      r ^ 2 • CStarMatrix.ofMatrix (Xᴴ * X) := by
    rw [hmat]; ext i j; simp [Complex.real_smul]
  rw [hcm, CStarMatrix.toEuclideanCLM_real_smul]

lemma l2OpNorm_le_sqrt_sub_of_le {k n : ℕ} [NeZero n] (A : Matrix (Fin k) (Fin n) ℂ)
    {r ε : ℝ} (h1 : ε • (1 : FinOp n) ≤ r • 1 - (CStarMatrix.ofMatrix (Aᴴ * A)).toEuclideanCLM) :
    0 ≤ r - ε ∧ Matrix.l2OpNorm A ≤ √(r - ε) := by
  have hAA_le : CStarMatrix.ofMatrix (Aᴴ * A) ≤ (r - ε) • (1 : CStarMatrix (Fin n) (Fin n) ℂ) := by
    rw [← CStarMatrix.toEuclideanCLM_le_iff, CStarMatrix.toEuclideanCLM_real_smul,
      CStarMatrix.toEuclideanCLM_one, sub_smul, le_sub_iff_add_le]
    have h1' := le_sub_iff_add_le.mp h1; rwa [add_comm] at h1'
  have hre_nonneg : 0 ≤ r - ε := by
    have h1_le : (0 : CStarMatrix (Fin n) (Fin n) ℂ) ≤ (r - ε) • 1 :=
      (ofMatrix_conjTranspose_mul_self_nonneg A).trans hAA_le
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    simpa [CStarMatrix.smul_apply, Complex.real_smul, CStarMatrix.one_apply] using
      CStarMatrix.nonneg_diag_of_nonneg h1_le i₀
  refine ⟨hre_nonneg, ?_⟩
  rw [← Real.sqrt_sq (Matrix.l2OpNorm_nonneg A)]
  apply Real.sqrt_le_sqrt
  rw [Matrix.l2OpNorm_def, sq]
  have hnorm : ‖Matrix.toEuclideanRectCLM A‖ ≤ √(r - ε) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z)),
      mul_pow, Real.sq_sqrt hre_nonneg]
    have hpos : 0 ≤ ((r - ε) • (1 : CStarMatrix (Fin n) (Fin n) ℂ) -
        CStarMatrix.ofMatrix (Aᴴ * A)).toEuclideanCLM :=
      (CStarMatrix.toEuclideanCLM_nonneg_iff _).mpr (sub_nonneg.mpr hAA_le)
    rw [ContinuousLinearMap.nonneg_iff_isPositive] at hpos
    have hre := hpos.re_inner_nonneg_right z
    rw [CStarMatrix.toEuclideanCLM_sub, CStarMatrix.toEuclideanCLM_real_smul,
      CStarMatrix.toEuclideanCLM_one, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
      inner_sub_right] at hre
    have hsm : (r - ε) • z = ((r - ε : ℝ) : ℂ) • z := by ext i; simp [Complex.real_smul]
    rw [hsm, inner_smul_right, inner_self_eq_ofReal_norm_sq (v := z), RCLike.re_to_complex,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_re, sub_nonneg] at hre
    have hAz : (⟪z, (CStarMatrix.ofMatrix (Aᴴ * A)).toEuclideanCLM z⟫_ℂ).re =
        ‖Matrix.toEuclideanRectCLM A z‖ ^ 2 := by
      have hc : ⟪z, (CStarMatrix.ofMatrix (Aᴴ * A)).toEuclideanCLM z⟫_ℂ =
          ((‖Matrix.toEuclideanRectCLM A z‖ ^ 2 : ℝ) : ℂ) := by
        rw [CStarMatrix.inner_toEuclideanCLM_apply, EuclideanSpace.norm_sq_eq]
        have hterm (l : Fin k) : ((‖(Matrix.toEuclideanRectCLM A z).ofLp l‖ ^ 2 : ℝ) : ℂ) =
            ∑ i : Fin n, ∑ j : Fin n, star (z.ofLp i) * (star (A l i) * A l j) * z.ofLp j := by
          have hl : (Matrix.toEuclideanRectCLM A z).ofLp l = ∑ i : Fin n, A l i * z.ofLp i := rfl
          have hsq : ((‖(Matrix.toEuclideanRectCLM A z).ofLp l‖ ^ 2 : ℝ) : ℂ) =
              star ((Matrix.toEuclideanRectCLM A z).ofLp l) *
                (Matrix.toEuclideanRectCLM A z).ofLp l := by
            rw [Complex.ofReal_pow]; exact (Complex.conj_mul' _).symm
          rw [hsq, hl, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [star_mul']; ring
        rw [Complex.ofReal_sum]; simp_rw [hterm]
        simp only [CStarMatrix.ofMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.mul_sum, Finset.sum_mul]
        have hswap (i : Fin n) : (∑ j : Fin n, ∑ l : Fin k,
            star (z.ofLp i) * (star (A l i) * A l j) * z.ofLp j) =
            ∑ l : Fin k, ∑ j : Fin n, star (z.ofLp i) * (star (A l i) * A l j) * z.ofLp j :=
          Finset.sum_comm
        simp_rw [hswap]; rw [Finset.sum_comm]
      rw [hc, Complex.ofReal_re]
    rwa [hAz] at hre
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2; rwa [Real.sq_sqrt hre_nonneg, sq] at h1

lemma sq_am_gm_bound_of_quad_sum {r X Y α β : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hα : 0 < α) (hβ : 0 < β)
    (h : ∀ s : ℝ, 0 < s → r * (α + β) ≤ s ^ 2 * (α * X) + s⁻¹ ^ 2 * (β * Y)) :
    r ≤ √X * √Y := by
  have hsum : 0 < α + β := add_pos hα hβ
  rcases hX.eq_or_lt with hX0 | hXpos
  · rw [← hX0, Real.sqrt_zero, zero_mul]; by_contra hgt; push Not at hgt
    let δ := r * (α + β); have hδ : 0 < δ := mul_pos hgt hsum
    let s := Real.sqrt (2 * (β * Y + 1) / δ)
    have hsb := h s (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (by nlinarith)) hδ))
    rw [← hX0, mul_zero, mul_zero, zero_add, inv_pow,
      Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le (by nlinarith)) hδ.le)] at hsb
    have hb2 : (2 * (β * Y + 1) / δ)⁻¹ * (β * Y) ≤ δ / 2 := by
      rw [inv_div]
      calc δ / (2 * (β * Y + 1)) * (β * Y) ≤ δ / (2 * (β * Y + 1)) * (β * Y + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hδ.le (by nlinarith))
        _ = δ / 2 := by field_simp [show β * Y + 1 ≠ 0 by nlinarith]
    linarith
  · rcases hY.eq_or_lt with hY0 | hYpos
    · rw [← hY0, Real.sqrt_zero, mul_zero]; by_contra hgt; push Not at hgt
      let δ := r * (α + β); have hδ : 0 < δ := mul_pos hgt hsum
      let s := Real.sqrt (δ / (2 * (α * X)))
      have hsb := h s (Real.sqrt_pos.mpr (div_pos hδ (mul_pos two_pos (mul_pos hα hXpos))))
      rw [← hY0, mul_zero, mul_zero, add_zero,
        Real.sq_sqrt (div_nonneg hδ.le (mul_nonneg two_pos.le (mul_nonneg hα.le hXpos.le)))] at hsb
      have hb2 : δ / (2 * (α * X)) * (α * X) = δ / 2 := by field_simp [hα.ne', hXpos.ne']
      linarith
    · let A := α * X; let B := β * Y
      have hA : 0 < A := mul_pos hα hXpos; have hB : 0 < B := mul_pos hβ hYpos
      let s := Real.sqrt (Real.sqrt B / Real.sqrt A)
      have hsb := h s (Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hB) (Real.sqrt_pos.mpr hA)))
      rw [Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsb
      have h1 : (Real.sqrt B / Real.sqrt A) * A = Real.sqrt (A * B) := by
        calc (Real.sqrt B / Real.sqrt A) * A
            = (Real.sqrt B / Real.sqrt A) * (Real.sqrt A * Real.sqrt A) := by
              congr 1; exact (Real.mul_self_sqrt hA.le).symm
          _ = Real.sqrt A * Real.sqrt B := by field_simp [(Real.sqrt_pos.mpr hA).ne']
          _ = Real.sqrt (A * B) := (Real.sqrt_mul hA.le B).symm
      have h2 : (Real.sqrt B / Real.sqrt A)⁻¹ * B = Real.sqrt (A * B) := by
        rw [inv_div]
        calc (Real.sqrt A / Real.sqrt B) * B
            = (Real.sqrt A / Real.sqrt B) * (Real.sqrt B * Real.sqrt B) := by
              congr 1; exact (Real.mul_self_sqrt hB.le).symm
          _ = Real.sqrt A * Real.sqrt B := by field_simp [(Real.sqrt_pos.mpr hB).ne']
          _ = Real.sqrt (A * B) := (Real.sqrt_mul hA.le B).symm
      rw [h1, h2, show Real.sqrt (A * B) + Real.sqrt (A * B) =
          2 * Real.sqrt (α * β) * (√X * √Y) from by
        rw [show A * B = (α * β) * (X * Y) by ring,
          Real.sqrt_mul (mul_nonneg hα.le hβ.le), Real.sqrt_mul hXpos.le]; ring] at hsb
      have hamgm : 2 * Real.sqrt (α * β) ≤ α + β := by
        have hsq : 0 ≤ (Real.sqrt α - Real.sqrt β) ^ 2 := sq_nonneg _
        rw [sub_sq, Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le, mul_assoc, ← Real.sqrt_mul hα.le] at hsq
        linarith
      exact (mul_le_mul_iff_left₀ hsum).mp (by linarith [hsb.trans (mul_le_mul_of_nonneg_right
        hamgm (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))])

lemma norm_dual_bimodule_eq_zero_of_matrixNorm_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [OperatorSpace ℂ V] {n k : ℕ} (F : StrongDual ℂ (OpMatrix ℂ n n V))
    (A B : Matrix (Fin k) (Fin n) ℂ) {u : Matrix (Fin k) (Fin k) V}
    (hu0 : OperatorSpace.matrixNorm ℂ k k u = 0) :
    ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))‖ = 0 := by
  have hm := OperatorSpace.ruan_bimodule_le (𝕜 := ℂ) (E := V) Aᴴ u B
  rw [hu0, mul_zero, zero_mul] at hm
  have h0 : OpMatrix.ofMatrix (𝕜 := ℂ) (Matrix.opBimodule Aᴴ u B) = 0 := by
    rw [← norm_eq_zero, OpMatrix.norm_ofMatrix]
    exact le_antisymm hm (OperatorSpace.matrixNorm_nonneg _)
  rw [h0, map_zero, norm_zero]

/-- Left Kronecker action `(A ⊗ I_m)` on `EuclideanSpace ℂ (Fin n × Fin m)`. -/
def kronLeftCLM {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n × Fin m) →L[ℂ] EuclideanSpace ℂ (Fin k × Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 fun p ↦ ∑ j : Fin n, A p.1 j * ξ.ofLp (j, p.2)
      map_add' := fun ξ η ↦ by ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ξ ↦ by ext p; simp [mul_left_comm, Finset.mul_sum] }

@[simp] lemma kronLeftCLM_ofLp {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℂ)
    (ξ : EuclideanSpace ℂ (Fin n × Fin m)) (i : Fin k) (r : Fin m) :
    (kronLeftCLM A ξ).ofLp (i, r) = ∑ j : Fin n, A i j * ξ.ofLp (j, r) := rfl

lemma kronLeftCLM_one (n m : ℕ) :
    kronLeftCLM (m := m) (1 : Matrix (Fin n) (Fin n) ℂ) = ContinuousLinearMap.id ℂ _ := by
  ext ξ ⟨i, r⟩; simp [Matrix.one_apply]

lemma kronLeftCLM_comp {l k n m : ℕ} (C : Matrix (Fin l) (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin n) ℂ) :
    (kronLeftCLM (m := m) C).comp (kronLeftCLM (m := m) A) = kronLeftCLM (m := m) (C * A) := by
  ext ξ ⟨i, r⟩
  simp only [ContinuousLinearMap.comp_apply, kronLeftCLM_ofLp, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma kronLeftCLM_adjoint {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℂ) :
    (kronLeftCLM (m := m) A).adjoint = kronLeftCLM (m := m) Aᴴ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff
    (kronLeftCLM (m := m) Aᴴ) (kronLeftCLM (m := m) A)).mpr fun η ξ ↦ ?_).symm
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
    Pi.star_apply, kronLeftCLM_ofLp, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [star_star]; ring

lemma kronLeftCLM_add {k n m : ℕ} (A B : Matrix (Fin k) (Fin n) ℂ) :
    kronLeftCLM (m := m) (A + B) = kronLeftCLM A + kronLeftCLM B := by
  ext ξ ⟨i, r⟩; simp [add_mul, Finset.sum_add_distrib]

lemma kronLeftCLM_smul {k n m : ℕ} (c : ℂ) (A : Matrix (Fin k) (Fin n) ℂ) :
    kronLeftCLM (m := m) (c • A) = c • kronLeftCLM A := by
  ext ξ ⟨i, r⟩; simp [mul_assoc, Finset.mul_sum]

lemma kronLeftCLM_eq_block {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    kronLeftCLM (m := n) A = (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix
      (Matrix.of fun i j ↦ A i j • (1 : CStarMatrix (Fin n) (Fin n) ℂ)))).toEuclideanCLM := by
  ext ξ ⟨i, r⟩
  rw [CStarMatrix.toEuclideanCLM_eq_matrix_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronLeftCLM_ofLp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [hs.symm])
    (fun hr ↦ absurd (Finset.mem_univ r) hr)]
  simp

private lemma inner_block_kronLeftCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {k n : ℕ} (w : Matrix (Fin k) (Fin k) V) (φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
    (A B : Matrix (Fin k) (Fin n) ℂ) (ξ η : EuclideanSpace ℂ (Fin n × Fin n)) :
    ⟪kronLeftCLM A ξ, (CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.ofMatrix (w.map φ))).toEuclideanCLM (kronLeftCLM B η)⟫_ℂ =
      ⟪ξ, (CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.ofMatrix ((Matrix.opBimodule Aᴴ w B).map φ))).toEuclideanCLM η⟫_ℂ := by
  rw [CStarMatrix.inner_toEuclideanCLM_apply, CStarMatrix.inner_toEuclideanCLM_apply]
  simp only [Fintype.sum_prod_type, kronLeftCLM_ofLp, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
    CStarMatrix.ofMatrix_apply, Matrix.map_apply, Matrix.opBimodule_apply, map_sum, map_smul,
    CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2, i]; rw [Finset.sum_comm]
    enter [2, j, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, j, 2, k, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, j, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_rhs =>
    enter [2, k, 2, a, 2, l]; rw [Finset.sum_comm]
    enter [2, i]; rw [Finset.sum_comm]
  conv_rhs => enter [2, k, 2, a]; rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
  conv_rhs => enter [2, k]; rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [RCLike.star_def]; ring

/-- **GNS vector realization of a matrix state**: every positive normalized linear functional
`p : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ` admits a unit vector
`η : EuclideanSpace ℂ (Fin n × Fin n)` such that
`‖kronLeftCLM A η‖ ^ 2 = (p (CStarMatrix.ofMatrix (Aᴴ * A))).re` for all `k` and
`A : Matrix (Fin k) (Fin n) ℂ`. -/
theorem _root_.CStarMatrix.exists_unit_vector_of_state {n : ℕ} [NeZero n]
    (p : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (hp_pos : ∀ M, 0 ≤ M → 0 ≤ p M) (hp1 : p 1 = 1) :
    ∃ η : EuclideanSpace ℂ (Fin n × Fin n), ‖η‖ = 1 ∧
      ∀ (k : ℕ) (A : Matrix (Fin k) (Fin n) ℂ),
        ‖kronLeftCLM A η‖ ^ 2 = (p (CStarMatrix.ofMatrix (Aᴴ * A))).re := by
  classical
  let D : CStarMatrix (Fin n) (Fin n) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ p (CStarMatrix.stdBasis j i))
  have hD_nonneg : 0 ≤ D := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro z
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    let R' : CStarMatrix (Fin n) (Fin n) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun k i ↦ if k = i₀ then star (z i) else 0)
    have hZ : star R' * R' =
        ∑ j : Fin n, ∑ i : Fin n, (z j * star (z i)) • CStarMatrix.stdBasis j i := by
      ext a b
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
        Matrix.of_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply,
        smul_eq_mul, R']
      rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp only [↓reduceIte, star_star]
      rw [Finset.sum_eq_single a (fun j _ hj ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single b (fun i _ hi ↦ by simp [hi])
          (fun h ↦ absurd (Finset.mem_univ b) h)]
      simp
    have hsum : (∑ i, ∑ j, star (z i) * D i j * z j) = p (star R' * R') := by
      rw [hZ, map_sum]
      simp only [map_sum, map_smul, smul_eq_mul, D, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; exact hp_pos _ (star_mul_self_nonneg R')
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD_nonneg
  let η : EuclideanSpace ℂ (Fin n × Fin n) := WithLp.toLp 2 fun q ↦ star (R q.2 q.1)
  have hnorm_sq : ∀ (k : ℕ) (A : Matrix (Fin k) (Fin n) ℂ),
      ‖kronLeftCLM A η‖ ^ 2 = (p (CStarMatrix.ofMatrix (Aᴴ * A))).re := by
    intro k A
    have hp_eq : p (CStarMatrix.ofMatrix (Aᴴ * A)) =
        ∑ j : Fin n, ∑ l : Fin n, (Aᴴ * A) j l * p (CStarMatrix.stdBasis j l) := by
      conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis (CStarMatrix.ofMatrix (Aᴴ * A))]
      simp only [map_sum, map_smul, smul_eq_mul]; rfl
    have hD_entry (j l : Fin n) :
        p (CStarMatrix.stdBasis j l) = ∑ r : Fin n, R r j * star (R r l) := by
      have hRl := congrArg (fun X : CStarMatrix (Fin n) (Fin n) ℂ ↦ X l j) hR
      simpa [D, CStarMatrix.mul_apply, CStarMatrix.star_apply, mul_comm] using hRl
    rw [EuclideanSpace.norm_sq_eq]
    have hcomplex :
        ((∑ p : Fin k × Fin n, ‖(kronLeftCLM A η).ofLp p‖ ^ 2 : ℝ) : ℂ) =
          p (CStarMatrix.ofMatrix (Aᴴ * A)) := by
      rw [hp_eq, Fintype.sum_prod_type]
      have hinner (i : Fin k) (r : Fin n) : ((‖(kronLeftCLM A η).ofLp (i, r)‖ ^ 2 : ℝ) : ℂ) =
          star ((kronLeftCLM A η).ofLp (i, r)) * (kronLeftCLM A η).ofLp (i, r) := by
        rw [Complex.ofReal_pow]; exact (Complex.conj_mul' _).symm
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, hinner]
      have hterm (i : Fin k) (r : Fin n) :
          star ((kronLeftCLM A η).ofLp (i, r)) * (kronLeftCLM A η).ofLp (i, r) =
            ∑ j : Fin n, ∑ l : Fin n, (star (A i j) * A i l) * (R r j * star (R r l)) := by
        simp only [kronLeftCLM_ofLp, η, star_sum, star_mul', star_star]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      simp_rw [hterm, hD_entry, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_mul, Finset.mul_sum]
      have hswapL (i : Fin k) :
          (∑ r : Fin n, ∑ j : Fin n, ∑ l : Fin n,
            star (A i j) * A i l * (R r j * star (R r l))) =
            ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
              star (A i j) * A i l * (R r j * star (R r l)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      have hswapR (j : Fin n) :
          (∑ l : Fin n, ∑ i : Fin k, ∑ r : Fin n,
            star (A i j) * A i l * (R r j * star (R r l))) =
            ∑ i : Fin k, ∑ l : Fin n, ∑ r : Fin n,
              star (A i j) * A i l * (R r j * star (R r l)) := Finset.sum_comm
      simp_rw [hswapL, hswapR]
      rw [Finset.sum_comm]
    simpa only [Complex.ofReal_re] using congrArg Complex.re hcomplex
  have h1 := hnorm_sq n 1; rw [Matrix.conjTranspose_one, one_mul] at h1
  have hone : CStarMatrix.ofMatrix (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := rfl
  rw [hone, hp1, Complex.one_re, kronLeftCLM_one, ContinuousLinearMap.id_apply] at h1
  exact ⟨η, by nlinarith [norm_nonneg η], hnorm_sq⟩

/-- Row slice of a vector `v : EuclideanSpace ℂ (Fin k × Fin n)` at row `i : Fin k`. -/
def rowSlice {k n : ℕ} (v : EuclideanSpace ℂ (Fin k × Fin n)) (i : Fin k) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun r ↦ v.ofLp (i, r)

/-- Action of `I_k ⊗ Q` on `EuclideanSpace ℂ (Fin k × Fin n)`. -/
def idKron {k n : ℕ}
    (Q : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin k × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin k × Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun p ↦ (Q (rowSlice v p.1)).ofLp p.2
      map_add' := fun v₁ v₂ ↦ by
        ext ⟨i, r⟩
        have hadd : rowSlice (v₁ + v₂) i = rowSlice v₁ i + rowSlice v₂ i := by ext s; rfl
        rw [WithLp.ofLp_toLp, hadd, map_add]; rfl
      map_smul' := fun c v ↦ by
        ext ⟨i, r⟩; have hsm : rowSlice (c • v) i = c • rowSlice v i := by ext s; rfl
        rw [WithLp.ofLp_toLp, hsm, map_smul]; rfl }

lemma opNorm_idKron_le {k n : ℕ}
    {Q : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} (hQ : ‖Q‖ ≤ 1) :
    ‖idKron (k := k) Q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : (∑ r : Fin n, ‖(idKron (k := k) Q v).ofLp (i, r)‖ ^ 2) = ‖Q (rowSlice v i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have h2 : (∑ r : Fin n, ‖v.ofLp (i, r)‖ ^ 2) = ‖rowSlice v i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [h1, h2]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((Q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)) 2

lemma exists_kronLeftCLM_of_starProj {k n : ℕ} (η : EuclideanSpace ℂ (Fin n × Fin n))
    (v : EuclideanSpace ℂ (Fin k × Fin n)) :
    let U := Submodule.span ℂ (Set.range fun j : Fin n ↦ rowSlice η j)
    ∃ A : Matrix (Fin k) (Fin n) ℂ, idKron U.starProjection v = kronLeftCLM A η := by
  classical
  intro U
  have hex (i : Fin k) : ∃ a : Fin n → ℂ,
      U.starProjection (rowSlice v i) = ∑ j : Fin n, a j • rowSlice η j := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (U.starProjection_apply_mem (rowSlice v i))
    exact ⟨fun j ↦ c j, by simpa [Finsupp.sum_fintype] using hc.symm⟩
  choose a ha using hex; refine ⟨Matrix.of a, ?_⟩; ext ⟨i, r⟩
  simpa [idKron, kronLeftCLM_ofLp, rowSlice, Matrix.of_apply] using
    congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x.ofLp r) (ha i)

lemma inner_idKron_block_idKron {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {k n : ℕ} (w : Matrix (Fin k) (Fin k) V) (φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
    (U₁ U₂ : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hφ_proj : ∀ x : V, (φ x).toEuclideanCLM =
      U₁.starProjection.comp ((φ x).toEuclideanCLM.comp U₂.starProjection))
    (v₁ v₂ : EuclideanSpace ℂ (Fin k × Fin n)) :
    ⟪v₁, (CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.ofMatrix (w.map φ))).toEuclideanCLM v₂⟫_ℂ =
      ⟪idKron U₁.starProjection v₁,
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix (w.map φ))).toEuclideanCLM
          (idKron U₂.starProjection v₂)⟫_ℂ := by
  have hQ₁_sa : U₁.starProjection.adjoint = U₁.starProjection :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦
      U₁.inner_starProjection_left_eq_right x y).symm
  rw [CStarMatrix.inner_toEuclideanCLM_apply, CStarMatrix.inner_toEuclideanCLM_apply]
  simp only [Fintype.sum_prod_type, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
    CStarMatrix.ofMatrix_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlhs (j : Fin k) : (∑ a : Fin n, ∑ b : Fin n,
      star (v₁.ofLp (i, a)) * φ (w i j) a b * v₂.ofLp (j, b)) =
      ⟪rowSlice v₁ i, (φ (w i j)).toEuclideanCLM (rowSlice v₂ j)⟫_ℂ := by
    rw [CStarMatrix.inner_toEuclideanCLM_apply]; rfl
  have hrhs (j : Fin k) : (∑ a : Fin n, ∑ b : Fin n,
      star ((idKron U₁.starProjection v₁).ofLp (i, a)) * φ (w i j) a b *
        (idKron U₂.starProjection v₂).ofLp (j, b)) =
      ⟪U₁.starProjection (rowSlice v₁ i),
        (φ (w i j)).toEuclideanCLM (U₂.starProjection (rowSlice v₂ j))⟫_ℂ := by
    rw [CStarMatrix.inner_toEuclideanCLM_apply]; rfl
  have hslice (j : Fin k) : ⟪rowSlice v₁ i, (φ (w i j)).toEuclideanCLM (rowSlice v₂ j)⟫_ℂ =
      ⟪U₁.starProjection (rowSlice v₁ i),
        (φ (w i j)).toEuclideanCLM (U₂.starProjection (rowSlice v₂ j))⟫_ℂ := by
    conv_lhs => rw [hφ_proj (w i j)]
    simp only [ContinuousLinearMap.comp_apply, ← U₁.starProjection.adjoint_inner_left, hQ₁_sa]
  have hswapL : (∑ a : Fin n, ∑ j : Fin k, ∑ b : Fin n,
      star (v₁.ofLp (i, a)) * φ (w i j) a b * v₂.ofLp (j, b)) =
      ∑ j : Fin k, ∑ a : Fin n, ∑ b : Fin n,
        star (v₁.ofLp (i, a)) * φ (w i j) a b * v₂.ofLp (j, b) := Finset.sum_comm
  have hswapR : (∑ a : Fin n, ∑ j : Fin k, ∑ b : Fin n,
      star ((idKron U₁.starProjection v₁).ofLp (i, a)) * φ (w i j) a b *
        (idKron U₂.starProjection v₂).ofLp (j, b)) =
      ∑ j : Fin k, ∑ a : Fin n, ∑ b : Fin n,
        star ((idKron U₁.starProjection v₁).ofLp (i, a)) * φ (w i j) a b *
          (idKron U₂.starProjection v₂).ofLp (j, b) := Finset.sum_comm
  rw [hswapL, hswapR]
  exact Finset.sum_congr rfl fun j _ ↦ (hlhs j).trans ((hslice j).trans (hrhs j).symm)

private def kronRangeLM {n : ℕ} (ζ : EuclideanSpace ℂ (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) where
  toFun A := kronLeftCLM A ζ
  map_add' A₁ A₂ := by rw [kronLeftCLM_add, _root_.add_apply]
  map_smul' c A := by rw [kronLeftCLM_smul, _root_.smul_apply, RingHom.id_apply]

private lemma kronSubmodule_starProj_comm {n : ℕ} (ξ : EuclideanSpace ℂ (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n × Fin n)) :
    (LinearMap.range (kronRangeLM ξ)).starProjection (kronLeftCLM M x) =
      kronLeftCLM M ((LinearMap.range (kronRangeLM ξ)).starProjection x) := by
  classical
  let K := LinearMap.range (kronRangeLM ξ)
  have hinv : ∀ w ∈ K, kronLeftCLM M w ∈ K := fun w ⟨A, hA⟩ ↦
    ⟨M * A, by rw [← hA]; exact (congrFun (congrArg DFunLike.coe (kronLeftCLM_comp M A)) ξ).symm⟩
  have hinv_adj : ∀ w ∈ K, (kronLeftCLM (m := n) M).adjoint w ∈ K := fun w ⟨A, hA⟩ ↦
    ⟨Mᴴ * A, by rw [kronLeftCLM_adjoint, ← hA]
                exact (congrFun (congrArg DFunLike.coe (kronLeftCLM_comp Mᴴ A)) ξ).symm⟩
  have horth : kronLeftCLM M (x - K.starProjection x) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal']; intro y hy
    rw [inner_eq_zero_symm, ← ContinuousLinearMap.adjoint_inner_left, inner_eq_zero_symm]
    exact (K.mem_orthogonal' _).mp (K.sub_starProjection_mem_orthogonal x) _ (hinv_adj y hy)
  exact K.eq_starProjection_of_mem_orthogonal' (hinv _ (K.starProjection_apply_mem x)) horth
    (by rw [← map_add, add_sub_cancel])

private lemma exists_bimoduleOp_of_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [OperatorSpace ℂ V] {n : ℕ}
    (F : StrongDual ℂ (OpMatrix ℂ n n V))
    (ξ η : EuclideanSpace ℂ (Fin n × Fin n)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (u : Matrix (Fin n) (Fin n) V),
      ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))‖ ≤
        C * ‖kronLeftCLM A ξ‖ * ‖kronLeftCLM B η‖ * OperatorSpace.matrixNorm ℂ n n u) :
    let H := EuclideanSpace ℂ (Fin n × Fin n)
    ∃ (PsiExt : Matrix (Fin n) (Fin n) V → H →L[ℂ] H),
      (∀ u₁ u₂, PsiExt (u₁ + u₂) = PsiExt u₁ + PsiExt u₂) ∧
      (∀ (c : ℂ) u, PsiExt (c • u) = c • PsiExt u) ∧
      (∀ M u, (kronLeftCLM M).comp (PsiExt u) = PsiExt (Matrix.opSMulLeft M u)) ∧
      (∀ u M, (PsiExt u).comp (kronLeftCLM M) = PsiExt (Matrix.opSMulRight u M)) ∧
      (∀ u, ‖PsiExt u‖ ≤ C * OperatorSpace.matrixNorm ℂ n n u) ∧
      (∀ u (x₁ x₂ : H),
        x₁ ∈ (LinearMap.range (kronRangeLM ξ))ᗮ ∨ x₂ ∈ (LinearMap.range (kronRangeLM η))ᗮ →
        ⟪x₁, PsiExt u x₂⟫_ℂ = 0) ∧
      (∀ u, F (OpMatrix.ofMatrix u) = ⟪ξ, PsiExt u η⟫_ℂ) := by
  classical
  intro H
  let K₁ := LinearMap.range (kronRangeLM ξ); let K₂ := LinearMap.range (kronRangeLM η)
  have hK₁_cp : CompleteSpace K₁ := FiniteDimensional.completeSpace ℂ K₁
  have hK₂_cp : CompleteSpace K₂ := FiniteDimensional.completeSpace ℂ K₂
  have hwd : ∀ (u : Matrix (Fin n) (Fin n) V) (A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) ℂ),
      kronRangeLM ξ A₁ = kronRangeLM ξ A₂ → kronRangeLM η B₁ = kronRangeLM η B₂ →
        F (OpMatrix.ofMatrix (Matrix.opBimodule A₁ᴴ u B₁)) =
          F (OpMatrix.ofMatrix (Matrix.opBimodule A₂ᴴ u B₂)) := by
    intro u A₁ A₂ B₁ B₂ hA hB
    have h1 : F (OpMatrix.ofMatrix (Matrix.opBimodule A₁ᴴ u B₁)) -
        F (OpMatrix.ofMatrix (Matrix.opBimodule A₂ᴴ u B₁)) = 0 := by
      rw [← map_sub, ← OpMatrix.ofMatrix_sub, show Matrix.opBimodule A₁ᴴ u B₁ -
          Matrix.opBimodule A₂ᴴ u B₁ = Matrix.opBimodule (A₁ - A₂)ᴴ u B₁ from by
          ext i j; simp only [Matrix.sub_apply, Matrix.opBimodule_apply, Matrix.conjTranspose_apply]
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← sub_smul, ← sub_mul, ← star_sub]]
      have hb := hbound (A₁ - A₂) B₁ u
      rw [show kronLeftCLM (A₁ - A₂) ξ = 0 from by
        change kronRangeLM ξ (A₁ - A₂) = 0; rw [map_sub, hA, sub_self],
        norm_zero, mul_zero, zero_mul, zero_mul] at hb
      exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    have h2 : F (OpMatrix.ofMatrix (Matrix.opBimodule A₂ᴴ u B₁)) -
        F (OpMatrix.ofMatrix (Matrix.opBimodule A₂ᴴ u B₂)) = 0 := by
      rw [← map_sub, ← OpMatrix.ofMatrix_sub, show Matrix.opBimodule A₂ᴴ u B₁ -
          Matrix.opBimodule A₂ᴴ u B₂ = Matrix.opBimodule A₂ᴴ u (B₁ - B₂) from by
          ext i j; simp only [Matrix.sub_apply, Matrix.opBimodule_apply, Matrix.conjTranspose_apply]
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← sub_smul, ← mul_sub]]
      have hb := hbound A₂ (B₁ - B₂) u
      rw [show kronLeftCLM (B₁ - B₂) η = 0 from by
        change kronRangeLM η (B₁ - B₂) = 0; rw [map_sub, hB, sub_self],
        norm_zero, mul_zero, zero_mul] at hb
      exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2)
  let repA (x₁ : K₁) : Matrix (Fin n) (Fin n) ℂ := Classical.choose x₁.2
  have hrepA (x₁ : K₁) : kronRangeLM ξ (repA x₁) = x₁.1 := Classical.choose_spec x₁.2
  let repB (x₂ : K₂) : Matrix (Fin n) (Fin n) ℂ := Classical.choose x₂.2
  have hrepB (x₂ : K₂) : kronRangeLM η (repB x₂) = x₂.1 := Classical.choose_spec x₂.2
  let ell (u : Matrix (Fin n) (Fin n) V) (x₂ : K₂) : StrongDual ℂ K₁ :=
    LinearMap.mkContinuous
      { toFun := fun x₁ ↦ star (F (OpMatrix.ofMatrix (Matrix.opBimodule (repA x₁)ᴴ u (repB x₂))))
        map_add' := fun x₁ y₁ ↦ by
          rw [hwd u (repA (x₁ + y₁)) (repA x₁ + repA y₁) (repB x₂) (repB x₂)
            (by rw [map_add, hrepA, hrepA, hrepA]; rfl) rfl,
            Matrix.conjTranspose_add, Matrix.opBimodule_add_left, OpMatrix.ofMatrix_add, map_add,
            star_add]
        map_smul' := fun c x₁ ↦ by
          rw [hwd u (repA (c • x₁)) (c • repA x₁) (repB x₂) (repB x₂)
            (by rw [map_smul, hrepA, hrepA]; rfl) rfl,
            Matrix.conjTranspose_smul, Matrix.opBimodule_smul_left, OpMatrix.ofMatrix_smul,
            map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply, smul_eq_mul] }
      (C * ‖x₂‖ * OperatorSpace.matrixNorm ℂ n n u) fun x₁ ↦ by
        change ‖star (F (OpMatrix.ofMatrix (Matrix.opBimodule (repA x₁)ᴴ u (repB x₂))))‖ ≤ _
        rw [norm_star]
        have hb := hbound (repA x₁) (repB x₂) u
        rw [show kronLeftCLM (repA x₁) ξ = x₁.1 from hrepA x₁,
          show kronLeftCLM (repB x₂) η = x₂.1 from hrepB x₂] at hb
        calc ‖F (OpMatrix.ofMatrix (Matrix.opBimodule (repA x₁)ᴴ u (repB x₂)))‖
            ≤ C * ‖x₁.1‖ * ‖x₂.1‖ * OperatorSpace.matrixNorm ℂ n n u := hb
          _ = C * ‖x₂‖ * OperatorSpace.matrixNorm ℂ n n u * ‖x₁‖ := by
              change C * ‖x₁.1‖ * ‖x₂.1‖ * _ = C * ‖x₂.1‖ * _ * ‖x₁.1‖; ring
  let Psi (u : Matrix (Fin n) (Fin n) V) : K₂ →L[ℂ] K₁ :=
    LinearMap.mkContinuous
      { toFun := fun x₂ ↦ (InnerProductSpace.toDual ℂ K₁).symm (ell u x₂)
        map_add' := fun x₂ y₂ ↦ by
          refine ext_inner_right ℂ fun x₁ ↦ ?_
          rw [inner_add_left]
          change ⟪(InnerProductSpace.toDual ℂ K₁).symm (ell u (x₂ + y₂)), x₁⟫_ℂ =
            ⟪(InnerProductSpace.toDual ℂ K₁).symm (ell u x₂), x₁⟫_ℂ +
              ⟪(InnerProductSpace.toDual ℂ K₁).symm (ell u y₂), x₁⟫_ℂ
          simp only [InnerProductSpace.toDual_symm_apply]
          change star (F (OpMatrix.ofMatrix (Matrix.opBimodule (repA x₁)ᴴ u (repB (x₂ + y₂))))) =
            star (F (OpMatrix.ofMatrix (Matrix.opBimodule (repA x₁)ᴴ u (repB x₂)))) +
              star (F (OpMatrix.ofMatrix (Matrix.opBimodule (repA x₁)ᴴ u (repB y₂))))
          rw [hwd u (repA x₁) (repA x₁) (repB (x₂ + y₂)) (repB x₂ + repB y₂) rfl
            (by rw [map_add, hrepB, hrepB, hrepB]; rfl),
            Matrix.opBimodule_add_right, OpMatrix.ofMatrix_add, map_add, star_add]
        map_smul' := fun c x₂ ↦ by
          refine ext_inner_right ℂ fun x₁ ↦ ?_
          rw [RingHom.id_apply, inner_smul_left]
          change ⟪(InnerProductSpace.toDual ℂ K₁).symm (ell u (c • x₂)), x₁⟫_ℂ =
            star c * ⟪(InnerProductSpace.toDual ℂ K₁).symm (ell u x₂), x₁⟫_ℂ
          simp only [InnerProductSpace.toDual_symm_apply]
          change star (F (OpMatrix.ofMatrix (Matrix.opBimodule (repA x₁)ᴴ u (repB (c • x₂))))) =
            star c * star (F (OpMatrix.ofMatrix (Matrix.opBimodule (repA x₁)ᴴ u (repB x₂))))
          rw [hwd u (repA x₁) (repA x₁) (repB (c • x₂)) (c • repB x₂) rfl
            (by rw [map_smul, hrepB, hrepB]; rfl),
            Matrix.opBimodule_smul_right, OpMatrix.ofMatrix_smul, map_smul,
            smul_eq_mul, star_mul'] }
      (C * OperatorSpace.matrixNorm ℂ n n u) fun x₂ ↦ by
        change ‖(InnerProductSpace.toDual ℂ K₁).symm (ell u x₂)‖ ≤ _
        rw [LinearIsometryEquiv.norm_map]
        calc ‖ell u x₂‖ ≤ C * ‖x₂‖ * OperatorSpace.matrixNorm ℂ n n u :=
              LinearMap.mkContinuous_norm_le _
                (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (OperatorSpace.matrixNorm_nonneg _)) _
          _ = C * OperatorSpace.matrixNorm ℂ n n u * ‖x₂‖ := by ring
  have hPsi_inner (u : Matrix (Fin n) (Fin n) V) (x₁ : K₁) (x₂ : K₂)
      {A B : Matrix (Fin n) (Fin n) ℂ} (hA : kronRangeLM ξ A = x₁.1)
      (hB : kronRangeLM η B = x₂.1) :
      ⟪x₁, Psi u x₂⟫_ℂ = F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B)) := by
    rw [← inner_conj_symm]
    change starRingEnd ℂ ⟪(InnerProductSpace.toDual ℂ K₁).symm (ell u x₂), x₁⟫_ℂ = _
    rw [InnerProductSpace.toDual_symm_apply]
    change star (star (F (OpMatrix.ofMatrix (Matrix.opBimodule (repA x₁)ᴴ u (repB x₂))))) = _
    rw [hwd u (repA x₁) A (repB x₂) B (hA ▸ hrepA x₁) (hB ▸ hrepB x₂), star_star]
  let PsiExt (u : Matrix (Fin n) (Fin n) V) : H →L[ℂ] H :=
    K₁.subtypeL.comp ((Psi u).comp K₂.orthogonalProjectionOnto)
  have hPsiExt_inner (u : Matrix (Fin n) (Fin n) V) (x₁ x₂ : H) :
      ⟪x₁, PsiExt u x₂⟫_ℂ =
        ⟪K₁.orthogonalProjectionOnto x₁, Psi u (K₂.orthogonalProjectionOnto x₂)⟫_ℂ := by
    simp only [PsiExt, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype]
    have hp := Submodule.starProjection_inner_eq_zero x₁
      (Psi u (K₂.orthogonalProjectionOnto x₂)).1 (Psi u (K₂.orthogonalProjectionOnto x₂)).2
    rw [inner_sub_left, sub_eq_zero] at hp; rw [hp]; rfl
  refine ⟨PsiExt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂; refine ContinuousLinearMap.ext fun x ↦ ?_; apply ext_inner_left ℂ; intro y
    obtain ⟨A, hA⟩ := (K₁.orthogonalProjectionOnto y).2
    obtain ⟨B, hB⟩ := (K₂.orthogonalProjectionOnto x).2
    rw [_root_.add_apply, inner_add_right, hPsiExt_inner, hPsiExt_inner, hPsiExt_inner,
      hPsi_inner u₁ _ _ hA hB, hPsi_inner u₂ _ _ hA hB, hPsi_inner (u₁ + u₂) _ _ hA hB,
      Matrix.opBimodule_add_mid, OpMatrix.ofMatrix_add, map_add]
  · intro c u; refine ContinuousLinearMap.ext fun x ↦ ?_; apply ext_inner_left ℂ; intro y
    obtain ⟨A, hA⟩ := (K₁.orthogonalProjectionOnto y).2
    obtain ⟨B, hB⟩ := (K₂.orthogonalProjectionOnto x).2
    rw [_root_.smul_apply, inner_smul_right, hPsiExt_inner, hPsiExt_inner,
      hPsi_inner u _ _ hA hB, hPsi_inner (c • u) _ _ hA hB, Matrix.opBimodule_smul_mid,
      OpMatrix.ofMatrix_smul, map_smul, smul_eq_mul]
  · intro M u; refine ContinuousLinearMap.ext fun x ↦ ?_; apply ext_inner_left ℂ; intro y
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      kronLeftCLM_adjoint, hPsiExt_inner, hPsiExt_inner]
    obtain ⟨A, hA⟩ := (K₁.orthogonalProjectionOnto y).2
    obtain ⟨B, hB⟩ := (K₂.orthogonalProjectionOnto x).2
    have hMA : kronRangeLM ξ (Mᴴ * A) = (K₁.orthogonalProjectionOnto (kronLeftCLM Mᴴ y)).1 := by
      change kronLeftCLM (Mᴴ * A) ξ = K₁.starProjection (kronLeftCLM Mᴴ y)
      rw [kronSubmodule_starProj_comm ξ Mᴴ y,
        show (K₁.starProjection y : H) = kronRangeLM ξ A from hA.symm]
      exact (congrFun (congrArg DFunLike.coe (kronLeftCLM_comp Mᴴ A)) ξ).symm
    rw [hPsi_inner u _ _ hMA hB, hPsi_inner (Matrix.opSMulLeft M u) _ _ hA hB,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    congr 1; apply congrArg OpMatrix.ofMatrix
    have hL : Matrix.opSMulLeft M u =
        Matrix.opBimodule M u (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.opBimodule_def, Matrix.opSMulRight_one]
    rw [hL, Matrix.opBimodule_opBimodule Aᴴ M u (1 : Matrix (Fin n) (Fin n) ℂ) B, one_mul]
  · intro u M; refine ContinuousLinearMap.ext fun x ↦ ?_; apply ext_inner_left ℂ; intro y
    rw [ContinuousLinearMap.comp_apply, hPsiExt_inner, hPsiExt_inner]
    obtain ⟨A, hA⟩ := (K₁.orthogonalProjectionOnto y).2
    obtain ⟨B, hB⟩ := (K₂.orthogonalProjectionOnto x).2
    have hMB : kronRangeLM η (M * B) = (K₂.orthogonalProjectionOnto (kronLeftCLM M x)).1 := by
      change kronLeftCLM (M * B) η = K₂.starProjection (kronLeftCLM M x)
      rw [kronSubmodule_starProj_comm η M x,
        show (K₂.starProjection x : H) = kronRangeLM η B from hB.symm]
      exact (congrFun (congrArg DFunLike.coe (kronLeftCLM_comp M B)) η).symm
    rw [hPsi_inner u _ _ hA hMB, hPsi_inner (Matrix.opSMulRight u M) _ _ hA hB]
    congr 1; apply congrArg OpMatrix.ofMatrix
    simpa [Matrix.opBimodule_def] using
      (Matrix.opBimodule_opBimodule Aᴴ (1 : Matrix (Fin n) (Fin n) ℂ) u M B).symm
  · intro u
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC (OperatorSpace.matrixNorm_nonneg _)) fun x ↦ ?_
    have h2 := (Psi u).le_opNorm (K₂.orthogonalProjectionOnto x)
    have h3 : ‖Psi u‖ ≤ C * OperatorSpace.matrixNorm ℂ n n u :=
      LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (OperatorSpace.matrixNorm_nonneg _)) _
    have h5 : ‖K₂.orthogonalProjectionOnto x‖ ≤ ‖x‖ := K₂.norm_orthogonalProjectionOnto_apply_le x
    calc ‖PsiExt u x‖ ≤ ‖K₁.subtypeL‖ * ‖Psi u (K₂.orthogonalProjectionOnto x)‖ :=
          K₁.subtypeL.le_opNorm _
      _ ≤ 1 * (‖Psi u‖ * ‖K₂.orthogonalProjectionOnto x‖) :=
          mul_le_mul K₁.norm_subtypeL_le h2 (norm_nonneg _) zero_le_one
      _ ≤ 1 * ((C * OperatorSpace.matrixNorm ℂ n n u) * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h3 h5 (norm_nonneg _) (mul_nonneg hC (OperatorSpace.matrixNorm_nonneg _)))
            zero_le_one
      _ = C * OperatorSpace.matrixNorm ℂ n n u * ‖x‖ := by ring
  · rintro u x₁ x₂ (hx₁ | hx₂)
    · have h0 : K₁.orthogonalProjectionOnto x₁ = 0 := by
        apply Subtype.ext; change K₁.starProjection x₁ = 0
        exact K₁.eq_starProjection_of_mem_orthogonal' (Submodule.zero_mem K₁) hx₁
          (zero_add x₁).symm
      rw [hPsiExt_inner, h0, inner_zero_left]
    · have h0 : K₂.orthogonalProjectionOnto x₂ = 0 := by
        apply Subtype.ext; change K₂.starProjection x₂ = 0
        exact K₂.eq_starProjection_of_mem_orthogonal' (Submodule.zero_mem K₂) hx₂
          (zero_add x₂).symm
      rw [hPsiExt_inner, h0, map_zero, inner_zero_right]
  · intro u
    have hξmem : ξ ∈ K₁ := ⟨1, by change kronLeftCLM 1 ξ = ξ; rw [kronLeftCLM_one]; rfl⟩
    have hηmem : η ∈ K₂ := ⟨1, by change kronLeftCLM 1 η = η; rw [kronLeftCLM_one]; rfl⟩
    have hξ1 : kronRangeLM ξ 1 = (K₁.orthogonalProjectionOnto ξ).1 := by
      change kronLeftCLM 1 ξ = K₁.starProjection ξ
      rw [Submodule.starProjection_eq_self_iff.mpr hξmem, kronLeftCLM_one]; rfl
    have hη1 : kronRangeLM η 1 = (K₂.orthogonalProjectionOnto η).1 := by
      change kronLeftCLM 1 η = K₂.starProjection η
      rw [Submodule.starProjection_eq_self_iff.mpr hηmem, kronLeftCLM_one]; rfl
    rw [hPsiExt_inner, hPsi_inner u _ _ hξ1 hη1]; simp

private lemma extractMatrixMap_of_bimoduleOp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [OperatorSpace ℂ V] {n : ℕ} [NeZero n] {C : ℝ}
    (PsiExt : Matrix (Fin n) (Fin n) V →
      EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n × Fin n))
    (hadd : ∀ u₁ u₂, PsiExt (u₁ + u₂) = PsiExt u₁ + PsiExt u₂)
    (hsmul : ∀ (c : ℂ) u, PsiExt (c • u) = c • PsiExt u)
    (hleft : ∀ M u, (kronLeftCLM M).comp (PsiExt u) = PsiExt (Matrix.opSMulLeft M u))
    (hright : ∀ u M, (PsiExt u).comp (kronLeftCLM M) = PsiExt (Matrix.opSMulRight u M))
    (hnorm : ∀ u, ‖PsiExt u‖ ≤ C * OperatorSpace.matrixNorm ℂ n n u) :
    ∃ (φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ),
      ∀ u : Matrix (Fin n) (Fin n) V,
        PsiExt u = (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.ofMatrix (u.map φ))).toEuclideanCLM := by
  let H := EuclideanSpace ℂ (Fin n × Fin n); let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let toBlock (T : H →L[ℂ] H) : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin n) (Fin n) ℂ) :=
    CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.toEuclideanCLMStarAlgEquiv.symm T)
  have htoBlock_kron (M : Matrix (Fin n) (Fin n) ℂ) :
      toBlock (kronLeftCLM M) = CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        M i j • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) := by
    rw [kronLeftCLM_eq_block]
    simp only [toBlock, ← CStarMatrix.toEuclideanCLMStarAlgEquiv_apply,
      StarAlgEquiv.symm_apply_apply]
  have hPsi_bim (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) (w : Matrix (Fin n) (Fin n) V) :
      PsiExt (Matrix.opBimodule M₁ w M₂) =
        (kronLeftCLM M₁ * PsiExt w) * kronLeftCLM M₂ := by
    rw [Matrix.opBimodule_def, ← hright (Matrix.opSMulLeft M₁ w) M₂, ← hleft M₁ w,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
  let φL : V →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := fun x ↦ toBlock (PsiExt (Matrix.single i₀ i₀ x)) i₀ i₀
      map_add' := fun x y ↦ by rw [Matrix.single_add, hadd]; simp only [toBlock, map_add]; rfl
      map_smul' := fun c x ↦ by
        rw [show Matrix.single i₀ i₀ (c • x) = c • Matrix.single i₀ i₀ x from by
          ext i j; simp [Matrix.single_apply], hsmul]
        simp only [toBlock, map_smul]; rfl }
  let φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ := φL.mkContinuous C fun x ↦ by
    have h1 := CStarMatrix.norm_entry_le_norm
      (M := toBlock (PsiExt (Matrix.single i₀ i₀ x))) (i := i₀) (j := i₀)
    have h2 : ‖toBlock (PsiExt (Matrix.single i₀ i₀ x))‖ = ‖PsiExt (Matrix.single i₀ i₀ x)‖ := by
      simp only [toBlock, StarAlgEquiv.norm_map]
    have h3 := hnorm (Matrix.single i₀ i₀ x); rw [OperatorSpace.matrixNorm_single] at h3
    exact h1.trans (h2.trans_le h3)
  refine ⟨φ, fun u ↦ ?_⟩
  suffices h : toBlock (PsiExt u) = CStarMatrix.ofMatrix (u.map φ) by
    have h2 : CStarMatrix.toEuclideanCLMStarAlgEquiv.symm (PsiExt u) =
        CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix (u.map φ)) := by
      rw [← h]; exact (CStarMatrix.blockNonUnitalStarAlgEquiv.apply_symm_apply _).symm
    rw [← CStarMatrix.toEuclideanCLMStarAlgEquiv_apply, ← h2]
    exact (CStarMatrix.toEuclideanCLMStarAlgEquiv.apply_symm_apply _).symm
  ext p q a b
  have hmul : toBlock (PsiExt (Matrix.single p q (u p q))) =
      toBlock (kronLeftCLM (Matrix.single p i₀ (1 : ℂ))) *
        toBlock (PsiExt (Matrix.single i₀ i₀ (u p q))) *
        toBlock (kronLeftCLM (Matrix.single i₀ q (1 : ℂ))) := by
    have hsing : Matrix.single p q (u p q) = Matrix.opBimodule (Matrix.single p i₀ (1 : ℂ))
        (Matrix.single i₀ i₀ (u p q)) (Matrix.single i₀ q (1 : ℂ)) := by
      rw [Matrix.opBimodule_single_single]; simp
    have hP : PsiExt (Matrix.single p q (u p q)) =
        (kronLeftCLM (Matrix.single p i₀ (1 : ℂ)) * PsiExt (Matrix.single i₀ i₀ (u p q))) *
          kronLeftCLM (Matrix.single i₀ q (1 : ℂ)) :=
      (congrArg PsiExt hsing).trans
        (hPsi_bim (Matrix.single p i₀ 1) (Matrix.single i₀ q 1) (Matrix.single i₀ i₀ (u p q)))
    have hB : toBlock (PsiExt (Matrix.single p q (u p q))) =
        toBlock ((kronLeftCLM (Matrix.single p i₀ (1 : ℂ)) *
            PsiExt (Matrix.single i₀ i₀ (u p q))) *
          kronLeftCLM (Matrix.single i₀ q (1 : ℂ))) := congrArg toBlock hP
    rw [hB]; simp only [toBlock, map_mul]
  have hproj : toBlock (kronLeftCLM (Matrix.single p p (1 : ℂ))) * toBlock (PsiExt u) *
      toBlock (kronLeftCLM (Matrix.single q q (1 : ℂ))) =
      toBlock (PsiExt (Matrix.single p q (u p q))) := by
    have hsing2 : Matrix.single p q (u p q) =
        Matrix.opBimodule (Matrix.single p p (1 : ℂ)) u (Matrix.single q q (1 : ℂ)) := by
      rw [Matrix.opBimodule_single_single]
    have hP : PsiExt (Matrix.single p q (u p q)) =
        (kronLeftCLM (Matrix.single p p (1 : ℂ)) * PsiExt u) *
          kronLeftCLM (Matrix.single q q (1 : ℂ)) :=
      (congrArg PsiExt hsing2).trans
        (hPsi_bim (Matrix.single p p 1) (Matrix.single q q 1) u)
    have hB : toBlock (PsiExt (Matrix.single p q (u p q))) =
        toBlock ((kronLeftCLM (Matrix.single p p (1 : ℂ)) * PsiExt u) *
          kronLeftCLM (Matrix.single q q (1 : ℂ))) := congrArg toBlock hP
    rw [hB]; simp only [toBlock, map_mul]
  have hlhs : (toBlock (kronLeftCLM (Matrix.single p p 1)) * toBlock (PsiExt u) *
      toBlock (kronLeftCLM (Matrix.single q q 1))) p q a b = toBlock (PsiExt u) p q a b := by
    rw [htoBlock_kron, htoBlock_kron]
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [hr.symm])
      (fun hq ↦ absurd (Finset.mem_univ q) hq),
      Finset.sum_eq_single p (fun s _ hs ↦ by simp [hs.symm])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]
    simp
  have hrhs : (toBlock (kronLeftCLM (Matrix.single p i₀ 1)) *
      toBlock (PsiExt (Matrix.single i₀ i₀ (u p q))) *
      toBlock (kronLeftCLM (Matrix.single i₀ q 1))) p q a b = φ (u p q) a b := by
    rw [htoBlock_kron, htoBlock_kron]
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single i₀ (fun r _ hr ↦ by simp [hr.symm])
      (fun h ↦ absurd (Finset.mem_univ i₀) h),
      Finset.sum_eq_single i₀ (fun s _ hs ↦ by simp [hs.symm])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp [φ, φL]
  have happ := congrArg (fun X : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin n) (Fin n) ℂ) ↦
    X p q a b) hproj
  rw [hlhs, hmul, hrhs] at happ; exact happ

/-- **Hilbert-space bimodule extraction**: given `F : StrongDual ℂ (OpMatrix ℂ n n V)` and vectors
`ξ η : EuclideanSpace ℂ (Fin n × Fin n)` satisfying `‖F(Aᴴ u B)‖ ≤ C ‖(A ⊗ I) ξ‖ ‖(B ⊗ I) η‖ ‖u‖`,
there exists `φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` compressed to the row-slice spans of `ξ`
and `η` whose block amplification realizes `F(Aᴴ w B) = ⟪(A ⊗ I) ξ, φ_k(w) (B ⊗ I) η⟫`. -/
theorem exists_bimodule_inner_eq_of_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [OperatorSpace ℂ V] {n : ℕ} [NeZero n]
    (F : StrongDual ℂ (OpMatrix ℂ n n V))
    (ξ η : EuclideanSpace ℂ (Fin n × Fin n)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (u : Matrix (Fin n) (Fin n) V),
      ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))‖ ≤
        C * ‖kronLeftCLM A ξ‖ * ‖kronLeftCLM B η‖ * OperatorSpace.matrixNorm ℂ n n u) :
    ∃ (φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ),
      (∀ (x : V), (φ x).toEuclideanCLM =
        (Submodule.span ℂ (Set.range fun j : Fin n ↦ rowSlice ξ j)).starProjection.comp
          ((φ x).toEuclideanCLM.comp
            (Submodule.span ℂ (Set.range fun j : Fin n ↦ rowSlice η j)).starProjection)) ∧
      (∀ (k : ℕ) (w : Matrix (Fin k) (Fin k) V) (A B : Matrix (Fin k) (Fin n) ℂ),
        ⟪kronLeftCLM A ξ, (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.ofMatrix (w.map φ))).toEuclideanCLM (kronLeftCLM B η)⟫_ℂ =
          F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ w B))) ∧
      (∀ u : Matrix (Fin n) (Fin n) V,
        F (OpMatrix.ofMatrix u) = ⟪ξ, (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.ofMatrix (u.map φ))).toEuclideanCLM η⟫_ℂ) := by
  classical
  obtain ⟨PsiExt, hadd, hsmul, hleft, hright, hnorm, horth, hbase⟩ :=
    exists_bimoduleOp_of_bound F ξ η hC hbound
  obtain ⟨φ, hPsiExt_eq⟩ :=
    extractMatrixMap_of_bimoduleOp PsiExt hadd hsmul hleft hright hnorm
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩; let H := EuclideanSpace ℂ (Fin n × Fin n)
  let U₁ := Submodule.span ℂ (Set.range fun j : Fin n ↦ rowSlice ξ j)
  let U₂ := Submodule.span ℂ (Set.range fun j : Fin n ↦ rowSlice η j)
  let liftVec (v : EuclideanSpace ℂ (Fin n)) : H :=
    WithLp.toLp 2 fun x : Fin n × Fin n ↦ if x.1 = i₀ then v.ofLp x.2 else 0
  have hinner_lift (x : V) (z y : EuclideanSpace ℂ (Fin n)) :
      ⟪z, (φ x).toEuclideanCLM y⟫_ℂ =
        ⟪liftVec z, PsiExt (Matrix.single i₀ i₀ x) (liftVec y)⟫_ℂ := by
    rw [hPsiExt_eq, CStarMatrix.inner_toEuclideanCLM_apply, CStarMatrix.inner_toEuclideanCLM_apply]
    simp only [Fintype.sum_prod_type, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
      CStarMatrix.ofMatrix_apply, Matrix.map_apply, liftVec]
    rw [Finset.sum_eq_single i₀ (fun p _ hp ↦ Finset.sum_eq_zero fun a _ ↦
        Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hp])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_eq_single i₀ (fun q _ hq ↦
        Finset.sum_eq_zero fun b _ ↦ by simp [hq]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp
  have hlift_orth (ζ : EuclideanSpace ℂ (Fin n × Fin n)) (v : EuclideanSpace ℂ (Fin n))
      (hv : v ∈ (Submodule.span ℂ (Set.range fun j : Fin n ↦ rowSlice ζ j))ᗮ) :
      liftVec v ∈ (LinearMap.range (kronRangeLM ζ))ᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨A, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [Pi.star_apply, kronRangeLM, LinearMap.coe_mk, AddHom.coe_mk, kronLeftCLM_ofLp,
      liftVec]
    rw [Finset.sum_eq_single i₀ (fun p _ hp ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hp])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp only [↓reduceIte, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : ⟪v, rowSlice ζ j⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hj
    calc ∑ a : Fin n, A i₀ j * ζ.ofLp (j, a) * star (v.ofLp a)
        = A i₀ j * ∑ a : Fin n, ζ.ofLp (j, a) * star (v.ofLp a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = A i₀ j * 0 := by rw [← hj]; rfl
      _ = 0 := mul_zero _
  have hQ₁_comp (x : V) : (φ x).toEuclideanCLM =
      U₁.starProjection.comp ((φ x).toEuclideanCLM.comp U₂.starProjection) := by
    have hU₁_sa : U₁.starProjection.adjoint = U₁.starProjection :=
      ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦
        U₁.inner_starProjection_left_eq_right u v).symm
    refine ContinuousLinearMap.ext fun y ↦ ?_; apply ext_inner_left ℂ; intro z
    conv_rhs => rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, hU₁_sa]
    have hz1 : ⟪z - U₁.starProjection z, (φ x).toEuclideanCLM y⟫_ℂ = 0 := by
      rw [hinner_lift]
      exact horth _ _ _ (Or.inl (hlift_orth ξ _ (U₁.sub_starProjection_mem_orthogonal z)))
    have hy1 : ⟪U₁.starProjection z, (φ x).toEuclideanCLM (y - U₂.starProjection y)⟫_ℂ = 0 := by
      rw [hinner_lift]
      exact horth _ _ _ (Or.inr (hlift_orth η _ (U₂.sub_starProjection_mem_orthogonal y)))
    rw [inner_sub_left] at hz1; rw [map_sub, inner_sub_right] at hy1
    exact (sub_eq_zero.mp hz1).trans (sub_eq_zero.mp hy1)
  have hbase_phi (u : Matrix (Fin n) (Fin n) V) :
      F (OpMatrix.ofMatrix u) = ⟪ξ, (CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.ofMatrix (u.map φ))).toEuclideanCLM η⟫_ℂ := by
    rw [← hPsiExt_eq]; exact hbase u
  refine ⟨φ, hQ₁_comp, fun k w A B ↦ ?_, hbase_phi⟩
  rw [inner_block_kronLeftCLM, ← hbase_phi (Matrix.opBimodule Aᴴ w B)]

end OpMatrix

end
