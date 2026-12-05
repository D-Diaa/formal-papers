module

public import PaperLib.Geometry.Riemannian.SecondKindCurvature
public import PaperLib.Geometry.Riemannian.RiemannBochner

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import Mathlib.Tactic

/-!
# Cubic Curvature Identities and Exact Bochner Formula for the Second Kind

This module under standard Lean axioms establishes the spectral resolution of the curvature
operator of the second kind `R̊(W)` for Ricci-free algebraic curvature tensors, the pure Weyl
cubic trace identity relating `∑ j, μ_j * ‖S_j · W‖_HS²` and `∑ j, μ_j^3` to
`quadCubicI₁ W - 4 quadCubicI₂ W`, constant-curvature perturbation formulas for `quadCubicI₁`,
`quadCubicI₂`, and `quadHilbertSchmidtNormSq`, and the exact Einstein Bochner identity in terms
of the second-kind eigenvalues on manifolds of dimension `n ≥ 3`.
-/

public section

noncomputable section

open Bundle CovariantDerivative LinearMap.BilinForm Manifold Module TauCeti TauCeti.Manifold
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti

namespace RiemannianGeometry

private abbrev QuadForm (W : Type*) [AddCommGroup W] [Module ℝ W] :=
  W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ

private abbrev R₀ (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : QuadForm W :=
  (1 / 2 : ℝ) • LinearMap.BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)

private lemma sum_congr₂ {ι : Type*} [Fintype ι] {F G : ι → ι → ℝ} (h : ∀ i j, F i j = G i j) :
    (∑ i, ∑ j, F i j) = ∑ i, ∑ j, G i j :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j

private lemma sum_congr₄ {ι : Type*} [Fintype ι] {F G : ι → ι → ι → ι → ℝ}
    (h : ∀ i j k l, F i j k l = G i j k l) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, G i j k l :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sum_congr₂ (h i j)

private lemma sum_congr₆ {ι : Type*} [Fintype ι] {F G : ι → ι → ι → ι → ι → ι → ℝ}
    (h : ∀ a b c d p q, F a b c d p q = G a b c d p q) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, F a b c d p q) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, G a b c d p q :=
  Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ sum_congr₄ (h a b)

private lemma mul_sum₂ {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ι → ℝ) :
    c * ∑ i, ∑ j, f i j = ∑ i, ∑ j, c * f i j := by simp_rw [Finset.mul_sum]

private lemma mul_sum₄ {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ι → ι → ι → ℝ) :
    c * ∑ a, ∑ b, ∑ d, ∑ e, f a b d e = ∑ a, ∑ b, ∑ d, ∑ e, c * f a b d e := by
  simp_rw [Finset.mul_sum]

private lemma mul_sum₆ {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ι → ι → ι → ι → ι → ℝ) :
    c * ∑ a, ∑ b, ∑ d, ∑ e, ∑ p, ∑ q, f a b d e p q =
      ∑ a, ∑ b, ∑ d, ∑ e, ∑ p, ∑ q, c * f a b d e p q := by simp_rw [Finset.mul_sum]

private lemma sum_add_distrib₆ {ι : Type*} [Fintype ι] (f g : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, (f a b c d p q + g a b c d p q)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, f a b c d p q) +
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, g a b c d p q) := by simp_rw [Finset.sum_add_distrib]

private lemma sum3_pull_last {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℝ) : (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  simp_rw [Finset.sum_comm (s := Finset.univ) (f := fun b c ↦ F _ b c)]; exact Finset.sum_comm

private lemma sum4_pull_last {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := by
  simp_rw [sum3_pull_last (fun b c d ↦ F _ b c d)]; exact Finset.sum_comm

private lemma sum5_pull_last {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d e := by
  simp_rw [sum4_pull_last (fun b c d e ↦ F _ b c d e)]; exact Finset.sum_comm

private lemma sum_swap_pairs {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  have h1 (i : ι) : (∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ j, F i j k l :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  simp_rw [h1]; exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

private lemma sum_pull_56 {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, F a b c d p q) =
      ∑ p, ∑ q, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d p q := by
  simp_rw [sum_swap_pairs (F _ _)]; exact sum_swap_pairs fun a b p q ↦ ∑ c, ∑ d, F a b c d p q

private lemma sum6_swap_34_56 {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, F a b c d p q) =
      ∑ a, ∑ b, ∑ p, ∑ q, ∑ c, ∑ d, F a b c d p q :=
  sum_congr₂ fun _ _ ↦ sum_swap_pairs _

private lemma sum_push_1_past_5 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ι → κ → κ → κ → κ → κ → ℝ) :
    (∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, F i a k l p q) =
      ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, ∑ i, F i a k l p q := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm

private lemma sum6_pull_idx {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ι → κ → κ → κ → κ → κ → κ → ℝ) :
    (∑ j : ι, ∑ i : κ, ∑ a : κ, ∑ k : κ, ∑ l : κ, ∑ p : κ, ∑ q : κ, F j i a k l p q) =
      ∑ i : κ, ∑ a : κ, ∑ k : κ, ∑ l : κ, ∑ p : κ, ∑ q : κ, ∑ j : ι, F j i a k l p q := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_push_1_past_5 (fun j a k l p q ↦ F j i a k l p q)

private lemma ricci_contract_24 {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {T : QuadForm W}
    (hT : IsAlgebraicCurvatureTensor T) (htr : algebraicRicci T = 0)
    (b : OrthonormalBasis ι ℝ W) (u v : W) : ∑ k, T u (b k) v (b k) = 0 := by
  have h0 := congrArg (fun B : LinearMap.BilinForm ℝ W ↦ B u v) htr
  rw [algebraicRicci_eq_sum T b, LinearMap.zero_apply, LinearMap.zero_apply] at h0
  rw [show (∑ k, T u (b k) v (b k)) = -∑ k, T (b k) u v (b k) by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hT.antisymm_first u (b k) v (b k), h0, neg_zero]

private lemma sum_diag_13_24_eq_zero {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {T : QuadForm W}
    (hT : IsAlgebraicCurvatureTensor T) (htr : algebraicRicci T = 0)
    (b : OrthonormalBasis ι ℝ W) : ∑ p, ∑ q, T (b p) (b q) (b p) (b q) = 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [show ∑ p, T (b p) (b q) (b p) (b q) = ∑ p, T (b q) (b p) (b q) (b p) from
    Finset.sum_congr rfl fun p _ ↦ by
      rw [hT.antisymm_first (b p) (b q) (b p) (b q), hT.antisymm_last (b q) (b p) (b p) (b q),
        neg_neg], ricci_contract_24 hT htr b (b q) (b q)]

/-! ### 1. Spectral Resolution of the Curvature Operator of the Second Kind -/

section SpectralResolution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private lemma toEnd_symRankOne (u v x : W) :
    (symRankOne W u v).toEnd x = (1 / 2 : ℝ) • (⟪u, x⟫_ℝ • v + ⟪v, x⟫_ℝ • u) := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [SymmetricTwoTensor.inner_toEnd_left, symRankOne_apply]
  simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real]

private lemma barCurvatureOp_metricTwoTensor_of_ricci_eq_zero {T : QuadForm W}
    (hT : IsAlgebraicCurvatureTensor T) (htr : algebraicRicci T = 0) :
    barCurvatureOp T (metricTwoTensor W) = 0 := by
  let b := stdOrthonormalBasis ℝ W; ext u v
  rw [barCurvatureOp_apply hT b, toEnd_metricTwoTensor]
  simp only [LinearMap.id_apply, SymmetricTwoTensor.zero_apply]
  exact ricci_contract_24 hT htr b u v

private lemma barCurvatureOp_symRankOne {T : QuadForm W} (hT : IsAlgebraicCurvatureTensor T)
    (u v w z : W) :
    barCurvatureOp T (symRankOne W u v) w z = (1 / 2 : ℝ) * (T u w v z + T u z v w) := by
  let b := stdOrthonormalBasis ℝ W; rw [barCurvatureOp_apply hT b]
  have hterm (k : Fin (finrank ℝ W)) : T w (b k) z ((symRankOne W u v).toEnd (b k)) =
      (1 / 2 : ℝ) * (⟪u, b k⟫_ℝ * T w (b k) z v + ⟪v, b k⟫_ℝ * T w (b k) z u) := by
    rw [toEnd_symRankOne, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum (x y : W) : ∑ k, ⟪x, b k⟫_ℝ * T w (b k) z y = T w x z y := by
    conv_rhs => rw [← b.sum_repr' x]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      real_inner_comm (b _)]
  rw [hsum u v, hsum v u, hT.antisymm_first w u z v, hT.antisymm_last u w z v,
    hT.swap_pairs w v z u, hT.antisymm_first z u w v, hT.antisymm_last u z w v]; ring

/-- **Spectral resolution on `S₀²(W)` for Ricci-free curvature tensors**: for an algebraic
curvature tensor `W_ten` with `algebraicRicci W_ten = 0` (`1 ≤ dim W`) and any orthonormal
eigenbasis `{S_j}` of `curvatureOpSecondKind W_ten` with eigenvalues `μ_j`,
`∑ j, μ_j * (S_j u v) * (S_j w z) = (1 / 2) * (W_ten u w v z + W_ten u z v w)`. -/
theorem sum_eigenvalue_mul_eigenbasis_traceless {ι : Type*} [Fintype ι]
    {W_ten : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hW : IsAlgebraicCurvatureTensor W_ten)
    (htr : algebraicRicci W_ten = 0) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) (μ : ι → ℝ)
    (heig : ∀ j, curvatureOpSecondKind W_ten (S j) = μ j • S j) (u v w z : W) :
    ∑ j, μ j * (S j : SymmetricTwoTensor W) u v * (S j : SymmetricTwoTensor W) w z =
      (1 / 2 : ℝ) * (W_ten u w v z + W_ten u z v w) := by
  let P := (tracelessSubspace W).orthogonalProjectionOnto
  have hcoeff (j : ι) (x y : W) :
      (S j : SymmetricTwoTensor W) x y = ⟪S j, P (symRankOne W x y)⟫_ℝ := by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_symRankOne_left]
  have hterm (j : ι) :
      μ j * (S j : SymmetricTwoTensor W) u v * (S j : SymmetricTwoTensor W) w z =
        ⟪curvatureOpSecondKind W_ten (P (symRankOne W u v)), S j⟫_ℝ *
          ⟪S j, P (symRankOne W w z)⟫_ℝ := by
    rw [hcoeff j u v, hcoeff j w z]; congr 1
    calc μ j * ⟪S j, P (symRankOne W u v)⟫_ℝ
        = ⟪μ j • S j, P (symRankOne W u v)⟫_ℝ := (real_inner_smul_left _ _ _).symm
      _ = ⟪curvatureOpSecondKind W_ten (S j), P (symRankOne W u v)⟫_ℝ := by rw [heig j]
      _ = ⟪S j, curvatureOpSecondKind W_ten (P (symRankOne W u v))⟫_ℝ :=
          isSymmetric_curvatureOpSecondKind hW _ _
      _ = ⟪curvatureOpSecondKind W_ten (P (symRankOne W u v)), S j⟫_ℝ := real_inner_comm _ _
  simp_rw [hterm]
  rw [S.sum_inner_mul_inner, inner_curvatureOpSecondKind_eq]
  simp only [P, Submodule.coe_orthogonalProjectionOnto_apply]
  rw [starProjection_symRankOne u v hn, starProjection_symRankOne w z hn, map_sub, map_smul,
    barCurvatureOp_metricTwoTensor_of_ricci_eq_zero hW htr, smul_zero, sub_zero,
    inner_sub_right, inner_smul_right,
    inner_metricTwoTensor_eq_zero_of_mem_tracelessSubspace (W := W)
      (barCurvatureOp_mem_tracelessSubspace_of_ricci_eq_zero hW htr _),
    mul_zero, sub_zero, inner_symRankOne_left, barCurvatureOp_symRankOne hW]

end SpectralResolution

/-! ### 2. Pure Weyl Cubic Trace Identity -/

section WeylCubicIdentity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- Skew contraction identity: for any algebraic curvature tensor `T` and skew-symmetric array
`A u v = -A v u`, `2 * ∑ u v, T (e u) w (e v) z * A u v = ∑ u v, T (e u) (e v) w z * A u v`. -/
theorem sum_skew_curvature_contract {ι : Type*} [Fintype ι]
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T)
    (e : ι → W) (A : ι → ι → ℝ) (hA : ∀ u v, A v u = -A u v) (w z : W) :
    2 * ∑ u, ∑ v, T (e u) w (e v) z * A u v = ∑ u, ∑ v, T (e u) (e v) w z * A u v := by
  have hswap : ∑ u, ∑ v, T (e u) w (e v) z * A u v = -∑ u, ∑ v, T (e u) z (e v) w * A u v := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hT.swap_pairs (e u) w (e v) z, hA u v]; ring
  rw [two_mul]; nth_rw 2 [hswap]
  simp_rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← sub_mul]
  refine sum_congr₂ fun u v ↦ ?_
  have hc := hT.cyclic_eq_zero (e u) (e v) w z
  rw [hT.swap_pairs (e v) w (e u) z, hT.antisymm_first w (e u) (e v) z] at hc
  rw [show T (e u) w (e v) z - T (e u) z (e v) w = T (e u) (e v) w z by linarith]

/-- Bridge identity expressing the contracted cubic sum in terms of `quadCubicI₁ T`:
`∑ u v p q r s, T_{u v p q} T_{u v r s} T_{p r q s} = (1 / 2) * quadCubicI₁ T`. -/
theorem sum_quad_bridge_I₁ {ι : Type*} [Fintype ι]
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hT : IsAlgebraicCurvatureTensor T)
    (b : OrthonormalBasis ι ℝ W) :
    ∑ u, ∑ v, ∑ p, ∑ q, ∑ r, ∑ s,
        T (b u) (b v) (b p) (b q) * T (b u) (b v) (b r) (b s) * T (b p) (b r) (b q) (b s) =
      (1 / 2 : ℝ) * quadCubicI₁ T := by
  let t (i j k l : ι) : ℝ := T (b i) (b j) (b k) (b l)
  have hpair (u v r s : ι) :
      2 * ∑ p, ∑ q, t u v p q * t u v r s * t p r q s =
        ∑ p, ∑ q, t u v p q * t u v r s * t p q r s := by
    have hs := sum_skew_curvature_contract hT b (fun p q ↦ t u v p q)
      (fun p q ↦ hT.antisymm_last (b u) (b v) (b q) (b p)) (b r) (b s)
    rw [show (∑ p, ∑ q, t u v p q * t u v r s * t p r q s) =
        t u v r s * ∑ p, ∑ q, t p r q s * t u v p q from
      by rw [mul_sum₂]; exact sum_congr₂ fun _ _ ↦ by ring,
      ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, hs, mul_sum₂]
    exact sum_congr₂ fun _ _ ↦ by ring
  have h2 : 2 * ∑ u, ∑ v, ∑ p, ∑ q, ∑ r, ∑ s, t u v p q * t u v r s * t p r q s =
      quadCubicI₁ T := by
    have hL := sum6_swap_34_56 (fun u v p q r s ↦ t u v p q * t u v r s * t p r q s)
    have hR := sum6_swap_34_56 (fun u v p q r s ↦ t u v p q * t u v r s * t p q r s)
    rw [quadCubicI₁_eq_sum T b]; dsimp only [t] at hL hR hpair ⊢
    rw [hL, hR, mul_sum₄]; exact sum_congr₄ hpair
  linarith

private def slotQuad₁ (S : SymmetricTwoTensor W) (T : QuadForm W) : QuadForm W := T ∘ₗ S.toEnd

private def slotQuad₂ (S : SymmetricTwoTensor W) (T : QuadForm W) : QuadForm W :=
  (T.flip ∘ₗ S.toEnd).flip

private def quadMap34 (L : (W →ₗ[ℝ] W →ₗ[ℝ] ℝ) →ₗ[ℝ] (W →ₗ[ℝ] W →ₗ[ℝ] ℝ))
    (T : QuadForm W) : QuadForm W :=
  LinearMap.mk₂ ℝ (fun u v ↦ L (T u v))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private def slotQuad₃ (S : SymmetricTwoTensor W) (T : QuadForm W) : QuadForm W :=
  quadMap34 (LinearMap.lcomp ℝ (W →ₗ[ℝ] ℝ) S.toEnd) T

private def slotQuad₄ (S : SymmetricTwoTensor W) (T : QuadForm W) : QuadForm W :=
  quadMap34 ⟨⟨fun B ↦ (B.flip ∘ₗ S.toEnd).flip, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ T

private lemma slotQuad₁_basis {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (T : QuadForm W) (b : OrthonormalBasis ι ℝ W) (i a k l : ι) :
    slotQuad₁ S T (b i) (b a) (b k) (b l) = ∑ p, T (b p) (b a) (b k) (b l) * S (b i) (b p) := by
  change T (S.toEnd (b i)) (b a) (b k) (b l) = _; simp [S.toEnd_apply_eq_sum b, mul_comm]

private lemma slotQuad₂_basis {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (T : QuadForm W) (b : OrthonormalBasis ι ℝ W) (i a k l : ι) :
    slotQuad₂ S T (b i) (b a) (b k) (b l) = ∑ p, T (b i) (b p) (b k) (b l) * S (b a) (b p) := by
  change T (b i) (S.toEnd (b a)) (b k) (b l) = _; simp [S.toEnd_apply_eq_sum b, mul_comm]

private lemma slotQuad₃_basis {ι : Type*} [Fintype ι] (S : SymmetricTwoTensor W)
    (T : QuadForm W) (b : OrthonormalBasis ι ℝ W) (i a k l : ι) :
    slotQuad₃ S T (b i) (b a) (b k) (b l) = ∑ p, T (b i) (b a) (b p) (b l) * S (b k) (b p) := by
  change T (b i) (b a) (S.toEnd (b k)) (b l) = _; simp [S.toEnd_apply_eq_sum b, mul_comm]

private lemma quadHS_neg12 (F F' G G' : QuadForm W)
    (hF : ∀ u v w z, F' u v w z = -F v u w z) (hG : ∀ u v w z, G' u v w z = -G v u w z) :
    quadHilbertSchmidtInner F' G' = quadHilbertSchmidtInner F G := by
  let b := stdOrthonormalBasis ℝ W
  rw [quadHilbertSchmidtInner_eq_sum _ _ b, quadHilbertSchmidtInner_eq_sum _ _ b, Finset.sum_comm]
  exact sum_congr₄ fun _ _ _ _ ↦ by rw [hF, hG, neg_mul_neg]

private lemma quadHS_neg34 (F F' G G' : QuadForm W)
    (hF : ∀ u v w z, F' u v w z = -F u v z w) (hG : ∀ u v w z, G' u v w z = -G u v z w) :
    quadHilbertSchmidtInner F' G' = quadHilbertSchmidtInner F G := by
  let b := stdOrthonormalBasis ℝ W
  rw [quadHilbertSchmidtInner_eq_sum _ _ b, quadHilbertSchmidtInner_eq_sum _ _ b]
  exact sum_congr₂ fun _ _ ↦ Finset.sum_comm.trans
    (sum_congr₂ fun _ _ ↦ by rw [hF, hG, neg_mul_neg])

private lemma quadHS_swapPairs (F F' G G' : QuadForm W)
    (hF : ∀ u v w z, F' u v w z = F w z u v) (hG : ∀ u v w z, G' u v w z = G w z u v) :
    quadHilbertSchmidtInner F' G' = quadHilbertSchmidtInner F G := by
  let b := stdOrthonormalBasis ℝ W
  rw [quadHilbertSchmidtInner_eq_sum _ _ b, quadHilbertSchmidtInner_eq_sum _ _ b, sum_swap_pairs]
  exact sum_congr₄ fun _ _ _ _ ↦ by rw [hF, hG]

private lemma quadHilbertSchmidtNormSq_symActionQuad_expand {T : QuadForm W}
    (hT : IsAlgebraicCurvatureTensor T) (S : SymmetricTwoTensor W) :
    quadHilbertSchmidtNormSq (symActionQuad S T) =
      4 * quadHilbertSchmidtNormSq (slotQuad₁ S T) +
      4 * quadHilbertSchmidtInner (slotQuad₁ S T) (slotQuad₂ S T) +
      8 * quadHilbertSchmidtInner (slotQuad₁ S T) (slotQuad₃ S T) := by
  let A₁ := slotQuad₁ S T; let A₂ := slotQuad₂ S T
  let A₃ := slotQuad₃ S T; let A₄ := slotQuad₄ S T
  have h22 := quadHS_neg12 A₁ A₂ A₁ A₂ (fun _ _ _ _ ↦ hT.1 _ _ _ _) (fun _ _ _ _ ↦ hT.1 _ _ _ _)
  have h33 := quadHS_swapPairs A₁ A₃ A₁ A₃ (fun _ _ _ _ ↦ hT.3 _ _ _ _)
    (fun _ _ _ _ ↦ hT.3 _ _ _ _)
  have h44 := (quadHS_swapPairs A₂ A₄ A₂ A₄ (fun _ _ _ _ ↦ hT.3 _ _ _ _)
    (fun _ _ _ _ ↦ hT.3 _ _ _ _)).trans h22
  have h34 := quadHS_swapPairs A₁ A₃ A₂ A₄ (fun _ _ _ _ ↦ hT.3 _ _ _ _)
    (fun _ _ _ _ ↦ hT.3 _ _ _ _)
  have h14 := quadHS_neg34 A₁ A₁ A₃ A₄ (fun _ _ _ _ ↦ hT.2 _ _ _ _) (fun _ _ _ _ ↦ hT.2 _ _ _ _)
  have h23 := quadHS_neg12 A₁ A₂ A₃ A₃ (fun _ _ _ _ ↦ hT.1 _ _ _ _) (fun _ _ _ _ ↦ hT.1 _ _ _ _)
  have h24 := (quadHS_neg12 A₁ A₂ A₄ A₄ (fun _ _ _ _ ↦ hT.1 _ _ _ _)
    (fun _ _ _ _ ↦ hT.1 _ _ _ _)).trans h14
  have hsplit : symActionQuad S T = A₁ + A₂ + A₃ + A₄ := by
    ext u v w z; simp only [symActionQuad_apply, LinearMap.add_apply]; rfl
  rw [hsplit, quadHilbertSchmidtNormSq_def]
  simp only [quadHilbertSchmidtInner_add_left, quadHilbertSchmidtInner_add_right]
  rw [h22, h33, h44, quadHilbertSchmidtInner_comm A₂ A₁, quadHilbertSchmidtInner_comm A₃ A₁,
    quadHilbertSchmidtInner_comm A₄ A₁, quadHilbertSchmidtInner_comm A₃ A₂,
    quadHilbertSchmidtInner_comm A₄ A₂, quadHilbertSchmidtInner_comm A₄ A₃, h34, h14, h23, h24]
  simp only [← quadHilbertSchmidtNormSq_def]; ring

private lemma sum_slot1_eigenvalue {ι : Type*} [Fintype ι] {W_ten : QuadForm W}
    (hW : IsAlgebraicCurvatureTensor W_ten) (htr : algebraicRicci W_ten = 0) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) (μ : ι → ℝ)
    (heig : ∀ j, curvatureOpSecondKind W_ten (S j) = μ j • S j) :
    ∑ j, μ j * quadHilbertSchmidtNormSq (slotQuad₁ (S j : SymmetricTwoTensor W) W_ten) = 0 := by
  let b := stdOrthonormalBasis ℝ W
  let w (i j k l) := W_ten (b i) (b j) (b k) (b l)
  let s (j : ι) (i k) := (S j : SymmetricTwoTensor W) (b i) (b k)
  have hterm (j : ι) : μ j * quadHilbertSchmidtNormSq (slotQuad₁ (S j : SymmetricTwoTensor W)
      W_ten) = ∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q,
        w p a k l * w q a k l * (μ j * s j i p * s j i q) := by
    rw [quadHilbertSchmidtNormSq_eq_sum _ b, mul_sum₄]
    simp_rw [sq, slotQuad₁_basis, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr₆ fun _ _ _ _ _ _ ↦ by dsimp only [w, s]; ring
  have hinner (i a k l p q) : ∑ j, w p a k l * w q a k l * (μ j * s j i p * s j i q) =
      w p a k l * w q a k l * ((1 / 2 : ℝ) * (w i i p q + w i q p i)) := by
    dsimp only [w, s]; rw [← Finset.mul_sum, sum_eigenvalue_mul_eigenbasis_traceless hW htr hn S μ
      heig]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum6_pull_idx, sum_congr₆ hinner, sum_push_1_past_5]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  dsimp only [w]; simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, hW.diag_first,
    Finset.sum_const_zero, zero_add, ← algebraicRicci_eq_sum W_ten b (b q) (b p), htr,
    LinearMap.zero_apply, mul_zero]

private lemma sum_slot1_slot2_eigenvalue {ι : Type*} [Fintype ι] {W_ten : QuadForm W}
    (hW : IsAlgebraicCurvatureTensor W_ten) (htr : algebraicRicci W_ten = 0) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) (μ : ι → ℝ)
    (heig : ∀ j, curvatureOpSecondKind W_ten (S j) = μ j • S j) :
    ∑ j, μ j * quadHilbertSchmidtInner (slotQuad₁ (S j : SymmetricTwoTensor W) W_ten)
        (slotQuad₂ (S j : SymmetricTwoTensor W) W_ten) = (3 / 4 : ℝ) * quadCubicI₁ W_ten := by
  let b := stdOrthonormalBasis ℝ W
  let w (i j k l) := W_ten (b i) (b j) (b k) (b l)
  let s (j : ι) (i k) := (S j : SymmetricTwoTensor W) (b i) (b k)
  have hterm (j : ι) : μ j * quadHilbertSchmidtInner (slotQuad₁ (S j : SymmetricTwoTensor W) W_ten)
        (slotQuad₂ (S j : SymmetricTwoTensor W) W_ten) =
      ∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, w p a k l * w i q k l * (μ j * s j i p * s j a q) := by
    rw [quadHilbertSchmidtInner_eq_sum _ _ b, mul_sum₄]
    simp_rw [slotQuad₁_basis, slotQuad₂_basis, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr₆ fun _ _ _ _ _ _ ↦ by dsimp only [w, s]; ring
  have hinner (i a k l p q) : ∑ j, w p a k l * w i q k l * (μ j * s j i p * s j a q) =
      (1 / 2 : ℝ) * (w p a k l * w i q k l * w i a p q + w p a k l * w i q k l * w i q p a) := by
    dsimp only [w, s]
    rw [← Finset.mul_sum, sum_eigenvalue_mul_eigenbasis_traceless hW htr hn S μ heig]; ring
  have hT₁ : (∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, w p a k l * w i q k l * w i a p q) =
      (1 / 2 : ℝ) * quadCubicI₁ W_ten := by
    have hre1 : (∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, w p a k l * w i q k l * w i a p q) =
        ∑ k, ∑ l, ∑ p, ∑ a, ∑ i, ∑ q, w k l p a * w k l i q * w i a p q := by
      rw [sum_swap_pairs fun i a k l ↦ ∑ p, ∑ q, _]; refine sum_congr₂ fun k l ↦ ?_
      rw [sum3_pull_last fun i a p ↦ ∑ q, _]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      refine Finset.sum_comm.trans (sum_congr₂ fun a i ↦ Finset.sum_congr rfl fun q _ ↦ ?_)
      dsimp only [w]; rw [hW.swap_pairs (b p) (b a) (b k) (b l),
        hW.swap_pairs (b i) (b q) (b k) (b l)]
    have hdec (k l p a i q) : w k l p a * w k l i q * w i a p q =
        w i q k l * w i q p a * w k l p a - w k l p a * w k l i q * w p i a q := by
      dsimp only [w]; have hc := hW.cyclic_eq_zero (b i) (b a) (b p) (b q)
      rw [hW.swap_pairs (b a) (b p) (b i) (b q), hW.antisymm_last (b i) (b q) (b a) (b p)] at hc
      rw [show W_ten (b i) (b a) (b p) (b q) =
        W_ten (b i) (b q) (b p) (b a) - W_ten (b p) (b i) (b a) (b q) by linarith,
        hW.swap_pairs (b k) (b l) (b i) (b q)]; ring
    rw [hre1]; simp_rw [hdec, Finset.sum_sub_distrib]
    dsimp only [w]; rw [sum_pull_56 (fun k l p a i q ↦ W_ten (b i) (b q) (b k) (b l) *
      W_ten (b i) (b q) (b p) (b a) * W_ten (b k) (b l) (b p) (b a)), ← quadCubicI₁_eq_sum W_ten b,
      sum_quad_bridge_I₁ hW b]; ring
  have hT₂ : (∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, w p a k l * w i q k l * w i q p a) =
      quadCubicI₁ W_ten := by
    rw [quadCubicI₁_eq_sum W_ten b]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum5_pull_last]; refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [sum4_pull_last]
    exact sum_congr₄ fun p a k l ↦ by
      dsimp only [w]; rw [hW.swap_pairs (b p) (b a) (b k) (b l)]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum6_pull_idx, sum_congr₆ hinner, ← mul_sum₆,
    sum_add_distrib₆, hT₁, hT₂]; ring

private lemma sum_slot1_slot3_eigenvalue {ι : Type*} [Fintype ι] {W_ten : QuadForm W}
    (hW : IsAlgebraicCurvatureTensor W_ten) (htr : algebraicRicci W_ten = 0) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) (μ : ι → ℝ)
    (heig : ∀ j, curvatureOpSecondKind W_ten (S j) = μ j • S j) :
    ∑ j, μ j * quadHilbertSchmidtInner (slotQuad₁ (S j : SymmetricTwoTensor W) W_ten)
        (slotQuad₃ (S j : SymmetricTwoTensor W) W_ten) =
      (1 / 4 : ℝ) * quadCubicI₁ W_ten + (1 / 2 : ℝ) * quadCubicI₂ W_ten := by
  let b := stdOrthonormalBasis ℝ W
  let w (i j k l) := W_ten (b i) (b j) (b k) (b l)
  let s (j : ι) (i k) := (S j : SymmetricTwoTensor W) (b i) (b k)
  have hterm (j : ι) : μ j * quadHilbertSchmidtInner (slotQuad₁ (S j : SymmetricTwoTensor W) W_ten)
        (slotQuad₃ (S j : SymmetricTwoTensor W) W_ten) =
      ∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, w p a k l * w i a q l * (μ j * s j i p * s j k q) := by
    rw [quadHilbertSchmidtInner_eq_sum _ _ b, mul_sum₄]
    simp_rw [slotQuad₁_basis, slotQuad₃_basis, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr₆ fun _ _ _ _ _ _ ↦ by dsimp only [w, s]; ring
  have hinner (i a k l p q) : ∑ j, w p a k l * w i a q l * (μ j * s j i p * s j k q) =
      (1 / 2 : ℝ) * (w p a k l * w i a q l * w i k p q + w p a k l * w i a q l * w i q p k) := by
    dsimp only [w, s]
    rw [← Finset.mul_sum, sum_eigenvalue_mul_eigenbasis_traceless hW htr hn S μ heig]; ring
  let U₂ := ∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, w p a k l * w i a q l * w i q p k
  have hU₂ : U₂ = (1 / 4 : ℝ) * quadCubicI₁ W_ten := by
    have hstep1 : 2 * U₂ = ∑ i, ∑ a, ∑ l, ∑ q, ∑ p, ∑ k,
        w p k a l * w i a q l * w i q p k := by
      dsimp only [U₂]; rw [mul_sum₂]; refine sum_congr₂ fun i a ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [sum3_pull_last fun k p q ↦ _, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hs := sum_skew_curvature_contract hW b (fun p k ↦ w i q p k)
        (fun p k ↦ hW.antisymm_last (b i) (b q) (b k) (b p)) (b a) (b l)
      rw [Finset.sum_comm (s := Finset.univ) (f := fun k p ↦ _),
        show (∑ p, ∑ k, w p a k l * w i a q l * w i q p k) =
          w i a q l * ∑ p, ∑ k, w p a k l * w i q p k by
          rw [mul_sum₂]; exact sum_congr₂ fun _ _ ↦ by ring,
        ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, hs, mul_sum₂]
      exact sum_congr₂ fun _ _ ↦ by dsimp only [w]; ring
    have hstep2 : 4 * U₂ = quadCubicI₁ W_ten := by
      rw [show 4 * U₂ = 2 * (2 * U₂) by ring, hstep1]
      have hre : (∑ i, ∑ a, ∑ l, ∑ q, ∑ p, ∑ k, w p k a l * w i a q l * w i q p k) =
          ∑ a, ∑ l, ∑ p, ∑ k, ∑ i, ∑ q, w i a q l * (w i q p k * w p k a l) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sum_swap_pairs fun i q p k ↦ _]; exact sum_congr₄ fun _ _ _ _ ↦ by ring
      rw [hre, mul_sum₄]
      have hmul : (∑ a, ∑ l, ∑ p, ∑ k, 2 * ∑ i, ∑ q, w i a q l * (w i q p k * w p k a l)) =
          ∑ a, ∑ l, ∑ p, ∑ k, ∑ i, ∑ q, w i q a l * (w i q p k * w p k a l) :=
        sum_congr₄ fun a l p k ↦ sum_skew_curvature_contract hW b
          (fun i q ↦ w i q p k * w p k a l)
          (fun i q ↦ by dsimp only [w]; rw [hW.antisymm_first (b q) (b i) (b p) (b k)]; ring)
          (b a) (b l)
      rw [hmul, sum_pull_56, quadCubicI₁_eq_sum W_ten b]
      exact sum_congr₆ fun i q a l p k ↦ by
        dsimp only [w]; rw [hW.swap_pairs (b p) (b k) (b a) (b l)]; ring
    linarith
  have hU₁ : (∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, w p a k l * w i a q l * w i k p q) =
      quadCubicI₂ W_ten + (1 / 4 : ℝ) * quadCubicI₁ W_ten := by
    have hdec (i a k l p q) : w p a k l * w i a q l * w i k p q =
        w a p l k * w a i l q * w p i q k + w p a k l * w i a q l * w i q p k := by
      dsimp only [w]; have hc := hW.cyclic_eq_zero (b i) (b k) (b p) (b q)
      rw [hW.antisymm_first (b k) (b p) (b i) (b q), hW.antisymm_last (b p) (b k) (b i) (b q),
        hW.antisymm_last (b p) (b i) (b k) (b q)] at hc
      rw [show W_ten (b i) (b k) (b p) (b q) =
        W_ten (b p) (b i) (b q) (b k) - W_ten (b p) (b k) (b q) (b i) by linarith,
        hW.antisymm_first (b p) (b a) (b k) (b l), hW.antisymm_last (b a) (b p) (b l) (b k),
        hW.antisymm_first (b i) (b a) (b q) (b l), hW.antisymm_last (b a) (b i) (b l) (b q),
        hW.swap_pairs (b p) (b k) (b q) (b i), hW.antisymm_first (b q) (b i) (b p) (b k)]; ring
    simp_rw [hdec, Finset.sum_add_distrib]
    have hI₂ : (∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, w a p l k * w a i l q * w p i q k) =
        quadCubicI₂ W_ten := by
      rw [quadCubicI₂_eq_sum W_ten b, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum4_pull_last (fun i k l p ↦ ∑ q, _)]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sum3_pull_last (fun i k l ↦ ∑ q, _)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hI₂, show (∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q, w p a k l * w i a q l * w i q p k) = U₂ from rfl,
      hU₂]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum6_pull_idx, sum_congr₆ hinner, ← mul_sum₆,
    sum_add_distrib₆, hU₁, show (∑ i, ∑ a, ∑ k, ∑ l, ∑ p, ∑ q,
      w p a k l * w i a q l * w i q p k) = U₂ from rfl, hU₂]; ring

/-- Eigenvalue-weighted sum of `‖S_j · W_ten‖_HS²` for an algebraic curvature tensor `W_ten` with
`algebraicRicci W_ten = 0`: `∑ j, μ_j * ‖S_j · W_ten‖_HS² = 5 * I₁(W_ten) + 4 * I₂(W_ten)`. -/
theorem sum_eigenvalue_mul_normSq_symActionQuad_weyl {ι : Type*} [Fintype ι]
    {W_ten : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hW : IsAlgebraicCurvatureTensor W_ten)
    (htr : algebraicRicci W_ten = 0) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) (μ : ι → ℝ)
    (heig : ∀ j, curvatureOpSecondKind W_ten (S j) = μ j • S j) :
    ∑ j, μ j * quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten) =
      5 * quadCubicI₁ W_ten + 4 * quadCubicI₂ W_ten := by
  simp_rw [quadHilbertSchmidtNormSq_symActionQuad_expand hW, mul_add, Finset.sum_add_distrib,
    ← mul_assoc, mul_comm _ (4 : ℝ), mul_comm _ (8 : ℝ), mul_assoc, ← Finset.mul_sum]
  rw [sum_slot1_eigenvalue hW htr hn S μ heig,
    sum_slot1_slot2_eigenvalue hW htr hn S μ heig,
    sum_slot1_slot3_eigenvalue hW htr hn S μ heig]; ring

private lemma sum2_eigen_compose {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (f : ι → κ → κ → ℝ) (hf : ∀ j k, ∑ w, ∑ z, f j w z * f k w z = if j = k then 1 else 0)
    (a c : ι → ℝ) (u v p q : κ) :
    ∑ w, ∑ z, (∑ j, a j * f j u v * f j w z) * (∑ k, c k * f k w z * f k p q) =
      ∑ j, (a j * c j) * f j u v * f j p q := by
  have hexp (w z : κ) :
      (∑ j, a j * f j u v * f j w z) * (∑ k, c k * f k w z * f k p q) =
        ∑ j, ∑ k, (a j * c k * f j u v * f k p q) * (f j w z * f k w z) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; exact sum_congr₂ fun _ _ ↦ by ring
  rw [sum_congr₂ hexp, sum_swap_pairs]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrow (k : ι) : ∑ w, ∑ z, (a j * c k * f j u v * f k p q) * (f j w z * f k w z) =
      if j = k then (a j * c j) * f j u v * f j p q else 0 := by
    rw [← mul_sum₂, hf j k]; by_cases h : j = k <;> simp [h]
  simp only [hrow, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Cubic eigenvalue sum of `R̊(W_ten)` for an algebraic curvature tensor `W_ten` with
`algebraicRicci W_ten = 0`: `∑ j, μ_j ^ 3 = -(1 / 8) * I₁(W_ten) - I₂(W_ten)`. -/
theorem sum_pow_three_eigenvalues_weyl {ι : Type*} [Fintype ι]
    {W_ten : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hW : IsAlgebraicCurvatureTensor W_ten)
    (htr : algebraicRicci W_ten = 0) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) (μ : ι → ℝ)
    (heig : ∀ j, curvatureOpSecondKind W_ten (S j) = μ j • S j) :
    ∑ j, μ j ^ 3 = -(1 / 8 : ℝ) * quadCubicI₁ W_ten - quadCubicI₂ W_ten := by
  classical
  let b := stdOrthonormalBasis ℝ W
  let f (j : ι) (u v : Fin (finrank ℝ W)) : ℝ := (S j : SymmetricTwoTensor W) (b u) (b v)
  let M (u v w z : Fin (finrank ℝ W)) : ℝ := ∑ j, μ j * f j u v * f j w z
  let P (A B C : Fin (finrank ℝ W) → Fin (finrank ℝ W) → Fin (finrank ℝ W) →
      Fin (finrank ℝ W) → ℝ) : ℝ :=
    ∑ u, ∑ v, ∑ w, ∑ z, ∑ p, ∑ q, A u v w z * B w z p q * C p q u v
  let A₀ (u v w z : Fin (finrank ℝ W)) : ℝ := W_ten (b u) (b w) (b v) (b z)
  let A₁ (u v w z : Fin (finrank ℝ W)) : ℝ := W_ten (b u) (b z) (b v) (b w)
  have hS_orth (j k : ι) : ∑ u, ∑ v, f j u v * f k u v = if j = k then 1 else 0 := by
    rw [← SymmetricTwoTensor.inner_eq_sum _ _ b, ← Submodule.coe_inner,
      orthonormal_iff_ite.mp S.orthonormal]
  have htr3 : ∑ j, μ j ^ 3 = P M M M := by
    have h12 (u v p q) : ∑ w, ∑ z, M u v w z * M w z p q = ∑ j, (μ j * μ j) * f j u v * f j p q :=
      sum2_eigen_compose f hS_orth μ μ u v p q
    have h123 (u v) : ∑ w, ∑ z, ∑ p, ∑ q, M u v w z * M w z p q * M p q u v =
        ∑ j, (μ j ^ 3) * f j u v * f j u v := by
      have hre : (∑ w, ∑ z, ∑ p, ∑ q, M u v w z * M w z p q * M p q u v) =
          ∑ p, ∑ q, (∑ w, ∑ z, M u v w z * M w z p q) * M p q u v := by
        rw [sum_swap_pairs]; refine sum_congr₂ fun p q ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hre]; simp_rw [h12 u v]
      rw [sum2_eigen_compose f hS_orth (fun j ↦ μ j * μ j) μ u v u v]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [P]; simp_rw [h123]; rw [sum3_pull_last]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : ∑ u, ∑ v, μ j ^ 3 * f j u v * f j u v =
        μ j ^ 3 * ∑ u, ∑ v, f j u v * f j u v := by simp_rw [mul_assoc, ← Finset.mul_sum]
    simp [hsq, hS_orth j j]
  have hM (u v w z) : M u v w z = (1 / 2 : ℝ) * (A₀ u v w z + A₁ u v w z) :=
    sum_eigenvalue_mul_eigenbasis_traceless hW htr hn S μ heig (b u) (b v) (b w) (b z)
  have hexp : P M M M = (1 / 8 : ℝ) * (P A₀ A₀ A₀ + P A₀ A₀ A₁ + P A₀ A₁ A₀ + P A₀ A₁ A₁ +
        P A₁ A₀ A₀ + P A₁ A₀ A₁ + P A₁ A₁ A₀ + P A₁ A₁ A₁) := by
    dsimp only [P]; rw [sum_congr₆ fun u v w z p q ↦ by rw [hM, hM, hM]]
    rw [sum_congr₆ (fun u v w z p q ↦ show ((1 / 2 : ℝ) * (A₀ u v w z + A₁ u v w z)) *
        ((1 / 2 : ℝ) * (A₀ w z p q + A₁ w z p q)) * ((1 / 2 : ℝ) * (A₀ p q u v + A₁ p q u v)) =
        (1 / 8 : ℝ) * (A₀ u v w z * A₀ w z p q * A₀ p q u v +
          A₀ u v w z * A₀ w z p q * A₁ p q u v + A₀ u v w z * A₁ w z p q * A₀ p q u v +
          A₀ u v w z * A₁ w z p q * A₁ p q u v + A₁ u v w z * A₀ w z p q * A₀ p q u v +
          A₁ u v w z * A₀ w z p q * A₁ p q u v + A₁ u v w z * A₁ w z p q * A₀ p q u v +
          A₁ u v w z * A₁ w z p q * A₁ p q u v) by ring), ← mul_sum₆]
    repeat rw [sum_add_distrib₆]
  have hA_uv (u v w z) : A₁ v u w z = A₀ u v w z := hW.swap_pairs (b v) (b z) (b u) (b w)
  have hswap_uv (B C C' : _ → _ → _ → _ → ℝ) (hCC' : ∀ p q u v, C p q v u = C' p q u v) :
      P A₁ B C = P A₀ B C' := by
    dsimp only [P]; rw [Finset.sum_comm]
    exact sum_congr₂ fun v u ↦ sum_congr₄ fun w z p q ↦ by rw [hA_uv, hCC']
  have hswap_wz (A A' B B' C : _ → _ → _ → _ → ℝ) (hAA' : ∀ u v w z, A u v z w = A' u v w z)
      (hBB' : ∀ w z p q, B z w p q = B' w z p q) : P A B C = P A' B' C := by
    dsimp only [P]; refine sum_congr₂ fun u v ↦ Finset.sum_comm.trans ?_
    exact sum_congr₄ fun z w p q ↦ by rw [hAA', hBB']
  have hswap_pq (A B B' C C' : _ → _ → _ → _ → ℝ) (hBB' : ∀ w z p q, B w z q p = B' w z p q)
      (hCC' : ∀ p q u v, C q p u v = C' p q u v) : P A B C = P A B' C' := by
    dsimp only [P]; refine sum_congr₄ fun u v w z ↦ Finset.sum_comm.trans ?_
    exact sum_congr₂ fun q p ↦ by rw [hBB', hCC']
  have h101 : P A₁ A₀ A₁ = P A₀ A₀ A₀ := hswap_uv A₀ A₁ A₀ fun _ _ _ _ ↦ rfl
  have h110 : P A₁ A₁ A₀ = P A₀ A₀ A₀ := hswap_wz A₁ A₀ A₁ A₀ A₀ (fun _ _ _ _ ↦ rfl) hA_uv
  have h011 : P A₀ A₁ A₁ = P A₀ A₀ A₀ := hswap_pq A₀ A₁ A₀ A₁ A₀ (fun _ _ _ _ ↦ rfl) hA_uv
  have h010 : P A₀ A₁ A₀ = P A₀ A₀ A₁ :=
    hswap_pq A₀ A₁ A₀ A₀ A₁ (fun _ _ _ _ ↦ rfl) fun p q u v ↦ (hA_uv q p u v).symm
  have h100 : P A₁ A₀ A₀ = P A₀ A₀ A₁ := hswap_uv A₀ A₀ A₁ fun _ _ _ _ ↦ rfl
  have h111 : P A₁ A₁ A₁ = P A₀ A₀ A₁ := (hswap_uv A₁ A₁ A₀ fun _ _ _ _ ↦ rfl).trans h010
  have hP000 : P A₀ A₀ A₀ = -quadCubicI₂ W_ten := by
    dsimp only [P, A₀]; rw [quadCubicI₂_eq_sum W_ten b, sum3_pull_last fun u v w ↦ _]
    simp_rw [← Finset.sum_neg_distrib]; refine sum_congr₂ fun w u ↦ Finset.sum_comm.trans ?_
    refine sum_congr₄ fun z v p q ↦ ?_
    rw [hW.antisymm_first (b u) (b w) (b v) (b z), hW.antisymm_last (b w) (b u) (b v) (b z),
      hW.antisymm_first (b u) (b p) (b q) (b v)]; ring
  let w (i j k l) := W_ten (b i) (b j) (b k) (b l)
  have hbridge : (∑ u, ∑ v, ∑ w', ∑ z, ∑ p, ∑ q, w u w' v z * w w' p z q * w p q u v) =
      (1 / 4 : ℝ) * quadCubicI₁ W_ten := by
    have hs1 (w' z p q) : 2 * ∑ u, ∑ v, w u w' v z * w w' p z q * w p q u v =
        ∑ u, ∑ v, w u v w' z * w w' p z q * w u v p q := by
      have hs := sum_skew_curvature_contract hW b (fun u v ↦ w w' p z q * w p q u v)
        (fun u v ↦ by dsimp only [w]; rw [hW.antisymm_last (b p) (b q) (b v) (b u)]; ring)
        (b w') (b z)
      rw [show (∑ u, ∑ v, w u w' v z * w w' p z q * w p q u v) =
        ∑ u, ∑ v, w u w' v z * (w w' p z q * w p q u v) from sum_congr₂ fun _ _ ↦ by ring, hs]
      exact sum_congr₂ fun _ _ ↦ by dsimp only [w]; rw [hW.swap_pairs (b p) (b q)]; ring
    have h1 : 2 * ∑ u, ∑ v, ∑ w', ∑ z, ∑ p, ∑ q, w u w' v z * w w' p z q * w p q u v =
        ∑ w', ∑ z, ∑ p, ∑ q, ∑ u, ∑ v, w u v w' z * w w' p z q * w u v p q := by
      rw [sum_swap_pairs fun u v w' z ↦ ∑ p, ∑ q, _, mul_sum₂]; refine sum_congr₂ fun w' z ↦ ?_
      rw [sum_swap_pairs fun u v p q ↦ w u w' v z * w w' p z q * w p q u v, mul_sum₂]
      exact sum_congr₂ fun p q ↦ hs1 w' z p q
    have h2 := sum_pull_56 (fun w' z p q u v ↦ w u v w' z * w w' p z q * w u v p q)
    dsimp only [w] at h2
    rw [sum_congr₆ (fun u v w' z p q ↦ show W_ten (b u) (b v) (b w') (b z) *
        W_ten (b w') (b p) (b z) (b q) * W_ten (b u) (b v) (b p) (b q) =
        W_ten (b u) (b v) (b w') (b z) * W_ten (b u) (b v) (b p) (b q) *
        W_ten (b w') (b p) (b z) (b q) by ring), sum_quad_bridge_I₁ hW b] at h2; linarith
  have hP001 : P A₀ A₀ A₁ = P A₀ A₀ A₀ - (1 / 4 : ℝ) * quadCubicI₁ W_ten := by
    have hdiff (u v w' z p q) : A₀ u v w' z * A₀ w' z p q * A₁ p q u v =
        A₀ u v w' z * A₀ w' z p q * A₀ p q u v - w u w' v z * w w' p z q * w p q u v := by
      dsimp only [A₀, A₁, w]; have hc := hW.cyclic_eq_zero (b p) (b q) (b u) (b v)
      rw [hW.swap_pairs (b q) (b u) (b p) (b v), hW.antisymm_first (b u) (b p) (b q) (b v)] at hc
      rw [show W_ten (b p) (b v) (b q) (b u) =
        W_ten (b p) (b u) (b q) (b v) - W_ten (b p) (b q) (b u) (b v) by linarith]; ring
    dsimp only [P]; simp_rw [hdiff, Finset.sum_sub_distrib]; rw [hbridge]
  rw [htr3, hexp, h101, h110, h011, h010, h100, h111, hP001, hP000]; ring

/-- **Pure Weyl cubic trace identity**: for an algebraic curvature tensor `W_ten` with
`algebraicRicci W_ten = 0` (`1 ≤ dim W`) and any orthonormal eigenbasis `{S_j}` of
`curvatureOpSecondKind W_ten` with eigenvalues `μ_j`,
`∑ j, μ_j * ‖S_j · W_ten‖_HS² + 16 * ∑ j, μ_j ^ 3 = 3 * (I₁(W_ten) - 4 * I₂(W_ten))`. -/
theorem weyl_secondKind_cubic_identity {ι : Type*} [Fintype ι]
    {W_ten : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hW : IsAlgebraicCurvatureTensor W_ten)
    (htr : algebraicRicci W_ten = 0) (hn : 1 ≤ finrank ℝ W)
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) (μ : ι → ℝ)
    (heig : ∀ j, curvatureOpSecondKind W_ten (S j) = μ j • S j) :
    ∑ j, μ j * quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten) +
        16 * ∑ j, μ j ^ 3 =
      3 * (quadCubicI₁ W_ten - 4 * quadCubicI₂ W_ten) := by
  rw [sum_eigenvalue_mul_normSq_symActionQuad_weyl hW htr hn S μ heig,
    sum_pow_three_eigenvalues_weyl hW htr hn S μ heig]; ring

end WeylCubicIdentity

/-! ### 3. Constant-Curvature Perturbation and Einstein Algebraic Bochner Identity -/

section EinsteinSecondKindBochner

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private def kdelta {κ : Type*} [DecidableEq κ] (i j : κ) : ℝ := if i = j then 1 else 0

private lemma kdelta_symm {κ : Type*} [DecidableEq κ] (i j : κ) : kdelta i j = kdelta j i := by
  simp only [kdelta, eq_comm]

private lemma kdelta_sq {κ : Type*} [DecidableEq κ] (i j : κ) :
    kdelta i j * kdelta i j = kdelta i j := by simp only [kdelta]; split_ifs <;> norm_num

private lemma sum_kdelta_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) (f : κ → ℝ) :
    ∑ j, kdelta i j * f j = f i := by simp [kdelta]

private lemma sum_kdelta_mul' {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) (f : κ → ℝ) :
    ∑ j, kdelta j i * f j = f i := by simp [kdelta]

private lemma sum_kdelta_one {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) :
    ∑ j, kdelta i j = 1 := by simp [kdelta]

omit [FiniteDimensional ℝ W] in
private lemma constCurvature_eq_kdelta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ W) (i j k l : ι) :
    R₀ W (b i) (b j) (b k) (b l) = kdelta j k * kdelta i l - kdelta i k * kdelta j l := by
  simp only [kdelta, R₀, LinearMap.smul_apply, kulkarniNomizu_apply, innerₗ_apply_apply,
    smul_eq_mul, orthonormal_iff_ite.mp b.orthonormal]; ring

omit [FiniteDimensional ℝ W] in
private lemma constCurvature_contract_34 {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {T : QuadForm W} (hT : IsAlgebraicCurvatureTensor T)
    (a b' p q : ι) :
    ∑ c, ∑ d, T (b a) (b b') (b c) (b d) * R₀ W (b c) (b d) (b p) (b q) =
      -2 * T (b a) (b b') (b p) (b q) := by
  classical
  have hpt (c d) : T (b a) (b b') (b c) (b d) * R₀ W (b c) (b d) (b p) (b q) =
      kdelta c q * (kdelta d p * T (b a) (b b') (b c) (b d)) -
        kdelta c p * (kdelta d q * T (b a) (b b') (b c) (b d)) := by
    rw [constCurvature_eq_kdelta b c d p q]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_kdelta_mul']
  rw [hT.antisymm_last (b a) (b b') (b q) (b p)]; ring

omit [FiniteDimensional ℝ W] in
private lemma constCurvature_contract_24_33 (b : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W)
    (a b' c d : Fin (finrank ℝ W)) :
    ∑ p, ∑ q, R₀ W (b a) (b p) (b c) (b q) * R₀ W (b b') (b p) (b q) (b d) =
      ((2 : ℝ) - (finrank ℝ W : ℝ)) * (kdelta a c * kdelta b' d) - kdelta a b' * kdelta c d := by
  classical
  have hcard : (∑ _i : Fin (finrank ℝ W), (1 : ℝ)) = (finrank ℝ W : ℝ) := by simp
  have hR := constCurvature_eq_kdelta b
  have hpt (p q) : R₀ W (b a) (b p) (b c) (b q) * R₀ W (b b') (b p) (b q) (b d) =
      kdelta p c * (kdelta a q * (kdelta p q * kdelta b' d)) -
        kdelta p c * (kdelta a q * (kdelta b' q * kdelta p d)) -
        kdelta a c * (kdelta b' d * (kdelta p q * kdelta p q)) +
        kdelta a c * (kdelta p q * (kdelta b' q * kdelta p d)) := by
    rw [hR a p c q, hR b' p q d]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    kdelta_sq, sum_kdelta_one, hcard, sum_kdelta_mul]
  rw [sum_kdelta_mul' c (fun p ↦ kdelta p a * kdelta b' d), kdelta_symm c a,
    sum_kdelta_mul' c (fun p ↦ kdelta b' a * kdelta p d), kdelta_symm b' a]; ring

/-- First cubic curvature invariant of the unit-curvature Kulkarni–Nomizu tensor
`R₀ = (1 / 2) • (g ⊙ g)`: `quadCubicI₁ R₀ = -4 n (n - 1)`. -/
theorem quadCubicI₁_constCurvature :
    quadCubicI₁ ((1 / 2 : ℝ) • LinearMap.BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)) =
      -4 * (finrank ℝ W : ℝ) * ((finrank ℝ W : ℝ) - 1) := by
  classical
  let b := stdOrthonormalBasis ℝ W
  have hRC := IsAlgebraicCurvatureTensor.constCurvature (W := W) 1
  rw [show (1 : ℝ) / 2 = 1 / 2 from rfl] at hRC
  rw [quadCubicI₁_eq_sum _ b, sum6_swap_34_56]
  have hre : (∑ a, ∑ b', ∑ p, ∑ q, ∑ c, ∑ d, R₀ W (b a) (b b') (b c) (b d) *
        R₀ W (b a) (b b') (b p) (b q) * R₀ W (b c) (b d) (b p) (b q)) =
      ∑ a, ∑ b', ∑ p, ∑ q, R₀ W (b a) (b b') (b p) (b q) *
        (∑ c, ∑ d, R₀ W (b a) (b b') (b c) (b d) * R₀ W (b c) (b d) (b p) (b q)) :=
    sum_congr₄ fun a b' p q ↦ by rw [mul_sum₂]; exact sum_congr₂ fun _ _ ↦ by ring
  rw [hre, sum_congr₄ fun a b' p q ↦ by rw [constCurvature_contract_34 b hRC]]
  simp_rw [show ∀ x : ℝ, x * (-2 * x) = -2 * x ^ 2 from fun _ ↦ by ring,
    ← Finset.mul_sum, ← quadHilbertSchmidtNormSq_eq_sum _ b,
    quadHilbertSchmidtNormSq_smul, quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ_self]; ring

/-- Second cubic curvature invariant of the unit-curvature Kulkarni–Nomizu tensor
`R₀ = (1 / 2) • (g ⊙ g)`: `quadCubicI₂ R₀ = n (n - 1) (n - 2)`. -/
theorem quadCubicI₂_constCurvature :
    quadCubicI₂ ((1 / 2 : ℝ) • LinearMap.BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)) =
      (finrank ℝ W : ℝ) * ((finrank ℝ W : ℝ) - 1) * ((finrank ℝ W : ℝ) - 2) := by
  classical
  let b := stdOrthonormalBasis ℝ W
  have hR := constCurvature_eq_kdelta b
  rw [quadCubicI₂_eq_sum (R₀ W) b]
  have hmul (a b' c d) : (∑ p, ∑ q, R₀ W (b a) (b b') (b c) (b d) *
        R₀ W (b a) (b p) (b c) (b q) * R₀ W (b b') (b p) (b q) (b d)) =
      R₀ W (b a) (b b') (b c) (b d) *
        (∑ p, ∑ q, R₀ W (b a) (b p) (b c) (b q) * R₀ W (b b') (b p) (b q) (b d)) := by
    rw [mul_sum₂]; exact sum_congr₂ fun _ _ ↦ by ring
  simp_rw [hmul, constCurvature_contract_24_33 b]
  have hcd (a b') : ∑ c, ∑ d, R₀ W (b a) (b b') (b c) (b d) *
      (((2 : ℝ) - (finrank ℝ W : ℝ)) * (kdelta a c * kdelta b' d) - kdelta a b' * kdelta c d) =
      ((2 : ℝ) - (finrank ℝ W : ℝ)) * (kdelta a b' - 1) := by
    have hpt (c d) : R₀ W (b a) (b b') (b c) (b d) *
        (((2 : ℝ) - (finrank ℝ W : ℝ)) * (kdelta a c * kdelta b' d) - kdelta a b' * kdelta c d) =
        ((2 : ℝ) - (finrank ℝ W : ℝ)) * (kdelta a c * (kdelta b' d * R₀ W (b a) (b b') (b c)
          (b d))) - kdelta a b' * (kdelta c d * R₀ W (b a) (b b') (b c) (b d)) := by ring
    have htr (c) : R₀ W (b a) (b b') (b c) (b c) = 0 := by rw [hR]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_kdelta_mul, htr,
      Finset.sum_const_zero, mul_zero, sub_zero]
    rw [hR a b' a b', kdelta_symm b' a, kdelta_sq,
      show kdelta a a = 1 from by simp [kdelta], show kdelta b' b' = 1 from by simp [kdelta]]; ring
  simp only [hcd, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_kdelta_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin]; ring

/-- Exact cubic combination for the unit-curvature Kulkarni–Nomizu tensor `R₀ = (1 / 2) • (g ⊙ g)`:
`I₁(R₀) - 4 * I₂(R₀) = -4 n (n - 1)²`. -/
theorem cubic_combo_constCurvature :
    let R_const := (1 / 2 : ℝ) • LinearMap.BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)
    quadCubicI₁ R_const - 4 * quadCubicI₂ R_const =
      -4 * (finrank ℝ W : ℝ) * ((finrank ℝ W : ℝ) - 1) ^ 2 := by
  dsimp only; rw [quadCubicI₁_constCurvature, quadCubicI₂_constCurvature]; ring

private def cubicTri₁ (A B C : QuadForm W) : ℝ :=
  let b := stdOrthonormalBasis ℝ W
  ∑ a, ∑ b', ∑ c, ∑ d, ∑ p, ∑ q, A (b a) (b b') (b c) (b d) *
    B (b a) (b b') (b p) (b q) * C (b c) (b d) (b p) (b q)

private def cubicTri₂ (A B C : QuadForm W) : ℝ :=
  let b := stdOrthonormalBasis ℝ W
  ∑ a, ∑ b', ∑ c, ∑ d, ∑ p, ∑ q, A (b a) (b b') (b c) (b d) *
    B (b a) (b p) (b c) (b q) * C (b b') (b p) (b q) (b d)

private lemma cubicTri₁_perm12 {A B C : QuadForm W} (hC : IsAlgebraicCurvatureTensor C) :
    cubicTri₁ A B C = cubicTri₁ B A C := by
  dsimp only [cubicTri₁]; rw [sum6_swap_34_56]
  exact sum_congr₆ fun _ _ _ _ _ _ ↦ by rw [hC.swap_pairs]; ring

private lemma cubicTri₁_perm23 {A B C : QuadForm W} (hA : IsAlgebraicCurvatureTensor A) :
    cubicTri₁ A B C = cubicTri₁ A C B := by
  dsimp only [cubicTri₁]; rw [sum_swap_pairs fun a b' c d ↦ ∑ p, ∑ q, _]
  exact sum_congr₄ fun c d a b' ↦ sum_congr₂ fun _ _ ↦ by rw [hA.swap_pairs]; ring

private lemma cubicTri₂_perm23 {A B C : QuadForm W} (hA : IsAlgebraicCurvatureTensor A)
    (hB : IsAlgebraicCurvatureTensor B) (hC : IsAlgebraicCurvatureTensor C) :
    cubicTri₂ A B C = cubicTri₂ A C B := by
  dsimp only [cubicTri₂]; rw [Finset.sum_comm]
  refine sum_congr₂ fun b' a ↦ Finset.sum_comm.trans ?_
  exact sum_congr₄ fun d c p q ↦ by
    rw [hA.antisymm_first, hA.antisymm_last, hB.antisymm_last, hC.antisymm_last]; ring

private lemma cubicTri₂_perm12 {A B C : QuadForm W} (hC : IsAlgebraicCurvatureTensor C) :
    cubicTri₂ A B C = cubicTri₂ B A C := by
  dsimp only [cubicTri₂]; let b := stdOrthonormalBasis ℝ W
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hs (b' c d p q) : A (b a) (b b') (b c) (b d) * B (b a) (b p) (b c) (b q) *
        C (b b') (b p) (b q) (b d) =
      B (b a) (b p) (b c) (b q) * A (b a) (b b') (b c) (b d) * C (b p) (b b') (b d) (b q) := by
    rw [hC.antisymm_first, hC.antisymm_last]; ring
  dsimp only [b] at hs; simp_rw [hs]; rw [sum4_pull_last fun b' c d p ↦ ∑ q, _]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun c _ ↦ sum3_pull_last _

private lemma sum6_tri_expand {ι : Type*} [Fintype ι]
    (f₁ f₂ f₃ g₁ g₂ g₃ : ι → ι → ι → ι → ι → ι → ℝ) (r : ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, (f₁ a b c d p q + r * g₁ a b c d p q) *
      (f₂ a b c d p q + r * g₂ a b c d p q) * (f₃ a b c d p q + r * g₃ a b c d p q)) =
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, f₁ a b c d p q * f₂ a b c d p q * f₃ a b c d p q) +
    (r * (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, f₁ a b c d p q * f₂ a b c d p q * g₃ a b c d p q) +
     (r * (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, f₁ a b c d p q * g₂ a b c d p q * f₃ a b c d p q) +
      r * (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, g₁ a b c d p q * f₂ a b c d p q * f₃ a b c d p q))) +
    (r ^ 2 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, g₁ a b c d p q * g₂ a b c d p q * f₃ a b c d p q) +
     (r ^ 2 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, g₁ a b c d p q * f₂ a b c d p q * g₃ a b c d p q) +
      (r ^ 2 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, f₁ a b c d p q * g₂ a b c d p q * g₃ a b c d p q) +
       r ^ 3 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q,
         g₁ a b c d p q * g₂ a b c d p q * g₃ a b c d p q)))) := by
  have hpt (a b c d p q : ι) : (f₁ a b c d p q + r * g₁ a b c d p q) *
      (f₂ a b c d p q + r * g₂ a b c d p q) * (f₃ a b c d p q + r * g₃ a b c d p q) =
      f₁ a b c d p q * f₂ a b c d p q * f₃ a b c d p q +
      (r * (f₁ a b c d p q * f₂ a b c d p q * g₃ a b c d p q) +
       (r * (f₁ a b c d p q * g₂ a b c d p q * f₃ a b c d p q) +
        r * (g₁ a b c d p q * f₂ a b c d p q * f₃ a b c d p q))) +
      (r ^ 2 * (g₁ a b c d p q * g₂ a b c d p q * f₃ a b c d p q) +
       (r ^ 2 * (g₁ a b c d p q * f₂ a b c d p q * g₃ a b c d p q) +
        (r ^ 2 * (f₁ a b c d p q * g₂ a b c d p q * g₃ a b c d p q) +
         r ^ 3 * (g₁ a b c d p q * g₂ a b c d p q * g₃ a b c d p q)))) := by ring
  rw [sum_congr₆ hpt]; repeat rw [sum_add_distrib₆]; repeat rw [← mul_sum₆]

private lemma cubicTri₁_add_smul {A B : QuadForm W} (hA : IsAlgebraicCurvatureTensor A)
    (hB : IsAlgebraicCurvatureTensor B) (r : ℝ) :
    quadCubicI₁ (A + r • B) = quadCubicI₁ A + 3 * r * cubicTri₁ A A B +
      3 * r ^ 2 * cubicTri₁ B B A + r ^ 3 * quadCubicI₁ B := by
  rw [quadCubicI₁_def, quadCubicI₁_def A, quadCubicI₁_def B]
  let b := stdOrthonormalBasis ℝ W
  have hL : cubicTri₁ (A + r • B) (A + r • B) (A + r • B) = cubicTri₁ A A A +
      (r * cubicTri₁ A A B + (r * cubicTri₁ A B A + r * cubicTri₁ B A A)) +
      (r ^ 2 * cubicTri₁ B B A + (r ^ 2 * cubicTri₁ B A B + (r ^ 2 * cubicTri₁ A B B +
        r ^ 3 * cubicTri₁ B B B))) := by
    have h1 := sum6_tri_expand (fun a b' c d _ _ ↦ A (b a) (b b') (b c) (b d))
      (fun a b' _ _ p q ↦ A (b a) (b b') (b p) (b q))
      (fun _ _ c d p q ↦ A (b c) (b d) (b p) (b q))
      (fun a b' c d _ _ ↦ B (b a) (b b') (b c) (b d))
      (fun a b' _ _ p q ↦ B (b a) (b b') (b p) (b q))
      (fun _ _ c d p q ↦ B (b c) (b d) (b p) (b q)) r
    dsimp only [cubicTri₁]; simp_rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact h1
  change cubicTri₁ (A + r • B) (A + r • B) (A + r • B) = cubicTri₁ A A A +
    3 * r * cubicTri₁ A A B + 3 * r ^ 2 * cubicTri₁ B B A + r ^ 3 * cubicTri₁ B B B
  rw [hL, cubicTri₁_perm23 (A := A) (B := B) (C := A) hA,
    cubicTri₁_perm12 (A := B) (B := A) (C := A) hA,
    cubicTri₁_perm23 (A := A) (B := B) (C := A) hA,
    cubicTri₁_perm23 (A := B) (B := A) (C := B) hB,
    cubicTri₁_perm12 (A := A) (B := B) (C := B) hB,
    cubicTri₁_perm23 (A := B) (B := A) (C := B) hB]; ring

private lemma cubicTri₂_add_smul {A B : QuadForm W} (hA : IsAlgebraicCurvatureTensor A)
    (hB : IsAlgebraicCurvatureTensor B) (r : ℝ) :
    quadCubicI₂ (A + r • B) = quadCubicI₂ A + 3 * r * cubicTri₂ A A B +
      3 * r ^ 2 * cubicTri₂ A B B + r ^ 3 * quadCubicI₂ B := by
  rw [quadCubicI₂_def, quadCubicI₂_def A, quadCubicI₂_def B]
  let b := stdOrthonormalBasis ℝ W
  have hL : cubicTri₂ (A + r • B) (A + r • B) (A + r • B) = cubicTri₂ A A A +
      (r * cubicTri₂ A A B + (r * cubicTri₂ A B A + r * cubicTri₂ B A A)) +
      (r ^ 2 * cubicTri₂ B B A + (r ^ 2 * cubicTri₂ B A B + (r ^ 2 * cubicTri₂ A B B +
        r ^ 3 * cubicTri₂ B B B))) := by
    have h1 := sum6_tri_expand (fun a b' c d _ _ ↦ A (b a) (b b') (b c) (b d))
      (fun a _ c _ p q ↦ A (b a) (b p) (b c) (b q))
      (fun _ b' _ d p q ↦ A (b b') (b p) (b q) (b d))
      (fun a b' c d _ _ ↦ B (b a) (b b') (b c) (b d))
      (fun a _ c _ p q ↦ B (b a) (b p) (b c) (b q))
      (fun _ b' _ d p q ↦ B (b b') (b p) (b q) (b d)) r
    dsimp only [cubicTri₂]; simp_rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact h1
  change cubicTri₂ (A + r • B) (A + r • B) (A + r • B) = cubicTri₂ A A A +
    3 * r * cubicTri₂ A A B + 3 * r ^ 2 * cubicTri₂ A B B + r ^ 3 * cubicTri₂ B B B
  rw [hL, cubicTri₂_perm23 (A := A) (B := B) (C := A) hA hB hA,
    cubicTri₂_perm12 (A := B) (B := A) (C := A) hA,
    cubicTri₂_perm23 (A := A) (B := B) (C := A) hA hB hA,
    cubicTri₂_perm12 (A := B) (B := A) (C := B) hB,
    cubicTri₂_perm23 (A := B) (B := B) (C := A) hB hB hA,
    cubicTri₂_perm12 (A := B) (B := A) (C := B) hB]; ring

private lemma cubicTri₁_W_W_R {W_ten : QuadForm W} (hW : IsAlgebraicCurvatureTensor W_ten) :
    cubicTri₁ W_ten W_ten (R₀ W) = -2 * quadHilbertSchmidtNormSq W_ten := by
  let b := stdOrthonormalBasis ℝ W
  dsimp only [cubicTri₁]; rw [sum6_swap_34_56]
  have hre : (∑ a, ∑ b', ∑ p, ∑ q, ∑ c, ∑ d, W_ten (b a) (b b') (b c) (b d) *
        W_ten (b a) (b b') (b p) (b q) * R₀ W (b c) (b d) (b p) (b q)) =
      ∑ a, ∑ b', ∑ p, ∑ q, W_ten (b a) (b b') (b p) (b q) *
        (∑ c, ∑ d, W_ten (b a) (b b') (b c) (b d) * R₀ W (b c) (b d) (b p) (b q)) :=
    sum_congr₄ fun a b' p q ↦ by rw [mul_sum₂]; exact sum_congr₂ fun _ _ ↦ by ring
  rw [hre, sum_congr₄ fun a b' p q ↦ by rw [constCurvature_contract_34 b hW],
    quadHilbertSchmidtNormSq_eq_sum W_ten b, mul_sum₄]
  exact sum_congr₄ fun _ _ _ _ ↦ by ring

private lemma cubicTri₁_R_R_W {W_ten : QuadForm W} (hW : IsAlgebraicCurvatureTensor W_ten)
    (htr : algebraicRicci W_ten = 0) : cubicTri₁ (R₀ W) (R₀ W) W_ten = 0 := by
  let b := stdOrthonormalBasis ℝ W
  have hRC := IsAlgebraicCurvatureTensor.constCurvature (W := W) 1
  rw [show (1 : ℝ) / 2 = 1 / 2 from rfl] at hRC
  rw [cubicTri₁_perm23 hRC]; dsimp only [cubicTri₁]; rw [sum6_swap_34_56]
  have hre : (∑ a, ∑ b', ∑ p, ∑ q, ∑ c, ∑ d, R₀ W (b a) (b b') (b c) (b d) *
        W_ten (b a) (b b') (b p) (b q) * R₀ W (b c) (b d) (b p) (b q)) =
      ∑ a, ∑ b', ∑ p, ∑ q, W_ten (b a) (b b') (b p) (b q) *
        (∑ c, ∑ d, R₀ W (b a) (b b') (b c) (b d) * R₀ W (b c) (b d) (b p) (b q)) :=
    sum_congr₄ fun a b' p q ↦ by rw [mul_sum₂]; exact sum_congr₂ fun _ _ ↦ by ring
  rw [hre, sum_congr₄ fun a b' p q ↦ by rw [constCurvature_contract_34 b hRC],
    sum_swap_pairs fun a b' p q ↦ _]
  have hW_eval (p q) : ∑ a, ∑ b', W_ten (b a) (b b') (b p) (b q) *
        (-2 * R₀ W (b a) (b b') (b p) (b q)) = 4 * W_ten (b p) (b q) (b p) (b q) := by
    rw [sum_congr₂ fun a b' ↦ show W_ten (b a) (b b') (b p) (b q) *
        (-2 * R₀ W (b a) (b b') (b p) (b q)) = -2 * (W_ten (b p) (b q) (b a) (b b') *
          R₀ W (b a) (b b') (b p) (b q)) by rw [hW.swap_pairs (b p) (b q)]; ring, ← mul_sum₂,
      constCurvature_contract_34 b hW]; ring
  simp_rw [hW_eval, ← Finset.mul_sum, sum_diag_13_24_eq_zero hW htr b, mul_zero]

private lemma cubicTri₂_W_W_R {W_ten : QuadForm W} (hW : IsAlgebraicCurvatureTensor W_ten)
    (htr : algebraicRicci W_ten = 0) :
    cubicTri₂ W_ten W_ten (R₀ W) = -(1 / 2 : ℝ) * quadHilbertSchmidtNormSq W_ten := by
  classical
  let b := stdOrthonormalBasis ℝ W; let w (i j k l) := W_ten (b i) (b j) (b k) (b l)
  dsimp only [cubicTri₂]
  have hinner (a b' c d) : ∑ p, ∑ q, w a b' c d * w a p c q * R₀ W (b b') (b p) (b q) (b d) =
      w a b' c d * (kdelta b' d * (∑ p, w a p c p) - w a d c b') := by
    have hpt (p q) : w a b' c d * w a p c q * R₀ W (b b') (b p) (b q) (b d) =
        w a b' c d * (kdelta p q * (kdelta b' d * w a p c q) -
          kdelta b' q * (kdelta p d * w a p c q)) := by
      rw [constCurvature_eq_kdelta b b' p q d]; ring
    simp_rw [hpt, ← mul_sum₂, Finset.sum_sub_distrib]
    have hs1 : ∑ p, ∑ q, kdelta p q * (kdelta b' d * w a p c q) =
        kdelta b' d * ∑ p, w a p c p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [sum_kdelta_mul, mul_comm]
    have hs2 : ∑ p, ∑ q, kdelta b' q * (kdelta p d * w a p c q) = w a d c b' := by
      rw [Finset.sum_comm]
      have hsw (q) : ∑ p, kdelta b' q * (kdelta p d * w a p c q) = kdelta b' q * w a d c q := by
        rw [← Finset.mul_sum, sum_kdelta_mul' d (fun p ↦ w a p c q)]
      simp_rw [hsw]; exact sum_kdelta_mul b' _
    rw [hs1, hs2]
  dsimp only [w] at hinner; rw [sum_congr₄ hinner]
  simp_rw [ricci_contract_24 hW htr b, mul_zero, zero_sub, mul_neg, Finset.sum_neg_distrib]
  let X := ∑ a, ∑ b', ∑ c, ∑ d, w a b' c d * w a d c b'
  let Y := ∑ a, ∑ b', ∑ c, ∑ d, w a b' c d * w a c b' d
  have hXY : X = Y := sum_congr₂ fun a b' ↦ Finset.sum_comm.trans <| sum_congr₂ fun c d ↦ by
    dsimp only [w]; rw [hW.antisymm_last (b a) (b b') (b d) (b c),
      hW.antisymm_last (b a) (b c) (b d) (b b')]; ring
  have hcyc (a b' c d) : w a b' c d * w a d c b' = (w a b' c d) ^ 2 - w a b' c d * w a c b' d := by
    dsimp only [w]; have hc := hW.cyclic_eq_zero (b a) (b d) (b c) (b b')
    rw [hW.swap_pairs (b d) (b c) (b a) (b b'), hW.antisymm_last (b a) (b b') (b d) (b c),
      hW.antisymm_first (b c) (b a) (b d) (b b'), hW.antisymm_last (b a) (b c) (b d) (b b'),
      neg_neg] at hc
    rw [show W_ten (b a) (b d) (b c) (b b') =
      W_ten (b a) (b b') (b c) (b d) - W_ten (b a) (b c) (b b') (b d) by linarith]; ring
  have hsum : X = quadHilbertSchmidtNormSq W_ten - Y := by
    rw [quadHilbertSchmidtNormSq_eq_sum W_ten b]; dsimp only [X, Y]
    simp_rw [hcyc, Finset.sum_sub_distrib]; dsimp only [w]
  change -(X) = _; linarith

private lemma cubicTri₂_W_R_R {W_ten : QuadForm W} (hW : IsAlgebraicCurvatureTensor W_ten)
    (htr : algebraicRicci W_ten = 0) : cubicTri₂ W_ten (R₀ W) (R₀ W) = 0 := by
  classical
  let b := stdOrthonormalBasis ℝ W; dsimp only [cubicTri₂]
  have hmul (a b' c d) : (∑ p, ∑ q, W_ten (b a) (b b') (b c) (b d) *
        R₀ W (b a) (b p) (b c) (b q) * R₀ W (b b') (b p) (b q) (b d)) =
      W_ten (b a) (b b') (b c) (b d) *
        (∑ p, ∑ q, R₀ W (b a) (b p) (b c) (b q) * R₀ W (b b') (b p) (b q) (b d)) := by
    rw [mul_sum₂]; exact sum_congr₂ fun _ _ ↦ by ring
  rw [sum_congr₄ fun a b' c d ↦ by rw [hmul, constCurvature_contract_24_33 b]]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ a, ∑ b', ∑ c, ∑ d, W_ten (b a) (b b') (b c) (b d) *
      (((2 : ℝ) - (finrank ℝ W : ℝ)) * (kdelta a c * kdelta b' d))) = 0 := by
    simp_rw [show ∀ a b' c d, W_ten (b a) (b b') (b c) (b d) *
        (((2 : ℝ) - (finrank ℝ W : ℝ)) * (kdelta a c * kdelta b' d)) =
        ((2 : ℝ) - (finrank ℝ W : ℝ)) *
          (kdelta a c * (kdelta b' d * W_ten (b a) (b b') (b c) (b d))) from fun _ _ _ _ ↦ by ring,
      ← Finset.mul_sum, sum_kdelta_mul, sum_diag_13_24_eq_zero hW htr b, mul_zero]
  have h2 : (∑ a, ∑ b', ∑ c, ∑ d, W_ten (b a) (b b') (b c) (b d) * (kdelta a b' * kdelta c d)) =
      0 := by
    simp_rw [show ∀ a b' c d, W_ten (b a) (b b') (b c) (b d) * (kdelta a b' * kdelta c d) =
        kdelta a b' * (kdelta c d * W_ten (b a) (b b') (b c) (b d)) from fun _ _ _ _ ↦ by ring,
      ← Finset.mul_sum, sum_kdelta_mul, hW.diag_first, Finset.sum_const_zero]
  rw [h1, h2, sub_zero]

/-- Constant-curvature perturbation of the cubic combination `I₁ - 4 I₂` by `λ̄ • R₀` where
`R₀ = (1 / 2) • (g ⊙ g)` and `algebraicRicci W_ten = 0`:
`(I₁ - 4 I₂)(W_ten + λ̄ • R₀) = (I₁ - 4 I₂)(W_ten) - 4 n (n - 1)² λ̄³`. -/
theorem cubic_combo_add_smul_constCurvature
    {W_ten : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hW : IsAlgebraicCurvatureTensor W_ten) (htr : algebraicRicci W_ten = 0) (lamBar : ℝ) :
    let R_const := (1 / 2 : ℝ) • LinearMap.BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)
    quadCubicI₁ (W_ten + lamBar • R_const) - 4 * quadCubicI₂ (W_ten + lamBar • R_const) =
      (quadCubicI₁ W_ten - 4 * quadCubicI₂ W_ten) -
        4 * (finrank ℝ W : ℝ) * ((finrank ℝ W : ℝ) - 1) ^ 2 * lamBar ^ 3 := by
  dsimp only
  have hRC := IsAlgebraicCurvatureTensor.constCurvature (W := W) 1
  rw [show (1 : ℝ) / 2 = 1 / 2 from rfl] at hRC
  rw [cubicTri₁_add_smul hW hRC lamBar, cubicTri₂_add_smul hW hRC lamBar,
    cubicTri₁_W_W_R hW, cubicTri₁_R_R_W hW htr, cubicTri₂_W_W_R hW htr,
    cubicTri₂_W_R_R hW htr, quadCubicI₁_constCurvature, quadCubicI₂_constCurvature]; ring

/-- Hilbert–Schmidt squared-norm perturbation formula under addition of `λ̄ • R₀` where
`R₀ = (1 / 2) • (g ⊙ g)` and `algebraicRicci W_ten = 0`:
`‖W_ten + λ̄ • R₀‖_HS² = ‖W_ten‖_HS² + 2 n (n - 1) λ̄²`. -/
theorem normSq_add_smul_constCurvature
    {W_ten : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hW : IsAlgebraicCurvatureTensor W_ten) (htr : algebraicRicci W_ten = 0) (lamBar : ℝ) :
    let R_const := (1 / 2 : ℝ) • LinearMap.BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)
    quadHilbertSchmidtNormSq (W_ten + lamBar • R_const) =
      quadHilbertSchmidtNormSq W_ten +
        2 * (finrank ℝ W : ℝ) * ((finrank ℝ W : ℝ) - 1) * lamBar ^ 2 := by
  dsimp only
  have horth : quadHilbertSchmidtInner W_ten
      (LinearMap.BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)) = 0 :=
    quadHilbertSchmidtInner_kulkarniNomizu_innerₗ_eq_zero hW.1 hW.2
      (fun u v ↦ by rw [← algebraicRicci_eq_sum W_ten (stdOrthonormalBasis ℝ W), htr]; rfl)
      (innerₗ W)
  rw [quadHilbertSchmidtNormSq_def, quadHilbertSchmidtInner_add_left,
    quadHilbertSchmidtInner_add_right, quadHilbertSchmidtInner_add_right,
    quadHilbertSchmidtInner_smul_left, quadHilbertSchmidtInner_smul_right,
    quadHilbertSchmidtInner_smul_left, quadHilbertSchmidtInner_smul_right,
    quadHilbertSchmidtInner_comm (LinearMap.BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)) W_ten,
    horth]
  simp only [mul_zero, add_zero, ← quadHilbertSchmidtNormSq_def,
    quadHilbertSchmidtNormSq_smul, quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ_self]; ring

private lemma two_dvd_sub_one_mul_add_two (n : ℕ) : 2 ∣ (n - 1) * (n + 2) := by
  rcases n with _ | m; · simp
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp only [Nat.add_sub_cancel]
  · exact ⟨k * (2 * k + 3), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 2), by ring⟩

private lemma cast_finrank_tracelessSubspace (hn : 1 ≤ finrank ℝ W) :
    (finrank ℝ (tracelessSubspace W) : ℝ) =
      ((finrank ℝ W : ℝ) - 1) * ((finrank ℝ W : ℝ) + 2) / 2 := by
  rw [finrank_tracelessSubspace,
    Nat.cast_div (two_dvd_sub_one_mul_add_two (finrank ℝ W)) (by norm_num)]
  push_cast [hn]; ring

/-- **Algebraic exact second-kind Einstein Bochner identity**: for `3 ≤ dim W`, an algebraic
curvature tensor `Rm_ten = W_ten + λ̄ • R₀` with `algebraicRicci W_ten = 0`, and any orthonormal
eigenbasis `{S_j}` of `curvatureOpSecondKind Rm_ten` with eigenvalues `λ_j`:
`3 * (2 (n - 1) λ̄ ‖Rm_ten‖_HS² + I₁(Rm_ten) - 4 I₂(Rm_ten))` equals the exact spectral expression
in `∑ j, λ_j ‖S_j · W_ten‖_HS²`, `λ̄³`, `λ̄ ∑ j, λ_j²`, and `∑ j, λ_j³`. -/
theorem algebraic_einstein_secondKind_bochner {ι : Type*} [Fintype ι]
    (hn : 3 ≤ finrank ℝ W) {W_ten Rm_ten : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hW : IsAlgebraicCurvatureTensor W_ten) (htr : algebraicRicci W_ten = 0) (lamBar : ℝ)
    (hRm : Rm_ten = W_ten + lamBar •
      ((1 / 2 : ℝ) • LinearMap.BilinForm.kulkarniNomizu (innerₗ W) (innerₗ W)))
    (S : OrthonormalBasis ι ℝ (tracelessSubspace W)) (lam : ι → ℝ)
    (heig : ∀ j, curvatureOpSecondKind Rm_ten (S j) = lam j • S j) :
    let n : ℝ := finrank ℝ W
    let N : ℝ := finrank ℝ (tracelessSubspace W)
    3 * (2 * (n - 1) * lamBar * quadHilbertSchmidtNormSq Rm_ten +
          quadCubicI₁ Rm_ten - 4 * quadCubicI₂ Rm_ten) =
      ∑ j, lam j * quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten) -
        (16 * N * (2 * N - 9 * n + 6) / (3 * n)) * lamBar ^ 3 +
        (16 * (2 * N - 12 * n + 6) / (3 * n)) * lamBar * ∑ j, lam j ^ 2 +
        16 * ∑ j, lam j ^ 3 := by
  let n : ℝ := finrank ℝ W; let N : ℝ := finrank ℝ (tracelessSubspace W)
  let μ : ι → ℝ := fun j ↦ lam j - lamBar
  have hn0 : n ≠ 0 := by dsimp [n]; exact Nat.cast_ne_zero.mpr (by omega)
  have hN_card : (Fintype.card ι : ℝ) = N := by
    dsimp [N]; exact_mod_cast (Module.finrank_eq_card_basis S.toBasis).symm
  have hN_val : N = (n - 1) * (n + 2) / 2 := by
    dsimp [n, N]; exact cast_finrank_tracelessSubspace (by omega)
  have hop :
      curvatureOpSecondKind Rm_ten = curvatureOpSecondKind W_ten + lamBar • LinearMap.id := by
    rw [hRm, curvatureOpSecondKind_add, smul_smul, show lamBar * (1 / 2 : ℝ) = lamBar / 2 by ring,
      curvatureOpSecondKind_constCurvature]
  have heigW (j : ι) : curvatureOpSecondKind W_ten (S j) = μ j • S j := by
    have h1 := heig j
    rw [hop, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
    dsimp [μ]; rw [sub_smul, ← h1]; abel
  have hμ1 : ∑ j, μ j = 0 := by
    have htr_op := trace_curvatureOpSecondKind hW (by omega)
    rw [algebraicScalar_def, htr, map_zero, mul_zero, LinearMap.trace_eq_sum_inner _ S] at htr_op
    simp_rw [heigW, real_inner_smul_right, real_inner_self_eq_norm_sq, S.orthonormal.1,
      one_pow, mul_one] at htr_op; exact htr_op
  have hμ2 : ∑ j, μ j ^ 2 = (3 / 4 : ℝ) * quadHilbertSchmidtNormSq W_ten := by
    obtain ⟨S', hS'⟩ := exists_orthonormalBasis_eigenvectors_secondKind hW
    have hsym := isSymmetric_curvatureOpSecondKind hW
    have htr1 : LinearMap.trace ℝ (tracelessSubspace W)
        (curvatureOpSecondKind W_ten ∘ₗ curvatureOpSecondKind W_ten) = ∑ j, μ j ^ 2 := by
      rw [LinearMap.trace_eq_sum_inner _ S]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.comp_apply, ← hsym, heigW, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, S.orthonormal.1 j, one_pow, mul_one]; ring
    have htr2 : LinearMap.trace ℝ (tracelessSubspace W)
        (curvatureOpSecondKind W_ten ∘ₗ curvatureOpSecondKind W_ten) =
        ∑ k, (secondKindEigenvalues hW k) ^ 2 := by
      rw [LinearMap.trace_eq_sum_inner _ S']; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LinearMap.comp_apply, ← hsym, hS', real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, S'.orthonormal.1 k, one_pow, mul_one]; ring
    rw [← htr1, htr2, sum_sq_secondKindEigenvalues_of_ricci_eq_zero hW htr]
  have hL2 : ∑ j, lam j ^ 2 = ∑ j, μ j ^ 2 + N * lamBar ^ 2 := by
    simp_rw [show ∀ j, lam j ^ 2 = μ j ^ 2 + (2 * lamBar) * μ j + lamBar ^ 2 from
      fun _ ↦ by dsimp [μ]; ring, Finset.sum_add_distrib, ← Finset.mul_sum, hμ1, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN_card]
  have hL3 : ∑ j, lam j ^ 3 = ∑ j, μ j ^ 3 + 3 * lamBar * ∑ j, μ j ^ 2 + N * lamBar ^ 3 := by
    simp_rw [show ∀ j, lam j ^ 3 = μ j ^ 3 + (3 * lamBar) * μ j ^ 2 + (3 * lamBar ^ 2) * μ j +
      lamBar ^ 3 from fun _ ↦ by dsimp [μ]; ring, Finset.sum_add_distrib, ← Finset.mul_sum,
      hμ1, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN_card]
  have hact_diff :
      ∑ j, μ j * quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten) =
        ∑ j, lam j * quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten) -
          lamBar * (4 * ((N - 3) / n) * quadHilbertSchmidtNormSq W_ten) := by
    simp_rw [show ∀ j, μ j * quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W)
      W_ten) = lam j * quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten) -
        lamBar * quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten) from
      fun _ ↦ by dsimp [μ]; ring, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_quadHilbertSchmidtNormSq_symActionQuad hW htr (by omega) S]; dsimp only [N, n]
  have hweyl := weyl_secondKind_cubic_identity hW htr (by omega) S μ heigW
  have hnormRm := normSq_add_smul_constCurvature hW htr lamBar
  have hcubRm := cubic_combo_add_smul_constCurvature hW htr lamBar
  dsimp only at hnormRm hcubRm; rw [← hRm] at hnormRm hcubRm
  have hW_norm : quadHilbertSchmidtNormSq W_ten = (4 / 3 : ℝ) * ∑ j, μ j ^ 2 := by
    rw [hμ2]; ring
  calc 3 * (2 * (n - 1) * lamBar * quadHilbertSchmidtNormSq Rm_ten +
          quadCubicI₁ Rm_ten - 4 * quadCubicI₂ Rm_ten)
      = 3 * (2 * (n - 1) * lamBar * quadHilbertSchmidtNormSq Rm_ten +
          (quadCubicI₁ Rm_ten - 4 * quadCubicI₂ Rm_ten)) := by ring
    _ = 6 * (n - 1) * lamBar * quadHilbertSchmidtNormSq W_ten +
          3 * (quadCubicI₁ W_ten - 4 * quadCubicI₂ W_ten) := by
        rw [hnormRm, hcubRm]; dsimp only [n]; ring
    _ = 6 * (n - 1) * lamBar * ((4 / 3 : ℝ) * ∑ j, μ j ^ 2) +
          (∑ j, μ j * quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten) +
            16 * ∑ j, μ j ^ 3) := by rw [hW_norm, hweyl]
    _ = ∑ j, lam j * quadHilbertSchmidtNormSq (symActionQuad (S j : SymmetricTwoTensor W) W_ten) -
          (16 * N * (2 * N - 9 * n + 6) / (3 * n)) * lamBar ^ 3 +
          (16 * (2 * N - 12 * n + 6) / (3 * n)) * lamBar * ∑ j, lam j ^ 2 +
          16 * ∑ j, lam j ^ 3 := by
        rw [hact_diff, hW_norm, hL2, hL3, hN_val]; field_simp [hn0]; ring

/-- **Manifold exact Einstein Bochner formula of the second kind**: on a smooth Riemannian manifold
`(M, g)` of dimension `3 ≤ dim E` with `(leviCivitaConnection I M).IsEinstein`, for any `x : M`
and any orthonormal eigenbasis `{S_j}` of `curvatureOpSecondKind (Rm_x)` with eigenvalues `λ_j`,
`3 ⟪Δ Rm, Rm⟫_x` equals the exact spectral combination of `∑ j, λ_j ‖S_j · W_x‖_HS²`, `λ̄³`,
`λ̄ ∑ j, λ_j²`, and `∑ j, λ_j³`, where `λ̄ = Scal(x) / (n (n - 1))`. -/
theorem einstein_exact_secondKind_bochner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] [T2Space M]
    (hn : 3 ≤ finrank ℝ E) (heinst : (leviCivitaConnection I M).IsEinstein) (x : M)
    {ι : Type*} [Fintype ι]
    (S : OrthonormalBasis ι ℝ (tracelessSubspace (TangentSpace I x))) (lam : ι → ℝ)
    (heig : ∀ j, curvatureOpSecondKind ((leviCivitaConnection I M).riemannCurvatureTensor x)
      (S j) = lam j • S j) :
    let nab := leviCivitaConnection I M
    let n : ℝ := finrank ℝ E
    let N : ℝ := finrank ℝ (tracelessSubspace (TangentSpace I x))
    let lamBar : ℝ := nab.scalarCurvature x / (n * (n - 1))
    3 * covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
        (riemannTensorCLM I M x) =
      ∑ j, lam j * quadHilbertSchmidtNormSq
          (symActionQuad (S j : SymmetricTwoTensor (TangentSpace I x)) (nab.weylTensor x)) -
        (16 * N * (2 * N - 9 * n + 6) / (3 * n)) * lamBar ^ 3 +
        (16 * (2 * N - 12 * n + 6) / (3 * n)) * lamBar * ∑ j, lam j ^ 2 +
        16 * ∑ j, lam j ^ 3 := by
  let nab := leviCivitaConnection I M
  let n : ℝ := finrank ℝ E
  let lamBar : ℝ := nab.scalarCurvature x / (n * (n - 1))
  have hdim_eq : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  have hn_r : (3 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  have hRm : nab.riemannCurvatureTensor x = nab.weylTensor x + lamBar •
      ((1 / 2 : ℝ) • LinearMap.BilinForm.kulkarniNomizu
        (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x))) := by
    have hdec := nab.riemannCurvatureTensor_eq_weyl_add_tracelessRicci_add_scalar x
      (by rw [hdim_eq]; exact hn)
    have htr_ric := (isEinsteinAt_iff nab x).mp (heinst.isEinsteinAt x)
    rw [htr_ric, map_zero, LinearMap.zero_apply, smul_zero, add_zero] at hdec
    rw [hdec, smul_smul]; congr 2
    rw [show (finrank ℝ (TangentSpace I x) : ℝ) = n from congrArg Nat.cast hdim_eq]
    dsimp only [lamBar]; field_simp [show n ≠ 0 by linarith, show n - 1 ≠ 0 by linarith]
  have hboch := covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinstein_of_two_le I M
    (by omega) (by omega) heinst x
  rw [covFormNormSq_riemannTensorCLM_eq_quadHilbertSchmidtNormSq I M x] at hboch
  have halg := algebraic_einstein_secondKind_bochner (W := TangentSpace I x)
    (by rw [hdim_eq]; exact hn)
    (IsAlgebraicCurvatureTensor.weylTensor nab (isMetricCompatible_leviCivitaConnection I)
      (torsion_leviCivitaConnection_eq_zero I) x)
    (algebraicRicci_weylTensor_eq_zero nab x (by rw [hdim_eq]; omega))
    lamBar hRm S lam heig
  dsimp only at halg; rw [hdim_eq] at halg
  calc 3 * covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
          (riemannTensorCLM I M x)
      = 3 * (2 * (n - 1) * lamBar * quadHilbertSchmidtNormSq (nab.riemannCurvatureTensor x) +
          quadCubicI₁ (nab.riemannCurvatureTensor x) -
          4 * quadCubicI₂ (nab.riemannCurvatureTensor x)) := by rw [hboch]
    _ = _ := halg

end EinsteinSecondKindBochner

/-! ### 4. Non-Degenerate Six-Dimensional Witnesses -/

section NonDegenerateWitnesses

private lemma manifold_constCurv_witness_aux {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] [T2Space M]
    (hn : 3 ≤ finrank ℝ E) (heinst : (leviCivitaConnection I M).IsEinstein) (x : M) (c : ℝ)
    (hW0 : (leviCivitaConnection I M).weylTensor x = 0)
    (hlam : (leviCivitaConnection I M).scalarCurvature x /
      ((finrank ℝ (TangentSpace I x) : ℝ) *
        ((finrank ℝ (TangentSpace I x) : ℝ) - 1)) = c)
    (hLap0 : covFormLaplacian I M 3 (riemannTensorCLM I M) x = 0) :
    let nab := leviCivitaConnection I M
    let T := TangentSpace I x
    let S := stdOrthonormalBasis ℝ (tracelessSubspace T)
    let lam : Fin (finrank ℝ (tracelessSubspace T)) → ℝ := fun _ ↦ c
    let n : ℝ := finrank ℝ E
    let N : ℝ := finrank ℝ (tracelessSubspace T)
    let lamBar : ℝ := nab.scalarCurvature x / (n * (n - 1))
    3 * covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
        (riemannTensorCLM I M x) = 0 ∧
      (∑ j, lam j * quadHilbertSchmidtNormSq
          (symActionQuad (S j : SymmetricTwoTensor T) (nab.weylTensor x)) -
        (16 * N * (2 * N - 9 * n + 6) / (3 * n)) * lamBar ^ 3 +
        (16 * (2 * N - 12 * n + 6) / (3 * n)) * lamBar * ∑ j, lam j ^ 2 +
        16 * ∑ j, lam j ^ 3) = 0 := by
  intro nab T S lam n N lamBar
  have hop : curvatureOpSecondKind (nab.riemannCurvatureTensor x) = c • LinearMap.id := by
    dsimp only [nab]
    rw [curvatureOpSecondKind_riemannCurvatureTensor_of_isEinsteinAt _ x (heinst.isEinsteinAt x)
      (by exact hn), hW0, curvatureOpSecondKind_zero, zero_add, hlam]
  have heig (j) : curvatureOpSecondKind (nab.riemannCurvatureTensor x) (S j) = lam j • S j := by
    dsimp [lam]; rw [hop, LinearMap.smul_apply, LinearMap.id_apply]
  have hboch := einstein_exact_secondKind_bochner I M hn heinst x S lam heig
  have hLHS : 3 * covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
      (riemannTensorCLM I M x) = 0 := by rw [hLap0, covFormInner_zero_left, mul_zero]
  exact ⟨hLHS, hboch.symm.trans hLHS⟩

private lemma witness_sphereSix_aux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n0 : ℕ} [Fact (finrank ℝ E = n0 + 1)] (hn0 : n0 = 6) (p : Metric.sphere (0 : E) 1) :
    let nabS := leviCivitaConnection (𝓡 n0) (Metric.sphere (0 : E) 1)
    let S := stdOrthonormalBasis ℝ (tracelessSubspace (TangentSpace (𝓡 n0) p))
    let lam : Fin (finrank ℝ (tracelessSubspace (TangentSpace (𝓡 n0) p))) → ℝ := fun _ ↦ 1
    let n : ℝ := finrank ℝ (EuclideanSpace ℝ (Fin n0))
    let N : ℝ := finrank ℝ (tracelessSubspace (TangentSpace (𝓡 n0) p))
    let lamBar : ℝ := nabS.scalarCurvature p / (n * (n - 1))
    Nontrivial (Metric.sphere (0 : E) 1) ∧
      0 < covFormNormSq (𝓡 n0) (Metric.sphere (0 : E) 1) 3
        (riemannTensorCLM (𝓡 n0) (Metric.sphere (0 : E) 1) p) ∧
      3 * covFormInner (𝓡 n0) (Metric.sphere (0 : E) 1) 3
        (covFormLaplacian (𝓡 n0) (Metric.sphere (0 : E) 1) 3
          (riemannTensorCLM (𝓡 n0) (Metric.sphere (0 : E) 1)) p)
        (riemannTensorCLM (𝓡 n0) (Metric.sphere (0 : E) 1) p) = 0 ∧
      (∑ j, lam j * quadHilbertSchmidtNormSq
          (symActionQuad (S j : SymmetricTwoTensor (TangentSpace (𝓡 n0) p)) (nabS.weylTensor p)) -
        (16 * N * (2 * N - 9 * n + 6) / (3 * n)) * lamBar ^ 3 +
        (16 * (2 * N - 12 * n + 6) / (3 * n)) * lamBar * ∑ j, lam j ^ 2 +
        16 * ∑ j, lam j ^ 3) = 0 := by
  subst hn0
  have hB := riemannBochner_sphere (E := E) (n := 6) (by omega) p
  have hres := manifold_constCurv_witness_aux (𝓡 6) (Metric.sphere (0 : E) 1)
    (by rw [finrank_euclideanSpace_fin]; omega) TauCeti.isEinstein_sphere p 1
    (weylTensor_sphere (by omega) p)
    (by rw [show finrank ℝ (TangentSpace (𝓡 6) p) = 6 from finrank_euclideanSpace_fin,
      scalarCurvature_sphere]; norm_num)
    (covFormLaplacian_riemannTensorCLM_sphere p)
  exact ⟨hB.1, hB.2.2.1, hres⟩

/-- **Non-degenerate sphere witness (`S⁶`)**: the unit round `6`-sphere is nontrivial with strictly
positive curvature norm, `3 ⟪Δ Rm, Rm⟫ = 0`, and the spectral right-hand side of
`einstein_exact_secondKind_bochner` explicitly vanishes (`0 = 0`). -/
theorem secondKindCubic_witness_sphereSix
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :
    let nabS := leviCivitaConnection (𝓡 6) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)
    let S := stdOrthonormalBasis ℝ (tracelessSubspace (TangentSpace (𝓡 6) p))
    let lam : Fin (finrank ℝ (tracelessSubspace (TangentSpace (𝓡 6) p))) → ℝ := fun _ ↦ 1
    let n : ℝ := finrank ℝ (EuclideanSpace ℝ (Fin 6))
    let N : ℝ := finrank ℝ (tracelessSubspace (TangentSpace (𝓡 6) p))
    let lamBar : ℝ := nabS.scalarCurvature p / (n * (n - 1))
    Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) ∧
      0 < covFormNormSq (𝓡 6) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) 3
        (riemannTensorCLM (𝓡 6) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) p) ∧
      3 * covFormInner (𝓡 6) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) 3
        (covFormLaplacian (𝓡 6) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) 3
          (riemannTensorCLM (𝓡 6) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)) p)
        (riemannTensorCLM (𝓡 6) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) p) = 0 ∧
      (∑ j, lam j * quadHilbertSchmidtNormSq
          (symActionQuad (S j : SymmetricTwoTensor (TangentSpace (𝓡 6) p)) (nabS.weylTensor p)) -
        (16 * N * (2 * N - 9 * n + 6) / (3 * n)) * lamBar ^ 3 +
        (16 * (2 * N - 12 * n + 6) / (3 * n)) * lamBar * ∑ j, lam j ^ 2 +
        16 * ∑ j, lam j ^ 3) = 0 :=
  @witness_sphereSix_aux (EuclideanSpace ℝ (Fin 7)) _ _ 6 ⟨finrank_euclideanSpace_fin⟩ rfl p

/-- **Flat Euclidean witness (`ℝ⁶`)**: on `EuclideanSpace ℝ (Fin 6)`,
`einstein_exact_secondKind_bochner` holds with both sides equal to zero (`0 = 0`). -/
theorem secondKindCubic_witness_euclideanSix (x : EuclideanSpace ℝ (Fin 6)) :
    let nabE := leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6))
    let T := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) x
    let S := stdOrthonormalBasis ℝ (tracelessSubspace T)
    let lam : Fin (finrank ℝ (tracelessSubspace T)) → ℝ := fun _ ↦ 0
    let n : ℝ := finrank ℝ (EuclideanSpace ℝ (Fin 6))
    let N : ℝ := finrank ℝ (tracelessSubspace T)
    let lamBar : ℝ := nabE.scalarCurvature x / (n * (n - 1))
    3 * covFormInner 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6)) 3
        (covFormLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6)) 3
          (riemannTensorCLM 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6))) x)
        (riemannTensorCLM 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6)) x) = 0 ∧
      (∑ j, lam j * quadHilbertSchmidtNormSq
          (symActionQuad (S j : SymmetricTwoTensor T) (nabE.weylTensor x)) -
        (16 * N * (2 * N - 9 * n + 6) / (3 * n)) * lamBar ^ 3 +
        (16 * (2 * N - 12 * n + 6) / (3 * n)) * lamBar * ∑ j, lam j ^ 2 +
        16 * ∑ j, lam j ^ 3) = 0 := by
  have heinst : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 6))
      (EuclideanSpace ℝ (Fin 6))).IsEinstein := by
    rw [isEinstein_iff]; intro y; rw [isEinsteinAt_iff, tracelessRicciTensor_def]
    simp [scalarCurvature_leviCivitaConnection_model_space]
  have hW0 : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 6))
      (EuclideanSpace ℝ (Fin 6))).weylTensor x = 0 := by
    rw [weylTensor_eq_zero_of_curvatureTensor_eq_zero]
    exact curvatureTensor_leviCivitaConnection_model_space x
  exact manifold_constCurv_witness_aux 𝓘(ℝ, EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6))
    (by rw [finrank_euclideanSpace_fin]; omega) heinst x 0 hW0
    (by simp [scalarCurvature_leviCivitaConnection_model_space])
    (covFormLaplacian_riemannTensorCLM_euclideanSpace 6 x)

end NonDegenerateWitnesses

end RiemannianGeometry
