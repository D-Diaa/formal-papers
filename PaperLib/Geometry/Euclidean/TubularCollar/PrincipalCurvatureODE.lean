/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Geometry.Euclidean.TubularCollar.NormalNeighborhood

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Geometry.Euclidean.TubularCollar.FlowCollar

/-!
# Shape-Operator Diagonalization and Normal-Ray Collar Reflection ODE

Principal-curvature spectral decomposition of the shape operator
$D(\nabla t_\Omega)(y_0)|_{(N(y_0))^\perp}$ on a bounded $C^m$ domain $\Omega \subset \mathbb{R}^n$
($n \ge 1$) and the separable ordinary differential equation satisfied by volume-preserving
normal-ray reflections $\Phi_{\mathrm{norm}}(x) = \pi(x) + \varphi(\pi(x), t_\Omega(x)) N(\pi(x))$
when $m \ge 3$, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Orthonormal principal-curvature eigenbasis**
   (`EuclideanGeometry.exists_principalCurvature_eigenbasis`): for $m \ge 2$ and
   $y_0 \in \partial\Omega$, the Hessian $D(\nabla t_\Omega)(y_0)$ is self-adjoint and annihilates
   $N(y_0) = \nabla t_\Omega(y_0)$, so it restricts to a symmetric endomorphism of
   $(N(y_0))^\perp \cong \mathbb{R}^{n-1}$ admitting an orthonormal eigenbasis
   $v_1, \dots, v_{n-1}$ with eigenvalues $\lambda_1, \dots, \lambda_{n-1} \in \mathbb{R}$.
2. **Normal-ray principal-curvature ODE and conservation law**
   (`EuclideanGeometry.normalRay_collarReflection_ode`,
   `EuclideanGeometry.normalRay_collarReflection_integral`): for $m \ge 3$, differentiating the
   normal-ray parametrization $\Psi_{\mathrm{norm}}(z, u) = G(z) + u\,\nabla t_\Omega(G(z))$ at
   $(0, u)$ yields $\det D\Psi_{\mathrm{norm}}(0, u) = \prod_{i=1}^{n-1}(1 + u\lambda_i)$ in the
   principal-curvature frame. Combining the chain rule for
   $\Phi_{\mathrm{norm}} \circ \Psi_{\mathrm{norm}}(z, s) =
   \Psi_{\mathrm{norm}}(z, \varphi(G(z), s))$ with $\det D\Phi_{\mathrm{norm}} = -1$ gives
   $$\partial_s \varphi(y_0, s) =
     -\prod_{i=1}^{n-1} \frac{1 + s\lambda_i}{1 + \varphi(y_0, s)\lambda_i},$$
   or equivalently (when $\varphi(y_0, 0) = 0$),
   $$\int_0^{\varphi(y_0, s)} \prod_{i=1}^{n-1}(1 + \tau\lambda_i)\,d\tau
     = -\int_0^s \prod_{i=1}^{n-1}(1 + \tau\lambda_i)\,d\tau.$$

## Main results

- `EuclideanGeometry.exists_principalCurvature_eigenbasis`: existence of an orthonormal eigenbasis
  of $(N(y_0))^\perp$ for $D(\nabla t_\Omega)(y_0)$ when $m \ge 2$.
- `EuclideanGeometry.normalRay_collarReflection_ode`: principal-curvature differential equation for
  normal-ray volume-preserving reflections when $m \ge 3$.
- `EuclideanGeometry.normalRay_collarReflection_integral`: equivalent integral conservation law.

## References

- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, 2012, `doi:10.1007/978-1-4419-9982-5`.
- M. C. Delfour and J.-P. Zolésio, *Shapes and Geometries*, Advances in Design and Control,
  SIAM, 2011, ISBN 9780898719369, `doi:10.1137/1.9780898719826`.
- S. G. Krantz and H. R. Parks, *Distance to $C^k$ hypersurfaces*, J. Differential Equations
  **40** (1981), no. 1, 116–120, `doi:10.1016/0022-0396(81)90013-9`.
- H. Federer, *Curvature measures*, Trans. Amer. Math. Soc. **93** (1959), 418–491,
  `doi:10.1090/s0002-9947-1959-0110078-1`.
- G. Huisken, *Flow by mean curvature of convex surfaces into spheres*, J. Differential Geometry
  **20** (1984), no. 1, 237–266, `doi:10.4310/jdg/1214438998`.

## Tags

tubular neighborhood, shape operator, principal curvature, normal-ray reflection, ODE
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace Topology

namespace EuclideanGeometry

private lemma finrank_orthogonal_singleton_of_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {N₀ : EuclideanSpace ℝ (Fin n)} (hN₀ : N₀ ≠ 0) :
    Module.finrank ℝ (ℝ ∙ N₀)ᗮ = n - 1 := by
  have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ N₀)
  have hspan : Module.finrank ℝ (ℝ ∙ N₀) = 1 := finrank_span_singleton hN₀
  rw [finrank_euclideanSpace_fin] at horth
  omega

private lemma orthonormal_subtype_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : Submodule ℝ E} {ι : Type*} {v : ι → E}
    (hv : Orthonormal ℝ v) (hvT : ∀ i, v i ∈ T) :
    Orthonormal ℝ (fun i ↦ (⟨v i, hvT i⟩ : T)) :=
  ⟨fun i ↦ hv.1 i, fun _ _ hij ↦ hv.2 hij⟩

private lemma sum_inner_smul_eq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    {v : Fin d → E} (hv : Orthonormal ℝ v) (hfin : Module.finrank ℝ E = d) (y : E) :
    ∑ i : Fin d, ⟪y, v i⟫ • v i = y := by
  by_cases hd : 0 < d
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let b : OrthonormalBasis (Fin d) ℝ E :=
      (basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent
        (by simp [hfin])).toOrthonormalBasis (by
          rwa [coe_basisOfLinearIndependentOfCardEqFinrank])
    simpa [b, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank, real_inner_comm] using b.sum_repr' y
  · have hd0 : d = 0 := by omega
    subst hd0
    have : Subsingleton E := Module.finrank_zero_iff.mp hfin
    exact Subsingleton.elim _ _

private noncomputable def tangentProdEquiv {n : ℕ} (hn : 1 ≤ n)
    {N₀ : EuclideanSpace ℝ (Fin n)} (hN₀ : N₀ ≠ 0)
    {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (hv_orth : Orthonormal ℝ v) (hvT : ∀ i, v i ∈ (ℝ ∙ N₀)ᗮ) :
    (Fin ((n - 1) + 1) → ℝ) ≃ₗ[ℝ] ((ℝ ∙ N₀)ᗮ × ℝ) where
  toFun c :=
    (∑ i : Fin (n - 1), c (Fin.castSucc i) • ⟨v i, hvT i⟩, c (Fin.last (n - 1)))
  invFun p := Fin.snoc (fun i : Fin (n - 1) ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin n)), v i⟫) p.2
  left_inv c := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp only [Fin.snoc_castSucc, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, sum_inner, real_inner_smul_left]
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, hv_orth.1 i, one_pow, mul_one]
      · intro k _ hki
        rw [hv_orth.2 hki, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (by simp)
    simp only [Fin.snoc_castSucc, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    let T := (ℝ ∙ N₀)ᗮ
    let vT : Fin (n - 1) → T := fun i ↦ ⟨v i, hvT i⟩
    have hvT_orth : Orthonormal ℝ vT := orthonormal_subtype_of_orthonormal hv_orth hvT
    simpa [vT] using congrArg Subtype.val
      (sum_inner_smul_eq_self hvT_orth (finrank_orthogonal_singleton_of_ne_zero hn hN₀) p.1)
  map_add' a b := by
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [mul_smul, Finset.smul_sum]

private lemma tangentProdEquiv_single_last {n : ℕ} (hn : 1 ≤ n)
    {N₀ : EuclideanSpace ℝ (Fin n)} (hN₀ : N₀ ≠ 0)
    {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (hv_orth : Orthonormal ℝ v) (hvT : ∀ i, v i ∈ (ℝ ∙ N₀)ᗮ) :
    tangentProdEquiv hn hN₀ hv_orth hvT (Pi.single (Fin.last (n - 1)) 1) =
      ((0 : (ℝ ∙ N₀)ᗮ), 1) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [tangentProdEquiv, Fin.castSucc_ne_last]
  · simp [tangentProdEquiv]

private lemma tangentProdEquiv_single_castSucc {n : ℕ} (hn : 1 ≤ n)
    {N₀ : EuclideanSpace ℝ (Fin n)} (hN₀ : N₀ ≠ 0)
    {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (hv_orth : Orthonormal ℝ v) (hvT : ∀ i, v i ∈ (ℝ ∙ N₀)ᗮ) (j₀ : Fin (n - 1)) :
    tangentProdEquiv hn hN₀ hv_orth hvT (Pi.single (Fin.castSucc j₀) 1) =
      (⟨v j₀, hvT j₀⟩, 0) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [tangentProdEquiv, Pi.single_apply]
  · simp [tangentProdEquiv, (Fin.castSucc_ne_last j₀).symm]

private noncomputable def tangentDirEquiv {n : ℕ} (hn : 1 ≤ n)
    {N₀ : EuclideanSpace ℝ (Fin n)} (hN₀_norm : ‖N₀‖ = 1)
    {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (hv_orth : Orthonormal ℝ v) (hv_perp : ∀ i, ⟪v i, N₀⟫ = 0) :
    (Fin ((n - 1) + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun c :=
    (∑ i : Fin (n - 1), c (Fin.castSucc i) • v i) + c (Fin.last (n - 1)) • N₀
  invFun x := Fin.snoc (fun i : Fin (n - 1) ↦ ⟪x, v i⟫) ⟪x, N₀⟫
  left_inv c := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last, inner_add_left, sum_inner, real_inner_smul_left]
      have hsum0 : ∑ i : Fin (n - 1), c (Fin.castSucc i) * ⟪v i, N₀⟫ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hv_perp i, mul_zero]
      rw [hsum0, zero_add, real_inner_self_eq_norm_sq, hN₀_norm, one_pow, mul_one]
    · intro i
      simp only [Fin.snoc_castSucc, inner_add_left, sum_inner, real_inner_smul_left]
      have hN0 : ⟪N₀, v i⟫ = 0 := by rw [real_inner_comm]; exact hv_perp i
      rw [hN0, mul_zero, add_zero, Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, hv_orth.1 i, one_pow, mul_one]
      · intro k _ hki
        rw [hv_orth.2 hki, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  right_inv x := by
    let E := EuclideanSpace ℝ (Fin n)
    let T := (ℝ ∙ N₀)ᗮ
    have hN₀ : N₀ ≠ 0 := by rintro rfl; simp at hN₀_norm
    have hvT : ∀ i : Fin (n - 1), v i ∈ T := fun i ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [real_inner_comm]; exact hv_perp i)
    let xT : E := x - ⟪x, N₀⟫ • N₀
    have hxT_mem : xT ∈ T := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      dsimp [xT]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN₀_norm,
        one_pow, mul_one, real_inner_comm, sub_self]
    let vT : Fin (n - 1) → T := fun i ↦ ⟨v i, hvT i⟩
    have hvT_orth : Orthonormal ℝ vT := orthonormal_subtype_of_orthonormal hv_orth hvT
    have hsum_T : (∑ i : Fin (n - 1), ⟪xT, v i⟫ • v i) = xT := by
      have h1 := congrArg Subtype.val
        (sum_inner_smul_eq_self hvT_orth (finrank_orthogonal_singleton_of_ne_zero hn hN₀)
          ⟨xT, hxT_mem⟩)
      simpa [vT] using h1
    have hinner_xT : ∀ i : Fin (n - 1), ⟪xT, v i⟫ = ⟪x, v i⟫ := by
      intro i
      dsimp [xT]
      rw [inner_sub_left, real_inner_smul_left]
      have h0 : ⟪N₀, v i⟫ = 0 := by rw [real_inner_comm]; exact hv_perp i
      rw [h0, mul_zero, sub_zero]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [← hinner_xT]
    rw [hsum_T]
    dsimp [xT]
    abel
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, smul_add, RingHom.id_apply]

private lemma tangentDirEquiv_symm_normal {n : ℕ} (hn : 1 ≤ n)
    {N₀ : EuclideanSpace ℝ (Fin n)} (hN₀_norm : ‖N₀‖ = 1)
    {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (hv_orth : Orthonormal ℝ v) (hv_perp : ∀ i, ⟪v i, N₀⟫ = 0) :
    (tangentDirEquiv hn hN₀_norm hv_orth hv_perp).symm N₀ =
      Pi.single (Fin.last (n - 1)) 1 := by
  apply (tangentDirEquiv hn hN₀_norm hv_orth hv_perp).injective
  rw [LinearEquiv.apply_symm_apply]
  simp [tangentDirEquiv, Fin.castSucc_ne_last]

private lemma tangentDirEquiv_symm_smul_vec {n : ℕ} (hn : 1 ≤ n)
    {N₀ : EuclideanSpace ℝ (Fin n)} (hN₀_norm : ‖N₀‖ = 1)
    {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (hv_orth : Orthonormal ℝ v) (hv_perp : ∀ i, ⟪v i, N₀⟫ = 0)
    (a : ℝ) (j₀ : Fin (n - 1)) :
    (tangentDirEquiv hn hN₀_norm hv_orth hv_perp).symm (a • v j₀) =
      a • Pi.single (Fin.castSucc j₀) 1 := by
  apply (tangentDirEquiv hn hN₀_norm hv_orth hv_perp).injective
  rw [LinearEquiv.apply_symm_apply, map_smul]
  simp [tangentDirEquiv, Pi.single_apply, (Fin.castSucc_ne_last j₀).symm]

private lemma det_tangentFrame_diag {n : ℕ} (hn : 1 ≤ n)
    {N₀ : EuclideanSpace ℝ (Fin n)} (hN₀_norm : ‖N₀‖ = 1)
    {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (hv_orth : Orthonormal ℝ v) (hv_perp : ∀ i, ⟪v i, N₀⟫ = 0)
    (lam : Fin (n - 1) → ℝ)
    (L : ((ℝ ∙ N₀)ᗮ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL_last : L (0, 1) = N₀)
    (hL_tan : ∀ j₀ : Fin (n - 1),
      L (⟨v j₀, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by rw [real_inner_comm]; exact hv_perp j₀)⟩, 0) = lam j₀ • v j₀) :
    let hN₀ : N₀ ≠ 0 := by rintro rfl; simp at hN₀_norm
    let hvT : ∀ i, v i ∈ (ℝ ∙ N₀)ᗮ := fun i ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by rw [real_inner_comm]; exact hv_perp i)
    let P := tangentProdEquiv hn hN₀ hv_orth hvT
    let Q := tangentDirEquiv hn hN₀_norm hv_orth hv_perp
    LinearMap.det ((Q.symm.toLinearMap.comp L.toLinearMap).comp P.toLinearMap) =
      ∏ i : Fin (n - 1), lam i := by
  intro hN₀ hvT P Q
  let M_u : Matrix (Fin ((n - 1) + 1)) (Fin ((n - 1) + 1)) ℝ :=
    Matrix.diagonal (Fin.snoc lam 1)
  have hconj : LinearMap.toMatrix (Pi.basisFun ℝ (Fin ((n - 1) + 1)))
      (Pi.basisFun ℝ (Fin ((n - 1) + 1)))
      ((Q.symm.toLinearMap.comp L.toLinearMap).comp P.toLinearMap) = M_u := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, LinearMap.coe_comp, LinearMap.coe_comp,
      Function.comp_apply, Function.comp_apply, Pi.basisFun_repr]
    simp only [LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
    refine Fin.lastCases ?_ ?_ j
    · rw [tangentProdEquiv_single_last hn hN₀ hv_orth hvT, hL_last,
        tangentDirEquiv_symm_normal hn hN₀_norm hv_orth hv_perp]
      refine Fin.lastCases ?_ ?_ i
      · simp [M_u, Matrix.diagonal_apply_eq]
      · intro i₀
        have hne : Fin.castSucc i₀ ≠ Fin.last (n - 1) := Fin.castSucc_ne_last i₀
        simp [M_u, hne]
    · intro j₀
      rw [tangentProdEquiv_single_castSucc hn hN₀ hv_orth hvT j₀, hL_tan j₀,
        tangentDirEquiv_symm_smul_vec hn hN₀_norm hv_orth hv_perp (lam j₀) j₀]
      refine Fin.lastCases ?_ ?_ i
      · have hne : Fin.last (n - 1) ≠ Fin.castSucc j₀ := (Fin.castSucc_ne_last j₀).symm
        simp [M_u, hne]
      · intro i₀
        by_cases hij : i₀ = j₀
        · subst hij
          simp [M_u, Matrix.diagonal_apply_eq, Fin.snoc_castSucc]
        · have hne : Fin.castSucc i₀ ≠ Fin.castSucc j₀ := Fin.castSucc_inj.ne.mpr hij
          simp [M_u, hne]
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin ((n - 1) + 1))), hconj]
  simp [M_u, Matrix.det_diagonal, Fin.prod_univ_castSucc, Fin.snoc_castSucc]

private lemma det_tangentFrame_lowerTriangular {n : ℕ} (hn : 1 ≤ n)
    {N₀ : EuclideanSpace ℝ (Fin n)} (hN₀ : N₀ ≠ 0)
    {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (hv_orth : Orthonormal ℝ v) (hvT : ∀ i, v i ∈ (ℝ ∙ N₀)ᗮ)
    (ℓ : (ℝ ∙ N₀)ᗮ →L[ℝ] ℝ) (c : ℝ) :
    let P := tangentProdEquiv hn hN₀ hv_orth hvT
    LinearMap.det ((P.symm.toLinearMap.comp ((ContinuousLinearMap.fst ℝ (ℝ ∙ N₀)ᗮ ℝ).prod
      (ℓ.comp (ContinuousLinearMap.fst ℝ (ℝ ∙ N₀)ᗮ ℝ) +
        c • ContinuousLinearMap.snd ℝ (ℝ ∙ N₀)ᗮ ℝ)).toLinearMap).comp P.toLinearMap) = c := by
  intro P
  let L : ((ℝ ∙ N₀)ᗮ × ℝ) →L[ℝ] ((ℝ ∙ N₀)ᗮ × ℝ) :=
    (ContinuousLinearMap.fst ℝ (ℝ ∙ N₀)ᗮ ℝ).prod
      (ℓ.comp (ContinuousLinearMap.fst ℝ (ℝ ∙ N₀)ᗮ ℝ) +
        c • ContinuousLinearMap.snd ℝ (ℝ ∙ N₀)ᗮ ℝ)
  let M_mat : Matrix (Fin ((n - 1) + 1)) (Fin ((n - 1) + 1)) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin ((n - 1) + 1))) (Pi.basisFun ℝ (Fin ((n - 1) + 1)))
      ((P.symm.toLinearMap.comp L.toLinearMap).comp P.toLinearMap)
  have hcol_last : ∀ i : Fin ((n - 1) + 1),
      M_mat i (Fin.last (n - 1)) = if i = Fin.last (n - 1) then c else 0 := by
    intro i
    dsimp [M_mat]
    rw [tangentProdEquiv_single_last hn hN₀ hv_orth hvT]
    have hL_last : L ((0 : (ℝ ∙ N₀)ᗮ), 1) = c • P (Pi.single (Fin.last (n - 1)) 1) := by
      rw [tangentProdEquiv_single_last hn hN₀ hv_orth hvT]
      simp [L]
    rw [hL_last, map_smul, P.symm_apply_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> ring
  have hcol_tan : ∀ (i : Fin ((n - 1) + 1)) (j₀ : Fin (n - 1)),
      M_mat i (Fin.castSucc j₀) =
        (if i = Fin.castSucc j₀ then 1 else 0) +
          if i = Fin.last (n - 1) then ℓ ⟨v j₀, hvT j₀⟩ else 0 := by
    intro i j₀
    dsimp [M_mat]
    rw [tangentProdEquiv_single_castSucc hn hN₀ hv_orth hvT j₀]
    have hL_tan : L (⟨v j₀, hvT j₀⟩, 0) =
        P (Pi.single (Fin.castSucc j₀) 1) +
          ℓ ⟨v j₀, hvT j₀⟩ • P (Pi.single (Fin.last (n - 1)) 1) := by
      rw [tangentProdEquiv_single_castSucc hn hN₀ hv_orth hvT j₀,
        tangentProdEquiv_single_last hn hN₀ hv_orth hvT]
      simp [L]
    rw [hL_tan, map_add, map_smul, P.symm_apply_apply, P.symm_apply_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
    split_ifs <;> ring
  have hlower : M_mat.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    revert hij'
    refine Fin.lastCases ?_ ?_ j
    · intro hlt
      simp [hcol_last, ne_of_lt hlt]
    · intro j₀ hlt
      have hi_ne_last : i ≠ Fin.last (n - 1) := by
        rintro rfl
        exact not_lt_of_ge (Fin.le_last (Fin.castSucc j₀)) hlt
      simp [hcol_tan, ne_of_lt hlt, hi_ne_last]
  have hdiag : ∀ i : Fin ((n - 1) + 1),
      M_mat i i = if i = Fin.last (n - 1) then c else 1 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [hcol_last]
    · intro i₀
      simp [hcol_tan, Fin.castSucc_ne_last i₀]
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin ((n - 1) + 1)))]
  change M_mat.det = c
  rw [Matrix.det_of_isLowerTriangular M_mat hlower]
  simp [hdiag]

/-- **Orthonormal principal-curvature eigenbasis of $(N(y_0))^\perp$.** For $n \ge 1$,
$m \in \{2, 3, \dots\} \cup \{\infty\}$ with $m \ge 2$, any bounded $C^m$ domain
$\Omega \subset \mathbb{R}^n$, any normal-neighborhood radius $r > 0$, and any
$y_0 \in \partial\Omega$, the shape operator $D(\nabla t_\Omega)(y_0)$ admits an orthonormal family
$v_1, \dots, v_{n-1} \in (N(y_0))^\perp$ of eigenvectors with real eigenvalues
$\lambda_1, \dots, \lambda_{n-1} \in \mathbb{R}$. -/
theorem exists_principalCurvature_eigenbasis {n : ℕ} (hn : 1 ≤ n)
    {m : ℕ∞} (hm : 2 ≤ m) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedCmDomain Ω (m : WithTop ℕ∞))
    {r : ℝ} (hr_pos : 0 < r) (hr : IsNormalNeighborhoodRadius Ω (m : WithTop ℕ∞) r)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ frontier Ω) :
    ∃ (lam : Fin (n - 1) → ℝ) (v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)),
      Orthonormal ℝ v ∧
      (∀ i, ⟪v i, boundaryOuterNormal Ω y₀⟫ = 0) ∧
      ∀ i, fderiv ℝ (gradient (Metric.orientedDist Ω)) y₀ (v i) = lam i • v i := by
  let E := EuclideanSpace ℝ (Fin n)
  let t := Metric.orientedDist Ω
  let N₀ := boundaryOuterNormal Ω y₀
  let T := (ℝ ∙ N₀)ᗮ
  let B := tubularNeighborhood (frontier Ω) r
  obtain ⟨hm2, hm1, _, _, _⟩ := withTopENat_coe_ge_two hm
  have hB_open : IsOpen B := isOpen_tubularNeighborhood (frontier Ω) r
  have hy₀B : y₀ ∈ B := by
    rw [mem_tubularNeighborhood_iff, Metric.infDist_zero_of_mem hy₀]; exact hr_pos
  have ht_Cm : ContDiffOn ℝ 2 t B := hr.2.1.2.2.2.1.of_le hm2
  have heik : IsEikonalOn t B := hr.2.2.2.1.1
  let A : E →L[ℝ] E := fderiv ℝ (gradient t) y₀
  -- Step 1: Symmetry of the Hessian A = D(∇t)(y₀) and invariance of T = (ℝ ∙ N₀)ᗮ.
  have hA_symm : A.toLinearMap.IsSymmetric := fun u v ↦ by
    dsimp [A]
    rw [inner_fderiv_gradient_symm (ht_Cm.contDiffAt (hB_open.mem_nhds hy₀B)) u v,
      real_inner_comm]
  have hgrad_N₀ : gradient t y₀ = N₀ := by
    rw [← (hr.2.2.2.2 y₀ hy₀B).1, hr.2.1.2.2.1 y₀ hy₀]
  have hA_N₀ : A N₀ = 0 := by
    rw [← hgrad_N₀]
    exact fderiv_gradient_self_eq_zero hB_open ht_Cm heik hy₀B
  have hA_T : ∀ w ∈ T, A w ∈ T := by
    intro w hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
    change ⟪N₀, A.toLinearMap w⟫ = 0
    rw [← hA_symm N₀ w]
    change ⟪A N₀, w⟫ = 0
    rw [hA_N₀, inner_zero_left]
  -- Step 2: Diagonalize the symmetric restriction A|_T on the (n - 1)-dimensional subspace T.
  let A_T : T →ₗ[ℝ] T := A.toLinearMap.restrict hA_T
  have hA_T_symm : A_T.IsSymmetric := hA_symm.restrict_invariant hA_T
  have hN₀_norm : ‖N₀‖ = 1 :=
    IsBoundedCmDomain.norm_boundaryOuterNormal_eq_one hm1 hΩ hy₀
  have hN₀_ne : N₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hN₀_norm; norm_num at hN₀_norm
  have hfin_T : Module.finrank ℝ T = n - 1 :=
    finrank_orthogonal_singleton_of_ne_zero hn hN₀_ne
  let b := hA_T_symm.eigenvectorBasis hfin_T
  let lam := hA_T_symm.eigenvalues hfin_T
  let v : Fin (n - 1) → E := fun i ↦ (b i : E)
  refine ⟨lam, v, ⟨b.orthonormal.1, fun _ _ hij ↦ b.orthonormal.2 hij⟩, ?_, ?_⟩
  · intro i
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).2
  · intro i
    exact congrArg Subtype.val (hA_T_symm.apply_eigenvectorBasis hfin_T i)

/-- **Principal-curvature differential equation for normal-ray volume-preserving reflections.**
For $n \ge 1$, $m \in \{3, 4, \dots\} \cup \{\infty\}$ with $m \ge 3$, a bounded $C^m$ domain
$\Omega \subset \mathbb{R}^n$, a normal-neighborhood radius $r > 0$, $y_0 \in \partial\Omega$, and
an orthonormal principal-curvature eigenbasis $(v_i, \lambda_i)_{i=1}^{n-1}$ of $(N(y_0))^\perp$
for $D(\nabla t_\Omega)(y_0)$, let $\delta_1 \le \delta < r$ satisfy $1 + u\lambda_i > 0$ for all
$|u| \le \delta$. If $\varphi$ is $C^1$ on an open neighborhood $W_\varphi$ of
$\partial\Omega \times (-\delta_1, \delta_1)$ with $\varphi(y, s) \in (-\delta, \delta)$ such that
the normal-ray reflection
$\Phi_{\mathrm{norm}}(x) = \pi(x) + \varphi(\pi(x), t_\Omega(x)) N(\pi(x))$ satisfies
$\det D\Phi_{\mathrm{norm}}(y_0 + s N(y_0)) = -1$ for all $s \in (-\delta_1, \delta_1)$, then
$$\partial_s \varphi(y_0, s) =
  -\prod_{i=1}^{n-1} \frac{1 + s\lambda_i}{1 + \varphi(y_0, s)\lambda_i}.$$ -/
theorem normalRay_collarReflection_ode {n : ℕ} (hn : 1 ≤ n)
    {m : ℕ∞} (hm : 3 ≤ m) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedCmDomain Ω (m : WithTop ℕ∞))
    {r : ℝ} (hr_pos : 0 < r) (hr : IsNormalNeighborhoodRadius Ω (m : WithTop ℕ∞) r)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ frontier Ω)
    {lam : Fin (n - 1) → ℝ} {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (hv_orth : Orthonormal ℝ v)
    (hv_perp : ∀ i, ⟪v i, boundaryOuterNormal Ω y₀⟫ = 0)
    (hv_eig : ∀ i, fderiv ℝ (gradient (Metric.orientedDist Ω)) y₀ (v i) = lam i • v i)
    {δ₁ δ : ℝ} (_hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ δ) (hδ_lt : δ < r)
    (hcurv_pos : ∀ (i : Fin (n - 1)) (u : ℝ), |u| ≤ δ → 0 < 1 + u * lam i)
    {W_φ : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hW_open : IsOpen W_φ)
    (hW_sub : frontier Ω ×ˢ Ioo (-δ₁) δ₁ ⊆ W_φ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ_C1 : ContDiffOn ℝ 1 (Function.uncurry φ) W_φ)
    (hφ_mem : ∀ y ∈ frontier Ω, ∀ s ∈ Ioo (-δ₁) δ₁, φ y s ∈ Ioo (-δ) δ)
    (hdet : ∀ s ∈ Ioo (-δ₁) δ₁,
      (fderiv ℝ (fun x ↦ Metric.nearestPointProj (frontier Ω) x +
          φ (Metric.nearestPointProj (frontier Ω) x) (Metric.orientedDist Ω x) •
            boundaryOuterNormal Ω (Metric.nearestPointProj (frontier Ω) x))
        (y₀ + s • boundaryOuterNormal Ω y₀)).det = -1) :
    ∀ s ∈ Ioo (-δ₁) δ₁,
      deriv (φ y₀) s = - (∏ i, (1 + s * lam i)) / (∏ i, (1 + φ y₀ s * lam i)) := by
  -- Step 1: Set up C^m regularity on the tubular neighborhood B and a normalized boundary chart G.
  let E := EuclideanSpace ℝ (Fin n)
  let t := Metric.orientedDist Ω
  let π := Metric.nearestPointProj (frontier Ω)
  let N := boundaryOuterNormal Ω
  let B := tubularNeighborhood (frontier Ω) r
  have hm_ge2 : 2 ≤ m := le_trans (by norm_num) hm
  obtain ⟨_hm2, hm1, _hm0, hm_sub1, _⟩ := withTopENat_coe_ge_two hm_ge2
  have hm_top3 : (3 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := WithTop.coe_le_coe.mpr hm
  have hB_open : IsOpen B := isOpen_tubularNeighborhood (frontier Ω) r
  have ht_C3 : ContDiffOn ℝ 3 t B := hr.2.1.2.2.2.1.of_le hm_top3
  have hgrad_C2 : ContDiffOn ℝ 2 (gradient t) B := by
    let toVec := (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
    exact toVec.contDiff.comp_contDiffOn
      (ht_C3.fderiv_of_isOpen hB_open (by norm_num))
  have hπ_C1 : ContDiffOn ℝ 1 π B := hr.2.1.1.of_le hm_sub1
  have ht_C1 : ContDiffOn ℝ 1 t B := ht_C3.of_le (by norm_num)
  let N₀ : EuclideanSpace ℝ (Fin n) := boundaryOuterNormal Ω y₀
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ boundaryOuterNormal Ω y₀)ᗮ
  obtain ⟨V_T, G, hV_open, h0V, hG_C3, hG0, hGV_mem, hG_fd0⟩ :=
    exists_normalized_boundary_chart hm_ge2 hΩ hy₀
  have hG_C1 : ContDiffOn ℝ 1 G V_T := hG_C3.of_le hm1
  have hV_maps_B : MapsTo G V_T B := fun z hz ↦ by
    rw [mem_tubularNeighborhood_iff, Metric.infDist_zero_of_mem (hGV_mem z hz)]
    exact hr_pos
  have hy₀B : y₀ ∈ B := hG0 ▸ hV_maps_B h0V
  let Ψ_norm : T × ℝ → E := fun p ↦ G p.1 + p.2 • gradient t (G p.1)
  have hΨ_C1 : ContDiffOn ℝ 1 Ψ_norm (V_T ×ˢ univ) := by
    have hG_fst : ContDiffOn ℝ 1 (fun p : T × ℝ ↦ G p.1) (V_T ×ˢ univ) :=
      hG_C1.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
    have hgrad_fst : ContDiffOn ℝ 1 (fun p : T × ℝ ↦ gradient t (G p.1)) (V_T ×ˢ univ) :=
      (hgrad_C2.of_le (by norm_num)).comp hG_fst (fun _ hp ↦ hV_maps_B hp.1)
    exact hG_fst.add (contDiff_snd.contDiffOn.smul hgrad_fst)
  have hΨ_ray : ∀ z ∈ V_T, ∀ u ∈ Ioo (-r) r,
      Ψ_norm (z, u) = G z + u • N (G z) ∧
      Ψ_norm (z, u) ∈ B ∧
      t (Ψ_norm (z, u)) = u ∧
      π (Ψ_norm (z, u)) = G z := by
    intro z hz u hu
    have hGz : G z ∈ frontier Ω := hGV_mem z hz
    have h_eq : Ψ_norm (z, u) = G z + u • N (G z) :=
      hr.2.2.1.2.2.2.2.2.2 (u, G z) ⟨hu, hGz⟩
    have h_inB : Ψ_norm (z, u) ∈ B := by
      rw [h_eq]; exact hr.2.2.1.2.1 (u, G z) ⟨hu, hGz⟩
    have h_pair := hr.2.2.1.2.2.2.1 (u, G z) ⟨hu, hGz⟩
    rw [← h_eq] at h_pair
    exact ⟨h_eq, h_inB, congrArg Prod.fst h_pair, congrArg Prod.snd h_pair⟩
  let W_norm : Set E := {x ∈ B | (π x, t x) ∈ W_φ}
  have hW_norm_open : IsOpen W_norm :=
    ((hπ_C1.continuousOn).prodMk ht_C1.continuousOn).isOpen_inter_preimage hB_open hW_open
  have hW_sub_B : W_norm ⊆ B := fun _ hx ↦ hx.1
  let Φ_norm : E → E := fun x ↦ π x + φ (π x) (t x) • N (π x)
  have hΦ_norm_C1 : ContDiffOn ℝ 1 Φ_norm W_norm := by
    have h_eq : EqOn Φ_norm (fun x ↦ π x + φ (π x) (t x) • gradient t x) W_norm := by
      intro x hx
      dsimp [Φ_norm, N, π, t]
      rw [(hr.2.2.2.2 x hx.1).1]
    have h_rhs : ContDiffOn ℝ 1 (fun x ↦ π x + φ (π x) (t x) • gradient t x) W_norm := by
      refine (hπ_C1.mono hW_sub_B).add ?_
      refine (hφ_C1.comp ((hπ_C1.mono hW_sub_B).prodMk (ht_C1.mono hW_sub_B))
        (fun _ hx ↦ hx.2)).smul ?_
      exact (hgrad_C2.of_le (by norm_num)).mono hW_sub_B
    exact h_rhs.congr h_eq
  let S₁ : Set (T × ℝ) := V_T ×ˢ Ioo (-δ₁) δ₁
  have hS₁_open : IsOpen S₁ := hV_open.prod isOpen_Ioo
  let M_loc : T × ℝ → T × ℝ := fun p ↦ (p.1, φ (G p.1) p.2)
  have hM_C1 : ContDiffOn ℝ 1 M_loc S₁ := by
    have hG_fst : ContDiffOn ℝ 1 (fun p : T × ℝ ↦ G p.1) S₁ :=
      hG_C1.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
    have hφ_M : ContDiffOn ℝ 1 (fun p : T × ℝ ↦ φ (G p.1) p.2) S₁ :=
      hφ_C1.comp (hG_fst.prodMk contDiff_snd.contDiffOn)
        (fun _ hp ↦ hW_sub ⟨hGV_mem _ hp.1, hp.2⟩)
    exact contDiff_fst.contDiffOn.prodMk hφ_M
  -- Step 2: Differentiate Ψ_norm at (0, u) and compute its determinant in the eigenbasis frame.
  have hv_T : ∀ i : Fin (n - 1), v i ∈ T := fun i ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [real_inner_comm]; exact hv_perp i)
  have hN₀_norm : ‖N₀‖ = 1 :=
    IsBoundedCmDomain.norm_boundaryOuterNormal_eq_one hm1 hΩ hy₀
  have hN₀_ne : N₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hN₀_norm; norm_num at hN₀_norm
  have hgrad_y₀ : gradient t y₀ = N₀ := by
    rw [← (hr.2.2.2.2 y₀ hy₀B).1, hr.2.1.2.2.1 y₀ hy₀]
  have hfd_Ψ_u : ∀ u : ℝ,
      fderiv ℝ Ψ_norm ((0 : T), u) =
        (T.subtypeL.comp (ContinuousLinearMap.fst ℝ T ℝ)) +
          u • ((fderiv ℝ (gradient t) y₀).comp
            (T.subtypeL.comp (ContinuousLinearMap.fst ℝ T ℝ))) +
          (ContinuousLinearMap.snd ℝ T ℝ).smulRight N₀ := by
    intro u
    have hG_diff0 : DifferentiableAt ℝ G 0 :=
      (hG_C1.differentiableOn one_ne_zero).differentiableAt (hV_open.mem_nhds h0V)
    have hgrad_diff0 : DifferentiableAt ℝ (gradient t) y₀ :=
      ((hgrad_C2.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (hB_open.mem_nhds hy₀B)
    have hcomp_grad : HasFDerivAt (fun p : T × ℝ ↦ gradient t (G p.1))
        ((fderiv ℝ (gradient t) y₀).comp
          ((fderiv ℝ G 0).comp (ContinuousLinearMap.fst ℝ T ℝ))) ((0 : T), u) := by
      have h1 : HasFDerivAt (gradient t) (fderiv ℝ (gradient t) y₀) (G 0) := by
        rw [hG0]; exact hgrad_diff0.hasFDerivAt
      exact h1.comp ((0 : T), u)
        (hG_diff0.hasFDerivAt.comp ((0 : T), u) (hasFDerivAt_fst (𝕜 := ℝ)))
    have hcomp_G : HasFDerivAt (fun p : T × ℝ ↦ G p.1)
        ((fderiv ℝ G 0).comp (ContinuousLinearMap.fst ℝ T ℝ)) ((0 : T), u) :=
      hG_diff0.hasFDerivAt.comp ((0 : T), u) (hasFDerivAt_fst (𝕜 := ℝ))
    have hsmul : HasFDerivAt (fun p : T × ℝ ↦ p.2 • gradient t (G p.1))
        (u • ((fderiv ℝ (gradient t) y₀).comp
            ((fderiv ℝ G 0).comp (ContinuousLinearMap.fst ℝ T ℝ))) +
          (ContinuousLinearMap.snd ℝ T ℝ).smulRight (gradient t (G 0))) ((0 : T), u) :=
      (hasFDerivAt_snd (𝕜 := ℝ)).smul hcomp_grad
    have htot : HasFDerivAt Ψ_norm
        ((fderiv ℝ G 0).comp (ContinuousLinearMap.fst ℝ T ℝ) +
          (u • ((fderiv ℝ (gradient t) y₀).comp
              ((fderiv ℝ G 0).comp (ContinuousLinearMap.fst ℝ T ℝ))) +
            (ContinuousLinearMap.snd ℝ T ℝ).smulRight (gradient t (G 0)))) ((0 : T), u) :=
      hcomp_G.add hsmul
    rw [htot.fderiv]
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨w, α⟩
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
      Submodule.coe_subtypeL, Submodule.subtype_apply, hG_fd0 w, hG0, hgrad_y₀]
    abel
  let P := tangentProdEquiv hn hN₀_ne hv_orth hv_T
  let Q := tangentDirEquiv hn hN₀_norm hv_orth hv_perp
  have hΨ_det_u : ∀ u : ℝ,
      LinearMap.det ((Q.symm.toLinearMap.comp (fderiv ℝ Ψ_norm ((0 : T), u)).toLinearMap).comp
        P.toLinearMap) = ∏ i : Fin (n - 1), (1 + u * lam i) :=
    fun u ↦ det_tangentFrame_diag hn hN₀_norm hv_orth hv_perp (fun i ↦ 1 + u * lam i)
      (fderiv ℝ Ψ_norm ((0 : T), u))
      (by rw [hfd_Ψ_u u]; simp)
      (fun j₀ ↦ by
        rw [hfd_Ψ_u u]
        dsimp [t]
        simp [hv_eig j₀, add_smul, mul_smul])
  -- Step 3: Establish local conjugacy Φ_norm ∘ Ψ_norm = Ψ_norm ∘ M_loc near (0, s₀).
  intro s₀ hs₀
  have hs₀_r : s₀ ∈ Ioo (-r) r :=
    ⟨by linarith [hs₀.1, hδ₁_le, hδ_lt], by linarith [hs₀.2, hδ₁_le, hδ_lt]⟩
  have hφ_δ : φ y₀ s₀ ∈ Ioo (-δ) δ := hφ_mem y₀ hy₀ s₀ hs₀
  have hev_conj : (Φ_norm ∘ Ψ_norm) =ᶠ[𝓝 ((0 : T), s₀)] (Ψ_norm ∘ M_loc) := by
    filter_upwards [hS₁_open.mem_nhds ⟨h0V, hs₀⟩] with p hp
    have hp_r : p.2 ∈ Ioo (-r) r :=
      ⟨by linarith [hp.2.1, hδ₁_le, hδ_lt], by linarith [hp.2.2, hδ₁_le, hδ_lt]⟩
    obtain ⟨_, _, ht_p, hπ_p⟩ := hΨ_ray p.1 hp.1 p.2 hp_r
    have hφ_p_δ : φ (G p.1) p.2 ∈ Ioo (-δ) δ := hφ_mem (G p.1) (hGV_mem p.1 hp.1) p.2 hp.2
    have hφ_p_r : φ (G p.1) p.2 ∈ Ioo (-r) r :=
      ⟨by linarith [hφ_p_δ.1, hδ_lt], by linarith [hφ_p_δ.2, hδ_lt]⟩
    dsimp [Function.comp_def, Φ_norm, M_loc]
    rw [hπ_p, ht_p, (hΨ_ray p.1 hp.1 (φ (G p.1) p.2) hφ_p_r).1]
  have hΨ0 : Ψ_norm ((0 : T), s₀) = y₀ + s₀ • N₀ := by
    dsimp [Ψ_norm]; rw [hG0, hgrad_y₀]
  have hM0 : M_loc ((0 : T), s₀) = ((0 : T), φ y₀ s₀) := by simp [M_loc, hG0]
  have hΦ_diff : DifferentiableAt ℝ Φ_norm (y₀ + s₀ • N₀) := by
    have hmem_Wnorm : y₀ + s₀ • N₀ ∈ W_norm := by
      rw [← hΨ0]
      obtain ⟨_, h_inB, ht_0, hπ_0⟩ := hΨ_ray 0 h0V s₀ hs₀_r
      exact ⟨h_inB, by rw [hπ_0, ht_0, hG0]; exact hW_sub ⟨hy₀, hs₀⟩⟩
    exact (hΦ_norm_C1.differentiableOn one_ne_zero).differentiableAt
      (hW_norm_open.mem_nhds hmem_Wnorm)
  have hΨ_diff : ∀ u : ℝ, DifferentiableAt ℝ Ψ_norm ((0 : T), u) := fun u ↦
    (hΨ_C1.differentiableOn one_ne_zero).differentiableAt
      ((hV_open.prod isOpen_univ).mem_nhds ⟨h0V, mem_univ u⟩)
  have hM_diff : DifferentiableAt ℝ M_loc ((0 : T), s₀) :=
    (hM_C1.differentiableOn one_ne_zero).differentiableAt (hS₁_open.mem_nhds ⟨h0V, hs₀⟩)
  have hchain : (fderiv ℝ Φ_norm (y₀ + s₀ • N₀)).comp (fderiv ℝ Ψ_norm ((0 : T), s₀)) =
      (fderiv ℝ Ψ_norm ((0 : T), φ y₀ s₀)).comp (fderiv ℝ M_loc ((0 : T), s₀)) := by
    have hc1 : HasFDerivAt (Φ_norm ∘ Ψ_norm)
        ((fderiv ℝ Φ_norm (y₀ + s₀ • N₀)).comp (fderiv ℝ Ψ_norm ((0 : T), s₀))) ((0 : T), s₀) := by
      have h1 : HasFDerivAt Φ_norm (fderiv ℝ Φ_norm (y₀ + s₀ • N₀)) (Ψ_norm ((0 : T), s₀)) := by
        rw [hΨ0]; exact hΦ_diff.hasFDerivAt
      exact h1.comp ((0 : T), s₀) (hΨ_diff s₀).hasFDerivAt
    have hc2 : HasFDerivAt (Ψ_norm ∘ M_loc)
        ((fderiv ℝ Ψ_norm ((0 : T), φ y₀ s₀)).comp (fderiv ℝ M_loc ((0 : T), s₀)))
        ((0 : T), s₀) := by
      have h1 : HasFDerivAt Ψ_norm (fderiv ℝ Ψ_norm ((0 : T), φ y₀ s₀)) (M_loc ((0 : T), s₀)) := by
        rw [hM0]; exact (hΨ_diff (φ y₀ s₀)).hasFDerivAt
      exact h1.comp ((0 : T), s₀) hM_diff.hasFDerivAt
    exact (hc1.congr_of_eventuallyEq hev_conj.symm).unique hc2
  -- Step 4: Evaluate the block lower-triangular determinant of D(M_loc)(0, s₀).
  let ℓ : T →L[ℝ] ℝ := fderiv ℝ (fun z : T ↦ φ (G z) s₀) 0
  let c : ℝ := deriv (φ y₀) s₀
  have hM_det :
      LinearMap.det ((P.symm.toLinearMap.comp (fderiv ℝ M_loc ((0 : T), s₀)).toLinearMap).comp
        P.toLinearMap) = c := by
    have h_snd_diff : DifferentiableAt ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀) :=
      (differentiableAt_snd.comp ((0 : T), s₀) hM_diff :
        DifferentiableAt ℝ (fun p ↦ (M_loc p).2) ((0 : T), s₀))
    have h_fst_eq : fderiv ℝ (fun z : T ↦ φ (G z) s₀) 0 =
        (fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀)).comp
          (ContinuousLinearMap.inl ℝ T ℝ) := by
      have h1 := (h_snd_diff.hasFDerivAt.comp (0 : T)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : T) s₀)).fderiv
      exact h1
    have h_snd_eq : deriv (φ y₀) s₀ =
        fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀) ((0 : T), 1) := by
      have h_inr := h_snd_diff.hasFDerivAt.comp s₀
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : T) s₀)
      have hd : HasDerivAt (fun τ : ℝ ↦ φ (G 0) τ)
          (fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀) ((0 : T), 1)) s₀ :=
        h_inr.hasDerivAt
      rw [hG0] at hd
      exact hd.deriv
    have hprod : HasFDerivAt M_loc
        ((ContinuousLinearMap.fst ℝ T ℝ).prod
          (fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀))) ((0 : T), s₀) :=
      (hasFDerivAt_fst (𝕜 := ℝ)).prodMk h_snd_diff.hasFDerivAt
    have hfd_M : fderiv ℝ M_loc ((0 : T), s₀) =
        (ContinuousLinearMap.fst ℝ T ℝ).prod
          (ℓ.comp (ContinuousLinearMap.fst ℝ T ℝ) + c • ContinuousLinearMap.snd ℝ T ℝ) := by
      rw [hprod.fderiv]
      refine ContinuousLinearMap.ext fun p ↦ ?_
      rcases p with ⟨w, α⟩
      have hsplit : (w, α) = (w, (0 : ℝ)) + α • ((0 : T), (1 : ℝ)) := by ext <;> simp
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
      refine Prod.ext rfl ?_
      calc fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀) (w, α)
          = fderiv ℝ (fun p : T × ℝ ↦ φ (G p.1) p.2) ((0 : T), s₀)
              ((w, (0 : ℝ)) + α • ((0 : T), (1 : ℝ))) := by rw [← hsplit]
        _ = ℓ w + c * α := by
            rw [map_add, map_smul, smul_eq_mul]
            dsimp [ℓ, c]
            rw [h_fst_eq, h_snd_eq, mul_comm]
            rfl
    rw [hfd_M]
    exact det_tangentFrame_lowerTriangular hn hN₀_ne hv_orth hv_T ℓ c
  -- Step 5: Apply determinant multiplicativity to the conjugated chain rule and solve for ∂_s φ.
  have hchain_lm :
      (Q.symm.toLinearMap.comp ((fderiv ℝ Φ_norm (y₀ + s₀ • N₀)).toLinearMap.comp
        Q.symm.symm.toLinearMap)).comp
        ((Q.symm.toLinearMap.comp (fderiv ℝ Ψ_norm ((0 : T), s₀)).toLinearMap).comp P.toLinearMap) =
      ((Q.symm.toLinearMap.comp (fderiv ℝ Ψ_norm ((0 : T), φ y₀ s₀)).toLinearMap).comp
        P.toLinearMap).comp
        ((P.symm.toLinearMap.comp (fderiv ℝ M_loc ((0 : T), s₀)).toLinearMap).comp
          P.toLinearMap) := by
    refine LinearMap.ext fun x ↦ ?_
    have hx := DFunLike.congr_fun hchain (P x)
    simpa [LinearMap.comp_apply, ContinuousLinearMap.comp_apply] using congrArg Q.symm hx
  have hdet_chain := congrArg LinearMap.det hchain_lm
  rw [LinearMap.det_comp, LinearMap.det_comp,
    LinearMap.det_conj (fderiv ℝ Φ_norm (y₀ + s₀ • N₀)).toLinearMap Q.symm,
    hΨ_det_u s₀, hΨ_det_u (φ y₀ s₀), hM_det] at hdet_chain
  have hΦ_det : LinearMap.det (fderiv ℝ Φ_norm (y₀ + s₀ • N₀)).toLinearMap = -1 := hdet s₀ hs₀
  rw [hΦ_det] at hdet_chain
  have hprod_φ_pos : 0 < ∏ i : Fin (n - 1), (1 + φ y₀ s₀ * lam i) :=
    Finset.prod_pos fun i _ ↦ hcurv_pos i (φ y₀ s₀) (abs_lt.mpr hφ_δ).le
  change c = -(∏ i : Fin (n - 1), (1 + s₀ * lam i)) /
    (∏ i : Fin (n - 1), (1 + φ y₀ s₀ * lam i))
  rw [eq_div_iff hprod_φ_pos.ne']
  linarith

/-- **Equivalent integral conservation law for normal-ray volume-preserving reflections.**
Under the hypotheses of `normalRay_collarReflection_ode` together with $\varphi(y_0, 0) = 0$,
$$\int_0^{\varphi(y_0, s)} \prod_{i=1}^{n-1} (1 + \tau\lambda_i)\,d\tau
  = -\int_0^s \prod_{i=1}^{n-1} (1 + \tau\lambda_i)\,d\tau
  \qquad (s \in (-\delta_1, \delta_1)).$$ -/
theorem normalRay_collarReflection_integral {n : ℕ} (hn : 1 ≤ n)
    {m : ℕ∞} (hm : 3 ≤ m) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedCmDomain Ω (m : WithTop ℕ∞))
    {r : ℝ} (hr_pos : 0 < r) (hr : IsNormalNeighborhoodRadius Ω (m : WithTop ℕ∞) r)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ frontier Ω)
    {lam : Fin (n - 1) → ℝ} {v : Fin (n - 1) → EuclideanSpace ℝ (Fin n)}
    (hv_orth : Orthonormal ℝ v)
    (hv_perp : ∀ i, ⟪v i, boundaryOuterNormal Ω y₀⟫ = 0)
    (hv_eig : ∀ i, fderiv ℝ (gradient (Metric.orientedDist Ω)) y₀ (v i) = lam i • v i)
    {δ₁ δ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ δ) (hδ_lt : δ < r)
    (hcurv_pos : ∀ (i : Fin (n - 1)) (u : ℝ), |u| ≤ δ → 0 < 1 + u * lam i)
    {W_φ : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hW_open : IsOpen W_φ)
    (hW_sub : frontier Ω ×ˢ Ioo (-δ₁) δ₁ ⊆ W_φ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ_C1 : ContDiffOn ℝ 1 (Function.uncurry φ) W_φ)
    (hφ_zero : φ y₀ 0 = 0)
    (hφ_mem : ∀ y ∈ frontier Ω, ∀ s ∈ Ioo (-δ₁) δ₁, φ y s ∈ Ioo (-δ) δ)
    (hdet : ∀ s ∈ Ioo (-δ₁) δ₁,
      (fderiv ℝ (fun x ↦ Metric.nearestPointProj (frontier Ω) x +
          φ (Metric.nearestPointProj (frontier Ω) x) (Metric.orientedDist Ω x) •
            boundaryOuterNormal Ω (Metric.nearestPointProj (frontier Ω) x))
        (y₀ + s • boundaryOuterNormal Ω y₀)).det = -1) :
    ∀ s ∈ Ioo (-δ₁) δ₁,
      ∫ τ in (0 : ℝ)..φ y₀ s, ∏ i, (1 + τ * lam i) =
        - ∫ τ in (0 : ℝ)..s, ∏ i, (1 + τ * lam i) := by
  have hode := normalRay_collarReflection_ode hn hm hΩ hr_pos hr hy₀ hv_orth hv_perp hv_eig
    hδ₁_pos hδ₁_le hδ_lt hcurv_pos hW_open hW_sub hφ_C1 hφ_mem hdet
  let P : ℝ → ℝ := fun u ↦ ∏ i : Fin (n - 1), (1 + u * lam i)
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  let A : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, P τ
  have hA_deriv : ∀ u : ℝ, HasDerivAt A (P u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right
      (hP_cont.intervalIntegrable _ _) (hP_cont.stronglyMeasurableAtFilter _ _)
      hP_cont.continuousAt
  let F_sum : ℝ → ℝ := fun s ↦ A (φ y₀ s) + A s
  have hφy₀_C1 : ContDiffOn ℝ 1 (φ y₀) (Ioo (-δ₁) δ₁) :=
    hφ_C1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun s hs ↦ hW_sub ⟨hy₀, hs⟩)
  have hF_deriv0 : ∀ s ∈ Ioo (-δ₁) δ₁, HasDerivAt F_sum 0 s := by
    intro s hs
    have hφ_diff : DifferentiableAt ℝ (φ y₀) s :=
      (hφy₀_C1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hcomp := (HasDerivAt.comp s (hA_deriv (φ y₀ s)) hφ_diff.hasDerivAt).add (hA_deriv s)
    have hφ_δ : φ y₀ s ∈ Ioo (-δ) δ := hφ_mem y₀ hy₀ s hs
    have hP_pos : 0 < P (φ y₀ s) :=
      Finset.prod_pos fun i _ ↦ hcurv_pos i (φ y₀ s) (abs_lt.mpr hφ_δ).le
    have hval : P (φ y₀ s) * deriv (φ y₀) s + P s = 0 := by
      rw [hode s hs]
      have hne : (∏ i : Fin (n - 1), (1 + φ y₀ s * lam i)) ≠ 0 := hP_pos.ne'
      dsimp [P]
      rw [mul_div_cancel₀ _ hne]
      ring
    rwa [hval] at hcomp
  have hF_const : ∀ s ∈ Ioo (-δ₁) δ₁, F_sum s = F_sum 0 := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-δ₁) δ₁).isPreconnected
      (fun x hx ↦ (hF_deriv0 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hF_deriv0 x hx).deriv)
      hs ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩
  intro s hs
  have h0 : F_sum 0 = 0 := by
    dsimp [F_sum, A]; rw [hφ_zero]; simp
  have hs0 := hF_const s hs
  rw [h0] at hs0
  dsimp [F_sum, A, P] at hs0 ⊢
  exact eq_neg_of_add_eq_zero_left hs0

end EuclideanGeometry
