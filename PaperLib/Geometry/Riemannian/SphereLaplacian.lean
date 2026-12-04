/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion

/-!
# Extrinsic-to-Intrinsic Spherical Laplace–Beltrami Formula and Spherical Harmonic Eigenvalues

On the unit round sphere `Sⁿ = Metric.sphere (0 : E) 1` of a real inner product space `E` with
`Module.finrank ℝ E = n + 1`, we relate the intrinsic Riemannian Hessian and Laplace–Beltrami
operator (`TauCeti.Manifold.hessian`, `TauCeti.Manifold.laplaceBeltrami`) of the restriction
`F ∘ (↑)` of an ambient `C²` function `F : E → ℝ` to the ambient Fréchet derivatives and flat
Euclidean Laplacian `Laplacian.laplacian F`.

We derive:
1. the exact **spherical restriction Hessian formula**
   `Hess_{Sⁿ}(F ∘ ι)_p(v₁, v₂) = D²F(p)(dι_p v₁, dι_p v₂) - ⟪v₁, v₂⟫ DF(p)(p)`,
2. the **extrinsic-to-intrinsic spherical Laplace–Beltrami formula**
   `Δ_{Sⁿ}(F ∘ ι)(p) = Δ_E F(p) - D²F(p)(p, p) - n · DF(p)(p)`,
3. the **polar decomposition of the Euclidean Laplacian** at `r • p` (`r > 0`),
4. **Euler radial-derivative identities** and the **homogeneous spherical Laplacian formula**
   `Δ_{Sⁿ}(F ∘ ι)(p) = Δ_E F(p) - ℓ (ℓ + n - 1) F(p)` for positively homogeneous functions of
   degree `ℓ : ℕ`,
5. smoothness and the **spherical harmonic eigenvalue theorem**
   `Δ_{Sⁿ} Y = -ℓ (ℓ + n - 1) Y` for every
   `Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ`,
   together with concrete witnesses on `S¹ ⊂ ℝ²` and `S² ⊂ ℝ³`.

## Main declarations

* `TauCeti.hessian_comp_coe_sphere`: intrinsic Hessian of `F ∘ (↑)` on the unit round sphere.
* `TauCeti.laplaceBeltrami_comp_coe_sphere`: extrinsic-to-intrinsic spherical Laplace–Beltrami
  formula.
* `TauCeti.laplacian_polar_decomp`: polar decomposition of the Euclidean Laplacian at `r • p`.
* `TauCeti.fderiv_apply_self_of_homogeneous`,
  `TauCeti.fderiv_fderiv_apply_self_of_homogeneous`: first- and second-order Euler radial
  derivative identities for positively homogeneous functions.
* `TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous`,
  `TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous_of_laplacian_eq_zero`: spherical
  Laplace–Beltrami formula for positively homogeneous and ambient-harmonic functions.
* `MvPolynomial.contMDiff_sphereEval`, `MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule`:
  smoothness of restricted polynomials and spherical harmonics on `Sⁿ`.
* `MvPolynomial.laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule`,
  `MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule`: spherical harmonic eigenvalue
  theorem `Δ_{Sⁿ} Y = -ℓ (ℓ + n - 1) Y`.
* `MvPolynomial.laplaceBeltrami_sphereEval_sub_sq_fin_two`,
  `MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three`: concrete eigenvalue witnesses on
  `S¹ ⊂ ℝ²` (`ℓ = 2`, eigenvalue `-4`) and `S² ⊂ ℝ³` (`ℓ = 1`, eigenvalue `-2`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric Module Topology
open scoped ContDiff InnerProductSpace Laplacian Manifold

/-! ### Section 1: Extrinsic-to-intrinsic Hessian and Laplace–Beltrami formulas on `Sⁿ` -/

namespace TauCeti

section SphereLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "ι" => ((↑) : sphere (0 : E) 1 → E)
local notation "∇" => leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)

private theorem contMDiff_height (a : E) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ω fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E) :=
  (innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere

variable (n) in
private def heightField (a : E) (p : sphere (0 : E) 1) : TangentSpace (𝓡 n) p :=
  Manifold.mgradient (𝓡 n) (fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E)) p

private theorem contMDiff_heightField (a : E) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun p ↦ (⟨p, heightField n a p⟩ : TangentBundle (𝓡 n) (sphere (0 : E) 1))) :=
  Manifold.contMDiff_mgradient ((contMDiff_height (n := n) a).of_le le_top)

private theorem mdifferentiableAt_heightField (a : E) (p : sphere (0 : E) 1) :
    MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun p ↦ (⟨p, heightField n a p⟩ : TangentBundle (𝓡 n) (sphere (0 : E) 1))) p :=
  (contMDiff_heightField a p).mdifferentiableAt (by simp)

private theorem inner_mvfderiv_coe_heightField (a : E) (p : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) p) :
    inner ℝ a (mvfderiv (𝓡 n) ι p v) = inner ℝ (heightField n a p) v := by
  rw [heightField, Manifold.inner_mgradient, mvfderiv_inner_coe_sphere]

private theorem heightField_mvfderiv_coe (p : sphere (0 : E) 1) (w : TangentSpace (𝓡 n) p) :
    heightField n (mvfderiv (𝓡 n) ι p w) p = w := by
  apply injective_mvfderiv_subtypeVal_sphere p
  rw [heightField, mvfderiv_coe_mgradient_inner_coe_sphere, real_inner_comm,
    inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]

private theorem mvfderiv_mvfderiv_coe_heightField (b : E) (p : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) ι y (heightField n b y)) p v =
      -(inner ℝ (heightField n b p) v • (p : E) + inner ℝ b (p : E) • mvfderiv (𝓡 n) ι p v) := by
  have heq : (fun y ↦ mvfderiv (𝓡 n) ι y (heightField n b y)) =
      fun y : sphere (0 : E) 1 ↦ b - inner ℝ b (y : E) • (y : E) :=
    funext fun y ↦ mvfderiv_coe_mgradient_inner_coe_sphere b y
  have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ι p :=
    (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
  have hh : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun q : sphere (0 : E) 1 ↦ inner ℝ b (q : E)) p :=
    (contMDiff_height (n := n) b p).mdifferentiableAt (by simp)
  have hhι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
      (fun q : sphere (0 : E) 1 ↦ inner ℝ b (q : E) • (q : E)) p :=
    hh.smul hι
  rw [heq, mvfderiv_fun_sub mdifferentiableAt_const hhι, mvfderiv_const,
    mvfderiv_fun_smul hh hι]
  simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    mvfderiv_inner_coe_sphere, inner_mvfderiv_coe_heightField]
  rw [add_comm]

private theorem leviCivitaConnection_heightField (a b : E) (p : sphere (0 : E) 1) :
    ∇ (heightField n b) p (heightField n a p) = -inner ℝ b (p : E) • heightField n a p := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).inner_apply_eq_inner_mvfderiv
      (contMDiff_coe_sphere (m := 2) p) inner_tangentSpace_sphere
      (mdifferentiableAt_heightField a p) (mdifferentiableAt_heightField b p),
    mvfderiv_mvfderiv_coe_heightField]
  simp only [inner_neg_left, inner_add_left, real_inner_smul_left,
    inner_coe_mvfderiv_subtypeVal_sphere, ← inner_tangentSpace_sphere]
  ring

/-- **Extrinsic-to-intrinsic spherical Hessian formula.** For an ambient function `F : E → ℝ` that
is `C²` at a point `p` of the unit round sphere `Sⁿ ⊂ E`, the intrinsic Riemannian Hessian of its
restriction `F ∘ (↑)` at `p` satisfies
`Hess_{Sⁿ}(F ∘ ι)_p(v₁, v₂) = D²F(p)(dι_p v₁, dι_p v₂) - ⟪v₁, v₂⟫ · DF(p)(p)`. -/
theorem hessian_comp_coe_sphere {F : E → ℝ} {p : sphere (0 : E) 1}
    (hF : ContDiffAt ℝ 2 F (p : E)) (v₁ v₂ : TangentSpace (𝓡 n) p) :
    Manifold.hessian (𝓡 n) (F ∘ ι) p v₁ v₂ =
      fderiv ℝ (fderiv ℝ F) (p : E) (mvfderiv (𝓡 n) ι p v₁) (mvfderiv (𝓡 n) ι p v₂) -
        inner ℝ v₁ v₂ * fderiv ℝ F (p : E) (p : E) := by
  set a : E := mvfderiv (𝓡 n) ι p v₁
  set b : E := mvfderiv (𝓡 n) ι p v₂
  have ha : heightField n a p = v₁ := heightField_mvfderiv_coe p v₁
  have hb : heightField n b p = v₂ := heightField_mvfderiv_coe p v₂
  have hbp : inner ℝ b (p : E) = 0 := by
    rw [real_inner_comm]
    exact inner_coe_mvfderiv_subtypeVal_sphere p v₂
  have hι : ContMDiff (𝓡 n) 𝓘(ℝ, E) 2 ι := contMDiff_coe_sphere
  have hι_md : ∀ y, MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ι y := fun y ↦
    (contMDiff_coe_sphere (m := 1) y).mdifferentiableAt one_ne_zero
  have hf : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 (F ∘ ι) p := hF.contMDiffAt.comp p (hι p)
  have hhess := Manifold.hessian_apply_eq_mvfderiv_sub p hf (heightField n a) (heightField n b)
    (mdifferentiableAt_heightField b p)
  rw [leviCivitaConnection_heightField, hbp, neg_zero, zero_smul, map_zero, sub_zero, ha, hb]
    at hhess
  have hF_ev : ∀ᶠ y in 𝓝 (p : E), DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hev : (fun y ↦ mvfderiv (𝓡 n) (F ∘ ι) y (heightField n b y)) =ᶠ[𝓝 p]
      fun y : sphere (0 : E) 1 ↦
        fderiv ℝ F (y : E) b - inner ℝ b (y : E) * fderiv ℝ F (y : E) (y : E) := by
    filter_upwards [(hι_md p).continuousAt.tendsto.eventually hF_ev] with y hy
    rw [mvfderiv_comp_apply_of_differentiableAt hy (hι_md y) (heightField n b y), heightField,
      mvfderiv_coe_mgradient_inner_coe_sphere, map_sub, map_smul, smul_eq_mul]
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) (p : E) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDF_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E →L[ℝ] ℝ)
      (fun y : sphere (0 : E) 1 ↦ fderiv ℝ F (y : E)) p :=
    hDF_diff.mdifferentiableAt.comp p (hι_md p)
  have hh_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun y : sphere (0 : E) 1 ↦ inner ℝ b (y : E)) p :=
    (contMDiff_height (n := n) b p).mdifferentiableAt (by simp)
  have hDFy_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
      (fun y : sphere (0 : E) 1 ↦ fderiv ℝ F (y : E) (y : E)) p :=
    hDF_md.clm_apply (hι_md p)
  have hDFb_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
      (fun y : sphere (0 : E) 1 ↦ fderiv ℝ F (y : E) b) p :=
    hDF_md.clm_apply mdifferentiableAt_const
  have hmul_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
      (fun y : sphere (0 : E) 1 ↦ inner ℝ b (y : E) * fderiv ℝ F (y : E) (y : E)) p :=
    hh_md.mul hDFy_md
  have hDF_comp : mvfderiv (𝓡 n) (fun y : sphere (0 : E) 1 ↦ fderiv ℝ F (y : E)) p v₁ =
      fderiv ℝ (fderiv ℝ F) (p : E) a :=
    mvfderiv_comp_apply_of_differentiableAt hDF_diff (hι_md p) v₁
  rw [hhess, hev.mvfderiv_eq, mvfderiv_fun_sub hDFb_md hmul_md, sub_apply,
    mvfderiv_clm_apply_const hDF_md b v₁, hDF_comp, mvfderiv_fun_mul hh_md hDFy_md]
  simp only [add_apply, smul_apply, smul_eq_mul, hbp, zero_mul, mvfderiv_inner_coe_sphere,
    inner_mvfderiv_coe_heightField, hb, real_inner_comm v₂ v₁]
  ring

private theorem orthonormal_sphere_option (p : sphere (0 : E) 1)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p)) :
    Orthonormal ℝ (fun o : Option (Fin n) ↦ match o with
      | some i => mvfderiv (𝓡 n) ι p (b i)
      | none => (p : E)) := by
  refine ⟨fun o ↦ ?_, fun o₁ o₂ hne ↦ ?_⟩
  · cases o with
    | none => exact norm_eq_of_mem_sphere p
    | some i => rw [← norm_tangentSpace_sphere, b.orthonormal.1 i]
  · cases o₁ <;> cases o₂
    · exact (hne rfl).elim
    · exact inner_coe_mvfderiv_subtypeVal_sphere p (b _)
    · rw [real_inner_comm]
      exact inner_coe_mvfderiv_subtypeVal_sphere p (b _)
    · rw [← inner_tangentSpace_sphere]
      exact b.orthonormal.2 fun hij ↦ hne (congrArg some hij)

/-- **Extrinsic-to-intrinsic spherical Laplace–Beltrami formula.** For an ambient function
`F : E → ℝ` that is `C²` at a point `p` of the unit round sphere `Sⁿ ⊂ E` (with
`dim E = n + 1`), the spherical Laplace–Beltrami operator of `F ∘ (↑)` at `p` equals the ambient
Euclidean Laplacian minus the second radial derivative and `n` times the first radial derivative:
`Δ_{Sⁿ}(F ∘ ι)(p) = Δ_E F(p) - D²F(p)(p, p) - n · DF(p)(p)`. -/
theorem laplaceBeltrami_comp_coe_sphere [FiniteDimensional ℝ E] {F : E → ℝ} {p : sphere (0 : E) 1}
    (hF : ContDiffAt ℝ 2 F (p : E)) :
    Manifold.laplaceBeltrami (𝓡 n) (F ∘ ι) p =
      Δ F (p : E) - fderiv ℝ (fderiv ℝ F) (p : E) (p : E) (p : E) -
        (n : ℝ) * fderiv ℝ F (p : E) (p : E) := by
  have hdim_T : finrank ℝ (TangentSpace (𝓡 n) p) = n := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).reindex (finCongr hdim_T)
  have hon := orthonormal_sphere_option p b
  have hcard : Fintype.card (Option (Fin n)) = finrank ℝ E := by
    rw [Fintype.card_option, Fintype.card_fin, Fact.out (p := finrank ℝ E = n + 1)]
  let B : OrthonormalBasis (Option (Fin n)) ℝ E :=
    (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hB_none : B none = (p : E) := by
    simp only [B, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hB_some (i : Fin n) : B (some i) = mvfderiv (𝓡 n) ι p (b i) := by
    simp only [B, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hΔ : Δ F (p : E) = fderiv ℝ (fderiv ℝ F) (p : E) (p : E) (p : E) +
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ F) (p : E)
        (mvfderiv (𝓡 n) ι p (b i)) (mvfderiv (𝓡 n) ι p (b i)) := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F B) (p : E),
      Fintype.sum_option, iteratedFDeriv_two_apply, hB_none]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, hB_some i]
    simp
  rw [Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) (F ∘ ι) p b]
  have hsum : ∑ i : Fin n, Manifold.hessian (𝓡 n) (F ∘ ι) p (b i) (b i) =
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ F) (p : E)
        (mvfderiv (𝓡 n) ι p (b i)) (mvfderiv (𝓡 n) ι p (b i))) -
      (n : ℝ) * fderiv ℝ F (p : E) (p : E) := by
    calc ∑ i : Fin n, Manifold.hessian (𝓡 n) (F ∘ ι) p (b i) (b i)
        = ∑ i : Fin n, (fderiv ℝ (fderiv ℝ F) (p : E)
            (mvfderiv (𝓡 n) ι p (b i)) (mvfderiv (𝓡 n) ι p (b i)) -
            fderiv ℝ F (p : E) (p : E)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hessian_comp_coe_sphere hF, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
            one_pow, one_mul]
      _ = (∑ i : Fin n, fderiv ℝ (fderiv ℝ F) (p : E)
            (mvfderiv (𝓡 n) ι p (b i)) (mvfderiv (𝓡 n) ι p (b i))) -
          (n : ℝ) * fderiv ℝ F (p : E) (p : E) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  rw [hsum, hΔ]
  ring

end SphereLaplacian

/-! ### Section 2: Radial slice derivatives and Euler identities on real normed spaces -/

section EulerHomogeneous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_comp_smul_right {F : E → ℝ} {x : E} {t : ℝ}
    (hF : DifferentiableAt ℝ F (t • x)) :
    HasDerivAt (fun s : ℝ ↦ F (s • x)) (fderiv ℝ F (t • x) x) t := by
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  exact hF.hasFDerivAt.comp_hasDerivAt t hsmul

private lemma deriv_deriv_comp_smul_right {F : E → ℝ} {x : E} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (t • x)) :
    deriv (deriv (fun s : ℝ ↦ F (s • x))) t = fderiv ℝ (fderiv ℝ F) (t • x) x x := by
  have hsmul_cont : ContinuousAt (fun s : ℝ ↦ s • x) t :=
    (continuous_id.smul continuous_const).continuousAt
  have hF_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ F (s • x) :=
    hsmul_cont.eventually ((hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))
  have hd_ev : deriv (fun s : ℝ ↦ F (s • x)) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ F (s • x) x := by
    filter_upwards [hF_ev] with s hs
    exact (hasDerivAt_comp_smul_right hs).deriv
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (t • x) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (s • x) x)
      (fderiv ℝ (fderiv ℝ F) (t • x) x x) t := by
    have h1 := hDF.hasFDerivAt.comp_hasDerivAt t hsmul
    exact (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp_hasDerivAt t h1
  rw [hd_ev.deriv_eq, hcomp.deriv]

/-- **First-order Euler radial derivative identity.** If `F : E → ℝ` is differentiable at `x` and
positively homogeneous of degree `ℓ : ℕ` along the ray through `x`, then `DF(x)(x) = ℓ · F(x)`. -/
theorem fderiv_apply_self_of_homogeneous {F : E → ℝ} {x : E} {ℓ : ℕ}
    (hF : DifferentiableAt ℝ F x) (hhom : ∀ t : ℝ, 0 < t → F (t • x) = t ^ ℓ * F x) :
    fderiv ℝ F x x = (ℓ : ℝ) * F x := by
  have hev : (fun t : ℝ ↦ F (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t ^ ℓ * F x := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
    exact hhom t ht
  have h1 : HasDerivAt (fun t : ℝ ↦ F (t • x)) (fderiv ℝ F x x) 1 := by
    simpa [one_smul] using hasDerivAt_comp_smul_right (t := 1) (by simpa [one_smul] using hF)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ ℓ * F x) ((ℓ : ℝ) * F x) 1 := by
    simpa using (hasDerivAt_pow ℓ (1 : ℝ)).mul_const (F x)
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- **Second-order Euler radial derivative identity.** If `F : E → ℝ` is `C²` at `x` and positively
homogeneous of degree `ℓ : ℕ` along the ray through `x`, then
`D²F(x)(x, x) = ℓ (ℓ - 1) · F(x)`. -/
theorem fderiv_fderiv_apply_self_of_homogeneous {F : E → ℝ} {x : E} {ℓ : ℕ}
    (hF : ContDiffAt ℝ 2 F x) (hhom : ∀ t : ℝ, 0 < t → F (t • x) = t ^ ℓ * F x) :
    fderiv ℝ (fderiv ℝ F) x x x = (ℓ : ℝ) * ((ℓ : ℝ) - 1) * F x := by
  have hev : (fun t : ℝ ↦ F (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t ^ ℓ * F x := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
    exact hhom t ht
  have hd_ev : deriv (fun t : ℝ ↦ F (t • x)) =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ (ℓ : ℝ) * t ^ (ℓ - 1) * F x := by
    filter_upwards [hev.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq, ((hasDerivAt_pow ℓ t).mul_const (F x)).deriv]
  have h2 : deriv (deriv (fun t : ℝ ↦ F (t • x))) 1 = (ℓ : ℝ) * ((ℓ : ℝ) - 1) * F x := by
    rw [hd_ev.deriv_eq]
    cases ℓ with
    | zero => simp
    | succ k =>
      have hd : HasDerivAt (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k * F x)
          (((k + 1 : ℕ) : ℝ) * ((k : ℝ) * (1 : ℝ) ^ (k - 1)) * F x) 1 := by
        simpa [mul_assoc] using (((hasDerivAt_pow k (1 : ℝ)).const_mul ((k + 1 : ℕ) : ℝ)).mul_const
          (F x))
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub, hd.deriv]
      push_cast
      ring
  have h1 := deriv_deriv_comp_smul_right (F := F) (x := x) (t := 1) (by simpa [one_smul] using hF)
  simpa [one_smul] using h1.symm.trans h2

end EulerHomogeneous

/-! ### Section 3: Polar decomposition and homogeneous spherical Laplacian -/

section PolarAndHomogeneous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

local notation "ι" => ((↑) : sphere (0 : E) 1 → E)

/-- **Polar decomposition of the Euclidean Laplacian.** Let `F : E → ℝ` be `C²` at `r • p`,
where `r > 0` and `p` lies on the unit round sphere `Sⁿ ⊂ E` (`dim E = n + 1`). Writing
`u(t) = F (t • p)` for the radial slice and `g(q) = F (r • q)` for the spherical slice at radius
`r`, we have
`Δ_E F (r • p) = u''(r) + (n / r) · u'(r) + (1 / r²) · Δ_{Sⁿ} g(p)`. -/
theorem laplacian_polar_decomp {F : E → ℝ} {p : sphere (0 : E) 1} {r : ℝ}
    (hr : 0 < r) (hF : ContDiffAt ℝ 2 F (r • (p : E))) :
    Δ F (r • (p : E)) =
      deriv (deriv (fun t : ℝ ↦ F (t • (p : E)))) r +
        ((n : ℝ) / r) * deriv (fun t : ℝ ↦ F (t • (p : E))) r +
        (1 / r ^ 2) *
          Manifold.laplaceBeltrami (𝓡 n) (fun q : sphere (0 : E) 1 ↦ F (r • (q : E))) p := by
  let Fr : E → ℝ := fun x ↦ F (r • x)
  have hFr : ContDiffAt ℝ 2 Fr (p : E) :=
    hF.comp (p : E) (contDiff_const.smul contDiff_id).contDiffAt
  have hcomp_sph : Fr ∘ ι = fun q : sphere (0 : E) 1 ↦ F (r • (q : E)) := rfl
  have hsph := laplaceBeltrami_comp_coe_sphere (n := n) (F := Fr) (p := p) hFr
  rw [hcomp_sph] at hsph
  have hΔFr : Δ Fr (p : E) = r ^ 2 * Δ F (r • (p : E)) := by
    simpa [Fr, smul_eq_mul] using congrFun (laplacian_comp_smul_right r F) (p : E)
  have hF_diff : DifferentiableAt ℝ F (r • (p : E)) := hF.differentiableAt (by norm_num)
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) (r • (p : E)) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hscale_clm : HasFDerivAt (fun x : E ↦ r • x) (r • ContinuousLinearMap.id ℝ E) (p : E) :=
    (hasFDerivAt_id (p : E)).const_smul r
  have hfderiv_Fr : fderiv ℝ Fr (p : E) (p : E) = r * fderiv ℝ F (r • (p : E)) (p : E) := by
    have hd : HasFDerivAt Fr ((fderiv ℝ F (r • (p : E))).comp (r • ContinuousLinearMap.id ℝ E))
        (p : E) := hF_diff.hasFDerivAt.comp (p : E) hscale_clm
    rw [hd.fderiv]
    simp
  have hfderiv_Fr_ev : fderiv ℝ Fr =ᶠ[𝓝 (p : E)] fun x ↦ r • fderiv ℝ F (r • x) := by
    have hsmul_cont : ContinuousAt (fun x : E ↦ r • x) (p : E) :=
      (continuous_const.smul continuous_id).continuousAt
    filter_upwards [hsmul_cont.eventually
        ((hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))] with x hx
    have hs : HasFDerivAt (fun z : E ↦ r • z) (r • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul r
    have hd : HasFDerivAt Fr ((fderiv ℝ F (r • x)).comp (r • ContinuousLinearMap.id ℝ E)) x :=
      hx.hasFDerivAt.comp x hs
    rw [hd.fderiv]
    ext v
    simp
  have hfderiv2_Fr : fderiv ℝ (fderiv ℝ Fr) (p : E) (p : E) (p : E) =
      r ^ 2 * fderiv ℝ (fderiv ℝ F) (r • (p : E)) (p : E) (p : E) := by
    rw [hfderiv_Fr_ev.fderiv_eq]
    have h1 : HasFDerivAt (fun x : E ↦ fderiv ℝ F (r • x))
        ((fderiv ℝ (fderiv ℝ F) (r • (p : E))).comp (r • ContinuousLinearMap.id ℝ E)) (p : E) :=
      hDF_diff.hasFDerivAt.comp (p : E) hscale_clm
    have h2 : HasFDerivAt (fun x : E ↦ r • fderiv ℝ F (r • x))
        (r • ((fderiv ℝ (fderiv ℝ F) (r • (p : E))).comp (r • ContinuousLinearMap.id ℝ E)))
        (p : E) := h1.const_smul r
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    ring
  have hdu : deriv (fun t : ℝ ↦ F (t • (p : E))) r = fderiv ℝ F (r • (p : E)) (p : E) :=
    (hasDerivAt_comp_smul_right hF_diff).deriv
  have hddu : deriv (deriv (fun t : ℝ ↦ F (t • (p : E)))) r =
      fderiv ℝ (fderiv ℝ F) (r • (p : E)) (p : E) (p : E) :=
    deriv_deriv_comp_smul_right hF
  rw [hΔFr, hfderiv2_Fr, hfderiv_Fr] at hsph
  rw [hdu, hddu]
  have hrne : r ≠ 0 := hr.ne'
  field_simp [hrne]
  linarith

/-- **Spherical Laplace–Beltrami formula for positively homogeneous functions.** If `F : E → ℝ` is
`C²` at a point `p` of the unit round sphere `Sⁿ ⊂ E` and positively homogeneous of degree `ℓ : ℕ`
along the ray through `p`, then
`Δ_{Sⁿ}(F ∘ ι)(p) = Δ_E F(p) - ℓ (ℓ + n - 1) · F(p)`. -/
theorem laplaceBeltrami_comp_coe_sphere_of_homogeneous {F : E → ℝ}
    {p : sphere (0 : E) 1} {ℓ : ℕ} (hF : ContDiffAt ℝ 2 F (p : E))
    (hhom : ∀ t : ℝ, 0 < t → F (t • (p : E)) = t ^ ℓ * F (p : E)) :
    Manifold.laplaceBeltrami (𝓡 n) (F ∘ ι) p =
      Δ F (p : E) - (ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 1) * F (p : E) := by
  rw [laplaceBeltrami_comp_coe_sphere hF,
    fderiv_fderiv_apply_self_of_homogeneous hF hhom,
    fderiv_apply_self_of_homogeneous (hF.differentiableAt (by norm_num)) hhom]
  ring

/-- **Eigenvalue equation for homogeneous ambient-harmonic functions on `Sⁿ`.** If `F : E → ℝ` is
`C²` at `p ∈ Sⁿ`, positively homogeneous of degree `ℓ : ℕ` along the ray through `p`, and
satisfies `Δ_E F(p) = 0`, then
`Δ_{Sⁿ}(F ∘ ι)(p) = -ℓ (ℓ + n - 1) · F(p)`. -/
theorem laplaceBeltrami_comp_coe_sphere_of_homogeneous_of_laplacian_eq_zero
    {F : E → ℝ} {p : sphere (0 : E) 1} {ℓ : ℕ} (hF : ContDiffAt ℝ 2 F (p : E))
    (hhom : ∀ t : ℝ, 0 < t → F (t • (p : E)) = t ^ ℓ * F (p : E)) (hΔ : Δ F (p : E) = 0) :
    Manifold.laplaceBeltrami (𝓡 n) (F ∘ ι) p =
      -((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 1)) * F (p : E) := by
  rw [laplaceBeltrami_comp_coe_sphere_of_homogeneous hF hhom, hΔ]
  ring

end PolarAndHomogeneous

end TauCeti

/-! ### Section 4: Spherical harmonic smoothness, eigenvalue theorem, and concrete witnesses -/

namespace MvPolynomial

section SphericalHarmonicEigenvalue

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Every multivariate polynomial restricts to a smooth (`C^∞`) function on the unit round sphere
`Sⁿ ⊂ ℝⁿ⁺¹`. -/
theorem contMDiff_sphereEval {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (sphereEval P : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) := by
  have hP : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ eval x P) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toContinuousLinearMap P).contDiff
  have heq : (sphereEval P : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) =
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ eval x P) ∘ Subtype.val := by
    funext p
    exact sphereEval_apply P p
  rw [heq]
  exact hP.contMDiff.comp contMDiff_coe_sphere

/-- Every spherical harmonic `Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ` is a
smooth (`C^∞`) function on the unit round sphere `Sⁿ ⊂ ℝⁿ⁺¹`. -/
theorem contMDiff_of_mem_sphericalHarmonicSubmodule {n ℓ : ℕ}
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)}
    (hY : Y ∈ sphericalHarmonicSubmodule (Fin (n + 1)) ℓ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (Y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) := by
  obtain ⟨P, -, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  exact contMDiff_sphereEval P

/-- **Spherical harmonic eigenvalue theorem (polynomial form).** For every homogeneous harmonic
polynomial `P ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ ℓ` and every `p ∈ Sⁿ ⊂ ℝⁿ⁺¹`,
`Δ_{Sⁿ}(sphereEval P)(p) = -ℓ (ℓ + n - 1) · sphereEval P p`. -/
theorem laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule {n ℓ : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℝ} (hP : P ∈ harmonicSubmodule (Fin (n + 1)) ℝ ℓ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n)
        (sphereEval P : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) p =
      -((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 1)) * sphereEval P p := by
  obtain ⟨hPhom, hPΔ⟩ := mem_harmonicSubmodule_iff.mp hP
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ eval x P
  have hF : ContDiff ℝ 2 F :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toContinuousLinearMap P).contDiff
  have heq : (sphereEval P : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) =
      F ∘ Subtype.val := by
    funext q
    exact sphereEval_apply P q
  have hhom : ∀ t : ℝ, 0 < t →
      F (t • (p : EuclideanSpace ℝ (Fin (n + 1)))) = t ^ ℓ * F (p : _) := by
    intro t _
    change eval (t • fun i ↦ (p : EuclideanSpace ℝ (Fin (n + 1))) i) P = _
    simpa [F, smul_eq_mul] using hPhom.eval_smul t (fun i ↦ (p : EuclideanSpace ℝ (Fin (n + 1))) i)
  have hΔ : Δ F (p : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    change Δ (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ eval x P) (p : _) = 0
    rw [laplacian_eval_euclidean P, hPΔ]
    exact map_zero _
  rw [heq]
  simpa [F, sphereEval_apply] using
    TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous_of_laplacian_eq_zero
      (n := n) (F := F) (p := p) hF.contDiffAt hhom hΔ

/-- **Spherical harmonic eigenvalue theorem.** Every spherical harmonic
`Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ` on the unit round sphere
`Sⁿ ⊂ ℝⁿ⁺¹` is an eigenfunction of the spherical Laplace–Beltrami operator with eigenvalue
`-ℓ (ℓ + n - 1)`. -/
theorem laplaceBeltrami_of_mem_sphericalHarmonicSubmodule {n ℓ : ℕ}
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)}
    (hY : Y ∈ sphericalHarmonicSubmodule (Fin (n + 1)) ℓ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n)
        (Y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) p =
      -((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 1)) * Y p := by
  obtain ⟨P, hP, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  exact laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule hP p

/-! ### Section 5: Concrete eigenvalue witnesses on `S¹ ⊂ ℝ²` and `S² ⊂ ℝ³` -/

/-- **Concrete `S¹ ⊂ ℝ²` eigenvalue witness (`n = 1`, `ℓ = 2`):** the degree-`2` spherical harmonic
`sphereEval (X 0 ^ 2 - X 1 ^ 2)` has Laplace–Beltrami eigenvalue `-4` on the unit circle. -/
theorem laplaceBeltrami_sphereEval_sub_sq_fin_two
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 1)
        (sphereEval (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) :
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) p =
      -4 * sphereEval (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) p := by
  rw [laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule (n := 1) (ℓ := 2)
    sub_sq_mem_harmonicSubmodule_fin_two p]
  norm_num

/-- **Concrete `S² ⊂ ℝ³` eigenvalue witness (`n = 2`, `ℓ = 1`):** the coordinate function
`sphereEval (X 0)` has Laplace–Beltrami eigenvalue `-2` on the unit `2`-sphere. -/
theorem laplaceBeltrami_sphereEval_X_zero_fin_three
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 2)
        (sphereEval (X 0 : MvPolynomial (Fin 3) ℝ) :
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) p =
      -2 * sphereEval (X 0 : MvPolynomial (Fin 3) ℝ) p := by
  have hX : (X 0 : MvPolynomial (Fin 3) ℝ) ∈ harmonicSubmodule (Fin 3) ℝ 1 := by
    refine mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_X ℝ (0 : Fin 3), ?_⟩
    rw [laplacian_apply, Fin.sum_univ_three]
    simp [pderiv_X]
  rw [laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule (n := 2) (ℓ := 1) hX p]
  norm_num

end SphericalHarmonicEigenvalue

end MvPolynomial
