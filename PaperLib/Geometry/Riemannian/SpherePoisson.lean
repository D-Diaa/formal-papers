/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Analysis.PDE.EllipticAnalytic.MorreyNirenberg
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerAlgebra
import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldPoisson
import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Sphere.Connected

/-!
# Real-Analytic Poisson Solvability and Codifferential Primitives on Round Spheres

On the unit round sphere `Sⁿ = Metric.sphere (0 : E) 1` of a real inner product space `E` with
`Module.finrank ℝ E = n + 1`, we prove real-analytic solvability of the spherical Poisson equation
`-Δ_{Sⁿ} φ = g`, identify the outward-normal spherical volume form with the Riemannian volume form,
construct real-analytic codifferential `(n - 1)`-form primitives `d(d*(φ vol_{Sⁿ})) = g vol_{Sⁿ}`,
and specialize to `n = 1` for unique zero-mean real-analytic antiderivatives on the unit circle.

## Main declarations

* `Orientation.sphereVolumeForm_eq_riemannianVolumeForm`: `o.sphereVolumeForm.1` coincides with
  `riemannianVolumeForm o.sphereOrientation`.
* `Orientation.isSmoothForm_omega_sphereVolumeForm`: `o.sphereVolumeForm.1` is real-analytic
  (`C^ω`).
* `SphericalPoisson.contMDiff_omega_comp_coe_sphere`: an ambient `AnalyticOnNhd` function on an open
  neighbourhood of `Sⁿ` restricts to a `C^ω` function on `Sⁿ`.
* `SphericalPoisson.analyticOnNhd_radial_sphere`: the degree-zero homogeneous radial extension of a
  `C^ω` function on `Sⁿ` is real-analytic on `E \ {0}`.
* `SphericalPoisson.analyticOnNhd_of_neg_laplacian_eq`: transport of Morrey–Nirenberg interior
  real analyticity for `-Δ g = F` from `EuclideanSpace ℝ (Fin d)` to any finite-dimensional real
  inner product space `E`.
* `SphericalPoisson.existsUnique_analytic_laplaceBeltrami_sphere`: for `n ≥ 1` and any `C^ω`
  zero-mean function `g : Sⁿ → ℝ`, there exists a unique `C^ω` zero-mean solution `φ` to
  `-Δ_{Sⁿ} φ = g`.
* `SphericalPoisson.mextDeriv_codifferential_sphereVolumeForm_succ`,
  `SphericalPoisson.mextDeriv_codifferential_sphereVolumeForm`,
  `SphericalPoisson.isSmoothForm_omega_codifferential_sphereVolumeForm`:
  `d(d*(φ vol_{Sⁿ})) = (-Δ_{Sⁿ} φ) vol_{Sⁿ}` and real-analyticity of `d*(φ vol_{Sⁿ})`.
* `SphericalPoisson.existsUnique_analytic_codifferential_sphereVolumeForm`,
  `SphericalPoisson.exists_analytic_mextDeriv_eq_smul_sphereVolumeForm`: real-analytic
  codifferential top-form primitive solving `d β = g vol_{Sⁿ}` on `Sⁿ` (`n ≥ 1`).
* `SphericalPoisson.existsUnique_analytic_mextDeriv_ofFunction_sphere_one`: for `n = 1`, unique
  zero-mean `C^ω` function `h : S¹ → ℝ` with `dh = g vol_{S¹}`.
* `SphericalPoisson.laplaceBeltrami_coord_sphere_two_witness`,
  `SphericalPoisson.not_exists_laplaceBeltrami_sphere_eq_one`: concrete `S²` coordinate witness and
  zero-mean sharpness counterexample.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Laplacian Manifold Topology

/-! ### Section 1: Volume form identification and analytic radial extension on `Sⁿ` -/

namespace Orientation

section SphericalVolumeForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- The outward-normal spherical volume form `o.sphereVolumeForm` coincides with the Riemannian
volume form `riemannianVolumeForm o.sphereOrientation`. -/
theorem sphereVolumeForm_eq_riemannianVolumeForm (o : Orientation ℝ E (Fin (n + 1))) :
    o.sphereVolumeForm.1 = riemannianVolumeForm o.sphereOrientation := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  funext u
  rcases n with _ | m
  · ext v
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    rw [hv, Orientation.sphereVolumeForm_apply, riemannianVolumeForm_apply]
    let b₀ : Basis (Fin 0) ℝ (TangentSpace (𝓡 0) u) :=
      Module.finBasisOfFinrankEq ℝ (TangentSpace (𝓡 0) u)
        (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin])
    have hu_orth : Orthonormal ℝ (fun _ : Fin 1 ↦ (u : E)) := by
      refine ⟨fun _ ↦ norm_eq_of_mem_sphere u, fun i j hij ↦ ?_⟩
      exact (hij (Subsingleton.elim i j)).elim
    have hcons : (Fin.cons (u : E) fun i ↦
        mvfderiv (𝓡 0) ((↑) : sphere (0 : E) 1 → E) u (Fin.elim0 i)) =
        fun _ : Fin 1 ↦ (u : E) := by
      ext i
      fin_cases i
      rfl
    let B : OrthonormalBasis (Fin 1) ℝ E :=
      (basisOfOrthonormalOfCardEqFinrank hu_orth
        (by rw [Fintype.card_fin, Fact.out (p := Module.finrank ℝ E = 0 + 1)])).toOrthonormalBasis
        (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
    have hB : ⇑B = fun _ : Fin 1 ↦ (u : E) := by
      ext i
      simp [B]
    have habs : |o.volumeForm (fun _ : Fin 1 ↦ (u : E))| = 1 := by
      simpa [hB] using o.abs_volumeForm_apply_of_orthonormal B
    rcases (o.sphereOrientation.orientationAt u).eq_or_eq_neg b₀.orientation
        (by rw [o.sphereOrientation.finrank_tangentSpace_eq u, Fintype.card_fin]) with h | h
    · have hpos : 0 < o.volumeForm (Fin.cons (u : E) fun i ↦
          mvfderiv (𝓡 0) ((↑) : sphere (0 : E) 1 → E) u (b₀ i)) :=
        (o.orientation_eq_orientationAt_sphereOrientation_iff b₀).1 h.symm
      rw [show (fun i ↦ mvfderiv (𝓡 0) ((↑) : sphere (0 : E) 1 → E) u (b₀ i)) =
          fun i ↦ mvfderiv (𝓡 0) ((↑) : sphere (0 : E) 1 → E) u (Fin.elim0 i) from
        funext fun i ↦ i.elim0] at hpos
      rw [hcons] at hpos ⊢
      have h1 : o.volumeForm (fun _ : Fin 1 ↦ (u : E)) = 1 := by
        rwa [abs_of_pos hpos] at habs
      rw [h1, h, b₀.orientation_isEmpty]
      simp
    · have hneg : o.volumeForm (Fin.cons (u : E) fun i ↦
          mvfderiv (𝓡 0) ((↑) : sphere (0 : E) 1 → E) u (b₀ i)) < 0 := by
        rw [← o.orientation_eq_neg_orientationAt_sphereOrientation_iff b₀, h]
        exact (neg_neg (G := Orientation ℝ (TangentSpace (𝓡 0) u) (Fin 0)) _).symm
      rw [show (fun i ↦ mvfderiv (𝓡 0) ((↑) : sphere (0 : E) 1 → E) u (b₀ i)) =
          fun i ↦ mvfderiv (𝓡 0) ((↑) : sphere (0 : E) 1 → E) u (Fin.elim0 i) from
        funext fun i ↦ i.elim0] at hneg
      rw [hcons] at hneg ⊢
      have h1 : o.volumeForm (fun _ : Fin 1 ↦ (u : E)) = -1 := by
        rw [abs_of_neg hneg, neg_eq_iff_eq_neg] at habs
        exact habs
      rw [h1, h, b₀.orientation_isEmpty]
      simp
  · let _ := o.sphereOrientation.fact_finrank_tangentSpace u
    let b₀ : OrthonormalBasis (Fin (m + 1)) ℝ (TangentSpace (𝓡 (m + 1)) u) :=
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 (m + 1)) u)).reindex (finCongr Fact.out)
    let b : OrthonormalBasis (Fin (m + 1)) ℝ (TangentSpace (𝓡 (m + 1)) u) :=
      b₀.adjustToOrientation (o.sphereOrientation.orientationAt u)
    have hb : b.toBasis.orientation = o.sphereOrientation.orientationAt u :=
      b₀.orientation_adjustToOrientation _
    refine eq_riemannianVolumeForm_of_apply_orthonormal o.sphereOrientation u
      (o.sphereVolumeForm.1 u) b hb ?_
    rw [Orientation.sphereVolumeForm_apply]
    have hon : Orthonormal ℝ
        (Fin.cons (u : E) fun i ↦
          mvfderiv (𝓡 (m + 1)) ((↑) : sphere (0 : E) 1 → E) u (b i)) := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · refine Fin.cases (norm_eq_of_mem_sphere u) (fun i ↦ ?_) i
        rw [Fin.cons_succ, ← norm_tangentSpace_sphere]
        exact b.orthonormal.1 i
      · refine Fin.cases (Fin.cases (fun h ↦ (h rfl).elim) (fun j _ ↦ ?_) j)
            (fun i ↦ Fin.cases (fun _ ↦ ?_) (fun j hij' ↦ ?_) j) i hij
        · dsimp only
          rw [Fin.cons_zero, Fin.cons_succ]
          exact inner_coe_mvfderiv_subtypeVal_sphere u (b j)
        · dsimp only
          rw [Fin.cons_succ, Fin.cons_zero, real_inner_comm]
          exact inner_coe_mvfderiv_subtypeVal_sphere u (b i)
        · simp only [Fin.cons_succ, ← inner_tangentSpace_sphere]
          exact b.orthonormal.2 fun h ↦ hij' (congrArg Fin.succ h)
    have hcard : Fintype.card (Fin (m + 1 + 1)) = Module.finrank ℝ E := by
      rw [Fintype.card_fin, Fact.out (p := Module.finrank ℝ E = m + 1 + 1)]
    let B : OrthonormalBasis (Fin (m + 1 + 1)) ℝ E :=
      (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
        (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
    have hB : ⇑B = Fin.cons (u : E) fun i ↦
        mvfderiv (𝓡 (m + 1)) ((↑) : sphere (0 : E) 1 → E) u (b i) := by
      ext i
      simp [B]
    have hpos : 0 < o.volumeForm B := by
      rw [hB]
      exact (o.orientation_eq_orientationAt_sphereOrientation_iff b.toBasis).1 hb
    have habs : |o.volumeForm B| = 1 := o.abs_volumeForm_apply_of_orthonormal B
    rw [abs_of_pos hpos] at habs
    simpa [hB] using habs

/-- The outward-normal spherical volume form is real-analytic (`C^ω`). -/
theorem isSmoothForm_omega_sphereVolumeForm (o : Orientation ℝ E (Fin (n + 1))) :
    IsSmoothForm (𝓡 n) ω o.sphereVolumeForm.1 := by
  rw [sphereVolumeForm_eq_riemannianVolumeForm]
  have : IsManifold (𝓡 n) ((ω : WithTop ℕ∞) + 1) (sphere (0 : E) 1) := by
    simpa using (inferInstance : IsManifold (𝓡 n) ω (sphere (0 : E) 1))
  exact isSmoothForm_riemannianVolumeForm (n := ω) o.sphereOrientation

end SphericalVolumeForm

end Orientation

namespace SphericalPoisson

section AnalyticSphereTools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- An ambient function `G : E → ℝ` that is real-analytic on an open neighbourhood `S` of the unit
sphere restricts to a `C^ω` function on `Sⁿ`. -/
theorem contMDiff_omega_comp_coe_sphere {G : E → ℝ} {S : Set E}
    (hG : AnalyticOnNhd ℝ G S) (hS : sphere (0 : E) 1 ⊆ S) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ω (fun u : sphere (0 : E) 1 ↦ G u) := fun u ↦
  ((hG (u : E) (hS u.2)).contDiffAt.contMDiffAt).comp u (contMDiff_coe_sphere (m := ω) u)

/-- Extending a `C^ω` function `g : Sⁿ → ℝ` radially by degree zero (`x ↦ g (x / ‖x‖)`) yields a
real-analytic function on the punctured ambient space `E \ {0}`. -/
theorem analyticOnNhd_radial_sphere {g : sphere (0 : E) 1 → ℝ}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ω g) :
    AnalyticOnNhd ℝ
      (fun x : E ↦ @dite ℝ (x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun hx ↦ g ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)⟩))
      ({0}ᶜ) := by
  let U₀ : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let G : E → ℝ := fun x ↦ @dite ℝ (x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun hx ↦ g ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)⟩)
  have hcomp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ω (G ∘ ((↑) : U₀ → E)) := by
    have heq : (G ∘ ((↑) : U₀ → E)) = fun x : U₀ ↦
        g ⟨NormedSpace.normalize (x : E), mem_sphere_zero_iff_norm.2
          (NormedSpace.norm_normalize_eq_one_iff.2 x.2)⟩ := by
      funext x
      exact (dite_eq_right (show (x : E) ≠ 0 from x.2)).trans rfl
    rw [heq]
    exact hg.comp (contMDiff_normalize_sphere (E := E) (n := n) (m := ω))
  intro x hx
  have hx' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ω G x :=
    contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U₀)).1 (hcomp ⟨x, hx⟩)
  exact (contMDiffAt_iff_contDiffAt.1 hx').analyticAt

end AnalyticSphereTools

/-! ### Section 2: Ambient Morrey–Nirenberg transport and spherical Poisson analyticity -/

section AnalyticPoisson

/-- Interior real analyticity for smooth solutions of `-Δ g = F` on open subsets of a
finite-dimensional real inner product space `E`, transported from `EuclideanSpace ℝ (Fin d)` via
`stdOrthonormalBasis ℝ E`. -/
theorem analyticOnNhd_of_neg_laplacian_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {F g : E → ℝ}
    (hF : AnalyticOnNhd ℝ F U) (hg : ContDiffOn ℝ ∞ g U)
    (hEq : ∀ x ∈ U, -Δ g x = F x) :
    AnalyticOnNhd ℝ g U := by
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let U' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := L.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage L.symm.continuous
  have hF' : AnalyticOnNhd ℝ (F ∘ L.symm) U' :=
    hF.compContinuousLinearMap (u := L.symm.toContinuousLinearMap)
  have hg' : ContDiffOn ℝ ∞ (g ∘ L.symm) U' :=
    hg.comp L.symm.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hEq' : ∀ y ∈ U', -Δ (g ∘ L.symm) y + (0 : ℝ) * (g ∘ L.symm) y = (F ∘ L.symm) y := by
    intro y hy
    rw [zero_mul, add_zero, congrFun (laplacian_comp_linearIsometryEquiv_right L.symm g) y]
    exact hEq (L.symm y) hy
  have h_euc := TauCeti.PDE.analyticOnNhd_of_neg_laplacian_add_mul_eq hU' analyticOnNhd_const
    hF' hg' hEq'
  intro x hx
  have hLx : L x ∈ U' := by
    change L.symm (L x) ∈ U
    simpa using hx
  have h_comp : AnalyticAt ℝ ((g ∘ L.symm) ∘ L) x :=
    (h_euc (L x) hLx).compContinuousLinearMap (u := L.toContinuousLinearMap)
  have heq : (g ∘ L.symm) ∘ L = g := by
    funext z
    simp
  rwa [heq] at h_comp

/-- **Real-analytic Poisson solver on unit round spheres.** For `n ≥ 1` and any real-analytic
zero-mean function `g : Sⁿ → ℝ`, there exists a unique real-analytic zero-mean function
`φ : Sⁿ → ℝ` solving `-Δ_{Sⁿ} φ = g`. -/
theorem existsUnique_analytic_laplaceBeltrami_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [NeZero n]
    {g : sphere (0 : E) 1 → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ω g)
    (hg_int : ∫ x, g x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0) :
    ∃! φ : sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) ω φ ∧
      (∫ x, φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0) ∧
      ∀ x, -laplaceBeltrami (𝓡 n) φ x = g x := by
  have := connectedSpace_sphere (E := E) n
  have : IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) := IsManifold.of_le (n := ω) le_top
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) le_top
  let gSmooth : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯ := ⟨g, hg.of_le le_top⟩
  have hneg_int : ∫ x, (-gSmooth) x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0 := by
    change ∫ x, -(g x) ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0
    rw [integral_neg, hg_int, neg_zero]
  obtain ⟨w, ⟨hw_int, hw_pde⟩, hw_uniq⟩ :=
    existsUnique_smooth_laplaceBeltrami_eq (-gSmooth) hneg_int
  -- Extend `w` and `g` homogeneously of degree `0` to `E \ {0}` and apply polar decomposition.
  let W : E → ℝ := fun x ↦ @dite ℝ (x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun hx ↦ w ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)⟩)
  let G : E → ℝ := fun x ↦ @dite ℝ (x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun hx ↦ g ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)⟩)
  have hW_ray (p : sphere (0 : E) 1) {t : ℝ} (ht : 0 < t) : W (t • (p : E)) = w p := by
    have hne : t • (p : E) ≠ 0 := smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere p)
    have hpt : (⟨‖t • (p : E)‖⁻¹ • (t • (p : E)),
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hne)⟩ : sphere (0 : E) 1) = p := by
      ext
      simp [norm_smul, Real.norm_of_nonneg ht.le, norm_eq_of_mem_sphere p, smul_smul, ht.ne']
    dsimp only [W]
    rw [dite_eq_right hne]
    exact congrArg w hpt
  have hW_smooth_on : ContDiffOn ℝ ∞ W ({0}ᶜ) := by
    let U₀ : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    have hcomp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (W ∘ ((↑) : U₀ → E)) := by
      have heq : (W ∘ ((↑) : U₀ → E)) = fun x : U₀ ↦
          w ⟨NormedSpace.normalize (x : E), mem_sphere_zero_iff_norm.2
            (NormedSpace.norm_normalize_eq_one_iff.2 x.2)⟩ := by
        funext x
        exact (dite_eq_right (show (x : E) ≠ 0 from x.2)).trans rfl
      rw [heq]
      exact w.contMDiff.comp (contMDiff_normalize_sphere (E := E) (n := n) (m := ∞))
    intro x hx
    exact (contMDiffAt_iff_contDiffAt.1
      (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U₀)).1 (hcomp ⟨x, hx⟩))).contDiffWithinAt
  let F : E → ℝ := fun x ↦ (inner ℝ x x)⁻¹ * G x
  have hG_an : AnalyticOnNhd ℝ G ({0}ᶜ) := analyticOnNhd_radial_sphere hg
  have hF_an : AnalyticOnNhd ℝ F ({0}ᶜ) := by
    intro x hx
    have hinner : AnalyticAt ℝ (fun y : E ↦ inner ℝ y y) x :=
      ((contDiff_norm_sq ℝ (n := ω) (E := E)).contDiffAt.congr_of_eventuallyEq
        (.of_forall fun y ↦ real_inner_self_eq_norm_sq y)).analyticAt
    have hne : inner ℝ x x ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
    exact (hinner.inv hne).mul (hG_an x hx)
  have hEq : ∀ x ∈ ({0}ᶜ : Set E), -Δ W x = F x := by
    intro x hx
    have hx_norm : 0 < ‖x‖ := norm_pos_iff.2 hx
    let p : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)⟩
    have hxp : ‖x‖ • (p : E) = x := by
      simp [p, smul_smul, mul_inv_cancel₀ hx_norm.ne']
    have hW_at : ContDiffAt ℝ 2 W (‖x‖ • (p : E)) := by
      rw [hxp]
      exact (hW_smooth_on.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)
    have hpolar := TauCeti.laplacian_polar_decomp (E := E) (n := n) hx_norm hW_at
    have hrad_ev : (fun t : ℝ ↦ W (t • (p : E))) =ᶠ[𝓝 ‖x‖] fun _ ↦ w p := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_norm] with t ht
      exact hW_ray p ht
    have hd1 : deriv (fun t : ℝ ↦ W (t • (p : E))) ‖x‖ = 0 := by
      rw [hrad_ev.deriv_eq, deriv_const]
    have hd2 : deriv (deriv (fun t : ℝ ↦ W (t • (p : E)))) ‖x‖ = 0 := by
      have hdv : deriv (fun t : ℝ ↦ W (t • (p : E))) =ᶠ[𝓝 ‖x‖] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hrad_ev.eventuallyEq_nhds] with t ht
        rw [ht.deriv_eq, deriv_const]
      rw [hdv.deriv_eq, deriv_const]
    have hsphere_eq : (fun q : sphere (0 : E) 1 ↦ W (‖x‖ • (q : E))) = w :=
      funext fun q ↦ hW_ray q hx_norm
    rw [hxp, hd1, hd2, hsphere_eq, mul_zero, add_zero, zero_add] at hpolar
    have hΔw : laplaceBeltrami (𝓡 n) w p = -g p := hw_pde p
    have hGx : G x = g p := dite_eq_right (show x ≠ 0 from hx)
    rw [hpolar, hΔw]
    simp only [F, real_inner_self_eq_norm_sq, hGx]
    ring
  have hW_an : AnalyticOnNhd ℝ W ({0}ᶜ) :=
    analyticOnNhd_of_neg_laplacian_eq isOpen_compl_singleton hF_an hW_smooth_on hEq
  have hw_omega : ContMDiff (𝓡 n) 𝓘(ℝ) ω w := by
    have heq : (w : sphere (0 : E) 1 → ℝ) = fun u : sphere (0 : E) 1 ↦ W u := by
      funext u
      exact (hW_ray u zero_lt_one).symm.trans (by rw [one_smul])
    rw [heq]
    exact contMDiff_omega_comp_coe_sphere hW_an fun u hu ↦ by
      intro h0
      have h1 := mem_sphere_zero_iff_norm.1 hu
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
  refine ⟨w, ⟨hw_omega, hw_int, fun x ↦ ?_⟩, fun φ' ⟨hφ'_omega, hφ'_int, hφ'_pde⟩ ↦ ?_⟩
  · have h := hw_pde x
    change laplaceBeltrami (𝓡 n) w x = -g x at h
    linarith
  · let φSmooth : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯ := ⟨φ', hφ'_omega.of_le le_top⟩
    have h_eq := hw_uniq φSmooth ⟨hφ'_int, fun x ↦ by
      change laplaceBeltrami (𝓡 n) φ' x = -g x
      linarith [hφ'_pde x]⟩
    exact congrArg (fun f : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯ ↦ (f : sphere (0 : E) 1 → ℝ)) h_eq

end AnalyticPoisson

/-! ### Section 3: Codifferential top-form primitive and circle antiderivative -/

section CodifferentialPrimitive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- On an `(m + 1)`-dimensional unit round sphere `Sᵐ⁺¹`, the exterior derivative of the
codifferential of `φ vol_{Sᵐ⁺¹}` equals `(-Δ_{Sᵐ⁺¹} φ) vol_{Sᵐ⁺¹}`. -/
theorem mextDeriv_codifferential_sphereVolumeForm_succ
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1 + 1)]
    (o : Orientation ℝ E (Fin (m + 1 + 1))) {φ : sphere (0 : E) 1 → ℝ}
    (hφ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ φ) :
    let φVol : SmoothForm (𝓡 (m + 1)) (sphere (0 : E) 1) ℝ (m + 1) :=
      SmoothForm.funSMulₗ ⟨φ, hφ⟩ o.sphereVolumeForm
    let β := SmoothForm.codifferential o.sphereOrientation
      (show m + 1 + 0 = m + 1 by omega) φVol
    mextDeriv β.1 =
      fun x ↦ (-Manifold.laplaceBeltrami (𝓡 (m + 1)) φ x) • o.sphereVolumeForm.1 x := by
  intro φVol β
  have : IsManifold (𝓡 (m + 1)) ∞ (sphere (0 : E) 1) := IsManifold.of_le (n := ω) le_top
  have : IsContMDiffRiemannianBundle (𝓡 (m + 1)) ∞ (EuclideanSpace ℝ (Fin (m + 1)))
      (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 (m + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) le_top
  let φ' : C^∞⟮𝓡 (m + 1), sphere (0 : E) 1; ℝ⟯ := ⟨φ, hφ⟩
  let φ₀ : SmoothForm (𝓡 (m + 1)) (sphere (0 : E) 1) ℝ 0 := SmoothForm.ofFunction φ'
  have hstar_φ₀ : SmoothForm.hodgeStar o.sphereOrientation (zero_add (m + 1)) φ₀ = φVol := by
    apply Subtype.ext
    have hvol : φVol.1 = fun x ↦ φ x • o.sphereVolumeForm.1 x :=
      SmoothForm.coe_funSMulₗ (⟨φ, hφ⟩ : C^∞⟮𝓡 (m + 1), sphere (0 : E) 1; ℝ⟯)
        o.sphereVolumeForm
    dsimp only [φ₀]
    rw [SmoothForm.coe_hodgeStar, SmoothForm.coe_ofFunction, RoughForm.hodgeStar_ofFunction, hvol]
    funext x
    rw [ContMDiffMap.coeFn_mk, ← o.sphereVolumeForm_eq_riemannianVolumeForm]
  have hcomm := SmoothForm.hodgeStar_hodgeLaplacian o.sphereOrientation
    (zero_add (m + 1)) (add_zero (m + 1)) φ₀
  rw [hstar_φ₀] at hcomm
  have hlhs : (SmoothForm.hodgeStar o.sphereOrientation (zero_add (m + 1))
      (SmoothForm.hodgeLaplacian o.sphereOrientation (zero_add (m + 1)) φ₀)).1 =
      fun x ↦ (-Manifold.laplaceBeltrami (𝓡 (m + 1)) φ x) • o.sphereVolumeForm.1 x := by
    rw [SmoothForm.coe_hodgeStar, SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami,
      RoughForm.hodgeStar_ofFunction]
    funext x
    have h0 : (fun y ↦ φ₀.1 y 0) = φ := SmoothForm.ofFunction_apply_zero φ'
    simp only [h0, Pi.neg_apply, o.sphereVolumeForm_eq_riemannianVolumeForm]
  have hrhs : (SmoothForm.hodgeLaplacian o.sphereOrientation (add_zero (m + 1)) φVol).1 =
      mextDeriv β.1 := by
    rw [SmoothForm.hodgeLaplacian_add_one_zero o.sphereOrientation
        (show m + 1 + 0 = m + 1 by omega),
      mextDerivₗ_apply]
  rw [← hrhs, ← hcomm, hlhs]

/-- On a unit round sphere `Sⁿ` (`n ≥ 1`), the exterior derivative of the codifferential of
`φ vol_{Sⁿ}` recovers `(-Δ_{Sⁿ} φ) vol_{Sⁿ}`. -/
theorem mextDeriv_codifferential_sphereVolumeForm [NeZero n]
    (o : Orientation ℝ E (Fin (n + 1))) {φ : sphere (0 : E) 1 → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) :
    let φVol : SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ ((n - 1) + 1) :=
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ q)
        (Nat.sub_add_cancel (NeZero.pos n)).symm (SmoothForm.funSMulₗ ⟨φ, hφ⟩ o.sphereVolumeForm)
    let β := SmoothForm.codifferential o.sphereOrientation
      (show (n - 1) + 1 + 0 = n from by rw [add_zero, Nat.sub_add_cancel (NeZero.pos n)]) φVol
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ RoughForm (𝓡 n) (sphere (0 : E) 1) ℝ q)
      (Nat.sub_add_cancel (NeZero.pos n)) (mextDeriv β.1) =
      fun x ↦ (-Manifold.laplaceBeltrami (𝓡 n) φ x) • o.sphereVolumeForm.1 x := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · intro φVol β
    exact mextDeriv_codifferential_sphereVolumeForm_succ o hφ

/-- For any real-analytic function `φ : Sⁿ → ℝ` (`n ≥ 1`), the codifferential
`d*(φ vol_{Sⁿ})` is a real-analytic `(n - 1)`-form. -/
theorem isSmoothForm_omega_codifferential_sphereVolumeForm [NeZero n]
    (o : Orientation ℝ E (Fin (n + 1))) {φ : sphere (0 : E) 1 → ℝ}
    (hφω : ContMDiff (𝓡 n) 𝓘(ℝ) ω φ) :
    let φVol : SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ ((n - 1) + 1) :=
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ q)
        (Nat.sub_add_cancel (NeZero.pos n)).symm
        (SmoothForm.funSMulₗ ⟨φ, hφω.of_le le_top⟩ o.sphereVolumeForm)
    let β := SmoothForm.codifferential o.sphereOrientation
      (show (n - 1) + 1 + 0 = n from by rw [add_zero, Nat.sub_add_cancel (NeZero.pos n)]) φVol
    IsSmoothForm (𝓡 n) ω β.1 := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · intro φVol β
    have : IsManifold (𝓡 (m + 1)) ∞ (sphere (0 : E) 1) := IsManifold.of_le (n := ω) le_top
    have : IsContMDiffRiemannianBundle (𝓡 (m + 1)) ∞ (EuclideanSpace ℝ (Fin (m + 1)))
        (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 (m + 1)) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) le_top
    have : IsManifold (𝓡 (m + 1)) ((ω : WithTop ℕ∞) + 1) (sphere (0 : E) 1) := by
      simpa using (inferInstance : IsManifold (𝓡 (m + 1)) ω (sphere (0 : E) 1))
    have : IsManifold (𝓡 (m + 1)) 2 (sphere (0 : E) 1) := IsManifold.of_le (n := ω) (by simp)
    have hφVolω : IsSmoothForm (𝓡 (m + 1)) ω φVol.1 := by
      have heq : φVol.1 = fun x ↦ φ x • o.sphereVolumeForm.1 x :=
        SmoothForm.coe_funSMulₗ ⟨φ, hφω.of_le le_top⟩ o.sphereVolumeForm
      rw [heq]
      exact o.isSmoothForm_omega_sphereVolumeForm.fun_smul hφω
    have hstar1 : IsSmoothForm (𝓡 (m + 1)) ω
        (RoughForm.hodgeStar o.sphereOrientation (show m + 1 + 0 = m + 1 by omega) φVol.1) :=
      hφVolω.hodgeStar o.sphereOrientation _
    have hd : IsSmoothForm (𝓡 (m + 1)) ω
        (mextDeriv (RoughForm.hodgeStar o.sphereOrientation
          (show m + 1 + 0 = m + 1 by omega) φVol.1)) :=
      isSmoothForm_mextDeriv hstar1 (by simp)
    have hstar2 : IsSmoothForm (𝓡 (m + 1)) ω
        (RoughForm.hodgeStar o.sphereOrientation (show 0 + 1 + m = m + 1 by omega)
          (mextDeriv (RoughForm.hodgeStar o.sphereOrientation
            (show m + 1 + 0 = m + 1 by omega) φVol.1))) :=
      hd.hodgeStar o.sphereOrientation _
    have hβ : β.1 = (-1 : ℝ) ^ ((m + 1) * (m + 2) + 1) •
        RoughForm.hodgeStar o.sphereOrientation (show 0 + 1 + m = m + 1 by omega)
          (mextDeriv (RoughForm.hodgeStar o.sphereOrientation
            (show m + 1 + 0 = m + 1 by omega) φVol.1)) := by
      change (SmoothForm.codifferential o.sphereOrientation
        (show m + 1 + 0 = m + 1 by omega) φVol).1 = _
      rw [SmoothForm.codifferential_apply o.sphereOrientation _ (show 0 + 1 + m = m + 1 by omega)]
      simp only [Submodule.coe_smul, SmoothForm.coe_hodgeStar, mextDerivₗ_apply]
    rw [hβ]
    exact hstar2.smul _

/-- **Real-analytic codifferential top-form primitive on unit round spheres.** For `n ≥ 1` and any
real-analytic zero-mean function `g : Sⁿ → ℝ`, there exists a unique real-analytic zero-mean
function `φ : Sⁿ → ℝ` such that `β = d*(φ vol_{Sⁿ})` is a real-analytic `(n - 1)`-form solving
`d β = g vol_{Sⁿ}`. -/
theorem existsUnique_analytic_codifferential_sphereVolumeForm
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero n]
    (o : Orientation ℝ E (Fin (n + 1))) {g : sphere (0 : E) 1 → ℝ}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ω g)
    (hg_int : ∫ x, g x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0) :
    ∃! φ : sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) ω φ ∧
      (∫ x, φ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0) ∧
      ∃ hφ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ,
        let φVol : SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ ((n - 1) + 1) :=
          LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ q)
            (Nat.sub_add_cancel (NeZero.pos n)).symm
            (SmoothForm.funSMulₗ ⟨φ, hφ⟩ o.sphereVolumeForm)
        let β := SmoothForm.codifferential o.sphereOrientation
          (show (n - 1) + 1 + 0 = n from by rw [add_zero, Nat.sub_add_cancel (NeZero.pos n)]) φVol
        IsSmoothForm (𝓡 n) ω β.1 ∧
          LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ RoughForm (𝓡 n) (sphere (0 : E) 1) ℝ q)
            (Nat.sub_add_cancel (NeZero.pos n)) (mextDeriv β.1) =
            fun x ↦ g x • o.sphereVolumeForm.1 x := by
  obtain ⟨φ, ⟨hφω, hφ_int, hφ_pde⟩, hφ_uniq⟩ :=
    existsUnique_analytic_laplaceBeltrami_sphere hg hg_int
  have hφ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ := hφω.of_le le_top
  refine ⟨φ, ⟨hφω, hφ_int, hφ, isSmoothForm_omega_codifferential_sphereVolumeForm o hφω, ?_⟩, ?_⟩
  · rw [mextDeriv_codifferential_sphereVolumeForm o hφ]
    funext x
    rw [hφ_pde x]
  · rintro φ' ⟨hφ'ω, hφ'_int, hφ', _, hdβ'⟩
    refine hφ_uniq φ' ⟨hφ'ω, hφ'_int, fun x ↦ ?_⟩
    rw [mextDeriv_codifferential_sphereVolumeForm o hφ'] at hdβ'
    have hx := congrFun hdβ' x
    have hdiff : (-Manifold.laplaceBeltrami (𝓡 n) φ' x - g x) • o.sphereVolumeForm.1 x = 0 := by
      rw [sub_smul, hx, sub_self]
    rcases smul_eq_zero.1 hdiff with h | h
    · exact sub_eq_zero.1 h
    · exact False.elim (o.sphereVolumeForm_apply_ne_zero x h)

/-- Existential form of `SphericalPoisson.existsUnique_analytic_codifferential_sphereVolumeForm`:
every real-analytic zero-mean top form `g vol_{Sⁿ}` (`n ≥ 1`) admits a real-analytic `(n - 1)`-form
primitive `β`. -/
theorem exists_analytic_mextDeriv_eq_smul_sphereVolumeForm
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero n]
    (o : Orientation ℝ E (Fin (n + 1))) {g : sphere (0 : E) 1 → ℝ}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ω g)
    (hg_int : ∫ x, g x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0) :
    ∃ β : SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ (n - 1),
      IsSmoothForm (𝓡 n) ω β.1 ∧
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ RoughForm (𝓡 n) (sphere (0 : E) 1) ℝ q)
        (Nat.sub_add_cancel (NeZero.pos n)) (mextDeriv β.1) =
        fun x ↦ g x • o.sphereVolumeForm.1 x := by
  obtain ⟨φ, ⟨_, _, hφ, hβω, hdβ⟩, _⟩ :=
    existsUnique_analytic_codifferential_sphereVolumeForm o hg hg_int
  exact ⟨_, hβω, hdβ⟩

end CodifferentialPrimitive

section CircleAntiderivative

/-- **Unique real-analytic circle antiderivative.** On an oriented unit circle `S¹ ⊂ E`
(`dim E = 2`), every real-analytic zero-mean function `g : S¹ → ℝ` admits a unique real-analytic
zero-mean function `h : S¹ → ℝ` such that `dh = g vol_{S¹}`. -/
theorem existsUnique_analytic_mextDeriv_ofFunction_sphere_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = 1 + 1)]
    (o : Orientation ℝ E (Fin 2)) {g : sphere (0 : E) 1 → ℝ}
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ) ω g)
    (hg_int : ∫ x, g x ∂riemannianVolume (𝓡 1) (sphere (0 : E) 1) = 0) :
    ∃! h : sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 1) 𝓘(ℝ) ω h ∧
      (∫ x, h x ∂riemannianVolume (𝓡 1) (sphere (0 : E) 1) = 0) ∧
      mextDeriv (RoughForm.ofFunction (𝓡 1) h) = fun x ↦ g x • o.sphereVolumeForm.1 x := by
  have : IsManifold (𝓡 1) ∞ (sphere (0 : E) 1) := IsManifold.of_le (n := ω) le_top
  have : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 1) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) le_top
  have : ConnectedSpace (sphere (0 : E) 1) := connectedSpace_sphere (E := E) 1
  obtain ⟨φ, ⟨hφω, _, hφ, hβω, hdβ⟩, _⟩ :=
    existsUnique_analytic_codifferential_sphereVolumeForm (n := 1) o hg hg_int
  let φVol : SmoothForm (𝓡 1) (sphere (0 : E) 1) ℝ (0 + 1) :=
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm (𝓡 1) (sphere (0 : E) 1) ℝ q)
      rfl (SmoothForm.funSMulₗ ⟨φ, hφ⟩ o.sphereVolumeForm)
  let β := SmoothForm.codifferential o.sphereOrientation (show 0 + 1 + 0 = 1 by omega) φVol
  have hdβ' : mextDeriv β.1 = fun x ↦ g x • o.sphereVolumeForm.1 x := hdβ
  let h : sphere (0 : E) 1 → ℝ := fun x ↦ β.1 x 0
  have hβ_eq : RoughForm.ofFunction (𝓡 1) h = β.1 := (RoughForm.eq_ofFunction β.1).symm
  have hhω : ContMDiff (𝓡 1) 𝓘(ℝ) ω h := by
    rw [← isSmoothForm_ofFunction_iff, hβ_eq]
    exact hβω
  have hh_int : ∫ x, h x ∂riemannianVolume (𝓡 1) (sphere (0 : E) 1) = 0 := by
    rw [← integralTopForm_smul_riemannianVolumeForm_eq_integral o.sphereOrientation
        hhω.continuous,
      ← RoughForm.hodgeStar_ofFunction o.sphereOrientation (zero_add 1) h, hβ_eq,
      ← SmoothForm.coe_hodgeStar,
      SmoothForm.hodgeStar_codifferential o.sphereOrientation _ (zero_add 1) φVol,
      pow_one, Submodule.coe_smul, mextDerivₗ_apply,
      integralTopForm_smul]
    have hc : IsCompact (_root_.tsupport (α := EuclideanSpace ℝ (Fin 1) [⋀^Fin 0]→L[ℝ] ℝ)
        (SmoothForm.hodgeStar o.sphereOrientation (show 0 + 1 + 0 = 1 by omega) φVol).1) :=
      IsCompact.of_isClosed_subset isCompact_univ (_root_.isClosed_tsupport _) (subset_univ _)
    have hs : IsSmoothForm (𝓡 1) 1
        (SmoothForm.hodgeStar o.sphereOrientation (show 0 + 1 + 0 = 1 by omega) φVol).1 :=
      (SmoothForm.isSmoothForm _).of_le (by simp)
    rw [integralTopForm_mextDeriv_eq_zero o.sphereOrientation hs hc, mul_zero]
  refine ⟨h, ⟨hhω, hh_int, by rw [hβ_eq]; exact hdβ'⟩, fun h' ⟨hh'ω, hh'_int, hdh'⟩ ↦ ?_⟩
  have hdiff_d : mextDeriv (RoughForm.ofFunction (𝓡 1) (fun x ↦ h' x - h x)) = 0 := by
    let h's : C^∞⟮𝓡 1, sphere (0 : E) 1; ℝ⟯ := ⟨h', hh'ω.of_le le_top⟩
    let hs : C^∞⟮𝓡 1, sphere (0 : E) 1; ℝ⟯ := ⟨h, hhω.of_le le_top⟩
    have hsub_eq : RoughForm.ofFunction (𝓡 1) (fun x ↦ h' x - h x) =
        ((SmoothForm.ofFunction h's - SmoothForm.ofFunction hs :
          SmoothForm (𝓡 1) (sphere (0 : E) 1) ℝ 0) :
          RoughForm (𝓡 1) (sphere (0 : E) 1) ℝ 0) := by
      funext x
      ext v
      rw [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
        SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction]
      simp [RoughForm.ofFunction_apply, h's, hs]
    rw [hsub_eq, ← mextDerivₗ_apply, map_sub, Submodule.coe_sub, mextDerivₗ_apply,
      mextDerivₗ_apply, SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction]
    change mextDeriv (RoughForm.ofFunction (𝓡 1) h') - mextDeriv (RoughForm.ofFunction (𝓡 1) h) = 0
    rw [hdh', hβ_eq, hdβ', sub_self]
  have hconst : ∀ y x, h' y - h y = h' x - h x := by
    refine ((hh'ω.sub hhω).mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero fun z ↦ ?_
    rw [← mvfderiv_eq_zero_iff]
    ext v
    have h0 : mextDeriv (RoughForm.ofFunction (𝓡 1) (fun x ↦ h' x - h x)) z ![v] = 0 := by
      rw [hdiff_d]
      rfl
    rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      Matrix.cons_val_zero] at h0
    exact h0
  have hint_diff : ∫ x, (h' x - h x) ∂riemannianVolume (𝓡 1) (sphere (0 : E) 1) = 0 := by
    rw [integral_sub (hh'ω.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (hhω.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      hh'_int, hh_int, sub_self]
  have hu₀ : Nonempty (sphere (0 : E) 1) := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (by
      rw [Fact.out (p := Module.finrank ℝ E = 1 + 1)]; omega)
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩⟩
  have hvol_pos : 0 < (riemannianVolume (𝓡 1) (sphere (0 : E) 1)).real Set.univ := by
    have hpos : (0 : ENNReal) < riemannianVolume (𝓡 1) (sphere (0 : E) 1) Set.univ :=
      isOpen_univ.measure_pos _ Set.univ_nonempty
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  ext x
  have hmul : (riemannianVolume (𝓡 1) (sphere (0 : E) 1)).real Set.univ * (h' x - h x) = 0 := by
    simpa [hconst _ x, smul_eq_mul] using hint_diff
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hvol_pos.ne')

end CircleAntiderivative

/-! ### Section 4: Concrete witnesses and sharpness counterexample -/

section Witnesses

/-- **Concrete `S²` coordinate Poisson witness.** On `S² ⊂ EuclideanSpace ℝ (Fin 3)`,
`g(x) = x 0` is real-analytic with integral zero and `-Δ_{S²} ((1 / 2 : ℝ) * g) = g`. -/
theorem laplaceBeltrami_coord_sphere_two_witness :
    let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) 0
    ContMDiff (𝓡 2) 𝓘(ℝ) ω g ∧
    (∫ x, g x ∂riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0) ∧
    ∀ x, -Manifold.laplaceBeltrami (𝓡 2) (fun y ↦ (1 / 2 : ℝ) * g y) x = g x := by
  have := finrank_euclideanSpace_fin_succ_fact 2
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) 0
  have hg_eval : g = MvPolynomial.sphereEval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) := by
    funext x
    simp [g, MvPolynomial.sphereEval_apply]
  have hg_an : ContMDiff (𝓡 2) 𝓘(ℝ) ω g :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_coe_sphere
  have hΔg : ∀ x, Manifold.laplaceBeltrami (𝓡 2) g x = -2 * g x := fun x ↦ by
    rw [hg_eval]
    exact MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three x
  have hg_int : ∫ x, g x ∂riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 := by
    have h : (fun x ↦ g x) = fun x ↦ (-1 / 2 : ℝ) * Manifold.laplaceBeltrami (𝓡 2) g x := by
      funext x
      rw [hΔg x]
      ring
    rw [h, integral_const_mul,
      Manifold.integral_laplaceBeltrami_eq_zero (hg_an.of_le (by simp))
        (HasCompactSupport.of_compactSpace _),
      mul_zero]
  refine ⟨hg_an, hg_int, fun x ↦ ?_⟩
  have hsmul : (fun y ↦ (1 / 2 : ℝ) * g y) = (1 / 2 : ℝ) • g := rfl
  rw [hsmul, Manifold.laplaceBeltrami_smul (𝓡 2) (1 / 2 : ℝ) (hg_an.of_le (by simp)) x, hΔg x]
  ring

/-- **Sharpness witness (necessity of zero mean).** On any round sphere `Sⁿ ⊂ E`
(`dim E = n + 1`), the constant function `1` has no `C²` solution to `-Δ_{Sⁿ} φ = 1`. -/
theorem not_exists_laplaceBeltrami_sphere_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    ¬ ∃ φ : sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) 2 φ ∧ ∀ x, -Manifold.laplaceBeltrami (𝓡 n) φ x = 1 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rintro ⟨φ, hφ, hEq⟩
  have hu₀ : Nonempty (sphere (0 : E) 1) := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (by
      rw [Fact.out (p := Module.finrank ℝ E = n + 1)]; omega)
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩⟩
  have hvol_pos : 0 < (riemannianVolume (𝓡 n) (sphere (0 : E) 1)).real Set.univ := by
    have hpos : (0 : ENNReal) < riemannianVolume (𝓡 n) (sphere (0 : E) 1) Set.univ :=
      isOpen_univ.measure_pos _ Set.univ_nonempty
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hint_lhs :
      ∫ x, (-Manifold.laplaceBeltrami (𝓡 n) φ x)
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0 := by
    rw [integral_neg,
      Manifold.integral_laplaceBeltrami_eq_zero hφ (HasCompactSupport.of_compactSpace _),
      neg_zero]
  have hint_rhs :
      ∫ x, (-Manifold.laplaceBeltrami (𝓡 n) φ x)
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)).real Set.univ := by
    simp_rw [hEq]
    rw [integral_const, smul_eq_mul, mul_one]
  linarith

end Witnesses

end SphericalPoisson
