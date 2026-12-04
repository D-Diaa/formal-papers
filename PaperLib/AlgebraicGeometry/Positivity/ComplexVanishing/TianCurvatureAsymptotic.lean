/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing.BergmanKernelExpansion
public import TauCeti.Analysis.Complex.LeviForm

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Tian–Zelditch Curvature Asymptotics and Uniform Fubini–Study Distortion

This module formalizes Tian's theorem on the $C^2$ convergence of rescaled pulled-back Fubini–Study
metrics $k^{-1} \Phi_k^* \omega_{\mathrm{FS}} = c_1(L, h) + (2\pi k)^{-1} i \partial\bar\partial
\log B_k \to c_1(L, h)$ with explicit $O(1 / k)$ error bounds, refined Zelditch $O(1 / k^2)$
convergence, uniform ellipticity and multiplicative quasi-isometry distortion bounds between
Fubini–Study and smooth positive Hermitian metrics, $1$-Lipschitz stability of Bergman potentials
under smooth metric perturbations, exact projective-space and Bargmann–Fock curvature evaluations,
and sharpness counterexamples.

## References

* G. Tian, *On a set of polarized Kähler metrics on algebraic manifolds*, J. Diff. Geom. **32**
  (1990), 99–130.
* S. Zelditch, *Szegő kernels and a theorem of Tian*, Internat. Math. Res. Notices **1998** (1998),
  317–331.
* X. Ma and G. Marinescu, *Holomorphic Morse Inequalities and Bergman Kernels*, Progress in
  Mathematics **254**, Birkhäuser, Basel, 2007.
-/

public section

noncomputable section

open Complex Filter Finset Metric Set TauCeti
open scoped BigOperators ComplexConjugate Topology

namespace PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing

/-! ### Section 1. Chern Curvature Form, Fubini–Study Pullback, and Tian–Bergman Identity -/

section CurvatureAndFubiniStudy

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- First Chern curvature Hermitian form `c₁(φ)(x) = (2π)⁻¹ • leviForm φ x` associated to a local
Hermitian potential `φ : V → ℝ` (`h = exp (-φ)`). -/
@[expose] def chernCurvatureForm (φ : V → ℝ) (x : V) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) • TauCeti.leviForm φ x

/-- Real part of `chernCurvatureForm φ x v w`. -/
@[simp]
theorem re_chernCurvatureForm_apply (φ : V → ℝ) (x v w : V) :
    (chernCurvatureForm φ x v w).re = (2 * Real.pi)⁻¹ * (TauCeti.leviForm φ x v w).re := by
  simp [chernCurvatureForm]

/-- The Chern curvature form of a `C²` potential is Hermitian symmetric. -/
theorem isSymm_chernCurvatureForm {φ : V → ℝ} {x : V} (hφ : ContDiffAt ℝ 2 φ x) :
    (chernCurvatureForm φ x).IsSymm := ⟨fun v w ↦ by
  simp only [chernCurvatureForm, LinearMap.smul_apply, smul_eq_mul, map_mul,
    ← Complex.ofReal_inv, Complex.conj_ofReal]
  rw [(TauCeti.isSymm_leviForm hφ).1 v w]⟩

/-- Locality of `chernCurvatureForm`: depends only on the germ of `φ` at `x`. -/
theorem chernCurvatureForm_congr_of_eventuallyEq {φ ψ : V → ℝ} {x : V} (h : φ =ᶠ[𝓝 x] ψ) :
    chernCurvatureForm φ x = chernCurvatureForm ψ x := by
  rw [chernCurvatureForm, chernCurvatureForm, TauCeti.leviForm_congr_of_eventuallyEq h]

/-- Additivity of `chernCurvatureForm` on `C²` potentials. -/
theorem chernCurvatureForm_add {φ ψ : V → ℝ} {x : V}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x) :
    chernCurvatureForm (φ + ψ) x = chernCurvatureForm φ x + chernCurvatureForm ψ x := by
  rw [chernCurvatureForm, chernCurvatureForm, chernCurvatureForm, TauCeti.leviForm_add hφ hψ,
    smul_add]

/-- Real scalar homogeneity of `chernCurvatureForm`. -/
@[simp]
theorem chernCurvatureForm_smul (a : ℝ) (φ : V → ℝ) (x : V) :
    chernCurvatureForm (a • φ) x = (a : ℂ) • chernCurvatureForm φ x := by
  rw [chernCurvatureForm, chernCurvatureForm, TauCeti.leviForm_smul, smul_comm]

/-- Negation rule for `chernCurvatureForm`. -/
@[simp]
theorem chernCurvatureForm_neg (φ : V → ℝ) (x : V) :
    chernCurvatureForm (-φ) x = -chernCurvatureForm φ x := by
  rw [chernCurvatureForm, chernCurvatureForm, TauCeti.leviForm_neg, smul_neg]

/-- The Chern curvature form of a constant potential vanishes identically. -/
@[simp]
theorem chernCurvatureForm_const (c : ℝ) (x : V) :
    chernCurvatureForm (fun _ : V ↦ c) x = 0 := by
  have h : (fun _ : V ↦ c) = fun z : V ↦ ((c : ℂ)).re := rfl
  rw [h, chernCurvatureForm, TauCeti.leviForm_re_eq_zero contDiffAt_const, smul_zero]

/-- Adding a constant to a `C²` potential leaves its Chern curvature form unchanged. -/
theorem chernCurvatureForm_const_add {φ : V → ℝ} {x : V} (hφ : ContDiffAt ℝ 2 φ x) (c : ℝ) :
    chernCurvatureForm (fun z ↦ c + φ z) x = chernCurvatureForm φ x := by
  have h : (fun z ↦ c + φ z) = (fun _ ↦ c) + φ := rfl
  rw [h, chernCurvatureForm_add contDiffAt_const hφ, chernCurvatureForm_const, zero_add]

/-- Pluriharmonicity: the real part of a holomorphic function has vanishing Chern curvature form. -/
@[simp]
theorem chernCurvatureForm_re_eq_zero {g : V → ℂ} {x : V} (hg : ContDiffAt ℂ 2 g x) :
    chernCurvatureForm (fun z ↦ (g z).re) x = 0 := by
  rw [chernCurvatureForm, TauCeti.leviForm_re_eq_zero hg, smul_zero]

/-- Holomorphic pullback invariance of `chernCurvatureForm`. -/
theorem chernCurvatureForm_comp_apply {φ : V → ℝ} {g : W → V} {b : W}
    (hφ : ContDiffAt ℝ 2 φ (g b)) (hg : ContDiffAt ℂ 2 g b) (v w : W) :
    chernCurvatureForm (φ ∘ g) b v w =
      chernCurvatureForm φ (g b) (fderiv ℂ g b v) (fderiv ℂ g b w) := by
  simp only [chernCurvatureForm, LinearMap.smul_apply, smul_eq_mul,
    TauCeti.leviForm_comp_apply hφ hg]

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- Squared-modulus sum `∑ i, ‖f i x‖²` of a finite family of local holomorphic sections. -/
@[expose] def sectionNormSqSum {ι : Type*} [Fintype ι] (f : ι → V → ℂ) (x : V) : ℝ :=
  ∑ i : ι, ‖f i x‖ ^ 2

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- Nonnegativity of `sectionNormSqSum`. -/
theorem sectionNormSqSum_nonneg {ι : Type*} [Fintype ι] (f : ι → V → ℂ) (x : V) :
    0 ≤ sectionNormSqSum f x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- Local potential `log (∑ i, ‖f i x‖²)` of the pulled-back Fubini–Study metric `Φ* ω_FS`. -/
@[expose] def fubiniStudyPullbackPotential {ι : Type*} [Fintype ι] (f : ι → V → ℂ) (x : V) : ℝ :=
  Real.log (sectionNormSqSum f x)

/-- Pulled-back Fubini–Study curvature form `Φ* ω_FS = c₁(log (∑ i, ‖f i‖²))`. -/
@[expose] def fubiniStudyPullbackForm {ι : Type*} [Fintype ι] (f : ι → V → ℂ) (x : V) :
    V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  chernCurvatureForm (fubiniStudyPullbackPotential f) x

/-- Rescaled pulled-back Fubini–Study metric `k⁻¹ • Φ_k* ω_FS` at tensor power `k`. -/
@[expose] def scaledFubiniStudyForm {ι : Type*} [Fintype ι] (k : ℕ) (f : ι → V → ℂ) (x : V) :
    V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  ((k : ℝ)⁻¹ : ℂ) • fubiniStudyPullbackForm f x

private lemma deriv_log_eq_inv {t : ℝ} (ht : t ≠ 0) : deriv Real.log t = t⁻¹ :=
  (Real.hasDerivAt_log ht).deriv

private lemma iteratedDeriv_two_log_eq {t : ℝ} (ht : t ≠ 0) :
    iteratedDeriv 2 Real.log t = -(t ^ 2)⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hlog_ev : deriv Real.log =ᶠ[𝓝 t] fun s : ℝ ↦ s⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    exact (Real.hasDerivAt_log hs).deriv
  rw [hlog_ev.deriv_eq, (hasDerivAt_inv ht).deriv]

private lemma contDiffAt_norm_sq_holo {f : V → ℂ} {x : V} (hf : ContDiffAt ℂ 2 f x) :
    ContDiffAt ℝ 2 (fun z ↦ ‖f z‖ ^ 2) x := by
  have h1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) (f x) := (contDiff_norm_sq ℂ).contDiffAt
  exact h1.comp x (hf.restrict_scalars ℝ)

/-- Exact Levi form of `z ↦ ‖f z‖²` for a holomorphic function `f : V → ℂ`. -/
theorem leviForm_norm_sq_holo {f : V → ℂ} {x : V} (hf : ContDiffAt ℂ 2 f x) (v w : V) :
    TauCeti.leviForm (fun z ↦ ‖f z‖ ^ 2) x v w = conj (fderiv ℂ f x v) * fderiv ℂ f x w := by
  have h := TauCeti.leviForm_comp_apply (f := fun w : ℂ ↦ ‖w‖ ^ 2) (g := f) (b := x)
    (contDiff_norm_sq ℂ).contDiffAt hf v w
  simpa [Function.comp_def, TauCeti.leviForm_norm_sq, Complex.inner, mul_comm] using h

private lemma fderiv_norm_sq_holo_apply {f : V → ℂ} {x : V} (hf : DifferentiableAt ℂ f x) (v : V) :
    fderiv ℝ (fun z ↦ ‖f z‖ ^ 2) x v = 2 * (conj (f x) * fderiv ℂ f x v).re := by
  have hR : DifferentiableAt ℝ f x := hf.restrictScalars ℝ
  have hfd := hR.hasFDerivAt.norm_sq.fderiv
  have h1 : fderiv ℝ f x v = fderiv ℂ f x v := by rw [hf.fderiv_restrictScalars ℝ]; rfl
  rw [hfd]; simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    h1, Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma extendRCLike_fderiv_norm_sq_holo {f : V → ℂ} {x : V}
    (hf : DifferentiableAt ℂ f x) (v : V) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z ↦ ‖f z‖ ^ 2) x) v =
      2 * conj (f x) * fderiv ℂ f x v := by
  rw [StrongDual.extendRCLike_apply]
  change (fderiv ℝ (fun z ↦ ‖f z‖ ^ 2) x v : ℂ) - I * (fderiv ℝ (fun z ↦ ‖f z‖ ^ 2) x (I • v)) = _
  rw [fderiv_norm_sq_holo_apply hf v, fderiv_norm_sq_holo_apply hf (I • v), map_smul, smul_eq_mul]
  apply Complex.ext
  · simp [mul_assoc]
  · simp [mul_assoc]; ring

private lemma contDiffAt_sectionNormSqSum {ι : Type*} [Fintype ι] {f : ι → V → ℂ} {x : V}
    (hf : ∀ i : ι, ContDiffAt ℂ 2 (f i) x) : ContDiffAt ℝ 2 (sectionNormSqSum f) x := by
  change ContDiffAt ℝ 2 (fun z ↦ ∑ i : ι, ‖f i z‖ ^ 2) x
  exact ContDiffAt.sum fun i (_ : i ∈ Finset.univ) ↦ contDiffAt_norm_sq_holo (hf i)

/-- **Closed formula for the pulled-back Fubini–Study curvature form**:
whenever `f_i` are holomorphic `C²` at `x` and `S = ∑ i, ‖f_i x‖² > 0`, `Φ* ω_FS(x)(v, w)` equals
`(2π S²)⁻¹ * (S ∑_i conj (df_i v) df_i w - (∑_i f_i conj (df_i v))(∑_i conj f_i df_i w))`. -/
theorem fubiniStudyPullbackForm_apply {ι : Type*} [Fintype ι] {f : ι → V → ℂ} {x : V}
    (hf : ∀ i : ι, ContDiffAt ℂ 2 (f i) x) (hpos : 0 < sectionNormSqSum f x) (v w : V) :
    fubiniStudyPullbackForm f x v w =
      ((2 * Real.pi * (sectionNormSqSum f x) ^ 2 : ℝ)⁻¹ : ℂ) *
        ((sectionNormSqSum f x : ℂ) * (∑ i : ι, conj (fderiv ℂ (f i) x v) * fderiv ℂ (f i) x w) -
          (∑ i : ι, f i x * conj (fderiv ℂ (f i) x v)) *
            (∑ i : ι, conj (f i x) * fderiv ℂ (f i) x w)) := by
  set S : ℝ := sectionNormSqSum f x
  have hS_ne : S ≠ 0 := hpos.ne'
  have hS_cd : ContDiffAt ℝ 2 (sectionNormSqSum f) x := contDiffAt_sectionNormSqSum hf
  have hlog : ContDiffAt ℝ 2 Real.log S := Real.contDiffAt_log.mpr hS_ne
  have hlevi_S : TauCeti.leviForm (sectionNormSqSum f) x v w =
      ∑ i : ι, conj (fderiv ℂ (f i) x v) * fderiv ℂ (f i) x w := by
    have hfun : sectionNormSqSum f = ∑ i : ι, (fun z ↦ ‖f i z‖ ^ 2) := by
      ext z; simp [sectionNormSqSum]
    rw [hfun, TauCeti.leviForm_sum Finset.univ fun i _ ↦ contDiffAt_norm_sq_holo (hf i)]
    simp only [LinearMap.sum_apply, leviForm_norm_sq_holo (hf _)]
  have hfd_S : ∀ u : V, fderiv ℝ (sectionNormSqSum f) x u =
      ∑ i : ι, fderiv ℝ (fun z ↦ ‖f i z‖ ^ 2) x u := fun u ↦ by
    have hsum : HasFDerivAt (fun z ↦ ∑ i : ι, ‖f i z‖ ^ 2)
        (∑ i : ι, fderiv ℝ (fun z ↦ ‖f i z‖ ^ 2) x) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (contDiffAt_norm_sq_holo (hf i)).differentiableAt
        (by norm_num) |>.hasFDerivAt
    change fderiv ℝ (fun z ↦ ∑ i : ι, ‖f i z‖ ^ 2) x u = _
    rw [hsum.fderiv, sum_apply]
  have hext (u : V) : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (sectionNormSqSum f) x) u =
      2 * ∑ i : ι, conj (f i x) * fderiv ℂ (f i) x u := by
    rw [StrongDual.extendRCLike_apply]
    change (fderiv ℝ (sectionNormSqSum f) x u : ℂ) -
        I * (fderiv ℝ (sectionNormSqSum f) x (I • u)) = _
    rw [hfd_S u, hfd_S (I • u), Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := extendRCLike_fderiv_norm_sq_holo ((hf i).differentiableAt (by norm_num)) u
    rw [StrongDual.extendRCLike_apply] at hi
    change (fderiv ℝ (fun z ↦ ‖f i z‖ ^ 2) x u : ℂ) -
        I * (fderiv ℝ (fun z ↦ ‖f i z‖ ^ 2) x (I • u)) = _ at hi
    rw [hi]; ring
  have hconj_ext : conj (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (sectionNormSqSum f) x) v) =
      2 * ∑ i : ι, f i x * conj (fderiv ℂ (f i) x v) := by
    rw [hext v, map_mul, map_sum, map_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, Complex.conj_conj]
  have hcomp := TauCeti.leviForm_scalar_comp_apply (φ := Real.log) (f := sectionNormSqSum f)
    (x := x) hlog hS_cd v w
  rw [fubiniStudyPullbackForm, chernCurvatureForm, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul]
  change ((2 * Real.pi : ℝ)⁻¹ : ℂ) * TauCeti.leviForm (Real.log ∘ sectionNormSqSum f) x v w = _
  rw [hcomp, deriv_log_eq_inv hS_ne, iteratedDeriv_two_log_eq hS_ne, hlevi_S, hconj_ext, hext w]
  have hSC : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_ne
  push_cast; field_simp [hSC, (show (2 * Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.two_pi_pos.ne')]
  ring

/-- **Lagrange wedge formula for the diagonal Fubini–Study curvature**:
`Re (Φ* ω_FS(x)(v, v)) = (4π S²)⁻¹ * ∑_{i, j} ‖f_i(x) df_j(v) - f_j(x) df_i(v)‖²`. -/
theorem re_fubiniStudyPullbackForm_self_eq_wedge_sum {ι : Type*} [Fintype ι]
    {f : ι → V → ℂ} {x : V} (hf : ∀ i : ι, ContDiffAt ℂ 2 (f i) x)
    (hpos : 0 < sectionNormSqSum f x) (v : V) :
    (fubiniStudyPullbackForm f x v v).re =
      (4 * Real.pi * (sectionNormSqSum f x) ^ 2)⁻¹ *
        ∑ i : ι, ∑ j : ι, ‖f i x * fderiv ℂ (f j) x v - f j x * fderiv ℂ (f i) x v‖ ^ 2 := by
  rw [fubiniStudyPullbackForm_apply hf hpos v v, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hlag : (((sectionNormSqSum f x : ℂ) *
      (∑ i : ι, conj (fderiv ℂ (f i) x v) * fderiv ℂ (f i) x v) -
      (∑ i : ι, f i x * conj (fderiv ℂ (f i) x v)) *
        (∑ i : ι, conj (f i x) * fderiv ℂ (f i) x v))).re =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        ‖f i x * fderiv ℂ (f j) x v - f j x * fderiv ℂ (f i) x v‖ ^ 2 := by
    set a : ι → ℂ := fun i ↦ f i x
    set b : ι → ℂ := fun i ↦ fderiv ℂ (f i) x v
    have hnorm (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hsum_ab : ∑ i : ι, ∑ j : ι, ‖a i * b j - a j * b i‖ ^ 2 =
        2 * ((∑ i : ι, ‖a i‖ ^ 2) * (∑ j : ι, ‖b j‖ ^ 2) -
          ((∑ i : ι, a i * conj (b i)) * (∑ j : ι, conj (a j) * b j)).re) := by
      have hterm (i j : ι) : ‖a i * b j - a j * b i‖ ^ 2 =
          ‖a i‖ ^ 2 * ‖b j‖ ^ 2 + ‖a j‖ ^ 2 * ‖b i‖ ^ 2 -
            ((a i * conj (b i)) * (conj (a j) * b j)).re -
            ((a j * conj (b j)) * (conj (a i) * b i)).re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]; ring
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
    simp_rw [hnorm]; unfold sectionNormSqSum; linarith
  rw [hlag]; ring

/-- **Global semipositivity of the pulled-back Fubini–Study form**:
`0 ≤ Re (Φ* ω_FS(x)(v, v))` at every basepoint-free point `x`. -/
theorem re_fubiniStudyPullbackForm_self_nonneg {ι : Type*} [Fintype ι]
    {f : ι → V → ℂ} {x : V} (hf : ∀ i : ι, ContDiffAt ℂ 2 (f i) x)
    (hpos : 0 < sectionNormSqSum f x) (v : V) :
    0 ≤ (fubiniStudyPullbackForm f x v v).re := by
  rw [re_fubiniStudyPullbackForm_self_eq_wedge_sum hf hpos v]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Kodaira projective immersion strict-positivity criterion**:
`0 < Re (Φ* ω_FS(x)(v, v))` iff `∃ i j, f_i(x) df_j(v) ≠ f_j(x) df_i(v)`. -/
theorem re_fubiniStudyPullbackForm_self_pos_iff {ι : Type*} [Fintype ι]
    {f : ι → V → ℂ} {x : V} (hf : ∀ i : ι, ContDiffAt ℂ 2 (f i) x)
    (hpos : 0 < sectionNormSqSum f x) (v : V) :
    0 < (fubiniStudyPullbackForm f x v v).re ↔
      ∃ i j : ι, f i x * fderiv ℂ (f j) x v ≠ f j x * fderiv ℂ (f i) x v := by
  rw [re_fubiniStudyPullbackForm_self_eq_wedge_sum hf hpos v,
    mul_pos_iff_of_pos_left (inv_pos.mpr (by positivity))]
  constructor
  · intro hsum
    by_contra hall; push Not at hall
    have h0 : ∑ i : ι, ∑ j : ι, ‖f i x * fderiv ℂ (f j) x v - f j x * fderiv ℂ (f i) x v‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hall i j]
    linarith
  · rintro ⟨i, j, hij⟩
    have hterm : 0 < ‖f i x * fderiv ℂ (f j) x v - f j x * fderiv ℂ (f i) x v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hij))
    have hinner : ‖f i x * fderiv ℂ (f j) x v - f j x * fderiv ℂ (f i) x v‖ ^ 2 ≤
        ∑ j' : ι, ‖f i x * fderiv ℂ (f j') x v - f j' x * fderiv ℂ (f i) x v‖ ^ 2 :=
      Finset.single_le_sum (f := fun j' ↦
        ‖f i x * fderiv ℂ (f j') x v - f j' x * fderiv ℂ (f i) x v‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have houter :
        (∑ j' : ι, ‖f i x * fderiv ℂ (f j') x v - f j' x * fderiv ℂ (f i) x v‖ ^ 2) ≤
        ∑ i' : ι, ∑ j' : ι,
          ‖f i' x * fderiv ℂ (f j') x v - f j' x * fderiv ℂ (f i') x v‖ ^ 2 :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : ι,
        ‖f i' x * fderiv ℂ (f j') x v - f j' x * fderiv ℂ (f i') x v‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact hterm.trans_le (hinner.trans houter)

/-- **Holomorphic gauge / frame invariance**: multiplying a local basis `(f_i)` by a nonvanishing
holomorphic function `g` does not change `fubiniStudyPullbackForm`. -/
theorem fubiniStudyPullbackForm_mul_holo {ι : Type*} [Fintype ι] {f : ι → V → ℂ} {g : V → ℂ}
    {x : V} (hf : ∀ i : ι, ContDiffAt ℂ 2 (f i) x) (hg : ContDiffAt ℂ 2 g x) (hgx : g x ≠ 0)
    (hpos : 0 < sectionNormSqSum f x) :
    fubiniStudyPullbackForm (fun i z ↦ g z * f i z) x = fubiniStudyPullbackForm f x := by
  have hS_mul : ∀ z, sectionNormSqSum (fun i w ↦ g w * f i w) z =
      ‖g z‖ ^ 2 * sectionNormSqSum f z := fun z ↦ by
    simp only [sectionNormSqSum, norm_mul, mul_pow, Finset.mul_sum]
  have hpos' : 0 < sectionNormSqSum (fun i w ↦ g w * f i w) x := by
    rw [hS_mul x]; exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hgx)) hpos
  ext v w
  rw [fubiniStudyPullbackForm_apply (fun i ↦ hg.mul (hf i)) hpos' v w,
    fubiniStudyPullbackForm_apply hf hpos v w, hS_mul x]
  have hfd (i : ι) (u : V) : fderiv ℂ (fun z ↦ g z * f i z) x u =
      g x * fderiv ℂ (f i) x u + fderiv ℂ g x u * f i x := by
    have h1 := ((hg.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      ((hf i).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [h1]; simp [smul_apply, mul_comm]
  set S : ℂ := (sectionNormSqSum f x : ℂ)
  set A : ℂ := ∑ i : ι, conj (fderiv ℂ (f i) x v) * fderiv ℂ (f i) x w
  set B : ℂ := ∑ i : ι, f i x * conj (fderiv ℂ (f i) x v)
  set C : ℂ := ∑ i : ι, conj (f i x) * fderiv ℂ (f i) x w
  have hS_eq : ∑ i : ι, conj (f i x) * f i x = S := by
    simp only [S, sectionNormSqSum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hgg : ((‖g x‖ ^ 2 : ℝ) : ℂ) = g x * conj (g x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsum2 : ∑ i : ι, (g x * f i x) * conj (fderiv ℂ (fun z ↦ g z * f i z) x v) =
      ((‖g x‖ ^ 2 : ℝ) : ℂ) * B + g x * conj (fderiv ℂ g x v) * S := by
    simp_rw [hfd, map_add, map_mul]
    have hexp (i : ι) : g x * f i x *
        (conj (g x) * conj (fderiv ℂ (f i) x v) + conj (fderiv ℂ g x v) * conj (f i x)) =
        ((‖g x‖ ^ 2 : ℝ) : ℂ) * (f i x * conj (fderiv ℂ (f i) x v)) +
        g x * conj (fderiv ℂ g x v) * (conj (f i x) * f i x) := by rw [hgg]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hS_eq]; rfl
  have hsum3 : ∑ i : ι, conj (g x * f i x) * fderiv ℂ (fun z ↦ g z * f i z) x w =
      ((‖g x‖ ^ 2 : ℝ) : ℂ) * C + conj (g x) * fderiv ℂ g x w * S := by
    simp_rw [hfd, map_mul]
    have hexp (i : ι) : conj (g x) * conj (f i x) *
        (g x * fderiv ℂ (f i) x w + fderiv ℂ g x w * f i x) =
        ((‖g x‖ ^ 2 : ℝ) : ℂ) * (conj (f i x) * fderiv ℂ (f i) x w) +
        conj (g x) * fderiv ℂ g x w * (conj (f i x) * f i x) := by rw [hgg]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hS_eq]; rfl
  have hsum1 : ∑ i : ι, conj (fderiv ℂ (fun z ↦ g z * f i z) x v) *
      fderiv ℂ (fun z ↦ g z * f i z) x w =
      ((‖g x‖ ^ 2 : ℝ) : ℂ) * A + conj (g x) * fderiv ℂ g x w * B +
        conj (fderiv ℂ g x v) * g x * C + conj (fderiv ℂ g x v) * fderiv ℂ g x w * S := by
    simp_rw [hfd, map_add, map_mul]
    have hexp (i : ι) :
        (conj (g x) * conj (fderiv ℂ (f i) x v) + conj (fderiv ℂ g x v) * conj (f i x)) *
          (g x * fderiv ℂ (f i) x w + fderiv ℂ g x w * f i x) =
        ((‖g x‖ ^ 2 : ℝ) : ℂ) * (conj (fderiv ℂ (f i) x v) * fderiv ℂ (f i) x w) +
        conj (g x) * fderiv ℂ g x w * (f i x * conj (fderiv ℂ (f i) x v)) +
        conj (fderiv ℂ g x v) * g x * (conj (f i x) * fderiv ℂ (f i) x w) +
        conj (fderiv ℂ g x v) * fderiv ℂ g x w * (conj (f i x) * f i x) := by rw [hgg]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hS_eq]; rfl
  have hg_ne : (‖g x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hgx).ne'
  have hS_ne : (sectionNormSqSum f x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [hsum1, hsum2, hsum3]
  have hgg' : ((‖g x‖ : ℂ) ^ 2) = g x * conj (g x) := by
    simpa [Complex.ofReal_pow] using hgg
  have hgg4 : ((‖g x‖ : ℂ) ^ 4) = g x ^ 2 * conj (g x) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hgg']; ring
  dsimp only [S]
  push_cast; field_simp [hg_ne, hS_ne, hpi_ne]; rw [hgg4, hgg']; ring

/-- **Exact Tian–Bergman curvature identity**: if `B(z) = (∑ i, ‖f_i(z)‖²) * exp (-k * φ(z))` near
`x` (`k ≥ 1`, `φ` real `C²` at `x`, `f_i` holomorphic `C²` at `x`, `0 < ∑ i, ‖f_i(x)‖²`), then
`k⁻¹ • Φ_k* ω_FS(x) = c₁(L, h)(x) + k⁻¹ • c₁(log ∘ B)(x)`. -/
theorem scaledFubiniStudyForm_eq_chernCurvatureForm_add {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : 1 ≤ k) {f : ι → V → ℂ} {φ B : V → ℝ} {x : V}
    (hf : ∀ i : ι, ContDiffAt ℂ 2 (f i) x) (hφ : ContDiffAt ℝ 2 φ x)
    (hpos : 0 < sectionNormSqSum f x)
    (hB : B =ᶠ[𝓝 x] fun z ↦ sectionNormSqSum f z * Real.exp (-(k : ℝ) * φ z)) :
    scaledFubiniStudyForm k f x =
      chernCurvatureForm φ x + ((k : ℝ)⁻¹ : ℂ) • chernCurvatureForm (Real.log ∘ B) x := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkC_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
  have hS_cd : ContDiffAt ℝ 2 (sectionNormSqSum f) x := contDiffAt_sectionNormSqSum hf
  have hB_pos : ∀ᶠ z in 𝓝 x, 0 < sectionNormSqSum f z :=
    hS_cd.continuousAt.eventually (lt_mem_nhds hpos)
  have hlog_ev : fubiniStudyPullbackPotential f =ᶠ[𝓝 x]
      ((k : ℝ) • φ) + (Real.log ∘ B) := by
    filter_upwards [hB, hB_pos] with z hBz hSz
    simp only [fubiniStudyPullbackPotential, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, hBz, Real.log_mul hSz.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlogB_cd : ContDiffAt ℝ 2 (Real.log ∘ B) x := by
    have h1 : ContDiffAt ℝ 2 (fun z ↦ Real.log (sectionNormSqSum f z) - (k : ℝ) * φ z) x :=
      ((Real.contDiffAt_log.mpr hpos.ne').comp x hS_cd).sub (contDiffAt_const.mul hφ)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hB, hB_pos] with z hBz hSz
    simp only [Function.comp_apply, hBz, Real.log_mul hSz.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hkφ : ContDiffAt ℝ 2 ((k : ℝ) • φ) x := hφ.const_smul (k : ℝ)
  rw [scaledFubiniStudyForm, fubiniStudyPullbackForm,
    chernCurvatureForm_congr_of_eventuallyEq hlog_ev,
    chernCurvatureForm_add hkφ hlogB_cd, chernCurvatureForm_smul,
    smul_add, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hk_ne,
    Complex.ofReal_one, one_smul]

/-- **Orthonormal-basis Tian–Bergman curvature identity** directly unifying Module 1's
`bergmanKernel` and `bergmanKernelOnBasis` with the rescaled Fubini–Study pullback metric. -/
theorem scaledFubiniStudyForm_eq_of_orthonormalBasis {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (ev : V → H →ₗ[ℂ] ℂ) {k : ℕ} (hk : 1 ≤ k)
    {φ : V → ℝ} {x : V} (hf : ∀ i : ι, ContDiffAt ℂ 2 (fun z ↦ ev z (b i)) x)
    (hφ : ContDiffAt ℝ 2 φ x) (hev : ev x ≠ 0) :
    scaledFubiniStudyForm k (fun i z ↦ ev z (b i)) x =
      chernCurvatureForm φ x +
        ((k : ℝ)⁻¹ : ℂ) • chernCurvatureForm
          (Real.log ∘ fun z ↦ bergmanKernel (ev z) (Real.exp (-(k : ℝ) * φ z))) x := by
  have hB_eq : (fun z ↦ bergmanKernel (ev z) (Real.exp (-(k : ℝ) * φ z))) =
      fun z ↦ sectionNormSqSum (fun i w ↦ ev w (b i)) z * Real.exp (-(k : ℝ) * φ z) :=
    funext fun z ↦ bergmanKernel_eq_sum_mul b (ev z) (Real.exp (-(k : ℝ) * φ z))
  have hpos : 0 < sectionNormSqSum (fun i z ↦ ev z (b i)) x := by
    have hkp : 0 < bergmanKernel (ev x) (Real.exp (-(k : ℝ) * φ x)) :=
      (bergmanKernel_pos_iff (ev x) (Real.exp_pos _).le).mpr ⟨hev, Real.exp_pos _⟩
    rw [congrFun hB_eq x] at hkp
    exact pos_of_mul_pos_left hkp (Real.exp_pos _).le
  exact scaledFubiniStudyForm_eq_chernCurvatureForm_add hk hf hφ hpos
    (Eventually.of_forall fun z ↦ congrFun hB_eq z)

end CurvatureAndFubiniStudy

/-! ### Section 2. $C^2$ Bounds on $\log B_k$ and Tian's Curvature Convergence Theorem -/

section TianConvergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Scaling invariance: multiplying a positive density `g` by a positive constant `c` does not
change `chernCurvatureForm (Real.log ∘ g) x`. -/
theorem chernCurvatureForm_log_const_mul {g : V → ℝ} {x : V} {c : ℝ} (hc : 0 < c)
    (hg : ContDiffAt ℝ 2 g x) (hgx : 0 < g x) :
    chernCurvatureForm (fun z ↦ Real.log (c * g z)) x =
      chernCurvatureForm (Real.log ∘ g) x := by
  have hpos : ∀ᶠ z in 𝓝 x, 0 < g z := hg.continuousAt.eventually (lt_mem_nhds hgx)
  have hev : (fun z ↦ Real.log (c * g z)) =ᶠ[𝓝 x] fun z ↦ Real.log c + (Real.log ∘ g) z := by
    filter_upwards [hpos] with z hz
    simp only [Function.comp_apply, Real.log_mul hc.ne' hz.ne']
  rw [chernCurvatureForm_congr_of_eventuallyEq hev,
    chernCurvatureForm_const_add ((Real.contDiffAt_log.mpr hgx.ne').comp x hg)]

/-- First Fréchet derivative of `Real.log ∘ g`: `D(log ∘ g)(x) = (g x)⁻¹ • Dg(x)`. -/
theorem fderiv_log_comp {g : V → ℝ} {x : V} (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    fderiv ℝ (Real.log ∘ g) x = (g x)⁻¹ • fderiv ℝ g x := by
  have h := (Real.hasDerivAt_log hgx).comp_hasFDerivAt x hg.hasFDerivAt
  rw [h.fderiv]

/-- Explicit $C^1$ operator-norm bound for `Real.log ∘ g`:
if `0 < m ≤ g x` and `‖Dg(x)‖ ≤ M₁`, then `‖D(log ∘ g)(x)‖ ≤ M₁ / m`. -/
theorem norm_fderiv_log_comp_le {g : V → ℝ} {x : V} {m M₁ : ℝ}
    (hg : DifferentiableAt ℝ g x) (hm : 0 < m) (hgm : m ≤ g x)
    (hM₁ : ‖fderiv ℝ g x‖ ≤ M₁) :
    ‖fderiv ℝ (Real.log ∘ g) x‖ ≤ M₁ / m := by
  have hgx : 0 < g x := lt_of_lt_of_le hm hgm
  rw [fderiv_log_comp hg hgx.ne', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgx.le),
    div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hm hgm) hM₁ (norm_nonneg _) (inv_nonneg.mpr hm.le)

/-- Second Fréchet derivative of `Real.log ∘ g`:
`D²(log ∘ g)(x)(v, w) = (g x)⁻¹ * D²g(x)(v, w) - (g x)⁻² * (Dg(x) v * Dg(x) w)`. -/
theorem fderiv_fderiv_log_comp_apply {g : V → ℝ} {x : V}
    (hg : ContDiffAt ℝ 2 g x) (hgx : g x ≠ 0) (v w : V) :
    fderiv ℝ (fderiv ℝ (Real.log ∘ g)) x v w =
      (g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v w -
        ((g x) ^ 2)⁻¹ * (fderiv ℝ g x v * fderiv ℝ g x w) := by
  rw [TauCeti.fderiv_fderiv_scalar_comp_apply (Real.contDiffAt_log.mpr hgx) hg v w,
    deriv_log_eq_inv hgx, iteratedDeriv_two_log_eq hgx, smul_eq_mul, smul_eq_mul]; ring

/-- Explicit $C^2$ operator-norm bound for `Real.log ∘ g`:
if `0 < m ≤ g x`, `‖Dg(x)‖ ≤ M₁`, `‖D²g(x)‖ ≤ M₂`, then
`‖D²(log ∘ g)(x)‖ ≤ M₂ / m + M₁² / m²`. -/
theorem norm_fderiv_fderiv_log_comp_le {g : V → ℝ} {x : V} {m M₁ M₂ : ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hm : 0 < m) (hgm : m ≤ g x)
    (hM₁ : ‖fderiv ℝ g x‖ ≤ M₁) (hM₂ : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M₂) :
    ‖fderiv ℝ (fderiv ℝ (Real.log ∘ g)) x‖ ≤ M₂ / m + M₁ ^ 2 / m ^ 2 := by
  have hgx : 0 < g x := lt_of_lt_of_le hm hgm
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans hM₁
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [fderiv_fderiv_log_comp_apply hg hgx.ne' v w, Real.norm_eq_abs]
  have h1 : |(g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v w| ≤ (M₂ / m) * ‖v‖ * ‖w‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hgx)]
    have hb : |fderiv ℝ (fderiv ℝ g) x v w| ≤ M₂ * ‖v‖ * ‖w‖ :=
      ((fderiv ℝ (fderiv ℝ g) x).le_opNorm₂ v w).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM₂ (norm_nonneg v)) (norm_nonneg w))
    calc (g x)⁻¹ * |fderiv ℝ (fderiv ℝ g) x v w|
        ≤ m⁻¹ * (M₂ * ‖v‖ * ‖w‖) :=
          mul_le_mul (inv_anti₀ hm hgm) hb (abs_nonneg _) (inv_nonneg.mpr hm.le)
      _ = (M₂ / m) * ‖v‖ * ‖w‖ := by ring
  have h2 : |((g x) ^ 2)⁻¹ * (fderiv ℝ g x v * fderiv ℝ g x w)| ≤
      (M₁ ^ 2 / m ^ 2) * ‖v‖ * ‖w‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hgx)), abs_mul]
    have hv : |fderiv ℝ g x v| ≤ M₁ * ‖v‖ :=
      ((fderiv ℝ g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hM₁ (norm_nonneg v))
    have hw : |fderiv ℝ g x w| ≤ M₁ * ‖w‖ :=
      ((fderiv ℝ g x).le_opNorm w).trans (mul_le_mul_of_nonneg_right hM₁ (norm_nonneg w))
    have hprod : |fderiv ℝ g x v| * |fderiv ℝ g x w| ≤ M₁ ^ 2 * ‖v‖ * ‖w‖ :=
      (mul_le_mul hv hw (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hinv : ((g x) ^ 2)⁻¹ ≤ (m ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le hgm 2)
    calc ((g x) ^ 2)⁻¹ * (|fderiv ℝ g x v| * |fderiv ℝ g x w|)
        ≤ (m ^ 2)⁻¹ * (M₁ ^ 2 * ‖v‖ * ‖w‖) :=
          mul_le_mul hinv hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = (M₁ ^ 2 / m ^ 2) * ‖v‖ * ‖w‖ := by ring
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Explicit diagonal curvature error bound for `chernCurvatureForm (Real.log ∘ g) x`:
`|Re (c₁(log ∘ g)(x)(v, v))| ≤ (4π)⁻¹ * (M₂ / m + M₁² / m²) * ‖v‖²`. -/
theorem abs_re_chernCurvatureForm_log_comp_le {g : V → ℝ} {x : V} {m M₁ M₂ : ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hm : 0 < m) (hgm : m ≤ g x)
    (hM₁ : ‖fderiv ℝ g x‖ ≤ M₁) (hM₂ : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M₂) (v : V) :
    |(chernCurvatureForm (Real.log ∘ g) x v v).re| ≤
      (4 * Real.pi)⁻¹ * (M₂ / m + M₁ ^ 2 / m ^ 2) * ‖v‖ ^ 2 := by
  rw [re_chernCurvatureForm_apply, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  have hlevi : |(TauCeti.leviForm (Real.log ∘ g) x v v).re| ≤
      ‖fderiv ℝ (fderiv ℝ (Real.log ∘ g)) x‖ * ‖v‖ ^ 2 / 2 := by
    simpa [TauCeti.leviForm_def] using
      ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le
        (fderiv ℝ (fderiv ℝ (Real.log ∘ g)) x) v
  have hlog2 := norm_fderiv_fderiv_log_comp_le hg hm hgm hM₁ hM₂
  have hstep : |(TauCeti.leviForm (Real.log ∘ g) x v v).re| ≤
      (M₂ / m + M₁ ^ 2 / m ^ 2) * ‖v‖ ^ 2 / 2 :=
    hlevi.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlog2 (sq_nonneg ‖v‖)) zero_le_two)
  exact (mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by ring)

/-- **Tian's pointwise $O(1 / k)$ $C^2$ curvature and Hessian error bound**:
if `B_k(z) = (∑ i, ‖f_i(z)‖²) exp (-k φ(z)) = c * g(z)` near `x` with `c > 0`, `0 < m ≤ g x`,
`‖Dg(x)‖ ≤ M₁`, `‖D²g(x)‖ ≤ M₂`, then:
1. `‖k⁻¹ • D²(ψ_{FS,k})(x) - D²φ(x)‖ ≤ (M₂ / m + M₁² / m²) / k`, and
2. `|Re (k⁻¹ Φ_k* ω_FS(x)(v, v)) - Re (c₁(L, h)(x)(v, v))| ≤ (4π k)⁻¹ (M₂ / m + M₁² / m²) ‖v‖²`. -/
theorem tian_curvature_error_bound_at {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : 1 ≤ k) {f : ι → V → ℂ} {φ g : V → ℝ} {x : V} {c m M₁ M₂ : ℝ}
    (hc : 0 < c) (hm : 0 < m)
    (hf : ∀ i : ι, ContDiffAt ℂ 2 (f i) x) (hφ : ContDiffAt ℝ 2 φ x)
    (hg : ContDiffAt ℝ 2 g x) (hgm : m ≤ g x)
    (hM₁ : ‖fderiv ℝ g x‖ ≤ M₁) (hM₂ : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M₂)
    (hB : (fun z ↦ c * g z) =ᶠ[𝓝 x] fun z ↦ sectionNormSqSum f z * Real.exp (-(k : ℝ) * φ z)) :
    ‖(k : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fubiniStudyPullbackPotential f)) x -
        fderiv ℝ (fderiv ℝ φ) x‖ ≤ (M₂ / m + M₁ ^ 2 / m ^ 2) / (k : ℝ) ∧
      ∀ v : V, |(scaledFubiniStudyForm k f x v v).re - (chernCurvatureForm φ x v v).re| ≤
        (4 * Real.pi * (k : ℝ))⁻¹ * (M₂ / m + M₁ ^ 2 / m ^ 2) * ‖v‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hgx : 0 < g x := lt_of_lt_of_le hm hgm
  have hS_pos : 0 < sectionNormSqSum f x := by
    have h1 : c * g x = sectionNormSqSum f x * Real.exp (-(k : ℝ) * φ x) := hB.self_of_nhds
    exact pos_of_mul_pos_left (h1 ▸ mul_pos hc hgx) (Real.exp_pos _).le
  have hS_cd : ContDiffAt ℝ 2 (sectionNormSqSum f) x := contDiffAt_sectionNormSqSum hf
  have hlogg_cd : ContDiffAt ℝ 2 (Real.log ∘ g) x := (Real.contDiffAt_log.mpr hgx.ne').comp x hg
  have hpot_ev : fubiniStudyPullbackPotential f =ᶠ[𝓝 x]
      fun z ↦ (k : ℝ) * φ z + (Real.log c + (Real.log ∘ g) z) := by
    filter_upwards [hB, hS_cd.continuousAt.eventually (lt_mem_nhds hS_pos),
      hg.continuousAt.eventually (lt_mem_nhds hgx)] with z hBz hSz hgz
    have hlog := congrArg Real.log hBz
    rw [Real.log_mul hc.ne' hgz.ne', Real.log_mul hSz.ne' (Real.exp_pos _).ne',
      Real.log_exp] at hlog
    dsimp only [fubiniStudyPullbackPotential, Function.comp_apply]; linarith
  have hhess : (k : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fubiniStudyPullbackPotential f)) x -
      fderiv ℝ (fderiv ℝ φ) x = (k : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (Real.log ∘ g)) x := by
    have hfd2 : fderiv ℝ (fderiv ℝ (fubiniStudyPullbackPotential f)) x =
        (k : ℝ) • fderiv ℝ (fderiv ℝ φ) x + fderiv ℝ (fderiv ℝ (Real.log ∘ g)) x := by
      rw [hpot_ev.fderiv.fderiv_eq]
      have h1 : (fun z ↦ (k : ℝ) * φ z + (Real.log c + (Real.log ∘ g) z)) =
          ((k : ℝ) • φ) + ((fun _ ↦ Real.log c) + (Real.log ∘ g)) := rfl
      have hkφ : ContDiffAt ℝ 2 ((k : ℝ) • φ) x := hφ.const_smul (k : ℝ)
      have hcg : ContDiffAt ℝ 2 ((fun _ : V ↦ Real.log c) + (Real.log ∘ g)) x :=
        contDiffAt_const.add hlogg_cd
      have hadd1 :
          fderiv ℝ (fderiv ℝ (((k : ℝ) • φ) + ((fun _ ↦ Real.log c) + (Real.log ∘ g)))) x =
          fderiv ℝ (fderiv ℝ ((k : ℝ) • φ)) x +
            fderiv ℝ (fderiv ℝ ((fun _ ↦ Real.log c) + (Real.log ∘ g))) x := by
        ext v w
        simpa [iteratedFDeriv_two_apply] using
          congr($(iteratedFDeriv_add_apply (i := 2) hkφ hcg) ![v, w])
      have hadd2 : fderiv ℝ (fderiv ℝ ((fun _ : V ↦ Real.log c) + (Real.log ∘ g))) x =
          fderiv ℝ (fderiv ℝ (Real.log ∘ g)) x := by
        ext v w
        have h2 : fderiv ℝ (fderiv ℝ (fun _ : V ↦ Real.log c)) x = 0 := by
          have : fderiv ℝ (fun _ : V ↦ Real.log c) = fun _ ↦ 0 :=
            funext fun _ ↦ fderiv_const_apply _
          rw [this, fderiv_const_apply]
        simpa [iteratedFDeriv_two_apply, h2] using
          congr($(iteratedFDeriv_add_apply (i := 2)
            (contDiffAt_const (c := Real.log c)) hlogg_cd) ![v, w])
      rw [h1, hadd1, hadd2, TauCeti.fderiv_fderiv_const_smul]
    rw [hfd2, smul_add, smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul, add_sub_cancel_left]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [hhess, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_log_comp_le hg hm hgm hM₁ hM₂)
      (inv_nonneg.mpr hk_pos.le)
  · have hcurv := scaledFubiniStudyForm_eq_chernCurvatureForm_add hk hf hφ hS_pos hB
    have hlogc : chernCurvatureForm (Real.log ∘ fun z ↦ c * g z) x =
        chernCurvatureForm (Real.log ∘ g) x := chernCurvatureForm_log_const_mul hc hg hgx
    rw [hcurv, hlogc]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
      add_sub_cancel_left, ← Complex.ofReal_inv, Complex.re_ofReal_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hk_pos)]
    exact (mul_le_mul_of_nonneg_left
      (abs_re_chernCurvatureForm_log_comp_le hg hm hgm hM₁ hM₂ v)
      (inv_nonneg.mpr hk_pos.le)).trans_eq (by ring)

/-- **Tian's uniform $O(1 / k)$ $C^2$ curvature convergence theorem** on a set `K`:
for normalized Bergman densities `g_k` with uniform $C^0$ lower bound `m > 0` and uniform
$C^1, C^2$ bounds `M₁, M₂` on `K`, both the Hessian and curvature errors are bounded uniformly
by `O(1 / k)` across `K`. -/
theorem tian_curvature_uniform_bound {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (f : ∀ k, ι k → V → ℂ) (φ : V → ℝ) (g : ℕ → V → ℝ) (c : ℕ → ℝ) (K : Set V)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {m M₁ M₂ : ℝ} (hm : 0 < m)
    (hc : ∀ k, k₀ ≤ k → 0 < c k)
    (hf : ∀ k, k₀ ≤ k → ∀ x ∈ K, ∀ i : ι k, ContDiffAt ℂ 2 (f k i) x)
    (hφ : ∀ x ∈ K, ContDiffAt ℝ 2 φ x)
    (hg : ∀ k, k₀ ≤ k → ∀ x ∈ K, ContDiffAt ℝ 2 (g k) x)
    (hgm : ∀ k, k₀ ≤ k → ∀ x ∈ K, m ≤ g k x)
    (hM₁ : ∀ k, k₀ ≤ k → ∀ x ∈ K, ‖fderiv ℝ (g k) x‖ ≤ M₁)
    (hM₂ : ∀ k, k₀ ≤ k → ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (g k)) x‖ ≤ M₂)
    (hB : ∀ k, k₀ ≤ k → ∀ x ∈ K,
      (fun z ↦ c k * g k z) =ᶠ[𝓝 x] fun z ↦ sectionNormSqSum (f k) z * Real.exp (-(k : ℝ) * φ z)) :
    ∀ k, k₀ ≤ k → ∀ x ∈ K,
      ‖(k : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fubiniStudyPullbackPotential (f k))) x -
          fderiv ℝ (fderiv ℝ φ) x‖ ≤ (M₂ / m + M₁ ^ 2 / m ^ 2) / (k : ℝ) ∧
        ∀ v : V, |(scaledFubiniStudyForm k (f k) x v v).re - (chernCurvatureForm φ x v v).re| ≤
          (4 * Real.pi * (k : ℝ))⁻¹ * (M₂ / m + M₁ ^ 2 / m ^ 2) * ‖v‖ ^ 2 :=
  fun k hk x hx ↦ tian_curvature_error_bound_at (le_trans hk₀ hk) (hc k hk) hm
    (hf k hk x hx) (hφ x hx) (hg k hk x hx) (hgm k hk x hx) (hM₁ k hk x hx) (hM₂ k hk x hx)
    (hB k hk x hx)

/-- **Big-O and limit form of Tian's $C^2$ curvature convergence theorem**:
for any fixed `x ∈ K` and `v : V`, `Re (k⁻¹ Φ_k* ω_FS(x)(v, v)) - Re (c₁(L, h)(x)(v, v)) = O(1/k)`
and converges to `0` as `k → ∞` (likewise for the full real Hessian operator norm). -/
theorem tian_curvature_isBigO_and_tendsto {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (f : ∀ k, ι k → V → ℂ) (φ : V → ℝ) (g : ℕ → V → ℝ) (c : ℕ → ℝ) (x : V)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {m M₁ M₂ : ℝ} (hm : 0 < m)
    (hc : ∀ k, k₀ ≤ k → 0 < c k)
    (hf : ∀ k, k₀ ≤ k → ∀ i : ι k, ContDiffAt ℂ 2 (f k i) x) (hφ : ContDiffAt ℝ 2 φ x)
    (hg : ∀ k, k₀ ≤ k → ContDiffAt ℝ 2 (g k) x)
    (hgm : ∀ k, k₀ ≤ k → m ≤ g k x)
    (hM₁ : ∀ k, k₀ ≤ k → ‖fderiv ℝ (g k) x‖ ≤ M₁)
    (hM₂ : ∀ k, k₀ ≤ k → ‖fderiv ℝ (fderiv ℝ (g k)) x‖ ≤ M₂)
    (hB : ∀ k, k₀ ≤ k →
      (fun z ↦ c k * g k z) =ᶠ[𝓝 x] fun z ↦ sectionNormSqSum (f k) z * Real.exp (-(k : ℝ) * φ z)) :
    ((fun k : ℕ ↦ (k : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fubiniStudyPullbackPotential (f k))) x -
        fderiv ℝ (fderiv ℝ φ) x) =O[atTop] fun k : ℕ ↦ ((k : ℝ)⁻¹)) ∧
      ∀ v : V,
        ((fun k : ℕ ↦ (scaledFubiniStudyForm k (f k) x v v).re - (chernCurvatureForm φ x v v).re)
          =O[atTop] fun k : ℕ ↦ ((k : ℝ)⁻¹)) ∧
        Tendsto (fun k : ℕ ↦ (scaledFubiniStudyForm k (f k) x v v).re) atTop
          (𝓝 (chernCurvatureForm φ x v v).re) := by
  have hbound (k : ℕ) (hk : k₀ ≤ k) := tian_curvature_error_bound_at (le_trans hk₀ hk) (hc k hk) hm
    (hf k hk) hφ (hg k hk) (hgm k hk) (hM₁ k hk) (hM₂ k hk) (hB k hk)
  refine ⟨?_, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨M₂ / m + M₁ ^ 2 / m ^ 2, eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)), ← div_eq_mul_inv]
    exact (hbound k hk).1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(4 * Real.pi)⁻¹ * (M₂ / m + M₁ ^ 2 / m ^ 2) * ‖v‖ ^ 2,
      eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
    exact ((hbound k hk).2 v).trans_eq (by ring)
  · have hzero : Tendsto (fun k : ℕ ↦ (scaledFubiniStudyForm k (f k) x v v).re -
        (chernCurvatureForm φ x v v).re) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((tendsto_const_nhds (x := (4 * Real.pi)⁻¹ * (M₂ / m + M₁ ^ 2 / m ^ 2) * ‖v‖ ^ 2)).div_atTop
          tendsto_natCast_atTop_atTop))
      filter_upwards [eventually_ge_atTop k₀] with k hk
      rw [Real.norm_eq_abs]
      exact ((hbound k hk).2 v).trans_eq (by ring)
    simpa using hzero.add_const (chernCurvatureForm φ x v v).re

/-- **Refined Zelditch $O(1 / k^2)$ curvature convergence**: when the normalized Bergman density
`g_k = (π^d / k^d) B_k` satisfies `m ≤ g_k(x)` and `‖Dg_k(x)‖ ≤ C₁ / k`, `‖D²g_k(x)‖ ≤ C₂ / k`
(as in Zelditch's $C^\infty$ expansion `g_k = 1 + a₁ / k + ...`), the curvature error improves to
`O(1 / k²)`. -/
theorem zelditch_curvature_refined_bound {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : 1 ≤ k) {f : ι → V → ℂ} {φ g : V → ℝ} {x : V} {c m C₁ C₂ : ℝ}
    (hc : 0 < c) (hm : 0 < m)
    (hf : ∀ i : ι, ContDiffAt ℂ 2 (f i) x) (hφ : ContDiffAt ℝ 2 φ x)
    (hg : ContDiffAt ℝ 2 g x) (hgm : m ≤ g x)
    (hC₁ : ‖fderiv ℝ g x‖ ≤ C₁ / (k : ℝ)) (hC₂ : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C₂ / (k : ℝ))
    (hB : (fun z ↦ c * g z) =ᶠ[𝓝 x] fun z ↦ sectionNormSqSum f z * Real.exp (-(k : ℝ) * φ z))
    (v : V) :
    |(scaledFubiniStudyForm k f x v v).re - (chernCurvatureForm φ x v v).re| ≤
      (4 * Real.pi * (k : ℝ) ^ 2)⁻¹ * (C₂ / m + C₁ ^ 2 / m ^ 2) * ‖v‖ ^ 2 := by
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge1
  have h1 := (tian_curvature_error_bound_at hk hc hm hf hφ hg hgm hC₁ hC₂ hB).2 v
  have hC₁_sq : (C₁ / (k : ℝ)) ^ 2 / m ^ 2 ≤ (C₁ ^ 2 / m ^ 2) / (k : ℝ) := by
    rw [div_pow, div_div, show (C₁ ^ 2 / m ^ 2) / (k : ℝ) = C₁ ^ 2 / ((k : ℝ) * m ^ 2) by ring]
    have hle : (k : ℝ) * m ^ 2 ≤ (k : ℝ) ^ 2 * m ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg m)
    exact div_le_div_of_nonneg_left (sq_nonneg C₁) (mul_pos hk_pos (sq_pos_of_pos hm)) hle
  have hcomb : (C₂ / (k : ℝ)) / m + (C₁ / (k : ℝ)) ^ 2 / m ^ 2 ≤
      (C₂ / m + C₁ ^ 2 / m ^ 2) / (k : ℝ) := by
    rw [show (C₂ / (k : ℝ)) / m = (C₂ / m) / (k : ℝ) by ring, add_div]; linarith
  exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb
    (inv_nonneg.mpr (by positivity))) (sq_nonneg ‖v‖)).trans_eq (by
      rw [sq]; field_simp [Real.pi_pos.ne', hk_pos.ne']))

end TianConvergence

/-! ### Section 3. Uniform Ellipticity and Uniform Metric & Potential Distortion Bounds -/

section UniformDistortion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Uniform ellipticity on compact sets**: for a strictly positive smooth potential `φ` on a
compact subset `K` of a finite-dimensional complex space `V`, there exist `0 < λ_min ≤ Λ_max`
such that `λ_min ‖v‖² ≤ Re (c₁(φ)(x)(v, v)) ≤ Λ_max ‖v‖²` for all `x ∈ K` and `v : V`. -/
theorem exists_uniform_ellipticity_on_compact [FiniteDimensional ℂ V]
    {φ : V → ℝ} {K : Set V} (hK : IsCompact K)
    (hD2 : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ φ) x) K)
    (hpos : ∀ x ∈ K, ∀ v : V, v ≠ 0 → 0 < (chernCurvatureForm φ x v v).re) :
    ∃ lmin lmax : ℝ, 0 < lmin ∧ lmin ≤ lmax ∧
      ∀ x ∈ K, ∀ v : V,
        lmin * ‖v‖ ^ 2 ≤ (chernCurvatureForm φ x v v).re ∧
        (chernCurvatureForm φ x v v).re ≤ lmax * ‖v‖ ^ 2 := by
  have hlevi_pos : ∀ x ∈ K, ∀ v : V, v ≠ 0 →
      0 < (((fderiv ℝ (fderiv ℝ φ) x).toBilinForm).leviForm v v).re := fun x hx v hv ↦ by
    have h := hpos x hx v hv
    rw [re_chernCurvatureForm_apply, TauCeti.leviForm_def] at h
    exact pos_of_mul_pos_right h (inv_nonneg.mpr Real.two_pi_pos.le)
  obtain ⟨c, hc_pos, hc_lb⟩ := hK.exists_pos_mul_sq_norm_le_re_leviForm hD2 hlevi_pos
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hD2
  refine ⟨(2 * Real.pi)⁻¹ * c, max ((2 * Real.pi)⁻¹ * c) ((4 * Real.pi)⁻¹ * max M 0),
    mul_pos (inv_pos.mpr Real.two_pi_pos) hc_pos, le_max_left _ _, fun x hx v ↦ ⟨?_, ?_⟩⟩
  · rw [re_chernCurvatureForm_apply, TauCeti.leviForm_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc_lb x hx v) (inv_nonneg.mpr Real.two_pi_pos.le)
  · have hub : (chernCurvatureForm φ x v v).re ≤ ((4 * Real.pi)⁻¹ * max M 0) * ‖v‖ ^ 2 := by
      rw [re_chernCurvatureForm_apply]
      have h1 := (le_abs_self _).trans
        (ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le
          (fderiv ℝ (fderiv ℝ φ) x) v)
      have h2 : ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ max M 0 := (hM x hx).trans (le_max_left _ _)
      have h3 : (TauCeti.leviForm φ x v v).re ≤ max M 0 * ‖v‖ ^ 2 / 2 := by
        rw [TauCeti.leviForm_def]
        exact h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v‖)) zero_le_two)
      exact (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by ring)
    exact hub.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖v‖))

/-- **Uniform multiplicative distortion (quasi-isometry) between Fubini–Study and smooth positive
metrics**: if `λ_min ‖v‖² ≤ Re (c₁(φ)(x)(v, v))` and
`|Re (k⁻¹ Φ_k* ω_FS(x)(v, v)) - Re (c₁(φ)(x)(v, v))| ≤ (A / k) ‖v‖²`, then
`(1 - A / (λ_min k)) c₁(φ) ≤ k⁻¹ Φ_k* ω_FS ≤ (1 + A / (λ_min k)) c₁(φ)`. -/
theorem fubiniStudy_metric_distortion_bounds {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : 1 ≤ k) {f : ι → V → ℂ} {φ : V → ℝ} {x v : V} {lmin A : ℝ}
    (hlmin : 0 < lmin) (hA : 0 ≤ A)
    (hellip : lmin * ‖v‖ ^ 2 ≤ (chernCurvatureForm φ x v v).re)
    (herr : |(scaledFubiniStudyForm k f x v v).re - (chernCurvatureForm φ x v v).re| ≤
      (A / (k : ℝ)) * ‖v‖ ^ 2) :
    (1 - A / (lmin * (k : ℝ))) * (chernCurvatureForm φ x v v).re ≤
        (scaledFubiniStudyForm k f x v v).re ∧
      (scaledFubiniStudyForm k f x v v).re ≤
        (1 + A / (lmin * (k : ℝ))) * (chernCurvatureForm φ x v v).re := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hv_le : ‖v‖ ^ 2 ≤ lmin⁻¹ * (chernCurvatureForm φ x v v).re := by
    rw [inv_mul_eq_div, le_div_iff₀ hlmin]; linarith
  have hrel : |(scaledFubiniStudyForm k f x v v).re - (chernCurvatureForm φ x v v).re| ≤
      (A / (lmin * (k : ℝ))) * (chernCurvatureForm φ x v v).re :=
    herr.trans ((mul_le_mul_of_nonneg_left hv_le (div_nonneg hA hk_pos.le)).trans_eq (by
      field_simp [hlmin.ne', hk_pos.ne']))
  have habs := abs_le.mp hrel
  exact ⟨by linarith, by linarith⟩

/-- **Eventual strict positivity (Kodaira embedding metric positivity)**:
whenever `k > A / λ_min`, the rescaled pulled-back Fubini–Study form is strictly positive at
every nonzero tangent vector `v ≠ 0`. -/
theorem re_scaledFubiniStudyForm_pos_of_large_k {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : 1 ≤ k) {f : ι → V → ℂ} {φ : V → ℝ} {x v : V} {lmin A : ℝ}
    (hlmin : 0 < lmin) (hA : 0 ≤ A) (hv : v ≠ 0) (hk_gt : A / lmin < (k : ℝ))
    (hellip : lmin * ‖v‖ ^ 2 ≤ (chernCurvatureForm φ x v v).re)
    (herr : |(scaledFubiniStudyForm k f x v v).re - (chernCurvatureForm φ x v v).re| ≤
      (A / (k : ℝ)) * ‖v‖ ^ 2) :
    0 < (scaledFubiniStudyForm k f x v v).re := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 := (fubiniStudy_metric_distortion_bounds hk hlmin hA hellip herr).1
  have hfac : 0 < 1 - A / (lmin * (k : ℝ)) := by
    rw [sub_pos, div_lt_one (mul_pos hlmin hk_pos)]
    exact (div_lt_iff₀ hlmin).mp hk_gt |>.trans_eq (mul_comm _ _)
  have hφ_pos : 0 < (chernCurvatureForm φ x v v).re :=
    lt_of_lt_of_le (mul_pos hlmin (sq_pos_of_pos (norm_pos_iff.mpr hv))) hellip
  exact lt_of_lt_of_le (mul_pos hfac hφ_pos) h1

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- **Uniform $C^0$ potential distortion bound** from two-sided Bergman density bounds:
if `B_k = (∑ ‖f_i‖²) exp (-k φ)` satisfies `m * (k^d / π^d) ≤ B_k ≤ M * (k^d / π^d)` (`0 < m ≤ M`),
then `|k⁻¹ (ψ_{FS,k} - d log (k / π)) - φ| ≤ max |log m| |log M| / k`. -/
theorem fubiniStudy_potential_uniform_distortion {ι : Type*} [Fintype ι]
    (d : ℕ) {k : ℕ} (hk : 1 ≤ k) {f : ι → V → ℂ} {φ : V → ℝ} {x : V} {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M)
    (hlb : m * ((k : ℝ) ^ d / Real.pi ^ d) ≤
      sectionNormSqSum f x * Real.exp (-(k : ℝ) * φ x))
    (hub : sectionNormSqSum f x * Real.exp (-(k : ℝ) * φ x) ≤
      M * ((k : ℝ) ^ d / Real.pi ^ d)) :
    |(k : ℝ)⁻¹ * (fubiniStudyPullbackPotential f x - (d : ℝ) * Real.log ((k : ℝ) / Real.pi)) -
        φ x| ≤ max |Real.log m| |Real.log M| / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlead : 0 < (k : ℝ) ^ d / Real.pi ^ d := div_pos (pow_pos hk_pos d) (pow_pos Real.pi_pos d)
  have hB_pos : 0 < sectionNormSqSum f x * Real.exp (-(k : ℝ) * φ x) :=
    lt_of_lt_of_le (mul_pos hm hlead) hlb
  have hS_pos : 0 < sectionNormSqSum f x := pos_of_mul_pos_left hB_pos (Real.exp_pos _).le
  have hlog_lb : Real.log m + (d : ℝ) * Real.log ((k : ℝ) / Real.pi) ≤
      fubiniStudyPullbackPotential f x - (k : ℝ) * φ x := by
    have h := Real.log_le_log (mul_pos hm hlead) hlb
    rw [Real.log_mul hm.ne' hlead.ne', ← div_pow, Real.log_pow,
      Real.log_mul hS_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    dsimp only [fubiniStudyPullbackPotential]; linarith
  have hlog_ub : fubiniStudyPullbackPotential f x - (k : ℝ) * φ x ≤
      Real.log M + (d : ℝ) * Real.log ((k : ℝ) / Real.pi) := by
    have h := Real.log_le_log hB_pos hub
    rw [Real.log_mul hM.ne' hlead.ne', ← div_pow, Real.log_pow,
      Real.log_mul hS_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    dsimp only [fubiniStudyPullbackPotential]; linarith
  have hdiff : (k : ℝ)⁻¹ * (fubiniStudyPullbackPotential f x -
      (d : ℝ) * Real.log ((k : ℝ) / Real.pi)) - φ x =
      (fubiniStudyPullbackPotential f x - (k : ℝ) * φ x -
        (d : ℝ) * Real.log ((k : ℝ) / Real.pi)) / (k : ℝ) := by field_simp [hk_pos.ne']; ring
  rw [hdiff, abs_div, abs_of_pos hk_pos]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hk_pos.le
  · linarith [(abs_le.mp (le_max_left |Real.log m| |Real.log M|)).1, neg_abs_le (Real.log m)]
  · linarith [le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]

/-- **1-Lipschitz stability of rescaled Bergman potentials under smooth metric perturbations**
(directly applying Module 1's `bergmanKernel_le_of_norm_sq_comparison`):
if `T : H₁ ≃ₗ[ℂ] H₂` intertwines evaluation (`ev₂ (T s) = ev₁ s`) and satisfies two-sided $L^2$
distortion `exp (-k D) ‖s‖² ≤ ‖T s‖² ≤ exp (k D) ‖s‖²` (`k ≥ 1`, `ev₁ ≠ 0`), then the rescaled
Fubini–Study potentials `k⁻¹ log (bergmanKernel ev 1) = k⁻¹ ψ_{FS,k}(x)` satisfy
`|k⁻¹ log (bergmanKernel ev₂ 1) - k⁻¹ log (bergmanKernel ev₁ 1)| ≤ D`. -/
theorem scaled_log_bergmanKernel_lipschitz_of_metric_distortion
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (T : H₁ ≃ₗ[ℂ] H₂) (ev₁ : H₁ →ₗ[ℂ] ℂ) (ev₂ : H₂ →ₗ[ℂ] ℂ)
    (hev : ∀ s : H₁, ev₂ (T s) = ev₁ s) (hev₁ : ev₁ ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) {D : ℝ}
    (hlo : ∀ s : H₁, Real.exp (-(k : ℝ) * D) * ‖s‖ ^ 2 ≤ ‖T s‖ ^ 2)
    (hhi : ∀ s : H₁, ‖T s‖ ^ 2 ≤ Real.exp ((k : ℝ) * D) * ‖s‖ ^ 2) :
    |(k : ℝ)⁻¹ * Real.log (bergmanKernel ev₂ 1) - (k : ℝ)⁻¹ * Real.log (bergmanKernel ev₁ 1)| ≤
      D := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hev₂ : ev₂ ≠ 0 := fun h ↦ hev₁ (LinearMap.ext fun s ↦ by rw [← hev s, h]; rfl)
  have hB₁_pos : 0 < bergmanKernel ev₁ 1 :=
    (bergmanKernel_pos_iff ev₁ zero_le_one).mpr ⟨hev₁, one_pos⟩
  have hB₂_pos : 0 < bergmanKernel ev₂ 1 :=
    (bergmanKernel_pos_iff ev₂ zero_le_one).mpr ⟨hev₂, one_pos⟩
  have hub : bergmanKernel ev₂ 1 ≤ Real.exp ((k : ℝ) * D) * bergmanKernel ev₁ 1 := by
    have h := bergmanKernel_le_of_norm_sq_comparison T ev₁ ev₂ hev (Real.exp_pos _) zero_le_one hlo
    simpa [← Real.exp_neg, neg_mul] using h
  have hlb : bergmanKernel ev₁ 1 ≤ Real.exp ((k : ℝ) * D) * bergmanKernel ev₂ 1 := by
    have hsym : ∀ s₂ : H₂, Real.exp (-(k : ℝ) * D) * ‖s₂‖ ^ 2 ≤ ‖T.symm s₂‖ ^ 2 := fun s₂ ↦ by
      have h := hhi (T.symm s₂); rw [LinearEquiv.apply_symm_apply] at h
      have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(k : ℝ) * D)).le
      rw [← mul_assoc, ← Real.exp_add, show -(k : ℝ) * D + (k : ℝ) * D = 0 by ring,
        Real.exp_zero, one_mul] at hm
      exact hm
    have h := bergmanKernel_le_of_norm_sq_comparison T.symm ev₂ ev₁
      (fun s₂ ↦ by simpa using (hev (T.symm s₂)).symm) (Real.exp_pos _) zero_le_one hsym
    simpa [← Real.exp_neg, neg_mul] using h
  have hlog_ub : Real.log (bergmanKernel ev₂ 1) - Real.log (bergmanKernel ev₁ 1) ≤ (k : ℝ) * D := by
    have h := Real.log_le_log hB₂_pos hub
    rw [Real.log_mul (Real.exp_pos _).ne' hB₁_pos.ne', Real.log_exp] at h; linarith
  have hlog_lb :
      -((k : ℝ) * D) ≤ Real.log (bergmanKernel ev₂ 1) - Real.log (bergmanKernel ev₁ 1) := by
    have h := Real.log_le_log hB₁_pos hlb
    rw [Real.log_mul (Real.exp_pos _).ne' hB₂_pos.ne', Real.log_exp] at h; linarith
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hk_pos), ← div_eq_inv_mul,
    div_le_iff₀ hk_pos, mul_comm D]
  exact abs_le.mpr ⟨hlog_lb, hlog_ub⟩

end UniformDistortion

/-! ### Section 4. Exact Model Evaluations, Ground Witnesses, and Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- **Exact Fubini–Study curvature on any complex inner product space `E`**:
for `φ_FS(z) = log (1 + ‖z‖²)`,
`c₁(φ_FS)(z)(v, w) = (2π (1 + ‖z‖²)²)⁻¹ * ((1 + ‖z‖²) ⟪v, w⟫ - ⟪v, z⟫ ⟪z, w⟫)`. -/
theorem chernCurvatureForm_log_one_add_norm_sq_euclid
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z v w : E) :
    chernCurvatureForm (fun u : E ↦ Real.log (1 + ‖u‖ ^ 2)) z v w =
      ((2 * Real.pi * (1 + ‖z‖ ^ 2) ^ 2 : ℝ)⁻¹ : ℂ) *
        (((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * inner ℂ v w - inner ℂ v z * inner ℂ z w) := by
  set f : E → ℝ := fun u ↦ 1 + ‖u‖ ^ 2
  have hf_cd : ContDiffAt ℝ 2 f z := contDiffAt_const.add (contDiff_norm_sq ℂ).contDiffAt
  have hf_pos : 0 < f z := by dsimp only [f]; positivity
  have hlevi_f : TauCeti.leviForm f z v w = inner ℂ v w := by
    have hadd : f = (fun _ : E ↦ (1 : ℝ)) + fun u : E ↦ ‖u‖ ^ 2 := rfl
    rw [hadd, TauCeti.leviForm_add contDiffAt_const (contDiff_norm_sq ℂ).contDiffAt,
      show TauCeti.leviForm (fun _ : E ↦ (1 : ℝ)) z = 0 from
        TauCeti.leviForm_re_eq_zero (g := fun _ : E ↦ (1 : ℂ)) contDiffAt_const,
      zero_add, TauCeti.leviForm_norm_sq]; rfl
  have hfd_f (u : E) : fderiv ℝ f z u = 2 * (inner ℂ z u).re := by
    let := InnerProductSpace.complexToReal (G := E)
    have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ z) z := by
      simpa using (hasFDerivAt_id z).norm_sq
    have h2 : HasFDerivAt f (2 • innerSL ℝ z) z := by simpa [f] using h1.const_add (1 : ℝ)
    rw [h2.fderiv]
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]; rfl
  have hext (u : E) : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f z) u = 2 * inner ℂ z u := by
    rw [StrongDual.extendRCLike_apply]
    change (fderiv ℝ f z u : ℂ) - I * (fderiv ℝ f z (I • u)) = _
    rw [hfd_f u, hfd_f (I • u), inner_smul_right]
    apply Complex.ext <;> simp
  have hcomp := TauCeti.leviForm_scalar_comp_apply (φ := Real.log) (f := f) (x := z)
    (Real.contDiffAt_log.mpr hf_pos.ne') hf_cd v w
  rw [chernCurvatureForm, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  change ((2 * Real.pi : ℝ)⁻¹ : ℂ) * TauCeti.leviForm (Real.log ∘ f) z v w = _
  rw [hcomp, deriv_log_eq_inv hf_pos.ne', iteratedDeriv_two_log_eq hf_pos.ne', hlevi_f, hext v,
    hext w, map_mul, map_ofNat, inner_conj_symm]
  have hfC : ((f z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  dsimp only [f] at hfC ⊢; push_cast; field_simp [hfC, hpiC]; ring

/-- **Exact projective Veronese Tian–Bergman zero-error theorem on $\mathbb{P}^d$**:
for every `d : ℕ`, `k ≥ 1`, and affine coordinate `z ∈ EuclideanSpace ℂ (Fin d)`, the degree-`k`
orthonormal monomial basis `projMonomialOrthonormal d k` from Module 1 pulls back `k⁻¹ ω_FS` to
`c₁(O(1), h_FS)` with identically zero curvature error. -/
theorem scaledFubiniStudyForm_projMonomialOrthonormal_eq (d : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (z : EuclideanSpace ℂ (Fin d)) :
    scaledFubiniStudyForm k
      (fun (α : (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k)
        (u : EuclideanSpace ℂ (Fin d)) ↦
          projMonomialOrthonormal d k α.1 (Fin.cons (1 : ℂ) u.ofLp)) z =
      chernCurvatureForm (fun u : EuclideanSpace ℂ (Fin d) ↦ Real.log (1 + ‖u‖ ^ 2)) z := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set Z : EuclideanSpace ℂ (Fin d) → Fin (d + 1) → ℂ := fun u ↦ Fin.cons (1 : ℂ) u.ofLp
  have hnorm_Z (u : EuclideanSpace ℂ (Fin d)) : euclidNormSq (d + 1) (Z u) = 1 + ‖u‖ ^ 2 := by
    simp only [Z, euclidNormSq_cons, norm_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hsum (u : EuclideanSpace ℂ (Fin d)) :
      sectionNormSqSum (fun (α : (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k)
        (w : EuclideanSpace ℂ (Fin d)) ↦ projMonomialOrthonormal d k α.1 (Z w)) u =
        (((k + d).factorial : ℝ) / (Real.pi ^ d * (k.factorial : ℝ))) * (1 + ‖u‖ ^ 2) ^ k := by
    rw [sectionNormSqSum, Finset.sum_coe_sort (Finset.univ.finsuppAntidiag k)
      (fun α ↦ ‖projMonomialOrthonormal d k α (Z u)‖ ^ 2),
      sum_norm_sq_projMonomialOrthonormal_eq d k (Z u), hnorm_Z u]
  set C : ℝ := ((k + d).factorial : ℝ) / (Real.pi ^ d * (k.factorial : ℝ))
  have hC_pos : 0 < C := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (mul_pos (pow_pos Real.pi_pos d) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
  have hpot : fubiniStudyPullbackPotential
      (fun (α : (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k)
        (w : EuclideanSpace ℂ (Fin d)) ↦ projMonomialOrthonormal d k α.1 (Z w)) =
      fun u ↦ Real.log C +
        ((k : ℝ) • fun w : EuclideanSpace ℂ (Fin d) ↦ Real.log (1 + ‖w‖ ^ 2)) u :=
    funext fun u ↦ by
      rw [fubiniStudyPullbackPotential, hsum u, Real.log_mul hC_pos.ne' (by positivity),
        Real.log_pow]; rfl
  have hφ_cd : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℂ (Fin d) ↦ Real.log (1 + ‖u‖ ^ 2)) z :=
    (Real.contDiffAt_log.mpr (by positivity)).comp z
      (contDiffAt_const.add (contDiff_norm_sq ℂ).contDiffAt)
  have hkφ_cd : ContDiffAt ℝ 2
      ((k : ℝ) • fun u : EuclideanSpace ℂ (Fin d) ↦ Real.log (1 + ‖u‖ ^ 2)) z :=
    hφ_cd.const_smul (k : ℝ)
  rw [scaledFubiniStudyForm, fubiniStudyPullbackForm, hpot,
    chernCurvatureForm_const_add hkφ_cd, chernCurvatureForm_smul, smul_smul,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hk_pos.ne', Complex.ofReal_one,
    one_smul]

/-- **Closed `0`-binder ground witness 1 ($\mathbb{P}^1$ Fubini–Study & Veronese pullback)**:
on `ℂ`, `c₁(log (1 + ‖z‖²))(0)(1, 1) = (2π)⁻¹`, and the degree-2 `projMonomialOrthonormal 1 2`
basis pulls back `(1/2) ω_FS` to `c₁(O(1), h_FS)` identically at `z = 0`. -/
theorem fubiniStudy_p1_veronese_exact_ground :
    chernCurvatureForm (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2)) 0 1 1 = ((2 * Real.pi)⁻¹ : ℂ) ∧
      scaledFubiniStudyForm 2
        (fun (α : (Finset.univ : Finset (Fin 2)).finsuppAntidiag 2)
          (u : EuclideanSpace ℂ (Fin 1)) ↦
            projMonomialOrthonormal 1 2 α.1 (Fin.cons (1 : ℂ) u.ofLp)) 0
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = ((2 * Real.pi)⁻¹ : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [chernCurvatureForm_log_one_add_norm_sq_euclid]; simp
  · rw [scaledFubiniStudyForm_projMonomialOrthonormal_eq 1 (by norm_num) 0,
      chernCurvatureForm_log_one_add_norm_sq_euclid]
    simp

/-- **Closed `0`-binder ground witness 2 ($\mathbb{P}^2$ curvature & uniform ellipticity)**:
on `EuclideanSpace ℂ (Fin 2)`, `c₁(φ_FS)(0)(e₀, e₀) = (2π)⁻¹`, and on `closedBall 0 1`,
`(8π)⁻¹ ‖v‖² ≤ Re (c₁(φ_FS)(z)(v, v)) ≤ (2π)⁻¹ ‖v‖²`. -/
theorem fubiniStudy_p2_curvature_and_ellipticity_ground :
    chernCurvatureForm (fun z : EuclideanSpace ℂ (Fin 2) ↦ Real.log (1 + ‖z‖ ^ 2)) 0
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = ((2 * Real.pi)⁻¹ : ℂ) ∧
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ∀ v : EuclideanSpace ℂ (Fin 2),
          (8 * Real.pi)⁻¹ * ‖v‖ ^ 2 ≤
            (chernCurvatureForm (fun u : EuclideanSpace ℂ (Fin 2) ↦ Real.log (1 + ‖u‖ ^ 2))
              z v v).re ∧
          (chernCurvatureForm (fun u : EuclideanSpace ℂ (Fin 2) ↦ Real.log (1 + ‖u‖ ^ 2))
              z v v).re ≤ (2 * Real.pi)⁻¹ * ‖v‖ ^ 2 := by
  refine ⟨?_, fun z hz v ↦ ?_⟩
  · rw [chernCurvatureForm_log_one_add_norm_sq_euclid]; simp
  rw [chernCurvatureForm_log_one_add_norm_sq_euclid, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.sub_re, Complex.re_ofReal_mul]
  have hv_re : (inner ℂ v v).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hcs_re : (inner ℂ v z * inner ℂ z v).re = ‖inner ℂ z v‖ ^ 2 := by
    rw [← inner_conj_symm v z, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hcs : ‖inner ℂ z v‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm z v) 2
  have hz1 : ‖z‖ ^ 2 ≤ 1 := by
    have h := mem_closedBall_zero_iff.mp hz; nlinarith [norm_nonneg z]
  have hnum_lb : ‖v‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) * ‖v‖ ^ 2 - ‖inner ℂ z v‖ ^ 2 := by nlinarith
  have hnum_ub : (1 + ‖z‖ ^ 2) * ‖v‖ ^ 2 - ‖inner ℂ z v‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg ‖inner ℂ z v‖, sq_nonneg ‖z‖, sq_nonneg ‖v‖]
  have hden_ub : (1 + ‖z‖ ^ 2) ^ 2 ≤ 4 := by nlinarith [sq_nonneg ‖z‖]
  rw [hv_re, hcs_re]
  refine ⟨?_, ?_⟩
  · have hinv : (8 * Real.pi)⁻¹ ≤ (2 * Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
    calc (8 * Real.pi)⁻¹ * ‖v‖ ^ 2
        ≤ (2 * Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖v‖)
      _ ≤ _ := mul_le_mul_of_nonneg_left hnum_lb (inv_nonneg.mpr (by positivity))
  · calc (2 * Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ((1 + ‖z‖ ^ 2) * ‖v‖ ^ 2 - ‖inner ℂ z v‖ ^ 2)
        ≤ (2 * Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ((1 + ‖z‖ ^ 2) ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnum_ub (inv_nonneg.mpr (by positivity))
      _ = (2 * Real.pi)⁻¹ * ‖v‖ ^ 2 := by
          field_simp [Real.pi_pos.ne', (show 1 + ‖z‖ ^ 2 ≠ 0 by positivity)]

/-- **Closed `0`-binder ground witness 3 (Bargmann–Fock flat curvature on $\mathbb{C}^1$ and
$\mathbb{C}^2$)**: `c₁(‖z‖²)(0)(1, 1) = (2π)⁻¹` on `ℂ` and `c₁(‖z‖²)(0)(e₀, e₀) = (2π)⁻¹` on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem fock_flat_curvature_ground :
    chernCurvatureForm (fun z : ℂ ↦ ‖z‖ ^ 2) 0 1 1 = ((2 * Real.pi)⁻¹ : ℂ) ∧
      chernCurvatureForm (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z‖ ^ 2) 0
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = ((2 * Real.pi)⁻¹ : ℂ) := by
  simp [chernCurvatureForm, TauCeti.leviForm_norm_sq]

/-- **Sharpness 1 (Exact $\Theta(1 / k)$ curvature convergence rate)**:
for the deformed $\mathbb{P}^1$ section family `f_k = ![√(1 + 1/k), √k · z]` (`k ≥ 1`), the
curvature error at `(0, 1)` equals `-(2π (k + 1))⁻¹`, so `k * |error_k| → (2π)⁻¹ ≠ 0`. -/
theorem not_o_inv_k_deformed_p1_curvature :
    let f : ℕ → Fin 2 → ℂ → ℂ := fun k ↦
      ![fun _ ↦ (Real.sqrt (1 + (k : ℝ)⁻¹) : ℂ), fun z ↦ (Real.sqrt (k : ℝ) : ℂ) * z]
    (∀ k : ℕ, 1 ≤ k →
      (scaledFubiniStudyForm k (f k) 0 1 1).re -
        (chernCurvatureForm (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2)) 0 1 1).re =
        -(2 * Real.pi * ((k : ℝ) + 1))⁻¹) ∧
    ¬ Tendsto (fun k : ℕ ↦ (k : ℝ) * |(scaledFubiniStudyForm k (f k) 0 1 1).re -
        (chernCurvatureForm (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2)) 0 1 1).re|) atTop (𝓝 0) := by
  intro f
  have hexact : ∀ k : ℕ, 1 ≤ k →
      (scaledFubiniStudyForm k (f k) 0 1 1).re -
        (chernCurvatureForm (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2)) 0 1 1).re =
        -(2 * Real.pi * ((k : ℝ) + 1))⁻¹ := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hS0 : sectionNormSqSum (f k) 0 = 1 + (k : ℝ)⁻¹ := by
      simp [sectionNormSqSum, f, Fin.sum_univ_two, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity : 0 ≤ 1 + (k : ℝ)⁻¹)]
    have hpos : 0 < sectionNormSqSum (f k) 0 := by rw [hS0]; positivity
    have hf : ∀ i : Fin 2, ContDiffAt ℂ 2 (f k i) 0 := fun i ↦ by
      fin_cases i
      · exact contDiffAt_const
      · exact contDiffAt_const.mul contDiffAt_id
    have hd0 : fderiv ℂ (f k 0) 0 1 = 0 := by simp [f]
    have hd1 : fderiv ℂ (f k 1) 0 1 = (Real.sqrt (k : ℝ) : ℂ) := by
      have h1 : HasFDerivAt (fun z : ℂ ↦ (Real.sqrt (k : ℝ) : ℂ) * z)
          ((Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) 0 :=
        (hasFDerivAt_id (0 : ℂ)).const_mul _
      change fderiv ℂ (fun z : ℂ ↦ (Real.sqrt (k : ℝ) : ℂ) * z) 0 1 = _
      rw [h1.fderiv]; simp
    have hfs := fubiniStudyPullbackForm_apply hf hpos 1 1
    rw [scaledFubiniStudyForm, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hfs,
      chernCurvatureForm_log_one_add_norm_sq_euclid]
    have h11 : inner ℂ (1 : ℂ) 1 = 1 := by simp
    simp only [Fin.sum_univ_two, hd0, hd1]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, map_zero, zero_mul,
      add_zero, zero_add, sub_zero, inner_zero_left, h11, norm_zero, zero_pow two_ne_zero,
      mul_one]
    rw [hS0, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hk_pos.le, Complex.ofReal_re, Complex.ofReal_re]
    field_simp [Real.pi_pos.ne', hk_pos.ne', (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']; ring
  refine ⟨hexact, fun hlim ↦ ?_⟩
  have hlim2 : Tendsto (fun k : ℕ ↦ (k : ℝ) * |(scaledFubiniStudyForm k (f k) 0 1 1).re -
      (chernCurvatureForm (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2)) 0 1 1).re|)
      atTop (𝓝 ((2 * Real.pi)⁻¹)) := by
    have hev : (fun k : ℕ ↦ (k : ℝ) * |(scaledFubiniStudyForm k (f k) 0 1 1).re -
        (chernCurvatureForm (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2)) 0 1 1).re|) =ᶠ[atTop]
        fun k : ℕ ↦ (2 * Real.pi)⁻¹ * (1 + (k : ℝ)⁻¹)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [hexact k hk, abs_neg, abs_of_pos (inv_pos.mpr (by positivity))]
      field_simp [Real.pi_pos.ne', hk_pos.ne', (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']
    have ht : Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * (1 + (k : ℝ)⁻¹)⁻¹) atTop
        (𝓝 ((2 * Real.pi)⁻¹ * (1 + 0)⁻¹)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num))
    have ht' : Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * (1 + (k : ℝ)⁻¹)⁻¹) atTop
        (𝓝 ((2 * Real.pi)⁻¹)) := by simpa using ht
    exact ht'.congr' hev.symm
  exact (inv_pos.mpr Real.two_pi_pos).ne' (tendsto_nhds_unique hlim2 hlim)

/-- **Sharpness 2 ($C^0$ convergence of Bergman density does NOT imply curvature convergence)**:
the smooth positive perturbation `g_k(z) = 1 + k ‖z‖² / (1 + k² ‖z‖²)` satisfies
`|g_k(z) - 1| ≤ 1 / k` uniformly on `ℂ` (so `g_k → 1` in $C^0$ at rate $O(1 / k)$), yet
`k⁻¹ Re (c₁(log ∘ g_k)(0)(1, 1)) = (2π)⁻¹` for every `k ≥ 1` and fails to converge to `0`. -/
theorem not_tendsto_curvature_of_c0_only_bergman_density :
    let g : ℕ → ℂ → ℝ := fun k z ↦
      1 + (k : ℝ) * ‖z‖ ^ 2 / (1 + (k : ℝ) ^ 2 * ‖z‖ ^ 2)
    (∀ k : ℕ, 1 ≤ k → ∀ z : ℂ, |g k z - 1| ≤ ((k : ℝ)⁻¹)) ∧
    ¬ Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * (chernCurvatureForm (Real.log ∘ g k) 0 1 1).re)
        atTop (𝓝 0) := by
  intro g
  refine ⟨fun k hk z ↦ ?_, fun hlim ↦ ?_⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hden : 0 < 1 + (k : ℝ) ^ 2 * ‖z‖ ^ 2 := by positivity
    simp only [g, add_sub_cancel_left]
    rw [abs_of_nonneg (div_nonneg (by positivity) hden.le), div_le_iff₀ hden, ← div_eq_inv_mul,
      le_div_iff₀ hk_pos]
    nlinarith [sq_nonneg ‖z‖]
  · have hconst : ∀ k : ℕ, 1 ≤ k →
        (k : ℝ)⁻¹ * (chernCurvatureForm (Real.log ∘ g k) 0 1 1).re = (2 * Real.pi)⁻¹ := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      set ψ : ℝ → ℝ := fun t ↦ Real.log (1 + (k : ℝ) * t / (1 + (k : ℝ) ^ 2 * t))
      have hψ_eq : Real.log ∘ g k = ψ ∘ (fun z : ℂ ↦ ‖z‖ ^ 2) := rfl
      have hden0 : 1 + (k : ℝ) ^ 2 * (0 : ℝ) ≠ 0 := by norm_num
      have harg0 : 1 + (k : ℝ) * (0 : ℝ) / (1 + (k : ℝ) ^ 2 * (0 : ℝ)) ≠ 0 := by norm_num
      have hψ_cd : ContDiffAt ℝ 2 ψ 0 := by
        have hg_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 + (k : ℝ) * t / (1 + (k : ℝ) ^ 2 * t)) 0 :=
          contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_id).div
            (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hden0)
        exact (Real.contDiffAt_log.mpr harg0).comp 0 hg_cd
      have hd_ψ : deriv ψ 0 = (k : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) (k : ℝ) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (k : ℝ)
        have h2 : HasDerivAt (fun t : ℝ ↦ 1 + (k : ℝ) ^ 2 * t) ((k : ℝ) ^ 2) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((k : ℝ) ^ 2)).const_add 1
        have hq : HasDerivAt (fun t : ℝ ↦ 1 + (k : ℝ) * t / (1 + (k : ℝ) ^ 2 * t)) (k : ℝ) 0 := by
          simpa using (h1.div h2 hden0).const_add 1
        simpa using (hq.log harg0).deriv
      have hfd0 : fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ 2) 0 = 0 := by
        have h1 : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) (2 • innerSL ℝ (0 : ℂ)) 0 := by
          simpa using (hasFDerivAt_id (0 : ℂ)).norm_sq
        rw [h1.fderiv]; ext; simp
      rw [re_chernCurvatureForm_apply, hψ_eq,
        TauCeti.leviForm_scalar_comp_apply (φ := ψ) (f := fun z : ℂ ↦ ‖z‖ ^ 2) (x := (0 : ℂ))
          (by simpa using hψ_cd) (contDiff_norm_sq ℂ).contDiffAt 1 1,
        norm_zero, zero_pow two_ne_zero, hd_ψ, hfd0, TauCeti.leviForm_norm_sq]
      simp only [StrongDual.extendRCLike_apply, zero_apply, mul_zero, sub_zero, map_zero,
        add_zero, innerₛₗ_apply_apply]
      have h11 : inner ℂ (1 : ℂ) 1 = 1 := by simp
      rw [h11, mul_one, Complex.ofReal_re]
      field_simp [Real.pi_pos.ne', hk_pos.ne']
    have hev : (fun k : ℕ ↦ (k : ℝ)⁻¹ * (chernCurvatureForm (Real.log ∘ g k) 0 1 1).re) =ᶠ[atTop]
        fun _ ↦ (2 * Real.pi)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with k hk; exact hconst k hk
    exact (inv_pos.mpr Real.two_pi_pos).ne'
      (tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev))

/-- **Sharpness 3 (Projective immersion hypothesis is necessary for strict positivity)**:
the basepoint-free constant section `f 0 ≡ 1` has `sectionNormSqSum f 0 = 1 > 0` yet identically
vanishing pulled-back Fubini–Study curvature `fubiniStudyPullbackForm f 0 1 1 = 0`. -/
theorem fubiniStudyPullbackForm_const_section_zero :
    sectionNormSqSum (fun (_ : Fin 1) (_ : ℂ) ↦ (1 : ℂ)) 0 = 1 ∧
      fubiniStudyPullbackForm (fun (_ : Fin 1) (_ : ℂ) ↦ (1 : ℂ)) 0 1 1 = 0 := by
  refine ⟨by simp [sectionNormSqSum], ?_⟩
  have hpot : fubiniStudyPullbackPotential (fun (_ : Fin 1) (_ : ℂ) ↦ (1 : ℂ)) = fun _ ↦ 0 := by
    ext z; simp [fubiniStudyPullbackPotential, sectionNormSqSum]
  rw [fubiniStudyPullbackForm, hpot, chernCurvatureForm_const]; rfl

end ConcreteWitnessesAndSharpness

end PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing
