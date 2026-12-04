/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface

/-!
# Korevaar Interior Gradient Estimate for Minimal Graphs

This module proves the differential inequality for the graphical area element and the quantitative
Korevaar (1986) interior gradient bound for classical `C³` solutions of the minimal graph equation
`graphMeanCurvature u = 0` on a ball `Metric.ball x₀ r` in `EuclideanSpace ℝ (Fin n)`:

`‖∇ u x₀‖ ≤ (Real.exp (256 * (n : ℝ) * M ^ 2 / r ^ 2) + 1) * max 2 (48 * M / r)`

whenever `|u| ≤ M` on `Metric.ball x₀ r`. All results hold under standard Lean axioms.

## Main declarations
- `PaperLib.Geometry.MinimalSurface.two_mul_quad_fderiv_graphAreaElement_le`: fundamental
  differential inequality `2 ∑ g^{ij} v_i v_j ≤ v ∑ g^{ij} v_{ij}` for the graphical area
  element `v = √(1 + ‖∇ u‖²)`.
- `PaperLib.Geometry.MinimalSurface.norm_gradient_le_of_graphMeanCurvature_eq_zero`:
  Korevaar's interior gradient estimate on `EuclideanSpace ℝ (Fin n)`.

## References
- N. Korevaar, *An easy proof of the interior gradient bound for solutions to the prescribed mean
  curvature equation*, Proc. Sympos. Pure Math. **45** (1986), Part 2, 81–89,
  DOI: 10.1090/pspum/045.2/843597.
- E. Bombieri, E. De Giorgi, and M. Miranda, *Una maggiorazione a priori relativa alle ipersuperfici
  minimali non parametriche*, Arch. Rational Mech. Anal. **32** (1969), 255–267,
  DOI: 10.1007/bf00281503.
- N. S. Trudinger, *A New Proof of the Interior Gradient Bound for the Minimal Surface Equation in
  n Dimensions*, Proc. Nat. Acad. Sci. U.S.A. **69** (1972), 821–823,
  DOI: 10.1073/pnas.69.4.821.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, DOI: 10.1007/978-3-642-61798-0.
- E. Giusti, *Minimal Surfaces and Functions of Bounded Variation*, Birkhäuser, 1984,
  DOI: 10.1007/978-1-4684-9486-0.
-/

public section

noncomputable section

open InnerProductSpace Metric Set TauCeti
open scoped ContDiff Gradient InnerProductSpace Topology

namespace PaperLib.Geometry.MinimalSurface

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def eb {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i 1

private lemma hasFDerivAt_div_real_grad {n : ℕ} {f g : E n → ℝ} {f' g' : E n →L[ℝ] ℝ} {z : E n}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hg0 : g z ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x)
      ((1 / g z) • f' - (f z / g z ^ 2) • g') z := by
  have hinv : HasFDerivAt (fun x ↦ (g x)⁻¹) ((-(g z ^ 2)⁻¹) • g') z :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt z hg
  have hmul := hf.fun_mul hinv
  refine (hmul.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv (f x) (g x)).symm)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro w
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hg0]; ring

private lemma second_deriv_direction_nonpos_of_isLocalMax {n : ℕ} {f : E n → ℝ} {x₀ : E n}
    (hf : ContDiffAt ℝ 2 f x₀) (hmax : IsLocalMax f x₀) (w : E n) :
    fderiv ℝ (fderiv ℝ f) x₀ w w ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hcont2 : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ f) y w w) x₀ := by
    have hD2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x₀ :=
      ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have h1 : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ f) y w) x₀ :=
      (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) w).continuous.continuousAt.comp hD2
    exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp h1
  have hw_nh : ∀ᶠ y in 𝓝 x₀, 0 < fderiv ℝ (fderiv ℝ f) y w w :=
    hcont2.preimage_mem_nhds (Ioi_mem_nhds hpos)
  have hf_nh : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  let γ : ℝ → E n := fun t ↦ x₀ + t • w
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_0 : γ 0 = x₀ := by simp [γ]
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1
    (hγ_cont.continuousAt.preimage_mem_nhds
      (by rw [hγ_0]; exact Filter.inter_mem hf_nh (Filter.inter_mem hw_nh hmax)))
  let s : ℝ := r / 2
  have hs : 0 < s := half_pos hr
  have hIcc_in : ∀ t ∈ Icc (0 : ℝ) s,
      ContDiffAt ℝ 2 f (γ t) ∧ 0 < fderiv ℝ (fderiv ℝ f) (γ t) w w ∧ f (γ t) ≤ f x₀ := by
    intro t ht
    have hball : t ∈ ball (0 : ℝ) r := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (half_lt_self hr)
    have hr' := hr_sub hball
    exact ⟨hr'.1, hr'.2.1, hr'.2.2⟩
  let g : ℝ → ℝ := fun t ↦ f (γ t)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ f (γ t) w
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hγd : HasDerivAt γ (0 + (1 : ℝ) • w) t :=
      (hasDerivAt_const t x₀).add ((hasDerivAt_id t).smul_const w)
    have hγd' : HasDerivAt γ w t := by simpa only [zero_add, one_smul] using hγd
    have hfd : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      ((hIcc_in t ht).1.differentiableAt (by simp)).hasFDerivAt
    exact hfd.comp_hasDerivAt t hγd'
  have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt g' (fderiv ℝ (fderiv ℝ f) (γ t) w w) t :=
    fun t ht ↦ by
      have hγd : HasDerivAt γ (0 + (1 : ℝ) • w) t :=
        (hasDerivAt_const t x₀).add ((hasDerivAt_id t).smul_const w)
      have hγd' : HasDerivAt γ w t := by simpa only [zero_add, one_smul] using hγd
      have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (γ t)) (γ t) :=
        (((hIcc_in t ht).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by simp)).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (γ t) hD).comp_hasDerivAt t hγd'
  have hg'_0 : g' 0 = 0 := by
    have hfd0 : fderiv ℝ f x₀ = 0 := hmax.fderiv_eq_zero
    simp [g', γ, hfd0]
  have hg'_mono : StrictMonoOn g' (Icc (0 : ℝ) s) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 s)
      (fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Icc (0 : ℝ) s := interior_subset ht
        rw [(hg'_deriv t ht').deriv]
        exact (hIcc_in t ht').2.1)
  have hg_mono : StrictMonoOn g (Icc (0 : ℝ) s) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 s)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Icc (0 : ℝ) s := interior_subset ht
        have ht_oo : t ∈ Ioo (0 : ℝ) s := by rwa [interior_Icc] at ht
        rw [(hg_deriv t ht').deriv, ← hg'_0]
        exact hg'_mono (left_mem_Icc.2 hs.le) ht' ht_oo.1)
  have hlt : g 0 < g s := hg_mono (left_mem_Icc.2 hs.le) (right_mem_Icc.2 hs.le) hs
  have hle : g s ≤ g 0 := by simpa [g, γ] using (hIcc_in s (right_mem_Icc.2 hs.le)).2.2
  linarith

private lemma sum_mul_fderiv_fderiv_nonpos_of_isLocalMax {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {f : E n → ℝ} {x₀ : E n}
    (hf : ContDiffAt ℝ 2 f x₀) (hmax : IsLocalMax f x₀) :
    ∑ i : Fin n, ∑ j : Fin n, A i j * fderiv ℝ (fderiv ℝ f) x₀ (eb i) (eb j) ≤ 0 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hA_eq (i j : Fin n) :
      A i j = ∑ k : Fin n, hA.isHermitian.eigenvalues k * U i k * U j k := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    simp [U, Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_assoc, mul_comm]
  let w (k : Fin n) : E n := ∑ i : Fin n, U i k • eb i
  have hdecomp :
      ∑ i : Fin n, ∑ j : Fin n, A i j * fderiv ℝ (fderiv ℝ f) x₀ (eb i) (eb j) =
        ∑ k : Fin n, hA.isHermitian.eigenvalues k * fderiv ℝ (fderiv ℝ f) x₀ (w k) (w k) := by
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n, A i j * fderiv ℝ (fderiv ℝ f) x₀ (eb i) (eb j) =
          ∑ k : Fin n, hA.isHermitian.eigenvalues k *
            ∑ i : Fin n, U i k * ∑ j : Fin n, U j k * fderiv ℝ (fderiv ℝ f) x₀ (eb i) (eb j) := by
      calc ∑ i : Fin n, ∑ j : Fin n, A i j * fderiv ℝ (fderiv ℝ f) x₀ (eb i) (eb j)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              hA.isHermitian.eigenvalues k * U i k * U j k *
                fderiv ℝ (fderiv ℝ f) x₀ (eb i) (eb j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hA_eq i j, Finset.sum_mul]
        _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
              hA.isHermitian.eigenvalues k * U i k * U j k *
                fderiv ℝ (fderiv ℝ f) x₀ (eb i) (eb j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              hA.isHermitian.eigenvalues k * U i k * U j k *
                fderiv ℝ (fderiv ℝ f) x₀ (eb i) (eb j) := Finset.sum_comm
        _ = ∑ k : Fin n, hA.isHermitian.eigenvalues k *
              ∑ i : Fin n, U i k * ∑ j : Fin n, U j k *
                fderiv ℝ (fderiv ℝ f) x₀ (eb i) (eb j) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hfirst : fderiv ℝ (fderiv ℝ f) x₀ (w k) =
        ∑ i : Fin n, U i k • fderiv ℝ (fderiv ℝ f) x₀ (eb i) := by
      simp [w, map_sum, map_smul]
    rw [hfirst, sum_apply]
    simp only [smul_apply, smul_eq_mul, w, map_sum, map_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (hA.eigenvalues_nonneg k)
    (second_deriv_direction_nonpos_of_isLocalMax hf hmax (w k))

private lemma contDiffAt_gradient_coord {n : ℕ} {u : E n → ℝ} {z : E n}
    (hu : ContDiffAt ℝ 3 u z) (i : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) i) z := by
  have heq : (fun y ↦ (∇ u y) i) = fun y ↦ fderiv ℝ u y (eb i) := by
    ext y; exact gradient_euclidean_apply u y i
  rw [heq]
  exact (hu.fderiv_right (by norm_num)).clm_apply contDiffAt_const

private lemma fderiv_gradient_coord {n : ℕ} {u : E n → ℝ} {z : E n}
    (hu : ContDiffAt ℝ 2 u z) (i j : Fin n) :
    fderiv ℝ (fun y ↦ (∇ u y) i) z (eb j) = fderiv ℝ (fderiv ℝ u) z (eb i) (eb j) := by
  have heq : (fun y ↦ (∇ u y) i) = fun y ↦ fderiv ℝ u y (eb i) := by
    ext y; exact gradient_euclidean_apply u y i
  rw [heq, (hu.hasFDerivAt_fderiv_apply le_rfl (eb i)).fderiv,
    ContinuousLinearMap.flip_apply]
  exact hu.isSymmSndFDerivAt (by simp) _ _

private lemma contDiffAt_graphAreaElement {n : ℕ} {u : E n → ℝ} {z : E n}
    (hu : ContDiffAt ℝ 3 u z) : ContDiffAt ℝ 2 (graphAreaElement u) z := by
  have hsq : ContDiffAt ℝ 2 (fun y ↦ 1 + ∑ k : Fin n, (∇ u y k) ^ 2) z := by
    refine contDiffAt_const.add (ContDiffAt.sum fun k _ ↦ ?_)
    exact (contDiffAt_gradient_coord hu k).pow 2
  have hpos : (1 : ℝ) + ∑ k : Fin n, (∇ u z k) ^ 2 ≠ 0 := by
    have : 0 ≤ ∑ k : Fin n, (∇ u z k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  have hsqrt : ContDiffAt ℝ 2 Real.sqrt (1 + ∑ k : Fin n, (∇ u z k) ^ 2) :=
    (Real.contDiffAt_sqrt hpos).of_le le_top
  have heq : graphAreaElement u = fun y ↦ Real.sqrt (1 + ∑ k : Fin n, (∇ u y k) ^ 2) := by
    ext y; rw [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq]
  rw [heq]
  exact hsqrt.comp z hsq

private lemma fderiv_graphAreaElement_eq {n : ℕ} {u : E n → ℝ} {z : E n}
    (hu : ContDiffAt ℝ 2 u z) (i : Fin n) :
    graphAreaElement u z * fderiv ℝ (graphAreaElement u) z (eb i) =
      ∑ k : Fin n, (∇ u z k) * fderiv ℝ (fderiv ℝ u) z (eb k) (eb i) := by
  have hpos : 0 < 1 + ∑ k : Fin n, (∇ u z k) ^ 2 := by
    have : 0 ≤ ∑ k : Fin n, (∇ u z k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  have hcoord (k : Fin n) : HasFDerivAt (fun y ↦ (∇ u y k) ^ 2)
      ((2 * (∇ u z k)) • fderiv ℝ (fun y ↦ (∇ u y k)) z) z := by
    have hd : DifferentiableAt ℝ (fun y ↦ (∇ u y k)) z := by
      have heq : (fun y ↦ (∇ u y k)) = fun y ↦ fderiv ℝ u y (eb k) := by
        ext y; exact gradient_euclidean_apply u y k
      rw [heq]
      exact (hu.hasFDerivAt_fderiv_apply le_rfl (eb k)).differentiableAt
    simpa [pow_one] using hd.hasFDerivAt.pow 2
  have hsum : HasFDerivAt (fun y ↦ 1 + ∑ k : Fin n, (∇ u y k) ^ 2)
      (∑ k : Fin n, (2 * (∇ u z k)) • fderiv ℝ (fun y ↦ (∇ u y k)) z) z := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).fun_add
      (HasFDerivAt.fun_sum fun k _ ↦ hcoord k)
  have hv_d := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hsum
  dsimp only [Function.comp_def] at hv_d
  have heq : graphAreaElement u = fun y ↦ Real.sqrt (1 + ∑ k : Fin n, (∇ u y k) ^ 2) := by
    ext y; rw [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq]
  have hv_pos : 0 < graphAreaElement u z := graphAreaElement_pos u z
  have hsqrt_eq : Real.sqrt (1 + ∑ k : Fin n, (∇ u z k) ^ 2) = graphAreaElement u z := by
    rw [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq]
  rw [heq, hv_d.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, hsqrt_eq]
  have hterms : ∀ k : Fin n,
      2 * (∇ u z k) * fderiv ℝ (fun y ↦ (∇ u y k)) z (eb i) =
        2 * ((∇ u z k) * fderiv ℝ (fderiv ℝ u) z (eb k) (eb i)) := fun k ↦ by
    rw [fderiv_gradient_coord hu k i]; ring
  simp only [hterms, ← Finset.mul_sum]
  field_simp [hv_pos.ne']

private lemma third_deriv_symm {n : ℕ} {u : E n → ℝ} {z : E n}
    (hu : ContDiffAt ℝ 3 u z) (i j k : Fin n) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb k) (eb i)) z (eb j) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb i) (eb j)) z (eb k) := by
  set fi : E n → ℝ := fun y ↦ fderiv ℝ u y (eb i)
  have hfi : ContDiffAt ℝ 2 fi z := (hu.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hev_u : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 u y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact hy.of_le (by norm_num)
  have heq_k : (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb k) (eb i)) =ᶠ[𝓝 z]
      fun y ↦ fderiv ℝ fi y (eb k) := by
    filter_upwards [hev_u] with y hy
    rw [(hy.hasFDerivAt_fderiv_apply le_rfl (eb i)).fderiv, ContinuousLinearMap.flip_apply]
  have heq_j : (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb i) (eb j)) =ᶠ[𝓝 z]
      fun y ↦ fderiv ℝ fi y (eb j) := by
    filter_upwards [hev_u] with y hy
    rw [(hy.hasFDerivAt_fderiv_apply le_rfl (eb i)).fderiv, ContinuousLinearMap.flip_apply]
    exact hy.isSymmSndFDerivAt (by simp) _ _
  rw [heq_k.fderiv_eq, heq_j.fderiv_eq,
    (hfi.hasFDerivAt_fderiv_apply le_rfl (eb k)).fderiv,
    (hfi.hasFDerivAt_fderiv_apply le_rfl (eb j)).fderiv,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact hfi.isSymmSndFDerivAt (by simp) _ _

/-- Fundamental differential inequality for the graphical area element `v = √(1 + ‖∇ u‖²)` of a
`C³` minimal graph over an open set `U ⊆ ℝⁿ`: `2 ∑ g^{ij} v_i v_j ≤ v ∑ g^{ij} v_{ij}`. -/
theorem two_mul_quad_fderiv_graphAreaElement_le {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hz : z ∈ U) (hu : ContDiffOn ℝ 3 u U)
    (hH : ∀ y ∈ U, graphMeanCurvature u y = 0) :
    2 * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z) i j *
        fderiv ℝ (graphAreaElement u) z (EuclideanSpace.single i 1) *
        fderiv ℝ (graphAreaElement u) z (EuclideanSpace.single j 1)) ≤
      graphAreaElement u z * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z) i j *
        fderiv ℝ (fderiv ℝ (graphAreaElement u)) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  have hu3 : ContDiffAt ℝ 3 u z := hu.contDiffAt (hU.mem_nhds hz)
  have hu2 : ContDiffAt ℝ 2 u z := hu3.of_le (by norm_num)
  have hv2 : ContDiffAt ℝ 2 (graphAreaElement u) z := contDiffAt_graphAreaElement hu3
  set v : E n → ℝ := graphAreaElement u
  set vz : ℝ := v z
  have hvz_pos : 0 < vz := graphAreaElement_pos u z
  have hvz_sq : vz ^ 2 = 1 + ‖∇ u z‖ ^ 2 := sq_graphAreaElement u z
  have h1p_ne : 1 + ‖∇ u z‖ ^ 2 ≠ 0 := by positivity
  let ui : Fin n → ℝ := fun i ↦ (∇ u z) i
  let uij : Fin n → Fin n → ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ u) z (eb i) (eb j)
  let uijk : Fin n → Fin n → Fin n → ℝ := fun i j k ↦
    fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb i) (eb j)) z (eb k)
  let vi : Fin n → ℝ := fun i ↦ fderiv ℝ v z (eb i)
  let vij : Fin n → Fin n → ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ v) z (eb i) (eb j)
  let gij : Fin n → Fin n → ℝ := fun i j ↦ invGraphMetricMatrix (∇ u z) i j
  change 2 * (∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j) ≤
    vz * (∑ i : Fin n, ∑ j : Fin n, gij i j * vij i j)
  have huij_symm (i j : Fin n) : uij i j = uij j i := hu2.isSymmSndFDerivAt (by simp) _ _
  have hvi_eq (i : Fin n) : vz * vi i = ∑ k : Fin n, ui k * uij k i :=
    fderiv_graphAreaElement_eq hu2 i
  have hnhds : ∀ᶠ y in 𝓝 z, y ∈ U ∧ ContDiffAt ℝ 3 u y := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact ⟨hy, hu.contDiffAt (hU.mem_nhds hy)⟩
  -- Step 1: Differentiate `v(y) * v_i(y) = ∑_k u_k(y) * u_{ki}(y)` in direction `eb j`.
  have hvij_id (i j : Fin n) :
      vi j * vi i + vz * vij i j =
        (∑ k : Fin n, uij k j * uij k i) + ∑ k : Fin n, ui k * uijk i j k := by
    have heq : (fun y ↦ v y * fderiv ℝ v y (eb i)) =ᶠ[𝓝 z]
        fun y ↦ ∑ k : Fin n, (∇ u y k) * fderiv ℝ (fderiv ℝ u) y (eb k) (eb i) := by
      filter_upwards [hnhds] with y hy
      exact fderiv_graphAreaElement_eq (hy.2.of_le (by norm_num)) i
    have hL : HasFDerivAt (fun y ↦ v y * fderiv ℝ v y (eb i))
        (fderiv ℝ v z (eb i) • fderiv ℝ v z +
          v z • (fderiv ℝ (fderiv ℝ v) z).flip (eb i)) z := by
      have hv_d := (hv2.differentiableAt (by simp)).hasFDerivAt
      have hvi_d := hv2.hasFDerivAt_fderiv_apply le_rfl (eb i)
      simpa [add_comm] using hv_d.fun_mul hvi_d
    have hterm_d (k : Fin n) :
        HasFDerivAt (fun y ↦ (∇ u y k) * fderiv ℝ (fderiv ℝ u) y (eb k) (eb i))
          ((fderiv ℝ (fderiv ℝ u) z (eb k) (eb i)) • fderiv ℝ (fun y ↦ (∇ u y k)) z +
            (∇ u z k) • fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb k) (eb i)) z) z := by
      have h1 : DifferentiableAt ℝ (fun y ↦ (∇ u y k)) z :=
        (contDiffAt_gradient_coord hu3 k).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb k) (eb i)) z := by
        have hcd : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb k) (eb i)) z :=
          (((hu3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num))
            |>.clm_apply contDiffAt_const).clm_apply contDiffAt_const
        exact hcd.differentiableAt (by simp)
      simpa [add_comm] using h1.hasFDerivAt.fun_mul h2.hasFDerivAt
    have hR := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_d k
    have heval := congrArg (fun L : E n →L[ℝ] ℝ ↦ L (eb j)) heq.fderiv_eq
    rw [hL.fderiv, hR.fderiv] at heval
    simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply,
      sum_apply, smul_eq_mul] at heval
    rw [hv2.isSymmSndFDerivAt (by simp) (eb j) (eb i)] at heval
    have hR_simp : (∑ k : Fin n,
        (uij k i * fderiv ℝ (fun y ↦ (∇ u y k)) z (eb j) +
          ui k * fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb k) (eb i)) z (eb j))) =
        (∑ k : Fin n, uij k j * uij k i) + ∑ k : Fin n, ui k * uijk i j k := by
      rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [fderiv_gradient_coord hu2 k j]; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [third_deriv_symm hu3 i j k]
    linarith [heval, hR_simp]
  -- Step 2: Differentiate the minimal surface equation `∑ i j g^{ij} u_{ij} = 0` in direction `k`.
  have hmse_diff (k : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n,
        ((-(uij i k * ui j + ui i * uij j k) / vz ^ 2 +
          2 * ui i * ui j * vi k / vz ^ 3) * uij i j)) +
      (∑ i : Fin n, ∑ j : Fin n, gij i j * uijk i j k) = 0 := by
    have hzero : (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u y) i j * fderiv ℝ (fderiv ℝ u) y (eb i) (eb j)) =ᶠ[𝓝 z]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnhds] with y hy
      have hH0 := hH y hy.1
      rw [graphMeanCurvature_eq_sum (hy.2.of_le (by norm_num)),
        mul_eq_zero] at hH0
      have hne : (graphAreaElement u y)⁻¹ ≠ 0 := inv_ne_zero (graphAreaElement_ne_zero u y)
      exact hH0.resolve_left hne
    have hvsq_d : HasFDerivAt (fun y ↦ 1 + ‖∇ u y‖ ^ 2) ((2 * vz) • fderiv ℝ v z) z := by
      have hv_d := (hv2.differentiableAt (by simp)).hasFDerivAt
      have heq_sq : (fun y ↦ 1 + ‖∇ u y‖ ^ 2) = fun y ↦ v y ^ 2 := by
        ext y; exact (sq_graphAreaElement u y).symm
      rw [heq_sq]
      simpa [pow_one] using hv_d.pow 2
    have hg_d (i j : Fin n) :
        HasFDerivAt (fun y ↦ invGraphMetricMatrix (∇ u y) i j)
          (-((1 / vz ^ 2) • (ui j • fderiv ℝ (fun y ↦ (∇ u y i)) z +
              ui i • fderiv ℝ (fun y ↦ (∇ u y j)) z) -
            ((ui i * ui j) / (vz ^ 2) ^ 2) • ((2 * vz) • fderiv ℝ v z))) z := by
      have hi_d := ((contDiffAt_gradient_coord hu3 i).differentiableAt (by simp)).hasFDerivAt
      have hj_d := ((contDiffAt_gradient_coord hu3 j).differentiableAt (by simp)).hasFDerivAt
      have hprod := hi_d.fun_mul hj_d
      have hdiv := hasFDerivAt_div_real_grad hprod hvsq_d h1p_ne
      have hsub := (hasFDerivAt_const (𝕜 := ℝ) (if i = j then (1 : ℝ) else 0) z).fun_sub hdiv
      refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
      · exact invGraphMetricMatrix_apply (∇ u y) i j
      · apply ContinuousLinearMap.ext; intro w
        simp only [zero_sub, neg_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, ← hvz_sq]
        ring
    have huij_d (i j : Fin n) :
        DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb i) (eb j)) z := by
      have hcd : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fderiv ℝ u) y (eb i) (eb j)) z :=
        (((hu3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num))
          |>.clm_apply contDiffAt_const).clm_apply contDiffAt_const
      exact hcd.differentiableAt (by simp)
    have htot := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (hg_d i j).fun_mul (huij_d i j).hasFDerivAt
    have heval := congrArg (fun L : E n →L[ℝ] ℝ ↦ L (eb k)) hzero.fderiv_eq
    rw [htot.fderiv, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).fderiv] at heval
    simp only [zero_apply, sum_apply, add_apply, neg_apply, sub_apply, smul_apply,
      smul_eq_mul] at heval
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
        (gij i j * uijk i j k +
          uij i j * (-(1 / vz ^ 2 * (ui j * fderiv ℝ (fun y ↦ (∇ u y i)) z (eb k) +
            ui i * fderiv ℝ (fun y ↦ (∇ u y j)) z (eb k)) -
          ui i * ui j / (vz ^ 2) ^ 2 * (2 * vz * vi k))))) =
        (∑ i : Fin n, ∑ j : Fin n, gij i j * uijk i j k) +
        (∑ i : Fin n, ∑ j : Fin n,
          ((-(uij i k * ui j + ui i * uij j k) / vz ^ 2 +
            2 * ui i * ui j * vi k / vz ^ 3) * uij i j)) := by
      simp only [Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_gradient_coord hu2 i k, fderiv_gradient_coord hu2 j k]
      field_simp [hvz_pos.ne']; ring
    linarith [heval, hsplit]
  -- Step 3: Contract `hmse_diff k` with `ui k` and sum over `k`.
  have hthird_eval :
      (∑ i : Fin n, ∑ j : Fin n, gij i j * ∑ k : Fin n, ui k * uijk i j k) =
        2 * (∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j) := by
    have hsum0 : ∑ k : Fin n, ui k *
        ((∑ i : Fin n, ∑ j : Fin n,
          ((-(uij i k * ui j + ui i * uij j k) / vz ^ 2 +
            2 * ui i * ui j * vi k / vz ^ 3) * uij i j)) +
        (∑ i : Fin n, ∑ j : Fin n, gij i j * uijk i j k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hmse_diff k, mul_zero]
    have hA : ∑ k : Fin n, ui k * (∑ i : Fin n, ∑ j : Fin n, gij i j * uijk i j k) =
        ∑ i : Fin n, ∑ j : Fin n, gij i j * ∑ k : Fin n, ui k * uijk i j k := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hB : ∑ k : Fin n, ui k * (∑ i : Fin n, ∑ j : Fin n,
        ((-(uij i k * ui j + ui i * uij j k) / vz ^ 2 +
          2 * ui i * ui j * vi k / vz ^ 3) * uij i j)) =
        -(2 * (∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j)) := by
      have hterm1 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ui k * (-(uij i k * ui j) / vz ^ 2 * uij i j) = -(∑ i : Fin n, vi i ^ 2) := by
        rw [Finset.sum_comm]
        calc ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
              ui k * (-(uij i k * ui j) / vz ^ 2 * uij i j)
            = -(vz ^ 2)⁻¹ * ∑ i : Fin n,
                (∑ k : Fin n, ui k * uij k i) * (∑ j : Fin n, ui j * uij j i) := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
                Finset.sum_congr rfl fun j _ ↦ ?_
              rw [huij_symm i k, huij_symm i j]; field_simp [hvz_pos.ne']
          _ = -(vz ^ 2)⁻¹ * ∑ i : Fin n, (vz * vi i) * (vz * vi i) := by
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hvi_eq i]
          _ = -(∑ i : Fin n, vi i ^ 2) := by
              rw [← Finset.sum_neg_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hvz_pos.ne']
      have hterm2 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ui k * (-(ui i * uij j k) / vz ^ 2 * uij i j) = -(∑ j : Fin n, vi j ^ 2) := by
        calc ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              ui k * (-(ui i * uij j k) / vz ^ 2 * uij i j)
            = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
              ui k * (-(uij j k * ui i) / vz ^ 2 * uij j i) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [huij_symm i j]; ring
          _ = -(∑ j : Fin n, vi j ^ 2) := hterm1
      have hterm3 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ui k * (2 * ui i * ui j * vi k / vz ^ 3 * uij i j) =
            2 / vz ^ 2 * (∑ i : Fin n, ui i * vi i) ^ 2 := by
        calc ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              ui k * (2 * ui i * ui j * vi k / vz ^ 3 * uij i j)
            = (2 / vz ^ 3) * (∑ k : Fin n, ui k * vi k) *
                (∑ i : Fin n, ui i * ∑ j : Fin n, ui j * uij j i) := by
              conv_rhs => arg 1; rw [Finset.mul_sum]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [huij_symm i j]; field_simp [hvz_pos.ne']
          _ = (2 / vz ^ 3) * (∑ k : Fin n, ui k * vi k) *
                (∑ i : Fin n, ui i * (vz * vi i)) := by
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hvi_eq i]
          _ = 2 / vz ^ 2 * (∑ i : Fin n, ui i * vi i) ^ 2 := by
              have hfac :
                  (∑ i : Fin n, ui i * (vz * vi i)) = vz * ∑ i : Fin n, ui i * vi i := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
              rw [hfac]; field_simp [hvz_pos.ne']
      have hrhs : ∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j =
          (∑ i : Fin n, vi i ^ 2) - (∑ i : Fin n, ui i * vi i) ^ 2 / vz ^ 2 := by
        have hv_vec : ∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j =
            invGraphMetricForm (∇ u z) (WithLp.toLp 2 vi) :=
          sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm (∇ u z) (WithLp.toLp 2 vi)
        rw [hv_vec, invGraphMetricForm_apply, ← hvz_sq, EuclideanSpace.real_norm_sq_eq,
          PiLp.inner_apply]
        have hdot : (∑ i : Fin n, inner ℝ ((∇ u z) i) (WithLp.toLp 2 vi i)) =
            ∑ i : Fin n, ui i * vi i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [ui, mul_comm]
        rw [hdot]
      have hdecomp : ∑ k : Fin n, ui k * (∑ i : Fin n, ∑ j : Fin n,
          ((-(uij i k * ui j + ui i * uij j k) / vz ^ 2 +
            2 * ui i * ui j * vi k / vz ^ 3) * uij i j)) =
          (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ui k * (-(uij i k * ui j) / vz ^ 2 * uij i j)) +
          (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ui k * (-(ui i * uij j k) / vz ^ 2 * uij i j)) +
          (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ui k * (2 * ui i * ui j * vi k / vz ^ 3 * uij i j)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdecomp, hterm1, hterm2, hterm3, hrhs]; ring
    simp only [mul_add, Finset.sum_add_distrib] at hsum0
    linarith [hsum0, hA, hB]
  -- Step 4: Positive semidefiniteness bound on `∑ g^{ij} v_i v_j`.
  have hhess_ge : (∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j) ≤
      ∑ i : Fin n, ∑ j : Fin n, gij i j * ∑ k : Fin n, uij k j * uij k i := by
    have hnonneg : 0 ≤ ∑ k : Fin n,
        invGraphMetricForm (∇ u z) (WithLp.toLp 2 fun i ↦ uij k i - ui k / vz * vi i) :=
      Finset.sum_nonneg fun k _ ↦ le_trans (by positivity) (invGraphMetricForm_bounds _ _).1
    have hexpand : (∑ k : Fin n,
        invGraphMetricForm (∇ u z) (WithLp.toLp 2 fun i ↦ uij k i - ui k / vz * vi i)) =
        (∑ i : Fin n, ∑ j : Fin n, gij i j * ∑ k : Fin n, uij k j * uij k i) -
        (1 + 1 / vz ^ 2) * (∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j) := by
      have hterm (k : Fin n) :
          invGraphMetricForm (∇ u z) (WithLp.toLp 2 fun i ↦ uij k i - ui k / vz * vi i) =
            ∑ i : Fin n, ∑ j : Fin n,
              gij i j * (uij k i - ui k / vz * vi i) * (uij k j - ui k / vz * vi j) :=
        (sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm (∇ u z)
          (WithLp.toLp 2 fun i ↦ uij k i - ui k / vz * vi i)).symm
      simp_rw [hterm]
      have hsplit : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          gij i j * (uij k i - ui k / vz * vi i) * (uij k j - ui k / vz * vi j)) =
          (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, gij i j * uij k i * uij k j) -
          (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, gij i j * uij k i * (ui k / vz * vi j)) -
          (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, gij i j * (ui k / vz * vi i) * uij k j) +
          (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            gij i j * (ui k / vz * vi i) * (ui k / vz * vi j)) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
      have h1 : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, gij i j * uij k i * uij k j) =
          ∑ i : Fin n, ∑ j : Fin n, gij i j * ∑ k : Fin n, uij k j * uij k i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, gij i j * uij k i * (ui k / vz * vi j)) =
          ∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc ∑ k : Fin n, gij i j * uij k i * (ui k / vz * vi j)
            = (gij i j * vi j / vz) * ∑ k : Fin n, ui k * uij k i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (gij i j * vi j / vz) * (vz * vi i) := by rw [← hvi_eq i]
          _ = gij i j * vi i * vi j := by field_simp [hvz_pos.ne']
      have h3 : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, gij i j * (ui k / vz * vi i) * uij k j) =
          ∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc ∑ k : Fin n, gij i j * (ui k / vz * vi i) * uij k j
            = (gij i j * vi i / vz) * ∑ k : Fin n, ui k * uij k j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (gij i j * vi i / vz) * (vz * vi j) := by rw [← hvi_eq j]
          _ = gij i j * vi i * vi j := by field_simp [hvz_pos.ne']
      have h4 : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            gij i j * (ui k / vz * vi i) * (ui k / vz * vi j)) =
          (1 - 1 / vz ^ 2) * (∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j) := by
        have hsum_u : ∑ k : Fin n, (ui k / vz) ^ 2 = 1 - 1 / vz ^ 2 := by
          calc ∑ k : Fin n, (ui k / vz) ^ 2
              = (∑ k : Fin n, ui k ^ 2) / vz ^ 2 := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
            _ = ‖∇ u z‖ ^ 2 / vz ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
            _ = (vz ^ 2 - 1) / vz ^ 2 := by congr 1; linarith [hvz_sq]
            _ = 1 - 1 / vz ^ 2 := by field_simp [hvz_pos.ne']
        rw [← hsum_u, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, h1, h2, h3, h4]; ring
    have hq_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j := by
      have : ∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j =
          invGraphMetricForm (∇ u z) (WithLp.toLp 2 vi) :=
        sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm (∇ u z) (WithLp.toLp 2 vi)
      rw [this]
      exact le_trans (by positivity) (invGraphMetricForm_bounds _ _).1
    have hinv_nn : 0 ≤ 1 / vz ^ 2 := by positivity
    nlinarith [hnonneg, hexpand, hq_nn, hinv_nn]
  -- Step 5: Combine `hvij_id`, `hthird_eval`, and `hhess_ge`.
  have hcombine :
      (∑ i : Fin n, ∑ j : Fin n, gij i j * vi i * vi j) +
      vz * (∑ i : Fin n, ∑ j : Fin n, gij i j * vij i j) =
      (∑ i : Fin n, ∑ j : Fin n, gij i j * ∑ k : Fin n, uij k j * uij k i) +
      (∑ i : Fin n, ∑ j : Fin n, gij i j * ∑ k : Fin n, ui k * uijk i j k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := hvij_id i j
    linear_combination gij i j * h
  linarith [hcombine, hthird_eval, hhess_ge]

private lemma sndFDeriv_mul_apply {n : ℕ} {f g : E n → ℝ} {z : E n}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (i j : Fin n) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y * g y)) z (eb i) (eb j) =
      fderiv ℝ (fderiv ℝ f) z (eb i) (eb j) * g z +
      fderiv ℝ f z (eb i) * fderiv ℝ g z (eb j) +
      fderiv ℝ f z (eb j) * fderiv ℝ g z (eb i) +
      f z * fderiv ℝ (fderiv ℝ g) z (eb i) (eb j) := by
  have hfg : ContDiffAt ℝ 2 (fun y ↦ f y * g y) z := hf.mul hg
  have hev : (fun y ↦ fderiv ℝ (fun x ↦ f x * g x) y (eb i)) =ᶠ[𝓝 z]
      fun y ↦ fderiv ℝ f y (eb i) * g y + f y * fderiv ℝ g y (eb i) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    have hd := (hfy.differentiableAt (by simp)).hasFDerivAt.fun_mul
      (hgy.differentiableAt (by simp)).hasFDerivAt
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hd1 := (hf.hasFDerivAt_fderiv_apply le_rfl (eb i)).fun_mul
    (hg.differentiableAt (by simp)).hasFDerivAt
  have hd2 := (hf.differentiableAt (by simp)).hasFDerivAt.fun_mul
    (hg.hasFDerivAt_fderiv_apply le_rfl (eb i))
  have heval := congrArg (fun L : E n →L[ℝ] ℝ ↦ L (eb j)) hev.fderiv_eq
  rw [(hfg.hasFDerivAt_fderiv_apply le_rfl (eb i)).fderiv, (hd1.fun_add hd2).fderiv] at heval
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul] at heval
  rw [hfg.isSymmSndFDerivAt (by simp) (eb j) (eb i),
    hf.isSymmSndFDerivAt (by simp) (eb j) (eb i),
    hg.isSymmSndFDerivAt (by simp) (eb j) (eb i)] at heval
  linarith

private lemma sndFDeriv_exp_sub_one_apply {n : ℕ} {φ : E n → ℝ} {z : E n} {K : ℝ}
    (hφ : ContDiffAt ℝ 2 φ z) (i j : Fin n) :
    fderiv ℝ (fderiv ℝ (fun y ↦ Real.exp (K * φ y) - 1)) z (eb i) (eb j) =
      K * Real.exp (K * φ z) *
        (K * fderiv ℝ φ z (eb i) * fderiv ℝ φ z (eb j) +
          fderiv ℝ (fderiv ℝ φ) z (eb i) (eb j)) := by
  have hg : ContDiffAt ℝ 2 (fun y ↦ Real.exp (K * φ y) - 1) z :=
    ((Real.contDiff_exp.contDiffAt.of_le le_top).comp z (contDiffAt_const.mul hφ)).sub
      contDiffAt_const
  have hev : (fun y ↦ fderiv ℝ (fun x ↦ Real.exp (K * φ x) - 1) y (eb i)) =ᶠ[𝓝 z]
      fun y ↦ K * Real.exp (K * φ y) * fderiv ℝ φ y (eb i) := by
    filter_upwards [hφ.eventually (by simp)] with y hy
    have hKφ := (hy.differentiableAt (by simp)).hasFDerivAt.const_mul K
    have hexp := (Real.hasDerivAt_exp (K * φ y)).comp_hasFDerivAt y hKφ
    dsimp only [Function.comp_def] at hexp
    have hsub := hexp.fun_sub (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) y)
    rw [hsub.fderiv]
    simp only [smul_apply, smul_eq_mul, sub_zero]
    ring
  have hKφz := (hφ.differentiableAt (by simp)).hasFDerivAt.const_mul K
  have hexpz := ((Real.hasDerivAt_exp (K * φ z)).comp_hasFDerivAt z hKφz).const_mul K
  dsimp only [Function.comp_def] at hexpz
  have hφi := hφ.hasFDerivAt_fderiv_apply le_rfl (eb i)
  have heval := congrArg (fun L : E n →L[ℝ] ℝ ↦ L (eb j)) hev.fderiv_eq
  rw [(hg.hasFDerivAt_fderiv_apply le_rfl (eb i)).fderiv, (hexpz.fun_mul hφi).fderiv] at heval
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul] at heval
  rw [hg.isSymmSndFDerivAt (by simp) (eb j) (eb i),
    hφ.isSymmSndFDerivAt (by simp) (eb j) (eb i)] at heval
  linarith

private lemma fderiv_norm_sq_sub {n : ℕ} {x₀ z : E n} (i : Fin n) :
    fderiv ℝ (fun y : E n ↦ ‖y - x₀‖ ^ 2) z (eb i) = 2 * (z i - x₀ i) := by
  have heq : (fun y : E n ↦ ‖y - x₀‖ ^ 2) = fun y ↦ ∑ k : Fin n, (y k - x₀ k) ^ 2 := by
    ext y; rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  have hterm (k : Fin n) : HasFDerivAt (fun y : E n ↦ (y k - x₀ k) ^ 2)
      ((2 * (z k - x₀ k)) • EuclideanSpace.proj (𝕜 := ℝ) k) z := by
    have hsub : HasFDerivAt (fun y : E n ↦ y k - x₀ k) (EuclideanSpace.proj (𝕜 := ℝ) k) z := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := z) |>.fun_sub
        (hasFDerivAt_const (𝕜 := ℝ) (x₀ k) z)
    simpa [pow_one] using hsub.pow 2
  rw [heq, (HasFDerivAt.fun_sum fun k _ ↦ hterm k).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hproj (k : Fin n) : EuclideanSpace.proj (𝕜 := ℝ) k (eb i) = if k = i then 1 else 0 := by
    change (EuclideanSpace.single i (1 : ℝ)) k = if k = i then 1 else 0
    simp [eq_comm]
  simp [hproj]

private lemma sndFDeriv_norm_sq_sub {n : ℕ} {x₀ z : E n} (i j : Fin n) :
    fderiv ℝ (fderiv ℝ (fun y : E n ↦ ‖y - x₀‖ ^ 2)) z (eb i) (eb j) =
      if i = j then 2 else 0 := by
  have hcd : ContDiffAt ℝ 2 (fun y : E n ↦ ‖y - x₀‖ ^ 2) z := by
    have heq : (fun y : E n ↦ ‖y - x₀‖ ^ 2) = fun y ↦ ∑ k : Fin n, (y k - x₀ k) ^ 2 := by
      ext y; rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [heq]
    exact ContDiffAt.sum fun k _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.of_le le_top).sub
        contDiffAt_const).pow 2
  have heq : (fun y : E n ↦ fderiv ℝ (fun x : E n ↦ ‖x - x₀‖ ^ 2) y (eb i)) =
      fun y ↦ 2 * (y i - x₀ i) := by
    ext y; exact fderiv_norm_sq_sub i
  have hd : HasFDerivAt (fun y : E n ↦ 2 * (y i - x₀ i))
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
    have hsub : HasFDerivAt (fun y : E n ↦ y i - x₀ i) (EuclideanSpace.proj (𝕜 := ℝ) i) z := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z) |>.fun_sub
        (hasFDerivAt_const (𝕜 := ℝ) (x₀ i) z)
    exact hsub.const_mul 2
  have heval := congrArg (fun L : E n →L[ℝ] ℝ ↦ L (eb j)) (congrArg (fderiv ℝ · z) heq)
  rw [(hcd.hasFDerivAt_fderiv_apply le_rfl (eb i)).fderiv, hd.fderiv] at heval
  simp only [ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul] at heval
  rw [hcd.isSymmSndFDerivAt (by simp) (eb j) (eb i)] at heval
  have hproj : EuclideanSpace.proj (𝕜 := ℝ) i (eb j) = if i = j then 1 else 0 := by
    change (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0
    simp
  rw [heval, hproj]
  split_ifs <;> ring

private lemma korevaar_area_bound_at_max {n : ℕ} (hn : 0 < n)
    {p aVec : E n} {r M v : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hv_pos : 0 < v)
    (hv_sq : v ^ 2 = 1 + ‖p‖ ^ 2)
    (hna : ‖aVec‖ ≤ 3 / r)
    (hineq : (512 * (n : ℝ) * M ^ 2 / r ^ 2) *
      invGraphMetricForm p (aVec + (-(1 / (4 * M))) • p) - 4 * (n : ℝ) / r ^ 2 ≤ 0) :
    v ≤ max 2 (48 * M / r) := by
  by_contra hgt
  push Not at hgt
  have hv_gt2 : 2 < v := (le_max_left _ _).trans_lt hgt
  have hv_gt48 : 48 * M / r < v := (le_max_right _ _).trans_lt hgt
  let bVec : E n := (-(1 / (4 * M))) • p
  have hQ_a : 0 ≤ invGraphMetricForm p aVec :=
    le_trans (by positivity) (invGraphMetricForm_bounds p aVec).1
  have hnsq : ‖p‖ ^ 2 = v ^ 2 - 1 := by linarith only [hv_sq]
  have hQ_b : invGraphMetricForm p bVec = (1 - 1 / v ^ 2) / (16 * M ^ 2) := by
    rw [invGraphMetricForm_apply]
    have hnb : ‖bVec‖ ^ 2 = ‖p‖ ^ 2 / (16 * M ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 1 / (4 * M)),
        mul_pow]
      ring
    have hin : ⟪p, bVec⟫_ℝ = -(‖p‖ ^ 2 / (4 * M)) := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]; ring
    rw [hnb, hin, ← hv_sq, hnsq]
    field_simp [hv_pos.ne', hM.ne']; ring
  have hcross_eq : invGraphMetricForm p (aVec + bVec) =
      invGraphMetricForm p aVec + invGraphMetricForm p bVec -
        2 * ⟪aVec, p⟫_ℝ / (4 * M * v ^ 2) := by
    simp only [invGraphMetricForm_apply, norm_add_sq_real, inner_add_right, ← hv_sq]
    have hin_ab : ⟪aVec, bVec⟫_ℝ = -(1 / (4 * M)) * ⟪aVec, p⟫_ℝ := by
      rw [inner_smul_right]
    have hin_pb : ⟪p, bVec⟫_ℝ = -(1 / (4 * M)) * ‖p‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hin_ab, hin_pb, real_inner_comm p aVec, hnsq]
    field_simp [hv_pos.ne', hM.ne']; ring
  have hnp : ‖p‖ ≤ v := by
    have : ‖p‖ ^ 2 ≤ v ^ 2 := by linarith only [hv_sq]
    nlinarith only [this, norm_nonneg p, hv_pos]
  have habs_cross : |2 * ⟪aVec, p⟫_ℝ / (4 * M * v ^ 2)| ≤ 1 / (32 * M ^ 2) := by
    have h1 : |⟪aVec, p⟫_ℝ| ≤ (3 / r) * v :=
      (abs_real_inner_le_norm aVec p).trans
        (mul_le_mul hna hnp (norm_nonneg _) (by positivity))
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < 4 * M * v ^ 2)]
    calc 2 * |⟪aVec, p⟫_ℝ| / (4 * M * v ^ 2)
        ≤ 2 * ((3 / r) * v) / (4 * M * v ^ 2) :=
          div_le_div_of_nonneg_right (by linarith only [h1]) (by positivity)
      _ = 3 / (2 * M * r * v) := by field_simp [hr.ne', hM.ne', hv_pos.ne']; ring
      _ ≤ 3 / (2 * M * r * (48 * M / r)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hv_gt48.le (by positivity)
      _ = 1 / (32 * M ^ 2) := by field_simp [hr.ne', hM.ne']; ring
  have hQb_ge : 3 / (64 * M ^ 2) ≤ invGraphMetricForm p bVec := by
    rw [hQ_b]
    have hv4 : 4 ≤ v ^ 2 := by nlinarith only [hv_gt2]
    have hinv : 1 / v ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hv4
    have hnum : (3 / 4 : ℝ) ≤ 1 - 1 / v ^ 2 := by linarith only [hinv]
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 16 * M ^ 2)
    have h34 : (3 / 4 : ℝ) / (16 * M ^ 2) = 3 / (64 * M ^ 2) := by ring
    linarith only [hdiv, h34]
  have hQ_ab_ge : 1 / (64 * M ^ 2) ≤ invGraphMetricForm p (aVec + bVec) := by
    have hle := (abs_le.mp habs_cross).2
    have hsub : 3 / (64 * M ^ 2) - 1 / (32 * M ^ 2) = 1 / (64 * M ^ 2) := by ring
    linarith only [hcross_eq, hQ_a, hQb_ge, hle, hsub]
  have hKQ_ge : 8 * (n : ℝ) / r ^ 2 ≤
      (512 * (n : ℝ) * M ^ 2 / r ^ 2) * invGraphMetricForm p (aVec + bVec) := by
    have hmul := mul_le_mul_of_nonneg_left hQ_ab_ge
      (by positivity : 0 ≤ 512 * (n : ℝ) * M ^ 2 / r ^ 2)
    have hsimp : (512 * (n : ℝ) * M ^ 2 / r ^ 2) * (1 / (64 * M ^ 2)) = 8 * (n : ℝ) / r ^ 2 := by
      field_simp [hr.ne', hM.ne']; ring
    linarith only [hmul, hsimp]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos_r2 : 0 < 4 * (n : ℝ) / r ^ 2 := by positivity
  have h8 : 8 * (n : ℝ) / r ^ 2 = 2 * (4 * (n : ℝ) / r ^ 2) := by ring
  linarith only [hineq, hKQ_ge, hpos_r2, h8]

/-- **Korevaar's interior gradient estimate (1986)** on `ℝⁿ`: if `u` is a `C³` minimal graph on
`Metric.ball x₀ r` with `|u| ≤ M`, then `‖∇ u x₀‖` is bounded explicitly in terms of `n` and
`M / r`. -/
theorem norm_gradient_le_of_graphMeanCurvature_eq_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M)
    (hu : ContDiffOn ℝ 3 u (Metric.ball x₀ r))
    (hH : ∀ z ∈ Metric.ball x₀ r, graphMeanCurvature u z = 0)
    (hbd : ∀ z ∈ Metric.ball x₀ r, |u z| ≤ M) :
    ‖∇ u x₀‖ ≤ (Real.exp (256 * (n : ℝ) * M ^ 2 / r ^ 2) + 1) * max 2 (48 * M / r) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : ∇ u x₀ = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set K : ℝ := 512 * (n : ℝ) * M ^ 2 / r ^ 2
  have hK_pos : 0 < K := by positivity
  let φ : E n → ℝ := fun z ↦ 1 / 2 - 2 * ‖z - x₀‖ ^ 2 / r ^ 2 + (u x₀ - u z) / (4 * M)
  let g : E n → ℝ := fun z ↦ Real.exp (K * φ z) - 1
  let v : E n → ℝ := graphAreaElement u
  let h : E n → ℝ := fun z ↦ max (g z) 0 * v z
  have hsub_ball : Metric.closedBall x₀ (3 * r / 4) ⊆ Metric.ball x₀ r :=
    Metric.closedBall_subset_ball (by linarith)
  have hu_cont : ContinuousOn u (Metric.ball x₀ r) := hu.continuousOn
  have hv_cont : ContinuousOn v (Metric.ball x₀ r) := fun z hz ↦
    (contDiffAt_graphAreaElement (hu.contDiffAt (isOpen_ball.mem_nhds hz))).continuousAt
      |>.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Metric.ball x₀ r) := by
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.sub ?_
      exact ((continuousOn_const.mul ((continuous_id.sub continuous_const).norm.pow 2
        |>.continuousOn)).div_const _)
    · exact (continuousOn_const.sub hu_cont).div_const _
  have hh_cont : ContinuousOn h (Metric.closedBall x₀ (3 * r / 4)) := by
    have hg_cont : ContinuousOn g (Metric.closedBall x₀ (3 * r / 4)) :=
      ((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hφ_cont.mono hsub_ball))).sub continuousOn_const)
    exact (hg_cont.sup continuousOn_const).mul (hv_cont.mono hsub_ball)
  have hne : (Metric.closedBall x₀ (3 * r / 4)).Nonempty :=
    ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
    (isCompact_closedBall x₀ (3 * r / 4)).exists_isMaxOn hne hh_cont
  have hφ_x₀ : φ x₀ = 1 / 2 := by simp [φ]
  have hx₀_mem : x₀ ∈ Metric.closedBall x₀ (3 * r / 4) := Metric.mem_closedBall_self (by positivity)
  have hKhalf_pos : 0 < K / 2 := by positivity
  have hexp_half_gt : 1 < Real.exp (K / 2) := Real.one_lt_exp_iff.mpr hKhalf_pos
  have hg_x₀ : g x₀ = Real.exp (K / 2) - 1 := by
    dsimp only [g]; rw [hφ_x₀]; ring_nf
  have hh_x₀_eq : h x₀ = (Real.exp (K / 2) - 1) * v x₀ := by
    dsimp only [h]; rw [hg_x₀, max_eq_left (by linarith)]
  have hh_x₀_pos : 0 < h x₀ := by
    rw [hh_x₀_eq]; exact mul_pos (by linarith) (graphAreaElement_pos u x₀)
  have hh_z₀_ge : h x₀ ≤ h z₀ := hz₀_max hx₀_mem
  have hh_z₀_pos : 0 < h z₀ := lt_of_lt_of_le hh_x₀_pos hh_z₀_ge
  have hg_z₀_pos : 0 < g z₀ := by
    by_contra hle
    push Not at hle
    have : h z₀ = 0 := by dsimp only [h]; rw [max_eq_right hle, zero_mul]
    linarith only [hh_z₀_pos, this]
  have hφ_z₀_pos : 0 < φ z₀ := by
    have : 1 < Real.exp (K * φ z₀) := by
      linarith only [hg_z₀_pos, show g z₀ = Real.exp (K * φ z₀) - 1 from rfl]
    exact (mul_pos_iff_of_pos_left hK_pos).mp (Real.one_lt_exp_iff.mp this)
  have hz₀_dist : ‖z₀ - x₀‖ < 3 * r / 4 := by
    have hle_rad : ‖z₀ - x₀‖ ≤ 3 * r / 4 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz₀_mem
    by_contra hge
    push Not at hge
    have hx₀_ball : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
    have hz₀_ball : z₀ ∈ Metric.ball x₀ r := hsub_ball hz₀_mem
    have hu_diff : u x₀ - u z₀ ≤ 2 * M := by
      have h1 := abs_le.mp (hbd x₀ hx₀_ball)
      have h2 := abs_le.mp (hbd z₀ hz₀_ball)
      linarith only [h1.2, h2.1]
    have hnorm_sq : (9 / 16 : ℝ) * r ^ 2 ≤ ‖z₀ - x₀‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * r / 4) hge 2
      linarith only [this, show (3 * r / 4) ^ 2 = (9 / 16 : ℝ) * r ^ 2 by ring]
    have hterm1 : 9 / 8 ≤ 2 * ‖z₀ - x₀‖ ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (pow_pos hr 2)]; linarith only [hnorm_sq]
    have hterm2 : (u x₀ - u z₀) / (4 * M) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 4 * M)]; linarith only [hu_diff]
    have hφ_neg : φ z₀ ≤ -1 / 8 := by dsimp only [φ]; linarith only [hterm1, hterm2]
    linarith only [hφ_z₀_pos, hφ_neg]
  have hz₀_ball : z₀ ∈ Metric.ball x₀ r := hsub_ball hz₀_mem
  have hu3_z₀ : ContDiffAt ℝ 3 u z₀ := hu.contDiffAt (isOpen_ball.mem_nhds hz₀_ball)
  have hu2_z₀ : ContDiffAt ℝ 2 u z₀ := hu3_z₀.of_le (by norm_num)
  have hv2_z₀ : ContDiffAt ℝ 2 v z₀ := contDiffAt_graphAreaElement hu3_z₀
  have hnorm_cd : ContDiffAt ℝ 2 (fun y : E n ↦ ‖y - x₀‖ ^ 2) z₀ := by
    have heq : (fun y : E n ↦ ‖y - x₀‖ ^ 2) = fun y ↦ ∑ k : Fin n, (y k - x₀ k) ^ 2 := by
      ext y; rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [heq]
    exact ContDiffAt.sum fun k _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.of_le le_top).sub
        contDiffAt_const).pow 2
  have hφ2_z₀ : ContDiffAt ℝ 2 φ z₀ := by
    refine (contDiffAt_const.sub ((contDiffAt_const.mul hnorm_cd).div_const _)).add ?_
    exact (contDiffAt_const.sub hu2_z₀).div_const _
  have hg2_z₀ : ContDiffAt ℝ 2 g z₀ :=
    ((Real.contDiff_exp.contDiffAt.of_le le_top).comp z₀ (contDiffAt_const.mul hφ2_z₀)).sub
      contDiffAt_const
  have hf2_z₀ : ContDiffAt ℝ 2 (fun y ↦ g y * v y) z₀ := hg2_z₀.mul hv2_z₀
  have hf_lmax : IsLocalMax (fun y ↦ g y * v y) z₀ := by
    have hmem_open : Metric.ball x₀ (3 * r / 4) ∈ 𝓝 z₀ :=
      isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hz₀_dist)
    have hg_nhds : ∀ᶠ y in 𝓝 z₀, 0 < g y :=
      hg2_z₀.continuousAt.eventually (Ioi_mem_nhds hg_z₀_pos)
    filter_upwards [hmem_open, hg_nhds] with y hy hy_g
    have hle : h y ≤ h z₀ := hz₀_max (Metric.ball_subset_closedBall hy)
    simpa [h, max_eq_left hy_g.le, max_eq_left hg_z₀_pos.le] using hle
  have hgrad_zero : ∀ i : Fin n,
      fderiv ℝ g z₀ (eb i) * v z₀ + g z₀ * fderiv ℝ v z₀ (eb i) = 0 := by
    intro i
    have hd := (hg2_z₀.differentiableAt (by simp)).hasFDerivAt.fun_mul
      (hv2_z₀.differentiableAt (by simp)).hasFDerivAt
    have h0 := congrArg (fun L : E n →L[ℝ] ℝ ↦ L (eb i)) hf_lmax.fderiv_eq_zero
    rw [hd.fderiv] at h0
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul] at h0
    linarith only [h0]
  have hsec_nonpos : ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
      fderiv ℝ (fderiv ℝ (fun y ↦ g y * v y)) z₀ (eb i) (eb j) ≤ 0 :=
    sum_mul_fderiv_fderiv_nonpos_of_isLocalMax
      (invGraphMetricMatrix_posDef (∇ u z₀)).posSemidef hf2_z₀ hf_lmax
  have hg_hess_nonpos : ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
      fderiv ℝ (fderiv ℝ g) z₀ (eb i) (eb j) ≤ 0 := by
    have hv_ineq : 2 * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
        fderiv ℝ v z₀ (eb i) * fderiv ℝ v z₀ (eb j)) ≤
        v z₀ * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
          fderiv ℝ (fderiv ℝ v) z₀ (eb i) (eb j)) :=
      two_mul_quad_fderiv_graphAreaElement_le isOpen_ball hz₀_ball hu hH
    have hvz_pos : 0 < v z₀ := graphAreaElement_pos u z₀
    have hexpand : ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ g y * v y)) z₀ (eb i) (eb j) =
        v z₀ * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
          fderiv ℝ (fderiv ℝ g) z₀ (eb i) (eb j)) +
        g z₀ * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
          fderiv ℝ (fderiv ℝ v) z₀ (eb i) (eb j)) +
        2 * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
          fderiv ℝ g z₀ (eb i) * fderiv ℝ v z₀ (eb j)) := by
      have hsymm_term : ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
          (fderiv ℝ g z₀ (eb j) * fderiv ℝ v z₀ (eb i)) =
          ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
            fderiv ℝ g z₀ (eb i) * fderiv ℝ v z₀ (eb j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym : invGraphMetricMatrix (∇ u z₀) j i = invGraphMetricMatrix (∇ u z₀) i j := by
          have := congrFun (congrFun (invGraphMetricMatrix_isSymm (∇ u z₀)) i) j
          simpa [Matrix.transpose_apply] using this
        rw [hsym]; ring
      have hbody : ∀ i j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ g y * v y)) z₀ (eb i) (eb j) =
          v z₀ * (invGraphMetricMatrix (∇ u z₀) i j * fderiv ℝ (fderiv ℝ g) z₀ (eb i) (eb j)) +
          g z₀ * (invGraphMetricMatrix (∇ u z₀) i j * fderiv ℝ (fderiv ℝ v) z₀ (eb i) (eb j)) +
          invGraphMetricMatrix (∇ u z₀) i j * fderiv ℝ g z₀ (eb i) * fderiv ℝ v z₀ (eb j) +
          invGraphMetricMatrix (∇ u z₀) i j * (fderiv ℝ g z₀ (eb j) * fderiv ℝ v z₀ (eb i)) := by
        intro i j; rw [sndFDeriv_mul_apply hg2_z₀ hv2_z₀ i j]; ring
      simp only [hbody, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [hsymm_term]
    have hcross : ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
        fderiv ℝ g z₀ (eb i) * fderiv ℝ v z₀ (eb j) =
        -(g z₀ / v z₀) * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
          fderiv ℝ v z₀ (eb i) * fderiv ℝ v z₀ (eb j)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hgi : fderiv ℝ g z₀ (eb i) = -(g z₀ / v z₀) * fderiv ℝ v z₀ (eb i) := by
        have h0 := hgrad_zero i
        field_simp [hvz_pos.ne']; linarith only [h0]
      rw [hgi]; ring
    have hcancel :
        g z₀ * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
          fderiv ℝ (fderiv ℝ v) z₀ (eb i) (eb j)) +
        2 * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
          fderiv ℝ g z₀ (eb i) * fderiv ℝ v z₀ (eb j)) ≥ 0 := by
      rw [hcross]
      have hmul := mul_le_mul_of_nonneg_left hv_ineq (div_nonneg hg_z₀_pos.le hvz_pos.le)
      have hsimp : g z₀ / v z₀ * (v z₀ * ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ u z₀) i j * fderiv ℝ (fderiv ℝ v) z₀ (eb i) (eb j)) =
          g z₀ * ∑ i : Fin n, ∑ j : Fin n,
            invGraphMetricMatrix (∇ u z₀) i j * fderiv ℝ (fderiv ℝ v) z₀ (eb i) (eb j) := by
        field_simp [hvz_pos.ne']
      linarith only [hmul, hsimp]
    have hprod_le : v z₀ * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
        fderiv ℝ (fderiv ℝ g) z₀ (eb i) (eb j)) ≤ 0 := by
      linarith only [hsec_nonpos, hexpand, hcancel]
    nlinarith only [hvz_pos, hprod_le]
  have hφ_ineq : K * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
      fderiv ℝ φ z₀ (eb i) * fderiv ℝ φ z₀ (eb j)) +
      (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
        fderiv ℝ (fderiv ℝ φ) z₀ (eb i) (eb j)) ≤ 0 := by
    have hfact : ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
        fderiv ℝ (fderiv ℝ g) z₀ (eb i) (eb j) =
        (K * Real.exp (K * φ z₀)) *
          (K * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
            fderiv ℝ φ z₀ (eb i) * fderiv ℝ φ z₀ (eb j)) +
          (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
            fderiv ℝ (fderiv ℝ φ) z₀ (eb i) (eb j))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sndFDeriv_exp_sub_one_apply hφ2_z₀ i j]; ring
    have hpos_fac : 0 < K * Real.exp (K * φ z₀) := mul_pos hK_pos (Real.exp_pos _)
    nlinarith only [hg_hess_nonpos, hfact, hpos_fac]
  have hφ_alt : φ = fun z ↦ 1 / 2 - (2 / r ^ 2) * ‖z - x₀‖ ^ 2 +
      (1 / (4 * M)) * (u x₀ - u z) := by
    ext z; dsimp only [φ]; ring
  have hφ_d (i : Fin n) : fderiv ℝ φ z₀ (eb i) =
      -(4 / r ^ 2) * (z₀ i - x₀ i) - (∇ u z₀ i) / (4 * M) := by
    have h1 := (hnorm_cd.differentiableAt (by simp)).hasFDerivAt.const_mul (2 / r ^ 2)
    have h2 := ((hasFDerivAt_const (𝕜 := ℝ) (u x₀) z₀).fun_sub
      (hu2_z₀.differentiableAt (by simp)).hasFDerivAt).const_mul (1 / (4 * M))
    have htot := ((hasFDerivAt_const (𝕜 := ℝ) (1 / 2 : ℝ) z₀).fun_sub h1).fun_add h2
    rw [hφ_alt, htot.fderiv]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, zero_sub, fderiv_norm_sq_sub]
    rw [gradient_euclidean_apply]; dsimp only [eb]
    field_simp [hr.ne', hM.ne']; ring
  have hφ_dd (i j : Fin n) : fderiv ℝ (fderiv ℝ φ) z₀ (eb i) (eb j) =
      -(4 / r ^ 2) * (if i = j then 1 else 0) -
        fderiv ℝ (fderiv ℝ u) z₀ (eb i) (eb j) / (4 * M) := by
    have hev : (fun y ↦ fderiv ℝ φ y (eb i)) =ᶠ[𝓝 z₀]
        fun y ↦ -(4 / r ^ 2) * (y i - x₀ i) - (1 / (4 * M)) * fderiv ℝ u y (eb i) := by
      filter_upwards [isOpen_ball.mem_nhds hz₀_ball] with y hy
      have hu2_y : ContDiffAt ℝ 2 u y :=
        (hu.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num)
      have hnorm_y : ContDiffAt ℝ 2 (fun x : E n ↦ ‖x - x₀‖ ^ 2) y := by
        have heq : (fun x : E n ↦ ‖x - x₀‖ ^ 2) = fun x ↦ ∑ k : Fin n, (x k - x₀ k) ^ 2 := by
          ext x; rw [EuclideanSpace.real_norm_sq_eq]; rfl
        rw [heq]
        exact ContDiffAt.sum fun k _ ↦
          (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.of_le le_top).sub
            contDiffAt_const).pow 2
      have h1 := (hnorm_y.differentiableAt (by simp)).hasFDerivAt.const_mul (2 / r ^ 2)
      have h2 := ((hasFDerivAt_const (𝕜 := ℝ) (u x₀) y).fun_sub
        (hu2_y.differentiableAt (by simp)).hasFDerivAt).const_mul (1 / (4 * M))
      have htot := ((hasFDerivAt_const (𝕜 := ℝ) (1 / 2 : ℝ) y).fun_sub h1).fun_add h2
      rw [hφ_alt, htot.fderiv]
      simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, zero_sub, fderiv_norm_sq_sub]
      field_simp [hr.ne', hM.ne']; ring
    have hd1 : HasFDerivAt (fun y : E n ↦ -(4 / r ^ 2) * (y i - x₀ i))
        ((-(4 / r ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) i) z₀ := by
      have hsub : HasFDerivAt (fun y : E n ↦ y i - x₀ i) (EuclideanSpace.proj (𝕜 := ℝ) i) z₀ := by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z₀) |>.fun_sub
          (hasFDerivAt_const (𝕜 := ℝ) (x₀ i) z₀)
      exact hsub.const_mul _
    have hd2 := (hu2_z₀.hasFDerivAt_fderiv_apply le_rfl (eb i)).const_mul (1 / (4 * M))
    have heval := congrArg (fun L : E n →L[ℝ] ℝ ↦ L (eb j)) hev.fderiv_eq
    rw [(hφ2_z₀.hasFDerivAt_fderiv_apply le_rfl (eb i)).fderiv, (hd1.fun_sub hd2).fderiv] at heval
    simp only [ContinuousLinearMap.flip_apply, sub_apply, smul_apply, smul_eq_mul] at heval
    rw [hφ2_z₀.isSymmSndFDerivAt (by simp) (eb j) (eb i),
      hu2_z₀.isSymmSndFDerivAt (by simp) (eb j) (eb i)] at heval
    have hproj : EuclideanSpace.proj (𝕜 := ℝ) i (eb j) = if i = j then 1 else 0 := by
      change (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0
      simp
    rw [heval, hproj]; ring
  have hlap_ge : -(4 * (n : ℝ) / r ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
        fderiv ℝ (fderiv ℝ φ) z₀ (eb i) (eb j) := by
    have hmse : ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
        fderiv ℝ (fderiv ℝ u) z₀ (eb i) (eb j) = 0 := by
      have hH0 := hH z₀ hz₀_ball
      rw [graphMeanCurvature_eq_sum hu2_z₀, mul_eq_zero] at hH0
      exact hH0.resolve_left (inv_ne_zero (graphAreaElement_ne_zero u z₀))
    have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
        fderiv ℝ (fderiv ℝ φ) z₀ (eb i) (eb j) =
        -(4 / r ^ 2) * ∑ i : Fin n, invGraphMetricMatrix (∇ u z₀) i i := by
      have h1 : ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
          fderiv ℝ (fderiv ℝ φ) z₀ (eb i) (eb j) =
          -(4 / r ^ 2) * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
            (if i = j then (1 : ℝ) else 0)) -
          (1 / (4 * M)) * (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
            fderiv ℝ (fderiv ℝ u) z₀ (eb i) (eb j)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hφ_dd i j]; ring
      rw [h1, hmse, mul_zero, sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_ite]
    have htrace : ∑ i : Fin n, invGraphMetricMatrix (∇ u z₀) i i ≤ n := by
      calc ∑ i : Fin n, invGraphMetricMatrix (∇ u z₀) i i
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [invGraphMetricMatrix_apply]; simp only [↓reduceIte]
            have : 0 ≤ (∇ u z₀ i) * (∇ u z₀ i) / (1 + ‖∇ u z₀‖ ^ 2) :=
              div_nonneg (mul_self_nonneg _) (by positivity)
            linarith only [this]
        _ = n := by simp
    rw [hsum_eq]
    have hcoef : 0 < 4 / r ^ 2 := by positivity
    have h4n : -(4 * (n : ℝ) / r ^ 2) = -(4 / r ^ 2) * n := by ring
    nlinarith only [htrace, hcoef, h4n]
  have hv_z₀_le : v z₀ ≤ max 2 (48 * M / r) := by
    let aVec : E n := (-(4 / r ^ 2)) • (z₀ - x₀)
    have hgrad_vec : ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u z₀) i j *
        fderiv ℝ φ z₀ (eb i) * fderiv ℝ φ z₀ (eb j) =
        invGraphMetricForm (∇ u z₀) (aVec + (-(1 / (4 * M))) • ∇ u z₀) := by
      rw [← sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoord (k : Fin n) :
          fderiv ℝ φ z₀ (eb k) = (aVec + (-(1 / (4 * M))) • ∇ u z₀) k := by
        rw [hφ_d k]
        simp only [aVec, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      rw [hcoord i, hcoord j]
    have hna : ‖aVec‖ ≤ 3 / r := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 4 / r ^ 2)]
      calc 4 / r ^ 2 * ‖z₀ - x₀‖ ≤ 4 / r ^ 2 * (3 * r / 4) :=
            mul_le_mul_of_nonneg_left hz₀_dist.le (by positivity)
        _ = 3 / r := by field_simp [hr.ne']
    have hineq : (512 * (n : ℝ) * M ^ 2 / r ^ 2) *
        invGraphMetricForm (∇ u z₀) (aVec + (-(1 / (4 * M))) • ∇ u z₀) -
          4 * (n : ℝ) / r ^ 2 ≤ 0 := by
      dsimp only [K] at hφ_ineq
      rw [hgrad_vec] at hφ_ineq
      linarith only [hφ_ineq, hlap_ge]
    exact korevaar_area_bound_at_max hn hr hM (graphAreaElement_pos u z₀)
      (sq_graphAreaElement u z₀) hna hineq
  have hφ_z₀_le : φ z₀ ≤ 1 := by
    have hx₀_ball : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
    have h1 := abs_le.mp (hbd x₀ hx₀_ball)
    have h2 := abs_le.mp (hbd z₀ hz₀_ball)
    have hterm2 : (u x₀ - u z₀) / (4 * M) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 4 * M)]; linarith only [h1.2, h2.1]
    have hterm1 : 0 ≤ 2 * ‖z₀ - x₀‖ ^ 2 / r ^ 2 := by positivity
    dsimp only [φ]; linarith only [hterm1, hterm2]
  have hg_z₀_le : g z₀ ≤ Real.exp K - 1 := by
    dsimp only [g]
    have : K * φ z₀ ≤ K := by nlinarith only [hK_pos, hφ_z₀_le]
    linarith only [Real.exp_le_exp.mpr this]
  have hh_z₀_le : h z₀ ≤ (Real.exp K - 1) * v z₀ := by
    dsimp only [h]
    rw [max_eq_left hg_z₀_pos.le]
    exact mul_le_mul_of_nonneg_right hg_z₀_le (graphAreaElement_pos u z₀).le
  have hfac_exp : Real.exp K - 1 = (Real.exp (K / 2) - 1) * (Real.exp (K / 2) + 1) := by
    have hsq : Real.exp (K / 2) * Real.exp (K / 2) = Real.exp K := by
      rw [← Real.exp_add]; congr 1; ring
    linarith only [hsq, show (Real.exp (K / 2) - 1) * (Real.exp (K / 2) + 1) =
      Real.exp (K / 2) * Real.exp (K / 2) - 1 by ring]
  have hv_x₀_le : v x₀ ≤ (Real.exp (K / 2) + 1) * v z₀ := by
    have h1 : (Real.exp (K / 2) - 1) * v x₀ ≤
        (Real.exp (K / 2) - 1) * ((Real.exp (K / 2) + 1) * v z₀) := by
      rw [← mul_assoc, ← hfac_exp]
      linarith only [hh_x₀_eq, hh_z₀_ge, hh_z₀_le]
    exact le_of_mul_le_mul_left h1 (by linarith only [hexp_half_gt])
  have hgrad_le_v : ‖∇ u x₀‖ ≤ v x₀ := by
    have hsq := sq_graphAreaElement u x₀
    have hv_pos := graphAreaElement_pos u x₀
    nlinarith only [hsq, hv_pos, norm_nonneg (∇ u x₀)]
  have hKhalf_eq : K / 2 = 256 * (n : ℝ) * M ^ 2 / r ^ 2 := by dsimp only [K]; ring
  rw [← hKhalf_eq]
  exact hgrad_le_v.trans (hv_x₀_le.trans
    (mul_le_mul_of_nonneg_left hv_z₀_le (by positivity)))

end PaperLib.Geometry.MinimalSurface
