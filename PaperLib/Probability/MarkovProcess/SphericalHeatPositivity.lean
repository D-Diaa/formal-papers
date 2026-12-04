module

public import PaperLib.Probability.MarkovProcess.SeparationDiscrepancy
public import PaperLib.Probability.MarkovProcess.SphericalHeatKernel

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Parabolic Positivity, Radial Monotonicity, Semigroup Limit, and Antipodal Separation

Standard Lean axioms positivity, semigroup convergence, geodesic radial monotonicity, strict
antipodal positivity, and exact antipodal separation discrepancy for
`PaperLib.ProbabilityTheory.sphericalHeatKernel` and `PaperLib.ProbabilityTheory.radialHeatProfile`
(`d : ℕ`):

1. **Parabolic minimum principle**: finite spherical-harmonic heat sums nonnegative at `t = 0`
   remain nonnegative for all `t ≥ 0` (`PaperLib.ProbabilityTheory.nonneg_harmonicHeatSum`).
2. **Everywhere nonnegativity and explicit `d = 0` evaluation**: `0 ≤ P^{(d)}_t(x, y)` everywhere
   (`PaperLib.ProbabilityTheory.sphericalHeatKernel_nonneg`), unit-mass probability measure
   (`PaperLib.ProbabilityTheory.isProbabilityMeasure_sphericalHeatMeasure`), uniform `C(S^d, ℝ)`
   semigroup convergence `T_t φ → φ` as `t → 0⁺`
   (`PaperLib.ProbabilityTheory.tendsto_sphericalHeatSemigroup`), and `P^{(0)}_t(x, -x) = 0`
   (`PaperLib.ProbabilityTheory.sphericalHeatKernel_zero_dim_eq`,
   `PaperLib.ProbabilityTheory.sphericalHeatKernel_zero_dim_antipode`).
3. **Geodesic radial monotonicity and strict antipodal positivity (`1 ≤ d`)**: `s ↦ f_{d, t}(s)` is
   nondecreasing on `[-1, 1]` (`PaperLib.ProbabilityTheory.monotoneOn_radialHeatProfile`),
   minimizing `P^{(d)}_t(x, ·)` at the antipode `-x`
   (`PaperLib.ProbabilityTheory.sphericalHeatKernel_antipode_le`) with strictly positive minimum
   `0 < P^{(d)}_t(x, -x)` (`PaperLib.ProbabilityTheory.sphericalHeatKernel_antipode_pos`).
4. **Exact antipodal separation discrepancy (`1 ≤ d`)**:
   `s(P^{(d)}_t(x, ·) vol, μ_{S^d}) = 1 - |S^d| P^{(d)}_t(x, -x)`
   (`PaperLib.ProbabilityTheory.separationDiscrepancy_sphericalHeatMeasure`).

## Main results

* `PaperLib.ProbabilityTheory.nonneg_harmonicHeatSum`.
* `PaperLib.ProbabilityTheory.sphericalHeatKernel_zero_dim_eq`,
  `PaperLib.ProbabilityTheory.sphericalHeatKernel_zero_dim_antipode`,
  `PaperLib.ProbabilityTheory.sphericalHeatKernel_nonneg`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_sphericalHeatMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_sphericalHeatSemigroup`.
* `PaperLib.ProbabilityTheory.monotoneOn_radialHeatProfile`,
  `PaperLib.ProbabilityTheory.sphericalHeatKernel_antipode_le`,
  `PaperLib.ProbabilityTheory.sphericalHeatKernel_antipode_pos`,
  `PaperLib.ProbabilityTheory.separationDiscrepancy_sphericalHeatMeasure`.

## References

* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics, vol. 115,
  Academic Press, 1984 (DOI: `10.1016/s0079-8169(08)x6051-9`).
* E. P. Hsu, *Stochastic Analysis on Manifolds*, Graduate Studies in Mathematics, vol. 38,
  American Mathematical Society, 2002 (DOI: `10.1090/gsm/038`).
* K. Coulibaly-Pasquier and L. Miclo, *On the evolution by duality of domains on manifolds*,
  Mém. Soc. Math. Fr. (N.S.) 171 (2021) (DOI: `10.24033/msmf.479`).
* M. Arnaudon, K. Coulibaly-Pasquier, and L. Miclo, *Couplings of Brownian motions with
  set-valued dual processes on Riemannian manifolds*, J. Éc. polytech. — Math. 11 (2024)
  (DOI: `10.5802/jep.258`).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module ProbabilityTheory Real Set TauCeti
open TauCeti.Probability TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Parabolic Minimum Principle and Explicit Zero-Dimensional Kernel -/

private lemma laplaceBeltrami_finset_sum_harmonic {d N : ℕ}
    (f : ℕ → C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ))
    (hf : ∀ k, ContMDiff (𝓡 d) 𝓘(ℝ) 2 (f k))
    (y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun z ↦ ∑ k ∈ Finset.range N, f k z) y =
      ∑ k ∈ Finset.range N, TauCeti.Manifold.laplaceBeltrami (𝓡 d) (f k) y := by
  have hsum_md : ∀ M : ℕ, ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun z ↦ ∑ k ∈ Finset.range M, f k z) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact contMDiff_const
    | succ M ihM =>
      have hfn : (fun z ↦ ∑ k ∈ Finset.range (M + 1), f k z) =
          (fun z ↦ ∑ k ∈ Finset.range M, f k z) + (f M : _ → ℝ) := by
        ext z; exact Finset.sum_range_succ (fun k ↦ f k z) M
      rw [hfn]
      exact ihM.add (hf M)
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact TauCeti.Manifold.laplaceBeltrami_zero (𝓡 d) y
  | succ N ih =>
    have hfun : (fun z ↦ ∑ k ∈ Finset.range (N + 1), f k z) =
        (fun z ↦ ∑ k ∈ Finset.range N, f k z) + (f N : _ → ℝ) := by
      ext z; exact Finset.sum_range_succ (fun k ↦ f k z) N
    rw [hfun, TauCeti.Manifold.laplaceBeltrami_add (𝓡 d) (hsum_md N) (hf N) y, ih,
      Finset.sum_range_succ]

/-- **Parabolic minimum principle for finite harmonic heat sums**: if
`u(t, y) = ∑ k ∈ range N, exp (-λ_{d, k} t) Y_k(y)` satisfies `0 ≤ u(0, y)` for all `y ∈ S^d`,
then `0 ≤ u(t, y)` for all `t ≥ 0` and `y ∈ S^d`. -/
theorem nonneg_harmonicHeatSum (d N : ℕ)
    (Y : ∀ k, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k)
    (h0 : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      0 ≤ ∑ k ∈ Finset.range N, (Y k).1 y)
    {t : ℝ} (ht : 0 ≤ t) (y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    0 ≤ ∑ k ∈ Finset.range N, Real.exp (-sphericalEigenvalue d k * t) * (Y k).1 y := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using h0 y
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let u : ℝ → S → ℝ := fun s z ↦
    ∑ k ∈ Finset.range N, Real.exp (-sphericalEigenvalue d k * s) * (Y k).1 z
  suffices hε : ∀ ε : ℝ, 0 < ε → 0 ≤ u t y + ε * (t + 1) by
    by_contra hlt
    push Not at hlt
    have hneg : 0 < -u t y := neg_pos.mpr hlt
    have hbad := hε (-u t y / (2 * (t + 1))) (by positivity)
    have hcancel : -u t y / (2 * (t + 1)) * (t + 1) = -u t y / 2 := by
      have ht1 : t + 1 ≠ 0 := by linarith
      field_simp [ht1]
    linarith
  intro ε hε
  let v : ℝ × S → ℝ := fun p ↦ u p.1 p.2 + ε * (p.1 + 1)
  have hv_cont : Continuous v := by
    have hu_cont : Continuous fun p : ℝ × S ↦ u p.1 p.2 := by
      dsimp only [u]; fun_prop
    exact hu_cont.add (continuous_const.mul (continuous_fst.add continuous_const))
  have hcomp : IsCompact (Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set S)) :=
    isCompact_Icc.prod isCompact_univ
  have hmem_ty : (t, y) ∈ Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set S) := ⟨⟨ht, le_rfl⟩, trivial⟩
  obtain ⟨⟨t₀, y₀⟩, ht₀_mem, hmin⟩ :=
    hcomp.exists_isMinOn ⟨(t, y), hmem_ty⟩ hv_cont.continuousOn
  have ht₀_bounds : 0 ≤ t₀ ∧ t₀ ≤ t := ht₀_mem.1
  rcases eq_or_lt_of_le ht₀_bounds.1 with rfl | ht₀_pos
  · have hge : ε ≤ v (0, y₀) := by
      dsimp only [v, u]
      have h0y := h0 y₀
      simp only [mul_zero, Real.exp_zero, one_mul, zero_add, mul_one]
      linarith
    exact (hε.le.trans hge).trans (hmin hmem_ty)
  · have hderiv_s : HasDerivAt (fun s : ℝ ↦ v (s, y₀))
        ((∑ k ∈ Finset.range N, -sphericalEigenvalue d k *
            Real.exp (-sphericalEigenvalue d k * t₀) * (Y k).1 y₀) + ε) t₀ := by
      have hterm_d (k : ℕ) :
          HasDerivAt (fun s : ℝ ↦ Real.exp (-sphericalEigenvalue d k * s) * (Y k).1 y₀)
            (-sphericalEigenvalue d k * Real.exp (-sphericalEigenvalue d k * t₀) * (Y k).1 y₀)
            t₀ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-sphericalEigenvalue d k * s))
            (Real.exp (-sphericalEigenvalue d k * t₀) * (-sphericalEigenvalue d k * 1)) t₀ :=
          ((hasDerivAt_id t₀).const_mul (-sphericalEigenvalue d k)).exp
        exact (h1.mul_const ((Y k).1 y₀)).congr_deriv (by ring)
      have hu_d : HasDerivAt (fun s : ℝ ↦ u s y₀)
          (∑ k ∈ Finset.range N, -sphericalEigenvalue d k *
            Real.exp (-sphericalEigenvalue d k * t₀) * (Y k).1 y₀) t₀ := by
        convert HasDerivAt.sum fun k (_ : k ∈ Finset.range N) ↦ hterm_d k using 1
        ext s
        simp [u]
      exact hu_d.add (((hasDerivAt_id t₀).add_const 1).const_mul ε |>.congr_deriv (by simp))
    have htend : Tendsto (fun s : ℝ ↦ (s - t₀)⁻¹ * (v (s, y₀) - v (t₀, y₀)))
        (𝓝[<] t₀) (𝓝 ((∑ k ∈ Finset.range N, -sphericalEigenvalue d k *
          Real.exp (-sphericalEigenvalue d k * t₀) * (Y k).1 y₀) + ε)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv_s).mono_left
        (nhdsWithin_mono t₀ fun _ hx ↦ ne_of_lt (Set.mem_Iio.mp hx))
      rwa [show slope (fun s ↦ v (s, y₀)) t₀ = fun s ↦ (s - t₀)⁻¹ * (v (s, y₀) - v (t₀, y₀)) from
        funext fun s ↦ by simp [slope_def_module, smul_eq_mul]] at h1
    have hle_zero : (∑ k ∈ Finset.range N, -sphericalEigenvalue d k *
        Real.exp (-sphericalEigenvalue d k * t₀) * (Y k).1 y₀) + ε ≤ 0 := by
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
      have hs_mem : (s, y₀) ∈ Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set S) :=
        ⟨⟨hs.1.le, hs.2.le.trans ht₀_bounds.2⟩, trivial⟩
      have hdiff : 0 ≤ v (s, y₀) - v (t₀, y₀) := sub_nonneg.mpr (hmin hs_mem)
      have hs_neg : (s - t₀)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hs.2.le)
      exact mul_nonpos_of_nonpos_of_nonneg hs_neg hdiff
    have hY_md (k : ℕ) :
        ContMDiff (𝓡 d) 𝓘(ℝ) 2 (Real.exp (-sphericalEigenvalue d k * t₀) • (Y k).1) := by
      have hc : ⇑(Real.exp (-sphericalEigenvalue d k * t₀) • (Y k).1) =
          fun z : S ↦ Real.exp (-sphericalEigenvalue d k * t₀) * (Y k).1 z := rfl
      rw [hc]
      exact contMDiff_const.mul
        ((MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule (Y k).2).of_le (by simp))
    have hu_md : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (u t₀) := by
      have hsub : ∀ M : ℕ, ContMDiff (𝓡 d) 𝓘(ℝ) 2
          (fun z ↦ ∑ k ∈ Finset.range M, Real.exp (-sphericalEigenvalue d k * t₀) * (Y k).1 z) := by
        intro M
        induction M with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact contMDiff_const
        | succ M ih =>
          have hkM := hY_md M
          have hfn : (fun z : S ↦ ∑ k ∈ Finset.range (M + 1),
                Real.exp (-sphericalEigenvalue d k * t₀) * (Y k).1 z) =
              (fun z : S ↦ ∑ k ∈ Finset.range M,
                Real.exp (-sphericalEigenvalue d k * t₀) * (Y k).1 z) +
              ⇑(Real.exp (-sphericalEigenvalue d M * t₀) • (Y M).1) := by
            ext z; simp [Finset.sum_range_succ, ContinuousMap.coe_smul]
          rw [hfn]
          exact ih.add hkM
      exact hsub N
    have hy₀_min : IsLocalMin (u t₀) y₀ := by
      refine Filter.Eventually.of_forall fun z ↦ ?_
      have hmemz : (t₀, z) ∈ Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set S) := ⟨ht₀_bounds, trivial⟩
      have hmz := hmin hmemz
      change u t₀ y₀ + ε * (t₀ + 1) ≤ u t₀ z + ε * (t₀ + 1) at hmz
      linarith
    have hlap_nonneg : 0 ≤ TauCeti.Manifold.laplaceBeltrami (𝓡 d) (u t₀) y₀ :=
      TauCeti.Manifold.laplaceBeltrami_nonneg_of_isLocalMin hu_md.contMDiffAt hy₀_min
    have hlap_eq : TauCeti.Manifold.laplaceBeltrami (𝓡 d) (u t₀) y₀ =
        ∑ k ∈ Finset.range N, -sphericalEigenvalue d k *
          Real.exp (-sphericalEigenvalue d k * t₀) * (Y k).1 y₀ := by
      let fk (k : ℕ) : C(S, ℝ) := Real.exp (-sphericalEigenvalue d k * t₀) • (Y k).1
      have hfk_eq : u t₀ = fun z ↦ ∑ k ∈ Finset.range N, fk k z := rfl
      rw [hfk_eq, laplaceBeltrami_finset_sum_harmonic fk hY_md y₀]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsmul : (fk k : S → ℝ) = Real.exp (-sphericalEigenvalue d k * t₀) • ((Y k).1 : S → ℝ) :=
        rfl
      have hYk_md : ContMDiff (𝓡 d) 𝓘(ℝ) 2 ((Y k).1 : S → ℝ) :=
        (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule (Y k).2).of_le (by simp)
      rw [hsmul, TauCeti.Manifold.laplaceBeltrami_smul (𝓡 d) _ hYk_md y₀,
        MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule (Y k).2 y₀,
        sphericalEigenvalue_def]
      ring
    rw [hlap_eq] at hlap_nonneg
    linarith

/-- Explicit `d = 0` heat kernel formula: `P^{(0)}_t(x, y) = 2⁻¹ * (1 + ⟪x, y⟫)` for `t > 0`. -/
theorem sphericalHeatKernel_zero_dim_eq {t : ℝ} (ht : 0 < t)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    sphericalHeatKernel 0 t x y =
      2⁻¹ * (1 + ⟪(x : EuclideanSpace ℝ (Fin 1)), (y : EuclideanSpace ℝ (Fin 1))⟫) := by
  have hvol : TauCeti.roundSphereVolume 0 = 2 := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
    norm_num [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [sphericalHeatKernel_of_pos 0 ht, hvol,
    tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      rw [zonalHarmonic_fin_one_eq_zero hk x]
      simp]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [MvPolynomial.zonalHarmonic_one_apply, real_inner_comm]

/-- On `S⁰ = {-1, 1}`, the antipodal heat kernel vanishes identically:
`P^{(0)}_t(x, -x) = 0` for all `t > 0` and `x ∈ S⁰`. -/
theorem sphericalHeatKernel_zero_dim_antipode {t : ℝ} (ht : 0 < t)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    sphericalHeatKernel 0 t x (-x) = 0 := by
  rw [sphericalHeatKernel_zero_dim_eq ht x (-x)]
  simp [norm_eq_of_mem_sphere x]

/-! ### 2. Nonnegativity, Probability Measure, and Uniform Semigroup Convergence -/

private lemma exists_harmonic_sum_near (d : ℕ)
    (φ : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (Y : ∀ k, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k),
      ‖φ - ∑ k ∈ Finset.range N, (Y k).1‖ < δ := by
  have hmem : φ ∈ closure ((⨆ k : ℕ,
      MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k : Submodule ℝ _) :
        Set C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) :=
    (congrArg (fun M : Submodule ℝ C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ) ↦
      φ ∈ (M : Set C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)))
      (MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule
        (σ := Fin (d + 1)))).mpr Submodule.mem_top
  rw [MvPolynomial.iSup_sphericalHarmonicSubmodule_eq_range_sphereEval,
    Subalgebra.coe_toSubmodule, Metric.mem_closure_iff] at hmem
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hmem δ hδ
  change dist φ (MvPolynomial.sphereEval p) < δ at hp
  have hp_mem : MvPolynomial.sphereEval p ∈
      ⨆ (k : ℕ) (_ : k ≤ p.totalDegree), MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k :=
    MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule le_rfl
  suffices hdecomp : ∀ (D : ℕ) (h : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)),
      h ∈ ⨆ (k : ℕ) (_ : k ≤ D), MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k →
      ∃ Y : ∀ k, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k,
        h = ∑ k ∈ Finset.range (D + 1), (Y k).1 by
    obtain ⟨Y, hY⟩ := hdecomp p.totalDegree (MvPolynomial.sphereEval p) hp_mem
    refine ⟨p.totalDegree + 1, Y, ?_⟩
    simpa only [dist_eq_norm, hY] using hp
  intro D
  induction D with
  | zero =>
    intro h hh
    have hh0 : h ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) 0 := by
      simpa using hh
    refine ⟨fun k ↦ if hk : k = 0 then hk ▸ ⟨h, hh0⟩ else 0, ?_⟩
    simp
  | succ D ih =>
    intro h hh
    have hsup : (⨆ (k : ℕ) (_ : k ≤ D + 1),
          MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k) =
        (⨆ (k : ℕ) (_ : k ≤ D), MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k) ⊔
          MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) (D + 1) := by
      refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (sup_le (iSup₂_le fun k hk ↦
          le_iSup₂_of_le k (by omega) le_rfl) (le_iSup₂_of_le (D + 1) le_rfl le_rfl))
      rcases Nat.le_succ_iff.mp hk with hkD | rfl
      · exact le_sup_of_le_left (le_iSup₂_of_le k hkD le_rfl)
      · exact le_sup_right
    rw [hsup, Submodule.mem_sup] at hh
    rcases hh with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    obtain ⟨Y₁, hY₁⟩ := ih h₁ hh₁
    refine ⟨fun k ↦ if hk : k = D + 1 then hk ▸ ⟨h₂, hh₂⟩ else Y₁ k, ?_⟩
    rw [Finset.sum_range_succ, hY₁]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ D + 1 := (Finset.mem_range.mp hk).ne
      simp [hk_ne]
    · simp

/-- **Everywhere nonnegativity**: `0 ≤ P^{(d)}_t(x, y)` for all `d : ℕ`, `t : ℝ`, and `x, y ∈ S^d`.
-/
theorem sphericalHeatKernel_nonneg (d : ℕ) (t : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    0 ≤ sphericalHeatKernel d t x y := by
  rcases le_or_gt t 0 with ht | ht
  · rw [sphericalHeatKernel_of_nonpos d ht]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [sphericalHeatKernel_zero_dim_eq ht]
    have hinner := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin 1)) y
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at hinner
    linarith [(abs_le.mp hinner).1]
  by_contra hlt
  push Not at hlt
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  let φ : C(S, ℝ) := ⟨fun z ↦ max 0 (-sphericalHeatKernel d t x z),
    continuous_const.max (continuous_sphericalHeatKernel_right d t x).neg⟩
  have hφ_neg : ∫ z : S, sphericalHeatKernel d t x z * φ z ∂μ < 0 := by
    have hsq : (fun z : S ↦ sphericalHeatKernel d t x z * φ z) = fun z ↦ -(φ z ^ 2) := by
      ext z; dsimp only [φ, ContinuousMap.coe_mk]
      rcases le_total 0 (-sphericalHeatKernel d t x z) with hle | hle
      · rw [max_eq_right hle]; ring
      · rw [max_eq_left hle]; ring
    have hcont2 : Continuous fun z : S ↦ φ z ^ 2 := (φ.continuous).pow 2
    have hφy : 0 < φ y ^ 2 := sq_pos_of_pos (lt_max_of_lt_right (neg_pos.mpr hlt))
    have : μ.IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureToSphereVolume
    have hpos_int : 0 < ∫ z : S, φ z ^ 2 ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun z ↦ sq_nonneg (φ z))
        (hcont2.integrable_of_hasCompactSupport (.of_compactSpace _))]
      exact (hcont2.isOpen_support).measure_pos μ ⟨y, hφy.ne'⟩
    rw [hsq, integral_neg]; linarith
  have hφ_nonneg : 0 ≤ ∫ z : S, sphericalHeatKernel d t x z * φ z ∂μ := by
    let CK : ℝ := ∫ z : S, |sphericalHeatKernel d t x z| ∂μ
    have hCK_nn : 0 ≤ CK := integral_nonneg fun _ ↦ abs_nonneg _
    suffices hδ : ∀ δ : ℝ, 0 < δ → -2 * δ * CK ≤ ∫ z : S, sphericalHeatKernel d t x z * φ z ∂μ by
      by_contra hbad
      push Not at hbad
      have hbad_pos : 0 < -(∫ z : S, sphericalHeatKernel d t x z * φ z ∂μ) := neg_pos.mpr hbad
      let δ₀ : ℝ := (-(∫ z : S, sphericalHeatKernel d t x z * φ z ∂μ)) / (4 * (CK + 1))
      have hbad2 := hδ δ₀ (by positivity)
      have hmul : 2 * δ₀ * CK < -(∫ z : S, sphericalHeatKernel d t x z * φ z ∂μ) := by
        dsimp only [δ₀]
        have hlt1 : CK / (CK + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have hrew :
            2 * ((-(∫ z : S, sphericalHeatKernel d t x z * φ z ∂μ)) / (4 * (CK + 1))) * CK =
              (-(∫ z : S, sphericalHeatKernel d t x z * φ z ∂μ) / 2) * (CK / (CK + 1)) := by
          have hpos : CK + 1 ≠ 0 := by positivity
          field_simp [hpos]
          ring
        rw [hrew]
        nlinarith
      linarith
    intro δ hδ
    obtain ⟨N, Y, hY_approx⟩ := exists_harmonic_sum_near d φ hδ
    let N' : ℕ := max N 1
    let Y' : ∀ k, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k := fun k ↦
      if hk : k < N then Y k else 0
    let Y'' : ∀ k, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k := fun k ↦
      if hk : k = 0 then hk ▸ (Y' 0 + δ • ⟨1, by simpa using
        MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := Fin (d + 1))⟩)
      else Y' k
    have hsum_eq (z : S) : (∑ k ∈ Finset.range N', (Y'' k).1 z) =
        (∑ k ∈ Finset.range N, (Y k).1 z) + δ := by
      have hN' : 0 < N' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
      have hY'_sum : (∑ k ∈ Finset.range N', (Y' k).1 z) = ∑ k ∈ Finset.range N, (Y k).1 z := by
        rcases eq_or_ne N 0 with rfl | hN0
        · simp [N', Y']
        · have hmax : N' = N := max_eq_left (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hN0))
          rw [hmax]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [Y', Finset.mem_range.mp hk]
      rw [Finset.sum_range_eq_add_Ico _ hN'] at hY'_sum ⊢
      have h0_eq : (Y'' 0).1 z = (Y' 0).1 z + δ := by simp [Y'']
      have hrest : ∑ k ∈ Finset.Ico 1 N', (Y'' k).1 z = ∑ k ∈ Finset.Ico 1 N', (Y' k).1 z :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hk).1
          simp [Y'', hk0]
      rw [h0_eq, hrest]; linarith
    have h0_nn (z : S) : 0 ≤ ∑ k ∈ Finset.range N', (Y'' k).1 z := by
      rw [hsum_eq z]
      have hle_δ : |φ z - ∑ k ∈ Finset.range N, (Y k).1 z| ≤ δ := by
        have hnorm := (ContinuousMap.norm_coe_le_norm (φ - ∑ k ∈ Finset.range N, (Y k).1) z).trans
          hY_approx.le
        simpa [ContinuousMap.coe_sub, ContinuousMap.coe_sum, Finset.sum_apply,
          Real.norm_eq_abs] using hnorm
      have hφz : 0 ≤ φ z := le_max_left _ _
      linarith [(abs_le.mp hle_δ).2]
    have hnonneg_t := nonneg_harmonicHeatSum d N' Y'' h0_nn ht.le x
    have hint_eq : (∑ k ∈ Finset.range N',
          Real.exp (-sphericalEigenvalue d k * t) * (Y'' k).1 x) =
        ∫ z : S, sphericalHeatKernel d t x z * ∑ k ∈ Finset.range N', (Y'' k).1 z ∂μ := by
      have hint_k (k : ℕ) : Integrable (fun z : S ↦ sphericalHeatKernel d t x z * (Y'' k).1 z) μ :=
        ((continuous_sphericalHeatKernel_right d t x).mul
          (Y'' k).1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum (Finset.range N') fun k _ ↦ hint_k k]
      exact Finset.sum_congr rfl fun k _ ↦
        (integral_sphericalHeatKernel_mul_harmonic d k ht x (Y'' k)).symm
    have hdiff_bd : |∫ z : S, sphericalHeatKernel d t x z *
          ((∑ k ∈ Finset.range N', (Y'' k).1 z) - φ z) ∂μ| ≤ 2 * δ * CK := by
      have hsum_cont : Continuous fun z : S ↦ ∑ k ∈ Finset.range N', (Y'' k).1 z := by fun_prop
      have hint1 : Integrable (fun z : S ↦ sphericalHeatKernel d t x z *
          ((∑ k ∈ Finset.range N', (Y'' k).1 z) - φ z)) μ :=
        ((continuous_sphericalHeatKernel_right d t x).mul
          (hsum_cont.sub φ.continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hint2 : Integrable (fun z : S ↦ 2 * δ * |sphericalHeatKernel d t x z|) μ :=
        (continuous_const.mul
          (continuous_sphericalHeatKernel_right d t x).abs).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      calc |∫ z : S, sphericalHeatKernel d t x z *
              ((∑ k ∈ Finset.range N', (Y'' k).1 z) - φ z) ∂μ|
          = ‖∫ z : S, sphericalHeatKernel d t x z *
              ((∑ k ∈ Finset.range N', (Y'' k).1 z) - φ z) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z : S, ‖sphericalHeatKernel d t x z *
              ((∑ k ∈ Finset.range N', (Y'' k).1 z) - φ z)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z : S, 2 * δ * |sphericalHeatKernel d t x z| ∂μ := by
            refine integral_mono hint1.norm hint2 fun z ↦ ?_
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              mul_comm |sphericalHeatKernel d t x z|]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [hsum_eq z]
            have hle_δ : |φ z - ∑ k ∈ Finset.range N, (Y k).1 z| ≤ δ := by
              have hnorm := (ContinuousMap.norm_coe_le_norm
                (φ - ∑ k ∈ Finset.range N, (Y k).1) z).trans hY_approx.le
              simpa [ContinuousMap.coe_sub, ContinuousMap.coe_sum, Finset.sum_apply,
                Real.norm_eq_abs] using hnorm
            rw [abs_le] at hle_δ ⊢
            constructor <;> linarith
        _ = 2 * δ * CK := by rw [integral_const_mul]
    have hsplit : ∫ z : S, sphericalHeatKernel d t x z *
          ((∑ k ∈ Finset.range N', (Y'' k).1 z) - φ z) ∂μ =
        (∫ z : S, sphericalHeatKernel d t x z * ∑ k ∈ Finset.range N', (Y'' k).1 z ∂μ) -
          ∫ z : S, sphericalHeatKernel d t x z * φ z ∂μ := by
      simp_rw [mul_sub]
      have hsum_cont : Continuous fun z : S ↦ ∑ k ∈ Finset.range N', (Y'' k).1 z := by fun_prop
      have hintSum : Integrable
          (fun z : S ↦ sphericalHeatKernel d t x z * ∑ k ∈ Finset.range N', (Y'' k).1 z) μ :=
        ((continuous_sphericalHeatKernel_right d t x).mul
          hsum_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hintφ : Integrable (fun z : S ↦ sphericalHeatKernel d t x z * φ z) μ :=
        ((continuous_sphericalHeatKernel_right d t x).mul
          φ.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      exact integral_sub hintSum hintφ
    rw [hsplit, ← hint_eq] at hdiff_bd
    linarith [(abs_le.mp hdiff_bd).2]
  linarith

/-- For `t > 0`, `sphericalHeatMeasure d t x` is a probability measure on `S^d`. -/
theorem isProbabilityMeasure_sphericalHeatMeasure (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    IsProbabilityMeasure (sphericalHeatMeasure d t x) := by
  refine ⟨?_⟩
  rw [sphericalHeatMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcont := continuous_sphericalHeatKernel_right d t x
  have hint : Integrable (sphericalHeatKernel d t x)
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (sphericalHeatKernel_nonneg d t x)),
    integral_sphericalHeatKernel d ht x, ENNReal.ofReal_one]

/-- **Uniform semigroup convergence as `t → 0⁺`**: for every continuous observable `φ ∈ C(S^d, ℝ)`,
`sphericalHeatSemigroup d t φ` converges uniformly on `S^d` to `φ` as `t → 0⁺`. -/
theorem tendsto_sphericalHeatSemigroup (d : ℕ)
    (φ : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) :
    TendstoUniformly (fun t x ↦ sphericalHeatSemigroup d t φ x) φ (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, Y, hY⟩ := exists_harmonic_sum_near d φ (by positivity : 0 < ε / 3)
  let h : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ) := ∑ k ∈ Finset.range N, (Y k).1
  have hM : ∃ M : ℝ, 0 < M ∧ ∀ k ∈ Finset.range N, ∀ x, |(Y k).1 x| ≤ M := by
    refine ⟨(∑ k ∈ Finset.range N, ‖(Y k).1‖) + 1, by positivity, fun k hk x ↦ ?_⟩
    exact (ContinuousMap.norm_coe_le_norm (Y k).1 x).trans
      ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (Y j).1) hk).trans (by linarith))
  obtain ⟨M, hM_pos, hM_bd⟩ := hM
  have hexp_all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.range N,
      |Real.exp (-sphericalEigenvalue d k * t) - 1| < ε / (3 * ((N : ℝ) + 1) * M) := by
    rw [eventually_all_finset]
    intro k _
    have htend :
        Tendsto (fun t : ℝ ↦ Real.exp (-sphericalEigenvalue d k * t)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous fun t : ℝ ↦ Real.exp (-sphericalEigenvalue d k * t) := by fun_prop
      simpa using (hcont.continuousAt.tendsto (x := 0)).mono_left nhdsWithin_le_nhds
    exact (Metric.tendsto_nhds.mp htend) _ (by positivity)
  filter_upwards [self_mem_nhdsWithin, hexp_all] with t ht_mem hexp x
  have ht : 0 < t := ht_mem
  have hlin : sphericalHeatSemigroup d t φ x - φ x =
      (sphericalHeatSemigroup d t (fun y ↦ φ y - h y) x) +
        (sphericalHeatSemigroup d t h x - h x) + (h x - φ x) := by
    rw [sphericalHeatSemigroup_def, sphericalHeatSemigroup_def, sphericalHeatSemigroup_def]
    simp_rw [mul_sub]
    have hintφ : Integrable (fun y ↦ sphericalHeatKernel d t x y * φ y)
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere :=
      ((continuous_sphericalHeatKernel_right d t x).mul
        φ.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hinth : Integrable (fun y ↦ sphericalHeatKernel d t x y * h y)
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere :=
      ((continuous_sphericalHeatKernel_right d t x).mul
        h.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_sub hintφ hinth]
    ring
  rw [Real.dist_eq, abs_sub_comm, hlin]
  have h1 : |sphericalHeatSemigroup d t (fun y ↦ φ y - h y) x| ≤ ε / 3 := by
    rw [sphericalHeatSemigroup_def]
    have hcont1 : Continuous fun y ↦ sphericalHeatKernel d t x y * (φ y - h y) :=
      (continuous_sphericalHeatKernel_right d t x).mul (φ.continuous.sub h.continuous)
    calc |∫ y, sphericalHeatKernel d t x y * (φ y - h y)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere|
        = ‖∫ y, sphericalHeatKernel d t x y * (φ y - h y)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖sphericalHeatKernel d t x y * (φ y - h y)‖
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, sphericalHeatKernel d t x y * (ε / 3)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
          refine integral_mono (hcont1.integrable_of_hasCompactSupport (.of_compactSpace _)).norm
            (((continuous_sphericalHeatKernel_right d t x).mul
              continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)) fun y ↦ ?_
          rw [norm_mul, Real.norm_of_nonneg (sphericalHeatKernel_nonneg d t x y), Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (sphericalHeatKernel_nonneg d t x y)
          exact (ContinuousMap.norm_coe_le_norm (φ - h) y).trans hY.le
      _ = ε / 3 := by
          rw [integral_mul_const, integral_sphericalHeatKernel d ht x, one_mul]
  have h2 : |sphericalHeatSemigroup d t h x - h x| < ε / 3 := by
    have hTh : sphericalHeatSemigroup d t h x =
        ∑ k ∈ Finset.range N, Real.exp (-sphericalEigenvalue d k * t) * (Y k).1 x := by
      rw [sphericalHeatSemigroup_def]
      have hhx : (fun y ↦ sphericalHeatKernel d t x y * h y) =
          fun y ↦ ∑ k ∈ Finset.range N, sphericalHeatKernel d t x y * (Y k).1 y := by
        ext y; simp [h, Finset.mul_sum]
      have hint_k (k : ℕ) : Integrable (fun y ↦ sphericalHeatKernel d t x y * (Y k).1 y)
          (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere :=
        ((continuous_sphericalHeatKernel_right d t x).mul
          (Y k).1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [hhx, integral_finsetSum (Finset.range N) fun k _ ↦ hint_k k]
      exact Finset.sum_congr rfl fun k _ ↦ integral_sphericalHeatKernel_mul_harmonic d k ht x (Y k)
    have hsub : sphericalHeatSemigroup d t h x - h x =
        ∑ k ∈ Finset.range N,
          (Real.exp (-sphericalEigenvalue d k * t) - 1) * (Y k).1 x := by
      rw [hTh]
      simp only [h, ContinuousMap.coe_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub]
    calc |∑ k ∈ Finset.range N,
            (Real.exp (-sphericalEigenvalue d k * t) - 1) * (Y k).1 x|
        ≤ ∑ k ∈ Finset.range N,
            |(Real.exp (-sphericalEigenvalue d k * t) - 1) * (Y k).1 x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, (ε / (3 * ((N : ℝ) + 1) * M)) * M := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hexp k hk).le (hM_bd k hk x) (abs_nonneg _) (by positivity)
      _ = ((N : ℝ) / ((N : ℝ) + 1)) * (ε / 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hM0 : M ≠ 0 := hM_pos.ne'
          have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hM0, hN1]
      _ < 1 * (ε / 3) := by
          gcongr
          exact (div_lt_one (by positivity)).mpr (by linarith)
      _ = ε / 3 := one_mul _
  have h3 : |h x - φ x| < ε / 3 := by
    rw [abs_sub_comm]
    exact (ContinuousMap.norm_coe_le_norm (φ - h) x).trans_lt hY
  calc |sphericalHeatSemigroup d t (fun y ↦ φ y - h y) x +
          (sphericalHeatSemigroup d t h x - h x) + (h x - φ x)|
      ≤ |sphericalHeatSemigroup d t (fun y ↦ φ y - h y) x +
          (sphericalHeatSemigroup d t h x - h x)| + |h x - φ x| := abs_add_le _ _
    _ ≤ |sphericalHeatSemigroup d t (fun y ↦ φ y - h y) x| +
          |sphericalHeatSemigroup d t h x - h x| + |h x - φ x| := by
        gcongr; exact abs_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### 3. Radial Monotonicity, Strict Antipodal Positivity, and Separation (`1 ≤ d`) -/

/-- **Geodesic radial monotonicity (`1 ≤ d`)**: for every `t > 0`, `radialHeatProfile d t` is
nondecreasing on `[-1, 1]`. -/
theorem monotoneOn_radialHeatProfile {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    MonotoneOn (radialHeatProfile d t) (Set.Icc (-1) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1)
    (analyticOnNhd_radialHeatProfile hd ht).continuous.continuousOn
    (fun x _ ↦
      (analyticOnNhd_radialHeatProfile hd ht x trivial).differentiableAt.differentiableWithinAt)
    fun s hs ↦ ?_
  rw [(hasDerivAt_radialHeatProfile hd ht s).deriv]
  have hs_mem : s ∈ Set.Icc (-1 : ℝ) 1 := interior_subset hs
  have harc : Real.arccos s ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg s, Real.arccos_le_pi s⟩
  obtain ⟨y, hy⟩ := exists_sphereGeodesicDist_eq (sphereNorthPole (d + 1)) harc
  have hcos : ⟪(sphereNorthPole (d + 1) : EuclideanSpace ℝ (Fin (d + 3))),
      (y : EuclideanSpace ℝ (Fin (d + 3)))⟫ = s := by
    rw [← cos_sphereGeodesicDist (sphereNorthPole (d + 1)) y, hy,
      Real.cos_arccos hs_mem.1 hs_mem.2]
  have hprof : radialHeatProfile (d + 2) t s =
      sphericalHeatKernel (d + 2) t (sphereNorthPole (d + 1)) y := by
    rw [sphericalHeatKernel_eq_radialHeatProfile (by omega) t (sphereNorthPole (d + 1)) y, hcos]
  rw [hprof]
  exact mul_nonneg (by positivity)
    (sphericalHeatKernel_nonneg (d + 2) t (sphereNorthPole (d + 1)) y)

/-- **Antipodal minimum bound (`1 ≤ d`)**: `P^{(d)}_t(x, -x) ≤ P^{(d)}_t(x, y)` for all `t : ℝ`
and `x, y ∈ S^d`. -/
theorem sphericalHeatKernel_antipode_le {d : ℕ} (hd : 1 ≤ d) (t : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalHeatKernel d t x (-x) ≤ sphericalHeatKernel d t x y := by
  rcases le_or_gt t 0 with ht | ht
  · simp [sphericalHeatKernel_of_nonpos d ht]
  rw [sphericalHeatKernel_eq_radialHeatProfile hd t x (-x),
    sphericalHeatKernel_eq_radialHeatProfile hd t x y]
  have hneg : ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), ((-x : sphere _ 1) : _)⟫ = -1 := by
    simp [norm_eq_of_mem_sphere x]
  have hinner : ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : _)⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin (d + 1))) y
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h
    exact abs_le.mp h
  rw [hneg]
  exact monotoneOn_radialHeatProfile hd ht ⟨by norm_num, by norm_num⟩ hinner hinner.1

/-- **Strict antipodal positivity (`1 ≤ d`)**: `0 < P^{(d)}_t(x, -x)` for every `t > 0` and
`x ∈ S^d`. -/
theorem sphericalHeatKernel_antipode_pos {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    0 < sphericalHeatKernel d t x (-x) := by
  refine lt_of_le_of_ne (sphericalHeatKernel_nonneg d t x (-x)) fun hzero ↦ ?_
  have h0 : sphericalHeatKernel d t x (-x) = 0 := hzero.symm
  have hchap := chapmanKolmogorov_sphericalHeatKernel d (half_pos ht) (half_pos ht) x (-x)
  rw [add_halves, h0] at hchap
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  have hint_pos : ∫ z : S, sphericalHeatKernel d (t / 2) x z *
      sphericalHeatKernel d (t / 2) z (-x) ∂μ = 0 := hchap
  have hprod_nn (z : S) : 0 ≤ sphericalHeatKernel d (t / 2) x z *
      sphericalHeatKernel d (t / 2) z (-x) :=
    mul_nonneg (sphericalHeatKernel_nonneg d (t / 2) x z)
      (sphericalHeatKernel_nonneg d (t / 2) z (-x))
  have hprod_cont : Continuous fun z : S ↦
      sphericalHeatKernel d (t / 2) x z * sphericalHeatKernel d (t / 2) z (-x) := by
    have h2 : Continuous fun z : S ↦ sphericalHeatKernel d (t / 2) z (-x) := by
      simp_rw [sphericalHeatKernel_symm d (t / 2) _ (-x)]
      exact continuous_sphericalHeatKernel_right d (t / 2) (-x)
    exact (continuous_sphericalHeatKernel_right d (t / 2) x).mul h2
  have : μ.IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureToSphereVolume
  have hae_zero := (integral_eq_zero_iff_of_nonneg hprod_nn
    (hprod_cont.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hint_pos
  have hall_zero : ∀ z : S,
      sphericalHeatKernel d (t / 2) x z * sphericalHeatKernel d (t / 2) z (-x) = 0 :=
    fun z ↦ congrFun ((hprod_cont.ae_eq_iff_eq μ continuous_const).mp hae_zero) z
  have hIcc_zero : ∀ u ∈ Set.Icc (-1 : ℝ) 0, radialHeatProfile d (t / 2) u = 0 := fun u hu ↦ by
    have harc : Real.arccos u ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩
    have hy' : ∃ z : S, ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (z : _)⟫ = u := by
      rcases d with _ | m
      · omega
      · obtain ⟨z, hz⟩ := exists_sphereGeodesicDist_eq x harc
        have hcos := Real.cos_arccos hu.1 (hu.2.trans (by norm_num))
        exact ⟨z, by rw [← cos_sphereGeodesicDist x z, hz, hcos]⟩
    obtain ⟨z, hz⟩ := hy'
    have hprod_z := hall_zero z
    rw [sphericalHeatKernel_eq_radialHeatProfile hd (t / 2) x z,
      sphericalHeatKernel_eq_radialHeatProfile hd (t / 2) z (-x)] at hprod_z
    have hzx : ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), ((-x : sphere _ 1) : _)⟫ = -u := by
      simp [real_inner_comm, hz]
    rw [hz, hzx] at hprod_z
    have hmon : radialHeatProfile d (t / 2) u ≤ radialHeatProfile d (t / 2) (-u) :=
      monotoneOn_radialHeatProfile hd (half_pos ht)
        ⟨hu.1, hu.2.trans (by norm_num)⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩
        (by linarith [hu.2])
    have hf_nn : 0 ≤ radialHeatProfile d (t / 2) u := by
      rw [← hz, ← sphericalHeatKernel_eq_radialHeatProfile hd (t / 2) x z]
      exact sphericalHeatKernel_nonneg d (t / 2) x z
    have hsq : radialHeatProfile d (t / 2) u ^ 2 ≤ 0 := by
      calc radialHeatProfile d (t / 2) u ^ 2
          = radialHeatProfile d (t / 2) u * radialHeatProfile d (t / 2) u := sq _
        _ ≤ radialHeatProfile d (t / 2) u * radialHeatProfile d (t / 2) (-u) :=
            mul_le_mul_of_nonneg_left hmon hf_nn
        _ = 0 := hprod_z
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hfreq : ∃ᶠ u in 𝓝[≠] (-1 / 2 : ℝ), radialHeatProfile d (t / 2) u = 0 := by
    have hmem : Set.Ioo (-1 : ℝ) 0 ∈ 𝓝[≠] (-1 / 2 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (by norm_num))
    exact Filter.Eventually.frequently
      (Filter.eventually_of_mem hmem fun u hu ↦ hIcc_zero u ⟨hu.1.le, hu.2.le⟩)
  have hall_f : radialHeatProfile d (t / 2) = 0 := funext fun s ↦
    (analyticOnNhd_radialHeatProfile hd
      (half_pos ht)).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ _) hfreq (mem_univ s)
  have hint1 := integral_sphericalHeatKernel d (half_pos ht) x
  have hzero_int : ∫ z : S, sphericalHeatKernel d (t / 2) x z ∂μ = 0 := by
    simp_rw [sphericalHeatKernel_eq_radialHeatProfile hd (t / 2) x, hall_f, Pi.zero_apply]
    exact integral_zero _ _
  linarith

/-- **Exact antipodal separation discrepancy (`1 ≤ d`)**:
`separationDiscrepancy (sphericalHeatMeasure d t x) (uniformSphereMeasure _) =`
`1 - |S^d| P^{(d)}_t(x, -x)`. -/
theorem separationDiscrepancy_sphericalHeatMeasure {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    separationDiscrepancy (sphericalHeatMeasure d t x)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) =
      1 - TauCeti.roundSphereVolume d * sphericalHeatKernel d t x (-x) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let vol := (volume : Measure E).toSphere
  let ν := uniformSphereMeasure E
  have : IsProbabilityMeasure (sphericalHeatMeasure d t x) :=
    isProbabilityMeasure_sphericalHeatMeasure d ht x
  have : vol.IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureToSphereVolume
  have hlow := one_sub_mul_measureReal_univ_le_separationDiscrepancy
    (sphericalHeatMeasure d t x) vol (continuous_sphericalHeatKernel_right d t x)
    (sphericalHeatKernel_nonneg d t x) (sphericalHeatMeasure_def d t x) (-x)
  rw [MvPolynomial.toSphere_volume_fin_succ_real_univ,
    mul_comm (sphericalHeatKernel d t x (-x))] at hlow
  change 1 - TauCeti.roundSphereVolume d * sphericalHeatKernel d t x (-x) ≤
    separationDiscrepancy (sphericalHeatMeasure d t x) ((vol Set.univ)⁻¹ • vol) at hlow
  rw [← uniformSphereMeasure_def] at hlow
  refine le_antisymm ?_ hlow
  have hs_le : 1 - TauCeti.roundSphereVolume d * sphericalHeatKernel d t x (-x) ≤ 1 := by
    have hnn := mul_nonneg (TauCeti.roundSphereVolume_pos d).le
      (sphericalHeatKernel_nonneg d t x (-x))
    linarith
  refine separationDiscrepancy_le_of_le_smul (sphericalHeatMeasure d t x) ν hs_le ?_
  rw [Measure.le_iff]
  intro s hs
  have hsmul_ν :
      ENNReal.ofReal (1 - (1 - TauCeti.roundSphereVolume d * sphericalHeatKernel d t x (-x))) • ν =
        ENNReal.ofReal (sphericalHeatKernel d t x (-x)) • vol := by
    dsimp only [vol]
    rw [sub_sub_cancel, MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure,
      smul_smul, ← ENNReal.ofReal_mul (sphericalHeatKernel_nonneg d t x (-x)),
      mul_comm (sphericalHeatKernel d t x (-x))]
  rw [hsmul_ν, smul_apply, smul_eq_mul, sphericalHeatMeasure_def, withDensity_apply _ hs,
    ← setLIntegral_const]
  exact setLIntegral_mono' hs fun y _ ↦
    ENNReal.ofReal_le_ofReal (sphericalHeatKernel_antipode_le hd t x y)

end PaperLib.ProbabilityTheory

end
