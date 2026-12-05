module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# 2D Spherical Means, Poisson Wave Operator, and Divergence-Free Wave Packets

Planar differential operators (`partialDeriv2D`, `scalarLaplacian2D`, `curl2Perp`, `curl2Scalar`,
`curlCurl2`), nonsingular 2D spherical mean `sphereMean2D`, 2D Poisson wave operator
`poissonWave2D`, and divergence-free 2D Maxwell wave packet `maxwellWavePacket2D` on `ℝ²`.
-/

public section

namespace HyperbolicTrace

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Interval RealInnerProductSpace Topology

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Planar Differential Operators on `ℝ²` -/

section PlanarOperators

/-- Directional partial derivative `∂_j f(x)` along the `j`-th standard basis vector of `ℝ²`. -/
noncomputable def partialDeriv2D (j : Fin 2) (f : Euc2 → ℝ) (x : Euc2) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

theorem partialDeriv2D_def (j : Fin 2) (f : Euc2 → ℝ) :
    partialDeriv2D j f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) := by rfl

@[simp] theorem partialDeriv2D_apply (j : Fin 2) (f : Euc2 → ℝ) (x : Euc2) :
    partialDeriv2D j f x = fderiv ℝ f x (EuclideanSpace.single j 1) := by rfl

/-- Scalar spatial Laplacian `Δ f(x) = ∑ j, ∂_j ∂_j f(x)` on `ℝ²`. -/
noncomputable def scalarLaplacian2D (f : Euc2 → ℝ) (x : Euc2) : ℝ :=
  ∑ j : Fin 2, partialDeriv2D j (partialDeriv2D j f) x

theorem scalarLaplacian2D_def (f : Euc2 → ℝ) :
    scalarLaplacian2D f = fun x ↦ ∑ j : Fin 2, partialDeriv2D j (partialDeriv2D j f) x := by rfl

@[simp] theorem scalarLaplacian2D_apply (f : Euc2 → ℝ) (x : Euc2) :
    scalarLaplacian2D f x = ∑ j : Fin 2, partialDeriv2D j (partialDeriv2D j f) x := by rfl

/-- Planar rotated gradient `∇^⊥ φ = (∂_1 φ, -∂_0 φ)` on `ℝ²`. -/
noncomputable def curl2Perp (φ : Euc2 → ℝ) (x : Euc2) : Euc2 :=
  WithLp.toLp 2 ![partialDeriv2D 1 φ x, -partialDeriv2D 0 φ x]

theorem curl2Perp_def (φ : Euc2 → ℝ) :
    curl2Perp φ = fun x ↦ WithLp.toLp 2 ![partialDeriv2D 1 φ x, -partialDeriv2D 0 φ x] := by rfl

@[simp] theorem curl2Perp_apply_zero (φ : Euc2 → ℝ) (x : Euc2) :
    (curl2Perp φ x).ofLp 0 = partialDeriv2D 1 φ x := by rfl

@[simp] theorem curl2Perp_apply_one (φ : Euc2 → ℝ) (x : Euc2) :
    (curl2Perp φ x).ofLp 1 = -partialDeriv2D 0 φ x := by rfl

/-- Planar scalar curl `∂_0 u_1 - ∂_1 u_0` on `ℝ²`. -/
noncomputable def curl2Scalar (u : Euc2 → Euc2) (x : Euc2) : ℝ :=
  partialDeriv2D 0 (fun y ↦ (u y).ofLp 1) x - partialDeriv2D 1 (fun y ↦ (u y).ofLp 0) x

theorem curl2Scalar_def (u : Euc2 → Euc2) : curl2Scalar u = fun x ↦
    partialDeriv2D 0 (fun y ↦ (u y).ofLp 1) x - partialDeriv2D 1 (fun y ↦ (u y).ofLp 0) x := by
  rfl

@[simp] theorem curl2Scalar_apply (u : Euc2 → Euc2) (x : Euc2) : curl2Scalar u x =
    partialDeriv2D 0 (fun y ↦ (u y).ofLp 1) x - partialDeriv2D 1 (fun y ↦ (u y).ofLp 0) x := by
  rfl

/-- Planar vector double curl `∇ × (∇ × u) = ∇^⊥ (curl u)` on `ℝ²`. -/
noncomputable def curlCurl2 (u : Euc2 → Euc2) (x : Euc2) : Euc2 := curl2Perp (curl2Scalar u) x

theorem curlCurl2_def (u : Euc2 → Euc2) :
    curlCurl2 u = fun x ↦ curl2Perp (curl2Scalar u) x := by rfl

@[simp] theorem curlCurl2_apply (u : Euc2 → Euc2) (x : Euc2) :
    curlCurl2 u x = curl2Perp (curl2Scalar u) x := by rfl

end PlanarOperators

/-! ### 2. Private Planar Calculus and Parametric Integral Helpers -/

section PlanarHelpers

private noncomputable def e0 : Euc2 := EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def e1 : Euc2 := EuclideanSpace.single 1 (1 : ℝ)

private lemma vec2_eq_smul_basis (a b : ℝ) : (!₂[a, b] : Euc2) = a • e0 + b • e1 := by
  ext i; fin_cases i <;> simp [e0, e1]

private lemma contDiff_partialDeriv2D (n : WithTop ℕ∞) {m : WithTop ℕ∞} (hm : n + 1 ≤ m)
    {f : Euc2 → ℝ} (hf : ContDiff ℝ m f) (j : Fin 2) : ContDiff ℝ n (partialDeriv2D j f) :=
  partialDeriv2D_def j f ▸ (hf.fderiv_right hm).clm_apply contDiff_const

private lemma contDiff_partialDeriv2D_uncurry (n : WithTop ℕ∞) {m : WithTop ℕ∞} (hm : n + 1 ≤ m)
    {φ : ℝ → Euc2 → ℝ} (hφ : ContDiff ℝ m (uncurry φ)) (j : Fin 2) :
    ContDiff ℝ n (fun p : ℝ × Euc2 ↦ partialDeriv2D j (φ p.1) p.2) := by
  refine contDiffOn_univ.mp (((hφ.fderiv_right hm).clm_apply
    (contDiff_const (c := (0, EuclideanSpace.single j (1 : ℝ))))).contDiffOn.congr fun p _ ↦ ?_)
  have hne : m ≠ 0 := fun h0 ↦ by subst h0; cases n <;> simp at hm
  rw [partialDeriv2D_apply, show φ p.1 = uncurry φ ∘ (fun x : Euc2 ↦ (p.1, x)) from rfl,
    ((hφ.differentiable hne p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv]; rfl

private lemma partialDeriv2D_const_mul {f : Euc2 → ℝ} {x : Euc2}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (j : Fin 2) :
    partialDeriv2D j (fun y ↦ c * f y) x = c * partialDeriv2D j f x := by
  simp [partialDeriv2D_apply, fderiv_const_mul hf]

private lemma partialDeriv2D_neg {f : Euc2 → ℝ} (x : Euc2) (j : Fin 2) :
    partialDeriv2D j (fun y ↦ -f y) x = -partialDeriv2D j f x := by
  simp [partialDeriv2D_apply, fderiv_fun_neg]

private lemma partialDeriv2D_comm (i j : Fin 2) {f : Euc2 → ℝ} {x : Euc2}
    (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv2D i (partialDeriv2D j f) x = partialDeriv2D j (partialDeriv2D i f) x := by
  simp only [partialDeriv2D_def, partialDeriv2D_apply]
  exact TauCeti.fderiv_fderiv_apply_comm hf (by simp)
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

private lemma fderiv_eq_zero_of_le_norm_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Euc2 → E} (hf : ContDiff ℝ 1 f) {x₀ : Euc2} {R : ℝ}
    (h0 : ∀ y, R ≤ ‖y - x₀‖ → f y = 0) {y : Euc2} (hy : R ≤ ‖y - x₀‖) : fderiv ℝ f y = 0 := by
  have hev_lt : ∀ z, R < ‖z - x₀‖ → fderiv ℝ f z = 0 := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] 0 := mem_of_superset (Metric.ball_mem_nhds z (sub_pos.mpr hz))
      fun w hw ↦ h0 w (by
        have htri := norm_sub_norm_le (z - x₀) (z - w)
        rw [show (z - x₀) - (z - w) = w - x₀ by abel, norm_sub_rev z w] at htri
        rw [Metric.mem_ball, dist_eq_norm] at hw; linarith)
    simpa using hev.fderiv_eq
  rcases lt_or_eq_of_le hy with hlt | heq
  · exact hev_lt y hlt
  · by_cases hyx : y = x₀
    · rw [show f = (0 : Euc2 → E) from funext fun z ↦ h0 z ((by
        rw [hyx, sub_self, norm_zero] at heq; exact heq : R = 0) ▸ norm_nonneg _)]; simp
    · let seq : ℕ → Euc2 := fun n ↦ y + ((n : ℝ) + 1)⁻¹ • (y - x₀)
      have htend : Tendsto seq atTop (𝓝 y) := by
        simpa [seq] using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).smul
          (tendsto_const_nhds (x := y - x₀)))
      have hconst0 : Tendsto (fun _ : ℕ ↦ (0 : Euc2 →L[ℝ] E)) atTop (𝓝 0) := tendsto_const_nhds
      exact tendsto_nhds_unique ((hf.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp htend)
        (hconst0.congr fun n ↦ (hev_lt (seq n) <| by
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          have hyn : 0 < ‖y - x₀‖ := norm_sub_pos_iff.mpr hyx
          rw [show seq n - x₀ = (1 + ((n : ℝ) + 1)⁻¹) • (y - x₀) by
            simp only [seq]; rw [add_smul, one_smul]; abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← heq]; nlinarith).symm)

private lemma hasDerivAt_line (x₀ v : Euc2) (r : ℝ) : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v r := by
  simpa using (((hasFDerivAt_id r).smul_const v).const_add x₀).hasDerivAt

private lemma hasDerivAt_mul_self_zero {F : ℝ → ℝ} (hF : ContinuousAt F 0) :
    HasDerivAt (fun t ↦ t * F t) (F 0) 0 :=
  hasDerivAt_iff_tendsto_slope.mpr ((hF.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0); simp [slope_def_field, ht]))

private lemma hasDerivAt_integral_of_contDiff {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {x₀ : ℝ} {G' : ℝ → ℝ} (hG' : ∀ t, HasDerivAt (fun x ↦ G (x, t)) (G' t) x₀) (a b : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in a..b, G (x, t)) (∫ t in a..b, G' t) x₀ := by
  have h := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (x₀ := x₀) (a := a) (b := b)
    isOpen_univ hG.contDiffOn (subset_univ _)).2
  refine h.congr_deriv (intervalIntegral.integral_congr fun t _ ↦ ?_)
  have hcomp := ((hG.differentiable one_ne_zero (x₀, t)).hasFDerivAt.comp x₀
    ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const t x₀))).hasDerivAt
  exact hcomp.unique (hG' t)

private lemma partialDeriv2D_parametric_intervalIntegral {G : Euc2 × ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (a b : ℝ) (j : Fin 2) (x₀ : Euc2) :
    partialDeriv2D j (fun x ↦ ∫ t in a..b, G (x, t)) x₀ =
      ∫ t in a..b, partialDeriv2D j (fun x ↦ G (x, t)) x₀ := by
  let ej : Euc2 := EuclideanSpace.single j (1 : ℝ)
  have hIntCD : ContDiff ℝ 1 (fun x ↦ ∫ t in a..b, G (x, t)) := hG.parametric_intervalIntegral
  have hline : HasDerivAt (fun s : ℝ ↦ ∫ t in a..b, G (x₀ + s • ej, t))
      (partialDeriv2D j (fun x ↦ ∫ t in a..b, G (x, t)) x₀) (0 : ℝ) := by
    have hF := ((hIntCD.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_line x₀ ej 0)
    simpa only [Function.comp_def, zero_smul, add_zero, partialDeriv2D_apply, ej] using hF
  have hH : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ G (x₀ + p.1 • ej, p.2)) :=
    hG.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
  have hline2 := hasDerivAt_integral_of_contDiff hH (x₀ := 0) (G' := fun t ↦
      partialDeriv2D j (fun x ↦ G (x, t)) x₀) (fun t ↦ by
    have hf0 : HasFDerivAt G (fderiv ℝ G (x₀, t)) (x₀ + (0 : ℝ) • ej, t) := by
      rw [zero_smul, add_zero]; exact (hG.differentiable one_ne_zero (x₀, t)).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ ↦ G (x₀ + s • ej, t))
        ((fderiv ℝ G (x₀, t)) ((ContinuousLinearMap.toSpanSingleton ℝ ej).prod 0 1)) 0 :=
      (hf0.comp (0 : ℝ)
        ((hasDerivAt_line x₀ ej 0).hasFDerivAt.prodMk (hasFDerivAt_const t 0))).hasDerivAt
    have h2 : partialDeriv2D j (fun x ↦ G (x, t)) x₀ =
        (fderiv ℝ G (x₀, t)) ((ContinuousLinearMap.toSpanSingleton ℝ ej).prod 0 1) := by
      rw [partialDeriv2D_apply, show (fun x ↦ G (x, t)) = G ∘ (fun x : Euc2 ↦ (x, t)) from rfl,
        ((hG.differentiable one_ne_zero (x₀, t)).hasFDerivAt.comp x₀
          ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const t x₀))).fderiv]
      simp [ej]
    exact h2 ▸ h1) a b
  exact hline.unique hline2

private lemma scalarLaplacian2D_eq_fderiv_fderiv {f : Euc2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Euc2) :
    scalarLaplacian2D f x = fderiv ℝ (fderiv ℝ f) x e0 e0 + fderiv ℝ (fderiv ℝ f) x e1 e1 := by
  have hd (j : Fin 2) : partialDeriv2D j (partialDeriv2D j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
    rw [partialDeriv2D_apply, partialDeriv2D_def]
    simpa [ContinuousLinearMap.flip_apply] using congrArg
      (fun L : Euc2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single j (1 : ℝ)))
      ((hf.contDiffAt (x := x)).hasFDerivAt_fderiv_apply le_rfl
        (EuclideanSpace.single j (1 : ℝ))).fderiv
  rw [scalarLaplacian2D_apply, Fin.sum_univ_two, hd 0, hd 1]; rfl

end PlanarHelpers

/-! ### 3. 2D Spherical Means, Darboux Identity, and Poisson Wave Formula -/

section PoissonWave2D

/-- Nonsingular 2D spherical mean `M(x, ρ) = (1 / 2π) ∫_0^{2π} g(x + ρ (cos θ, sin θ)) dθ`. -/
noncomputable def sphereMean2D (g : Euc2 → ℝ) (x : Euc2) (ρ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    g (x + ρ • !₂[Real.cos θ, Real.sin θ])

theorem sphereMean2D_def (g : Euc2 → ℝ) (x : Euc2) (ρ : ℝ) :
    sphereMean2D g x ρ = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      g (x + ρ • !₂[Real.cos θ, Real.sin θ]) := by rfl

@[simp] theorem sphereMean2D_zero (g : Euc2 → ℝ) (x : Euc2) : sphereMean2D g x 0 = g x := by
  rw [sphereMean2D_def]; simp; field_simp [Real.pi_ne_zero]

private noncomputable def eVec (θ : ℝ) : Euc2 := !₂[Real.cos θ, Real.sin θ]

private noncomputable def ePerp (θ : ℝ) : Euc2 := !₂[-Real.sin θ, Real.cos θ]

private lemma eVec_def (θ : ℝ) : eVec θ = !₂[Real.cos θ, Real.sin θ] := rfl

private lemma contDiff_eVec {n : WithTop ℕ∞} : ContDiff ℝ n eVec :=
  (show eVec = fun _ ↦ Real.cos _ • e0 + Real.sin _ • e1 from
    funext fun _ ↦ vec2_eq_smul_basis _ _) ▸
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

private lemma contDiff_ePerp {n : WithTop ℕ∞} : ContDiff ℝ n ePerp :=
  (show ePerp = fun _ ↦ (-Real.sin _) • e0 + Real.cos _ • e1 from
    funext fun _ ↦ vec2_eq_smul_basis _ _) ▸
    (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)

private lemma hasDerivAt_eVec (θ : ℝ) : HasDerivAt eVec (ePerp θ) θ :=
  (show eVec = fun _ ↦ Real.cos _ • e0 + Real.sin _ • e1 from
    funext fun _ ↦ vec2_eq_smul_basis _ _) ▸
  (show ePerp θ = (-Real.sin θ) • e0 + Real.cos θ • e1 from vec2_eq_smul_basis _ _) ▸
    (((Real.hasDerivAt_cos θ).smul_const e0).add ((Real.hasDerivAt_sin θ).smul_const e1))

private lemma hasDerivAt_ePerp (θ : ℝ) : HasDerivAt ePerp (-eVec θ) θ := by
  rw [show ePerp = fun t ↦ (-Real.sin t) • e0 + Real.cos t • e1 from
    funext fun t ↦ vec2_eq_smul_basis _ _, eVec, vec2_eq_smul_basis, neg_add, ← neg_smul,
    ← neg_smul]
  exact ((Real.hasDerivAt_sin θ).neg.smul_const e0).add ((Real.hasDerivAt_cos θ).smul_const e1)

private lemma norm_eVec (θ : ℝ) : ‖eVec θ‖ = 1 := by
  have hsq : ‖eVec θ‖ ^ 2 = 1 := by
    rw [eVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (eVec θ)]

private lemma hessian_trace_rot {B : Euc2 →L[ℝ] Euc2 →L[ℝ] ℝ} (θ : ℝ) :
    B (eVec θ) (eVec θ) + B (ePerp θ) (ePerp θ) = B e0 e0 + B e1 e1 := by
  rw [eVec, ePerp, vec2_eq_smul_basis, vec2_eq_smul_basis]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  calc _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (B e0 e0 + B e1 e1) := by ring
    _ = B e0 e0 + B e1 e1 := by rw [Real.cos_sq_add_sin_sq, one_mul]

/-- Smoothness of `sphereMean2D g` in `(x, ρ)` whenever `g` is `C^n`. -/
theorem contDiff_sphereMean2D {n : ℕ∞} {g : Euc2 → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p : Euc2 × ℝ ↦ sphereMean2D g p.1 p.2) :=
  contDiff_const.mul (hg.comp ((contDiff_fst.fst).add
    ((contDiff_fst.snd).smul (contDiff_eVec.comp contDiff_snd)))).parametric_intervalIntegral

private lemma partialDeriv2D_sphereMean2D {g : Euc2 → ℝ} (hg : ContDiff ℝ 1 g) (j : Fin 2)
    (x : Euc2) (ρ : ℝ) :
    partialDeriv2D j (fun y ↦ sphereMean2D g y ρ) x = sphereMean2D (partialDeriv2D j g) x ρ := by
  have hG : ContDiff ℝ 1 (fun p : Euc2 × ℝ ↦ g (p.1 + ρ • eVec p.2)) :=
    hg.comp (contDiff_fst.add ((contDiff_const (c := ρ)).smul (contDiff_eVec.comp contDiff_snd)))
  rw [show (fun y ↦ sphereMean2D g y ρ) =
      fun y ↦ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (y + ρ • eVec θ) from rfl,
    partialDeriv2D_const_mul (hG.parametric_intervalIntegral.differentiable one_ne_zero x),
    partialDeriv2D_parametric_intervalIntegral hG 0 (2 * Real.pi) j x, sphereMean2D_def]
  refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  simpa [partialDeriv2D_apply, eVec, Function.comp_def] using
    congrArg (fun L : Euc2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
      (((hg.differentiable one_ne_zero (x + ρ • eVec θ)).hasFDerivAt).comp x
        ((hasFDerivAt_id x).add_const (ρ • eVec θ))).fderiv

private lemma hasDerivAt_sphereMean2D_rho {g : Euc2 → ℝ} (hg : ContDiff ℝ 1 g) (x : Euc2) (ρ : ℝ) :
    HasDerivAt (fun r ↦ sphereMean2D g x r)
      ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ g (x + ρ • eVec θ) (eVec θ)) ρ := by
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g (x + p.1 • eVec p.2)) :=
    hg.comp (contDiff_const.add (contDiff_fst.smul (contDiff_eVec.comp contDiff_snd)))
  refine (hasDerivAt_integral_of_contDiff hG (x₀ := ρ) (fun θ ↦ ?_)
    0 (2 * Real.pi)).const_mul (1 / (2 * Real.pi))
  simpa only [Function.comp_def, eVec] using
    ((hg.differentiable one_ne_zero (x + ρ • eVec θ)).hasFDerivAt).comp_hasDerivAt ρ
      (hasDerivAt_line x (eVec θ) ρ)

private lemma hasDerivAt_deriv_sphereMean2D_rho {g : Euc2 → ℝ} (hg : ContDiff ℝ 2 g)
    (x : Euc2) (ρ : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ sphereMean2D g x s) r)
      ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ (fderiv ℝ g) (x + ρ • eVec θ) (eVec θ) (eVec θ)) ρ := by
  rw [show (fun r ↦ deriv (fun s ↦ sphereMean2D g x s) r) =
      fun r ↦ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ g (x + r • eVec θ) (eVec θ) from
      funext fun r ↦ (hasDerivAt_sphereMean2D_rho (hg.of_le one_le_two) x r).deriv]
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ g (x + p.1 • eVec p.2) (eVec p.2)) :=
    ((hg.fderiv_right (m := 1) le_rfl).comp
      (contDiff_const.add (contDiff_fst.smul (contDiff_eVec.comp contDiff_snd)))).clm_apply
      (contDiff_eVec.comp contDiff_snd)
  refine (hasDerivAt_integral_of_contDiff hG (x₀ := ρ) (fun θ ↦ ?_) 0 (2 * Real.pi)).const_mul _
  simpa only [Function.comp_def, ContinuousLinearMap.flip_apply] using
    ((hg.contDiffAt (x := x + ρ • eVec θ)).hasFDerivAt_fderiv_apply le_rfl (eVec θ)).comp_hasDerivAt
      ρ (hasDerivAt_line x (eVec θ) ρ)

/-- Nonsingular Darboux identity `ρ ∂_{ρρ} M + ∂_ρ M = ρ Δ_x M` valid for all `ρ : ℝ`. -/
theorem darboux_sphereMean2D {g : Euc2 → ℝ} (hg : ContDiff ℝ 2 g) (x : Euc2) (ρ : ℝ) :
    ρ * deriv (fun r ↦ deriv (fun s ↦ sphereMean2D g x s) r) ρ +
        deriv (fun r ↦ sphereMean2D g x r) ρ =
      ρ * scalarLaplacian2D (fun y ↦ sphereMean2D g y ρ) x := by
  have hev_c : Continuous eVec := (contDiff_eVec (n := (0 : ℕ∞))).continuous
  have hep_c : Continuous ePerp := (contDiff_ePerp (n := (0 : ℕ∞))).continuous
  have hfd_c : Continuous (fderiv ℝ g) := (hg.of_le one_le_two).continuous_fderiv one_ne_zero
  have hfd2_c : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    ((hg.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) (by norm_num)).continuous
  have hcurve_c : Continuous fun θ : ℝ ↦ x + ρ • eVec θ := continuous_const.add (hev_c.const_smul ρ)
  have hstep (j : Fin 2) : partialDeriv2D j (partialDeriv2D j (fun y ↦ sphereMean2D g y ρ)) x =
      sphereMean2D (partialDeriv2D j (partialDeriv2D j g)) x ρ := by
    rw [show partialDeriv2D j (fun y ↦ sphereMean2D g y ρ) =
        fun y ↦ sphereMean2D (partialDeriv2D j g) y ρ from
      funext fun y ↦ partialDeriv2D_sphereMean2D (hg.of_le one_le_two) j y ρ]
    exact partialDeriv2D_sphereMean2D (contDiff_partialDeriv2D 1 (by norm_num) hg j) j x ρ
  have hi_lap_j (j : Fin 2) :
      IntervalIntegrable (fun θ ↦ partialDeriv2D j (partialDeriv2D j g) (x + ρ • eVec θ))
        volume 0 (2 * Real.pi) :=
    ((contDiff_partialDeriv2D 0 (by norm_num) (contDiff_partialDeriv2D 1 (by norm_num) hg j)
      j).continuous.comp hcurve_c).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hlap_sm : scalarLaplacian2D (fun y ↦ sphereMean2D g y ρ) x =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        scalarLaplacian2D g (x + ρ • eVec θ) := by
    have hrew (j : Fin 2) : sphereMean2D (partialDeriv2D j (partialDeriv2D j g)) x ρ =
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          partialDeriv2D j (partialDeriv2D j g) (x + ρ • eVec θ) := rfl
    rw [scalarLaplacian2D_apply, Fin.sum_univ_two, hstep 0, hstep 1, hrew 0, hrew 1, ← mul_add,
      ← intervalIntegral.integral_add (hi_lap_j 0) (hi_lap_j 1)]
    exact congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun θ _ ↦ by
      simp [scalarLaplacian2D_apply, Fin.sum_univ_two])
  rw [(hasDerivAt_sphereMean2D_rho (hg.of_le one_le_two) x ρ).deriv,
    (hasDerivAt_deriv_sphereMean2D_rho hg x ρ).deriv, hlap_sm]
  let Φ' : ℝ → ℝ := fun θ ↦ ρ * fderiv ℝ (fderiv ℝ g) (x + ρ • eVec θ) (ePerp θ) (ePerp θ) -
    fderiv ℝ g (x + ρ • eVec θ) (eVec θ)
  have hΦ'_c : Continuous Φ' :=
    (continuous_const.mul (((hfd2_c.comp hcurve_c).clm_apply hep_c).clm_apply hep_c)).sub
      ((hfd_c.comp hcurve_c).clm_apply hev_c)
  have hΦ'_ii : IntervalIntegrable Φ' volume 0 (2 * Real.pi) :=
    hΦ'_c.intervalIntegrable 0 (2 * Real.pi)
  have hibp : ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ' θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦
      fderiv ℝ g (x + ρ • eVec θ) (ePerp θ)) (fun θ _ ↦
      (((hg.contDiffAt (x := x + ρ • eVec θ)).hasFDerivAt_fderiv le_rfl).comp_hasDerivAt
        θ (((hasDerivAt_eVec θ).const_smul ρ).const_add x) |>.clm_apply
        (hasDerivAt_ePerp θ)).congr_deriv (by
          simp [Φ', map_smul, map_neg, smul_eq_mul, sub_eq_add_neg])) hΦ'_ii]
    simp [eVec, ePerp, Real.cos_two_pi, Real.sin_two_pi]
  have hi1 : IntervalIntegrable (fun θ ↦
      fderiv ℝ (fderiv ℝ g) (x + ρ • eVec θ) (eVec θ) (eVec θ)) volume 0 (2 * Real.pi) :=
    (((hfd2_c.comp hcurve_c).clm_apply hev_c).clm_apply hev_c).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun θ ↦ fderiv ℝ g (x + ρ • eVec θ) (eVec θ))
      volume 0 (2 * Real.pi) :=
    ((hfd_c.comp hcurve_c).clm_apply hev_c).intervalIntegrable 0 (2 * Real.pi)
  have hilap : IntervalIntegrable (fun θ ↦ scalarLaplacian2D g (x + ρ • eVec θ))
      volume 0 (2 * Real.pi) := by
    simpa only [scalarLaplacian2D_apply, Fin.sum_univ_two] using (hi_lap_j 0).add (hi_lap_j 1)
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ρ * fderiv ℝ (fderiv ℝ g) (x + ρ • eVec θ) (eVec θ) (eVec θ) +
        fderiv ℝ g (x + ρ • eVec θ) (eVec θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (ρ * scalarLaplacian2D g (x + ρ • eVec θ) - Φ' θ) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      have hsl := scalarLaplacian2D_eq_fderiv_fderiv hg (x + ρ • eVec θ)
      have hrot := hessian_trace_rot (B := fderiv ℝ (fderiv ℝ g) (x + ρ • eVec θ)) θ
      dsimp only [Φ'] at *
      linear_combination ρ * (hrot - hsl)
  rw [mul_left_comm ρ (1 / (2 * Real.pi)),
    ← intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := 2 * Real.pi) ρ _,
    ← mul_add, ← intervalIntegral.integral_add (hi1.const_mul ρ) hi2, hint_eq,
    intervalIntegral.integral_sub (hilap.const_mul ρ) hΦ'_ii, hibp, sub_zero,
    intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := 2 * Real.pi) ρ _]; ring

/-- Nonsingular 2D Poisson wave operator
`u(t, x) = t ∫_0^{π/2} sin s * sphereMean2D g x (t * sin s) ds`. -/
noncomputable def poissonWave2D (g : Euc2 → ℝ) (t : ℝ) (x : Euc2) : ℝ :=
  t * ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s * sphereMean2D g x (t * Real.sin s)

theorem poissonWave2D_def (g : Euc2 → ℝ) (t : ℝ) (x : Euc2) :
    poissonWave2D g t x =
      t * ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s * sphereMean2D g x (t * Real.sin s) := by rfl

/-- Smoothness of `poissonWave2D g` in `(t, x)` whenever `g` is `C^n`. -/
theorem contDiff_poissonWave2D {n : ℕ∞} {g : Euc2 → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (uncurry (poissonWave2D g)) :=
  contDiff_fst.mul ((Real.contDiff_sin.comp contDiff_snd).mul
    ((contDiff_sphereMean2D hg).comp (contDiff_fst.snd.prodMk
      (contDiff_fst.fst.mul (Real.contDiff_sin.comp contDiff_snd))))).parametric_intervalIntegral

@[simp] theorem poissonWave2D_zero (g : Euc2 → ℝ) (x : Euc2) : poissonWave2D g 0 x = 0 := by
  simp [poissonWave2D_def]

private lemma hasDerivAt_poissonWave2D_zero {g : Euc2 → ℝ} (hg : Continuous g) (x : Euc2) :
    HasDerivAt (fun t ↦ poissonWave2D g t x) (g x) 0 := by
  let I : ℝ → ℝ := fun t ↦
    ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s * sphereMean2D g x (t * Real.sin s)
  have hI0 : I 0 = g x := by simp [I, sphereMean2D_zero]
  have hm : ContDiff ℝ (0 : ℕ∞) (fun p : Euc2 × ℝ ↦ sphereMean2D g p.1 p.2) := by
    have harg : ContDiff ℝ (0 : ℕ∞) (fun q : (Euc2 × ℝ) × ℝ ↦ g (q.1.1 + q.1.2 • eVec q.2)) :=
      contDiff_zero.mpr (hg.comp ((continuous_fst.fst).add ((continuous_fst.snd).smul
        ((contDiff_eVec (n := (0 : ℕ∞))).continuous.comp continuous_snd))))
    simpa only [sphereMean2D_def, eVec] using contDiff_const.mul harg.parametric_intervalIntegral
  have hcont_I : Continuous I := contDiff_zero.mp
    (((Real.contDiff_sin.comp contDiff_snd).mul (hm.comp (contDiff_const.prodMk
      (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))))).parametric_intervalIntegral)
  exact hI0 ▸ (hasDerivAt_mul_self_zero hcont_I.continuousAt).congr_of_eventuallyEq
    (.of_forall fun t ↦ poissonWave2D_def g t x)

/-- Initial velocity `∂_t (poissonWave2D g)(0, x) = g x` for continuous `g`. -/
theorem deriv_poissonWave2D_zero {g : Euc2 → ℝ} (hg : Continuous g) (x : Euc2) :
    deriv (fun t ↦ poissonWave2D g t x) 0 = g x :=
  (hasDerivAt_poissonWave2D_zero hg x).deriv

private lemma partialDeriv2D_poissonWave2D {g : Euc2 → ℝ} (hg : ContDiff ℝ 1 g) (j : Fin 2)
    (t : ℝ) (x : Euc2) :
    partialDeriv2D j (poissonWave2D g t) x = poissonWave2D (partialDeriv2D j g) t x := by
  have hM_cd := contDiff_sphereMean2D (n := 1) hg
  have hG : ContDiff ℝ 1 (fun q : Euc2 × ℝ ↦
      Real.sin q.2 * sphereMean2D g q.1 (t * Real.sin q.2)) :=
    (Real.contDiff_sin.comp contDiff_snd).mul (hM_cd.comp
      (contDiff_fst.prodMk (contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd))))
  rw [show poissonWave2D g t = fun z ↦
      t * ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s * sphereMean2D g z (t * Real.sin s) from
        funext (poissonWave2D_def g t),
    partialDeriv2D_const_mul (hG.parametric_intervalIntegral.differentiable one_ne_zero x),
    partialDeriv2D_parametric_intervalIntegral hG 0 (Real.pi / 2) j x, poissonWave2D_def]
  refine congrArg (t * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  have hd_sm : DifferentiableAt ℝ (fun z ↦ sphereMean2D g z (t * Real.sin s)) x :=
    (hM_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  rw [partialDeriv2D_const_mul hd_sm (Real.sin s) j, partialDeriv2D_sphereMean2D hg j x]

private lemma scalarLaplacian2D_poissonWave2D {g : Euc2 → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ)
    (x : Euc2) :
    scalarLaplacian2D (poissonWave2D g t) x =
      ∫ s in (0 : ℝ)..(Real.pi / 2),
        (t * Real.sin s) * scalarLaplacian2D (fun y ↦ sphereMean2D g y (t * Real.sin s)) x := by
  have hp2 (j : Fin 2) : partialDeriv2D j (partialDeriv2D j (poissonWave2D g t)) x =
      poissonWave2D (partialDeriv2D j (partialDeriv2D j g)) t x := by
    rw [show partialDeriv2D j (poissonWave2D g t) = poissonWave2D (partialDeriv2D j g) t from
      funext (partialDeriv2D_poissonWave2D (hg.of_le one_le_two) j t)]
    exact partialDeriv2D_poissonWave2D (contDiff_partialDeriv2D 1 (by norm_num) hg j) j t x
  have hi (j : Fin 2) : IntervalIntegrable (fun s ↦
      Real.sin s * sphereMean2D (partialDeriv2D j (partialDeriv2D j g)) x (t * Real.sin s))
      volume 0 (Real.pi / 2) :=
    (Real.continuous_sin.mul ((contDiff_sphereMean2D (n := (0 : ℕ∞)) (contDiff_partialDeriv2D 0
      (by norm_num) (contDiff_partialDeriv2D 1 (by norm_num) hg j) j)).continuous.comp
      (continuous_const.prodMk (Real.continuous_sin.const_mul t)))).intervalIntegrable 0 _
  rw [scalarLaplacian2D_apply, Fin.sum_univ_two, hp2 0, hp2 1, poissonWave2D_def,
    poissonWave2D_def, ← mul_add, ← intervalIntegral.integral_add (hi 0) (hi 1),
    ← intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := Real.pi / 2) t _]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hs (j : Fin 2) : partialDeriv2D j (fun y ↦ sphereMean2D g y (t * Real.sin s)) =
      fun y ↦ sphereMean2D (partialDeriv2D j g) y (t * Real.sin s) :=
    funext fun y ↦ partialDeriv2D_sphereMean2D (hg.of_le one_le_two) j y (t * Real.sin s)
  rw [scalarLaplacian2D_apply, Fin.sum_univ_two, hs 0, hs 1,
    partialDeriv2D_sphereMean2D (contDiff_partialDeriv2D 1 (by norm_num) hg 0) 0 x _,
    partialDeriv2D_sphereMean2D (contDiff_partialDeriv2D 1 (by norm_num) hg 1) 1 x _]; ring

private lemma integral_sin_darboux_zero (t : ℝ) {M₁ M₂ : ℝ → ℝ} (hM1 : ContDiff ℝ 1 M₁)
    (hM1_at : ∀ ρ, HasDerivAt M₁ (M₂ ρ) ρ) (hM2_cont : Continuous M₂) :
    ∫ s in (0 : ℝ)..(Real.pi / 2), ((2 * Real.sin s ^ 2 - 1) * M₁ (t * Real.sin s) +
      (t * Real.sin s ^ 3 - t * Real.sin s) * M₂ (t * Real.sin s)) = 0 := by
  let Ψ' : ℝ → ℝ := fun s ↦ (2 * Real.sin s ^ 2 - 1) * M₁ (t * Real.sin s) +
    (t * Real.sin s ^ 3 - t * Real.sin s) * M₂ (t * Real.sin s)
  have hΨ : ∀ s, HasDerivAt (fun r ↦ -Real.sin r * Real.cos r * M₁ (t * Real.sin r))
      (Ψ' s) s := fun s ↦ by
    have htrig : HasDerivAt (fun r ↦ -Real.sin r * Real.cos r)
        (2 * Real.sin s ^ 2 - 1) s :=
      ((Real.hasDerivAt_sin s).neg.fun_mul (Real.hasDerivAt_cos s)).congr_deriv (by
        simp only [Pi.neg_apply]; linear_combination -Real.cos_sq_add_sin_sq s)
    refine (htrig.fun_mul ((hM1_at _).comp s
      ((Real.hasDerivAt_sin s).const_mul t))).congr_deriv ?_
    dsimp only [Function.comp_def, Ψ']
    linear_combination (-t * Real.sin s * M₂ (t * Real.sin s)) * Real.cos_sq_add_sin_sq s
  have hΨ'_cont : Continuous Ψ' :=
    (((continuous_const.mul (Real.continuous_sin.pow 2)).sub continuous_const).mul
      (hM1.continuous.comp (Real.continuous_sin.const_mul t))).add
      (((continuous_const.mul (Real.continuous_sin.pow 3)).sub
        (Real.continuous_sin.const_mul t)).mul (hM2_cont.comp (Real.continuous_sin.const_mul t)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΨ s)
    (hΨ'_cont.intervalIntegrable 0 _)]; simp

/-- `poissonWave2D g` satisfies the 2D wave equation `∂_{tt} u = Δ_x u` identically on `ℝ × ℝ²`
for any `C^2` initial velocity `g`. -/
theorem poissonWave2D_wave_eq {g : Euc2 → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ) (x : Euc2) :
    deriv (fun s ↦ deriv (fun r ↦ poissonWave2D g r x) s) t =
      scalarLaplacian2D (poissonWave2D g t) x := by
  let M : Euc2 → ℝ → ℝ := fun y ρ ↦ sphereMean2D g y ρ
  let M₁ : ℝ → ℝ := fun ρ ↦ deriv (fun r ↦ M x r) ρ
  let M₂ : ℝ → ℝ := fun ρ ↦ deriv M₁ ρ
  have harg_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ x + p.1 • eVec p.2) :=
    contDiff_const.add (contDiff_fst.smul (contDiff_eVec.comp contDiff_snd))
  have hM1_cd : ContDiff ℝ 1 M₁ :=
    (show M₁ = fun ρ ↦ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      fderiv ℝ g (x + ρ • eVec θ) (eVec θ) from
      funext fun ρ ↦ (hasDerivAt_sphereMean2D_rho (hg.of_le one_le_two) x ρ).deriv) ▸
    contDiff_const.mul (((hg.fderiv_right (m := 1) le_rfl).comp harg_cd).clm_apply
      (contDiff_eVec.comp contDiff_snd)).parametric_intervalIntegral
  have hM2_cont : Continuous M₂ :=
    (show M₂ = fun ρ ↦ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      fderiv ℝ (fderiv ℝ g) (x + ρ • eVec θ) (eVec θ) (eVec θ) from
      funext fun ρ ↦ (hasDerivAt_deriv_sphereMean2D_rho hg x ρ).deriv) ▸
    (contDiff_const.mul (((((hg.fderiv_right (m := (1 : ℕ∞)) le_rfl).fderiv_right
      (m := (0 : ℕ∞)) (by norm_num)).comp (harg_cd.of_le zero_le_one)).clm_apply
      (contDiff_eVec.comp contDiff_snd)).clm_apply
      (contDiff_eVec.comp contDiff_snd)).parametric_intervalIntegral (n := (0 : ℕ∞))).continuous
  have hM_der ρ : HasDerivAt (fun r ↦ M x r) (M₁ ρ) ρ :=
    (hasDerivAt_sphereMean2D_rho (hg.of_le one_le_two) x ρ).congr_deriv
      (hasDerivAt_sphereMean2D_rho (hg.of_le one_le_two) x ρ).deriv.symm
  have hM1_at ρ : HasDerivAt M₁ (M₂ ρ) ρ :=
    (hM1_cd.differentiable one_ne_zero ρ).hasDerivAt.congr_deriv rfl
  let I₀ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s * M x (r * Real.sin s)
  let I₁ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s ^ 2 * M₁ (r * Real.sin s)
  let I₂ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s ^ 3 * M₂ (r * Real.sin s)
  have hsin_der (s r : ℝ) : HasDerivAt (fun q : ℝ ↦ q * Real.sin s) (Real.sin s) r := by
    simpa using ((hasFDerivAt_id r).mul_const (Real.sin s)).hasDerivAt
  have hI₀_der r : HasDerivAt I₀ (I₁ r) r := (hasDerivAt_integral_of_contDiff
    ((Real.contDiff_sin.comp contDiff_snd).mul ((contDiff_sphereMean2D (n := 1)
      (hg.of_le one_le_two)).comp (contDiff_const.prodMk
        (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))))) (x₀ := r) (fun s ↦
      (((hM_der _).comp r (hsin_der s r)).const_mul (Real.sin s)).congr_deriv (by ring))
      0 (Real.pi / 2)).congr_deriv rfl
  have hI₁_der : HasDerivAt I₁ (I₂ t) t := (hasDerivAt_integral_of_contDiff
    (((Real.contDiff_sin.comp contDiff_snd).pow 2).mul
      (hM1_cd.comp (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)))) (x₀ := t) (fun s ↦
      (((hM1_at _).comp t (hsin_der s t)).const_mul (Real.sin s ^ 2)).congr_deriv (by ring))
      0 (Real.pi / 2)).congr_deriv rfl
  have hutt : deriv (fun s ↦ deriv (fun r ↦ poissonWave2D g r x) s) t = 2 * I₁ t + t * I₂ t := by
    rw [show (fun r ↦ deriv (fun q ↦ poissonWave2D g q x) r) = fun r ↦ I₀ r + r * I₁ r from
      funext fun r ↦ (by simpa only [one_mul, poissonWave2D_def, I₀] using
        (hasDerivAt_id' r).fun_mul (hI₀_der r) :
        HasDerivAt (fun q ↦ poissonWave2D g q x) (I₀ r + r * I₁ r) r).deriv]
    exact (((hI₀_der t).add ((hasDerivAt_id' t).fun_mul hI₁_der)).congr_deriv (by ring)).deriv
  have h2c : Continuous (fun _ : ℝ ↦ (2 : ℝ)) := continuous_const
  have hi1 : IntervalIntegrable (fun s ↦ (2 : ℝ) * (Real.sin s ^ 2 * M₁ (t * Real.sin s)))
      volume 0 (Real.pi / 2) :=
    (h2c.mul ((Real.continuous_sin.pow 2).mul
      (hM1_cd.continuous.comp (Real.continuous_sin.const_mul t)))).intervalIntegrable
      0 (Real.pi / 2)
  have hi2 : IntervalIntegrable (fun s ↦ t * (Real.sin s ^ 3 * M₂ (t * Real.sin s)))
      volume 0 (Real.pi / 2) :=
    (continuous_const.mul ((Real.continuous_sin.pow 3).mul
      (hM2_cont.comp (Real.continuous_sin.const_mul t)))).intervalIntegrable 0 (Real.pi / 2)
  have hi3 : IntervalIntegrable (fun s ↦
      t * Real.sin s * M₂ (t * Real.sin s) + M₁ (t * Real.sin s)) volume 0 (Real.pi / 2) :=
    (((Real.continuous_sin.const_mul t).mul (hM2_cont.comp
      (Real.continuous_sin.const_mul t))).add (hM1_cd.continuous.comp
      (Real.continuous_sin.const_mul t))).intervalIntegrable 0 (Real.pi / 2)
  have hid : IntervalIntegrable (fun s ↦
      (2 * Real.sin s ^ 2 - 1) * M₁ (t * Real.sin s) +
        (t * Real.sin s ^ 3 - t * Real.sin s) * M₂ (t * Real.sin s))
      volume 0 (Real.pi / 2) :=
    ((((h2c.mul (Real.continuous_sin.pow 2)).sub continuous_const).mul
      (hM1_cd.continuous.comp (Real.continuous_sin.const_mul t))).add
      (((continuous_const.mul (Real.continuous_sin.pow 3)).sub
        (Real.continuous_sin.const_mul t)).mul (hM2_cont.comp
          (Real.continuous_sin.const_mul t)))).intervalIntegrable 0 (Real.pi / 2)
  rw [hutt, scalarLaplacian2D_poissonWave2D hg t x]; simp_rw [← darboux_sphereMean2D hg x]
  dsimp only [I₁, I₂]
  rw [← intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := Real.pi / 2) (2 : ℝ) _,
    ← intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := Real.pi / 2) t _,
    ← intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_congr (μ := volume) (a := 0) (b := Real.pi / 2) (fun s _ ↦
      (by ring : 2 * (Real.sin s ^ 2 * M₁ (t * Real.sin s)) +
          t * (Real.sin s ^ 3 * M₂ (t * Real.sin s)) =
        (t * Real.sin s * M₂ (t * Real.sin s) + M₁ (t * Real.sin s)) +
          ((2 * Real.sin s ^ 2 - 1) * M₁ (t * Real.sin s) +
            (t * Real.sin s ^ 3 - t * Real.sin s) * M₂ (t * Real.sin s)))),
    intervalIntegral.integral_add hi3 hid,
    integral_sin_darboux_zero t hM1_cd hM1_at hM2_cont, add_zero]

/-- Finite speed of propagation for `poissonWave2D`: if `g` vanishes outside `ball x₀ r`, then
`poissonWave2D g t` vanishes outside `ball x₀ (r + |t|)`. -/
theorem poissonWave2D_support {g : Euc2 → ℝ} {x₀ : Euc2} {r : ℝ}
    (hg : ∀ y, r ≤ ‖y - x₀‖ → g y = 0) {t : ℝ} {x : Euc2} (hx : r + |t| ≤ ‖x - x₀‖) :
    poissonWave2D g t x = 0 := by
  rw [poissonWave2D_def]
  suffices h : ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sin s * sphereMean2D g x (t * Real.sin s) = 0 by
    simp [h]
  refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le (by positivity)] at hs
  have hsin_nn : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_mem_Icc ⟨hs.1, hs.2.trans (by linarith [Real.pi_pos])⟩
  have hθ : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (x + (t * Real.sin s) • eVec θ) = 0 := by
    refine (intervalIntegral.integral_congr fun θ _ ↦ hg _ ?_).trans intervalIntegral.integral_zero
    have htri := norm_sub_norm_le (x - x₀) (-((t * Real.sin s) • eVec θ))
    rw [show (x - x₀) - -((t * Real.sin s) • eVec θ) = x + (t * Real.sin s) • eVec θ - x₀ by abel,
      norm_neg, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hsin_nn] at htri
    nlinarith [abs_nonneg t, Real.sin_le_one s]
  rw [sphereMean2D_def,
    show (∫ θ in (0 : ℝ)..(2 * Real.pi), g (x + (t * Real.sin s) • !₂[Real.cos θ, Real.sin θ])) =
      0 from hθ, mul_zero, mul_zero]

end PoissonWave2D

/-! ### 4. Divergence-Free 2D Maxwell Wave Packets -/

section MaxwellWavePacket2D

private lemma curl2Perp_eq_smul (φ : Euc2 → ℝ) (x : Euc2) :
    curl2Perp φ x = partialDeriv2D 1 φ x • e0 + (-partialDeriv2D 0 φ x) • e1 := by
  ext i; fin_cases i <;> simp [curl2Perp_apply_zero, curl2Perp_apply_one, e0, e1]

/-- Divergence-free 2D Maxwell wave packet `E(t, x) = ∇^⊥ (poissonWave2D χ t)(x)`. -/
noncomputable def maxwellWavePacket2D (χ : Euc2 → ℝ) (t : ℝ) (x : Euc2) : Euc2 :=
  curl2Perp (poissonWave2D χ t) x

theorem maxwellWavePacket2D_def (χ : Euc2 → ℝ) (t : ℝ) (x : Euc2) :
    maxwellWavePacket2D χ t x = curl2Perp (poissonWave2D χ t) x := by rfl

/-- Joint smoothness of `maxwellWavePacket2D χ` whenever `χ` is `C^(n+1)`. -/
theorem contDiff_maxwellWavePacket2D {n : ℕ∞} {χ : Euc2 → ℝ} (hχ : ContDiff ℝ (n + 1) χ) :
    ContDiff ℝ n (uncurry (maxwellWavePacket2D χ)) := by
  have hu : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (uncurry (poissonWave2D χ)) := by
    exact_mod_cast contDiff_poissonWave2D hχ
  have hpart (j : Fin 2) := contDiff_partialDeriv2D_uncurry (n : WithTop ℕ∞) le_rfl hu j
  rw [show uncurry (maxwellWavePacket2D χ) = fun p : ℝ × Euc2 ↦
      partialDeriv2D 1 (poissonWave2D χ p.1) p.2 • e0 +
        (-partialDeriv2D 0 (poissonWave2D χ p.1) p.2) • e1 from
      funext fun p ↦ curl2Perp_eq_smul (poissonWave2D χ p.1) p.2]
  exact ((hpart 1).smul contDiff_const).add ((hpart 0).neg.smul contDiff_const)

@[simp] theorem maxwellWavePacket2D_zero (χ : Euc2 → ℝ) (x : Euc2) :
    maxwellWavePacket2D χ 0 x = 0 := by
  rw [maxwellWavePacket2D_def, show poissonWave2D χ 0 = 0 from funext (poissonWave2D_zero χ)]
  ext i; fin_cases i <;> simp [curl2Perp_apply_zero, curl2Perp_apply_one]

private lemma hasDerivAt_curl2Perp_slice {φ : ℝ → Euc2 → ℝ}
    (hφ : ContDiff ℝ 2 (uncurry φ)) (t : ℝ) (x : Euc2) :
    HasDerivAt (fun s ↦ curl2Perp (φ s) x)
      (curl2Perp (fun y ↦ deriv (fun r ↦ φ r y) t) x) t := by
  have hpd (j : Fin 2) : HasDerivAt (fun s ↦ partialDeriv2D j (φ s) x)
      (partialDeriv2D j (fun y ↦ deriv (fun r ↦ φ r y) t) x) t := by
    have hvel : ∀ᶠ z in 𝓝 x, HasDerivAt (fun u ↦ φ u z) (deriv (fun r ↦ φ r z) t) t :=
      .of_forall fun z ↦ (TauCeti.hasDerivAt_parameterCurve_uncurry
        (hφ.differentiable two_ne_zero (t, z))).congr_deriv
        (TauCeti.hasDerivAt_parameterCurve_uncurry
          (hφ.differentiable two_ne_zero (t, z))).deriv.symm
    have hder := ((by simpa using hφ.contDiffAt (x := (t, x)) : ContDiffAt ℝ (minSmoothness ℝ 2)
      (uncurry φ) (t, x)).hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hvel).clm_apply
      (hasDerivAt_const t (EuclideanSpace.single j (1 : ℝ)))
    refine (hder.congr_of_eventuallyEq (.of_forall fun s ↦ by simp)).congr_deriv ?_; simp
  simp_rw [curl2Perp_eq_smul]
  exact ((hpd 1).smul_const e0).add ((hpd 0).neg.smul_const e1)

/-- Initial velocity `∂_t E(0, x) = curl2Perp χ x` for `maxwellWavePacket2D`. -/
theorem deriv_maxwellWavePacket2D_zero {χ : Euc2 → ℝ} (hχ : ContDiff ℝ 1 χ) (x : Euc2) :
    deriv (fun t ↦ maxwellWavePacket2D χ t x) 0 = curl2Perp χ x := by
  have hpd (j : Fin 2) : HasDerivAt (fun t ↦ partialDeriv2D j (poissonWave2D χ t) x)
      (partialDeriv2D j χ x) 0 := by
    have h0 := hasDerivAt_poissonWave2D_zero (contDiff_partialDeriv2D 0 le_rfl hχ j).continuous x
    rwa [show (fun t ↦ poissonWave2D (partialDeriv2D j χ) t x) =
        fun t ↦ partialDeriv2D j (poissonWave2D χ t) x from
      funext fun t ↦ (partialDeriv2D_poissonWave2D hχ j t x).symm] at h0
  simp_rw [maxwellWavePacket2D_def, curl2Perp_eq_smul]
  exact (((hpd 1).smul_const e0).add ((hpd 0).neg.smul_const e1)).deriv

/-- Pointwise divergence-free property `∇ · E(t) = 0` for `maxwellWavePacket2D`. -/
theorem vecDiv_maxwellWavePacket2D {χ : Euc2 → ℝ} (hχ : ContDiff ℝ 2 χ) (t : ℝ) (x : Euc2) :
    ∑ j : Fin 2, partialDeriv2D j (fun y ↦ (maxwellWavePacket2D χ t y).ofLp j) x = 0 := by
  have hu : ContDiff ℝ 2 (poissonWave2D χ t) :=
    (contDiff_poissonWave2D hχ).comp (contDiff_const.prodMk contDiff_id)
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, maxwellWavePacket2D_def, curl2Perp_apply_zero, curl2Perp_apply_one,
    partialDeriv2D_neg]
  rw [partialDeriv2D_comm 0 1 hu.contDiffAt, add_neg_cancel]

/-- `maxwellWavePacket2D χ` solves the homogeneous 2D Maxwell PDE `∂_{tt} E + ∇ × (∇ × E) = 0`
identically on `ℝ × ℝ²` whenever `χ ∈ C^3`. -/
theorem maxwellWavePacket2D_pde {χ : Euc2 → ℝ} (hχ : ContDiff ℝ 3 χ) (t : ℝ) (x : Euc2) :
    deriv (fun s ↦ deriv (fun r ↦ maxwellWavePacket2D χ r x) s) t +
        curlCurl2 (maxwellWavePacket2D χ t) x = 0 := by
  have hu3 := contDiff_poissonWave2D hχ
  let ut : ℝ → Euc2 → ℝ := fun s y ↦ deriv (fun r ↦ poissonWave2D χ r y) s
  have hut_cd : ContDiff ℝ 2 (uncurry ut) := contDiffOn_univ.mp
    (((hu3.fderiv_right (by norm_num)).clm_apply contDiff_const).contDiffOn.congr fun p _ ↦
      (TauCeti.hasDerivAt_parameterCurve_uncurry (hu3.differentiable (by simp) p)).deriv)
  have hdt2 : deriv (fun s ↦ deriv (fun r ↦ maxwellWavePacket2D χ r x) s) t =
      curl2Perp (fun y ↦ deriv (fun s ↦ ut s y) t) x :=
    (show (fun s ↦ deriv (fun r ↦ maxwellWavePacket2D χ r x) s) =
      fun s ↦ curl2Perp (ut s) x from
      funext fun s ↦ (hasDerivAt_curl2Perp_slice (hu3.of_le (by norm_num)) s x).deriv) ▸
    (hasDerivAt_curl2Perp_slice hut_cd t x).deriv
  have hcs : curl2Scalar (maxwellWavePacket2D χ t) =
      fun y ↦ -scalarLaplacian2D (poissonWave2D χ t) y := by
    ext y; simp only [curl2Scalar_apply, maxwellWavePacket2D_def, curl2Perp_apply_zero,
      curl2Perp_apply_one, scalarLaplacian2D_apply, Fin.sum_univ_two, Fin.isValue,
      partialDeriv2D_neg]; ring
  rw [hdt2, show (fun y ↦ deriv (fun s ↦ ut s y) t) = fun y ↦ scalarLaplacian2D
    (poissonWave2D χ t) y from funext fun y ↦ poissonWave2D_wave_eq (hχ.of_le (by norm_num)) t y,
    curlCurl2_apply, hcs]
  ext i; fin_cases i
  · simp only [Fin.mk_zero, PiLp.add_apply, PiLp.zero_apply, curl2Perp_apply_zero]
    rw [partialDeriv2D_neg, add_neg_cancel]
  · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.zero_apply, curl2Perp_apply_one]
    rw [partialDeriv2D_neg, neg_neg, neg_add_cancel]

/-- Finite speed of propagation for `maxwellWavePacket2D`: if `χ` vanishes outside `ball x₀ r`,
then `maxwellWavePacket2D χ t` vanishes outside `ball x₀ (r + |t|)`. -/
theorem maxwellWavePacket2D_support {χ : Euc2 → ℝ} (hχ : ContDiff ℝ 1 χ) {x₀ : Euc2} {r : ℝ}
    (hsupp : ∀ y, r ≤ ‖y - x₀‖ → χ y = 0) {t : ℝ} {x : Euc2} (hx : r + |t| ≤ ‖x - x₀‖) :
    maxwellWavePacket2D χ t x = 0 := by
  have hu : ContDiff ℝ 1 (poissonWave2D χ t) := by
    simpa [Function.comp_def] using
      (contDiff_poissonWave2D hχ).comp (contDiff_const.prodMk contDiff_id)
  have hfd := fderiv_eq_zero_of_le_norm_sub hu (fun y hy ↦ poissonWave2D_support hsupp hy) hx
  ext i; fin_cases i <;> simp [maxwellWavePacket2D_def, partialDeriv2D_apply, hfd]

end MaxwellWavePacket2D

end HyperbolicTrace
