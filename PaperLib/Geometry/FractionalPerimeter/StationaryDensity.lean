module

public import PaperLib.Geometry.FractionalPerimeter.Stationary
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Geometry.FractionalPerimeter.ExtensionMonotonicity
import PaperLib.Geometry.FractionalPerimeter.ExtensionTrace
import PaperLib.Geometry.FractionalPerimeter.RestrictedInterpolation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Half-Space Caffarelli--Silvestre Extension Energy and Stationary Surface Density

This module evaluates in closed form the Caffarelli--Silvestre half-ball extension energy of a
half-space and deduces the lower classical perimeter density estimate on balls centered at reduced
boundary points where the extension energy is monotone, in any finite-dimensional real inner
product space `E` (`1 ≤ Module.finrank ℝ E`), under standard Lean axioms:

1. **Closed-form half-space extension energy
   (`PaperLib.Geometry.FractionalPerimeter.halfSpaceCsPhiVal`,
   `PaperLib.Geometry.FractionalPerimeter.csPhi_halfSpace_zero_one`, and
   `PaperLib.Geometry.FractionalPerimeter.csPhi_halfSpace_ge_div_one_sub`)**:
   for every `0 < s < 1` and unit vector `ν ∈ E` (`‖ν‖ = 1`),
   `Φ_{{y | 0 < ⟪y, ν⟫}, 0}(1) = 2 π^{n/2 - 1} Γ((s + 1)/2) Γ((1 - s)/2) /`
   `(Γ(s/2) Γ((n - s)/2 + 1))`, bounded below by `c_n * s / (1 - s)` (`c_n > 0`).
2. **Lower surface density estimate
   (`PaperLib.Geometry.FractionalPerimeter.perimeter_ball_ge_of_monotoneOn_csPhi`)**:
   combining monotonicity of `Φ`, the blow-up limit, the Caffarelli--Roquejoffre--Savin
   extension--trace estimate, and restricted perimeter interpolation yields
   `perimeter volume ⟨ball x R, isOpen_ball⟩ E₀ ≥ c(n, s) R^{n - 1}` for all `x ∈ ∂*E₀` and
   `R > 0`, with `c(n, s) > 0` uniformly bounded away from `0` and bounded above on `[s₀, 1)`
   as `s → 1⁻`.

## Main declarations

* `PaperLib.Geometry.FractionalPerimeter.halfSpaceCsPhiVal`,
  `PaperLib.Geometry.FractionalPerimeter.halfSpaceCsPhiVal_def`,
  `PaperLib.Geometry.FractionalPerimeter.halfSpaceCsPhiVal_pos`
* `PaperLib.Geometry.FractionalPerimeter.csPhi_halfSpace_zero_one`,
  `PaperLib.Geometry.FractionalPerimeter.csPhi_halfSpace_ge_div_one_sub`
* `PaperLib.Geometry.FractionalPerimeter.perimeter_ball_ge_of_monotoneOn_csPhi`

## References

* L. Caffarelli, J.-M. Roquejoffre, and O. Savin, *Nonlocal minimal surfaces*, Comm. Pure Appl.
  Math. 63 (2010), no. 9, 1111--1144, `doi:10.1002/cpa.20331`.
* L. Caffarelli and L. Silvestre, *An extension problem related to the fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), no. 7--9, 1245--1260,
  `doi:10.1080/03605300600987306`.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, `doi:10.1017/cbo9781139108133`.
-/

noncomputable section

open Filter _root_.MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.Geometry.FractionalPerimeter

/-! ### 1. Closed-form half-space Caffarelli--Silvestre extension energy -/

section HalfSpaceExtensionEnergy

/-- Exact closed-form value
`2 * π^(n / 2 - 1) * Γ((s + 1) / 2) * Γ((1 - s) / 2) / (Γ(s / 2) * Γ((n - s) / 2 + 1))`
of the Caffarelli--Silvestre half-ball extension energy `Φ_{ℝ^n_+, 0}(1)`. -/
public def halfSpaceCsPhiVal (n : ℕ) (s : ℝ) : ℝ :=
  2 * Real.pi ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((s + 1) / 2) * Real.Gamma ((1 - s) / 2) /
    (Real.Gamma (s / 2) * Real.Gamma (((n : ℝ) - s) / 2 + 1))

/-- Unfolding definition of `PaperLib.Geometry.FractionalPerimeter.halfSpaceCsPhiVal`. -/
public theorem halfSpaceCsPhiVal_def (n : ℕ) (s : ℝ) :
    halfSpaceCsPhiVal n s =
      2 * Real.pi ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((s + 1) / 2) * Real.Gamma ((1 - s) / 2) /
        (Real.Gamma (s / 2) * Real.Gamma (((n : ℝ) - s) / 2 + 1)) := by
  rw [halfSpaceCsPhiVal]

/-- Strict positivity of `halfSpaceCsPhiVal n s` for `0 < s < 1`. -/
public theorem halfSpaceCsPhiVal_pos (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < halfSpaceCsPhiVal n s := by
  rw [halfSpaceCsPhiVal_def]
  have hpi := Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2 - 1)
  have hg1 := Real.Gamma_pos_of_pos (show 0 < (s + 1) / 2 by linarith)
  have hg2 := Real.Gamma_pos_of_pos (show 0 < (1 - s) / 2 by linarith)
  have hg3 := Real.Gamma_pos_of_pos (half_pos hs0)
  have hg4 := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) - s) / 2 + 1 by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  positivity

private def splitProdLIE (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp (WithLp.ofLp p).2))
  map_add' p q := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  invFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun j : Fin m ↦ x j.succ))
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext : 1
    · simp
    · ext j; simp
  right_inv x := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    simp

private lemma csPoissonExtension_prod_halfSpace (m : ℕ) {s : ℝ} (hs0 : 0 < s)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) {t : ℝ} (ht : 0 < t) :
    TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
        (signedIndicator {q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) | 0 < (WithLp.ofLp q).1})
        p t =
      TauCeti.RealFracSobolev.csPoissonExtension (E := ℝ) (s / 2)
        (signedIndicator (Ioi (0 : ℝ))) (WithLp.ofLp p).1 t := by
  let Em := EuclideanSpace ℝ (Fin m)
  let F := WithLp 2 (ℝ × Em)
  have hdimF : Module.finrank ℝ F = m + 1 := by
    rw [(splitProdLIE m).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hdimEm : Module.finrank ℝ Em = m := finrank_euclideanSpace_fin
  have hmp : MeasurePreserving (@WithLp.toLp 2 (ℝ × Em)) (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact WithLp.volume_preserving_toLp ℝ Em
  have hemb : MeasurableEmbedding (@WithLp.toLp 2 (ℝ × Em)) :=
    (MeasurableEquiv.toLp 2 (ℝ × Em)).measurableEmbedding
  let π₁ : F →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ Em).comp (WithLp.linearEquiv 2 ℝ (ℝ × Em)).toContinuousLinearMap
  have hg_ls : TauCeti.RealFracSobolev.MemWeightedLs (s / 2)
      (signedIndicator {q : F | 0 < (WithLp.ofLp q).1}) :=
    memWeightedLs_signedIndicator hs0
      ((isOpen_lt continuous_const π₁.continuous).measurableSet.nullMeasurableSet)
  have hint_F := TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul (half_pos hs0) ht hg_ls p
  have hint_prod : Integrable
      (fun z : ℝ × Em ↦ TauCeti.RealFracSobolev.fracPoissonKernel (E := F) (s / 2) t
        (p - WithLp.toLp 2 z) * signedIndicator (Ioi (0 : ℝ)) z.1) (volume.prod volume) := by
    have hcomp : Integrable
        ((fun q : F ↦ TauCeti.RealFracSobolev.fracPoissonKernel (E := F) (s / 2) t (p - q) *
          signedIndicator {q : F | 0 < (WithLp.ofLp q).1} q) ∘ WithLp.toLp 2)
        (volume.prod volume) :=
      (hmp.integrable_comp_emb hemb).mpr hint_F
    exact hcomp.congr (Eventually.of_forall fun _ ↦ rfl)
  rw [TauCeti.RealFracSobolev.csPoissonExtension_def,
    ← hmp.integral_comp hemb,
    show (∫ x : ℝ × Em,
        TauCeti.RealFracSobolev.fracPoissonKernel (E := F) (s / 2) t (p - WithLp.toLp 2 x) *
          signedIndicator {q : F | 0 < (WithLp.ofLp q).1} (WithLp.toLp 2 x)
          ∂(volume.prod volume)) =
      ∫ x : ℝ × Em,
        TauCeti.RealFracSobolev.fracPoissonKernel (E := F) (s / 2) t (p - WithLp.toLp 2 x) *
          signedIndicator (Ioi (0 : ℝ)) x.1 ∂(volume.prod volume) from rfl,
    integral_prod _ hint_prod,
    TauCeti.RealFracSobolev.csPoissonExtension_def]
  refine integral_congr_ae (Eventually.of_forall fun z₀ ↦ ?_)
  dsimp only
  rw [integral_mul_const]
  congr 1
  set x₀ : ℝ := (WithLp.ofLp p).1
  set x' : Em := (WithLp.ofLp p).2
  set A : ℝ := Real.sqrt ((x₀ - z₀) ^ 2 + t ^ 2)
  have hA_sq_pos : 0 < (x₀ - z₀) ^ 2 + t ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hA_sq_pos
  have hA_sq : A ^ 2 = (x₀ - z₀) ^ 2 + t ^ 2 := Real.sq_sqrt hA_sq_pos.le
  have hσ_pos : 0 < (s + 1) / 2 := by linarith
  have hc_Em_pos : 0 < TauCeti.RealFracSobolev.fracPoissonConst m ((s + 1) / 2) :=
    TauCeti.RealFracSobolev.fracPoissonConst_pos m hσ_pos
  have hratio :
      ∀ w' : Em,
        TauCeti.RealFracSobolev.fracPoissonKernel (E := F) (s / 2) t
            (WithLp.toLp 2 (x₀ - z₀, w')) =
          TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t (x₀ - z₀) *
            TauCeti.RealFracSobolev.fracPoissonKernel (E := Em) ((s + 1) / 2) A w' := by
    intro w'
    rw [TauCeti.RealFracSobolev.fracPoissonKernel_def,
      TauCeti.RealFracSobolev.fracPoissonKernel_def,
      TauCeti.RealFracSobolev.fracPoissonKernel_def, hdimF, hdimEm, Module.finrank_self]
    have hnorm : ‖WithLp.toLp 2 (x₀ - z₀, w')‖ ^ 2 + t ^ 2 = ‖w'‖ ^ 2 + A ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, hA_sq]; simp; ring
    rw [hnorm, Real.norm_eq_abs, sq_abs, ← hA_sq,
      show 2 * (s / 2) = s by ring, show 2 * ((s + 1) / 2) = s + 1 by ring,
      show ((1 : ℕ) + s) / 2 = (s + 1) / 2 by push_cast; ring,
      show ((m + 1 : ℕ) + s) / 2 = ((m : ℝ) + (s + 1)) / 2 by push_cast; ring,
      ← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le,
      show (2 : ℕ) * ((s + 1) / 2) = s + 1 by push_cast; ring]
    rw [TauCeti.RealFracSobolev.fracPoissonConst_def,
      TauCeti.RealFracSobolev.fracPoissonConst_def,
      TauCeti.RealFracSobolev.fracPoissonConst_def]
    have h1 : (m + 1 : ℕ) / (2 : ℝ) + s / 2 = (m : ℝ) / 2 + (s + 1) / 2 := by push_cast; ring
    have h2 : (1 : ℕ) / (2 : ℝ) + s / 2 = (s + 1) / 2 := by push_cast; ring
    rw [h1, h2]
    have hg1 := (Real.Gamma_pos_of_pos (show 0 < (m : ℝ) / 2 + (s + 1) / 2 by positivity)).ne'
    have hg2 := (Real.Gamma_pos_of_pos hσ_pos).ne'
    have hg3 := (Real.Gamma_pos_of_pos (half_pos hs0)).ne'
    have hpi1 := (Real.rpow_pos_of_pos Real.pi_pos ((m + 1 : ℕ) / (2 : ℝ))).ne'
    have hpi2 := (Real.rpow_pos_of_pos Real.pi_pos ((1 : ℕ) / (2 : ℝ))).ne'
    have hpi3 := (Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)).ne'
    have hAp := (Real.rpow_pos_of_pos hA_pos (s + 1)).ne'
    have hden := (Real.rpow_pos_of_pos
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖w'‖) (by positivity))
      (((m : ℝ) + (s + 1)) / 2)).ne'
    have hpi_mul : Real.pi ^ ((1 : ℕ) / (2 : ℝ)) * Real.pi ^ ((m : ℝ) / 2) =
        Real.pi ^ ((m + 1 : ℕ) / (2 : ℝ)) := by
      rw [← Real.rpow_add Real.pi_pos]; congr 1; push_cast; ring
    field_simp [hg1, hg2, hg3, hpi1, hpi2, hpi3, hAp, hden]
    rw [hpi_mul]
  have hsub_eq (z' : Em) : p - WithLp.toLp 2 (z₀, z') = WithLp.toLp 2 (x₀ - z₀, x' - z') := by
    apply WithLp.ofLp_injective 2
    ext : 1 <;> simp [x₀, x']
  simp_rw [hsub_eq, hratio]
  rw [integral_const_mul,
    integral_sub_left_eq_self
      (TauCeti.RealFracSobolev.fracPoissonKernel (E := Em) ((s + 1) / 2) A) volume x',
    TauCeti.RealFracSobolev.integral_fracPoissonKernel hσ_pos hA_pos, mul_one]

private lemma csPoissonExtension_real_halfSpace {s : ℝ} (hs0 : 0 < s) (x₀ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    TauCeti.RealFracSobolev.csPoissonExtension (E := ℝ) (s / 2)
        (signedIndicator (Ioi (0 : ℝ))) x₀ t =
      -(2 * TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2)) *
        ∫ u in (0 : ℝ)..(x₀ / t), (u ^ 2 + 1) ^ (-((1 + s) / 2)) := by
  let k : ℝ → ℝ := fun u ↦ (u ^ 2 + 1) ^ (-((1 + s) / 2))
  have hk_cont : Continuous k :=
    ((continuous_pow 2).add continuous_const).rpow_const fun u ↦
      Or.inl (by positivity : (0 : ℝ) < u ^ 2 + 1).ne'
  have hk_even : ∀ u, k (-u) = k u := fun u ↦ by simp [k]
  set c₁ : ℝ := TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2)
  have hc₁_pos : 0 < c₁ := TauCeti.RealFracSobolev.fracPoissonConst_pos 1 (half_pos hs0)
  have hk_int : Integrable k volume := by
    have hp := TauCeti.RealFracSobolev.integrable_fracPoissonKernel (E := ℝ) (y := 1) (half_pos hs0)
      zero_lt_one
    refine (hp.const_mul c₁⁻¹).congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [TauCeti.RealFracSobolev.fracPoissonKernel_def, Module.finrank_self,
      Real.norm_eq_abs, sq_abs, one_pow, Real.one_rpow, mul_one,
      show ((1 : ℕ) + 2 * (s / 2)) / 2 = (1 + s) / 2 by push_cast; ring]
    dsimp only [c₁, k]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ u ^ 2 + 1)]
    have hc₁_ne : TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2) ≠ 0 :=
      (TauCeti.RealFracSobolev.fracPoissonConst_pos 1 (half_pos hs0)).ne'
    field_simp [hc₁_ne]
  rw [TauCeti.RealFracSobolev.csPoissonExtension_def]
  have hsubst :
      (∫ z : ℝ, TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t (x₀ - z) *
          signedIndicator (Ioi (0 : ℝ)) z) =
        ∫ w : ℝ, TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t (-w) *
          signedIndicator (Ioi (0 : ℝ)) (x₀ - -w) := by
    calc (∫ z : ℝ, TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t (x₀ - z) *
            signedIndicator (Ioi (0 : ℝ)) z)
        = ∫ z : ℝ, TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t (x₀ - z) *
            signedIndicator (Ioi (0 : ℝ)) (x₀ - (x₀ - z)) := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [sub_sub_cancel]
      _ = ∫ w : ℝ, TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t w *
            signedIndicator (Ioi (0 : ℝ)) (x₀ - w) :=
          integral_sub_left_eq_self
            (fun w : ℝ ↦ TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t w *
              signedIndicator (Ioi (0 : ℝ)) (x₀ - w)) volume x₀
      _ = ∫ w : ℝ, TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t (-w) *
            signedIndicator (Ioi (0 : ℝ)) (x₀ - -w) := by
          rw [← integral_neg_eq_self]
  rw [hsubst]
  have hchg := Measure.integral_comp_smul (μ := (volume : Measure ℝ))
    (fun w : ℝ ↦ TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t (-w) *
      signedIndicator (Ioi (0 : ℝ)) (x₀ - -w)) t
  rw [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr ht), smul_eq_mul] at hchg
  have hscale :
      (∫ w : ℝ, TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t (-w) *
          signedIndicator (Ioi (0 : ℝ)) (x₀ - -w)) =
        c₁ * ∫ u : ℝ, k u * signedIndicator (Ioi (0 : ℝ)) (x₀ + t * u) := by
    rw [show (∫ w : ℝ, TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t (-w) *
          signedIndicator (Ioi (0 : ℝ)) (x₀ - -w)) =
        t * ∫ u : ℝ, TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (s / 2) t (-(t • u)) *
          signedIndicator (Ioi (0 : ℝ)) (x₀ - -(t • u)) from by
        rw [hchg, mul_inv_cancel_left₀ ht.ne'],
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [TauCeti.RealFracSobolev.fracPoissonKernel_neg,
      TauCeti.RealFracSobolev.fracPoissonKernel_scaling ht (t * u),
      Module.finrank_self, Nat.cast_one, Real.rpow_neg_one,
      show t⁻¹ • (t * u) = u from inv_mul_cancel_left₀ ht.ne' u,
      TauCeti.RealFracSobolev.fracPoissonKernel_def, Module.finrank_self,
      Real.norm_eq_abs, sq_abs, one_pow, Real.one_rpow, mul_one,
      show ((1 : ℕ) + 2 * (s / 2)) / 2 = (1 + s) / 2 by push_cast; ring, sub_neg_eq_add]
    dsimp only [c₁, k]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ u ^ 2 + 1)]
    field_simp [ht.ne']
  rw [hscale]
  set τ : ℝ := x₀ / t
  have hzero : ∫ u : ℝ, k u * signedIndicator (Ioi (0 : ℝ)) (t * u) = 0 := by
    let g0 : ℝ → ℝ := fun u ↦ k u * signedIndicator (Ioi (0 : ℝ)) (t * u)
    have hneg_ae : (fun u ↦ g0 (-u)) =ᵐ[volume] fun u ↦ -g0 u := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u (hu : u ≠ 0)
      dsimp only [g0]
      rw [hk_even, mul_neg]
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · have hpos : 0 < -(t * u) := neg_pos.mpr (mul_neg_of_pos_of_neg ht hlt)
        have hnot : ¬ (0 < t * u) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le hlt.le)
        rw [signedIndicator_apply_of_mem hpos, signedIndicator_apply_of_notMem hnot]; ring
      · have hpos : 0 < t * u := mul_pos ht hgt
        have hnot : ¬ (0 < -(t * u)) := not_lt.mpr (neg_nonpos.mpr hpos.le)
        rw [signedIndicator_apply_of_notMem hnot, signedIndicator_apply_of_mem hpos]; ring
    have h1 : ∫ u : ℝ, g0 u = ∫ u : ℝ, -g0 u := by
      rw [← integral_neg_eq_self g0 volume]; exact integral_congr_ae hneg_ae
    rw [integral_neg] at h1
    linarith
  have hint1 :
      Integrable (fun u : ℝ ↦ k u * signedIndicator (Ioi (0 : ℝ)) (x₀ + t * u)) volume := by
    refine hk_int.norm.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
    · exact hk_cont.aestronglyMeasurable.mul
        ((aestronglyMeasurable_signedIndicator measurableSet_Ioi.nullMeasurableSet).comp_measurable
          (measurable_const.add (measurable_const.mul measurable_id)))
    · simp
  have hint0 : Integrable (fun u : ℝ ↦ k u * signedIndicator (Ioi (0 : ℝ)) (t * u)) volume := by
    refine hk_int.norm.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
    · exact hk_cont.aestronglyMeasurable.mul
        ((aestronglyMeasurable_signedIndicator measurableSet_Ioi.nullMeasurableSet).comp_measurable
          (measurable_const.mul measurable_id))
    · simp
  have hdiff_eval :
      (∫ u : ℝ, k u * signedIndicator (Ioi (0 : ℝ)) (x₀ + t * u)) =
        -2 * ∫ u in (0 : ℝ)..τ, k u := by
    have hsub_eq :
        (∫ u : ℝ, k u * signedIndicator (Ioi (0 : ℝ)) (x₀ + t * u)) =
          ∫ u : ℝ, (k u * signedIndicator (Ioi (0 : ℝ)) (x₀ + t * u) -
            k u * signedIndicator (Ioi (0 : ℝ)) (t * u)) := by
      rw [integral_sub hint1 hint0, hzero, sub_zero]
    rw [hsub_eq]
    have hsign_iff (u : ℝ) : 0 < x₀ + t * u ↔ -τ < u := by
      dsimp only [τ]
      rw [show -(x₀ / t) = -x₀ / t by ring, div_lt_iff₀ ht]
      constructor <;> intro h <;> linarith
    rcases le_or_gt 0 τ with hτ0 | hτ0
    · have hae :
          (fun u : ℝ ↦ k u * signedIndicator (Ioi (0 : ℝ)) (x₀ + t * u) -
              k u * signedIndicator (Ioi (0 : ℝ)) (t * u)) =ᵐ[volume]
            (Ioc (-τ) 0).indicator (fun u ↦ -2 * k u) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-τ)),
          compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u huτ hu0
        have htu0 : 0 < t * u ↔ 0 < u := mul_pos_iff_of_pos_left ht
        by_cases h1 : -τ < u
        · by_cases h2 : u ≤ 0
          · have hlt0 : ¬ (0 < u) := not_lt.mpr h2
            rw [indicator_of_mem (mem_Ioc.mpr ⟨h1, h2⟩),
              signedIndicator_apply_of_mem ((hsign_iff u).mpr h1),
              signedIndicator_apply_of_notMem (mt htu0.mp hlt0)]; ring
          · push Not at h2
            rw [indicator_of_notMem (fun h ↦ not_lt_of_ge (mem_Ioc.mp h).2 h2),
              signedIndicator_apply_of_mem ((hsign_iff u).mpr h1),
              signedIndicator_apply_of_mem (htu0.mpr h2)]; ring
        · have hle : u ≤ -τ := not_lt.mp h1
          have hlt0 : ¬ (0 < u) := not_lt.mpr (hle.trans (neg_nonpos.mpr hτ0))
          rw [indicator_of_notMem (fun h ↦ h1 (mem_Ioc.mp h).1),
            signedIndicator_apply_of_notMem (mt (hsign_iff u).mp h1),
            signedIndicator_apply_of_notMem (mt htu0.mp hlt0)]; ring
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, integral_const_mul,
        ← intervalIntegral.integral_of_le (neg_nonpos.mpr hτ0)]
      have hneg := (intervalIntegral.integral_comp_neg k (a := 0) (b := τ)).symm
      simp only [hk_even, neg_zero] at hneg
      rw [hneg]
    · have hae :
          (fun u : ℝ ↦ k u * signedIndicator (Ioi (0 : ℝ)) (x₀ + t * u) -
              k u * signedIndicator (Ioi (0 : ℝ)) (t * u)) =ᵐ[volume]
            (Ioc 0 (-τ)).indicator (fun u ↦ 2 * k u) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-τ)),
          compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u huτ hu0
        have htu0 : 0 < t * u ↔ 0 < u := mul_pos_iff_of_pos_left ht
        by_cases h1 : 0 < u
        · by_cases h2 : u ≤ -τ
          · have hn1 : ¬ (-τ < u) := not_lt.mpr h2
            rw [indicator_of_mem (mem_Ioc.mpr ⟨h1, h2⟩),
              signedIndicator_apply_of_notMem (mt (hsign_iff u).mp hn1),
              signedIndicator_apply_of_mem (htu0.mpr h1)]; ring
          · push Not at h2
            rw [indicator_of_notMem (fun h ↦ not_lt_of_ge (mem_Ioc.mp h).2 h2),
              signedIndicator_apply_of_mem ((hsign_iff u).mpr h2),
              signedIndicator_apply_of_mem (htu0.mpr h1)]; ring
        · have hle0 : u ≤ 0 := not_lt.mp h1
          have hn1 : ¬ (-τ < u) := not_lt.mpr (hle0.trans (neg_pos.mpr hτ0).le)
          rw [indicator_of_notMem (fun h ↦ h1 (mem_Ioc.mp h).1),
            signedIndicator_apply_of_notMem (mt (hsign_iff u).mp hn1),
            signedIndicator_apply_of_notMem (mt htu0.mp h1)]; ring
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, integral_const_mul,
        ← intervalIntegral.integral_of_le (neg_pos.mpr hτ0).le]
      have hflip : ∫ u in (0 : ℝ)..(-τ), k u = -∫ u in (0 : ℝ)..τ, k u := by
        have hneg := (intervalIntegral.integral_comp_neg k (a := τ) (b := 0)).symm
        simp only [hk_even, neg_zero] at hneg
        rw [hneg, intervalIntegral.integral_symm 0 τ]
      rw [hflip]; ring
  rw [hdiff_eval]; ring

private lemma csEnergyDensity_prod_halfSpace (m : ℕ) {s : ℝ} (hs0 : 0 < s)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) {t : ℝ} (ht : 0 < t) :
    csEnergyDensity s
        (signedIndicator {q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) | 0 < (WithLp.ofLp q).1})
        p t =
      (2 * TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2)) ^ 2 *
        t ^ (s - 1) * (((WithLp.ofLp p).1) ^ 2 + t ^ 2) ^ (-s) := by
  let Em := EuclideanSpace ℝ (Fin m)
  let F := WithLp 2 (ℝ × Em)
  set x₀ : ℝ := (WithLp.ofLp p).1
  set c : ℝ := -(2 * TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2))
  let k : ℝ → ℝ := fun u ↦ (u ^ 2 + 1) ^ (-((1 + s) / 2))
  have hk_cont : Continuous k :=
    ((continuous_pow 2).add continuous_const).rpow_const fun u ↦
      Or.inl (by positivity : (0 : ℝ) < u ^ 2 + 1).ne'
  let h : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, k u
  have hh_deriv (τ : ℝ) : HasDerivAt h (k τ) τ :=
    intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 τ)
      (hk_cont.stronglyMeasurableAtFilter volume (𝓝 τ)) hk_cont.continuousAt
  let π₁ : F →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ Em).comp (WithLp.linearEquiv 2 ℝ (ℝ × Em)).toContinuousLinearMap
  have hπ₁_apply (q : F) : π₁ q = (WithLp.ofLp q).1 := rfl
  have hπ₁_norm_le : ‖π₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
    rw [one_mul, Real.norm_eq_abs, hπ₁_apply]
    have hsq : |(WithLp.ofLp q).1| ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [sq_abs, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [abs_nonneg (WithLp.ofLp q).1, norm_nonneg q]
  have hπ₁_norm : ‖π₁‖ = 1 := by
    refine le_antisymm hπ₁_norm_le ?_
    let e1 : F := WithLp.toLp 2 (1, 0)
    have he1_norm : ‖e1‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      simp [e1]
    have hval : ‖π₁ e1‖ = 1 := by simp [hπ₁_apply, e1]
    have hle := π₁.le_opNorm e1
    rwa [he1_norm, mul_one, hval] at hle
  have hfun_x :
      (fun q : F ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
        (signedIndicator {r : F | 0 < (WithLp.ofLp r).1}) q t) =
      fun q : F ↦ c * h (π₁ q / t) := by
    ext q
    rw [csPoissonExtension_prod_halfSpace m hs0 q ht,
      csPoissonExtension_real_halfSpace hs0 (WithLp.ofLp q).1 ht]
    rfl
  have hfd_x :
      fderiv ℝ (fun q : F ↦ c * h (π₁ q / t)) p =
        (c * k (x₀ / t) * t⁻¹) • π₁ := by
    have h1 : HasFDerivAt (fun q : F ↦ π₁ q / t) (t⁻¹ • π₁) p := by
      simpa [div_eq_mul_inv, mul_comm] using π₁.hasFDerivAt.mul_const t⁻¹
    have h2 : HasFDerivAt (fun q : F ↦ h (π₁ q / t)) (k (x₀ / t) • (t⁻¹ • π₁)) p := by
      have hc_at := (hh_deriv (π₁ p / t)).hasFDerivAt.comp p h1
      refine hc_at.congr_fderiv ?_
      ext v; simp [x₀, hπ₁_apply]; ring
    simpa [smul_smul, mul_assoc] using (h2.const_mul c).fderiv
  have hev_t :
      (fun τ : ℝ ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
        (signedIndicator {r : F | 0 < (WithLp.ofLp r).1}) p τ) =ᶠ[𝓝 t]
      fun τ : ℝ ↦ c * h (x₀ / τ) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    rw [csPoissonExtension_prod_halfSpace m hs0 p hτ,
      csPoissonExtension_real_halfSpace hs0 x₀ hτ]
  have hd_t : deriv (fun τ : ℝ ↦ c * h (x₀ / τ)) t = c * k (x₀ / t) * (-x₀ / t ^ 2) := by
    have hdiv : HasDerivAt (fun τ : ℝ ↦ x₀ / τ) (-x₀ / t ^ 2) t := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht.ne').const_mul x₀
    exact (((hh_deriv (x₀ / t)).comp t hdiv).const_mul c).deriv.trans (by ring)
  rw [csEnergyDensity_def, hfun_x, hfd_x, hev_t.deriv_eq, hd_t, norm_smul, hπ₁_norm, mul_one,
    Real.norm_eq_abs, sq_abs]
  have hk_sq : (k (x₀ / t)) ^ 2 = (t ^ 2) ^ (1 + s) * (x₀ ^ 2 + t ^ 2) ^ (-(1 + s)) := by
    dsimp only [k]
    have hpos1 : 0 < (x₀ / t) ^ 2 + 1 := by positivity
    have hpos2 : 0 < x₀ ^ 2 + t ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos1.le,
      show -((1 + s) / 2) * (2 : ℕ) = -(1 + s) by push_cast; ring,
      show (x₀ / t) ^ 2 + 1 = (x₀ ^ 2 + t ^ 2) / t ^ 2 by field_simp [ht.ne'],
      Real.div_rpow hpos2.le (sq_nonneg t), Real.rpow_neg (sq_nonneg t),
      div_inv_eq_mul, mul_comm]
  have hsum_sq :
      (c * k (x₀ / t) * t⁻¹) ^ 2 + (c * k (x₀ / t) * (-x₀ / t ^ 2)) ^ 2 =
        c ^ 2 * (k (x₀ / t)) ^ 2 * ((x₀ ^ 2 + t ^ 2) / t ^ 4) := by
    field_simp [ht.ne']; ring
  have hpos_xt : 0 < x₀ ^ 2 + t ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)
  rw [hsum_sq, hk_sq]
  have ht2_pow : (t ^ 2) ^ (1 + s) = t ^ (2 + 2 * s) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  have hxt_pow : (x₀ ^ 2 + t ^ 2) ^ (-(1 + s)) * (x₀ ^ 2 + t ^ 2) = (x₀ ^ 2 + t ^ 2) ^ (-s) := by
    conv_lhs => rhs; rw [← Real.rpow_one (x₀ ^ 2 + t ^ 2)]
    rw [← Real.rpow_add hpos_xt]; congr 1; ring
  have ht_comb : t ^ (1 - s) * (t ^ (2 + 2 * s) / t ^ 4) = t ^ (s - 1) := by
    rw [← Real.rpow_natCast t 4, div_eq_mul_inv, ← Real.rpow_neg ht.le,
      ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; push_cast; ring
  have hc_sq : c ^ 2 = (2 * TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2)) ^ 2 := by
    dsimp [c]; ring
  rw [ht2_pow, hc_sq]
  calc t ^ (1 - s) * ((2 * TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2)) ^ 2 *
        (t ^ (2 + 2 * s) * (x₀ ^ 2 + t ^ 2) ^ (-(1 + s))) * ((x₀ ^ 2 + t ^ 2) / t ^ 4))
      = (2 * TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2)) ^ 2 *
          (t ^ (1 - s) * (t ^ (2 + 2 * s) / t ^ 4)) *
          ((x₀ ^ 2 + t ^ 2) ^ (-(1 + s)) * (x₀ ^ 2 + t ^ 2)) := by ring
    _ = (2 * TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2)) ^ 2 *
          t ^ (s - 1) * (x₀ ^ 2 + t ^ 2) ^ (-s) := by rw [ht_comb, hxt_pow]

private lemma lintegral_Ioo_sq_comp {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ w in Ioo 0 (a ^ 2), g w =
      ∫⁻ x in Ioo 0 a, ENNReal.ofReal (2 * x) * g (x ^ 2) := by
  have himg : (fun x : ℝ ↦ x ^ 2) '' Ioo 0 a = Ioo 0 (a ^ 2) := by
    ext w; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hxa⟩, rfl⟩
      exact ⟨sq_pos_of_pos hx0, pow_lt_pow_left₀ hxa hx0.le two_ne_zero⟩
    · rintro ⟨hw0, hwa⟩
      refine ⟨Real.sqrt w, ⟨Real.sqrt_pos.mpr hw0, ?_⟩, Real.sq_sqrt hw0.le⟩
      exact (Real.sqrt_lt_sqrt hw0.le hwa).trans_eq (Real.sqrt_sq ha.le)
  have hinj : InjOn (fun x : ℝ ↦ x ^ 2) (Ioo 0 a) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have h1 := congrArg Real.sqrt heq
    rwa [Real.sqrt_sq hx₁.1.le, Real.sqrt_sq hx₂.1.le] at h1
  have hder : ∀ x ∈ Ioo 0 a, HasDerivWithinAt (fun y : ℝ ↦ y ^ 2) (2 * x) (Ioo 0 a) x :=
    fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [abs_of_pos (by linarith [hx.1] : 0 < 2 * x)]

private lemma lintegral_upperHalfDisk_beta (m : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 ∧ 0 < q.2},
        ENNReal.ofReal (q.2 ^ (s - 1) * (q.1 ^ 2 + q.2 ^ 2) ^ (-s) *
          (1 - q.1 ^ 2 - q.2 ^ 2) ^ ((m : ℝ) / 2)) ∂(volume.prod volume) =
      ENNReal.ofReal ((1 / 2 : ℝ) *
        (Real.Gamma (s / 2) * Real.Gamma (1 / 2) / Real.Gamma ((s + 1) / 2)) *
        (Real.Gamma ((1 - s) / 2) * Real.Gamma (((m : ℝ) + 2) / 2) /
          Real.Gamma (((m : ℝ) + 1 - s) / 2 + 1))) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 ∧ 0 < q.2}
  have hS_open : IsOpen S :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)
  let Φ : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (q.2 ^ (s - 1) * (q.1 ^ 2 + q.2 ^ 2) ^ (-s) *
      (1 - q.1 ^ 2 - q.2 ^ 2) ^ ((m : ℝ) / 2))
  have hΦ_meas : Measurable Φ := by
    refine (((measurable_snd.pow_const (s - 1)).mul
      (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).pow_const (-s))).mul
      (((measurable_const.sub (measurable_fst.pow_const 2)).sub
        (measurable_snd.pow_const 2)).pow_const ((m : ℝ) / 2))).ennreal_ofReal
  rw [← lintegral_indicator hS_open.measurableSet, lintegral_prod_symm _ (hΦ_meas.indicator
    hS_open.measurableSet).aemeasurable]
  have hslice_t :
      (∫⁻ t : ℝ, ∫⁻ x : ℝ, S.indicator Φ (x, t)) =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ∫⁻ x in Ioo (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)), Φ (x, t) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hiff : (x, t) ∈ S ↔ x ∈ Ioo (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)) := by
        change (x ^ 2 + t ^ 2 < 1 ∧ 0 < t) ↔ -Real.sqrt (1 - t ^ 2) < x ∧ x < Real.sqrt (1 - t ^ 2)
        rw [and_iff_left ht.1, ← abs_lt, ← sq_lt_sq₀ (abs_nonneg x) (Real.sqrt_pos.mpr h1t).le,
          sq_abs, Real.sq_sqrt h1t.le]
        constructor <;> intro h <;> linarith
      by_cases hx : (x, t) ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem (hiff.mp hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt hiff.mpr hx)]
    · rw [indicator_of_notMem ht]
      refine (lintegral_congr (g := fun _ : ℝ ↦ (0 : ℝ≥0∞)) fun x ↦ ?_).trans lintegral_zero
      have hnotS : (x, t) ∉ S := fun ⟨hxS1, hxS2⟩ ↦ ht ⟨hxS2, by nlinarith [sq_nonneg x]⟩
      simp [hnotS]
  rw [hslice_t]
  have hsymm_x (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (∫⁻ x in Ioo (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)), Φ (x, t)) =
        ∫⁻ w in Ioo 0 (1 - t ^ 2),
          ENNReal.ofReal (t ^ (s - 1) * w ^ (-(1 / 2 : ℝ)) * (w + t ^ 2) ^ (-s) *
            (1 - (w + t ^ 2)) ^ ((m : ℝ) / 2)) := by
    set a := Real.sqrt (1 - t ^ 2)
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have ha : 0 < a := Real.sqrt_pos.mpr h1t
    have ha_sq : a ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
    have hsplit_x : Ioo (-a) a =ᵐ[volume] Ioo (-a) 0 ∪ Ioo 0 a := by
      have hsub : Ioo (-a) 0 ∪ Ioo 0 a ⊆ Ioo (-a) a :=
        union_subset (Ioo_subset_Ioo_right ha.le) (Ioo_subset_Ioo_left (neg_nonpos.mpr ha.le))
      refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun _ h ↦ False.elim
        (h.2 (hsub h.1))) (measure_empty (μ := volume))⟩
      refine measure_mono_null (t := {(0 : ℝ)}) (fun x ⟨hx1, hx2⟩ ↦ ?_) (measure_singleton 0)
      rw [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx2 (Or.inl ⟨hx1.1, hlt⟩)
      · exact hx2 (Or.inr ⟨hgt, hx1.2⟩)
    have hneg_eq : (∫⁻ x in Ioo (-a) 0, Φ (x, t)) = ∫⁻ x in Ioo 0 a, Φ (x, t) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hemb := (Homeomorph.neg ℝ).measurableEmbedding
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioo (-a) 0 = Ioo 0 a := by
        ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
          exact ⟨by linarith, by linarith⟩
      rw [← hmp.setLIntegral_comp_preimage_emb hemb (fun x ↦ Φ (x, t)) (Ioo (-a) 0), hpre]
      exact lintegral_congr fun x ↦ by simp [Φ]
    rw [Measure.restrict_congr_set hsplit_x,
      lintegral_union measurableSet_Ioo
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (mem_Ioo.mp h1).2.le (mem_Ioo.mp h2).1),
      hneg_eq, ← two_mul, ← ha_sq, lintegral_Ioo_sq_comp ha]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx_pos : 0 < x := hx.1
    have h1sub : 0 ≤ 1 - (x ^ 2 + t ^ 2) := by
      have : x ^ 2 < a ^ 2 := pow_lt_pow_left₀ hx.2 hx.1.le two_ne_zero
      linarith [ha_sq]
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * x),
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    dsimp only [Φ]
    have hx_pow : (x ^ 2) ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le,
        show (2 : ℕ) * -(1 / 2 : ℝ) = -1 by push_cast; ring, Real.rpow_neg_one]
    rw [hx_pow, show 1 - x ^ 2 - t ^ 2 = 1 - (x ^ 2 + t ^ 2) by ring]
    field_simp [hx_pos.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioo hsymm_x]
  have hv_step :
      (∫⁻ t in Ioo (0 : ℝ) 1,
          ∫⁻ w in Ioo 0 (1 - t ^ 2),
            ENNReal.ofReal (t ^ (s - 1) * w ^ (-(1 / 2 : ℝ)) * (w + t ^ 2) ^ (-s) *
              (1 - (w + t ^ 2)) ^ ((m : ℝ) / 2))) =
        ENNReal.ofReal (1 / 2) *
          ∫⁻ v in Ioo (0 : ℝ) 1,
            ∫⁻ u in Ioo v 1,
              ENNReal.ofReal (v ^ (s / 2 - 1) * (u - v) ^ ((1 : ℝ) / 2 - 1) *
                u ^ (-s) * (1 - u) ^ ((m : ℝ) / 2)) := by
    have hv_chg := lintegral_Ioo_sq_comp zero_lt_one (fun v ↦
      ∫⁻ u in Ioo v 1,
        ENNReal.ofReal (v ^ (s / 2 - 1) * (u - v) ^ ((1 : ℝ) / 2 - 1) *
          u ^ (-s) * (1 - u) ^ ((m : ℝ) / 2)))
    rw [one_pow] at hv_chg
    rw [hv_chg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    have hshift :
        (∫⁻ u in Ioo (t ^ 2) 1,
            ENNReal.ofReal ((t ^ 2) ^ (s / 2 - 1) * (u - t ^ 2) ^ ((1 : ℝ) / 2 - 1) *
              u ^ (-s) * (1 - u) ^ ((m : ℝ) / 2))) =
          ∫⁻ w in Ioo 0 (1 - t ^ 2),
            ENNReal.ofReal ((t ^ 2) ^ (s / 2 - 1) * w ^ (-(1 / 2 : ℝ)) *
              (w + t ^ 2) ^ (-s) * (1 - (w + t ^ 2)) ^ ((m : ℝ) / 2)) := by
      have himg : (fun w : ℝ ↦ w + t ^ 2) '' Ioo 0 (1 - t ^ 2) = Ioo (t ^ 2) 1 := by
        ext u; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨w, ⟨hw0, hw1⟩, hwu⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨hu0, hu1⟩ ↦ ⟨u - t ^ 2, ⟨by linarith, by linarith⟩, sub_add_cancel _ _⟩⟩
      have hinj : InjOn (fun w : ℝ ↦ w + t ^ 2) (Ioo 0 (1 - t ^ 2)) :=
        fun _ _ _ _ h ↦ add_right_cancel h
      have hder : ∀ w ∈ Ioo 0 (1 - t ^ 2),
          HasDerivWithinAt (fun y : ℝ ↦ y + t ^ 2) 1 (Ioo 0 (1 - t ^ 2)) w :=
        fun w _ ↦ (hasDerivAt_id w).add_const (t ^ 2) |>.hasDerivWithinAt
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj]
      refine setLIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
      rw [abs_one, ENNReal.ofReal_one, one_mul, add_sub_cancel_right,
        show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring]
    rw [hshift, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) * (2 * t) = t by ring,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_).symm
    rw [← ENNReal.ofReal_mul ht_pos.le]
    congr 1
    have ht_pow : t * (t ^ 2) ^ (s / 2 - 1) = t ^ (s - 1) := by
      calc t * (t ^ 2) ^ (s / 2 - 1)
          = t ^ (1 : ℝ) * t ^ ((2 : ℕ) * (s / 2 - 1)) := by
              rw [Real.rpow_one, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
        _ = t ^ (s - 1) := by
              rw [← Real.rpow_add ht_pos]; congr 1; push_cast; ring
    calc t * ((t ^ 2) ^ (s / 2 - 1) * w ^ (-(1 / 2 : ℝ)) *
          (w + t ^ 2) ^ (-s) * (1 - (w + t ^ 2)) ^ ((m : ℝ) / 2))
        = (t * (t ^ 2) ^ (s / 2 - 1)) * w ^ (-(1 / 2 : ℝ)) *
            (w + t ^ 2) ^ (-s) * (1 - (w + t ^ 2)) ^ ((m : ℝ) / 2) := by ring
      _ = t ^ (s - 1) * w ^ (-(1 / 2 : ℝ)) *
            (w + t ^ 2) ^ (-s) * (1 - (w + t ^ 2)) ^ ((m : ℝ) / 2) := by rw [ht_pow]
  rw [hv_step]
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}
  have hT_meas : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  let Ψ : ℝ → ℝ → ℝ≥0∞ := fun v u ↦
    T.indicator (fun p ↦ ENNReal.ofReal (p.1 ^ (s / 2 - 1) * (p.2 - p.1) ^ ((1 : ℝ) / 2 - 1) *
      p.2 ^ (-s) * (1 - p.2) ^ ((m : ℝ) / 2))) (v, u)
  have hΨ_meas : Measurable (Function.uncurry Ψ) := by
    refine (((((measurable_fst.pow_const (s / 2 - 1)).mul
      ((measurable_snd.sub measurable_fst).pow_const ((1 : ℝ) / 2 - 1))).mul
      (measurable_snd.pow_const (-s))).mul
      ((measurable_const.sub measurable_snd).pow_const ((m : ℝ) / 2))).ennreal_ofReal
      ).indicator hT_meas
  have hswap :
      (∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo v 1,
          ENNReal.ofReal (v ^ (s / 2 - 1) * (u - v) ^ ((1 : ℝ) / 2 - 1) *
            u ^ (-s) * (1 - u) ^ ((m : ℝ) / 2))) =
        ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo 0 u,
          ENNReal.ofReal (v ^ (s / 2 - 1) * (u - v) ^ ((1 : ℝ) / 2 - 1) *
            u ^ (-s) * (1 - u) ^ ((m : ℝ) / 2)) := by
    have hL : (∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo v 1,
        ENNReal.ofReal (v ^ (s / 2 - 1) * (u - v) ^ ((1 : ℝ) / 2 - 1) *
          u ^ (-s) * (1 - u) ^ ((m : ℝ) / 2))) = ∫⁻ v, ∫⁻ u, Ψ v u := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hv, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Ioo v 1
        · have hm : (v, u) ∈ T := ⟨hv.1, hu.1, hu.2⟩
          simp [Ψ, hm, hu]
        · have hm : (v, u) ∉ T := fun h ↦ hu ⟨h.2.1, h.2.2⟩
          simp [Ψ, hm, hu]
      · rw [indicator_of_notMem hv]
        refine ((lintegral_congr (g := fun _ : ℝ ↦ (0 : ℝ≥0∞)) fun u ↦ ?_).trans
          lintegral_zero).symm
        have hm : (v, u) ∉ T := fun h ↦ hv ⟨h.1, h.2.1.trans h.2.2⟩
        simp [Ψ, hm]
    have hR : (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo 0 u,
        ENNReal.ofReal (v ^ (s / 2 - 1) * (u - v) ^ ((1 : ℝ) / 2 - 1) *
          u ^ (-s) * (1 - u) ^ ((m : ℝ) / 2))) = ∫⁻ u, ∫⁻ v, Ψ v u := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hu, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun v ↦ ?_
        by_cases hv : v ∈ Ioo 0 u
        · have hm : (v, u) ∈ T := ⟨hv.1, hv.2, hu.2⟩
          simp [Ψ, hm, hv]
        · have hm : (v, u) ∉ T := fun h ↦ hv ⟨h.1, h.2.1⟩
          simp [Ψ, hm, hv]
      · rw [indicator_of_notMem hu]
        refine ((lintegral_congr (g := fun _ : ℝ ↦ (0 : ℝ≥0∞)) fun v ↦ ?_).trans
          lintegral_zero).symm
        have hm : (v, u) ∉ T := fun h ↦ hu ⟨h.1.trans h.2.1, h.2.2⟩
        simp [Ψ, hm]
    rw [hL, hR, lintegral_lintegral_swap hΨ_meas.aemeasurable]
  rw [hswap]
  have hinner_u (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      (∫⁻ v in Ioo 0 u,
          ENNReal.ofReal (v ^ (s / 2 - 1) * (u - v) ^ ((1 : ℝ) / 2 - 1) *
            u ^ (-s) * (1 - u) ^ ((m : ℝ) / 2))) =
        ENNReal.ofReal (Real.Gamma (s / 2) * Real.Gamma ((1 : ℝ) / 2) / Real.Gamma ((s + 1) / 2)) *
          ENNReal.ofReal (u ^ ((1 - s) / 2 - 1) * (1 - u) ^ (((m : ℝ) + 2) / 2 - 1)) := by
    have hu_pos : 0 < u := hu.1
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have himg : (fun τ : ℝ ↦ u * τ) '' Ioo 0 1 = Ioo 0 u := by
      ext v; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨τ, ⟨h0, h1⟩, hτv⟩ ↦ by
          subst hτv; exact ⟨mul_pos hu_pos h0, mul_lt_of_lt_one_right hu_pos h1⟩,
        fun ⟨hv0, hvu⟩ ↦ ⟨v / u, ⟨div_pos hv0 hu_pos, (div_lt_one hu_pos).mpr hvu⟩,
          mul_div_cancel₀ _ hu_pos.ne'⟩⟩
    have hinj : InjOn (fun τ : ℝ ↦ u * τ) (Ioo 0 1) :=
      fun _ _ _ _ h ↦ mul_left_cancel₀ hu_pos.ne' h
    have hder : ∀ τ ∈ Ioo 0 1, HasDerivWithinAt (fun y : ℝ ↦ u * y) u (Ioo 0 1) τ :=
      fun τ _ ↦ by simpa using ((hasDerivAt_id τ).const_mul u).hasDerivWithinAt
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj]
    have hcongr :
        (∫⁻ τ in Ioo (0 : ℝ) 1, ENNReal.ofReal |u| *
            ENNReal.ofReal ((u * τ) ^ (s / 2 - 1) * (u - u * τ) ^ ((1 : ℝ) / 2 - 1) *
              u ^ (-s) * (1 - u) ^ ((m : ℝ) / 2))) =
          (∫⁻ τ in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (τ ^ (s / 2 - 1) * (1 - τ) ^ ((1 : ℝ) / 2 - 1))) *
            ENNReal.ofReal (u ^ ((1 - s) / 2 - 1) * (1 - u) ^ (((m : ℝ) + 2) / 2 - 1)) := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [abs_of_pos hu_pos, ← ENNReal.ofReal_mul hu_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hτ.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))]
      congr 1
      rw [Real.mul_rpow hu_pos.le hτ.1.le, show u - u * τ = u * (1 - τ) by ring,
        Real.mul_rpow hu_pos.le (sub_nonneg.mpr hτ.2.le),
        show ((m : ℝ) + 2) / 2 - 1 = (m : ℝ) / 2 by ring]
      have hu_comb : u * u ^ (s / 2 - 1) * u ^ ((1 : ℝ) / 2 - 1) * u ^ (-s) =
          u ^ ((1 - s) / 2 - 1) := by
        conv_lhs => enter [1, 1, 1]; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
        congr 1; ring
      calc u * (u ^ (s / 2 - 1) * τ ^ (s / 2 - 1) *
            (u ^ ((1 : ℝ) / 2 - 1) * (1 - τ) ^ ((1 : ℝ) / 2 - 1)) *
            u ^ (-s) * (1 - u) ^ ((m : ℝ) / 2))
          = τ ^ (s / 2 - 1) * (1 - τ) ^ ((1 : ℝ) / 2 - 1) *
              ((u * u ^ (s / 2 - 1) * u ^ ((1 : ℝ) / 2 - 1) * u ^ (-s)) *
                (1 - u) ^ ((m : ℝ) / 2)) := by ring
        _ = τ ^ (s / 2 - 1) * (1 - τ) ^ ((1 : ℝ) / 2 - 1) *
              (u ^ ((1 - s) / 2 - 1) * (1 - u) ^ ((m : ℝ) / 2)) := by rw [hu_comb]
    rw [hcongr, Real.lintegral_beta_eq_gamma_div (half_pos hs0) (by norm_num),
      show s / 2 + 1 / 2 = (s + 1) / 2 by ring]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner_u,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Real.lintegral_beta_eq_gamma_div (by linarith : 0 < (1 - s) / 2) (by positivity),
    show (1 - s) / 2 + ((m : ℝ) + 2) / 2 = ((m : ℝ) + 1 - s) / 2 + 1 by ring,
    ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
      (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (half_pos hs0)).le
        (Real.Gamma_pos_of_pos (by norm_num)).le)
        (Real.Gamma_pos_of_pos (by linarith)).le))]

/-- **Exact closed-form Caffarelli--Silvestre half-ball extension energy of a half-space**:
for every `0 < s < 1` and every unit vector `ν ∈ E` (`‖ν‖ = 1`),
`Φ_{{y | 0 < ⟪y, ν⟫}, 0}(1) = ENNReal.ofReal (halfSpaceCsPhiVal (Module.finrank ℝ E) s)`. -/
public theorem csPhi_halfSpace_zero_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) :
    csPhi s {y : E | 0 < ⟪y, ν⟫_ℝ} 0 1 =
      ENNReal.ofReal (halfSpaceCsPhiVal (Module.finrank ℝ E) s) := by
  have _nt : Nontrivial E := ⟨⟨ν, 0, fun h ↦ by simp [h] at hν⟩⟩
  have hn_pos : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  set m : ℕ := Module.finrank ℝ E - 1
  have hm_eq : Module.finrank ℝ E = m + 1 := (Nat.sub_add_cancel hn_pos).symm
  let b : OrthonormalBasis (Fin (m + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hm_eq)
  let Em := EuclideanSpace ℝ (Fin m)
  let F := WithLp 2 (ℝ × Em)
  let L : E ≃ₗᵢ[ℝ] F := b.repr.trans (splitProdLIE m).symm
  let e₁ : F := WithLp.toLp 2 (1, 0)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [e₁]
  have hLν_norm : ‖L ν‖ = 1 := by rw [L.norm_map, hν]
  have hpre : L ⁻¹' {q : F | 0 < ⟪q, L ν⟫_ℝ} = {y : E | 0 < ⟪y, ν⟫_ℝ} := by
    ext y; change 0 < ⟪L y, L ν⟫_ℝ ↔ 0 < ⟪y, ν⟫_ℝ; rw [L.inner_map_map]
  have he₁_set : {q : F | 0 < ⟪q, e₁⟫_ℝ} = {q : F | 0 < (WithLp.ofLp q).1} := by
    ext q
    change 0 < ⟪q, e₁⟫_ℝ ↔ 0 < (WithLp.ofLp q).1
    rw [WithLp.prod_inner_apply]
    simp [e₁]
  rw [← hpre, csPhi_preimage_linearIsometryEquiv s _ L 0 1, map_zero,
    csPhi_halfSpace_eq_of_norm_eq_one s hLν_norm he₁_norm, he₁_set,
    csPhi_def, csExtensionEnergyBall_def, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
  let H : Set F := {q : F | 0 < (WithLp.ofLp q).1}
  have hmp : MeasurePreserving
      (Prod.map (@WithLp.toLp 2 (ℝ × Em)) (id : ℝ → ℝ))
      ((volume.prod volume).prod volume) (volume.prod volume) := by
    have hmp1 : MeasurePreserving (@WithLp.toLp 2 (ℝ × Em)) (volume.prod volume) volume := by
      rw [← Measure.volume_eq_prod]
      exact WithLp.volume_preserving_toLp ℝ Em
    exact hmp1.prod (MeasurePreserving.id volume)
  have hemb : MeasurableEmbedding (Prod.map (@WithLp.toLp 2 (ℝ × Em)) (id : ℝ → ℝ)) :=
    (MeasurableEquiv.toLp 2 (ℝ × Em)).measurableEmbedding.prodMap MeasurableEmbedding.id
  set U := (Prod.map (@WithLp.toLp 2 (ℝ × Em)) (id : ℝ → ℝ)) ⁻¹' upperHalfBall (0 : F) 1
  have htoLp_cont : Continuous (@WithLp.toLp 2 (ℝ × Em)) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × Em)).symm.toContinuousLinearMap.continuous
  have hU_open : IsOpen U :=
    (isOpen_upperHalfBall (0 : F) 1).preimage (htoLp_cont.prodMap continuous_id)
  rw [← hmp.setLIntegral_comp_preimage_emb hemb _ (upperHalfBall (0 : F) 1)]
  have hcongr_U :
      (∫⁻ r in U,
          ENNReal.ofReal (csEnergyDensity s (signedIndicator H)
            (WithLp.toLp 2 r.1) r.2) ∂((volume.prod volume).prod volume)) =
        ENNReal.ofReal ((2 * TauCeti.RealFracSobolev.fracPoissonConst 1 (s / 2)) ^ 2) *
          ∫⁻ r in U,
            ENNReal.ofReal (r.2 ^ (s - 1) * (r.1.1 ^ 2 + r.2 ^ 2) ^ (-s))
            ∂((volume.prod volume).prod volume) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hU_open.measurableSet fun r hr ↦ ?_
    have ht : 0 < r.2 := (mem_upperHalfBall.mp hr).2
    rw [csEnergyDensity_prod_halfSpace m hs0 (WithLp.toLp 2 r.1) ht,
      mul_assoc, ENNReal.ofReal_mul (sq_nonneg _)]
  change (∫⁻ r in U,
      ENNReal.ofReal (csEnergyDensity s (signedIndicator H)
        (WithLp.toLp 2 r.1) r.2) ∂((volume.prod volume).prod volume)) = _
  rw [hcongr_U]
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 ∧ 0 < q.2}
  let ψ : (ℝ × Em) × ℝ → ℝ≥0∞ :=
    U.indicator fun r ↦ ENNReal.ofReal (r.2 ^ (s - 1) * (r.1.1 ^ 2 + r.2 ^ 2) ^ (-s))
  have hψ_meas : Measurable ψ :=
    (((measurable_snd.pow_const (s - 1)).mul
      ((((measurable_fst.comp measurable_fst).pow_const 2).add
        (measurable_snd.pow_const 2)).pow_const (-s))).ennreal_ofReal
      ).indicator hU_open.measurableSet
  let ωm : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)
  have hωm_pos : 0 < ωm :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) m) (Real.Gamma_pos_of_pos (by positivity))
  have hslice :
      (∫⁻ r in U,
          ENNReal.ofReal (r.2 ^ (s - 1) * (r.1.1 ^ 2 + r.2 ^ 2) ^ (-s))
          ∂((volume.prod volume).prod volume)) =
        ENNReal.ofReal ωm *
          ∫⁻ q in S, ENNReal.ofReal (q.2 ^ (s - 1) * (q.1 ^ 2 + q.2 ^ 2) ^ (-s) *
            (1 - q.1 ^ 2 - q.2 ^ 2) ^ ((m : ℝ) / 2)) ∂(volume.prod volume) := by
    rw [← lintegral_indicator hU_open.measurableSet]
    change ∫⁻ r, ψ r ∂((volume.prod volume).prod volume) = _
    rw [lintegral_prod_symm _ hψ_meas.aemeasurable]
    have dinner (t : ℝ) :
        (∫⁻ z : ℝ × Em, ψ (z, t) ∂(volume.prod volume)) =
          ∫⁻ x₀ : ℝ,
            (if x₀ ^ 2 + t ^ 2 < 1 ∧ 0 < t then
              ENNReal.ofReal ωm * ENNReal.ofReal (t ^ (s - 1) * (x₀ ^ 2 + t ^ 2) ^ (-s) *
                (1 - x₀ ^ 2 - t ^ 2) ^ ((m : ℝ) / 2))
            else 0) := by
      have hm_t : Measurable (fun z : ℝ × Em ↦ ψ (z, t)) :=
        hψ_meas.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_prod _ hm_t.aemeasurable]
      refine lintegral_congr fun x₀ ↦ ?_
      by_cases hxt : x₀ ^ 2 + t ^ 2 < 1 ∧ 0 < t
      · simp only [hxt, and_self, ↓reduceIte]
        set rad := Real.sqrt (1 - x₀ ^ 2 - t ^ 2)
        have hrad_sq_pos : 0 < 1 - x₀ ^ 2 - t ^ 2 := by linarith [hxt.1]
        have hrad_pos : 0 < rad := Real.sqrt_pos.mpr hrad_sq_pos
        have hind : (fun x' : Em ↦ ψ ((x₀, x'), t)) =
            (ball (0 : Em) rad).indicator
              (fun _ ↦ ENNReal.ofReal (t ^ (s - 1) * (x₀ ^ 2 + t ^ 2) ^ (-s))) := by
          ext x'
          have hmem : ((x₀, x'), t) ∈ U ↔ x' ∈ ball (0 : Em) rad := by
            simp only [U, mem_preimage, Prod.map_apply, id_eq, mem_upperHalfBall, sub_zero,
              WithLp.prod_norm_sq_eq_of_L2, hxt.2, and_true, mem_ball_zero_iff]
            change ‖x₀‖ ^ 2 + ‖x'‖ ^ 2 + t ^ 2 < 1 ^ 2 ↔ ‖x'‖ < rad
            rw [Real.norm_eq_abs, sq_abs, one_pow,
              ← sq_lt_sq₀ (norm_nonneg x') hrad_pos.le, Real.sq_sqrt hrad_sq_pos.le]
            constructor <;> intro h <;> linarith
          by_cases hx' : ((x₀, x'), t) ∈ U
          · simp [ψ, hx', hmem.mp hx']
          · simp [ψ, hx', mt hmem.mpr hx']
        have hvol_Em : volume (ball (0 : Em) rad) =
            (ENNReal.ofReal rad) ^ m * ENNReal.ofReal ωm := by
          rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
          · have : Subsingleton Em := by dsimp [Em]; rw [hm0]; infer_instance
            rw [TauCeti.volume_eq_one_of_subsingleton ⟨0, mem_ball_self hrad_pos⟩]
            simp [ωm, hm0]
          · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
            rw [EuclideanSpace.volume_ball, Fintype.card_fin]
        rw [hind, lintegral_indicator measurableSet_ball, setLIntegral_const, hvol_Em]
        have hrad_pow : (ENNReal.ofReal rad) ^ m =
            ENNReal.ofReal ((1 - x₀ ^ 2 - t ^ 2) ^ ((m : ℝ) / 2)) := by
          rw [← ENNReal.ofReal_pow hrad_pos.le]
          congr 1
          dsimp only [rad]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m, ← Real.rpow_mul hrad_sq_pos.le]
          congr 1; ring
        rw [hrad_pow, ← ENNReal.ofReal_mul (Real.rpow_nonneg hrad_sq_pos.le _)]
        have hnn1 : 0 ≤ t ^ (s - 1) * (x₀ ^ 2 + t ^ 2) ^ (-s) :=
          mul_nonneg (Real.rpow_nonneg hxt.2.le _) (Real.rpow_nonneg (by positivity) _)
        rw [mul_comm (ENNReal.ofReal (t ^ (s - 1) * (x₀ ^ 2 + t ^ 2) ^ (-s))),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hrad_sq_pos.le _) hωm_pos.le),
          ← ENNReal.ofReal_mul hωm_pos.le]
        congr 1; ring
      · simp only [hxt, ↓reduceIte]
        refine (lintegral_congr (g := fun _ : Em ↦ (0 : ℝ≥0∞)) fun x' ↦ ?_).trans lintegral_zero
        have hnotU : ((x₀, x'), t) ∉ U := by
          intro hU
          rw [mem_preimage, Prod.map_apply, id_eq, mem_upperHalfBall, sub_zero,
            WithLp.prod_norm_sq_eq_of_L2] at hU
          have hU1 : ‖x₀‖ ^ 2 + ‖x'‖ ^ 2 + t ^ 2 < 1 ^ 2 := hU.1
          rw [Real.norm_eq_abs, sq_abs, one_pow] at hU1
          exact hxt ⟨by nlinarith [sq_nonneg ‖x'‖], hU.2⟩
        simp [ψ, hnotU]
    simp_rw [dinner]
    have hS_meas : MeasurableSet S :=
      ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2) measurableSet_Iio).inter
        (measurable_snd measurableSet_Ioi)
    have hm_S : Measurable (S.indicator fun q : ℝ × ℝ ↦
        ENNReal.ofReal (q.2 ^ (s - 1) * (q.1 ^ 2 + q.2 ^ 2) ^ (-s) *
          (1 - q.1 ^ 2 - q.2 ^ 2) ^ ((m : ℝ) / 2))) :=
      (((((measurable_snd.pow_const (s - 1)).mul
        (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).pow_const (-s))).mul
        (((measurable_const.sub (measurable_fst.pow_const 2)).sub
          (measurable_snd.pow_const 2)).pow_const ((m : ℝ) / 2))).ennreal_ofReal
        ).indicator hS_meas)
    rw [← lintegral_indicator hS_meas, lintegral_prod_symm _ hm_S.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x₀ ↦ ?_
    by_cases hxt : (x₀, t) ∈ S
    · have h1 : x₀ ^ 2 + t ^ 2 < 1 ∧ 0 < t := hxt
      simp [h1, indicator_of_mem hxt]
    · have h1 : ¬ (x₀ ^ 2 + t ^ 2 < 1 ∧ 0 < t) := hxt
      simp [h1, indicator_of_notMem hxt]
  rw [hslice, lintegral_upperHalfDisk_beta m hs0 hs1, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hωm_pos.le)]
  congr 1
  rw [halfSpaceCsPhiVal_def, hm_eq, TauCeti.RealFracSobolev.fracPoissonConst_def,
    Real.Gamma_one_half_eq]
  dsimp only [ωm]
  have hpi_pos := Real.pi_pos
  have hsqrt_pi_pos := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_pow : Real.sqrt Real.pi ^ m = Real.pi ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hpi1 : Real.pi ^ ((1 : ℕ) / (2 : ℝ)) = Real.sqrt Real.pi := by
    rw [Nat.cast_one, Real.sqrt_eq_rpow]
  have hm_arg1 : (1 : ℕ) / (2 : ℝ) + s / 2 = (s + 1) / 2 := by push_cast; ring
  have hm_arg2 : ((m : ℝ) + 2) / 2 = (m : ℝ) / 2 + 1 := by ring
  have hm_arg3 : ((m : ℝ) + 1 - s) / 2 + 1 = (((m + 1 : ℕ) : ℝ) - s) / 2 + 1 := by
    push_cast; ring
  rw [hpi_pow, hpi1, hm_arg1, hm_arg2, hm_arg3]
  have hg_s1 := (Real.Gamma_pos_of_pos (show 0 < (s + 1) / 2 by linarith)).ne'
  have hg_s2 := (Real.Gamma_pos_of_pos (half_pos hs0)).ne'
  have hg_m := (Real.Gamma_pos_of_pos (show 0 < (m : ℝ) / 2 + 1 by positivity)).ne'
  have hg_ms := (Real.Gamma_pos_of_pos (show 0 < (((m + 1 : ℕ) : ℝ) - s) / 2 + 1 by
    have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith)).ne'
  field_simp [hg_s1, hg_s2, hg_m, hg_ms, hsqrt_pi_pos.ne']
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpi_pos]
  congr 1; push_cast; ring

private lemma exists_pos_bounds_Gamma_on_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x ∈ Icc a b, m ≤ Real.Gamma x ∧ Real.Gamma x ≤ M := by
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have hcont : ContinuousOn Real.Gamma (Icc a b) := fun x hx ↦
    (Real.differentiableAt_Gamma fun k ↦ by
      have hpos : 0 < x := hsub hx
      have hneg : -(k : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k)
      linarith).continuousAt.continuousWithinAt
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hcont
  obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
  exact ⟨Real.Gamma x₁, Real.Gamma x₂, Real.Gamma_pos_of_pos (hsub hx₁),
    Real.Gamma_pos_of_pos (hsub hx₂), fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

/-- **Dimensional lower bound `c_n * s / (1 - s) ≤ halfSpaceCsPhiVal n s`**: for every `n ≥ 1`,
there exists `c > 0` depending only on `n` such that for all `0 < s < 1`,
`c * s / (1 - s) ≤ halfSpaceCsPhiVal n s`. -/
public theorem csPhi_halfSpace_ge_div_one_sub (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {s : ℝ}, 0 < s → s < 1 →
      c * s / (1 - s) ≤ halfSpaceCsPhiVal n s := by
  obtain ⟨m₁, _, hm₁, _, hb₁⟩ :=
    exists_pos_bounds_Gamma_on_Icc (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  obtain ⟨m₂, _, hm₂, _, hb₂⟩ :=
    exists_pos_bounds_Gamma_on_Icc zero_lt_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
  obtain ⟨_, M₃, _, hM₃, hb₃⟩ :=
    exists_pos_bounds_Gamma_on_Icc zero_lt_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hn_lo : (0 : ℝ) < 1 / 2 := by norm_num
  have hn_hi : (1 / 2 : ℝ) ≤ (n : ℝ) / 2 + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  obtain ⟨_, M₄, _, hM₄, hb₄⟩ := exists_pos_bounds_Gamma_on_Icc hn_lo hn_hi
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2 - 1) := Real.rpow_pos_of_pos Real.pi_pos _
  refine ⟨2 * Real.pi ^ ((n : ℝ) / 2 - 1) * m₁ * m₂ / (M₃ * M₄), by positivity,
    fun {s} hs0 hs1 ↦ ?_⟩
  have hs2_ne : s / 2 ≠ 0 := (half_pos hs0).ne'
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have h1s2_ne : (1 - s) / 2 ≠ 0 := (half_pos h1s_pos).ne'
  have hrec1 : Real.Gamma (s / 2) = 2 * Real.Gamma (s / 2 + 1) / s := by
    have h := Real.Gamma_add_one hs2_ne
    field_simp [hs0.ne'] at h ⊢; linarith
  have hrec2 : Real.Gamma ((1 - s) / 2) = 2 * Real.Gamma ((1 - s) / 2 + 1) / (1 - s) := by
    have h := Real.Gamma_add_one h1s2_ne
    field_simp [h1s_pos.ne'] at h ⊢; linarith
  have hg1_lo := (hb₁ ((s + 1) / 2) ⟨by linarith, by linarith⟩).1
  have hg2_lo := (hb₂ ((1 - s) / 2 + 1) ⟨by linarith, by linarith⟩).1
  have hg3_hi := (hb₃ (s / 2 + 1) ⟨by linarith, by linarith⟩).2
  have hg4_hi := (hb₄ (((n : ℝ) - s) / 2 + 1)
    ⟨by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith, by linarith⟩).2
  have hg3_pos := Real.Gamma_pos_of_pos (show 0 < s / 2 + 1 by linarith)
  have hg4_pos := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) - s) / 2 + 1 by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hrew : halfSpaceCsPhiVal n s =
      (2 * Real.pi ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((s + 1) / 2) *
        Real.Gamma ((1 - s) / 2 + 1) /
        (Real.Gamma (s / 2 + 1) * Real.Gamma (((n : ℝ) - s) / 2 + 1))) *
      (s / (1 - s)) := by
    rw [halfSpaceCsPhiVal_def, hrec1, hrec2]
    field_simp [hs0.ne', h1s_pos.ne', hg3_pos.ne', hg4_pos.ne']
  rw [hrew, mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hs0.le h1s_pos.le)
  exact div_le_div₀ (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left hg1_lo (by positivity)) hg2_lo hm₂.le
      (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le))
    (mul_pos hg3_pos hg4_pos)
    (mul_le_mul hg3_hi hg4_hi hg4_pos.le hM₃.le)

end HalfSpaceExtensionEnergy

/-! ### 2. Lower surface density estimate for `s`-stationary sets -/

section SurfaceDensity

/-- **Lower surface density estimate from monotonicity of `Φ_{E₀, x}`**: in any finite-dimensional
real inner product space `E` of dimension `n = Module.finrank ℝ E ≥ 1`, there exists an explicit
family `c : ℝ → ℝ` depending only on `n` such that:
1. `0 < c s` for every `s ∈ (0, 1)`;
2. for every `s₀ ∈ (0, 1)`, `c s` is uniformly bounded away from `0` and bounded above on
   `[s₀, 1)` (in particular, `c s` stays bounded and strictly positive as `s → 1⁻`);
3. for every `s ∈ (0, 1)`, every set `E₀ ⊆ E` of locally finite perimeter, every reduced boundary
   point `x ∈ ∂*E₀` at which `MonotoneOn (csPhi s E₀ x) (Ioi 0)` holds, and every `R > 0`,
   `ENNReal.ofReal (c s * R ^ (n - 1)) ≤ TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀`. -/
public theorem perimeter_ball_ge_of_monotoneOn_csPhi
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 1 ≤ Module.finrank ℝ E) :
    ∃ c : ℝ → ℝ,
      (∀ s ∈ Ioo (0 : ℝ) 1, 0 < c s) ∧
      (∀ s₀ ∈ Ioo (0 : ℝ) 1, ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
        ∀ s ∈ Ico s₀ 1, m ≤ c s ∧ c s ≤ M) ∧
      (∀ {s : ℝ}, 0 < s → s < 1 →
        ∀ {E₀ : Set E}, PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume ⊤ E₀ →
        ∀ {x : E}, x ∈ TauCeti.reducedBoundary volume ⊤ E₀ →
        MonotoneOn (csPhi s E₀ x) (Ioi 0) →
        ∀ {R : ℝ}, 0 < R →
          ENNReal.ofReal (c s * R ^ (Module.finrank ℝ E - 1)) ≤
            TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀) := by
  set n : ℕ := Module.finrank ℝ E
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := csPhi_halfSpace_ge_div_one_sub n
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := csPhi_le_fractionalPerimeter_ball (E := E) hn
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := fractionalPerimeter_ball_le_perimeter_ball (E := E) hn
  let K : ℝ := C₂ * C₃
  have hK_pos : 0 < K := mul_pos hC₂_pos hC₃_pos
  let εFun : ℝ → ℝ := fun s ↦ min (c₁ * s ^ 2 / (2 * K * (1 - s))) ((1 / 2 : ℝ) * 3 ^ (-1 / s))
  let δFun : ℝ → ℝ := fun s ↦ 1 + (εFun s) ^ (-1 / s)
  let c : ℝ → ℝ := fun s ↦
    min 1 (c₁ * s / (2 * K * (εFun s) ^ (-(1 - s) / s) * (δFun s) ^ (n - 1)))
  have hε_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < εFun s := by
    dsimp only [εFun]
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have h3 : 0 < (3 : ℝ) ^ (-1 / s) := Real.rpow_pos_of_pos (by norm_num) _
    exact lt_min (by positivity) (by positivity)
  have hδ_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < δFun s := by
    dsimp only [δFun]
    exact add_pos zero_lt_one (Real.rpow_pos_of_pos (hε_pos hs0 hs1) _)
  have hc_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < c s := by
    dsimp only [c]
    have h1 := Real.rpow_pos_of_pos (hε_pos hs0 hs1) (-(1 - s) / s)
    have h2 := pow_pos (hδ_pos hs0 hs1) (n - 1)
    exact lt_min zero_lt_one (by positivity)
  refine ⟨c, fun s hs ↦ hc_pos hs.1 hs.2, ?_, fun {s} hs0 hs1 {E₀} hper {x} hx hmono {R} hR ↦ ?_⟩
  · intro s₀ hs₀
    set s₁ : ℝ := max s₀ (1 - c₁ * s₀ ^ 2 / (K * 6))
    have hs₀_pos : 0 < s₀ := hs₀.1
    have h3_lo : ∀ s ∈ Ico s₀ 1, (1 / 2 : ℝ) * 3 ^ (-1 / s₀) ≤ (1 / 2 : ℝ) * 3 ^ (-1 / s) := by
      intro s hs
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        (by norm_num)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le hs₀_pos hs.1
    have hε_lo : ∃ ε₀ > 0, ε₀ ≤ 1 / 2 ∧ ∀ s ∈ Ico s₀ 1,
        ε₀ ≤ εFun s ∧ (εFun s) ^ (-(1 - s) / s) ≤ ε₀ ^ (-1 / s₀) := by
      let ε_min : ℝ := min (1 / 2) (min (c₁ * s₀ ^ 2 / (2 * K))
        ((1 / 2 : ℝ) * 3 ^ (-1 / s₀)))
      have hε_min_pos : 0 < ε_min := by
        have h3 : 0 < (3 : ℝ) ^ (-1 / s₀) := Real.rpow_pos_of_pos (by norm_num) _
        exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have hε_min_lt1 : ε_min ≤ 1 / 2 := min_le_left _ _
      refine ⟨ε_min, hε_min_pos, hε_min_lt1, fun s hs ↦ ?_⟩
      have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
      have h1s_le1 : 1 - s ≤ 1 := by linarith
      have hleft_ge : c₁ * s₀ ^ 2 / (2 * K) ≤ c₁ * s ^ 2 / (2 * K * (1 - s)) := by
        have hs_sq : s₀ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs₀_pos.le hs.1 2
        have hden : 2 * K * (1 - s) ≤ 2 * K := by nlinarith
        exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden
      have hε_ge : ε_min ≤ εFun s := by
        dsimp only [εFun]
        exact le_min ((min_le_right _ _).trans ((min_le_left _ _).trans hleft_ge))
          ((min_le_right _ _).trans ((min_le_right _ _).trans (h3_lo s hs)))
      refine ⟨hε_ge, ?_⟩
      have hexp_nonpos : -(1 - s) / s ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1s_pos.le) hs_pos.le
      have h1 : (εFun s) ^ (-(1 - s) / s) ≤ ε_min ^ (-(1 - s) / s) := by
        rw [Real.rpow_def_of_pos (hε_pos hs_pos hs.2), Real.rpow_def_of_pos hε_min_pos]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
          (Real.log_le_log hε_min_pos hε_ge) hexp_nonpos)
      have h2 : ε_min ^ (-(1 - s) / s) ≤ ε_min ^ (-1 / s₀) := by
        have hlog_neg : Real.log ε_min ≤ 0 := Real.log_nonpos hε_min_pos.le (by linarith)
        have hexp_ge : -1 / s₀ ≤ -(1 - s) / s := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          calc (1 - s) / s ≤ 1 / s := div_le_div_of_nonneg_right h1s_le1 hs_pos.le
            _ ≤ 1 / s₀ := one_div_le_one_div_of_le hs₀_pos hs.1
        rw [Real.rpow_def_of_pos hε_min_pos, Real.rpow_def_of_pos hε_min_pos]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hexp_ge hlog_neg)
      exact h1.trans h2
    obtain ⟨ε_min, hε_min_pos, hε_min_le_half, hε_bounds⟩ := hε_lo
    let δ_max : ℝ := 1 + ε_min ^ (-1 / s₀)
    have hδ_max_pos : 0 < δ_max := add_pos zero_lt_one (Real.rpow_pos_of_pos hε_min_pos _)
    let m_low : ℝ := min 1 (c₁ * s₀ / (2 * K * ε_min ^ (-1 / s₀) * δ_max ^ (n - 1)))
    have hm_low_pos : 0 < m_low := lt_min zero_lt_one (by positivity)
    refine ⟨m_low, 1, hm_low_pos, zero_lt_one, fun s hs ↦ ⟨?_, min_le_left _ _⟩⟩
    obtain ⟨hε_ge, hε_rpow_le⟩ := hε_bounds s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
    have hδ_le : δFun s ≤ δ_max := by
      dsimp only [δFun, δ_max]
      refine add_le_add le_rfl ?_
      have hlog_neg : Real.log ε_min ≤ 0 := Real.log_nonpos hε_min_pos.le (by linarith)
      have h1 : (εFun s) ^ (-1 / s) ≤ ε_min ^ (-1 / s) := by
        rw [Real.rpow_def_of_pos (hε_pos hs_pos hs.2), Real.rpow_def_of_pos hε_min_pos]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
          (Real.log_le_log hε_min_pos hε_ge)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs_pos.le))
      have h2 : ε_min ^ (-1 / s) ≤ ε_min ^ (-1 / s₀) := by
        rw [Real.rpow_def_of_pos hε_min_pos, Real.rpow_def_of_pos hε_min_pos]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (by rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le hs₀_pos hs.1)
          hlog_neg)
      exact h1.trans h2
    refine min_le_min le_rfl ?_
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs.1 hc₁_pos.le)
      (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (hε_pos hs_pos hs.2) _))
        (pow_pos (hδ_pos hs_pos hs.2) _)) ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hε_rpow_le (by positivity))
      (pow_le_pow_left₀ (hδ_pos hs_pos hs.2).le hδ_le _)
      (pow_nonneg (hδ_pos hs_pos hs.2).le _) (by positivity)
  · by_cases htop : TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀ = ⊤
    · rw [htop]; exact le_top
    have hE₀_nm : NullMeasurableSet E₀ volume := by simpa using hper.nullMeasurableSet_restrict
    set ε := εFun s
    set δ := δFun s
    have hε0 : 0 < ε := hε_pos hs0 hs1
    have hδ0 : 0 < δ := hδ_pos hs0 hs1
    set r : ℝ := R / δ
    have hr0 : 0 < r := div_pos hR hδ0
    have hδr : (1 + ε ^ (-1 / s)) * r = R := mul_div_cancel₀ R hδ0.ne'
    let ν : E := TauCeti.outerNormal volume ⊤ E₀ x
    have hν1 : ‖ν‖ = 1 := TauCeti.norm_outerNormal hx
    have hmono_lo :=
      PaperLib.Geometry.FractionalPerimeter.csPhi_halfSpace_le_of_monotoneOn
        hs0 hs1 hper hx hmono hν1 hr0
    rw [csPhi_halfSpace_zero_one hs0 hs1 hν1] at hmono_lo
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
    have hphi_ge : ENNReal.ofReal (c₁ * s / (1 - s)) ≤ csPhi s E₀ x r :=
      (ENNReal.ofReal_le_ofReal (hc₁ hs0 hs1)).trans hmono_lo
    have htrace := hC₂ hs0 hs1 hE₀_nm x hr0
    have hinterp := hC₃ hs0 hs1 x hr0 hε0 hE₀_nm
    rw [hδr] at hinterp
    set P : ℝ := (TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀).toReal
    have hP_eq : ENNReal.ofReal P = TauCeti.perimeter volume ⟨ball x R, isOpen_ball⟩ E₀ :=
      ENNReal.ofReal_toReal htop
    have hchain :
        ENNReal.ofReal (c₁ * s / (1 - s)) ≤
          ENNReal.ofReal (K * (ε ^ (-(1 - s) / s) * r ^ (1 - n : ℤ) / (1 - s) * P + ε / s)) := by
      calc ENNReal.ofReal (c₁ * s / (1 - s))
          ≤ csPhi s E₀ x r := hphi_ge
        _ ≤ ENNReal.ofReal (C₂ * r ^ (s - (n : ℝ))) * fractionalPerimeter s E₀ (ball x r) := htrace
        _ ≤ ENNReal.ofReal (C₂ * r ^ (s - (n : ℝ))) *
              (ENNReal.ofReal C₃ *
                (ENNReal.ofReal (ε ^ (-(1 - s) / s) * r ^ (1 - s) / (1 - s)) * ENNReal.ofReal P +
                  ENNReal.ofReal (ε * r ^ ((n : ℝ) - s) / s))) := by
            dsimp only [n]; rw [hP_eq]; exact mul_le_mul' le_rfl hinterp
        _ = ENNReal.ofReal (K * (ε ^ (-(1 - s) / s) * r ^ (1 - (n : ℝ)) / (1 - s) * P +
              ε / s)) := by
            have hP_nn : 0 ≤ P := ENNReal.toReal_nonneg
            rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul hC₃_pos.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hr1 : r ^ (s - (n : ℝ)) * r ^ (1 - s) = r ^ (1 - (n : ℝ)) := by
              rw [← Real.rpow_add hr0]; congr 1; ring
            have hr2 : r ^ (s - (n : ℝ)) * r ^ ((n : ℝ) - s) = 1 := by
              rw [← Real.rpow_add hr0, show s - (n : ℝ) + ((n : ℝ) - s) = 0 by ring,
                Real.rpow_zero]
            dsimp only [K]
            calc C₂ * r ^ (s - (n : ℝ)) *
                  (C₃ * (ε ^ (-(1 - s) / s) * r ^ (1 - s) / (1 - s) * P +
                    ε * r ^ ((n : ℝ) - s) / s))
                = C₂ * C₃ * (ε ^ (-(1 - s) / s) * (r ^ (s - (n : ℝ)) * r ^ (1 - s)) / (1 - s) * P +
                    ε * (r ^ (s - (n : ℝ)) * r ^ ((n : ℝ) - s)) / s) := by ring
              _ = C₂ * C₃ * (ε ^ (-(1 - s) / s) * r ^ (1 - (n : ℝ)) / (1 - s) * P + ε / s) := by
                  rw [hr1, hr2, mul_one]
        _ = ENNReal.ofReal (K * (ε ^ (-(1 - s) / s) * r ^ (1 - n : ℤ) / (1 - s) * P +
              ε / s)) := by
            congr 5; rw [← Real.rpow_intCast]; push_cast; rfl
    have hreal : c₁ * s / (1 - s) ≤
        K * (ε ^ (-(1 - s) / s) * r ^ (1 - n : ℤ) / (1 - s) * P + ε / s) := by
      have hnn : 0 ≤ K * (ε ^ (-(1 - s) / s) * r ^ (1 - n : ℤ) / (1 - s) * P + ε / s) := by
        have : 0 ≤ P := ENNReal.toReal_nonneg
        have : 0 ≤ r ^ (1 - n : ℤ) := zpow_nonneg hr0.le _
        positivity
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hchain
    have habsorb : K * (ε / s) ≤ (1 / 2 : ℝ) * (c₁ * s / (1 - s)) := by
      have hε_le : ε ≤ c₁ * s ^ 2 / (2 * K * (1 - s)) := min_le_left _ _
      calc K * (ε / s) ≤ K * ((c₁ * s ^ 2 / (2 * K * (1 - s))) / s) := by gcongr
        _ = (1 / 2 : ℝ) * (c₁ * s / (1 - s)) := by
            field_simp [hK_pos.ne', hs0.ne', h1s_pos.ne']
    have hhalf : (1 / 2 : ℝ) * (c₁ * s / (1 - s)) ≤
        K * ε ^ (-(1 - s) / s) * r ^ (1 - n : ℤ) / (1 - s) * P := by
      have hreal' : c₁ * s / (1 - s) ≤
          K * ε ^ (-(1 - s) / s) * r ^ (1 - n : ℤ) / (1 - s) * P + K * (ε / s) :=
        hreal.trans_eq (by ring)
      linarith
    have hmul_1s : c₁ * s ≤ 2 * K * ε ^ (-(1 - s) / s) * r ^ (1 - n : ℤ) * P := by
      have h1 := mul_le_mul_of_nonneg_right hhalf h1s_pos.le
      have h2 : (1 / 2 : ℝ) * (c₁ * s / (1 - s)) * (1 - s) = (1 / 2 : ℝ) * (c₁ * s) := by
        field_simp [h1s_pos.ne']
      have h3 : K * ε ^ (-(1 - s) / s) * r ^ (1 - n : ℤ) / (1 - s) * P * (1 - s) =
          K * ε ^ (-(1 - s) / s) * r ^ (1 - n : ℤ) * P := by
        field_simp [h1s_pos.ne']
      linarith
    have hr_pow : r ^ (1 - n : ℤ) = (R ^ (n - 1))⁻¹ * δ ^ (n - 1) := by
      have hsub : (1 - n : ℤ) = -((n - 1 : ℕ) : ℤ) := by omega
      rw [hsub, zpow_neg, zpow_natCast]
      dsimp only [r]
      rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]
    rw [hr_pow] at hmul_1s
    have hR_pow_pos : 0 < R ^ (n - 1) := pow_pos hR _
    have hden_pos : 0 < 2 * K * ε ^ (-(1 - s) / s) * δ ^ (n - 1) := by
      have := Real.rpow_pos_of_pos hε0 (-(1 - s) / s)
      have := pow_pos hδ0 (n - 1)
      positivity
    have hP_ge : (c₁ * s / (2 * K * ε ^ (-(1 - s) / s) * δ ^ (n - 1))) * R ^ (n - 1) ≤ P := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      have hmulR := mul_le_mul_of_nonneg_right hmul_1s hR_pow_pos.le
      calc c₁ * s * R ^ (n - 1)
          ≤ 2 * K * ε ^ (-(1 - s) / s) * ((R ^ (n - 1))⁻¹ * δ ^ (n - 1)) * P * R ^ (n - 1) :=
            hmulR
        _ = P * (2 * K * ε ^ (-(1 - s) / s) * δ ^ (n - 1)) := by
            field_simp [hR_pow_pos.ne']
    have hc_le : c s * R ^ (n - 1) ≤ P :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pow_pos.le).trans hP_ge
    rw [← hP_eq]
    exact ENNReal.ofReal_le_ofReal hc_le

end SurfaceDensity

end PaperLib.Geometry.FractionalPerimeter
