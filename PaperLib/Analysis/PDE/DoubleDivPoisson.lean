module

public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Fourier.HessianMultiplier
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.PDE.Regularity.Hessian.Lp
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# $L^p$ Double-Divergence Poisson Decomposition and Harmonic Decay

This module develops the $L^p$ Calderón–Zygmund decomposition for double-divergence Poisson
equations $\Delta u + \sum_{i,j} \partial_i \partial_j G_{ij} = 0$ on open Euclidean balls in
$\mathbb{R}^n$ ($n \ge 3$, $1 < p < \infty$), together with $L^p$ ($1 \le p < \infty$) mass decay
and mean-subtracted oscillation decay estimates for weakly harmonic functions, and sharpness
results for the oscillation decay exponent. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.PDE.rieszHessianLpL`: bounded $L^p(\mathbb{R}^n; \mathbb{C})$ extension of the
  Riesz–Hessian multiplier $\partial_v \partial_w \Delta^{-1}$ for $n \ge 3$ and $1 < p < \infty$.

## Main results

* `PaperLib.PDE.rieszHessianLpL_toLp`, `PaperLib.PDE.norm_rieszHessianLpL_le`,
  `PaperLib.PDE.eq_rieszHessianLpL_iff`, and `PaperLib.PDE.rieszHessianLpL_two`: characterization,
  operator-norm transfer, uniqueness, and $p = 2$ agreement for `PaperLib.PDE.rieszHessianLpL`.
* `PaperLib.PDE.integral_star_laplacian_mul_rieszHessianLpL`,
  `PaperLib.PDE.integral_laplacian_mul_re_rieszHessianLpL`, and
  `PaperLib.PDE.integral_laplacian_mul_re_rieszHessianLpL_ofReal`: distributional Poisson pairings
  for `PaperLib.PDE.rieszHessianLpL`.
* `PaperLib.PDE.exists_doubleDivPoisson_decomp_ball`: $L^p$ Calderón–Zygmund splitting of
  double-divergence Poisson equations on open balls into a global $L^p$ part and a weakly
  harmonic remainder.
* `PaperLib.PDE.setIntegral_ball_rpow_le_of_weaklyHarmonicOn`: $L^p$ ($1 \le p < \infty$) ball
  mass decay with factor $2^n (r/\rho)^n$ for weakly harmonic functions.
* `PaperLib.PDE.exists_setIntegral_ball_sub_average_rpow_le_sub_const_of_weaklyHarmonicOn` and
  `PaperLib.PDE.exists_setIntegral_ball_sub_average_rpow_le_of_weaklyHarmonicOn`: $L^p$
  ($1 \le p < \infty$) mean-subtracted oscillation decay with exponent $n + p$.
* `PaperLib.PDE.weaklyHarmonicOn_coordZero_ball`,
  `PaperLib.PDE.setIntegral_ball_coordZero_sub_average_rpow`, and
  `PaperLib.PDE.not_exists_oscillation_decay_exponent_gt`: exact scaling and sharpness of the
  $n + p$ harmonic oscillation decay exponent.

## References

* A. P. Calderón and A. Zygmund, *On the existence of certain singular integrals*, Acta Math.
  **88** (1952), 85–139, `doi:10.1007/bf02392130`.
* L. A. Caffarelli, *Interior a priori estimates for solutions of fully non-linear equations*,
  Ann. of Math. (2) **130** (1989), no. 1, 189–213, `doi:10.2307/1971480`.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics **12**, American Mathematical Society, Providence, RI, 1996,
  `doi:10.1090/gsm/012`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001, `doi:10.1007/978-3-642-61798-0`.
* F. Duzaar and A. Gastel, *Nonlinear elliptic systems with Dini continuous coefficients*,
  Arch. Math. (Basel) **78** (2002), no. 1, 58–73, `doi:10.1007/s00013-002-8217-1`.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics **96**, American Mathematical Society, Providence, RI, 2008,
  `doi:10.1090/gsm/096`.
* M. E. Taylor, *Partial Differential Equations I: Basic Theory*, 2nd ed., Applied Mathematical
  Sciences **115**, Springer, New York, 2010, `doi:10.1007/978-1-4419-7055-8`.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **249**,
  Springer, New York, 2014, `doi:10.1007/978-1-4939-1194-3`.

## Tags

Poisson equation, double-divergence, Riesz transform, Calderón–Zygmund, weakly harmonic function,
Campanato oscillation decay
-/

public section

noncomputable section

namespace PaperLib.PDE

open TauCeti

open EuclideanSpace Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Laplacian LineDeriv NNReal RealInnerProductSpace
  SchwartzMap Topology

/-! ### Continuous linear Riesz–Hessian operator on `Lᵖ(ℝⁿ; ℂ)` -/

section RieszHessianLp

variable {n : ℕ}

private theorem memLp_fourierMultiplierCLM_hessianSymbolLp_schwartz (hn : 3 ≤ n)
    (v w : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    MemLp (Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) (u.toLp 2 volume)) p volume := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_fourierMultiplierCLM_hessianSymbolLp_le (F := ℂ) hn v w hp hp_top
  have hu : MemLp (u.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) p volume :=
    (u.memLp p).ae_eq (u.coeFn_toLp 2 volume).symm
  exact (hC _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.eLpNorm_lt_top)

private def rieszHessianSchwartzToLp (hn : 3 ≤ n) (v w : EuclideanSpace ℝ (Fin n))
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) where
  toFun u := (memLp_fourierMultiplierCLM_hessianSymbolLp_schwartz hn v w hp hp_top u).toLp
    (Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) (u.toLp 2 volume))
  map_add' u₁ u₂ := by
    rw [← MemLp.toLp_add]; apply MemLp.toLp_congr
    rw [show (u₁ + u₂).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) =
        u₁.toLp 2 volume + u₂.toLp 2 volume from
      (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add u₁ u₂, map_add]
    exact Lp.coeFn_add _ _
  map_smul' c u := by
    rw [← MemLp.toLp_const_smul]; apply MemLp.toLp_congr
    rw [show (c • u).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) =
        c • u.toLp 2 volume from
      (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul c u, map_smul]
    exact Lp.coeFn_smul c _

private theorem norm_rieszHessianSchwartzToLp_le_of_bound (hn : 3 ≤ n)
    (v w : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    {C : ℝ≥0}
    (hC : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) u) p volume ≤
        C * eLpNorm u p volume)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖rieszHessianSchwartzToLp hn v w hp hp_top u‖ ≤ C * ‖u.toLp p volume‖ := by
  have h := hC (u.toLp 2 volume)
  rw [eLpNorm_congr_ae (u.coeFn_toLp 2 volume)] at h
  have hcoe : rieszHessianSchwartzToLp hn v w hp hp_top u =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) (u.toLp 2 volume) :=
    (memLp_fourierMultiplierCLM_hessianSymbolLp_schwartz hn v w hp hp_top u).coeFn_toLp
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hcoe, eLpNorm_congr_ae (u.coeFn_toLp p volume)]
  exact (ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (u.memLp p volume).eLpNorm_lt_top).ne h).trans_eq
    (by simp [ENNReal.toReal_mul])

/-- The continuous linear Riesz–Hessian operator `∂_v ∂_w Δ⁻¹` on `Lᵖ(ℝⁿ; ℂ)` for `n ≥ 3` and
`1 < p < ∞`, obtained as the unique bounded extension from Schwartz functions of the `L²` Fourier
multiplier with symbol `TauCeti.hessianSymbolLp v w`. -/
def rieszHessianLpL (hn : 3 ≤ n) (v w : EuclideanSpace ℝ (Fin n)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (rieszHessianSchwartzToLp hn v w hp hp_top).extendOfNorm
    (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))).toLinearMap

private lemma denseRange_schwartzToLpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    DenseRange (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
  SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (μ := volume) hp_top

/-- On Schwartz inputs, `rieszHessianLpL` agrees almost everywhere with the `L²` Fourier multiplier
`Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w)`. -/
theorem rieszHessianLpL_toLp (hn : 3 ≤ n) (v w : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    rieszHessianLpL hn v w p hp hp_top (u.toLp p volume) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) (u.toLp 2 volume) := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_fourierMultiplierCLM_hessianSymbolLp_le (F := ℂ) hn v w hp hp_top
  have hd : DenseRange
      (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))).toLinearMap :=
    denseRange_schwartzToLpCLM hp_top
  rw [show rieszHessianLpL hn v w p hp hp_top (u.toLp p volume) =
      rieszHessianSchwartzToLp hn v w hp hp_top u from
    LinearMap.extendOfNorm_eq hd ⟨C, norm_rieszHessianSchwartzToLp_le_of_bound hn v w hp hp_top hC⟩
      u]
  exact (memLp_fourierMultiplierCLM_hessianSymbolLp_schwartz hn v w hp hp_top u).coeFn_toLp

/-- Any `Lᵖ` bound for the `L²` Hessian multiplier transfers with the same constant to the operator
norm of `rieszHessianLpL`. -/
theorem norm_rieszHessianLpL_le (hn : 3 ≤ n) (v w : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {C : ℝ≥0}
    (hC : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) u) p volume ≤
        C * eLpNorm u p volume) :
    ‖rieszHessianLpL hn v w p hp hp_top‖ ≤ C := by
  have hd : DenseRange
      (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))).toLinearMap :=
    denseRange_schwartzToLpCLM hp_top
  exact LinearMap.opNorm_extendOfNorm_le hd C.2
    (norm_rieszHessianSchwartzToLp_le_of_bound hn v w hp hp_top hC)

/-- A bounded linear operator on `Lᵖ(ℝⁿ; ℂ)` equals `rieszHessianLpL` if and only if it agrees
almost everywhere with the `L²` Hessian multiplier on all Schwartz functions. -/
theorem eq_rieszHessianLpL_iff (hn : 3 ≤ n) (v w : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    T = rieszHessianLpL hn v w p hp hp_top ↔
      ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        T (u.toLp p volume) =ᵐ[volume]
          Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) (u.toLp 2 volume) := by
  refine ⟨by rintro rfl u; exact rieszHessianLpL_toLp hn v w hp hp_top u, fun h ↦ ?_⟩
  exact DFunLike.coe_injective <| (denseRange_schwartzToLpCLM hp_top).equalizer
    T.continuous (rieszHessianLpL hn v w p hp hp_top).continuous
    (funext fun u ↦ Lp.ext ((h u).trans (rieszHessianLpL_toLp hn v w hp hp_top u).symm))

/-- At exponent `p = 2`, `rieszHessianLpL` coincides with the `L²` Fourier multiplier. -/
@[simp]
theorem rieszHessianLpL_two (hn : 3 ≤ n) (v w : EuclideanSpace ℝ (Fin n)) :
    rieszHessianLpL hn v w 2 (by norm_num) (by norm_num) =
      Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) :=
  ((eq_rieszHessianLpL_iff hn v w (by norm_num) (by norm_num) _).2
    fun _ ↦ EventuallyEq.rfl).symm

/-- Distributional Poisson pairing for `rieszHessianLpL` against complex Schwartz test functions:
for every `f ∈ Lᵖ(ℝⁿ; ℂ)` (`n ≥ 3`, `1 < p < ∞`) and `ψ ∈ 𝓢(ℝⁿ, ℂ)`,
`∫ star (Δ ψ) * (rieszHessianLpL f) = ∫ star (∂_v ∂_w ψ) * f`. -/
theorem integral_star_laplacian_mul_rieszHessianLpL (hn : 3 ≤ n)
    (v w : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, star (Δ ψ x) * rieszHessianLpL hn v w p hp hp_top f x =
      ∫ x, star (∂_{v} (∂_{w} ψ) x) * f x := by
  let q : ℝ≥0∞ := p.conjExponent
  have : ENNReal.HolderConjugate q p := (ENNReal.HolderConjugate.conjExponent hp.le).symm
  have : Fact (1 ≤ q) := ⟨le_self_add⟩
  have hstar_lp : ∀ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      MemLp (fun x ↦ star (χ x)) q volume := fun χ ↦
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (χ.memLp q)
  let L₁ : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p ((hstar_lp (Δ ψ)).toLp _)).comp
      (rieszHessianLpL hn v w p hp hp_top)
  let L₂ : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ] ℂ :=
    (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p ((hstar_lp (∂_{v} (∂_{w} ψ))).toLp _)
  have hpair : ∀ (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (h : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p ((hstar_lp χ).toLp _) h =
        ∫ x, star (χ x) * h x := fun χ h ↦ by
    rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
    exact integral_congr_ae ((hstar_lp χ).coeFn_toLp.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [← hpair (Δ ψ) (rieszHessianLpL hn v w p hp hp_top f),
    ← ContinuousLinearMap.comp_apply (f := rieszHessianLpL hn v w p hp hp_top),
    ← hpair (∂_{v} (∂_{w} ψ)) f]
  refine congrFun ((denseRange_schwartzToLpCLM hp_top).equalizer L₁.continuous L₂.continuous
    (funext fun u ↦ ?_)) f
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply, L₁, L₂, ContinuousLinearMap.comp_apply,
    hpair]
  have hleft : (∫ x, star (Δ ψ x) * rieszHessianLpL hn v w p hp hp_top (u.toLp p volume) x) =
      inner ℂ ((Δ ψ).toLp 2)
        (Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) (u.toLp 2 volume)) := by
    rw [L2.inner_def]
    refine integral_congr_ae
      ((((Δ ψ).coeFn_toLp 2 volume).and (rieszHessianLpL_toLp hn v w hp hp_top u)).mono
        fun x ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl)
  have hright : (∫ x, star (∂_{v} (∂_{w} ψ) x) * (u.toLp p volume) x) =
      inner ℂ ((∂_{v} (∂_{w} ψ)).toLp 2) (u.toLp 2 volume) := by
    rw [L2.inner_def]
    refine integral_congr_ae
      ((((∂_{v} (∂_{w} ψ)).coeFn_toLp 2 volume).and
        ((u.coeFn_toLp p volume).and (u.coeFn_toLp 2 volume))).mono
        fun x ⟨h1, h2, h3⟩ ↦ by dsimp only; rw [h1, h2, h3, RCLike.inner_apply, mul_comm]; rfl)
  rw [hleft, hright, ← ContinuousLinearMap.adjoint_inner_left, Lp.adjoint_fourierMultiplierCLM,
    star_hessianSymbolLp, ← SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM]

private def testToComplexSchwartz {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)

private lemma schwartz_lineDerivOp_ofReal {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hψ : ∀ y, ψ y = (φ y : ℂ)) (v x : EuclideanSpace ℝ (Fin n)) :
    ∂_{v} ψ x = (∂_{v} φ x : ℂ) := by
  have hd : HasFDerivAt (fun y ↦ (φ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, show (ψ : _ → ℂ) = fun y ↦ (φ y : ℂ) from
    funext hψ, hd.fderiv, ContinuousLinearMap.comp_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]; rfl

private lemma testToComplexSchwartz_lineDerivOp_lineDerivOp {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (v w x : EuclideanSpace ℝ (Fin n)) :
    ∂_{v} (∂_{w} (testToComplexSchwartz φ)) x = (∂_{v} (∂_{w} φ) x : ℂ) :=
  schwartz_lineDerivOp_ofReal (∂_{w} φ) (∂_{w} (testToComplexSchwartz φ))
    (fun y ↦ schwartz_lineDerivOp_ofReal φ (testToComplexSchwartz φ)
      (fun z ↦ HasCompactSupport.toSchwartzMap_toFun _ _ z) w y) v x

private lemma testToComplexSchwartz_laplacian {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (testToComplexSchwartz φ) x = (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ) := by
  rw [SchwartzMap.laplacian_apply,
    show (testToComplexSchwartz φ : _ → ℂ) = fun y ↦ Complex.ofRealCLM (φ y) from
      funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y]
  exact (φ.contDiff.of_le (by simp)).contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)

/-- Distributional Poisson pairing for the real part of `rieszHessianLpL` against real test
functions `φ ∈ 𝓓(Ω, ℝ)`: for every `f ∈ Lᵖ(ℝⁿ; ℂ)` (`n ≥ 3`, `1 < p < ∞`),
`∫ (Δ φ) * Re (rieszHessianLpL f) = ∫ (∂_v ∂_w φ) * Re f`. -/
theorem integral_laplacian_mul_re_rieszHessianLpL (hn : 3 ≤ n)
    (v w : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (rieszHessianLpL hn v w p hp hp_top f x).re =
      ∫ x, ∂_{v} (∂_{w} φ) x * (f x).re := by
  let φS := testToComplexSchwartz φ
  have hRe : ∀ (ψ : 𝓓(Ω, ℝ)) (h : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (g : EuclideanSpace ℝ (Fin n) → ℂ), (∀ x, g x = (ψ x : ℂ)) →
      (∫ x, star (g x) * h x).re = ∫ x, ψ x * (h x).re := fun ψ h g hg ↦ by
    have h1 : Integrable (fun x ↦ (ψ x : ℂ) * h x) volume := by
      simpa only [Complex.real_smul] using
        ψ.integrable_smul (((Lp.memLp h).locallyIntegrable hp.le).locallyIntegrableOn Ω)
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (h1.congr (Eventually.of_forall fun x ↦ by simp [hg]))]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [hg])
  have hC := congrArg Complex.re
    (integral_star_laplacian_mul_rieszHessianLpL hn v w hp hp_top f φS)
  rw [hRe (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓(Ω, ℝ) φ) _ (fun x ↦ Δ φS x)
      (fun x ↦ by rw [testToComplexSchwartz_laplacian, TestFunction.laplacianCLM_apply]),
    hRe (∂_{v} (∂_{w} φ)) f (fun x ↦ ∂_{v} (∂_{w} φS) x)
      (testToComplexSchwartz_lineDerivOp_lineDerivOp φ v w)] at hC
  simpa only [TestFunction.laplacianCLM_apply] using hC

/-- Distributional Poisson identity for `rieszHessianLpL` applied to a real-valued `Lᵖ` function
`g` (`n ≥ 3`, `1 < p < ∞`) and any real test function `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem integral_laplacian_mul_re_rieszHessianLpL_ofReal (hn : 3 ≤ n)
    (v w : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g p volume) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (rieszHessianLpL hn v w p hp hp_top
          ((Complex.ofRealCLM.comp_memLp' hg).toLp (Complex.ofRealCLM ∘ g)) x).re =
      ∫ x, ∂_{v} (∂_{w} φ) x * g x := by
  rw [integral_laplacian_mul_re_rieszHessianLpL hn v w hp hp_top _ φ]
  refine integral_congr_ae (((Complex.ofRealCLM.comp_memLp' hg).coeFn_toLp).mono fun x hx ↦ ?_)
  dsimp only; rw [hx, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]

end RieszHessianLp

/-! ### Double-divergence Poisson ball splitting in `Lᵖ` (`1 < p < ∞`) -/

section DoubleDivPoisson

private lemma rpow_sum_le_card_rpow_mul_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, f i ^ p := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image f hs
    have hsum_le : ∑ i ∈ s, f i ≤ (s.card : ℝ) * f i₀ :=
      (Finset.sum_le_sum fun i hi ↦ hmax i hi).trans_eq (by simp)
    have hpow : (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ p * f i₀ ^ p := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (hf i₀ hi₀)]
      exact Real.rpow_le_rpow (Finset.sum_nonneg hf) hsum_le (zero_le_one.trans hp)
    exact hpow.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i hi ↦ Real.rpow_nonneg (hf i hi) p) hi₀)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp [Real.zero_rpow (zero_lt_one.trans_le hp).ne']

private lemma norm_rpow_Lp_eq_integral_norm_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (g : Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖g‖ ^ p = ∫ x, ‖g x‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable g),
    ENNReal.toReal_ofReal hp_pos.le,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

private lemma weaklyHarmonicOn_sub_rieszSum_ball {n : ℕ} (hn : 3 ≤ n) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq_top : q ≠ ⊤) {x₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    {G : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lp : ∀ i j : Fin n,
      MemLp ((ball x₀ ρ).indicator (fun x ↦ (G i j x : ℂ))) q volume)
    (hu_loc : LocallyIntegrableOn u (ball x₀ ρ) volume)
    (hpois : ∀ φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ),
      (∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x) +
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ∂_{(EuclideanSpace.single i (1 : ℝ))}
            (∂_{(EuclideanSpace.single j (1 : ℝ))} φ) x * G i j x = 0) :
    let F := fun i j ↦ (hf_lp i j).toLp ((ball x₀ ρ).indicator (fun x ↦ (G i j x : ℂ)))
    let u₁Lp : Lp ℂ q (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      -∑ i : Fin n, ∑ j : Fin n,
        rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
          q hq1 hq_top (F i j)
    WeaklyHarmonicOn volume ⟨ball x₀ ρ, isOpen_ball⟩ (fun x ↦ u x - (u₁Lp x).re) := by
  intro F u₁Lp
  let T := fun i j ↦
    rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
      q hq1 hq_top
  refine weaklyHarmonicOn_iff.mpr
    ⟨hu_loc.sub (((Complex.reCLM.comp_memLp u₁Lp).locallyIntegrable hq1.le).locallyIntegrableOn _),
      fun φ ↦ ?_⟩
  have hpair_ij : ∀ i j : Fin n,
      (∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (T i j (F i j) x).re) =
        ∫ x, ∂_{(EuclideanSpace.single i (1 : ℝ))}
          (∂_{(EuclideanSpace.single j (1 : ℝ))} φ) x * G i j x := fun i j ↦ by
    rw [integral_laplacian_mul_re_rieszHessianLpL hn _ _ hq1 hq_top (F i j) φ]
    refine integral_congr_ae ((hf_lp i j).coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
    by_cases hmem : x ∈ ball x₀ ρ
    · simp [indicator_of_mem hmem]
    · let dφ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
        ∂_{(EuclideanSpace.single i (1 : ℝ))} (∂_{(EuclideanSpace.single j (1 : ℝ))} φ)
      have hd0 : dφ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hmem (dφ.tsupport_subset hm)
      simp [indicator_of_notMem hmem, dφ, hd0]
  let Δφ_tf : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) :=
    LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) φ
  have hΔ_int : ∀ g : Lp ℂ q (volume : Measure (EuclideanSpace ℝ (Fin n))),
      Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (g x).re) volume := fun g ↦ by
    simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply, Function.comp_apply,
      Complex.reCLM_apply] using
      Δφ_tf.integrable_smul
        (((Complex.reCLM.comp_memLp g).locallyIntegrable hq1.le).locallyIntegrableOn _)
  have hu₁_ae : (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (u₁Lp x).re) =ᵐ[volume]
      fun x ↦ -∑ i : Fin n, ∑ j : Fin n,
        Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (T i j (F i j) x).re := by
    have hneg : u₁Lp =ᵐ[volume] -∑ i : Fin n, ∑ j : Fin n, (T i j (F i j) :
        EuclideanSpace ℝ (Fin n) → ℂ) :=
      (Lp.coeFn_neg _).trans (EventuallyEq.neg ((Lp.coeFn_finsetSum _ _).trans
        (eventuallyEq_sum fun i _ ↦ Lp.coeFn_finsetSum _ _)))
    filter_upwards [hneg] with x hx
    rw [show (u₁Lp x).re = -∑ i : Fin n, ∑ j : Fin n, (T i j (F i j) x).re by
      rw [hx]; simp [Finset.sum_apply], mul_neg, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _)
  have hu₁_int_eq : (∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (u₁Lp x).re) =
      -∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ∂_{(EuclideanSpace.single i (1 : ℝ))}
          (∂_{(EuclideanSpace.single j (1 : ℝ))} φ) x * G i j x := by
    rw [integral_congr_ae hu₁_ae, integral_neg,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hΔ_int (T i j (F i j))]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_finsetSum _ fun j _ ↦ hΔ_int (T i j (F i j))]
    exact Finset.sum_congr rfl fun j _ ↦ hpair_ij i j
  have hu_int : Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x) volume := by
    simpa only [Δφ_tf, smul_eq_mul, TestFunction.laplacianCLM_apply] using
      Δφ_tf.integrable_smul hu_loc
  rw [show (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • (u x - (u₁Lp x).re)) =
      fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x -
        Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (u₁Lp x).re from
      funext fun x ↦ by rw [smul_eq_mul, mul_sub],
    integral_sub hu_int (hΔ_int u₁Lp), hu₁_int_eq]
  linarith [hpois φ]

/-- **Calderón–Zygmund $L^p$ splitting for double-divergence Poisson equations on balls.**
Let $n \ge 3$ and $1 < p < \infty$. There exists $C = C(n, p) > 0$ such that for every ball
$B_\rho(x_0) \subset \mathbb{R}^n$, every tensor $G_{ij} \in L^p(B_\rho(x_0))$, and every locally
integrable solution $u$ of $\Delta u + \sum_{i,j} \partial_i \partial_j G_{ij} = 0$ in
$\mathcal{D}'(B_\rho(x_0))$, there exists a global $L^p(\mathbb{R}^n)$ function $u_1$ with
$\int_{\mathbb{R}^n} |u_1|^p \le C \sum_{i,j} \int_{B_\rho(x_0)} |G_{ij}|^p$ such that $u - u_1$
is weakly harmonic on $B_\rho(x_0)$. -/
theorem exists_doubleDivPoisson_decomp_ball {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
      {G : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict (ball x₀ ρ))) →
      LocallyIntegrableOn u (ball x₀ ρ) volume →
      (∀ φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ),
        (∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x) +
          ∑ i : Fin n, ∑ j : Fin n,
            ∫ x, ∂_{(EuclideanSpace.single i (1 : ℝ))}
              (∂_{(EuclideanSpace.single j (1 : ℝ))} φ) x * G i j x = 0) →
      ∃ u₁ : EuclideanSpace ℝ (Fin n) → ℝ,
        MemLp u₁ (ENNReal.ofReal p) volume ∧
        (∫ x, |u₁ x| ^ p) ≤
          C * ∑ i : Fin n, ∑ j : Fin n, ∫ x in ball x₀ ρ, |G i j x| ^ p ∧
        WeaklyHarmonicOn volume ⟨ball x₀ ρ, isOpen_ball⟩ (fun x ↦ u x - u₁ x) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 < q := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  let T := fun i j : Fin n ↦
    rieszHessianLpL hn (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
      q hq1 hq_top
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, ‖T i j‖
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hT_le_M : ∀ i j : Fin n, ‖T i j‖ ≤ M := fun i j ↦
    le_add_of_nonneg_of_le zero_le_one <|
      (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i))
  let C : ℝ := M ^ p * ((n * n : ℕ) : ℝ) ^ p
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos hM_pos p)
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.mul_pos (by omega) (by omega)) p)
  refine ⟨C, hC_pos, fun {x₀ ρ G u} hG hu_loc hpois ↦ ?_⟩
  have hf_lp : ∀ i j : Fin n,
      MemLp ((ball x₀ ρ).indicator (fun x ↦ (G i j x : ℂ))) q volume := fun i j ↦
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
      (Complex.ofRealCLM.comp_memLp' (hG i j))
  let F := fun i j ↦ (hf_lp i j).toLp ((ball x₀ ρ).indicator (fun x ↦ (G i j x : ℂ)))
  let u₁Lp : Lp ℂ q (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    -∑ i : Fin n, ∑ j : Fin n, T i j (F i j)
  let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (u₁Lp x).re
  have hu₁_lp : MemLp u₁ q volume := Complex.reCLM.comp_memLp u₁Lp
  have hF_rpow : ∀ i j : Fin n, ‖F i j‖ ^ p = ∫ x in ball x₀ ρ, |G i j x| ^ p := fun i j ↦ by
    have hcongr : (∫ x, ‖F i j x‖ ^ p) =
        ∫ x, ‖(ball x₀ ρ).indicator (fun y ↦ (G i j y : ℂ)) x‖ ^ p :=
      integral_congr_ae ((hf_lp i j).coeFn_toLp.mono fun x hx ↦ congrArg (‖·‖ ^ p) hx)
    rw [norm_rpow_Lp_eq_integral_norm_rpow hp.le (F i j), hcongr,
      ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball x₀ ρ
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, Real.zero_rpow hp_pos.ne']
  have hu₁_norm : ‖u₁Lp‖ ≤ M * ∑ p_ij : Fin n × Fin n, ‖F p_ij.1 p_ij.2‖ :=
    calc ‖u₁Lp‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖T i j (F i j)‖ := by
          dsimp only [u₁Lp]; rw [norm_neg]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
      _ ≤ M * ∑ i : Fin n, ∑ j : Fin n, ‖F i j‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦
            (ContinuousLinearMap.le_opNorm (T i j) (F i j)).trans
              (mul_le_mul_of_nonneg_right (hT_le_M i j) (norm_nonneg _))
      _ = M * ∑ p_ij : Fin n × Fin n, ‖F p_ij.1 p_ij.2‖ := by
          rw [Fintype.sum_prod_type' (fun i j ↦ ‖F i j‖)]
  refine ⟨u₁, hu₁_lp, ?_, weaklyHarmonicOn_sub_rieszSum_ball hn hq1 hq_top hf_lp hu_loc hpois⟩
  have hre_le : (∫ x, |u₁ x| ^ p) ≤ ‖u₁Lp‖ ^ p := by
    rw [norm_rpow_Lp_eq_integral_norm_rpow hp.le u₁Lp]
    exact integral_mono
      (by simpa only [q, Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
        hu₁_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' hq_top)
      (by simpa only [q, ENNReal.toReal_ofReal hp_pos.le] using
        (Lp.memLp u₁Lp).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' hq_top)
      fun x ↦ Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm (u₁Lp x)) hp_pos.le
  have hsum_rpow : (∑ p_ij : Fin n × Fin n, ‖F p_ij.1 p_ij.2‖) ^ p ≤
      ((n * n : ℕ) : ℝ) ^ p * ∑ p_ij : Fin n × Fin n, ‖F p_ij.1 p_ij.2‖ ^ p := by
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
      rpow_sum_le_card_rpow_mul_sum_rpow (Finset.univ : Finset (Fin n × Fin n))
        (f := fun p_ij ↦ ‖F p_ij.1 p_ij.2‖) (fun _ _ ↦ norm_nonneg _) hp.le
  calc ∫ x, |u₁ x| ^ p ≤ ‖u₁Lp‖ ^ p := hre_le
    _ ≤ M ^ p * (∑ p_ij : Fin n × Fin n, ‖F p_ij.1 p_ij.2‖) ^ p := by
        rw [← Real.mul_rpow hM_pos.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hu₁_norm hp_pos.le
    _ ≤ M ^ p * (((n * n : ℕ) : ℝ) ^ p * ∑ p_ij : Fin n × Fin n, ‖F p_ij.1 p_ij.2‖ ^ p) :=
        mul_le_mul_of_nonneg_left hsum_rpow (Real.rpow_nonneg hM_pos.le _)
    _ = C * ∑ i : Fin n, ∑ j : Fin n, ∫ x in ball x₀ ρ, |G i j x| ^ p := by
        rw [Fintype.sum_prod_type' (fun i j ↦ ‖F i j‖ ^ p)]
        simp_rw [hF_rpow]; dsimp only [C]; ring

end DoubleDivPoisson

/-! ### General `Lᵖ` (`1 ≤ p < ∞`) harmonic ball and oscillation decay -/

section HarmonicLpDecay

variable {n : ℕ}

private lemma abs_add_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
  have h2 := Real.rpow_le_rpow (abs_nonneg _)
    ((abs_add_le a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|] :
      |a| + |b| ≤ 2 * max |a| |b|)) (zero_le_one.trans hp)
  rw [Real.mul_rpow (by norm_num) (le_trans (abs_nonneg a) (le_max_left _ _))] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) p))
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg a) p]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg b) p]

private lemma abs_setAverage_rpow_le_setAverage_abs_rpow {p : ℝ} (hp : 1 ≤ p)
    {y : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 < s) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f (ball y s) volume)
    (hfp : IntegrableOn (fun x ↦ |f x| ^ p) (ball y s) volume) :
    |⨍ x in ball y s, f x| ^ p ≤ ⨍ x in ball y s, |f x| ^ p := by
  have hvol_pos : 0 < volume.real (ball y s) := measureReal_ball_pos volume y hs
  have h1 : |⨍ x in ball y s, f x| ≤ ⨍ x in ball y s, |f x| := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hvol_pos)]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hvol_pos.le)
  exact (Real.rpow_le_rpow (abs_nonneg _) h1 (zero_le_one.trans hp)).trans
    ((convexOn_rpow hp).map_set_average_le
      (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn isClosed_Ici
      (measure_ball_pos volume y hs).ne' measure_ball_lt_top.ne
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hf.abs hfp)

private lemma abs_rpow_le_of_mem_ball_half {p : ℝ} (hp : 1 ≤ p)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ)
    (hv : HarmonicOnNhd v (ball x₀ ρ))
    (hint : IntegrableOn (fun z ↦ |v z| ^ p) (ball x₀ ρ) volume)
    (hx : x ∈ ball x₀ (ρ / 2)) :
    |v x| ^ p ≤ 2 ^ n * (∫ z in ball x₀ ρ, |v z| ^ p) /
      (ρ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have hsub : closedBall x (ρ / 2) ⊆ ball x₀ ρ := fun z hz ↦ by
    rw [mem_ball] at hx ⊢; rw [mem_closedBall] at hz; linarith [dist_triangle z x x₀]
  have hv_cl : HarmonicOnNhd v (closedBall x (ρ / 2)) := hv.mono hsub
  have hvol_pos : 0 < volume.real (ball x (ρ / 2)) := measureReal_ball_pos volume x (half_pos hρ)
  have hv_int : IntegrableOn v (ball x (ρ / 2)) volume :=
    (hv_cl.continuousOn.integrableOn_compact (isCompact_closedBall x (ρ / 2))).mono_set
      ball_subset_closedBall
  have havg : |v x| ^ p ≤ ⨍ z in ball x (ρ / 2), |v z| ^ p := by
    rw [show v x = ⨍ z in ball x (ρ / 2), v z by
      rw [setAverage_eq, hv_cl.setIntegral_ball_eq, smul_eq_mul, smul_eq_mul,
        inv_mul_cancel_left₀ hvol_pos.ne']]
    exact abs_setAverage_rpow_le_setAverage_abs_rpow hp (half_pos hρ) hv_int
      (hint.mono_set (ball_subset_closedBall.trans hsub))
  rw [setAverage_eq, smul_eq_mul, volume.addHaar_real_ball_of_pos x (half_pos hρ),
    finrank_euclideanSpace_fin, div_pow] at havg
  have hmono := setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (ball_subset_closedBall.trans hsub).eventuallySubset
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    measureReal_ball_pos volume 0 one_pos
  exact havg.trans ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by field_simp))

/-- **$L^p$ ball decay for weakly harmonic functions ($1 \le p < \infty$).**
If $h$ is weakly harmonic on $B_\rho(x_0) \subset \mathbb{R}^n$ with $|h|^p \in L^1(B_\rho(x_0))$,
then for every $0 < r \le \rho$,
$\int_{B_r(x_0)} |h|^p \le 2^n (r / \rho)^n \int_{B_\rho(x_0)} |h|^p$. -/
theorem setIntegral_ball_rpow_le_of_weaklyHarmonicOn {p : ℝ} (hp : 1 ≤ p)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : WeaklyHarmonicOn volume ⟨ball x₀ ρ, isOpen_ball⟩ h)
    (hh_int : IntegrableOn (fun x ↦ |h x| ^ p) (ball x₀ ρ) volume) :
    (∫ x in ball x₀ r, |h x| ^ p) ≤
      2 ^ n * (r / ρ) ^ n * ∫ x in ball x₀ ρ, |h x| ^ p := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  obtain ⟨v, hv_harm, hhv⟩ := hh.exists_harmonicOnNhd_ae_eq
  have hhv : h =ᵐ[volume.restrict (ball x₀ ρ)] v := hhv
  have hv_int : IntegrableOn (fun x ↦ |v x| ^ p) (ball x₀ ρ) volume :=
    hh_int.congr_fun_ae (hhv.mono fun x hx ↦ congrArg (|·| ^ p) hx)
  have hhv_r : h =ᵐ[volume.restrict (ball x₀ r)] v :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrρ) hhv
  rw [integral_congr_ae (hhv_r.mono fun x hx ↦ congrArg (|·| ^ p) hx),
    integral_congr_ae (hhv.mono fun x hx ↦ congrArg (|·| ^ p) hx)]
  set I : ℝ := ∫ x in ball x₀ ρ, |v x| ^ p
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    measureReal_ball_pos volume 0 one_pos
  rcases le_or_gt (2 * r) ρ with h2 | h2
  · calc ∫ x in ball x₀ r, |v x| ^ p
        ≤ ∫ _ in ball x₀ r,
            2 ^ n * I / (ρ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (integrableOn_const measure_ball_lt_top.ne)
            ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
              abs_rpow_le_of_mem_ball_half hp hρ hv_harm hv_int
                (ball_subset_ball (by linarith) hx))
      _ = 2 ^ n * (r / ρ) ^ n * I := by
          rw [setIntegral_const, smul_eq_mul, volume.addHaar_real_ball_of_pos x₀ hr,
            finrank_euclideanSpace_fin, div_pow]; field_simp
  · exact (setIntegral_mono_set hv_int (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (ball_subset_ball hrρ).eventuallySubset).trans <|
      le_mul_of_one_le_left hI (by
        rw [← mul_pow]; exact one_le_pow₀ (by rw [← mul_div_assoc, le_div_iff₀ hρ]; linarith))

private lemma setIntegral_ball_sub_average_rpow_le_of_eight_mul_le {p : ℝ} (hp : 1 ≤ p)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r ρ c : ℝ}
    (hr : 0 < r) (h8 : 8 * r ≤ ρ) (hv : HarmonicOnNhd v (ball x₀ ρ))
    (hint : IntegrableOn (fun x ↦ |v x - c| ^ p) (ball x₀ ρ) volume) :
    (∫ x in ball x₀ r, |v x - ⨍ y in ball x₀ r, v y| ^ p) ≤
      (2 ^ (n + 3) * (n : ℝ)) ^ p * 2 ^ n * (r / ρ) ^ ((n : ℝ) + p) *
        ∫ x in ball x₀ ρ, |v x - c| ^ p := by
  have hρ : 0 < ρ := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    measureReal_ball_pos volume 0 one_pos
  set I : ℝ := ∫ x in ball x₀ ρ, |v x - c| ^ p
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  set Q : ℝ := 2 ^ n * I / (ρ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
  have hQ : 0 ≤ Q := div_nonneg (mul_nonneg (by positivity) hI) (by positivity)
  let M : ℝ := Q ^ p⁻¹
  have hvc_harm : HarmonicOnNhd (fun x ↦ v x - c) (ball x₀ ρ) := hv.sub (harmonicOnNhd_const c)
  have hM_bound : ∀ x ∈ ball x₀ (ρ / 2), ‖v x - c‖ ≤ M := fun x hx ↦ by
    rw [Real.norm_eq_abs]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      (abs_rpow_le_of_mem_ball_half hp hρ hvc_harm hint hx) (inv_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp0.ne', Real.rpow_one] at hpow
  let L : ℝ := 2 ^ (n + 3) * (n : ℝ) * M * r / ρ
  have hlip : ∀ y ∈ ball x₀ r, ∀ z ∈ ball x₀ r, ‖v y - v z‖ ≤ L := fun y hy z hz ↦ by
    rw [mem_ball] at hy hz
    have hcl : ∀ w, dist w x₀ < r → closedBall w (ρ / 4) ⊆ ball x₀ ρ := fun w hw x hx ↦ by
      rw [mem_closedBall] at hx; rw [mem_ball]; linarith [dist_triangle x w x₀]
    have hop : ∀ w, dist w x₀ < r → ball w (ρ / 4) ⊆ ball x₀ (ρ / 2) := fun w hw x hx ↦ by
      rw [mem_ball] at hx ⊢; linarith [dist_triangle x w x₀]
    have hyz : dist y z < 2 * r := by linarith [dist_triangle_right y z x₀]
    have hsub := (hvc_harm.mono (hcl y hy)).norm_sub_le_of_norm_le (hvc_harm.mono (hcl z hz))
      (fun x hx ↦ hM_bound x (hx.elim (hop y hy ·) (hop z hz ·))) (by positivity)
    rw [sub_sub_sub_cancel_right, finrank_euclideanSpace_fin] at hsub
    exact hsub.trans ((by gcongr : 2 ^ n * (n : ℝ) * M * dist y z / (ρ / 4) ≤
      2 ^ n * (n : ℝ) * M * (2 * r) / (ρ / 4)).trans_eq (by dsimp only [L]; field_simp; ring))
  have hiv : IntegrableOn v (ball x₀ r) volume :=
    ((hv.mono (closedBall_subset_ball (by linarith))).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  have hdev : ∀ y ∈ ball x₀ r, |v y - ⨍ z in ball x₀ r, v z| ≤ L := fun y hy ↦ by
    have h := Convex.set_average_mem (convex_closedBall (v y) L) isClosed_closedBall
      (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
      ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hlip y hy z hz) hiv
    rwa [mem_closedBall, dist_eq_norm, norm_sub_rev, Real.norm_eq_abs] at h
  have hLp : L ^ p = (2 ^ (n + 3) * (n : ℝ)) ^ p * Q * (r / ρ) ^ p := by
    rw [show L = (2 ^ (n + 3) * (n : ℝ)) * M * (r / ρ) by dsimp only [L]; ring,
      Real.mul_rpow (by positivity) (div_nonneg hr.le hρ.le),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hQ _),
      show M ^ p = Q by dsimp only [M]; rw [← Real.rpow_mul hQ, inv_mul_cancel₀ hp0.ne',
        Real.rpow_one]]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (integrableOn_const measure_ball_lt_top.ne)
    ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
      Real.rpow_le_rpow (abs_nonneg _) (hdev x hx) hp0.le)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, volume.addHaar_real_ball_of_pos x₀ hr,
    finrank_euclideanSpace_fin, hLp, Real.rpow_add (div_pos hr hρ), Real.rpow_natCast, div_pow]
  dsimp only [Q]; field_simp

private lemma integrableOn_of_integrableOn_abs_sub_rpow {p : ℝ} (hp : 1 ≤ p)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {ρ c : ℝ}
    (hv : HarmonicOnNhd v (ball x₀ ρ))
    (hint : IntegrableOn (fun x ↦ |v x - c| ^ p) (ball x₀ ρ) volume) :
    IntegrableOn v (ball x₀ ρ) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm : AEStronglyMeasurable (fun x ↦ v x - c) (volume.restrict (ball x₀ ρ)) :=
    (hv.continuousOn.sub continuousOn_const).aestronglyMeasurable measurableSet_ball
  have hmem : MemLp (fun x ↦ v x - c) (ENNReal.ofReal p) (volume.restrict (ball x₀ ρ)) := by
    rw [← integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
    simpa only [IntegrableOn, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hint
  have : IsFiniteMeasure (volume.restrict (ball x₀ ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact ((hmem.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)).add
    (integrableOn_const (C := c) measure_ball_lt_top.ne)).congr (ae_of_all _ fun x ↦ by simp)

/-- **$L^p$ mean-subtracted oscillation decay relative to a constant ($1 \le p < \infty$).**
For every dimension $n$ and exponent $p \ge 1$, there exists $C = C(n, p) > 0$ such that for every
weakly harmonic function $h$ on $B_\rho(x_0) \subset \mathbb{R}^n$, every constant
$c \in \mathbb{R}$ with $|h - c|^p \in L^1(B_\rho(x_0))$, and every $0 < r \le \rho$,
$\int_{B_r(x_0)} |h - h_{B_r}|^p \le C (r / \rho)^{n + p} \int_{B_\rho(x_0)} |h - c|^p$. -/
theorem exists_setIntegral_ball_sub_average_rpow_le_sub_const_of_weaklyHarmonicOn
    (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {r ρ c : ℝ}, 0 < r → r ≤ ρ →
      ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ},
      WeaklyHarmonicOn volume ⟨ball x₀ ρ, isOpen_ball⟩ h →
      IntegrableOn (fun x ↦ |h x - c| ^ p) (ball x₀ ρ) volume →
      (∫ x in ball x₀ r, |h x - ⨍ y in ball x₀ r, h y| ^ p) ≤
        C * (r / ρ) ^ ((n : ℝ) + p) * ∫ x in ball x₀ ρ, |h x - c| ^ p := by
  let C₁ : ℝ := (2 ^ (n + 3) * (n : ℝ)) ^ p * 2 ^ n
  let C₂ : ℝ := 2 ^ (p + 1) * 8 ^ ((n : ℝ) + p)
  refine ⟨C₁ + C₂, by positivity, fun {x₀ r ρ c} hr hrρ {h} hh hh_int ↦ ?_⟩
  have hρ : 0 < ρ := hr.trans_le hrρ
  obtain ⟨v, hv_harm, hhv⟩ := hh.exists_harmonicOnNhd_ae_eq
  have hhv : h =ᵐ[volume.restrict (ball x₀ ρ)] v := hhv
  have hv_int : IntegrableOn (fun x ↦ |v x - c| ^ p) (ball x₀ ρ) volume :=
    hh_int.congr_fun_ae (hhv.mono fun x hx ↦ congrArg (fun t ↦ |t - c| ^ p) hx)
  have hhv_r : h =ᵐ[volume.restrict (ball x₀ r)] v :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrρ) hhv
  have havg_eq : (⨍ y in ball x₀ r, h y) = ⨍ y in ball x₀ r, v y := by
    simp only [setAverage_eq]; exact congrArg _ (integral_congr_ae hhv_r)
  rw [havg_eq,
    integral_congr_ae (hhv_r.mono fun x hx ↦ congrArg (fun t ↦ |t - _| ^ p) hx),
    integral_congr_ae (hhv.mono fun x hx ↦ congrArg (fun t ↦ |t - c| ^ p) hx)]
  set I : ℝ := ∫ x in ball x₀ ρ, |v x - c| ^ p
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases le_or_gt (8 * r) ρ with h8 | h8
  · exact (setIntegral_ball_sub_average_rpow_le_of_eight_mul_le hp hr h8 hv_harm hv_int).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (Real.rpow_nonneg (div_nonneg hr.le hρ.le) _)) hI
  · have hiv_r : IntegrableOn v (ball x₀ r) volume :=
      (integrableOn_of_integrableOn_abs_sub_rpow hp hv_harm hv_int).mono_set (ball_subset_ball hrρ)
    have hvc_int_r : IntegrableOn (fun x ↦ v x - c) (ball x₀ r) volume :=
      hiv_r.sub (integrableOn_const measure_ball_lt_top.ne)
    have hvc_rpow_r : IntegrableOn (fun x ↦ |v x - c| ^ p) (ball x₀ r) volume :=
      hv_int.mono_set (ball_subset_ball hrρ)
    have hvol_r : 0 < volume.real (ball x₀ r) := measureReal_ball_pos volume x₀ hr
    have habs_avg : |(⨍ y in ball x₀ r, v y) - c| ^ p ≤ ⨍ y in ball x₀ r, |v y - c| ^ p := by
      rw [show (⨍ y in ball x₀ r, v y) - c = ⨍ y in ball x₀ r, (v y - c) by
        rw [setAverage_eq, setAverage_eq,
          integral_sub hiv_r (integrableOn_const measure_ball_lt_top.ne),
          setIntegral_const, smul_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          inv_mul_cancel_left₀ hvol_r.ne']]
      exact abs_setAverage_rpow_le_setAverage_abs_rpow hp hr hvc_int_r hvc_rpow_r
    have hInt_r : (∫ x in ball x₀ r, |v x - ⨍ y in ball x₀ r, v y| ^ p) ≤
        2 ^ (p + 1) * ∫ x in ball x₀ r, |v x - c| ^ p := by
      calc ∫ x in ball x₀ r, |v x - ⨍ y in ball x₀ r, v y| ^ p
          ≤ ∫ x in ball x₀ r, 2 ^ p * (|v x - c| ^ p + ⨍ y in ball x₀ r, |v y - c| ^ p) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              ((hvc_rpow_r.add (integrableOn_const measure_ball_lt_top.ne)).const_mul _)
              (ae_of_all _ fun x ↦ by
                dsimp only
                rw [show v x - ⨍ y in ball x₀ r, v y =
                  (v x - c) + -((⨍ y in ball x₀ r, v y) - c) by ring]
                refine (abs_add_rpow_le hp _ _).trans ?_
                rw [abs_neg]
                exact mul_le_mul_of_nonneg_left (add_le_add le_rfl habs_avg) (by positivity))
        _ = 2 ^ (p + 1) * ∫ x in ball x₀ r, |v x - c| ^ p := by
            rw [integral_const_mul, integral_add hvc_rpow_r
              (integrableOn_const measure_ball_lt_top.ne), setIntegral_const, smul_eq_mul,
              setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hvol_r.ne',
              Real.rpow_add two_pos, Real.rpow_one]; ring
    have hmono : (∫ x in ball x₀ r, |v x - c| ^ p) ≤ I :=
      setIntegral_mono_set hv_int (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (ball_subset_ball hrρ).eventuallySubset
    have hcoeff : 2 ^ (p + 1) ≤ (C₁ + C₂) * (r / ρ) ^ ((n : ℝ) + p) := by
      have hratio : (1 : ℝ) ≤ 8 ^ ((n : ℝ) + p) * (r / ρ) ^ ((n : ℝ) + p) := by
        rw [← Real.mul_rpow (by norm_num) (div_nonneg hr.le hρ.le)]
        exact Real.one_le_rpow (by rw [← mul_div_assoc, one_le_div hρ]; linarith) (by positivity)
      have hC₂_le : C₂ * (r / ρ) ^ ((n : ℝ) + p) ≤ (C₁ + C₂) * (r / ρ) ^ ((n : ℝ) + p) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (Real.rpow_nonneg (div_nonneg hr.le hρ.le) _)
      refine (le_mul_of_one_le_right (by positivity) hratio).trans ?_
      rwa [← mul_assoc]
    exact (hInt_r.trans (mul_le_mul_of_nonneg_left hmono (by positivity))).trans
      (mul_le_mul_of_nonneg_right hcoeff hI)

/-- **$L^p$ mean-subtracted oscillation decay for weakly harmonic functions ($1 \le p < \infty$).**
For every dimension $n$ and exponent $p \ge 1$, there exists $C = C(n, p) > 0$ such that for every
weakly harmonic function $h$ on $B_\rho(x_0) \subset \mathbb{R}^n$ with $|h|^p \in L^1(B_\rho(x_0))$
and every $0 < r \le \rho$,
$\int_{B_r(x_0)} |h - h_{B_r}|^p \le C (r / \rho)^{n + p} \int_{B_\rho(x_0)} |h - h_{B_\rho}|^p$. -/
theorem exists_setIntegral_ball_sub_average_rpow_le_of_weaklyHarmonicOn
    (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {r ρ : ℝ}, 0 < r → r ≤ ρ →
      ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ},
      WeaklyHarmonicOn volume ⟨ball x₀ ρ, isOpen_ball⟩ h →
      IntegrableOn (fun x ↦ |h x| ^ p) (ball x₀ ρ) volume →
      (∫ x in ball x₀ r, |h x - ⨍ y in ball x₀ r, h y| ^ p) ≤
        C * (r / ρ) ^ ((n : ℝ) + p) *
          ∫ x in ball x₀ ρ, |h x - ⨍ y in ball x₀ ρ, h y| ^ p := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_setIntegral_ball_sub_average_rpow_le_sub_const_of_weaklyHarmonicOn n hp
  refine ⟨C, hC_pos, fun {x₀ r ρ} hr hrρ {h} hh hh_int ↦ ?_⟩
  set c : ℝ := ⨍ y in ball x₀ ρ, h y
  have hsub_int : IntegrableOn (fun x ↦ |h x - c| ^ p) (ball x₀ ρ) volume := by
    have hm : AEStronglyMeasurable (fun x ↦ |h x - c| ^ p) (volume.restrict (ball x₀ ρ)) :=
      (Real.continuous_rpow_const (zero_le_one.trans hp)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable
          (hh.locallyIntegrableOn.aestronglyMeasurable.sub aestronglyMeasurable_const))
    refine ((hh_int.add (integrableOn_const (C := |c| ^ p) measure_ball_lt_top.ne)).const_mul
      (2 ^ p)).mono' hm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), sub_eq_add_neg]
    simpa only [Pi.add_apply, abs_neg] using abs_add_rpow_le hp (h x) (-c)
  exact hC hr hrρ hh hsub_int

end HarmonicLpDecay

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The first coordinate projection `x ↦ x 0` on `ℝ³` is weakly harmonic on every open ball. -/
theorem weaklyHarmonicOn_coordZero_ball (ρ : ℝ) :
    WeaklyHarmonicOn volume ⟨ball (0 : EuclideanSpace ℝ (Fin 3)) ρ, isOpen_ball⟩
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  change WeaklyHarmonicOn volume ⟨ball 0 ρ, isOpen_ball⟩ L
  exact HarmonicOnNhd.weaklyHarmonicOn fun _ _ ↦
    ⟨L.contDiff.contDiffAt, Eventually.of_forall fun y ↦ by
      have hfderiv : fderiv ℝ (L : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ L :=
        funext fun _ ↦ L.fderiv
      rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        (by rw [hfderiv]; exact differentiableAt_const L)]
      simp⟩

private lemma setAverage_ball_coordZero_eq_zero (r : ℝ) :
    (⨍ y in ball (0 : EuclideanSpace ℝ (Fin 3)) r, y 0) = 0 := by
  have h := (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) (ball 0 r)
  rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ -y) ⁻¹' ball 0 r = ball 0 r by ext y; simp] at h
  have hneg_eq : (∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) r, (-y) 0) =
      -(∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) r, y 0) := by
    simpa only [PiLp.neg_apply] using
      integral_neg (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) r))
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
  rw [setAverage_eq, show (∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) r, y 0) = 0 by linarith,
    smul_zero]

/-- Exact `r ^ (3 + p)` oscillation scaling for the linear harmonic function `x ↦ x 0` on
`ball 0 r ⊂ ℝ³`, together with strict positivity of the unit-ball oscillation integral. -/
theorem setIntegral_ball_coordZero_sub_average_rpow {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) r,
        |x 0 - ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 3)) r, y 0| ^ p) =
      r ^ ((3 : ℝ) + p) *
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          |x 0 - ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, y 0| ^ p) ∧
    0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        |x 0 - ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, y 0| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  simp_rw [setAverage_ball_coordZero_eq_zero, sub_zero]
  constructor
  · have hpre : (fun x : EuclideanSpace ℝ (Fin 3) ↦ r • x) ⁻¹' ball 0 r = ball 0 1 := by
      ext x; simp only [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_iff_lt_one_right hr
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (f := (ball (0 : EuclideanSpace ℝ (Fin 3)) r).indicator (fun x ↦ |x 0| ^ p)) r (hR := hr.le)
    rw [finrank_euclideanSpace_fin] at hsmul
    have h_ind : ∀ x : EuclideanSpace ℝ (Fin 3),
        (ball (0 : EuclideanSpace ℝ (Fin 3)) r).indicator (fun z ↦ |z 0| ^ p) (r • x) =
          r ^ p * (ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun z ↦ |z 0| ^ p) x := by
      intro x; by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1
      · rw [indicator_of_mem (by rwa [← hpre] at hx), indicator_of_mem hx, PiLp.smul_apply,
          smul_eq_mul, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
      · rw [indicator_of_notMem (by rwa [← hpre] at hx), indicator_of_notMem hx, mul_zero]
    simp_rw [h_ind, integral_const_mul, integral_indicator measurableSet_ball] at hsmul
    have hEq := congrArg (fun t ↦ r ^ (3 : ℕ) * t) hsmul
    rw [smul_eq_mul, mul_inv_cancel_left₀ (pow_pos hr 3).ne'] at hEq
    rw [← hEq, ← mul_assoc, ← Real.rpow_natCast r 3, ← Real.rpow_add hr]; norm_num
  · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ |x 0| ^ p) :=
      (Real.continuous_rpow_const hp0.le).comp
        (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 3)).continuous)
    have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ |x 0| ^ p)
        (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) volume :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint).mpr <|
      (hcont.isOpen_support.inter isOpen_ball).measure_pos volume
        ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), ?_,
          by rw [mem_ball_zero_iff, PiLp.norm_single]; norm_num⟩
    rw [Function.mem_support, PiLp.single_apply]
    simpa using (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) p).ne'

/-- **Sharpness of the harmonic oscillation decay exponent `n + p`.**
For `n = 3`, `1 ≤ p`, and any exponent `α > 3 + p`, no constant `C` makes the oscillation decay
bound with exponent `α` hold uniformly over all `r ∈ (0, 1]` for the harmonic function `x ↦ x 0`. -/
theorem not_exists_oscillation_decay_exponent_gt {p α : ℝ} (hp : 1 ≤ p)
    (hα : (3 : ℝ) + p < α) :
    ¬ ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) r,
          |x 0 - ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 3)) r, y 0| ^ p) ≤
        C * r ^ α *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            |x 0 - ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, y 0| ^ p := by
  rintro ⟨C, hC⟩
  have hpos := (setIntegral_ball_coordZero_sub_average_rpow hp one_pos).2
  set δ : ℝ := α - ((3 : ℝ) + p)
  have hδ : 0 < δ := sub_pos.mpr hα
  have hle : ∀ r ∈ Ioc (0 : ℝ) 1, 1 ≤ C * r ^ δ := fun r hr ↦ by
    have h1 := hC r hr; rw [(setIntegral_ball_coordZero_sub_average_rpow hp hr.1).1] at h1
    have h2 : r ^ ((3 : ℝ) + p) ≤ C * r ^ α := le_of_mul_le_mul_right h1 hpos
    rw [show r ^ α = r ^ ((3 : ℝ) + p) * r ^ δ by
        rw [← Real.rpow_add hr.1]; congr 1; dsimp only [δ]; ring,
      ← mul_assoc, mul_comm C, mul_assoc] at h2
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using h2) (Real.rpow_pos_of_pos hr.1 _)
  have hlim : Tendsto (fun k : ℕ ↦ C * ((1 / ((k : ℝ) + 1)) ^ δ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hδ.ne'] using
      ((Real.continuous_rpow_const hδ.le).continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul C
  linarith [ge_of_tendsto hlim <| Eventually.of_forall fun k ↦
    hle (1 / ((k : ℝ) + 1)) ⟨by positivity,
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩]

/-- **Non-vacuity witness for the double-divergence Poisson equation.**
There exists a nonzero test function `φ₀ ∈ 𝓓(B₁(0), ℝ)` (`φ₀ 0 = 1`) such that for every
exponent `p : ℝ≥0∞`, `u = φ₀` and `G i j = if i = j then -φ₀ else 0` satisfy `G i j ∈ Lᵖ(B₁(0))`,
local integrability of `u`, and the double-divergence Poisson equation on `ball (0 : ℝ³) 1`. -/
private theorem exists_nonzero_doubleDivPoisson_witness :
    ∃ φ₀ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1, isOpen_ball⟩, ℝ),
      φ₀ 0 ≠ 0 ∧
      let G : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
        fun i j x ↦ if i = j then -φ₀ x else 0
      (∀ (p : ℝ≥0∞) (i j : Fin 3), MemLp (G i j) p
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
      LocallyIntegrableOn (φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
        (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) volume ∧
      ∀ ψ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1, isOpen_ball⟩, ℝ),
        (∫ x, Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x * φ₀ x) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, ∂_{(EuclideanSpace.single i (1 : ℝ))}
              (∂_{(EuclideanSpace.single j (1 : ℝ))} ψ) x * G i j x = 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ₀ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1, isOpen_ball⟩, ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport,
      by rw [b.tsupport_eq]; exact closedBall_subset_ball (by norm_num)⟩
  refine ⟨φ₀, ?_, fun p i j ↦ ?_, φ₀.continuous.locallyIntegrable.locallyIntegrableOn _, fun ψ ↦ ?_⟩
  · change b 0 ≠ 0
    rw [b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]; exact one_ne_zero
  · by_cases hij : i = j
    · simp only [hij, ite_true]
      exact (φ₀.continuous.neg.memLp_of_hasCompactSupport (μ := volume)
        φ₀.hasCompactSupport.neg).restrict _
    · simp only [hij, ite_false]; exact MemLp.zero
  · have hsum_ij : (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x, ∂_{(EuclideanSpace.single i (1 : ℝ))}
          (∂_{(EuclideanSpace.single j (1 : ℝ))} ψ) x * (if i = j then -φ₀ x else 0)) =
        -∑ i : Fin 3, ∫ x, ∂_{(EuclideanSpace.single i (1 : ℝ))}
          (∂_{(EuclideanSpace.single i (1 : ℝ))} ψ) x * φ₀ x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp only [ite_true, mul_neg, integral_neg]
    have hdiag_int : ∀ i : Fin 3, Integrable
        (fun x ↦ ∂_{(EuclideanSpace.single i (1 : ℝ))}
          (∂_{(EuclideanSpace.single i (1 : ℝ))} ψ) x * φ₀ x) volume := fun i ↦
      ((∂_{(EuclideanSpace.single i (1 : ℝ))}
        (∂_{(EuclideanSpace.single i (1 : ℝ))} ψ)).continuous.mul
          φ₀.continuous).integrable_of_hasCompactSupport φ₀.hasCompactSupport.mul_left
    have hlap : ∀ x : EuclideanSpace ℝ (Fin 3),
        Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x =
          ∑ i : Fin 3, ∂_{(EuclideanSpace.single i (1 : ℝ))}
            (∂_{(EuclideanSpace.single i (1 : ℝ))} ψ) x := fun x ↦ by
      rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
        (((ψ.contDiff.of_le (by simp)).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let dψ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1, isOpen_ball⟩, ℝ) :=
        ∂_{(EuclideanSpace.single i (1 : ℝ))} ψ
      rw [show EuclideanSpace.basisFun (Fin 3) ℝ i = EuclideanSpace.single i (1 : ℝ) by
          ext j; simp [PiLp.single_apply],
        show ∂_{(EuclideanSpace.single i (1 : ℝ))} (∂_{(EuclideanSpace.single i (1 : ℝ))} ψ) x =
          ∂_{(EuclideanSpace.single i (1 : ℝ))} dψ x from rfl,
        TestFunction.lineDerivOp_apply_eq_fderiv,
        show (dψ : EuclideanSpace ℝ (Fin 3) → ℝ) =
          fun y ↦ fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) y
            (EuclideanSpace.single i (1 : ℝ)) from
          funext fun y ↦ TestFunction.lineDerivOp_apply_eq_fderiv _ _ y]
    rw [hsum_ij, ← integral_finsetSum _ fun i _ ↦ hdiag_int i,
      show (fun x ↦ ∑ i : Fin 3, ∂_{(EuclideanSpace.single i (1 : ℝ))}
          (∂_{(EuclideanSpace.single i (1 : ℝ))} ψ) x * φ₀ x) =
        fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) x * φ₀ x from
        funext fun x ↦ by rw [← Finset.sum_mul, hlap x],
      add_neg_cancel]

end Witnesses

end PaperLib.PDE
