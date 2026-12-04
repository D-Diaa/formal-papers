module

public import PaperLib.Analysis.SpecialFunctions.HyperLambert.Basic
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import TauCeti.Analysis.Analytic.ExtractZeros
public import TauCeti.Analysis.Analytic.Inverse
public import TauCeti.Analysis.Complex.Conformal.Hurwitz

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Rat.Cast.Defs
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.LocalNormalForm

/-!
# Local Holomorphic Inversion, Puiseux Branches, and Analytic Deflation

This module develops the analytic inverse theory for generalized hyper-Lambert generating maps
`Complex.hyperLambertGen`:

1. **Local holomorphic inverse (`Complex.hyperLambertLocal`)**: when all parameter functions are
   analytic at `0`, `hyperLambertGen fs` is locally biholomorphic at `0` with nonzero derivative
   `hyperLambertTower fs 0`, yielding a local analytic inverse `hyperLambertLocal fs` near `0`.
2. **Classical complex Lambert $W$ and sharpness**: `Complex.lambertWComplex` specializes
   `hyperLambertLocal [id]`, satisfies $W(y) e^{W(y)} = y$ near $0$, agrees with `Real.lambertW`
   on a real neighborhood of $0$, and `not_eventuallyEq_id_hyperLambertGen_log_div` shows that
   `log (f z / z)` fails analyticity at `0` whenever `f 0 ≠ 0`.
3. **Log-exponential factorization and Puiseux branches**: algebraic `w * exp (log (g / w)) = g`
   away from zeros (`Complex.hyperLambertGen_singleton_log_div`), simple-zero holomorphic inversion
   (`Complex.exists_hyperLambertLocal_of_simple_zero`), and full $m$-branch Puiseux
   parameterization near a zero of finite multiplicity `m ≥ 1`
   (`Complex.exists_puiseux_branches_of_analyticOrderAt`).
4. **Taylor convergence, Hurwitz stability, and holomorphic deflation**: locally uniform
   convergence of Taylor partial sums on open discs
   (`Complex.tendstoLocallyUniformlyOn_taylorPartialSumAt`), Hurwitz zero-multiplicity
   correspondence (`Complex.hurwitz_taylorPartialSumAt_ball`), `dslope` deflation
   (`Complex.analyticOnNhd_dslope_sub`, `Complex.analyticOrderNatAt_dslope_sub_self`), and
   countability of fibers on connected open domains (`Complex.countable_preimage_of_analyticOnNhd`).

## Main declarations

* `Complex.hyperLambertEquiv`, `Complex.hasStrictFDerivAt_hyperLambertGen_zero`,
  `Complex.hyperLambertLocal`, `Complex.hyperLambertLocal_zero`,
  `Complex.analyticAt_hyperLambertLocal`, `Complex.hasDerivAt_hyperLambertLocal_zero`,
  `Complex.deriv_hyperLambertLocal_zero`, `Complex.eventually_hyperLambertGen_hyperLambertLocal`,
  `Complex.eventually_hyperLambertLocal_hyperLambertGen`,
  `Complex.eventually_mem_hyperLambertPreimage_hyperLambertLocal`,
  `Complex.exists_openPartialHomeomorph_hyperLambertGen`.
* `Complex.lambertWComplex`, `Complex.lambertWComplex_def`, `Complex.lambertWComplex_zero`,
  `Complex.analyticAt_lambertWComplex`, `Complex.deriv_lambertWComplex_zero`,
  `Complex.eventually_lambertWComplex_mul_exp`, `Complex.eventually_lambertWComplex_ofReal_eq`,
  `Complex.not_eventuallyEq_id_hyperLambertGen_log_div`.
* `Complex.mul_exp_log_div`, `Complex.hyperLambertGen_singleton_log_div`,
  `Complex.exists_hyperLambertLocal_of_simple_zero`,
  `Complex.exists_puiseux_branches_of_analyticOrderAt`.
* `Complex.taylorPartialSumAt`, `Complex.taylorPartialSumAt_def`,
  `Complex.taylorPartialSumAt_zero`, `Complex.differentiable_taylorPartialSumAt`,
  `Complex.analyticAt_taylorPartialSumAt`, `Complex.tendstoLocallyUniformlyOn_taylorPartialSumAt`,
  `Complex.hurwitz_taylorPartialSumAt_ball`.
* `Complex.analyticOnNhd_dslope_sub`, `Complex.eq_sub_mul_dslope_sub`,
  `Complex.analyticOrderNatAt_dslope_sub_self`, `Complex.analyticOrderNatAt_dslope_sub_of_ne`,
  `Complex.countable_preimage_of_analyticOnNhd`.
-/

public section

open Filter Finset Metric Set Topology
open scoped Nat NNReal

namespace Complex

/-! ### Local Holomorphic Inverse via Complex Inverse Function Theorem -/

/-- Continuous `ℂ`-linear equivalence induced by the nonzero derivative `hyperLambertTower fs 0`
of `hyperLambertGen fs` at the origin. -/
noncomputable def hyperLambertEquiv (fs : List (ℂ → ℂ)) : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.unitsEquivAut ℂ
    (.mk0 (hyperLambertTower fs 0) (hyperLambertTower_ne_zero fs 0))

/-- Strict Fréchet derivative of `hyperLambertGen fs` at `0` when all parameter functions are
analytic at `0`. -/
theorem hasStrictFDerivAt_hyperLambertGen_zero {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0) :
    HasStrictFDerivAt (hyperLambertGen fs) (hyperLambertEquiv fs : ℂ →L[ℂ] ℂ) 0 := by
  have hs := (analyticAt_hyperLambertGen hfs).hasStrictFDerivAt
  have hd :=
    (hasDerivAt_hyperLambertGen_zero fun f hf ↦ (hfs f hf).differentiableAt).hasFDerivAt
  have hfd : fderiv ℂ (hyperLambertGen fs) 0 = (hyperLambertEquiv fs : ℂ →L[ℂ] ℂ) := by
    rw [hd.fderiv]
    ext1
    simp [hyperLambertEquiv]
  exact hfd ▸ hs

/-- Local holomorphic inverse branch of `hyperLambertGen fs` around `0`. When every parameter
function in `fs` is analytic at `0`, `hyperLambertLocal fs` is the analytic inverse produced by
the inverse function theorem satisfying `hyperLambertLocal fs 0 = 0` and
`hyperLambertGen fs (hyperLambertLocal fs y) = y` near `0`. -/
noncomputable def hyperLambertLocal (fs : List (ℂ → ℂ)) : ℂ → ℂ := by
  classical
  exact if hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0 then
    (hasStrictFDerivAt_hyperLambertGen_zero hfs).localInverse
      (hyperLambertGen fs) (hyperLambertEquiv fs) 0
  else 0

private lemma hyperLambertLocal_eq_localInverse {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0) :
    hyperLambertLocal fs =
      (hasStrictFDerivAt_hyperLambertGen_zero hfs).localInverse
        (hyperLambertGen fs) (hyperLambertEquiv fs) 0 := by
  unfold hyperLambertLocal
  split_ifs
  rfl

/-- Every local hyper-Lambert inverse branch maps `0` to `0`. -/
@[simp, grind =]
theorem hyperLambertLocal_zero (fs : List (ℂ → ℂ)) : hyperLambertLocal fs 0 = 0 := by
  classical
  by_cases hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0
  · rw [hyperLambertLocal_eq_localInverse hfs]
    simpa [hyperLambertGen_zero] using
      (hasStrictFDerivAt_hyperLambertGen_zero hfs).localInverse_apply_image
  · unfold hyperLambertLocal
    split_ifs
    rfl

/-- Analyticity of `Complex.hyperLambertLocal` at the origin whenever all parameter functions
are analytic at `0`. -/
theorem analyticAt_hyperLambertLocal {fs : List (ℂ → ℂ)} (hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (hyperLambertLocal fs) 0 := by
  rw [hyperLambertLocal_eq_localInverse hfs]
  simpa [hyperLambertGen_zero] using
    (hasStrictFDerivAt_hyperLambertGen_zero hfs).analyticAt_localInverse
      (analyticAt_hyperLambertGen hfs)

/-- Strict Fréchet derivative of `Complex.hyperLambertLocal` at `0`. -/
private lemma hasStrictFDerivAt_hyperLambertLocal_zero {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0) :
    HasStrictFDerivAt (hyperLambertLocal fs)
      ((hyperLambertEquiv fs).symm : ℂ →L[ℂ] ℂ) 0 := by
  rw [hyperLambertLocal_eq_localInverse hfs]
  simpa [hyperLambertGen_zero] using
    (hasStrictFDerivAt_hyperLambertGen_zero hfs).to_localInverse

/-- Derivative formula for `Complex.hyperLambertLocal` at the origin:
`HasDerivAt (hyperLambertLocal fs) (hyperLambertTower fs 0)⁻¹ 0`. -/
theorem hasDerivAt_hyperLambertLocal_zero {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0) :
    HasDerivAt (hyperLambertLocal fs) (hyperLambertTower fs 0)⁻¹ 0 := by
  have hs := (hasStrictFDerivAt_hyperLambertLocal_zero hfs).hasFDerivAt.hasDerivAt
  convert hs using 1
  simp [hyperLambertEquiv]

/-- Value of the derivative of `Complex.hyperLambertLocal` at `0`. -/
theorem deriv_hyperLambertLocal_zero {fs : List (ℂ → ℂ)} (hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0) :
    deriv (hyperLambertLocal fs) 0 = (hyperLambertTower fs 0)⁻¹ :=
  (hasDerivAt_hyperLambertLocal_zero hfs).deriv

/-- Right-inverse law near `0`: `G(fs; HW_loc(fs; y)) = y` for all `y` in a neighborhood of `0`. -/
theorem eventually_hyperLambertGen_hyperLambertLocal {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0) :
    ∀ᶠ y in 𝓝 0, hyperLambertGen fs (hyperLambertLocal fs y) = y := by
  rw [hyperLambertLocal_eq_localInverse hfs]
  simpa [hyperLambertGen_zero] using
    (hasStrictFDerivAt_hyperLambertGen_zero hfs).eventually_right_inverse

/-- Left-inverse law near `0`: `HW_loc(fs; G(fs; z)) = z` for all `z` in a neighborhood of `0`. -/
theorem eventually_hyperLambertLocal_hyperLambertGen {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 0, hyperLambertLocal fs (hyperLambertGen fs z) = z := by
  rw [hyperLambertLocal_eq_localInverse hfs]
  exact (hasStrictFDerivAt_hyperLambertGen_zero hfs).eventually_left_inverse

/-- Membership in the multivalued preimage `hyperLambertPreimage fs y` near `0`. -/
theorem eventually_mem_hyperLambertPreimage_hyperLambertLocal {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0) :
    ∀ᶠ y in 𝓝 0, hyperLambertLocal fs y ∈ hyperLambertPreimage fs y := by
  simpa [mem_hyperLambertPreimage_iff] using eventually_hyperLambertGen_hyperLambertLocal hfs

/-- Local biholomorphism `OpenPartialHomeomorph ℂ ℂ` realizing `hyperLambertGen fs` inside any
prescribed neighborhood of `0`, with analytic forward and inverse charts. -/
theorem exists_openPartialHomeomorph_hyperLambertGen {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, AnalyticAt ℂ f 0) {s : Set ℂ} (hs : s ∈ 𝓝 0) :
    ∃ Θ : OpenPartialHomeomorph ℂ ℂ, ⇑Θ = hyperLambertGen fs ∧ (0 : ℂ) ∈ Θ.source ∧
      Θ.source ⊆ s ∧ AnalyticOnNhd ℂ (hyperLambertGen fs) Θ.source ∧
      AnalyticOnNhd ℂ Θ.symm Θ.target := by
  have hfd : fderiv ℂ (hyperLambertGen fs) 0 = (hyperLambertEquiv fs : ℂ →L[ℂ] ℂ) := by
    have hd :=
      (hasDerivAt_hyperLambertGen_zero fun f hf ↦ (hfs f hf).differentiableAt).hasFDerivAt
    rw [hd.fderiv]
    ext1
    simp [hyperLambertEquiv]
  exact (analyticAt_hyperLambertGen hfs).exists_openPartialHomeomorph hfd hs

/-! ### Classical Complex Lambert $W$ Specialization and Sharpness -/

/-- The principal local complex Lambert $W$ function at the origin, obtained as
`Complex.hyperLambertLocal [id]`. -/
noncomputable def lambertWComplex (y : ℂ) : ℂ :=
  hyperLambertLocal [id] y

/-- Definitional unfolding of `Complex.lambertWComplex`. -/
theorem lambertWComplex_def (y : ℂ) : lambertWComplex y = hyperLambertLocal [id] y := by
  rfl

/-- `Complex.lambertWComplex 0 = 0`. -/
@[simp, grind =]
theorem lambertWComplex_zero : lambertWComplex 0 = 0 :=
  hyperLambertLocal_zero [id]

private lemma all_analyticAt_id_zero : ∀ f ∈ ([id] : List (ℂ → ℂ)), AnalyticAt ℂ f 0 := by
  rintro f hf
  simp only [List.mem_singleton] at hf
  subst hf
  exact analyticAt_id

/-- Analyticity of `Complex.lambertWComplex` at `0`. -/
theorem analyticAt_lambertWComplex : AnalyticAt ℂ lambertWComplex 0 :=
  analyticAt_hyperLambertLocal all_analyticAt_id_zero

/-- Derivative of `Complex.lambertWComplex` at `0` equals `1`. -/
theorem deriv_lambertWComplex_zero : deriv lambertWComplex 0 = 1 := by
  have h := deriv_hyperLambertLocal_zero all_analyticAt_id_zero
  rw [show lambertWComplex = hyperLambertLocal [id] from funext lambertWComplex_def, h,
    hyperLambertTower_singleton]
  simp

/-- Defining functional equation `W(y) * exp (W(y)) = y` in a neighborhood of `0`. -/
theorem eventually_lambertWComplex_mul_exp :
    ∀ᶠ y in 𝓝 0, lambertWComplex y * Complex.exp (lambertWComplex y) = y := by
  filter_upwards [eventually_hyperLambertGen_hyperLambertLocal all_analyticAt_id_zero] with y hy
  simpa [lambertWComplex, hyperLambertGen_singleton] using hy

/-- Compatibility with `Real.lambertW`: `lambertWComplex (x : ℂ) = (Real.lambertW x : ℂ)` for
real `x` near `0`. -/
theorem eventually_lambertWComplex_ofReal_eq :
    ∀ᶠ x : ℝ in 𝓝 0, lambertWComplex (x : ℂ) = (Real.lambertW x : ℂ) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ (Real.lambertW x : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_lambertW (by linarith [Real.exp_pos (-1)]))
  have htend : Tendsto (fun x : ℝ ↦ (Real.lambertW x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [Real.lambertW_zero] using hcont.tendsto
  have hleft :=
    htend.eventually (eventually_hyperLambertLocal_hyperLambertGen all_analyticAt_id_zero)
  have hge : ∀ᶠ x : ℝ in 𝓝 0, -Real.exp (-1) ≤ x :=
    Ici_mem_nhds (neg_lt_zero.mpr (Real.exp_pos (-1)))
  filter_upwards [hleft, hge] with x hx hxe
  have hgen : hyperLambertGen [id] (Real.lambertW x : ℂ) = (x : ℂ) := by
    rw [hyperLambertGen_singleton, id_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      Real.lambertW_mul_exp hxe]
  simpa [lambertWComplex, hgen] using hx

/-- Sharpness witness for `log (f z / z)` inversion: whenever `f 0 ≠ 0`, `hyperLambertGen` at `0`
equals `0 ≠ f 0`, and in particular for `f z = z - 2`, `z ↦ Complex.log ((z - 2) / z)` is not
continuous (hence not analytic) at `0`. -/
theorem not_eventuallyEq_id_hyperLambertGen_log_div {f : ℂ → ℂ} (hf0 : f 0 ≠ 0) :
    hyperLambertGen [fun z ↦ Complex.log (f z / z)] 0 ≠ f 0 ∧
      ¬ ContinuousAt (fun z : ℂ ↦ Complex.log ((z - 2) / z)) 0 := by
  refine ⟨by simpa [hyperLambertGen_zero] using hf0.symm, fun hc ↦ ?_⟩
  have hcexp : ContinuousAt (fun z : ℂ ↦ Complex.exp (Complex.log ((z - 2) / z))) 0 :=
    Complex.continuous_exp.continuousAt.comp_of_eq hc rfl
  have hreal0 : ContinuousAt (Complex.ofReal : ℝ → ℂ) (0 : ℝ) :=
    Complex.continuous_ofReal.continuousAt
  have hexp : ContinuousAt (fun x : ℝ ↦ ‖Complex.exp (Complex.log (((x : ℂ) - 2) / x))‖) 0 :=
    continuous_norm.continuousAt.comp (hcexp.comp_of_eq hreal0 rfl)
  obtain ⟨C, hC⟩ := hexp.tendsto.isBoundedUnder_le
  have hlim : Tendsto (fun x : ℝ ↦ (2 : ℝ) / x - 1) (𝓝[>] 0) atTop :=
    (Tendsto.const_mul_atTop zero_lt_two tendsto_inv_nhdsGT_zero |>.congr fun x ↦ by
      simp [div_eq_mul_inv]).atTop_add tendsto_const_nhds
  have hgt : ∀ᶠ x : ℝ in 𝓝[>] 0,
      C < ‖Complex.exp (Complex.log (((x : ℂ) - 2) / (x : ℂ)))‖ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_atTop.mp hlim (C + 1))] with x hx hCx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hnum0 : (x : ℂ) - 2 ≠ 0 := by
      intro h
      have hre : x - 2 = 0 := by simpa using congrArg Complex.re h
      linarith [hx.2]
    rw [Complex.exp_log (div_ne_zero hnum0 hx0)]
    have hnorm : ‖((x : ℂ) - 2) / (x : ℂ)‖ = 2 / x - 1 := by
      have heq : ((x : ℂ) - 2) / (x : ℂ) = ((-(2 / x - 1) : ℝ) : ℂ) := by
        push_cast
        field_simp [hx.1.ne']
        ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg]
      · ring
      · have : 2 < 2 / x := by
          rw [lt_div_iff₀ hx.1]
          linarith [hx.2]
        linarith
    linarith [hnorm]
  obtain ⟨x, hx1, hx2⟩ := (hgt.and (hC.filter_mono nhdsWithin_le_nhds)).exists
  exact hx1.not_ge hx2

/-! ### Algebraic Log-Exp Factorization and Local Puiseux Branches -/

/-- Algebraic log-exponential identity away from zeros: when `w z ≠ 0` and `g z ≠ 0`,
`w z * Complex.exp (Complex.log (g z / w z)) = g z`. -/
theorem mul_exp_log_div {g w : ℂ → ℂ} {z : ℂ} (hw : w z ≠ 0) (hg : g z ≠ 0) :
    w z * Complex.exp (Complex.log (g z / w z)) = g z := by
  rw [Complex.exp_log (div_ne_zero hg hw), mul_div_cancel₀ _ hw]

/-- Generating-map identity for `fs = [fun w ↦ Complex.log (g w / w)]`:
whenever `z ≠ 0` and `g z ≠ 0`, `hyperLambertGen [fun w ↦ Complex.log (g w / w)] z = g z`. -/
theorem hyperLambertGen_singleton_log_div (g : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) (hg : g z ≠ 0) :
    hyperLambertGen [fun w ↦ Complex.log (g w / w)] z = g z := by
  rw [hyperLambertGen_singleton]
  exact mul_exp_log_div (w := id) hz hg

/-- Local holomorphic inversion via `hyperLambertLocal` around a simple root or simple value
point: if `f` is analytic at `z₀`, `f z₀ = y₀`, and `deriv f z₀ ≠ 0`, then `hyperLambertLocal`
on a holomorphic logarithm of `dslope (fun z ↦ f z - y₀) z₀` produces a holomorphic inverse branch
around `y₀` sending `y₀` to `z₀`. -/
theorem exists_hyperLambertLocal_of_simple_zero {f : ℂ → ℂ} {z₀ y₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hy₀ : f z₀ = y₀) (hd : deriv f z₀ ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      let z := fun y ↦ z₀ + hyperLambertLocal [h] (y - y₀)
      AnalyticAt ℂ z y₀ ∧ z y₀ = z₀ ∧ ∀ᶠ y in 𝓝 y₀, f (z y) = y := by
  let q : ℂ → ℂ := dslope (fun z ↦ f z - y₀) z₀
  have hq : AnalyticAt ℂ q z₀ := (hf.sub analyticAt_const).dslope z₀
  have hq0 : q z₀ ≠ 0 := by
    simpa [q, dslope_same] using hd
  let h : ℂ → ℂ := fun w ↦ Complex.log (q (z₀ + w) / q z₀) + Complex.log (q z₀)
  have hshift : AnalyticAt ℂ (fun w : ℂ ↦ z₀ + w) 0 := by fun_prop
  have hh : AnalyticAt ℂ h 0 := by
    have hcomp : AnalyticAt ℂ (fun w ↦ q (z₀ + w) / q z₀) 0 :=
      (hq.comp_of_eq hshift (add_zero z₀)).div_const
    refine (hcomp.clog ?_).add analyticAt_const
    simp [div_self hq0, Complex.one_mem_slitPlane]
  have hlist : ∀ g ∈ ([h] : List (ℂ → ℂ)), AnalyticAt ℂ g 0 := by
    intro g hg
    simp only [List.mem_singleton] at hg
    exact hg ▸ hh
  refine ⟨h, hh, ?_, ?_, ?_⟩
  · have hsub : AnalyticAt ℂ (fun y : ℂ ↦ y - y₀) y₀ := by fun_prop
    exact analyticAt_const.add
      ((analyticAt_hyperLambertLocal hlist).comp_of_eq hsub (sub_self y₀))
  · simp
  · have hc_shift : ContinuousAt (fun w : ℂ ↦ z₀ + w) 0 := by fun_prop
    have hq_cont : ContinuousAt (fun w : ℂ ↦ q (z₀ + w)) 0 :=
      hq.continuousAt.comp_of_eq hc_shift (add_zero z₀)
    have hq_ne : ∀ᶠ w in 𝓝 (0 : ℂ), q (z₀ + w) ≠ 0 :=
      hq_cont.eventually_ne (by simpa using hq0)
    have hgen_eq : ∀ᶠ w in 𝓝 (0 : ℂ), f (z₀ + w) - y₀ = hyperLambertGen [h] w := by
      filter_upwards [hq_ne] with w hw
      have hsl : f (z₀ + w) - y₀ = w * q (z₀ + w) := by
        simpa [q, hy₀, smul_eq_mul] using (sub_smul_dslope (fun z ↦ f z - y₀) z₀ (z₀ + w)).symm
      rw [hsl, hyperLambertGen_singleton]
      dsimp only [h]
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hw hq0), Complex.exp_log hq0,
        div_mul_cancel₀ _ hq0]
    have hc_sub : ContinuousAt (fun y : ℂ ↦ y - y₀) y₀ := by fun_prop
    have hloc_tend : Tendsto (fun y ↦ hyperLambertLocal [h] (y - y₀)) (𝓝 y₀) (𝓝 0) := by
      have hca := (analyticAt_hyperLambertLocal hlist).continuousAt.comp_of_eq
        hc_sub (sub_self y₀)
      simpa [Function.comp_def] using hca.tendsto
    have hev_gen := (show Tendsto (fun y : ℂ ↦ y - y₀) (𝓝 y₀) (𝓝 0) by
      simpa [sub_self] using hc_sub.tendsto).eventually
      (eventually_hyperLambertGen_hyperLambertLocal hlist)
    filter_upwards [hloc_tend.eventually hgen_eq, hev_gen] with y hy1 hy2
    exact sub_left_inj.mp (hy1.trans hy2)

/-- **Local Puiseux branch parameterization via `hyperLambertLocal`**: if `f` is analytic at `z₀`
and `f z - f z₀` has finite positive order `m ≥ 1` at `z₀`, then there is an analytic parameter
function `h` at `0` such that `ψ := hyperLambertLocal [h]` is analytic at `0`, fixes `0` with
nonzero derivative, satisfies `f (z₀ + ψ ζ) = f z₀ + ζ ^ m` near `0`, and for every `δ > 0`
produces `m` pairwise distinct local solutions in `ball z₀ δ` for all `y ≠ f z₀` sufficiently close
to `f z₀`. -/
theorem exists_puiseux_branches_of_analyticOrderAt {f : ℂ → ℂ} {z₀ : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z₀) (hm : 0 < m)
    (horder : analyticOrderAt (fun z ↦ f z - f z₀) z₀ = m) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      let ψ := hyperLambertLocal [h]
      AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 ≠ 0 ∧
      (∀ᶠ ζ in 𝓝 0, f (z₀ + ψ ζ) = f z₀ + ζ ^ m) ∧
      ∀ δ > 0, ∃ r > 0, ∀ y ∈ ball (f z₀) r \ {f z₀},
        ∃ roots : Fin m → ℂ,
          Function.Injective roots ∧ Function.Injective (fun i ↦ z₀ + ψ (roots i)) ∧
            ∀ i, roots i ^ m = y - f z₀ ∧
              z₀ + ψ (roots i) ∈ ball z₀ δ ∧ f (z₀ + ψ (roots i)) = y := by
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.sub analyticAt_const).analyticOrderAt_eq_natCast.mp horder
  let h : ℂ → ℂ := fun w ↦ Complex.log (g (z₀ + w) / g z₀) / m + Complex.log (g z₀) / m
  have hshift : AnalyticAt ℂ (fun w : ℂ ↦ z₀ + w) 0 := by fun_prop
  have hh : AnalyticAt ℂ h 0 := by
    have hcomp : AnalyticAt ℂ (fun w ↦ g (z₀ + w) / g z₀) 0 :=
      (hg.comp_of_eq hshift (add_zero z₀)).div_const
    refine ((hcomp.clog ?_).div_const).add analyticAt_const
    simp [div_self hg0, Complex.one_mem_slitPlane]
  have hlist : ∀ k ∈ ([h] : List (ℂ → ℂ)), AnalyticAt ℂ k 0 := by
    intro k hk
    simp only [List.mem_singleton] at hk
    exact hk ▸ hh
  let ψ := hyperLambertLocal [h]
  have hψA : AnalyticAt ℂ ψ 0 := analyticAt_hyperLambertLocal hlist
  have hψ0 : ψ 0 = 0 := hyperLambertLocal_zero [h]
  have hψd : deriv ψ 0 ≠ 0 := by
    rw [deriv_hyperLambertLocal_zero hlist]
    exact inv_ne_zero (hyperLambertTower_ne_zero [h] 0)
  have hc_shift : ContinuousAt (fun w : ℂ ↦ z₀ + w) 0 := by fun_prop
  have hg_cont : ContinuousAt (fun w : ℂ ↦ g (z₀ + w)) 0 :=
    hg.continuousAt.comp_of_eq hc_shift (add_zero z₀)
  have hg_ne : ∀ᶠ w in 𝓝 (0 : ℂ), g (z₀ + w) ≠ 0 :=
    hg_cont.eventually_ne (by simpa using hg0)
  have hfg_shift : ∀ᶠ w in 𝓝 (0 : ℂ), f (z₀ + w) - f z₀ = w ^ m * g (z₀ + w) := by
    have ht : Tendsto (fun w : ℂ ↦ z₀ + w) (𝓝 0) (𝓝 z₀) := by
      simpa using hc_shift.tendsto
    filter_upwards [ht.eventually hfg] with w hw
    simpa [smul_eq_mul] using hw
  have hpow_gen : ∀ᶠ w in 𝓝 (0 : ℂ), f (z₀ + w) - f z₀ = hyperLambertGen [h] w ^ m := by
    filter_upwards [hfg_shift, hg_ne] with w hfw hgw
    rw [hfw, hyperLambertGen_singleton, mul_pow, ← Complex.exp_nat_mul]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hmh : (m : ℂ) * h w = Complex.log (g (z₀ + w) / g z₀) + Complex.log (g z₀) := by
      dsimp only [h]
      field_simp [hmC]
    rw [hmh, Complex.exp_add, Complex.exp_log (div_ne_zero hgw hg0), Complex.exp_log hg0,
      div_mul_cancel₀ _ hg0]
  have hev_ζ : ∀ᶠ ζ in 𝓝 (0 : ℂ), f (z₀ + ψ ζ) = f z₀ + ζ ^ m := by
    have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := by
      simpa [hψ0] using hψA.continuousAt.tendsto
    filter_upwards [hψt.eventually hpow_gen,
      eventually_hyperLambertGen_hyperLambertLocal hlist] with ζ h1 h2
    rw [h2] at h1
    exact eq_add_of_sub_eq' h1
  refine ⟨h, hh, hψA, hψ0, hψd, hev_ζ, fun δ hδ ↦ ?_⟩
  have hfd_ψ : fderiv ℂ ψ 0 =
      ((ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 (deriv ψ 0) hψd) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) := by
    rw [hψA.differentiableAt.hasFDerivAt.fderiv]
    ext1
    simp
  have hs_ball : {ζ : ℂ | f (z₀ + ψ ζ) = f z₀ + ζ ^ m ∧ ‖ψ ζ‖ < δ} ∈ 𝓝 0 := by
    refine hev_ζ.and ?_
    have hcont : ContinuousAt (fun ζ ↦ ‖ψ ζ‖) 0 :=
      continuous_norm.continuousAt.comp hψA.continuousAt
    have hlt : ∀ᶠ y : ℝ in 𝓝 ‖ψ 0‖, y < δ := Iio_mem_nhds (by simpa [hψ0] using hδ)
    exact hcont.tendsto.eventually hlt
  obtain ⟨Θ, hΘcoe, h0Θ, hΘsub, -, -⟩ := hψA.exists_openPartialHomeomorph hfd_ψ hs_ball
  obtain ⟨r₁, hr₁pos, hr₁sub⟩ := Metric.isOpen_iff.mp Θ.open_source 0 h0Θ
  refine ⟨r₁ ^ m, pow_pos hr₁pos m, fun y hy ↦ ?_⟩
  set w : ℂ := y - f z₀
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hy.2
  have hwnorm : ‖w‖ < r₁ ^ m := by simpa [w, dist_eq_norm] using hy.1
  let ζ₀ : ℂ := Complex.exp (Complex.log w / m)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hζ₀_pow : ζ₀ ^ m = w := by
    dsimp only [ζ₀]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hmC, Complex.exp_log hw0]
  let ω : Fin m → ℂ := fun i ↦ ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / m)
  have hinj : Function.Injective ω := by
    intro i j hij
    have hζ₀_ne : ζ₀ ≠ 0 := Complex.exp_ne_zero _
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / m) =
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / m) :=
      mul_left_cancel₀ hζ₀_ne hij
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨k, hk⟩ := hexp_eq
    have hk_sub : 2 * Real.pi * Complex.I * (i : ℂ) / m -
        2 * Real.pi * Complex.I * (j : ℂ) / m = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hk
    have hk_eq : ((i : ℂ) - (j : ℂ)) / m = k := by
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      apply mul_left_cancel₀ h2pi
      calc 2 * Real.pi * Complex.I * (((i : ℂ) - (j : ℂ)) / m)
          = 2 * Real.pi * Complex.I * (i : ℂ) / m - 2 * Real.pi * Complex.I * (j : ℂ) / m := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk_sub
        _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
    have hZ : ((i : ℤ) - (j : ℤ)) = k * (m : ℤ) := by
      have hk_mul : (i : ℂ) - (j : ℂ) = (k : ℂ) * (m : ℂ) := (div_eq_iff hmC).mp hk_eq
      exact_mod_cast hk_mul
    have him : (i : ℤ) < m := by exact_mod_cast i.isLt
    have hjm : (j : ℤ) < m := by exact_mod_cast j.isLt
    have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg _
    have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
    have hk0 : k = 0 := by nlinarith
    rw [hk0, zero_mul, sub_eq_zero] at hZ
    exact Fin.ext (by exact_mod_cast hZ)
  have hω_pow : ∀ i, ω i ^ m = w := fun i ↦ by
    dsimp only [ω]
    rw [mul_pow, hζ₀_pow, ← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (i : ℂ) / m) =
        (i : ℕ) * (2 * Real.pi * Complex.I) := by
      field_simp [hmC]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have hω_mem : ∀ i, ω i ∈ ball 0 r₁ := fun i ↦ by
    rw [mem_ball_zero_iff]
    by_contra hge
    push Not at hge
    have hpow_le : r₁ ^ m ≤ ‖ω i‖ ^ m := pow_le_pow_left₀ hr₁pos.le hge m
    rw [← norm_pow, hω_pow i] at hpow_le
    linarith
  have hinj_sol : Function.Injective (fun i ↦ z₀ + ψ (ω i)) := by
    intro i j hij
    have hψ_eq : ψ (ω i) = ψ (ω j) := add_left_cancel hij
    have hΘ_eq : Θ (ω i) = Θ (ω j) := by simpa [hΘcoe] using hψ_eq
    exact hinj (Θ.injOn (hr₁sub (hω_mem i)) (hr₁sub (hω_mem j)) hΘ_eq)
  refine ⟨ω, hinj, hinj_sol, fun i ↦ ?_⟩
  have hΘmem := hΘsub (hr₁sub (hω_mem i))
  have hinv_eq : Θ (ω i) = ψ (ω i) := by rw [hΘcoe]
  refine ⟨hω_pow i, ?_, ?_⟩
  · simpa [mem_ball, dist_eq_norm, hinv_eq] using hΘmem.2
  · rw [hΘmem.1, hω_pow i]
    simp [w]

/-! ### Taylor Partial Sums, Hurwitz Stability, and Holomorphic Deflation -/

/-- The degree-`< N` Taylor partial sum $\sum_{n=0}^{N-1} \frac{f^{(n)}(c)}{n!} (z - c)^n$
of a complex function `f` centered at `c`. -/
noncomputable def taylorPartialSumAt (f : ℂ → ℂ) (c : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, (n ! : ℂ)⁻¹ * iteratedDeriv n f c * (z - c) ^ n

/-- Definitional unfolding of `Complex.taylorPartialSumAt`. -/
theorem taylorPartialSumAt_def (f : ℂ → ℂ) (c : ℂ) (N : ℕ) (z : ℂ) :
    taylorPartialSumAt f c N z =
      ∑ n ∈ Finset.range N, (n ! : ℂ)⁻¹ * iteratedDeriv n f c * (z - c) ^ n := by
  rfl

/-- Zero-order Taylor partial sum vanishes everywhere. -/
@[simp, grind =]
theorem taylorPartialSumAt_zero (f : ℂ → ℂ) (c z : ℂ) :
    taylorPartialSumAt f c 0 z = 0 := by
  simp [taylorPartialSumAt]

/-- Every Taylor partial sum `taylorPartialSumAt f c N` is entire. -/
theorem differentiable_taylorPartialSumAt (f : ℂ → ℂ) (c : ℂ) (N : ℕ) :
    Differentiable ℂ (taylorPartialSumAt f c N) := by
  unfold taylorPartialSumAt
  fun_prop

/-- Every Taylor partial sum `taylorPartialSumAt f c N` is analytic everywhere on `ℂ`. -/
theorem analyticAt_taylorPartialSumAt (f : ℂ → ℂ) (c : ℂ) (N : ℕ) (z : ℂ) :
    AnalyticAt ℂ (taylorPartialSumAt f c N) z :=
  (differentiable_taylorPartialSumAt f c N).analyticAt z

/-- Locally uniform convergence of Taylor partial sums `taylorPartialSumAt f c` to `f` on any
open disc `Metric.ball c R` where `f` is complex differentiable. -/
theorem tendstoLocallyUniformlyOn_taylorPartialSumAt {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) :
    TendstoLocallyUniformlyOn (taylorPartialSumAt f c) f atTop (ball c R) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKR hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  have hmax : ∃ r' : ℝ, 0 < r' ∧ r' < R ∧ K ⊆ ball c r' := by
    have hcont : ContinuousOn (fun z : ℂ ↦ dist z c) K :=
      (continuous_id.dist continuous_const).continuousOn
    obtain ⟨w, hwK, hwmax⟩ := hK.exists_isMaxOn hKne hcont
    have hwR : dist w c < R := mem_ball.mp (hKR hwK)
    obtain ⟨r', hwr', hr'R⟩ := exists_between hwR
    have hr'pos : 0 < r' := (dist_nonneg).trans_lt hwr'
    refine ⟨r', hr'pos, hr'R, fun z hz ↦ ?_⟩
    exact mem_ball.mpr ((hwmax hz).trans_lt hwr')
  obtain ⟨r', hr'pos, hr'R, hKr'⟩ := hmax
  obtain ⟨r'', hr'r'', hr''R⟩ := exists_between hr'R
  have hr''pos : 0 < r'' := hr'pos.trans hr'r''
  lift r' to ℝ≥0 using hr'pos.le
  lift r'' to ℝ≥0 using hr''pos.le
  have hsub : closedBall c (r'' : ℝ) ⊆ ball c R := closedBall_subset_ball hr''R
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f c r'') c r'' :=
    (hf.mono hsub).hasFPowerSeriesOnBall (mod_cast hr''pos)
  have hu := hp.tendstoUniformlyOn' (r' := r') (mod_cast hr'r'')
  refine (hu.mono hKr').congr ?_
  filter_upwards with N z _
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hfac := hp.factorial_smul (z - c) n
  have hcast : (n ! : ℂ) * cauchyPowerSeries f c r'' n (fun _ ↦ z - c) =
      (z - c) ^ n * iteratedDeriv n f c := by
    have hlhs : (n ! : ℂ) * cauchyPowerSeries f c r'' n (fun _ ↦ z - c) =
        n ! • cauchyPowerSeries f c r'' n (fun _ ↦ z - c) := by
      rw [nsmul_eq_mul]
    rw [hlhs, hfac, iteratedDeriv_eq_iteratedFDeriv]
    simpa [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] using
      ((iteratedFDeriv ℂ n f c).map_smul_univ (fun _ ↦ z - c) (fun _ ↦ 1))
  have hne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc cauchyPowerSeries f c r'' n (fun _ ↦ z - c)
      = (n ! : ℂ)⁻¹ * ((n ! : ℂ) * cauchyPowerSeries f c r'' n (fun _ ↦ z - c)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (n ! : ℂ)⁻¹ * ((z - c) ^ n * iteratedDeriv n f c) := by rw [hcast]
    _ = (n ! : ℂ)⁻¹ * iteratedDeriv n f c * (z - c) ^ n := by ring

/-- **Hurwitz zero stability for Taylor polynomial truncations**: if `f` is analytic on
`ball c R`, not identically `v` there, and `f z₀ = v` at `z₀ ∈ ball c R`, then every ball about
`z₀` contains a root of `taylorPartialSumAt f c N z = v` for all sufficiently large `N`, and on
small discs the total multiplicity of roots of `taylorPartialSumAt f c N - v` equals
`analyticOrderNatAt (fun w ↦ f w - v) z₀`. -/
theorem hurwitz_taylorPartialSumAt_ball {f : ℂ → ℂ} {c z₀ v : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hz₀ : z₀ ∈ ball c R) (hfz₀ : f z₀ = v)
    (hnc : ¬ ∀ z ∈ ball c R, f z = v) :
    (∀ ε > 0, ∀ᶠ N in atTop, ∃ z ∈ ball c R ∩ ball z₀ ε, taylorPartialSumAt f c N z = v) ∧
      ∃ r > 0, closedBall z₀ r ⊆ ball c R ∧
        ∀ᶠ N in atTop,
          (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (fun w ↦ taylorPartialSumAt f c N w - v) z) =
            analyticOrderNatAt (fun w ↦ f w - v) z₀ := by
  have hconv := tendstoLocallyUniformlyOn_taylorPartialSumAt hf
  have hdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ (taylorPartialSumAt f c N) (ball c R) :=
    Eventually.of_forall fun N ↦ (differentiable_taylorPartialSumAt f c N).differentiableOn
  refine ⟨fun ε hε ↦
    TauCeti.hurwitz_eventually_exists_eq isOpen_ball (convex_ball c R).isPreconnected
      hdiff hconv hz₀ hfz₀ hnc hε, ?_⟩
  have hgA : AnalyticOnNhd ℂ (fun w ↦ f w - v) (ball c R) :=
    (hf.analyticOnNhd isOpen_ball).sub analyticOnNhd_const
  have hpunct : ∀ᶠ z in 𝓝[≠] z₀, f z - v ≠ 0 := by
    refine not_frequently.mp fun hfreq ↦ hnc fun z hz ↦ ?_
    exact sub_eq_zero.mp (hgA.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball c R).isPreconnected hz₀ hfreq hz)
  obtain ⟨r, hr, hzf⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((isOpen_ball.eventually_mem hz₀).and (eventually_nhdsWithin_iff.mp hpunct))
  have hball : closedBall z₀ r ⊆ ball c R := fun z hz ↦ (hzf hz).1
  have hsphne : ∀ z ∈ sphere z₀ r, f z - v ≠ 0 := fun z hz ↦
    (hzf (sphere_subset_closedBall hz)).2 (ne_of_mem_sphere hz hr.ne')
  have hconv_sub : TendstoUniformlyOn (fun N w ↦ taylorPartialSumAt f c N w - v)
      (fun w ↦ f w - v) atTop (sphere z₀ r) := by
    have hconst : TendstoLocallyUniformlyOn (fun (_ : ℕ) (_ : ℂ) ↦ v) (fun _ ↦ v) atTop
        (ball c R) :=
      ((tendsto_const_nhds (x := v)).tendstoUniformlyOn_const (ball c R)).tendstoLocallyUniformlyOn
    have hloc := hconv.sub hconst
    exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere z₀ r)).mp (hloc.mono (sphere_subset_closedBall.trans hball))
  have hFA : ∀ᶠ N in atTop,
      AnalyticOnNhd ℂ (fun w ↦ taylorPartialSumAt f c N w - v) (closedBall z₀ r) :=
    Eventually.of_forall fun N ↦
      (((differentiable_taylorPartialSumAt f c N).differentiableOn.analyticOnNhd isOpen_univ).sub
        analyticOnNhd_const).mono (subset_univ _)
  have hcount := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
    (hgA.mono hball) hFA hconv_sub hsphne
  have hsum_eq : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (fun w ↦ f w - v) z) =
      analyticOrderNatAt (fun w ↦ f w - v) z₀ := by
    let g := fun w ↦ f w - v
    have hzero : ∀ z ∈ ball z₀ r, z ≠ z₀ → analyticOrderNatAt g z = 0 := by
      intro z hz hzne
      have hfne : g z ≠ 0 := (hzf (ball_subset_closedBall hz)).2 hzne
      have hzero_ord : analyticOrderAt g z = 0 :=
        (hgA z (hball (ball_subset_closedBall hz))).analyticOrderAt_eq_zero.2 hfne
      simp [analyticOrderNatAt, hzero_ord]
    rw [finsum_eq_single (fun z ↦ ∑ᶠ (_ : z ∈ ball z₀ r), analyticOrderNatAt g z) z₀]
    · simp [g, mem_ball_self hr]
    · intro z hzne
      by_cases hzb : z ∈ ball z₀ r
      · simp [hzb, hzero z hzb hzne]
      · simp [hzb]
  refine ⟨r, hr, hball, hcount.mono fun N hN ↦ hN.trans hsum_eq⟩

/-! ### Holomorphic Deflation and Countability of Fibers -/

/-- Deflating `f - v` at `z₀` via `dslope (fun z ↦ f z - v) z₀` preserves analyticity on `U`. -/
theorem analyticOnNhd_dslope_sub {f : ℂ → ℂ} {U : Set ℂ} {v z₀ : ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (dslope (fun z ↦ f z - v) z₀) U :=
  fun z hz ↦ ((hf z hz).sub analyticAt_const).dslope z₀

/-- Deflation factorization identity when `f z₀ = v`:
`f z - v = (z - z₀) * dslope (fun w ↦ f w - v) z₀ z`. -/
theorem eq_sub_mul_dslope_sub {f : ℂ → ℂ} {v z₀ z : ℂ} (hz₀ : f z₀ = v) :
    f z - v = (z - z₀) * dslope (fun w ↦ f w - v) z₀ z := by
  have h := sub_smul_dslope (fun w ↦ f w - v) z₀ z
  simpa [hz₀, smul_eq_mul] using h.symm

/-- At the deflated point `z₀` where `f z₀ = v` and `f - v` has finite positive order, `dslope`
decreases `analyticOrderNatAt` by `1`. -/
theorem analyticOrderNatAt_dslope_sub_self {f : ℂ → ℂ} {v z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hz₀ : f z₀ = v)
    (hfin : analyticOrderAt (fun z ↦ f z - v) z₀ ≠ ⊤) :
    analyticOrderNatAt (dslope (fun z ↦ f z - v) z₀) z₀ + 1 =
      analyticOrderNatAt (fun z ↦ f z - v) z₀ := by
  have hfsub : AnalyticAt ℂ (fun z ↦ f z - v) z₀ := hf.sub analyticAt_const
  have hadd := hfsub.analyticOrderAt_dslope_add_one (by simp [hz₀])
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  have hm' : analyticOrderAt (dslope (fun z ↦ f z - v) z₀) z₀ + 1 = m := by
    rw [hadd, ← hm]
  have hd_fin : analyticOrderAt (dslope (fun z ↦ f z - v) z₀) z₀ ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hadd
    exact hfin hadd.symm
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hd_fin
  have hmk : (k : ℕ∞) + 1 = m := by
    rw [hk, ← hm']
  have hk_nat : k + 1 = m := by exact_mod_cast hmk
  simp only [analyticOrderNatAt, ← hm, ← hk, ENat.toNat_natCast]
  exact hk_nat

/-- Away from `z₀`, deflating `f - v` at `z₀` preserves `analyticOrderNatAt`. -/
theorem analyticOrderNatAt_dslope_sub_of_ne {f : ℂ → ℂ} {v z₀ z : ℂ}
    (hf : AnalyticAt ℂ f z) (hz₀ : f z₀ = v) (hne : z ≠ z₀) :
    analyticOrderNatAt (dslope (fun w ↦ f w - v) z₀) z =
      analyticOrderNatAt (fun w ↦ f w - v) z := by
  have hev : dslope (fun w ↦ f w - v) z₀ =ᶠ[𝓝 z] fun w ↦ (w - z₀)⁻¹ * (f w - v) := by
    filter_upwards [eventually_ne_nhds hne] with w hw
    rw [dslope_of_ne _ hw, slope_def_field, hz₀, sub_self, sub_zero, div_eq_inv_mul]
  have hord := analyticOrderAt_congr hev
  have hinv : analyticOrderAt (fun w ↦ (w - z₀)⁻¹) z = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (inv_ne_zero (sub_ne_zero.mpr hne)))
  have hinvA : AnalyticAt ℂ (fun w ↦ (w - z₀)⁻¹) z :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hne)
  have hfsub : AnalyticAt ℂ (fun w ↦ f w - v) z := hf.sub analyticAt_const
  have hmul : analyticOrderAt ((fun w ↦ (w - z₀)⁻¹) * (fun w ↦ f w - v)) z =
      analyticOrderAt (fun w ↦ (w - z₀)⁻¹) z + analyticOrderAt (fun w ↦ f w - v) z :=
    analyticOrderAt_mul hinvA hfsub
  have hord' : analyticOrderAt (dslope (fun w ↦ f w - v) z₀) z =
      analyticOrderAt (fun w ↦ f w - v) z := by
    rw [hord, show (fun w ↦ (w - z₀)⁻¹ * (f w - v)) =
      (fun w ↦ (w - z₀)⁻¹) * (fun w ↦ f w - v) from rfl, hmul, hinv, zero_add]
  simp only [analyticOrderNatAt, hord']

/-- On any open connected domain `U ⊆ ℂ`, the level set `{z ∈ U | f z = v}` of an analytic
function not identically equal to `v` is at most countable. -/
theorem countable_preimage_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ} {v : ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U)
    {w : ℂ} (hw : w ∈ U) (hfw : f w ≠ v) :
    {z ∈ U | f z = v}.Countable := by
  let ballOf : ℚ × ℚ × ℚ → Set ℂ := fun t ↦
    closedBall ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I) (t.2.2 : ℝ)
  let S : Set (ℚ × ℚ × ℚ) := {t | 0 < t.2.2 ∧ ballOf t ⊆ U}
  have hS_cnt : S.Countable := Set.to_countable S
  have hcov : {z ∈ U | f z = v} ⊆ ⋃ t ∈ S, {z ∈ ballOf t | f z - v = 0} := by
    intro z hz
    obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.mp hUo z hz.1
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - δ / 8 < z.re by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show z.im - δ / 8 < z.im by linarith)
    let c : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
    have hzc : dist z c < δ / 4 := by
      rw [dist_eq_norm]
      have hre : |z.re - p| < δ / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have him : |z.im - q| < δ / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      calc ‖z - c‖ ≤ |(z - c).re| + |(z - c).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |z.re - p| + |z.im - q| := by simp [c]
        _ < δ / 8 + δ / 8 := add_lt_add hre him
        _ = δ / 4 := by ring
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
    have hrpos : (0 : ℚ) < r := by
      have : (0 : ℝ) < r := by linarith
      exact_mod_cast this
    have hc_sub : ballOf (p, q, r) ⊆ U := by
      intro u hu
      apply hδU
      have hdu : dist u c ≤ r := by simpa [ballOf, c, mem_closedBall] using hu
      have hdz : dist u z < δ := by
        calc dist u z ≤ dist u c + dist z c := dist_triangle_right u z c
          _ < (r : ℝ) + δ / 4 := add_lt_add_of_le_of_lt hdu hzc
          _ < δ / 2 + δ / 4 := by linarith [hr2]
          _ < δ := by linarith
      exact mem_ball.mpr hdz
    have htS : (p, q, r) ∈ S := ⟨hrpos, hc_sub⟩
    have hz_ball : z ∈ ballOf (p, q, r) := by
      simpa [ballOf, c, mem_closedBall] using hzc.le.trans hr1.le
    exact mem_biUnion htS ⟨hz_ball, sub_eq_zero.mpr hz.2⟩
  refine (hS_cnt.biUnion fun t ht ↦ ?_).mono hcov
  have hfsub : AnalyticOnNhd ℂ (fun z ↦ f z - v) U := hf.sub analyticOnNhd_const
  exact (AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hfsub hUc hw
    (sub_ne_zero.mpr hfw) (isCompact_closedBall _ _) ht.2).countable

end Complex
