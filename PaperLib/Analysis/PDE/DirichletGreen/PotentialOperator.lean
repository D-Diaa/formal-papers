module

public import PaperLib.Analysis.PDE.DirichletGreen.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Newtonian Ball Integrals and Bounded Green Potential Operators

For dimensions `3 ≤ n` and any bounded open subset `U ⊆ EuclideanSpace ℝ (Fin n)`, this module
establishes quantitative `L¹` bounds on `PaperLib.PDE.dirichletGreenKernel` and constructs the
bounded positive linear Green potential operator `H_U : L^∞(U) →L[ℝ] L^∞(U)` without assuming any
boundary regularity of `U`:

* **Exact radial Newtonian ball integral**: for `3 ≤ n`, `x : EuclideanSpace ℝ (Fin n)`, and
  `0 ≤ R`, `y ↦ newtonianKernel n (x - y)` is integrable on `ball x R` with exact integral
  `R ^ 2 / (2 * (n - 2))`.
* **Green diameter constant and uniform `L¹` kernel bound**: with
  `greenDiamConst n U = (diam U) ^ 2 / (2 * (n - 2))`, `dirichletGreenKernel n U x` is integrable
  on `U` and on `EuclideanSpace ℝ (Fin n)` with
  `0 ≤ ∫ y in U, dirichletGreenKernel n U x y ≤ greenDiamConst n U`.
* **Bounded positive `L^∞(U)` Green potential operator**: for `f ∈ Lp ℝ ⊤ (volume.restrict U)`,
  `dirichletGreenPotential n U f x = ∫ y in U, dirichletGreenKernel n U x y * f y` is Borel
  measurable, vanishes outside `U`, and satisfies
  `|dirichletGreenPotential n U f x| ≤ greenDiamConst n U * ‖f‖`; passing to `L^∞(U)` equivalence
  classes yields a positive monotone continuous linear operator `dirichletGreenCLM` of operator
  norm at most `greenDiamConst n U`.
* **Right-inversion on `𝓓(U, ℝ)` and unit-ball strict norm positivity**: `dirichletGreenCLM`
  inverts `-Δ` on smooth compactly supported test functions on `U`, maps nonnegative sources
  strictly positive near `0` in `ball 0 1` to potentials strictly positive near `0`, and satisfies
  `0 < ‖dirichletGreenCLM n (ball 0 1) ... 1‖` for the unit-ball torsion potential.

## Main definitions

* `PaperLib.PDE.greenDiamConst`: Green diameter constant
  `l_0(n, U) = (diam U) ^ 2 / (2 * (n - 2))`.
* `PaperLib.PDE.dirichletGreenPotential`: pointwise Green potential `(𝒢_U f)(x)` on `ℝⁿ`.
* `PaperLib.PDE.dirichletGreenCLM`: bounded positive continuous linear Green potential operator on
  `Lp ℝ ⊤ (volume.restrict U)`.
* `PaperLib.PDE.testFunctionToLp`, `PaperLib.PDE.negLaplacianTestFunctionToLp`: canonical `L^∞(U)`
  classes of `φ ∈ 𝓓(U, ℝ)` and `-Δ φ`.

## Main results

* `PaperLib.PDE.integrableOn_newtonianKernel_sub_ball`,
  `PaperLib.PDE.setIntegral_newtonianKernel_sub_ball`: integrability and exact radial ball integral
  `R ^ 2 / (2 * (n - 2))` of `newtonianKernel` (`3 ≤ n`).
* `PaperLib.PDE.greenDiamConst_nonneg`, `PaperLib.PDE.greenDiamConst_pos`,
  `PaperLib.PDE.greenDiamConst_mono`, `PaperLib.PDE.greenDiamConst_ball`,
  `PaperLib.PDE.greenDiamConst_unitBall`: positivity, monotonicity, and ball values of
  `greenDiamConst`.
* `PaperLib.PDE.integrableOn_dirichletGreenKernel`, `PaperLib.PDE.integrable_dirichletGreenKernel`,
  `PaperLib.PDE.setIntegral_dirichletGreenKernel_eq_integral`,
  `PaperLib.PDE.integral_dirichletGreenKernel_nonneg`,
  `PaperLib.PDE.setIntegral_dirichletGreenKernel_le_greenDiamConst`,
  `PaperLib.PDE.integral_dirichletGreenKernel_le_greenDiamConst`: `L¹` integrability and uniform
  diameter bound for `dirichletGreenKernel`.
* `PaperLib.PDE.integrableOn_dirichletGreenKernel_mul_lp`,
  `PaperLib.PDE.dirichletGreenPotential_eq_setIntegral_of_ae_eq`,
  `PaperLib.PDE.dirichletGreenPotential_of_notMem`,
  `PaperLib.PDE.measurable_dirichletGreenPotential`,
  `PaperLib.PDE.abs_dirichletGreenPotential_le`, `PaperLib.PDE.dirichletGreenPotential_nonneg`,
  `PaperLib.PDE.dirichletGreenPotential_mono`: pointwise properties of `dirichletGreenPotential`.
* `PaperLib.PDE.dirichletGreenCLM_apply`, `PaperLib.PDE.dirichletGreenCLM_coeFn_ae`,
  `PaperLib.PDE.norm_dirichletGreenCLM_apply_le`, `PaperLib.PDE.norm_dirichletGreenCLM_le`,
  `PaperLib.PDE.dirichletGreenCLM_nonneg`, `PaperLib.PDE.dirichletGreenCLM_mono`,
  `PaperLib.PDE.abs_dirichletGreenCLM_le`: operator norm bound, positivity, and monotonicity of
  `dirichletGreenCLM`.
* `PaperLib.PDE.dirichletGreenPotential_neg_laplacian_testFunction`,
  `PaperLib.PDE.dirichletGreenCLM_neg_laplacian_testFunction`,
  `PaperLib.PDE.dirichletGreenCLM_unitBall_neg_laplacian_testFunction`: right-inversion of `-Δ` on
  `𝓓(U, ℝ)`.
* `PaperLib.PDE.exists_ball_le_dirichletGreenPotential_unitBall`,
  `PaperLib.PDE.norm_dirichletGreenCLM_unitBall_const_one_pos`: strict local positivity near `0` and
  strict `L^∞` norm positivity of the unit-ball torsion potential.

## References

* David Gilbarg and Neil S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed. (reprint), Classics in Mathematics, Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
* D. H. Armitage and Stephen J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, `doi:10.1007/978-1-4471-0233-5`.
* Michael Grüter and Kjell-Ove Widman, *The Green function for uniformly elliptic equations*,
  Manuscripta Mathematica **37** (1982), 303–342, `doi:10.1007/bf01166225`.
* Masatoshi Fukushima, *Dirichlet Spaces and Strong Markov Processes*, Transactions of the
  American Mathematical Society **162** (1971), 185–224, `doi:10.1090/s0002-9947-1971-0295435-0`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions RealInnerProductSpace

/-! ### Exact Radial Newtonian Ball Integral -/

section NewtonianBallIntegral

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  apply Module.nontrivial_of_finrank_pos (R := ℝ)
  rwa [finrank_euclideanSpace_fin]

private lemma newtonianKernel_nonneg {n : ℕ} (hn : 3 ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ TauCeti.newtonianKernel n z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact (TauCeti.newtonianKernel_pos n hn hz).le

private lemma indicator_ball_newtonianKernel_sub_eq (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (ball x R).indicator (fun y ↦ TauCeti.newtonianKernel n (x - y)) =
      fun y ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
        (TauCeti.newtonianKernel n) (x - y) := by
  ext y
  have hmem : y ∈ ball x R ↔ x - y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_zero_right, norm_sub_rev]
  by_cases hy : y ∈ ball x R
  · rw [indicator_of_mem hy, indicator_of_mem (hmem.1 hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (hmem.not.1 hy)]

private lemma pow_sub_one_mul_rpow_two_sub {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    r ^ (n - 1) * r ^ (2 - (n : ℝ)) = r := by
  rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr, Nat.cast_sub hn, Nat.cast_one,
    show (n : ℝ) - 1 + (2 - (n : ℝ)) = 1 by ring, Real.rpow_one]

/-- In dimensions `3 ≤ n`, the pole-shifted Newtonian kernel `y ↦ newtonianKernel n (x - y)` is
Lebesgue integrable on every open ball `ball x R`. -/
theorem integrableOn_newtonianKernel_sub_ball {n : ℕ} (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IntegrableOn (fun y ↦ TauCeti.newtonianKernel n (x - y)) (ball x R) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  set cₙ : ℝ := ((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hrad : IntegrableOn (fun r : ℝ ↦
      r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) • (cₙ * r ^ (2 - (n : ℝ))))
      (Ioo 0 R) := by
    rcases le_or_gt R 0 with hR | _
    · simp [Ioo_eq_empty_of_le hR]
    · have hc : Continuous (fun r : ℝ ↦ cₙ * r) := continuous_const.mul continuous_id
      refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioo
      rw [finrank_euclideanSpace_fin, smul_eq_mul, mul_left_comm,
        pow_sub_one_mul_rpow_two_sub (by omega) hr.1]
  have h0 : IntegrableOn (TauCeti.newtonianKernel n)
      (ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
    simpa only [← TauCeti.newtonianKernel_def, cₙ] using
      (MeasureTheory.integrableOn_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin n)) volume).2 hrad
  rw [← integrable_indicator_iff measurableSet_ball, indicator_ball_newtonianKernel_sub_eq]
  exact (h0.integrable_indicator measurableSet_ball).comp_sub_left x

/-- **Exact radial Newtonian ball integral.** In dimensions `3 ≤ n`, for every center
`x : EuclideanSpace ℝ (Fin n)` and radius `0 ≤ R`, the integral of
`y ↦ newtonianKernel n (x - y)` over `ball x R` equals `R ^ 2 / (2 * (n - 2))`. -/
theorem setIntegral_newtonianKernel_sub_ball {n : ℕ} (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in ball x R, TauCeti.newtonianKernel n (x - y) =
      R ^ 2 / (2 * ((n : ℝ) - 2)) := by
  rcases hR.eq_or_lt with rfl | hRpos
  · simp
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
    set ωₙ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    set cₙ : ℝ := ((n : ℝ) * ((n : ℝ) - 2) * ωₙ)⁻¹
    set g : ℝ → ℝ := (Iio R).indicator (fun r ↦ cₙ * r ^ (2 - (n : ℝ)))
    have hg_norm : ∀ z : EuclideanSpace ℝ (Fin n),
        (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
          (TauCeti.newtonianKernel n) z = g ‖z‖ := fun z ↦ by
      by_cases hz : ‖z‖ < R
      · rw [indicator_of_mem (mem_ball_zero_iff.2 hz), TauCeti.newtonianKernel_def]
        simp [g, cₙ, ωₙ, indicator_of_mem (mem_Iio.2 hz)]
      · simp [g, indicator_of_notMem (mt mem_ball_zero_iff.1 hz),
          indicator_of_notMem (mt mem_Iio.1 hz)]
    have htrans : ∫ y in ball x R, TauCeti.newtonianKernel n (x - y) =
        ∫ z : EuclideanSpace ℝ (Fin n), g ‖z‖ := by
      rw [← integral_indicator measurableSet_ball, indicator_ball_newtonianKernel_sub_eq,
        integral_sub_left_eq_self _ volume x]
      exact integral_congr_ae (ae_of_all _ hg_norm)
    have hpolar : ∫ z : EuclideanSpace ℝ (Fin n), g ‖z‖ =
        (n : ℝ) * ωₙ * ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • g r := by
      simpa only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, mul_assoc, ωₙ] using
        MeasureTheory.integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin n)) volume g
    have hrad_eq : EqOn (fun r : ℝ ↦ r ^ (n - 1) • g r)
        ((Iio R).indicator (fun r ↦ cₙ * r)) (Ioi 0) := fun r hr ↦ by
      by_cases hrR : r < R
      · simp only [g, indicator_of_mem (mem_Iio.2 hrR), smul_eq_mul]
        rw [mul_left_comm, pow_sub_one_mul_rpow_two_sub (by omega) (mem_Ioi.1 hr)]
      · simp [g, indicator_of_notMem (mt mem_Iio.1 hrR)]
    have hrad : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • g r = cₙ * (R ^ 2 / 2) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq,
        setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hRpos.le, integral_id]
      ring
    have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hω : ωₙ ≠ 0 := (TauCeti.volume_real_unitBall_pos n).ne'
    rw [htrans, hpolar, hrad]
    dsimp only [cₙ]
    field_simp

end NewtonianBallIntegral

/-! ### Green Diameter Constant -/

section DiameterConstant

/-- The Green diameter constant `l_0(n, U) = (diam U) ^ 2 / (2 * (n - 2))` governing the uniform
`L¹` bound of `dirichletGreenKernel n U` and the `L^∞` operator norm of `dirichletGreenCLM n U` in
dimensions `3 ≤ n`. -/
def greenDiamConst (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (Metric.diam U) ^ 2 / (2 * ((n : ℝ) - 2))

/-- Defining formula for `PaperLib.PDE.greenDiamConst`. -/
theorem greenDiamConst_def (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    greenDiamConst n U = (Metric.diam U) ^ 2 / (2 * ((n : ℝ) - 2)) := by
  rw [greenDiamConst]

@[simp, grind =]
theorem greenDiamConst_empty (n : ℕ) : greenDiamConst n ∅ = 0 := by
  simp [greenDiamConst_def]

/-- In dimensions `3 ≤ n`, `greenDiamConst n U` is nonnegative for every subset `U`. -/
theorem greenDiamConst_nonneg {n : ℕ} (hn : 3 ≤ n) (U : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ greenDiamConst n U := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [greenDiamConst_def]
  exact div_nonneg (sq_nonneg _) (by linarith)

/-- In dimensions `3 ≤ n`, `greenDiamConst n U` is strictly positive on every nonempty bounded open
set `U`. -/
theorem greenDiamConst_pos {n : ℕ} (hn : 3 ≤ n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hU_ne : U.Nonempty) :
    0 < greenDiamConst n U := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  obtain ⟨x, hx⟩ := hU_ne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU_open x hx
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set y : EuclideanSpace ℝ (Fin n) := x + (r / (2 * ‖v‖)) • v
  have hy_ball : y ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (by positivity)), div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne']
    linarith
  have hy_ne : y ≠ x := fun h ↦
    hv ((smul_eq_zero.1 (add_eq_left.1 h)).resolve_left (div_pos hr (by positivity)).ne')
  have hdiam : 0 < Metric.diam U := Metric.diam_pos ⟨x, hx, y, hrU hy_ball, hy_ne.symm⟩ hU_bdd
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [greenDiamConst_def]
  exact div_pos (sq_pos_of_pos hdiam) (by linarith)

/-- Monotonicity of `greenDiamConst` under set inclusion inside a bounded ambient set (`3 ≤ n`). -/
theorem greenDiamConst_mono {n : ℕ} (hn : 3 ≤ n) {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : U₁ ⊆ U₂) (hU₂_bdd : Bornology.IsBounded U₂) :
    greenDiamConst n U₁ ≤ greenDiamConst n U₂ := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [greenDiamConst_def, greenDiamConst_def]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ Metric.diam_nonneg (Metric.diam_mono hsub hU₂_bdd) 2) (by linarith)

/-- In dimensions `3 ≤ n`, the Green diameter constant of an open ball `ball x R` (`0 ≤ R`) equals
`2 * R ^ 2 / (n - 2)`. -/
theorem greenDiamConst_ball {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 ≤ R) :
    greenDiamConst n (ball x R) = 2 * R ^ 2 / ((n : ℝ) - 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  rw [greenDiamConst_def, Metric.diam_ball_eq x hR,
    show (2 * R) ^ 2 = 2 * (2 * R ^ 2) by ring, mul_div_mul_left _ _ two_ne_zero]

/-- In dimensions `3 ≤ n`, the Green diameter constant of the Euclidean open unit ball `ball 0 1`
equals `2 / (n - 2)`. -/
theorem greenDiamConst_unitBall {n : ℕ} (hn : 3 ≤ n) :
    greenDiamConst n (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = 2 / ((n : ℝ) - 2) := by
  simpa using greenDiamConst_ball hn (0 : EuclideanSpace ℝ (Fin n)) zero_le_one

end DiameterConstant

/-! ### Integrability and Uniform Diameter Bound for the Green Kernel -/

section KernelIntegralBound

/-- In dimensions `3 ≤ n`, for any bounded open set `U` and any point `x`, the function
`y ↦ dirichletGreenKernel n U x y` is Lebesgue integrable on `U`. -/
theorem integrableOn_dirichletGreenKernel {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (dirichletGreenKernel n U x) U volume := by
  by_cases hx : x ∈ U
  · have hsub : U ⊆ ball x (Metric.diam U + 1) := fun y hy ↦
      mem_ball.2 ((Metric.dist_le_diam_of_mem hU_bdd hy hx).trans_lt (lt_add_one _))
    refine ((integrableOn_newtonianKernel_sub_ball hn x (Metric.diam U + 1)).mono_set hsub).mono'
      (measurable_dirichletGreenKernel hU_open hU_bdd x).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (dirichletGreenKernel_nonneg hn hU_open hU_bdd x y)]
    exact dirichletGreenKernel_le_newtonianKernel hn hU_open hU_bdd x y
  · rw [show dirichletGreenKernel n U x = 0 from
      funext fun y ↦ dirichletGreenKernel_of_notMem_left hx y]
    exact integrableOn_zero

/-- In dimensions `3 ≤ n`, for any bounded open set `U` and any point `x`, the function
`y ↦ dirichletGreenKernel n U x y` is Lebesgue integrable on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_dirichletGreenKernel {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (dirichletGreenKernel n U x) volume := by
  have hind : U.indicator (dirichletGreenKernel n U x) = dirichletGreenKernel n U x := by
    ext y
    by_cases hy : y ∈ U
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, dirichletGreenKernel_of_notMem_right x hy]
  exact hind ▸ (integrableOn_dirichletGreenKernel hn hU_open hU_bdd x).integrable_indicator
    hU_open.measurableSet

/-- Because `dirichletGreenKernel n U x` vanishes outside `U`, its integral over `U` equals its
integral over all of `EuclideanSpace ℝ (Fin n)`. -/
theorem setIntegral_dirichletGreenKernel_eq_integral (n : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y in U, dirichletGreenKernel n U x y = ∫ y, dirichletGreenKernel n U x y := by
  rw [← integral_indicator hU_open.measurableSet]
  congr with y
  by_cases hy : y ∈ U
  · exact indicator_of_mem hy _
  · rw [indicator_of_notMem hy, dirichletGreenKernel_of_notMem_right x hy]

/-- In dimensions `3 ≤ n`, the integral of `dirichletGreenKernel n U x` over
`EuclideanSpace ℝ (Fin n)` is nonnegative for every bounded open set `U` and every `x`. -/
theorem integral_dirichletGreenKernel_nonneg {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ∫ y, dirichletGreenKernel n U x y :=
  integral_nonneg (dirichletGreenKernel_nonneg hn hU_open hU_bdd x)

/-- In dimensions `3 ≤ n`, the integral of `dirichletGreenKernel n U x` over a bounded open set `U`
is nonnegative for every `x`. -/
theorem setIntegral_dirichletGreenKernel_nonneg {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ∫ y in U, dirichletGreenKernel n U x y :=
  integral_nonneg (dirichletGreenKernel_nonneg hn hU_open hU_bdd x)

/-- **Uniform diameter bound for the Green kernel.** In dimensions `3 ≤ n`, for every bounded open
set `U ⊆ EuclideanSpace ℝ (Fin n)` and every `x`, the integral of `dirichletGreenKernel n U x` over
`U` is at most `greenDiamConst n U = (diam U) ^ 2 / (2 * (n - 2))`. -/
theorem setIntegral_dirichletGreenKernel_le_greenDiamConst {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y in U, dirichletGreenKernel n U x y ≤ greenDiamConst n U := by
  by_cases hx : x ∈ U
  · set D : ℝ := Metric.diam U
    have hD_nn : 0 ≤ D := Metric.diam_nonneg
    have hbound : ∀ ε : ℝ, 0 < ε →
        ∫ y in U, dirichletGreenKernel n U x y ≤ (D + ε) ^ 2 / (2 * ((n : ℝ) - 2)) := by
      intro ε hε
      have hsub : U ⊆ ball x (D + ε) := fun y hy ↦
        mem_ball.2 ((Metric.dist_le_diam_of_mem hU_bdd hy hx).trans_lt (lt_add_of_pos_right D hε))
      have hN_ball := integrableOn_newtonianKernel_sub_ball hn x (D + ε)
      calc ∫ y in U, dirichletGreenKernel n U x y
          ≤ ∫ y in U, TauCeti.newtonianKernel n (x - y) :=
            integral_mono (integrableOn_dirichletGreenKernel hn hU_open hU_bdd x)
              (hN_ball.mono_set hsub)
              (dirichletGreenKernel_le_newtonianKernel hn hU_open hU_bdd x)
        _ ≤ ∫ y in ball x (D + ε), TauCeti.newtonianKernel n (x - y) :=
            setIntegral_mono_set hN_ball
              (ae_of_all _ fun y ↦ newtonianKernel_nonneg hn (x - y)) hsub.eventuallySubset
        _ = (D + ε) ^ 2 / (2 * ((n : ℝ) - 2)) :=
            setIntegral_newtonianKernel_sub_ball hn x (by linarith)
    have hlim : Tendsto (fun ε : ℝ ↦ (D + ε) ^ 2 / (2 * ((n : ℝ) - 2)))
        (𝓝[>] 0) (𝓝 (greenDiamConst n U)) := by
      have hcont : Continuous (fun ε : ℝ ↦ (D + ε) ^ 2 / (2 * ((n : ℝ) - 2))) :=
        ((continuous_const.add continuous_id).pow 2).div_const _
      have h0 : (D + 0) ^ 2 / (2 * ((n : ℝ) - 2)) = greenDiamConst n U := by
        simp [greenDiamConst_def, D]
      simpa only [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦ hbound ε hε)
  · simp [dirichletGreenKernel_of_notMem_left hx, greenDiamConst_nonneg hn U]

/-- Whole-space integral form of
`PaperLib.PDE.setIntegral_dirichletGreenKernel_le_greenDiamConst`. -/
theorem integral_dirichletGreenKernel_le_greenDiamConst {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, dirichletGreenKernel n U x y ≤ greenDiamConst n U := by
  rw [← setIntegral_dirichletGreenKernel_eq_integral n hU_open x]
  exact setIntegral_dirichletGreenKernel_le_greenDiamConst hn hU_open hU_bdd x

end KernelIntegralBound

/-! ### Pointwise Green Potential and Bounded Continuous Linear `L^∞(U)` Operator -/

section PotentialOperator

private lemma lp_top_norm_le_of_ae_bound {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : Lp E ⊤ μ} {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hfC)).trans_eq (ENNReal.toReal_ofReal hC)

private lemma ae_norm_le_lp_top_norm {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  simpa only [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp f)

/-- The pointwise Dirichlet Green potential `(𝒢_U f)(x) = ∫ y in U, G_U(x, y) * f(y)` on
`EuclideanSpace ℝ (Fin n)` associated with a source `f ∈ Lp ℝ ⊤ (volume.restrict U)`. -/
def dirichletGreenPotential (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Lp ℝ ⊤ (volume.restrict U)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y in U, dirichletGreenKernel n U x y * f y

/-- Defining formula for `PaperLib.PDE.dirichletGreenPotential`. -/
theorem dirichletGreenPotential_def (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Lp ℝ ⊤ (volume.restrict U)) (x : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenPotential n U f x = ∫ y in U, dirichletGreenKernel n U x y * f y := by
  rw [dirichletGreenPotential]

/-- In dimensions `3 ≤ n`, for any bounded open set `U`, any `f ∈ Lp ℝ ⊤ (volume.restrict U)`, and
any `x`, the product `y ↦ dirichletGreenKernel n U x y * f y` is integrable on `U`. -/
theorem integrableOn_dirichletGreenKernel_mul_lp {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun y ↦ dirichletGreenKernel n U x y * f y) U volume := by
  refine ((integrableOn_dirichletGreenKernel hn hU_open hU_bdd x).mul_const ‖f‖).mono'
    (((measurable_dirichletGreenKernel hU_open hU_bdd x).mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_norm_le_lp_top_norm f] with y hy
  have hG_nn := dirichletGreenKernel_nonneg hn hU_open hU_bdd x y
  rw [norm_mul, Real.norm_of_nonneg hG_nn]
  exact mul_le_mul_of_nonneg_left hy hG_nn

/-- Independence of `dirichletGreenPotential n U f x` from the choice of almost-everywhere
representative `g` of `f` on `U`. -/
theorem dirichletGreenPotential_eq_setIntegral_of_ae_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : Lp ℝ ⊤ (volume.restrict U)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfg : (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] g)
    (x : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenPotential n U f x = ∫ y in U, dirichletGreenKernel n U x y * g y := by
  rw [dirichletGreenPotential_def]
  exact integral_congr_ae (hfg.mono fun y hy ↦ congrArg (dirichletGreenKernel n U x y * ·) hy)

@[simp, grind =]
theorem dirichletGreenPotential_of_notMem {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (f : Lp ℝ ⊤ (volume.restrict U)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ U) :
    dirichletGreenPotential n U f x = 0 := by
  simp [dirichletGreenPotential_def, hx]

@[simp, grind =]
theorem dirichletGreenPotential_zero (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenPotential n U 0 x = 0 := by
  rw [dirichletGreenPotential_eq_setIntegral_of_ae_eq (Lp.coeFn_zero ℝ ⊤ (volume.restrict U)) x]
  simp

/-- Pointwise additivity of `dirichletGreenPotential` on a bounded open set `U` (`3 ≤ n`). -/
theorem dirichletGreenPotential_add {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f g : Lp ℝ ⊤ (volume.restrict U)) (x : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenPotential n U (f + g) x =
      dirichletGreenPotential n U f x + dirichletGreenPotential n U g x := by
  rw [dirichletGreenPotential_eq_setIntegral_of_ae_eq (Lp.coeFn_add f g) x]
  simp only [Pi.add_apply, mul_add]
  exact integral_add (integrableOn_dirichletGreenKernel_mul_lp hn hU_open hU_bdd f x)
    (integrableOn_dirichletGreenKernel_mul_lp hn hU_open hU_bdd g x)

/-- Pointwise scalar homogeneity of `dirichletGreenPotential`. -/
theorem dirichletGreenPotential_smul (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (f : Lp ℝ ⊤ (volume.restrict U)) (x : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenPotential n U (c • f) x = c * dirichletGreenPotential n U f x := by
  rw [dirichletGreenPotential_eq_setIntegral_of_ae_eq (Lp.coeFn_smul c f) x,
    dirichletGreenPotential_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Borel measurability of `dirichletGreenPotential n U f` on `EuclideanSpace ℝ (Fin n)` for any
bounded open set `U`. -/
theorem measurable_dirichletGreenPotential {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) :
    Measurable (dirichletGreenPotential n U f) := by
  have hprod : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      dirichletGreenKernel n U p.1 p.2 * f p.2) :=
    (measurable_uncurry_dirichletGreenKernel hU_open hU_bdd).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact (hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)).measurable

/-- **Uniform pointwise `L^∞` bound for `dirichletGreenPotential`.** In dimensions `3 ≤ n`, for any
bounded open set `U`, any `f ∈ Lp ℝ ⊤ (volume.restrict U)`, and any `x`,
`|dirichletGreenPotential n U f x| ≤ greenDiamConst n U * ‖f‖`. -/
theorem abs_dirichletGreenPotential_le {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) (x : EuclideanSpace ℝ (Fin n)) :
    |dirichletGreenPotential n U f x| ≤ greenDiamConst n U * ‖f‖ := by
  rw [dirichletGreenPotential_def, ← Real.norm_eq_abs]
  calc ‖∫ y in U, dirichletGreenKernel n U x y * f y‖
      ≤ ∫ y in U, dirichletGreenKernel n U x y * ‖f‖ := by
        refine norm_integral_le_of_norm_le
          ((integrableOn_dirichletGreenKernel hn hU_open hU_bdd x).mul_const ‖f‖) ?_
        filter_upwards [ae_norm_le_lp_top_norm f] with y hy
        have hG_nn := dirichletGreenKernel_nonneg hn hU_open hU_bdd x y
        rw [norm_mul, Real.norm_of_nonneg hG_nn]
        exact mul_le_mul_of_nonneg_left hy hG_nn
    _ = (∫ y in U, dirichletGreenKernel n U x y) * ‖f‖ := integral_mul_const _ _
    _ ≤ greenDiamConst n U * ‖f‖ :=
        mul_le_mul_of_nonneg_right
          (setIntegral_dirichletGreenKernel_le_greenDiamConst hn hU_open hU_bdd x) (norm_nonneg f)

/-- In dimensions `3 ≤ n`, `dirichletGreenPotential n U f` belongs to
`MemLp · ⊤ (volume.restrict U)` for every bounded open set `U` and every
`f ∈ Lp ℝ ⊤ (volume.restrict U)`. -/
theorem memLp_dirichletGreenPotential {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) :
    MemLp (dirichletGreenPotential n U f) ⊤ (volume.restrict U) :=
  memLp_top_of_bound (measurable_dirichletGreenPotential hU_open hU_bdd f).aestronglyMeasurable
    (greenDiamConst n U * ‖f‖) (ae_of_all _ fun x ↦
      Real.norm_eq_abs _ ▸ abs_dirichletGreenPotential_le hn hU_open hU_bdd f x)

/-- Pointwise nonnegativity of `dirichletGreenPotential` for nonnegative
`f ∈ Lp ℝ ⊤ (volume.restrict U)` (`3 ≤ n`). -/
theorem dirichletGreenPotential_nonneg {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {f : Lp ℝ ⊤ (volume.restrict U)} (hf : 0 ≤ f) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dirichletGreenPotential n U f x := by
  rw [dirichletGreenPotential_def]
  refine integral_nonneg_of_ae (((Lp.coeFn_nonneg f).2 hf).mono fun y hy ↦ ?_)
  exact mul_nonneg (dirichletGreenKernel_nonneg hn hU_open hU_bdd x y) hy

/-- Pointwise monotonicity of `dirichletGreenPotential` on `Lp ℝ ⊤ (volume.restrict U)`
(`3 ≤ n`). -/
theorem dirichletGreenPotential_mono {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {f g : Lp ℝ ⊤ (volume.restrict U)} (hfg : f ≤ g) (x : EuclideanSpace ℝ (Fin n)) :
    dirichletGreenPotential n U f x ≤ dirichletGreenPotential n U g x := by
  have hsub : f + (g - f) = g := add_sub_cancel f g
  rw [← hsub, dirichletGreenPotential_add hn hU_open hU_bdd f (g - f) x]
  linarith [dirichletGreenPotential_nonneg hn hU_open hU_bdd (sub_nonneg.2 hfg) x]

/-- Pointwise modulus comparison
`|dirichletGreenPotential n U f x| ≤ dirichletGreenPotential n U |f| x` for `3 ≤ n`. -/
theorem abs_dirichletGreenPotential_le_abs {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) (x : EuclideanSpace ℝ (Fin n)) :
    |dirichletGreenPotential n U f x| ≤ dirichletGreenPotential n U |f| x := by
  rw [dirichletGreenPotential_def,
    dirichletGreenPotential_eq_setIntegral_of_ae_eq (Lp.coeFn_abs f) x, ← Real.norm_eq_abs]
  have hint : IntegrableOn (fun y ↦ dirichletGreenKernel n U x y * |f y|) U volume :=
    (integrableOn_dirichletGreenKernel_mul_lp hn hU_open hU_bdd |f| x).congr_fun_ae
      ((Lp.coeFn_abs f).mono fun y hy ↦ congrArg (dirichletGreenKernel n U x y * ·) hy)
  refine norm_integral_le_of_norm_le hint (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (dirichletGreenKernel_nonneg hn hU_open hU_bdd x y),
    Real.norm_eq_abs]

private def dirichletGreenToLp {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) : Lp ℝ ⊤ (volume.restrict U) :=
  (memLp_dirichletGreenPotential hn hU_open hU_bdd f).toLp (dirichletGreenPotential n U f)

private lemma dirichletGreenToLp_coeFn_ae {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) :
    (dirichletGreenToLp hn hU_open hU_bdd f : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict U] dirichletGreenPotential n U f :=
  (memLp_dirichletGreenPotential hn hU_open hU_bdd f).coeFn_toLp

private lemma norm_dirichletGreenToLp_le {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) :
    ‖dirichletGreenToLp hn hU_open hU_bdd f‖ ≤ greenDiamConst n U * ‖f‖ := by
  refine lp_top_norm_le_of_ae_bound
    (mul_nonneg (greenDiamConst_nonneg hn U) (norm_nonneg f)) ?_
  filter_upwards [dirichletGreenToLp_coeFn_ae hn hU_open hU_bdd f] with x hx
  rw [hx, Real.norm_eq_abs]
  exact abs_dirichletGreenPotential_le hn hU_open hU_bdd f x

private def dirichletGreenLinearMap (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hn : 3 ≤ n) (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) :
    Lp ℝ ⊤ (volume.restrict U) →ₗ[ℝ] Lp ℝ ⊤ (volume.restrict U) where
  toFun := dirichletGreenToLp hn hU_open hU_bdd
  map_add' f g := by
    rw [Lp.ext_iff]
    filter_upwards [dirichletGreenToLp_coeFn_ae hn hU_open hU_bdd (f + g),
      Lp.coeFn_add (dirichletGreenToLp hn hU_open hU_bdd f)
        (dirichletGreenToLp hn hU_open hU_bdd g),
      dirichletGreenToLp_coeFn_ae hn hU_open hU_bdd f,
      dirichletGreenToLp_coeFn_ae hn hU_open hU_bdd g] with x hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg, dirichletGreenPotential_add hn hU_open hU_bdd]
  map_smul' c f := by
    rw [RingHom.id_apply, Lp.ext_iff]
    filter_upwards [dirichletGreenToLp_coeFn_ae hn hU_open hU_bdd (c • f),
      Lp.coeFn_smul c (dirichletGreenToLp hn hU_open hU_bdd f),
      dirichletGreenToLp_coeFn_ae hn hU_open hU_bdd f] with x hcf hsmul hf
    rw [hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf, dirichletGreenPotential_smul]

/-- **Bounded continuous linear `L^∞(U)` Green potential operator `H_U`.** In dimensions `3 ≤ n`,
for any bounded open set `U ⊆ EuclideanSpace ℝ (Fin n)`, `dirichletGreenCLM n U hn hU_open hU_bdd`
maps each equivalence class `f ∈ Lp ℝ ⊤ (volume.restrict U)` to the `L^∞(U)` equivalence class of
`dirichletGreenPotential n U f`. -/
def dirichletGreenCLM (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hn : 3 ≤ n) (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) :
    Lp ℝ ⊤ (volume.restrict U) →L[ℝ] Lp ℝ ⊤ (volume.restrict U) :=
  (dirichletGreenLinearMap n U hn hU_open hU_bdd).mkContinuous
    (greenDiamConst n U) (norm_dirichletGreenToLp_le hn hU_open hU_bdd)

/-- Defining formula for `PaperLib.PDE.dirichletGreenCLM` applied to `f`. -/
theorem dirichletGreenCLM_apply (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hn : 3 ≤ n) (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) :
    dirichletGreenCLM n U hn hU_open hU_bdd f =
      (memLp_dirichletGreenPotential hn hU_open hU_bdd f).toLp
        (dirichletGreenPotential n U f) := by
  rfl

/-- Almost-everywhere evaluation of `dirichletGreenCLM n U hn hU_open hU_bdd f` on `U` as the
pointwise Green potential `dirichletGreenPotential n U f`. -/
theorem dirichletGreenCLM_coeFn_ae (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hn : 3 ≤ n) (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) :
    (dirichletGreenCLM n U hn hU_open hU_bdd f : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict U] dirichletGreenPotential n U f :=
  dirichletGreenToLp_coeFn_ae hn hU_open hU_bdd f

/-- Norm bound `‖H_U f‖ ≤ greenDiamConst n U * ‖f‖` on `Lp ℝ ⊤ (volume.restrict U)`. -/
theorem norm_dirichletGreenCLM_apply_le {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) :
    ‖dirichletGreenCLM n U hn hU_open hU_bdd f‖ ≤ greenDiamConst n U * ‖f‖ :=
  norm_dirichletGreenToLp_le hn hU_open hU_bdd f

/-- **Operator norm bound for `dirichletGreenCLM`.** In dimensions `3 ≤ n`, the `L^∞(U) → L^∞(U)`
operator norm of `dirichletGreenCLM n U hn hU_open hU_bdd` is bounded by
`greenDiamConst n U = (diam U) ^ 2 / (2 * (n - 2))`. -/
theorem norm_dirichletGreenCLM_le {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) :
    ‖dirichletGreenCLM n U hn hU_open hU_bdd‖ ≤ greenDiamConst n U :=
  LinearMap.mkContinuous_norm_le _ (greenDiamConst_nonneg hn U) _

/-- Positivity preservation of `dirichletGreenCLM`: `0 ≤ f` in `Lp ℝ ⊤ (volume.restrict U)` implies
`0 ≤ dirichletGreenCLM n U hn hU_open hU_bdd f`. -/
theorem dirichletGreenCLM_nonneg {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {f : Lp ℝ ⊤ (volume.restrict U)} (hf : 0 ≤ f) :
    0 ≤ dirichletGreenCLM n U hn hU_open hU_bdd f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [dirichletGreenCLM_coeFn_ae n U hn hU_open hU_bdd f] with x hx
  rw [Pi.zero_apply, hx]
  exact dirichletGreenPotential_nonneg hn hU_open hU_bdd hf x

/-- Order monotonicity of `dirichletGreenCLM` on `Lp ℝ ⊤ (volume.restrict U)`. -/
theorem dirichletGreenCLM_mono {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {f g : Lp ℝ ⊤ (volume.restrict U)} (hfg : f ≤ g) :
    dirichletGreenCLM n U hn hU_open hU_bdd f ≤ dirichletGreenCLM n U hn hU_open hU_bdd g := by
  rw [← sub_nonneg, ← map_sub]
  exact dirichletGreenCLM_nonneg hn hU_open hU_bdd (sub_nonneg.2 hfg)

/-- Lattice modulus inequality `|H_U f| ≤ H_U |f|` in `Lp ℝ ⊤ (volume.restrict U)`. -/
theorem abs_dirichletGreenCLM_le {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (f : Lp ℝ ⊤ (volume.restrict U)) :
    |dirichletGreenCLM n U hn hU_open hU_bdd f| ≤
      dirichletGreenCLM n U hn hU_open hU_bdd |f| := by
  rw [← Lp.coeFn_le]
  filter_upwards [Lp.coeFn_abs (dirichletGreenCLM n U hn hU_open hU_bdd f),
    dirichletGreenCLM_coeFn_ae n U hn hU_open hU_bdd f,
    dirichletGreenCLM_coeFn_ae n U hn hU_open hU_bdd |f|] with x habs hf hmod
  rw [habs, hf, hmod]
  exact abs_dirichletGreenPotential_le_abs hn hU_open hU_bdd f x

end PotentialOperator

/-! ### Test-Function Right-Inversion and Strict Unit-Ball Norm Positivity -/

section InversionAndPositivity

/-- Every smooth compactly supported test function `φ` on an open set `U` belongs to
`MemLp · ⊤ (volume.restrict U)`. -/
theorem memLp_top_testFunction {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (φ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    MemLp (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊤ (volume.restrict U) :=
  φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport (volume.restrict U)

/-- Canonical `L^∞(U)` equivalence class of a smooth compactly supported test function `φ` on
`U`. -/
def testFunctionToLp {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (φ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    Lp ℝ ⊤ (volume.restrict U) :=
  (memLp_top_testFunction hU_open φ).toLp φ

/-- Defining formula for `PaperLib.PDE.testFunctionToLp`. -/
theorem testFunctionToLp_def {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (φ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    testFunctionToLp hU_open φ = (memLp_top_testFunction hU_open φ).toLp φ := by
  rw [testFunctionToLp]

/-- Almost-everywhere evaluation of `testFunctionToLp hU_open φ` as `φ` on `U`. -/
theorem testFunctionToLp_coeFn_ae {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (φ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    (testFunctionToLp hU_open φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] φ :=
  (memLp_top_testFunction hU_open φ).coeFn_toLp

/-- For any smooth compactly supported test function `φ` on an open set `U`, the negative Laplacian
`y ↦ -Δ φ y` belongs to `MemLp · ⊤ (volume.restrict U)`. -/
theorem memLp_top_neg_laplacian_testFunction {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (φ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    MemLp (fun y ↦ -Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y) ⊤ (volume.restrict U) := by
  let ψ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    -LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) _ φ
  rw [show (fun y ↦ -Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y) = ψ from
    funext fun y ↦ by simp [ψ, TestFunction.laplacianCLM_apply]]
  exact memLp_top_testFunction hU_open ψ

/-- Canonical `L^∞(U)` equivalence class of `y ↦ -Δ φ y` for a smooth compactly supported test
function `φ` on `U`. -/
def negLaplacianTestFunctionToLp {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (φ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    Lp ℝ ⊤ (volume.restrict U) :=
  (memLp_top_neg_laplacian_testFunction hU_open φ).toLp
    (fun y ↦ -Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y)

/-- Defining formula for `PaperLib.PDE.negLaplacianTestFunctionToLp`. -/
theorem negLaplacianTestFunctionToLp_def {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (φ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    negLaplacianTestFunctionToLp hU_open φ =
      (memLp_top_neg_laplacian_testFunction hU_open φ).toLp
        (fun y ↦ -Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y) := by
  rw [negLaplacianTestFunctionToLp]

/-- Almost-everywhere evaluation of `negLaplacianTestFunctionToLp hU_open φ` as `y ↦ -Δ φ y` on
`U`. -/
theorem negLaplacianTestFunctionToLp_coeFn_ae {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (φ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    (negLaplacianTestFunctionToLp hU_open φ : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict U] fun y ↦ -Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y :=
  (memLp_top_neg_laplacian_testFunction hU_open φ).coeFn_toLp

/-- **Pointwise right-inversion of `-Δ` on `𝓓(U, ℝ)`.** In dimensions `3 ≤ n`, for any bounded open
set `U`, any test function `φ ∈ 𝓓(U, ℝ)`, and any `x ∈ U`, evaluating `dirichletGreenPotential` on
`-Δ φ` at `x` recovers `φ x`. -/
theorem dirichletGreenPotential_neg_laplacian_testFunction {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (φ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    dirichletGreenPotential n U (negLaplacianTestFunctionToLp hU_open φ) x = φ x := by
  rw [dirichletGreenPotential_eq_setIntegral_of_ae_eq
    (negLaplacianTestFunctionToLp_coeFn_ae hU_open φ) x, ← integral_indicator hU_open.measurableSet]
  have hind : U.indicator
      (fun y ↦ dirichletGreenKernel n U x y * (-Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y)) =
      fun y ↦ -(Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y * dirichletGreenKernel n U x y) := by
    ext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]; ring
    · simp [indicator_of_notMem hy, dirichletGreenKernel_of_notMem_right x hy]
  rw [hind, integral_neg, integral_laplacian_mul_dirichletGreenKernel hn hU_open hU_bdd hx φ,
    neg_neg]

/-- **`L^∞(U)` right-inversion of `-Δ` on `𝓓(U, ℝ)`.** In dimensions `3 ≤ n`, on any bounded open
set `U`, `dirichletGreenCLM` maps `-Δ φ` back to `φ` in `Lp ℝ ⊤ (volume.restrict U)`. -/
@[simp]
theorem dirichletGreenCLM_neg_laplacian_testFunction {n : ℕ} (hn : 3 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (φ : 𝓓((⟨U, hU_open⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    dirichletGreenCLM n U hn hU_open hU_bdd (negLaplacianTestFunctionToLp hU_open φ) =
      testFunctionToLp hU_open φ := by
  rw [Lp.ext_iff]
  filter_upwards [dirichletGreenCLM_coeFn_ae n U hn hU_open hU_bdd _,
    testFunctionToLp_coeFn_ae hU_open φ, ae_restrict_mem hU_open.measurableSet] with x hx1 hx2 hxU
  rw [hx1, dirichletGreenPotential_neg_laplacian_testFunction hn hU_open hU_bdd φ hxU, hx2]

/-- Specialization of `PaperLib.PDE.dirichletGreenCLM_neg_laplacian_testFunction` to the Euclidean
open unit ball `ball 0 1`. -/
theorem dirichletGreenCLM_unitBall_neg_laplacian_testFunction {n : ℕ} (hn : 3 ≤ n)
    (φ : 𝓓((⟨ball (0 : EuclideanSpace ℝ (Fin n)) 1, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    dirichletGreenCLM n (ball 0 1) hn isOpen_ball isBounded_ball
        (negLaplacianTestFunctionToLp isOpen_ball φ) =
      testFunctionToLp isOpen_ball φ :=
  dirichletGreenCLM_neg_laplacian_testFunction hn isOpen_ball isBounded_ball φ

private lemma continuousOn_uncurry_ballGreenKernel_of_sep (n : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hsep : ∀ p ∈ K, p.2 ≠ p.1 ∧ ‖p.1‖ < 1 ∧ ‖p.2‖ < 1) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      TauCeti.ballGreenKernel n p.1 p.2) K := by
  rw [show (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      TauCeti.ballGreenKernel n p.1 p.2) =
      fun p ↦ TauCeti.newtonianKernel n (p.2 - p.1) - TauCeti.ballGreenCorrector n p.1 p.2 from
    funext fun p ↦ TauCeti.ballGreenKernel_def p.1 p.2]
  have hN : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      TauCeti.newtonianKernel n (p.2 - p.1)) K :=
    (TauCeti.harmonicOnNhd_newtonianKernel n).continuousOn.comp
      (continuous_snd.sub continuous_fst).continuousOn fun p hp ↦
      mem_compl_singleton_iff.2 (sub_ne_zero.2 (hsep p hp).1)
  have hpoly : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - 2 * ⟪p.1, p.2⟫_ℝ + 1) := by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) := (continuous_fst.norm.pow 2).mul (continuous_snd.norm.pow 2)
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        2 * ⟪p.1, p.2⟫_ℝ) := continuous_const.mul (continuous_fst.inner continuous_snd)
    exact (h1.sub h2).add continuous_const
  have hC : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      TauCeti.ballGreenCorrector n p.1 p.2) K := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        TauCeti.ballGreenCorrector n p.1 p.2) = fun p ↦
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - 2 * ⟪p.1, p.2⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) from
      funext fun p ↦ TauCeti.ballGreenCorrector_def p.1 p.2]
    refine continuousOn_const.mul (hpoly.continuousOn.rpow_const fun p hp ↦ Or.inl ?_)
    obtain ⟨-, hx1, hy1⟩ := hsep p hp
    exact (TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos
      ((mul_le_of_le_one_left (norm_nonneg p.2) hx1.le).trans_lt hy1).ne).ne'
  exact hN.sub hC

/-- **Strict local positivity of the unit-ball Green potential near the origin.** In dimensions
`3 ≤ n`, if `f ∈ Lp ℝ ⊤ (volume.restrict (ball 0 1))` is nonnegative and bounded below almost
everywhere by `c > 0` on `ball 0 r` for some `r ∈ Ioo 0 1`, then there exist `r' ∈ Ioo 0 1` and
`c' > 0` such that `c' ≤ dirichletGreenPotential n (ball 0 1) f x` for every `x ∈ ball 0 r'`. -/
theorem exists_ball_le_dirichletGreenPotential_unitBall {n : ℕ} (hn : 3 ≤ n)
    {f : Lp ℝ ⊤ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))} (hf_nn : 0 ≤ f)
    (hpos : ∃ r ∈ Ioo (0 : ℝ) 1, ∃ c > 0,
      ∀ᵐ y ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r), c ≤ f y) :
    ∃ r' ∈ Ioo (0 : ℝ) 1, ∃ c' > 0,
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r',
        c' ≤ dirichletGreenPotential n (ball 0 1) f x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  obtain ⟨r, ⟨hr0, hr1⟩, c, hc, hfc⟩ := hpos
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (r / 4)
  let A : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (3 * r / 4) \ ball 0 (r / 2)
  let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := K₁ ×ˢ A
  have hA_cpt : IsCompact A := (isCompact_closedBall 0 (3 * r / 4)).of_isClosed_subset
    (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
  have hA_vol_pos : 0 < volume.real A := by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ⊆ closedBall 0 (3 * r / 4) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    rw [measureReal_sdiff hsub measurableSet_ball measure_closedBall_lt_top.ne]
    have hcb : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r / 4)) =
        (3 * r / 4) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball,
        Measure.addHaar_ball_of_pos volume 0 (by linarith : 0 < 3 * r / 4),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), measureReal_def]
    have hob : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2)) =
        (r / 2) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume 0 (half_pos hr0),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), measureReal_def]
    rw [hcb, hob, ← sub_mul]
    exact mul_pos (sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)))
      (TauCeti.volume_real_unitBall_pos n)
  have hK_ne : K.Nonempty := (nonempty_closedBall.2 (by positivity : (0 : ℝ) ≤ r / 4)).prod
    (nonempty_iff_ne_empty.2 fun hemp ↦ by simp [hemp] at hA_vol_pos)
  have hsep : ∀ p ∈ K, p.2 ≠ p.1 ∧ ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 := by
    rintro ⟨x, y⟩ ⟨hxK₁, hyA₁, hyA₂⟩
    dsimp only at hxK₁ hyA₁ hyA₂ ⊢
    have hx_le : ‖x‖ ≤ r / 4 := mem_closedBall_zero_iff.1 hxK₁
    have hy_le : ‖y‖ ≤ 3 * r / 4 := mem_closedBall_zero_iff.1 hyA₁
    have hy_ge : r / 2 ≤ ‖y‖ := not_lt.1 (mt mem_ball_zero_iff.2 hyA₂)
    refine ⟨fun hxy ↦ ?_, by linarith, by linarith⟩
    rw [hxy] at hy_ge; linarith
  obtain ⟨p₀, hp₀K, hp₀_min⟩ := ((isCompact_closedBall 0 (r / 4)).prod hA_cpt).exists_isMinOn
    hK_ne (continuousOn_uncurry_ballGreenKernel_of_sep n hsep)
  obtain ⟨hp₀_ne, hp₀1, hp₀2⟩ := hsep p₀ hp₀K
  let m : ℝ := TauCeti.ballGreenKernel n p₀.1 p₀.2
  have hm_pos : 0 < m := TauCeti.ballGreenKernel_pos (by omega) hp₀1 hp₀2 hp₀_ne
  refine ⟨r / 4, ⟨by linarith, by linarith⟩, volume.real A * (m * c),
    mul_pos hA_vol_pos (mul_pos hm_pos hc), fun x hx ↦ ?_⟩
  have hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (ball_subset_ball (by linarith : r / 4 ≤ 1)) hx
  have hA_sub_r : A ⊆ ball 0 r := sdiff_subset.trans (closedBall_subset_ball (by linarith))
  have hA_sub_B : A ⊆ ball 0 1 := hA_sub_r.trans (ball_subset_ball hr1.le)
  have hf_nn_B : ∀ᵐ y ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      0 ≤ dirichletGreenKernel n (ball 0 1) x y * f y :=
    ((Lp.coeFn_nonneg f).2 hf_nn).mono fun y hy ↦
      mul_nonneg (dirichletGreenKernel_nonneg hn isOpen_ball isBounded_ball x y) hy
  calc volume.real A * (m * c)
      = ∫ _ in A, m * c := (setIntegral_const (m * c)).symm
    _ ≤ ∫ y in A, dirichletGreenKernel n (ball 0 1) x y * f y := by
        refine integral_mono_ae (integrableOn_const hA_cpt.measure_lt_top.ne)
          ((integrableOn_dirichletGreenKernel_mul_lp hn isOpen_ball isBounded_ball f x).mono_set
            hA_sub_B) ?_
        filter_upwards [ae_restrict_mem hA_cpt.isClosed.measurableSet,
          ae_mono (Measure.restrict_mono hA_sub_r le_rfl) hfc] with y hyA hyc
        have hpK : (x, y) ∈ K := ⟨ball_subset_closedBall hx, hyA⟩
        have hm_le : m ≤ dirichletGreenKernel n (ball 0 1) x y :=
          (dirichletGreenKernel_ball_eq_ballGreenKernel hxB (hA_sub_B hyA)
            (hsep (x, y) hpK).1.symm) ▸ hp₀_min hpK
        exact mul_le_mul hm_le hyc hc.le (hm_pos.le.trans hm_le)
    _ ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          dirichletGreenKernel n (ball 0 1) x y * f y :=
        setIntegral_mono_set
          (integrableOn_dirichletGreenKernel_mul_lp hn isOpen_ball isBounded_ball f x)
          hf_nn_B hA_sub_B.eventuallySubset
    _ = dirichletGreenPotential n (ball 0 1) f x :=
        (dirichletGreenPotential_def n (ball 0 1) f x).symm

/-- **Strict `L^∞` norm positivity of the unit-ball torsion potential.** In dimensions `3 ≤ n`, the
image under `dirichletGreenCLM` on `ball 0 1` of the constant function `1` has strictly positive
`L^∞(ball 0 1)` norm. -/
theorem norm_dirichletGreenCLM_unitBall_const_one_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < ‖dirichletGreenCLM n (ball (0 : EuclideanSpace ℝ (Fin n)) 1) hn isOpen_ball isBounded_ball
      (MemLp.toLp 1 (memLp_top_const 1))‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos (by omega)
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport,
    χ.tsupport_eq.trans_subset (closedBall_subset_ball (by norm_num))⟩
  let uφ := testFunctionToLp isOpen_ball φ
  let fΔ := negLaplacianTestFunctionToLp isOpen_ball φ
  let oneLp : Lp ℝ ⊤ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    MemLp.toLp 1 (memLp_top_const 1)
  let H := dirichletGreenCLM n (ball (0 : EuclideanSpace ℝ (Fin n)) 1) hn
    isOpen_ball isBounded_ball
  have huφ_ge_one : 1 ≤ ‖uφ‖ := by
    have hae_B : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
        ‖(φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ ‖uφ‖ := by
      filter_upwards [ae_norm_le_lp_top_norm uφ, testFunctionToLp_coeFn_ae isOpen_ball φ]
        with x hx hcoe
      rwa [← hcoe]
    have hae_small : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)),
        x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ∧
          ‖(φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ ‖uφ‖ :=
      (ae_restrict_mem measurableSet_ball).and
        (ae_mono (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl) hae_B)
    have : (ae (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)))).NeBot := by
      rw [ae_neBot]
      intro hzero
      have hpos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) :=
        measure_ball_pos volume 0 (by norm_num)
      rw [← Measure.restrict_apply_univ, hzero, FunLike.coe_zero, Pi.zero_apply] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x₀, hx₀_ball, hx₀_le⟩ := hae_small.exists
    simpa [show (φ : EuclideanSpace ℝ (Fin n) → ℝ) x₀ = 1 from
      χ.one_of_mem_closedBall (ball_subset_closedBall hx₀_ball)] using hx₀_le
  let M : ℝ := ‖fΔ‖ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg fΔ) zero_lt_one
  have hone_ae : (oneLp : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)] 1 :=
    MemLp.coeFn_toLp (memLp_top_const (1 : ℝ))
  have hfΔ_le : |fΔ| ≤ M • oneLp := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_abs fΔ, ae_norm_le_lp_top_norm fΔ,
      Lp.coeFn_smul M oneLp, hone_ae] with y habs hnorm hsmul hone
    rw [habs, hsmul, Pi.smul_apply, hone, Pi.one_apply, smul_eq_mul, mul_one, ← Real.norm_eq_abs]
    exact hnorm.trans (lt_add_one ‖fΔ‖).le
  have hH_le : |uφ| ≤ M • H oneLp := calc
    |uφ| = |H fΔ| := by rw [dirichletGreenCLM_unitBall_neg_laplacian_testFunction hn φ]
    _ ≤ H |fΔ| := abs_dirichletGreenCLM_le hn isOpen_ball isBounded_ball fΔ
    _ ≤ H (M • oneLp) := dirichletGreenCLM_mono hn isOpen_ball isBounded_ball hfΔ_le
    _ = M • H oneLp := map_smul H M oneLp
  have hnorm_le : ‖uφ‖ ≤ M * ‖H oneLp‖ := by
    have hsolid : ‖uφ‖ ≤ ‖M • H oneLp‖ := Lp.norm_le_norm_of_ae_le <| by
      filter_upwards [Lp.coeFn_abs uφ, (Lp.coeFn_le _ _).2 hH_le] with x habs hle
      rw [Real.norm_eq_abs, ← habs, Real.norm_eq_abs]
      exact hle.trans (le_abs_self _)
    rwa [norm_smul, Real.norm_of_nonneg hM_pos.le] at hsolid
  by_contra! hnonpos
  linarith [huφ_ge_one.trans hnorm_le, mul_nonpos_of_nonneg_of_nonpos hM_pos.le hnonpos]

end InversionAndPositivity

end PaperLib.PDE

end
