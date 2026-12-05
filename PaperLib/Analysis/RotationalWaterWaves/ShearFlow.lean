module

public import PaperLib.Analysis.RotationalWaterWaves.StreamFormulation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Laminar Shear Currents, Sturm-Liouville Linearization, and the Burns Condition

This module develops exact laminar shear solutions, the long-wave Rayleigh-Burns Sturm-Liouville
reduction, convexity and monotonicity of the Burns integral functional, unique downstream and
upstream critical wave speeds, and closed-form constant-vorticity quadratic wave speeds over a flat
horizontal bed $y = -d$.

## Main declarations

- `WaterWave.shearStream`, `WaterWave.shearMassFlux`, `WaterWave.hydrostaticPressure`,
  `WaterWave.burnsIntegral`, `WaterWave.rotationalFroudeSq`, `WaterWave.SatisfiesBurnsCondition`,
  `WaterWave.SolvesRayleighBurnsEigenproblem`, `WaterWave.burnsBasis`: laminar shear stream, mass
  flux, hydrostatic pressure, Burns integral, rotational Froude number, and Rayleigh-Burns problem.
- `WaterWave.satisfiesEulerWaterWave_shear`, `WaterWave.eq_const_mul_burnsBasis_of_ode`,
  `WaterWave.exists_nontrivial_rayleighBurns_zero_iff_burnsCondition`: exact laminar Euler solutions
  and Wronskian equivalence of the $k = 0$ Rayleigh-Burns problem with the Burns condition.
- `WaterWave.strictAntiOn_burnsIntegral_Ioi`, `WaterWave.strictConvexOn_burnsIntegral_Ioi`,
  `WaterWave.existsUnique_downstream_burnsSpeed`, `WaterWave.existsUnique_upstream_burnsSpeed`,
  `WaterWave.burnsIntegral_constVorticityShear`,
  `WaterWave.satisfiesBurnsCondition_constVorticityShear_iff`: convexity, unique critical speeds,
  and closed-form constant-vorticity quadratic speeds.
-/

@[expose] public section
noncomputable section

namespace WaterWave

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### Laminar shear stream function, Burns integral, and Rayleigh-Burns eigenproblem -/

/-- Laminar relative stream function $\int_0^y (U(s) - c)\,ds$. -/
def shearStream (U : ℝ → ℝ) (c : ℝ) : ℝ → ℝ → ℝ := fun _ y ↦ ∫ s in (0 : ℝ)..y, (U s - c)

/-- Definitional function formula for `shearStream`. -/
lemma shearStream_def (U : ℝ → ℝ) (c : ℝ) :
    shearStream U c = fun _ y ↦ ∫ s in (0 : ℝ)..y, (U s - c) := rfl

/-- Pointwise evaluation of `shearStream`. -/
@[simp, grind =] lemma shearStream_apply (U : ℝ → ℝ) (c x y : ℝ) :
    shearStream U c x y = ∫ s in (0 : ℝ)..y, (U s - c) := rfl

/-- Normalization of the laminar relative stream function along $y = 0$. -/
theorem shearStream_zero (U : ℝ → ℝ) (c x : ℝ) : shearStream U c x 0 = 0 := by
  simp only [shearStream_apply, intervalIntegral.integral_same]

/-- Laminar relative mass flux $p_0(U, c, d) = \int_{-d}^0 (U(s) - c)\,ds$ across $[-d, 0]$. -/
def shearMassFlux (U : ℝ → ℝ) (c d : ℝ) : ℝ := ∫ s in (-d)..0, (U s - c)

/-- Definitional function formula for `shearMassFlux`. -/
lemma shearMassFlux_def (U : ℝ → ℝ) (c : ℝ) :
    shearMassFlux U c = fun d ↦ ∫ s in (-d)..0, (U s - c) := rfl

/-- Pointwise evaluation of `shearMassFlux`. -/
@[simp, grind =] lemma shearMassFlux_apply (U : ℝ → ℝ) (c d : ℝ) :
    shearMassFlux U c d = ∫ s in (-d)..0, (U s - c) := rfl

/-- The laminar relative mass flux equals $-\psi_{\mathrm{shear}}(U, c, x, -d)$. -/
theorem shearMassFlux_eq_neg_shearStream (U : ℝ → ℝ) (c d x : ℝ) :
    shearMassFlux U c d = -shearStream U c x (-d) := by
  rw [shearMassFlux_apply, shearStream_apply, intervalIntegral.integral_symm]

/-- Hydrostatic pressure field $P_{\mathrm{hyd}}(g, x, y) = -g y$ for $g \in \mathbb{R}$. -/
def hydrostaticPressure (g : ℝ) : ℝ → ℝ → ℝ := fun _ y ↦ -g * y

/-- Definitional function formula for `hydrostaticPressure`. -/
lemma hydrostaticPressure_def (g : ℝ) : hydrostaticPressure g = fun _ y ↦ -g * y := rfl

/-- Pointwise evaluation of `hydrostaticPressure`. -/
@[simp, grind =]
lemma hydrostaticPressure_apply (g x y : ℝ) : hydrostaticPressure g x y = -g * y := rfl

/-- Burns integral functional $I_{\mathrm{Burns}}(U, d, c) = \int_{-d}^0 (U(y) - c)^{-2}\,dy$. -/
def burnsIntegral (U : ℝ → ℝ) (d c : ℝ) : ℝ := ∫ y in (-d)..0, 1 / (U y - c) ^ 2

/-- Definitional function formula for `burnsIntegral`. -/
lemma burnsIntegral_def (U : ℝ → ℝ) (d : ℝ) :
    burnsIntegral U d = fun c ↦ ∫ y in (-d)..0, 1 / (U y - c) ^ 2 := rfl

/-- Pointwise evaluation of `burnsIntegral`. -/
@[simp, grind =] lemma burnsIntegral_apply (U : ℝ → ℝ) (d c : ℝ) :
    burnsIntegral U d c = ∫ y in (-d)..0, 1 / (U y - c) ^ 2 := rfl

/-- Generalized squared rotational Froude number $(g\,I_{\mathrm{Burns}}(U, d, c))^{-1}$. -/
def rotationalFroudeSq (U : ℝ → ℝ) (d g c : ℝ) : ℝ := (g * burnsIntegral U d c)⁻¹

/-- Definitional function formula for `rotationalFroudeSq`. -/
lemma rotationalFroudeSq_def (U : ℝ → ℝ) (d g : ℝ) :
    rotationalFroudeSq U d g = fun c ↦ (g * burnsIntegral U d c)⁻¹ := rfl

/-- Pointwise evaluation of `rotationalFroudeSq`. -/
@[simp, grind =] lemma rotationalFroudeSq_apply (U : ℝ → ℝ) (d g c : ℝ) :
    rotationalFroudeSq U d g c = (g * burnsIntegral U d c)⁻¹ := rfl

/-- Burns critical speed condition: $U(y) \neq c$ on $[-d, 0]$ and $I_{\mathrm{Burns}} = 1/g$. -/
def SatisfiesBurnsCondition (U : ℝ → ℝ) (d g c : ℝ) : Prop :=
  (∀ y ∈ Icc (-d) 0, U y ≠ c) ∧ burnsIntegral U d c = 1 / g

/-- Definitional unfolding of `SatisfiesBurnsCondition`. -/
@[simp, grind =]
lemma satisfiesBurnsCondition_iff {U : ℝ → ℝ} {d g c : ℝ} : SatisfiesBurnsCondition U d g c ↔
    (∀ y ∈ Icc (-d) 0, U y ≠ c) ∧ burnsIntegral U d c = 1 / g := Iff.rfl

/-- For $g \neq 0$, `SatisfiesBurnsCondition` holds iff $U \neq c$ on $[-d, 0]$ and $F^2 = 1$. -/
theorem satisfiesBurnsCondition_iff_rotationalFroudeSq_eq_one {U : ℝ → ℝ} {d g c : ℝ}
    (hg : g ≠ 0) : SatisfiesBurnsCondition U d g c ↔
      (∀ y ∈ Icc (-d) 0, U y ≠ c) ∧ rotationalFroudeSq U d g c = 1 := by
  rw [satisfiesBurnsCondition_iff, rotationalFroudeSq_apply, inv_eq_one]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by rw [h, mul_one_div_cancel hg],
    fun h ↦ by rw [eq_div_iff hg, mul_comm, h]⟩

/-- Rayleigh-Burns linearized vertical eigenproblem on $[-d, 0]$ at speed $c$ and wavenumber $k$. -/
def SolvesRayleighBurnsEigenproblem (U : ℝ → ℝ) (d g c k : ℝ) (Φ : ℝ → ℝ) : Prop :=
  (∀ y ∈ Icc (-d) 0, U y ≠ c) ∧
    (∀ y ∈ Icc (-d) 0, -deriv (deriv Φ) y + (k ^ 2 + deriv (deriv U) y / (U y - c)) * Φ y = 0) ∧
    Φ (-d) = 0 ∧ deriv Φ 0 = (g / (U 0 - c) ^ 2 + deriv U 0 / (U 0 - c)) * Φ 0

/-- Definitional unfolding of `SolvesRayleighBurnsEigenproblem`. -/
@[simp, grind =]
lemma solvesRayleighBurnsEigenproblem_iff {U : ℝ → ℝ} {d g c k : ℝ} {Φ : ℝ → ℝ} :
    SolvesRayleighBurnsEigenproblem U d g c k Φ ↔ (∀ y ∈ Icc (-d) 0, U y ≠ c) ∧
      (∀ y ∈ Icc (-d) 0, -deriv (deriv Φ) y + (k ^ 2 + deriv (deriv U) y / (U y - c)) * Φ y = 0) ∧
      Φ (-d) = 0 ∧ deriv Φ 0 = (g / (U 0 - c) ^ 2 + deriv U 0 / (U 0 - c)) * Φ 0 := Iff.rfl

/-! ### Exact laminar shear stream and free-boundary Euler solutions -/

private lemma curriedPartialX_shearStream (U : ℝ → ℝ) (c x y : ℝ) :
    curriedPartialX (shearStream U c) x y = 0 := by
  rw [curriedPartialX_apply]; simp only [shearStream_apply, deriv_const]

private lemma curriedPartialY_shearStream {U : ℝ → ℝ} (hU : Continuous U) (c x y : ℝ) :
    curriedPartialY (shearStream U c) x y = U y - c := by
  have hcont : Continuous (fun s ↦ U s - c) := hU.sub continuous_const
  exact curriedPartialY_eq_of_hasDerivAt (hcont.integral_hasStrictDerivAt 0 y).hasDerivAt

/-- For continuous $U$, the horizontal wave velocity of `shearStream` recovers $U(y)$. -/
theorem waveVelU_shearStream {U : ℝ → ℝ} (hU : Continuous U) (c x y : ℝ) :
    waveVelU (shearStream U c) c x y = U y := by
  rw [waveVelU_apply, curriedPartialY_shearStream hU]; ring

/-- The vertical wave velocity of `shearStream` vanishes identically. -/
theorem waveVelV_shearStream (U : ℝ → ℝ) (c x y : ℝ) : waveVelV (shearStream U c) x y = 0 := by
  rw [waveVelV_apply, curriedPartialX_shearStream, neg_zero]

/-- Planar scalar vorticity of the parallel current $(U(y), 0)$ equals $-U'(y)$. -/
theorem curriedScalarCurl2D_shear (U : ℝ → ℝ) (x y : ℝ) :
    curriedScalarCurl2D (fun _ y' ↦ U y') (fun _ _ ↦ 0) x y = -deriv U y := by
  rw [curriedScalarCurl2D_apply, curriedPartialX_const, curriedPartialY_apply, zero_sub]

/-- For continuous $U$, the planar Laplacian of `shearStream U c` equals $U'(y)$. -/
theorem curriedLaplacian2D_shearStream {U : ℝ → ℝ} (hU : Continuous U) (c x y : ℝ) :
    curriedLaplacian2D (shearStream U c) x y = deriv U y := by
  rw [curriedLaplacian2D_apply, curriedPartialXX_apply, curriedPartialYY_apply,
    funext fun x' ↦ curriedPartialX_shearStream U c x' y,
    funext fun y' ↦ curriedPartialY_shearStream hU c x y', deriv_const, deriv_sub_const, zero_add]

/-- For $d > 0$, every shear current $(U(y), 0)$ with $-g y$ and $\eta = 0$ solves
`SatisfiesEulerWaterWave`. -/
theorem satisfiesEulerWaterWave_shear {d : ℝ} (hd : 0 < d) (g c : ℝ) (U : ℝ → ℝ) :
    SatisfiesEulerWaterWave d g c (fun _ ↦ 0) (fun _ y ↦ U y) (fun _ _ ↦ 0)
      (hydrostaticPressure g) := by
  refine ⟨fun _ ↦ neg_lt_zero.mpr hd, ?_, fun _ ↦ rfl, fun _ ↦ by rw [deriv_const, mul_zero],
    fun _ ↦ by rw [hydrostaticPressure_apply, mul_zero]⟩
  rw [satisfiesSteadyMovingEulerOn_iff]; rintro ⟨x, y⟩ -
  have huX : curriedPartialX (fun _ y' : ℝ ↦ U y') x y = 0 := by
    rw [curriedPartialX_apply, deriv_const]
  have hPX : curriedPartialX (hydrostaticPressure g) x y = 0 := by
    rw [curriedPartialX_apply]; simp only [hydrostaticPressure_apply, deriv_const]
  have hPY : curriedPartialY (hydrostaticPressure g) x y = -g := by
    have hdY : HasDerivAt (fun y' : ℝ ↦ -g * y') (-g * 1) y := (hasDerivAt_id' y).const_mul (-g)
    simpa only [mul_one] using curriedPartialY_eq_of_hasDerivAt (f := hydrostaticPressure g) hdY
  exact ⟨by rw [curriedDiv2D_apply, huX, curriedPartialY_const, add_zero],
    by rw [huX, hPX]; ring, by rw [curriedPartialX_const, curriedPartialY_const, hPY]; ring⟩

/-! ### Long-wave ($k = 0$) Rayleigh-Burns reduction to the Burns condition -/

/-- Explicit Wronskian basis $(U(y) - c)\int_{-d}^y (U(s) - c)^{-2}\,ds$ at $k = 0$. -/
def burnsBasis (U : ℝ → ℝ) (d c y : ℝ) : ℝ := (U y - c) * ∫ s in (-d)..y, 1 / (U s - c) ^ 2

/-- Definitional function formula for `burnsBasis`. -/
lemma burnsBasis_def (U : ℝ → ℝ) (d c : ℝ) :
    burnsBasis U d c = fun y ↦ (U y - c) * ∫ s in (-d)..y, 1 / (U s - c) ^ 2 := rfl

/-- Pointwise evaluation of `burnsBasis`. -/
@[simp, grind =] lemma burnsBasis_apply (U : ℝ → ℝ) (d c y : ℝ) :
    burnsBasis U d c y = (U y - c) * ∫ s in (-d)..y, 1 / (U s - c) ^ 2 := rfl

/-- Flat-bed vanishing $\Phi_0(U, d, c, -d) = 0$ of `burnsBasis`. -/
theorem burnsBasis_bed (U : ℝ → ℝ) (d c : ℝ) : burnsBasis U d c (-d) = 0 := by
  rw [burnsBasis_apply, intervalIntegral.integral_same, mul_zero]

/-- Free-surface evaluation $\Phi_0(U, d, c, 0) = (U(0) - c)\,I_{\mathrm{Burns}}(U, d, c)$. -/
theorem burnsBasis_zero (U : ℝ → ℝ) (d c : ℝ) :
    burnsBasis U d c 0 = (U 0 - c) * burnsIntegral U d c := by
  rw [burnsBasis_apply, burnsIntegral_apply]

private lemma burnsIntegral_pos {U : ℝ → ℝ} {d c : ℝ} (hd : 0 < d)
    (hU : ContinuousOn U (Icc (-d) 0)) (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c) :
    0 < burnsIntegral U d c := by
  rw [burnsIntegral_apply]
  refine intervalIntegral.integral_pos (neg_lt_zero.mpr hd)
    (continuousOn_const.div ((hU.sub continuousOn_const).pow 2) fun y hy ↦
      pow_ne_zero 2 (sub_ne_zero.mpr (hne y hy)))
    (fun _ _ ↦ one_div_nonneg.mpr (sq_nonneg _)) ⟨0, ⟨by linarith, le_rfl⟩,
      one_div_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr (hne 0 ⟨by linarith, le_rfl⟩)))⟩

/-- When $d > 0$ and $U \neq c$ is continuous on $[-d, 0]$, `burnsBasis U d c 0 ≠ 0`. -/
theorem burnsBasis_zero_ne_zero {U : ℝ → ℝ} {d c : ℝ} (hd : 0 < d)
    (hU : ContinuousOn U (Icc (-d) 0)) (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c) :
    burnsBasis U d c 0 ≠ 0 :=
  (burnsBasis_zero U d c).symm ▸ mul_ne_zero (sub_ne_zero.mpr (hne 0 ⟨by linarith, le_rfl⟩))
    (burnsIntegral_pos hd hU hne).ne'

private lemma exists_pos_sq_extension {n : ℕ} {U : ℝ → ℝ} {d c : ℝ}
    (hd : 0 ≤ d) (hU : ContDiff ℝ n U) (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c) :
    ∃ (q : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ n q ∧ (∀ r : ℝ, 0 < q r) ∧
      (∀ r ∈ Ioo (-d - δ) δ, U r ≠ c ∧ q r = (U r - c) ^ 2) := by
  have hopen : IsOpen {s : ℝ | U s ≠ c} := isOpen_ne_fun hU.continuous continuous_const
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hopen (-d) (hne (-d) ⟨le_rfl, by linarith⟩)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hopen 0 (hne 0 ⟨by linarith, le_rfl⟩)
  set δ₀ := min r₁ r₂; have hδ₀ : 0 < δ₀ := lt_min hr₁ hr₂
  have hne_Ioo : ∀ s ∈ Ioo (-d - δ₀) δ₀, U s ≠ c := fun s hs ↦ by
    rcases lt_trichotomy s (-d) with hlt | rfl | hgt
    · apply hb₁; rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith [min_le_left r₁ r₂, hs.1]
    · exact hne (-d) ⟨le_rfl, by linarith⟩
    · rcases le_or_gt s 0 with hle | hpos
      · exact hne s ⟨hgt.le, hle⟩
      · apply hb₂; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
        linarith [min_le_right r₁ r₂, hs.2]
  obtain ⟨χ, hχ_smooth, hχ_nn, hχ_le, hχ_out, hχ_in, -⟩ :=
    TauCeti.exists_contDiff_plateau (a := -d - δ₀) (b := δ₀) (half_pos hδ₀)
  have hχn : ContDiff ℝ n χ := hχ_smooth.of_le (by simp)
  refine ⟨fun r ↦ χ r * (U r - c) ^ 2 + (1 - χ r), δ₀ / 2, half_pos hδ₀,
    (hχn.mul ((hU.sub contDiff_const).pow 2)).add (contDiff_const.sub hχn), fun r ↦ ?_,
    fun r hr ↦ ⟨hne_Ioo r ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩⟩
  · dsimp only; by_cases hmem : r ∈ Ioo (-d - δ₀) δ₀
    · have hsq : 0 < (U r - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hne_Ioo r hmem))
      rcases eq_or_lt_of_le (hχ_nn r) with hχ0 | hχp
      · rw [← hχ0]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hχp hsq) (sub_nonneg.mpr (hχ_le r))
    · rw [hχ_out r hmem]; linarith
  · dsimp only; rw [hχ_in r ⟨by linarith [hr.1], by linarith [hr.2]⟩]; ring

private lemma differentiable_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) :=
  ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2).differentiable one_ne_zero

private def burnsBasisExt (U q : ℝ → ℝ) (d c y : ℝ) : ℝ :=
  (U y - c) * ∫ s in (-d)..y, 1 / q s

private lemma burnsBasis_eventuallyEq_ext {U q : ℝ → ℝ} {d δ : ℝ} (c : ℝ) (hd : 0 ≤ d)
    (hδ : 0 < δ) (hq : ∀ r ∈ Ioo (-d - δ) δ, U r ≠ c ∧ q r = (U r - c) ^ 2)
    (y : ℝ) (hy : y ∈ Ioo (-d - δ) δ) : burnsBasis U d c =ᶠ[𝓝 y] burnsBasisExt U q d c := by
  have hd_mem : -d ∈ Ioo (-d - δ) δ := ⟨by linarith, by linarith⟩
  filter_upwards [isOpen_Ioo.mem_nhds hy] with y' hy'
  rw [burnsBasis_apply, burnsBasisExt]
  exact congrArg _ (intervalIntegral.integral_congr fun s hs ↦ by
    rw [(hq s (ordConnected_Ioo.uIcc_subset hd_mem hy' hs)).2])

private lemma hasDerivAt_burnsBasisExt {U q : ℝ → ℝ} (d c : ℝ) (hU : ContDiff ℝ 1 U)
    (hq_cont : Continuous q) (hq_pos : ∀ r, 0 < q r) (y : ℝ) :
    HasDerivAt (burnsBasisExt U q d c)
      (deriv U y * (∫ s in (-d)..y, 1 / q s) + (U y - c) / q y) y := by
  have hinv : Continuous (fun s ↦ 1 / q s) := continuous_const.div hq_cont fun s ↦ (hq_pos s).ne'
  exact ((((hU.differentiable one_ne_zero) y).hasDerivAt.sub_const c).mul
    (hinv.integral_hasStrictDerivAt (-d) y).hasDerivAt).congr_deriv (by ring)

private lemma contDiff_burnsBasisExt {U q : ℝ → ℝ} (d c : ℝ) (hU : ContDiff ℝ 2 U)
    (hq : ContDiff ℝ 2 q) (hq_pos : ∀ r, 0 < q r) : ContDiff ℝ 2 (burnsBasisExt U q d c) := by
  have hinv_smooth : ContDiff ℝ 1 (fun y ↦ 1 / q y) :=
    contDiff_const.div (hq.of_le (by norm_num)) fun y ↦ (hq_pos y).ne'
  have hJ_deriv : ∀ y, HasDerivAt (fun y' ↦ ∫ s in (-d)..y', 1 / q s) (1 / q y) y := fun y ↦
    (hinv_smooth.continuous.integral_hasStrictDerivAt (-d) y).hasDerivAt
  have hJ_c2 : ContDiff ℝ 2 (fun y' ↦ ∫ s in (-d)..y', 1 / q s) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun y ↦ (hJ_deriv y).differentiableAt, by simp, ?_⟩
    rw [funext fun y ↦ (hJ_deriv y).deriv]; exact hinv_smooth
  exact (hU.sub contDiff_const).mul hJ_c2

/-- For $d \ge 0$ and $U \in C^2(\mathbb{R})$ with $U \neq c$ on $[-d, 0]$, `burnsBasis` is $C^2$ on
$[-d, 0]$. -/
theorem contDiffOn_burnsBasis {U : ℝ → ℝ} {d c : ℝ} (hd : 0 ≤ d) (hU : ContDiff ℝ 2 U)
    (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c) : ContDiffOn ℝ 2 (burnsBasis U d c) (Icc (-d) 0) := by
  obtain ⟨q, δ, hδ, hq, hq_pos, hq_eq⟩ := exists_pos_sq_extension (n := 2) hd hU hne
  exact fun y hy ↦ ((contDiff_burnsBasisExt d c hU hq hq_pos).contDiffAt.congr_of_eventuallyEq
    (burnsBasis_eventuallyEq_ext c hd hδ hq_eq y
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)).contDiffWithinAt

/-- For $d \ge 0$ and $U \in C^1(\mathbb{R})$ with $U \neq c$ on $[-d, 0]$, derivative of
`burnsBasis` on $[-d, 0]$. -/
theorem deriv_burnsBasis {U : ℝ → ℝ} {d c : ℝ} (hd : 0 ≤ d) (hU : ContDiff ℝ 1 U)
    (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c) {y : ℝ} (hy : y ∈ Icc (-d) 0) :
    deriv (burnsBasis U d c) y =
      deriv U y * (∫ s in (-d)..y, 1 / (U s - c) ^ 2) + 1 / (U y - c) := by
  obtain ⟨q, δ, hδ, hq, hq_pos, hq_eq⟩ := exists_pos_sq_extension (n := 1) hd hU hne
  have hy_mem : y ∈ Ioo (-d - δ) δ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hd_mem : -d ∈ Ioo (-d - δ) δ := ⟨by linarith, by linarith⟩
  have hy_ne : U y - c ≠ 0 := sub_ne_zero.mpr (hne y hy)
  rw [(burnsBasis_eventuallyEq_ext c hd hδ hq_eq y hy_mem).deriv_eq,
    (hasDerivAt_burnsBasisExt d c hU hq.continuous hq_pos y).deriv, (hq_eq y hy_mem).2,
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [(hq_eq s (ordConnected_Ioo.uIcc_subset hd_mem hy_mem hs)).2]]
  field_simp [hy_ne]

/-- For $d \ge 0$ and $U \in C^1(\mathbb{R})$ with $U \neq c$ on $[-d, 0]$, $\Phi_0'(-d) =
(U(-d) - c)^{-1}$. -/
theorem deriv_burnsBasis_bed {U : ℝ → ℝ} {d c : ℝ} (hd : 0 ≤ d) (hU : ContDiff ℝ 1 U)
    (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c) : deriv (burnsBasis U d c) (-d) = 1 / (U (-d) - c) := by
  rw [deriv_burnsBasis hd hU hne ⟨le_rfl, by linarith⟩, intervalIntegral.integral_same, mul_zero,
    zero_add]

/-- For $d \ge 0$ and $U \in C^1(\mathbb{R})$ with $U \neq c$ on $[-d, 0]$,
`deriv (burnsBasis U d c) (-d) ≠ 0`. -/
theorem deriv_burnsBasis_bed_ne_zero {U : ℝ → ℝ} {d c : ℝ} (hd : 0 ≤ d) (hU : ContDiff ℝ 1 U)
    (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c) : deriv (burnsBasis U d c) (-d) ≠ 0 :=
  (deriv_burnsBasis_bed hd hU hne).symm ▸
    one_div_ne_zero (sub_ne_zero.mpr (hne (-d) ⟨le_rfl, by linarith⟩))

/-- For $d \ge 0$ and $U \in C^2(\mathbb{R})$ with $U \neq c$ on $[-d, 0]$, `burnsBasis` solves
$-\Phi_0'' + (U''/(U - c))\Phi_0 = 0$ on $[-d, 0]$. -/
theorem burnsBasis_ode_eq_zero {U : ℝ → ℝ} {d c : ℝ} (hd : 0 ≤ d) (hU : ContDiff ℝ 2 U)
    (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c) {y : ℝ} (hy : y ∈ Icc (-d) 0) :
    -deriv (deriv (burnsBasis U d c)) y +
      deriv (deriv U) y / (U y - c) * burnsBasis U d c y = 0 := by
  obtain ⟨q, δ, hδ, hq, hq_pos, hq_eq⟩ := exists_pos_sq_extension (n := 2) hd hU hne
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hy_mem : y ∈ Ioo (-d - δ) δ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hd_mem : -d ∈ Ioo (-d - δ) δ := ⟨by linarith, by linarith⟩
  have hne_y : U y - c ≠ 0 := sub_ne_zero.mpr (hne y hy)
  have hev_d1 : deriv (burnsBasis U d c) =ᶠ[𝓝 y]
      fun y' ↦ deriv U y' * (∫ s in (-d)..y', 1 / q s) + (U y' - c)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy_mem] with y' hy'
    have hy'_ne : U y' - c ≠ 0 := sub_ne_zero.mpr (hq_eq y' hy').1
    rw [(burnsBasis_eventuallyEq_ext c hd hδ hq_eq y' hy').deriv_eq,
      (hasDerivAt_burnsBasisExt d c hU1 hq.continuous hq_pos y').deriv, (hq_eq y' hy').2]
    field_simp [hy'_ne]
  have hinv_cont : Continuous (fun s ↦ 1 / q s) :=
    continuous_const.div hq.continuous fun s ↦ (hq_pos s).ne'
  have hd2 : HasDerivAt (fun y' ↦ deriv U y' * (∫ s in (-d)..y', 1 / q s) + (U y' - c)⁻¹)
      (deriv (deriv U) y * ∫ s in (-d)..y, 1 / q s) y :=
    ((((differentiable_deriv_of_contDiff_two hU y).hasDerivAt).mul
      (hinv_cont.integral_hasStrictDerivAt (-d) y).hasDerivAt).add
      ((((hU1.differentiable one_ne_zero) y).hasDerivAt.sub_const c).inv hne_y)).congr_deriv
      (by rw [(hq_eq y hy_mem).2]; ring)
  rw [hev_d1.deriv_eq, hd2.deriv,
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [(hq_eq s (ordConnected_Ioo.uIcc_subset hd_mem hy_mem hs)).2], burnsBasis_apply]
  field_simp [hne_y]; ring

/-- For $d \ge 0$ and $U \in C^1(\mathbb{R})$ with $U \neq c$ on $[-d, 0]$, Robin boundary residual
of `burnsBasis` at $y = 0$. -/
theorem burnsBasis_surface_residual {U : ℝ → ℝ} {d g c : ℝ} (hd : 0 ≤ d) (hU : ContDiff ℝ 1 U)
    (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c) : deriv (burnsBasis U d c) 0 -
      (g / (U 0 - c) ^ 2 + deriv U 0 / (U 0 - c)) * burnsBasis U d c 0 =
        (1 - g * burnsIntegral U d c) / (U 0 - c) := by
  have h0_mem : (0 : ℝ) ∈ Icc (-d) 0 := ⟨by linarith, le_rfl⟩
  have h0_ne : U 0 - c ≠ 0 := sub_ne_zero.mpr (hne 0 h0_mem)
  rw [deriv_burnsBasis hd hU hne h0_mem, burnsBasis_zero, ← burnsIntegral_apply]
  field_simp [h0_ne]; ring

/-- For $d \ge 0$, $g > 0$, and $U \in C^2(\mathbb{R})$, `burnsBasis` solves the $k = 0$
Rayleigh-Burns problem iff `SatisfiesBurnsCondition` holds. -/
theorem solvesRayleighBurnsEigenproblem_burnsBasis_iff {U : ℝ → ℝ} {d g c : ℝ} (hd : 0 ≤ d)
    (hg : 0 < g) (hU : ContDiff ℝ 2 U) :
    SolvesRayleighBurnsEigenproblem U d g c 0 (burnsBasis U d c) ↔
      SatisfiesBurnsCondition U d g c := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  refine ⟨fun hsol ↦ ?_, fun hburns ↦ ?_⟩
  · have hres := burnsBasis_surface_residual (g := g) hd hU1 hsol.1
    rw [hsol.2.2.2, sub_self, eq_comm, div_eq_zero_iff] at hres
    exact ⟨hsol.1, hres.elim (fun h1 ↦ by rw [eq_div_iff hg.ne', mul_comm]; linarith) fun h0 ↦
      absurd h0 (sub_ne_zero.mpr (hsol.1 0 ⟨by linarith, le_rfl⟩))⟩
  · have hres := burnsBasis_surface_residual (g := g) hd hU1 hburns.1
    rw [hburns.2, mul_one_div_cancel hg.ne', sub_self, zero_div, sub_eq_zero] at hres
    exact ⟨hburns.1, fun y hy ↦ by
      simpa only [sq, zero_mul, zero_add] using burnsBasis_ode_eq_zero hd hU hburns.1 hy,
      burnsBasis_bed U d c, hres⟩

private lemma wronskian_eq_of_ode {U Φ : ℝ → ℝ} {d c : ℝ}
    (hU : ContDiff ℝ 2 U) (hΦ : ContDiff ℝ 2 Φ) (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c)
    (hode : ∀ y ∈ Icc (-d) 0, -deriv (deriv Φ) y + deriv (deriv U) y / (U y - c) * Φ y = 0)
    (hbed : Φ (-d) = 0) {s : ℝ} (hs : s ∈ Icc (-d) 0) :
    deriv Φ s * (U s - c) - Φ s * deriv U s = (U (-d) - c) * deriv Φ (-d) := by
  have hW : ∀ r ∈ uIcc (-d) s,
      HasDerivAt (fun t ↦ deriv Φ t * (U t - c) - Φ t * deriv U t) 0 r := fun r hr ↦ by
    have hr_mem : r ∈ Icc (-d) 0 := by rw [uIcc_of_le hs.1] at hr; exact ⟨hr.1, hr.2.trans hs.2⟩
    have hr_ne : U r - c ≠ 0 := sub_ne_zero.mpr (hne r hr_mem)
    exact (((differentiable_deriv_of_contDiff_two hΦ r).hasDerivAt.mul
      ((hU.differentiable two_ne_zero r).hasDerivAt.sub_const c)).sub
      ((hΦ.differentiable two_ne_zero r).hasDerivAt.mul
        (differentiable_deriv_of_contDiff_two hU r).hasDerivAt)).congr_deriv (by
        have hm : (-deriv (deriv Φ) r + deriv (deriv U) r / (U r - c) * Φ r) * (U r - c) = 0 := by
          rw [hode r hr_mem, zero_mul]
        linarith [show (-deriv (deriv Φ) r + deriv (deriv U) r / (U r - c) * Φ r) * (U r - c) =
          -(deriv (deriv Φ) r * (U r - c) - Φ r * deriv (deriv U) r) by field_simp [hr_ne]; ring])
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hW
    (continuous_const.intervalIntegrable (-d) s)
  rw [intervalIntegral.integral_zero, hbed] at hint; linarith

/-- Wronskian uniqueness for the $k = 0$ Rayleigh-Burns ODE: any $C^2$ solution $\Phi$ of
$-\Phi''(y) + (U''(y)/(U(y) - c))\Phi(y) = 0$ on $[-d, 0]$ with $\Phi(-d) = 0$ satisfies
$\Phi(y) = (U(-d) - c)\,\Phi'(-d)\,\Phi_0(U, d, c, y)$ for all $y \in [-d, 0]$. -/
theorem eq_const_mul_burnsBasis_of_ode {U Φ : ℝ → ℝ} {d c : ℝ}
    (hU : ContDiff ℝ 2 U) (hΦ : ContDiff ℝ 2 Φ) (hne : ∀ y ∈ Icc (-d) 0, U y ≠ c)
    (hode : ∀ y ∈ Icc (-d) 0, -deriv (deriv Φ) y + deriv (deriv U) y / (U y - c) * Φ y = 0)
    (hbed : Φ (-d) = 0) {y : ℝ} (hy : y ∈ Icc (-d) 0) :
    Φ y = (U (-d) - c) * deriv Φ (-d) * burnsBasis U d c y := by
  have hsub_y : uIcc (-d) y ⊆ Icc (-d) 0 :=
    uIcc_of_le hy.1 ▸ fun _ hr ↦ ⟨hr.1, hr.2.trans hy.2⟩
  have hq : ∀ s ∈ uIcc (-d) y, HasDerivAt (fun r ↦ Φ r / (U r - c))
      ((U (-d) - c) * deriv Φ (-d) * (1 / (U s - c) ^ 2)) s := fun s hs ↦
    (((hΦ.differentiable two_ne_zero s).hasDerivAt.div
      ((hU.differentiable two_ne_zero s).hasDerivAt.sub_const c)
      (sub_ne_zero.mpr (hne s (hsub_y hs))))).congr_deriv
      (by rw [wronskian_eq_of_ode hU hΦ hne hode hbed (hsub_y hs)]; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hq ((continuousOn_const.mul
    (continuousOn_const.div ((hU.continuous.continuousOn.sub continuousOn_const).pow 2) fun s hs ↦
      pow_ne_zero 2 (sub_ne_zero.mpr (hne s (hsub_y hs))))).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul, hbed, zero_div, sub_zero] at hint
  rw [burnsBasis_apply, ← div_mul_cancel₀ (Φ y) (sub_ne_zero.mpr (hne y hy)), ← hint]; ring

/-- Sharp long-wave ($k = 0$) Sturm-Liouville equivalence: for $d > 0$, $g > 0$, and
$U \in C^2(\mathbb{R})$, the $k = 0$ Rayleigh-Burns boundary-value problem admits a $C^2$ solution
that is nontrivial on $[-d, 0]$ if and only if $(U, c)$ satisfies `SatisfiesBurnsCondition`. -/
theorem exists_nontrivial_rayleighBurns_zero_iff_burnsCondition
    {U : ℝ → ℝ} {d g c : ℝ} (hd : 0 < d) (hg : 0 < g) (hU : ContDiff ℝ 2 U) :
    (∃ Φ : ℝ → ℝ, ContDiff ℝ 2 Φ ∧ (∃ y ∈ Icc (-d) 0, Φ y ≠ 0) ∧
      SolvesRayleighBurnsEigenproblem U d g c 0 Φ) ↔ SatisfiesBurnsCondition U d g c := by
  refine ⟨?_, fun hburns ↦ ?_⟩
  · rintro ⟨Φ, hΦ, ⟨y₀, hy₀, hΦ_ne⟩, hsol⟩
    have hode0 : ∀ s ∈ Icc (-d) 0,
        -deriv (deriv Φ) s + deriv (deriv U) s / (U s - c) * Φ s = 0 := fun s hs ↦ by
      simpa only [sq, zero_mul, zero_add] using hsol.2.1 s hs
    set α := (U (-d) - c) * deriv Φ (-d)
    have hα_ne : α ≠ 0 := fun hα0 ↦ hΦ_ne (by
      rw [eq_const_mul_burnsBasis_of_ode hU hΦ hsol.1 hode0 hsol.2.2.1 hy₀]
      change α * burnsBasis U d c y₀ = 0; rw [hα0, zero_mul])
    have h0_mem : (0 : ℝ) ∈ Icc (-d) 0 := ⟨by linarith, le_rfl⟩
    have h0_ne : U 0 - c ≠ 0 := sub_ne_zero.mpr (hsol.1 0 h0_mem)
    have hW0 := wronskian_eq_of_ode hU hΦ hsol.1 hode0 hsol.2.2.1 h0_mem
    have hΦ0 : Φ 0 = α * ((U 0 - c) * burnsIntegral U d c) := by
      rw [← burnsBasis_zero]
      exact eq_const_mul_burnsBasis_of_ode hU hΦ hsol.1 hode0 hsol.2.2.1 h0_mem
    have hrel : α = α * (g * burnsIntegral U d c) := by
      calc α = deriv Φ 0 * (U 0 - c) - Φ 0 * deriv U 0 := hW0.symm
        _ = (g / (U 0 - c) ^ 2 + deriv U 0 / (U 0 - c)) * Φ 0 * (U 0 - c) - Φ 0 * deriv U 0 := by
            rw [hsol.2.2.2]
        _ = α * (g * burnsIntegral U d c) := by rw [hΦ0]; field_simp [h0_ne]; ring
    exact ⟨hsol.1, (eq_div_iff hg.ne').mpr (mul_comm g _ ▸ mul_left_cancel₀ hα_ne (by linarith))⟩
  · obtain ⟨q, δ, hδ, hq, hq_pos, hq_eq⟩ := exists_pos_sq_extension (n := 2) hd.le hU hburns.1
    have hsol_U := (solvesRayleighBurnsEigenproblem_burnsBasis_iff hd.le hg hU).mpr hburns
    have h0_mem : (0 : ℝ) ∈ Icc (-d) 0 := ⟨by linarith, le_rfl⟩
    have hev : ∀ y ∈ Ioo (-d - δ) δ, burnsBasisExt U q d c =ᶠ[𝓝 y] burnsBasis U d c :=
      fun y hy ↦ (burnsBasis_eventuallyEq_ext c hd.le hδ hq_eq y hy).symm
    have heq_Icc : ∀ y ∈ Icc (-d) 0, burnsBasisExt U q d c y = burnsBasis U d c y :=
      fun y hy ↦ (hev y ⟨by linarith [hy.1], by linarith [hy.2]⟩).eq_of_nhds
    refine ⟨burnsBasisExt U q d c, contDiff_burnsBasisExt d c hU hq hq_pos,
      ⟨0, h0_mem, (heq_Icc 0 h0_mem).symm ▸ burnsBasis_zero_ne_zero hd hU.continuous.continuousOn
        hburns.1⟩, hburns.1, fun y hy ↦ ?_,
      by rw [heq_Icc (-d) ⟨le_rfl, by linarith⟩]; exact hsol_U.2.2.1, ?_⟩
    · have hy_mem : y ∈ Ioo (-d - δ) δ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hev2 : deriv (burnsBasisExt U q d c) =ᶠ[𝓝 y] deriv (burnsBasis U d c) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy_mem] with y' hy' using (hev y' hy').deriv_eq
      rw [hev2.deriv_eq, heq_Icc y hy]; exact hsol_U.2.1 y hy
    · rw [(hev 0 ⟨by linarith, hδ⟩).deriv_eq, heq_Icc 0 h0_mem]; exact hsol_U.2.2.2

/-! ### Monotonicity, convexity, and unique downstream and upstream Burns critical speeds -/

private lemma le_sSup_image_Icc {U : ℝ → ℝ} {d : ℝ} (hU : ContinuousOn U (Icc (-d) 0))
    {y : ℝ} (hy : y ∈ Icc (-d) 0) : U y ≤ sSup (U '' Icc (-d) 0) :=
  le_csSup (isCompact_Icc.image_of_continuousOn hU).bddAbove (mem_image_of_mem U hy)

private lemma sub_pos_of_gt_sSup {U : ℝ → ℝ} {d c : ℝ} (hU : ContinuousOn U (Icc (-d) 0))
    (hc : sSup (U '' Icc (-d) 0) < c) {y : ℝ} (hy : y ∈ Icc (-d) 0) : 0 < c - U y :=
  sub_pos.mpr ((le_sSup_image_Icc hU hy).trans_lt hc)

private lemma continuousOn_inv_sq_of_gt_sSup {U : ℝ → ℝ} {d c : ℝ}
    (hU : ContinuousOn U (Icc (-d) 0)) (hc : sSup (U '' Icc (-d) 0) < c) :
    ContinuousOn (fun y ↦ 1 / (U y - c) ^ 2) (Icc (-d) 0) :=
  continuousOn_const.div ((hU.sub continuousOn_const).pow 2) fun _ hy ↦
    pow_ne_zero 2 (sub_ne_zero.mpr ((le_sSup_image_Icc hU hy).trans_lt hc).ne)

private lemma intervalIntegrable_inv_sq_of_gt_sSup {U : ℝ → ℝ} {d c : ℝ} (hd : 0 ≤ d)
    (hU : ContinuousOn U (Icc (-d) 0)) (hc : sSup (U '' Icc (-d) 0) < c) :
    IntervalIntegrable (fun y ↦ 1 / (U y - c) ^ 2) volume (-d) 0 :=
  ((uIcc_of_le (neg_nonpos.mpr hd)).symm ▸ continuousOn_inv_sq_of_gt_sSup hU hc).intervalIntegrable

/-- For $d > 0$, continuous $U$ on $[-d, 0]$, and $c > \sup_{[-d, 0]} U$, `burnsIntegral` is
positive. -/
theorem burnsIntegral_pos_of_gt_sSup {U : ℝ → ℝ} {d c : ℝ} (hd : 0 < d)
    (hU : ContinuousOn U (Icc (-d) 0)) (hc : sSup (U '' Icc (-d) 0) < c) :
    0 < burnsIntegral U d c :=
  burnsIntegral_pos hd hU fun _ hy ↦ ((le_sSup_image_Icc hU hy).trans_lt hc).ne

/-- For $d \ge 0$, continuous $U$ on $[-d, 0]$, and $c > \sup_{[-d, 0]} U$,
$I_{\mathrm{Burns}}(U, d, c) \le d / (c - \sup_{[-d, 0]} U)^2$. -/
theorem burnsIntegral_le_div_sq_of_gt_sSup {U : ℝ → ℝ} {d c : ℝ} (hd : 0 ≤ d)
    (hU : ContinuousOn U (Icc (-d) 0)) (hc : sSup (U '' Icc (-d) 0) < c) :
    burnsIntegral U d c ≤ d / (c - sSup (U '' Icc (-d) 0)) ^ 2 := by
  set M := sSup (U '' Icc (-d) 0); rw [burnsIntegral_apply]
  refine (intervalIntegral.integral_mono_on (by linarith)
    (intervalIntegrable_inv_sq_of_gt_sSup hd hU hc) (continuous_const.intervalIntegrable (-d) 0)
    fun y hy ↦ one_div_le_one_div_of_le (sq_pos_of_pos (sub_pos.mpr hc))
      (by nlinarith [le_sSup_image_Icc hU hy, sub_pos.mpr hc])).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- For $d > 0$, $g > 0$, and continuous $U$ on $[-d, 0]$,
$I_{\mathrm{Burns}}(U, d, \sup_{[-d, 0]} U + \sqrt{g d}) \le 1 / g$. -/
theorem burnsIntegral_add_sqrt_le_inv_gravity {U : ℝ → ℝ} {d g : ℝ} (hd : 0 < d) (hg : 0 < g)
    (hU : ContinuousOn U (Icc (-d) 0)) :
    burnsIntegral U d (sSup (U '' Icc (-d) 0) + Real.sqrt (g * d)) ≤ 1 / g := by
  have hle := burnsIntegral_le_div_sq_of_gt_sSup hd.le hU
    (lt_add_of_pos_right _ (Real.sqrt_pos.mpr (mul_pos hg hd)))
  rw [add_sub_cancel_left, Real.sq_sqrt (mul_pos hg hd).le] at hle
  exact hle.trans_eq (by field_simp [hd.ne', hg.ne'])

/-- For $d \ge 0$ and continuous $U$ on $[-d, 0]$, $\lim_{c \to +\infty} I_{\mathrm{Burns}} = 0$. -/
theorem tendsto_burnsIntegral_atTop {U : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hU : ContinuousOn U (Icc (-d) 0)) : Tendsto (burnsIntegral U d) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; set M := sSup (U '' Icc (-d) 0)
  refine ⟨M + 1 + Real.sqrt (d / ε), fun c hc ↦ ?_⟩
  have hcM_pos : 0 < c - M := by linarith [Real.sqrt_nonneg (d / ε)]
  have hnonneg : 0 ≤ burnsIntegral U d c := by
    rw [burnsIntegral_apply]
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ one_div_nonneg.mpr (sq_nonneg _)
  have hsq_gt : d / ε < (c - M) ^ 2 := by
    nlinarith [Real.sq_sqrt (div_nonneg hd hε.le), Real.sqrt_nonneg (d / ε)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact (burnsIntegral_le_div_sq_of_gt_sSup hd hU (sub_pos.mp hcM_pos)).trans_lt
    ((div_lt_iff₀ (sq_pos_of_pos hcM_pos)).mpr (by linarith [(div_lt_iff₀ hε).mp hsq_gt]))

/-- For $d \ge 0$ and continuous $U$ on $[-d, 0]$, `burnsIntegral U d` is continuous on
$(\sup_{[-d, 0]} U, +\infty)$. -/
theorem continuousOn_burnsIntegral_Ioi {U : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hU : ContinuousOn U (Icc (-d) 0)) :
    ContinuousOn (burnsIntegral U d) (Ioi (sSup (U '' Icc (-d) 0))) := by
  set M := sSup (U '' Icc (-d) 0); intro c₀ (hc₀ : M < c₀)
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  set δ := (c₀ - M) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hc₀)
  have hK : 0 < 2 * d / δ ^ 3 + 1 := by positivity
  refine ⟨min δ (ε / (2 * d / δ ^ 3 + 1)), lt_min hδ (div_pos hε hK), fun {c} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hcM : M + δ < c := by
    have h := neg_lt_of_abs_lt (hdist.trans_le (min_le_left _ _)); dsimp only [δ] at h ⊢; linarith
  have hpt : ∀ y ∈ uIoc (-d) 0,
      ‖1 / (U y - c) ^ 2 - 1 / (U y - c₀) ^ 2‖ ≤ |c - c₀| * (2 / δ ^ 3) := fun y hy ↦ by
    rw [uIoc_of_le (by linarith)] at hy
    have hyM : U y ≤ M := le_sSup_image_Icc hU ⟨hy.1.le, hy.2⟩
    set a := c - U y; set b := c₀ - U y
    have ha : δ ≤ a := by dsimp only [a]; linarith
    have hb : δ ≤ b := by dsimp only [b, δ]; linarith
    have ha_pos : 0 < a := hδ.trans_le ha; have hb_pos : 0 < b := hδ.trans_le hb
    have hid : 1 / (U y - c) ^ 2 - 1 / (U y - c₀) ^ 2 =
        (c₀ - c) * (1 / (a * b ^ 2) + 1 / (a ^ 2 * b)) := by
      rw [show (U y - c) ^ 2 = a ^ 2 by dsimp only [a]; ring,
        show (U y - c₀) ^ 2 = b ^ 2 by dsimp only [b]; ring,
        show c₀ - c = b - a by dsimp only [a, b]; ring]; field_simp [ha_pos.ne', hb_pos.ne']; ring
    have h1 := one_div_le_one_div_of_le (pow_pos hδ 3)
      (show δ ^ 3 ≤ a * b ^ 2 by nlinarith [show δ ^ 2 ≤ b ^ 2 by nlinarith])
    have h2 := one_div_le_one_div_of_le (pow_pos hδ 3)
      (show δ ^ 3 ≤ a ^ 2 * b by nlinarith [show δ ^ 2 ≤ a ^ 2 by nlinarith])
    have hsum : 0 ≤ 1 / (a * b ^ 2) + 1 / (a ^ 2 * b) := add_nonneg
      (one_div_nonneg.mpr (mul_nonneg ha_pos.le (sq_nonneg b)))
      (one_div_nonneg.mpr (mul_nonneg (sq_nonneg a) hb_pos.le))
    rw [Real.norm_eq_abs, hid, abs_mul, abs_sub_comm c₀ c, abs_of_nonneg hsum]
    exact mul_le_mul_of_nonneg_left (by linarith [show 1 / δ ^ 3 + 1 / δ ^ 3 = 2 / δ ^ 3 by ring])
      (abs_nonneg _)
  have hdiff : burnsIntegral U d c - burnsIntegral U d c₀ =
      ∫ y in (-d)..0, (1 / (U y - c) ^ 2 - 1 / (U y - c₀) ^ 2) := by
    rw [burnsIntegral_apply, burnsIntegral_apply, ← intervalIntegral.integral_sub
      (intervalIntegrable_inv_sq_of_gt_sSup hd hU (by linarith))
      (intervalIntegrable_inv_sq_of_gt_sSup hd hU hc₀)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [← hdiff, Real.norm_eq_abs, sub_neg_eq_add, zero_add, abs_of_nonneg hd] at hnorm
  have hle2 : |c - c₀| * (2 / δ ^ 3) * d ≤ |c - c₀| * (2 * d / δ ^ 3 + 1) := by
    rw [show |c - c₀| * (2 / δ ^ 3) * d = |c - c₀| * (2 * d / δ ^ 3) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  exact (hnorm.trans hle2).trans_lt ((lt_div_iff₀ hK).mp (hdist.trans_le (min_le_right _ _)))

/-- For $d > 0$ and continuous $U$ on $[-d, 0]$, `burnsIntegral U d` strictly decreases on
$(\sup_{[-d, 0]} U, +\infty)$. -/
theorem strictAntiOn_burnsIntegral_Ioi {U : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hU : ContinuousOn U (Icc (-d) 0)) :
    StrictAntiOn (burnsIntegral U d) (Ioi (sSup (U '' Icc (-d) 0))) := by
  intro c₁ hc₁ c₂ hc₂ hc₁₂
  rw [← sub_pos, burnsIntegral_apply, burnsIntegral_apply, ← intervalIntegral.integral_sub
    (intervalIntegrable_inv_sq_of_gt_sSup hd.le hU hc₁)
    (intervalIntegrable_inv_sq_of_gt_sSup hd.le hU hc₂)]
  have hpt : ∀ y ∈ Icc (-d) 0, 0 < 1 / (U y - c₁) ^ 2 - 1 / (U y - c₂) ^ 2 := fun y hy ↦ by
    have h₁ : 0 < c₁ - U y := sub_pos_of_gt_sSup hU hc₁ hy
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_ne_zero (by linarith)) (by nlinarith))
  exact intervalIntegral.integral_pos (neg_lt_zero.mpr hd)
    ((continuousOn_inv_sq_of_gt_sSup hU hc₁).sub (continuousOn_inv_sq_of_gt_sSup hU hc₂))
    (fun y hy ↦ (hpt y ⟨hy.1.le, hy.2⟩).le) ⟨0, ⟨by linarith, le_rfl⟩, hpt 0 ⟨by linarith, le_rfl⟩⟩

/-- For $d > 0$ and continuous $U$ on $[-d, 0]$, `burnsIntegral U d` is strictly convex on
$(\sup_{[-d, 0]} U, +\infty)$. -/
theorem strictConvexOn_burnsIntegral_Ioi {U : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hU : ContinuousOn U (Icc (-d) 0)) :
    StrictConvexOn ℝ (Ioi (sSup (U '' Icc (-d) 0))) (burnsIntegral U d) := by
  refine ⟨convex_Ioi _, fun c₁ hc₁ c₂ hc₂ hne a b ha hb hab ↦ ?_⟩
  have hcomb : a * c₁ + b * c₂ ∈ Ioi (sSup (U '' Icc (-d) 0)) :=
    convex_Ioi _ hc₁ hc₂ ha.le hb.le hab
  simp only [smul_eq_mul]
  rw [← sub_pos, burnsIntegral_apply, burnsIntegral_apply, burnsIntegral_apply,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((intervalIntegrable_inv_sq_of_gt_sSup hd.le hU hc₁).const_mul a)
      ((intervalIntegrable_inv_sq_of_gt_sSup hd.le hU hc₂).const_mul b),
    ← intervalIntegral.integral_sub
      (((intervalIntegrable_inv_sq_of_gt_sSup hd.le hU hc₁).const_mul a).add
        ((intervalIntegrable_inv_sq_of_gt_sSup hd.le hU hc₂).const_mul b))
      (intervalIntegrable_inv_sq_of_gt_sSup hd.le hU hcomb)]
  have hcont : ContinuousOn (fun y ↦ a * (1 / (U y - c₁) ^ 2) + b * (1 / (U y - c₂) ^ 2) -
      1 / (U y - (a * c₁ + b * c₂)) ^ 2) (Icc (-d) 0) :=
    ((continuousOn_const.mul (continuousOn_inv_sq_of_gt_sSup hU hc₁)).add
      (continuousOn_const.mul (continuousOn_inv_sq_of_gt_sSup hU hc₂))).sub
      (continuousOn_inv_sq_of_gt_sSup hU hcomb)
  have hpt : ∀ y ∈ Icc (-d) 0, 0 < a * (1 / (U y - c₁) ^ 2) + b * (1 / (U y - c₂) ^ 2) -
      1 / (U y - (a * c₁ + b * c₂)) ^ 2 := fun y hy ↦ by
    have ht₁ : 0 < c₁ - U y := sub_pos_of_gt_sSup hU hc₁ hy
    have ht₂ : 0 < c₂ - U y := sub_pos_of_gt_sSup hU hc₂ hy
    have ht : 0 < a * (c₁ - U y) + b * (c₂ - U y) := by positivity
    have hsq : 0 < (c₁ - c₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hid : a * (1 / (U y - c₁) ^ 2) + b * (1 / (U y - c₂) ^ 2) -
        1 / (U y - (a * c₁ + b * c₂)) ^ 2 =
        a * b * (c₁ - c₂) ^ 2 * (a * (c₁ - U y) ^ 2 + 2 * (c₁ - U y) * (c₂ - U y) +
          b * (c₂ - U y) ^ 2) / ((c₁ - U y) ^ 2 * (c₂ - U y) ^ 2 *
            (a * (c₁ - U y) + b * (c₂ - U y)) ^ 2) := by
      rw [show (U y - c₁) ^ 2 = (c₁ - U y) ^ 2 by ring,
        show (U y - c₂) ^ 2 = (c₂ - U y) ^ 2 by ring,
        show (U y - (a * c₁ + b * c₂)) ^ 2 = (a * (c₁ - U y) + b * (c₂ - U y)) ^ 2 by
          rw [show U y - (a * c₁ + b * c₂) = -(a * (c₁ - U y) + b * (c₂ - U y)) by
            linear_combination -U y * hab]; ring]
      field_simp [ht₁.ne', ht₂.ne', ht.ne']; rw [show b = 1 - a by linarith]; ring
    rw [hid]; positivity
  exact intervalIntegral.integral_pos (neg_lt_zero.mpr hd) hcont
    (fun y hy ↦ (hpt y ⟨hy.1.le, hy.2⟩).le) ⟨0, ⟨by linarith, le_rfl⟩, hpt 0 ⟨by linarith, le_rfl⟩⟩

/-- For $d > 0$, $g > 0$, and continuous $U$ on $[-d, 0]$, any Burns speed $c > \sup_{[-d, 0]} U$
satisfies $c \le \sup_{[-d, 0]} U + \sqrt{g d}$. -/
theorem downstream_burnsSpeed_le_sSup_add_sqrt {U : ℝ → ℝ} {d g c : ℝ} (hd : 0 < d) (hg : 0 < g)
    (hU : ContinuousOn U (Icc (-d) 0)) (hc : sSup (U '' Icc (-d) 0) < c)
    (hburns : SatisfiesBurnsCondition U d g c) :
    c ≤ sSup (U '' Icc (-d) 0) + Real.sqrt (g * d) := by
  by_contra hgt; push Not at hgt
  have hmem1 : sSup (U '' Icc (-d) 0) + Real.sqrt (g * d) ∈ Ioi (sSup (U '' Icc (-d) 0)) :=
    lt_add_of_pos_right _ (Real.sqrt_pos.mpr (mul_pos hg hd))
  linarith [strictAntiOn_burnsIntegral_Ioi hd hU hmem1 hc hgt,
    burnsIntegral_add_sqrt_le_inv_gravity hd hg hU, hburns.2]

/-- For $d > 0$ and Lipschitz $U$ on $[-d, 0]$, `burnsIntegral` diverges at $(\sup U)^+$. -/
theorem tendsto_burnsIntegral_nhdsWithin_sSup_atTop {U : ℝ → ℝ} {d : ℝ} {L : ℝ≥0} (hd : 0 < d)
    (hLip : LipschitzOnWith L U (Icc (-d) 0)) :
    Tendsto (burnsIntegral U d) (𝓝[>] (sSup (U '' Icc (-d) 0))) atTop := by
  have hU := hLip.continuousOn; set M := sSup (U '' Icc (-d) 0)
  obtain ⟨y₀, hy₀, hy₀_eq⟩ : M ∈ U '' Icc (-d) 0 :=
    (isCompact_Icc.image_of_continuousOn hU).sSup_mem
      ⟨U 0, mem_image_of_mem U ⟨by linarith, le_rfl⟩⟩
  rw [Filter.tendsto_atTop]; intro B
  set B' := max B 1; have hB' : 0 < B' := lt_of_lt_of_le one_pos (le_max_right B 1)
  set K : ℝ := (L : ℝ) + 1; have hK : 0 < K := add_pos_of_nonneg_of_pos L.coe_nonneg one_pos
  have hδ : 0 < min (d / 2 * K) (1 / (4 * K * B')) :=
    lt_min (mul_pos (half_pos hd) hK) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right M hδ)] with c hc
  set ε := c - M; have hε_pos : 0 < ε := sub_pos.mpr hc.1
  have hε_lt : ε < min (d / 2 * K) (1 / (4 * K * B')) := by dsimp only [ε]; linarith [hc.2]
  set r := ε / K; have hr_pos : 0 < r := div_pos hε_pos hK
  have hr_le : r ≤ d / 2 := (div_le_iff₀ hK).mpr (hε_lt.le.trans (min_le_left _ _))
  obtain ⟨a, b, ha_ge, hab, hb_le, hlen, hdist⟩ :
      ∃ a b : ℝ, -d ≤ a ∧ a ≤ b ∧ b ≤ 0 ∧ b - a = r ∧ ∀ y ∈ Icc a b, |y - y₀| ≤ r :=
    (le_or_gt y₀ (-d / 2)).elim
      (fun _ ↦ ⟨y₀, y₀ + r, hy₀.1, by linarith, by linarith, by ring, fun y hy ↦ by
        rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]⟩)
      fun _ ↦ ⟨y₀ - r, y₀, by linarith, by linarith, hy₀.2, by ring, fun y hy ↦ by
        rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.1]⟩
  have hbound_ab : ∀ y ∈ Icc a b, 1 / (4 * ε ^ 2) ≤ 1 / (U y - c) ^ 2 := fun y hy ↦ by
    have hy_Icc : y ∈ Icc (-d) 0 := ⟨ha_ge.trans hy.1, hy.2.trans hb_le⟩
    have hlip_y := lipschitzOnWith_iff_dist_le_mul.mp hLip y hy_Icc y₀ hy₀
    rw [Real.dist_eq, Real.dist_eq, hy₀_eq] at hlip_y
    have h1 : M - U y ≤ |U y - M| := by rw [abs_sub_comm]; exact le_abs_self _
    have hMU := h1.trans (hlip_y.trans (mul_le_mul_of_nonneg_left (hdist y hy) L.coe_nonneg))
    have hcU_le : c - U y ≤ 2 * ε := by
      have hLK : (L : ℝ) ≤ K := by dsimp only [K]; linarith
      dsimp only [ε] at *; nlinarith [mul_div_cancel₀ (c - M) hK.ne']
    have hcU_pos := sub_pos_of_gt_sSup hU hc.1 hy_Icc
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (by linarith)) (by nlinarith)
  have hcont_ab : ContinuousOn (fun y ↦ 1 / (U y - c) ^ 2) (uIcc a b) := (uIcc_of_le hab).symm ▸
    (continuousOn_inv_sq_of_gt_sSup hU hc.1).mono (Icc_subset_Icc ha_ge hb_le)
  have hmono_int : 1 / (4 * K * ε) ≤ burnsIntegral U d c := by
    rw [← show (∫ _ in a..b, 1 / (4 * ε ^ 2)) = 1 / (4 * K * ε) by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]; dsimp only [r]
      field_simp [hK.ne', hε_pos.ne'],
      burnsIntegral_apply]
    exact (intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable a b)
      hcont_ab.intervalIntegrable hbound_ab).trans (intervalIntegral.integral_mono_interval
        ha_ge hab hb_le (Eventually.of_forall fun _ ↦ one_div_nonneg.mpr (sq_nonneg _))
        (intervalIntegrable_inv_sq_of_gt_sSup hd.le hU hc.1))
  have hge_B' : B' ≤ 1 / (4 * K * ε) := (le_div_iff₀ (by positivity)).mpr (by
    have h2 := mul_le_mul_of_nonneg_left (hε_lt.le.trans (min_le_right _ _))
      (by positivity : (0 : ℝ) ≤ 4 * K * B')
    linarith [show 4 * K * B' * (1 / (4 * K * B')) = 1 by field_simp [hK.ne', hB'.ne']])
  exact (le_max_left B 1).trans (hge_B'.trans hmono_int)

/-- Unique downstream Burns critical speed for $d > 0$, $g > 0$, and Lipschitz $U$ on $[-d, 0]$. -/
theorem existsUnique_downstream_burnsSpeed {U : ℝ → ℝ} {d g : ℝ} {L : ℝ≥0} (hd : 0 < d)
    (hg : 0 < g) (hLip : LipschitzOnWith L U (Icc (-d) 0)) :
    ∃! c : ℝ, sSup (U '' Icc (-d) 0) < c ∧ SatisfiesBurnsCondition U d g c := by
  have hU : ContinuousOn U (Icc (-d) 0) := hLip.continuousOn; set M := sSup (U '' Icc (-d) 0)
  obtain ⟨c₁, hc₁_ge, hc₁_gt⟩ :=
    ((Filter.tendsto_atTop.mp (tendsto_burnsIntegral_nhdsWithin_sSup_atTop hd hLip) (1 / g)).and
      self_mem_nhdsWithin).exists
  set c₂ := M + Real.sqrt (g * d)
  have hc₂_gt : M < c₂ := lt_add_of_pos_right M (Real.sqrt_pos.mpr (mul_pos hg hd))
  have hc₂_le : burnsIntegral U d c₂ ≤ 1 / g := burnsIntegral_add_sqrt_le_inv_gravity hd hg hU
  have hanti := strictAntiOn_burnsIntegral_Ioi hd hU
  have hc₁₂ : c₁ ≤ c₂ := by by_contra hlt; push Not at hlt; linarith [hanti hc₂_gt hc₁_gt hlt]
  obtain ⟨cp, hcp_Icc, hcp_eq⟩ := intermediate_value_Icc' hc₁₂
    ((continuousOn_burnsIntegral_Ioi hd.le hU).mono fun _ hc ↦ lt_of_lt_of_le hc₁_gt hc.1)
    ⟨hc₂_le, hc₁_ge⟩
  have hcp_gt : M < cp := lt_of_lt_of_le hc₁_gt hcp_Icc.1
  exact ⟨cp, ⟨hcp_gt, fun _ hy ↦ ((le_sSup_image_Icc hU hy).trans_lt hcp_gt).ne, hcp_eq⟩,
    fun _ ⟨hc'_gt, hc'_burns⟩ ↦ hanti.injOn hc'_gt hcp_gt (hc'_burns.2.trans hcp_eq.symm)⟩

/-- Reflection symmetry $I_{\mathrm{Burns}}(-U, d, -c) = I_{\mathrm{Burns}}(U, d, c)$. -/
theorem burnsIntegral_neg (U : ℝ → ℝ) (d c : ℝ) :
    burnsIntegral (fun y ↦ -U y) d (-c) = burnsIntegral U d c := by
  rw [burnsIntegral_apply, burnsIntegral_apply]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring_nf

/-- Reflection symmetry of `SatisfiesBurnsCondition` under $(U, c) \mapsto (-U, -c)$. -/
theorem satisfiesBurnsCondition_neg_iff {U : ℝ → ℝ} {d g c : ℝ} :
    SatisfiesBurnsCondition (fun y ↦ -U y) d g (-c) ↔ SatisfiesBurnsCondition U d g c := by
  rw [satisfiesBurnsCondition_iff, satisfiesBurnsCondition_iff, burnsIntegral_neg]
  exact and_congr_left fun _ ↦ forall₂_congr fun _ _ ↦ neg_inj.ne

open scoped Pointwise in
private lemma sSup_image_neg (U : ℝ → ℝ) (d : ℝ) :
    sSup ((fun y ↦ -U y) '' Icc (-d) 0) = -sInf (U '' Icc (-d) 0) := by
  have himg : ((fun y ↦ -U y) '' Icc (-d) 0) = -(U '' Icc (-d) 0) := by
    ext z; simp only [mem_image, Set.mem_neg]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by linarith⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by linarith⟩⟩
  rw [himg, Real.sSup_neg]

private lemma lipschitzOnWith_neg {U : ℝ → ℝ} {s : Set ℝ} {L : ℝ≥0}
    (hLip : LipschitzOnWith L U s) : LipschitzOnWith L (fun y ↦ -U y) s := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hLip ⊢
  intro x hx y hy; simpa only [dist_neg_neg] using hLip x hx y hy

/-- For $d \ge 0$ and continuous $U$ on $[-d, 0]$, `burnsIntegral U d` is continuous on
$(-\infty, \inf_{[-d, 0]} U)$. -/
theorem continuousOn_burnsIntegral_Iio {U : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hU : ContinuousOn U (Icc (-d) 0)) :
    ContinuousOn (burnsIntegral U d) (Iio (sInf (U '' Icc (-d) 0))) := by
  have hcont := continuousOn_burnsIntegral_Ioi hd (show ContinuousOn (fun y ↦ -U y) _ from hU.neg)
  rw [sSup_image_neg] at hcont
  have hmaps : MapsTo (fun c : ℝ ↦ -c) (Iio (sInf (U '' Icc (-d) 0)))
      (Ioi (-sInf (U '' Icc (-d) 0))) := fun _ hc ↦ neg_lt_neg hc
  exact (hcont.comp continuousOn_neg hmaps).congr fun c _ ↦ (burnsIntegral_neg U d c).symm

/-- For $d > 0$ and continuous $U$ on $[-d, 0]$, `burnsIntegral U d` strictly increases on
$(-\infty, \inf_{[-d, 0]} U)$. -/
theorem strictMonoOn_burnsIntegral_Iio {U : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hU : ContinuousOn U (Icc (-d) 0)) :
    StrictMonoOn (burnsIntegral U d) (Iio (sInf (U '' Icc (-d) 0))) := by
  intro c₁ hc₁ c₂ hc₂ hc₁₂
  have hanti := strictAntiOn_burnsIntegral_Ioi hd (show ContinuousOn (fun y ↦ -U y) _ from hU.neg)
  rw [sSup_image_neg] at hanti
  have hlt := hanti (show -sInf (U '' Icc (-d) 0) < -c₂ from neg_lt_neg hc₂)
    (show -sInf (U '' Icc (-d) 0) < -c₁ from neg_lt_neg hc₁) (neg_lt_neg hc₁₂)
  rwa [burnsIntegral_neg, burnsIntegral_neg] at hlt

/-- For $d \ge 0$ and continuous $U$ on $[-d, 0]$, $\lim_{c \to -\infty} I_{\mathrm{Burns}} = 0$. -/
theorem tendsto_burnsIntegral_atBot {U : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hU : ContinuousOn U (Icc (-d) 0)) : Tendsto (burnsIntegral U d) atBot (𝓝 0) :=
  ((tendsto_burnsIntegral_atTop hd (show ContinuousOn (fun y ↦ -U y) _ from hU.neg)).comp
    tendsto_neg_atBot_atTop).congr fun c ↦ burnsIntegral_neg U d c

/-- For $d > 0$ and Lipschitz $U$ on $[-d, 0]$, `burnsIntegral` diverges at $(\inf U)^-$. -/
theorem tendsto_burnsIntegral_nhdsWithin_sInf_atTop {U : ℝ → ℝ} {d : ℝ} {L : ℝ≥0} (hd : 0 < d)
    (hLip : LipschitzOnWith L U (Icc (-d) 0)) :
    Tendsto (burnsIntegral U d) (𝓝[<] (sInf (U '' Icc (-d) 0))) atTop := by
  have htend := tendsto_burnsIntegral_nhdsWithin_sSup_atTop hd (lipschitzOnWith_neg hLip)
  rw [sSup_image_neg] at htend
  have hmap : Tendsto (fun c : ℝ ↦ -c) (𝓝[<] (sInf (U '' Icc (-d) 0)))
      (𝓝[>] (-sInf (U '' Icc (-d) 0))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto _).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hc ↦ neg_lt_neg hc)
  exact (htend.comp hmap).congr fun c ↦ burnsIntegral_neg U d c

/-- For $d > 0$, $g > 0$, and continuous $U$ on $[-d, 0]$, any Burns speed $c < \inf_{[-d, 0]} U$
satisfies $\inf_{[-d, 0]} U - \sqrt{g d} \le c$. -/
theorem sInf_sub_sqrt_le_upstream_burnsSpeed {U : ℝ → ℝ} {d g c : ℝ} (hd : 0 < d) (hg : 0 < g)
    (hU : ContinuousOn U (Icc (-d) 0)) (hc : c < sInf (U '' Icc (-d) 0))
    (hburns : SatisfiesBurnsCondition U d g c) :
    sInf (U '' Icc (-d) 0) - Real.sqrt (g * d) ≤ c := by
  have hgt : sSup ((fun y ↦ -U y) '' Icc (-d) 0) < -c := (sSup_image_neg U d).symm ▸ neg_lt_neg hc
  have hneg : ContinuousOn (fun y ↦ -U y) (Icc (-d) 0) := hU.neg
  have hle := downstream_burnsSpeed_le_sSup_add_sqrt hd hg hneg hgt
    (satisfiesBurnsCondition_neg_iff.mpr hburns)
  rw [sSup_image_neg] at hle; linarith

/-- Unique upstream Burns critical speed for $d > 0$, $g > 0$, and Lipschitz $U$ on $[-d, 0]$. -/
theorem existsUnique_upstream_burnsSpeed {U : ℝ → ℝ} {d g : ℝ} {L : ℝ≥0} (hd : 0 < d)
    (hg : 0 < g) (hLip : LipschitzOnWith L U (Icc (-d) 0)) :
    ∃! c : ℝ, c < sInf (U '' Icc (-d) 0) ∧ SatisfiesBurnsCondition U d g c := by
  obtain ⟨cp, ⟨hcp_gt, hcp_burns⟩, hcp_uniq⟩ :=
    existsUnique_downstream_burnsSpeed hd hg (lipschitzOnWith_neg hLip)
  rw [sSup_image_neg] at hcp_gt hcp_uniq
  exact ⟨-cp, ⟨by linarith, satisfiesBurnsCondition_neg_iff.mp (by simpa using hcp_burns)⟩,
    fun c' ⟨hc'_lt, hc'_burns⟩ ↦ by
      linarith [hcp_uniq (-c') ⟨neg_lt_neg hc'_lt, satisfiesBurnsCondition_neg_iff.mpr hc'_burns⟩]⟩

/-! ### Constant-vorticity shear currents and quadratic Burns critical speeds -/

/-- Affine shear profile $U_\gamma(y) = -\gamma y$ of constant vorticity $\gamma \in \mathbb{R}$. -/
def constVorticityShear (γ y : ℝ) : ℝ := -γ * y

/-- Definitional function formula for `constVorticityShear`. -/
lemma constVorticityShear_def (γ : ℝ) : constVorticityShear γ = fun y ↦ -γ * y := rfl

/-- Pointwise evaluation of `constVorticityShear`. -/
@[simp, grind =]
lemma constVorticityShear_apply (γ y : ℝ) : constVorticityShear γ y = -γ * y := rfl

/-- Planar scalar vorticity of $(U_\gamma(y), 0)$ equals the constant $\gamma$. -/
theorem curriedScalarCurl2D_constVorticityShear (γ x y : ℝ) :
    curriedScalarCurl2D (fun _ y' ↦ constVorticityShear γ y') (fun _ _ ↦ 0) x y = γ := by
  have hd : HasDerivAt (constVorticityShear γ) (-γ * 1) y := (hasDerivAt_id' y).const_mul (-γ)
  rw [curriedScalarCurl2D_shear, hd.deriv, mul_one, neg_neg]

/-- Downstream root $\frac{1}{2}(\gamma d + \sqrt{\gamma^2 d^2 + 4 g d})$ for $U_\gamma$. -/
def constVorticitySpeedPlus (γ g d : ℝ) : ℝ :=
  (γ * d + Real.sqrt (γ ^ 2 * d ^ 2 + 4 * g * d)) / 2

/-- Definitional function formula for `constVorticitySpeedPlus`. -/
lemma constVorticitySpeedPlus_def (γ g : ℝ) :
    constVorticitySpeedPlus γ g = fun d ↦ (γ * d + Real.sqrt (γ ^ 2 * d ^ 2 + 4 * g * d)) / 2 := rfl

/-- Pointwise evaluation of `constVorticitySpeedPlus`. -/
@[simp, grind =] lemma constVorticitySpeedPlus_apply (γ g d : ℝ) :
    constVorticitySpeedPlus γ g d = (γ * d + Real.sqrt (γ ^ 2 * d ^ 2 + 4 * g * d)) / 2 := rfl

/-- Upstream root $\frac{1}{2}(\gamma d - \sqrt{\gamma^2 d^2 + 4 g d})$ for $U_\gamma$. -/
def constVorticitySpeedMinus (γ g d : ℝ) : ℝ :=
  (γ * d - Real.sqrt (γ ^ 2 * d ^ 2 + 4 * g * d)) / 2

/-- Definitional function formula for `constVorticitySpeedMinus`. -/
lemma constVorticitySpeedMinus_def (γ g : ℝ) : constVorticitySpeedMinus γ g =
    fun d ↦ (γ * d - Real.sqrt (γ ^ 2 * d ^ 2 + 4 * g * d)) / 2 := rfl

/-- Pointwise evaluation of `constVorticitySpeedMinus`. -/
@[simp, grind =] lemma constVorticitySpeedMinus_apply (γ g d : ℝ) :
    constVorticitySpeedMinus γ g d = (γ * d - Real.sqrt (γ ^ 2 * d ^ 2 + 4 * g * d)) / 2 := rfl

/-- For $d \ge 0$, $U_\gamma \neq c$ on $[-d, 0]$ iff $c < \min(0, \gamma d)$ or
$\max(0, \gamma d) < c$. -/
theorem constVorticityShear_ne_iff {γ d c : ℝ} (hd : 0 ≤ d) :
    (∀ y ∈ Icc (-d) 0, constVorticityShear γ y ≠ c) ↔ c < min 0 (γ * d) ∨ max 0 (γ * d) < c := by
  have hcont : ContinuousOn (constVorticityShear γ) (uIcc (-d) 0) := by
    rw [constVorticityShear_def]; fun_prop
  refine ⟨fun hne ↦ ?_, fun hout y hy hEq ↦ ?_⟩
  · by_contra hmid; push Not at hmid
    have hmem : c ∈ uIcc (constVorticityShear γ (-d)) (constVorticityShear γ 0) := by
      rw [constVorticityShear_apply, constVorticityShear_apply,
        show -γ * -d = γ * d by ring, mul_zero, uIcc_comm]
      exact hmid
    obtain ⟨y, hy, hyc⟩ := intermediate_value_uIcc hcont hmem
    exact hne y (uIcc_of_le (neg_nonpos.mpr hd) ▸ hy) hyc
  · rw [constVorticityShear_apply] at hEq
    rcases le_total 0 γ with hγ | hγ <;> rcases hout with hlt | hgt
    · linarith [(lt_min_iff.mp hlt).1, mul_nonpos_of_nonneg_of_nonpos hγ hy.2]
    · linarith [(max_lt_iff.mp hgt).2, show -γ * y ≤ γ * d by nlinarith [hy.1]]
    · linarith [(lt_min_iff.mp hlt).2, show γ * d ≤ -γ * y by nlinarith [hy.1]]
    · linarith [(max_lt_iff.mp hgt).1, mul_nonneg_of_nonpos_of_nonpos hγ hy.2]

/-- Whenever $d \ge 0$ and $U_\gamma(y) \neq c$ on $[-d, 0]$, one has $c(c - \gamma d) > 0$. -/
theorem mul_sub_pos_of_constVorticityShear_ne {γ d c : ℝ} (hd : 0 ≤ d)
    (hne : ∀ y ∈ Icc (-d) 0, constVorticityShear γ y ≠ c) : 0 < c * (c - γ * d) :=
  ((constVorticityShear_ne_iff hd).mp hne).elim
    (fun hlt ↦ mul_pos_of_neg_of_neg (lt_min_iff.mp hlt).1 (sub_neg.mpr (lt_min_iff.mp hlt).2))
    fun hgt ↦ mul_pos (max_lt_iff.mp hgt).1 (sub_pos.mpr (max_lt_iff.mp hgt).2)

/-- For $d \ge 0$ and $U_\gamma \neq c$ on $[-d, 0]$, $I_{\mathrm{Burns}}(U_\gamma, d, c) =
d / (c(c - \gamma d))$. -/
theorem burnsIntegral_constVorticityShear {γ d c : ℝ} (hd : 0 ≤ d)
    (hne : ∀ y ∈ Icc (-d) 0, constVorticityShear γ y ≠ c) :
    burnsIntegral (constVorticityShear γ) d c = d / (c * (c - γ * d)) := by
  have hc0 : c ≠ 0 := fun h0 ↦ hne 0 ⟨by linarith, le_rfl⟩ (by simp [h0])
  have hcγ : c - γ * d ≠ 0 := fun hsub ↦
    hne (-d) ⟨le_rfl, by linarith⟩ (by rw [constVorticityShear_apply]; linarith)
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [burnsIntegral_apply]
    simp only [constVorticityShear_apply, neg_zero, zero_mul, zero_sub, even_two.neg_pow,
      intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul, sub_zero]
    ring
  · have hsub : uIcc (-d) 0 = Icc (-d) 0 := uIcc_of_le (by linarith)
    have hF : ∀ y ∈ uIcc (-d) 0, HasDerivAt (fun r ↦ -1 / (γ * (γ * r + c)))
        (1 / (constVorticityShear γ y - c) ^ 2) y := fun y hy ↦ by
      have hyc_ne : γ * y + c ≠ 0 := fun h0 ↦
        hne y (hsub ▸ hy) (by rw [constVorticityShear_apply]; linarith)
      exact ((hasDerivAt_const y (-1 : ℝ)).div
        ((((hasDerivAt_id' y).const_mul γ).add_const c).const_mul γ)
        (mul_ne_zero hγ hyc_ne)).congr_deriv (by
          rw [zero_mul, zero_sub, constVorticityShear_apply,
            show (-γ * y - c) ^ 2 = (γ * y + c) ^ 2 by ring]; field_simp [hγ, hyc_ne])
    have hcont : ContinuousOn (fun y ↦ 1 / (constVorticityShear γ y - c) ^ 2) (uIcc (-d) 0) :=
      hsub.symm ▸ continuousOn_const.div
        ((((continuous_const.mul continuous_id).continuousOn).sub continuousOn_const).pow 2)
        fun y hy ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hne y hy))
    rw [burnsIntegral_apply,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable, mul_zero,
      zero_add, show γ * (-d) + c = c - γ * d by ring]
    field_simp [hγ, hc0, hcγ]; ring

private lemma abs_lt_sqrt_constVorticity (γ : ℝ) {g d : ℝ} (hd : 0 < d) (hg : 0 < g) :
    |γ * d| < Real.sqrt (γ ^ 2 * d ^ 2 + 4 * g * d) :=
  Real.sqrt_sq_eq_abs (γ * d) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)

/-- For $d > 0$ and $g > 0$, $c_-(\gamma, g, d) < \min(0, \gamma d)$. -/
theorem constVorticitySpeedMinus_lt_min {γ g d : ℝ} (hd : 0 < d) (hg : 0 < g) :
    constVorticitySpeedMinus γ g d < min 0 (γ * d) := by
  obtain ⟨hneg, hpos⟩ := abs_lt.mp (abs_lt_sqrt_constVorticity γ hd hg)
  rw [constVorticitySpeedMinus_apply, lt_min_iff]; exact ⟨by linarith, by linarith⟩

/-- For $d > 0$ and $g > 0$, $\max(0, \gamma d) < c_+(\gamma, g, d)$. -/
theorem max_lt_constVorticitySpeedPlus {γ g d : ℝ} (hd : 0 < d) (hg : 0 < g) :
    max 0 (γ * d) < constVorticitySpeedPlus γ g d := by
  obtain ⟨hneg, hpos⟩ := abs_lt.mp (abs_lt_sqrt_constVorticity γ hd hg)
  rw [constVorticitySpeedPlus_apply, max_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- For $d > 0$ and $g > 0$, $(U_\gamma, c)$ satisfies Burns iff $c(c - \gamma d) = g d$. -/
theorem satisfiesBurnsCondition_constVorticityShear_iff_mul_eq {γ d g c : ℝ}
    (hd : 0 < d) (hg : 0 < g) :
    SatisfiesBurnsCondition (constVorticityShear γ) d g c ↔ c * (c - γ * d) = g * d := by
  refine ⟨fun hburns ↦ ?_, fun hquad ↦ ?_⟩
  · have hpos := mul_sub_pos_of_constVorticityShear_ne hd.le hburns.1
    have hI := hburns.2
    rw [burnsIntegral_constVorticityShear hd.le hburns.1, div_eq_div_iff hpos.ne' hg.ne'] at hI
    linarith
  · have hprod_pos : 0 < c * (c - γ * d) := hquad.symm ▸ mul_pos hg hd
    have hne : ∀ y ∈ Icc (-d) 0, constVorticityShear γ y ≠ c := fun y hy hEq ↦ by
      rw [constVorticityShear_apply] at hEq
      have hle : (-γ * y) * (-γ * y - γ * d) ≤ 0 := by
        rw [show (-γ * y) * (-γ * y - γ * d) = γ ^ 2 * (y * (y + d)) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ)
          (mul_nonpos_of_nonpos_of_nonneg hy.2 (by linarith [hy.1]))
      linarith [hEq ▸ hle]
    exact ⟨hne, by
      rw [burnsIntegral_constVorticityShear hd.le hne, hquad]; field_simp [hd.ne', hg.ne']⟩

/-- Quadratic classification of Burns critical speeds for constant-vorticity shear currents: for
$d > 0$ and $g > 0$, $(U_\gamma, c)$ satisfies `SatisfiesBurnsCondition` if and only if
$c = c_+(\gamma, g, d)$ or $c = c_-(\gamma, g, d)$. -/
theorem satisfiesBurnsCondition_constVorticityShear_iff {γ d g c : ℝ}
    (hd : 0 < d) (hg : 0 < g) : SatisfiesBurnsCondition (constVorticityShear γ) d g c ↔
      c = constVorticitySpeedPlus γ g d ∨ c = constVorticitySpeedMinus γ g d := by
  rw [satisfiesBurnsCondition_constVorticityShear_iff_mul_eq hd hg,
    constVorticitySpeedPlus_apply, constVorticitySpeedMinus_apply]
  set S := Real.sqrt (γ ^ 2 * d ^ 2 + 4 * g * d)
  have hfact : (c - (γ * d + S) / 2) * (c - (γ * d - S) / 2) = c * (c - γ * d) - g * d := by
    linear_combination -Real.sq_sqrt (show 0 ≤ γ ^ 2 * d ^ 2 + 4 * g * d by positivity) / 4
  rw [← sub_eq_zero, ← hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Non-vacuity and separating witnesses -/

/-- Positive witness: Couette flow $U_1(y) = -y$ on $d = 1$, $g = 2$ satisfies Burns at $c = 2$. -/
theorem satisfiesBurnsCondition_couette_two :
    SatisfiesBurnsCondition (constVorticityShear 1) 1 2 2 := by
  rw [satisfiesBurnsCondition_constVorticityShear_iff_mul_eq one_pos two_pos]; norm_num

/-- Negative witness: Couette flow $U_1(y) = -y$ on $d = 1$, $g = 2$ fails Burns at $c = 3$. -/
theorem not_satisfiesBurnsCondition_couette_three :
    ¬ SatisfiesBurnsCondition (constVorticityShear 1) 1 2 3 := by
  rw [satisfiesBurnsCondition_constVorticityShear_iff_mul_eq one_pos two_pos]; norm_num

/-- Positive witness: `burnsBasis` solves the $k = 0$ Rayleigh-Burns problem for $U_1$, $c = 2$. -/
theorem solvesRayleighBurnsEigenproblem_couette_two :
    SolvesRayleighBurnsEigenproblem (constVorticityShear 1) 1 2 2 0
      (burnsBasis (constVorticityShear 1) 1 2) :=
  (solvesRayleighBurnsEigenproblem_burnsBasis_iff zero_le_one two_pos
    (by rw [constVorticityShear_def]; fun_prop)).mpr satisfiesBurnsCondition_couette_two

/-- Negative witness: $\Phi \equiv 1$ fails `SolvesRayleighBurnsEigenproblem` at $y = -1$. -/
theorem not_solvesRayleighBurnsEigenproblem_const_one :
    ¬ SolvesRayleighBurnsEigenproblem (constVorticityShear 1) 1 2 2 0 (fun _ ↦ 1) := by
  intro h; have hbed := h.2.2.1; norm_num at hbed

end WaterWave
end
