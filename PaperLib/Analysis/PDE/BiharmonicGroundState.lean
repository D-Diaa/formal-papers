module

public import PaperLib.Analysis.Sobolev.CriticalRellichTransfer

import PaperLib.Analysis.PDE.BiharmonicEulerLagrange
import PaperLib.Analysis.Sobolev.BiharmonicNewtonianPotential
import PaperLib.Analysis.Sobolev.NewtonianPotentialSymmetrization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.SchwarzRearrangement

/-!
# Biharmonic Rellich–Sobolev Ground States and Pohozaev Identities

This module develops the variational ground-state theory for the critical inhomogeneous biharmonic
nonlinear Schrödinger energy and weighted Rellich–Sobolev inequality `\eqref{GN}` on the
homogeneous Sobolev space `DotH2 E` over a finite-dimensional real inner product space `E` of
dimension `n = Module.finrank ℝ E ≥ 5` with `0 ≤ b ≤ 4`, unconditionally under standard Lean axioms:

1. **Pohozaev & Scaling Theory**:
   * `dotH2Energy`: homogeneous energy functional
     `E(u) = (1/2) ‖Δu‖₂² - ((n-4)/(2(n-b))) ∫ |x|⁻ᵇ |u|ᵖ`.
   * `IsBiharmonicRellichMinimizer` & `IsWeakBiharmonicGroundStatePDE`: attainment of the optimal
     constant `rellichSobolevOptimalConst E b` and weak Euler–Lagrange PDE
     `Δ² W = |x|⁻ᵇ |W|^{(8-2b)/(n-4)} W` on `DotH2 E`.
   * `pohozaev_laplacian_sq_eq`, `pohozaev_energy_eq`, `rellichSobolevOptimalConst_eq_inv_norm_pow`:
     the three Pohozaev identities (`\eqref{P1}`, `\eqref{P2}`, `\eqref{optimal}`), plus
     dilation invariance (`IsBiharmonicRellichMinimizer.dilate`,
     `IsWeakBiharmonicGroundStatePDE.dilate`) and strict non-uniqueness
     (`dilate_ne_self_of_ne_zero`).
   * Regime sharpness checks: positive energy for `0 ≤ b < 4`, vanishing Pohozaev energy at
     `b = 4`, large-amplitude negative energy, and `b < 0` failure.
2. **Bhakta–Musina Ground-State Existence Theorem**:
   * `bhakta_musina_groundState_exists`: unconditional proof of Bhakta–Musina (2012, Theorem 5.1)
     via linear isometry transfer to `ℝⁿ`, Newtonian potential Schwarz symmetrization, radial
     antitone compactness, and unit-multiplier Euler–Lagrange rescaling.
   * `exists_bhakta_musina_pohozaev_groundState`: corollary combining existence with all Pohozaev
     identities.

## Main declarations

* `BiharmonicSchrodinger.dotH2Energy`
* `BiharmonicSchrodinger.IsBiharmonicRellichMinimizer`
* `BiharmonicSchrodinger.IsWeakBiharmonicGroundStatePDE`
* `BiharmonicSchrodinger.pohozaev_laplacian_sq_eq`
* `BiharmonicSchrodinger.pohozaev_energy_eq`
* `BiharmonicSchrodinger.rellichSobolevOptimalConst_eq_inv_norm_pow`
* `BiharmonicSchrodinger.dilate_ne_self_of_ne_zero`
* `BiharmonicSchrodinger.bhakta_musina_groundState_exists`
* `BiharmonicSchrodinger.exists_bhakta_musina_pohozaev_groundState`
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter MeasureTheory Metric Module PaperLib PaperLib.Analysis.Sobolev
  PaperLib.BiharmonicSchrodinger Set TopologicalSpace
open scoped BesselPotentialSpace Distributions ENNReal InnerProductSpace Laplacian Real
  RealInnerProductSpace Topology

section UnmarkedGroundStateTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Homogeneous critical IBNLS energy functional on `DotH2 E`:
`dotH2Energy hn b u = (1 / 2) * ‖u‖² - ((n - 4) / (2 * (n - b))) * ∫ |x|⁻ᵇ |u|ᵖ`. -/
def dotH2Energy (hn : 5 ≤ Module.finrank ℝ E) (b : ℝ) (u : DotH2 E) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 -
    (((Module.finrank ℝ E : ℝ) - 4) / (2 * ((Module.finrank ℝ E : ℝ) - b))) *
      ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^
        rellichSobolevExp (Module.finrank ℝ E) b

/-- Definitional unfolding of `BiharmonicSchrodinger.dotH2Energy`. -/
theorem dotH2Energy_def (hn : 5 ≤ Module.finrank ℝ E) (b : ℝ) (u : DotH2 E) :
    dotH2Energy hn b u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 -
        (((Module.finrank ℝ E : ℝ) - 4) / (2 * ((Module.finrank ℝ E : ℝ) - b))) *
          ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^
            rellichSobolevExp (Module.finrank ℝ E) b := by
  rw [dotH2Energy]

/-- The homogeneous energy of `0 : DotH2 E` vanishes for `b ≤ 4`. -/
@[simp]
theorem dotH2Energy_zero (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb4 : b ≤ 4) :
    dotH2Energy hn b (0 : DotH2 E) = 0 := by
  have hp_pos : 0 < rellichSobolevExp (Module.finrank ℝ E) b := rellichSobolevExp_pos hn hb4
  have h0 : (fun x : E ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (0 : DotH2 E) x| ^
      rellichSobolevExp (Module.finrank ℝ E) b) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ _ volume] with x hx
    rw [show _ = (0 : ℝ) from hx, abs_zero, Real.zero_rpow hp_pos.ne', mul_zero]
  rw [dotH2Energy_def, norm_zero, integral_congr_ae h0, integral_zero]
  ring

/-- Energy invariance under the critical homogeneous dilation `DotH2.dilate r hr`. -/
theorem dotH2Energy_dilate (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4)
    {r : ℝ} (hr : 0 < r) (u : DotH2 E) :
    dotH2Energy hn b (DotH2.dilate r hr u) = dotH2Energy hn b u := by
  have hint := DotH2.integral_weightedRellichSobolev_dilate hn hb0 hb4 hr u
  simp only [dotH2Energy_def, DotH2.norm_dilate, hint]

/-- Extremal predicate for `rellichSobolevOptimalConst E b` on `DotH2 E`. -/
def IsBiharmonicRellichMinimizer (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (_hb0 : 0 ≤ b)
    (_hb4 : b ≤ 4) (W : DotH2 E) : Prop :=
  W ≠ 0 ∧
    ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W x| ^ rellichSobolevExp (Module.finrank ℝ E) b =
      rellichSobolevOptimalConst E b * ‖W‖ ^ rellichSobolevExp (Module.finrank ℝ E) b

/-- Definitional unfolding of `BiharmonicSchrodinger.IsBiharmonicRellichMinimizer`. -/
theorem isBiharmonicRellichMinimizer_def (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 ≤ b)
    (hb4 : b ≤ 4) (W : DotH2 E) :
    IsBiharmonicRellichMinimizer hn hb0 hb4 W ↔
      W ≠ 0 ∧
      ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W x| ^ rellichSobolevExp (Module.finrank ℝ E) b =
        rellichSobolevOptimalConst E b * ‖W‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  rw [IsBiharmonicRellichMinimizer]

/-- Zero is not a Rellich–Sobolev minimizer. -/
@[simp]
theorem not_isBiharmonicRellichMinimizer_zero (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ}
    (hb0 : 0 ≤ b) (hb4 : b ≤ 4) : ¬ IsBiharmonicRellichMinimizer hn hb0 hb4 (0 : DotH2 E) := by
  intro h
  exact h.1 rfl

/-- Dilation preserves `IsBiharmonicRellichMinimizer`. -/
theorem IsBiharmonicRellichMinimizer.dilate {hn : 5 ≤ Module.finrank ℝ E} {b : ℝ} {hb0 : 0 ≤ b}
    {hb4 : b ≤ 4} {W : DotH2 E} (hW : IsBiharmonicRellichMinimizer hn hb0 hb4 W)
    {r : ℝ} (hr : 0 < r) :
    IsBiharmonicRellichMinimizer hn hb0 hb4 (DotH2.dilate r hr W) := by
  refine ⟨?_, ?_⟩
  · intro h0
    apply hW.1
    simpa only [map_zero, LinearIsometryEquiv.symm_apply_apply] using
      congrArg (DotH2.dilate r hr).symm h0
  · rw [DotH2.integral_weightedRellichSobolev_dilate hn hb0 hb4 hr W, DotH2.norm_dilate]
    exact hW.2

/-- Weak Euler–Lagrange PDE `Δ² W = |x|⁻ᵇ |W|^{(8-2b)/(n-4)} W` tested against `DotH2 E`. -/
def IsWeakBiharmonicGroundStatePDE (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (_hb0 : 0 ≤ b)
    (_hb4 : b ≤ 4) (W : DotH2 E) : Prop :=
  ∀ v : DotH2 E,
    ⟪W, v⟫_ℝ =
      ∫ x : E, ‖x‖ ^ (-b) *
        |DotH2.toCriticalLp hn W x| ^ (rellichSobolevExp (Module.finrank ℝ E) b - 2) *
        DotH2.toCriticalLp hn W x * DotH2.toCriticalLp hn v x

/-- Definitional unfolding of `BiharmonicSchrodinger.IsWeakBiharmonicGroundStatePDE`. -/
theorem isWeakBiharmonicGroundStatePDE_def (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 ≤ b)
    (hb4 : b ≤ 4) (W : DotH2 E) :
    IsWeakBiharmonicGroundStatePDE hn hb0 hb4 W ↔
      ∀ v : DotH2 E,
        ⟪W, v⟫_ℝ =
          ∫ x : E, ‖x‖ ^ (-b) *
            |DotH2.toCriticalLp hn W x| ^ (rellichSobolevExp (Module.finrank ℝ E) b - 2) *
            DotH2.toCriticalLp hn W x * DotH2.toCriticalLp hn v x := by
  rw [IsWeakBiharmonicGroundStatePDE]

/-- Zero satisfies the weak biharmonic ground-state PDE. -/
@[simp]
theorem isWeakBiharmonicGroundStatePDE_zero (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ}
    (hb0 : 0 ≤ b) (hb4 : b ≤ 4) : IsWeakBiharmonicGroundStatePDE hn hb0 hb4 (0 : DotH2 E) := by
  intro v
  have h0 : (fun x : E ↦ ‖x‖ ^ (-b) *
      |DotH2.toCriticalLp hn (0 : DotH2 E) x| ^ (rellichSobolevExp (Module.finrank ℝ E) b - 2) *
      DotH2.toCriticalLp hn (0 : DotH2 E) x * DotH2.toCriticalLp hn v x) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ _ volume] with x hx
    rw [show _ = (0 : ℝ) from hx, mul_zero, zero_mul]
  rw [inner_zero_left, integral_congr_ae h0, integral_zero]

/-- Testing `IsWeakBiharmonicGroundStatePDE` against compactly supported smooth test functions
`φ : 𝓓((⊤ : Opens E), ℝ)` recovers `∫ ΔW · Δφ = ∫ |x|⁻ᵇ |W|^{p-2} W φ`. -/
theorem IsWeakBiharmonicGroundStatePDE.testFunction {hn : 5 ≤ Module.finrank ℝ E} {b : ℝ}
    {hb0 : 0 ≤ b} {hb4 : b ≤ 4} {W : DotH2 E}
    (hW : IsWeakBiharmonicGroundStatePDE hn hb0 hb4 W) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x : E, DotH2.laplacian W x * Δ (φ : E → ℝ) x =
      ∫ x : E, ‖x‖ ^ (-b) *
        |DotH2.toCriticalLp hn W x| ^ (rellichSobolevExp (Module.finrank ℝ E) b - 2) *
        DotH2.toCriticalLp hn W x * (φ : E → ℝ) x := by
  have h1 := hW (DotH2.ofTestFunctionₗ φ)
  rw [DotH2.inner_eq] at h1
  have hlhs :
      (fun x : E ↦ DotH2.laplacian W x * DotH2.laplacian (DotH2.ofTestFunctionₗ φ) x) =ᵐ[volume]
        fun x : E ↦ DotH2.laplacian W x * Δ (φ : E → ℝ) x :=
    EventuallyEq.mul EventuallyEq.rfl (DotH2.laplacian_ofTestFunctionₗ_ae φ)
  have hrhs :
      (fun x : E ↦ ‖x‖ ^ (-b) *
        |DotH2.toCriticalLp hn W x| ^ (rellichSobolevExp (Module.finrank ℝ E) b - 2) *
        DotH2.toCriticalLp hn W x * DotH2.toCriticalLp hn (DotH2.ofTestFunctionₗ φ) x) =ᵐ[volume]
        fun x : E ↦ ‖x‖ ^ (-b) *
          |DotH2.toCriticalLp hn W x| ^ (rellichSobolevExp (Module.finrank ℝ E) b - 2) *
          DotH2.toCriticalLp hn W x * (φ : E → ℝ) x :=
    EventuallyEq.mul EventuallyEq.rfl (DotH2.toCriticalLp_ofTestFunctionₗ_ae hn φ)
  rw [← integral_congr_ae hlhs, ← integral_congr_ae hrhs]
  exact h1

/-- Dilation preserves `IsWeakBiharmonicGroundStatePDE`. -/
theorem IsWeakBiharmonicGroundStatePDE.dilate {hn : 5 ≤ Module.finrank ℝ E} {b : ℝ} {hb0 : 0 ≤ b}
    {hb4 : b ≤ 4} {W : DotH2 E} (hW : IsWeakBiharmonicGroundStatePDE hn hb0 hb4 W)
    {r : ℝ} (hr : 0 < r) :
    IsWeakBiharmonicGroundStatePDE hn hb0 hb4 (DotH2.dilate r hr W) := by
  intro v
  let v' : DotH2 E := (DotH2.dilate r hr).symm v
  have hv_eq : DotH2.dilate r hr v' = v := (DotH2.dilate r hr).apply_symm_apply v
  have hinner : ⟪DotH2.dilate r hr W, v⟫_ℝ = ⟪W, v'⟫_ℝ := by
    conv_lhs => rw [← hv_eq]
    exact (DotH2.dilate r hr).inner_map_map W v'
  rw [hinner, hW v']
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hdim_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  have _ : Nonempty E := ⟨0⟩
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hW_ae := DotH2.toCriticalLp_dilate_ae hn hr W
  have hv_ae := DotH2.toCriticalLp_dilate_ae hn hr v'
  have hv'_ae : (DotH2.toCriticalLp hn v : E → ℝ) =ᵐ[volume]
      fun x ↦ r ^ ((n - 4) / 2) * DotH2.toCriticalLp hn v' (r • x) := by
    simpa [hv_eq] using hv_ae
  have hae : (fun x : E ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (DotH2.dilate r hr W) x| ^ (p - 2) *
      DotH2.toCriticalLp hn (DotH2.dilate r hr W) x * DotH2.toCriticalLp hn v x) =ᵐ[volume]
      fun x : E ↦ r ^ n * (‖r • x‖ ^ (-b) * |DotH2.toCriticalLp hn W (r • x)| ^ (p - 2) *
        DotH2.toCriticalLp hn W (r • x) * DotH2.toCriticalLp hn v' (r • x)) := by
    filter_upwards [hW_ae, hv'_ae] with x hWx hvx
    rw [hWx, hvx]
    have hnorm : ‖r • x‖ = r * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hpow_r1 : r ^ ((n - 4) / 2) > 0 := Real.rpow_pos_of_pos hr _
    have hnorm_b : ‖x‖ ^ (-b) = r ^ b * ‖r • x‖ ^ (-b) := by
      by_cases hx0 : ‖x‖ = 0
      · by_cases hb : b = 0
        · subst hb; simp [hx0, hnorm]
        · simp [hx0, hnorm, Real.zero_rpow (neg_ne_zero.mpr hb)]
      · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        rw [hnorm, Real.mul_rpow hr.le hxpos.le, ← mul_assoc, ← Real.rpow_add hr,
          add_neg_cancel, Real.rpow_zero, one_mul]
    have habs_p2 : |r ^ ((n - 4) / 2) * DotH2.toCriticalLp hn W (r • x)| ^ (p - 2) =
        r ^ (((n - 4) / 2) * (p - 2)) * |DotH2.toCriticalLp hn W (r • x)| ^ (p - 2) := by
      rw [abs_mul, abs_of_pos hpow_r1, Real.mul_rpow hpow_r1.le (abs_nonneg _),
        ← Real.rpow_mul hr.le]
    have hexp : b + ((n - 4) / 2) * (p - 2) + ((n - 4) / 2) + ((n - 4) / 2) = n := by
      dsimp [p, n]; rw [rellichSobolevExp_def]
      field_simp [show (Module.finrank ℝ E : ℝ) - 4 ≠ 0 by linarith]; ring
    have hrn : r ^ b * r ^ (((n - 4) / 2) * (p - 2)) * r ^ ((n - 4) / 2) * r ^ ((n - 4) / 2) =
        r ^ n := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr, hexp]
    rw [hnorm_b, habs_p2]
    calc (r ^ b * ‖r • x‖ ^ (-b)) *
          (r ^ (((n - 4) / 2) * (p - 2)) * |DotH2.toCriticalLp hn W (r • x)| ^ (p - 2)) *
          (r ^ ((n - 4) / 2) * DotH2.toCriticalLp hn W (r • x)) *
          (r ^ ((n - 4) / 2) * DotH2.toCriticalLp hn v' (r • x))
        = (r ^ b * r ^ (((n - 4) / 2) * (p - 2)) * r ^ ((n - 4) / 2) * r ^ ((n - 4) / 2)) *
            (‖r • x‖ ^ (-b) * |DotH2.toCriticalLp hn W (r • x)| ^ (p - 2) *
              DotH2.toCriticalLp hn W (r • x) * DotH2.toCriticalLp hn v' (r • x)) := by ring
      _ = r ^ n * (‖r • x‖ ^ (-b) * |DotH2.toCriticalLp hn W (r • x)| ^ (p - 2) *
            DotH2.toCriticalLp hn W (r • x) * DotH2.toCriticalLp hn v' (r • x)) := by rw [hrn]
  rw [integral_congr_ae hae, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume
      (fun y ↦ ‖y‖ ^ (-b) * |DotH2.toCriticalLp hn W y| ^ (p - 2) *
        DotH2.toCriticalLp hn W y * DotH2.toCriticalLp hn v' y) r (hR := hr.le),
    smul_eq_mul, ← Real.rpow_natCast r (Module.finrank ℝ E)]
  change _ = r ^ n * ((r ^ n)⁻¹ * _)
  rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_mul]

/-- **First Pohozaev identity (`\eqref{P1}`)**: every `W : DotH2 E` solving the weak ground-state
PDE satisfies `‖Δ W‖_{L²}² = ∫ x, ‖x‖⁻ᵇ |W(x)|ᵖ`. -/
theorem pohozaev_laplacian_sq_eq {hn : 5 ≤ Module.finrank ℝ E} {b : ℝ} {hb0 : 0 ≤ b}
    {hb4 : b ≤ 4} {W : DotH2 E} (hW : IsWeakBiharmonicGroundStatePDE hn hb0 hb4 W) :
    ‖W‖ ^ 2 =
      ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W x| ^
        rellichSobolevExp (Module.finrank ℝ E) b := by
  have hp_pos : 0 < rellichSobolevExp (Module.finrank ℝ E) b := rellichSobolevExp_pos hn hb4
  have hWW := hW W
  rw [real_inner_self_eq_norm_sq] at hWW
  rw [hWW]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  set y : ℝ := DotH2.toCriticalLp hn W x
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  change ‖x‖ ^ (-b) * |y| ^ (p - 2) * y * y = ‖x‖ ^ (-b) * |y| ^ p
  by_cases hy : y = 0
  · simp [hy, Real.zero_rpow hp_pos.ne']
  · have habs : 0 < |y| := abs_pos.mpr hy
    have hy2 : y * y = |y| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs, sq]
    rw [mul_assoc _ y y, hy2, mul_assoc (‖x‖ ^ (-b)), ← Real.rpow_add habs, sub_add_cancel]

/-- **Second Pohozaev identity (`\eqref{P2}`)**: for any weak ground-state solution `W`,
`dotH2Energy hn b W = ((4 - b) / (2 * (n - b))) * ‖W‖²`. -/
theorem pohozaev_energy_eq {hn : 5 ≤ Module.finrank ℝ E} {b : ℝ} {hb0 : 0 ≤ b} {hb4 : b ≤ 4}
    {W : DotH2 E} (hW : IsWeakBiharmonicGroundStatePDE hn hb0 hb4 W) :
    dotH2Energy hn b W =
      ((4 - b) / (2 * ((Module.finrank ℝ E : ℝ) - b))) * ‖W‖ ^ 2 := by
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hneb : (Module.finrank ℝ E : ℝ) - b ≠ 0 := by linarith
  rw [dotH2Energy_def, ← pohozaev_laplacian_sq_eq hW]
  field_simp [hneb]
  ring

/-- **Third Pohozaev identity (`\eqref{optimal}`)**: any nontrivial extremal solving the weak PDE
determines `rellichSobolevOptimalConst E b = 1 / ‖W‖^{(8 - 2b)/(n - 4)}`. -/
theorem rellichSobolevOptimalConst_eq_inv_norm_pow {hn : 5 ≤ Module.finrank ℝ E} {b : ℝ}
    {hb0 : 0 ≤ b} {hb4 : b ≤ 4} {W : DotH2 E}
    (hmin : IsBiharmonicRellichMinimizer hn hb0 hb4 W)
    (hW : IsWeakBiharmonicGroundStatePDE hn hb0 hb4 W) :
    rellichSobolevOptimalConst E b =
      1 / ‖W‖ ^ ((8 - 2 * b) / ((Module.finrank ℝ E : ℝ) - 4)) := by
  have hnorm_pos : 0 < ‖W‖ := norm_pos_iff.mpr hmin.1
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hne4 : (Module.finrank ℝ E : ℝ) - 4 ≠ 0 := by linarith
  have hexp : rellichSobolevExp (Module.finrank ℝ E) b =
      2 + (8 - 2 * b) / ((Module.finrank ℝ E : ℝ) - 4) := by
    rw [rellichSobolevExp_def]; field_simp [hne4]; ring
  have hpow_split : ‖W‖ ^ rellichSobolevExp (Module.finrank ℝ E) b =
      ‖W‖ ^ 2 * ‖W‖ ^ ((8 - 2 * b) / ((Module.finrank ℝ E : ℝ) - 4)) := by
    rw [hexp, Real.rpow_add hnorm_pos, Real.rpow_two]
  have hpoh := pohozaev_laplacian_sq_eq hW
  rw [hmin.2, hpow_split] at hpoh
  have hW2_ne : ‖W‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
  have hK_mul : rellichSobolevOptimalConst E b *
      ‖W‖ ^ ((8 - 2 * b) / ((Module.finrank ℝ E : ℝ) - 4)) = 1 := by
    apply mul_left_cancel₀ hW2_ne
    calc ‖W‖ ^ 2 * (rellichSobolevOptimalConst E b *
          ‖W‖ ^ ((8 - 2 * b) / ((Module.finrank ℝ E : ℝ) - 4)))
        = rellichSobolevOptimalConst E b *
            (‖W‖ ^ 2 * ‖W‖ ^ ((8 - 2 * b) / ((Module.finrank ℝ E : ℝ) - 4))) := by ring
      _ = ‖W‖ ^ 2 * 1 := by rw [← hpoh, mul_one]
  exact eq_div_of_mul_eq (Real.rpow_pos_of_pos hnorm_pos _).ne' hK_mul

/-- Lower bound on the critical IBNLS energy of any `u : H^{2}(E, ℂ)` in terms of a Pohozaev
ground-state extremal `W : DotH2 E` (`\eqref{rl1}`). -/
theorem h2_energy_lower_bound_of_pohozaev {hn : 5 ≤ Module.finrank ℝ E} {b : ℝ}
    {hb0 : 0 ≤ b} {hb4 : b ≤ 4} {W : DotH2 E}
    (hmin : IsBiharmonicRellichMinimizer hn hb0 hb4 W)
    (hW : IsWeakBiharmonicGroundStatePDE hn hb0 hb4 W)
    (u : H^{2}(E, ℂ)) :
    (1 / 2 : ℝ) * ‖sobolevH2Laplacian u‖ ^ 2 -
        (((Module.finrank ℝ E : ℝ) - 4) / (2 * ((Module.finrank ℝ E : ℝ) - b))) *
          (‖sobolevH2Laplacian u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b /
            ‖W‖ ^ ((8 - 2 * b) / ((Module.finrank ℝ E : ℝ) - 4))) ≤
      (1 / 2 : ℝ) * ‖sobolevH2Laplacian u‖ ^ 2 -
        (((Module.finrank ℝ E : ℝ) - 4) / (2 * ((Module.finrank ℝ E : ℝ) - b))) *
          ∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^
            rellichSobolevExp (Module.finrank ℝ E) b := by
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hcoef_nn : 0 ≤ ((Module.finrank ℝ E : ℝ) - 4) / (2 * ((Module.finrank ℝ E : ℝ) - b)) :=
    div_nonneg (by linarith) (by linarith)
  have hgn := integral_weightedRellichSobolev_le_optimal_of_h2 hn hb0 hb4 u
  rw [rellichSobolevOptimalConst_eq_inv_norm_pow hmin hW, one_div_mul_eq_div] at hgn
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hgn hcoef_nn) _

/-- **Scaling non-uniqueness**: for any nontrivial `W : DotH2 E` and any `r > 0` with `r ≠ 1`,
`DotH2.dilate r hr W ≠ W`. Thus `\eqref{eliptica}` never admits a unique positive radial solution
in `DotH2 E`. -/
theorem dilate_ne_self_of_ne_zero (hn : 5 ≤ Module.finrank ℝ E) {W : DotH2 E} (hW : W ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    DotH2.dilate r hr W ≠ W := by
  have hdim_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have h_gt_one : ∀ {s : ℝ} (hs : 1 < s), DotH2.dilate s (by linarith) W ≠ W := by
    intro s hs heq
    have hs0 : 0 < s := by linarith
    have hpow_fix : ∀ k : ℕ, DotH2.dilate (s ^ k) (pow_pos hs0 k) W = W := by
      intro k
      induction k with
      | zero => exact DotH2.dilate_one W
      | succ k ih =>
          have hp : (⟨s ^ (k + 1), pow_pos hs0 (k + 1)⟩ : {t : ℝ // 0 < t}) =
              ⟨s ^ k * s, mul_pos (pow_pos hs0 k) hs0⟩ := Subtype.ext (pow_succ s k)
          have heq_mul : DotH2.dilate (s ^ (k + 1)) (pow_pos hs0 (k + 1)) W =
              DotH2.dilate (s ^ k * s) (mul_pos (pow_pos hs0 k) hs0) W :=
            congrArg (fun p : {t : ℝ // 0 < t} ↦ DotH2.dilate p.1 p.2 W) hp
          rw [heq_mul, DotH2.dilate_mul (pow_pos hs0 k) hs0, ih, heq]
    let f : E → ℝ := fun x ↦ (DotH2.laplacian W x) ^ 2
    have hf_int : Integrable f volume :=
      ((Lp.memLp (DotH2.laplacian W)).integrable_norm_pow two_ne_zero).congr
        (.of_forall fun x ↦ by simp [f])
    have hscale_ball : ∀ {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ), 0 ≤ R →
        ∫ x in closedBall (0 : E) R, (DotH2.laplacian (DotH2.dilate ρ hρ W) x) ^ 2 =
          ∫ x in closedBall (0 : E) (ρ * R), f x := by
      intro ρ hρ R hR
      have hae_d := DotH2.laplacian_dilate_ae hρ W
      have hae_ind :
          (closedBall (0 : E) R).indicator (fun x ↦ (DotH2.laplacian (DotH2.dilate ρ hρ W) x) ^ 2)
            =ᵐ[volume]
          fun x ↦ ρ ^ (Module.finrank ℝ E : ℝ) *
            (closedBall (0 : E) (ρ * R)).indicator f (ρ • x) := by
        filter_upwards [hae_d] with x hx
        have hmem : x ∈ closedBall (0 : E) R ↔ ρ • x ∈ closedBall (0 : E) (ρ * R) := by
          simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
          exact (mul_le_mul_iff_right₀ hρ).symm
        by_cases hxm : x ∈ closedBall (0 : E) R
        · have hxm' : ρ • x ∈ closedBall (0 : E) (ρ * R) := hmem.1 hxm
          rw [indicator_of_mem hxm, indicator_of_mem hxm', hx, mul_pow,
            ← Real.rpow_two (ρ ^ ((Module.finrank ℝ E : ℝ) / 2)), ← Real.rpow_mul hρ.le]
          congr 2
          rw [div_mul_cancel₀ _ two_ne_zero]
        · have hxm' : ρ • x ∉ closedBall (0 : E) (ρ * R) := fun h ↦ hxm (hmem.2 h)
          rw [indicator_of_notMem hxm, indicator_of_notMem hxm', mul_zero]
      rw [← integral_indicator measurableSet_closedBall, integral_congr_ae hae_ind,
        integral_const_mul,
        Measure.integral_comp_smul_of_nonneg volume
          (fun y ↦ (closedBall (0 : E) (ρ * R)).indicator f y) ρ (hR := hρ.le),
        smul_eq_mul, ← Real.rpow_natCast ρ (Module.finrank ℝ E),
        ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hρ _).ne', one_mul,
        integral_indicator measurableSet_closedBall]
    have hball_eq_up (k : ℕ) :
        ∫ x in closedBall (0 : E) 1, f x = ∫ x in closedBall (0 : E) (s ^ k), f x := by
      have h1 := hscale_ball (pow_pos hs0 k) 1 zero_le_one
      rw [hpow_fix k, mul_one] at h1
      exact h1
    have hball_eq_down (k : ℕ) :
        ∫ x in closedBall (0 : E) ((s ^ k)⁻¹), f x = ∫ x in closedBall (0 : E) 1, f x := by
      have h1 := hscale_ball (pow_pos hs0 k) ((s ^ k)⁻¹) (inv_nonneg.2 (pow_pos hs0 k).le)
      rw [hpow_fix k, mul_inv_cancel₀ (pow_pos hs0 k).ne'] at h1
      exact h1
    have htend_up :
        Tendsto (fun k : ℕ ↦ ∫ x in closedBall (0 : E) (s ^ k), f x) atTop (𝓝 (∫ x : E, f x)) := by
      simp_rw [← integral_indicator measurableSet_closedBall]
      refine tendsto_integral_of_dominated_convergence f
        (fun k ↦ hf_int.1.indicator measurableSet_closedBall) hf_int
        (fun k ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ closedBall (0 : E) (s ^ k)
          · simp [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _), f]
          · simp only [indicator_of_notMem hx, norm_zero]
            exact sq_nonneg _)
        (Eventually.of_forall fun x ↦ ?_)
      obtain ⟨k₀, hk₀⟩ := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hs) ‖x‖).exists
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k₀] with k hk
      have hle : ‖x‖ ≤ s ^ k := hk₀.trans (pow_right_mono₀ hs.le hk)
      exact (indicator_of_mem (mem_closedBall_zero_iff.2 hle) f).symm
    have htend_down :
        Tendsto (fun k : ℕ ↦ ∫ x in closedBall (0 : E) ((s ^ k)⁻¹), f x) atTop (𝓝 (0 : ℝ)) := by
      simp_rw [← integral_indicator measurableSet_closedBall]
      have hzero_int : ∫ x : E, (0 : ℝ) = 0 := integral_zero E ℝ
      rw [← hzero_int]
      refine tendsto_integral_of_dominated_convergence f
        (fun k ↦ hf_int.1.indicator measurableSet_closedBall) hf_int
        (fun k ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ closedBall (0 : E) ((s ^ k)⁻¹)
          · simp [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _), f]
          · simp only [indicator_of_notMem hx, norm_zero]
            exact sq_nonneg _)
        ?_
      have hae_ne : ∀ᵐ x ∂(volume : Measure E), x ≠ (0 : E) := by
        have hset : {a : E | ¬a ≠ 0} = {(0 : E)} := by ext a; simp
        rw [ae_iff, hset]
        exact measure_singleton (0 : E)
      filter_upwards [hae_ne] with x hx0
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have ht_inv : Tendsto (fun k : ℕ ↦ (s ^ k)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hs)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht_inv.eventually (gt_mem_nhds hxpos)] with k hk
      exact (indicator_of_notMem (by simpa [mem_closedBall_zero_iff, not_le] using hk) f).symm
    have hball_zero : ∫ x in closedBall (0 : E) 1, f x = 0 :=
      (tendsto_nhds_unique (htend_down.congr fun k ↦ hball_eq_down k)
        (tendsto_const_nhds (x := ∫ x in closedBall (0 : E) 1, f x))).symm
    have hfull_zero : ∫ x : E, f x = 0 :=
      tendsto_nhds_unique (htend_up.congr fun k ↦ (hball_eq_up k).symm)
        (tendsto_const_nhds.congr fun _ ↦ hball_zero.symm)
    have hnorm_sq : ‖W‖ ^ 2 = 0 := by
      rw [← DotH2.norm_laplacian W, ← Lp.integral_norm_sq_eq_norm_sq]
      convert hfull_zero using 2 with x
      simp [f, Real.norm_eq_abs, sq_abs]
    exact hW (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · intro heq
    apply h_gt_one (one_lt_inv₀ hr |>.2 hr_lt)
    calc DotH2.dilate r⁻¹ (inv_pos.2 hr) W
        = (DotH2.dilate (E := E) r hr).symm W := by rw [DotH2.dilate_symm (E := E) hr]
      _ = (DotH2.dilate r hr).symm (DotH2.dilate r hr W) := by conv_lhs => rw [← heq]
      _ = W := (DotH2.dilate r hr).symm_apply_apply W
  · exact h_gt_one hr_gt

/-- Base-case positivity: for `0 ≤ b < 4`, any nontrivial weak ground-state solution has
strictly positive energy `0 < dotH2Energy hn b W`. -/
theorem dotH2Energy_pos_of_lt_four {hn : 5 ≤ Module.finrank ℝ E} {b : ℝ} {hb0 : 0 ≤ b}
    (hb4 : b < 4) {W : DotH2 E} (hW_ne : W ≠ 0)
    (hW : IsWeakBiharmonicGroundStatePDE hn hb0 hb4.le W) :
    0 < dotH2Energy hn b W := by
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hnorm_pos : 0 < ‖W‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hW_ne)
  rw [pohozaev_energy_eq hW]
  exact mul_pos (div_pos (by linarith) (by linarith)) hnorm_pos

/-- Boundary-case degeneracy at `b = 4`: any weak solution `W` at `b = 4` has zero Pohozaev
energy `dotH2Energy hn 4 W = 0`, showing why `b < 4` is sharp for positive ground-state energy. -/
theorem dotH2Energy_eq_zero_at_four {hn : 5 ≤ Module.finrank ℝ E} {W : DotH2 E}
    (hW : IsWeakBiharmonicGroundStatePDE hn (by norm_num : (0 : ℝ) ≤ 4) (le_refl 4) W) :
    dotH2Energy hn 4 W = 0 := by
  rw [pohozaev_energy_eq hW, sub_self, zero_div, zero_mul]

/-- Large-amplitude negativity (unmarked sharpness): for any nonzero `u : DotH2 E` and
`0 ≤ b < 4`, sufficiently large positive scalar multiples `c • u` have strictly negative
`dotH2Energy hn b (c • u)`. -/
theorem exists_smul_dotH2Energy_neg {hn : 5 ≤ Module.finrank ℝ E} {b : ℝ} (hb0 : 0 ≤ b)
    (hb4 : b < 4) {u : DotH2 E} (hu : u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ dotH2Energy hn b (c • u) < 0 := by
  have hdim_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hp2 : 2 < p := two_lt_rellichSobolevExp hn hb4
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4.le
  have hI_pos : 0 < ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p := by
    have hint := DotH2.integrable_weightedRellichSobolev hn hb0 hb4.le u
    by_contra hle
    push Not at hle
    have hnn : ∀ x : E, 0 ≤ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p := fun x ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hzero_int : ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p = 0 :=
      le_antisymm hle (integral_nonneg hnn)
    have hae_zero :
        (fun x : E ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn hint).1 hzero_int
    have hae_u : (DotH2.toCriticalLp hn u : E → ℝ) =ᵐ[volume] 0 := by
      have hae_nz : ∀ᵐ x ∂(volume : Measure E), x ≠ (0 : E) := by
        have hset : {x : E | ¬x ≠ 0} = {(0 : E)} := by ext x; simp
        rw [ae_iff, hset]
        exact measure_singleton (0 : E)
      filter_upwards [hae_zero, hae_nz] with x hx hnx
      have hxb : 0 < ‖x‖ ^ (-b) := Real.rpow_pos_of_pos (norm_pos_iff.2 hnx) _
      have hpow0 : |DotH2.toCriticalLp hn u x| ^ p = 0 := by
        have h1 : ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p = 0 := hx
        exact (mul_eq_zero.1 h1).resolve_left hxb.ne'
      exact abs_eq_zero.1 ((Real.rpow_eq_zero (abs_nonneg _) hp_pos.ne').1 hpow0)
    exact hu ((DotH2.toCriticalLp_eq_zero_iff hn u).1
      (Lp.ext (hae_u.trans (Lp.coeFn_zero ℝ 2 volume).symm)))
  set A : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2
  set B : ℝ := ((n - 4) / (2 * (n - b))) *
    ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p
  have hB_pos : 0 < B := mul_pos (div_pos (by linarith) (by linarith)) hI_pos
  have ht : Tendsto (fun c : ℝ ↦ c ^ (p - 2) * B) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hp2)).atTop_mul_const hB_pos
  obtain ⟨c, hc_gt, hc1⟩ := ((tendsto_atTop.1 ht (A + 1)).and
    (Filter.eventually_ge_atTop (1 : ℝ))).exists
  have hc0 : 0 < c := by linarith
  refine ⟨c, hc0, ?_⟩
  have hae_smul :
      (fun x : E ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (c • u) x| ^ p) =ᵐ[volume]
        fun x : E ↦ c ^ p * (‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (DotH2.toCriticalLp hn u)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc0,
      Real.mul_rpow hc0.le (abs_nonneg _)]
    ring
  have hnorm_smul : ‖c • u‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc0.le, mul_pow]
  rw [dotH2Energy_def, hnorm_smul, integral_congr_ae hae_smul, integral_const_mul]
  have hsplit : c ^ p = c ^ 2 * c ^ (p - 2) := by
    rw [← Real.rpow_two c, ← Real.rpow_add hc0]; congr 1; ring
  have hrew : (1 / 2 : ℝ) * (c ^ 2 * ‖u‖ ^ 2) -
      ((n - 4) / (2 * (n - b))) * (c ^ p * ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p) =
      c ^ 2 * (A - c ^ (p - 2) * B) := by
    rw [hsplit]
    dsimp [A, B, n]
    ring
  rw [hrew]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hc0) (by linarith)

/-- Negative-weight sharpness (unmarked): for `5 ≤ finrank ℝ E` and `b < 0`, no constant `K`
bounds the weighted critical Rellich–Sobolev inequality on `DotH2 E`. -/
theorem exists_dotH2_violating_rellich_of_neg (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb : b < 0) (K : ℝ) :
    ∃ u : DotH2 E,
      K * ‖u‖ ^ rellichSobolevExp (Module.finrank ℝ E) b <
        ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^
          rellichSobolevExp (Module.finrank ℝ E) b :=
  not_weightedRellichSobolev_of_neg hn hb K

end UnmarkedGroundStateTheory

section BhaktaMusinaGroundState

/-- Given a unit-norm `u : DotH2 (EuclideanSpace ℝ (Fin n))` (`5 ≤ n`, `0 < b < 4`), replacing
`u` by `uS = (-Δ)⁻¹ (|Δu|*)` preserves the unit `DotH2` norm, produces a radial, almost-everywhere
strictly positive element with an antitone nonnegative radial profile `φ`, and does not decrease
the critical weighted Rellich–Sobolev integral. -/
private lemma exists_radial_antitone_symmetrization {n : ℕ} (hn : 5 ≤ n) {b : ℝ} (hb0 : 0 < b)
    (hb4 : b < 4) (u : DotH2 (EuclideanSpace ℝ (Fin n))) (hu : ‖u‖ = 1) :
    ∃ (uS : DotH2 (EuclideanSpace ℝ (Fin n))) (φ : ℝ → ℝ),
      ‖uS‖ = 1 ∧
      DotH2.IsRadial (by simp [hn]) uS ∧
      AntitoneOn φ (Set.Ioi 0) ∧
      (∀ r, 0 < r → 0 ≤ φ r) ∧
      ((DotH2.toCriticalLp (by simp [hn]) uS : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        fun x ↦ φ ‖x‖) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        0 < DotH2.toCriticalLp (by simp [hn]) uS x) ∧
      ∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (-b) * |DotH2.toCriticalLp (by simp [hn]) u x| ^ rellichSobolevExp n b ≤
        ∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (-b) * |DotH2.toCriticalLp (by simp [hn]) uS x| ^ rellichSobolevExp n b := by
  let En := EuclideanSpace ℝ (Fin n)
  let hn' : 5 ≤ Module.finrank ℝ En := by simp [En, hn]
  let hdim : 0 < Module.finrank ℝ En := by simp [En]; omega
  have _ : Nontrivial En := Module.nontrivial_of_finrank_pos hdim
  let h : En → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |DotH2.laplacian u y|
  have hh_meas : AEMeasurable h volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (DotH2.laplacian u)).aemeasurable)
  let hS : En → ℝ≥0∞ := TauCeti.schwarzRearrangement volume h
  have hhS_meas : Measurable hS := TauCeti.measurable_schwarzRearrangement volume h
  have h_eNorm : ∀ y : En, h y = ‖DotH2.laplacian u y‖ₑ := fun y ↦ by
    simp only [h, Real.eNorm_eq_ofReal_abs]
  have hlap_eLp_lt : eLpNorm (DotH2.laplacian u : En → ℝ) 2 volume < ⊤ :=
    (Lp.memLp (DotH2.laplacian u)).eLpNorm_lt_top
  have hlint_h_eq :
      (∫⁻ y : En, h y ^ (2 : ℝ)) = eLpNorm (DotH2.laplacian u : En → ℝ) 2 volume ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable (DotH2.laplacian u))]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    exact lintegral_congr fun y ↦ by rw [h_eNorm y]
  have hlint_hS_eq : (∫⁻ y : En, hS y ^ (2 : ℝ)) = ∫⁻ y : En, h y ^ (2 : ℝ) :=
    TauCeti.lintegral_rpow_schwarzRearrangement volume hh_meas (by norm_num : (0 : ℝ) < 2)
  have hlint_hS_lt : (∫⁻ y : En, hS y ^ (2 : ℝ)) < ⊤ := by
    rw [hlint_hS_eq, hlint_h_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlap_eLp_lt.ne
  have hhS_ne_top : ∀ᵐ y : En ∂volume, hS y ≠ ⊤ := by
    filter_upwards [ae_lt_top (hhS_meas.pow_const (2 : ℝ)) hlint_hS_lt.ne] with y hy htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hy
    exact hy.false
  let g : En → ℝ := fun y ↦ (hS y).toReal
  have hg_meas : AEStronglyMeasurable g volume := hhS_meas.ennreal_toReal.aestronglyMeasurable
  have hg_eLp_eq : eLpNorm g 2 volume = eLpNorm (DotH2.laplacian u : En → ℝ) 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable (DotH2.laplacian u))]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    calc
      (∫⁻ x : En, ‖g x‖ₑ ^ (2 : ℝ)) = ∫⁻ y : En, hS y ^ (2 : ℝ) :=
        lintegral_congr_ae (hhS_ne_top.mono fun y hy ↦ by
          have hge : ‖g y‖ₑ = hS y := by
            rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy]
          dsimp only; rw [hge])
      _ = ∫⁻ y : En, h y ^ (2 : ℝ) := hlint_hS_eq
      _ = ∫⁻ y : En, ‖DotH2.laplacian u y‖ₑ ^ (2 : ℝ) :=
        lintegral_congr fun y ↦ by rw [h_eNorm y]
  have hg_mem : MemLp g 2 (volume : Measure En) := by
    rw [memLp_iff, hg_eLp_eq]; exact hlap_eLp_lt
  let f : Lp ℝ 2 (volume : Measure En) := hg_mem.toLp g
  have hf_norm : ‖f‖ = 1 := by
    have h1 : ‖f‖ = (eLpNorm g 2 volume).toReal := by
      rw [Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae hg_mem.coeFn_toLp
    rw [h1, hg_eLp_eq, ← Lp.norm_def, DotH2.norm_laplacian, hu]
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hf_norm; norm_num at hf_norm
  have hf_nn : 0 ≤ᵐ[volume] (f : En → ℝ) :=
    hg_mem.coeFn_toLp.mono fun y hy ↦ by rw [hy]; exact ENNReal.toReal_nonneg
  have hf_rad : ∀ Q : En ≃ₗᵢ[ℝ] En, (fun x ↦ f (Q x)) =ᵐ[volume] f := by
    intro Q
    filter_upwards [Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hg_mem.coeFn_toLp,
      hg_mem.coeFn_toLp] with x hx1 hx2
    simp only [Function.comp_apply] at hx1
    rw [hx1, hx2]
    dsimp only [g, hS]
    rw [TauCeti.schwarzRearrangement_eq_of_norm_eq volume h (Q.norm_map x)]
  have hf_ofReal_ae : (fun y : En ↦ ENNReal.ofReal (f y)) =ᵐ[volume] hS := by
    filter_upwards [hg_mem.coeFn_toLp, hhS_ne_top] with y hy hfin
    rw [hy]
    exact ENNReal.ofReal_toReal hfin
  let uS : DotH2 En := DotH2.ofNegLaplacian hdim f
  have huS_norm : ‖uS‖ = 1 := by
    dsimp only [uS]
    rw [(DotH2.ofNegLaplacian hdim).norm_map, hf_norm]
  obtain ⟨hrad, φ, hanti, hnn, hrep⟩ := DotH2.isRadial_ofNegLaplacian_of_radial hn hf_nn hf_rad
  have hpos := toCriticalLp_ofNegLaplacian_pos_ae hn hf_nn hf_ne
  obtain ⟨huS_nn, _, huS_pot⟩ := ofReal_toCriticalLp_ofNegLaplacian_ae_eq_lintegral hn hf_nn
  obtain ⟨_, hu_dom⟩ := ofReal_abs_toCriticalLp_le_lintegral_abs_laplacian hn u
  set p : ℝ := rellichSobolevExp n b
  have hp2 : 2 < p := two_lt_rellichSobolevExp hn hb4
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hfin_eq : Module.finrank ℝ En = n := by simp [En]
  have hint_u : Integrable
      (fun x : En ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' u x| ^ p) volume := by
    simpa [p, hfin_eq] using DotH2.integrable_weightedRellichSobolev hn' hb0.le hb4.le u
  have hint_uS : Integrable
      (fun x : En ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' uS x| ^ p) volume := by
    simpa [p, hfin_eq] using DotH2.integrable_weightedRellichSobolev hn' hb0.le hb4.le uS
  have hnn_u : ∀ x : En, 0 ≤ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' u x| ^ p := fun x ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hnn_uS : ∀ x : En, 0 ≤ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' uS x| ^ p := fun x ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hofReal_le :
      ENNReal.ofReal (∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' u x| ^ p) ≤
        ENNReal.ofReal (∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' uS x| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_u (.of_forall hnn_u),
      ofReal_integral_eq_lintegral_ofReal hint_uS (.of_forall hnn_uS)]
    have hstep1 :
        (∫⁻ x : En, ENNReal.ofReal (‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' u x| ^ p)) ≤
          ∫⁻ x : En, ENNReal.ofReal (‖x‖ ^ (-b)) *
            (∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * h y) ^ p := by
      refine lintegral_mono_ae (hu_dom.mono fun x hx ↦ ?_)
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) (-b)),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hx hp_pos.le)
    have hstep2 := PaperLib.MeasureTheory.lintegral_norm_rpow_neg_mul_newtonianPotential_rpow_le
      (by omega : 3 ≤ n) hb0 hp1 hh_meas
    have hstep3 :
        (∫⁻ x : En, ENNReal.ofReal (‖x‖ ^ (-b)) *
            (∫⁻ y : En, ENNReal.ofReal (TauCeti.newtonianKernel n (x - y)) * hS y) ^ p) =
          ∫⁻ x : En, ENNReal.ofReal (‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' uS x| ^ p) := by
      refine lintegral_congr_ae ?_
      filter_upwards [huS_nn, huS_pot] with x hx_nn hx_pot
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) (-b)),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
        abs_of_nonneg hx_nn, hx_pot]
      congr 2
      exact lintegral_congr_ae (hf_ofReal_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
    exact (hstep1.trans hstep2).trans_eq hstep3
  have hint_le :
      (∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' u x| ^ p) ≤
        ∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' uS x| ^ p :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn_uS)).1 hofReal_le
  exact ⟨uS, φ, huS_norm, hrad, hanti, hnn, hrep, hpos, hint_le⟩

/-- Existence of a unit-norm radial almost-everywhere positive maximizer of the critical weighted
Rellich–Sobolev inequality on `EuclideanSpace ℝ (Fin n)` (`5 ≤ n`, `0 < b < 4`). -/
private lemma exists_radial_pos_unit_maximizer_euclid {n : ℕ} (hn : 5 ≤ n) {b : ℝ} (hb0 : 0 < b)
    (hb4 : b < 4) :
    ∃ W₁ : DotH2 (EuclideanSpace ℝ (Fin n)),
      W₁ ≠ 0 ∧
      ‖W₁‖ = 1 ∧
      DotH2.IsRadial (by simp [hn]) W₁ ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        0 < DotH2.toCriticalLp (by simp [hn]) W₁ x) ∧
      ∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (-b) * |DotH2.toCriticalLp (by simp [hn]) W₁ x| ^ rellichSobolevExp n b =
        rellichSobolevOptimalConst (EuclideanSpace ℝ (Fin n)) b := by
  let En := EuclideanSpace ℝ (Fin n)
  let hn' : 5 ≤ Module.finrank ℝ En := by simp [En, hn]
  have hfin_eq : Module.finrank ℝ En = n := by simp [En]
  set p : ℝ := rellichSobolevExp n b
  set K : ℝ := rellichSobolevOptimalConst En b
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4.le
  have hK_pos : 0 < K := rellichSobolevOptimalConst_pos hn' hb0.le hb4.le
  let S : Set ℝ := { r : ℝ | ∃ v : DotH2 En, v ≠ 0 ∧
    r = (∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' v x| ^
      rellichSobolevExp (Module.finrank ℝ En) b) /
      ‖v‖ ^ rellichSobolevExp (Module.finrank ℝ En) b }
  have hK_eq : K = sSup S := rellichSobolevOptimalConst_eq_sSup hn' hb0.le hb4.le
  have hS_bdd : BddAbove S := rellichSobolevOptimalConst_bddAbove hn' hb0.le hb4.le
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hK_eq, hemp, Real.sSup_empty] at hK_pos
    exact lt_irrefl 0 hK_pos
  have hex_unit : ∀ k : ℕ, ∃ w : DotH2 En, ‖w‖ = 1 ∧
      K - 1 / ((k : ℝ) + 1) <
        ∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' w x| ^ p := by
    intro k
    have hlt : K - 1 / ((k : ℝ) + 1) < sSup S := by
      rw [← hK_eq]
      have hpos_eps : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨v, hv_ne, rfl⟩, hr⟩ := (lt_csSup_iff hS_bdd hS_ne).1 hlt
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    let w : DotH2 En := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hw_int :
        (∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' w x| ^ p) =
          (∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' v x| ^ p) / ‖v‖ ^ p := by
      have hae : (DotH2.toCriticalLp hn' w : En → ℝ) =ᵐ[volume]
          fun x ↦ ‖v‖⁻¹ * DotH2.toCriticalLp hn' v x := by
        dsimp only [w]
        rw [map_smul]
        exact (Lp.coeFn_smul ‖v‖⁻¹ (DotH2.toCriticalLp hn' v)).mono fun x hx ↦ by
          simpa only [Pi.smul_apply, smul_eq_mul] using hx
      have hcongr :
          (∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' w x| ^ p) =
            ∫ x : En, (‖v‖⁻¹) ^ p * (‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' v x| ^ p) := by
        refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx, abs_mul, abs_of_pos (inv_pos.2 hv_pos),
          Real.mul_rpow (inv_nonneg.2 hv_pos.le) (abs_nonneg _)]
        ring
      rw [hcongr, integral_const_mul, Real.inv_rpow hv_pos.le]
      ring
    refine ⟨w, hw_norm, ?_⟩
    simpa only [hfin_eq, p, hw_int] using hr
  have hex_symm : ∀ k : ℕ, ∃ u : DotH2 En, ∃ φ : ℝ → ℝ,
      ‖u‖ = 1 ∧ AntitoneOn φ (Set.Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ φ r) ∧
      ((DotH2.toCriticalLp hn' u : En → ℝ) =ᵐ[volume] fun x ↦ φ ‖x‖) ∧
      K - 1 / ((k : ℝ) + 1) <
        ∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' u x| ^ p := by
    intro k
    obtain ⟨w, hw_norm, hw_gt⟩ := hex_unit k
    obtain ⟨uS, φ, huS_norm, -, hanti, hnn, hrep, -, hle⟩ :=
      exists_radial_antitone_symmetrization hn hb0 hb4 w hw_norm
    exact ⟨uS, φ, huS_norm, hanti, hnn, hrep, lt_of_lt_of_le hw_gt hle⟩
  choose u φ hu_norm hφ_anti hφ_nn hu_ae hu_gt using hex_symm
  have hmax : Tendsto
      (fun k ↦ ∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' (u k) x| ^
        rellichSobolevExp (Module.finrank ℝ En) b)
      atTop (𝓝 K) := by
    have hlow : Tendsto (fun k : ℕ ↦ K - 1 / ((k : ℝ) + 1)) atTop (𝓝 K) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ ?_)
    · simpa only [hfin_eq, p] using (hu_gt k).le
    · have hle := DotH2.integral_weightedRellichSobolev_le_optimal hn' hb0.le hb4.le (u k)
      simpa only [hu_norm k, Real.one_rpow, mul_one] using hle
  obtain ⟨W₀, -, hW₀_norm, hW₀_max⟩ :=
    exists_minimizer_of_radial_antitone_maximizing_seq hn' hb0 hb4 u φ
      hu_norm hφ_anti hφ_nn hu_ae hmax
  obtain ⟨W₁, -, hW₁_norm, hW₁_rad, -, -, -, hW₁_pos, hW₁_ge⟩ :=
    exists_radial_antitone_symmetrization hn hb0 hb4 W₀ hW₀_norm
  have hW₁_ne : W₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hW₁_norm; norm_num at hW₁_norm
  have hW₁_le :
      (∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' W₁ x| ^ p) ≤ K := by
    have hle := DotH2.integral_weightedRellichSobolev_le_optimal hn' hb0.le hb4.le W₁
    simpa only [hfin_eq, p, hW₁_norm, Real.one_rpow, mul_one] using hle
  have hW₀_eq : (∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn' W₀ x| ^ p) = K := by
    simpa only [hfin_eq, p] using hW₀_max
  exact ⟨W₁, hW₁_ne, hW₁_norm, hW₁_rad, hW₁_pos, le_antisymm hW₁_le (hW₀_eq ▸ hW₁_ge)⟩

/-- **Bhakta–Musina Ground State Existence Theorem (Bhakta–Musina 2012, Theorem 5.1)**:
for `E` of dimension `n = Module.finrank ℝ E ≥ 5` and `0 < b < 4`, the critical weighted
Rellich–Sobolev inequality attains its optimal constant `rellichSobolevOptimalConst E b` at a
nontrivial, radial, almost-everywhere positive element `W : DotH2 E` satisfying the weak
biharmonic Rellich ground-state equation `Δ² W = |x|⁻ᵇ |W|^{(8-2b)/(n-4)} W`.

Citation: M. Bhakta and R. Musina, *Entire solutions for a class of variational problems involving
the biharmonic operator and Rellich potentials*, Nonlinear Analysis: Theory, Methods &
Applications **75** (2012), no. 9, 3836–3848, Theorem 5.1. -/
theorem bhakta_musina_groundState_exists
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 < b) (hb4 : b < 4) :
    ∃ W : DotH2 E,
      W ≠ 0 ∧
      DotH2.IsRadial hn W ∧
      (∀ᵐ x ∂(volume : Measure E), 0 < DotH2.toCriticalLp hn W x) ∧
      IsBiharmonicRellichMinimizer hn hb0.le hb4.le W ∧
      IsWeakBiharmonicGroundStatePDE hn hb0.le hb4.le W := by
  let n : ℕ := Module.finrank ℝ E
  let En := EuclideanSpace ℝ (Fin n)
  let hnEn : 5 ≤ Module.finrank ℝ En := by simp [En, hn, n]
  let e : E ≃ₗᵢ[ℝ] En := (stdOrthonormalBasis ℝ E).repr
  obtain ⟨W_En, -, hW_En_norm, hW_En_rad, hW_En_pos, hW_En_max⟩ :=
    exists_radial_pos_unit_maximizer_euclid (n := n) hn hb0 hb4
  let W₁ : DotH2 E := DotH2.congr e.symm W_En
  have hW₁_norm : ‖W₁‖ = 1 := by
    dsimp only [W₁]
    rw [(DotH2.congr e.symm).norm_map, hW_En_norm]
  have hW₁_ne : W₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hW₁_norm; norm_num at hW₁_norm
  have hW₁_rad : DotH2.IsRadial hn W₁ :=
    (DotH2.isRadial_congr_iff hnEn hn e.symm W_En).2 hW_En_rad
  have hW₁_pos : ∀ᵐ x ∂(volume : Measure E), 0 < DotH2.toCriticalLp hn W₁ x := by
    have hpos_e : ∀ᵐ x ∂(volume : Measure E), 0 < DotH2.toCriticalLp hnEn W_En (e x) :=
      e.measurePreserving.quasiMeasurePreserving.ae hW_En_pos
    filter_upwards [DotH2.toCriticalLp_congr_ae hnEn hn e.symm W_En, hpos_e] with x hx hpx
    simpa only [W₁, LinearIsometryEquiv.symm_symm] using hx.symm ▸ hpx
  have hW₁_min :
      ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W₁ x| ^
          rellichSobolevExp (Module.finrank ℝ E) b =
        rellichSobolevOptimalConst E b * ‖W₁‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
    have hcongr := integral_weightedRellichSobolev_congr hnEn hn e.symm b W_En
    have hK_eq : rellichSobolevOptimalConst E b = rellichSobolevOptimalConst En b :=
      rellichSobolevOptimalConst_eq_of_linearIsometryEquiv e b
    have hfinEn : Module.finrank ℝ En = n := by simp [En]
    have hW_En_max' :
        ∫ x : En, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hnEn W_En x| ^
            rellichSobolevExp (Module.finrank ℝ En) b =
          rellichSobolevOptimalConst En b := by
      simpa only [hfinEn] using hW_En_max
    rw [hW₁_norm, Real.one_rpow, mul_one, hK_eq]
    exact hcongr.trans hW_En_max'
  obtain ⟨c, hc_pos, hc_min, hc_pde⟩ :=
    exists_pos_smul_weak_groundState_pde hn hb0.le hb4 hW₁_ne hW₁_min
  let W : DotH2 E := c • W₁
  have hW_ne : W ≠ 0 := smul_ne_zero hc_pos.ne' hW₁_ne
  have hW_rad : DotH2.IsRadial hn W := hW₁_rad.smul c
  have hW_pos : ∀ᵐ x ∂(volume : Measure E), 0 < DotH2.toCriticalLp hn W x := by
    have hsmul : (DotH2.toCriticalLp hn W : E → ℝ) =ᵐ[volume]
        fun x ↦ c * DotH2.toCriticalLp hn W₁ x := by
      dsimp only [W]
      rw [map_smul]
      exact (Lp.coeFn_smul c (DotH2.toCriticalLp hn W₁)).mono fun x hx ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul] using hx
    filter_upwards [hsmul, hW₁_pos] with x hx hpx
    rw [hx]
    exact mul_pos hc_pos hpx
  exact ⟨W, hW_ne, hW_rad, hW_pos, ⟨hW_ne, hc_min⟩, hc_pde⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Existence of a Bhakta–Musina radial positive ground state `W : DotH2 E` satisfying all three
Pohozaev identities (`\eqref{P1}`, `\eqref{P2}`, `\eqref{optimal}`). -/
theorem exists_bhakta_musina_pohozaev_groundState
    (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 < b) (hb4 : b < 4) :
    ∃ W : DotH2 E,
      W ≠ 0 ∧
      DotH2.IsRadial hn W ∧
      IsBiharmonicRellichMinimizer hn hb0.le hb4.le W ∧
      IsWeakBiharmonicGroundStatePDE hn hb0.le hb4.le W ∧
      dotH2Energy hn b W = ((4 - b) / (2 * ((Module.finrank ℝ E : ℝ) - b))) * ‖W‖ ^ 2 ∧
      rellichSobolevOptimalConst E b =
        1 / ‖W‖ ^ ((8 - 2 * b) / ((Module.finrank ℝ E : ℝ) - 4)) := by
  obtain ⟨W, hne, hrad, -, hmin, hW⟩ := bhakta_musina_groundState_exists hn hb0 hb4
  exact ⟨W, hne, hrad, hmin, hW, pohozaev_energy_eq hW,
    rellichSobolevOptimalConst_eq_inv_norm_pow hmin hW⟩

end BhaktaMusinaGroundState

end BiharmonicSchrodinger
