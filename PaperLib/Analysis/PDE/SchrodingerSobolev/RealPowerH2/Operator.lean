module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Basic
public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Derivatives
public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Mapping

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Exact `H²(E, ℂ)` Mapping, Chain Rules, Growth, and `L²`-Lipschitz Stability for `|u|^{p - 1} u`

This module constructs the gauge-invariant real-power nonlinearity `F_p(u) = |u|^{p - 1} u` on
`H²(E, ℂ)` for every finite-dimensional real inner product space `E` with `Module.finrank ℝ E ≤ 3`
and every real exponent `p ≥ 2`, and establishes its distributional chain rules and quantitative
growth and `L²`-Lipschitz estimates:

* `TauCeti.sobolevRealPowerH2`, `TauCeti.sobolevToLp2_sobolevRealPowerH2`,
  `TauCeti.sobolevRealPowerH2_zero`: exact `H²(E, ℂ) → H²(E, ℂ)` mapping.
* `TauCeti.toLp_lineDerivH_sobolevRealPowerH2`,
  `TauCeti.toLp_lineDerivH_lineDerivH_sobolevRealPowerH2`: exact first- and second-order
  distributional chain rules on `H²(E, ℂ)`.
* `TauCeti.exists_norm_sobolevRealPowerH2_le`: homogeneous growth `‖F_p(u)‖_{H²} ≤ C ‖u‖_{H²}^p`.
* `TauCeti.exists_norm_toLp2_sobolevRealPowerH2_sub_le`: `L²`-Lipschitz stability on `H²(E, ℂ)`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TemperedDistribution
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace LineDeriv

namespace TauCeti

section RealPowerH2Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Exact `H²` mapping, distributional chain rules, growth, and `L²`-Lipschitz bounds -/

private theorem ae_le_top_sobolevToLp2 (hd : Module.finrank ℝ E ≤ 3) (u : H^{2}(E, ℂ)) :
    ∃ C > 0, ∀ᵐ x ∂(volume : Measure E),
      ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x‖ ≤ C * ‖u‖ := by
  have hd2 : (Module.finrank ℝ E : ℝ) < 2 * 2 := by
    have : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd
    linarith
  obtain ⟨C, hC, hbd⟩ := exists_eLpNorm_top_sobolevToLp2_le (E := E) hd2
  exact ⟨C, hC, ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _)
    (mul_nonneg hC.le (norm_nonneg u)) (hbd u)⟩

private theorem memLp_sobolev_complexPowerNonlin (hd : Module.finrank ℝ E ≤ 3) {p : ℝ} (hp : 2 ≤ p)
    (u : H^{2}(E, ℂ)) :
    MemLp (fun x ↦ complexPowerNonlin p
      (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)) 2 volume := by
  obtain ⟨C, _, hae⟩ := ae_le_top_sobolevToLp2 hd u
  exact memLp_complexPowerNonlin_of_linfty (by linarith) (Lp.memLp _) hae

private theorem memLp_sobolev_complexPowerNonlinD1 (hd : Module.finrank ℝ E ≤ 3) {p : ℝ}
    (hp : 2 ≤ p) (u : H^{2}(E, ℂ)) (v : E) :
    MemLp (fun x ↦ complexPowerNonlinD1 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
      (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u) x)) 2 volume := by
  obtain ⟨C, _, hae⟩ := ae_le_top_sobolevToLp2 hd u
  exact memLp_complexPowerNonlinD1_of_linfty (by linarith) (Lp.aestronglyMeasurable _)
    (Lp.memLp _) hae

private theorem memLp_sobolev_complexPowerNonlinD2 (hd : Module.finrank ℝ E ≤ 3) {p : ℝ}
    (hp : 2 ≤ p) (u : H^{2}(E, ℂ)) (v w : E) :
    MemLp (fun x ↦
      complexPowerNonlinD2 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u) x)
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 w u) x) +
      complexPowerNonlinD1 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
        ((lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v u)).toLp x)) 2 volume := by
  obtain ⟨C, hC, hae⟩ := ae_le_top_sobolevToLp2 hd u
  obtain ⟨C4, _, hbd4⟩ := eLpNorm_four_lineDerivH2_le (E := E) hd
  have hv4 : MemLp (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u)) 4 volume :=
    (hbd4 v u).trans_lt ENNReal.ofReal_lt_top
  have hw4 : MemLp (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 w u)) 4 volume :=
    (hbd4 w u).trans_lt ENNReal.ofReal_lt_top
  exact (memLp_complexPowerNonlinD2_of_linfty_L4 hp (mul_nonneg hC.le (norm_nonneg u))
    (Lp.aestronglyMeasurable _) hv4 hw4 hae).add
    (memLp_complexPowerNonlinD1_of_linfty (p := p) (by linarith) (Lp.aestronglyMeasurable _)
      (Lp.memLp ((lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v u)).toLp)) hae)

/-- `L²` convergence criterion for `D F_p(u_n)[h_n] → D F_p(u)[h]` when `u_n → u` in `L^∞`
(uniformly bounded by `M`) and `h_n → h` in `L²` (uniformly bounded in `L²`). -/
theorem tendsto_eLpNorm_two_complexPowerNonlinD1_sub {p M : ℝ} (hp : 2 ≤ p) (hM : 0 ≤ M)
    {u : E → ℂ} {u_n : ℕ → E → ℂ} {h : E → ℂ} {h_n : ℕ → E → ℂ}
    (hu_m : AEStronglyMeasurable u volume) (hun_m : ∀ n, AEStronglyMeasurable (u_n n) volume)
    (hh_m : AEStronglyMeasurable h volume) (hhn_m : ∀ n, AEStronglyMeasurable (h_n n) volume)
    (hu_bd : ∀ᵐ x ∂(volume : Measure E), ‖u x‖ ≤ M)
    (hun_bd : ∀ n, ∀ᵐ x ∂(volume : Measure E), ‖u_n n x‖ ≤ M)
    (hhn2_bd : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, eLpNorm (h_n n) 2 volume ≤ B)
    (hu_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ u_n n x - u x) ∞ volume) atTop (𝓝 0))
    (hh_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ h_n n x - h x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ complexPowerNonlinD1 p (u_n n x) (h_n n x) -
        complexPowerNonlinD1 p (u x) (h x)) 2 volume) atTop (𝓝 0) := by
  obtain ⟨B, hB_ne, hhn_le⟩ := hhn2_bd
  set C1 : ℝ := (p - 1) * (3 + |p - 3|) * M ^ (p - 2)
  set C0 : ℝ := p * M ^ (p - 1)
  have hC1 : 0 ≤ C1 :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.rpow_nonneg hM _)
  have hC0 : 0 ≤ C0 := mul_nonneg (by linarith) (Real.rpow_nonneg hM _)
  let A : ℕ → E → ℂ := fun n x ↦
    complexPowerNonlinD1 p (u_n n x) (h_n n x) - complexPowerNonlinD1 p (u x) (h_n n x)
  let D : ℕ → E → ℂ := fun n x ↦ complexPowerNonlinD1 p (u x) (h_n n x - h x)
  have hA_m (n : ℕ) : AEStronglyMeasurable (A n) volume :=
    (aestronglyMeasurable_complexPowerNonlinD1 p (hun_m n) (hhn_m n)).sub
      (aestronglyMeasurable_complexPowerNonlinD1 p hu_m (hhn_m n))
  have hD_m (n : ℕ) : AEStronglyMeasurable (D n) volume :=
    aestronglyMeasurable_complexPowerNonlinD1 p hu_m ((hhn_m n).sub hh_m)
  have hA_le (n : ℕ) : eLpNorm (A n) 2 volume ≤
      ENNReal.ofReal C1 * (eLpNorm (fun x ↦ u_n n x - u x) ∞ volume * B) := by
    have hsmul : eLpNorm (fun x ↦ ‖u_n n x - u x‖ • ‖h_n n x‖) 2 volume ≤
        eLpNorm (fun x ↦ u_n n x - u x) ∞ volume * eLpNorm (h_n n) 2 volume := by
      have h1 := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (p := 2) (φ := fun x ↦ ‖u_n n x - u x‖)
        (f := fun x ↦ ‖h_n n x‖) (μ := volume) ((hun_m n).sub hu_m).norm
      have hnu : eLpNorm (fun x ↦ ‖u_n n x - u x‖) ∞ volume =
          eLpNorm (fun x ↦ u_n n x - u x) ∞ volume :=
        eLpNorm_norm (fun x ↦ u_n n x - u x) ((hun_m n).sub hu_m)
      rw [hnu, eLpNorm_norm _ (hhn_m n)] at h1
      exact h1
    let c1 : ℝ≥0 := ⟨C1, hC1⟩
    have hc1 : ENNReal.ofReal C1 = (c1 : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hC1
    calc eLpNorm (A n) 2 volume
        ≤ ENNReal.ofReal C1 * eLpNorm (fun x ↦ ‖u_n n x - u x‖ • ‖h_n n x‖) 2 volume := by
          rw [hc1]
          refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := c1) (hA_m n) ?_ 2
          filter_upwards [hu_bd, hun_bd n] with x hux hunx
          have hmax : max ‖u_n n x‖ ‖u x‖ ≤ M := max_le hunx hux
          have hrpow : (max ‖u_n n x‖ ‖u x‖) ^ (p - 2) ≤ M ^ (p - 2) :=
            Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg _)) hmax (by linarith)
          have hnorm_le : ‖A n x‖ ≤ C1 * (‖u_n n x - u x‖ * ‖h_n n x‖) := by
            have h1 : 0 ≤ (p - 1) * (3 + |p - 3|) := mul_nonneg (by linarith) (by positivity)
            have h2 : 0 ≤ ‖u_n n x - u x‖ * ‖h_n n x‖ := by positivity
            calc ‖A n x‖
                ≤ (p - 1) * (3 + |p - 3|) * (max ‖u_n n x‖ ‖u x‖) ^ (p - 2) *
                    ‖u_n n x - u x‖ * ‖h_n n x‖ := norm_complexPowerNonlinD1_sub_le hp _ _ _
              _ = ((p - 1) * (3 + |p - 3|) * (max ‖u_n n x‖ ‖u x‖) ^ (p - 2)) *
                    (‖u_n n x - u x‖ * ‖h_n n x‖) := by ring
              _ ≤ C1 * (‖u_n n x - u x‖ * ‖h_n n x‖) := by dsimp only [C1]; gcongr
          have hmul : ENNReal.ofReal (C1 * (‖u_n n x - u x‖ * ‖h_n n x‖)) =
              (c1 : ℝ≥0∞) * ‖‖u_n n x - u x‖ • ‖h_n n x‖‖ₑ := by
            rw [ENNReal.ofReal_mul hC1, hc1, smul_eq_mul,
              Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          rw [← ofReal_norm, ← hmul]
          exact ENNReal.ofReal_le_ofReal hnorm_le
      _ ≤ ENNReal.ofReal C1 *
            (eLpNorm (fun x ↦ u_n n x - u x) ∞ volume * eLpNorm (h_n n) 2 volume) := by gcongr
      _ ≤ ENNReal.ofReal C1 * (eLpNorm (fun x ↦ u_n n x - u x) ∞ volume * B) := by
            gcongr; exact hhn_le n
  have hD_le (n : ℕ) : eLpNorm (D n) 2 volume ≤
      ENNReal.ofReal C0 * eLpNorm (fun x ↦ h_n n x - h x) 2 volume := by
    let c0 : ℝ≥0 := ⟨C0, hC0⟩
    have hc0 : ENNReal.ofReal C0 = (c0 : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hC0
    rw [hc0]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := c0) (hD_m n) ?_ 2
    filter_upwards [hu_bd] with x hux
    have hrpow : ‖u x‖ ^ (p - 1) ≤ M ^ (p - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) hux (by linarith)
    have hnorm_le : ‖D n x‖ ≤ C0 * ‖h_n n x - h x‖ := by
      calc ‖D n x‖ ≤ p * ‖u x‖ ^ (p - 1) * ‖h_n n x - h x‖ :=
            norm_complexPowerNonlinD1_le (by linarith) _ _
        _ ≤ C0 * ‖h_n n x - h x‖ := by dsimp only [C0]; gcongr
    rw [← ofReal_norm, ← ofReal_norm, ← hc0, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  have hA_lim : Tendsto (fun n ↦ eLpNorm (A n) 2 volume) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal C1 *
        (eLpNorm (fun x ↦ u_n n x - u x) ∞ volume * B)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hu_lim (Or.inr hB_ne))
        (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hA_le
  have hD_lim : Tendsto (fun n ↦ eLpNorm (D n) 2 volume) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal C0 *
        eLpNorm (fun x ↦ h_n n x - h x) 2 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hh_lim (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hD_le
  have hle (n : ℕ) : eLpNorm (fun x ↦ complexPowerNonlinD1 p (u_n n x) (h_n n x) -
        complexPowerNonlinD1 p (u x) (h x)) 2 volume ≤
      eLpNorm (A n) 2 volume + eLpNorm (D n) 2 volume := by
    have hfun : (fun x ↦ complexPowerNonlinD1 p (u_n n x) (h_n n x) -
        complexPowerNonlinD1 p (u x) (h x)) = A n + D n := by
      ext x; simp only [A, D, Pi.add_apply, complexPowerNonlinD1_sub_right]; ring
    rw [hfun]
    exact eLpNorm_add_le one_le_two
  have hrhs : Tendsto (fun n ↦ eLpNorm (A n) 2 volume + eLpNorm (D n) 2 volume) atTop (𝓝 0) := by
    simpa using hA_lim.add hD_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle

private theorem lineDerivOp_complexPowerNonlin_H2 (hd : Module.finrank ℝ E ≤ 3) {p : ℝ}
    (hp : 2 ≤ p) (u : H^{2}(E, ℂ)) (v w : E) :
    ∂_{v} (Lp.toTemperedDistribution ((memLp_sobolev_complexPowerNonlin hd hp u).toLp _)) =
      Lp.toTemperedDistribution ((memLp_sobolev_complexPowerNonlinD1 hd hp u v).toLp _) ∧
    ∂_{w} (Lp.toTemperedDistribution ((memLp_sobolev_complexPowerNonlinD1 hd hp u v).toLp _)) =
      Lp.toTemperedDistribution ((memLp_sobolev_complexPowerNonlinD2 hd hp u v w).toLp _) := by
  -- Approximate `u` by Schwartz functions `ψ_n → u` in `H²(E, ℂ)`
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) 2
    (p := 2) ENNReal.ofNat_ne_top
  have hmem_cl : u ∈ closure (Set.range (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ)
      2 2)) := hdense u
  rw [mem_closure_iff_seq_limit] at hmem_cl
  obtain ⟨u_seq, hu_mem, hu_lim⟩ := hmem_cl
  choose ψ hψ using fun n ↦ hu_mem n
  have hψ_lim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) 2 2 (ψ n))
      atTop (𝓝 u) := by
    simpa only [hψ] using hu_lim
  let U : ℕ → H^{2}(E, ℂ) := fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM 2 2 (ψ n)
  let u0 : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u
  let uv : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u)
  let uw : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 w u)
  let uwv : E → ℂ := (lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v u)).toLp
  -- Identify `sobolevToLp2 (U n)`, `∂_v (U n)`, `∂_w ∂_v (U n)` with `ψ n` and its derivatives
  have hU0 (n : ℕ) : (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (U n) : E → ℂ) =ᵐ[volume]
      (ψ n : E → ℂ) := by
    have h : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (U n) = (ψ n).toLp 2 := by
      refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure E)) (p := 2)) ?_
      simp [U, SchwartzMap.toDistr_toBesselPotentialSpaceCLM, Lp.toTemperedDistribution_toLp_eq]
    rw [h]; exact (ψ n).coeFn_toLp 2
  have hU1 (a : E) (n : ℕ) :
      (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 a (U n)) : E → ℂ) =ᵐ[volume]
        ((∂_{a} (ψ n) : 𝓢(E, ℂ)) : E → ℂ) := by
    have h : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 a (U n)) =
        (∂_{a} (ψ n)).toLp 2 := by
      refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure E)) (p := 2)) ?_
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        toDistr_sobolevToLp2, toDistr_lineDerivH, U,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM, Lp.toTemperedDistribution_toLp_eq]
      exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq (ψ n) a
    rw [h]; exact (∂_{a} (ψ n)).coeFn_toLp 2
  have hU2 (n : ℕ) :
      ((lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (U n))).toLp : E → ℂ) =ᵐ[volume]
        ((∂_{w} (∂_{v} (ψ n)) : 𝓢(E, ℂ)) : E → ℂ) := by
    have h : (lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (U n))).toLp =
        (∂_{w} (∂_{v} (ψ n))).toLp 2 := by
      refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure E)) (p := 2)) ?_
      have h0 : ((lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (U n))).toLp : 𝓢'(E, ℂ)) =
          (lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (U n))).toDistr := by
        have hb := (lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (U n))).bessel_toDistr_eq_toLp
        have h211 : besselPotential E ℂ (2 - 1 - 1) = ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) := by
          rw [show (2 : ℝ) - 1 - 1 = 0 by norm_num, besselPotential_zero]
        rw [h211, ContinuousLinearMap.id_apply] at hb
        exact hb.symm
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, h0,
        toDistr_lineDerivH, U, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        Lp.toTemperedDistribution_toLp_eq]
      rw [TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq (ψ n) v,
        TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq (∂_{v} (ψ n)) w]
    rw [h]; exact (∂_{w} (∂_{v} (ψ n))).coeFn_toLp 2
  -- Uniform `H²` bound on `U n` and `u`
  have hU_bdd : ∃ R : ℝ, 0 ≤ R ∧ ‖u‖ ≤ R ∧ ∀ n, ‖U n‖ ≤ R := by
    obtain ⟨R0, hR0⟩ := (hψ_lim.norm).isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hR0
    obtain ⟨N, hN⟩ := hR0
    let S : Finset ℕ := Finset.range (N + 1)
    let R : ℝ := max (max ‖u‖ R0) (S.sup' ⟨0, by simp [S]⟩ (fun k ↦ ‖U k‖))
    refine ⟨R, le_trans (norm_nonneg u) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (f := fun k ↦ ‖U k‖)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) (le_max_right _ _)
    · exact le_trans (hN n (by omega)) (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨R, hR0, huR, hUR⟩ := hU_bdd
  -- Sobolev `L^∞` and `L⁴` constants
  have hd2 : (Module.finrank ℝ E : ℝ) < 2 * 2 := by
    have : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd
    linarith
  obtain ⟨Cinf, hCinf, hbd_inf⟩ := exists_eLpNorm_top_sobolevToLp2_le (E := E) hd2
  obtain ⟨C4, hC4, hbd_4⟩ := eLpNorm_four_lineDerivH2_le (E := E) hd
  set M : ℝ := Cinf * R
  have hM : 0 ≤ M := mul_nonneg hCinf.le hR0
  -- Convergences `U n → u` in `L^∞`, `L²`, `∂_a (U n) → ∂_a u` in `L⁴`/`L²`, `∂_w ∂_v → ∂_w ∂_v`
  have hu_norm_lim : Tendsto (fun n ↦ ‖U n - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hψ_lim
  have hψ_inf_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ ψ n x - u0 x) ∞ volume) atTop (𝓝 0) := by
    have hle (n : ℕ) : eLpNorm (fun x ↦ ψ n x - u0 x) ∞ volume ≤
        ENNReal.ofReal (Cinf * ‖U n - u‖) := by
      have hcongr : (fun x ↦ ψ n x - u0 x) =ᵐ[volume]
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (U n - u) : E → ℂ) := by
        rw [map_sub]
        filter_upwards [hU0 n, Lp.coeFn_sub (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (U n))
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u)] with x h1 h2
        rw [h2, Pi.sub_apply, h1]
      rw [eLpNorm_congr_ae hcongr]
      exact hbd_inf (U n - u)
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal (Cinf * ‖U n - u‖)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ Cinf * ‖U n - u‖) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hu_norm_lim
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle
  have hd_L4_lim (a : E) : Tendsto (fun n ↦ eLpNorm (fun x ↦ ∂_{a} (ψ n) x -
      sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 a u) x) 4 volume)
      atTop (𝓝 0) := by
    have hle (n : ℕ) : eLpNorm (fun x ↦ ∂_{a} (ψ n) x -
        sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 a u) x) 4 volume ≤
        ENNReal.ofReal (C4 * ‖lineDerivH ℂ 2 a (U n - u)‖) := by
      have hcongr : (fun x ↦ ∂_{a} (ψ n) x -
          sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 a u) x) =ᵐ[volume]
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 a (U n - u)) : E → ℂ) := by
        rw [map_sub, map_sub]
        filter_upwards [hU1 a n, Lp.coeFn_sub
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 a (U n)))
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 a u))] with x h1 h2
        rw [h2, Pi.sub_apply, h1]
      rw [eLpNorm_congr_ae hcongr]
      exact hbd_4 a (U n - u)
    have hlim_a : Tendsto (fun n ↦ ‖lineDerivH ℂ 2 a (U n - u)‖) atTop (𝓝 0) := by
      have := ((lineDerivH ℂ 2 a).continuous.tendsto u).comp hψ_lim
      have := tendsto_iff_norm_sub_tendsto_zero.1 this
      simpa only [Function.comp_def, ← map_sub] using this
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal (C4 * ‖lineDerivH ℂ 2 a (U n - u)‖))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ C4 * ‖lineDerivH ℂ 2 a (U n - u)‖) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hlim_a
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle
  have hd_L2_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ ∂_{v} (ψ n) x - uv x) 2 volume)
      atTop (𝓝 0) := by
    have hlim_lp : Tendsto (fun n ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
        (lineDerivH ℂ 2 v (U n))) atTop
        (𝓝 (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u))) :=
      (((sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)).comp (lineDerivH ℂ 2 v)).continuous.tendsto
        u).comp hψ_lim
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim_lp
    have heq (n : ℕ) : eLpNorm (fun x ↦ ∂_{v} (ψ n) x - uv x) 2 volume =
        eLpNorm ((sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 v (U n)) : E → ℂ) - uv) 2 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hU1 v n] with x h1
      rw [Pi.sub_apply, h1]
    simpa only [heq] using hlim_lp
  have hd2_L2_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ ∂_{w} (∂_{v} (ψ n)) x - uwv x) 2 volume)
      atTop (𝓝 0) := by
    have hlim_lp : Tendsto (fun n ↦ (lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (U n))).toLp)
        atTop (𝓝 (lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v u)).toLp) := by
      have hcont := ((BesselPotentialSpace.toLpₗᵢ E ℂ (2 - 1 - 1) 2).continuous.comp
        ((lineDerivH ℂ (2 - 1) w).comp (lineDerivH ℂ 2 v)).continuous).tendsto u
      simpa [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using hcont.comp hψ_lim
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim_lp
    have heq (n : ℕ) : eLpNorm (fun x ↦ ∂_{w} (∂_{v} (ψ n)) x - uwv x) 2 volume =
        eLpNorm (((lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (U n))).toLp : E → ℂ) - uwv)
          2 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hU2 n] with x h1
      rw [Pi.sub_apply, h1]
    simpa only [heq] using hlim_lp
  -- Apply `schwartz_lineDerivOp_complexPowerNonlin` to each `ψ n`
  choose hFn hD1n hD2n hEq1 hEq2 using fun n ↦ schwartz_lineDerivOp_complexPowerNonlin hp (ψ n) v w
  -- Uniform `L^∞` bounds on `ψ n` and `u`
  have hu_M : ∀ᵐ x ∂(volume : Measure E), ‖u0 x‖ ≤ M :=
    ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _) hM
      ((hbd_inf u).trans (ENNReal.ofReal_le_ofReal (by dsimp only [M]; gcongr)))
  have hψ_M (n : ℕ) : ∀ᵐ x ∂(volume : Measure E), ‖ψ n x‖ ≤ M := by
    have h1 := ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _) hM
      ((hbd_inf (U n)).trans (ENNReal.ofReal_le_ofReal (by dsimp only [M]; gcongr; exact hUR n)))
    filter_upwards [h1, hU0 n] with x hx heq
    rwa [← heq]
  -- Step 1: `F(ψ n) → F(u)` in `L²`
  have hF_lim : Tendsto (fun n ↦ (hFn n).toLp _) atTop
      (𝓝 ((memLp_sobolev_complexPowerNonlin hd hp u).toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    set C0 : ℝ := 2 * p * M ^ (p - 1)
    have hC0 : 0 ≤ C0 := mul_nonneg (by linarith) (Real.rpow_nonneg hM _)
    let c0 : ℝ≥0 := ⟨C0, hC0⟩
    have hc0 : ENNReal.ofReal C0 = (c0 : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hC0
    have hle (n : ℕ) : eLpNorm ((fun x ↦ complexPowerNonlin p (ψ n x)) -
        fun x ↦ complexPowerNonlin p (u0 x)) 2 volume ≤
        ENNReal.ofReal C0 *
          eLpNorm ((sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (U n) : E → ℂ) - u0) 2 volume := by
      rw [hc0]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := c0)
        ((hFn n).aestronglyMeasurable.sub
          (memLp_sobolev_complexPowerNonlin hd hp u).aestronglyMeasurable) ?_ 2
      filter_upwards [hψ_M n, hu_M, hU0 n] with x h1 h2 h3
      have hr1 : ‖ψ n x‖ ^ (p - 1) ≤ M ^ (p - 1) :=
        Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
      have hr2 : ‖u0 x‖ ^ (p - 1) ≤ M ^ (p - 1) :=
        Real.rpow_le_rpow (norm_nonneg _) h2 (by linarith)
      have hnorm : ‖complexPowerNonlin p (ψ n x) - complexPowerNonlin p (u0 x)‖ ≤
          C0 * ‖ψ n x - u0 x‖ := by
        calc ‖complexPowerNonlin p (ψ n x) - complexPowerNonlin p (u0 x)‖
            ≤ p * (‖ψ n x‖ ^ (p - 1) + ‖u0 x‖ ^ (p - 1)) * ‖ψ n x - u0 x‖ :=
              norm_complexPowerNonlin_sub_le (by linarith) _ _
          _ ≤ p * (M ^ (p - 1) + M ^ (p - 1)) * ‖ψ n x - u0 x‖ := by gcongr
          _ = C0 * ‖ψ n x - u0 x‖ := by dsimp [C0]; ring
      rw [Pi.sub_apply, Pi.sub_apply, h3, ← ofReal_norm, ← ofReal_norm, ← hc0,
        ← ENNReal.ofReal_mul hC0]
      exact ENNReal.ofReal_le_ofReal hnorm
    have hu_L2 : Tendsto (fun n ↦ eLpNorm
        ((sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (U n) : E → ℂ) - u0) 2 volume) atTop (𝓝 0) := by
      have hlim_lp := ((sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)).continuous.tendsto u).comp hψ_lim
      rwa [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim_lp
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal C0 *
        eLpNorm ((sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (U n) : E → ℂ) - u0) 2 volume)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hu_L2 (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle
  -- Step 2: `D1(ψ n)[∂_v ψ n] → D1(u)[∂_v u]` in `L²`
  have hD1_lim : Tendsto (fun n ↦ (hD1n n).toLp _) atTop
      (𝓝 ((memLp_sobolev_complexPowerNonlinD1 hd hp u v).toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hbd_v : ∃ B : ℝ≥0∞, B ≠ ∞ ∧
        ∀ n, eLpNorm ((∂_{v} (ψ n) : 𝓢(E, ℂ)) : E → ℂ) 2 volume ≤ B := by
      refine ⟨ENNReal.ofReal (‖lineDerivH (E := E) ℂ 2 v‖ * R), ENNReal.ofReal_ne_top, fun n ↦ ?_⟩
      rw [eLpNorm_congr_ae (hU1 v n).symm, ← Lp.eNorm_def, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := norm_sobolevToLp2_le (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v (U n))
      have h2 : ‖lineDerivH ℂ 2 v (U n)‖ ≤ ‖lineDerivH (E := E) ℂ 2 v‖ * R :=
        ((lineDerivH ℂ 2 v).le_opNorm (U n)).trans
          (mul_le_mul_of_nonneg_left (hUR n) (norm_nonneg _))
      exact h1.trans h2
    exact tendsto_eLpNorm_two_complexPowerNonlinD1_sub hp hM (Lp.aestronglyMeasurable _)
      (fun n ↦ (ψ n).continuous.aestronglyMeasurable) (Lp.aestronglyMeasurable _)
      (fun n ↦ (∂_{v} (ψ n)).continuous.aestronglyMeasurable) hu_M hψ_M hbd_v hψ_inf_lim
      hd_L2_lim
  -- Step 3: `D2(ψ n)[∂_v ψ n, ∂_w ψ n] + D1(ψ n)[∂_w ∂_v ψ n] → ...` in `L²`
  have hD2_lim : Tendsto (fun n ↦ (hD2n n).toLp _) atTop
      (𝓝 ((memLp_sobolev_complexPowerNonlinD2 hd hp u v w).toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    let G2 : ℕ → E → ℂ := fun n x ↦
      complexPowerNonlinD2 p (ψ n x) (∂_{v} (ψ n) x) (∂_{w} (ψ n) x) -
        complexPowerNonlinD2 p (u0 x) (uv x) (uw x)
    let G1 : ℕ → E → ℂ := fun n x ↦
      complexPowerNonlinD1 p (ψ n x) (∂_{w} (∂_{v} (ψ n)) x) -
        complexPowerNonlinD1 p (u0 x) (uwv x)
    have hD2_part : Tendsto (fun n ↦ eLpNorm (G2 n) 2 volume) atTop (𝓝 0) := by
      have hv4_ne : eLpNorm uv 4 volume ≠ ∞ :=
        ((hbd_4 v u).trans_lt ENNReal.ofReal_lt_top).ne
      have hw4_ne : eLpNorm uw 4 volume ≠ ∞ :=
        ((hbd_4 w u).trans_lt ENNReal.ofReal_lt_top).ne
      have hwn4_bd : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n,
          eLpNorm ((∂_{w} (ψ n) : 𝓢(E, ℂ)) : E → ℂ) 4 volume ≤ B := by
        refine ⟨ENNReal.ofReal (C4 * (‖lineDerivH (E := E) ℂ 2 w‖ * R)),
          ENNReal.ofReal_ne_top, fun n ↦ ?_⟩
        rw [eLpNorm_congr_ae (hU1 w n).symm]
        refine (hbd_4 w (U n)).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : ‖lineDerivH ℂ 2 w (U n)‖ ≤ ‖lineDerivH (E := E) ℂ 2 w‖ * R :=
          ((lineDerivH ℂ 2 w).le_opNorm (U n)).trans
            (mul_le_mul_of_nonneg_left (hUR n) (norm_nonneg _))
        exact mul_le_mul_of_nonneg_left h1 hC4.le
      exact tendsto_eLpNorm_two_complexPowerNonlinD2_sub hp hM (Lp.aestronglyMeasurable _)
        (fun n ↦ (ψ n).continuous.aestronglyMeasurable) (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _) (fun n ↦ (∂_{v} (ψ n)).continuous.aestronglyMeasurable)
        (fun n ↦ (∂_{w} (ψ n)).continuous.aestronglyMeasurable) hu_M hψ_M hv4_ne hw4_ne hwn4_bd
        hψ_inf_lim (hd_L4_lim v) (hd_L4_lim w)
        (ae_lineDerivH2_eq_zero_of_sobolevToLp2_eq_zero u v)
    have hD1_part : Tendsto (fun n ↦ eLpNorm (G1 n) 2 volume) atTop (𝓝 0) := by
      have hbd_wv : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n,
          eLpNorm ((∂_{w} (∂_{v} (ψ n)) : 𝓢(E, ℂ)) : E → ℂ) 2 volume ≤ B := by
        refine ⟨ENNReal.ofReal (‖lineDerivH (E := E) ℂ (2 - 1) w‖ *
            (‖lineDerivH (E := E) ℂ 2 v‖ * R)), ENNReal.ofReal_ne_top, fun n ↦ ?_⟩
        rw [eLpNorm_congr_ae (hU2 n).symm, ← Lp.eNorm_def, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [BesselPotentialSpace.norm_toLp_eq]
        have hstep1 := (lineDerivH ℂ (2 - 1) w).le_opNorm (lineDerivH ℂ 2 v (U n))
        have hstep2 : ‖lineDerivH ℂ 2 v (U n)‖ ≤ ‖lineDerivH (E := E) ℂ 2 v‖ * R :=
          ((lineDerivH ℂ 2 v).le_opNorm (U n)).trans
            (mul_le_mul_of_nonneg_left (hUR n) (norm_nonneg _))
        exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (norm_nonneg _))
      exact tendsto_eLpNorm_two_complexPowerNonlinD1_sub hp hM (Lp.aestronglyMeasurable _)
        (fun n ↦ (ψ n).continuous.aestronglyMeasurable)
        (Lp.aestronglyMeasurable ((lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v u)).toLp))
        (fun n ↦ (∂_{w} (∂_{v} (ψ n))).continuous.aestronglyMeasurable) hu_M hψ_M hbd_wv
        hψ_inf_lim hd2_L2_lim
    have hle (n : ℕ) : eLpNorm (fun x ↦
        (complexPowerNonlinD2 p (ψ n x) (∂_{v} (ψ n) x) (∂_{w} (ψ n) x) +
          complexPowerNonlinD1 p (ψ n x) (∂_{w} (∂_{v} (ψ n)) x)) -
        (complexPowerNonlinD2 p (u0 x) (uv x) (uw x) +
          complexPowerNonlinD1 p (u0 x) (uwv x))) 2 volume ≤
        eLpNorm (G2 n) 2 volume + eLpNorm (G1 n) 2 volume := by
      have hfun : (fun x ↦
          (complexPowerNonlinD2 p (ψ n x) (∂_{v} (ψ n) x) (∂_{w} (ψ n) x) +
            complexPowerNonlinD1 p (ψ n x) (∂_{w} (∂_{v} (ψ n)) x)) -
          (complexPowerNonlinD2 p (u0 x) (uv x) (uw x) +
            complexPowerNonlinD1 p (u0 x) (uwv x))) = G2 n + G1 n := by
        ext x; simp only [G2, G1, Pi.add_apply]; ring
      rw [hfun]
      exact eLpNorm_add_le one_le_two
    have hrhs : Tendsto (fun n ↦ eLpNorm (G2 n) 2 volume + eLpNorm (G1 n) 2 volume)
        atTop (𝓝 0) := by
      simpa using hD2_part.add hD1_part
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle
  -- Conclude distributional identities by continuity
  have hclm := (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).continuous
  have hdl1 := (LineDeriv.lineDerivOpCLM ℝ (𝓢'(E, ℂ)) v).continuous
  have hdl2 := (LineDeriv.lineDerivOpCLM ℝ (𝓢'(E, ℂ)) w).continuous
  constructor
  · have hlhs := (hdl1.comp hclm).tendsto _ |>.comp hF_lim
    have hrhs := hclm.tendsto _ |>.comp hD1_lim
    have heq : (fun n ↦ ∂_{v} (Lp.toTemperedDistribution ((hFn n).toLp _))) =
        fun n ↦ Lp.toTemperedDistribution ((hD1n n).toLp _) := funext hEq1
    have hlhs' : Tendsto (fun n ↦ Lp.toTemperedDistribution ((hD1n n).toLp _)) atTop
        (𝓝 (∂_{v} (Lp.toTemperedDistribution
          ((memLp_sobolev_complexPowerNonlin hd hp u).toLp _)))) := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_coe,
        Lp.toTemperedDistributionCLM_apply, LineDeriv.lineDerivOpCLM_apply, heq] using hlhs
    have hrhs' : Tendsto (fun n ↦ Lp.toTemperedDistribution ((hD1n n).toLp _)) atTop
        (𝓝 (Lp.toTemperedDistribution
          ((memLp_sobolev_complexPowerNonlinD1 hd hp u v).toLp _))) := hrhs
    exact tendsto_nhds_unique hlhs' hrhs'
  · have hlhs := (hdl2.comp hclm).tendsto _ |>.comp hD1_lim
    have hrhs := hclm.tendsto _ |>.comp hD2_lim
    have heq : (fun n ↦ ∂_{w} (Lp.toTemperedDistribution ((hD1n n).toLp _))) =
        fun n ↦ Lp.toTemperedDistribution ((hD2n n).toLp _) := funext hEq2
    have hlhs' : Tendsto (fun n ↦ Lp.toTemperedDistribution ((hD2n n).toLp _)) atTop
        (𝓝 (∂_{w} (Lp.toTemperedDistribution
          ((memLp_sobolev_complexPowerNonlinD1 hd hp u v).toLp _)))) := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_coe,
        Lp.toTemperedDistributionCLM_apply, LineDeriv.lineDerivOpCLM_apply, heq] using hlhs
    have hrhs' : Tendsto (fun n ↦ Lp.toTemperedDistribution ((hD2n n).toLp _)) atTop
        (𝓝 (Lp.toTemperedDistribution
          ((memLp_sobolev_complexPowerNonlinD2 hd hp u v w).toLp _))) := hrhs
    exact tendsto_nhds_unique hlhs' hrhs'

private theorem memSobolev_complexPowerNonlin (hd : Module.finrank ℝ E ≤ 3) {p : ℝ} (hp : 2 ≤ p)
    (u : H^{2}(E, ℂ)) :
    MemSobolev 2 2 (Lp.toTemperedDistribution
      ((memLp_sobolev_complexPowerNonlin hd hp u).toLp _)) := by
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  let T : 𝓢'(E, ℂ) :=
    Lp.toTemperedDistribution ((memLp_sobolev_complexPowerNonlin hd hp u).toLp _)
  have hmem2 : MemSobolev (((1 : ℕ) : ℝ) + 1) 2 T := by
    rw [TemperedDistribution.memSobolev_natCast_add_one_iff hp1 hptop]
    refine ⟨memSobolev_zero_iff.2 ⟨_, rfl⟩, fun v ↦ ?_⟩
    have hmem1 : MemSobolev (((0 : ℕ) : ℝ) + 1) 2 (∂_{v} T) := by
      rw [TemperedDistribution.memSobolev_natCast_add_one_iff hp1 hptop]
      have hderiv := lineDerivOp_complexPowerNonlin_H2 hd hp u v
      refine ⟨?_, fun w ↦ ?_⟩
      · rw [(hderiv 0).1]; exact memSobolev_zero_iff.2 ⟨_, rfl⟩
      · rw [(hderiv w).1, (hderiv w).2, Nat.cast_zero]; exact memSobolev_zero_iff.2 ⟨_, rfl⟩
    rwa [show ((0 : ℕ) : ℝ) + 1 = ((1 : ℕ) : ℝ) by norm_num] at hmem1
  rwa [show ((1 : ℕ) : ℝ) + 1 = (2 : ℝ) by norm_num] at hmem2

/-- **Real-power nonlinearity `u ↦ |u|^{p - 1} u` on `H²(E, ℂ)`** (`dim E ≤ 3`, `p ≥ 2`). -/
def sobolevRealPowerH2 (hd : Module.finrank ℝ E ≤ 3) {p : ℝ} (hp : 2 ≤ p)
    (u : H^{2}(E, ℂ)) : H^{2}(E, ℂ) :=
  (memSobolev_complexPowerNonlin hd hp u).toBesselPotentialSpace

/-- The `L²` representative of `sobolevRealPowerH2 hd hp u` agrees almost everywhere with
`x ↦ complexPowerNonlin p (sobolevToLp2 _ u x)`. -/
theorem sobolevToLp2_sobolevRealPowerH2 (hd : Module.finrank ℝ E ≤ 3) {p : ℝ} (hp : 2 ≤ p)
    (u : H^{2}(E, ℂ)) :
    (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (sobolevRealPowerH2 hd hp u) : E → ℂ) =ᵐ[volume]
      fun x ↦ complexPowerNonlin p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x) := by
  have heq : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (sobolevRealPowerH2 hd hp u) =
      (memLp_sobolev_complexPowerNonlin hd hp u).toLp _ := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp [sobolevRealPowerH2]
  rw [heq]
  exact (memLp_sobolev_complexPowerNonlin hd hp u).coeFn_toLp

/-- `sobolevRealPowerH2 hd hp 0 = 0`. -/
@[simp]
theorem sobolevRealPowerH2_zero (hd : Module.finrank ℝ E ≤ 3) {p : ℝ} (hp : 2 ≤ p) :
    sobolevRealPowerH2 (E := E) hd hp 0 = 0 := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_zero, ← toDistr_sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)]
  have h0 : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (sobolevRealPowerH2 (E := E) hd hp 0) = 0 := by
    apply Lp.ext
    filter_upwards [sobolevToLp2_sobolevRealPowerH2 (E := E) hd hp 0,
      Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx hz
    rw [hx, map_zero, hz, Pi.zero_apply, complexPowerNonlin_zero]
  rw [h0, Lp.toTemperedDistribution_zero]

/-- **Exact first-order distributional chain rule on `H²(E, ℂ)`**:
`∂_v (F_p(u)) = D F_p(u)[∂_v u]` almost everywhere. -/
theorem toLp_lineDerivH_sobolevRealPowerH2 (hd : Module.finrank ℝ E ≤ 3) {p : ℝ} (hp : 2 ≤ p)
    (u : H^{2}(E, ℂ)) (v : E) :
    (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
        (lineDerivH ℂ 2 v (sobolevRealPowerH2 hd hp u)) : E → ℂ) =ᵐ[volume]
      fun x ↦ complexPowerNonlinD1 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u) x) := by
  have heq : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
      (lineDerivH ℂ 2 v (sobolevRealPowerH2 hd hp u)) =
      (memLp_sobolev_complexPowerNonlinD1 hd hp u v).toLp _ := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      toDistr_sobolevToLp2, toDistr_lineDerivH, sobolevRealPowerH2,
      MemSobolev.toBesselPotentialSpace_toDistr]
    exact (lineDerivOp_complexPowerNonlin_H2 hd hp u v 0).1
  rw [heq]
  exact (memLp_sobolev_complexPowerNonlinD1 hd hp u v).coeFn_toLp

/-- **Exact second-order distributional chain rule on `H²(E, ℂ)`**:
`∂_w ∂_v (F_p(u)) = D² F_p(u)[∂_v u, ∂_w u] + D F_p(u)[∂_w ∂_v u]` almost everywhere. -/
theorem toLp_lineDerivH_lineDerivH_sobolevRealPowerH2 (hd : Module.finrank ℝ E ≤ 3) {p : ℝ}
    (hp : 2 ≤ p) (u : H^{2}(E, ℂ)) (v w : E) :
    ((lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (sobolevRealPowerH2 hd hp u))).toLp : E → ℂ)
      =ᵐ[volume]
      fun x ↦ complexPowerNonlinD2 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u) x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 w u) x) +
        complexPowerNonlinD1 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
          ((lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v u)).toLp x) := by
  have heq : (lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (sobolevRealPowerH2 hd hp u))).toLp =
      (memLp_sobolev_complexPowerNonlinD2 hd hp u v w).toLp _ := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    have h0 : Lp.toTemperedDistribution
        ((lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (sobolevRealPowerH2 hd hp u))).toLp) =
        (lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v (sobolevRealPowerH2 hd hp u))).toDistr := by
      have hb :=
        (lineDerivH ℂ (2 - 1) w (lineDerivH ℂ 2 v
          (sobolevRealPowerH2 hd hp u))).bessel_toDistr_eq_toLp
      have h211 : besselPotential E ℂ (2 - 1 - 1) = ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) := by
        rw [show (2 : ℝ) - 1 - 1 = 0 by norm_num, besselPotential_zero]
      rw [h211, ContinuousLinearMap.id_apply] at hb
      exact hb.symm
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [h0, toDistr_lineDerivH, toDistr_lineDerivH, sobolevRealPowerH2,
      MemSobolev.toBesselPotentialSpace_toDistr,
      (lineDerivOp_complexPowerNonlin_H2 hd hp u v w).1,
      (lineDerivOp_complexPowerNonlin_H2 hd hp u v w).2]
  rw [heq]
  exact (memLp_sobolev_complexPowerNonlinD2 hd hp u v w).coeFn_toLp

/-- **Homogeneous `H²` growth estimate**: there exists `C > 0` (depending only on `E` and `p`)
such that `‖sobolevRealPowerH2 hd hp u‖ ≤ C * ‖u‖ ^ p` for all `u ∈ H²(E, ℂ)`. -/
theorem exists_norm_sobolevRealPowerH2_le (hd : Module.finrank ℝ E ≤ 3) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C > 0, ∀ u : H^{2}(E, ℂ), ‖sobolevRealPowerH2 hd hp u‖ ≤ C * ‖u‖ ^ p := by
  let b := stdOrthonormalBasis ℝ E
  have hd2 : (Module.finrank ℝ E : ℝ) < 2 * 2 := by
    have : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd
    linarith
  obtain ⟨Cinf, hCinf, hbd_inf⟩ := exists_eLpNorm_top_sobolevToLp2_le (E := E) hd2
  obtain ⟨C4, hC4, hbd_4⟩ := eLpNorm_four_lineDerivH2_le (E := E) hd
  set M1 : ℝ := ∑ i : Fin (Module.finrank ℝ E), ‖lineDerivH (E := E) ℂ 2 (b i)‖
  set M2 : ℝ := ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    ‖lineDerivH (E := E) ℂ (2 - 1) (b i)‖ * ‖lineDerivH (E := E) ℂ 2 (b j)‖
  have hM1 : 0 ≤ M1 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM2 : 0 ≤ M2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set A0 : ℝ := Cinf ^ (p - 1)
  set A1 : ℝ := p * Cinf ^ (p - 1) * M1
  set A2 : ℝ := (p - 1) * (3 + |p - 3|) * Cinf ^ (p - 2) * (C4 * M1) ^ 2 +
    p * Cinf ^ (p - 1) * M2
  have hA0 : 0 ≤ A0 := Real.rpow_nonneg hCinf.le _
  have hA1 : 0 ≤ A1 := mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hCinf.le _)) hM1
  have hA2 : 0 ≤ A2 := add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (Real.rpow_nonneg hCinf.le _)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hCinf.le _)) hM2)
  set K : ℝ := Real.sqrt (A0 ^ 2 + 2 * (2 * Real.pi) ^ (-2 : ℤ) * (d * A1 ^ 2) +
    (2 * Real.pi) ^ (-4 : ℤ) * (d ^ 2 * A2 ^ 2)) + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun u ↦ ?_⟩
  have hM : 0 ≤ Cinf * ‖u‖ := mul_nonneg hCinf.le (norm_nonneg u)
  have hu_ae := ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _) hM (hbd_inf u)
  have hM1_le (i : Fin (Module.finrank ℝ E)) : ‖lineDerivH ℂ 2 (b i) u‖ ≤ M1 * ‖u‖ :=
    ((lineDerivH ℂ 2 (b i)).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun k : Fin (Module.finrank ℝ E) ↦
        ‖lineDerivH (E := E) ℂ 2 (b k)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
      (norm_nonneg u))
  have hM2_le (i j : Fin (Module.finrank ℝ E)) :
      ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)).toLp‖ ≤ M2 * ‖u‖ := by
    have hij : ‖lineDerivH (E := E) ℂ (2 - 1) (b i)‖ * ‖lineDerivH (E := E) ℂ 2 (b j)‖ ≤ M2 :=
      (Finset.single_le_sum (f := fun k : Fin (Module.finrank ℝ E) ↦
          ‖lineDerivH (E := E) ℂ (2 - 1) (b i)‖ * ‖lineDerivH (E := E) ℂ 2 (b k)‖)
        (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l : Fin (Module.finrank ℝ E) ↦
          ∑ k : Fin (Module.finrank ℝ E),
            ‖lineDerivH (E := E) ℂ (2 - 1) (b l)‖ * ‖lineDerivH (E := E) ℂ 2 (b k)‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i))
    rw [BesselPotentialSpace.norm_toLp_eq]
    calc ‖lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)‖
        ≤ ‖lineDerivH (E := E) ℂ (2 - 1) (b i)‖ *
            (‖lineDerivH (E := E) ℂ 2 (b j)‖ * ‖u‖) :=
          ((lineDerivH ℂ (2 - 1) (b i)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((lineDerivH ℂ 2 (b j)).le_opNorm u) (norm_nonneg _))
      _ ≤ M2 * ‖u‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hij (norm_nonneg u)
  have hu_pow_1 : ‖u‖ ^ (p - 1) * ‖u‖ = ‖u‖ ^ p := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu0
    · rw [← hu0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one hu0.ne', sub_add_cancel]
  have hu_pow_2 : ‖u‖ ^ (p - 2) * ‖u‖ ^ 2 = ‖u‖ ^ p := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu0
    · rw [← hu0, zero_pow two_ne_zero, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_add hu0, Nat.cast_ofNat, sub_add_cancel]
  -- 0th order norm
  have h0 : ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (sobolevRealPowerH2 hd hp u)‖ ≤
      A0 * ‖u‖ ^ p := by
    have h1 : eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (sobolevRealPowerH2 hd hp u))
        2 volume ≤ ENNReal.ofReal ((Cinf * ‖u‖) ^ (p - 1)) *
          eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) 2 volume := by
      let c : ℝ≥0 := ⟨(Cinf * ‖u‖) ^ (p - 1), Real.rpow_nonneg hM _⟩
      have hc : ENNReal.ofReal ((Cinf * ‖u‖) ^ (p - 1)) = (c : ℝ≥0∞) :=
        ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg hM _)
      rw [hc]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := c) (Lp.aestronglyMeasurable _) ?_ 2
      filter_upwards [sobolevToLp2_sobolevRealPowerH2 hd hp u, hu_ae] with x hfx hux
      rw [hfx, ← ofReal_norm, ← ofReal_norm, ← hc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_complexPowerNonlin (by linarith)]
      have hr := Real.rpow_le_rpow (norm_nonneg _) hux (by linarith : 0 ≤ p - 1)
      rcases eq_or_lt_of_le (norm_nonneg (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)) with h | h
      · rw [← h, Real.zero_rpow (by linarith), mul_zero]
      · rw [show ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x‖ ^ p =
          ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x‖ ^ (p - 1) *
            ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x‖ by
          rw [← Real.rpow_add_one h.ne', sub_add_cancel]]
        gcongr
    rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM _)] at h1
    have hnorm_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    calc ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (sobolevRealPowerH2 hd hp u)‖
        ≤ (Cinf * ‖u‖) ^ (p - 1) * ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u‖ := hnorm_le
      _ ≤ (Cinf * ‖u‖) ^ (p - 1) * ‖u‖ := by gcongr; exact norm_sobolevToLp2_le _ _
      _ = A0 * (‖u‖ ^ (p - 1) * ‖u‖) := by
            dsimp only [A0]; rw [Real.mul_rpow hCinf.le (norm_nonneg u)]; ring
      _ = A0 * ‖u‖ ^ p := by rw [hu_pow_1]
  -- 1st order norm
  have h1 (i : Fin (Module.finrank ℝ E)) :
      ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
        (lineDerivH ℂ 2 (b i) (sobolevRealPowerH2 hd hp u))‖ ≤ A1 * ‖u‖ ^ p := by
    have hC1 : 0 ≤ p * (Cinf * ‖u‖) ^ (p - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg hM _)
    let c : ℝ≥0 := ⟨p * (Cinf * ‖u‖) ^ (p - 1), hC1⟩
    have hc : ENNReal.ofReal (p * (Cinf * ‖u‖) ^ (p - 1)) = (c : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal hC1
    have he : eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
        (lineDerivH ℂ 2 (b i) (sobolevRealPowerH2 hd hp u))) 2 volume ≤
        ENNReal.ofReal (p * (Cinf * ‖u‖) ^ (p - 1)) *
          eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b i) u)) 2 volume := by
      rw [hc]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := c) (Lp.aestronglyMeasurable _) ?_ 2
      filter_upwards [toLp_lineDerivH_sobolevRealPowerH2 hd hp u (b i), hu_ae] with x hfx hux
      rw [hfx, ← ofReal_norm, ← ofReal_norm, ← hc, ← ENNReal.ofReal_mul hC1]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr := Real.rpow_le_rpow (norm_nonneg _) hux (by linarith : 0 ≤ p - 1)
      exact (norm_complexPowerNonlinD1_le (by linarith) _ _).trans (by gcongr)
    rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hC1] at he
    have hnorm_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he
    calc ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b i) (sobolevRealPowerH2 hd hp u))‖
        ≤ p * (Cinf * ‖u‖) ^ (p - 1) *
            ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) u)‖ := hnorm_le
      _ ≤ p * (Cinf * ‖u‖) ^ (p - 1) * (M1 * ‖u‖) := by
            gcongr
            exact (norm_sobolevToLp2_le _ _).trans (hM1_le i)
      _ = A1 * (‖u‖ ^ (p - 1) * ‖u‖) := by
            dsimp only [A1]; rw [Real.mul_rpow hCinf.le (norm_nonneg u)]; ring
      _ = A1 * ‖u‖ ^ p := by rw [hu_pow_1]
  -- 2nd order norm
  have h2 (i j : Fin (Module.finrank ℝ E)) :
      ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (sobolevRealPowerH2 hd hp u))).toLp‖ ≤
        A2 * ‖u‖ ^ p := by
    let F2 : E → ℂ := fun x ↦
      complexPowerNonlinD2 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) u) x)
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) u) x)
    let F1 : E → ℂ := fun x ↦
      complexPowerNonlinD1 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
        ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)).toLp x)
    have hF2_m : AEStronglyMeasurable F2 volume :=
      aestronglyMeasurable_complexPowerNonlinD2 p (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    have hF1_m : AEStronglyMeasurable F1 volume :=
      aestronglyMeasurable_complexPowerNonlinD1 p (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _)
    have hC2 : 0 ≤ (p - 1) * (3 + |p - 3|) * (Cinf * ‖u‖) ^ (p - 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.rpow_nonneg hM _)
    have hC1 : 0 ≤ p * (Cinf * ‖u‖) ^ (p - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg hM _)
    have hF2_le : eLpNorm F2 2 volume ≤
        ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * Cinf ^ (p - 2) * (C4 * M1) ^ 2 * ‖u‖ ^ p) := by
      have h1 := eLpNorm_two_le_mul_of_ae_norm_mul_norm hC2 hF2_m
        (Lp.aestronglyMeasurable (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b j) u)))
        (Lp.aestronglyMeasurable (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b i) u)))
        (by
          filter_upwards [hu_ae] with x hux
          have hr := Real.rpow_le_rpow (norm_nonneg _) hux (by linarith : 0 ≤ p - 2)
          have hcp : 0 ≤ (p - 1) * (3 + |p - 3|) := mul_nonneg (by linarith) (by positivity)
          calc ‖F2 x‖
              ≤ (p - 1) * (3 + |p - 3|) *
                  ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x‖ ^ (p - 2) *
                  ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) u) x‖ *
                  ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) u) x‖ :=
                norm_complexPowerNonlinD2_le hp _ _ _
            _ = ((p - 1) * (3 + |p - 3|) *
                  ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x‖ ^ (p - 2)) *
                  (‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
                      (lineDerivH ℂ 2 (b j) u) x‖ *
                    ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
                      (lineDerivH ℂ 2 (b i) u) x‖) := by ring
            _ ≤ ((p - 1) * (3 + |p - 3|) * (Cinf * ‖u‖) ^ (p - 2)) *
                  (‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
                      (lineDerivH ℂ 2 (b j) u) x‖ *
                    ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
                      (lineDerivH ℂ 2 (b i) u) x‖) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hcp) (by positivity))
      have h4j : eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b j) u)) 4 volume ≤ ENNReal.ofReal (C4 * (M1 * ‖u‖)) :=
        (hbd_4 (b j) u).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hM1_le j) hC4.le))
      have h4i : eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b i) u)) 4 volume ≤ ENNReal.ofReal (C4 * (M1 * ‖u‖)) :=
        (hbd_4 (b i) u).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hM1_le i) hC4.le))
      calc eLpNorm F2 2 volume
          ≤ ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * (Cinf * ‖u‖) ^ (p - 2)) *
              (ENNReal.ofReal (C4 * (M1 * ‖u‖)) * ENNReal.ofReal (C4 * (M1 * ‖u‖))) := by
              refine h1.trans ?_; gcongr
        _ = ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * Cinf ^ (p - 2) *
              (C4 * M1) ^ 2 * ‖u‖ ^ p) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC2]
              congr 1
              rw [Real.mul_rpow hCinf.le (norm_nonneg u)]
              calc (p - 1) * (3 + |p - 3|) * (Cinf ^ (p - 2) * ‖u‖ ^ (p - 2)) *
                    (C4 * (M1 * ‖u‖) * (C4 * (M1 * ‖u‖)))
                  = (p - 1) * (3 + |p - 3|) * Cinf ^ (p - 2) * (C4 * M1) ^ 2 *
                      (‖u‖ ^ (p - 2) * ‖u‖ ^ 2) := by ring
                _ = (p - 1) * (3 + |p - 3|) * Cinf ^ (p - 2) * (C4 * M1) ^ 2 * ‖u‖ ^ p := by
                      rw [hu_pow_2]
    have hF1_le : eLpNorm F1 2 volume ≤ ENNReal.ofReal (p * Cinf ^ (p - 1) * M2 * ‖u‖ ^ p) := by
      let c : ℝ≥0 := ⟨p * (Cinf * ‖u‖) ^ (p - 1), hC1⟩
      have hc : ENNReal.ofReal (p * (Cinf * ‖u‖) ^ (p - 1)) = (c : ℝ≥0∞) :=
        ENNReal.ofReal_eq_coe_nnreal hC1
      have h1 : eLpNorm F1 2 volume ≤ ENNReal.ofReal (p * (Cinf * ‖u‖) ^ (p - 1)) *
          eLpNorm ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)).toLp : E → ℂ)
            2 volume := by
        rw [hc]
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := c) hF1_m ?_ 2
        filter_upwards [hu_ae] with x hux
        rw [← ofReal_norm, ← ofReal_norm, ← hc, ← ENNReal.ofReal_mul hC1]
        refine ENNReal.ofReal_le_ofReal ?_
        have hr := Real.rpow_le_rpow (norm_nonneg _) hux (by linarith : 0 ≤ p - 1)
        exact (norm_complexPowerNonlinD1_le (by linarith) _ _).trans (by gcongr)
      calc eLpNorm F1 2 volume
          ≤ ENNReal.ofReal (p * (Cinf * ‖u‖) ^ (p - 1)) * ENNReal.ofReal (M2 * ‖u‖) := by
              refine h1.trans ?_
              rw [← Lp.eNorm_def, ← ofReal_norm]
              gcongr
              exact hM2_le i j
        _ = ENNReal.ofReal (p * Cinf ^ (p - 1) * M2 * ‖u‖ ^ p) := by
              rw [← ENNReal.ofReal_mul hC1]
              congr 1
              rw [Real.mul_rpow hCinf.le (norm_nonneg u)]
              calc p * (Cinf ^ (p - 1) * ‖u‖ ^ (p - 1)) * (M2 * ‖u‖)
                  = p * Cinf ^ (p - 1) * M2 * (‖u‖ ^ (p - 1) * ‖u‖) := by ring
                _ = p * Cinf ^ (p - 1) * M2 * ‖u‖ ^ p := by rw [hu_pow_1]
    have hnn_F2 : 0 ≤ (p - 1) * (3 + |p - 3|) * Cinf ^ (p - 2) * (C4 * M1) ^ 2 * ‖u‖ ^ p :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
        (Real.rpow_nonneg hCinf.le _)) (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg u) p)
    have hnn_F1 : 0 ≤ p * Cinf ^ (p - 1) * M2 * ‖u‖ ^ p :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hCinf.le _)) hM2)
        (Real.rpow_nonneg (norm_nonneg u) p)
    have htot : eLpNorm ((lineDerivH ℂ (2 - 1) (b i)
        (lineDerivH ℂ 2 (b j) (sobolevRealPowerH2 hd hp u))).toLp : E → ℂ) 2 volume ≤
        ENNReal.ofReal (A2 * ‖u‖ ^ p) := by
      rw [eLpNorm_congr_ae (toLp_lineDerivH_lineDerivH_sobolevRealPowerH2 hd hp u (b j) (b i))]
      calc eLpNorm (F2 + F1) 2 volume
          ≤ eLpNorm F2 2 volume + eLpNorm F1 2 volume := eLpNorm_add_le one_le_two
        _ ≤ ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * Cinf ^ (p - 2) *
              (C4 * M1) ^ 2 * ‖u‖ ^ p) +
            ENNReal.ofReal (p * Cinf ^ (p - 1) * M2 * ‖u‖ ^ p) := add_le_add hF2_le hF1_le
        _ = ENNReal.ofReal (A2 * ‖u‖ ^ p) := by
              rw [← ENNReal.ofReal_add hnn_F2 hnn_F1]
              congr 1; dsimp only [A2]; ring
    rw [← Lp.eNorm_def, ← ofReal_norm] at htot
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hA2 (Real.rpow_nonneg (norm_nonneg u) p))).1 htot
  -- Combine via `norm_sq_H2_eq`
  have hsq : ‖sobolevRealPowerH2 hd hp u‖ ^ 2 ≤ (K * ‖u‖ ^ p) ^ 2 := by
    have h0sq : ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (sobolevRealPowerH2 hd hp u)‖ ^ 2 ≤
        A0 ^ 2 * (‖u‖ ^ p) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h0 2
    have h1sq : ∑ i : Fin (Module.finrank ℝ E),
        ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b i) (sobolevRealPowerH2 hd hp u))‖ ^ 2 ≤
        d * A1 ^ 2 * (‖u‖ ^ p) ^ 2 := by
      calc ∑ i : Fin (Module.finrank ℝ E),
            ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
              (lineDerivH ℂ 2 (b i) (sobolevRealPowerH2 hd hp u))‖ ^ 2
          ≤ ∑ _i : Fin (Module.finrank ℝ E), (A1 * ‖u‖ ^ p) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2
        _ = d * A1 ^ 2 * (‖u‖ ^ p) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp [d]; ring
    have h2sq : ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ‖(lineDerivH ℂ (2 - 1) (b i)
          (lineDerivH ℂ 2 (b j) (sobolevRealPowerH2 hd hp u))).toLp‖ ^ 2 ≤
        d ^ 2 * A2 ^ 2 * (‖u‖ ^ p) ^ 2 := by
      calc ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ‖(lineDerivH ℂ (2 - 1) (b i)
              (lineDerivH ℂ 2 (b j) (sobolevRealPowerH2 hd hp u))).toLp‖ ^ 2
          ≤ ∑ _i : Fin (Module.finrank ℝ E), ∑ _j : Fin (Module.finrank ℝ E),
              (A2 * ‖u‖ ^ p) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h2 i j) 2
        _ = d ^ 2 * A2 ^ 2 * (‖u‖ ^ p) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp [d]; ring
    set S : ℝ := A0 ^ 2 + 2 * (2 * Real.pi) ^ (-2 : ℤ) * (d * A1 ^ 2) +
      (2 * Real.pi) ^ (-4 : ℤ) * (d ^ 2 * A2 ^ 2)
    have hS : 0 ≤ S := by positivity
    have hKS : S ≤ K ^ 2 := by
      have h1 : Real.sqrt S ≤ K := by dsimp [K, S]; linarith
      calc S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hS).symm
        _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [norm_sq_H2_eq b (sobolevRealPowerH2 hd hp u)]
    calc ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (sobolevRealPowerH2 hd hp u)‖ ^ 2 +
          2 * (2 * Real.pi) ^ (-2 : ℤ) *
            ∑ i, ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
              (lineDerivH ℂ 2 (b i) (sobolevRealPowerH2 hd hp u))‖ ^ 2 +
          (2 * Real.pi) ^ (-4 : ℤ) *
            ∑ i, ∑ j, ‖(lineDerivH ℂ (2 - 1) (b i)
              (lineDerivH ℂ 2 (b j) (sobolevRealPowerH2 hd hp u))).toLp‖ ^ 2
        ≤ A0 ^ 2 * (‖u‖ ^ p) ^ 2 +
            2 * (2 * Real.pi) ^ (-2 : ℤ) * (d * A1 ^ 2 * (‖u‖ ^ p) ^ 2) +
            (2 * Real.pi) ^ (-4 : ℤ) * (d ^ 2 * A2 ^ 2 * (‖u‖ ^ p) ^ 2) := by gcongr
      _ = S * (‖u‖ ^ p) ^ 2 := by dsimp [S]; ring
      _ ≤ K ^ 2 * (‖u‖ ^ p) ^ 2 := mul_le_mul_of_nonneg_right hKS (sq_nonneg _)
      _ = (K * ‖u‖ ^ p) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hK_pos.le (Real.rpow_nonneg (norm_nonneg u) p))

/-- **`L²`-Lipschitz stability on `H²(E, ℂ)`**: there exists `C > 0` (depending only on `E` and `p`)
such that for all `u, v ∈ H²(E, ℂ)`,
`‖F_p u - F_p v‖_{L²} ≤ C * (‖u‖_{H²}^{p - 1} + ‖v‖_{H²}^{p - 1}) * ‖u - v‖_{L²}`. -/
theorem exists_norm_toLp2_sobolevRealPowerH2_sub_le (hd : Module.finrank ℝ E ≤ 3) {p : ℝ}
    (hp : 2 ≤ p) :
    ∃ C > 0, ∀ u v : H^{2}(E, ℂ),
      ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
          (sobolevRealPowerH2 hd hp u - sobolevRealPowerH2 hd hp v)‖ ≤
        C * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) *
          ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u - v)‖ := by
  have hd2 : (Module.finrank ℝ E : ℝ) < 2 * 2 := by
    have : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd
    linarith
  obtain ⟨Cinf, hCinf, hbd_inf⟩ := exists_eLpNorm_top_sobolevToLp2_le (E := E) hd2
  set C : ℝ := p * Cinf ^ (p - 1)
  have hC : 0 < C := mul_pos (by linarith) (Real.rpow_pos_of_pos hCinf _)
  refine ⟨C, hC, fun u v ↦ ?_⟩
  have hu_ae := ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _)
    (mul_nonneg hCinf.le (norm_nonneg u)) (hbd_inf u)
  have hv_ae := ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _)
    (mul_nonneg hCinf.le (norm_nonneg v)) (hbd_inf v)
  set K : ℝ := C * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1))
  have hK : 0 ≤ K := mul_nonneg hC.le (add_nonneg (Real.rpow_nonneg (norm_nonneg u) _)
    (Real.rpow_nonneg (norm_nonneg v) _))
  let c : ℝ≥0 := ⟨K, hK⟩
  have hc : ENNReal.ofReal K = (c : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hK
  have he : eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
      (sobolevRealPowerH2 hd hp u - sobolevRealPowerH2 hd hp v)) 2 volume ≤
      ENNReal.ofReal K * eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u - v)) 2 volume := by
    rw [hc]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := c) (Lp.aestronglyMeasurable _) ?_ 2
    let u0 := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u
    let v0 := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v
    filter_upwards [sobolevToLp2_sobolevRealPowerH2 hd hp u,
      sobolevToLp2_sobolevRealPowerH2 hd hp v,
      Lp.coeFn_sub (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (sobolevRealPowerH2 hd hp u))
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (sobolevRealPowerH2 hd hp v)),
      Lp.coeFn_sub u0 v0, hu_ae, hv_ae] with x hfu hfv hsubF hsubu hux hvx
    rw [map_sub, map_sub, hsubF, hsubu, Pi.sub_apply, Pi.sub_apply, hfu, hfv,
      ← ofReal_norm, ← ofReal_norm, ← hc, ← ENNReal.ofReal_mul hK]
    refine ENNReal.ofReal_le_ofReal ?_
    have hru : ‖u0 x‖ ^ (p - 1) ≤ Cinf ^ (p - 1) * ‖u‖ ^ (p - 1) := by
      rw [← Real.mul_rpow hCinf.le (norm_nonneg u)]
      exact Real.rpow_le_rpow (norm_nonneg _) hux (by linarith)
    have hrv : ‖v0 x‖ ^ (p - 1) ≤ Cinf ^ (p - 1) * ‖v‖ ^ (p - 1) := by
      rw [← Real.mul_rpow hCinf.le (norm_nonneg v)]
      exact Real.rpow_le_rpow (norm_nonneg _) hvx (by linarith)
    calc ‖complexPowerNonlin p (u0 x) - complexPowerNonlin p (v0 x)‖
        ≤ p * (‖u0 x‖ ^ (p - 1) + ‖v0 x‖ ^ (p - 1)) * ‖u0 x - v0 x‖ :=
          norm_complexPowerNonlin_sub_le (by linarith) _ _
      _ ≤ p * (Cinf ^ (p - 1) * ‖u‖ ^ (p - 1) + Cinf ^ (p - 1) * ‖v‖ ^ (p - 1)) * ‖u0 x - v0 x‖ :=
          by gcongr
      _ = K * ‖u0 x - v0 x‖ := by dsimp [K, C]; ring
  rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he

end RealPowerH2Main

end TauCeti
