module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Basic
public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Derivatives

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Stampacchia Level-Set Vanishing and Schwartz Chain Rules for `|u|^{p - 1} u`

This module provides the core measure-theoretic and distributional building blocks for the
real-power nonlinearity `F_p(u) = |u|^{p - 1} u` (`p ≥ 2`) on `H²(E, ℂ)`:

1. **Stampacchia level-set vanishing** (`ae_lineDerivH_eq_zero_of_sobolevToLp2_eq_zero`,
   `ae_lineDerivH2_eq_zero_of_sobolevToLp2_eq_zero`): for `u ∈ H¹(E, ℂ)` (or `H²(E, ℂ)`),
   `∂_v u = 0` almost everywhere on `{u = 0}`.
2. **`L²` convergence criterion for `D² F_p`** (`tendsto_eLpNorm_two_complexPowerNonlinD2_sub`):
   if `u_n → u` in `L^∞` (uniformly bounded), `h_n → h` and `k_n → k` in `L⁴`, and `h = 0` a.e.
   on `{u = 0}`, then `D² F_p(u_n)[h_n, k_n] → D² F_p(u)[h, k]` in `L²`.
3. **Schwartz chain rules** (`schwartz_lineDerivOp_complexPowerNonlin`): exact first- and
   second-order distributional derivative identities for `F_p ∘ ψ` on Schwartz functions `ψ`,
   proved by smooth regularization `δ → 0⁺`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TemperedDistribution TopologicalSpace
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace LineDeriv

namespace TauCeti

section RealPowerH2Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Helper 1: Stampacchia level-set vanishing on `H¹(E, ℂ)` and `H²(E, ℂ)` -/

private theorem toLp_lineDerivH_one_toDistr (u : H^{1}(E, ℂ)) (w : E) :
    ((lineDerivH ℂ 1 w u).toLp : 𝓢'(E, ℂ)) = (lineDerivH ℂ 1 w u).toDistr := by
  have hb := (lineDerivH ℂ 1 w u).bessel_toDistr_eq_toLp
  have h10 : besselPotential E ℂ (1 - 1) = ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) := by
    rw [sub_self, besselPotential_zero]
  rw [h10, ContinuousLinearMap.id_apply] at hb
  exact hb.symm

/-- **Stampacchia level-set vanishing for `H¹(E, ℂ)`**: for every `u ∈ H¹(E, ℂ)` and every
direction `v ∈ E`, the weak directional derivative `∂_v u` vanishes almost everywhere on the zero
level set `{x | u(x) = 0}`. -/
theorem ae_lineDerivH_eq_zero_of_sobolevToLp2_eq_zero (u : H^{1}(E, ℂ)) (v : E) :
    ∀ᵐ x ∂(volume : Measure E),
      sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 1) u x = 0 →
        (lineDerivH ℂ 1 v u).toLp x = 0 := by
  have hweak_c (w : E) : HasWeakLineDerivOn (volume : Measure E) ⊤
      (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 1) u)
      ((lineDerivH ℂ 1 w u).toLp) w := by
    refine hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq ?_
    rw [toDistr_sobolevToLp2, ← toDistr_lineDerivH, toLp_lineDerivH_one_toDistr]
  have hreal_part (L : ℂ →L[ℝ] ℝ) :
      ∀ᵐ x ∂(volume : Measure E),
        L (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 1) u x) = 0 →
          L ((lineDerivH ℂ 1 v u).toLp x) = 0 := by
    let b := stdOrthonormalBasis ℝ E
    let f : E → ℝ := fun x ↦ L (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 1) u x)
    let g : Fin (Module.finrank ℝ E) → E → ℝ :=
      fun i x ↦ L ((lineDerivH ℂ 1 (b i) u).toLp x)
    let D : E → E →L[ℝ] ℝ := fun x ↦ ∑ i, g i x • innerSL ℝ (b i)
    have hf_mem0 : MemLp f 2 (volume : Measure E) :=
      L.comp_memLp (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 1) u)
    have hf_mem : MemLp f 2 ((volume : Measure E).restrict (⊤ : Opens E)) := by
      rw [Opens.coe_top, Measure.restrict_univ]; exact hf_mem0
    have hg_mem (i : Fin (Module.finrank ℝ E)) :
        MemLp (g i) 2 ((volume : Measure E).restrict (⊤ : Opens E)) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact L.comp_memLp (lineDerivH ℂ 1 (b i) u).toLp
    have hD_mem : MemLp D 2 ((volume : Measure E).restrict (⊤ : Opens E)) := by
      have hterm (i : Fin (Module.finrank ℝ E)) :
          MemLp (fun x : E ↦ g i x • innerSL ℝ (b i)) 2
            ((volume : Measure E).restrict (⊤ : Opens E)) :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (b i))).comp_memLp' (hg_mem i)
      have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
          MemLp (fun x : E ↦ ∑ i ∈ s, g i x • innerSL ℝ (b i)) 2
            ((volume : Measure E).restrict (⊤ : Opens E)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have heq : (fun x : E ↦ ∑ i ∈ insert a s, g i x • innerSL ℝ (b i)) =
              (fun x : E ↦ g a x • innerSL ℝ (b a)) +
                fun x : E ↦ ∑ i ∈ s, g i x • innerSL ℝ (b i) := by
            ext x; simp [Finset.sum_insert ha]
          rw [heq]
          exact (hterm a).add ih
      exact hsum Finset.univ
    have hweak_D : HasWeakFDerivOn (volume : Measure E) ⊤ f D := by
      refine b.toBasis.hasWeakFDerivOn_of_forall
        ((hf_mem0.locallyIntegrable (by norm_num)).locallyIntegrableOn _) fun i ↦ ?_
      have hDb : (fun x ↦ D x (b i)) = g i := by
        ext x
        simp [D, b.inner_eq_ite]
      rw [OrthonormalBasis.coe_toBasis, hDb]
      exact (hweak_c (b i)).clm_comp L
    obtain ⟨w, hw_val, hw_grad⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf_mem hD_mem hweak_D
    have hweak_v : HasWeakLineDerivOn (volume : Measure E) ⊤ f
        (fun x ↦ L ((lineDerivH ℂ 1 v u).toLp x)) v :=
      (hweak_c v).clm_comp L
    have hweak_Dv : HasWeakLineDerivOn (volume : Measure E) ⊤ f (fun x ↦ D x v) v :=
      hasWeakFDerivOn_iff.1 hweak_D v
    have hDv_eq := hweak_v.ae_eq hweak_Dv
    have hlevel := W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top w 0
    have hrestr : ∀ {P : E → Prop},
        (∀ᵐ x ∂(volume : Measure E).restrict (⊤ : Opens E), P x) →
          ∀ᵐ x ∂(volume : Measure E), P x := by
      intro P hP
      rwa [Opens.coe_top, Measure.restrict_univ] at hP
    filter_upwards [hrestr hw_val, hrestr hw_grad, hrestr hDv_eq, hrestr hlevel] with
      x hval hgrad hdv hlev hfx
    rw [hdv]
    have hwx : W1p.value w x = 0 := hval.trans hfx
    have hgx : W1p.gradient w x = 0 := hlev hwx
    have hDx : (InnerProductSpace.toDual ℝ E).symm (D x) = 0 := hgrad.symm.trans hgx
    have hD0 : D x = 0 := (InnerProductSpace.toDual ℝ E).symm.injective (by simp [hDx])
    simp [hD0]
  filter_upwards [hreal_part Complex.reCLM, hreal_part Complex.imCLM] with x hre him hu0
  apply Complex.ext
  · exact hre (by simp [hu0])
  · exact him (by simp [hu0])

/-- **Stampacchia level-set vanishing for `H²(E, ℂ)`**: for every `u ∈ H²(E, ℂ)` and every
direction `v ∈ E`, `∂_v u = 0` almost everywhere on `{x | u(x) = 0}`. -/
theorem ae_lineDerivH2_eq_zero_of_sobolevToLp2_eq_zero (u : H^{2}(E, ℂ)) (v : E) :
    ∀ᵐ x ∂(volume : Measure E),
      sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x = 0 →
        sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u) x = 0 := by
  let u1 : H^{1}(E, ℂ) := BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) u
  have hu_eq : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 1) u1 =
      sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp [u1]
  have hd_eq : (lineDerivH ℂ 1 v u1).toLp =
      sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u) := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      toDistr_sobolevToLp2, toDistr_lineDerivH, toLp_lineDerivH_one_toDistr]
    simp [u1]
  rw [← hu_eq, ← hd_eq]
  exact ae_lineDerivH_eq_zero_of_sobolevToLp2_eq_zero u1 v

/-! ### Helper 2: Reusable `L²` convergence and `L⁴ × L⁴ → L²` bounds for `D2` -/

theorem eLpNorm_two_mul_le_eLpNorm_four {f g : E → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 2 volume ≤ eLpNorm f 4 volume * eLpNorm g 4 volume := by
  have htriple : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
    refine ⟨?_⟩
    have h4 : (4 : ℝ≥0∞) = (2 : ℝ≥0∞) * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h1 : eLpNorm (fun x ↦ ‖f x‖ • ‖g x‖) 2 volume ≤
      eLpNorm (fun x ↦ ‖f x‖) 4 volume * eLpNorm (fun x ↦ ‖g x‖) 4 volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hf.norm hg.norm
  have hnf : eLpNorm (fun x ↦ ‖f x‖) 4 volume = eLpNorm f 4 volume :=
    eLpNorm_norm f hf
  have hng : eLpNorm (fun x ↦ ‖g x‖) 4 volume = eLpNorm g 4 volume :=
    eLpNorm_norm g hg
  rw [hnf, hng] at h1
  simpa only [smul_eq_mul] using h1

theorem eLpNorm_two_le_mul_of_ae_norm_mul_norm {F : E → ℂ} {f g : E → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hF : AEStronglyMeasurable F volume)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hbd : ∀ᵐ x ∂(volume : Measure E), ‖F x‖ ≤ C * (‖f x‖ * ‖g x‖)) :
    eLpNorm F 2 volume ≤ ENNReal.ofReal C * (eLpNorm f 4 volume * eLpNorm g 4 volume) := by
  calc eLpNorm F 2 volume
      ≤ ENNReal.ofReal C * eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 2 volume := by
          let c : ℝ≥0 := ⟨C, hC⟩
          have hc : ENNReal.ofReal C = (c : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hC
          rw [hc]
          refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (f := F) (g := fun x ↦ ‖f x‖ * ‖g x‖)
            (c := c) hF ?_ 2
          filter_upwards [hbd] with x hx
          have hmul : ENNReal.ofReal (C * (‖f x‖ * ‖g x‖)) =
              (c : ℝ≥0∞) * ‖‖f x‖ * ‖g x‖‖ₑ := by
            rw [ENNReal.ofReal_mul hC, hc,
              Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          rw [← ofReal_norm, ← hmul]
          exact ENNReal.ofReal_le_ofReal hx
    _ ≤ ENNReal.ofReal C * (eLpNorm f 4 volume * eLpNorm g 4 volume) := by
          gcongr
          exact eLpNorm_two_mul_le_eLpNorm_four hf hg

theorem aestronglyMeasurable_complexPowerNonlinD1 (p : ℝ) {u h : E → ℂ}
    (hu : AEStronglyMeasurable u volume) (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (fun x ↦ complexPowerNonlinD1 p (u x) (h x)) volume := by
  classical
  have h1 : AEStronglyMeasurable
      (fun x ↦ ((‖u x‖ ^ (p - 1) : ℝ) : ℂ) * h x +
        (((p - 1) * ‖u x‖ ^ (p - 3) * inner ℝ (u x) (h x) : ℝ) : ℂ) * u x) volume := by
    have hnorm : AEStronglyMeasurable (fun x ↦ ‖u x‖) volume := hu.norm
    have hr1 : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ (p - 1)) volume :=
      (measurable_id.pow_const (p - 1)).comp_aemeasurable hnorm.aemeasurable |>.aestronglyMeasurable
    have hr3 : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ (p - 3)) volume :=
      (measurable_id.pow_const (p - 3)).comp_aemeasurable hnorm.aemeasurable |>.aestronglyMeasurable
    have hinn : AEStronglyMeasurable (fun x ↦ inner ℝ (u x) (h x)) volume :=
      hu.inner hh
    exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hr1).mul hh).add
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((aestronglyMeasurable_const.mul hr3).mul hinn)).mul hu)
  have hset : NullMeasurableSet {x : E | u x = 0} volume :=
    hu.aemeasurable.nullMeasurable (measurableSet_singleton (0 : ℂ))
  have heq : (fun x ↦ complexPowerNonlinD1 p (u x) (h x)) =
      Set.piecewise {x : E | u x = 0} (fun _ ↦ 0)
        (fun x ↦ ((‖u x‖ ^ (p - 1) : ℝ) : ℂ) * h x +
          (((p - 1) * ‖u x‖ ^ (p - 3) * inner ℝ (u x) (h x) : ℝ) : ℂ) * u x) := by
    ext x; simp [complexPowerNonlinD1_def, Set.piecewise]
  rw [heq]
  exact AEStronglyMeasurable.piecewise hset aestronglyMeasurable_const h1.restrict

theorem aestronglyMeasurable_complexPowerNonlinD2 (p : ℝ) {u h k : E → ℂ}
    (hu : AEStronglyMeasurable u volume) (hh : AEStronglyMeasurable h volume)
    (hk : AEStronglyMeasurable k volume) :
    AEStronglyMeasurable (fun x ↦ complexPowerNonlinD2 p (u x) (h x) (k x)) volume := by
  classical
  have hnorm : AEStronglyMeasurable (fun x ↦ ‖u x‖) volume := hu.norm
  have hr3 : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ (p - 3)) volume :=
    (measurable_id.pow_const (p - 3)).comp_aemeasurable hnorm.aemeasurable |>.aestronglyMeasurable
  have hr5 : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ (p - 5)) volume :=
    (measurable_id.pow_const (p - 5)).comp_aemeasurable hnorm.aemeasurable |>.aestronglyMeasurable
  have hih : AEStronglyMeasurable (fun x ↦ inner ℝ (u x) (h x)) volume := hu.inner hh
  have hik : AEStronglyMeasurable (fun x ↦ inner ℝ (u x) (k x)) volume := hu.inner hk
  have hhk : AEStronglyMeasurable (fun x ↦ inner ℝ (h x) (k x)) volume := hh.inner hk
  have h1 : AEStronglyMeasurable
      (fun x ↦ (((p - 1) * ‖u x‖ ^ (p - 3) * inner ℝ (u x) (k x) : ℝ) : ℂ) * h x +
        (((p - 1) * ‖u x‖ ^ (p - 3) * inner ℝ (u x) (h x) : ℝ) : ℂ) * k x +
        (((p - 1) * ‖u x‖ ^ (p - 3) * inner ℝ (h x) (k x) : ℝ) : ℂ) * u x +
        (((p - 1) * (p - 3) * ‖u x‖ ^ (p - 5) * inner ℝ (u x) (h x) *
          inner ℝ (u x) (k x) : ℝ) : ℂ) * u x) volume :=
    ((((Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((aestronglyMeasurable_const.mul hr3).mul hik)).mul hh).add
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((aestronglyMeasurable_const.mul hr3).mul hih)).mul hk)).add
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((aestronglyMeasurable_const.mul hr3).mul hhk)).mul hu)).add
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((aestronglyMeasurable_const.mul hr5).mul hih).mul hik)).mul hu)
  have hset : NullMeasurableSet {x : E | u x = 0} volume :=
    hu.aemeasurable.nullMeasurable (measurableSet_singleton (0 : ℂ))
  have heq : (fun x ↦ complexPowerNonlinD2 p (u x) (h x) (k x)) =
      Set.piecewise {x : E | u x = 0} (fun _ ↦ 0)
        (fun x ↦ (((p - 1) * ‖u x‖ ^ (p - 3) * inner ℝ (u x) (k x) : ℝ) : ℂ) * h x +
          (((p - 1) * ‖u x‖ ^ (p - 3) * inner ℝ (u x) (h x) : ℝ) : ℂ) * k x +
          (((p - 1) * ‖u x‖ ^ (p - 3) * inner ℝ (h x) (k x) : ℝ) : ℂ) * u x +
          (((p - 1) * (p - 3) * ‖u x‖ ^ (p - 5) * inner ℝ (u x) (h x) *
            inner ℝ (u x) (k x) : ℝ) : ℂ) * u x) := by
    ext x; simp [complexPowerNonlinD2_def, Set.piecewise]
  rw [heq]
  exact AEStronglyMeasurable.piecewise hset aestronglyMeasurable_const h1.restrict

/-- Reusable `L²` convergence criterion for `D² F_p(u_n)[h_n, k_n] - D² F_p(u)[h, k]`:
if `u_n → u` in `L^∞` with uniform bound `M`, `h_n → h` and `k_n → k` in `L⁴`, and `h = 0` a.e.
on `{u = 0}`, then `eLpNorm (D2(u_n)[h_n, k_n] - D2(u)[h, k]) 2 → 0`. -/
theorem tendsto_eLpNorm_two_complexPowerNonlinD2_sub {p M : ℝ} (hp : 2 ≤ p) (hM : 0 ≤ M)
    {u : E → ℂ} {u_n : ℕ → E → ℂ} {h k : E → ℂ} {h_n k_n : ℕ → E → ℂ}
    (hu_m : AEStronglyMeasurable u volume) (hun_m : ∀ n, AEStronglyMeasurable (u_n n) volume)
    (hh_m : AEStronglyMeasurable h volume) (hk_m : AEStronglyMeasurable k volume)
    (hhn_m : ∀ n, AEStronglyMeasurable (h_n n) volume)
    (hkn_m : ∀ n, AEStronglyMeasurable (k_n n) volume)
    (hu_bd : ∀ᵐ x ∂(volume : Measure E), ‖u x‖ ≤ M)
    (hun_bd : ∀ n, ∀ᵐ x ∂(volume : Measure E), ‖u_n n x‖ ≤ M)
    (hh4 : eLpNorm h 4 volume ≠ ∞) (hk4 : eLpNorm k 4 volume ≠ ∞)
    (hkn4_bd : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, eLpNorm (k_n n) 4 volume ≤ B)
    (hu_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ u_n n x - u x) ∞ volume) atTop (𝓝 0))
    (hh_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ h_n n x - h x) 4 volume) atTop (𝓝 0))
    (hk_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ k_n n x - k x) 4 volume) atTop (𝓝 0))
    (hstamp : ∀ᵐ x ∂(volume : Measure E), u x = 0 → h x = 0) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ complexPowerNonlinD2 p (u_n n x) (h_n n x) (k_n n x) -
        complexPowerNonlinD2 p (u x) (h x) (k x)) 2 volume) atTop (𝓝 0) := by
  set C : ℝ := (p - 1) * (3 + |p - 3|) * M ^ (p - 2)
  have hC : 0 ≤ C := by
    have : 0 ≤ p - 1 := by linarith
    have : 0 ≤ M ^ (p - 2) := Real.rpow_nonneg hM _
    positivity
  let T1 : ℕ → E → ℂ := fun n x ↦ complexPowerNonlinD2 p (u_n n x) (h_n n x - h x) (k_n n x)
  let T2 : ℕ → E → ℂ := fun n x ↦ complexPowerNonlinD2 p (u_n n x) (h x) (k_n n x - k x)
  let T3 : ℕ → E → ℂ := fun n x ↦
    complexPowerNonlinD2 p (u_n n x) (h x) (k x) - complexPowerNonlinD2 p (u x) (h x) (k x)
  have hT1_m (n : ℕ) : AEStronglyMeasurable (T1 n) volume :=
    aestronglyMeasurable_complexPowerNonlinD2 p (hun_m n) ((hhn_m n).sub hh_m) (hkn_m n)
  have hT2_m (n : ℕ) : AEStronglyMeasurable (T2 n) volume :=
    aestronglyMeasurable_complexPowerNonlinD2 p (hun_m n) hh_m ((hkn_m n).sub hk_m)
  have hT3_m (n : ℕ) : AEStronglyMeasurable (T3 n) volume :=
    (aestronglyMeasurable_complexPowerNonlinD2 p (hun_m n) hh_m hk_m).sub
      (aestronglyMeasurable_complexPowerNonlinD2 p hu_m hh_m hk_m)
  have hsplit (n : ℕ) (x : E) :
      complexPowerNonlinD2 p (u_n n x) (h_n n x) (k_n n x) -
          complexPowerNonlinD2 p (u x) (h x) (k x) =
        (T1 n x + T2 n x) + T3 n x := by
    simp only [T1, T2, T3, complexPowerNonlinD2_sub_snd, complexPowerNonlinD2_sub_thd]
    ring
  obtain ⟨B, hB_ne, hkn_le⟩ := hkn4_bd
  have hT1_lim : Tendsto (fun n ↦ eLpNorm (T1 n) 2 volume) atTop (𝓝 0) := by
    have hbd (n : ℕ) : eLpNorm (T1 n) 2 volume ≤
        ENNReal.ofReal C * (eLpNorm (fun x ↦ h_n n x - h x) 4 volume * B) := by
      calc eLpNorm (T1 n) 2 volume
          ≤ ENNReal.ofReal C *
              (eLpNorm (fun x ↦ h_n n x - h x) 4 volume * eLpNorm (k_n n) 4 volume) := by
            refine eLpNorm_two_le_mul_of_ae_norm_mul_norm hC (hT1_m n) ((hhn_m n).sub hh_m)
              (hkn_m n) ?_
            filter_upwards [hun_bd n] with x hux
            have hrpow : ‖u_n n x‖ ^ (p - 2) ≤ M ^ (p - 2) :=
              Real.rpow_le_rpow (norm_nonneg _) hux (by linarith)
            calc ‖T1 n x‖
                ≤ (p - 1) * (3 + |p - 3|) * ‖u_n n x‖ ^ (p - 2) *
                    ‖h_n n x - h x‖ * ‖k_n n x‖ := norm_complexPowerNonlinD2_le hp _ _ _
              _ ≤ C * (‖h_n n x - h x‖ * ‖k_n n x‖) := by
                    dsimp only [C]
                    have h1 : 0 ≤ (p - 1) * (3 + |p - 3|) :=
                      mul_nonneg (by linarith) (by positivity)
                    have h2 : 0 ≤ ‖h_n n x - h x‖ * ‖k_n n x‖ := by positivity
                    calc (p - 1) * (3 + |p - 3|) * ‖u_n n x‖ ^ (p - 2) *
                            ‖h_n n x - h x‖ * ‖k_n n x‖
                        = ((p - 1) * (3 + |p - 3|) * ‖u_n n x‖ ^ (p - 2)) *
                            (‖h_n n x - h x‖ * ‖k_n n x‖) := by ring
                      _ ≤ ((p - 1) * (3 + |p - 3|) * M ^ (p - 2)) *
                            (‖h_n n x - h x‖ * ‖k_n n x‖) := by gcongr
        _ ≤ ENNReal.ofReal C * (eLpNorm (fun x ↦ h_n n x - h x) 4 volume * B) := by
              gcongr; exact hkn_le n
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal C *
        (eLpNorm (fun x ↦ h_n n x - h x) 4 volume * B)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hh_lim (Or.inr hB_ne))
        (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hbd
  have hT2_lim : Tendsto (fun n ↦ eLpNorm (T2 n) 2 volume) atTop (𝓝 0) := by
    have hbd (n : ℕ) : eLpNorm (T2 n) 2 volume ≤
        ENNReal.ofReal C * (eLpNorm h 4 volume * eLpNorm (fun x ↦ k_n n x - k x) 4 volume) := by
      refine eLpNorm_two_le_mul_of_ae_norm_mul_norm hC (hT2_m n) hh_m ((hkn_m n).sub hk_m) ?_
      filter_upwards [hun_bd n] with x hux
      have hrpow : ‖u_n n x‖ ^ (p - 2) ≤ M ^ (p - 2) :=
        Real.rpow_le_rpow (norm_nonneg _) hux (by linarith)
      calc ‖T2 n x‖
          ≤ (p - 1) * (3 + |p - 3|) * ‖u_n n x‖ ^ (p - 2) *
              ‖h x‖ * ‖k_n n x - k x‖ := norm_complexPowerNonlinD2_le hp _ _ _
        _ ≤ C * (‖h x‖ * ‖k_n n x - k x‖) := by
              dsimp only [C]
              have h1 : 0 ≤ (p - 1) * (3 + |p - 3|) := mul_nonneg (by linarith) (by positivity)
              have h2 : 0 ≤ ‖h x‖ * ‖k_n n x - k x‖ := by positivity
              calc (p - 1) * (3 + |p - 3|) * ‖u_n n x‖ ^ (p - 2) *
                      ‖h x‖ * ‖k_n n x - k x‖
                  = ((p - 1) * (3 + |p - 3|) * ‖u_n n x‖ ^ (p - 2)) *
                      (‖h x‖ * ‖k_n n x - k x‖) := by ring
                _ ≤ ((p - 1) * (3 + |p - 3|) * M ^ (p - 2)) *
                      (‖h x‖ * ‖k_n n x - k x‖) := by gcongr
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal C *
        (eLpNorm h 4 volume * eLpNorm (fun x ↦ k_n n x - k x) 4 volume)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hk_lim (Or.inr hh4))
        (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hbd
  have hT3_lim : Tendsto (fun n ↦ eLpNorm (T3 n) 2 volume) atTop (𝓝 0) := by
    have hu_ae : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n ↦ u_n n x) atTop (𝓝 (u x)) := by
      have hae : ∀ n, ∀ᵐ x ∂(volume : Measure E),
          ‖u_n n x - u x‖ₑ ≤ eLpNorm (fun y ↦ u_n n y - u y) ∞ volume := fun n ↦ by
        have htop : eLpNorm (fun y ↦ u_n n y - u y) ∞ volume =
            eLpNormEssSup (fun y ↦ u_n n y - u y) volume :=
          eLpNorm_exponent_top ((hun_m n).sub hu_m)
        rw [htop]
        exact eNorm_ae_le_eLpNormEssSup _ _
      filter_upwards [ae_all_iff.2 hae] with x hx
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun n ↦ ‖u_n n x - u x‖ₑ) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim (fun _ ↦ zero_le) hx
      have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
      simpa [Function.comp_def] using htoReal
    let bound : E → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (2 * C) * (‖h x‖ₑ * ‖k x‖ₑ)) ^ (2 : ℝ)
    have hbound_int : ∫⁻ x, bound x ∂(volume : Measure E) ≠ ∞ := by
      have hhk2 : eLpNorm (fun x ↦ ‖h x‖ * ‖k x‖) 2 volume < ∞ :=
        (eLpNorm_two_mul_le_eLpNorm_four hh_m hk_m).trans_lt
          (ENNReal.mul_lt_top hh4.lt_top hk4.lt_top)
      have hhk_int : ∫⁻ x, ‖‖h x‖ * ‖k x‖‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) < ∞ := by
        have hmeas_hk : AEStronglyMeasurable (fun x ↦ ‖h x‖ * ‖k x‖) volume :=
          hh_m.norm.mul hk_m.norm
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
          hmeas_hk] at hhk2
        simp only [ENNReal.toReal_ofNat] at hhk2
        have hpos : (0 : ℝ) < 1 / 2 := by norm_num
        exact (ENNReal.rpow_lt_top_iff_of_pos hpos).1 hhk2
      have hrew : bound = fun x ↦
          ENNReal.ofReal (2 * C) ^ (2 : ℝ) * ‖‖h x‖ * ‖k x‖‖ₑ ^ (2 : ℝ) := by
        ext x
        simp only [bound, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
          Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
      rw [hrew, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        ENNReal.ofReal_ne_top)]
      exact (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hhk_int).ne
    have hT3_sq_lim : Tendsto (fun n ↦ ∫⁻ x, ‖T3 n x‖ₑ ^ (2 : ℝ) ∂(volume : Measure E))
        atTop (𝓝 0) := by
      have h0 : ∫⁻ _ : E, (0 : ℝ≥0∞) ∂(volume : Measure E) = 0 := lintegral_zero
      rw [← h0]
      refine tendsto_lintegral_of_dominated_convergence' bound
        (fun n ↦ (hT3_m n).eNorm.pow_const (2 : ℝ)) ?_ hbound_int ?_
      · intro n
        filter_upwards [hu_bd, hun_bd n] with x hux hunx
        have hr1 : ‖u_n n x‖ ^ (p - 2) ≤ M ^ (p - 2) :=
          Real.rpow_le_rpow (norm_nonneg _) hunx (by linarith)
        have hr2 : ‖u x‖ ^ (p - 2) ≤ M ^ (p - 2) :=
          Real.rpow_le_rpow (norm_nonneg _) hux (by linarith)
        have hnorm_le : ‖T3 n x‖ ≤ 2 * C * (‖h x‖ * ‖k x‖) := by
          have h1 : 0 ≤ (p - 1) * (3 + |p - 3|) := mul_nonneg (by linarith) (by positivity)
          have h2 : 0 ≤ ‖h x‖ * ‖k x‖ := by positivity
          calc ‖T3 n x‖
              ≤ ‖complexPowerNonlinD2 p (u_n n x) (h x) (k x)‖ +
                  ‖complexPowerNonlinD2 p (u x) (h x) (k x)‖ := norm_sub_le _ _
            _ ≤ (p - 1) * (3 + |p - 3|) * ‖u_n n x‖ ^ (p - 2) * ‖h x‖ * ‖k x‖ +
                  (p - 1) * (3 + |p - 3|) * ‖u x‖ ^ (p - 2) * ‖h x‖ * ‖k x‖ :=
                add_le_add (norm_complexPowerNonlinD2_le hp _ _ _)
                  (norm_complexPowerNonlinD2_le hp _ _ _)
            _ ≤ C * (‖h x‖ * ‖k x‖) + C * (‖h x‖ * ‖k x‖) := by
                dsimp only [C]
                refine add_le_add ?_ ?_
                · calc (p - 1) * (3 + |p - 3|) * ‖u_n n x‖ ^ (p - 2) * ‖h x‖ * ‖k x‖
                      = ((p - 1) * (3 + |p - 3|) * ‖u_n n x‖ ^ (p - 2)) * (‖h x‖ * ‖k x‖) := by ring
                    _ ≤ ((p - 1) * (3 + |p - 3|) * M ^ (p - 2)) * (‖h x‖ * ‖k x‖) := by gcongr
                · calc (p - 1) * (3 + |p - 3|) * ‖u x‖ ^ (p - 2) * ‖h x‖ * ‖k x‖
                      = ((p - 1) * (3 + |p - 3|) * ‖u x‖ ^ (p - 2)) * (‖h x‖ * ‖k x‖) := by ring
                    _ ≤ ((p - 1) * (3 + |p - 3|) * M ^ (p - 2)) * (‖h x‖ * ‖k x‖) := by gcongr
            _ = 2 * C * (‖h x‖ * ‖k x‖) := by ring
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ‖T3 n x‖ₑ
            = ENNReal.ofReal ‖T3 n x‖ := (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (2 * C * (‖h x‖ * ‖k x‖)) := ENNReal.ofReal_le_ofReal hnorm_le
          _ = ENNReal.ofReal (2 * C) * (‖h x‖ₑ * ‖k x‖ₑ) := by
              rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (norm_nonneg _),
                ofReal_norm, ofReal_norm]
      · filter_upwards [hu_ae, hstamp] with x hxu hst
        by_cases hux0 : u x = 0
        · have hhx0 : h x = 0 := hst hux0
          simp [T3, hhx0]
        · have hcont := (continuousAt_complexPowerNonlinD2 p hux0 (h x) (k x)).tendsto.comp hxu
          have hsub : Tendsto (fun n ↦ T3 n x) atTop (𝓝 0) := by
            have := hcont.sub (tendsto_const_nhds (x := complexPowerNonlinD2 p (u x) (h x) (k x)))
            simpa [T3] using this
          have hen : Tendsto (fun n ↦ ‖T3 n x‖ₑ) atTop (𝓝 0) := by
            simpa using hsub.eNorm
          have hpow := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0 |>.comp hen
          simpa [Function.comp_def] using hpow
    have heq : (fun n ↦ eLpNorm (T3 n) 2 volume) =
        fun n ↦ (∫⁻ x, ‖T3 n x‖ₑ ^ (2 : ℝ) ∂(volume : Measure E)) ^ (1 / 2 : ℝ) := by
      ext n
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hT3_m n)]
      norm_num
    rw [heq]
    have hpow := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hT3_sq_lim
    simpa [Function.comp_def] using hpow
  have hle (n : ℕ) : eLpNorm (fun x ↦ complexPowerNonlinD2 p (u_n n x) (h_n n x) (k_n n x) -
        complexPowerNonlinD2 p (u x) (h x) (k x)) 2 volume ≤
      (eLpNorm (T1 n) 2 volume + eLpNorm (T2 n) 2 volume) + eLpNorm (T3 n) 2 volume := by
    have hfun : (fun x ↦ complexPowerNonlinD2 p (u_n n x) (h_n n x) (k_n n x) -
        complexPowerNonlinD2 p (u x) (h x) (k x)) = (T1 n + T2 n) + T3 n := by
      ext x; exact hsplit n x
    rw [hfun]
    calc eLpNorm ((T1 n + T2 n) + T3 n) 2 volume
        ≤ eLpNorm (T1 n + T2 n) 2 volume + eLpNorm (T3 n) 2 volume :=
          eLpNorm_add_le one_le_two
      _ ≤ (eLpNorm (T1 n) 2 volume + eLpNorm (T2 n) 2 volume) + eLpNorm (T3 n) 2 volume := by
          gcongr
          exact eLpNorm_add_le one_le_two
  have hrhs : Tendsto (fun n ↦ (eLpNorm (T1 n) 2 volume + eLpNorm (T2 n) 2 volume) +
      eLpNorm (T3 n) 2 volume) atTop (𝓝 0) := by
    simpa using (hT1_lim.add hT2_lim).add hT3_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle

/-! ### Helper 3: `L²` membership and Schwartz chain rules via smooth regularization -/

theorem memLp_complexPowerNonlin_of_linfty {p M : ℝ} (hp : 1 ≤ p)
    {u : E → ℂ} (hu : MemLp u 2 volume) (hbd : ∀ᵐ x ∂(volume : Measure E), ‖u x‖ ≤ M) :
    MemLp (fun x ↦ complexPowerNonlin p (u x)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ complexPowerNonlin p (u x)) volume :=
    (continuous_complexPowerNonlin hp).comp_aestronglyMeasurable hu.aestronglyMeasurable
  refine (hu.norm.const_mul (M ^ (p - 1))).mono' hmeas ?_
  filter_upwards [hbd] with x hx
  rw [norm_complexPowerNonlin (by linarith)]
  have hr : ‖u x‖ ^ (p - 1) ≤ M ^ (p - 1) := Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)
  have h0 : 0 ≤ ‖u x‖ := norm_nonneg _
  calc ‖u x‖ ^ p = ‖u x‖ ^ (p - 1) * ‖u x‖ := by
        rcases eq_or_lt_of_le h0 with h | h
        · rw [← h, Real.zero_rpow (by linarith), mul_zero]
        · rw [← Real.rpow_add_one h.ne', sub_add_cancel]
    _ ≤ M ^ (p - 1) * ‖u x‖ := by gcongr

theorem memLp_complexPowerNonlinD1_of_linfty {p M : ℝ} (hp : 1 ≤ p)
    {u h : E → ℂ} (hu_m : AEStronglyMeasurable u volume)
    (hh : MemLp h 2 volume) (hbd : ∀ᵐ x ∂(volume : Measure E), ‖u x‖ ≤ M) :
    MemLp (fun x ↦ complexPowerNonlinD1 p (u x) (h x)) 2 volume := by
  have hmeas := aestronglyMeasurable_complexPowerNonlinD1 p hu_m hh.aestronglyMeasurable
  refine (hh.norm.const_mul (p * M ^ (p - 1))).mono' hmeas ?_
  filter_upwards [hbd] with x hx
  have hr : ‖u x‖ ^ (p - 1) ≤ M ^ (p - 1) := Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)
  calc ‖complexPowerNonlinD1 p (u x) (h x)‖
      ≤ p * ‖u x‖ ^ (p - 1) * ‖h x‖ := norm_complexPowerNonlinD1_le hp _ _
    _ ≤ p * M ^ (p - 1) * ‖h x‖ := by gcongr

theorem memLp_complexPowerNonlinD2_of_linfty_L4 {p M : ℝ} (hp : 2 ≤ p) (hM : 0 ≤ M)
    {u h k : E → ℂ} (hu_m : AEStronglyMeasurable u volume)
    (hh : MemLp h 4 volume) (hk : MemLp k 4 volume)
    (hbd : ∀ᵐ x ∂(volume : Measure E), ‖u x‖ ≤ M) :
    MemLp (fun x ↦ complexPowerNonlinD2 p (u x) (h x) (k x)) 2 volume := by
  have hmeas :=
    aestronglyMeasurable_complexPowerNonlinD2 p hu_m hh.aestronglyMeasurable hk.aestronglyMeasurable
  set C : ℝ := (p - 1) * (3 + |p - 3|) * M ^ (p - 2)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.rpow_nonneg hM _)
  have hle := eLpNorm_two_le_mul_of_ae_norm_mul_norm hC hmeas
    hh.aestronglyMeasurable hk.aestronglyMeasurable (by
      filter_upwards [hbd] with x hx
      have hr : ‖u x‖ ^ (p - 2) ≤ M ^ (p - 2) := Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)
      have h1 : 0 ≤ (p - 1) * (3 + |p - 3|) := mul_nonneg (by linarith) (by positivity)
      have h2 : 0 ≤ ‖h x‖ * ‖k x‖ := by positivity
      calc ‖complexPowerNonlinD2 p (u x) (h x) (k x)‖
          ≤ (p - 1) * (3 + |p - 3|) * ‖u x‖ ^ (p - 2) * ‖h x‖ * ‖k x‖ :=
            norm_complexPowerNonlinD2_le hp _ _ _
        _ = ((p - 1) * (3 + |p - 3|) * ‖u x‖ ^ (p - 2)) * (‖h x‖ * ‖k x‖) := by ring
        _ ≤ C * (‖h x‖ * ‖k x‖) := by dsimp only [C]; gcongr)
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hh.eLpNorm_lt_top hk.eLpNorm_lt_top))

theorem ae_le_of_eLpNorm_top_le {f : E → ℂ} {M : ℝ}
    (hf : AEStronglyMeasurable f volume) (hM : 0 ≤ M)
    (h : eLpNorm f ∞ volume ≤ ENNReal.ofReal M) :
    ∀ᵐ x ∂(volume : Measure E), ‖f x‖ ≤ M := by
  have htop : eLpNorm f ∞ volume = eLpNormEssSup f volume := eLpNorm_exponent_top hf
  rw [htop] at h
  filter_upwards [eNorm_ae_le_eLpNormEssSup f volume] with x hx
  have hle : ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal M := by
    rw [ofReal_norm]; exact hx.trans h
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 hle

theorem eLpNorm_four_lineDerivH2_le (hd : Module.finrank ℝ E ≤ 3) :
    ∃ C > 0, ∀ (v : E) (u : H^{2}(E, ℂ)),
      eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u)) 4 volume ≤
        ENNReal.ofReal (C * ‖lineDerivH ℂ 2 v u‖) := by
  obtain ⟨C, hC, hbd⟩ := exists_eLpNorm_four_sobolevToLp2_le (E := E) hd
  refine ⟨C, hC, fun v u ↦ ?_⟩
  let w : H^{1}(E, ℂ) :=
    BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u)
  have heq : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 1) w =
      sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u) := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp [w]
  rw [← heq]
  have hnorm : ‖w‖ ≤ ‖lineDerivH ℂ 2 v u‖ :=
    BesselPotentialSpace.norm_inclusion_apply_le (by norm_num : (1 : ℝ) ≤ 2 - 1) _
  exact (hbd w).trans (ENNReal.ofReal_le_ofReal (by gcongr))

private theorem tendsto_Lp2_of_dominated {f_n : ℕ → E → ℂ} {f : E → ℂ}
    (hfn : ∀ n, MemLp (f_n n) 2 volume) (hf : MemLp f 2 volume)
    (bound : E → ℝ) (hbound : MemLp bound 2 volume)
    (hdom : ∀ n, ∀ᵐ x ∂(volume : Measure E), ‖f_n n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ (hfn n).toLp (f_n n)) atTop (𝓝 (hf.toLp f)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have hsq : Tendsto (fun n ↦ ∫⁻ x, ‖f_n n x - f x‖ₑ ^ (2 : ℝ) ∂(volume : Measure E))
      atTop (𝓝 0) := by
    have h0 : ∫⁻ _ : E, (0 : ℝ≥0∞) ∂(volume : Measure E) = 0 := lintegral_zero
    rw [← h0]
    let g : E → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (bound x) + ‖f x‖ₑ) ^ (2 : ℝ)
    have hg_int : ∫⁻ x, g x ∂(volume : Measure E) ≠ ∞ := by
      have hbf : MemLp (fun x ↦ |bound x| + ‖f x‖) 2 volume :=
        hbound.abs.add hf.norm
      have hlt : eLpNorm (fun x ↦ |bound x| + ‖f x‖) 2 volume < ∞ := hbf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hbf.aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      have hlt' : ∫⁻ x, ‖|bound x| + ‖f x‖‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) < ∞ :=
        (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 hlt
      refine (lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt').ne
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_add (abs_nonneg _) (norm_nonneg _),
        ofReal_norm]
      gcongr
      exact le_abs_self _
    refine tendsto_lintegral_of_dominated_convergence' g
      (fun n ↦ ((hfn n).aestronglyMeasurable.sub hf.aestronglyMeasurable).eNorm.pow_const (2 : ℝ))
      ?_ hg_int ?_
    · intro n
      filter_upwards [hdom n] with x hx
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      calc ‖f_n n x - f x‖ₑ
          ≤ ‖f_n n x‖ₑ + ‖f x‖ₑ := eNorm_sub_le
        _ = ENNReal.ofReal ‖f_n n x‖ + ‖f x‖ₑ := by rw [ofReal_norm]
        _ ≤ ENNReal.ofReal (bound x) + ‖f x‖ₑ := by gcongr
    · filter_upwards [hlim] with x hx
      have hsub : Tendsto (fun n ↦ f_n n x - f x) atTop (𝓝 0) := by
        simpa using hx.sub (tendsto_const_nhds (x := f x))
      have hen : Tendsto (fun n ↦ ‖f_n n x - f x‖ₑ) atTop (𝓝 0) := by
        simpa using hsub.eNorm
      have hpow := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0 |>.comp hen
      simpa [Function.comp_def] using hpow
  have heq : (fun n ↦ eLpNorm (f_n n - f) 2 volume) =
      fun n ↦ (∫⁻ x, ‖f_n n x - f x‖ₑ ^ (2 : ℝ) ∂(volume : Measure E)) ^ (1 / 2 : ℝ) := by
    ext n
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      ((hfn n).aestronglyMeasurable.sub hf.aestronglyMeasurable)]
    norm_num
  rw [heq]
  have hpow := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hsq
  simpa [Function.comp_def] using hpow

/-- For a Schwartz function `ψ : 𝓢(E, ℂ)`, `F_p ∘ ψ` has exact first and second distributional
derivatives given by `D1_p(ψ)[∂_v ψ]` and `D2_p(ψ)[∂_v ψ, ∂_w ψ] + D1_p(ψ)[∂_w ∂_v ψ]`. -/
theorem schwartz_lineDerivOp_complexPowerNonlin {p : ℝ} (hp : 2 ≤ p)
    (ψ : 𝓢(E, ℂ)) (v w : E) :
    ∃ (hF : MemLp (fun x ↦ complexPowerNonlin p (ψ x)) 2 volume)
      (hD1 : MemLp (fun x ↦ complexPowerNonlinD1 p (ψ x) (∂_{v} ψ x)) 2 volume)
      (hD2 : MemLp (fun x ↦ complexPowerNonlinD2 p (ψ x) (∂_{v} ψ x) (∂_{w} ψ x) +
        complexPowerNonlinD1 p (ψ x) (∂_{w} (∂_{v} ψ) x)) 2 volume),
      ∂_{v} (Lp.toTemperedDistribution (hF.toLp _)) = Lp.toTemperedDistribution (hD1.toLp _) ∧
      ∂_{w} (Lp.toTemperedDistribution (hD1.toLp _)) = Lp.toTemperedDistribution (hD2.toLp _) := by
  set M : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ
  have hM_bd' (x : E) : ‖ψ x‖ ≤ M := by
    simpa [M] using SchwartzMap.le_seminorm ℝ 0 0 ψ x
  have hM : 0 ≤ M := le_trans (norm_nonneg (ψ 0)) (hM_bd' 0)
  have hψ_bd : ∀ᵐ x ∂(volume : Measure E), ‖ψ x‖ ≤ M := Eventually.of_forall hM_bd'
  have hψ_m : MemLp (ψ : E → ℂ) 2 volume := ψ.memLp 2 volume
  have hψv_m2 : MemLp ((∂_{v} ψ : 𝓢(E, ℂ)) : E → ℂ) 2 volume := (∂_{v} ψ).memLp 2 volume
  have hψv_m4 : MemLp ((∂_{v} ψ : 𝓢(E, ℂ)) : E → ℂ) 4 volume := (∂_{v} ψ).memLp 4 volume
  have hψw_m4 : MemLp ((∂_{w} ψ : 𝓢(E, ℂ)) : E → ℂ) 4 volume := (∂_{w} ψ).memLp 4 volume
  have hψwv_m2 : MemLp ((∂_{w} (∂_{v} ψ) : 𝓢(E, ℂ)) : E → ℂ) 2 volume :=
    (∂_{w} (∂_{v} ψ)).memLp 2 volume
  have hp1 : 1 ≤ p := by linarith
  have hF := memLp_complexPowerNonlin_of_linfty hp1 hψ_m hψ_bd
  have hD1 := memLp_complexPowerNonlinD1_of_linfty hp1 hψ_m.aestronglyMeasurable
    hψv_m2 hψ_bd
  have hD2_a := memLp_complexPowerNonlinD2_of_linfty_L4 hp hM hψ_m.aestronglyMeasurable
    hψv_m4 hψw_m4 hψ_bd
  have hD2_b := memLp_complexPowerNonlinD1_of_linfty hp1 hψ_m.aestronglyMeasurable
    hψwv_m2 hψ_bd
  have hD2 : MemLp (fun x ↦ complexPowerNonlinD2 p (ψ x) (∂_{v} ψ x) (∂_{w} ψ x) +
      complexPowerNonlinD1 p (ψ x) (∂_{w} (∂_{v} ψ) x)) 2 volume := hD2_a.add hD2_b
  -- Stampacchia on `ψ`: `ψ x = 0 → ∂_v ψ x = 0` a.e.
  have hstamp_ψ : ∀ᵐ x ∂(volume : Measure E), ψ x = 0 → ∂_{v} ψ x = 0 := by
    let u1 : H^{1}(E, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ
    have hu1 : (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 1) u1 : E → ℂ) =ᵐ[volume] (ψ : E → ℂ) := by
      have h : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 1) u1 = ψ.toLp 2 := by
        refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
          (μ := (volume : Measure E)) (p := 2)) ?_
        simp [u1, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          Lp.toTemperedDistribution_toLp_eq]
      rw [h]
      exact ψ.coeFn_toLp 2
    have hdu1 : ((lineDerivH ℂ 1 v u1).toLp : E → ℂ) =ᵐ[volume]
        ((∂_{v} ψ : 𝓢(E, ℂ)) : E → ℂ) := by
      have h : (lineDerivH ℂ 1 v u1).toLp = (∂_{v} ψ).toLp 2 := by
        refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
          (μ := (volume : Measure E)) (p := 2)) ?_
        simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          toLp_lineDerivH_one_toDistr, toDistr_lineDerivH, u1,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM, Lp.toTemperedDistribution_toLp_eq]
        exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq ψ v
      rw [h]
      exact (∂_{v} ψ).coeFn_toLp 2
    filter_upwards [ae_lineDerivH_eq_zero_of_sobolevToLp2_eq_zero u1 v, hu1, hdu1] with
      x hst h1 h2 h0
    rw [← h2]
    exact hst (h1.trans h0)
  -- Sequence `δ_n = 1 / (n + 1) → 0⁺`
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos (n : ℕ) : 0 < δ n := one_div_pos.2 (by positivity)
  have hδ_le (n : ℕ) : δ n ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_lim : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hδ_pos)
  set R : ℝ := M ^ 2 + 1
  have hR_pos : 0 < R := by positivity
  have hR_le (n : ℕ) (x : E) : ‖ψ x‖ ^ 2 + (δ n) ^ 2 ≤ R := by
    have h1 : ‖ψ x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM_bd' x) 2
    have h2 : (δ n) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (hδ_pos n).le (hδ_le n) 2; linarith
    dsimp only [R]; linarith
  -- Regularized functions `Fn, D1n, D2n`
  let Fn : ℕ → E → ℂ := fun n x ↦ complexPowerReg p (δ n) (ψ x)
  let D1n : ℕ → E → ℂ := fun n x ↦ complexPowerRegD1 p (δ n) (ψ x) (∂_{v} ψ x)
  let D2n : ℕ → E → ℂ := fun n x ↦
    complexPowerRegD2 p (δ n) (ψ x) (∂_{v} ψ x) (∂_{w} ψ x) +
      complexPowerRegD1 p (δ n) (ψ x) (∂_{w} (∂_{v} ψ) x)
  have hFn_cont (n : ℕ) : Continuous (Fn n) := by
    have h1 : Continuous (fun x : E ↦ (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ ((p - 1) / 2)) :=
      ((ψ.continuous.norm.pow 2).add continuous_const).rpow_const fun x ↦
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hδ_pos n).ne')).ne'
    simpa [Fn, complexPowerReg_def, Function.comp_def, Pi.mul_def] using
      (Complex.continuous_ofReal.comp h1).mul ψ.continuous
  have hD1n_cont (n : ℕ) : Continuous (D1n n) := by
    have hr (a : ℝ) : Continuous (fun x : E ↦ (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ a) :=
      ((ψ.continuous.norm.pow 2).add continuous_const).rpow_const fun x ↦
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hδ_pos n).ne')).ne'
    dsimp only [D1n]
    simp_rw [complexPowerRegD1_def]
    exact ((Complex.continuous_ofReal.comp (hr ((p - 1) / 2))).mul (∂_{v} ψ).continuous).add <|
      (Complex.continuous_ofReal.comp
        ((continuous_const.mul (hr ((p - 3) / 2))).mul
          (ψ.continuous.inner (∂_{v} ψ).continuous))).mul ψ.continuous
  have hD2n_cont (n : ℕ) : Continuous (D2n n) := by
    have hr (a : ℝ) : Continuous (fun x : E ↦ (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ a) :=
      ((ψ.continuous.norm.pow 2).add continuous_const).rpow_const fun x ↦
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hδ_pos n).ne')).ne'
    have h1 : Continuous (fun x ↦ complexPowerRegD2 p (δ n) (ψ x) (∂_{v} ψ x) (∂_{w} ψ x)) := by
      simp_rw [complexPowerRegD2_def]
      refine Continuous.add (Continuous.add (Continuous.add ?_ ?_) ?_) ?_
      · exact (Complex.continuous_ofReal.comp ((continuous_const.mul (hr ((p - 3) / 2))).mul
          (ψ.continuous.inner (∂_{w} ψ).continuous))).mul (∂_{v} ψ).continuous
      · exact (Complex.continuous_ofReal.comp ((continuous_const.mul (hr ((p - 3) / 2))).mul
          (ψ.continuous.inner (∂_{v} ψ).continuous))).mul (∂_{w} ψ).continuous
      · exact (Complex.continuous_ofReal.comp ((continuous_const.mul (hr ((p - 3) / 2))).mul
          ((∂_{v} ψ).continuous.inner (∂_{w} ψ).continuous))).mul ψ.continuous
      · exact (Complex.continuous_ofReal.comp (((continuous_const.mul (hr ((p - 5) / 2))).mul
          (ψ.continuous.inner (∂_{v} ψ).continuous)).mul
          (ψ.continuous.inner (∂_{w} ψ).continuous))).mul ψ.continuous
    have h2 : Continuous (fun x ↦ complexPowerRegD1 p (δ n) (ψ x) (∂_{w} (∂_{v} ψ) x)) := by
      simp_rw [complexPowerRegD1_def]
      exact ((Complex.continuous_ofReal.comp (hr ((p - 1) / 2))).mul
        (∂_{w} (∂_{v} ψ)).continuous).add <|
        (Complex.continuous_ofReal.comp ((continuous_const.mul (hr ((p - 3) / 2))).mul
          (ψ.continuous.inner (∂_{w} (∂_{v} ψ)).continuous))).mul ψ.continuous
    exact h1.add h2
  -- Uniform L² domination bounds
  have hFn_dom (n : ℕ) (x : E) : ‖Fn n x‖ ≤ R ^ ((p - 1) / 2) * ‖ψ x‖ := by
    have hr := Real.rpow_le_rpow (by positivity) (hR_le n x) (by linarith : (0 : ℝ) ≤ (p - 1) / 2)
    calc ‖Fn n x‖ ≤ (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ ((p - 1) / 2) * ‖ψ x‖ := norm_complexPowerReg_le _ _ _
      _ ≤ R ^ ((p - 1) / 2) * ‖ψ x‖ := by gcongr
  have hD1n_dom (n : ℕ) (x : E) : ‖D1n n x‖ ≤ p * R ^ ((p - 1) / 2) * ‖∂_{v} ψ x‖ := by
    have hr := Real.rpow_le_rpow (by positivity) (hR_le n x) (by linarith : (0 : ℝ) ≤ (p - 1) / 2)
    calc ‖D1n n x‖
        ≤ p * (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ ((p - 1) / 2) * ‖∂_{v} ψ x‖ :=
          norm_complexPowerRegD1_le (by linarith) (hδ_pos n).ne' _ _
      _ ≤ p * R ^ ((p - 1) / 2) * ‖∂_{v} ψ x‖ := by gcongr
  set C2 : ℝ := (p - 1) * (3 + |p - 3|) * R ^ ((p - 2) / 2)
  have hD2n_dom (n : ℕ) (x : E) :
      ‖D2n n x‖ ≤ C2 * (‖∂_{v} ψ x‖ * ‖∂_{w} ψ x‖) +
        p * R ^ ((p - 1) / 2) * ‖∂_{w} (∂_{v} ψ) x‖ := by
    have hr2 := Real.rpow_le_rpow (by positivity) (hR_le n x) (by linarith : (0 : ℝ) ≤ (p - 2) / 2)
    have hr1 := Real.rpow_le_rpow (by positivity) (hR_le n x) (by linarith : (0 : ℝ) ≤ (p - 1) / 2)
    have ha : ‖complexPowerRegD2 p (δ n) (ψ x) (∂_{v} ψ x) (∂_{w} ψ x)‖ ≤
        C2 * (‖∂_{v} ψ x‖ * ‖∂_{w} ψ x‖) := by
      have h1 : 0 ≤ (p - 1) * (3 + |p - 3|) := mul_nonneg (by linarith) (by positivity)
      have h2 : 0 ≤ ‖∂_{v} ψ x‖ * ‖∂_{w} ψ x‖ := by positivity
      calc ‖complexPowerRegD2 p (δ n) (ψ x) (∂_{v} ψ x) (∂_{w} ψ x)‖
          ≤ (p - 1) * (3 + |p - 3|) * (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ ((p - 2) / 2) *
              ‖∂_{v} ψ x‖ * ‖∂_{w} ψ x‖ :=
            norm_complexPowerRegD2_le hp (hδ_pos n).ne' _ _ _
        _ = ((p - 1) * (3 + |p - 3|) * (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ ((p - 2) / 2)) *
              (‖∂_{v} ψ x‖ * ‖∂_{w} ψ x‖) := by ring
        _ ≤ C2 * (‖∂_{v} ψ x‖ * ‖∂_{w} ψ x‖) := by dsimp only [C2]; gcongr
    have hb : ‖complexPowerRegD1 p (δ n) (ψ x) (∂_{w} (∂_{v} ψ) x)‖ ≤
        p * R ^ ((p - 1) / 2) * ‖∂_{w} (∂_{v} ψ) x‖ := by
      calc ‖complexPowerRegD1 p (δ n) (ψ x) (∂_{w} (∂_{v} ψ) x)‖
          ≤ p * (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ ((p - 1) / 2) * ‖∂_{w} (∂_{v} ψ) x‖ :=
            norm_complexPowerRegD1_le (by linarith) (hδ_pos n).ne' _ _
        _ ≤ p * R ^ ((p - 1) / 2) * ‖∂_{w} (∂_{v} ψ) x‖ := by gcongr
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  have hFn_mem (n : ℕ) : MemLp (Fn n) 2 volume :=
    (hψ_m.norm.const_mul (R ^ ((p - 1) / 2))).mono' (hFn_cont n).aestronglyMeasurable
      (Eventually.of_forall (hFn_dom n))
  have hD1n_mem (n : ℕ) : MemLp (D1n n) 2 volume :=
    (hψv_m2.norm.const_mul (p * R ^ ((p - 1) / 2))).mono' (hD1n_cont n).aestronglyMeasurable
      (Eventually.of_forall (hD1n_dom n))
  have hprod_mem : MemLp (fun x ↦ ‖∂_{v} ψ x‖ * ‖∂_{w} ψ x‖) 2 volume :=
    (eLpNorm_two_mul_le_eLpNorm_four hψv_m4.aestronglyMeasurable
      hψw_m4.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top hψv_m4.eLpNorm_lt_top hψw_m4.eLpNorm_lt_top)
  have hD2_bound_mem : MemLp (fun x ↦ C2 * (‖∂_{v} ψ x‖ * ‖∂_{w} ψ x‖) +
      p * R ^ ((p - 1) / 2) * ‖∂_{w} (∂_{v} ψ) x‖) 2 volume :=
    (hprod_mem.const_mul C2).add (hψwv_m2.norm.const_mul (p * R ^ ((p - 1) / 2)))
  have hD2n_mem (n : ℕ) : MemLp (D2n n) 2 volume := by
    refine hD2_bound_mem.mono (hD2n_cont n).aestronglyMeasurable ?_
    filter_upwards with x
    have h0 : 0 ≤ C2 * (‖∂_{v} ψ x‖ * ‖∂_{w} ψ x‖) +
        p * R ^ ((p - 1) / 2) * ‖∂_{w} (∂_{v} ψ) x‖ := by
      have : 0 ≤ C2 := mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
      positivity
    rw [Real.norm_of_nonneg h0]
    exact hD2n_dom n x
  -- Classical directional derivatives for regularized functions
  have hline1 (n : ℕ) (x : E) : HasLineDerivAt ℝ (Fn n) (D1n n x) x v := by
    have hf := (hasFDerivAt_complexPowerReg p (hδ_pos n).ne' (ψ x)).comp x
      ψ.differentiableAt.hasFDerivAt
    have hld := hf.hasLineDerivAt v
    have heq : ((((‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ ((p - 1) / 2) : ℝ) • ContinuousLinearMap.id ℝ ℂ +
        (((p - 1) * (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ ((p - 3) / 2)) • innerSL ℝ (ψ x)).smulRight (ψ x))
        ∘L fderiv ℝ (ψ : E → ℂ) x) v = D1n n x := by
      simp only [ContinuousLinearMap.comp_apply, ← SchwartzMap.lineDerivOp_apply_eq_fderiv,
        add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, Complex.real_smul, smul_eq_mul, D1n, complexPowerRegD1_def]
    exact heq ▸ hld
  have hline2 (n : ℕ) (x : E) : HasLineDerivAt ℝ (D1n n) (D2n n x) x w := by
    have hψ_f := ψ.differentiableAt (x := x) |>.hasFDerivAt
    have hψv_f := (∂_{v} ψ).differentiableAt (x := x) |>.hasFDerivAt
    have hreg_r (a : ℝ) : HasFDerivAt (fun y : E ↦ (‖ψ y‖ ^ 2 + (δ n) ^ 2) ^ a)
        (((2 * a * (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ (a - 1)) • innerSL ℝ (ψ x)) ∘L
          fderiv ℝ (ψ : E → ℂ) x) x := by
      have hpos : 0 < ‖ψ x‖ ^ 2 + (δ n) ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hδ_pos n).ne')
      have hsq : HasFDerivAt (fun z : ℂ ↦ (‖z‖ ^ 2 + (δ n) ^ 2) ^ a)
          ((2 * a * (‖ψ x‖ ^ 2 + (δ n) ^ 2) ^ (a - 1)) • innerSL ℝ (ψ x)) (ψ x) := by
        have hnsq : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (ψ x)) (ψ x) := by
          have hi := (hasFDerivAt_id (ψ x)).inner ℝ (hasFDerivAt_id (ψ x))
          have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ inner ℝ (id z) (id z) := by
            ext z; simp
          rw [heq]
          refine hi.congr_fderiv ?_
          ext z
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, two_smul, add_apply,
            innerSL_apply_apply, real_inner_comm z (ψ x)]
        have hadd : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2 + (δ n) ^ 2)
            ((2 : ℝ) • innerSL ℝ (ψ x)) (ψ x) := by
          simpa using hnsq.add_const ((δ n) ^ 2)
        have hpow := Real.hasDerivAt_rpow_const (p := a) (Or.inl hpos.ne')
        refine (hpow.comp_hasFDerivAt (ψ x) hadd).congr_fderiv ?_
        ext z; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
      exact hsq.comp x hψ_f
    have h1 := (hreg_r ((p - 1) / 2)).smul hψv_f
    have h2a := (hreg_r ((p - 3) / 2)).const_mul (p - 1)
    have h2b := hψ_f.inner ℝ hψv_f
    have h2 := (h2a.mul h2b).smul hψ_f
    have hsum := h1.add h2
    have hfun : ((fun y : E ↦ (‖ψ y‖ ^ 2 + (δ n) ^ 2) ^ ((p - 1) / 2)) •
          ((∂_{v} ψ : 𝓢(E, ℂ)) : E → ℂ)) +
        ((fun y : E ↦ (p - 1) * (‖ψ y‖ ^ 2 + (δ n) ^ 2) ^ ((p - 3) / 2)) *
          fun y : E ↦ inner ℝ (ψ y) ((∂_{v} ψ : 𝓢(E, ℂ)) y)) • (ψ : E → ℂ) = D1n n := by
      ext y; simp [D1n, complexPowerRegD1_def, Complex.real_smul]
    rw [hfun] at hsum
    have hld := hsum.hasLineDerivAt w
    convert hld using 1
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, Pi.mul_apply, Complex.real_smul, smul_eq_mul,
      ← SchwartzMap.lineDerivOp_apply_eq_fderiv, D2n, complexPowerRegD2_def,
      complexPowerRegD1_def, real_inner_comm ((∂_{w} ψ : 𝓢(E, ℂ)) x) ((∂_{v} ψ : 𝓢(E, ℂ)) x),
      real_inner_comm ((∂_{w} ψ : 𝓢(E, ℂ)) x) (ψ x)]
    have hs1 : (p - 1) / 2 - 1 = (p - 3) / 2 := by ring
    have hs2 : (p - 3) / 2 - 1 = (p - 5) / 2 := by ring
    rw [hs1, hs2]
    push_cast; ring
  -- Distributional derivative equations for regularized functions
  have hdist1 (n : ℕ) :
      ∂_{v} (Lp.toTemperedDistribution ((hFn_mem n).toLp (Fn n))) =
        Lp.toTemperedDistribution ((hD1n_mem n).toLp (D1n n)) := by
    refine HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq ?_
    have hweak := hasWeakLineDerivOn_of_hasLineDerivAt (μ := (volume : Measure E)) (Ω := ⊤)
      ((hFn_mem n).locallyIntegrable (by norm_num) |>.locallyIntegrableOn _)
      ((hD1n_mem n).locallyIntegrable (by norm_num) |>.locallyIntegrableOn _)
      (fun x _ ↦ hline1 n x)
    refine (hweak.congr_ae ?_).congr_ae_deriv ?_
    · rw [Opens.coe_top, Measure.restrict_univ]; exact (hFn_mem n).coeFn_toLp.symm
    · rw [Opens.coe_top, Measure.restrict_univ]; exact (hD1n_mem n).coeFn_toLp.symm
  have hdist2 (n : ℕ) :
      ∂_{w} (Lp.toTemperedDistribution ((hD1n_mem n).toLp (D1n n))) =
        Lp.toTemperedDistribution ((hD2n_mem n).toLp (D2n n)) := by
    refine HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq ?_
    have hweak := hasWeakLineDerivOn_of_hasLineDerivAt (μ := (volume : Measure E)) (Ω := ⊤)
      ((hD1n_mem n).locallyIntegrable (by norm_num) |>.locallyIntegrableOn _)
      ((hD2n_mem n).locallyIntegrable (by norm_num) |>.locallyIntegrableOn _)
      (fun x _ ↦ hline2 n x)
    refine (hweak.congr_ae ?_).congr_ae_deriv ?_
    · rw [Opens.coe_top, Measure.restrict_univ]; exact (hD1n_mem n).coeFn_toLp.symm
    · rw [Opens.coe_top, Measure.restrict_univ]; exact (hD2n_mem n).coeFn_toLp.symm
  -- Pass `n → ∞` in `L²` via dominated convergence
  have hFn_lim : Tendsto (fun n ↦ (hFn_mem n).toLp (Fn n)) atTop (𝓝 (hF.toLp _)) :=
    tendsto_Lp2_of_dominated hFn_mem hF (fun x ↦ R ^ ((p - 1) / 2) * ‖ψ x‖)
      (hψ_m.norm.const_mul _) (fun n ↦ Eventually.of_forall (hFn_dom n))
      (Eventually.of_forall fun x ↦ (tendsto_complexPowerReg p (ψ x)).comp hδ_lim)
  have hD1n_lim : Tendsto (fun n ↦ (hD1n_mem n).toLp (D1n n)) atTop (𝓝 (hD1.toLp _)) :=
    tendsto_Lp2_of_dominated hD1n_mem hD1 (fun x ↦ p * R ^ ((p - 1) / 2) * ‖∂_{v} ψ x‖)
      (hψv_m2.norm.const_mul _) (fun n ↦ Eventually.of_forall (hD1n_dom n))
      (Eventually.of_forall fun x ↦
        (tendsto_complexPowerRegD1 (by linarith) (ψ x) (∂_{v} ψ x)).comp hδ_lim)
  have hD2n_lim : Tendsto (fun n ↦ (hD2n_mem n).toLp (D2n n)) atTop (𝓝 (hD2.toLp _)) := by
    refine tendsto_Lp2_of_dominated hD2n_mem hD2 _ hD2_bound_mem
      (fun n ↦ Eventually.of_forall (hD2n_dom n)) ?_
    filter_upwards [hstamp_ψ] with x hst
    have h2 : Tendsto (fun n ↦ complexPowerRegD1 p (δ n) (ψ x) (∂_{w} (∂_{v} ψ) x)) atTop
        (𝓝 (complexPowerNonlinD1 p (ψ x) (∂_{w} (∂_{v} ψ) x))) :=
      (tendsto_complexPowerRegD1 (by linarith) (ψ x) (∂_{w} (∂_{v} ψ) x)).comp hδ_lim
    by_cases hψ0 : ψ x = 0
    · have hv0 : ∂_{v} ψ x = 0 := hst hψ0
      have h1 : Tendsto (fun n ↦ complexPowerRegD2 p (δ n) (ψ x) (∂_{v} ψ x) (∂_{w} ψ x)) atTop
          (𝓝 (complexPowerNonlinD2 p (ψ x) (∂_{v} ψ x) (∂_{w} ψ x))) := by
        simp [hv0]
      exact h1.add h2
    · have h1 := (tendsto_complexPowerRegD2_of_ne_zero p hψ0 (∂_{v} ψ x) (∂_{w} ψ x)).comp hδ_lim
      exact h1.add h2
  -- Conclude distributional equations by continuity of `Lp.toTemperedDistributionCLM` and `∂_v`
  have hclm := (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).continuous
  have hdl1 := (LineDeriv.lineDerivOpCLM ℝ (𝓢'(E, ℂ)) v).continuous
  have hdl2 := (LineDeriv.lineDerivOpCLM ℝ (𝓢'(E, ℂ)) w).continuous
  refine ⟨hF, hD1, hD2, ?_, ?_⟩
  · have hlhs := (hdl1.comp hclm).tendsto _ |>.comp hFn_lim
    have hrhs := hclm.tendsto _ |>.comp hD1n_lim
    have heq : (fun n ↦ ∂_{v} (Lp.toTemperedDistribution ((hFn_mem n).toLp (Fn n)))) =
        fun n ↦ Lp.toTemperedDistribution ((hD1n_mem n).toLp (D1n n)) := funext hdist1
    exact tendsto_nhds_unique (by simpa [Function.comp_def, heq] using hlhs)
      (by simpa [Function.comp_def] using hrhs)
  · have hlhs := (hdl2.comp hclm).tendsto _ |>.comp hD1n_lim
    have hrhs := hclm.tendsto _ |>.comp hD2n_lim
    have heq : (fun n ↦ ∂_{w} (Lp.toTemperedDistribution ((hD1n_mem n).toLp (D1n n)))) =
        fun n ↦ Lp.toTemperedDistribution ((hD2n_mem n).toLp (D2n n)) := funext hdist2
    exact tendsto_nhds_unique (by simpa [Function.comp_def, heq] using hlhs)
      (by simpa [Function.comp_def] using hrhs)

end RealPowerH2Core

end TauCeti
