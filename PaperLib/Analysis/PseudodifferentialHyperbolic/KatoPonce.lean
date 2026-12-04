module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators

import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoPonceCommutator
import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoPonceProduct
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Kato–Ponce Fractional Leibniz Product and Pseudodifferential Commutator Estimates

This module formalizes the Kato–Ponce (1988) fractional Leibniz product estimate and
pseudodifferential commutator estimate on Bessel-potential spaces `H^s(ℝⁿ, ℂ)` (`s > 0`) for
uniform Hörmander symbols `p ∈ S^s_{1,0}(ℝⁿ; 𝓛(ℂ))`, together with base cases in Lean with standard
axioms,
hypothesis-sharpness counterexamples, and standard corollaries.

In Section 1, we prove base cases under standard Lean axioms for both theorems:
- unconditional Banach-algebra closure of `H^s(E, ℂ)` in the supercritical regime `dim E < 2 s`
  (`TauCeti.katoPonce_product_supercritical`);
- the exact `s = 0` `L² ∩ L^∞` product bound with explicit constant `1 / 2`
  (`TauCeti.katoPonce_product_L2_Linfty`);
- exact vanishing of `[P, M_c]` for constant multipliers `c` and any `P : H^s →L[ℂ] H^0`
  (`TauCeti.katoPonce_commutator_const_zero`);
- the exact first-order differential-plus-potential commutator identity `[∂_v + b, M_f] g =
  (∂_v f) · g` on Schwartz functions and its unconditional `L²` bound
  `‖[∂_v + b, M_f] g‖_{L²} ≤ M_gradf ‖v‖ ‖g‖_{L²}`
  (`TauCeti.quantizeSchwartzValue_commutator_lineDeriv_plus_spatialMul`,
  `TauCeti.katoPonce_commutator_lineDeriv_plus_spatialMul`).

In Section 2, we prove sharpness under standard Lean axioms counterexamples showing that:
- the `L^∞` bounds in the fractional Leibniz product estimate cannot be dropped in the subcritical
  regime `0 < s < dim E / 4` via spatial rescaling (`TauCeti.not_sobolev_algebra_subcritical`);
- gradient / positive-order regularity on `f` in the commutator estimate cannot be weakened to
  `L²`-only control via high-frequency plane-wave modulation
  (`TauCeti.not_katoPonce_commutator_bound_zero_order`).

In Section 3, we prove `TauCeti.katoPonce_product` (and its uniqueness upgrade
`TauCeti.katoPonce_product_unique`) via Littlewood–Paley paraproducts, state the canonical
`megatheorem` `TauCeti.katoPonce_commutator`, and derive its standard `@[megatheorem_corollary]`
consequences: the self-contained commutator theorem for `f ∈ H^s ∩ C¹_Lip` and `g ∈ H^s ∩ L^∞`
across all `s > 0` without assuming `2 s > n` or pre-assuming `f ∈ L^∞`
(`TauCeti.katoPonce_commutator_of_c1_linfty`), its Schwartz specialization
(`TauCeti.katoPonce_commutator_schwartz`), and the Moser / Kato–Ponce fractional Leibniz
commutator bounds for `Λ^s ∂_v : H^{s + 1} →L[ℂ] L²` (`s > -1`) on general
`H^{s + 1}`, `C¹_Lip ∩ H^{s + 1}`, and Schwartz inputs (`TauCeti.katoPonce_bessel_lineDeriv`,
`TauCeti.katoPonce_bessel_lineDeriv_of_c1_linfty`, `TauCeti.katoPonce_bessel_lineDeriv_schwartz`).

## Main declarations

* `TauCeti.katoPonce_product_supercritical`, `TauCeti.katoPonce_product_L2_Linfty`,
  `TauCeti.katoPonce_commutator_const_zero`,
  `TauCeti.quantizeSchwartzValue_commutator_lineDeriv_plus_spatialMul`,
  `TauCeti.katoPonce_commutator_lineDeriv_plus_spatialMul`
* `TauCeti.not_sobolev_algebra_subcritical`, `TauCeti.not_katoPonce_commutator_bound_zero_order`
* `TauCeti.katoPonce_product`, `TauCeti.katoPonce_commutator`
* `TauCeti.katoPonce_product_unique`, `TauCeti.katoPonce_commutator_of_c1_linfty`,
  `TauCeti.katoPonce_commutator_schwartz`, `TauCeti.katoPonce_bessel_lineDeriv`,
  `TauCeti.katoPonce_bessel_lineDeriv_of_c1_linfty`, `TauCeti.katoPonce_bessel_lineDeriv_schwartz`
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace LineDeriv ContDiff

namespace TauCeti

/-! ### Base cases (under standard Lean axioms) -/

section BaseCases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product base case 1 (supercritical Banach algebra): for `dim E < 2 s`, `H^s(E, ℂ)` is closed
under pointwise multiplication unconditionally with a uniform algebra bound
`‖W‖ ≤ C ‖F‖ ‖G‖` without external `L^∞` hypotheses. -/
theorem katoPonce_product_supercritical {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F G : H^{s}(E, ℂ)) (f g : E → ℂ),
        (((BesselPotentialSpace.inclusion
            (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : (0 : ℝ) ≤ s)
            F).toLp : E → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion
            (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : (0 : ℝ) ≤ s)
            G).toLp : E → ℂ) =ᵐ[volume] g) →
        ∃! W : H^{s}(E, ℂ),
          (((BesselPotentialSpace.inclusion
              (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : (0 : ℝ) ≤ s)
              W).toLp : E → ℂ) =ᵐ[volume] fun x ↦ f x * g x) ∧
          ‖W‖ ≤ C * ‖F‖ * ‖G‖ := by
  have h0 : (0 : ℝ) ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  obtain ⟨C₀, hC₀, hmul⟩ := exists_norm_toBesselPotentialSpace_mul_le (E := E) hs
  refine ⟨C₀ + 1, by linarith, fun F G f g hf hg ↦ ?_⟩
  set u : Lp ℂ 2 (volume : Measure E) := (BesselPotentialSpace.inclusion h0 F).toLp
  set v : Lp ℂ 2 (volume : Measure E) := (BesselPotentialSpace.inclusion h0 G).toLp
  have hdu : (u : 𝓢'(E, ℂ)) = F.toDistr := by
    rw [← (BesselPotentialSpace.inclusion h0 F).bessel_toDistr_eq_toLp, besselPotential_zero,
      ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion]
  have hdv : (v : 𝓢'(E, ℂ)) = G.toDistr := by
    rw [← (BesselPotentialSpace.inclusion h0 G).bessel_toDistr_eq_toLp, besselPotential_zero,
      ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion]
  have hu : MemSobolev s 2 (u : 𝓢'(E, ℂ)) := hdu ▸ F.memSobolev_toDistr
  have hv : MemSobolev s 2 (v : 𝓢'(E, ℂ)) := hdv ▸ G.memSobolev_toDistr
  have hF_eq : hu.toBesselPotentialSpace = F :=
    BesselPotentialSpace.ext (by rw [MemSobolev.toBesselPotentialSpace_toDistr, hdu])
  have hG_eq : hv.toBesselPotentialSpace = G :=
    BesselPotentialSpace.ext (by rw [MemSobolev.toBesselPotentialSpace_toDistr, hdv])
  let W : H^{s}(E, ℂ) := (hu.mul hs hv).toBesselPotentialSpace
  have hW_lp : (BesselPotentialSpace.inclusion h0 W).toLp = (hu.memLp_mul hs v).toLp _ := by
    have hd : (((BesselPotentialSpace.inclusion h0 W).toLp : Lp ℂ 2 (volume : Measure E)) :
        𝓢'(E, ℂ)) = (((hu.memLp_mul hs v).toLp _ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
      rw [← (BesselPotentialSpace.inclusion h0 W).bessel_toDistr_eq_toLp, besselPotential_zero,
        ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion,
        MemSobolev.toBesselPotentialSpace_toDistr]
    exact LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) (by
      simpa [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using hd)
  have hW_ae : ((BesselPotentialSpace.inclusion h0 W).toLp : E → ℂ) =ᵐ[volume]
      fun x ↦ f x * g x := by
    rw [hW_lp]
    filter_upwards [(hu.memLp_mul hs v).coeFn_toLp, hf, hg] with x hx hfx hgx
    rw [hx, hfx, hgx]
  have hW_norm : ‖W‖ ≤ (C₀ + 1) * ‖F‖ * ‖G‖ := by
    have h1 := hmul hu hv
    rw [hF_eq, hG_eq] at h1
    refine h1.trans ?_
    have hnn : 0 ≤ ‖F‖ * ‖G‖ := mul_nonneg (norm_nonneg F) (norm_nonneg G)
    nlinarith
  exact ⟨W, ⟨hW_ae, hW_norm⟩, fun W' ⟨hW'_ae, _⟩ ↦
    BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq h0 (hW'_ae.trans hW_ae.symm)⟩

/-- Product base case 2 (order `s = 0`): the pointwise product of two `H^0(E, ℂ) = L²(E, ℂ)`
functions with a.e. `L^∞` bounds `M_f, M_g` defines a unique element of `H^0(E, ℂ)` satisfying the
fractional Leibniz estimate with explicit constant `1 / 2`. -/
theorem katoPonce_product_L2_Linfty (F G : H^{0}(E, ℂ)) (f g : E → ℂ) (M_f M_g : ℝ)
    (hf_le : ∀ᵐ x ∂(volume : Measure E), ‖f x‖ ≤ M_f)
    (hg_le : ∀ᵐ x ∂(volume : Measure E), ‖g x‖ ≤ M_g)
    (hf_ae : (F.toLp : E → ℂ) =ᵐ[volume] f)
    (hg_ae : (G.toLp : E → ℂ) =ᵐ[volume] g) :
    ∃! W : H^{0}(E, ℂ),
      ((W.toLp : E → ℂ) =ᵐ[volume] fun x ↦ f x * g x) ∧
      ‖W‖ ≤ (1 / 2 : ℝ) * (M_f * ‖G‖ + ‖F‖ * M_g) := by
  have hf_meas : AEStronglyMeasurable f volume := (Lp.aestronglyMeasurable F.toLp).congr hf_ae
  have hg_meas : AEStronglyMeasurable g volume := (Lp.aestronglyMeasurable G.toLp).congr hg_ae
  have hmem : MemLp (fun x ↦ f x * g x) 2 (volume : Measure E) :=
    (Lp.memLp G.toLp).of_le_mul (c := M_f) (hf_meas.mul hg_meas) (by
      filter_upwards [hf_le, hg_ae] with x hfx hgx
      rw [norm_mul, hgx]
      exact mul_le_mul_of_nonneg_right hfx (norm_nonneg _))
  let W : H^{0}(E, ℂ) := (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm (hmem.toLp _)
  have hW_toLp : W.toLp = hmem.toLp _ := by
    rw [← BesselPotentialSpace.toLpₗᵢ_apply]
    simp [W]
  have hW_ae : (W.toLp : E → ℂ) =ᵐ[volume] fun x ↦ f x * g x := by
    rw [hW_toLp]
    exact hmem.coeFn_toLp
  have h1 : ‖W‖ ≤ M_f * ‖G‖ := by
    rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq]
    refine Lp.norm_le_mul_norm_of_ae_le_mul (c := M_f) ?_
    filter_upwards [hW_ae, hf_le, hg_ae] with x hwx hfx hgx
    rw [hwx, norm_mul, hgx]
    exact mul_le_mul_of_nonneg_right hfx (norm_nonneg _)
  have h2 : ‖W‖ ≤ ‖F‖ * M_g := by
    rw [mul_comm, ← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq]
    refine Lp.norm_le_mul_norm_of_ae_le_mul (c := M_g) ?_
    filter_upwards [hW_ae, hg_le, hf_ae] with x hwx hgx hfx
    rw [hwx, norm_mul, hfx, mul_comm]
    exact mul_le_mul_of_nonneg_right hgx (norm_nonneg _)
  refine ⟨W, ⟨hW_ae, by linarith⟩, fun W' ⟨hW'_ae, _⟩ ↦
    BesselPotentialSpace.injective_toLp E ℂ 0 2 (Lp.ext (hW'_ae.trans hW_ae.symm))⟩

/-- Commutator base case 1 (constant multiplier): any continuous linear operator
`P : H^s(E, ℂ) →L[ℂ] H^0(E, ℂ)` commutes identically with multiplication by any constant `c : ℂ`. -/
theorem katoPonce_commutator_const_zero {s : ℝ} (hs : 0 ≤ s)
    (P : H^{s}(E, ℂ) →L[ℂ] H^{0}(E, ℂ)) (c : ℂ) (G W : H^{s}(E, ℂ))
    (hW : ((BesselPotentialSpace.inclusion hs W).toLp : E → ℂ) =ᵐ[volume]
      fun x ↦ c * ((BesselPotentialSpace.inclusion hs G).toLp : E → ℂ) x) :
    (fun x ↦ (P W).toLp x - c * (P G).toLp x) =ᵐ[volume] 0 := by
  have hWcG : W = c • G := by
    refine BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hs ?_
    rw [map_smul, BesselPotentialSpace.toLp_smul]
    filter_upwards [hW, Lp.coeFn_smul c (BesselPotentialSpace.inclusion hs G).toLp] with x hx hsx
    rw [hx, hsx, Pi.smul_apply, smul_eq_mul]
  rw [hWcG, map_smul, BesselPotentialSpace.toLp_smul]
  filter_upwards [Lp.coeFn_smul c (P G).toLp] with x hx
  simp [hx, smul_eq_mul]

/-- Auxiliary splitting of `quantizeSchwartzValue` for the first-order differential-plus-potential
symbol `(x, ξ) ↦ (i ⟪ξ, v⟫ + b(x)) • id`. -/
private lemma quantizeSchwartzValue_lineDeriv_plus_spatialMul (v : E) (b : E → ℂ)
    (u : 𝓢(E, ℂ)) (x : E) :
    quantizeSchwartzValue
      (fun p : E × E ↦ (Complex.I * (⟪p.2, v⟫ : ℂ) + b p.1) • ContinuousLinearMap.id ℂ ℂ) u x =
      (∂_{v} u) x + b x * u x := by
  let a₁ : E × E → ℂ →L[ℂ] ℂ :=
    fun p ↦ (Complex.I * (⟪p.2, v⟫ : ℂ)) • ContinuousLinearMap.id ℂ ℂ
  let a₂ : E × E → ℂ →L[ℂ] ℂ := fun p ↦ b p.1 • ContinuousLinearMap.id ℂ ℂ
  have ha₁_meas : AEStronglyMeasurable (fun ξ : E ↦ a₁ (x, ξ)) volume :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).smul continuous_const).aestronglyMeasurable
  have ha₁_bd : ∀ ξ : E, ‖a₁ (x, ξ)‖ ≤ ‖v‖ * (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := fun ξ ↦ by
    simp only [a₁, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
    have hnorm : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    exact (abs_real_inner_le_norm ξ v).trans
      ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)).trans_eq (mul_comm _ _))
  have ha₂_meas : AEStronglyMeasurable (fun ξ : E ↦ a₂ (x, ξ)) volume := by
    dsimp only [a₂]
    exact aestronglyMeasurable_const
  have ha₂_bd : ∀ ξ : E, ‖a₂ (x, ξ)‖ ≤ ‖b x‖ * (1 + ‖ξ‖ ^ 2) ^ ((0 : ℝ) / 2) := fun ξ ↦ by
    simp [a₂, norm_smul]
  have hsum : (fun p : E × E ↦ (Complex.I * (⟪p.2, v⟫ : ℂ) + b p.1) •
      ContinuousLinearMap.id ℂ ℂ) = a₁ + a₂ := by
    ext p
    simp [a₁, a₂, add_smul]
  rw [hsum, quantizeSchwartzValue_add_left ha₁_meas ha₁_bd ha₂_meas ha₂_bd u]
  have h1 : quantizeSchwartzValue a₁ u x = (∂_{v} u) x := by
    have ha₁_eq : a₁ = Complex.I •
        (fun p : E × E ↦ ((⟪p.2, v⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
      ext p
      simp [a₁]
    rw [ha₁_eq, quantizeSchwartzValue_smul_left, quantizeSchwartzValue_inner_eq_lineDerivOp,
      smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have h2 : quantizeSchwartzValue a₂ u x = b x * u x := by
    rw [show a₂ = fun p : E × E ↦ (fun y ↦ b y • ContinuousLinearMap.id ℂ ℂ) p.1 from rfl,
      quantizeSchwartzValue_comp_fst (fun y ↦ b y • ContinuousLinearMap.id ℂ ℂ) u x]
    simp [smul_eq_mul]
  rw [h1, h2]

/-- Commutator base case 2a (exact first-order identity): for `a(x, ξ) = (i ⟪ξ, v⟫ + b(x)) · id`
quantizing to `∂_v + b`, the pointwise commutator `[Op(a), M_f] g` on Schwartz functions equals
`(∂_v f) · g` everywhere on `E`. -/
theorem quantizeSchwartzValue_commutator_lineDeriv_plus_spatialMul (v : E) (b : E → ℂ)
    {f : E → ℂ} (hf_tg : f.HasTemperateGrowth) (g : 𝓢(E, ℂ)) (x : E) :
    quantizeSchwartzValue
        (fun p : E × E ↦ (Complex.I * (⟪p.2, v⟫ : ℂ) + b p.1) • ContinuousLinearMap.id ℂ ℂ)
        (SchwartzMap.smulLeftCLM ℂ f g) x -
      f x * quantizeSchwartzValue
        (fun p : E × E ↦ (Complex.I * (⟪p.2, v⟫ : ℂ) + b p.1) • ContinuousLinearMap.id ℂ ℂ) g x =
      fderiv ℝ f x v * g x := by
  rw [quantizeSchwartzValue_lineDeriv_plus_spatialMul,
    quantizeSchwartzValue_lineDeriv_plus_spatialMul,
    SchwartzMap.smulLeftCLM_apply_apply hf_tg, smul_eq_mul]
  have h1 : (∂_{v} (SchwartzMap.smulLeftCLM ℂ f g)) x = fderiv ℝ (f * (g : E → ℂ)) x v := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    congr 2
    ext y
    rw [SchwartzMap.smulLeftCLM_apply_apply hf_tg, Pi.mul_apply, smul_eq_mul]
  have h2 : (∂_{v} g) x = fderiv ℝ (g : E → ℂ) x v :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv (m := v) g x
  have hf_d : DifferentiableAt ℝ f x := hf_tg.1.differentiable (by simp) x
  have hg_d : DifferentiableAt ℝ (g : E → ℂ) x := g.smooth'.differentiable (by simp) x
  rw [h1, h2, (hf_d.hasFDerivAt.mul hg_d.hasFDerivAt).fderiv]
  simp [smul_eq_mul]
  ring

/-- Commutator base case 2b (unconditional first-order `L²` bound): for
`a(x, ξ) = (i ⟪ξ, v⟫ + b(x)) · id` and `f` of temperate growth with `‖fderiv ℝ f x‖ ≤ M_gradf`,
the commutator `[Op(a), M_f] g` lies in `L²(E, ℂ)` with norm at most `M_gradf ‖v‖ ‖g‖_{L²}`. -/
theorem katoPonce_commutator_lineDeriv_plus_spatialMul (v : E) (b : E → ℂ)
    {f : E → ℂ} (hf_tg : f.HasTemperateGrowth) {M_gradf : ℝ}
    (hf_grad : ∀ x : E, ‖fderiv ℝ f x‖ ≤ M_gradf) (g : 𝓢(E, ℂ)) :
    ∃ R : Lp ℂ 2 (volume : Measure E),
      ((R : E → ℂ) =ᵐ[volume] fun x : E ↦
        quantizeSchwartzValue
          (fun p : E × E ↦ (Complex.I * (⟪p.2, v⟫ : ℂ) + b p.1) • ContinuousLinearMap.id ℂ ℂ)
          (SchwartzMap.smulLeftCLM ℂ f g) x -
        f x * quantizeSchwartzValue
          (fun p : E × E ↦ (Complex.I * (⟪p.2, v⟫ : ℂ) + b p.1) • ContinuousLinearMap.id ℂ ℂ)
          g x) ∧
      ‖R‖ ≤ M_gradf * ‖v‖ * ‖g.toLp 2 volume‖ := by
  have hcont_df : Continuous (fun x : E ↦ fderiv ℝ f x v) :=
    continuous_clm_apply.mp (hf_tg.1.continuous_fderiv (by simp)) v
  have hmem : MemLp (fun x : E ↦ fderiv ℝ f x v * g x) 2 (volume : Measure E) :=
    (Lp.memLp (g.toLp 2 volume)).of_le_mul (c := M_gradf * ‖v‖)
      (hcont_df.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable) (by
        filter_upwards [g.coeFn_toLp 2 volume] with x hx
        rw [norm_mul, hx]
        exact mul_le_mul_of_nonneg_right
          (((fderiv ℝ f x).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hf_grad x) (norm_nonneg v)))
          (norm_nonneg _))
  refine ⟨hmem.toLp _, ?_, ?_⟩
  · filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, quantizeSchwartzValue_commutator_lineDeriv_plus_spatialMul v b hf_tg g x]
  · refine Lp.norm_le_mul_norm_of_ae_le_mul (c := M_gradf * ‖v‖) ?_
    filter_upwards [hmem.coeFn_toLp, g.coeFn_toLp 2 volume] with x hx hgx
    rw [hx, norm_mul, hgx]
    exact mul_le_mul_of_nonneg_right
      (((fderiv ℝ f x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hf_grad x) (norm_nonneg v)))
      (norm_nonneg _)

end BaseCases

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section Sharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fourier transform of a spatially dilated Schwartz function `x ↦ φ (r • x)` (`r > 0`). -/
private lemma fourier_dilate_apply {r : ℝ} (hr : 0 < r) (φ : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')) φ) ξ =
      ((r ^ Module.finrank ℝ E)⁻¹ : ℝ) • 𝓕 φ (r⁻¹ • ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  change 𝓕 (fun x : E ↦ φ (r • x)) ξ = ((r ^ Module.finrank ℝ E)⁻¹ : ℝ) • 𝓕 (φ : E → ℂ) (r⁻¹ • ξ)
  rw [Real.fourier_eq, Real.fourier_eq]
  have hrew : (fun x : E ↦ Real.fourierChar (-⟪x, ξ⟫) • φ (r • x)) =
      fun x : E ↦ (fun y : E ↦ Real.fourierChar (-⟪y, r⁻¹ • ξ⟫) • φ y) (r • x) := by
    ext x
    congr 2
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [hrew,
    Measure.integral_comp_smul_of_nonneg volume
      (fun y : E ↦ Real.fourierChar (-⟪y, r⁻¹ • ξ⟫) • φ y) r (hR := hr.le)]

/-- For `s ≥ 0` and `r ≥ 1`, spatially dilating `φ` by `r` satisfies
`‖φ(r ·)‖_{H^s} ^ 2 ≤ r ^ (2 s - dim E) ‖φ‖_{H^s} ^ 2`. -/
private lemma norm_sq_toBesselPotentialSpaceCLM_dilate_le {s r : ℝ} (hs : 0 ≤ s) (hr : 1 ≤ r)
    (φ : 𝓢(E, ℂ)) :
    let D : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r (by linarith))
    let φr : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D φ
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φr‖ ^ 2 ≤
      r ^ (2 * s - (Module.finrank ℝ E : ℝ)) *
        ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖ ^ 2 := by
  intro D φr
  have hrpos : 0 < r := by linarith
  have hnorm_sq : ∀ u : 𝓢(E, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 =
        ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2 := fun u ↦ by
    have hmem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2
    rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, ← Lp.norm_toLp _ hmem,
      MemLp.norm_toLp_sq]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hnorm_sq φr, hnorm_sq φ]
  have hrew : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 φr ξ‖ ^ 2) =
      fun ξ : E ↦
        (r ^ Module.finrank ℝ E)⁻¹ ^ 2 *
          ((fun η : E ↦ (1 + ‖r • η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2) (r⁻¹ • ξ)) := by
    ext ξ
    dsimp only
    rw [fourier_dilate_apply hrpos φ ξ, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      smul_inv_smul₀ hrpos.ne']
    ring
  rw [hrew, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun η : E ↦ (1 + ‖r • η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2) hrpos.le,
    smul_eq_mul, ← mul_assoc]
  have hpref : (r ^ Module.finrank ℝ E)⁻¹ ^ 2 * r ^ Module.finrank ℝ E =
      r ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [Real.rpow_neg hrpos.le, Real.rpow_natCast]
    field_simp
  rw [hpref]
  have hint_rhs : Integrable (fun η : E ↦ (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2) volume := by
    have hmem := (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s φ 2).norm.integrable_sq
    refine hmem.congr (.of_forall fun η ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  have hpt : ∀ η : E,
      (1 + ‖r • η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2 ≤
        r ^ (2 * s) * ((1 + ‖η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2) := fun η ↦ by
    have h1 : 1 + ‖r • η‖ ^ 2 ≤ r ^ 2 * (1 + ‖η‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, mul_pow]
      nlinarith [sq_nonneg ‖η‖]
    have h2 : (1 + ‖r • η‖ ^ 2) ^ s ≤ r ^ (2 * s) * (1 + ‖η‖ ^ 2) ^ s := by
      calc (1 + ‖r • η‖ ^ 2) ^ s
          ≤ (r ^ 2 * (1 + ‖η‖ ^ 2)) ^ s := Real.rpow_le_rpow (by positivity) h1 hs
        _ = (r ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s := Real.mul_rpow (by positivity) (by positivity)
        _ = r ^ (2 * s) * (1 + ‖η‖ ^ 2) ^ s := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]; norm_cast
    calc (1 + ‖r • η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2
        ≤ (r ^ (2 * s) * (1 + ‖η‖ ^ 2) ^ s) * ‖𝓕 φ η‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = r ^ (2 * s) * ((1 + ‖η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2) := by ring
  have hint_lhs : Integrable (fun η : E ↦ (1 + ‖r • η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2) volume :=
    (hint_rhs.const_mul (r ^ (2 * s))).mono'
      ((((continuous_const.add ((continuous_const.smul continuous_id).norm.pow 2)).rpow_const
        (fun η ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖r • η‖ ^ 2).ne')).mul
        ((𝓕 φ).continuous.norm.pow 2)).aestronglyMeasurable)
      (.of_forall fun η ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt η)
  have hmono : ∫ η : E, (1 + ‖r • η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2 ≤
      r ^ (2 * s) * ∫ η : E, (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hint_lhs (hint_rhs.const_mul (r ^ (2 * s))) hpt
  calc r ^ (-(Module.finrank ℝ E : ℝ)) * ∫ η : E, (1 + ‖r • η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2
      ≤ r ^ (-(Module.finrank ℝ E : ℝ)) *
          (r ^ (2 * s) * ∫ η : E, (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = r ^ (2 * s - (Module.finrank ℝ E : ℝ)) *
          ∫ η : E, (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 φ η‖ ^ 2 := by
        rw [← mul_assoc, ← Real.rpow_add hrpos]
        congr 2
        ring

/-- Product sharpness (subcritical failure of the `H^s` algebra property): whenever `0 < s` and
`4 * s < dim E`, the `L^∞` hypotheses in `TauCeti.katoPonce_product` cannot be dropped—no uniform
bilinear algebra estimate `‖W‖_{H^s} ≤ C ‖F‖_{H^s} ‖G‖_{H^s}` holds on `H^s(E, ℂ)`. -/
theorem not_sobolev_algebra_subcritical {s : ℝ} (hs : 0 < s)
    (hsub : 4 * s < Module.finrank ℝ E) :
    ¬ ∃ C : ℝ,
      ∀ (F G : H^{s}(E, ℂ)) (f g : E → ℂ),
        (((BesselPotentialSpace.inclusion hs.le F).toLp : E → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : E → ℂ) =ᵐ[volume] g) →
        ∃ W : H^{s}(E, ℂ),
          (((BesselPotentialSpace.inclusion hs.le W).toLp : E → ℂ) =ᵐ[volume]
            fun x ↦ f x * g x) ∧
          ‖W‖ ≤ C * ‖F‖ * ‖G‖ := by
  rintro ⟨C, hbound⟩
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓢(E, ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hI2_pos : 0 < ∫ y : E, ‖φ y * φ y‖ ^ 2 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      ((φ.continuous.mul φ.continuous).norm.pow 2)
      (((φ.continuous.mul φ.continuous).norm.pow 2).integrable_of_hasCompactSupport
        ((((b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right).norm).comp_left
          (zero_pow two_ne_zero)))
      (fun _ ↦ sq_nonneg _) ?_
    change ‖((b 0 : ℂ) * (b 0 : ℂ))‖ ^ 2 ≠ 0
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
    norm_num
  set I₂ : ℝ := Real.sqrt (∫ y : E, ‖φ y * φ y‖ ^ 2)
  have hI2_sqrt_pos : 0 < I₂ := Real.sqrt_pos.mpr hI2_pos
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hexp_pos : 0 < d / 2 - 2 * s := by linarith
  set B : ℝ := max C 0 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖ ^ 2
  obtain ⟨r, hr_gt, hr1⟩ :=
    (((tendsto_rpow_atTop hexp_pos).eventually_gt_atTop (B / I₂)).and
      (Filter.eventually_ge_atTop (1 : ℝ))).exists
  have hrpos : 0 < r := by linarith
  let D : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hrpos.ne')
  let φr : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D φ
  let φr2 : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (φr : E → ℂ) φr
  let F : H^{s}(E, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM s 2 φr
  have hF_ae : ((BesselPotentialSpace.inclusion hs.le F).toLp : E → ℂ) =ᵐ[volume] (φr : E → ℂ) := by
    rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    exact φr.coeFn_toLp 2 volume
  obtain ⟨W, hW_ae, hW_le⟩ := hbound F F (φr : E → ℂ) (φr : E → ℂ) hF_ae hF_ae
  have hW_eq : W = SchwartzMap.toBesselPotentialSpaceCLM s 2 φr2 := by
    refine BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hs.le ?_
    rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    filter_upwards [hW_ae, φr2.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2, SchwartzMap.smulLeftCLM_apply_apply φr.hasTemperateGrowth, smul_eq_mul]
  have hW_lower_sq : r ^ (-d) * (∫ y : E, ‖φ y * φ y‖ ^ 2) ≤ ‖W‖ ^ 2 := by
    have hinc : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φr2‖ ≤ ‖W‖ := by
      rw [hW_eq, ← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hs.le φr2]
      exact BesselPotentialSpace.norm_inclusion_apply_le hs.le _
    have hL2 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φr2‖ ^ 2 =
        r ^ (-d) * ∫ y : E, ‖φ y * φ y‖ ^ 2 := by
      rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
        ← Lp.integral_norm_sq_eq_norm_sq]
      have hcongr : (∫ x : E, ‖(φr2.toLp 2 volume : E → ℂ) x‖ ^ 2) =
          ∫ x : E, ‖φ (r • x) * φ (r • x)‖ ^ 2 :=
        integral_congr_ae (φr2.coeFn_toLp 2 volume |>.mono fun x hx ↦ by
          dsimp only
          rw [hx, SchwartzMap.smulLeftCLM_apply_apply φr.hasTemperateGrowth, smul_eq_mul]
          rfl)
      rw [hcongr,
        Measure.integral_comp_smul_of_nonneg volume (fun y : E ↦ ‖φ y * φ y‖ ^ 2) r
          (hR := hrpos.le),
        smul_eq_mul, Real.rpow_neg hrpos.le, Real.rpow_natCast]
    rw [← hL2]
    exact pow_le_pow_left₀ (norm_nonneg _) hinc 2
  have hW_lower : r ^ (-d / 2) * I₂ ≤ ‖W‖ := by
    have hsq : (r ^ (-d / 2) * I₂) ^ 2 ≤ ‖W‖ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hrpos.le,
        Real.sq_sqrt hI2_pos.le]
      simpa only [show (-d / 2) * (2 : ℕ) = -d by push_cast; ring] using hW_lower_sq
    exact le_of_sq_le_sq hsq (norm_nonneg W)
  have hF_upper_sq :
      ‖F‖ ^ 2 ≤ r ^ (2 * s - d) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖ ^ 2 :=
    norm_sq_toBesselPotentialSpaceCLM_dilate_le hs.le hr1 φ
  have hW_upper : ‖W‖ ≤ r ^ (2 * s - d) * B := by
    calc ‖W‖ ≤ C * ‖F‖ * ‖F‖ := hW_le
      _ = C * ‖F‖ ^ 2 := by ring
      _ ≤ max C 0 * ‖F‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)
      _ ≤ max C 0 * (r ^ (2 * s - d) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hF_upper_sq (le_max_right C 0)
      _ = r ^ (2 * s - d) * B := by simp only [B]; ring
  have hcomb : r ^ (-d / 2) * I₂ ≤ r ^ (2 * s - d) * B := hW_lower.trans hW_upper
  have hmul_pos : r ^ (d - 2 * s) * (r ^ (-d / 2) * I₂) ≤
      r ^ (d - 2 * s) * (r ^ (2 * s - d) * B) :=
    mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hlhs : r ^ (d - 2 * s) * (r ^ (-d / 2) * I₂) = r ^ (d / 2 - 2 * s) * I₂ := by
    rw [← mul_assoc, ← Real.rpow_add hrpos]
    congr 2
    ring
  have hrhs : r ^ (d - 2 * s) * (r ^ (2 * s - d) * B) = B := by
    rw [← mul_assoc, ← Real.rpow_add hrpos, show (d - 2 * s) + (2 * s - d) = 0 by ring,
      Real.rpow_zero, one_mul]
  rw [hlhs, hrhs] at hmul_pos
  have hgt : B < r ^ (d / 2 - 2 * s) * I₂ := (div_lt_iff₀ hI2_sqrt_pos).mp hr_gt
  linarith

end Sharpness

/-- Directional derivative of a plane-wave modulated Schwartz bump function. -/
private lemma lineDeriv_modulated_schwartz_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) (N : ℝ) (χ : 𝓢(E, ℂ))
    (hcs : HasCompactSupport
      (fun x : E ↦ χ x * Complex.exp (Complex.I * ((N * ⟪x, v⟫ : ℝ) : ℂ))))
    (hosc_cd : ContDiff ℝ ∞
      (fun x : E ↦ Complex.exp (Complex.I * ((N * ⟪x, v⟫ : ℝ) : ℂ))))
    (x : E) :
    let osc : E → ℂ := fun y ↦ Complex.exp (Complex.I * ((N * ⟪y, v⟫ : ℝ) : ℂ))
    let f : 𝓢(E, ℂ) := hcs.toSchwartzMap (χ.smooth'.mul hosc_cd)
    (∂_{v} f) x = (∂_{v} χ) x * osc x + (Complex.I * ((N * ‖v‖ ^ 2 : ℝ) : ℂ)) * f x := by
  intro osc f
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hinner : HasFDerivAt (fun y : E ↦ (⟪y, v⟫ : ℂ))
      (Complex.ofRealCLM.comp ((innerSL ℝ).flip v)) x :=
    (Complex.ofRealCLM.comp ((innerSL ℝ).flip v)).hasFDerivAt
  have hlin : HasFDerivAt (fun y : E ↦ Complex.I * (N : ℂ) * (⟪y, v⟫ : ℂ))
      (((ContinuousLinearMap.mul ℝ ℂ) (Complex.I * (N : ℂ))).comp
        (Complex.ofRealCLM.comp ((innerSL ℝ).flip v))) x :=
    (((ContinuousLinearMap.mul ℝ ℂ) (Complex.I * (N : ℂ))).hasFDerivAt).comp x hinner
  have hosc_eq : osc = fun y : E ↦ Complex.exp (Complex.I * (N : ℂ) * (⟪y, v⟫ : ℂ)) := by
    ext y
    dsimp only [osc]
    push_cast
    ring_nf
  have hosc_d : HasFDerivAt osc
      (osc x • (((ContinuousLinearMap.mul ℝ ℂ) (Complex.I * (N : ℂ))).comp
        (Complex.ofRealCLM.comp ((innerSL ℝ).flip v)))) x := by
    rw [hosc_eq]
    exact (Complex.hasDerivAt_exp _).comp_hasFDerivAt x hlin
  have hχ_d : HasFDerivAt (χ : E → ℂ) (fderiv ℝ (χ : E → ℂ) x) x :=
    (χ.smooth'.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ ((χ : E → ℂ) * osc) x v = (fderiv ℝ (χ : E → ℂ) x) v * osc x +
    (Complex.I * ((N * ‖v‖ ^ 2 : ℝ) : ℂ)) * (χ x * osc x)
  rw [(hχ_d.mul hosc_d).fderiv]
  have hvv : (((innerSL ℝ).flip v) v : ℝ) = ‖v‖ ^ 2 := by
    change ⟪v, v⟫ = ‖v‖ ^ 2
    exact real_inner_self_eq_norm_sq v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply, hvv,
    Complex.ofReal_mul, Complex.ofReal_pow, smul_eq_mul]
  ring

section CommutatorSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lp_norm_eq_of_ae_norm_eq {u w : Lp ℂ 2 (volume : Measure E)}
    (h : ∀ᵐ x ∂(volume : Measure E), ‖u x‖ = ‖w x‖) : ‖u‖ = ‖w‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact congrArg ENNReal.toReal (MeasureTheory.eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable w) h)

/-- Commutator sharpness (necessity of positive-order / gradient control on `f`): for every fixed
nonzero direction `v ≠ 0` in a Euclidean space `E`, the order-`1` directional differentiation
operator `Op(i ⟪ξ, v⟫ · id) = ∂_v` admits no `L²` commutator bound
`‖[∂_v, M_f] g‖_{L²} ≤ C ‖f‖_{L²}` for `‖g‖_{L^∞} ≤ 1` without controlling `∇f` or `‖f‖_{H^1}`. -/
theorem not_katoPonce_commutator_bound_zero_order {v : E} (hv : v ≠ 0) :
    ¬ ∃ C : ℝ,
      ∀ (f g : 𝓢(E, ℂ)),
        (∀ x : E, ‖g x‖ ≤ 1) →
        ∃ R : Lp ℂ 2 (volume : Measure E),
          ((R : E → ℂ) =ᵐ[volume] fun x : E ↦
            quantizeSchwartzValue
              (fun p : E × E ↦ (Complex.I * (⟪p.2, v⟫ : ℂ)) • ContinuousLinearMap.id ℂ ℂ)
              (SchwartzMap.smulLeftCLM ℂ (f : E → ℂ) g) x -
            f x * quantizeSchwartzValue
              (fun p : E × E ↦ (Complex.I * (⟪p.2, v⟫ : ℂ)) • ContinuousLinearMap.id ℂ ℂ)
              g x) ∧
          ‖R‖ ≤ C * ‖f.toLp 2 volume‖ := by
  rintro ⟨C, hbound⟩
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  let b0 : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : 𝓢(E, ℂ) :=
    (b0.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b0.contDiff)
  let b1 : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let χ : 𝓢(E, ℂ) :=
    (b1.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b1.contDiff)
  have hχ_pos : 0 < ‖χ.toLp 2 volume‖ := by
    have hne : χ ≠ 0 := by
      intro h0
      have hval := congrArg (fun u : 𝓢(E, ℂ) ↦ u 0) h0
      change (b1 0 : ℂ) = 0 at hval
      rw [b1.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))] at hval
      exact one_ne_zero hval
    rw [norm_pos_iff]
    intro h0
    have hae : (χ : E → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [χ.coeFn_toLp 2 volume, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x h1 h2
      rw [← h1, h0, h2]
    exact hne (SchwartzMap.ext fun x ↦
      congrFun ((Continuous.ae_eq_iff_eq volume χ.continuous continuous_const).mp hae) x)
  let M_dχ : ℝ := ‖(∂_{v} χ : 𝓢(E, ℂ)).toLp 2 volume‖ / ‖χ.toLp 2 volume‖
  let K : ℝ := max C 0 + M_dχ + 2
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ max C 0 := le_max_right C 0
    have h2 : 0 ≤ M_dχ := div_nonneg (norm_nonneg _) hχ_pos.le
    linarith
  let N : ℝ := K / ‖v‖ ^ 2
  have hNv : N * ‖v‖ ^ 2 = K := div_mul_cancel₀ K hv_sq_pos.ne'
  let osc : E → ℂ := fun x ↦ Complex.exp (Complex.I * ((N * ⟪x, v⟫ : ℝ) : ℂ))
  have hosc_norm : ∀ x : E, ‖osc x‖ = 1 := fun x ↦ by
    dsimp only [osc]
    rw [mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I (N * ⟪x, v⟫)
  have hcs : HasCompactSupport (fun x : E ↦ χ x * osc x) :=
    (b1.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hosc_cd : ContDiff ℝ ∞ osc :=
    Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (((innerSL ℝ).flip v).contDiff))))
  let f : 𝓢(E, ℂ) := hcs.toSchwartzMap (χ.smooth'.mul hosc_cd)
  have hf_norm : ‖f.toLp 2 volume‖ = ‖χ.toLp 2 volume‖ := by
    refine lp_norm_eq_of_ae_norm_eq ?_
    filter_upwards [f.coeFn_toLp 2 volume, χ.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2]
    change ‖χ x * osc x‖ = ‖χ x‖
    rw [norm_mul, hosc_norm x, mul_one]
  have hg_le_one : ∀ x : E, ‖g x‖ ≤ 1 := fun x ↦ by
    change ‖(b0 x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg b0.nonneg]
    exact b0.le_one
  obtain ⟨R, hR_ae, hR_le⟩ := hbound f g hg_le_one
  have hR_eq_df : R = (∂_{v} f : 𝓢(E, ℂ)).toLp 2 volume := by
    refine Lp.ext ?_
    filter_upwards [hR_ae, (∂_{v} f : 𝓢(E, ℂ)).coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2]
    have hcomm :=
      quantizeSchwartzValue_commutator_lineDeriv_plus_spatialMul v 0 f.hasTemperateGrowth g x
    simp only [Pi.zero_apply, add_zero] at hcomm
    rw [hcomm, ← SchwartzMap.lineDerivOp_apply_eq_fderiv (m := v) f x]
    by_cases hx : dist x 0 < 1
    · change (∂_{v} f) x * (b0 x : ℂ) = (∂_{v} f) x
      rw [b0.one_of_mem_closedBall (Metric.mem_closedBall.mpr hx.le), Complex.ofReal_one, mul_one]
    · have hdf0 : (∂_{v} f) x = 0 := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hev : (f : E → ℂ) =ᶠ[nhds x] 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) <
            1 / 2))] with y hy
          have hdist_y : (1 / 2 : ℝ) ≤ dist y 0 := by
            have htri := dist_triangle x y 0
            rw [dist_comm x y] at htri
            linarith [Metric.mem_ball.mp hy]
          change (b1 y : ℂ) * osc y = 0
          have hb10 : b1 y = 0 :=
            b1.zero_of_le_dist (by change (1 / 2 : ℝ) ≤ dist y 0; exact hdist_y)
          simp [hb10]
        rw [hev.fderiv_eq]
        simp
      rw [hdf0, zero_mul]
  have hdχ_osc_norm : ∀ x : E, ‖(∂_{v} f) x - (Complex.I * (K : ℂ)) * f x‖ = ‖(∂_{v} χ) x‖ :=
    fun x ↦ by
      rw [lineDeriv_modulated_schwartz_apply v N χ hcs hosc_cd x, hNv, add_sub_cancel_right,
        norm_mul, hosc_norm x, mul_one]
  have htri : K * ‖f.toLp 2 volume‖ - ‖(∂_{v} χ : 𝓢(E, ℂ)).toLp 2 volume‖ ≤ ‖R‖ := by
    let main_lp : Lp ℂ 2 (volume : Measure E) := (Complex.I * (K : ℂ)) • f.toLp 2 volume
    have hmain_norm : ‖main_lp‖ = K * ‖f.toLp 2 volume‖ := by
      dsimp only [main_lp]
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hK_pos.le]
    have hdiff_norm : ‖(∂_{v} f : 𝓢(E, ℂ)).toLp 2 volume - main_lp‖ =
        ‖(∂_{v} χ : 𝓢(E, ℂ)).toLp 2 volume‖ := by
      refine lp_norm_eq_of_ae_norm_eq ?_
      filter_upwards [Lp.coeFn_sub ((∂_{v} f : 𝓢(E, ℂ)).toLp 2 volume) main_lp,
        (∂_{v} f : 𝓢(E, ℂ)).coeFn_toLp 2 volume,
        Lp.coeFn_smul (Complex.I * (K : ℂ)) (f.toLp 2 volume),
        f.coeFn_toLp 2 volume, (∂_{v} χ : 𝓢(E, ℂ)).coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3]
      change ‖(∂_{v} f) x - (Complex.I * (K : ℂ)) • (f.toLp 2 volume : E → ℂ) x‖ = _
      rw [h4, h5, smul_eq_mul, hdχ_osc_norm x]
    have hsub := norm_sub_norm_le main_lp ((∂_{v} f : 𝓢(E, ℂ)).toLp 2 volume)
    rw [norm_sub_rev, hmain_norm, hdiff_norm, ← hR_eq_df] at hsub
    linarith
  have hMdχ_eq : M_dχ * ‖χ.toLp 2 volume‖ = ‖(∂_{v} χ : 𝓢(E, ℂ)).toLp 2 volume‖ :=
    div_mul_cancel₀ _ hχ_pos.ne'
  rw [hf_norm] at hR_le htri
  have hR_le' : ‖R‖ ≤ max C 0 * ‖χ.toLp 2 volume‖ :=
    hR_le.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  have hK_expand : K * ‖χ.toLp 2 volume‖ =
      max C 0 * ‖χ.toLp 2 volume‖ + ‖(∂_{v} χ : 𝓢(E, ℂ)).toLp 2 volume‖ +
        2 * ‖χ.toLp 2 volume‖ := by
    calc (max C 0 + M_dχ + 2) * ‖χ.toLp 2 volume‖
        = max C 0 * ‖χ.toLp 2 volume‖ + M_dχ * ‖χ.toLp 2 volume‖ +
            2 * ‖χ.toLp 2 volume‖ := by ring
      _ = _ := by rw [hMdχ_eq]
  linarith

end CommutatorSharpness

/-! ### Canonical Kato–Ponce `megatheorem`s and corollaries -/

section MegatheoremsAndCorollaries

/-- **Kato–Ponce fractional Leibniz product estimate** (Kato–Ponce 1988, CPAM **41**, 891–907;
Coifman–Meyer 1978). For any dimension `n` and Sobolev order `s > 0`, there exists a uniform
constant `C_prod > 0` (depending only on `n` and `s`) such that for all `F, G ∈ H^s(ℝⁿ, ℂ)` with
a.e. `L^∞` bounds `‖f‖_{L^∞} ≤ M_f` and `‖g‖_{L^∞} ≤ M_g`, their pointwise product `f · g` lies in
`H^s(ℝⁿ, ℂ)` with `‖W‖_{H^s} ≤ C_prod (M_f ‖G‖_{H^s} + ‖F‖_{H^s} M_g)`. -/
theorem katoPonce_product {n : ℕ} {s : ℝ} (hs : 0 < s) :
    ∃ C_prod : ℝ, 0 < C_prod ∧
      ∀ (F G : H^{s}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_f M_g : ℝ),
        0 ≤ M_f → 0 ≤ M_g →
        (∀ᵐ x, ‖f x‖ ≤ M_f) → (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        ∃ W : H^{s}(CoordinateSpace n, ℂ),
          (((BesselPotentialSpace.inclusion hs.le W).toLp : CoordinateSpace n → ℂ) =ᵐ[volume]
            fun x ↦ f x * g x) ∧
          ‖W‖ ≤ C_prod * (M_f * ‖G‖ + ‖F‖ * M_g) :=
  katoPonce_product_euclidean hs

/-- **Kato–Ponce pseudodifferential commutator estimate** (Kato–Ponce 1988, CPAM **41**, 891–907;
M. E. Taylor, *Tools for PDE* / *Partial Differential Equations III*, Ch. 3 Prop. 3.6B). For any
dimension `n`, order `s > 0`, uniform symbol `p ∈ S^s_{1,0}(ℝⁿ; 𝓛(ℂ))`, and Sobolev extension
`P : H^s(ℝⁿ, ℂ) →L[ℂ] H^0(ℝⁿ, ℂ)` of `Op(p)`, there exists a uniform constant `C_comm > 0`
(depending only on `n, s, p, P`) such that for all `F, G, W ∈ H^s` representing `f, g, f · g` with
`f ∈ C¹`, `‖df(x)‖ ≤ M_gradf`, and `‖g‖_{L^∞} ≤ M_g` a.e., the commutator `P(W) - f · P(G)` lies in
`L²(ℝⁿ, ℂ)` with `‖P(W) - f · P(G)‖_{L²} ≤ C_comm (M_gradf ‖G‖_{H^{s - 1}} + ‖F‖_{H^s} M_g)`. -/
theorem katoPonce_commutator {n : ℕ} {s : ℝ} (hs : 0 < s)
    (p : Symbol n ℂ ℂ s) (hp : p.IsUniform)
    (P : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (hP : IsSobolevExtension s 0 p P) :
    ∃ C_comm : ℝ, 0 < C_comm ∧
      ∀ (F G W : H^{s}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_gradf M_g : ℝ),
        0 ≤ M_gradf → 0 ≤ M_g →
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        (((BesselPotentialSpace.inclusion hs.le W).toLp : CoordinateSpace n → ℂ) =ᵐ[volume]
          fun x ↦ f x * g x) →
        ∃ R : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
          ((R : CoordinateSpace n → ℂ) =ᵐ[volume]
            fun x ↦ (P W).toLp x - f x * (P G).toLp x) ∧
          ‖R‖ ≤ C_comm *
            (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ +
              ‖F‖ * M_g) :=
  katoPonce_commutator_proof hs p hp P hP

/-- Uniqueness-upgraded Kato–Ponce fractional Leibniz product estimate on `H^s(ℝⁿ, ℂ)` (`s > 0`):
the product state `W ∈ H^s(ℝⁿ, ℂ)` representing `f · g` is unique. -/
theorem katoPonce_product_unique {n : ℕ} {s : ℝ} (hs : 0 < s) :
    ∃ C_prod : ℝ, 0 < C_prod ∧
      ∀ (F G : H^{s}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_f M_g : ℝ),
        0 ≤ M_f → 0 ≤ M_g →
        (∀ᵐ x, ‖f x‖ ≤ M_f) → (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        ∃! W : H^{s}(CoordinateSpace n, ℂ),
          (((BesselPotentialSpace.inclusion hs.le W).toLp : CoordinateSpace n → ℂ) =ᵐ[volume]
            fun x ↦ f x * g x) ∧
          ‖W‖ ≤ C_prod * (M_f * ‖G‖ + ‖F‖ * M_g) := by
  obtain ⟨C_prod, hC_pos, hprod⟩ := katoPonce_product (n := n) hs
  refine ⟨C_prod, hC_pos, fun F G f g M_f M_g hMf hMg hf_le hg_le hf_ae hg_ae ↦ ?_⟩
  obtain ⟨W, hW_ae, hW_norm⟩ := hprod F G f g M_f M_g hMf hMg hf_le hg_le hf_ae hg_ae
  exact ⟨W, ⟨hW_ae, hW_norm⟩, fun W' ⟨hW'_ae, _⟩ ↦
    BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hs.le (hW'_ae.trans hW_ae.symm)⟩

/-- An a.e. norm upper bound `‖g x‖ ≤ M` on `ℝⁿ` forces `0 ≤ M`. -/
private lemma nonneg_of_ae_norm_le {n : ℕ} {g : CoordinateSpace n → ℂ} {M : ℝ}
    (h : ∀ᵐ x ∂(volume : Measure (CoordinateSpace n)), ‖g x‖ ≤ M) : 0 ≤ M := by
  have : NeZero (volume : Measure (CoordinateSpace n)) :=
    ⟨fun h0 ↦ (Metric.measure_ball_pos volume (0 : CoordinateSpace n) one_pos).ne' (by simp [h0])⟩
  obtain ⟨x, hx⟩ := h.exists
  exact (norm_nonneg (g x)).trans hx

/-- Self-contained Kato–Ponce commutator theorem across all `s > 0` for `f ∈ H^s ∩ C¹_Lip` and
`g ∈ H^s ∩ L^∞`: automatically deduces `f ∈ L^∞` from `f ∈ L² ∩ C¹_Lip`, constructs the unique
product state `W ∈ H^s` representing `f · g`, and establishes the Kato–Ponce commutator bound
without assuming `2 s > n` or pre-assuming `f ∈ L^∞` or `f · g ∈ H^s`. -/
theorem katoPonce_commutator_of_c1_linfty {n : ℕ} {s : ℝ} (hs : 0 < s)
    (p : Symbol n ℂ ℂ s) (hp : p.IsUniform)
    (P : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (hP : IsSobolevExtension s 0 p P) :
    ∃ C_comm : ℝ, 0 < C_comm ∧
      ∀ (F G : H^{s}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_gradf M_g : ℝ),
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        ∃! W : H^{s}(CoordinateSpace n, ℂ),
          (((BesselPotentialSpace.inclusion hs.le W).toLp : CoordinateSpace n → ℂ) =ᵐ[volume]
            fun x ↦ f x * g x) ∧
          ∃ R : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
            ((R : CoordinateSpace n → ℂ) =ᵐ[volume]
              fun x ↦ (P W).toLp x - f x * (P G).toLp x) ∧
            ‖R‖ ≤ C_comm *
              (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ +
                ‖F‖ * M_g) := by
  obtain ⟨_, _, hprod⟩ := katoPonce_product (n := n) hs
  obtain ⟨C_comm, hC_pos, hcomm⟩ := katoPonce_commutator hs p hp P hP
  refine ⟨C_comm, hC_pos, fun F G f g M_gradf M_g hf_c1 hf_grad hg_le hf_ae hg_ae ↦ ?_⟩
  have hMgf_nn : 0 ≤ M_gradf := (norm_nonneg _).trans (hf_grad 0)
  have hMg_nn : 0 ≤ M_g := nonneg_of_ae_norm_le hg_le
  obtain ⟨M_f, hMf_nn, hf_le⟩ :=
    BesselPotentialSpace.exists_norm_le_of_fderiv_le_of_ae_eq_lp hf_c1 hf_grad hf_ae.symm
  obtain ⟨W, hW_ae, -⟩ :=
    hprod F G f g M_f M_g hMf_nn hMg_nn (.of_forall hf_le) hg_le hf_ae hg_ae
  obtain ⟨R, hR_ae, hR_le⟩ :=
    hcomm F G W f g M_gradf M_g hMgf_nn hMg_nn hf_c1 hf_grad hg_le hf_ae hg_ae hW_ae
  exact ⟨W, ⟨hW_ae, R, hR_ae, hR_le⟩, fun W' ⟨hW'_ae, _⟩ ↦
    BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hs.le (hW'_ae.trans hW_ae.symm)⟩

/-- The `L²` inclusion of a Schwartz function in `H^s(ℝⁿ, ℂ)` (`0 ≤ s`) agrees a.e. with itself. -/
private lemma inclusion_toBesselPotentialSpaceCLM_ae_eq {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    ((BesselPotentialSpace.inclusion hs
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toLp : CoordinateSpace n → ℂ) =ᵐ[volume]
      (u : CoordinateSpace n → ℂ) := by
  rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  exact u.coeFn_toLp 2 volume

/-- The `L²` inclusion of `f · g` in `H^s(ℝⁿ, ℂ)` (`0 ≤ s`) for Schwartz functions agrees a.e.
with the pointwise product `x ↦ f x * g x`. -/
private lemma inclusion_toBesselPotentialSpaceCLM_smul_ae_eq {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f g : 𝓢(CoordinateSpace n, ℂ)) :
    ((BesselPotentialSpace.inclusion hs
        (SchwartzMap.toBesselPotentialSpaceCLM s 2
          (SchwartzMap.smulLeftCLM ℂ (f : CoordinateSpace n → ℂ) g))).toLp :
            CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ f x * g x := by
  filter_upwards [inclusion_toBesselPotentialSpaceCLM_ae_eq hs
    (SchwartzMap.smulLeftCLM ℂ (f : CoordinateSpace n → ℂ) g)] with x hx
  rw [hx, SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]

/-- Schwartz specialization of the Kato–Ponce pseudodifferential commutator estimate at order
`s > 0`. -/
theorem katoPonce_commutator_schwartz {n : ℕ} {s : ℝ} (hs : 0 < s)
    (p : Symbol n ℂ ℂ s) (hp : p.IsUniform)
    (P : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (hP : IsSobolevExtension s 0 p P) :
    ∃ C_comm : ℝ, 0 < C_comm ∧
      ∀ (f g : 𝓢(CoordinateSpace n, ℂ)) (M_gradf M_g : ℝ),
        (∀ x, ‖fderiv ℝ (f : CoordinateSpace n → ℂ) x‖ ≤ M_gradf) →
        (∀ x, ‖g x‖ ≤ M_g) →
        ∃ R : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
          ((R : CoordinateSpace n → ℂ) =ᵐ[volume]
            fun x ↦
              (P (SchwartzMap.toBesselPotentialSpaceCLM s 2
                  (SchwartzMap.smulLeftCLM ℂ (f : CoordinateSpace n → ℂ) g))).toLp x -
                f x * (P (SchwartzMap.toBesselPotentialSpaceCLM s 2 g)).toLp x) ∧
          ‖R‖ ≤ C_comm *
            (M_gradf * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 g‖ +
              ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ * M_g) := by
  obtain ⟨C_comm, hC_pos, hcomm⟩ := katoPonce_commutator hs p hp P hP
  refine ⟨C_comm, hC_pos, fun f g M_gradf M_g hf_grad hg_le ↦ ?_⟩
  obtain ⟨R, hR_ae, hR_le⟩ :=
    hcomm (SchwartzMap.toBesselPotentialSpaceCLM s 2 f)
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 g)
      (SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.smulLeftCLM ℂ (f : CoordinateSpace n → ℂ) g))
      (f : CoordinateSpace n → ℂ) (g : CoordinateSpace n → ℂ) M_gradf M_g
      ((norm_nonneg _).trans (hf_grad 0)) ((norm_nonneg _).trans (hg_le 0))
      (f.smooth'.of_le (by simp)) hf_grad (.of_forall hg_le)
      (inclusion_toBesselPotentialSpaceCLM_ae_eq hs.le f)
      (inclusion_toBesselPotentialSpaceCLM_ae_eq hs.le g)
      (inclusion_toBesselPotentialSpaceCLM_smul_ae_eq hs.le f g)
  rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] at hR_le
  exact ⟨R, hR_ae, hR_le⟩

/-- The uniform symbol `p = (besselPotential s).comp (I • ofInner v)` of order `s + 1` has
Sobolev extension `(toLpₗᵢ 0 2).symm ∘L besselLineDerivToL2CLM s v : H^{s + 1} →L[ℂ] H^0`. -/
private lemma exists_sobolevExtension_besselLineDerivToL2 {n : ℕ} (s : ℝ)
    (v : CoordinateSpace n) :
    ∃ (p : Symbol n ℂ ℂ (s + 1))
      (P : H^{s + 1}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)),
      p.IsUniform ∧ IsSobolevExtension (s + 1) 0 p P ∧
      ∀ U : H^{s + 1}(CoordinateSpace n, ℂ),
        (P U).toLp = BesselPotentialSpace.besselLineDerivToL2CLM s v U := by
  let p : Symbol n ℂ ℂ (s + 1) :=
    (Symbol.besselPotential (V := ℂ) s).comp ((Complex.I : ℂ) • Symbol.ofInner (V := ℂ) v)
  let P : H^{s + 1}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ) :=
    ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).symm.toContinuousLinearEquiv :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)) ∘L
      BesselPotentialSpace.besselLineDerivToL2CLM s v
  refine ⟨p, P,
    (Symbol.isUniform_besselPotential s).comp ((Symbol.isUniform_ofInner v).smul Complex.I),
    ?_, fun U ↦ by
      rw [← BesselPotentialSpace.toLpₗᵢ_apply]
      simp [P]⟩
  rw [isSobolevExtension_iff]
  intro u φ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    BesselPotentialSpace.besselLineDerivToL2CLM_toBesselPotentialSpaceCLM,
    BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply, Lp.toTemperedDistribution_toLp_eq,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  let b₂ : CoordinateSpace n → ℂ →L[ℂ] ℂ :=
    fun ξ ↦ (Complex.I * (⟪ξ, v⟫ : ℂ)) • ContinuousLinearMap.id ℂ ℂ
  have hb₂_tg : b₂.HasTemperateGrowth := by fun_prop
  have hfreq_eq : quantizeFrequencyCLM b₂ u = ∂_{v} u := by
    ext y
    rw [← quantizeSchwartzValue_comp_snd hb₂_tg]
    have hb₂_eq : (fun q : CoordinateSpace n × CoordinateSpace n ↦ b₂ q.2) =
        ((Complex.I : ℂ) • Symbol.ofInner (V := ℂ) v).coefficient := by
      ext q
      simp [b₂, Symbol.coefficient_smul, Symbol.coefficient_ofInner]
    rw [hb₂_eq, Symbol.coefficient_smul, quantizeSchwartzValue_smul_left,
      Symbol.quantizeSchwartzValue_ofInner, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hp_coeff : p.coefficient =
      fun q : CoordinateSpace n × CoordinateSpace n ↦
        ((Symbol.besselPotential (V := ℂ) s).coefficient q).comp (b₂ q.2) := by
    ext q
    simp only [p, b₂, Symbol.coefficient_comp, Symbol.coefficient_smul, Pi.smul_apply,
      Symbol.coefficient_ofInner, Symbol.coefficient_besselPotential, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  rw [hp_coeff, ← quantizeSchwartzValue_quantizeFrequencyCLM hb₂_tg, hfreq_eq,
    Symbol.quantizeSchwartzValue_besselPotential]

/-- Norm identification `‖inclusion (s + 1 - 1 ≤ s + 1) G‖ = ‖inclusion (s ≤ s + 1) G‖`. -/
private lemma norm_inclusion_add_one_sub_one {n : ℕ} (s : ℝ)
    (G : H^{s + 1}(CoordinateSpace n, ℂ)) :
    ‖BesselPotentialSpace.inclusion (by linarith : s + 1 - 1 ≤ s + 1) G‖ =
      ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) G‖ := by
  refine le_antisymm ?_ ?_
  · rw [← BesselPotentialSpace.inclusion_inclusion (by linarith : s ≤ s + 1)
      (by linarith : s + 1 - 1 ≤ s)]
    exact BesselPotentialSpace.norm_inclusion_apply_le _ _
  · rw [← BesselPotentialSpace.inclusion_inclusion (by linarith : s + 1 - 1 ≤ s + 1)
      (by linarith : s ≤ s + 1 - 1)]
    exact BesselPotentialSpace.norm_inclusion_apply_le _ _

/-- Moser / Kato–Ponce fractional Leibniz commutator estimate for the Bessel-weighted directional
derivative `Λ^s ∂_v : H^{s + 1}(ℝⁿ, ℂ) →L[ℂ] L²(ℝⁿ, ℂ)` (`s > -1`). -/
theorem katoPonce_bessel_lineDeriv {n : ℕ} {s : ℝ} (hs : -1 < s) (v : CoordinateSpace n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F G W : H^{s + 1}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_gradf M_g : ℝ),
        0 ≤ M_gradf → 0 ≤ M_g →
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion (by linarith : 0 ≤ s + 1) F).toLp :
          CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion (by linarith : 0 ≤ s + 1) G).toLp :
          CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        (((BesselPotentialSpace.inclusion (by linarith : 0 ≤ s + 1) W).toLp :
          CoordinateSpace n → ℂ) =ᵐ[volume] fun x ↦ f x * g x) →
        ∃ R : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
          ((R : CoordinateSpace n → ℂ) =ᵐ[volume]
            fun x ↦
              BesselPotentialSpace.besselLineDerivToL2CLM s v W x -
                f x * BesselPotentialSpace.besselLineDerivToL2CLM s v G x) ∧
          ‖R‖ ≤ C *
            (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) G‖ +
              ‖F‖ * M_g) := by
  obtain ⟨p, P, hp, hP, htoLp⟩ := exists_sobolevExtension_besselLineDerivToL2 s v
  obtain ⟨C, hC_pos, hcomm⟩ := katoPonce_commutator (by linarith : 0 < s + 1) p hp P hP
  refine ⟨C, hC_pos, fun F G W f g M_gradf M_g hMgf hMg hf_c1 hf_grad hg_le hf_ae hg_ae hW_ae ↦ ?_⟩
  obtain ⟨R, hR_ae, hR_le⟩ :=
    hcomm F G W f g M_gradf M_g hMgf hMg hf_c1 hf_grad hg_le hf_ae hg_ae hW_ae
  simp only [htoLp, norm_inclusion_add_one_sub_one] at hR_ae hR_le
  exact ⟨R, hR_ae, hR_le⟩

/-- Self-contained Moser / Kato–Ponce fractional Leibniz commutator estimate for
`Λ^s ∂_v : H^{s + 1}(ℝⁿ, ℂ) →L[ℂ] L²(ℝⁿ, ℂ)` (`s > -1`) on `f ∈ H^{s + 1} ∩ C¹_Lip` and
`g ∈ H^{s + 1} ∩ L^∞`, constructing the unique product state `W ∈ H^{s + 1}` without assuming
`2 (s + 1) > n` or pre-assuming `f ∈ L^∞`. -/
theorem katoPonce_bessel_lineDeriv_of_c1_linfty {n : ℕ} {s : ℝ} (hs : -1 < s)
    (v : CoordinateSpace n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F G : H^{s + 1}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_gradf M_g : ℝ),
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion (by linarith : 0 ≤ s + 1) F).toLp :
          CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion (by linarith : 0 ≤ s + 1) G).toLp :
          CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        ∃! W : H^{s + 1}(CoordinateSpace n, ℂ),
          (((BesselPotentialSpace.inclusion (by linarith : 0 ≤ s + 1) W).toLp :
            CoordinateSpace n → ℂ) =ᵐ[volume] fun x ↦ f x * g x) ∧
          ∃ R : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
            ((R : CoordinateSpace n → ℂ) =ᵐ[volume]
              fun x ↦
                BesselPotentialSpace.besselLineDerivToL2CLM s v W x -
                  f x * BesselPotentialSpace.besselLineDerivToL2CLM s v G x) ∧
            ‖R‖ ≤ C *
              (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) G‖ +
                ‖F‖ * M_g) := by
  obtain ⟨p, P, hp, hP, htoLp⟩ := exists_sobolevExtension_besselLineDerivToL2 s v
  obtain ⟨C, hC_pos, hcomm⟩ :=
    katoPonce_commutator_of_c1_linfty (by linarith : 0 < s + 1) p hp P hP
  refine ⟨C, hC_pos, fun F G f g M_gradf M_g hf_c1 hf_grad hg_le hf_ae hg_ae ↦ ?_⟩
  obtain ⟨W, ⟨hW_ae, R, hR_ae, hR_le⟩, hW_uniq⟩ :=
    hcomm F G f g M_gradf M_g hf_c1 hf_grad hg_le hf_ae hg_ae
  simp only [htoLp, norm_inclusion_add_one_sub_one] at hR_ae hR_le hW_uniq
  exact ⟨W, ⟨hW_ae, R, hR_ae, hR_le⟩, hW_uniq⟩

/-- Schwartz specialization of the Moser / Kato–Ponce fractional Leibniz commutator estimate for
`Λ^s ∂_v` (`s > -1`). -/
theorem katoPonce_bessel_lineDeriv_schwartz {n : ℕ} {s : ℝ} (hs : -1 < s)
    (v : CoordinateSpace n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f g : 𝓢(CoordinateSpace n, ℂ)) (M_gradf M_g : ℝ),
        (∀ x, ‖fderiv ℝ (f : CoordinateSpace n → ℂ) x‖ ≤ M_gradf) →
        (∀ x, ‖g x‖ ≤ M_g) →
        ∃ R : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
          ((R : CoordinateSpace n → ℂ) =ᵐ[volume]
            fun x ↦
              SchwartzMap.fourierMultiplierCLM ℂ
                (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
                (∂_{v} (SchwartzMap.smulLeftCLM ℂ (f : CoordinateSpace n → ℂ) g)) x -
              f x * SchwartzMap.fourierMultiplierCLM ℂ
                (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
                (∂_{v} g) x) ∧
          ‖R‖ ≤ C *
            (M_gradf * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 g‖ +
              ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 f‖ * M_g) := by
  obtain ⟨C, hC_pos, hcomm⟩ := katoPonce_bessel_lineDeriv hs v
  refine ⟨C, hC_pos, fun f g M_gradf M_g hf_grad hg_le ↦ ?_⟩
  let fg : 𝓢(CoordinateSpace n, ℂ) := SchwartzMap.smulLeftCLM ℂ (f : CoordinateSpace n → ℂ) g
  have hs1 : 0 ≤ s + 1 := by linarith
  obtain ⟨R, hR_ae, hR_le⟩ :=
    hcomm (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 f)
      (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 g)
      (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 fg)
      (f : CoordinateSpace n → ℂ) (g : CoordinateSpace n → ℂ) M_gradf M_g
      ((norm_nonneg _).trans (hf_grad 0)) ((norm_nonneg _).trans (hg_le 0))
      (f.smooth'.of_le (by simp)) hf_grad (.of_forall hg_le)
      (inclusion_toBesselPotentialSpaceCLM_ae_eq hs1 f)
      (inclusion_toBesselPotentialSpaceCLM_ae_eq hs1 g)
      (inclusion_toBesselPotentialSpaceCLM_smul_ae_eq hs1 f g)
  rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] at hR_le
  refine ⟨R, ?_, hR_le⟩
  rw [BesselPotentialSpace.besselLineDerivToL2CLM_toBesselPotentialSpaceCLM,
    BesselPotentialSpace.besselLineDerivToL2CLM_toBesselPotentialSpaceCLM] at hR_ae
  filter_upwards [hR_ae,
    (SchwartzMap.fourierMultiplierCLM ℂ
      (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (∂_{v} fg)).coeFn_toLp
      2 volume,
    (SchwartzMap.fourierMultiplierCLM ℂ
      (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (∂_{v} g)).coeFn_toLp
      2 volume] with x hx h1 h2
  rw [hx, h1, h2]

end MegatheoremsAndCorollaries

end TauCeti
