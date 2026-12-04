module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.JohnNirenberg
import TauCeti.MeasureTheory.Integral.Average
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power Caccioppoli, Logarithmic BMO, and Crossover Estimates for the `p`-Laplacian

This module establishes the foundational a priori estimates needed for Moser iteration and
the Harnack inequality for normalized weak solutions `u ∈ W^{1,p}(Ω)` (`1 < p < ∞`) of
`-Δ_p u = g` with `1 ≤ u ≤ M_u` and `|g| ≤ 1` almost everywhere on a finite-measure open
domain `Ω ⊆ ℝ^N`:

## Main results

- `PaperLib.NonlinearPotentialPDE.pLaplace_weakEq_of_mem_w1p0`: extends the weak `p`-Laplace
  equation from smooth compactly supported test functions `𝓓(Ω, ℝ)` to `W^{1,p}_0(Ω)`.
- `PaperLib.NonlinearPotentialPDE.exists_w1p_rpow_of_bounds`: Sobolev chain rule for real powers
  `u^α` (`α ∈ ℝ`) of bounded positive `W^{1,p}(Ω)` functions.
- `PaperLib.NonlinearPotentialPDE.exists_w1p0_pow_mul_rpow`: constructs compactly supported
  test functions `ψ^m u^β ∈ W^{1,p}_0(Ω)` with explicit value and weak gradient.
- `PaperLib.NonlinearPotentialPDE.pLaplace_power_caccioppoli`: the master power Caccioppoli
  inequality for any nonzero exponent `β : ℝ` and cutoff power `m ≥ p`.
- `PaperLib.NonlinearPotentialPDE.pLaplace_log_bmo_on_ball`: uniform BMO bound on `log u` via
  `β = 1 - p`, Poincaré–Wirtinger, and Jensen's inequality.
- `PaperLib.NonlinearPotentialPDE.pLaplace_crossover_on_ball`: John–Nirenberg crossover estimate
  linking positive and negative moments `⨍ u^{p₀}` and `⨍ u^{-p₀}` on an inner ball.

## References

- J. Serrin, *Local behavior of solutions of quasi-linear equations*, Acta Math. **111** (1964),
  247–302.
- N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations*, Comm. Pure Appl. Math. **20** (1967), 721–743.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.NonlinearPotentialPDE

/-! ### Extending the weak `p`-Laplace equation to `W^{1,p}_0(Ω)` -/

section GenericSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem pLaplace_weakEq_of_mem_w1p0_aux {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} (hΩ : μ (Ω : Set E) ≠ ⊤)
    {M_f : ℝ} {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f (μ.restrict (Ω : Set E)))
    (hf_bdd : ∀ᵐ x ∂μ.restrict (Ω : Set E), |f x| ≤ M_f)
    {u : W1p μ Ω (ENNReal.ofReal p)}
    (hpde : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set E), ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
      ∫ x in (Ω : Set E), f x * φ x ∂μ)
    {w : W1p μ Ω (ENNReal.ofReal p)} (hw : w ∈ w1p0Submodule μ Ω (ENNReal.ofReal p)) :
    ∫ x in (Ω : Set E), ⟪pLaplaceVec p (W1p.gradient u x), W1p.gradient w x⟫_ℝ ∂μ =
    ∫ x in (Ω : Set E), f x * W1p.value w x ∂μ := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 < q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hp
  have hq_top : q ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  set M : ℝ := max M_f 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hf_norm : ∀ᵐ x ∂μ.restrict (Ω : Set E), ‖f x‖ ≤ M :=
    hf_bdd.mono fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact hx.trans (le_max_left _ _)
  set L : W1p μ Ω q → ℝ := fun v ↦ pLaplacePairingL hq1 hq_top u v
  have hL_eq : ∀ v : W1p μ Ω q,
      L v = ∫ x in (Ω : Set E), ⟪pLaplaceVec p (W1p.gradient u x), W1p.gradient v x⟫_ℝ ∂μ :=
    fun v ↦ by simp only [L, pLaplacePairingL_apply, pLaplacePairing_def, hq_toReal]
  set T : Lp ℝ 1 (μ.restrict (Ω : Set E)) → ℝ :=
    fun v ↦ ∫ x in (Ω : Set E), f x * v x ∂μ
  have hT_lip : LipschitzWith M.toNNReal T := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    have hint₁ : Integrable (fun x ↦ f x * v₁ x) (μ.restrict (Ω : Set E)) :=
      (L1.integrable_coeFn v₁).bdd_mul hf_meas hf_norm
    have hint₂ : Integrable (fun x ↦ f x * v₂ x) (μ.restrict (Ω : Set E)) :=
      (L1.integrable_coeFn v₂).bdd_mul hf_meas hf_norm
    have hdiff : T v₁ - T v₂ = ∫ x in (Ω : Set E), f x * (v₁ x - v₂ x) ∂μ := by
      simp only [T, ← integral_sub hint₁ hint₂, mul_sub]
    rw [Real.dist_eq, hdiff, Real.coe_toNNReal _ hM0, dist_eq_norm, L1.norm_eq_integral_norm]
    calc |∫ x in (Ω : Set E), f x * (v₁ x - v₂ x) ∂μ|
        ≤ ∫ x in (Ω : Set E), ‖f x * (v₁ x - v₂ x)‖ ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x ↦ f x * (v₁ x - v₂ x))
      _ ≤ ∫ x in (Ω : Set E), M * ‖(v₁ - v₂) x‖ ∂μ := by
          refine integral_mono_ae ((hint₁.sub hint₂).congr (Filter.Eventually.of_forall fun x ↦ by
            simp only [Pi.sub_apply, mul_sub])).norm
            ((L1.integrable_coeFn (v₁ - v₂)).norm.const_mul M) ?_
          filter_upwards [hf_norm, Lp.coeFn_sub v₁ v₂] with x hfx hsub
          rw [norm_mul, hsub, Pi.sub_apply]
          exact mul_le_mul_of_nonneg_right hfx (norm_nonneg _)
      _ = M * ∫ x in (Ω : Set E), ‖(v₁ - v₂) x‖ ∂μ := integral_const_mul M _
  set emb : W1p μ Ω q →L[ℝ] Lp ℝ 1 (μ.restrict (Ω : Set E)) :=
    W1p.valueL.comp (W1p.ofExponentLEL (Fact.out : (1 : ℝ≥0∞) ≤ q))
  have hR_eq : ∀ v : W1p μ Ω q,
      T (emb v) = ∫ x in (Ω : Set E), f x * W1p.value v x ∂μ := fun v ↦ by
    simp only [T, emb, ContinuousLinearMap.comp_apply, W1p.valueL_apply,
      W1p.ofExponentLEL_apply, W1p.coeFn_value_ofExponentLE]
  have hclosed : IsClosed {v : W1p μ Ω q | L v = T (emb v)} :=
    isClosed_eq (pLaplacePairingL hq1 hq_top u).continuous (hT_lip.continuous.comp emb.continuous)
  have htest : ∀ φ : 𝓓(Ω, ℝ), W1p.ofTestFunctionₗ μ Ω q φ ∈
      {v : W1p μ Ω q | L v = T (emb v)} := by
    intro φ
    change L (W1p.ofTestFunctionₗ μ Ω q φ) = T (emb (W1p.ofTestFunctionₗ μ Ω q φ))
    rw [hL_eq, hR_eq]
    have hgrad : W1p.gradient (W1p.ofTestFunctionₗ μ Ω q φ) =ᵐ[μ.restrict (Ω : Set E)]
        ∇ (φ : E → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae q φ
    have hval := W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := q) φ
    have hlhs : ∫ x in (Ω : Set E),
        ⟪pLaplaceVec p (W1p.gradient u x), W1p.gradient (W1p.ofTestFunctionₗ μ Ω q φ) x⟫_ℝ ∂μ =
        ∫ x in (Ω : Set E), ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ :=
      integral_congr_ae (hgrad.mono fun x hx ↦ by dsimp only; rw [hx])
    have hrhs : ∫ x in (Ω : Set E),
        f x * W1p.value (W1p.ofTestFunctionₗ μ Ω q φ) x ∂μ =
        ∫ x in (Ω : Set E), f x * φ x ∂μ :=
      integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hlhs, hrhs, hpde φ]
  have hmem := w1p0Submodule_subset_of_isClosed hclosed htest hw
  simpa only [Set.mem_ofPred_eq, hL_eq, hR_eq] using hmem

/-! ### Power chain rule and compactly supported test functions -/

/-- A `C¹` global extension of `t ↦ t ^ α` from `[a / 2, ∞)` to `ℝ`, linear on `(-∞, a / 2]`. -/
private def rpowExt (a α t : ℝ) : ℝ :=
  if t ≤ a / 2 then (a / 2) ^ α + α * (a / 2) ^ (α - 1) * (t - a / 2) else t ^ α

private lemma hasDerivAt_rpowExt {a : ℝ} (ha : 0 < a) (α t : ℝ) :
    HasDerivAt (rpowExt a α) (α * max t (a / 2) ^ (α - 1)) t := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hlin : ∀ s : ℝ, HasDerivAt
      (fun x ↦ (a / 2) ^ α + α * (a / 2) ^ (α - 1) * (x - a / 2))
      (α * (a / 2) ^ (α - 1)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ x - a / 2) 1 s := (hasDerivAt_id s).sub_const (a / 2)
    simpa only [mul_one] using (h1.const_mul (α * (a / 2) ^ (α - 1))).const_add ((a / 2) ^ α)
  rcases lt_trichotomy t (a / 2) with hlt | rfl | hgt
  · rw [max_eq_right hlt.le]
    refine (hlin t).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt] with x hx
    simp only [rpowExt, ite_eq_left_iff, not_le]
    intro hcontra; linarith
  · rw [max_self]
    have hleft : HasDerivWithinAt (rpowExt a α) (α * (a / 2) ^ (α - 1)) (Iic (a / 2)) (a / 2) := by
      refine (hlin (a / 2)).hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
      · simp only [rpowExt]; split_ifs with h
        · rfl
        · exact absurd hx h
      · simp only [rpowExt, le_refl, ↓reduceIte]
    have hright : HasDerivWithinAt (rpowExt a α) (α * (a / 2) ^ (α - 1)) (Ici (a / 2)) (a / 2) := by
      have hr : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * (a / 2) ^ (α - 1)) (a / 2) :=
        Real.hasDerivAt_rpow_const (Or.inl ha2.ne')
      refine hr.hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
      · simp only [rpowExt]; split_ifs with h
        · have heq : x = a / 2 := le_antisymm h hx
          rw [heq, sub_self, mul_zero, add_zero]
        · rfl
      · simp only [rpowExt, le_refl, ↓reduceIte, sub_self, mul_zero, add_zero]
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · rw [max_eq_left hgt.le]
    have hr : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * t ^ (α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ha2.trans hgt).ne')
    refine hr.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with x hx
    simp only [rpowExt]; split_ifs with h
    · linarith
    · rfl

private lemma contDiff_rpowExt {a : ℝ} (ha : 0 < a) (α : ℝ) :
    ContDiff ℝ 1 (rpowExt a α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_rpowExt ha α t).differentiableAt, ?_⟩
  have hderiv : deriv (rpowExt a α) = fun t ↦ α * max t (a / 2) ^ (α - 1) := by
    ext t
    exact (hasDerivAt_rpowExt ha α t).deriv
  rw [hderiv]
  refine continuous_const.mul (Continuous.rpow_const (continuous_id.max continuous_const) ?_)
  intro t
  exact Or.inl (lt_of_lt_of_le (half_pos ha) (le_max_right t (a / 2))).ne'

private lemma rpow_le_max_of_mem_Icc {a b t : ℝ} (ha : 0 < a) (hlo : a ≤ t) (hhi : t ≤ b)
    (α : ℝ) : t ^ α ≤ max (a ^ α) (b ^ α) := by
  rcases le_total 0 α with hα | hα
  · exact (Real.rpow_le_rpow (ha.le.trans hlo) hhi hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hlo hα).trans (le_max_left _ _)

private theorem exists_w1p_rpow_of_bounds_aux {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} (hΩ : μ (Ω : Set E) ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {u : W1p μ Ω (ENNReal.ofReal p)}
    (hu_lo : ∀ᵐ x ∂μ.restrict (Ω : Set E), a ≤ W1p.value u x)
    (hu_hi : ∀ᵐ x ∂μ.restrict (Ω : Set E), W1p.value u x ≤ b)
    (α : ℝ) :
    ∃ w : W1p μ Ω (ENNReal.ofReal p),
      (∀ᵐ x ∂μ.restrict (Ω : Set E), W1p.value w x = W1p.value u x ^ α) ∧
      (∀ᵐ x ∂μ.restrict (Ω : Set E),
        W1p.gradient w x = (α * W1p.value u x ^ (α - 1)) • W1p.gradient u x) := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb0 : 0 < b := ha.trans_le hab
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  have hu_abs : ∀ᵐ x ∂μ.restrict (Ω : Set E), |W1p.value u x| ≤ b := by
    filter_upwards [hu_lo, hu_hi] with x hlo hhi
    rw [abs_of_pos (ha.trans_le hlo)]
    exact hhi
  have hweak := W1p.hasWeakFDerivOn_comp_of_ae_abs_le (p := q) ENNReal.ofReal_ne_top
    (contDiff_rpowExt ha α) hu_abs
  have hval_ae : (fun x ↦ rpowExt a α (W1p.value u x)) =ᵐ[μ.restrict (Ω : Set E)]
      fun x ↦ W1p.value u x ^ α := by
    filter_upwards [hu_lo] with x hlo
    simp only [rpowExt]; split_ifs with h
    · linarith
    · rfl
  have hgrad_ae : (fun x ↦ deriv (rpowExt a α) (W1p.value u x) • W1p.gradient u x) =ᵐ[
      μ.restrict (Ω : Set E)]
      fun x ↦ (α * W1p.value u x ^ (α - 1)) • W1p.gradient u x := by
    filter_upwards [hu_lo] with x hlo
    rw [(hasDerivAt_rpowExt ha α (W1p.value u x)).deriv,
      max_eq_left (by linarith : a / 2 ≤ W1p.value u x)]
  have hval_meas : AEStronglyMeasurable (fun x ↦ W1p.value u x ^ α) (μ.restrict (Ω : Set E)) :=
    ((Lp.aestronglyMeasurable (W1p.value u)).aemeasurable.pow_const α).aestronglyMeasurable
  have hval_mem : MemLp (fun x ↦ W1p.value u x ^ α) q (μ.restrict (Ω : Set E)) := by
    rw [← integrable_norm_rpow_iff hval_meas (ENNReal.ofReal_ne_zero_iff.2 hp0)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    have hbound : 0 ≤ max (a ^ α) (b ^ α) :=
      le_trans (Real.rpow_nonneg hb0.le α) (le_max_right _ _)
    refine (integrable_const (max (a ^ α) (b ^ α) ^ p)).mono'
      ((hval_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable) ?_
    filter_upwards [hu_lo, hu_hi] with x hlo hhi
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (ha.le.trans hlo) α)]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (ha.le.trans hlo) α)
      (rpow_le_max_of_mem_Icc ha hlo hhi α) hp0.le
  have hpow_meas : AEStronglyMeasurable (fun x ↦ W1p.value u x ^ (α - 1))
      (μ.restrict (Ω : Set E)) :=
    ((Lp.aestronglyMeasurable (W1p.value u)).aemeasurable.pow_const (α - 1)).aestronglyMeasurable
  have hgrad_meas : AEStronglyMeasurable
      (fun x ↦ (α * W1p.value u x ^ (α - 1)) • W1p.gradient u x) (μ.restrict (Ω : Set E)) :=
    (aestronglyMeasurable_const.mul hpow_meas).smul (Lp.aestronglyMeasurable (W1p.gradient u))
  set Cg : ℝ := |α| * max (a ^ (α - 1)) (b ^ (α - 1))
  have hgrad_mem : MemLp (fun x ↦ (α * W1p.value u x ^ (α - 1)) • W1p.gradient u x) q
      (μ.restrict (Ω : Set E)) := by
    refine ((Lp.memLp (W1p.gradient u)).norm.const_mul Cg).mono' hgrad_meas ?_
    filter_upwards [hu_lo, hu_hi] with x hlo hhi
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (ha.le.trans hlo) _)]
    have hmul : |α| * W1p.value u x ^ (α - 1) ≤ Cg :=
      mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc ha hlo hhi (α - 1)) (abs_nonneg α)
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  have hweak' : HasWeakFDerivOn μ Ω (hval_mem.toLp _)
      (fun x ↦ innerSL ℝ (hgrad_mem.toLp _ x)) := by
    refine (hweak.congr_ae (hval_ae.trans hval_mem.coeFn_toLp.symm)).congr_ae_deriv ?_
    filter_upwards [hgrad_ae, hgrad_mem.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  refine ⟨W1p.mk (hval_mem.toLp _) (hgrad_mem.toLp _) hweak', ?_, ?_⟩
  · rw [W1p.value_mk]
    exact hval_mem.coeFn_toLp
  · rw [W1p.gradient_mk]
    exact hgrad_mem.coeFn_toLp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_pow {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) (x : E) :
    ∇ (fun y ↦ ψ y ^ m) x = ((m : ℝ) * ψ x ^ (m - 1)) • ∇ ψ x := by
  have hd : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ.differentiable (by decide) x).hasFDerivAt
  have hpow : HasFDerivAt (fun y ↦ ψ y ^ m) (((m : ℝ) * ψ x ^ (m - 1)) • fderiv ℝ ψ x) x := by
    simpa only [nsmul_eq_mul] using hd.pow m
  simp only [_root_.gradient, hpow.fderiv, map_smul]

private theorem exists_w1p0_pow_mul_rpow_aux {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} (hΩ : μ (Ω : Set E) ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {u : W1p μ Ω (ENNReal.ofReal p)}
    (hu_lo : ∀ᵐ x ∂μ.restrict (Ω : Set E), a ≤ W1p.value u x)
    (hu_hi : ∀ᵐ x ∂μ.restrict (Ω : Set E), W1p.value u x ≤ b)
    (m : ℕ) (hm : 1 ≤ m) (β : ℝ)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) (hts : tsupport ψ ⊆ (Ω : Set E)) :
    ∃ φ : W1p μ Ω (ENNReal.ofReal p),
      φ ∈ w1p0Submodule μ Ω (ENNReal.ofReal p) ∧
      (∀ᵐ x ∂μ.restrict (Ω : Set E), W1p.value φ x = ψ x ^ m * W1p.value u x ^ β) ∧
      (∀ᵐ x ∂μ.restrict (Ω : Set E),
        W1p.gradient φ x =
          (β * ψ x ^ m * W1p.value u x ^ (β - 1)) • W1p.gradient u x +
          ((m : ℝ) * ψ x ^ (m - 1) * W1p.value u x ^ β) • ∇ ψ x) := by
  obtain ⟨w, hw_val, hw_grad⟩ := exists_w1p_rpow_of_bounds_aux hp hΩ ha hab hu_lo hu_hi β
  set η : E → ℝ := fun x ↦ ψ x ^ m
  have hη : ContDiff ℝ ∞ η := hψ.pow m
  have hm0 : m ≠ 0 := by omega
  have hη_cpt : HasCompactSupport η := hcpt.comp_left (g := fun t : ℝ ↦ t ^ m) (zero_pow hm0)
  have hη_ts : tsupport η ⊆ (Ω : Set E) :=
    (tsupport_comp_subset (g := fun t : ℝ ↦ t ^ m) (zero_pow hm0) ψ).trans hts
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by decide)
  obtain ⟨M, hM, hηM, hgradM⟩ := ContDiff.exists_abs_le_and_norm_gradient_le hη1 hη_cpt
  set φ : W1p μ Ω (ENNReal.ofReal p) :=
    W1p.contDiffSMul η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgradM x) w
  refine ⟨φ, W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofReal_ne_top hη hM
    (fun x _ ↦ hηM x) (fun x _ ↦ hgradM x) hη_cpt hη_ts w, ?_, ?_⟩
  · filter_upwards [W1p.value_contDiffSMul_ae hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgradM x) w,
      hw_val] with x hx hwx
    rw [hx, hwx, smul_eq_mul]
  · filter_upwards [W1p.gradient_contDiffSMul_ae hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgradM x) w,
      hw_val, hw_grad] with x hx hwx hgx
    rw [hx, hwx, hgx, gradient_pow hψ m x, smul_smul, smul_smul]
    congr 1
    · congr 1; ring
    · congr 1; ring

/-! ### Master power Caccioppoli inequality -/

/-- Pointwise Young inequality for the cross term in the power Caccioppoli estimate. -/
private lemma pointwise_young_caccioppoli {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : p ≤ (m : ℝ))
    {β s t G D : ℝ} (hβ : β ≠ 0) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 1 ≤ t)
    (hG : 0 ≤ G) (hD : 0 ≤ D) :
    (m : ℝ) * s ^ (m - 1) * t ^ β * G ^ (p - 1) * D ≤
      (|β| / 2) * (s ^ m * (t ^ (β - 1) * G ^ p)) +
        (2 / |β|) ^ (p - 1) * (m : ℝ) ^ p * (D ^ p * t ^ (β + p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hb : 0 < |β| := abs_pos.2 hβ
  have ht0 : 0 < t := by linarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := hp.trans_le hm
    exact_mod_cast this.le
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have hm2 : 2 ≤ m := by
      have hlt : (1 : ℝ) < (m : ℝ) := hp.trans_le hm
      have : 1 < m := by exact_mod_cast hlt
      omega
    rw [zero_pow (by omega : m - 1 ≠ 0)]
    simp only [mul_zero, zero_mul]
    positivity
  · set p' : ℝ := p / (p - 1)
    have hp'_gt1 : 1 < p' := by
      rw [one_lt_div hp1]
      linarith
    have hconj : p'.HolderConjugate p := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp'_gt1, ?_⟩
      simp only [p']
      field_simp [hp0.ne', hp1.ne']
      ring
    set A : ℝ := (|β| / 2) ^ ((p - 1) / p) * s ^ ((m : ℝ) * (p - 1) / p) *
      t ^ ((β - 1) * (p - 1) / p) * G ^ (p - 1)
    set B : ℝ := (2 / |β|) ^ ((p - 1) / p) * (m : ℝ) * t ^ ((β + p - 1) / p) * D
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hAB_le : (m : ℝ) * s ^ (m - 1) * t ^ β * G ^ (p - 1) * D ≤ A * B := by
      have hcoef : (|β| / 2) ^ ((p - 1) / p) * (2 / |β|) ^ ((p - 1) / p) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have : (|β| / 2) * (2 / |β|) = 1 := by field_simp [hb.ne']
        rw [this, Real.one_rpow]
      have ht_exp : t ^ ((β - 1) * (p - 1) / p) * t ^ ((β + p - 1) / p) = t ^ β := by
        rw [← Real.rpow_add ht0]
        congr 1
        field_simp [hp0.ne']
        ring
      have hs_le : s ^ (m - 1) ≤ s ^ ((m : ℝ) * (p - 1) / p) := by
        rw [← Real.rpow_natCast s (m - 1), Nat.cast_sub hm1, Nat.cast_one]
        refine Real.rpow_le_rpow_of_exponent_ge hs_pos hs1 ?_
        have : (m : ℝ) * (p - 1) ≤ ((m : ℝ) - 1) * p := by nlinarith
        exact (div_le_iff₀ hp0).2 this
      have hAB_eq : A * B =
          (m : ℝ) * s ^ ((m : ℝ) * (p - 1) / p) * t ^ β * G ^ (p - 1) * D := by
        calc A * B
            = ((|β| / 2) ^ ((p - 1) / p) * (2 / |β|) ^ ((p - 1) / p)) * (m : ℝ) *
                s ^ ((m : ℝ) * (p - 1) / p) *
                (t ^ ((β - 1) * (p - 1) / p) * t ^ ((β + p - 1) / p)) * G ^ (p - 1) * D := by
                  ring
          _ = (m : ℝ) * s ^ ((m : ℝ) * (p - 1) / p) * t ^ β * G ^ (p - 1) * D := by
                rw [hcoef, ht_exp, one_mul]
      rw [hAB_eq]
      gcongr
    have hAp' : A ^ p' = (|β| / 2) * (s ^ m * (t ^ (β - 1) * G ^ p)) := by
      have e1 : ((p - 1) / p) * p' = 1 := by simp only [p']; field_simp [hp0.ne', hp1.ne']
      have e2 : ((m : ℝ) * (p - 1) / p) * p' = (m : ℝ) := by
        simp only [p']; field_simp [hp0.ne', hp1.ne']
      have e3 : ((β - 1) * (p - 1) / p) * p' = β - 1 := by
        simp only [p']; field_simp [hp0.ne', hp1.ne']
      have e4 : (p - 1) * p' = p := by simp only [p']; field_simp [hp1.ne']
      simp only [A]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), e1, Real.rpow_one,
        ← Real.rpow_mul hs0, e2, Real.rpow_natCast,
        ← Real.rpow_mul ht0.le, e3,
        ← Real.rpow_mul hG, e4]
      ring
    have hBp : B ^ p = (2 / |β|) ^ (p - 1) * (m : ℝ) ^ p * (D ^ p * t ^ (β + p - 1)) := by
      have e1 : ((p - 1) / p) * p = p - 1 := div_mul_cancel₀ _ hp0.ne'
      have e2 : ((β + p - 1) / p) * p = β + p - 1 := div_mul_cancel₀ _ hp0.ne'
      simp only [B]
      rw [Real.mul_rpow (by positivity) hD,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), e1,
        ← Real.rpow_mul ht0.le, e2]
      ring
    have hyoung := Real.young_inequality_of_nonneg hA hB hconj
    calc (m : ℝ) * s ^ (m - 1) * t ^ β * G ^ (p - 1) * D
        ≤ A * B := hAB_le
      _ ≤ A ^ p' / p' + B ^ p / p := hyoung
      _ ≤ A ^ p' + B ^ p :=
          add_le_add (div_le_self (Real.rpow_nonneg hA _) hp'_gt1.le)
            (div_le_self (Real.rpow_nonneg hB _) hp.le)
      _ = (|β| / 2) * (s ^ m * (t ^ (β - 1) * G ^ p)) +
            (2 / |β|) ^ (p - 1) * (m : ℝ) ^ p * (D ^ p * t ^ (β + p - 1)) := by
          rw [hAp', hBp]

omit [FiniteDimensional ℝ E] in
private lemma integrable_norm_grad_rpow {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens E} (u : W1p μ Ω (ENNReal.ofReal p)) :
    Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ p) (μ.restrict (Ω : Set E)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := (Lp.memLp (W1p.gradient u)).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hp0.le] at h

omit [FiniteDimensional ℝ E] in
private lemma integrable_cacc_T₁ {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {u : W1p μ Ω (ENNReal.ofReal p)} {M_u : ℝ}
    (hu_lo : ∀ᵐ x ∂μ.restrict (Ω : Set E), 1 ≤ W1p.value u x)
    (hu_hi : ∀ᵐ x ∂μ.restrict (Ω : Set E), W1p.value u x ≤ M_u)
    {ψ : E → ℝ} (hψ : Continuous ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1) (m : ℕ) (γ : ℝ) :
    Integrable (fun x ↦ ψ x ^ m * (W1p.value u x ^ γ * ‖W1p.gradient u x‖ ^ p))
      (μ.restrict (Ω : Set E)) := by
  have hgp := integrable_norm_grad_rpow hp u
  have hmeas : AEStronglyMeasurable (fun x ↦ ψ x ^ m * W1p.value u x ^ γ)
      (μ.restrict (Ω : Set E)) :=
    (hψ.pow m).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (W1p.value u)).aemeasurable.pow_const γ).aestronglyMeasurable
  have heq : (fun x ↦ ψ x ^ m * (W1p.value u x ^ γ * ‖W1p.gradient u x‖ ^ p)) =
      fun x ↦ (ψ x ^ m * W1p.value u x ^ γ) * ‖W1p.gradient u x‖ ^ p := by ext x; ring
  rw [heq]
  refine Integrable.bdd_mul hgp hmeas (c := max ((1 : ℝ) ^ γ) (M_u ^ γ)) ?_
  filter_upwards [hu_lo, hu_hi] with x hlo hhi
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hψ0 x) m)
    (Real.rpow_nonneg (by linarith) _))]
  calc ψ x ^ m * W1p.value u x ^ γ
      ≤ 1 * max ((1 : ℝ) ^ γ) (M_u ^ γ) :=
        mul_le_mul (pow_le_one₀ (hψ0 x) (hψ1 x))
          (rpow_le_max_of_mem_Icc zero_lt_one hlo hhi γ)
          (Real.rpow_nonneg (by linarith) _) zero_le_one
    _ = max ((1 : ℝ) ^ γ) (M_u ^ γ) := one_mul _

private lemma integrable_cacc_T₂ {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} (hΩ : μ (Ω : Set E) ≠ ⊤)
    {u : W1p μ Ω (ENNReal.ofReal p)} {M_u : ℝ}
    (hu_lo : ∀ᵐ x ∂μ.restrict (Ω : Set E), 1 ≤ W1p.value u x)
    (hu_hi : ∀ᵐ x ∂μ.restrict (Ω : Set E), W1p.value u x ≤ M_u)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    {Mψ : ℝ} (hgradψ : ∀ x, ‖∇ ψ x‖ ≤ Mψ) (m : ℕ) (β : ℝ) :
    Integrable (fun x ↦ ψ x ^ (m - 1) * W1p.value u x ^ β *
        ⟪pLaplaceVec p (W1p.gradient u x), ∇ ψ x⟫_ℝ) (μ.restrict (Ω : Set E)) := by
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  have hgp := integrable_norm_grad_rpow hp u
  have hgψ_cont : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv (by decide))
  have hmeas : AEStronglyMeasurable (fun x ↦ ψ x ^ (m - 1) * W1p.value u x ^ β *
      ⟪pLaplaceVec p (W1p.gradient u x), ∇ ψ x⟫_ℝ) (μ.restrict (Ω : Set E)) :=
    ((hψ.continuous.pow (m - 1)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (W1p.value u)).aemeasurable.pow_const β).aestronglyMeasurable).mul
      (((continuous_pLaplaceVec hp).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.gradient u))).inner hgψ_cont.aestronglyMeasurable)
  set C₂ : ℝ := max ((1 : ℝ) ^ β) (M_u ^ β) * Mψ
  refine (((integrable_const (1 : ℝ)).add hgp).const_mul C₂).mono' hmeas ?_
  filter_upwards [hu_lo, hu_hi] with x hlo hhi
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (hψ0 x) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hpow_le : ‖W1p.gradient u x‖ ^ (p - 1) ≤ 1 + ‖W1p.gradient u x‖ ^ p := by
    rcases le_or_gt ‖W1p.gradient u x‖ 1 with hle | hgt
    · calc ‖W1p.gradient u x‖ ^ (p - 1)
          ≤ 1 ^ (p - 1) := Real.rpow_le_rpow (norm_nonneg _) hle (by linarith)
        _ = 1 := Real.one_rpow _
        _ ≤ 1 + ‖W1p.gradient u x‖ ^ p := le_add_of_nonneg_right (by positivity)
    · calc ‖W1p.gradient u x‖ ^ (p - 1)
          ≤ ‖W1p.gradient u x‖ ^ p := Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
        _ ≤ 1 + ‖W1p.gradient u x‖ ^ p := le_add_of_nonneg_left zero_le_one
  have h1 : ψ x ^ (m - 1) * W1p.value u x ^ β ≤ max ((1 : ℝ) ^ β) (M_u ^ β) := by
    calc ψ x ^ (m - 1) * W1p.value u x ^ β
        ≤ 1 * max ((1 : ℝ) ^ β) (M_u ^ β) :=
          mul_le_mul (pow_le_one₀ (hψ0 x) (hψ1 x))
            (rpow_le_max_of_mem_Icc zero_lt_one hlo hhi β)
            (Real.rpow_nonneg (by linarith) _) zero_le_one
      _ = max ((1 : ℝ) ^ β) (M_u ^ β) := one_mul _
  calc ψ x ^ (m - 1) * W1p.value u x ^ β * |⟪pLaplaceVec p (W1p.gradient u x), ∇ ψ x⟫_ℝ|
      ≤ max ((1 : ℝ) ^ β) (M_u ^ β) * (‖W1p.gradient u x‖ ^ (p - 1) * ‖∇ ψ x‖) :=
        mul_le_mul h1 (abs_inner_pLaplaceVec_le hp _ _) (abs_nonneg _) (by positivity)
    _ ≤ max ((1 : ℝ) ^ β) (M_u ^ β) * ((1 + ‖W1p.gradient u x‖ ^ p) * Mψ) := by
        gcongr
        exact hgradψ x
    _ = C₂ * (1 + ‖W1p.gradient u x‖ ^ p) := by ring

private theorem pLaplace_power_caccioppoli_aux {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} (hΩ : μ (Ω : Set E) ≠ ⊤)
    {g : E → ℝ}
    (hg_meas : AEStronglyMeasurable g (μ.restrict (Ω : Set E)))
    (hg_bdd : ∀ᵐ x ∂μ.restrict (Ω : Set E), |g x| ≤ 1)
    {u : W1p μ Ω (ENNReal.ofReal p)} {M_u : ℝ} (hMu : 1 ≤ M_u)
    (hu_lo : ∀ᵐ x ∂μ.restrict (Ω : Set E), 1 ≤ W1p.value u x)
    (hu_hi : ∀ᵐ x ∂μ.restrict (Ω : Set E), W1p.value u x ≤ M_u)
    (hpde : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set E), ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
      ∫ x in (Ω : Set E), g x * φ x ∂μ)
    {m : ℕ} (hm : p ≤ (m : ℝ)) {β : ℝ} (hβ : β ≠ 0)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hcpt : HasCompactSupport ψ) (hts : tsupport ψ ⊆ (Ω : Set E)) :
    ∫ x in (Ω : Set E),
        ψ x ^ m * (W1p.value u x ^ (β - 1) * ‖W1p.gradient u x‖ ^ p) ∂μ ≤
      (2 / |β|) * (∫ x in (Ω : Set E), ψ x ^ m * W1p.value u x ^ (β + p - 1) ∂μ) +
      (2 * (m : ℝ) / |β|) ^ p * (∫ x in (Ω : Set E),
        ‖∇ ψ x‖ ^ p * W1p.value u x ^ (β + p - 1) ∂μ) := by
  set ν := μ.restrict (Ω : Set E)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hΩ
  have hp0 : 0 < p := by linarith
  have hb : 0 < |β| := abs_pos.2 hβ
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := hp.trans_le hm
    exact_mod_cast this.le
  obtain ⟨φ, hφ_mem, hφ_val, hφ_grad⟩ :=
    exists_w1p0_pow_mul_rpow_aux hp hΩ zero_lt_one hMu hu_lo hu_hi m hm1 β hψ hcpt hts
  have hweq := pLaplace_weakEq_of_mem_w1p0_aux hp hΩ hg_meas hg_bdd hpde hφ_mem
  obtain ⟨Mψ, _, _, hgradψ_bdd⟩ :=
    ContDiff.exists_abs_le_and_norm_gradient_le (hψ.of_le (by decide)) hcpt
  set T₁ : E → ℝ := fun x ↦ ψ x ^ m * (W1p.value u x ^ (β - 1) * ‖W1p.gradient u x‖ ^ p)
  set T₂ : E → ℝ := fun x ↦ ψ x ^ (m - 1) * W1p.value u x ^ β *
    ⟪pLaplaceVec p (W1p.gradient u x), ∇ ψ x⟫_ℝ
  set T₃ : E → ℝ := fun x ↦ g x * (ψ x ^ m * W1p.value u x ^ β)
  set R₁ : E → ℝ := fun x ↦ ψ x ^ m * W1p.value u x ^ (β + p - 1)
  set R₂ : E → ℝ := fun x ↦ ‖∇ ψ x‖ ^ p * W1p.value u x ^ (β + p - 1)
  have hu_meas := Lp.aestronglyMeasurable (W1p.value u)
  have hgψ_cont : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv (by decide))
  have hT₁_int : Integrable T₁ ν :=
    integrable_cacc_T₁ hp hu_lo hu_hi hψ.continuous hψ0 hψ1 m (β - 1)
  have hT₂_int : Integrable T₂ ν :=
    integrable_cacc_T₂ hp hΩ hu_lo hu_hi hψ hψ0 hψ1 hgradψ_bdd m β
  have hT₃_int : Integrable T₃ ν := by
    have hT₃_meas : AEStronglyMeasurable T₃ ν :=
      hg_meas.mul ((hψ.continuous.pow m).aestronglyMeasurable.mul
        (hu_meas.aemeasurable.pow_const β).aestronglyMeasurable)
    refine (integrable_const (max ((1 : ℝ) ^ β) (M_u ^ β))).mono' hT₃_meas ?_
    filter_upwards [hg_bdd, hu_lo, hu_hi] with x hgx hlo hhi
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (hψ0 x) m)
      (Real.rpow_nonneg (by linarith) _))]
    have hu_nn : 0 ≤ W1p.value u x ^ β := Real.rpow_nonneg (by linarith) β
    calc |g x| * (ψ x ^ m * W1p.value u x ^ β)
        ≤ 1 * (1 * max ((1 : ℝ) ^ β) (M_u ^ β)) :=
          mul_le_mul hgx
            (mul_le_mul (pow_le_one₀ (hψ0 x) (hψ1 x))
              (rpow_le_max_of_mem_Icc zero_lt_one hlo hhi β) hu_nn zero_le_one)
            (mul_nonneg (pow_nonneg (hψ0 x) m) hu_nn) zero_le_one
      _ = max ((1 : ℝ) ^ β) (M_u ^ β) := by ring
  have hR₁_int : Integrable R₁ ν := by
    have hR₁_meas : AEStronglyMeasurable R₁ ν :=
      (hψ.continuous.pow m).aestronglyMeasurable.mul
        (hu_meas.aemeasurable.pow_const (β + p - 1)).aestronglyMeasurable
    refine (integrable_const (max ((1 : ℝ) ^ (β + p - 1)) (M_u ^ (β + p - 1)))).mono'
      hR₁_meas ?_
    filter_upwards [hu_lo, hu_hi] with x hlo hhi
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hψ0 x) m)
      (Real.rpow_nonneg (by linarith) _))]
    calc ψ x ^ m * W1p.value u x ^ (β + p - 1)
        ≤ 1 * max ((1 : ℝ) ^ (β + p - 1)) (M_u ^ (β + p - 1)) := by
          gcongr
          · exact pow_le_one₀ (hψ0 x) (hψ1 x)
          · exact rpow_le_max_of_mem_Icc zero_lt_one hlo hhi (β + p - 1)
      _ = max ((1 : ℝ) ^ (β + p - 1)) (M_u ^ (β + p - 1)) := one_mul _
  have hR₂_int : Integrable R₂ ν := by
    have hR₂_meas : AEStronglyMeasurable R₂ ν :=
      (hgψ_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable.mul
        (hu_meas.aemeasurable.pow_const (β + p - 1)).aestronglyMeasurable
    refine (integrable_const
      (Mψ ^ p * max ((1 : ℝ) ^ (β + p - 1)) (M_u ^ (β + p - 1)))).mono' hR₂_meas ?_
    filter_upwards [hu_lo, hu_hi] with x hlo hhi
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (by linarith) _))]
    gcongr
    · exact hgradψ_bdd x
    · exact rpow_le_max_of_mem_Icc zero_lt_one hlo hhi (β + p - 1)
  have hlhs_eq : ∫ x, ⟪pLaplaceVec p (W1p.gradient u x), W1p.gradient φ x⟫_ℝ ∂ν =
      β * ∫ x, T₁ x ∂ν + (m : ℝ) * ∫ x, T₂ x ∂ν := by
    have hae : (fun x ↦ ⟪pLaplaceVec p (W1p.gradient u x), W1p.gradient φ x⟫_ℝ) =ᵐ[ν]
        fun x ↦ β * T₁ x + (m : ℝ) * T₂ x := by
      filter_upwards [hφ_grad] with x hx
      rw [hx, inner_add_right, inner_smul_right, inner_smul_right, inner_pLaplaceVec_self hp]
      simp only [T₁, T₂]; ring
    rw [integral_congr_ae hae, integral_add (hT₁_int.const_mul β) (hT₂_int.const_mul (m : ℝ)),
      integral_const_mul, integral_const_mul]
  have hrhs_eq : ∫ x, g x * W1p.value φ x ∂ν = ∫ x, T₃ x ∂ν :=
    integral_congr_ae (hφ_val.mono fun x hx ↦ by simp only [T₃, hx])
  have hid : β * ∫ x, T₁ x ∂ν = ∫ x, T₃ x ∂ν - (m : ℝ) * ∫ x, T₂ x ∂ν := by
    linarith [hweq, hlhs_eq, hrhs_eq]
  have hT₁_nonneg : 0 ≤ ∫ x, T₁ x ∂ν :=
    integral_nonneg_of_ae (hu_lo.mono fun x hlo ↦
      mul_nonneg (pow_nonneg (hψ0 x) m)
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (norm_nonneg _) _)))
  have habs_le : |β| * ∫ x, T₁ x ∂ν ≤
      ∫ x, |T₃ x| ∂ν + ∫ x, (m : ℝ) * |T₂ x| ∂ν := by
    have h1 : |β| * ∫ x, T₁ x ∂ν = |β * ∫ x, T₁ x ∂ν| := by
      rw [abs_mul, abs_of_nonneg hT₁_nonneg]
    rw [h1, hid]
    calc |∫ x, T₃ x ∂ν - (m : ℝ) * ∫ x, T₂ x ∂ν|
        ≤ |∫ x, T₃ x ∂ν| + |(m : ℝ) * ∫ x, T₂ x ∂ν| := abs_sub _ _
      _ = |∫ x, T₃ x ∂ν| + (m : ℝ) * |∫ x, T₂ x ∂ν| := by
          rw [abs_mul (m : ℝ), abs_of_nonneg (a := (m : ℝ)) (Nat.cast_nonneg m)]
      _ ≤ ∫ x, |T₃ x| ∂ν + (m : ℝ) * ∫ x, |T₂ x| ∂ν := by
          gcongr
          · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm T₃
          · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm T₂
      _ = ∫ x, |T₃ x| ∂ν + ∫ x, (m : ℝ) * |T₂ x| ∂ν := by rw [integral_const_mul]
  have hT₃_le : ∫ x, |T₃ x| ∂ν ≤ ∫ x, R₁ x ∂ν := by
    refine integral_mono_ae hT₃_int.abs hR₁_int ?_
    filter_upwards [hg_bdd, hu_lo] with x hgx hlo
    simp only [T₃, R₁]
    have hu_nn : 0 ≤ W1p.value u x ^ β := Real.rpow_nonneg (by linarith) β
    rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (hψ0 x) m) hu_nn)]
    calc |g x| * (ψ x ^ m * W1p.value u x ^ β)
        ≤ 1 * (ψ x ^ m * W1p.value u x ^ (β + p - 1)) :=
          mul_le_mul hgx
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlo (by linarith))
              (pow_nonneg (hψ0 x) m))
            (mul_nonneg (pow_nonneg (hψ0 x) m) hu_nn) zero_le_one
      _ = ψ x ^ m * W1p.value u x ^ (β + p - 1) := one_mul _
  have hT₂_le : ∫ x, (m : ℝ) * |T₂ x| ∂ν ≤
      (|β| / 2) * ∫ x, T₁ x ∂ν +
        (2 / |β|) ^ (p - 1) * (m : ℝ) ^ p * ∫ x, R₂ x ∂ν := by
    have hint_rhs : Integrable (fun x ↦ (|β| / 2) * T₁ x +
        (2 / |β|) ^ (p - 1) * (m : ℝ) ^ p * R₂ x) ν :=
      (hT₁_int.const_mul _).add (hR₂_int.const_mul _)
    calc ∫ x, (m : ℝ) * |T₂ x| ∂ν
        ≤ ∫ x, ((|β| / 2) * T₁ x + (2 / |β|) ^ (p - 1) * (m : ℝ) ^ p * R₂ x) ∂ν := by
          refine integral_mono_ae (hT₂_int.abs.const_mul _) hint_rhs ?_
          filter_upwards [hu_lo] with x hlo
          have hstep : (m : ℝ) * |T₂ x| ≤
              (m : ℝ) * ψ x ^ (m - 1) * W1p.value u x ^ β *
                ‖W1p.gradient u x‖ ^ (p - 1) * ‖∇ ψ x‖ := by
            simp only [T₂]
            have hcoef_nn : 0 ≤ ψ x ^ (m - 1) * W1p.value u x ^ β :=
              mul_nonneg (pow_nonneg (hψ0 x) _) (Real.rpow_nonneg (by linarith) _)
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (hψ0 x) _),
              abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
            have hcs := abs_inner_pLaplaceVec_le hp (W1p.gradient u x) (∇ ψ x)
            calc (m : ℝ) * (ψ x ^ (m - 1) * W1p.value u x ^ β *
                  |⟪pLaplaceVec p (W1p.gradient u x), ∇ ψ x⟫_ℝ|)
                ≤ (m : ℝ) * (ψ x ^ (m - 1) * W1p.value u x ^ β *
                  (‖W1p.gradient u x‖ ^ (p - 1) * ‖∇ ψ x‖)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hcoef_nn)
                      (Nat.cast_nonneg m)
              _ = (m : ℝ) * ψ x ^ (m - 1) * W1p.value u x ^ β *
                  ‖W1p.gradient u x‖ ^ (p - 1) * ‖∇ ψ x‖ := by ring
          exact hstep.trans (pointwise_young_caccioppoli hp hm hβ (hψ0 x) (hψ1 x) hlo
            (norm_nonneg _) (norm_nonneg _))
      _ = (|β| / 2) * ∫ x, T₁ x ∂ν +
            (2 / |β|) ^ (p - 1) * (m : ℝ) ^ p * ∫ x, R₂ x ∂ν := by
          rw [integral_add (hT₁_int.const_mul _) (hR₂_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hhalf : (|β| / 2) * ∫ x, T₁ x ∂ν ≤
      ∫ x, R₁ x ∂ν + (2 / |β|) ^ (p - 1) * (m : ℝ) ^ p * ∫ x, R₂ x ∂ν := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf (div_nonneg zero_le_two hb.le)
  have hlhs_simp : (2 / |β|) * ((|β| / 2) * ∫ x, T₁ x ∂ν) = ∫ x, T₁ x ∂ν := by
    field_simp [hb.ne']
  have hcoef_simp : (2 / |β|) * ((2 / |β|) ^ (p - 1) * (m : ℝ) ^ p) =
      (2 * (m : ℝ) / |β|) ^ p := by
    have h1 : (2 / |β|) * (2 / |β|) ^ (p - 1) = (2 / |β|) ^ p := by
      calc (2 / |β|) * (2 / |β|) ^ (p - 1)
          = (2 / |β|) ^ (1 : ℝ) * (2 / |β|) ^ (p - 1) := by rw [Real.rpow_one]
        _ = (2 / |β|) ^ (1 + (p - 1)) := (Real.rpow_add (by positivity) _ _).symm
        _ = (2 / |β|) ^ p := by congr 1; ring
    calc (2 / |β|) * ((2 / |β|) ^ (p - 1) * (m : ℝ) ^ p)
        = (2 / |β|) * (2 / |β|) ^ (p - 1) * (m : ℝ) ^ p := by ring
      _ = (2 / |β|) ^ p * (m : ℝ) ^ p := by rw [h1]
      _ = ((2 / |β|) * (m : ℝ)) ^ p := (Real.mul_rpow (by positivity) (Nat.cast_nonneg m)).symm
      _ = (2 * (m : ℝ) / |β|) ^ p := by congr 1; ring
  rw [hlhs_simp, mul_add, ← mul_assoc, hcoef_simp] at hmul
  exact hmul

end GenericSpace

/-! ### Public Euclidean-space theorems -/

/-- The weak `p`-Laplace equation with bounded right-hand side extends by continuity from smooth
compactly supported test functions `𝓓(Ω, ℝ)` to all `w ∈ W^{1,p}_0(Ω)`. -/
theorem pLaplace_weakEq_of_mem_w1p0 {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    {M_f : ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |f x| ≤ M_f)
    {u : W1p volume Ω (ENNReal.ofReal p)}
    (hpde : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x * φ x)
    {w : W1p volume Ω (ENNReal.ofReal p)} (hw : w ∈ w1p0Submodule volume Ω (ENNReal.ofReal p)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ⟪pLaplaceVec p (W1p.gradient u x), W1p.gradient w x⟫_ℝ =
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x * W1p.value w x :=
  pLaplace_weakEq_of_mem_w1p0_aux hp hΩ hf_meas hf_bdd hpde hw

/-- For any real exponent `α : ℝ` and any `u ∈ W^{1,p}(Ω)` bounded between `0 < a ≤ b` a.e. on
a finite-measure domain `Ω`, `u^α` belongs to `W^{1,p}(Ω)` with weak gradient `α u^{α - 1} ∇u`. -/
theorem exists_w1p_rpow_of_bounds {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {u : W1p volume Ω (ENNReal.ofReal p)}
    (hu_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a ≤ W1p.value u x)
    (hu_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), W1p.value u x ≤ b)
    (α : ℝ) :
    ∃ w : W1p volume Ω (ENNReal.ofReal p),
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        W1p.value w x = W1p.value u x ^ α) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        W1p.gradient w x = (α * W1p.value u x ^ (α - 1)) • W1p.gradient u x) :=
  exists_w1p_rpow_of_bounds_aux hp hΩ ha hab hu_lo hu_hi α

/-- Multiplying a bounded positive Sobolev power `u^β` by `ψ^m` (`m ≥ 1`, `ψ ∈ C_c^∞(Ω)`)
yields a test function in `W^{1,p}_0(Ω)` with the expected value and weak gradient. -/
theorem exists_w1p0_pow_mul_rpow {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {u : W1p volume Ω (ENNReal.ofReal p)}
    (hu_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a ≤ W1p.value u x)
    (hu_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), W1p.value u x ≤ b)
    (m : ℕ) (hm : 1 ≤ m) (β : ℝ)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ φ : W1p volume Ω (ENNReal.ofReal p),
      φ ∈ w1p0Submodule volume Ω (ENNReal.ofReal p) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        W1p.value φ x = ψ x ^ m * W1p.value u x ^ β) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        W1p.gradient φ x =
          (β * ψ x ^ m * W1p.value u x ^ (β - 1)) • W1p.gradient u x +
          ((m : ℝ) * ψ x ^ (m - 1) * W1p.value u x ^ β) • ∇ ψ x) :=
  exists_w1p0_pow_mul_rpow_aux hp hΩ ha hab hu_lo hu_hi m hm β hψ hcpt hts

/-- **Master power Caccioppoli inequality** for normalized weak solutions `u ∈ W^{1,p}(Ω)` of
`-Δ_p u = g` with `1 ≤ u ≤ M_u` and `|g| ≤ 1` a.e., valid for every nonzero exponent `β : ℝ`
and cutoff exponent `m ≥ p`. -/
theorem pLaplace_power_caccioppoli {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |g x| ≤ 1)
    {u : W1p volume Ω (ENNReal.ofReal p)} {M_u : ℝ} (hMu : 1 ≤ M_u)
    (hu_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 1 ≤ W1p.value u x)
    (hu_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), W1p.value u x ≤ M_u)
    (hpde : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), g x * φ x)
    {m : ℕ} (hm : p ≤ (m : ℝ)) {β : ℝ} (hβ : β ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hcpt : HasCompactSupport ψ) (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ψ x ^ m * (W1p.value u x ^ (β - 1) * ‖W1p.gradient u x‖ ^ p) ≤
      (2 / |β|) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ψ x ^ m * W1p.value u x ^ (β + p - 1)) +
      (2 * (m : ℝ) / |β|) ^ p * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ‖∇ ψ x‖ ^ p * W1p.value u x ^ (β + p - 1)) :=
  pLaplace_power_caccioppoli_aux hp hΩ hg_meas hg_bdd hMu hu_lo hu_hi hpde hm hβ hψ hψ0 hψ1
    hcpt hts

/-! ### Logarithmic BMO bound and John–Nirenberg crossover -/

private lemma gradient_eq_zero_of_not_mem_tsupport {N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ tsupport ψ) : ∇ ψ x = 0 := by
  have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have hfd : fderiv ℝ ψ x = 0 := by
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  simp only [_root_.gradient, hfd, map_zero]

private lemma volume_real_closedBall_div_ball {N : ℕ} [NeZero N] (y : EuclideanSpace ℝ (Fin N))
    {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall y (3 * r / 2)) = (3 / 2 : ℝ) ^ N * volume.real (ball y r) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  rw [Measure.real, Measure.real,
    Measure.addHaar_closedBall volume y (by linarith : 0 ≤ 3 * r / 2),
    Measure.addHaar_ball volume y hr.le, hfin,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  have hpow : (3 * r / 2) ^ N = (3 / 2 : ℝ) ^ N * r ^ N := by
    rw [← mul_pow]; congr 1; ring
  rw [hpow, mul_assoc]

/-- **Logarithmic BMO estimate**: for normalized weak solutions `u ∈ W^{1,p}(Ω)` of
`-Δ_p u = g` with `1 ≤ u ≤ M_u` and `|g| ≤ 1` a.e., the mean oscillation of `log u` on every
ball `B(y, r)` with `0 < r ≤ 1` and `B(y, 2r) ⊆ Ω` is bounded by a constant depending only
on `N` and `p`. -/
theorem pLaplace_log_bmo_on_ball {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ M : ℝ≥0, ∀ [Fact (1 ≤ ENNReal.ofReal p)]
      {Ω : Opens (EuclideanSpace ℝ (Fin N))}, volume (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤ →
      ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ},
      AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |g x| ≤ 1) →
      ∀ {u : W1p volume Ω (ENNReal.ofReal p)} {M_u : ℝ}, 1 ≤ M_u →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 1 ≤ W1p.value u x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), W1p.value u x ≤ M_u) →
      (∀ φ : 𝓓(Ω, ℝ),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), g x * φ x) →
      ∀ {y : EuclideanSpace ℝ (Fin N)} {r : ℝ}, 0 < r → r ≤ 1 →
        ball y (2 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
        ⨍⁻ x in ball y r,
          ‖Real.log (W1p.value u x) - ⨍ z in ball y r, Real.log (W1p.value u z)‖ₑ ≤ M := by
  obtain ⟨c_cut, hc_cut, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin N))
  set m : ℕ := Nat.ceil p
  have hm : p ≤ (m : ℝ) := Nat.le_ceil p
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set C₁ : ℝ := (2 / (p - 1) + (2 * (m : ℝ) / (p - 1)) ^ p * (2 * c_cut) ^ p) *
    (3 / 2 : ℝ) ^ N
  have hC₁ : 0 ≤ C₁ := by positivity
  set M_real : ℝ := 2 ^ (N + 1) * C₁ ^ p⁻¹
  refine ⟨M_real.toNNReal, ?_⟩
  intro _ Ω hΩ g hg_meas hg_bdd u M_u hMu hu_lo hu_hi hpde y r hr hr1 h2r
  have hBrΩ : ball y r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (ball_subset_ball (by linarith)).trans h2r
  have hCBΩ : closedBall y (3 * r / 2) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (closedBall_subset_ball (by linarith)).trans h2r
  obtain ⟨ψ, hψ, hψ_range, hψ_one, hψ_ts, hψ_grad, _⟩ :=
    hcut y hr.le (by linarith : r < 3 * r / 2)
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ (hψ_range (mem_range_self x)).1
  have hψ1 : ∀ x, ψ x ≤ 1 := fun x ↦ (hψ_range (mem_range_self x)).2
  have hcpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (3 * r / 2))
      ((subset_tsupport ψ).trans hψ_ts)
  have hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) := hψ_ts.trans hCBΩ
  have hβ : (1 - p : ℝ) ≠ 0 := by linarith
  have hcacc := pLaplace_power_caccioppoli hp hΩ hg_meas hg_bdd hMu hu_lo hu_hi hpde hm hβ
    hψ hψ0 hψ1 hcpt hts
  have habs_β : |1 - p| = p - 1 := by rw [abs_of_neg (by linarith)]; ring
  have hβ_sub : (1 - p) - 1 = -p := by ring
  have hβ_add : (1 - p) + p - 1 = 0 := by ring
  rw [habs_β, hβ_sub, hβ_add] at hcacc
  simp only [Real.rpow_zero, mul_one] at hcacc
  have hΩ_lhs_int : Integrable (fun x ↦ ψ x ^ m * (W1p.value u x ^ (-p) * ‖W1p.gradient u x‖ ^ p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    integrable_cacc_T₁ hp hu_lo hu_hi hψ.continuous hψ0 hψ1 m (-p)
  have hball_le_lhs : ∫ x in ball y r, (‖W1p.gradient u x‖ / W1p.value u x) ^ p ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ψ x ^ m * (W1p.value u x ^ (-p) * ‖W1p.gradient u x‖ ^ p) := by
    have hsub_le := setIntegral_mono_set hΩ_lhs_int
      (hu_lo.mono fun x hlo ↦ mul_nonneg (pow_nonneg (hψ0 x) m)
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (norm_nonneg _) _)))
      (Filter.Eventually.of_forall hBrΩ)
    refine le_trans ?_ hsub_le
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBrΩ hu_lo,
      ae_restrict_mem measurableSet_ball] with x hlo hx
    have hψx : ψ x = 1 := hψ_one (ball_subset_closedBall hx)
    rw [hψx, one_pow, one_mul, Real.div_rpow (norm_nonneg _) (by linarith),
      Real.rpow_neg (by linarith), div_eq_inv_mul]
  have hm0 : m ≠ 0 := by
    have : (1 : ℝ) < (m : ℝ) := hp.trans_le hm
    exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ)).ne'
  have hrhs1_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ψ x ^ m ≤
      volume.real (closedBall y (3 * r / 2)) := by
    have h1a : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ψ x ^ m = ∫ x, ψ x ^ m :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hts h)), zero_pow hm0]
    have h1b : ∫ x in closedBall y (3 * r / 2), ψ x ^ m = ∫ x, ψ x ^ m :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hψ_ts h)), zero_pow hm0]
    rw [h1a, ← h1b]
    have hψm_int : IntegrableOn (fun x ↦ ψ x ^ m) (closedBall y (3 * r / 2)) volume :=
      (hψ.continuous.pow m).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    calc ∫ x in closedBall y (3 * r / 2), ψ x ^ m
        ≤ ∫ _ in closedBall y (3 * r / 2), (1 : ℝ) :=
          setIntegral_mono_on hψm_int (integrableOn_const measure_closedBall_lt_top.ne)
            measurableSet_closedBall fun x _ ↦ pow_le_one₀ (hψ0 x) (hψ1 x)
      _ = volume.real (closedBall y (3 * r / 2)) := by simp
  have hrhs2_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖∇ ψ x‖ ^ p ≤
      (2 * c_cut) ^ p * r ^ (-p) * volume.real (closedBall y (3 * r / 2)) := by
    have hgψ_cont : Continuous (∇ ψ) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ.continuous_fderiv (by decide))
    have h2a : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖∇ ψ x‖ ^ p = ∫ x, ‖∇ ψ x‖ ^ p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [gradient_eq_zero_of_not_mem_tsupport (fun h ↦ hx (hts h)), norm_zero,
          Real.zero_rpow hp0.ne']
    have h2b : ∫ x in closedBall y (3 * r / 2), ‖∇ ψ x‖ ^ p = ∫ x, ‖∇ ψ x‖ ^ p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [gradient_eq_zero_of_not_mem_tsupport (fun h ↦ hx (hψ_ts h)), norm_zero,
          Real.zero_rpow hp0.ne']
    rw [h2a, ← h2b]
    have hbound : ∀ x, ‖∇ ψ x‖ ^ p ≤ (2 * c_cut) ^ p * r ^ (-p) := fun x ↦ by
      have hgx : ‖∇ ψ x‖ ≤ 2 * c_cut / r := by
        have := hψ_grad x
        have hgap : 3 * r / 2 - r = r / 2 := by ring
        rw [hgap, div_div_eq_mul_div, mul_comm c_cut 2] at this
        exact this
      calc ‖∇ ψ x‖ ^ p
          ≤ (2 * c_cut / r) ^ p := Real.rpow_le_rpow (norm_nonneg _) hgx hp0.le
        _ = (2 * c_cut) ^ p * r ^ (-p) := by
            rw [Real.div_rpow (by positivity) hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]
    have hint_g : IntegrableOn (fun x ↦ ‖∇ ψ x‖ ^ p) (closedBall y (3 * r / 2)) volume :=
      (hgψ_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    calc ∫ x in closedBall y (3 * r / 2), ‖∇ ψ x‖ ^ p
        ≤ ∫ _ in closedBall y (3 * r / 2), ((2 * c_cut) ^ p * r ^ (-p)) :=
          setIntegral_mono_on hint_g (integrableOn_const measure_closedBall_lt_top.ne)
            measurableSet_closedBall fun x _ ↦ hbound x
      _ = (2 * c_cut) ^ p * r ^ (-p) * volume.real (closedBall y (3 * r / 2)) := by
          simp [mul_comm]
  have h1_le_rp : (1 : ℝ) ≤ r ^ (-p) := by
    rw [Real.rpow_neg hr.le, one_le_inv₀ (Real.rpow_pos_of_pos hr p)]
    exact Real.rpow_le_one hr.le hr1 hp0.le
  have hgrad_p_int_bound : ∫ x in ball y r, (‖W1p.gradient u x‖ / W1p.value u x) ^ p ≤
      C₁ * r ^ (-p) * volume.real (ball y r) := by
    calc ∫ x in ball y r, (‖W1p.gradient u x‖ / W1p.value u x) ^ p
        ≤ (2 / (p - 1)) * volume.real (closedBall y (3 * r / 2)) +
            (2 * (m : ℝ) / (p - 1)) ^ p *
              ((2 * c_cut) ^ p * r ^ (-p) * volume.real (closedBall y (3 * r / 2))) := by
          refine hball_le_lhs.trans (hcacc.trans ?_)
          gcongr
      _ ≤ (2 / (p - 1)) * (r ^ (-p) * volume.real (closedBall y (3 * r / 2))) +
            (2 * (m : ℝ) / (p - 1)) ^ p *
              ((2 * c_cut) ^ p * r ^ (-p) * volume.real (closedBall y (3 * r / 2))) := by
          gcongr
          exact le_mul_of_one_le_left ENNReal.toReal_nonneg h1_le_rp
      _ = ((2 / (p - 1)) + (2 * (m : ℝ) / (p - 1)) ^ p * (2 * c_cut) ^ p) *
            r ^ (-p) * volume.real (closedBall y (3 * r / 2)) := by ring
      _ = C₁ * r ^ (-p) * volume.real (ball y r) := by
          rw [volume_real_closedBall_div_ball y hr]
          simp only [C₁]; ring
  obtain ⟨w, hw_val, hw_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_log ENNReal.ofReal_ne_top zero_lt_one hu_lo
  have hw_val_B : W1p.value w =ᵐ[volume.restrict (ball y r)]
      fun x ↦ Real.log (W1p.value u x) :=
    ae_restrict_of_ae_restrict_of_subset hBrΩ hw_val
  have hw_grad_B : ∀ᵐ x ∂volume.restrict (ball y r),
      ‖W1p.gradient w x‖ = ‖W1p.gradient u x‖ / W1p.value u x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBrΩ hw_grad,
      ae_restrict_of_ae_restrict_of_subset hBrΩ hu_lo] with x hgx hlo
    rw [hgx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_eq_div]
  have hvol_pos : 0 < volume.real (ball y r) :=
    ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  have havg_p : ⨍ x in ball y r, ‖W1p.gradient w x‖ ^ p ≤ C₁ * r ^ (-p) := by
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol_pos]
    calc ∫ x in ball y r, ‖W1p.gradient w x‖ ^ p
        = ∫ x in ball y r, (‖W1p.gradient u x‖ / W1p.value u x) ^ p :=
          integral_congr_ae (hw_grad_B.mono fun x hx ↦ by dsimp only; rw [hx])
      _ ≤ C₁ * r ^ (-p) * volume.real (ball y r) := hgrad_p_int_bound
      _ = volume.real (ball y r) * (C₁ * r ^ (-p)) := mul_comm _ _
  have havg_1_rpow : (⨍ x in ball y r, ‖W1p.gradient w x‖) ^ p ≤
      ⨍ x in ball y r, ‖W1p.gradient w x‖ ^ p := by
    have : IsFiniteMeasure (volume.restrict (ball y r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have : NeZero (volume.restrict (ball y r)) :=
      ⟨by simp [(measure_ball_pos volume y hr).ne']⟩
    have hw_memB : MemLp (W1p.gradient w) (ENNReal.ofReal p) (volume.restrict (ball y r)) :=
      (Lp.memLp (W1p.gradient w)).mono_measure (Measure.restrict_mono hBrΩ le_rfl)
    have hint1 : Integrable (fun x ↦ ‖W1p.gradient w x‖) (volume.restrict (ball y r)) :=
      (hw_memB.integrable Fact.out).norm
    have hintp : Integrable (fun x ↦ ‖W1p.gradient w x‖ ^ p) (volume.restrict (ball y r)) := by
      have h := hw_memB.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hp0)
        ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp0.le] at h
    exact (convexOn_rpow hp.le).map_average_le_of_monotoneOn_Ici
      (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hp0.le)
      (Filter.Eventually.of_forall fun x ↦ norm_nonneg _) hint1 hintp
  have havg_1_le : ⨍ x in ball y r, ‖W1p.gradient w x‖ ≤ C₁ ^ p⁻¹ * r⁻¹ := by
    have hnn : 0 ≤ ⨍ x in ball y r, ‖W1p.gradient w x‖ := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn p)
      (havg_1_rpow.trans havg_p) (inv_nonneg.2 hp0.le)
    rw [← Real.rpow_mul hnn, mul_inv_cancel₀ hp0.ne', Real.rpow_one,
      Real.mul_rpow hC₁ (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hr.le, neg_mul, mul_inv_cancel₀ hp0.ne', Real.rpow_neg_one] at hpow
    exact hpow
  have hpw := W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset hBrΩ w
  rw [finrank_euclideanSpace_fin] at hpw
  have havg_osc : ⨍ x in ball y r, |Real.log (W1p.value u x) -
      ⨍ z in ball y r, Real.log (W1p.value u z)| ≤ M_real := by
    have hmean_eq : ⨍ z in ball y r, W1p.value w z = ⨍ z in ball y r, Real.log (W1p.value u z) :=
      average_congr hw_val_B
    have hint_eq : ∫ x in ball y r, |Real.log (W1p.value u x) -
        ⨍ z in ball y r, Real.log (W1p.value u z)| =
        ∫ x in ball y r, |W1p.value w x - ⨍ z in ball y r, W1p.value w z| := by
      rw [hmean_eq]
      exact integral_congr_ae (hw_val_B.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [setAverage_eq, smul_eq_mul, hint_eq]
    calc (volume.real (ball y r))⁻¹ *
          ∫ x in ball y r, |W1p.value w x - ⨍ z in ball y r, W1p.value w z|
        ≤ (volume.real (ball y r))⁻¹ *
          (2 ^ (N + 1) * r * ∫ x in ball y r, ‖W1p.gradient w x‖) :=
            mul_le_mul_of_nonneg_left hpw (inv_nonneg.2 hvol_pos.le)
      _ = 2 ^ (N + 1) * r * ⨍ x in ball y r, ‖W1p.gradient w x‖ := by
          rw [setAverage_eq, smul_eq_mul]; ring
      _ ≤ 2 ^ (N + 1) * r * (C₁ ^ p⁻¹ * r⁻¹) := by gcongr
      _ = M_real := by simp only [M_real]; field_simp [hr.ne']
  have hlog_int : IntegrableOn (fun x ↦ Real.log (W1p.value u x) -
      ⨍ z in ball y r, Real.log (W1p.value u z)) (ball y r) volume :=
    (W1p.integrableOn_log_value ENNReal.ofReal_ne_top zero_lt_one hu_lo hBrΩ
      measure_ball_lt_top.ne).sub (integrableOn_const measure_ball_lt_top.ne)
  rw [setLAverage_enorm_eq_ofReal_setAverage_norm hlog_int]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using havg_osc)

/-- **John–Nirenberg crossover estimate** for normalized weak solutions `u ∈ W^{1,p}(B_{7/8})`
of `-Δ_p u = g` with `1 ≤ u ≤ M_u` and `|g| ≤ 1` a.e.: there exist `0 < p₀ < p` and `K > 0`
depending only on `N` and `p` such that `(⨍ u^{p₀})(⨍ u^{-p₀}) ≤ K` on the inner ball
`B(0, 1 / (8 √N))`. -/
theorem pLaplace_crossover_on_ball {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ p₀ K : ℝ, 0 < p₀ ∧ p₀ < p ∧ 0 < K ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        {g : EuclideanSpace ℝ (Fin N) → ℝ},
        AEStronglyMeasurable g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8))) →
        (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)), |g x| ≤ 1) →
        ∀ {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩
            (ENNReal.ofReal p)} {M_u : ℝ}, 1 ≤ M_u →
        (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)), 1 ≤ W1p.value u x) →
        (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8)), W1p.value u x ≤ M_u) →
        (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), isOpen_ball⟩, ℝ),
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8),
            ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (7 / 8), g x * φ x) →
        (⨍ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / (8 * √(N : ℝ))),
            W1p.value u x ^ p₀) *
          (⨍ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / (8 * √(N : ℝ))),
            W1p.value u x ^ (-p₀)) ≤ K := by
  obtain ⟨M, hBMO⟩ := pLaplace_log_bmo_on_ball (N := N) hp
  obtain ⟨A, hA, C, hJN⟩ :=
    TauCeti.exists_setLIntegral_exp_mul_mul_setLIntegral_exp_neg_mul_ball_le (ι := Fin N)
  set p₀ : ℝ := min (A / ((M : ℝ) + 1)) (p / 2)
  set K : ℝ := max (C : ℝ) 1
  have hp₀_pos : 0 < p₀ := lt_min (by positivity) (by linarith)
  have hp₀_lt : p₀ < p := (min_le_right _ _).trans_lt (by linarith)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨p₀, K, hp₀_pos, hp₀_lt, hK_pos, ?_⟩
  intro _ g hg_meas hg_bdd u M_u hMu hu_lo hu_hi hpde
  let Ω : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 (7 / 8), isOpen_ball⟩
  have hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤ := measure_ball_lt_top.ne
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Real.log (W1p.value u x)
  have hf_int : IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 4)) volume :=
    W1p.integrableOn_log_value (Omega := Ω) ENNReal.ofReal_ne_top zero_lt_one hu_lo
      (ball_subset_ball (by norm_num)) measure_ball_lt_top.ne
  have hM : ∀ y s, ball y s ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 4) →
      ⨍⁻ x in ball y s, ‖f x - ⨍ z in ball y s, f z‖ₑ ≤ M := by
    intro y s hsub
    rcases le_or_gt s 0 with hs | hs
    · simp [ball_eq_empty.2 hs]
    have hsd : s + dist y 0 ≤ 1 / 4 := (ball_subset_ball_iff hs).1 hsub
    have hs1 : s ≤ 1 := by linarith [dist_nonneg (x := y) (y := 0)]
    have h2s : ball y (2 * s) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
      ball_subset_ball' (by linarith [dist_nonneg (x := y) (y := 0)])
    exact hBMO (Ω := Ω) hΩ hg_meas hg_bdd hMu hu_lo hu_hi hpde hs hs1 h2s
  have hσ : |p₀| * (M : ℝ) ≤ A := by
    rw [abs_of_pos hp₀_pos]
    calc p₀ * (M : ℝ)
        ≤ (A / ((M : ℝ) + 1)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (NNReal.coe_nonneg M)
      _ = A * ((M : ℝ) / ((M : ℝ) + 1)) := by ring
      _ ≤ A * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 (by linarith)
      _ = A := mul_one A
  have hJ := hJN hf_int hM hσ
  have hrad : (1 / 4 : ℝ) / (2 * √(Fintype.card (Fin N) : ℝ)) = 1 / (8 * √(N : ℝ)) := by
    rw [Fintype.card_fin]
    ring
  rw [hrad] at hJ
  have hN1 : (1 : ℝ) ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N)
  have hBΩ : ball (0 : EuclideanSpace ℝ (Fin N)) (1 / (8 * √(N : ℝ))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    refine ball_subset_ball ?_
    have : 1 / (8 * √(N : ℝ)) ≤ 1 / 8 := by
      gcongr
      linarith
    linarith
  have hpos : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (1 / (8 * √(N : ℝ)))),
      0 < W1p.value u x :=
    (ae_restrict_of_ae_restrict_of_subset hBΩ hu_lo).mono fun x hx ↦ by linarith
  have hexp (q : ℝ) :
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / (8 * √(N : ℝ))),
          ENNReal.ofReal (W1p.value u x ^ q) =
        ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / (8 * √(N : ℝ))),
          ENNReal.ofReal (Real.exp (q * f x)) :=
    lintegral_congr_ae (hpos.mono fun x hx ↦ by
      dsimp only [f]
      rw [Real.rpow_def_of_pos hx, mul_comm])
  have hleC : (⨍ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / (8 * √(N : ℝ))),
        W1p.value u x ^ p₀) *
      (⨍ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / (8 * √(N : ℝ))),
        W1p.value u x ^ (-p₀)) ≤ (C : ℝ) := by
    refine TauCeti.setAverage_mul_setAverage_le_of_setLIntegral_mul_le
      (hpos.mono fun x hx ↦ Real.rpow_nonneg hx.le p₀)
      (hpos.mono fun x hx ↦ Real.rpow_nonneg hx.le (-p₀)) ?_
    rw [hexp p₀, hexp (-p₀)]
    simpa only [neg_mul] using hJ
  exact hleC.trans (le_max_left _ _)

end PaperLib.NonlinearPotentialPDE
