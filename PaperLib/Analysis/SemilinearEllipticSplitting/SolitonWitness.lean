module

public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundState.Defs
public import PaperLib.Analysis.SemilinearEllipticSplitting.ProfileSplitting
public import PaperLib.Analysis.Sobolev.CoordRegularity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Explicit One-Dimensional Cubic Soliton and Monotone Potential Witnesses

Under standard Lean axioms, analytical base-case witnesses for the whole-space autonomous
nonlinear Schrödinger
ground-state theory, Pohozaev virial identity, Esteban--Lions monotonicity nonexistence, and
Benci--Cerami profile splitting on $\mathbb{R}^N$.

## Main declarations

* `TauCeti.sechSolitonRad`, `TauCeti.sechSoliton`, `TauCeti.fixedFreqSechSoliton`: explicit 1D
  focusing cubic soliton $w(x) = \sqrt{2} / \cosh(x_0)$ and its frequency-rescaled family
  $w_\lambda = \sqrt{\lambda}\,D_{\sqrt{\lambda}} w$, with $C^2$ regularity, strict monotonicity,
  exact Yukawa limits, exact $L^2$/$H^1$/$L^4$ integrals, autonomous weak PDE, $C^1 \cap H^2$
  regularity, Pohozaev identity, and receding/stationary Benci--Cerami decompositions.
* `TauCeti.zero_pohozaev_eq`, `TauCeti.arctan_potential_properties_dim1`,
  `TauCeti.not_isWeakSchrodingerSol_arctan_dim1`: Pohozaev $v = 0$ base case and 1D Esteban--Lions
  nonexistence base case for $V(x) = \arctan(x_0)$.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric PaperLib Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Coordinate bridge between `ℝ^[1]` and `ℝ` -/

section CoordBridge

private def coord0Equiv : ℝ^[1] ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_coord0Equiv : MeasurePreserving coord0Equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma integral_eucl1_eq (f : ℝ → ℝ) : (∫ x : ℝ^[1], f (x 0)) = ∫ t : ℝ, f t :=
  measurePreserving_coord0Equiv.integral_comp coord0Equiv.measurableEmbedding f

private lemma integrable_eucl1_iff (f : ℝ → ℝ) :
    Integrable (fun x : ℝ^[1] ↦ f (x 0)) volume ↔ Integrable f volume :=
  measurePreserving_coord0Equiv.integrable_comp_emb coord0Equiv.measurableEmbedding

private lemma memLp_eucl1_of {f : ℝ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p volume) :
    MemLp (fun x : ℝ^[1] ↦ f (x 0)) p volume :=
  hf.comp_measurePreserving measurePreserving_coord0Equiv

private lemma memLp_of_eucl1 {f : ℝ → ℝ} {p : ℝ≥0∞}
    (hf : MemLp (fun x : ℝ^[1] ↦ f (x 0)) p volume) : MemLp f p volume :=
  (hf.comp_measurePreserving measurePreserving_coord0Equiv.symm).ae_eq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma norm_eucl1 (x : ℝ^[1]) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma inner_eucl1 (x y : ℝ^[1]) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private lemma hasDerivAt_comp_coord0 {f : ℝ → ℝ} {f' : ℝ} {x : ℝ^[1]}
    (hf : HasDerivAt f f' (x 0)) :
    HasFDerivAt (fun y : ℝ^[1] ↦ f (y 0))
      (f' • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : ℝ^[1] →L[ℝ] ℝ)) x := by
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ f' ∘L
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : ℝ^[1] →L[ℝ] ℝ) =
      f' • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : ℝ^[1] →L[ℝ] ℝ) := by
    ext v; simp [mul_comm]
  exact hclm ▸ hf.hasFDerivAt.comp x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : ℝ^[1] →L[ℝ] ℝ).hasFDerivAt

private lemma fderiv_comp_coord0 {f : ℝ → ℝ} {f' : ℝ} {x : ℝ^[1]}
    (hf : HasDerivAt f f' (x 0)) (v : ℝ^[1]) :
    fderiv ℝ (fun y : ℝ^[1] ↦ f (y 0)) x v = f' * v 0 := by
  rw [(hasDerivAt_comp_coord0 hf).fderiv]; simp

private lemma gradient_comp_coord0 {f : ℝ → ℝ} {f' : ℝ} {x : ℝ^[1]}
    (hf : HasDerivAt f f' (x 0)) :
    ∇ (fun y : ℝ^[1] ↦ f (y 0)) x = PiLp.single 2 (0 : Fin 1) f' := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  have hclm : f' • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : ℝ^[1] →L[ℝ] ℝ) =
      innerSL ℝ (PiLp.single 2 (0 : Fin 1) f') := by ext v; simp [inner_eucl1]
  exact hclm ▸ hasDerivAt_comp_coord0 hf

private lemma hasLineDerivAt_comp_coord0 {f : ℝ → ℝ} {f' : ℝ} {x : ℝ^[1]}
    (hf : HasDerivAt f f' (x 0)) :
    HasLineDerivAt ℝ (fun y : ℝ^[1] ↦ f (y 0)) f' x (PiLp.single 2 (0 : Fin 1) 1) := by
  simpa using (hasDerivAt_comp_coord0 hf).hasLineDerivAt (PiLp.single 2 (0 : Fin 1) 1)

private lemma memLp_smul_const_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} {f : α → ℝ}
    (hf : MemLp f p μ) (v : E) : MemLp (fun x ↦ f x • v) p μ :=
  (hf.norm.const_mul ‖v‖).mono' (hf.aestronglyMeasurable.smul_const v) (Eventually.of_forall fun x ↦
    by rw [norm_smul, mul_comm])

private lemma integrable_mul_of_bdd {a b : ℝ → ℝ} {C : ℝ} (ha : Continuous a)
    (hb : Integrable b volume) (hC : ∀ t : ℝ, |a t| ≤ C) :
    Integrable (fun t : ℝ ↦ a t * b t) volume :=
  (hb.norm.const_mul C).mono' (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC t) (abs_nonneg _))

private lemma integrable_even_of_hasDerivAt_tendsto {g g' : ℝ → ℝ} {l : ℝ}
    (hd : ∀ r : ℝ, HasDerivAt g (g' r) r) (hnn : ∀ r : ℝ, 0 ≤ g' r)
    (heven : ∀ r : ℝ, g' (-r) = g' r) (htop : Tendsto g atTop (𝓝 l)) : Integrable g' volume := by
  have hIoi : IntegrableOn g' (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hd r) (fun r _ ↦ hnn r) htop
  have hIio : IntegrableOn g' (Iio 0) volume := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ)) (f := g')
    rw [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) by ext x; simp] at hmp
    exact (hmp.mpr hIoi).congr_fun (fun r _ ↦ heven r) measurableSet_Iio
  have hIic : IntegrableOn g' (Iic 0) volume := by rwa [integrableOn_Iic_iff_integrableOn_Iio]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

end CoordBridge

/-! ### Explicit 1D cubic soliton `sechSolitonRad` and `sechSoliton` -/

section SechSoliton

/-- Explicit radial profile $w_{\mathrm{rad}}(r) = \sqrt{2} / \cosh r$ of the one-dimensional
focusing cubic soliton. -/
def sechSolitonRad (r : ℝ) : ℝ := √2 / Real.cosh r

/-- Definitional formula for `TauCeti.sechSolitonRad`. -/
theorem sechSolitonRad_def (r : ℝ) : sechSolitonRad r = √2 / Real.cosh r := by rfl

/-- Value of `TauCeti.sechSolitonRad` at the origin $r = 0$. -/
@[simp] theorem sechSolitonRad_zero : sechSolitonRad 0 = √2 := by simp [sechSolitonRad_def]

/-- Evenness of `TauCeti.sechSolitonRad`. -/
theorem sechSolitonRad_neg (r : ℝ) : sechSolitonRad (-r) = sechSolitonRad r := by
  simp [sechSolitonRad_def, Real.cosh_neg]

/-- Absolute-value invariance of `TauCeti.sechSolitonRad`. -/
theorem sechSolitonRad_abs (r : ℝ) : sechSolitonRad |r| = sechSolitonRad r := by
  simp [sechSolitonRad_def, Real.cosh_abs]

/-- Strict positivity of `TauCeti.sechSolitonRad` everywhere on $\mathbb{R}$. -/
theorem sechSolitonRad_pos (r : ℝ) : 0 < sechSolitonRad r :=
  div_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.cosh_pos r)

/-- Smoothness ($C^2$) of `TauCeti.sechSolitonRad`. -/
theorem contDiff_sechSolitonRad : ContDiff ℝ 2 sechSolitonRad :=
  contDiff_const.div Real.contDiff_cosh fun r ↦ (Real.cosh_pos r).ne'

private lemma hasDerivAt_sechSolitonRad (r : ℝ) :
    HasDerivAt sechSolitonRad (-√2 * Real.sinh r / Real.cosh r ^ 2) r :=
  ((hasDerivAt_const r (√2)).div (Real.hasDerivAt_cosh r) (Real.cosh_pos r).ne').congr_deriv
    (by ring)

private lemma deriv_sechSolitonRad_eq (r : ℝ) :
    deriv sechSolitonRad r = -√2 * Real.sinh r / Real.cosh r ^ 2 :=
  (hasDerivAt_sechSolitonRad r).deriv

/-- Strict radial decrease of `TauCeti.sechSolitonRad` on $[0, \infty)$. -/
theorem strictAntiOn_sechSolitonRad : StrictAntiOn sechSolitonRad (Ici 0) := by
  intro a ha b hb hab
  rw [sechSolitonRad_def, sechSolitonRad_def]
  refine div_lt_div_of_pos_left (Real.sqrt_pos.mpr zero_lt_two) (Real.cosh_pos a) ?_
  exact strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn (fun x hx ↦ by
    rw [interior_Ici] at hx; rw [Real.deriv_cosh]; exact Real.sinh_pos_iff.mpr hx) ha hb hab

private lemma hasDerivAt_deriv_sechSolitonRad (r : ℝ) :
    HasDerivAt (deriv sechSolitonRad) (sechSolitonRad r - (sechSolitonRad r) ^ 3) r := by
  rw [show deriv sechSolitonRad = fun t ↦ -√2 * Real.sinh t / Real.cosh t ^ 2 from
    funext deriv_sechSolitonRad_eq]
  have hden : HasDerivAt (fun t ↦ Real.cosh t ^ 2) (2 * Real.cosh r * Real.sinh r) r := by
    convert (Real.hasDerivAt_cosh r).pow 2 using 1; ring
  refine (((Real.hasDerivAt_sinh r).const_mul (-√2)).div hden
    (pow_ne_zero 2 (Real.cosh_pos r).ne')).congr_deriv ?_
  rw [sechSolitonRad_def, div_pow, show √2 ^ 3 = 2 * √2 by
    calc √2 ^ 3 = √2 ^ 2 * √2 := by ring
      _ = 2 * √2 := by rw [Real.sq_sqrt zero_le_two]]
  have hcne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  field_simp [hcne]; nlinarith [Real.cosh_sq_sub_sinh_sq r]

/-- Exact second-order ODE $w_{\mathrm{rad}}''(r) = w_{\mathrm{rad}}(r) - w_{\mathrm{rad}}(r)^3$
for `TauCeti.sechSolitonRad`. -/
theorem deriv_deriv_sechSolitonRad (r : ℝ) :
    deriv (deriv sechSolitonRad) r = sechSolitonRad r - (sechSolitonRad r) ^ 3 :=
  (hasDerivAt_deriv_sechSolitonRad r).deriv

private lemma tendsto_exp_neg_two_mul :
    Tendsto (fun r : ℝ ↦ Real.exp (-(2 * r))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop zero_lt_two))

private lemma exp_neg_two_mul_eq (r : ℝ) :
    Real.exp (-(2 * r)) = Real.exp (-r) / Real.exp r := by
  rw [← Real.exp_sub]; congr 1; ring

/-- Exact Yukawa scalar asymptotic limit of `TauCeti.sechSolitonRad` as $r \to +\infty$. -/
theorem tendsto_sechSolitonRad_yukawa :
    Tendsto (fun r : ℝ ↦ sechSolitonRad r * Real.exp (√1 * r) * r ^ ((((1 : ℕ) : ℝ) - 1) / 2))
      atTop (𝓝 (2 * √2)) := by
  have heq : (fun r : ℝ ↦ sechSolitonRad r * Real.exp (√1 * r) * r ^ ((((1 : ℕ) : ℝ) - 1) / 2)) =
      fun r : ℝ ↦ (2 * √2) / (1 + Real.exp (-(2 * r))) := by
    ext r; have hexp : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
    rw [show ((((1 : ℕ) : ℝ) - 1) / 2) = 0 by norm_num, Real.rpow_zero, mul_one, Real.sqrt_one,
      one_mul, sechSolitonRad_def, Real.cosh_eq, exp_neg_two_mul_eq]; field_simp [hexp]
  rw [heq]
  have h : Tendsto (fun r : ℝ ↦ (2 * √2) / (1 + Real.exp (-(2 * r))))
      atTop (𝓝 ((2 * √2) / (1 + 0))) :=
    (tendsto_const_nhds (x := (2 * √2 : ℝ))).div (tendsto_const_nhds.add tendsto_exp_neg_two_mul)
      (by norm_num : (1 : ℝ) + 0 ≠ 0)
  simpa only [add_zero, div_one] using h

/-- Exact Yukawa derivative asymptotic limit of `TauCeti.sechSolitonRad` as $r \to +\infty$. -/
theorem tendsto_deriv_sechSolitonRad_yukawa :
    Tendsto
      (fun r : ℝ ↦ deriv sechSolitonRad r * Real.exp (√1 * r) * r ^ ((((1 : ℕ) : ℝ) - 1) / 2))
      atTop (𝓝 (-(2 * √2) * √1)) := by
  have heq :
      (fun r : ℝ ↦ deriv sechSolitonRad r * Real.exp (√1 * r) * r ^ ((((1 : ℕ) : ℝ) - 1) / 2)) =
      fun r : ℝ ↦ (-(2 * √2) * (1 - Real.exp (-(2 * r)))) / (1 + Real.exp (-(2 * r))) ^ 2 := by
    ext r; have hexp : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
    rw [show ((((1 : ℕ) : ℝ) - 1) / 2) = 0 by norm_num, Real.rpow_zero, mul_one, Real.sqrt_one,
      one_mul, deriv_sechSolitonRad_eq, Real.sinh_eq, Real.cosh_eq, exp_neg_two_mul_eq]
    field_simp [hexp]
  rw [heq]
  have h : Tendsto
      (fun r : ℝ ↦ (-(2 * √2) * (1 - Real.exp (-(2 * r)))) / (1 + Real.exp (-(2 * r))) ^ 2)
      atTop (𝓝 ((-(2 * √2) * (1 - 0)) / (1 + 0) ^ 2)) :=
    ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub tendsto_exp_neg_two_mul).const_mul (-(2 * √2))).div
      ((tendsto_const_nhds (x := (1 : ℝ)) |>.add tendsto_exp_neg_two_mul).pow 2)
      (by norm_num : ((1 : ℝ) + 0) ^ 2 ≠ 0)
  simpa only [sub_zero, add_zero, one_pow, div_one, Real.sqrt_one] using h

private lemma hasDerivAt_tanh (r : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh r ^ 2) r := by
  rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r)
    (Real.cosh_pos r).ne').congr_deriv ?_
  have hcne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  field_simp [hcne]; linarith [Real.cosh_sq_sub_sinh_sq r]

private lemma continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_tanh r).continuousAt

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : Real.tanh = fun r : ℝ ↦ (1 - Real.exp (-(2 * r))) / (1 + Real.exp (-(2 * r))) := by
    ext r; have hexp : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, exp_neg_two_mul_eq]
    field_simp [hexp]
  rw [heq]
  have h : Tendsto (fun r : ℝ ↦ (1 - Real.exp (-(2 * r))) / (1 + Real.exp (-(2 * r))))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub tendsto_exp_neg_two_mul).div
      (tendsto_const_nhds.add tendsto_exp_neg_two_mul) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  simpa only [sub_zero, add_zero, div_one] using h

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) :=
  ((tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg).congr fun r ↦ by
    dsimp only [Function.comp_apply]
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]; ring

private lemma integrable_inv_cosh_sq : Integrable (fun r : ℝ ↦ 1 / Real.cosh r ^ 2) volume :=
  integrable_even_of_hasDerivAt_tendsto hasDerivAt_tanh (fun _ ↦ by positivity)
    (fun r ↦ by simp [Real.cosh_neg]) tendsto_tanh_atTop

private lemma integrable_sechSolitonRad_sq :
    Integrable (fun r : ℝ ↦ (sechSolitonRad r) ^ 2) volume := by
  have hfun : (fun r : ℝ ↦ (sechSolitonRad r) ^ 2) = fun r ↦ 2 * (1 / Real.cosh r ^ 2) := by
    ext r; rw [sechSolitonRad_def, div_pow, Real.sq_sqrt zero_le_two]; ring
  rw [hfun]; exact integrable_inv_cosh_sq.const_mul 2

private lemma integrable_deriv_sechSolitonRad_sq :
    Integrable (fun r : ℝ ↦ (deriv sechSolitonRad r) ^ 2) volume := by
  have hfun : (fun r : ℝ ↦ (deriv sechSolitonRad r) ^ 2) =
      fun r ↦ (2 * Real.tanh r ^ 2) * (1 / Real.cosh r ^ 2) := by
    ext r; rw [deriv_sechSolitonRad_eq, Real.tanh_eq_sinh_div_cosh]
    have hcne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    field_simp [hcne]; nlinarith [Real.sq_sqrt zero_le_two]
  rw [hfun]
  refine integrable_mul_of_bdd (continuous_const.mul (continuous_tanh.pow 2))
    integrable_inv_cosh_sq (C := 2) fun r ↦ ?_
  have ht : Real.tanh r ^ 2 ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one (pow_pos (Real.cosh_pos r) 2)]
    linarith [Real.cosh_sq_sub_sinh_sq r]
  rw [abs_of_nonneg (by positivity)]; linarith

/-- Exact $L^2(\mathbb{R})$ squared norm $\int_{\mathbb{R}} w_{\mathrm{rad}}(r)^2 \, dr = 4$. -/
theorem integral_sechSolitonRad_sq : (∫ r : ℝ, (sechSolitonRad r) ^ 2) = 4 := by
  have hfun : (fun r : ℝ ↦ (sechSolitonRad r) ^ 2) = fun r ↦ 2 * (1 / Real.cosh r ^ 2) := by
    ext r; rw [sechSolitonRad_def, div_pow, Real.sq_sqrt zero_le_two]; ring
  rw [hfun]
  have h := integral_of_hasDerivAt_of_tendsto (f := fun r ↦ 2 * Real.tanh r)
    (m := -2) (n := 2) (fun r ↦ (hasDerivAt_tanh r).const_mul 2)
    (integrable_inv_cosh_sq.const_mul 2)
    (by simpa using tendsto_tanh_atBot.const_mul 2)
    (by simpa using tendsto_tanh_atTop.const_mul 2)
  linarith

/-- Exact $H^1$-seminorm squared $\int_{\mathbb{R}} w_{\mathrm{rad}}'(r)^2 \, dr = \frac{4}{3}$. -/
theorem integral_deriv_sechSolitonRad_sq : (∫ r : ℝ, (deriv sechSolitonRad r) ^ 2) = 4 / 3 := by
  have hd : ∀ r : ℝ, HasDerivAt (fun t ↦ (2 / 3 : ℝ) * Real.tanh t ^ 3)
      ((deriv sechSolitonRad r) ^ 2) r := fun r ↦ by
    refine (((hasDerivAt_tanh r).pow 3).const_mul (2 / 3 : ℝ)).congr_deriv ?_
    rw [deriv_sechSolitonRad_eq, Real.tanh_eq_sinh_div_cosh]
    have hcne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    norm_num; field_simp [hcne]; nlinarith
  have h := integral_of_hasDerivAt_of_tendsto (f := fun r ↦ (2 / 3 : ℝ) * Real.tanh r ^ 3)
    (m := -(2 / 3)) (n := 2 / 3) hd integrable_deriv_sechSolitonRad_sq
    (by convert (tendsto_tanh_atBot.pow 3).const_mul (2 / 3 : ℝ) using 2; norm_num)
    (by convert (tendsto_tanh_atTop.pow 3).const_mul (2 / 3 : ℝ) using 2; norm_num)
  linarith

/-- Exact $L^4(\mathbb{R})$ integral $\int_{\mathbb{R}} |w_{\mathrm{rad}}(r)|^4 \, dr =
\frac{16}{3}$. -/
theorem integral_abs_sechSolitonRad_rpow_four :
    (∫ r : ℝ, |sechSolitonRad r| ^ (4 : ℝ)) = 16 / 3 := by
  have hfun : (fun r : ℝ ↦ |sechSolitonRad r| ^ (4 : ℝ)) =
      fun r ↦ 2 * (sechSolitonRad r) ^ 2 - 2 * (deriv sechSolitonRad r) ^ 2 := by
    ext r
    rw [abs_of_pos (sechSolitonRad_pos r), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sechSolitonRad_def, deriv_sechSolitonRad_eq, div_pow, div_pow, div_pow,
      mul_pow, neg_sq, Real.sq_sqrt zero_le_two, show √2 ^ 4 = 4 by
        calc √2 ^ 4 = (√2 ^ 2) ^ 2 := by ring
          _ = 4 := by rw [Real.sq_sqrt zero_le_two]; norm_num]
    have hcne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    field_simp [hcne]; nlinarith [Real.cosh_sq_sub_sinh_sq r]
  rw [hfun, integral_sub (integrable_sechSolitonRad_sq.const_mul 2)
    (integrable_deriv_sechSolitonRad_sq.const_mul 2), integral_const_mul, integral_const_mul,
    integral_sechSolitonRad_sq, integral_deriv_sechSolitonRad_sq]
  norm_num

private lemma memLp_sechSolitonRad_two : MemLp sechSolitonRad 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm contDiff_sechSolitonRad.continuous.aestronglyMeasurable]
  simpa only [Real.norm_eq_abs, sq_abs] using integrable_sechSolitonRad_sq

private lemma memLp_deriv_sechSolitonRad_two : MemLp (deriv sechSolitonRad) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm
    (contDiff_sechSolitonRad.continuous_deriv (by norm_num)).aestronglyMeasurable]
  simpa only [Real.norm_eq_abs, sq_abs] using integrable_deriv_sechSolitonRad_sq

private lemma memLp_sechSolitonRad_cube_two :
    MemLp (fun r : ℝ ↦ (sechSolitonRad r) ^ 3) 2 volume := by
  refine (memLp_sechSolitonRad_two.const_mul 2).mono'
    (contDiff_sechSolitonRad.continuous.pow 3).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ ?_)
  have hpos := sechSolitonRad_pos r
  have hle : sechSolitonRad r ≤ √2 := div_le_self (Real.sqrt_nonneg 2) (Real.one_le_cosh r)
  rw [Real.norm_of_nonneg (pow_nonneg hpos.le 3)]
  have hsq : sechSolitonRad r ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ hpos.le hle 2).trans_eq (Real.sq_sqrt zero_le_two)
  nlinarith

private lemma sechSoliton_coord_eq_norm (x : ℝ^[1]) :
    sechSolitonRad (x 0) = sechSolitonRad ‖x‖ := by
  rw [norm_eucl1, sechSolitonRad_abs]

private lemma contDiff_sechSoliton_eucl1 :
    ContDiff ℝ 2 (fun x : ℝ^[1] ↦ sechSolitonRad (x 0)) :=
  contDiff_sechSolitonRad.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

private lemma memLp_sechSoliton_val :
    MemLp (fun x : ℝ^[1] ↦ sechSolitonRad (x 0)) 2 (volume.restrict ⊤Ω[1]) := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using memLp_eucl1_of memLp_sechSolitonRad_two

private lemma memLp_sechSoliton_grad :
    MemLp (∇ (fun x : ℝ^[1] ↦ sechSolitonRad (x 0))) 2 (volume.restrict ⊤Ω[1]) := by
  simp only [Opens.coe_top, Measure.restrict_univ]
  have hgrad : ∇ (fun x : ℝ^[1] ↦ sechSolitonRad (x 0)) =
      fun x ↦ deriv sechSolitonRad (x 0) • PiLp.single 2 (0 : Fin 1) (1 : ℝ) := by
    ext x i; rw [gradient_comp_coord0 (hasDerivAt_sechSolitonRad (x 0))]
    simp [deriv_sechSolitonRad_eq]
  rw [hgrad]
  exact memLp_smul_const_vec (memLp_eucl1_of memLp_deriv_sechSolitonRad_two) _

private def sechSolitonW1p : H¹(⊤Ω[1]) :=
  W1p.mk (memLp_sechSoliton_val.toLp _) (memLp_sechSoliton_grad.toLp _) <| by
    have hcl := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := ⊤Ω[1])
      (contDiff_sechSoliton_eucl1.of_le one_le_two).contDiffOn
    refine (hcl.congr_ae memLp_sechSoliton_val.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [memLp_sechSoliton_grad.coeFn_toLp] with x hx; rw [hx]

/-- The explicit one-dimensional focusing cubic soliton $w \in H^1(\mathbb{R})$ with
$w(x) = \sqrt{2} / \cosh(x_0)$. -/
def sechSoliton : H₀¹(⊤Ω[1]) :=
  ⟨sechSolitonW1p, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top sechSolitonW1p⟩

/-- Almost-everywhere radial value formula $w(x) = w_{\mathrm{rad}}(\|x\|)$ for
`TauCeti.sechSoliton`. -/
theorem value_sechSoliton_ae :
    (W1p.value (sechSoliton : H¹(⊤Ω[1])) : ℝ^[1] → ℝ) =ᵐ[volume] fun x ↦ sechSolitonRad ‖x‖ := by
  have h : (W1p.value (sechSoliton : H¹(⊤Ω[1])) : ℝ^[1] → ℝ) =ᵐ[volume.restrict ⊤Ω[1]]
      fun x ↦ sechSolitonRad (x 0) := by
    change (W1p.value sechSolitonW1p : ℝ^[1] → ℝ) =ᵐ[volume.restrict ⊤Ω[1]] _
    rw [sechSolitonW1p, W1p.value_mk]; exact memLp_sechSoliton_val.coeFn_toLp
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  exact h.mono fun x hx ↦ hx.trans (sechSoliton_coord_eq_norm x)

private lemma gradient_sechSoliton_ae :
    (W1p.gradient (sechSoliton : H¹(⊤Ω[1])) : ℝ^[1] → ℝ^[1]) =ᵐ[volume]
      fun x ↦ PiLp.single 2 (0 : Fin 1) (deriv sechSolitonRad (x 0)) := by
  have h : (W1p.gradient (sechSoliton : H¹(⊤Ω[1])) : ℝ^[1] → ℝ^[1]) =ᵐ[volume.restrict ⊤Ω[1]]
      ∇ (fun x : ℝ^[1] ↦ sechSolitonRad (x 0)) := by
    change (W1p.gradient sechSolitonW1p : ℝ^[1] → ℝ^[1]) =ᵐ[volume.restrict ⊤Ω[1]] _
    rw [sechSolitonW1p, W1p.gradient_mk]; exact memLp_sechSoliton_grad.coeFn_toLp
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  exact h.mono fun x hx ↦ hx.trans (by
    rw [gradient_comp_coord0 (hasDerivAt_sechSolitonRad (x 0)), ← deriv_sechSolitonRad_eq])

private lemma value_sechSoliton_coord0_ae :
    (W1p.value (sechSoliton : H¹(⊤Ω[1])) : ℝ^[1] → ℝ) =ᵐ[volume] fun x ↦ sechSolitonRad (x 0) :=
  value_sechSoliton_ae.mono fun x hx ↦ hx.trans (sechSoliton_coord_eq_norm x).symm

/-- Exact squared $L^2$-norm $\|w\|_{L^2(\mathbb{R})}^2 = 4$ for `TauCeti.sechSoliton`. -/
theorem sechSoliton_norm_value_sq :
    ‖W1p.value (sechSoliton : H¹(⊤Ω[1]))‖ ^ 2 = 4 := by
  rw [← W1p.integral_value_sq_eq_norm_value_sq]; simp only [Opens.coe_top, setIntegral_univ]
  rw [integral_congr_ae (value_sechSoliton_coord0_ae.mono fun x hx ↦ congrArg (· ^ 2) hx),
    integral_eucl1_eq (fun r ↦ sechSolitonRad r ^ 2), integral_sechSolitonRad_sq]

/-- `TauCeti.sechSoliton` belongs to the mass sphere $S_2(\mathbb{R})$. -/
theorem sechSoliton_mem_massSphere : sechSoliton ∈ massSphere ⊤Ω[1] 2 := by
  rw [mem_massSphere_iff]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp (by rw [sechSoliton_norm_value_sq]; norm_num)

/-- `TauCeti.sechSoliton` is nonzero in $H^1(\mathbb{R})$. -/
theorem sechSoliton_ne_zero : sechSoliton ≠ 0 := by
  intro h0
  have hval : ‖W1p.value (sechSoliton : H¹(⊤Ω[1]))‖ = 2 :=
    mem_massSphere_iff.mp sechSoliton_mem_massSphere
  rw [h0, Submodule.coe_zero, W1p.value_zero, norm_zero] at hval; norm_num at hval

/-- Exact squared weak-gradient norm $\|\nabla w\|_{L^2(\mathbb{R})}^2 = \frac{4}{3}$ for
`TauCeti.sechSoliton`. -/
theorem sechSoliton_norm_gradient_sq :
    ‖W1p.gradient (sechSoliton : H¹(⊤Ω[1]))‖ ^ 2 = 4 / 3 := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  simp only [Opens.coe_top, setIntegral_univ]
  have h2 : (fun x : ℝ^[1] ↦ ‖W1p.gradient (sechSoliton : H¹(⊤Ω[1])) x‖ ^ 2) =ᵐ[volume]
      fun x ↦ deriv sechSolitonRad (x 0) ^ 2 :=
    gradient_sechSoliton_ae.mono fun x hx ↦ by
      change ‖W1p.gradient (sechSoliton : H¹(⊤Ω[1])) x‖ ^ 2 = _
      rw [hx, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae h2, integral_eucl1_eq (fun r ↦ deriv sechSolitonRad r ^ 2),
    integral_deriv_sechSolitonRad_sq]

/-- Exact $L^4$-integral $\int_{\mathbb{R}} |w|^4 \, dx = \frac{16}{3}$ for
`TauCeti.sechSoliton`. -/
theorem sechSoliton_integral_abs_rpow_four :
    (∫ x : ℝ^[1], |W1p.value (sechSoliton : H¹(⊤Ω[1])) x| ^ (4 : ℝ)) = 16 / 3 := by
  rw [integral_congr_ae (value_sechSoliton_coord0_ae.mono fun x hx ↦
    congrArg (fun s : ℝ ↦ |s| ^ (4 : ℝ)) hx),
    integral_eucl1_eq (fun r ↦ |sechSolitonRad r| ^ (4 : ℝ)),
    integral_abs_sechSolitonRad_rpow_four]

/-- Exact autonomous energy $E_\infty(w) = -\frac{2}{3}$ of `TauCeti.sechSoliton`. -/
theorem sechSoliton_autonomousEnergy : autonomousEnergy ⊤Ω[1] 4 sechSoliton = -(2 / 3) := by
  rw [autonomousEnergy_def]; simp only [Opens.coe_top, setIntegral_univ]
  rw [sechSoliton_norm_gradient_sq, sechSoliton_integral_abs_rpow_four]; norm_num

/-- Exact autonomous action $E_{1,\infty}(w) = \frac{4}{3}$ of `TauCeti.sechSoliton`. -/
theorem sechSoliton_autonomousAction : autonomousAction ⊤Ω[1] 4 1 sechSoliton = 4 / 3 := by
  rw [autonomousAction_def, sechSoliton_autonomousEnergy, sechSoliton_norm_value_sq]; norm_num

private lemma hasWeakLineDerivOn_deriv_sechSoliton :
    HasWeakLineDerivOn volume ⊤Ω[1] (fun x : ℝ^[1] ↦ deriv sechSolitonRad (x 0))
      (fun x : ℝ^[1] ↦ deriv (deriv sechSolitonRad) (x 0)) (PiLp.single 2 (0 : Fin 1) 1) := by
  have hc1 : Continuous (fun x : ℝ^[1] ↦ deriv sechSolitonRad (x 0)) :=
    (contDiff_sechSolitonRad.continuous_deriv (by norm_num)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hc2 : Continuous (fun x : ℝ^[1] ↦ deriv (deriv sechSolitonRad) (x 0)) :=
    ((contDiff_sechSolitonRad.continuous.sub (contDiff_sechSolitonRad.continuous.pow 3)).congr
      fun r ↦ (deriv_deriv_sechSolitonRad r).symm).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  refine hasWeakLineDerivOn_of_hasLineDerivAt (hc1.locallyIntegrable.locallyIntegrableOn _)
    (hc2.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ hasLineDerivAt_comp_coord0 ?_
  rw [deriv_deriv_sechSolitonRad (x 0)]; exact hasDerivAt_deriv_sechSolitonRad (x 0)

private lemma inner_eq_integral_mul_top {f g : Lp ℝ 2 (volume.restrict (⊤Ω[1] : Set ℝ^[1]))} :
    ⟪f, g⟫_ℝ = ∫ x in (⊤Ω[1] : Set ℝ^[1]), f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

private lemma sechSoliton_test_vanish (u3Lp : Lp ℝ 2 (volume.restrict (⊤Ω[1] : Set ℝ^[1])))
    (hu3 : (u3Lp : ℝ^[1] → ℝ) =ᵐ[volume] fun x ↦ (sechSolitonRad (x 0)) ^ 3) (φ : 𝓓(⊤Ω[1], ℝ)) :
    ⟪W1p.gradient (sechSoliton : H¹(⊤Ω[1])),
        W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ)⟫_ℝ +
      ⟪W1p.value (sechSoliton : H¹(⊤Ω[1])),
        W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ)⟫_ℝ -
      ⟪u3Lp, W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ)⟫_ℝ = 0 := by
  let v : H¹(⊤Ω[1]) := W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ
  have hibp := hasWeakLineDerivOn_deriv_sechSoliton.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hgrad_inner : ⟪W1p.gradient (sechSoliton : H¹(⊤Ω[1])), W1p.gradient v⟫_ℝ =
      -∫ x : ℝ^[1], φ x * deriv (deriv sechSolitonRad) (x 0) := by
    rw [W1p.inner_gradient_eq_setIntegral]; simp only [Opens.coe_top, setIntegral_univ]
    have hae : (fun x : ℝ^[1] ↦ ⟪W1p.gradient (sechSoliton : H¹(⊤Ω[1])) x,
          W1p.gradient v x⟫_ℝ) =ᵐ[volume]
        fun x ↦ lineDeriv ℝ (φ : ℝ^[1] → ℝ) x (PiLp.single 2 (0 : Fin 1) 1) •
          deriv sechSolitonRad (x 0) := by
      filter_upwards [gradient_sechSoliton_ae, W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume)
        (p := 2) φ] with x hxg hvg
      rw [hxg, hvg, inner_eucl1, PiLp.single_eq_same, smul_eq_mul, mul_comm]; congr 1
      have hdφ : HasFDerivAt (φ : ℝ^[1] → ℝ) (fderiv ℝ (φ : ℝ^[1] → ℝ) x) x :=
        (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hld : lineDeriv ℝ (φ : ℝ^[1] → ℝ) x (PiLp.single 2 (0 : Fin 1) 1) =
          ⟪∇ (φ : ℝ^[1] → ℝ) x, PiLp.single 2 (0 : Fin 1) 1⟫_ℝ := by
        rw [(hdφ.hasLineDerivAt _).lineDeriv, inner_gradient_left]
      rw [hld, inner_eucl1]; simp
    rw [integral_congr_ae hae, hibp]; simp only [smul_eq_mul]
  have hval_inner : ⟪W1p.value (sechSoliton : H¹(⊤Ω[1])), W1p.value v⟫_ℝ =
      ∫ x : ℝ^[1], φ x * sechSolitonRad (x 0) := by
    rw [W1p.inner_value_eq_setIntegral]; simp only [Opens.coe_top, setIntegral_univ]
    exact integral_congr_ae (value_sechSoliton_coord0_ae.mp
      ((W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ).mono fun x hxv hxw ↦ by
        change W1p.value (sechSoliton : H¹(⊤Ω[1])) x * W1p.value v x = _; rw [hxw, hxv, mul_comm]))
  have hu3_inner : ⟪u3Lp, W1p.value v⟫_ℝ = ∫ x : ℝ^[1], φ x * (sechSolitonRad (x 0)) ^ 3 := by
    rw [inner_eq_integral_mul_top]; simp only [Opens.coe_top, setIntegral_univ]
    exact integral_congr_ae (hu3.mp
      ((W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ).mono fun x hxv hx3 ↦ by
        change u3Lp x * W1p.value v x = _; rw [hx3, hxv, mul_comm]))
  have hi2 : Integrable (fun x : ℝ^[1] ↦ φ x * sechSolitonRad (x 0)) volume :=
    (φ.contDiff.continuous.mul (contDiff_sechSolitonRad.continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right
  have hi3 : Integrable (fun x : ℝ^[1] ↦ φ x * (sechSolitonRad (x 0)) ^ 3) volume :=
    (φ.contDiff.continuous.mul ((contDiff_sechSolitonRad.continuous.pow 3).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right
  have hcomb : (∫ x : ℝ^[1], φ x * sechSolitonRad (x 0)) -
      (∫ x : ℝ^[1], φ x * (sechSolitonRad (x 0)) ^ 3) =
      ∫ x : ℝ^[1], φ x * deriv (deriv sechSolitonRad) (x 0) := by
    rw [← integral_sub hi2 hi3]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [deriv_deriv_sechSolitonRad (x 0)]; ring)
  rw [hgrad_inner, hval_inner, hu3_inner]; linarith

/-- `TauCeti.sechSoliton` is an autonomous whole-space weak solution of $-w'' + w = w^3$. -/
theorem sechSoliton_isAutonomousLimitSol : IsAutonomousLimitSol 4 1 sechSoliton := by
  rw [isAutonomousLimitSol_iff, isWeakSchrodingerSol_iff]
  have hu3_memLp : MemLp (fun x : ℝ^[1] ↦ (sechSolitonRad (x 0)) ^ 3) 2
      (volume.restrict ⊤Ω[1]) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      memLp_eucl1_of memLp_sechSolitonRad_cube_two
  let u3Lp : Lp ℝ 2 (volume.restrict (⊤Ω[1] : Set ℝ^[1])) := hu3_memLp.toLp _
  have hu3_ae_top : (u3Lp : ℝ^[1] → ℝ) =ᵐ[volume] fun x ↦ (sechSolitonRad (x 0)) ^ 3 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu3_memLp.coeFn_toLp
  let Φ : H¹(⊤Ω[1]) →L[ℝ] ℝ :=
    ((innerSL ℝ (W1p.gradient (sechSoliton : H¹(⊤Ω[1])))).comp W1p.gradientL) +
      ((innerSL ℝ (W1p.value (sechSoliton : H¹(⊤Ω[1])))).comp W1p.valueL) -
      ((innerSL ℝ u3Lp).comp W1p.valueL)
  have hΦ_apply : ∀ w : H¹(⊤Ω[1]), Φ w =
      ⟪W1p.gradient (sechSoliton : H¹(⊤Ω[1])), W1p.gradient w⟫_ℝ +
        ⟪W1p.value (sechSoliton : H¹(⊤Ω[1])), W1p.value w⟫_ℝ - ⟪u3Lp, W1p.value w⟫_ℝ := fun w ↦ by
    simp only [Φ, sub_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      W1p.gradientL_apply, W1p.valueL_apply]
  have hΦ_zero : ∀ v : H₀¹(⊤Ω[1]), Φ (v : H¹(⊤Ω[1])) = 0 := fun v ↦
    w1p0Submodule_subset_of_isClosed (isClosed_eq Φ.continuous continuous_const)
      (fun φ ↦ (hΦ_apply _).trans (sechSoliton_test_vanish u3Lp hu3_ae_top φ)) v.2
  intro v
  have hnonlin_ae : (fun x : ℝ^[1] ↦ |W1p.value (sechSoliton : H¹(⊤Ω[1])) x| ^ ((4 : ℝ) - 2) *
        W1p.value (sechSoliton : H¹(⊤Ω[1])) x * W1p.value (v : H¹(⊤Ω[1])) x)
      =ᵐ[volume.restrict ⊤Ω[1]] fun x ↦ u3Lp x * W1p.value (v : H¹(⊤Ω[1])) x := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [value_sechSoliton_coord0_ae, hu3_ae_top] with x hxv hx3
    rw [hxv, hx3, abs_of_pos (sechSolitonRad_pos _),
      show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  refine ⟨by simp only [Pi.zero_apply, zero_mul]; exact integrable_zero _ _ _,
    ((Lp.memLp u3Lp).integrable_mul (Lp.memLp (W1p.value (v : H¹(⊤Ω[1]))))).congr hnonlin_ae.symm,
    ?_⟩
  have hzero_pot : (∫ x in (⊤Ω[1] : Set ℝ^[1]), (0 : ℝ^[1] → ℝ) x *
      W1p.value (sechSoliton : H¹(⊤Ω[1])) x * W1p.value (v : H¹(⊤Ω[1])) x) = 0 := by
    simp only [Pi.zero_apply, zero_mul, integral_zero]
  have hint_eq : (∫ x in (⊤Ω[1] : Set ℝ^[1]),
      |W1p.value (sechSoliton : H¹(⊤Ω[1])) x| ^ ((4 : ℝ) - 2) *
        W1p.value (sechSoliton : H¹(⊤Ω[1])) x * W1p.value (v : H¹(⊤Ω[1])) x) =
      ⟪u3Lp, W1p.value (v : H¹(⊤Ω[1]))⟫_ℝ :=
    (integral_congr_ae hnonlin_ae).trans inner_eq_integral_mul_top.symm
  have hv := (hΦ_apply (v : H¹(⊤Ω[1]))).symm.trans (hΦ_zero v)
  linarith

/-- `TauCeti.sechSoliton` admits a $C^1 \cap H^2$ coordinate representative. -/
theorem sechSoliton_hasC1H2CoordRep : PaperLib.Sobolev.HasC1H2CoordRep sechSoliton := by
  refine ⟨fun x : ℝ^[1] ↦ sechSolitonRad (x 0), contDiff_sechSoliton_eucl1.of_le one_le_two,
    value_sechSoliton_coord0_ae, fun i j ↦ ?_⟩
  fin_cases i; fin_cases j
  have hmem : MemLp (deriv (deriv sechSolitonRad)) 2 volume := by
    rw [show deriv (deriv sechSolitonRad) = fun r ↦ sechSolitonRad r - (sechSolitonRad r) ^ 3 from
      funext deriv_deriv_sechSolitonRad]
    exact memLp_sechSolitonRad_two.sub memLp_sechSolitonRad_cube_two
  have hfderiv : (fun x : ℝ^[1] ↦
      fderiv ℝ (fun y : ℝ^[1] ↦ sechSolitonRad (y 0)) x (PiLp.single 2 (0 : Fin 1) 1)) =
      fun x : ℝ^[1] ↦ deriv sechSolitonRad (x 0) := by
    ext x
    rw [fderiv_comp_coord0 (hasDerivAt_sechSolitonRad (x 0)), PiLp.single_eq_same, mul_one,
      deriv_sechSolitonRad_eq]
  exact ⟨fun x : ℝ^[1] ↦ deriv (deriv sechSolitonRad) (x 0), memLp_eucl1_of hmem,
    hfderiv.symm ▸ hasWeakLineDerivOn_deriv_sechSoliton⟩

/-- Exact one-dimensional Pohozaev virial identity for `TauCeti.sechSoliton` at $(p, \lambda) =
(4, 1)$. -/
theorem sechSoliton_pohozaev_eq :
    (((1 : ℕ) : ℝ) - 2) / 2 * ‖W1p.gradient (sechSoliton : H¹(⊤Ω[1]))‖ ^ 2 +
        ((1 : ℕ) : ℝ) / 2 * 1 * ‖W1p.value (sechSoliton : H¹(⊤Ω[1]))‖ ^ 2 =
      ((1 : ℕ) : ℝ) / 4 * ∫ x : ℝ^[1], |W1p.value (sechSoliton : H¹(⊤Ω[1])) x| ^ (4 : ℝ) := by
  rw [sechSoliton_norm_gradient_sq, sechSoliton_norm_value_sq, sechSoliton_integral_abs_rpow_four]
  norm_num

/-- standard Lean axioms Pohozaev virial base case at $v = 0$ in every dimension $N \in
\mathbb{N}$ and for
every $p > 0$ and $\lambda \in \mathbb{R}$. -/
theorem zero_pohozaev_eq {N : ℕ} {p : ℝ} (hp : 0 < p) (lam : ℝ) :
    (((N : ℝ) - 2) / 2) * ‖W1p.gradient ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 +
        ((N : ℝ) / 2) * lam * ‖W1p.value ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 =
      ((N : ℝ) / p) * ∫ x : ℝ^[N], |W1p.value ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p := by
  rw [Submodule.coe_zero, W1p.gradient_zero, W1p.value_zero, norm_zero, norm_zero]
  have hae : (fun x : ℝ^[N] ↦ |(0 : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) x| ^ p)
      =ᵐ[volume] 0 := by
    have h0 := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    simp only [Opens.coe_top, Measure.restrict_univ] at h0
    exact h0.mono fun x hx ↦ by
      change |(0 : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) x| ^ p = 0
      rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne']
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]; ring

/-! ### Frequency-rescaled 1D cubic soliton `fixedFreqSechSoliton` -/

/-- Frequency-rescaled one-dimensional cubic soliton
$w_\lambda = \sqrt{\lambda}\,D_{\sqrt{\lambda}} w \in H^1(\mathbb{R})$ solving
$-w_\lambda'' + \lambda w_\lambda = w_\lambda^3$ for $\lambda > 0$. -/
def fixedFreqSechSoliton (lam : ℝ) (hlam : 0 < lam) : H₀¹(⊤Ω[1]) :=
  √lam • W1p0.dilateUniv (N := 1) (√lam) (Real.sqrt_pos.mpr hlam) sechSoliton

/-- Definitional formula for `TauCeti.fixedFreqSechSoliton`. -/
theorem fixedFreqSechSoliton_def (lam : ℝ) (hlam : 0 < lam) :
    fixedFreqSechSoliton lam hlam =
      √lam • W1p0.dilateUniv (N := 1) (√lam) (Real.sqrt_pos.mpr hlam) sechSoliton := by rfl

/-- `TauCeti.fixedFreqSechSoliton` is nonzero for every $\lambda > 0$. -/
theorem fixedFreqSechSoliton_ne_zero {lam : ℝ} (hlam : 0 < lam) :
    fixedFreqSechSoliton lam hlam ≠ 0 := by
  intro h0
  have ht : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hd : W1p0.dilateUniv (N := 1) (√lam) ht sechSoliton = 0 :=
    (smul_eq_zero.mp h0).resolve_left ht.ne'
  exact sechSoliton_ne_zero ((W1p0.dilateUniv (N := 1) (√lam) ht).injective (by simpa using hd))

private lemma integral_comp_smul_gen {N : ℕ} {t : ℝ} (ht : 0 < t) (g : ℝ^[N] → ℝ) :
    (∫ x : ℝ^[N], g (t • x)) = t ^ (-(N : ℝ)) * ∫ x : ℝ^[N], g x := by
  rw [Measure.integral_comp_smul_of_nonneg volume g t (hR := ht.le), finrank_euclideanSpace_fin,
    smul_eq_mul, Real.rpow_neg ht.le, Real.rpow_natCast]

private lemma value_scale_dilate_ae {N : ℕ} (u : H₀¹(⊤Ω[N])) {t : ℝ} (ht : 0 < t) :
    (W1p.value ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
      =ᵐ[volume] fun x ↦ t * W1p.value (u : H¹(⊤Ω[N])) (t • x) := by
  have h1 := W1p.value_smul_ae t (W1p0.dilateUniv (N := N) t ht u : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h1
  filter_upwards [h1, W1p0.value_dilateUniv_ae (N := N) t ht u] with x hx1 hx2
  change W1p.value (t • (W1p0.dilateUniv (N := N) t ht u : H¹(⊤Ω[N]))) x = _
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

private lemma gradient_scale_dilate_ae {N : ℕ} (u : H₀¹(⊤Ω[N])) {t : ℝ} (ht : 0 < t) :
    (W1p.gradient ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) :
      ℝ^[N] → ℝ^[N]) =ᵐ[volume] fun x ↦ t ^ 2 • W1p.gradient (u : H¹(⊤Ω[N])) (t • x) := by
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht u
  have hgw : W1p.gradient ((t • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) = t • W1p.gradient (v : H¹(⊤Ω[N])) :=
    W1p.gradient_smul (mu := volume) (Omega := ⊤Ω[N]) (p := 2) t (v : H¹(⊤Ω[N]))
  have h1 := Lp.coeFn_smul t (W1p.gradient (v : H¹(⊤Ω[N])))
  simp only [Opens.coe_top, Measure.restrict_univ] at h1
  rw [hgw]
  filter_upwards [h1, W1p0.gradient_dilateUniv_ae (N := N) t ht u] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, smul_smul, sq]

private lemma scale_dilate_norm_value_sq {N : ℕ} (u : H₀¹(⊤Ω[N])) {t : ℝ} (ht : 0 < t) :
    ‖W1p.value ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 =
      t ^ 2 * t ^ (-(N : ℝ)) * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 := by
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht u
  have hval : W1p.value ((t • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) = t • W1p.value (v : H¹(⊤Ω[N])) :=
    W1p.value_smul (mu := volume) (Omega := ⊤Ω[N]) (p := 2) t (v : H¹(⊤Ω[N]))
  have hrp : (t ^ (-(N : ℝ) / 2)) ^ 2 = t ^ (-(N : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  rw [hval, norm_smul, Real.norm_of_nonneg ht.le, W1p0.norm_value_dilateUniv (N := N) t ht u]
  calc (t * (t ^ (-(N : ℝ) / 2) * ‖W1p.value (u : H¹(⊤Ω[N]))‖)) ^ 2
      = t ^ 2 * (t ^ (-(N : ℝ) / 2)) ^ 2 * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 := by ring
    _ = t ^ 2 * t ^ (-(N : ℝ)) * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 := by rw [hrp]

private lemma scale_dilate_norm_gradient_sq {N : ℕ} (u : H₀¹(⊤Ω[N])) {t : ℝ} (ht : 0 < t) :
    ‖W1p.gradient ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 =
      t ^ 4 * t ^ (-(N : ℝ)) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht u
  have hgrad : W1p.gradient ((t • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      t • W1p.gradient (v : H¹(⊤Ω[N])) :=
    W1p.gradient_smul (mu := volume) (Omega := ⊤Ω[N]) (p := 2) t (v : H¹(⊤Ω[N]))
  have hrp : (t ^ (1 - (N : ℝ) / 2)) ^ 2 = t ^ 2 * t ^ (-(N : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le, show (1 - (N : ℝ) / 2) * (2 : ℕ) =
      2 + -(N : ℝ) by push_cast; ring, Real.rpow_add ht, Real.rpow_two]
  rw [hgrad, norm_smul, Real.norm_of_nonneg ht.le, W1p0.norm_gradient_dilateUniv (N := N) t ht u]
  calc (t * (t ^ (1 - (N : ℝ) / 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖)) ^ 2
      = t ^ 2 * (t ^ (1 - (N : ℝ) / 2)) ^ 2 * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by ring
    _ = t ^ 4 * t ^ (-(N : ℝ)) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by rw [hrp]; ring

private lemma scale_dilate_integral_abs_rpow_four {N : ℕ} (u : H₀¹(⊤Ω[N])) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ^[N],
        |W1p.value ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ (4 : ℝ)) =
      t ^ 4 * t ^ (-(N : ℝ)) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (4 : ℝ) := by
  have h4 : (fun x : ℝ^[N] ↦
      |W1p.value ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ (4 : ℝ))
      =ᵐ[volume] fun x ↦ t ^ 4 * |W1p.value (u : H¹(⊤Ω[N])) (t • x)| ^ (4 : ℝ) :=
    (value_scale_dilate_ae u ht).mono fun x hx ↦ by
      dsimp only
      rw [hx, abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [integral_congr_ae h4, integral_const_mul,
    integral_comp_smul_gen ht (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (4 : ℝ)), ← mul_assoc]

private lemma scale_dilate_inner_grad {N : ℕ} {t : ℝ} (ht : 0 < t)
    {f₁ g₁ f₂ g₂ : Lp ℝ^[N] 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))}
    (hf : (f₁ : ℝ^[N] → ℝ^[N]) =ᵐ[volume] fun x ↦ t ^ 2 • f₂ (t • x))
    (hg : (g₁ : ℝ^[N] → ℝ^[N]) =ᵐ[volume] fun x ↦ t • g₂ (t • x)) :
    ⟪f₁, g₁⟫_ℝ = (t ^ 3 * t ^ (-(N : ℝ))) * ⟪f₂, g₂⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ]
  have hae : (fun x : ℝ^[N] ↦ ⟪f₁ x, g₁ x⟫_ℝ) =ᵐ[volume]
      fun x ↦ t ^ 3 * ⟪f₂ (t • x), g₂ (t • x)⟫_ℝ :=
    hf.mp (hg.mono fun x hxg hxf ↦ by
      dsimp only at hxf hxg ⊢; rw [hxf, hxg, real_inner_smul_left, real_inner_smul_right]; ring)
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_smul_gen ht (fun x ↦ ⟪f₂ x, g₂ x⟫_ℝ), ← mul_assoc]

private lemma scale_dilate_inner_val {N : ℕ} {t : ℝ} (ht : 0 < t)
    {f₁ g₁ f₂ g₂ : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))}
    (hf : (f₁ : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ t * f₂ (t • x))
    (hg : (g₁ : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ g₂ (t • x)) :
    ⟪f₁, g₁⟫_ℝ = (t * t ^ (-(N : ℝ))) * ⟪f₂, g₂⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ]
  have hae : (fun x : ℝ^[N] ↦ ⟪f₁ x, g₁ x⟫_ℝ) =ᵐ[volume]
      fun x ↦ t * ⟪f₂ (t • x), g₂ (t • x)⟫_ℝ :=
    hf.mp (hg.mono fun x hxg hxf ↦ by
      dsimp only at hxf hxg ⊢; rw [hxf, hxg, ← smul_eq_mul t, real_inner_smul_left])
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_smul_gen ht (fun x ↦ ⟪f₂ x, g₂ x⟫_ℝ), ← mul_assoc]

private lemma abs_mul_rpow_four_sub_two {t a b : ℝ} (ht : 0 < t) :
    |t * a| ^ ((4 : ℝ) - 2) * (t * a) * b = t ^ 3 * (|a| ^ ((4 : ℝ) - 2) * a * b) := by
  rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _),
    show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

private lemma scale_dilate_isAutonomousLimitSol {N : ℕ} {u : H₀¹(⊤Ω[N])} {lam t : ℝ}
    (hu : IsAutonomousLimitSol 4 1 u) (ht : 0 < t) (hlam : lam = t ^ 2) :
    IsAutonomousLimitSol 4 lam (t • W1p0.dilateUniv (N := N) t ht u) := by
  subst hlam
  rw [isAutonomousLimitSol_iff, isWeakSchrodingerSol_iff]
  intro v
  let v' : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) v
  have hv_eq : v = W1p0.dilateUniv (N := N) t ht v' := by
    simpa only [W1p0.dilateUniv_symm] using
      ((W1p0.dilateUniv (N := N) t ht).apply_symm_apply v).symm
  have hval_w := value_scale_dilate_ae u ht
  have hgrad_w := gradient_scale_dilate_ae u ht
  have hval_v : (W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (v' : H¹(⊤Ω[N])) (t • x) := by
    rw [congrArg (fun z : H₀¹(⊤Ω[N]) ↦ (W1p.value (z : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)) hv_eq]
    exact W1p0.value_dilateUniv_ae (N := N) t ht v'
  have hgrad_v : (W1p.gradient (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ t • W1p.gradient (v' : H¹(⊤Ω[N])) (t • x) := by
    rw [congrArg (fun z : H₀¹(⊤Ω[N]) ↦ (W1p.gradient (z : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N])) hv_eq]
    exact W1p0.gradient_dilateUniv_ae (N := N) t ht v'
  have hu' := (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hu)) v'
  have hp_int' : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v' : H¹(⊤Ω[N])) x) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu'.2.1
  have heq' : ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v' : H¹(⊤Ω[N]))⟫_ℝ +
      ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v' : H¹(⊤Ω[N]))⟫_ℝ =
      ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) *
        W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v' : H¹(⊤Ω[N])) x := by
    simpa only [Pi.zero_apply, zero_mul, integral_zero, add_zero, one_mul,
      Opens.coe_top, setIntegral_univ] using hu'.2.2
  have hnonlin_ae : (fun x : ℝ^[N] ↦
      |W1p.value ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^
          ((4 : ℝ) - 2) *
        W1p.value ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x *
        W1p.value (v : H¹(⊤Ω[N])) x) =ᵐ[volume]
      fun x ↦ t ^ 3 * (|W1p.value (u : H¹(⊤Ω[N])) (t • x)| ^ ((4 : ℝ) - 2) *
        W1p.value (u : H¹(⊤Ω[N])) (t • x) * W1p.value (v' : H¹(⊤Ω[N])) (t • x)) := by
    filter_upwards [hval_w, hval_v] with x hxw hxv
    exact (congrArg₂ (fun a b : ℝ ↦ |a| ^ ((4 : ℝ) - 2) * a * b) hxw hxv).trans
      (abs_mul_rpow_four_sub_two ht)
  have hgp := scale_dilate_inner_grad ht hgrad_w hgrad_v
  have hvp := scale_dilate_inner_val ht hval_w hval_v
  have hnonlin_eq : (∫ x : ℝ^[N],
      |W1p.value ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^
          ((4 : ℝ) - 2) *
        W1p.value ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x *
        W1p.value (v : H¹(⊤Ω[N])) x) =
      (t ^ 3 * t ^ (-(N : ℝ))) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) *
        W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v' : H¹(⊤Ω[N])) x := by
    rw [integral_congr_ae hnonlin_ae, integral_const_mul,
      integral_comp_smul_gen ht (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) *
        W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v' : H¹(⊤Ω[N])) x), ← mul_assoc]
  refine ⟨by simp only [Pi.zero_apply, zero_mul]; exact integrable_zero _ _ _,
    by simpa only [Opens.coe_top, Measure.restrict_univ] using
      ((hp_int'.comp_smul ht.ne').const_mul (t ^ 3)).congr hnonlin_ae.symm, ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top, setIntegral_univ]
  calc _ = (t ^ 3 * t ^ (-(N : ℝ))) *
        (⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v' : H¹(⊤Ω[N]))⟫_ℝ +
          ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v' : H¹(⊤Ω[N]))⟫_ℝ) := by
          linear_combination hgp + t ^ 2 * hvp
    _ = (t ^ 3 * t ^ (-(N : ℝ))) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ ((4 : ℝ) - 2) *
          W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v' : H¹(⊤Ω[N])) x := congrArg _ heq'
    _ = _ := hnonlin_eq.symm

private lemma scale_dilate_pohozaev_eq {N : ℕ} {u : H₀¹(⊤Ω[N])} {lam t : ℝ}
    (ht : 0 < t) (hlam : lam = t ^ 2)
    (hpoh : (((N : ℝ) - 2) / 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
        ((N : ℝ) / 2) * 1 * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 =
      ((N : ℝ) / 4) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (4 : ℝ)) :
    (((N : ℝ) - 2) / 2) *
        ‖W1p.gradient ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 +
        ((N : ℝ) / 2) * lam *
          ‖W1p.value ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 =
      ((N : ℝ) / 4) *
        ∫ x : ℝ^[N], |W1p.value ((t • W1p0.dilateUniv (N := N) t ht u : H₀¹(⊤Ω[N])) :
          H¹(⊤Ω[N])) x| ^ (4 : ℝ) := by
  subst hlam
  have hg := scale_dilate_norm_gradient_sq u ht
  have hv := scale_dilate_norm_value_sq u ht
  have hi := scale_dilate_integral_abs_rpow_four u ht
  linear_combination (((N : ℝ) - 2) / 2) * hg + (((N : ℝ) / 2) * t ^ 2) * hv -
    ((N : ℝ) / 4) * hi + (t ^ 4 * t ^ (-(N : ℝ))) * hpoh

/-- `TauCeti.fixedFreqSechSoliton` solves $-w_\lambda'' + \lambda w_\lambda = w_\lambda^3$ weakly
on $\mathbb{R}$ for every $\lambda > 0$. -/
theorem fixedFreqSechSoliton_isAutonomousLimitSol {lam : ℝ} (hlam : 0 < lam) :
    IsAutonomousLimitSol 4 lam (fixedFreqSechSoliton lam hlam) :=
  scale_dilate_isAutonomousLimitSol sechSoliton_isAutonomousLimitSol
    (Real.sqrt_pos.mpr hlam) (Real.sq_sqrt hlam.le).symm

/-- Exact one-dimensional Pohozaev virial identity for `TauCeti.fixedFreqSechSoliton` at every
$\lambda > 0$. -/
theorem fixedFreqSechSoliton_pohozaev_eq {lam : ℝ} (hlam : 0 < lam) :
    (((1 : ℕ) : ℝ) - 2) / 2 * ‖W1p.gradient (fixedFreqSechSoliton lam hlam : H¹(⊤Ω[1]))‖ ^ 2 +
        ((1 : ℕ) : ℝ) / 2 * lam * ‖W1p.value (fixedFreqSechSoliton lam hlam : H¹(⊤Ω[1]))‖ ^ 2 =
      ((1 : ℕ) : ℝ) / 4 *
        ∫ x : ℝ^[1], |W1p.value (fixedFreqSechSoliton lam hlam : H¹(⊤Ω[1])) x| ^ (4 : ℝ) :=
  scale_dilate_pohozaev_eq (Real.sqrt_pos.mpr hlam) (Real.sq_sqrt hlam.le).symm
    sechSoliton_pohozaev_eq

/-! ### standard Lean axioms 1D Benci--Cerami witnesses -/

private lemma extendByZeroL_top_eq_id {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    W1p0.extendByZeroL (le_top : ⊤Ω[N] ≤ ⊤Ω[N]) u = u := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h := W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) u
  simp only [Opens.coe_top, Measure.restrict_univ, indicator_univ] at h ⊢; exact h

private lemma norm_extend_sub_single_eq_zero {N : ℕ} (a : H₀¹(⊤Ω[N])) :
    ‖W1p0.extendByZeroL (le_top : ⊤Ω[N] ≤ ⊤Ω[N]) a -
      (W1p0.extendByZeroL (le_top : ⊤Ω[N] ≤ ⊤Ω[N]) (0 : H₀¹(⊤Ω[N])) + ∑ _j : Fin 1, a)‖ = 0 := by
  have h1 : W1p0.extendByZeroL (le_top : ⊤Ω[N] ≤ ⊤Ω[N]) a = a := extendByZeroL_top_eq_id a
  have h2 : W1p0.extendByZeroL (le_top : ⊤Ω[N] ≤ ⊤Ω[N]) (0 : H₀¹(⊤Ω[N])) = 0 := map_zero _
  have h3 : (∑ _j : Fin 1, a) = a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  have hsub := congrArg₂ (· - ·) h1 (congrArg₂ (· + ·) h2 h3)
  exact (congrArg norm (hsub.trans ((congrArg (a - ·) (zero_add a)).trans (sub_self a)))).trans
    norm_zero

private lemma receding_isWeakPalaisSmaleSeq_of {N : ℕ} {w : H₀¹(⊤Ω[N])} {c : ℝ} (e : ℝ^[N])
    (hsol : IsAutonomousLimitSol 4 1 w) (hact : autonomousAction ⊤Ω[N] 4 1 w = c) :
    IsWeakPalaisSmaleSeq ⊤Ω[N] 4 1 c 0 (fun n : ℕ ↦ W1p0.translateUniv ((n : ℝ) • e) w) := by
  rw [isWeakPalaisSmaleSeq_iff]
  refine ⟨?_, fun _ ↦ 0, tendsto_const_nhds, fun n v ↦ ?_⟩
  · have hconst : (fun n : ℕ ↦ schrodingerAction ⊤Ω[N] 4 1 0
        (W1p0.translateUniv ((n : ℝ) • e) w)) = fun _ ↦ c := by
      ext n; rw [schrodingerAction_zero_pot, autonomousAction_translateUniv, hact]
    rw [hconst]; exact tendsto_const_nhds
  · have htr := isWeakSchrodingerSol_iff.mp
      (isAutonomousLimitSol_iff.mp (hsol.translateUniv ((n : ℝ) • e))) v
    exact ⟨htr.1, htr.2.1, (congrArg abs (sub_eq_zero.mpr htr.2.2)).trans_le (by simp)⟩

private lemma receding_isBenciCeramiDecompAt_of {N : ℕ} {w : H₀¹(⊤Ω[N])} {c : ℝ} {e : ℝ^[N]}
    (he : ‖e‖ = 1) (hw : w ≠ 0) (hsol : IsAutonomousLimitSol 4 1 w)
    (hact : autonomousAction ⊤Ω[N] 4 1 w = c) :
    IsBenciCeramiDecompAt ⊤Ω[N] 4 1 c 0 (fun n : ℕ ↦ W1p0.translateUniv ((n : ℝ) • e) w)
      id 0 1 (fun _ ↦ w) (fun n _ ↦ (n : ℝ) • e) := by
  rw [isBenciCeramiDecompAt_iff]
  refine ⟨strictMono_id, isWeakSchrodingerSol_zero ⊤Ω[N] 4 1 0, fun _ ↦ ⟨hw, hsol⟩, fun _ ↦ ?_,
    fun j ℓ hne ↦ (hne (Subsingleton.elim j ℓ)).elim, ?_, ?_, ?_⟩
  · have hnorm : (fun n : ℕ ↦ ‖(n : ℝ) • e‖) = fun n : ℕ ↦ (n : ℝ) := by
      ext n; rw [norm_smul, Real.norm_natCast, he, mul_one]
    rw [hnorm]; exact tendsto_natCast_atTop_atTop
  · exact tendsto_const_nhds.congr fun n ↦
      (norm_extend_sub_single_eq_zero (W1p0.translateUniv ((n : ℝ) • e) w)).symm
  · rw [schrodingerAction_zero ⊤Ω[N] (by norm_num : (0 : ℝ) < 4) 1 0, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, hact]
  · have hrhs : ‖W1p.value ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 +
        ∑ _j : Fin 1, ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 = ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 := by
      rw [Submodule.coe_zero, W1p.value_zero, norm_zero, zero_pow two_ne_zero, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    exact tendsto_const_nhds.congr fun n ↦
      hrhs.trans (congrArg (· ^ 2) (W1p0.norm_value_translateUniv ((n : ℝ) • e) w)).symm

/-- The receding soliton sequence $u_n = T_{n e_0} w$ is a weak Palais--Smale sequence at action
level $4 / 3$ for $(p, \lambda, V) = (4, 1, 0)$. -/
theorem sechSoliton_receding_isWeakPalaisSmaleSeq :
    IsWeakPalaisSmaleSeq ⊤Ω[1] 4 1 (4 / 3) 0
      (fun n : ℕ ↦ W1p0.translateUniv ((n : ℝ) • PiLp.single 2 (0 : Fin 1) 1) sechSoliton) :=
  receding_isWeakPalaisSmaleSeq_of (PiLp.single 2 (0 : Fin 1) 1)
    sechSoliton_isAutonomousLimitSol sechSoliton_autonomousAction

/-- Explicit single-bubble ($h = 1$) Benci--Cerami profile decomposition of the receding soliton
sequence $u_n = T_{n e_0} w$ at action level $4 / 3$. -/
theorem sechSoliton_receding_isBenciCeramiDecompAt :
    IsBenciCeramiDecompAt ⊤Ω[1] 4 1 (4 / 3) 0
      (fun n : ℕ ↦ W1p0.translateUniv ((n : ℝ) • PiLp.single 2 (0 : Fin 1) 1) sechSoliton)
      id 0 1 (fun _ ↦ sechSoliton) (fun n _ ↦ (n : ℝ) • PiLp.single 2 (0 : Fin 1) 1) :=
  receding_isBenciCeramiDecompAt_of (by rw [PiLp.norm_single, norm_one]) sechSoliton_ne_zero
    sechSoliton_isAutonomousLimitSol sechSoliton_autonomousAction

/-- Existential form of `TauCeti.sechSoliton_receding_isBenciCeramiDecompAt`. -/
theorem sechSoliton_receding_hasBenciCeramiDecomp :
    HasBenciCeramiDecomp ⊤Ω[1] 4 1 (4 / 3) 0
      (fun n : ℕ ↦ W1p0.translateUniv ((n : ℝ) • PiLp.single 2 (0 : Fin 1) 1) sechSoliton) :=
  sechSoliton_receding_isBenciCeramiDecompAt.hasBenciCeramiDecomp

/-- Explicit zero-bubble ($h = 0$) stationary Benci--Cerami profile decomposition of the constant
soliton sequence $u_n \equiv w$ at action level $4 / 3$. -/
theorem sechSoliton_const_hasBenciCeramiDecomp :
    HasBenciCeramiDecomp ⊤Ω[1] 4 1 (4 / 3) 0 (fun _ ↦ sechSoliton) := by
  rw [hasBenciCeramiDecomp_iff]
  refine ⟨id, sechSoliton, 0, Fin.elim0, fun _ ↦ Fin.elim0, ?_⟩
  rw [isBenciCeramiDecompAt_iff]
  refine ⟨strictMono_id, isAutonomousLimitSol_iff.mp sechSoliton_isAutonomousLimitSol,
    fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, ?_, ?_, ?_⟩
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_self, norm_zero]
    exact tendsto_const_nhds
  · simp [schrodingerAction_zero_pot, sechSoliton_autonomousAction]
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]; exact tendsto_const_nhds

/-! ### standard Lean axioms 1D Esteban--Lions base case for `V(x) = arctan(x 0)` -/

private lemma one_add_sq_ne_zero (t : ℝ) : (1 : ℝ) + t ^ 2 ≠ 0 := by nlinarith [sq_nonneg t]

private lemma integrable_inv_one_add_sq_real : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) volume :=
  integrable_even_of_hasDerivAt_tendsto
    (fun r ↦ by simpa only [one_div] using Real.hasDerivAt_arctan r)
    (fun r ↦ inv_nonneg.mpr (by nlinarith [sq_nonneg r])) (fun r ↦ by ring_nf)
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

/-- Admissibility properties of the strictly increasing bounded potential $V(x) = \arctan(x_0)$
and its weak derivative $d_V(x) = (1 + x_0^2)^{-1}$ on $\mathbb{R}$. -/
theorem arctan_potential_properties_dim1 :
    MemLp (fun x : ℝ^[1] ↦ Real.arctan (x 0)) ⊤ volume ∧
    MemLp (fun x : ℝ^[1] ↦ (1 + (x 0) ^ 2)⁻¹) 1 volume ∧
    HasWeakLineDerivOn volume ⊤Ω[1] (fun x : ℝ^[1] ↦ Real.arctan (x 0))
      (fun x : ℝ^[1] ↦ (1 + (x 0) ^ 2)⁻¹) (PiLp.single 2 (0 : Fin 1) 1) ∧
    (∀ᵐ x : ℝ^[1], 0 ≤ (1 + (x 0) ^ 2)⁻¹) ∧
    ¬((fun x : ℝ^[1] ↦ (1 + (x 0) ^ 2)⁻¹) =ᵐ[volume] 0) := by
  have hc1 : Continuous (fun x : ℝ^[1] ↦ Real.arctan (x 0)) :=
    Real.continuous_arctan.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hc2 : Continuous (fun x : ℝ^[1] ↦ (1 + (x 0) ^ 2)⁻¹) :=
    (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow 2)).inv₀
      fun x ↦ one_add_sq_ne_zero (x 0)
  refine ⟨memLp_top_of_bound hc1.aestronglyMeasurable (Real.pi / 2) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan (x 0)).le, (Real.arctan_lt_pi_div_two (x 0)).le⟩),
    by rw [memLp_one_iff_integrable, integrable_eucl1_iff (fun t ↦ (1 + t ^ 2)⁻¹)]
       exact integrable_inv_one_add_sq_real,
    hasWeakLineDerivOn_of_hasLineDerivAt (hc1.locallyIntegrable.locallyIntegrableOn _)
      (hc2.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦
        hasLineDerivAt_comp_coord0 (by simpa only [one_div] using Real.hasDerivAt_arctan (x 0)),
    Eventually.of_forall fun x ↦ inv_nonneg.mpr (by nlinarith [sq_nonneg (x 0)]),
    fun h0 ↦ by have h00 := congrFun (Measure.eq_of_ae_eq h0 hc2 continuous_const) 0; simp at h00⟩

private lemma inner_value_gradient_coord0_eq_zero (h : H₀¹(⊤Ω[1])) :
    ∫ x : ℝ^[1], W1p.value (h : H¹(⊤Ω[1])) x *
      ⟪W1p.gradient (h : H¹(⊤Ω[1])) x, PiLp.single 2 (0 : Fin 1) (1 : ℝ)⟫_ℝ = 0 := by
  let e₀ : ℝ^[1] := PiLp.single 2 (0 : Fin 1) 1
  let G : H¹(⊤Ω[1]) →L[ℝ] Lp ℝ 2 (volume.restrict (⊤Ω[1] : Set ℝ^[1])) :=
    ((innerSL ℝ e₀).compLpL 2 (volume.restrict (⊤Ω[1] : Set ℝ^[1]))).comp W1p.gradientL
  have hG_eq : ∀ w : H¹(⊤Ω[1]), ⟪W1p.valueL w, G w⟫_ℝ =
      ∫ x : ℝ^[1], W1p.value w x * ⟪W1p.gradient w x, e₀⟫_ℝ := fun w ↦ by
    rw [inner_eq_integral_mul_top]
    have hG_ae := (innerSL ℝ e₀).coeFn_compLpL (W1p.gradient w)
    have hint : (∫ x in (⊤Ω[1] : Set ℝ^[1]), W1p.valueL w x * G w x) =
        ∫ x in (⊤Ω[1] : Set ℝ^[1]), W1p.value w x * ⟪W1p.gradient w x, e₀⟫_ℝ := by
      refine integral_congr_ae (hG_ae.mono fun x hxG ↦ ?_)
      dsimp only [G, ContinuousLinearMap.comp_apply]
      rw [W1p.valueL_apply, W1p.gradientL_apply, hxG]; dsimp only
      rw [innerSL_apply_apply, real_inner_comm]
    simpa only [Opens.coe_top, setIntegral_univ] using hint
  have hcont : Continuous (fun w : H¹(⊤Ω[1]) ↦ ⟪W1p.valueL w, G w⟫_ℝ) :=
    continuous_inner.comp (W1p.valueL.continuous.prodMk G.continuous)
  have htest : ∀ φ : 𝓓(⊤Ω[1], ℝ),
      ⟪W1p.valueL (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ),
        G (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ)⟫_ℝ = 0 := by
    intro φ; rw [hG_eq]
    have hibp := ((hasWeakFDerivOn_testFunction (μ := volume) φ).hasWeakLineDerivOn
      e₀).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hld : ∀ x : ℝ^[1], lineDeriv ℝ (φ : ℝ^[1] → ℝ) x e₀ = ⟪∇ (φ : ℝ^[1] → ℝ) x, e₀⟫_ℝ :=
      fun x ↦ by
        have hdφ : HasFDerivAt (φ : ℝ^[1] → ℝ) (fderiv ℝ (φ : ℝ^[1] → ℝ) x) x :=
          (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
        rw [(hdφ.hasLineDerivAt e₀).lineDeriv, inner_gradient_left]
    have h1 : (∫ x : ℝ^[1], W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ) x *
          ⟪W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ) x, e₀⟫_ℝ) =
        ∫ x : ℝ^[1], φ x * ⟪∇ (φ : ℝ^[1] → ℝ) x, e₀⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ,
        W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ] with x hxv hxg
      rw [hxv, hxg]
    have h2 : (∫ x : ℝ^[1], lineDeriv ℝ (φ : ℝ^[1] → ℝ) x e₀ • φ x) =
        ∫ x : ℝ^[1], φ x * ⟪∇ (φ : ℝ^[1] → ℝ) x, e₀⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hld x, smul_eq_mul, mul_comm])
    have h3 : (∫ x : ℝ^[1], φ x • innerSL ℝ (∇ (φ : ℝ^[1] → ℝ) x) e₀) =
        ∫ x : ℝ^[1], φ x * ⟪∇ (φ : ℝ^[1] → ℝ) x, e₀⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [smul_eq_mul, innerSL_apply_apply])
    rw [h1]; linarith
  rw [← hG_eq (h : H¹(⊤Ω[1]))]
  exact w1p0Submodule_subset_of_isClosed (isClosed_eq hcont continuous_const) htest h.2

private lemma hasDerivAt_abs_rpow_div {p : ℝ} (hp : 2 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p / p) (|s| ^ (p - 2) * s) s := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 : HasDerivAt (fun t : ℝ ↦ (-t) ^ p / p) (-((-s) ^ (p - 1))) s := by
      have hrp : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (-1 * p * (-s) ^ (p - 1)) s :=
        ((hasDerivAt_id s).neg).rpow_const (Or.inl (neg_pos.mpr hs).ne')
      convert hrp.div_const p using 1; field_simp [hp0]
    refine (h1.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hs] with t ht; rw [abs_of_neg ht])).congr_deriv ?_
    rw [abs_of_neg hs]
    have hpow : (-s) ^ (p - 2) * (-s) = (-s) ^ (p - 1) := by
      calc (-s) ^ (p - 2) * (-s) = (-s) ^ (p - 2) * (-s) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (-s) ^ (p - 2 + 1) := (Real.rpow_add (neg_pos.mpr hs) _ _).symm
        _ = (-s) ^ (p - 1) := by congr 1; ring
    linarith
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, Real.zero_rpow hp0, zero_div, sub_zero, zero_add, mul_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1) / p) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 (|0| ^ (p - 1))) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 1)).continuousAt.tendsto
      rw [abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)] at h0
      simpa using (h0.mono_left nhdsWithin_le_nhds).div_const p
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs,
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg t) p)
        (zero_lt_two.trans hp).le), inv_mul_eq_div, div_div, mul_comm p |t|, ← div_div,
      ← Real.rpow_sub_one (abs_ne_zero.mpr ht)]
  · have h1 : HasDerivAt (fun t : ℝ ↦ t ^ p / p) (s ^ (p - 1)) s := by
      convert (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).div_const p using 1; field_simp [hp0]
    refine (h1.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hs] with t ht; rw [abs_of_pos ht])).congr_deriv ?_
    rw [abs_of_pos hs]
    calc s ^ (p - 1) = s ^ (p - 2 + 1) := by congr 1; ring
      _ = s ^ (p - 2) * s ^ (1 : ℝ) := Real.rpow_add hs _ _
      _ = s ^ (p - 2) * s := by rw [Real.rpow_one]

private lemma arctan_virial_integral_id {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hf_memLp : MemLp f 2 volume) (hf'_memLp : MemLp (deriv f) 2 volume) :
    (∫ t : ℝ, -(Real.arctan t * f t * deriv f t)) =
      (1 / 2 : ℝ) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ * f t ^ 2 := by
  have hf_sq : Integrable (fun t : ℝ ↦ f t ^ 2) volume := hf_memLp.integrable_sq
  have hff' : Integrable (fun t : ℝ ↦ f t * deriv f t) volume := hf_memLp.integrable_mul hf'_memLp
  have hfd : ∀ t : ℝ, HasDerivAt f (deriv f t) t := fun t ↦
    ((hf_cd.differentiable one_ne_zero).differentiableAt).hasDerivAt
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.arctan s * (f s ^ 2 / 2))
      ((1 + t ^ 2)⁻¹ * (f t ^ 2 / 2) + Real.arctan t * (f t * deriv f t)) t := fun t ↦ by
    have ha : HasDerivAt Real.arctan (1 + t ^ 2)⁻¹ t := by
      simpa only [one_div] using Real.hasDerivAt_arctan t
    exact ha.mul (by convert ((hfd t).pow 2).div_const 2 using 1; ring)
  have harc : ∀ t : ℝ, |Real.arctan t| ≤ Real.pi / 2 := fun t ↦
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
  have hi_fun : Integrable (fun t : ℝ ↦ Real.arctan t * (f t ^ 2 / 2)) volume :=
    integrable_mul_of_bdd Real.continuous_arctan (hf_sq.div_const 2) harc
  have hi1 : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ * (f t ^ 2 / 2)) volume :=
    integrable_mul_of_bdd ((continuous_const.add (continuous_id.pow 2)).inv₀ one_add_sq_ne_zero)
      (hf_sq.div_const 2) (C := 1) fun t ↦ by
        rw [abs_of_nonneg (inv_nonneg.mpr (by nlinarith [sq_nonneg t]))]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  have hi2 : Integrable (fun t : ℝ ↦ Real.arctan t * (f t * deriv f t)) volume :=
    integrable_mul_of_bdd Real.continuous_arctan hff' harc
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hd (hi1.add hi2) hi_fun
  rw [integral_add hi1 hi2] at hzero
  have hmul : (∫ t : ℝ, (1 + t ^ 2)⁻¹ * (f t ^ 2 / 2)) =
      (1 / 2 : ℝ) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ * f t ^ 2 := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hneg : (∫ t : ℝ, -(Real.arctan t * f t * deriv f t)) =
      -(∫ t : ℝ, Real.arctan t * (f t * deriv f t)) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  linarith

private lemma nonlin_deriv_integral_zero {p : ℝ} (hp : 2 < p) {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_memLp : MemLp f 2 volume) (hf'_memLp : MemLp (deriv f) 2 volume)
    (hint : Integrable (fun t : ℝ ↦ |f t| ^ (p - 2) * f t * deriv f t) volume) :
    (∫ t : ℝ, |f t| ^ (p - 2) * f t * deriv f t) = 0 := by
  have hfd : ∀ t : ℝ, HasDerivAt f (deriv f t) t := fun t ↦
    ((hf_cd.differentiable one_ne_zero).differentiableAt).hasDerivAt
  have h2ff' : Integrable (fun t : ℝ ↦ 2 * f t * deriv f t) volume := by
    simpa [mul_assoc] using (hf_memLp.integrable_mul hf'_memLp).const_mul 2
  have hsq_bot : Tendsto (fun t : ℝ ↦ f t ^ 2) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (fun t _ ↦ by convert (hfd t).pow 2 using 1; ring) h2ff'.integrableOn
      hf_memLp.integrable_sq.integrableOn
  have hsq_top : Tendsto (fun t : ℝ ↦ f t ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun t _ ↦ by convert (hfd t).pow 2 using 1; ring) h2ff'.integrableOn
      hf_memLp.integrable_sq.integrableOn
  have h0 : Tendsto (fun s : ℝ ↦ s ^ p / p) (𝓝 0) (𝓝 0) := by
    have hc : Tendsto (fun s : ℝ ↦ s ^ p / p) (𝓝 0) (𝓝 (0 ^ p / p)) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr (zero_lt_two.trans hp).le).div_const
        p).continuousAt.tendsto
    rwa [Real.zero_rpow (zero_lt_two.trans hp).ne', zero_div] at hc
  have habs_bot : Tendsto (fun t : ℝ ↦ |f t|) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ √(f t ^ 2)) atBot (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_bot
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h1
  have habs_top : Tendsto (fun t : ℝ ↦ |f t|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ √(f t ^ 2)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_top
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h1
  simpa using integral_of_hasDerivAt_of_tendsto (f := fun t ↦ |f t| ^ p / p)
    (f' := fun t ↦ |f t| ^ (p - 2) * f t * deriv f t) (m := 0) (n := 0)
    (fun t ↦ (hasDerivAt_abs_rpow_div hp (f t)).comp t (hfd t)) hint (h0.comp habs_bot)
    (h0.comp habs_top)

private lemma inner_pair_zero_of_grad_ae (u v : H₀¹(⊤Ω[1])) {g : ℝ^[1] → ℝ}
    (hgu : (W1p.gradient (u : H¹(⊤Ω[1])) : ℝ^[1] → ℝ^[1]) =ᵐ[volume]
      fun x ↦ g x • PiLp.single 2 (0 : Fin 1) (1 : ℝ))
    (hvv : (W1p.value (v : H¹(⊤Ω[1])) : ℝ^[1] → ℝ) =ᵐ[volume] g) :
    ⟪W1p.gradient (u : H¹(⊤Ω[1])), W1p.gradient (v : H¹(⊤Ω[1]))⟫_ℝ = 0 ∧
    ⟪W1p.value (u : H¹(⊤Ω[1])), W1p.value (v : H¹(⊤Ω[1]))⟫_ℝ = 0 := by
  let e₀ : ℝ^[1] := PiLp.single 2 (0 : Fin 1) 1
  constructor
  · rw [W1p.inner_gradient_eq_setIntegral]; simp only [Opens.coe_top, setIntegral_univ]
    have hae : (fun x : ℝ^[1] ↦ ⟪W1p.gradient (u : H¹(⊤Ω[1])) x,
          W1p.gradient (v : H¹(⊤Ω[1])) x⟫_ℝ) =ᵐ[volume]
        fun x ↦ W1p.value (v : H¹(⊤Ω[1])) x * ⟪W1p.gradient (v : H¹(⊤Ω[1])) x, e₀⟫_ℝ := by
      filter_upwards [hgu, hvv] with x hxu hxv
      have h1 : ⟪g x • e₀, W1p.gradient (v : H¹(⊤Ω[1])) x⟫_ℝ =
          g x * ⟪W1p.gradient (v : H¹(⊤Ω[1])) x, e₀⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_comm]
      calc ⟪W1p.gradient (u : H¹(⊤Ω[1])) x, W1p.gradient (v : H¹(⊤Ω[1])) x⟫_ℝ
          = ⟪g x • e₀, W1p.gradient (v : H¹(⊤Ω[1])) x⟫_ℝ := congrArg (⟪·, _⟫_ℝ) hxu
        _ = g x * ⟪W1p.gradient (v : H¹(⊤Ω[1])) x, e₀⟫_ℝ := h1
        _ = W1p.value (v : H¹(⊤Ω[1])) x * ⟪W1p.gradient (v : H¹(⊤Ω[1])) x, e₀⟫_ℝ :=
            congrArg (· * _) hxv.symm
    exact (integral_congr_ae hae).trans (inner_value_gradient_coord0_eq_zero v)
  · rw [W1p.inner_value_eq_setIntegral]; simp only [Opens.coe_top, setIntegral_univ]
    have hae : (fun x : ℝ^[1] ↦ W1p.value (u : H¹(⊤Ω[1])) x * W1p.value (v : H¹(⊤Ω[1])) x)
        =ᵐ[volume] fun x ↦
          W1p.value (u : H¹(⊤Ω[1])) x * ⟪W1p.gradient (u : H¹(⊤Ω[1])) x, e₀⟫_ℝ := by
      filter_upwards [hgu, hvv] with x hxu hxv
      have h1 : ⟪g x • e₀, e₀⟫_ℝ = g x := by rw [real_inner_smul_left, inner_eucl1]; simp [e₀]
      have h2 : W1p.value (v : H¹(⊤Ω[1])) x = ⟪W1p.gradient (u : H¹(⊤Ω[1])) x, e₀⟫_ℝ :=
        hxv.trans (h1.symm.trans (congrArg (⟪·, e₀⟫_ℝ) hxu.symm))
      exact congrArg (W1p.value (u : H¹(⊤Ω[1])) x * ·) h2
    exact (integral_congr_ae hae).trans (inner_value_gradient_coord0_eq_zero u)

private lemma exists_coord0_deriv_w1p0 {h g : ℝ^[1] → ℝ}
    (hh : MemLp h 2 (volume.restrict ⊤Ω[1])) (hg : MemLp g 2 volume)
    (hwd : HasWeakLineDerivOn volume ⊤Ω[1] h g (PiLp.single 2 (0 : Fin 1) 1)) :
    ∃ u' : H₀¹(⊤Ω[1]), (W1p.value (u' : H¹(⊤Ω[1])) : ℝ^[1] → ℝ) =ᵐ[volume] h := by
  let e₀ : ℝ^[1] := PiLp.single 2 (0 : Fin 1) 1
  have hgrad : MemLp (fun x : ℝ^[1] ↦ g x • e₀) 2 (volume.restrict ⊤Ω[1]) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using memLp_smul_const_vec hg e₀
  have hwf : HasWeakFDerivOn volume ⊤Ω[1] (hh.toLp h) (fun x ↦ innerSL ℝ (hgrad.toLp _ x)) := by
    have hwf0 : HasWeakFDerivOn volume ⊤Ω[1] h (fun x ↦ innerSL ℝ (g x • e₀)) := by
      rw [hasWeakFDerivOn_iff]; intro v
      have hv_eq : v = (v 0) • e₀ := by ext i; fin_cases i; simp [e₀]
      rw [hv_eq]
      exact (hwd.smul_direction (v 0)).congr_ae_deriv (Eventually.of_forall fun x ↦ by
        simp [e₀, mul_comm])
    refine (hwf0.congr_ae hh.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hgrad.coeFn_toLp] with x hx; rw [hx]
  let w : H¹(⊤Ω[1]) := W1p.mk (hh.toLp h) (hgrad.toLp _) hwf
  refine ⟨⟨w, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top w⟩, ?_⟩
  have hae : (W1p.value (W1p.mk (hh.toLp h) (hgrad.toLp _) hwf) : ℝ^[1] → ℝ)
      =ᵐ[volume.restrict ⊤Ω[1]] h := by rw [W1p.value_mk]; exact hh.coeFn_toLp
  simpa only [Opens.coe_top, Measure.restrict_univ] using hae

/-- Under standard Lean axioms, one-dimensional Esteban--Lions nonexistence base case: for the
strictly increasing
bounded potential $V(x) = \arctan(x_0)$, no $C^1 \cap H^2$ function $u \in S_\rho(\mathbb{R})$
($\rho > 0$) solves $-\Delta u + \lambda u - V u = |u|^{p-2} u$ weakly for any $p > 2$ and
$\lambda \in \mathbb{R}$. -/
theorem not_isWeakSchrodingerSol_arctan_dim1 {p ρ lam : ℝ} (hp : 2 < p) (hρ : 0 < ρ)
    {u : H₀¹(⊤Ω[1])} (hu_sph : u ∈ massSphere ⊤Ω[1] ρ)
    (hu_reg : PaperLib.Sobolev.HasC1H2CoordRep u) :
    ¬ IsWeakSchrodingerSol ⊤Ω[1] p lam (-(fun x : ℝ^[1] ↦ Real.arctan (x 0))) u := by
  intro hsol
  obtain ⟨u_rep, hu_cd, hu_ae, hhess⟩ := hu_reg
  obtain ⟨g, hg_memLp, hg_wd⟩ := hhess 0 0
  let e₀ : ℝ^[1] := PiLp.single 2 (0 : Fin 1) 1
  let f : ℝ → ℝ := fun t ↦ u_rep (t • e₀)
  have hf_cd : ContDiff ℝ 1 f := hu_cd.comp (contDiff_id.smul contDiff_const)
  have hfx_eq : ∀ x : ℝ^[1], f (x 0) = u_rep x := fun x ↦ by
    dsimp [f]; congr 1; ext i; fin_cases i; simp [e₀]
  have hgrad_ae : (W1p.gradient (u : H¹(⊤Ω[1])) : ℝ^[1] → ℝ^[1]) =ᵐ[volume] ∇ u_rep := by
    have hw1 : HasWeakFDerivOn volume ⊤Ω[1] u_rep
        (fun x ↦ innerSL ℝ (W1p.gradient (u : H¹(⊤Ω[1])) x)) :=
      (W1p.hasWeakFDerivOn (u : H¹(⊤Ω[1]))).congr_ae (by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hu_ae)
    have h := hw1.ae_eq (hasWeakFDerivOn_gradient_of_contDiffOn hu_cd.contDiffOn)
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    exact h.mono fun x hx ↦ innerSL_inj.mp hx
  have hfderiv_eq : ∀ x : ℝ^[1], fderiv ℝ u_rep x e₀ = deriv f (x 0) := fun x ↦ by
    have hx_eq : (x 0) • e₀ = x := by ext i; fin_cases i; simp [e₀]
    have hd1 : HasFDerivAt u_rep (fderiv ℝ u_rep ((x 0) • e₀)) ((x 0) • e₀) :=
      (hu_cd.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hd : HasDerivAt f (fderiv ℝ u_rep ((x 0) • e₀) e₀) (x 0) :=
      hd1.comp_hasDerivAt (x 0) (by simpa using (hasDerivAt_id (x 0)).smul_const e₀)
    rw [hx_eq] at hd; exact hd.deriv.symm
  have hgrad_coord : ∀ x : ℝ^[1], ∇ u_rep x = deriv f (x 0) • e₀ := fun x ↦ by
    ext i; fin_cases i
    change (∇ u_rep x) 0 = (deriv f (x 0) • e₀) 0
    have h1 : (∇ u_rep x) 0 = ⟪∇ u_rep x, e₀⟫_ℝ := by rw [inner_eucl1]; simp [e₀]
    rw [h1, inner_gradient_left, hfderiv_eq x]; simp [e₀]
  have hgu_ae : (W1p.gradient (u : H¹(⊤Ω[1])) : ℝ^[1] → ℝ^[1]) =ᵐ[volume]
      fun x ↦ deriv f (x 0) • e₀ :=
    hgrad_ae.mono fun x hx ↦ hx.trans (hgrad_coord x)
  have hup_val_memLp : MemLp (fun x : ℝ^[1] ↦ deriv f (x 0)) 2 (volume.restrict ⊤Ω[1]) := by
    refine ((Lp.memLp (W1p.gradient (u : H¹(⊤Ω[1])))).inner_const e₀).ae_eq ?_
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hgu_ae] with x hx; rw [hx, inner_eucl1]; simp [e₀]
  obtain ⟨u_prime, hup_val_ae⟩ := exists_coord0_deriv_w1p0 hup_val_memLp hg_memLp
    ((funext hfderiv_eq) ▸ hg_wd)
  obtain ⟨hterm1, hterm2⟩ := inner_pair_zero_of_grad_ae u u_prime hgu_ae hup_val_ae
  have hu_memLp : MemLp (W1p.value (u : H¹(⊤Ω[1]))) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value (u : H¹(⊤Ω[1])))
  have hf_memLp : MemLp f 2 volume :=
    memLp_of_eucl1 (hu_memLp.ae_eq (hu_ae.mono fun x hx ↦ hx.trans (hfx_eq x).symm))
  have hf'_memLp : MemLp (deriv f) 2 volume :=
    memLp_of_eucl1 (by simpa only [Opens.coe_top, Measure.restrict_univ] using hup_val_memLp)
  have hsol_up := (isWeakSchrodingerSol_iff.mp hsol) u_prime
  have hp_int : Integrable (fun x : ℝ^[1] ↦ |W1p.value (u : H¹(⊤Ω[1])) x| ^ (p - 2) *
      W1p.value (u : H¹(⊤Ω[1])) x * W1p.value (u_prime : H¹(⊤Ω[1])) x) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hsol_up.2.1
  have hweak : ⟪W1p.gradient (u : H¹(⊤Ω[1])), W1p.gradient (u_prime : H¹(⊤Ω[1]))⟫_ℝ +
      lam * ⟪W1p.value (u : H¹(⊤Ω[1])), W1p.value (u_prime : H¹(⊤Ω[1]))⟫_ℝ +
      (∫ x : ℝ^[1], (-(fun y : ℝ^[1] ↦ Real.arctan (y 0))) x *
        W1p.value (u : H¹(⊤Ω[1])) x * W1p.value (u_prime : H¹(⊤Ω[1])) x) =
      ∫ x : ℝ^[1], |W1p.value (u : H¹(⊤Ω[1])) x| ^ (p - 2) *
        W1p.value (u : H¹(⊤Ω[1])) x * W1p.value (u_prime : H¹(⊤Ω[1])) x := by
    simpa only [Opens.coe_top, setIntegral_univ] using hsol_up.2.2
  have hterm4 : (∫ x : ℝ^[1], |W1p.value (u : H¹(⊤Ω[1])) x| ^ (p - 2) *
      W1p.value (u : H¹(⊤Ω[1])) x * W1p.value (u_prime : H¹(⊤Ω[1])) x) = 0 := by
    have hae : (fun x : ℝ^[1] ↦ |W1p.value (u : H¹(⊤Ω[1])) x| ^ (p - 2) *
          W1p.value (u : H¹(⊤Ω[1])) x * W1p.value (u_prime : H¹(⊤Ω[1])) x) =ᵐ[volume]
        fun x ↦ |f (x 0)| ^ (p - 2) * f (x 0) * deriv f (x 0) := by
      filter_upwards [hu_ae, hup_val_ae] with x hxu hxv; rw [hxu, hxv, hfx_eq x]
    have hint1 : Integrable (fun t : ℝ ↦ |f t| ^ (p - 2) * f t * deriv f t) volume :=
      (integrable_eucl1_iff (fun t ↦ |f t| ^ (p - 2) * f t * deriv f t)).mp (hp_int.congr hae)
    rw [integral_congr_ae hae, integral_eucl1_eq (fun t ↦ |f t| ^ (p - 2) * f t * deriv f t)]
    exact nonlin_deriv_integral_zero hp hf_cd hf_memLp hf'_memLp hint1
  have hterm3 : (∫ x : ℝ^[1], (-(fun y : ℝ^[1] ↦ Real.arctan (y 0))) x *
      W1p.value (u : H¹(⊤Ω[1])) x * W1p.value (u_prime : H¹(⊤Ω[1])) x) =
      (1 / 2 : ℝ) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ * f t ^ 2 := by
    have hae : (fun x : ℝ^[1] ↦ (-(fun y : ℝ^[1] ↦ Real.arctan (y 0))) x *
          W1p.value (u : H¹(⊤Ω[1])) x * W1p.value (u_prime : H¹(⊤Ω[1])) x) =ᵐ[volume]
        fun x ↦ -(Real.arctan (x 0) * f (x 0) * deriv f (x 0)) := by
      filter_upwards [hu_ae, hup_val_ae] with x hxu hxv
      rw [hxu, hxv, hfx_eq x]; simp [Pi.neg_apply]
    rw [integral_congr_ae hae, integral_eucl1_eq (fun t ↦ -(Real.arctan t * f t * deriv f t))]
    exact arctan_virial_integral_id hf_cd hf_memLp hf'_memLp
  have hint_zero : (∫ t : ℝ, (1 + t ^ 2)⁻¹ * f t ^ 2) = 0 := by
    linear_combination 2 * (hweak - hterm1 - lam * hterm2 - hterm3 + hterm4)
  have hcont_pos : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ * f t ^ 2) :=
    ((continuous_const.add (continuous_id.pow 2)).inv₀ one_add_sq_ne_zero).mul
      (hf_cd.continuous.pow 2)
  have hi_pos : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ * f t ^ 2) volume :=
    integrable_mul_of_bdd ((continuous_const.add (continuous_id.pow 2)).inv₀ one_add_sq_ne_zero)
      hf_memLp.integrable_sq (C := 1) fun t ↦ by
        rw [abs_of_nonneg (inv_nonneg.mpr (by nlinarith [sq_nonneg t]))]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  have hall0 : ∀ t : ℝ, f t = 0 := fun t ↦ by
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun s ↦ by positivity) hi_pos).mp hint_zero
    have ht := congrFun (Measure.eq_of_ae_eq hae0 hcont_pos continuous_const) t
    simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero] at ht
    exact sq_eq_zero_iff.mp (ht.resolve_left (one_add_sq_ne_zero t))
  have hu0 : W1p.value (u : H¹(⊤Ω[1])) = 0 := by
    refine Lp.ext ?_
    have h0 := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[1] : Set ℝ^[1]))
    simp only [Opens.coe_top, Measure.restrict_univ] at h0 ⊢
    filter_upwards [hu_ae, h0] with x hxu hx0
    rw [hxu, ← hfx_eq x, hall0 (x 0), hx0, Pi.zero_apply]
  have hnorm0 : ρ = 0 := by rw [← mem_massSphere_iff.mp hu_sph, hu0, norm_zero]
  linarith

end SechSoliton

end TauCeti
