module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Sobolev.Poincare.Planar
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Planar Ladyzhenskaya and Anisotropic Mixed-Norm Sobolev Inequalities

This module develops the planar vector-valued $L^4$ Ladyzhenskaya inequality and the
Cao–Titi–Kukavica–Ziane anisotropic $L^4_h L^2_z$ mixed-norm Sobolev inequalities on a
two-dimensional real normed horizontal space $E_h$ ($\dim_{\mathbb{R}} E_h = 2$) equipped with its
Borel $\sigma$-algebra and an additive Haar measure $\mu_h$, along a compact vertical interval
$[a, b] \subseteq \mathbb{R}$.

Whereas three-dimensional Navier–Stokes energy estimates rely on isotropic $H^1 \hookrightarrow L^6$
Sobolev embeddings in all three spatial directions, the diagnostic vertical velocity in the oceanic
and atmospheric primitive equations consumes one horizontal derivative of the prognostic velocity.
Applying the two-dimensional Gagliardo–Nirenberg–Sobolev inequality directly to the smooth vertical
$L^2$-energy profile $x \mapsto \int_{[a, b]} \|g(x, z)\|^2\,dz$ avoids square-root singularities at
nodal points and yields an $L^4_h([a, b]; L^2_z)$ estimate controlled purely by horizontal
derivatives $D_h(g(\cdot, z))$, completely independent of vertical derivatives $\partial_z g$.

## Main declarations

* `TauCeti.PDE.integral_norm_pow_four_le_four_mul_gns_mul`,
  `TauCeti.PDE.integral_pow_four_le_four_mul_gns_mul`: planar vector-valued and scalar $L^4$
  Ladyzhenskaya inequalities with constant $4\,G_{\mu_h}$ for compactly supported $C^1$ maps on a
  two-dimensional real normed space $E_h$, where $G_{\mu_h}$ is Mathlib's
  `lintegralPowLePowLIntegralFDerivConst μₕ 2`.
* `TauCeti.PDE.exists_contDiff_hasCompactSupport_integral_norm_pow_four_pos`: smooth compactly
  supported active non-vacuity witness on $E_h$ ($\dim_{\mathbb{R}} E_h = 2$) into any nontrivial
  real inner product space $F$ with strictly positive $L^4$, $L^2$, and Dirichlet-energy integrals.
* `TauCeti.PDE.integral_sq_setIntegral_norm_sq_le`,
  `TauCeti.PDE.integral_sq_setIntegral_norm_sq_le_of_contDiff`: Cao–Titi–Kukavica–Ziane anisotropic
  $L^4_h L^2_z$ mixed-norm Sobolev inequality under minimal partial horizontal differentiability and
  under joint $C^1$ regularity.
* `TauCeti.PDE.integral_sq_setIntegral_sq_le`,
  `TauCeti.PDE.integral_sq_setIntegral_sq_le_of_contDiff`,
  `TauCeti.PDE.integral_sq_setIntegral_sq_le_gradient`,
  `TauCeti.PDE.integral_sq_setIntegral_sq_le_gradient_of_contDiff`: scalar Fréchet-derivative and
  horizontal-gradient specializations of the anisotropic $L^4_h L^2_z$ inequality.
* `TauCeti.PDE.verticalOscillationMode`,
  `TauCeti.PDE.exists_vertical_oscillation_anisotropic_ladyzhenskaya_witness`: smooth vertical
  cosine-oscillation family $g_k(x, z) = \chi(x)\cos(k\pi(z - a)/(b - a))\,e_0$ demonstrating that
  the $L^4_h L^2_z$ norm and horizontal-derivative upper bound remain strictly positive and
  completely independent of the vertical mode frequency $k \ge 1$ while the vertical Dirichlet
  energy $\int_{E_h}\int_{[a, b]} \|\partial_z g_k(x, z)\|^2\,dz\,d\mu_h(x)$ grows quadratically as
  $k^2$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Topology

/-! ### Pointwise derivative bound for squared Hilbert norms and vertical trig integrals -/

private lemma norm_fderiv_norm_sq_le {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u : G → F} {x : G}
    (hu : DifferentiableAt ℝ u x) :
    ‖fderiv ℝ (fun y ↦ ‖u y‖ ^ 2) x‖ ≤ 2 * (‖u x‖ * ‖fderiv ℝ u x‖) := by
  rw [hu.hasFDerivAt.norm_sq.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  calc |2 * ⟪u x, fderiv ℝ u x v⟫_ℝ|
      = 2 * |⟪u x, fderiv ℝ u x v⟫_ℝ| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ 2 * (‖u x‖ * ‖fderiv ℝ u x v‖) := by
        gcongr
        exact abs_real_inner_le_norm _ _
    _ ≤ 2 * (‖u x‖ * (‖fderiv ℝ u x‖ * ‖v‖)) := by
        gcongr
        exact (fderiv ℝ u x).le_opNorm v
    _ = 2 * (‖u x‖ * ‖fderiv ℝ u x‖) * ‖v‖ := by ring

private lemma continuous_fderiv_left_of_contDiff_one {Eₕ F : Type*}
    [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Eₕ → ℝ → F} (hg : ContDiff ℝ 1 g.uncurry) :
    (∀ z, Differentiable ℝ (fun x ↦ g x z)) ∧
      Continuous (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun x ↦ g x p.2) p.1) := by
  refine ⟨fun z ↦ (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero, ?_⟩
  have hcomp : ContDiff ℝ 1 (Function.uncurry fun p : Eₕ × ℝ ↦ fun x : Eₕ ↦ g x p.2) := by
    change ContDiff ℝ 1 (fun q : (Eₕ × ℝ) × Eₕ ↦ g.uncurry (q.2, q.1.2))
    exact hg.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact Continuous.fderiv_one hcomp continuous_fst

private lemma setIntegral_cos_nat_sq_scaled {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    ∫ z in Icc a b, Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a)) ^ 2 = (b - a) / 2 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  let c : ℝ := (k : ℝ) * Real.pi / (b - a)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hk0 hpi) hba
  let P : ℝ → ℝ := fun z ↦ z / 2 + 1 / (4 * c) * Real.sin (2 * (c * (z - a)))
  have hderiv : ∀ z ∈ uIcc a b,
      HasDerivAt P (Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a)) ^ 2) z := by
    intro z _
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * (c * (r - a))) (2 * c) z := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r - a) 1 z := (hasDerivAt_id z).sub_const a
      simpa [mul_one] using (h1.const_mul c).const_mul 2
    have hid : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
    refine (hid.add ((hlin.sin).const_mul (1 / (4 * c)))).congr_deriv ?_
    have harg : c * (z - a) = (k : ℝ) * Real.pi * (z - a) / (b - a) := by
      dsimp [c]
      ring
    rw [harg, Real.cos_sq]
    field_simp
    ring
  have hint : IntervalIntegrable
      (fun z ↦ Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a)) ^ 2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have harg_b : 2 * (c * (b - a)) = (2 * k : ℕ) * Real.pi := by
    dsimp [c]
    push_cast
    rw [div_mul_cancel₀ _ hba]
    ring
  simp only [P, sub_self, mul_zero, Real.sin_zero, harg_b, Real.sin_nat_mul_pi, add_zero]
  ring

private lemma setIntegral_sin_nat_sq_scaled {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    ∫ z in Icc a b, Real.sin ((k : ℝ) * Real.pi * (z - a) / (b - a)) ^ 2 = (b - a) / 2 := by
  have hcos : IntegrableOn
      (fun z ↦ Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a)) ^ 2) (Icc a b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  simp_rw [Real.sin_sq]
  rw [integral_sub (integrableOn_const (by simp [Real.volume_Icc])) hcos, setIntegral_const,
    Real.volume_real_Icc_of_le hab.le, smul_eq_mul, mul_one, setIntegral_cos_nat_sq_scaled hab hk]
  ring

/-! ### Planar vector-valued and scalar Ladyzhenskaya inequalities -/

section PlanarLadyzhenskaya

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]
  [MeasurableSpace Eₕ] [BorelSpace Eₕ] (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Planar vector-valued $L^4$ Ladyzhenskaya inequality: on a two-dimensional real normed space
$E_h$ ($\dim_{\mathbb{R}} E_h = 2$) equipped with its Borel $\sigma$-algebra and additive Haar
measure $\mu_h$, for every real inner product space $F$ and every compactly supported $C^1$ map
$u : E_h \to F$,
\[
  \int_{E_h} \|u(x)\|^4\,d\mu_h(x)
  \le 4\,G_{\mu_h}\,\Bigl(\int_{E_h} \|u(x)\|^2\,d\mu_h(x)\Bigr)
    \Bigl(\int_{E_h} \|D u(x)\|^2\,d\mu_h(x)\Bigr),
\]
where $G_{\mu_h}$ is `lintegralPowLePowLIntegralFDerivConst μₕ 2`. -/
theorem integral_norm_pow_four_le_four_mul_gns_mul (hE : Module.finrank ℝ Eₕ = 2) {u : Eₕ → F}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) :
    ∫ x, ‖u x‖ ^ 4 ∂μₕ ≤
      4 * (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) *
        (∫ x, ‖u x‖ ^ 2 ∂μₕ) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μₕ := by
  set G : ℝ := (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ)
  let φ : Eₕ → ℝ := fun x ↦ ‖u x‖ ^ 2
  have hφ : ContDiff ℝ 1 φ := hu.norm_sq ℝ
  have hφc : HasCompactSupport φ := huc.norm.comp_left (g := (· ^ 2)) (by simp)
  have huc_cont : Continuous fun x ↦ ‖u x‖ := hu.continuous.norm
  have hdc_cont : Continuous fun x ↦ ‖fderiv ℝ u x‖ := (hu.continuous_fderiv one_ne_zero).norm
  have hds : HasCompactSupport fun x ↦ ‖fderiv ℝ u x‖ := (huc.fderiv (𝕜 := ℝ)).norm
  have hL1 : ∫ x, ‖fderiv ℝ φ x‖ ∂μₕ ≤ 2 * ∫ x, ‖u x‖ * ‖fderiv ℝ u x‖ ∂μₕ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ norm_nonneg _)
      (((huc_cont.mul hdc_cont).integrable_of_hasCompactSupport huc.norm.mul_right).const_mul 2)
      (Eventually.of_forall fun x ↦ norm_fderiv_norm_sq_le ((hu.differentiable one_ne_zero) x))
  have hCS := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (huc_cont.memLp_of_hasCompactSupport (μ := μₕ) huc.norm)
    (hdc_cont.memLp_of_hasCompactSupport (μ := μₕ) hds)
  have hpow4 : ∀ x, ‖u x‖ ^ 4 = φ x ^ 2 := fun x ↦ by
    dsimp [φ]
    ring
  calc ∫ x, ‖u x‖ ^ 4 ∂μₕ
      = ∫ x, φ x ^ 2 ∂μₕ := integral_congr_ae (Eventually.of_forall hpow4)
    _ ≤ G * (∫ x, ‖fderiv ℝ φ x‖ ∂μₕ) ^ 2 :=
        TauCeti.integral_sq_le_mul_sq_integral_norm_fderiv μₕ hE hφ hφc
    _ ≤ G * (2 * ∫ x, ‖u x‖ * ‖fderiv ℝ u x‖ ∂μₕ) ^ 2 := by gcongr
    _ = 4 * G * (∫ x, ‖u x‖ * ‖fderiv ℝ u x‖ ∂μₕ) ^ 2 := by ring
    _ ≤ 4 * G * ((∫ x, ‖u x‖ ^ 2 ∂μₕ) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μₕ) := by gcongr
    _ = 4 * G * (∫ x, ‖u x‖ ^ 2 ∂μₕ) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μₕ := by ring

/-- Scalar specialization of the planar $L^4$ Ladyzhenskaya inequality for compactly supported
$C^1$ real-valued functions $u : E_h \to \mathbb{R}$ when $\dim_{\mathbb{R}} E_h = 2$. -/
theorem integral_pow_four_le_four_mul_gns_mul (hE : Module.finrank ℝ Eₕ = 2) {u : Eₕ → ℝ}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) :
    ∫ x, u x ^ 4 ∂μₕ ≤
      4 * (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) *
        (∫ x, u x ^ 2 ∂μₕ) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μₕ := by
  have h4 : ∀ x, ‖u x‖ ^ 4 = u x ^ 4 := fun x ↦ by
    rw [Real.norm_eq_abs, show 4 = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have h2 : ∀ x, ‖u x‖ ^ 2 = u x ^ 2 := fun x ↦ by rw [Real.norm_eq_abs, sq_abs]
  simpa only [h4, h2] using integral_norm_pow_four_le_four_mul_gns_mul μₕ hE hu huc

/-- Active non-vacuity witness for the planar Ladyzhenskaya inequality: on any two-dimensional real
normed space $E_h$ with additive Haar measure $\mu_h$ and any nontrivial real inner product space
$F$, there exists a smooth compactly supported map $u : E_h \to F$ for which the $L^4$ integral,
$L^2$ integral, and Dirichlet energy $\int_{E_h} \|D u(x)\|^2\,d\mu_h(x)$ are all strictly
positive. -/
theorem exists_contDiff_hasCompactSupport_integral_norm_pow_four_pos [Nontrivial F]
    (hE : Module.finrank ℝ Eₕ = 2) :
    ∃ u : Eₕ → F, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      0 < ∫ x, ‖u x‖ ^ 4 ∂μₕ ∧ 0 < ∫ x, ‖u x‖ ^ 2 ∂μₕ ∧
      0 < ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μₕ := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : F)
  obtain ⟨χ, -, hsupp, hsmooth, -, h0⟩ :=
    exists_contDiff_tsupport_subset (s := ball (0 : Eₕ) 1) (x := 0) (n := (⊤ : ℕ∞))
      (ball_mem_nhds 0 one_pos)
  have hu_smooth : ContDiff ℝ ∞ (fun x ↦ χ x • e₀) := hsmooth.smul contDiff_const
  have hu_supp : HasCompactSupport (fun x ↦ χ x • e₀) := hsupp.smul_right
  have hu0 : (fun x ↦ χ x • e₀) 0 ≠ 0 := by simp [h0, he₀]
  have hf4_cont : Continuous (fun x ↦ ‖χ x • e₀‖ ^ 4) := hu_smooth.continuous.norm.pow 4
  have hf2_cont : Continuous (fun x ↦ ‖χ x • e₀‖ ^ 2) := hu_smooth.continuous.norm.pow 2
  have hint4 : Integrable (fun x ↦ ‖χ x • e₀‖ ^ 4) μₕ :=
    hf4_cont.integrable_of_hasCompactSupport
      (hu_supp.norm.comp_left (g := (· ^ 4)) (by simp))
  have hint2 : Integrable (fun x ↦ ‖χ x • e₀‖ ^ 2) μₕ :=
    hf2_cont.integrable_of_hasCompactSupport
      (hu_supp.norm.comp_left (g := (· ^ 2)) (by simp))
  have hpos4 : 0 < ∫ x, ‖χ x • e₀‖ ^ 4 ∂μₕ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ pow_nonneg (norm_nonneg _) 4) hint4]
    exact hf4_cont.isOpen_support.measure_pos μₕ ⟨0, by simp [Function.mem_support, hu0]⟩
  have hpos2 : 0 < ∫ x, ‖χ x • e₀‖ ^ 2 ∂μₕ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint2]
    exact hf2_cont.isOpen_support.measure_pos μₕ ⟨0, by simp [Function.mem_support, hu0]⟩
  have hpos_grad : 0 < ∫ x, ‖fderiv ℝ (fun y ↦ χ y • e₀) x‖ ^ 2 ∂μₕ := by
    have hnn : 0 ≤ ∫ x, ‖fderiv ℝ (fun y ↦ χ y • e₀) x‖ ^ 2 ∂μₕ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn fun hzero ↦ ?_
    have hlady := integral_norm_pow_four_le_four_mul_gns_mul μₕ hE
      (hu_smooth.of_le (by simp)) hu_supp
    rw [← hzero, mul_zero] at hlady
    exact not_lt_of_ge hlady hpos4
  exact ⟨fun x ↦ χ x • e₀, hu_smooth, hu_supp, hpos4, hpos2, hpos_grad⟩

end PlanarLadyzhenskaya

/-! ### Cao–Titi–Kukavica–Ziane anisotropic $L^4_h L^2_z$ mixed-norm inequalities -/

section AnisotropicLadyzhenskaya

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]
  [MeasurableSpace Eₕ] [BorelSpace Eₕ] (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Cao–Titi–Kukavica–Ziane anisotropic $L^4_h L^2_z$ mixed-norm Sobolev inequality: on a
two-dimensional real normed space $E_h$ ($\dim_{\mathbb{R}} E_h = 2$) with Borel $\sigma$-algebra
and additive Haar measure $\mu_h$, for any real inner product space $F$, $a \le b$, and
$g : E_h \to \mathbb{R} \to F$ that is jointly continuous, horizontally differentiable at each
$z \in \mathbb{R}$ with jointly continuous horizontal Fréchet derivative, and horizontally
supported in a compact set $K \subseteq E_h$ for $z \in [a, b]$,
\begin{align*}
  \int_{E_h} \Bigl(\int_{[a, b]} \|g(x, z)\|^2\,dz\Bigr)^2\,d\mu_h(x)
  &\le 4\,G_{\mu_h}\,
    \Bigl(\int_{E_h} \Bigl(\int_{[a, b]} \|g(x, z)\|^2\,dz\Bigr)\,d\mu_h(x)\Bigr) \\
  &\quad \times
    \Bigl(\int_{E_h} \Bigl(\int_{[a, b]} \|D_h(g(\cdot, z))(x)\|^2\,dz\Bigr)\,d\mu_h(x)\Bigr).
\end{align*} -/
theorem integral_sq_setIntegral_norm_sq_le {a b : ℝ} (hab : a ≤ b)
    (hE : Module.finrank ℝ Eₕ = 2) {g : Eₕ → ℝ → F}
    (hg_cont : Continuous g.uncurry)
    (hg_diff : ∀ z, Differentiable ℝ (fun x ↦ g x z))
    (hg_fderiv_cont : Continuous (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun x ↦ g x p.2) p.1))
    (hg_supp : ∃ K : Set Eₕ, IsCompact K ∧ ∀ x ∉ K, ∀ z ∈ Icc a b, g x z = 0) :
    ∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ^ 2 ∂μₕ ≤
      4 * (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) *
        (∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ∂μₕ) *
        ∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp [Icc_self]
  set G : ℝ := (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ)
  obtain ⟨K, hK, hKsupp⟩ := hg_supp
  let H : Eₕ → ℝ → ℝ := fun x z ↦ ‖g x z‖ ^ 2
  have hH_cont : Continuous H.uncurry := by
    change Continuous (fun p : Eₕ × ℝ ↦ ‖g.uncurry p‖ ^ 2)
    exact hg_cont.norm.pow 2
  have hH_diff : ∀ z, Differentiable ℝ (fun x ↦ H x z) := fun z ↦ (hg_diff z).norm_sq ℝ
  let L : Eₕ → ℝ → (Eₕ →L[ℝ] ℝ) := fun x z ↦ fderiv ℝ (fun y ↦ H y z) x
  have hL_eq : ∀ p : Eₕ × ℝ,
      L p.1 p.2 = (2 : ℝ) • (innerSL ℝ (g p.1 p.2)).comp (fderiv ℝ (fun y ↦ g y p.2) p.1) :=
    fun p ↦ by simpa [L, H, two_smul] using ((hg_diff p.2) p.1).hasFDerivAt.norm_sq.fderiv
  have hcomp_cont : Continuous (fun p : Eₕ × ℝ ↦
      (innerSL ℝ (g.uncurry p)).comp (fderiv ℝ (fun y ↦ g y p.2) p.1)) :=
    (ContinuousLinearMap.compSL Eₕ F ℝ (RingHom.id ℝ) (RingHom.id ℝ)).continuous₂.comp₂
      ((innerSL ℝ).continuous.comp hg_cont) hg_fderiv_cont
  have hL_cont : Continuous L.uncurry := by
    have hfun : L.uncurry = fun p : Eₕ × ℝ ↦
        (2 : ℝ) • (innerSL ℝ (g.uncurry p)).comp (fderiv ℝ (fun y ↦ g y p.2) p.1) :=
      funext hL_eq
    rw [hfun]
    exact hcomp_cont.const_smul (2 : ℝ)
  let Φ : Eₕ → ℝ := fun x ↦ ∫ z in Icc a b, H x z
  have hΦ_hasFDeriv : ∀ x, HasFDerivAt Φ (∫ z in Icc a b, L x z) x := fun x ↦
    hasFDerivAt_integral_of_continuousOn_fderiv Filter.univ_mem isCompact_Icc measurableSet_Icc
      (by simp [Real.volume_Icc]) Subset.rfl hH_cont.continuousOn
      (fun z _ ↦ (hH_diff z).differentiableOn) hL_cont.continuousOn
  have hΦ_fderiv_eq : fderiv ℝ Φ = fun x ↦ ∫ z in Icc a b, L x z :=
    funext fun x ↦ (hΦ_hasFDeriv x).fderiv
  have hΦ_fderiv_cont : Continuous (fderiv ℝ Φ) := by
    rw [hΦ_fderiv_eq]
    exact continuous_parametric_integral_of_continuous hL_cont isCompact_Icc
  have hΦ_c1 : ContDiff ℝ 1 Φ :=
    contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hΦ_hasFDeriv x).differentiableAt, hΦ_fderiv_cont⟩
  have hΦ_supp : HasCompactSupport Φ := by
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
    by_contra hxK
    exact hx (setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [H, hKsupp x hxK z hz])
  have hfderiv_zero : ∀ x ∉ K, ∀ z ∈ Icc a b, fderiv ℝ (fun y ↦ g y z) x = 0 := by
    intro x hxK z hz
    have hev : (fun y ↦ g y z) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ hKsupp y hy z hz
    simpa using hev.fderiv_eq
  let Bsq : Eₕ → ℝ := fun x ↦ ∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2
  have hBsq_cont : Continuous Bsq := by
    refine continuous_parametric_integral_of_continuous
      (f := fun x z ↦ ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ?_ isCompact_Icc
    change Continuous (fun p : Eₕ × ℝ ↦ ‖fderiv ℝ (fun y ↦ g y p.2) p.1‖ ^ 2)
    exact hg_fderiv_cont.norm.pow 2
  have hBsq_supp : HasCompactSupport Bsq := by
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
    by_contra hxK
    exact hx (setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [hfderiv_zero x hxK z hz])
  have hΦ_cont : Continuous Φ :=
    continuous_parametric_integral_of_continuous hH_cont isCompact_Icc
  let A : Eₕ → ℝ := fun x ↦ √(Φ x)
  let B : Eₕ → ℝ := fun x ↦ √(Bsq x)
  have hA_cont : Continuous A := hΦ_cont.sqrt
  have hB_cont : Continuous B := hBsq_cont.sqrt
  have hA_supp : HasCompactSupport A := hΦ_supp.comp_left (g := Real.sqrt) Real.sqrt_zero
  have hB_supp : HasCompactSupport B := hBsq_supp.comp_left (g := Real.sqrt) Real.sqrt_zero
  have hDΦ_le : ∀ x, ‖fderiv ℝ Φ x‖ ≤ 2 * (A x * B x) := by
    intro x
    rw [(hΦ_hasFDeriv x).fderiv]
    have hnorm_L : ∀ z, ‖L x z‖ ≤ 2 * (‖g x z‖ * ‖fderiv ℝ (fun y ↦ g y z) x‖) := fun z ↦
      norm_fderiv_norm_sq_le ((hg_diff z) x)
    have hgx_cont : Continuous (fun z ↦ ‖g x z‖) :=
      (hg_cont.comp (Continuous.prodMk_right x)).norm
    have hdx_cont : Continuous (fun z ↦ ‖fderiv ℝ (fun y ↦ g y z) x‖) :=
      (hg_fderiv_cont.comp (Continuous.prodMk_right x)).norm
    have hCS_z : (∫ z in Icc a b, ‖g x z‖ * ‖fderiv ℝ (fun y ↦ g y z) x‖) ^ 2 ≤
        Φ x * Bsq x :=
      TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (hgx_cont.continuousOn.memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Icc Subset.rfl 2)
        (hdx_cont.continuousOn.memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Icc Subset.rfl 2)
    have hΦ_nonneg : 0 ≤ Φ x := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hBsq_nonneg : 0 ≤ Bsq x := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hint_le : ∫ z in Icc a b, ‖g x z‖ * ‖fderiv ℝ (fun y ↦ g y z) x‖ ≤ A x * B x := by
      have hab_nonneg : 0 ≤ A x * B x := by positivity
      have hsq_ab : (A x * B x) ^ 2 = Φ x * Bsq x := by
        dsimp [A, B]
        rw [mul_pow, Real.sq_sqrt hΦ_nonneg, Real.sq_sqrt hBsq_nonneg]
      exact le_of_sq_le_sq (hCS_z.trans_eq hsq_ab.symm) hab_nonneg
    calc ‖∫ z in Icc a b, L x z‖
        ≤ ∫ z in Icc a b, ‖L x z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in Icc a b, 2 * (‖g x z‖ * ‖fderiv ℝ (fun y ↦ g y z) x‖) := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun z _ ↦ hnorm_L z
          · exact ((hL_cont.comp (Continuous.prodMk_right x)).norm.continuousOn).integrableOn_Icc
          · exact ((hgx_cont.mul hdx_cont).const_mul 2).continuousOn.integrableOn_Icc
      _ = 2 * ∫ z in Icc a b, ‖g x z‖ * ‖fderiv ℝ (fun y ↦ g y z) x‖ := integral_const_mul 2 _
      _ ≤ 2 * (A x * B x) := by gcongr
  have hL1 : ∫ x, ‖fderiv ℝ Φ x‖ ∂μₕ ≤ 2 * ∫ x, A x * B x ∂μₕ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (((hA_cont.mul hB_cont).integrable_of_hasCompactSupport hA_supp.mul_right).const_mul 2)
      (Eventually.of_forall hDΦ_le)
  have hCS_x := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (hA_cont.memLp_of_hasCompactSupport (μ := μₕ) hA_supp)
    (hB_cont.memLp_of_hasCompactSupport (μ := μₕ) hB_supp)
  have hAsq : ∀ x, A x ^ 2 = Φ x := fun x ↦
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  have hBsq : ∀ x, B x ^ 2 = Bsq x := fun x ↦
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  calc ∫ x, Φ x ^ 2 ∂μₕ
      ≤ G * (∫ x, ‖fderiv ℝ Φ x‖ ∂μₕ) ^ 2 :=
        TauCeti.integral_sq_le_mul_sq_integral_norm_fderiv μₕ hE hΦ_c1 hΦ_supp
    _ ≤ G * (2 * ∫ x, A x * B x ∂μₕ) ^ 2 := by gcongr
    _ = 4 * G * (∫ x, A x * B x ∂μₕ) ^ 2 := by ring
    _ ≤ 4 * G * ((∫ x, A x ^ 2 ∂μₕ) * ∫ x, B x ^ 2 ∂μₕ) := by gcongr
    _ = 4 * G * (∫ x, Φ x ∂μₕ) * ∫ x, Bsq x ∂μₕ := by
        rw [integral_congr_ae (Eventually.of_forall hAsq),
          integral_congr_ae (Eventually.of_forall hBsq)]
        ring

/-- Jointly $C^1$ specialization of the Cao–Titi–Kukavica–Ziane anisotropic $L^4_h L^2_z$
inequality: deduces joint continuity, slicewise horizontal differentiability, and joint continuity
of the horizontal Fréchet derivative automatically from `ContDiff ℝ 1 g.uncurry`. -/
theorem integral_sq_setIntegral_norm_sq_le_of_contDiff {a b : ℝ} (hab : a ≤ b)
    (hE : Module.finrank ℝ Eₕ = 2) {g : Eₕ → ℝ → F}
    (hg : ContDiff ℝ 1 g.uncurry)
    (hg_supp : ∃ K : Set Eₕ, IsCompact K ∧ ∀ x ∉ K, ∀ z ∈ Icc a b, g x z = 0) :
    ∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ^ 2 ∂μₕ ≤
      4 * (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) *
        (∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ∂μₕ) *
        ∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ := by
  obtain ⟨hg_diff, hg_fderiv_cont⟩ := continuous_fderiv_left_of_contDiff_one hg
  exact integral_sq_setIntegral_norm_sq_le μₕ hab hE hg.continuous hg_diff hg_fderiv_cont hg_supp

/-- Scalar real-valued specialization of the Cao–Titi–Kukavica–Ziane anisotropic $L^4_h L^2_z$
inequality for $d : E_h \to \mathbb{R} \to \mathbb{R}$ when $\dim_{\mathbb{R}} E_h = 2$. -/
theorem integral_sq_setIntegral_sq_le {a b : ℝ} (hab : a ≤ b)
    (hE : Module.finrank ℝ Eₕ = 2) {d : Eₕ → ℝ → ℝ}
    (hd_cont : Continuous d.uncurry)
    (hd_diff : ∀ z, Differentiable ℝ (fun x ↦ d x z))
    (hd_fderiv_cont : Continuous (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun x ↦ d x p.2) p.1))
    (hd_supp : ∃ K : Set Eₕ, IsCompact K ∧ ∀ x ∉ K, ∀ z ∈ Icc a b, d x z = 0) :
    ∫ x, (∫ z in Icc a b, d x z ^ 2) ^ 2 ∂μₕ ≤
      4 * (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) *
        (∫ x, (∫ z in Icc a b, d x z ^ 2) ∂μₕ) *
        ∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ d y z) x‖ ^ 2) ∂μₕ := by
  have hsq : ∀ x z, ‖d x z‖ ^ 2 = d x z ^ 2 := fun x z ↦ by rw [Real.norm_eq_abs, sq_abs]
  simpa only [hsq] using
    integral_sq_setIntegral_norm_sq_le μₕ hab hE hd_cont hd_diff hd_fderiv_cont hd_supp

/-- Jointly $C^1$ scalar specialization of the Cao–Titi–Kukavica–Ziane anisotropic $L^4_h L^2_z$
inequality for $d : E_h \to \mathbb{R} \to \mathbb{R}$ when $\dim_{\mathbb{R}} E_h = 2$. -/
theorem integral_sq_setIntegral_sq_le_of_contDiff {a b : ℝ} (hab : a ≤ b)
    (hE : Module.finrank ℝ Eₕ = 2) {d : Eₕ → ℝ → ℝ}
    (hd : ContDiff ℝ 1 d.uncurry)
    (hd_supp : ∃ K : Set Eₕ, IsCompact K ∧ ∀ x ∉ K, ∀ z ∈ Icc a b, d x z = 0) :
    ∫ x, (∫ z in Icc a b, d x z ^ 2) ^ 2 ∂μₕ ≤
      4 * (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) *
        (∫ x, (∫ z in Icc a b, d x z ^ 2) ∂μₕ) *
        ∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ d y z) x‖ ^ 2) ∂μₕ := by
  obtain ⟨hd_diff, hd_fderiv_cont⟩ := continuous_fderiv_left_of_contDiff_one hd
  exact integral_sq_setIntegral_sq_le μₕ hab hE hd.continuous hd_diff hd_fderiv_cont hd_supp

end AnisotropicLadyzhenskaya

/-! ### Horizontal-gradient variants on two-dimensional inner product spaces -/

section AnisotropicGradient

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]
  [MeasurableSpace Eₕ] [BorelSpace Eₕ] (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure]

/-- Horizontal-gradient form of the scalar Cao–Titi–Kukavica–Ziane anisotropic $L^4_h L^2_z$
inequality on a two-dimensional real inner product space $E_h$ ($\dim_{\mathbb{R}} E_h = 2$):
since Riesz duality identifies $\|\nabla_h(d(\cdot, z))(x)\| = \|D_h(d(\cdot, z))(x)\|$
isometrically, the $L^4_h L^2_z$ mixed norm is bounded by the horizontal gradient energy
$\int_{E_h}\int_{[a, b]} \|\nabla_h(d(\cdot, z))(x)\|^2\,dz\,d\mu_h(x)$. -/
theorem integral_sq_setIntegral_sq_le_gradient {a b : ℝ} (hab : a ≤ b)
    (hE : Module.finrank ℝ Eₕ = 2) {d : Eₕ → ℝ → ℝ}
    (hd_cont : Continuous d.uncurry)
    (hd_diff : ∀ z, Differentiable ℝ (fun x ↦ d x z))
    (hd_fderiv_cont : Continuous (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun x ↦ d x p.2) p.1))
    (hd_supp : ∃ K : Set Eₕ, IsCompact K ∧ ∀ x ∉ K, ∀ z ∈ Icc a b, d x z = 0) :
    ∫ x, (∫ z in Icc a b, d x z ^ 2) ^ 2 ∂μₕ ≤
      4 * (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) *
        (∫ x, (∫ z in Icc a b, d x z ^ 2) ∂μₕ) *
        ∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ d y z) x‖ ^ 2) ∂μₕ := by
  have hgrad : ∀ x z, ‖∇ (fun y ↦ d y z) x‖ ^ 2 = ‖fderiv ℝ (fun y ↦ d y z) x‖ ^ 2 := fun x z ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
  simpa only [hgrad] using
    integral_sq_setIntegral_sq_le μₕ hab hE hd_cont hd_diff hd_fderiv_cont hd_supp

/-- Jointly $C^1$ horizontal-gradient form of the scalar Cao–Titi–Kukavica–Ziane anisotropic
$L^4_h L^2_z$ inequality on a two-dimensional real inner product space $E_h$. -/
theorem integral_sq_setIntegral_sq_le_gradient_of_contDiff {a b : ℝ} (hab : a ≤ b)
    (hE : Module.finrank ℝ Eₕ = 2) {d : Eₕ → ℝ → ℝ}
    (hd : ContDiff ℝ 1 d.uncurry)
    (hd_supp : ∃ K : Set Eₕ, IsCompact K ∧ ∀ x ∉ K, ∀ z ∈ Icc a b, d x z = 0) :
    ∫ x, (∫ z in Icc a b, d x z ^ 2) ^ 2 ∂μₕ ≤
      4 * (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) *
        (∫ x, (∫ z in Icc a b, d x z ^ 2) ∂μₕ) *
        ∫ x, (∫ z in Icc a b, ‖∇ (fun y ↦ d y z) x‖ ^ 2) ∂μₕ := by
  obtain ⟨hd_diff, hd_fderiv_cont⟩ := continuous_fderiv_left_of_contDiff_one hd
  exact integral_sq_setIntegral_sq_le_gradient μₕ hab hE hd.continuous hd_diff hd_fderiv_cont
    hd_supp

end AnisotropicGradient

/-! ### Vertical-oscillation mode and frequency-independent anisotropic witness -/

section VerticalOscillationMode

/-- Separated horizontal–vertical cosine mode
$g_k(x, z) = \bigl(\chi(x)\cos(k\pi(z - a)/(b - a))\bigr)\,e_0$ at vertical mode frequency
$k \in \mathbb{N}$ along $[a, b]$. -/
def verticalOscillationMode {Eₕ F : Type*} [SMul ℝ F]
    (a b : ℝ) (χ : Eₕ → ℝ) (e₀ : F) (k : ℕ) (x : Eₕ) (z : ℝ) : F :=
  (χ x * Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a))) • e₀

/-- Definitional expansion of `verticalOscillationMode`. -/
theorem verticalOscillationMode_def {Eₕ F : Type*} [SMul ℝ F]
    (a b : ℝ) (χ : Eₕ → ℝ) (e₀ : F) (k : ℕ) :
    verticalOscillationMode a b χ e₀ k =
      fun x z ↦ (χ x * Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a))) • e₀ := rfl

/-- Pointwise evaluation of `verticalOscillationMode` at `(x, z)`. -/
@[simp, grind =]
theorem verticalOscillationMode_apply {Eₕ F : Type*} [SMul ℝ F]
    (a b : ℝ) (χ : Eₕ → ℝ) (e₀ : F) (k : ℕ) (x : Eₕ) (z : ℝ) :
    verticalOscillationMode a b χ e₀ k x z =
      (χ x * Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a))) • e₀ := rfl

/-- When the horizontal cutoff $\chi : E_h \to \mathbb{R}$ is smooth ($C^\infty$), the uncurried
vertical-oscillation mode $(x, z) \mapsto g_k(x, z)$ is jointly smooth on $E_h \times \mathbb{R}$.
-/
theorem contDiff_verticalOscillationMode_uncurry {Eₕ F : Type*}
    [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) {χ : Eₕ → ℝ} (hχ : ContDiff ℝ ∞ χ) (e₀ : F) (k : ℕ) :
    ContDiff ℝ ∞ (verticalOscillationMode a b χ e₀ k).uncurry := by
  have hcos : ContDiff ℝ ∞ (fun p : Eₕ × ℝ ↦
      Real.cos ((k : ℝ) * Real.pi * (p.2 - a) / (b - a))) :=
    Real.contDiff_cos.comp
      ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).div_const _)
  change ContDiff ℝ ∞ (fun p : Eₕ × ℝ ↦
    (χ p.1 * Real.cos ((k : ℝ) * Real.pi * (p.2 - a) / (b - a))) • e₀)
  exact ((hχ.comp contDiff_fst).mul hcos).smul contDiff_const

/-- Exact vertical $L^2([a, b]; F)$ energy identity for `verticalOscillationMode` at every integer
frequency $k \ge 1$ when $a < b$: the integral $\int_{[a, b]} \|g_k(x, z)\|^2\,dz =
\frac{b - a}{2}\,\chi(x)^2\,\|e_0\|^2$ is independent of $k$. -/
theorem setIntegral_norm_verticalOscillationMode_sq {Eₕ F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) (χ : Eₕ → ℝ) (e₀ : F) {k : ℕ} (hk : 1 ≤ k) (x : Eₕ) :
    ∫ z in Icc a b, ‖verticalOscillationMode a b χ e₀ k x z‖ ^ 2 =
      (b - a) / 2 * (χ x ^ 2 * ‖e₀‖ ^ 2) := by
  have hpt : ∀ z, ‖verticalOscillationMode a b χ e₀ k x z‖ ^ 2 =
      Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a)) ^ 2 * (χ x ^ 2 * ‖e₀‖ ^ 2) := fun z ↦ by
    rw [verticalOscillationMode_apply, norm_smul, Real.norm_eq_abs, mul_pow, abs_mul, mul_pow,
      sq_abs, sq_abs]
    ring
  simp_rw [hpt]
  rw [integral_mul_const, setIntegral_cos_nat_sq_scaled hab hk]

/-- Exact vertical $L^2([a, b])$ horizontal-derivative energy identity for
`verticalOscillationMode` at every integer frequency $k \ge 1$ when $a < b$:
$\int_{[a, b]} \|D_h(g_k(\cdot, z))(x)\|^2\,dz = \frac{b - a}{2}\,\|D\chi(x)\|^2\,\|e_0\|^2$,
completely independent of $k$. -/
theorem setIntegral_norm_fderiv_verticalOscillationMode_sq {Eₕ F : Type*}
    [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) {χ : Eₕ → ℝ} (hχ : Differentiable ℝ χ)
    (e₀ : F) {k : ℕ} (hk : 1 ≤ k) (x : Eₕ) :
    ∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ verticalOscillationMode a b χ e₀ k y z) x‖ ^ 2 =
      (b - a) / 2 * (‖fderiv ℝ χ x‖ ^ 2 * ‖e₀‖ ^ 2) := by
  have hpt : ∀ z, ‖fderiv ℝ (fun y ↦ verticalOscillationMode a b χ e₀ k y z) x‖ ^ 2 =
      Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a)) ^ 2 *
        (‖fderiv ℝ χ x‖ ^ 2 * ‖e₀‖ ^ 2) := fun z ↦ by
    have hfd : HasFDerivAt (fun y ↦ verticalOscillationMode a b χ e₀ k y z)
        ((Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a))) • ((fderiv ℝ χ x).smulRight e₀)) x := by
      have h1 : HasFDerivAt (fun y ↦ χ y * Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a)))
          (Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a)) • fderiv ℝ χ x) x := by
        simpa [mul_comm] using (hχ x).hasFDerivAt.mul_const
          (Real.cos ((k : ℝ) * Real.pi * (z - a) / (b - a)))
      refine (h1.smul_const e₀).congr_fderiv ?_
      ext v
      simp [smul_smul, mul_comm]
    rw [hfd.fderiv, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
      mul_pow, sq_abs, mul_pow]
  simp_rw [hpt]
  rw [integral_mul_const, setIntegral_cos_nat_sq_scaled hab hk]

/-- Exact vertical Dirichlet energy identity for `verticalOscillationMode` at every integer
frequency $k \ge 1$ when $a < b$:
$\int_{[a, b]} \|\partial_z g_k(x, z)\|^2\,dz = k^2 \frac{\pi^2}{2(b - a)}\,\chi(x)^2\,\|e_0\|^2$,
exhibiting quadratic $k^2$ growth in the vertical frequency $k$. -/
theorem setIntegral_norm_deriv_verticalOscillationMode_sq {Eₕ F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) (χ : Eₕ → ℝ) (e₀ : F) {k : ℕ} (hk : 1 ≤ k) (x : Eₕ) :
    ∫ z in Icc a b, ‖deriv (verticalOscillationMode a b χ e₀ k x) z‖ ^ 2 =
      (k : ℝ) ^ 2 * (Real.pi ^ 2 / (2 * (b - a)) * (χ x ^ 2 * ‖e₀‖ ^ 2)) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hpt : ∀ z, ‖deriv (verticalOscillationMode a b χ e₀ k x) z‖ ^ 2 =
      Real.sin ((k : ℝ) * Real.pi * (z - a) / (b - a)) ^ 2 *
        (((k : ℝ) * Real.pi / (b - a)) ^ 2 * (χ x ^ 2 * ‖e₀‖ ^ 2)) := fun z ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ (k : ℝ) * Real.pi * (r - a) / (b - a))
        ((k : ℝ) * Real.pi / (b - a)) z := by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - a) 1 z := (hasDerivAt_id z).sub_const a
      simpa [mul_one, mul_div_assoc] using
        (hsub.const_mul ((k : ℝ) * Real.pi)).div_const (b - a)
    have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * (r - a) / (b - a)))
        (-Real.sin ((k : ℝ) * Real.pi * (z - a) / (b - a)) * ((k : ℝ) * Real.pi / (b - a))) z :=
      (Real.hasDerivAt_cos _).comp z hlin
    have hmul : HasDerivAt (fun r : ℝ ↦ χ x * Real.cos ((k : ℝ) * Real.pi * (r - a) / (b - a)))
        (-(χ x * Real.sin ((k : ℝ) * Real.pi * (z - a) / (b - a)) *
          ((k : ℝ) * Real.pi / (b - a)))) z :=
      (hcos.const_mul (χ x)).congr_deriv (by ring)
    have hsmul : deriv (verticalOscillationMode a b χ e₀ k x) z =
        (-(χ x * Real.sin ((k : ℝ) * Real.pi * (z - a) / (b - a)) *
          ((k : ℝ) * Real.pi / (b - a)))) • e₀ := by
      simpa [verticalOscillationMode_def] using (hmul.smul_const e₀).deriv
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, abs_mul, abs_mul, mul_pow, mul_pow,
      sq_abs, sq_abs, sq_abs]
    ring
  simp_rw [hpt]
  rw [integral_mul_const, setIntegral_sin_nat_sq_scaled hab hk]
  field_simp

end VerticalOscillationMode

section VerticalOscillationWitness

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]
  [MeasurableSpace Eₕ] [BorelSpace Eₕ] (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Active vertical-oscillation witness for the Cao–Titi–Kukavica–Ziane anisotropic $L^4_h L^2_z$
inequality: on any two-dimensional real normed space $E_h$ ($\dim_{\mathbb{R}} E_h = 2$) with
additive Haar measure $\mu_h$, nontrivial real inner product space $F$, and slab $a < b$, there
exist a smooth horizontally compactly supported cutoff $\chi : E_h \to \mathbb{R}$, a nonzero
amplitude $e_0 \in F$, a compact support set $K \subseteq E_h$, and strictly positive constants
$M_4, M_0, M_h, M_z > 0$ independent of $k$ such that for every vertical frequency $k \ge 1$,
$g_k = \text{`verticalOscillationMode`}\ a\ b\ \chi\ e_0\ k$ satisfies all hypotheses of
`integral_sq_setIntegral_norm_sq_le`, has $k$-independent $L^4_h L^2_z$, $L^2_h L^2_z$, and
horizontal-derivative energies $M_4 \le 4\,G_{\mu_h}\,M_0\,M_h$, and yet has vertical Dirichlet
energy $\int_{E_h}\int_{[a, b]} \|\partial_z g_k(x, z)\|^2\,dz\,d\mu_h(x) = k^2\,M_z$ growing
quadratically with $k$. -/
theorem exists_vertical_oscillation_anisotropic_ladyzhenskaya_witness [Nontrivial F]
    {a b : ℝ} (hab : a < b) (hE : Module.finrank ℝ Eₕ = 2) :
    ∃ (χ : Eₕ → ℝ) (e₀ : F) (K : Set Eₕ) (M₄ M₀ Mₕ Mz : ℝ),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ e₀ ≠ 0 ∧ IsCompact K ∧
      0 < M₄ ∧ 0 < M₀ ∧ 0 < Mₕ ∧ 0 < Mz ∧
      M₄ ≤ 4 * (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) * M₀ * Mₕ ∧
      ∀ k : ℕ, 1 ≤ k →
        let g := verticalOscillationMode a b χ e₀ k
        ContDiff ℝ ∞ g.uncurry ∧
        (∀ x ∉ K, ∀ z ∈ Icc a b, g x z = 0) ∧
        (∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ^ 2 ∂μₕ = M₄) ∧
        (∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ∂μₕ = M₀) ∧
        (∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ = Mₕ) ∧
        (∫ x, (∫ z in Icc a b, ‖deriv (g x) z‖ ^ 2) ∂μₕ = (k : ℝ) ^ 2 * Mz) := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : F)
  obtain ⟨χ, -, hχ_supp, hχ_smooth, -, hχ0⟩ :=
    exists_contDiff_tsupport_subset (s := ball (0 : Eₕ) 1) (x := 0) (n := (⊤ : ℕ∞))
      (ball_mem_nhds 0 one_pos)
  let K : Set Eₕ := tsupport χ
  have hK : IsCompact K := hχ_supp
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have he₀_pos : 0 < ‖e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he₀)
  have hχ2_cont : Continuous (fun x ↦ χ x ^ 2) := hχ_smooth.continuous.pow 2
  have hχ4_cont : Continuous (fun x ↦ χ x ^ 4) := hχ_smooth.continuous.pow 4
  have hχ2_int : Integrable (fun x ↦ χ x ^ 2) μₕ :=
    hχ2_cont.integrable_of_hasCompactSupport (hχ_supp.comp_left (g := (· ^ 2)) (by simp))
  have hχ4_int : Integrable (fun x ↦ χ x ^ 4) μₕ :=
    hχ4_cont.integrable_of_hasCompactSupport (hχ_supp.comp_left (g := (· ^ 4)) (by simp))
  have hχ2_pos : 0 < ∫ x, χ x ^ 2 ∂μₕ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hχ2_int]
    exact hχ2_cont.isOpen_support.measure_pos μₕ ⟨0, by simp [Function.mem_support, hχ0]⟩
  have hχ4_pos : 0 < ∫ x, χ x ^ 4 ∂μₕ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ by positivity) hχ4_int]
    exact hχ4_cont.isOpen_support.measure_pos μₕ ⟨0, by simp [Function.mem_support, hχ0]⟩
  have hDχ_pos : 0 < ∫ x, ‖fderiv ℝ χ x‖ ^ 2 ∂μₕ := by
    have hnn : 0 ≤ ∫ x, ‖fderiv ℝ χ x‖ ^ 2 ∂μₕ := integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn fun hzero ↦ ?_
    have hlady := integral_pow_four_le_four_mul_gns_mul μₕ hE (hχ_smooth.of_le (by simp)) hχ_supp
    rw [← hzero, mul_zero] at hlady
    exact not_lt_of_ge hlady hχ4_pos
  let M₄ : ℝ := ((b - a) / 2) ^ 2 * ‖e₀‖ ^ 4 * ∫ x, χ x ^ 4 ∂μₕ
  let M₀ : ℝ := (b - a) / 2 * ‖e₀‖ ^ 2 * ∫ x, χ x ^ 2 ∂μₕ
  let Mₕ : ℝ := (b - a) / 2 * ‖e₀‖ ^ 2 * ∫ x, ‖fderiv ℝ χ x‖ ^ 2 ∂μₕ
  let Mz : ℝ := Real.pi ^ 2 / (2 * (b - a)) * ‖e₀‖ ^ 2 * ∫ x, χ x ^ 2 ∂μₕ
  have hM₄_pos : 0 < M₄ := by positivity
  have hM₀_pos : 0 < M₀ := by positivity
  have hMₕ_pos : 0 < Mₕ := by positivity
  have hMz_pos : 0 < Mz := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have h_eval : ∀ k : ℕ, 1 ≤ k →
      let g := verticalOscillationMode a b χ e₀ k
      ContDiff ℝ ∞ g.uncurry ∧
      (∀ x ∉ K, ∀ z ∈ Icc a b, g x z = 0) ∧
      (∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ^ 2 ∂μₕ = M₄) ∧
      (∫ x, (∫ z in Icc a b, ‖g x z‖ ^ 2) ∂μₕ = M₀) ∧
      (∫ x, (∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ g y z) x‖ ^ 2) ∂μₕ = Mₕ) ∧
      (∫ x, (∫ z in Icc a b, ‖deriv (g x) z‖ ^ 2) ∂μₕ = (k : ℝ) ^ 2 * Mz) := by
    intro k hk
    dsimp only
    refine ⟨contDiff_verticalOscillationMode_uncurry a b hχ_smooth e₀ k, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hxK z _
      have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hxK
      simp [verticalOscillationMode_apply, hχx]
    · have hpt : ∀ x,
          (∫ z in Icc a b, ‖verticalOscillationMode a b χ e₀ k x z‖ ^ 2) ^ 2 =
            (((b - a) / 2) ^ 2 * ‖e₀‖ ^ 4) * χ x ^ 4 := fun x ↦ by
        rw [setIntegral_norm_verticalOscillationMode_sq hab χ e₀ hk x]
        ring
      simp_rw [hpt, integral_const_mul, M₄]
    · have hpt : ∀ x,
          ∫ z in Icc a b, ‖verticalOscillationMode a b χ e₀ k x z‖ ^ 2 =
            ((b - a) / 2 * ‖e₀‖ ^ 2) * χ x ^ 2 := fun x ↦ by
        rw [setIntegral_norm_verticalOscillationMode_sq hab χ e₀ hk x]
        ring
      simp_rw [hpt, integral_const_mul, M₀]
    · have hpt : ∀ x,
          ∫ z in Icc a b, ‖fderiv ℝ (fun y ↦ verticalOscillationMode a b χ e₀ k y z) x‖ ^ 2 =
            ((b - a) / 2 * ‖e₀‖ ^ 2) * ‖fderiv ℝ χ x‖ ^ 2 := fun x ↦ by
        rw [setIntegral_norm_fderiv_verticalOscillationMode_sq hab
          (hχ_smooth.differentiable (by simp)) e₀ hk x]
        ring
      simp_rw [hpt, integral_const_mul, Mₕ]
    · have hpt : ∀ x,
          ∫ z in Icc a b, ‖deriv (verticalOscillationMode a b χ e₀ k x) z‖ ^ 2 =
            ((k : ℝ) ^ 2 * (Real.pi ^ 2 / (2 * (b - a)) * ‖e₀‖ ^ 2)) * χ x ^ 2 := fun x ↦ by
        rw [setIntegral_norm_deriv_verticalOscillationMode_sq hab χ e₀ hk x]
        ring
      simp_rw [hpt, integral_const_mul, Mz, mul_assoc]
  have hM_bound : M₄ ≤ 4 * (lintegralPowLePowLIntegralFDerivConst μₕ 2 : ℝ) * M₀ * Mₕ := by
    obtain ⟨hg1_smooth, hg1_supp, h1_M₄, h1_M₀, h1_Mₕ, -⟩ := h_eval 1 le_rfl
    rw [← h1_M₄, ← h1_M₀, ← h1_Mₕ]
    exact integral_sq_setIntegral_norm_sq_le_of_contDiff μₕ hab.le hE
      (hg1_smooth.of_le (by simp)) ⟨K, hK, hg1_supp⟩
  exact ⟨χ, e₀, K, M₄, M₀, Mₕ, Mz, hχ_smooth, hχ_supp, he₀, hK,
    hM₄_pos, hM₀_pos, hMₕ_pos, hMz_pos, hM_bound, h_eval⟩

end VerticalOscillationWitness

end TauCeti.PDE
