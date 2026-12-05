module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusRepresentation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Unitary Gauge Action and Radius-$1/2$ Centering Bound on $A_\theta$

This module constructs the unitary diagonal gauge operators $U_t$ on
$\ell^2(\mathbb{Z} \times \mathbb{Z}, \mathbb{C})$, the smooth two-torus gauge `⋆`-automorphisms
on `TauCeti.SmoothNoncommutativeTorus θ`, and the induced strongly continuous isometric gauge
action $\alpha_t$ on `cstarSubalgebra θ`. It also develops weighted gauge-averaging operators
over $[-1/2, 1/2]^2$, proves that averaging $\alpha_t(T)$ projects onto $\tilde{\tau}_\theta(T) 1$,
and establishes the radius-$1/2$ centering estimate for gauge-Lipschitz elements of $A_\theta$.

## Main declarations

* `TauCeti.SmoothNoncommutativeTorus.gaugeUnitary`,
  `TauCeti.SmoothNoncommutativeTorus.gaugeTranslate`,
  `TauCeti.SmoothNoncommutativeTorus.cstarGaugeAut`: unitary diagonal gauge operators $U_t$, smooth
  gauge translations, and strongly continuous isometric `⋆`-automorphisms $\alpha_t$ on $A_\theta$.
* `TauCeti.SmoothNoncommutativeTorus.gaugeAverageCLM`,
  `TauCeti.SmoothNoncommutativeTorus.norm_doubleIntegral_prod_smul_sub_le`,
  `TauCeti.SmoothNoncommutativeTorus.integral_cstarGaugeAut_eq_vacuumState_smul_one`,
  `TauCeti.SmoothNoncommutativeTorus.norm_sub_vacuumState_smul_one_le`: weighted gauge-averaging
  operators, product-kernel Lipschitz error bound, vacuum-projection integral identity, and
  radius-$1/2$ centered norm bound.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology WeakDual
open scoped ComplexConjugate ENNReal FourierTransform lp

namespace TauCeti.SmoothNoncommutativeTorus

/-! ### 1. Unitary Gauge Operators and Strongly Continuous Gauge Action $\alpha_t$ -/

section GaugeAction

private def gaugeMulLp (φ : ℤ × ℤ → Circle) (ξ : ℓ^2(ℤ × ℤ, ℂ)) : ℓ^2(ℤ × ℤ, ℂ) :=
  ⟨fun x ↦ (φ x : ℂ) * ξ x, memℓp_gen <| by
    convert (lp.memℓp ξ).summable (by norm_num) using 2 with x
    rw [norm_mul, Circle.norm_coe, one_mul]⟩

private theorem norm_gaugeMulLp (φ : ℤ × ℤ → Circle) (ξ : ℓ^2(ℤ × ℤ, ℂ)) :
    ‖gaugeMulLp φ ξ‖ = ‖ξ‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) ?_
  dsimp only; rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
  exact tsum_congr fun x ↦ by dsimp [gaugeMulLp]; rw [norm_mul, Circle.norm_coe, one_mul]

/-- The unitary diagonal gauge operator $U_t$ on `ℓ^2(ℤ × ℤ, ℂ)` multiplying the `x`-th
coordinate by $e^{2\pi i (t_1 x_1 + t_2 x_2)}$. -/
def gaugeUnitary (t : ℝ × ℝ) : ℓ^2(ℤ × ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ^2(ℤ × ℤ, ℂ) where
  toFun := gaugeMulLp fun x ↦ 𝐞 (t.1 * x.1 + t.2 * x.2)
  invFun := gaugeMulLp fun x ↦ 𝐞 (-(t.1 * x.1 + t.2 * x.2))
  map_add' ξ η := by ext x; exact mul_add _ (ξ x) (η x)
  map_smul' c ξ := by ext x; exact mul_left_comm _ c (ξ x)
  left_inv ξ := by
    ext x; dsimp [gaugeMulLp]; rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  right_inv ξ := by
    ext x; dsimp [gaugeMulLp]; rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  norm_map' := norm_gaugeMulLp _

/-- Pointwise evaluation formula for `gaugeUnitary`. -/
@[simp, grind =] theorem gaugeUnitary_apply (t : ℝ × ℝ) (ξ : ℓ^2(ℤ × ℤ, ℂ)) (x : ℤ × ℤ) :
    gaugeUnitary t ξ x = (𝐞 (t.1 * x.1 + t.2 * x.2) : ℂ) * ξ x := by rfl

/-- Pointwise evaluation formula for the inverse unitary gauge operator `(gaugeUnitary t).symm`. -/
@[simp, grind =] theorem gaugeUnitary_symm_apply (t : ℝ × ℝ) (ξ : ℓ^2(ℤ × ℤ, ℂ)) (x : ℤ × ℤ) :
    (gaugeUnitary t).symm ξ x = (𝐞 (-(t.1 * x.1 + t.2 * x.2)) : ℂ) * ξ x := by rfl

/-- At `t = 0`, `gaugeUnitary 0` is the identity linear isometry on `ℓ^2(ℤ × ℤ, ℂ)`. -/
@[simp] theorem gaugeUnitary_zero : gaugeUnitary 0 = LinearIsometryEquiv.refl ℂ ℓ^2(ℤ × ℤ, ℂ) := by
  ext ξ x; simp

/-- Inversion of `gaugeUnitary t` agrees with negating the gauge parameter `t`. -/
theorem gaugeUnitary_symm_eq_neg (t : ℝ × ℝ) : (gaugeUnitary t).symm = gaugeUnitary (-t) := by
  ext ξ x; simp [neg_add_rev, add_comm]

/-- Group law `gaugeUnitary (s + t) = (gaugeUnitary s).trans (gaugeUnitary t)`. -/
theorem gaugeUnitary_add (s t : ℝ × ℝ) :
    gaugeUnitary (s + t) = (gaugeUnitary s).trans (gaugeUnitary t) := by
  ext ξ x; simp only [gaugeUnitary_apply, LinearIsometryEquiv.trans_apply, Prod.fst_add,
    Prod.snd_add, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]; congr 3; ring

variable {θ : ℝ}

private def gaugeTranslateFun (θ : ℝ) (φ : ℤ × ℤ → Circle)
    (a : SmoothNoncommutativeTorus θ) : SmoothNoncommutativeTorus θ where
  coeff x := (φ x : ℂ) * a.coeff x
  isRapidDecay_coeff := a.isRapidDecay_coeff.mul_left_of_norm_le (C := 1) (n := 0) fun _ ↦ by simp

variable (θ) in
/-- The smooth two-torus **gauge `⋆`-automorphism** on `SmoothNoncommutativeTorus θ` multiplying
the Fourier coefficient at `x` by $e^{2\pi i (t_1 x_1 + t_2 x_2)}$. -/
def gaugeTranslate (t : ℝ × ℝ) :
    SmoothNoncommutativeTorus θ ≃⋆ₐ[ℂ] SmoothNoncommutativeTorus θ where
  toFun := gaugeTranslateFun θ fun x ↦ 𝐞 (t.1 * x.1 + t.2 * x.2)
  invFun := gaugeTranslateFun θ fun x ↦ 𝐞 (-(t.1 * x.1 + t.2 * x.2))
  left_inv a := by
    ext x; dsimp [gaugeTranslateFun]; rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  right_inv a := by
    ext x; dsimp [gaugeTranslateFun]; rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  map_mul' a b := by
    ext x; dsimp [gaugeTranslateFun]; rw [coeff_mul, ← tsum_mul_left]; refine tsum_congr fun y ↦ ?_
    have hphase : (𝐞 (t.1 * y.1 + t.2 * y.2) : ℂ) *
        (𝐞 (t.1 * (x - y).1 + t.2 * (x - y).2) : ℂ) = (𝐞 (t.1 * x.1 + t.2 * x.2) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]; congr 2
      push_cast [Prod.fst_sub, Prod.snd_sub]; ring
    linear_combination (a.coeff y * b.coeff (x - y) * (twist θ y (x - y) : ℂ)) * hphase.symm
  map_add' a b := by ext x; simp [gaugeTranslateFun, mul_add]
  map_smul' c a := by ext x; simp [gaugeTranslateFun, mul_left_comm]
  map_star' a := by
    ext x
    change (𝐞 (t.1 * x.1 + t.2 * x.2) : ℂ) * (conj (a.coeff (-x)) * (twist θ x x : ℂ)) =
      conj ((𝐞 (t.1 * (-x).1 + t.2 * (-x).2) : ℂ) * a.coeff (-x)) * (twist θ x x : ℂ)
    rw [map_mul, Circle.starRingEnd_addChar, show -(t.1 * (-x).1 + t.2 * (-x).2) =
      t.1 * x.1 + t.2 * x.2 by push_cast [Prod.fst_neg, Prod.snd_neg]; ring, mul_assoc]

/-- Coefficient formula for `gaugeTranslate`. -/
@[simp, grind =] theorem coeff_gaugeTranslate (t : ℝ × ℝ) (a : SmoothNoncommutativeTorus θ)
    (x : ℤ × ℤ) :
    (gaugeTranslate θ t a).coeff x = (𝐞 (t.1 * x.1 + t.2 * x.2) : ℂ) * a.coeff x := by rfl

/-- Coefficient formula for the inverse smooth gauge automorphism `(gaugeTranslate θ t).symm`. -/
@[simp, grind =] theorem coeff_gaugeTranslate_symm (t : ℝ × ℝ) (a : SmoothNoncommutativeTorus θ)
    (x : ℤ × ℤ) :
    ((gaugeTranslate θ t).symm a).coeff x = (𝐞 (-(t.1 * x.1 + t.2 * x.2)) : ℂ) * a.coeff x := by rfl

/-- At `t = 0`, `gaugeTranslate θ 0` is the identity `⋆`-automorphism. -/
@[simp] theorem gaugeTranslate_zero :
    gaugeTranslate θ 0 = StarAlgEquiv.refl ℂ (SmoothNoncommutativeTorus θ) := by ext a x; simp

/-- Action of `gaugeTranslate θ t` on a single Fourier mode `single x c`. -/
@[simp, grind =] theorem gaugeTranslate_single (t : ℝ × ℝ) (x : ℤ × ℤ) (c : ℂ) :
    gaugeTranslate θ t (single x c) = single x ((𝐞 (t.1 * x.1 + t.2 * x.2) : ℂ) * c) := by
  ext y; rcases eq_or_ne y x with rfl | hy <;> simp [*]

/-- **Gauge covariance of `leftRegularRep`**: conjugating `leftRegularRep θ a` by `gaugeUnitary t`
implements `gaugeTranslate θ t a`. -/
theorem conjStarAlgEquiv_gaugeUnitary_leftRegularRep (t : ℝ × ℝ)
    (a : SmoothNoncommutativeTorus θ) :
    (gaugeUnitary t).conjStarAlgEquiv (leftRegularRep θ a) =
      leftRegularRep θ (gaugeTranslate θ t a) := by
  ext ξ x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, gaugeUnitary_apply,
    leftRegularRep_apply_coe, leftRegularRep_apply_coe, ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  rw [gaugeUnitary_symm_apply, coeff_gaugeTranslate]
  have hphase : (𝐞 (t.1 * x.1 + t.2 * x.2) : ℂ) *
      (𝐞 (-(t.1 * (x - y).1 + t.2 * (x - y).2)) : ℂ) = (𝐞 (t.1 * y.1 + t.2 * y.2) : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]; congr 2
    push_cast [Prod.fst_sub, Prod.snd_sub]; ring
  linear_combination (a.coeff y * ξ (x - y) * (twist θ y (x - y) : ℂ)) * hphase

/-- `cstarSubalgebra θ` is invariant under conjugation by `gaugeUnitary t`. -/
theorem conjStarAlgEquiv_gaugeUnitary_mem_cstarSubalgebra (t : ℝ × ℝ)
    {T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)} (hT : T ∈ cstarSubalgebra θ) :
    (gaugeUnitary t).conjStarAlgEquiv T ∈ cstarSubalgebra θ := by
  rw [cstarSubalgebra_def] at hT ⊢
  refine map_mem_closure (StarAlgEquiv.isometry (gaugeUnitary t).conjStarAlgEquiv).continuous hT ?_
  rintro _ ⟨a, rfl⟩
  change (gaugeUnitary t).conjStarAlgEquiv (leftRegularRep θ a) ∈ (leftRegularRep θ).range
  rw [conjStarAlgEquiv_gaugeUnitary_leftRegularRep]; exact ⟨gaugeTranslate θ t a, rfl⟩

variable (θ) in
/-- The **gauge `⋆`-automorphism** $\alpha_t$ on `cstarSubalgebra θ` induced by unitary
conjugation with `gaugeUnitary t`. -/
def cstarGaugeAut (t : ℝ × ℝ) : cstarSubalgebra θ ≃⋆ₐ[ℂ] cstarSubalgebra θ where
  toFun T := ⟨(gaugeUnitary t).conjStarAlgEquiv (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)),
    conjStarAlgEquiv_gaugeUnitary_mem_cstarSubalgebra t T.2⟩
  invFun T := ⟨(gaugeUnitary t).symm.conjStarAlgEquiv (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)),
    gaugeUnitary_symm_eq_neg t ▸ conjStarAlgEquiv_gaugeUnitary_mem_cstarSubalgebra (-t) T.2⟩
  left_inv T := Subtype.ext <| by
    dsimp; rw [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply]
  right_inv T := Subtype.ext <| by
    dsimp; rw [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.apply_symm_apply]
  map_mul' S T := Subtype.ext (map_mul (gaugeUnitary t).conjStarAlgEquiv _ _)
  map_add' S T := Subtype.ext (map_add (gaugeUnitary t).conjStarAlgEquiv _ _)
  map_smul' c T := Subtype.ext (map_smul (gaugeUnitary t).conjStarAlgEquiv c _)
  map_star' T := Subtype.ext (map_star (gaugeUnitary t).conjStarAlgEquiv _)

/-- Coercion characterization of `cstarGaugeAut`. -/
@[simp, grind =] theorem coe_cstarGaugeAut_apply (t : ℝ × ℝ) (T : cstarSubalgebra θ) :
    (cstarGaugeAut θ t T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) =
      (gaugeUnitary t).conjStarAlgEquiv (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) := by rfl

/-- Coercion characterization of the inverse gauge `⋆`-automorphism `(cstarGaugeAut θ t).symm`. -/
@[simp, grind =] theorem coe_cstarGaugeAut_symm_apply (t : ℝ × ℝ) (T : cstarSubalgebra θ) :
    ((cstarGaugeAut θ t).symm T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) =
      (gaugeUnitary t).symm.conjStarAlgEquiv (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) := by rfl

/-- `cstarGaugeAut θ t` intertwines `toCStarSubalgebra θ` with `gaugeTranslate θ t`. -/
@[simp, grind =] theorem cstarGaugeAut_toCStarSubalgebra (t : ℝ × ℝ)
    (a : SmoothNoncommutativeTorus θ) :
    cstarGaugeAut θ t (toCStarSubalgebra θ a) = toCStarSubalgebra θ (gaugeTranslate θ t a) :=
  Subtype.ext (by
    rw [coe_cstarGaugeAut_apply, coe_toCStarSubalgebra, coe_toCStarSubalgebra,
      conjStarAlgEquiv_gaugeUnitary_leftRegularRep])

/-- Each `cstarGaugeAut θ t` is isometric on `cstarSubalgebra θ`. -/
@[grind =] theorem norm_cstarGaugeAut_apply (t : ℝ × ℝ) (T : cstarSubalgebra θ) :
    ‖cstarGaugeAut θ t T‖ = ‖T‖ :=
  StarAlgEquiv.norm_map (gaugeUnitary t).conjStarAlgEquiv
    (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))

/-- At `t = 0`, `cstarGaugeAut θ 0` is the identity `⋆`-automorphism on `cstarSubalgebra θ`. -/
@[simp] theorem cstarGaugeAut_zero :
    cstarGaugeAut θ 0 = StarAlgEquiv.refl ℂ (cstarSubalgebra θ) := by
  ext T : 1; apply Subtype.ext; simp

/-- Group action law `cstarGaugeAut θ (s + t) T = cstarGaugeAut θ t (cstarGaugeAut θ s T)`. -/
theorem cstarGaugeAut_add (s t : ℝ × ℝ) (T : cstarSubalgebra θ) :
    cstarGaugeAut θ (s + t) T = cstarGaugeAut θ t (cstarGaugeAut θ s T) := by
  apply Subtype.ext; simp [gaugeUnitary_add, LinearIsometryEquiv.conjStarAlgEquiv_trans]

/-- Each `cstarGaugeAut θ t` is operator-norm continuous on `cstarSubalgebra θ`. -/
@[fun_prop] theorem continuous_cstarGaugeAut_right (t : ℝ × ℝ) : Continuous (cstarGaugeAut θ t) :=
  (Isometry.of_dist_eq fun S T ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_cstarGaugeAut_apply]).continuous

/-- **Strong continuity of the gauge action**: `t ↦ cstarGaugeAut θ t T` is norm-continuous on
`ℝ × ℝ` for every `T : cstarSubalgebra θ`. -/
@[fun_prop] theorem continuous_cstarGaugeAut_left (T : cstarSubalgebra θ) :
    Continuous fun t : ℝ × ℝ ↦ cstarGaugeAut θ t T := by
  have hsmooth (a : SmoothNoncommutativeTorus θ) :
      Continuous fun t : ℝ × ℝ ↦ cstarGaugeAut θ t (toCStarSubalgebra θ a) := by
    refine continuous_iff_continuousAt.2 fun t₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hpt (x : ℤ × ℤ) : Tendsto (fun t : ℝ × ℝ ↦
        ‖((𝐞 (t.1 * x.1 + t.2 * x.2) : ℂ) - (𝐞 (t₀.1 * x.1 + t₀.2 * x.2) : ℂ)) * a.coeff x‖)
        (𝓝 t₀) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun t : ℝ × ℝ ↦
        ‖((𝐞 (t.1 * x.1 + t.2 * x.2) : ℂ) - (𝐞 (t₀.1 * x.1 + t₀.2 * x.2) : ℂ)) *
          a.coeff x‖).tendsto t₀
    have htsum : Tendsto (fun t : ℝ × ℝ ↦ ∑' x : ℤ × ℤ,
        ‖((𝐞 (t.1 * x.1 + t.2 * x.2) : ℂ) - (𝐞 (t₀.1 * x.1 + t₀.2 * x.2) : ℂ)) * a.coeff x‖)
        (𝓝 t₀) (𝓝 0) := by
      simpa using tendsto_tsum_of_dominated_convergence
        (a.isRapidDecay_coeff.summable_norm.mul_left 2) hpt (Eventually.of_forall fun _ _ ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
          exact mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two]))
            (norm_nonneg _))
    filter_upwards [htsum.eventually (gt_mem_nhds hε)] with t ht
    rw [dist_eq_norm, cstarGaugeAut_toCStarSubalgebra, cstarGaugeAut_toCStarSubalgebra,
      ← map_sub, norm_toCStarSubalgebra]
    exact (cstarNorm_le_tsum_norm_coeff _).trans_lt
      (by simpa only [coeff_sub, Pi.sub_apply, coeff_gaugeTranslate, sub_mul] using ht)
  refine continuous_iff_continuousAt.2 fun t₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 denseRange_toCStarSubalgebra T (ε / 3) (by linarith)
  filter_upwards [(hsmooth a).continuousAt.eventually
    (Metric.ball_mem_nhds _ (show 0 < ε / 3 by linarith))] with t ht
  have h1 : dist (cstarGaugeAut θ t T) (cstarGaugeAut θ t (toCStarSubalgebra θ a)) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, norm_cstarGaugeAut_apply, ← dist_eq_norm]
    exact ha
  have h3 : dist (cstarGaugeAut θ t₀ (toCStarSubalgebra θ a)) (cstarGaugeAut θ t₀ T) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, norm_cstarGaugeAut_apply, ← dist_eq_norm, dist_comm]
    exact ha
  linarith [dist_triangle4 (cstarGaugeAut θ t T) (cstarGaugeAut θ t (toCStarSubalgebra θ a))
    (cstarGaugeAut θ t₀ (toCStarSubalgebra θ a)) (cstarGaugeAut θ t₀ T), h1, Metric.mem_ball.1 ht,
    h3]

/-- Gauge invariance of the vacuum state `vacuumState θ` under `cstarGaugeAut θ t`. -/
@[simp, grind =] theorem vacuumState_cstarGaugeAut (t : ℝ × ℝ) (T : cstarSubalgebra θ) :
    vacuumState θ (cstarGaugeAut θ t T) = vacuumState θ T := by
  have he₀' : (gaugeUnitary t).symm (lp.single 2 (0 : ℤ × ℤ) (1 : ℂ)) = lp.single 2 0 1 := by
    ext x; rcases eq_or_ne x 0 with rfl | hx <;> simp [lp.single_apply, *]
  rw [vacuumState_eq_apply_single_zero, vacuumState_eq_apply_single_zero, coe_cstarGaugeAut_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, he₀', gaugeUnitary_apply]; simp

/-! ### 2. Gauge-Averaging Operators and Radius-$1/2$ Centering Bound -/

/-- Orthogonality of integer Fourier characters over `[-1/2, 1/2]`. -/
theorem intervalIntegral_fourierChar_int (k : ℤ) :
    ∫ s in (-1 / 2 : ℝ)..(1 / 2), (𝐞 (s * (k : ℤ)) : ℂ) = if k = 0 then 1 else 0 := by
  have h := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (fourier (T := (1 : ℝ)) 0) (-k) (-1 / 2)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  have h' : (if k = 0 then (1 : ℂ) else 0) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), fourier (T := (1 : ℝ)) k ↑x • fourier (T := (1 : ℝ)) 0 ↑x := by
    simpa only [fourierCoeff_fourier, Pi.single_apply, neg_eq_zero, neg_neg, one_div, inv_one,
      one_smul] using h
  refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans h'.symm
  rw [fourier_zero, smul_eq_mul, mul_one, fourier_coe_apply, Real.fourierChar_apply]
  congr 1; push_cast; ring

-- Polymorphic Banach-space integral helpers isolating `cstarSubalgebra θ` from `lp` diamonds.
private theorem doubleIntegral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → ℝ → E) (h : ∀ t₁ t₂ : ℝ, f t₁ t₂ = g t₁ t₂) :
    (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), f t₁ t₂) =
      ∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), g t₁ t₂ :=
  intervalIntegral.integral_congr fun t₁ _ ↦ intervalIntegral.integral_congr fun t₂ _ ↦ h t₁ t₂

private theorem doubleIntegral_prod_smul_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f₁ f₂ : ℝ → ℂ) (v : E) :
    (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), (f₁ t₁ * f₂ t₂) • v) =
      ((∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), f₁ t₁) * (∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), f₂ t₂)) • v := by
  simp_rw [mul_smul, intervalIntegral.integral_smul, intervalIntegral.integral_smul_const]

private def orbitAverageCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℝ × ℝ → E → E) (hadd : ∀ p u v, α p (u + v) = α p u + α p v)
    (hsmul : ∀ p (c : ℂ) v, α p (c • v) = c • α p v)
    (hcont : ∀ v : E, Continuous fun p : ℝ × ℝ ↦ α p v)
    (hnorm : ∀ (p : ℝ × ℝ) (v : E), ‖α p v‖ ≤ ‖v‖)
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) {B : ℝ}
    (hw_int : (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), ‖w (t₁, t₂)‖) ≤ B) :
    E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun v := ∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
        w (t₁, t₂) • α (t₁, t₂) v
      map_add' u v := by
        have hc (x : E) : Continuous fun p : ℝ × ℝ ↦ w p • α p x := hw.smul (hcont x)
        have hp (x : E) : Continuous fun t₁ : ℝ ↦
            ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), w (t₁, t₂) • α (t₁, t₂) x :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun t₁ t₂ ↦ w (t₁, t₂) • α (t₁, t₂) x) (hc x) (-1 / 2) (1 / 2)
        have hin (t₁ : ℝ) :
            (∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), w (t₁, t₂) • α (t₁, t₂) (u + v)) =
              (∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), w (t₁, t₂) • α (t₁, t₂) u) +
              (∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), w (t₁, t₂) • α (t₁, t₂) v) := by
          simp_rw [hadd, smul_add]; exact intervalIntegral.integral_add
            (((hc u).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
            (((hc v).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        simp_rw [hin]; exact intervalIntegral.integral_add ((hp u).intervalIntegrable _ _)
          ((hp v).intervalIntegrable _ _)
      map_smul' c v := by
        simp_rw [RingHom.id_apply, hsmul, smul_comm (w _) c, intervalIntegral.integral_smul] }
    B fun v ↦ by
      have hpw : Continuous fun t₁ : ℝ ↦ ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), ‖w (t₁, t₂)‖ :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun t₁ t₂ ↦ ‖w (t₁, t₂)‖) hw.norm (-1 / 2) (1 / 2)
      have hin (t₁ : ℝ) : ‖∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), w (t₁, t₂) • α (t₁, t₂) v‖ ≤
          (∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), ‖w (t₁, t₂)‖) * ‖v‖ := by
        refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
          (Eventually.of_forall fun t₂ _ ↦ ?_)
          (((hw.norm.comp (continuous_const.prodMk continuous_id)).mul
            continuous_const).intervalIntegrable _ _)).trans_eq
          (intervalIntegral.integral_mul_const _ _)
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hnorm (t₁, t₂) v) (norm_nonneg _)
      refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun t₁ _ ↦ hin t₁)
        ((hpw.mul continuous_const).intervalIntegrable _ _)).trans ?_
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right hw_int (norm_nonneg v)

private theorem norm_orbitAverageCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℝ × ℝ → E → E) (hadd : ∀ p u v, α p (u + v) = α p u + α p v)
    (hsmul : ∀ p (c : ℂ) v, α p (c • v) = c • α p v)
    (hcont : ∀ v : E, Continuous fun p : ℝ × ℝ ↦ α p v)
    (hnorm : ∀ (p : ℝ × ℝ) (v : E), ‖α p v‖ ≤ ‖v‖)
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) {B : ℝ} (hB : 0 ≤ B)
    (hw_int : (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), ‖w (t₁, t₂)‖) ≤ B) :
    ‖orbitAverageCLM α hadd hsmul hcont hnorm w hw hw_int‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

/-- Approximation bound for averaging a Lipschitz map `g : ℝ × ℝ → E` against a nonnegative
unit-mass product kernel `k(t₁) k(t₂)` on `[-1/2, 1/2]^2`. -/
theorem norm_doubleIntegral_prod_smul_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (k : ℝ → ℝ) (hk_cont : Continuous k)
    (hk_nn : ∀ s, 0 ≤ k s) (hk_int : ∫ s in (-1 / 2 : ℝ)..(1 / 2), k s = 1)
    (g : ℝ × ℝ → E) (hg : Continuous g) (v : E) {C : ℝ}
    (hlip : ∀ p : ℝ × ℝ, ‖g p - v‖ ≤ (|p.1| + |p.2|) * C) :
    ‖(∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
        ((k t₁ * k t₂ : ℝ) : ℂ) • g (t₁, t₂)) - v‖ ≤
      2 * (∫ s in (-1 / 2 : ℝ)..(1 / 2), k s * |s|) * C := by
  let w : ℝ × ℝ → ℂ := fun p ↦ ((k p.1 * k p.2 : ℝ) : ℂ)
  have hw : Continuous w := Complex.continuous_ofReal.comp
    ((hk_cont.comp continuous_fst).mul (hk_cont.comp continuous_snd))
  have hc_g : Continuous fun p : ℝ × ℝ ↦ w p • g p := hw.smul hg
  have hc_v : Continuous fun p : ℝ × ℝ ↦ w p • v := hw.smul continuous_const
  have hp_g : Continuous fun t₁ : ℝ ↦ ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), w (t₁, t₂) • g (t₁, t₂) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t₁ t₂ ↦ w (t₁, t₂) • g (t₁, t₂)) hc_g (-1 / 2) (1 / 2)
  have hp_v : Continuous fun t₁ : ℝ ↦ ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), w (t₁, t₂) • v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t₁ t₂ ↦ w (t₁, t₂) • v) hc_v (-1 / 2) (1 / 2)
  have hv_int : (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), w (t₁, t₂) • v) =
      v := by
    have hrew : (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), w (t₁, t₂) • v) =
        ∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
          (((k t₁ : ℝ) : ℂ) * ((k t₂ : ℝ) : ℂ)) • v := by simp_rw [w, Complex.ofReal_mul]
    rw [hrew, doubleIntegral_prod_smul_const, intervalIntegral.integral_ofReal, hk_int,
      Complex.ofReal_one, mul_one, one_smul]
  have hdiff : (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
        w (t₁, t₂) • g (t₁, t₂)) - v =
      ∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
        w (t₁, t₂) • (g (t₁, t₂) - v) := by
    nth_rw 1 [← hv_int]
    rw [← intervalIntegral.integral_sub (hp_g.intervalIntegrable _ _) (hp_v.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t₁ _ ↦ (intervalIntegral.integral_sub
        ((hc_g.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((hc_v.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm.trans
        (intervalIntegral.integral_congr fun t₂ _ ↦ (smul_sub _ _ _).symm)
  change ‖(∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
      w (t₁, t₂) • g (t₁, t₂)) - v‖ ≤ _; rw [hdiff]
  set I₁ : ℝ := ∫ s in (-1 / 2 : ℝ)..(1 / 2), k s * |s|
  have hin (t₁ : ℝ) : ‖∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), w (t₁, t₂) • (g (t₁, t₂) - v)‖ ≤
      (k t₁ * |t₁| + k t₁ * I₁) * C := by
    have hg_in : Continuous fun t₂ : ℝ ↦ (k t₁ * k t₂) * ((|t₁| + |t₂|) * C) := by fun_prop
    have ha1 : IntervalIntegrable (fun t₂ : ℝ ↦ (k t₁ * |t₁| * C) * k t₂)
        volume (-1 / 2) (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have ha2 : IntervalIntegrable (fun t₂ : ℝ ↦ (k t₁ * C) * (k t₂ * |t₂|))
        volume (-1 / 2) (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall fun t₂ _ ↦ ?_) (hg_in.intervalIntegrable _ _)).trans_eq ?_
    · dsimp only [w]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hk_nn _) (hk_nn _))]
      exact mul_le_mul_of_nonneg_left (hlip (t₁, t₂)) (mul_nonneg (hk_nn _) (hk_nn _))
    · rw [show (fun t₂ : ℝ ↦ (k t₁ * k t₂) * ((|t₁| + |t₂|) * C)) =
          fun t₂ : ℝ ↦ (k t₁ * |t₁| * C) * k t₂ + (k t₁ * C) * (k t₂ * |t₂|) by ext; ring,
        intervalIntegral.integral_add ha1 ha2, intervalIntegral.integral_const_mul, hk_int, mul_one,
        intervalIntegral.integral_const_mul]; ring
  have hg_out : Continuous fun t₁ : ℝ ↦ (k t₁ * |t₁| + k t₁ * I₁) * C := by fun_prop
  have hb1 : IntervalIntegrable (fun t₁ : ℝ ↦ (k t₁ * |t₁|) * C) volume (-1 / 2) (1 / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hb2 : IntervalIntegrable (fun t₁ : ℝ ↦ k t₁ * (I₁ * C)) volume (-1 / 2) (1 / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    (Eventually.of_forall fun t₁ _ ↦ hin t₁) (hg_out.intervalIntegrable _ _)).trans_eq ?_
  rw [show (fun t₁ : ℝ ↦ (k t₁ * |t₁| + k t₁ * I₁) * C) =
      fun t₁ : ℝ ↦ (k t₁ * |t₁|) * C + k t₁ * (I₁ * C) by ext; ring,
    intervalIntegral.integral_add hb1 hb2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, hk_int, one_mul]; ring

variable (θ) in
/-- Weighted gauge-averaging continuous linear operator on `cstarSubalgebra θ` integrating
`w (t₁, t₂) • cstarGaugeAut θ (t₁, t₂) T` over `[-1/2, 1/2]^2`. -/
def gaugeAverageCLM (w : ℝ × ℝ → ℂ) (hw : Continuous w) {B : ℝ}
    (hw_int : (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), ‖w (t₁, t₂)‖) ≤ B) :
    cstarSubalgebra θ →L[ℂ] cstarSubalgebra θ :=
  orbitAverageCLM (fun t T ↦ cstarGaugeAut θ t T) (fun t ↦ map_add (cstarGaugeAut θ t))
    (fun t ↦ map_smul (cstarGaugeAut θ t))
    continuous_cstarGaugeAut_left (fun t T ↦ (norm_cstarGaugeAut_apply t T).le) w hw hw_int

/-- Operator-norm bound `‖gaugeAverageCLM θ w hw hw_int‖ ≤ B` for `0 ≤ B`. -/
theorem norm_gaugeAverageCLM_le (θ : ℝ) (w : ℝ × ℝ → ℂ) (hw : Continuous w) {B : ℝ} (hB : 0 ≤ B)
    (hw_int : (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), ‖w (t₁, t₂)‖) ≤ B) :
    ‖gaugeAverageCLM θ w hw hw_int‖ ≤ B :=
  norm_orbitAverageCLM_le _ _ _ _ _ w hw hB hw_int

/-- Pointwise double-integral formula for `gaugeAverageCLM`. -/
theorem gaugeAverageCLM_apply (w : ℝ × ℝ → ℂ) (hw : Continuous w) {B : ℝ}
    (hw_int : (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), ‖w (t₁, t₂)‖) ≤ B)
    (T : cstarSubalgebra θ) :
    gaugeAverageCLM θ w hw hw_int T =
      ∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
        w (t₁, t₂) • cstarGaugeAut θ (t₁, t₂) T := by rfl

/-- Action of a separable product-kernel gauge average on a single Fourier mode
`toCStarSubalgebra θ (single y c)`. -/
theorem prod_doubleIntegral_single (f₁ f₂ : ℝ → ℂ) (y : ℤ × ℤ) (c : ℂ) :
    (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
      (f₁ t₁ * f₂ t₂) • cstarGaugeAut θ (t₁, t₂) (toCStarSubalgebra θ (single y c))) =
    ((∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), f₁ t₁ * (𝐞 (t₁ * y.1) : ℂ)) *
      (∫ t₂ in (-1 / 2 : ℝ)..(1 / 2), f₂ t₂ * (𝐞 (t₂ * y.2) : ℂ))) •
        toCStarSubalgebra θ (single y c) := by
  refine (doubleIntegral_congr _ _ fun t₁ t₂ ↦ ?_).trans
    (doubleIntegral_prod_smul_const _ _ (toCStarSubalgebra θ (single y c)))
  have hph : (f₁ t₁ * f₂ t₂) * (𝐞 (t₁ * y.1 + t₂ * y.2) : ℂ) =
      (f₁ t₁ * (𝐞 (t₁ * y.1) : ℂ)) * (f₂ t₂ * (𝐞 (t₂ * y.2) : ℂ)) := by
    rw [AddChar.map_add_eq_mul, Circle.coe_mul]; ring
  have hc1 : toCStarSubalgebra θ (single y ((𝐞 (t₁ * y.1 + t₂ * y.2) : ℂ) * c)) =
      (𝐞 (t₁ * y.1 + t₂ * y.2) : ℂ) • toCStarSubalgebra θ (single y c) := by
    rw [toCStarSubalgebra_single_eq_smul, toCStarSubalgebra_single_eq_smul y c, ← mul_smul]
  rw [cstarGaugeAut_toCStarSubalgebra, gaugeTranslate_single, hc1, ← mul_smul, hph]

private theorem clm_eq_of_eq_on_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [T2Space F] {L G : cstarSubalgebra θ →L[ℂ] F}
    (h : ∀ (y : ℤ × ℤ) (c : ℂ), L (toCStarSubalgebra θ (single y c)) =
      G (toCStarSubalgebra θ (single y c))) (T : cstarSubalgebra θ) : L T = G T :=
  congrFun (denseRange_toCStarSubalgebra.equalizer L.continuous G.continuous (funext fun a ↦
    tendsto_nhds_unique
      (((L.continuous.comp continuous_toCStarSubalgebra).tendsto a).comp (hasSum_single_coeff a))
      ((((G.continuous.comp continuous_toCStarSubalgebra).tendsto a).comp
        (hasSum_single_coeff a)).congr fun s ↦ by
          dsimp only [Function.comp_apply]; rw [map_sum (toCStarSubalgebra θ), map_sum G, map_sum L]
          exact Finset.sum_congr rfl fun y _ ↦ (h y (a.coeff y)).symm))) T

/-- Averaging the gauge action `cstarGaugeAut θ (t₁, t₂) T` over `[-1/2, 1/2] × [-1/2, 1/2]`
projects `T` onto the scalar multiple `vacuumState θ T • 1`. -/
theorem integral_cstarGaugeAut_eq_vacuumState_smul_one (T : cstarSubalgebra θ) :
    (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
      cstarGaugeAut θ (t₁, t₂) T) = vacuumState θ T • (1 : cstarSubalgebra θ) := by
  let P₀ : cstarSubalgebra θ →L[ℂ] cstarSubalgebra θ :=
    gaugeAverageCLM θ (fun _ : ℝ × ℝ ↦ (1 : ℂ) * 1) continuous_const (B := 1)
      (by simp_rw [mul_one, norm_one, intervalIntegral.integral_const, smul_eq_mul]; norm_num)
  let Q₀ : cstarSubalgebra θ →L[ℂ] cstarSubalgebra θ :=
    (toStrongDual (vacuumState θ)).smulRight (1 : cstarSubalgebra θ)
  have hP₀ : (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
      cstarGaugeAut θ (t₁, t₂) T) = P₀ T :=
    doubleIntegral_congr _ _ fun t₁ t₂ ↦ by
      rw [mul_one, one_smul ℂ (cstarGaugeAut θ (t₁, t₂) T)]
  rw [hP₀]; refine clm_eq_of_eq_on_single (L := P₀) (G := Q₀) (fun y c ↦ ?_) T
  have hL : P₀ (toCStarSubalgebra θ (single y c)) =
      ((if y.1 = 0 then (1 : ℂ) else 0) * (if y.2 = 0 then (1 : ℂ) else 0)) •
        toCStarSubalgebra θ (single y c) := by
    rw [gaugeAverageCLM_apply]
    refine (prod_doubleIntegral_single (fun _ ↦ 1) (fun _ ↦ 1) y c).trans ?_
    simp_rw [one_mul, intervalIntegral_fourierChar_int]
  have hR : Q₀ (toCStarSubalgebra θ (single y c)) =
      (single (θ := θ) y c).coeff 0 • (1 : cstarSubalgebra θ) := by
    change vacuumState θ (toCStarSubalgebra θ (single y c)) • (1 : cstarSubalgebra θ) = _
    rw [vacuumState_toCStarSubalgebra, trace_apply]
  rw [hL, hR]; rcases eq_or_ne y 0 with rfl | hy
  · have h1 : ((if (0 : ℤ × ℤ).1 = 0 then (1 : ℂ) else 0) *
        (if (0 : ℤ × ℤ).2 = 0 then (1 : ℂ) else 0)) = 1 := by simp
    have hc : (single (θ := θ) 0 c).coeff 0 = c := by simp
    exact (congrArg (· • toCStarSubalgebra θ (single 0 c)) h1).trans
      ((one_smul ℂ (toCStarSubalgebra θ (single 0 c))).trans
        ((toCStarSubalgebra_single_eq_smul 0 c).trans
          (by rw [← one_def, map_one]; exact congrArg (· • (1 : cstarSubalgebra θ)) hc.symm)))
  · have h0 : ((if y.1 = 0 then (1 : ℂ) else 0) * (if y.2 = 0 then (1 : ℂ) else 0)) = 0 := by
      rcases eq_or_ne y.1 0 with h1 | h1
      · have h2 : y.2 ≠ 0 := fun h2 ↦ hy (Prod.ext h1 h2); simp [h1, h2]
      · simp [h1]
    have hc0 : (single (θ := θ) y c).coeff 0 = 0 := by simp [Ne.symm hy]
    exact (congrArg (· • toCStarSubalgebra θ (single y c)) h0).trans
      ((zero_smul ℂ (toCStarSubalgebra θ (single y c))).trans
        ((zero_smul ℂ (1 : cstarSubalgebra θ)).symm.trans
          (congrArg (· • (1 : cstarSubalgebra θ)) hc0.symm)))

/-- **Radius-$1/2$ centered norm bound**: if `T : cstarSubalgebra θ` satisfies the gauge-Lipschitz
estimate `‖(gaugeUnitary t).conjStarAlgEquiv T - T‖ ≤ (|t.1| + |t.2|) * C` for all `t : ℝ × ℝ`,
then `‖T - vacuumState θ T • 1‖ ≤ (1 / 2) * C`. -/
theorem norm_sub_vacuumState_smul_one_le {T : cstarSubalgebra θ} {C : ℝ}
    (hT : ∀ t : ℝ × ℝ, ‖(gaugeUnitary t).conjStarAlgEquiv (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) -
        (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))‖ ≤ (|t.1| + |t.2|) * C) :
    ‖T - vacuumState θ T • (1 : cstarSubalgebra θ)‖ ≤ (1 / 2) * C := by
  have h := norm_doubleIntegral_prod_smul_sub_le (fun _ ↦ 1) continuous_const
    (fun _ ↦ zero_le_one) (by rw [intervalIntegral.integral_const]; norm_num)
    (fun p ↦ cstarGaugeAut θ p T) (continuous_cstarGaugeAut_left T) T hT
  have hint_eq : (∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
      (((1 * 1 : ℝ) : ℂ) • cstarGaugeAut θ (t₁, t₂) T)) =
      vacuumState θ T • (1 : cstarSubalgebra θ) :=
    (doubleIntegral_congr _ _ fun t₁ t₂ ↦ by
      rw [mul_one, Complex.ofReal_one, one_smul ℂ (cstarGaugeAut θ (t₁, t₂) T)]).trans
      (integral_cstarGaugeAut_eq_vacuumState_smul_one T)
  have habs : ∫ s in (-1 / 2 : ℝ)..(1 / 2), |s| = 1 / 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _)]
    have hp : ∫ s in (0 : ℝ)..(1 / 2), |s| = 1 / 8 := by
      rw [intervalIntegral.integral_congr fun s hs ↦
        abs_of_nonneg ((Set.uIcc_of_le (by norm_num)).subset hs).1, integral_id]
      norm_num
    have hn : ∫ s in (-1 / 2 : ℝ)..0, |s| = ∫ s in (0 : ℝ)..(1 / 2), |s| := by
      simpa [abs_neg, neg_div] using
        intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := 0) abs
    linarith
  rw [hint_eq, norm_sub_rev] at h
  exact h.trans_eq (by simp_rw [one_mul, habs]; ring)

end GaugeAction

end TauCeti.SmoothNoncommutativeTorus
