module

public import PaperLib.Dynamics.Billiard.StableCurve.Potential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Arclength Curve Pairings, Branch Transfer Operators, and Smooth Pullbacks

This module formalizes arclength curve pairings along homogeneity-adapted stable curves,
finite-branch transfer operators $\mathcal{L}_t$, smooth monotone curve pullbacks, pulled-back
test functions, arclength pairing estimates, and single- and multi-branch change-of-variables
duality on `PaperLib.Dynamics.Billiard.StableCurve`.

## Main declarations

- `Dynamics.curvePairing`, `Dynamics.branchTransferOp`, `Dynamics.branchTransferLinearMap`,
  `Dynamics.IsSmoothCurvePullback`, `Dynamics.pulledBackTestFn`: curve pairing, branch transfer
  operator, bundled linear map, smooth monotone curve pullback, and pulled-back test function.
- `Dynamics.abs_curvePairing_le`, `Dynamics.IsAdaptedStableCurve.abs_curvePairing_le`,
  `Dynamics.curvePairing_flatStableCurve_const_one`: arclength pairing estimates and flat-curve
  normalization.
- `Dynamics.continuousOn_pulledBackTestFn`, `Dynamics.curvePairing_pullback_eq`,
  `Dynamics.curvePairing_branchTransferOp_eq_sum`: regularity of pulled-back test functions and
  single- and multi-branch change-of-variables duality.
-/

@[expose] public section

namespace Dynamics

/-! ### Arclength curve pairing, branch transfer operator, and smooth monotone curve pullback -/

section CurvePairingAndPullback

/-- Arclength curve pairing
$\langle f, \psi \rangle_W = \int_{a_W}^{b_W} f(r, \varphi_W(r))\,\psi(r)\,\rho_W(r)\,\mathrm{d}r$
along a `Dynamics.StableCurve`. -/
noncomputable def curvePairing (W : StableCurve) (f : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ r in W.a..W.b, f (r, W.profile r) * ψ r * W.arclengthDensity r

/-- Definitional integral formula for `Dynamics.curvePairing`. -/
lemma curvePairing_def (W : StableCurve) (f : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) :
    curvePairing W f ψ = ∫ r in W.a..W.b, f (r, W.profile r) * ψ r * W.arclengthDensity r := rfl

/-- Pairing with the zero observable vanishes. -/
@[simp, grind =]
theorem curvePairing_zero_left (W : StableCurve) (ψ : ℝ → ℝ) : curvePairing W 0 ψ = 0 := by
  simp [curvePairing_def]

/-- Pairing against the zero test function vanishes. -/
@[simp, grind =]
theorem curvePairing_zero_right (W : StableCurve) (f : ℝ × ℝ → ℝ) : curvePairing W f 0 = 0 := by
  simp [curvePairing_def]

/-- Scalar homogeneity of `Dynamics.curvePairing` in the observable $f$. -/
theorem curvePairing_const_mul_left (W : StableCurve) (c : ℝ) (f : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) :
    curvePairing W (fun x ↦ c * f x) ψ = c * curvePairing W f ψ := by
  simp only [curvePairing_def, mul_assoc, intervalIntegral.integral_const_mul]

/-- Scalar homogeneity of `Dynamics.curvePairing` in the test function $\psi$. -/
theorem curvePairing_const_mul_right (W : StableCurve) (f : ℝ × ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) :
    curvePairing W f (fun r ↦ c * ψ r) = c * curvePairing W f ψ := by
  rw [curvePairing_def, curvePairing_def, ← intervalIntegral.integral_const_mul]
  congr 1; ext r; ring

/-- Additivity of `Dynamics.curvePairing` in interval-integrable observables $f_1, f_2$. -/
theorem curvePairing_add_left (W : StableCurve) {f₁ f₂ : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    (hf₁ : IntervalIntegrable (fun r ↦ f₁ (r, W.profile r) * ψ r * W.arclengthDensity r)
      MeasureTheory.volume W.a W.b)
    (hf₂ : IntervalIntegrable (fun r ↦ f₂ (r, W.profile r) * ψ r * W.arclengthDensity r)
      MeasureTheory.volume W.a W.b) :
    curvePairing W (f₁ + f₂) ψ = curvePairing W f₁ ψ + curvePairing W f₂ ψ := by
  rw [curvePairing_def, curvePairing_def, curvePairing_def, ← intervalIntegral.integral_add hf₁ hf₂]
  congr 1; ext r; simp [Pi.add_apply]; ring

/-- Additivity of `Dynamics.curvePairing` in interval-integrable test functions $\psi_1, \psi_2$. -/
theorem curvePairing_add_right (W : StableCurve) {f : ℝ × ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IntervalIntegrable (fun r ↦ f (r, W.profile r) * ψ₁ r * W.arclengthDensity r)
      MeasureTheory.volume W.a W.b)
    (hψ₂ : IntervalIntegrable (fun r ↦ f (r, W.profile r) * ψ₂ r * W.arclengthDensity r)
      MeasureTheory.volume W.a W.b) :
    curvePairing W f (ψ₁ + ψ₂) = curvePairing W f ψ₁ + curvePairing W f ψ₂ := by
  rw [curvePairing_def, curvePairing_def, curvePairing_def,
    ← intervalIntegral.integral_add hψ₁ hψ₂]
  congr 1; ext r; simp [Pi.add_apply]; ring

/-- Arclength curve-pairing estimate: for $a_W \le b_W$ with $|\varphi_W'| \le C_s$,
$|f(r, \varphi_W(r))| \le M$, and $|\psi(r)| \le C_\psi$ on $I_W$, one has
$|\langle f, \psi \rangle_W| \le M C_\psi \sqrt{1 + C_s^2}\,(b_W - a_W)$. -/
theorem abs_curvePairing_le {W : StableCurve} {f : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {M Cψ : ℝ}
    (hab : W.a ≤ W.b) (hslope : ∀ r ∈ W.interval, |W.derivProfile r| ≤ W.slopeBound)
    (hf : ∀ r ∈ W.interval, |f (r, W.profile r)| ≤ M)
    (hψ : ∀ r ∈ W.interval, |ψ r| ≤ Cψ) :
    |curvePairing W f ψ| ≤ M * Cψ * Real.sqrt (1 + W.slopeBound ^ 2) * (W.b - W.a) := by
  rw [curvePairing_def, ← Real.norm_eq_abs]
  have ha_mem : W.a ∈ W.interval := (StableCurve.mem_interval_iff W W.a).mpr ⟨le_refl _, hab⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hf W.a ha_mem)
  have hC0 : 0 ≤ Cψ := (abs_nonneg _).trans (hψ W.a ha_mem)
  have hbound : ∀ r ∈ Set.uIoc W.a W.b,
      ‖f (r, W.profile r) * ψ r * W.arclengthDensity r‖ ≤
        M * Cψ * Real.sqrt (1 + W.slopeBound ^ 2) := by
    intro r hr
    rw [Set.uIoc_of_le hab] at hr
    have hrI : r ∈ W.interval := (StableCurve.mem_interval_iff W r).mpr ⟨hr.1.le, hr.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (arclengthDensity_nonneg W r)]
    exact mul_le_mul (mul_le_mul (hf r hrI) (hψ r hrI) (abs_nonneg _) hM0)
      (arclengthDensity_le_of_abs_derivProfile_le (hslope r hrI))
      (arclengthDensity_nonneg W r) (mul_nonneg hM0 hC0)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hint

/-- Arclength curve-pairing estimate along a homogeneity-adapted stable curve. -/
theorem IsAdaptedStableCurve.abs_curvePairing_le {W : StableCurve} (hW : IsAdaptedStableCurve W)
    {f : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {M Cψ : ℝ}
    (hf : ∀ r ∈ W.interval, |f (r, W.profile r)| ≤ M)
    (hψ : ∀ r ∈ W.interval, |ψ r| ≤ Cψ) :
    |curvePairing W f ψ| ≤ M * Cψ * Real.sqrt (1 + W.slopeBound ^ 2) * (W.b - W.a) :=
  Dynamics.abs_curvePairing_le hW.a_lt_b.le (fun _ hr ↦ hW.abs_derivProfile_le hr) hf hψ

/-- Exact pairing $\langle 1, 1 \rangle_{W_{\mathrm{flat}}(b)} = b$ on flat stable curves. -/
@[simp, grind =]
theorem curvePairing_flatStableCurve_const_one (b : ℝ) :
    curvePairing (flatStableCurve b) (fun _ ↦ 1) (fun _ ↦ 1) = b := by
  simp [curvePairing_def]

/-- Branch transfer operator
$(\mathcal{L}_t f)(x) = \sum_{i \in I} (J_{B_i}^s(x))^{1 - t} f(T_{B_i}^{-1}(x))$ associated to a
finite index set $I$ of inverse collision branches $(T_{B_i}^{-1}, J_{B_i}^s)$. -/
noncomputable def branchTransferOp {ι : Type*} (I : Finset ι)
    (Tinv : ι → ℝ × ℝ → ℝ × ℝ) (Js : ι → ℝ × ℝ → ℝ) (t : ℝ)
    (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ i ∈ I, (Js i x) ^ (1 - t) * f (Tinv i x)

/-- Definitional sum formula for `Dynamics.branchTransferOp`. -/
lemma branchTransferOp_def {ι : Type*} (I : Finset ι)
    (Tinv : ι → ℝ × ℝ → ℝ × ℝ) (Js : ι → ℝ × ℝ → ℝ) (t : ℝ)
    (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    branchTransferOp I Tinv Js t f x = ∑ i ∈ I, (Js i x) ^ (1 - t) * f (Tinv i x) := rfl

/-- The branch transfer operator maps $0$ to $0$. -/
@[simp, grind =]
theorem branchTransferOp_zero {ι : Type*} (I : Finset ι)
    (Tinv : ι → ℝ × ℝ → ℝ × ℝ) (Js : ι → ℝ × ℝ → ℝ) (t : ℝ) :
    branchTransferOp I Tinv Js t 0 = 0 := by
  ext x; simp [branchTransferOp_def]

/-- Additivity of `Dynamics.branchTransferOp` in $f$. -/
theorem branchTransferOp_add {ι : Type*} (I : Finset ι)
    (Tinv : ι → ℝ × ℝ → ℝ × ℝ) (Js : ι → ℝ × ℝ → ℝ) (t : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) :
    branchTransferOp I Tinv Js t (f₁ + f₂) =
      branchTransferOp I Tinv Js t f₁ + branchTransferOp I Tinv Js t f₂ := by
  ext x; simp [branchTransferOp_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Dynamics.branchTransferOp` in $f$. -/
theorem branchTransferOp_const_mul {ι : Type*} (I : Finset ι)
    (Tinv : ι → ℝ × ℝ → ℝ × ℝ) (Js : ι → ℝ × ℝ → ℝ) (t c : ℝ) (f : ℝ × ℝ → ℝ) :
    branchTransferOp I Tinv Js t (fun x ↦ c * f x) =
      fun x ↦ c * branchTransferOp I Tinv Js t f x := by
  ext x; rw [branchTransferOp_def, branchTransferOp_def, Finset.mul_sum]
  congr 1; ext i; ring

/-- Bundled $\mathbb{R}$-linear map presentation of `Dynamics.branchTransferOp`. -/
noncomputable def branchTransferLinearMap {ι : Type*} (I : Finset ι)
    (Tinv : ι → ℝ × ℝ → ℝ × ℝ) (Js : ι → ℝ × ℝ → ℝ) (t : ℝ) :
    (ℝ × ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun := branchTransferOp I Tinv Js t
  map_add' := branchTransferOp_add I Tinv Js t
  map_smul' c f := branchTransferOp_const_mul I Tinv Js t c f

/-- Evaluation of `Dynamics.branchTransferLinearMap` agrees with `Dynamics.branchTransferOp`. -/
@[simp, grind =]
lemma branchTransferLinearMap_apply {ι : Type*} (I : Finset ι)
    (Tinv : ι → ℝ × ℝ → ℝ × ℝ) (Js : ι → ℝ × ℝ → ℝ) (t : ℝ) (f : ℝ × ℝ → ℝ) :
    branchTransferLinearMap I Tinv Js t f = branchTransferOp I Tinv Js t f := rfl

/-- At $t = 1$, $(\mathcal{L}_1 f)(x) = \sum_{i \in I} f(T_{B_i}^{-1}(x))$. -/
theorem branchTransferOp_one_temp {ι : Type*} (I : Finset ι)
    (Tinv : ι → ℝ × ℝ → ℝ × ℝ) (Js : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    branchTransferOp I Tinv Js 1 f x = ∑ i ∈ I, f (Tinv i x) := by
  simp [branchTransferOp_def]

/-- Smooth monotone curve pullback between homogeneity-adapted $C^2$ stable curve graphs $W$ and
$W_{\mathrm{pre}}$ along an inverse collision branch $(T_B^{-1}, J_B^s)$. -/
def IsSmoothCurvePullback (W Wpre : StableCurve)
    (Tinv : ℝ × ℝ → ℝ × ℝ) (Js : ℝ × ℝ → ℝ) (g g' ginv : ℝ → ℝ) : Prop :=
  IsAdaptedStableCurve W ∧ IsAdaptedStableCurve Wpre ∧
  g W.a = Wpre.a ∧ g W.b = Wpre.b ∧
  (∀ r ∈ W.interval, HasDerivWithinAt g (g' r) W.interval r) ∧
  ContinuousOn g' W.interval ∧ (∀ r ∈ W.interval, 0 < g' r) ∧
  ContinuousOn ginv Wpre.interval ∧
  Set.MapsTo g W.interval Wpre.interval ∧ Set.MapsTo ginv Wpre.interval W.interval ∧
  (∀ r ∈ W.interval, ginv (g r) = r) ∧
  (∀ r ∈ W.interval, Tinv (r, W.profile r) = (g r, Wpre.profile (g r))) ∧
  ContinuousOn (fun r ↦ Js (r, W.profile r)) W.interval ∧
  (∀ r ∈ W.interval, 0 < Js (r, W.profile r))

/-- Unfolding characterization of `Dynamics.IsSmoothCurvePullback`. -/
@[simp, grind =]
lemma isSmoothCurvePullback_iff (W Wpre : StableCurve)
    (Tinv : ℝ × ℝ → ℝ × ℝ) (Js : ℝ × ℝ → ℝ) (g g' ginv : ℝ → ℝ) :
    IsSmoothCurvePullback W Wpre Tinv Js g g' ginv ↔
      IsAdaptedStableCurve W ∧ IsAdaptedStableCurve Wpre ∧
      g W.a = Wpre.a ∧ g W.b = Wpre.b ∧
      (∀ r ∈ W.interval, HasDerivWithinAt g (g' r) W.interval r) ∧
      ContinuousOn g' W.interval ∧ (∀ r ∈ W.interval, 0 < g' r) ∧
      ContinuousOn ginv Wpre.interval ∧
      Set.MapsTo g W.interval Wpre.interval ∧ Set.MapsTo ginv Wpre.interval W.interval ∧
      (∀ r ∈ W.interval, ginv (g r) = r) ∧
      (∀ r ∈ W.interval, Tinv (r, W.profile r) = (g r, Wpre.profile (g r))) ∧
      ContinuousOn (fun r ↦ Js (r, W.profile r)) W.interval ∧
      (∀ r ∈ W.interval, 0 < Js (r, W.profile r)) := Iff.rfl

/-- Affine contraction $(r, \varphi) \mapsto (r / 2, \varphi)$ with positive constant Jacobian
$w > 0$ induces a smooth monotone curve pullback from $W_{\mathrm{flat}}(b)$ to
$W_{\mathrm{flat}}(b / 2)$ for every $b > 0$. -/
theorem isSmoothCurvePullback_flat_half {b w : ℝ} (hb : 0 < b) (hw : 0 < w) :
    IsSmoothCurvePullback (flatStableCurve b) (flatStableCurve (b / 2))
      (fun p ↦ (p.1 / 2, p.2)) (fun _ ↦ w)
      (fun r ↦ r / 2) (fun _ ↦ 1 / 2) (fun s ↦ 2 * s) := by
  refine ⟨isAdaptedStableCurve_flatStableCurve hb,
    isAdaptedStableCurve_flatStableCurve (half_pos hb), by simp, by simp,
    fun r _ ↦ ?_, continuousOn_const, fun _ _ ↦ by norm_num,
    continuousOn_const.mul continuousOn_id, ?_, ?_,
    fun r _ ↦ by ring, fun r _ ↦ by simp, continuousOn_const, fun _ _ ↦ hw⟩
  · have hd : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) r := by
      simpa only [one_div] using (hasDerivAt_id' r).div_const 2
    exact hd.hasDerivWithinAt
  · intro r hr
    rw [flatStableCurve_interval, Set.mem_Icc] at hr ⊢
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro s hs
    rw [flatStableCurve_interval, Set.mem_Icc] at hs ⊢
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Nonpositive constant Jacobians $w \le 0$ never define a smooth monotone curve pullback on
$W_{\mathrm{flat}}(b)$ ($b > 0$). -/
theorem not_isSmoothCurvePullback_nonpos_jacobian {b w : ℝ} (hb : 0 < b) (hw : w ≤ 0)
    (Wpre : StableCurve) (Tinv : ℝ × ℝ → ℝ × ℝ) (g g' ginv : ℝ → ℝ) :
    ¬ IsSmoothCurvePullback (flatStableCurve b) Wpre Tinv (fun _ ↦ w) g g' ginv := fun h ↦ by
  have h0_mem : (0 : ℝ) ∈ (flatStableCurve b).interval := by simp [hb.le]
  linarith [h.2.2.2.2.2.2.2.2.2.2.2.2.2 0 h0_mem]

/-- Pulled-back test function
$\widetilde{\psi}_B(s) = \frac{(J_B^s(g^{-1}(s), \varphi_W(g^{-1}(s))))^{1-t}\,
\psi(g^{-1}(s))\,\rho_W(g^{-1}(s))}{g'(g^{-1}(s))\,\rho_{W_{\mathrm{pre}}}(s)}$. -/
noncomputable def pulledBackTestFn (W Wpre : StableCurve) (Js : ℝ × ℝ → ℝ) (t : ℝ)
    (g' ginv ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((Js (ginv s, W.profile (ginv s))) ^ (1 - t) * ψ (ginv s) * W.arclengthDensity (ginv s)) /
    (g' (ginv s) * Wpre.arclengthDensity s)

/-- Definitional pointwise formula for `Dynamics.pulledBackTestFn`. -/
lemma pulledBackTestFn_def (W Wpre : StableCurve) (Js : ℝ × ℝ → ℝ) (t : ℝ)
    (g' ginv ψ : ℝ → ℝ) (s : ℝ) :
    pulledBackTestFn W Wpre Js t g' ginv ψ s =
      ((Js (ginv s, W.profile (ginv s))) ^ (1 - t) * ψ (ginv s) * W.arclengthDensity (ginv s)) /
        (g' (ginv s) * Wpre.arclengthDensity s) := rfl

/-- Factorization of `Dynamics.pulledBackTestFn` into its unit-test-function weight times
$\psi(g^{-1}(s))$. -/
lemma pulledBackTestFn_eq_unit_mul (W Wpre : StableCurve) (Js : ℝ × ℝ → ℝ) (t : ℝ)
    (g' ginv ψ : ℝ → ℝ) (s : ℝ) :
    pulledBackTestFn W Wpre Js t g' ginv ψ s =
      pulledBackTestFn W Wpre Js t g' ginv (fun _ ↦ 1) s * ψ (ginv s) := by
  simp only [pulledBackTestFn_def]; ring

/-- Along any smooth monotone curve pullback, if $\psi$ is continuous on $I_W$, then
$\widetilde{\psi}_B$ is continuous on $I_{W_{\mathrm{pre}}}$. -/
theorem continuousOn_pulledBackTestFn {W Wpre : StableCurve}
    {Tinv : ℝ × ℝ → ℝ × ℝ} {Js : ℝ × ℝ → ℝ} {g g' ginv ψ : ℝ → ℝ} (t : ℝ)
    (hpb : IsSmoothCurvePullback W Wpre Tinv Js g g' ginv) (hψ : ContinuousOn ψ W.interval) :
    ContinuousOn (pulledBackTestFn W Wpre Js t g' ginv ψ) Wpre.interval := by
  obtain ⟨hW, hWpre, _, _, _, hg'_cont, hg'_pos, hginv_cont, _, hmaps_inv, _, _, hJ_cont,
    hJ_pos⟩ := hpb
  have hJrpow : ContinuousOn (fun s ↦ (Js (ginv s, W.profile (ginv s))) ^ (1 - t)) Wpre.interval :=
    (hJ_cont.comp hginv_cont hmaps_inv).rpow_const
      fun s hs ↦ Or.inl (hJ_pos (ginv s) (hmaps_inv hs)).ne'
  have hnum : ContinuousOn
      (fun s ↦ (Js (ginv s, W.profile (ginv s))) ^ (1 - t) *
        ψ (ginv s) * W.arclengthDensity (ginv s)) Wpre.interval :=
    (hJrpow.mul (hψ.comp hginv_cont hmaps_inv)).mul
      (hW.continuousOn_arclengthDensity.comp hginv_cont hmaps_inv)
  have hden : ContinuousOn (fun s ↦ g' (ginv s) * Wpre.arclengthDensity s) Wpre.interval :=
    (hg'_cont.comp hginv_cont hmaps_inv).mul hWpre.continuousOn_arclengthDensity
  exact hnum.div hden fun s hs ↦
    (mul_pos (hg'_pos (ginv s) (hmaps_inv hs)) (arclengthDensity_pos Wpre s)).ne'

/-- Single-branch change-of-variables duality along a smooth monotone curve pullback:
$\langle (J_B^s)^{1 - t}(f \circ T_B^{-1}), \psi \rangle_W =
\langle f, \widetilde{\psi}_B \rangle_{W_{\mathrm{pre}}}$. -/
theorem curvePairing_pullback_eq {W Wpre : StableCurve}
    {Tinv : ℝ × ℝ → ℝ × ℝ} {Js : ℝ × ℝ → ℝ} {g g' ginv : ℝ → ℝ} (t : ℝ)
    (hpb : IsSmoothCurvePullback W Wpre Tinv Js g g' ginv)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn (fun s ↦ f (s, Wpre.profile s)) Wpre.interval)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ W.interval) :
    curvePairing W (fun x ↦ (Js x) ^ (1 - t) * f (Tinv x)) ψ =
      curvePairing Wpre f (pulledBackTestFn W Wpre Js t g' ginv ψ) := by
  have hψ_pb := continuousOn_pulledBackTestFn t hpb hψ
  obtain ⟨hW, hWpre, hga, hgb, hg_deriv, hg'_cont, hg'_pos, _, hmaps_g, _, hleft_inv,
    hT_eq, _, _⟩ := hpb
  let H : ℝ → ℝ := fun s ↦
    f (s, Wpre.profile s) * pulledBackTestFn W Wpre Js t g' ginv ψ s * Wpre.arclengthDensity s
  have hH_cont : ContinuousOn H Wpre.interval :=
    (hf.mul hψ_pb).mul hWpre.continuousOn_arclengthDensity
  have huIcc : Set.uIcc W.a W.b = W.interval := by
    rw [Set.uIcc_of_le hW.a_lt_b.le, StableCurve.interval_eq_Icc]
  have hg_cont : ContinuousOn g (Set.uIcc W.a W.b) := by
    rw [huIcc]; exact fun r hr ↦ (hg_deriv r hr).continuousWithinAt
  have hg_right : ∀ x ∈ Set.Ioo (min W.a W.b) (max W.a W.b),
      HasDerivWithinAt g (g' x) (Set.Ioi x) x := by
    intro x hx
    rw [min_eq_left hW.a_lt_b.le, max_eq_right hW.a_lt_b.le] at hx
    have hxI : x ∈ W.interval := (StableCurve.mem_interval_iff W x).mpr ⟨hx.1.le, hx.2.le⟩
    have hnhds : W.interval ∈ nhds x := by
      rw [StableCurve.interval_eq_Icc]; exact Icc_mem_nhds hx.1 hx.2
    exact ((hg_deriv x hxI).hasDerivAt hnhds).hasDerivWithinAt
  have hH_img : ContinuousOn H (g '' Set.uIcc W.a W.b) := by
    rw [huIcc]; exact hH_cont.mono hmaps_g.image_subset
  have hcov := intervalIntegral.integral_comp_mul_deriv'' hg_cont hg_right (huIcc ▸ hg'_cont) hH_img
  rw [curvePairing_def, curvePairing_def, ← hga, ← hgb]
  change (∫ r in W.a..W.b,
      ((Js (r, W.profile r)) ^ (1 - t) * f (Tinv (r, W.profile r))) *
        ψ r * W.arclengthDensity r) =
    ∫ s in g W.a..g W.b, H s
  rw [← hcov]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [huIcc] at hr
  dsimp [H, Function.comp]
  rw [pulledBackTestFn_def, hleft_inv r hr, ← hT_eq r hr]
  have hg'_ne : g' r ≠ 0 := (hg'_pos r hr).ne'
  have hρ_ne : Wpre.arclengthDensity (g r) ≠ 0 := (arclengthDensity_pos Wpre (g r)).ne'
  field_simp

/-- Multi-branch transfer duality:
$\langle \mathcal{L}_t f, \psi \rangle_W =
\sum_{i \in I} \langle f, \widetilde{\psi}_{B_i} \rangle_{W_{\mathrm{pre}, i}}$. -/
theorem curvePairing_branchTransferOp_eq_sum {ι : Type*} (I : Finset ι)
    {W : StableCurve} {Wpre : ι → StableCurve}
    {Tinv : ι → ℝ × ℝ → ℝ × ℝ} {Js : ι → ℝ × ℝ → ℝ}
    {g g' ginv : ι → ℝ → ℝ} (t : ℝ)
    (hpb : ∀ i ∈ I, IsSmoothCurvePullback W (Wpre i) (Tinv i) (Js i) (g i) (g' i) (ginv i))
    {f : ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ I, ContinuousOn (fun s ↦ f (s, (Wpre i).profile s)) (Wpre i).interval)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ W.interval) :
    curvePairing W (branchTransferOp I Tinv Js t f) ψ =
      ∑ i ∈ I, curvePairing (Wpre i) f
        (pulledBackTestFn W (Wpre i) (Js i) t (g' i) (ginv i) ψ) := by
  classical
  have hint : ∀ i ∈ I, IntervalIntegrable
      (fun r ↦ ((Js i (r, W.profile r)) ^ (1 - t) * f (Tinv i (r, W.profile r))) *
        ψ r * W.arclengthDensity r) MeasureTheory.volume W.a W.b := by
    intro i hi
    obtain ⟨hW, _, _, _, hg_d, _, _, _, hmaps_g, _, _, hT_eq, hJ_cont, hJ_pos⟩ := hpb i hi
    have hg_cont : ContinuousOn (g i) W.interval := fun r hr ↦ (hg_d r hr).continuousWithinAt
    have hJrpow : ContinuousOn (fun r ↦ (Js i (r, W.profile r)) ^ (1 - t)) W.interval :=
      hJ_cont.rpow_const fun r hr ↦ Or.inl (hJ_pos r hr).ne'
    have hf_comp : ContinuousOn (fun r ↦ f (Tinv i (r, W.profile r))) W.interval :=
      ((hf i hi).comp hg_cont hmaps_g).congr fun r hr ↦ congrArg f (hT_eq r hr)
    have htot : ContinuousOn
        (fun r ↦ ((Js i (r, W.profile r)) ^ (1 - t) * f (Tinv i (r, W.profile r))) *
          ψ r * W.arclengthDensity r) (Set.Icc W.a W.b) := by
      rw [← StableCurve.interval_eq_Icc]
      exact ((hJrpow.mul hf_comp).mul hψ).mul hW.continuousOn_arclengthDensity
    exact htot.intervalIntegrable_of_Icc hW.a_lt_b.le
  induction I using Finset.induction with
  | empty =>
    have h0 : branchTransferOp (∅ : Finset ι) Tinv Js t f = 0 := by
      ext x; simp [branchTransferOp_def]
    rw [h0, curvePairing_zero_left, Finset.sum_empty]
  | insert a s ha ih =>
    have hins : branchTransferOp (insert a s) Tinv Js t f =
        (fun x ↦ (Js a x) ^ (1 - t) * f (Tinv a x)) + branchTransferOp s Tinv Js t f := by
      ext x; simp [branchTransferOp_def, Finset.sum_insert ha]
    have hints : IntervalIntegrable
        (fun r ↦ branchTransferOp s Tinv Js t f (r, W.profile r) * ψ r * W.arclengthDensity r)
        MeasureTheory.volume W.a W.b := by
      have hrew : (fun r ↦ branchTransferOp s Tinv Js t f (r, W.profile r) *
            ψ r * W.arclengthDensity r) =
          ∑ i ∈ s, fun r ↦ ((Js i (r, W.profile r)) ^ (1 - t) * f (Tinv i (r, W.profile r))) *
            ψ r * W.arclengthDensity r := by
        ext r; simp only [branchTransferOp_def, Finset.sum_mul, Finset.sum_apply]
      rw [hrew]
      exact IntervalIntegrable.sum s fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    rw [hins, curvePairing_add_left W (hint a (Finset.mem_insert_self a s)) hints,
      Finset.sum_insert ha,
      curvePairing_pullback_eq t (hpb a (Finset.mem_insert_self a s))
        (hf a (Finset.mem_insert_self a s)) hψ,
      ih (fun i hi ↦ hpb i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))]

end CurvePairingAndPullback

end Dynamics
