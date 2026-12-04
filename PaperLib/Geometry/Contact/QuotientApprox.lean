module

public import PaperLib.Geometry.Contact.NetColoring

/-!
# Rescaled 1-Jet Quotient Map

This module implements the local rescaled 1-jet quotient analysis around any point `q : Y`
on a closed 3-manifold equipped with a `UniformContactAtlas`:

* `scaleCube k x = (⟨x 0 / √k, x 1 / √k⟩, x 2 / √k)` maps the unit cube `unitCube ⊆ Fin 3 → ℝ`
  into the `2 / √k`-ball of the symmetric Darboux chart `U.chart q`.
* `scaledQuot U k q f x = f ((U.chart q).symm (scaleCube k x)) / gauss k (scaleCube k x)`
  and `jetMap h x = (h x - uCoord x * delU h x, delU h x)` satisfy:
  - exact `ℂ`-linearity in `f` (`jetMap_finsetSum`),
  - exact unit-basis evaluation on the centered peak sections `peak0 U k q` and `peak1 U k q`
    (`jetMap_peak0_self`, `jetMap_peak1_self`),
  - uniform upper bounds from global `C⁰`/`C¹`/`reebErr` bounds (`jetMap_norm_le_of_global_bounds`),
  - lower bound on `delHor U f y` from a lower bound on `jetMap` (`delHor_ge_of_jetMap_ge`).

## References
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, J. Differential Geom.
  44 (1996), no. 4, 666–705. DOI: 10.4310/jdg/1214459407.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter TauCeti

public section

namespace PaperLib.Contact

/-! ### 1. Rescaled Unit Cube, Quotient Map, and 1-Jet Map -/

section ScaledQuotient

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-- Closed unit cube `[-1, 1]³ ⊆ (Fin 3 → ℝ)`. -/
@[expose] def unitCube : Set (Fin 3 → ℝ) :=
  {x | ∀ i : Fin 3, |x i| ≤ 1}

/-- Complex horizontal coordinate `u(x) = x 0 + i x 1` on `Fin 3 → ℝ`. -/
@[expose] def uCoord (x : Fin 3 → ℝ) : ℂ :=
  ⟨x 0, x 1⟩

theorem uCoord_def (x : Fin 3 → ℝ) : uCoord x = ⟨x 0, x 1⟩ := rfl

/-- Rescaling linear map `(x 0, x 1, x 2) ↦ ((x 0 + i x 1) / √k, x 2 / √k)` into `ℂ × ℝ`. -/
@[expose] noncomputable def scaleCubeCLM (k : ℝ) : (Fin 3 → ℝ) →L[ℝ] (ℂ × ℝ) :=
  let c : ℝ := (Real.sqrt k)⁻¹
  ((c • (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3))).smulRight (1 : ℂ) +
    (c • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3))).smulRight Complex.I).prod
    (c • (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)))

/-- Rescaling map `scaleCube k x = (⟨x 0 / √k, x 1 / √k⟩, x 2 / √k)`. -/
@[expose] noncomputable def scaleCube (k : ℝ) (x : Fin 3 → ℝ) : ℂ × ℝ :=
  (⟨x 0 / Real.sqrt k, x 1 / Real.sqrt k⟩, x 2 / Real.sqrt k)

theorem scaleCube_def (k : ℝ) (x : Fin 3 → ℝ) :
    scaleCube k x = (⟨x 0 / Real.sqrt k, x 1 / Real.sqrt k⟩, x 2 / Real.sqrt k) := rfl

theorem scaleCubeCLM_apply (k : ℝ) (x : Fin 3 → ℝ) :
    scaleCubeCLM k x = scaleCube k x := by
  refine Prod.ext ?_ ?_
  · apply Complex.ext
    · simp only [scaleCubeCLM, scaleCube, ContinuousLinearMap.prod_apply,
        add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, ContinuousLinearMap.proj_apply,
        Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul,
        div_eq_inv_mul]
      ring
    · simp only [scaleCubeCLM, scaleCube, ContinuousLinearMap.prod_apply,
        add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, ContinuousLinearMap.proj_apply,
        Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul,
        div_eq_inv_mul]
      ring
  · simp only [scaleCubeCLM, scaleCube, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, div_eq_inv_mul]

theorem hasFDerivAt_scaleCube (k : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (scaleCube k) (scaleCubeCLM k) x := by
  have heq : scaleCube k = ⇑(scaleCubeCLM k) := funext fun u ↦ (scaleCubeCLM_apply k u).symm
  rw [heq]
  exact (scaleCubeCLM k).hasFDerivAt

theorem scaleCube_single0 (k : ℝ) :
    scaleCubeCLM k (Pi.single 0 1) = ((Real.sqrt k)⁻¹ • ((1 : ℂ), (0 : ℝ))) := by
  rw [scaleCubeCLM_apply]
  refine Prod.ext ?_ ?_
  · apply Complex.ext <;>
    · simp only [scaleCube, Pi.single_apply, Fin.isValue, ite_true, one_ne_zero,
        Fin.reduceEq, ite_false, zero_div, one_div, Prod.smul_mk, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
  · simp [scaleCube]

theorem scaleCube_single1 (k : ℝ) :
    scaleCubeCLM k (Pi.single 1 1) = ((Real.sqrt k)⁻¹ • (Complex.I, (0 : ℝ))) := by
  rw [scaleCubeCLM_apply]
  refine Prod.ext ?_ ?_
  · apply Complex.ext <;>
    · simp only [scaleCube, Pi.single_apply, Fin.isValue, ite_true, zero_ne_one,
        Fin.reduceEq, ite_false, zero_div, one_div, Prod.smul_mk, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
  · simp [scaleCube]

theorem norm_uCoord_le {x : Fin 3 → ℝ} (hx : x ∈ unitCube) : ‖uCoord x‖ ≤ 2 := by
  have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 0)]
  have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 1)]
  have hsq : ‖uCoord x‖ ^ 2 ≤ 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [uCoord]
    nlinarith
  nlinarith [norm_nonneg (uCoord x)]

theorem norm_scaleCube_le {k : ℝ} (hk : 1 ≤ k) {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    ‖scaleCube k x‖ ≤ 2 / Real.sqrt k := by
  have hsqk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have h1 : ‖(scaleCube k x).1‖ ≤ 2 / Real.sqrt k := by
    have hre : (scaleCube k x).1.re = x 0 / Real.sqrt k := rfl
    have him : (scaleCube k x).1.im = x 1 / Real.sqrt k := rfl
    have hsq : ‖(scaleCube k x).1‖ ^ 2 ≤ (2 / Real.sqrt k) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← pow_two, ← pow_two,
        div_pow, div_pow, div_pow]
      have h0 : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 0)]
      have h1' : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 1)]
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    nlinarith [norm_nonneg (scaleCube k x).1, div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsqk.le]
  have h2 : ‖(scaleCube k x).2‖ ≤ 2 / Real.sqrt k := by
    rw [Real.norm_eq_abs]
    dsimp only [scaleCube]
    rw [abs_div, abs_of_pos hsqk]
    exact div_le_div_of_nonneg_right ((hx 2).trans (by norm_num)) hsqk.le
  rw [Prod.norm_def]
  exact max_le h1 h2

theorem eucSq_scaleCube_le {k : ℝ} (hk : 1 ≤ k) {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    eucSq (scaleCube k x) ≤ 3 / k := by
  have hk0 : 0 < k := by linarith
  have h0 : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 0)]
  have h1 : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 1)]
  have h2 : (x 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 2)]
  dsimp only [eucSq_def, scaleCube]
  rw [div_pow, div_pow, div_pow, Real.sq_sqrt hk0.le, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hk0.le

theorem norm_gauss_scaleCube_ge {k : ℝ} (hk : 1 ≤ k) {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    Real.exp (-1) ≤ ‖gauss k (scaleCube k x)‖ := by
  have hk0 : 0 < k := by linarith
  have h0 : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 0)]
  have h1 : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 1)]
  have h2 : (x 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 2)]
  rw [norm_gauss]
  apply Real.exp_le_exp.mpr
  dsimp only [scaleCube]
  rw [div_pow, div_pow, div_pow, Real.sq_sqrt hk0.le]
  have heq : -(k / 4) * ((x 0) ^ 2 / k + (x 1) ^ 2 / k) - k / 2 * ((x 2) ^ 2 / k) =
      -((x 0) ^ 2 + (x 1) ^ 2) / 4 - (x 2) ^ 2 / 2 := by
    field_simp [hk0.ne']
  rw [heq]
  linarith

theorem norm_gauss_scaleCube_le {k : ℝ} (hk : 1 ≤ k) (x : Fin 3 → ℝ) :
    ‖gauss k (scaleCube k x)‖ ≤ 1 :=
  (norm_gauss_le (by linarith) _).trans (Real.exp_le_one_iff.mpr (by
    have hnn : 0 ≤ eucSq (scaleCube k x) := eucSq_nonneg _
    nlinarith))

theorem gauss_ne_zero (k : ℝ) (z : ℂ × ℝ) : gauss k z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Rescaled peak quotient `x ↦ f ((U.chart q).symm (scaleCube k x)) / gauss k (scaleCube k x)`. -/
@[expose] noncomputable def scaledQuot (k : ℝ) (q : Y) (f : Y → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  f ((U.chart q).symm (scaleCube k x)) / gauss k (scaleCube k x)

theorem scaledQuot_def (k : ℝ) (q : Y) (f : Y → ℂ) (x : Fin 3 → ℝ) :
    scaledQuot U k q f x = f ((U.chart q).symm (scaleCube k x)) / gauss k (scaleCube k x) := rfl

/-- Euclidean holomorphic derivative `(1/2)(∂_{x₀} h - i ∂_{x₁} h)` on `Fin 3 → ℝ`. -/
@[expose] noncomputable def delU (h : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ h x (Pi.single 0 1) - Complex.I * fderiv ℝ h x (Pi.single 1 1))

theorem delU_def (h : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    delU h x = (1 / 2 : ℂ) *
      (fderiv ℝ h x (Pi.single 0 1) - Complex.I * fderiv ℝ h x (Pi.single 1 1)) := rfl

/-- 1-jet map `G(x) = (h x - uCoord x * delU h x, delU h x)` into `ℂ × ℂ`. -/
@[expose] noncomputable def jetMap (h : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ × ℂ :=
  (h x - uCoord x * delU h x, delU h x)

theorem differentiableAt_scaledQuot {k : ℝ} (hk : 1 ≤ k) (hk_r₀ : 2 / Real.sqrt k < U.r₀)
    (q : Y) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    DifferentiableAt ℝ (scaledQuot U k q f) x := by
  have hz_ball : scaleCube k x ∈ Metric.ball (0 : ℂ × ℝ) U.r₀ := by
    rw [mem_ball_zero_iff]
    exact (norm_scaleCube_le hk hx).trans_lt hk_r₀
  have hzt : scaleCube k x ∈ (U.chart q).target :=
    U.closedBall_subset_target q (Metric.ball_subset_closedBall hz_ball)
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart q).symm (scaleCube k x) :=
    (U.chart q).symm.contMDiffOn.contMDiffAt ((U.chart q).open_target.mem_nhds hzt)
  have hcomp : DifferentiableAt ℝ (fun z ↦ f ((U.chart q).symm z)) (scaleCube k x) :=
    (contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp (scaleCube k x) h1)).differentiableAt
      (by simp)
  have hnum : DifferentiableAt ℝ (fun u ↦ f ((U.chart q).symm (scaleCube k u))) x :=
    hcomp.comp x (hasFDerivAt_scaleCube k x).differentiableAt
  have hden : DifferentiableAt ℝ (fun u ↦ gauss k (scaleCube k u)) x :=
    ((contDiff_gauss k).differentiable (by simp) _).comp x
      (hasFDerivAt_scaleCube k x).differentiableAt
  have heq : scaledQuot U k q f =
      fun u ↦ f ((U.chart q).symm (scaleCube k u)) * (gauss k (scaleCube k u))⁻¹ := by
    funext u; dsimp only [scaledQuot]; rw [div_eq_mul_inv]
  rw [heq]
  exact hnum.mul (hden.inv (gauss_ne_zero k _))

@[simp] theorem delU_zero (x : Fin 3 → ℝ) : delU (fun _ ↦ (0 : ℂ)) x = 0 := by
  simp [delU, fderiv_const_apply]

theorem delU_add {h₁ h₂ : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (h1 : DifferentiableAt ℝ h₁ x) (h2 : DifferentiableAt ℝ h₂ x) :
    delU (fun u ↦ h₁ u + h₂ u) x = delU h₁ x + delU h₂ x := by
  dsimp only [delU]
  rw [(h1.hasFDerivAt.fun_add h2.hasFDerivAt).fderiv]
  simp only [add_apply]
  ring

theorem delU_const_mul (c : ℂ) {h : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hh : DifferentiableAt ℝ h x) :
    delU (fun u ↦ c * h u) x = c * delU h x := by
  dsimp only [delU]
  have hd : HasFDerivAt (fun u ↦ c * h u)
      ((ContinuousLinearMap.mul ℝ ℂ c).comp (fderiv ℝ h x)) x :=
    (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.comp x hh.hasFDerivAt
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  ring

theorem jetMap_zero (x : Fin 3 → ℝ) : jetMap (fun _ ↦ (0 : ℂ)) x = (0, 0) := by
  simp [jetMap]

theorem jetMap_add {h₁ h₂ : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (h1 : DifferentiableAt ℝ h₁ x) (h2 : DifferentiableAt ℝ h₂ x) :
    jetMap (fun u ↦ h₁ u + h₂ u) x = jetMap h₁ x + jetMap h₂ x := by
  refine Prod.ext ?_ ?_
  · dsimp only [jetMap]; simp only [Prod.fst_add]; rw [delU_add h1 h2]; ring
  · exact delU_add h1 h2

theorem jetMap_const_mul (c : ℂ) {h : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hh : DifferentiableAt ℝ h x) :
    jetMap (fun u ↦ c * h u) x = (c * (jetMap h x).1, c * (jetMap h x).2) := by
  refine Prod.ext ?_ ?_
  · dsimp only [jetMap]; rw [delU_const_mul c hh]; ring
  · exact delU_const_mul c hh

theorem jetMap_finsetSum {ι : Type*} (s : Finset ι) (h : ι → (Fin 3 → ℝ) → ℂ) {x : Fin 3 → ℝ}
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (h i) x) :
    jetMap (fun u ↦ ∑ i ∈ s, h i u) x =
      (∑ i ∈ s, (jetMap (h i) x).1, ∑ i ∈ s, (jetMap (h i) x).2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jetMap_zero]
  | @insert a t hat ih =>
    have ha : DifferentiableAt ℝ (h a) x := hd a (Finset.mem_insert_self a t)
    have ht : DifferentiableAt ℝ (fun u ↦ ∑ i ∈ t, h i u) x :=
      DifferentiableAt.fun_sum fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have heq : (fun u ↦ ∑ i ∈ insert a t, h i u) = fun u ↦ h a u + ∑ i ∈ t, h i u :=
      funext fun u ↦ Finset.sum_insert hat
    rw [heq, jetMap_add ha ht, ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)]
    refine Prod.ext ?_ ?_
    · simp [Finset.sum_insert hat]
    · simp [Finset.sum_insert hat]

theorem scaledQuot_add (k : ℝ) (q : Y) (f₁ f₂ : Y → ℂ) (x : Fin 3 → ℝ) :
    scaledQuot U k q (fun y ↦ f₁ y + f₂ y) x =
      scaledQuot U k q f₁ x + scaledQuot U k q f₂ x := by
  dsimp only [scaledQuot]; rw [add_div]

theorem scaledQuot_const_mul (k : ℝ) (q : Y) (c : ℂ) (f : Y → ℂ) (x : Fin 3 → ℝ) :
    scaledQuot U k q (fun y ↦ c * f y) x = c * scaledQuot U k q f x := by
  dsimp only [scaledQuot]; rw [mul_div_assoc]

theorem scaledQuot_finsetSum {ι : Type*} (s : Finset ι) (k : ℝ) (q : Y) (f : ι → Y → ℂ)
    (x : Fin 3 → ℝ) :
    scaledQuot U k q (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, scaledQuot U k q (f i) x := by
  dsimp only [scaledQuot]; rw [Finset.sum_div]

theorem jetMap_peak0_self {k : ℝ} (hk : 1 ≤ k) (hk_R : 4 / Real.sqrt k < peakRadius U)
    (q : Y) {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    jetMap (scaledQuot U k q (peak0 U k q)) x = (1, 0) := by
  have hopen : IsOpen {u : Fin 3 → ℝ | eucSq (scaleCube k u) < peakRadius U ^ 2 / 4} :=
    isOpen_lt (contDiff_eucSq.continuous.comp
      (continuous_iff_continuousAt.mpr fun u ↦ (hasFDerivAt_scaleCube k u).continuousAt))
      continuous_const
  have hx_mem : eucSq (scaleCube k x) < peakRadius U ^ 2 / 4 := by
    have hk_pos : 0 < k := by linarith
    have h1 := eucSq_scaleCube_le hk hx
    have h34 : 3 / k < 4 / k := div_lt_div_of_pos_right (by norm_num) hk_pos
    have hsq : 16 / k < peakRadius U ^ 2 := by
      have hpos : 0 < 4 / Real.sqrt k := div_pos (by norm_num) (Real.sqrt_pos.mpr hk_pos)
      calc 16 / k = (4 / Real.sqrt k) ^ 2 := by rw [div_pow, Real.sq_sqrt hk_pos.le]; norm_num
        _ < peakRadius U ^ 2 := pow_lt_pow_left₀ hk_R hpos.le two_ne_zero
    have h16 : 16 / k = 4 * (4 / k) := by ring
    linarith
  have hev : scaledQuot U k q (peak0 U k q) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hopen.mem_nhds hx_mem] with u hu
    have hu_norm : ‖scaleCube k u‖ ≤ peakRadius U := by
      have hsq : ‖scaleCube k u‖ ^ 2 ≤ peakRadius U ^ 2 := by
        have := norm_sq_le_eucSq (scaleCube k u)
        linarith [sq_nonneg (peakRadius U)]
      nlinarith [norm_nonneg (scaleCube k u), peakRadius_pos U]
    have hut : scaleCube k u ∈ (U.chart q).target :=
      U.closedBall_subset_target q
        (Metric.closedBall_subset_closedBall (peakRadius_le_r₀ U)
          (mem_closedBall_zero_iff.mpr hu_norm))
    have hus : (U.chart q).symm (scaleCube k u) ∈ (U.chart q).source := (U.chart q).map_target hut
    have hri : U.chart q ((U.chart q).symm (scaleCube k u)) = scaleCube k u :=
      (U.chart q).toPartialEquiv.right_inv hut
    dsimp only [scaledQuot]
    rw [peak0_eq_gauss_of_eucSq_le U k hus (by rw [hri]; exact hu.le), hri,
      div_self (gauss_ne_zero k _)]
  have hval : scaledQuot U k q (peak0 U k q) x = 1 := hev.self_of_nhds
  have hdel : delU (scaledQuot U k q (peak0 U k q)) x = 0 := by
    dsimp only [delU]; rw [hev.fderiv_eq, fderiv_const_apply]; simp
  refine Prod.ext ?_ hdel
  dsimp only [jetMap]; rw [hval, hdel]; simp

theorem jetMap_peak1_self {k : ℝ} (hk : 1 ≤ k) (hk_R : 4 / Real.sqrt k < peakRadius U)
    (q : Y) {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    jetMap (scaledQuot U k q (peak1 U k q)) x = (0, 1) := by
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hopen : IsOpen {u : Fin 3 → ℝ | eucSq (scaleCube k u) < peakRadius U ^ 2 / 4} :=
    isOpen_lt (contDiff_eucSq.continuous.comp
      (continuous_iff_continuousAt.mpr fun u ↦ (hasFDerivAt_scaleCube k u).continuousAt))
      continuous_const
  have hx_mem : eucSq (scaleCube k x) < peakRadius U ^ 2 / 4 := by
    have h1 := eucSq_scaleCube_le hk hx
    have h34 : 3 / k < 4 / k := div_lt_div_of_pos_right (by norm_num) hk_pos
    have hsq : 16 / k < peakRadius U ^ 2 := by
      have hpos : 0 < 4 / Real.sqrt k := div_pos (by norm_num) hsqk_pos
      calc 16 / k = (4 / Real.sqrt k) ^ 2 := by rw [div_pow, Real.sq_sqrt hk_pos.le]; norm_num
        _ < peakRadius U ^ 2 := pow_lt_pow_left₀ hk_R hpos.le two_ne_zero
    have h16 : 16 / k = 4 * (4 / k) := by ring
    linarith
  have hev : scaledQuot U k q (peak1 U k q) =ᶠ[𝓝 x] uCoord := by
    filter_upwards [hopen.mem_nhds hx_mem] with u hu
    have hu_norm : ‖scaleCube k u‖ ≤ peakRadius U := by
      have hsq : ‖scaleCube k u‖ ^ 2 ≤ peakRadius U ^ 2 := by
        have := norm_sq_le_eucSq (scaleCube k u)
        linarith [sq_nonneg (peakRadius U)]
      nlinarith [norm_nonneg (scaleCube k u), peakRadius_pos U]
    have hut : scaleCube k u ∈ (U.chart q).target :=
      U.closedBall_subset_target q
        (Metric.closedBall_subset_closedBall (peakRadius_le_r₀ U)
          (mem_closedBall_zero_iff.mpr hu_norm))
    have hus : (U.chart q).symm (scaleCube k u) ∈ (U.chart q).source := (U.chart q).map_target hut
    have hri : U.chart q ((U.chart q).symm (scaleCube k u)) = scaleCube k u :=
      (U.chart q).toPartialEquiv.right_inv hut
    dsimp only [scaledQuot]
    rw [peak1_eq_mul_gauss_of_eucSq_le U k hus (by rw [hri]; exact hu.le), hri,
      mul_div_cancel_right₀ _ (gauss_ne_zero k _)]
    apply Complex.ext
    · simp [scaleCube, uCoord, mul_div_cancel₀ _ hsqk_pos.ne']
    · simp [scaleCube, uCoord, mul_div_cancel₀ _ hsqk_pos.ne']
  let uCLM : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).smulRight (1 : ℂ) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).smulRight Complex.I
  have hu_clm : uCoord = ⇑uCLM := by
    funext u; apply Complex.ext <;> simp [uCoord, uCLM, Complex.real_smul]
  have hdel : delU (scaledQuot U k q (peak1 U k q)) x = 1 := by
    dsimp only [delU]
    rw [hev.fderiv_eq, hu_clm, ContinuousLinearMap.fderiv]
    simp only [uCLM, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.isValue, ite_true, one_ne_zero,
      zero_ne_one, ite_false, one_smul, zero_smul, add_zero, zero_add]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(1 / 2 : ℂ) * hI2
  have hval : scaledQuot U k q (peak1 U k q) x = uCoord x := hev.self_of_nhds
  refine Prod.ext ?_ hdel
  dsimp only [jetMap]; rw [hval, hdel]; simp

/-! ### 2. Exact Derivative Identities Relating `delU (scaledQuot)` and Global Operators -/

private theorem fderiv_scaledQuot_single {k : ℝ} (hk : 1 ≤ k) (hk_r₀ : 2 / Real.sqrt k < U.r₀)
    (q : Y) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    let z := scaleCube k x
    let F := fun u ↦ f ((U.chart q).symm u)
    fderiv ℝ (scaledQuot U k q f) x (Pi.single 0 1) =
      ((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
        (symHor1 F z - ((z.1.im / 2 : ℝ) : ℂ) * symRDeriv F z) +
        (((x 0 / 2 : ℝ) : ℂ) * scaledQuot U k q f x) ∧
    fderiv ℝ (scaledQuot U k q f) x (Pi.single 1 1) =
      ((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
        (symHor2 F z + ((z.1.re / 2 : ℝ) : ℂ) * symRDeriv F z) +
        (((x 1 / 2 : ℝ) : ℂ) * scaledQuot U k q f x) := by
  intro z F
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hz_ball : z ∈ Metric.ball (0 : ℂ × ℝ) U.r₀ := by
    rw [mem_ball_zero_iff]; exact (norm_scaleCube_le hk hx).trans_lt hk_r₀
  have hzt : z ∈ (U.chart q).target :=
    U.closedBall_subset_target q (Metric.ball_subset_closedBall hz_ball)
  have hF_d : DifferentiableAt ℝ F z := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart q).symm z :=
      (U.chart q).symm.contMDiffOn.contMDiffAt ((U.chart q).open_target.mem_nhds hzt)
    exact (contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp z h1)).differentiableAt (by simp)
  have hg_d : DifferentiableAt ℝ (gauss k) z := (contDiff_gauss k).differentiable (by simp) z
  have hq_d : DifferentiableAt ℝ (fun u ↦ F u / gauss k u) z := by
    have heq : (fun u ↦ F u / gauss k u) = fun u ↦ F u * (gauss k u)⁻¹ := by
      funext u; rw [div_eq_mul_inv]
    rw [heq]; exact hF_d.mul (hg_d.inv (gauss_ne_zero k z))
  have hcomp_deriv : ∀ v : Fin 3 → ℝ,
      fderiv ℝ (scaledQuot U k q f) x v =
        fderiv ℝ (fun u ↦ F u / gauss k u) z (scaleCubeCLM k v) :=
    fun v ↦ by
      have hc : HasFDerivAt ((fun u ↦ F u / gauss k u) ∘ scaleCube k)
          ((fderiv ℝ (fun u ↦ F u / gauss k u) z).comp (scaleCubeCLM k)) x :=
        hq_d.hasFDerivAt.comp x (hasFDerivAt_scaleCube k x)
      have heq : scaledQuot U k q f = (fun u ↦ F u / gauss k u) ∘ scaleCube k := rfl
      rw [heq, hc.fderiv]; rfl
  have hdiv_deriv : ∀ w : ℂ × ℝ,
      fderiv ℝ (fun u ↦ F u / gauss k u) z w =
        fderiv ℝ F z w / gauss k z - (F z / gauss k z) * fderiv ℝ (gaussPhase k) z w := by
    intro w
    have hinv_d :=
      ((hasDerivAt_inv (gauss_ne_zero k z)).hasFDerivAt.restrictScalars ℝ).comp z hg_d.hasFDerivAt
    have hmul_d := hF_d.hasFDerivAt.fun_mul hinv_d
    have heq : (fun u ↦ F u / gauss k u) = fun i ↦ F i * ((fun y ↦ y⁻¹) ∘ gauss k) i := by
      funext u; simp [div_eq_mul_inv]
    rw [heq, hmul_d.fderiv]
    have hg_fderiv : fderiv ℝ (gauss k) z w = gauss k z * fderiv ℝ (gaussPhase k) z w := by
      rw [fderiv_gauss_apply, mul_comm]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Function.comp_apply, smul_eq_mul]
    rw [hg_fderiv]
    have hgnz : gauss k z ≠ 0 := gauss_ne_zero k z
    field_simp [hgnz]
    ring
  have hdecomp1 : ((1 : ℂ), (0 : ℝ)) = symX z - (z.1.im / 2 : ℝ) • symR := by
    refine Prod.ext (by simp [symX_def, symR_def]) ?_
    simp [symX_def, symR_def]
  have hdecomp2 : (Complex.I, (0 : ℝ)) = symY z + (z.1.re / 2 : ℝ) • symR := by
    refine Prod.ext (by simp [symY_def, symR_def]) ?_
    simp only [symY_def, symR_def, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    ring
  have hgp1 : fderiv ℝ (gaussPhase k) z (1, 0) = -((k / 2 * z.1.re : ℝ) : ℂ) := by
    rw [fderiv_gaussPhase_apply]
    simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, Complex.ofReal_zero,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hgp2 : fderiv ℝ (gaussPhase k) z (Complex.I, 0) = -((k / 2 * z.1.im : ℝ) : ℂ) := by
    rw [fderiv_gaussPhase_apply]
    simp only [Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, Complex.ofReal_zero,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hsqk_c : (Real.sqrt k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqk_pos.ne'
  have hgnz : gauss k z ≠ 0 := gauss_ne_zero k z
  constructor
  · rw [hcomp_deriv, scaleCube_single0, map_smul, hdiv_deriv, hgp1, hdecomp1, map_sub, map_smul]
    have hsc : (Real.sqrt k)⁻¹ • (fderiv ℝ F z (symX z) - (z.1.im / 2) • fderiv ℝ F z symR) /
        gauss k z = ((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
          (symHor1 F z - ((z.1.im / 2 : ℝ) : ℂ) * symRDeriv F z) := by
      simp only [symHor1_def, symRDeriv_def, Complex.real_smul, Complex.ofReal_inv]
      field_simp [hsqk_c, hgnz]
    have hx0 : -((Real.sqrt k)⁻¹ : ℝ) • (F z / gauss k z * -((k / 2 * z.1.re : ℝ) : ℂ)) =
        (((x 0 / 2 : ℝ) : ℂ) * scaledQuot U k q f x) := by
      dsimp only [scaledQuot, F, z, scaleCube]
      simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      have hsq : (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) = (k : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hk_pos.le
      field_simp [hsqk_c, hgnz]
      rw [← hsq]; ring
    rw [smul_sub, ← smul_div_assoc, hsc]
    have h2 : (Real.sqrt k)⁻¹ • (F z / gauss k z * -((k / 2 * z.1.re : ℝ) : ℂ)) =
        -(((x 0 / 2 : ℝ) : ℂ) * scaledQuot U k q f x) := by
      have := hx0
      rw [neg_smul] at this
      exact neg_eq_iff_eq_neg.mp this
    rw [h2, sub_neg_eq_add]
  · rw [hcomp_deriv, scaleCube_single1, map_smul, hdiv_deriv, hgp2, hdecomp2, map_add, map_smul]
    have hsc : (Real.sqrt k)⁻¹ • (fderiv ℝ F z (symY z) + (z.1.re / 2) • fderiv ℝ F z symR) /
        gauss k z = ((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
          (symHor2 F z + ((z.1.re / 2 : ℝ) : ℂ) * symRDeriv F z) := by
      simp only [symHor2_def, symRDeriv_def, Complex.real_smul, Complex.ofReal_inv]
      field_simp [hsqk_c, hgnz]
    have hx1 : -((Real.sqrt k)⁻¹ : ℝ) • (F z / gauss k z * -((k / 2 * z.1.im : ℝ) : ℂ)) =
        (((x 1 / 2 : ℝ) : ℂ) * scaledQuot U k q f x) := by
      dsimp only [scaledQuot, F, z, scaleCube]
      simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      have hsq : (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) = (k : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hk_pos.le
      field_simp [hsqk_c, hgnz]
      rw [← hsq]; ring
    rw [smul_sub, ← smul_div_assoc, hsc]
    have h2 : (Real.sqrt k)⁻¹ • (F z / gauss k z * -((k / 2 * z.1.im : ℝ) : ℂ)) =
        -(((x 1 / 2 : ℝ) : ℂ) * scaledQuot U k q f x) := by
      have := hx1
      rw [neg_smul] at this
      exact neg_eq_iff_eq_neg.mp this
    rw [h2, sub_neg_eq_add]

/-- Exact formula expressing `delU (scaledQuot U k q f) x` in terms of `symDel`, `symReebErr`,
and `scaledQuot`. -/
theorem delU_scaledQuot_eq {k : ℝ} (hk : 1 ≤ k) (hk_r₀ : 2 / Real.sqrt k < U.r₀)
    (q : Y) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    let z := scaleCube k x
    let F := fun u ↦ f ((U.chart q).symm u)
    delU (scaledQuot U k q f) x =
      ((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
        (symDel F z - (Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z) +
        ((1 / 2 : ℂ) * starRingEnd ℂ (uCoord x)) * scaledQuot U k q f x := by
  intro z F
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsqk_c : (Real.sqrt k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqk_pos.ne'
  have hgnz : gauss k z ≠ 0 := gauss_ne_zero k z
  obtain ⟨h0, h1⟩ := fderiv_scaledQuot_single U hk hk_r₀ q hf hx
  dsimp only [delU]
  rw [h0, h1]
  have hR_eq : symRDeriv F z = symReebErr k F z + (Complex.I * (k : ℂ)) * F z := by
    dsimp only [symReebErr_def]; ring
  rw [hR_eq]
  have hcomb_z : ((z.1.im / 2 : ℝ) : ℂ) + Complex.I * ((z.1.re / 2 : ℝ) : ℂ) =
      (Complex.I / 2 : ℂ) * starRingEnd ℂ z.1 := by
    apply Complex.ext <;> simp <;> ring
  have hcomb_x : ((x 0 / 2 : ℝ) : ℂ) - Complex.I * ((x 1 / 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) * starRingEnd ℂ (uCoord x) := by
    apply Complex.ext <;> simp [uCoord] <;> ring
  have hconj_z : starRingEnd ℂ z.1 = starRingEnd ℂ (uCoord x) / (Real.sqrt k : ℂ) := by
    apply Complex.ext <;>
      simp [z, scaleCube, uCoord, Complex.div_ofReal_re, Complex.div_ofReal_im, neg_div]
  have hsq_c : (Real.sqrt k : ℂ) ^ 2 = (k : ℂ) := by
    exact_mod_cast Real.sq_sqrt hk_pos.le
  have hquot : scaledQuot U k q f x = F z / gauss k z := rfl
  dsimp only [symDel_def]
  calc (1 / 2 : ℂ) *
        (((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
            (symHor1 F z - ((z.1.im / 2 : ℝ) : ℂ) * (symReebErr k F z + Complex.I * ↑k * F z)) +
          ((x 0 / 2 : ℝ) : ℂ) * scaledQuot U k q f x -
        Complex.I *
          (((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
              (symHor2 F z + ((z.1.re / 2 : ℝ) : ℂ) * (symReebErr k F z + Complex.I * ↑k * F z)) +
            ((x 1 / 2 : ℝ) : ℂ) * scaledQuot U k q f x))
      = ((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
          ((1 / 2 : ℂ) * (symHor1 F z - Complex.I * symHor2 F z) -
            (1 / 2 : ℂ) * (((z.1.im / 2 : ℝ) : ℂ) + Complex.I * ((z.1.re / 2 : ℝ) : ℂ)) *
              (symReebErr k F z + Complex.I * ↑k * F z)) +
        (1 / 2 : ℂ) * (((x 0 / 2 : ℝ) : ℂ) - Complex.I * ((x 1 / 2 : ℝ) : ℂ)) *
          scaledQuot U k q f x := by ring
    _ = ((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
          ((1 / 2 : ℂ) * (symHor1 F z - Complex.I * symHor2 F z) -
            (Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 *
              (symReebErr k F z + Complex.I * ↑k * F z)) +
        (1 / 4 : ℂ) * starRingEnd ℂ (uCoord x) * scaledQuot U k q f x := by
        rw [hcomb_z, hcomb_x]; ring
    _ = ((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
          ((1 / 2 : ℂ) * (symHor1 F z - Complex.I * symHor2 F z) -
            (Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z) +
        ((1 / 2 : ℂ) * starRingEnd ℂ (uCoord x)) * scaledQuot U k q f x := by
        rw [hquot, hconj_z]
        field_simp [hsqk_c, hgnz]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (-2 * starRingEnd ℂ (uCoord x) * F z * hsq_c -
          2 * starRingEnd ℂ (uCoord x) * (k : ℂ) * F z * hI2)

theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have h2 : (9 / 10 : ℝ) ^ 10 ≤ Real.exp (-1) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) h1 10
    rwa [← Real.exp_nat_mul, show (10 : ℕ) * (-(1 / 10 : ℝ)) = -1 by norm_num] at hp
  have h3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have : (1 / 3 : ℝ) ≤ (9 / 10 : ℝ) ^ 10 := by norm_num
    linarith
  have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) h3
  rw [Real.exp_neg, inv_inv] at h4
  linarith

/-- Uniform upper bound on `jetMap (scaledQuot U k q f) x` from global `C⁰`/`C¹`/`reebErr`
bounds at `y = (U.chart q).symm (scaleCube k x)`. -/
theorem jetMap_norm_le_of_global_bounds {k : ℝ} (hk : 1 ≤ k)
    (hk_small : 2 / Real.sqrt k < min U.rTr (U.δTr / U.CLip))
    (q : Y) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {x : Fin 3 → ℝ} (hx : x ∈ unitCube)
    {M₀ M₁ M_R : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hMR : 0 ≤ M_R)
    (hf0 : ‖f ((U.chart q).symm (scaleCube k x))‖ ≤ M₀)
    (hf1 : ‖dX1 U f ((U.chart q).symm (scaleCube k x))‖ ≤ M₁ * Real.sqrt k)
    (hf2 : ‖dX2 U f ((U.chart q).symm (scaleCube k x))‖ ≤ M₁ * Real.sqrt k)
    (hfR : ‖reebErr U k f ((U.chart q).symm (scaleCube k x))‖ ≤ M_R * Real.sqrt k) :
    let C_jet : ℝ := 12 * (1 + U.CTr)
    ‖(jetMap (scaledQuot U k q f) x).1‖ ≤ C_jet * (M₀ + M₁ + M_R) ∧
    ‖(jetMap (scaledQuot U k q f) x).2‖ ≤ C_jet * (M₀ + M₁ + M_R) := by
  intro C_jet
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsqk_ge1 : 1 ≤ Real.sqrt k := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk
  set z := scaleCube k x
  set y := (U.chart q).symm z
  have hz_rtr : ‖z‖ < U.rTr :=
    (norm_scaleCube_le hk hx).trans_lt (lt_of_lt_of_le hk_small (min_le_left _ _))
  have hz_r₀ : 2 / Real.sqrt k < U.r₀ :=
    (lt_of_lt_of_le hk_small (min_le_left _ _)).trans_le (by linarith [U.rTr_le, U.r₀_pos])
  have hzt : z ∈ (U.chart q).target :=
    U.closedBall_subset_target q (mem_closedBall_zero_iff.mpr (by linarith [U.rTr_le, U.r₀_pos]))
  have hy_q : y ∈ (U.chart q).source := (U.chart q).map_target hzt
  have hri : U.chart q y = z := (U.chart q).toPartialEquiv.right_inv hzt
  have hdist_qy : U.distY q y < U.δTr := by
    have hq0 : (U.chart q).symm 0 = q := by
      have h := (U.chart q).toPartialEquiv.left_inv (U.mem_source q)
      rwa [U.chart_self q] at h
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
      mem_closedBall_zero_iff.mpr (by linarith [U.rTr_le, U.r₀_pos])
    have h0_cl : (0 : ℂ × ℝ) ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
      mem_closedBall_self U.r₀_pos.le
    have hdl := U.dist_le_of_mem_closedBall q 0 h0_cl z hz_cl
    rw [hq0, zero_sub, norm_neg] at hdl
    have hlt : 2 / Real.sqrt k < U.δTr / U.CLip := lt_of_lt_of_le hk_small (min_le_right _ _)
    have hmul : U.CLip * (2 / Real.sqrt k) < U.δTr := (lt_div_iff₀' U.CLip_pos).mp hlt
    exact hdl.trans_lt
      ((mul_le_mul_of_nonneg_left (norm_scaleCube_le hk hx) U.CLip_pos.le).trans_lt hmul)
  have hdist_yq : U.distY y q < U.δTr := by
    have hsym : U.distY y q = U.distY q y := by
      dsimp only [UniformContactAtlas.distY_def]; exact norm_sub_rev _ _
    rwa [hsym]
  -- Bound `‖symDel F z‖` using `delHor_dbarHor_eq_chart` reversed via `U.trans_fderiv_le q y`
  set F := fun u ↦ f ((U.chart q).symm u)
  set ψ_inv := fun u ↦ U.chart y ((U.chart q).symm u)
  have hDψ_inv : ‖fderiv ℝ ψ_inv z‖ ≤ U.CTr :=
    U.trans_fderiv_le q y hdist_qy z (mem_ball_zero_iff.mpr hz_rtr)
  have hsym12 : ‖symHor1 F z‖ ≤ 2 * U.CTr * M₁ * Real.sqrt k ∧
      ‖symHor2 F z‖ ≤ 2 * U.CTr * M₁ * Real.sqrt k := by
    have hψ_at : DifferentiableAt ℝ ψ_inv z :=
      ((U.trans_contDiffOn q y hdist_qy).contDiffAt
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz_rtr))).differentiableAt (by simp)
    have hψz0 : ψ_inv z = 0 := by dsimp only [ψ_inv, y]; exact U.chart_self y
    have hfy_at : DifferentiableAt ℝ (fun u ↦ f ((U.chart y).symm u)) 0 := by
      have h0t : (0 : ℂ × ℝ) ∈ (U.chart y).target :=
        U.closedBall_subset_target y (mem_closedBall_self U.r₀_pos.le)
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart y).symm 0 :=
        (U.chart y).symm.contMDiffOn.contMDiffAt ((U.chart y).open_target.mem_nhds h0t)
      exact (contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp 0 h1)).differentiableAt (by simp)
    have hevF : F =ᶠ[𝓝 z] (fun u ↦ f ((U.chart y).symm u)) ∘ ψ_inv := by
      have hopen : IsOpen ((U.chart q).target ∩ (U.chart q).symm ⁻¹' (U.chart y).source) :=
        (U.chart q).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
          (U.chart q).open_target (U.chart y).open_source
      have hmem : z ∈ (U.chart q).target ∩ (U.chart q).symm ⁻¹' (U.chart y).source :=
        ⟨hzt, U.mem_source y⟩
      filter_upwards [hopen.mem_nhds hmem] with u hu
      dsimp only [Function.comp, F, ψ_inv]
      have hli : (U.chart y).symm (U.chart y ((U.chart q).symm u)) = (U.chart q).symm u :=
        (U.chart y).toPartialEquiv.left_inv hu.2
      rw [hli]
    have hvec_bound : ∀ v : ℂ × ℝ, symDarbouxForm.1 z ![v] = 0 → ‖v‖ ≤ 1 →
        ‖fderiv ℝ F z v‖ ≤ 2 * U.CTr * M₁ * Real.sqrt k := by
      intro v hv_ker hv_norm
      have hpb := transition_symDarbouxForm_pullback U q y hzt (U.mem_source y) v
      rw [hv_ker] at hpb
      change symDarbouxForm.1 (ψ_inv z) ![fderiv ℝ ψ_inv z v] = 0 at hpb
      rw [hψz0] at hpb
      have hspan := eq_smul_symX_add_smul_symY_of_symDarbouxForm_zero hpb
      have hsymX0 : symX (0 : ℂ × ℝ) = (1, 0) := by simp [symX_def]
      have hsymY0 : symY (0 : ℂ × ℝ) = (Complex.I, 0) := by simp [symY_def]
      rw [hsymX0, hsymY0] at hspan
      rw [hevF.fderiv_eq, fderiv_comp z (by rwa [hψz0]) hψ_at]
      change ‖fderiv ℝ (fun u ↦ f ((U.chart y).symm u)) (ψ_inv z) (fderiv ℝ ψ_inv z v)‖ ≤ _
      rw [hψz0, hspan, map_add, map_smul, map_smul]
      have hfv : ‖(fderiv ℝ ψ_inv z v).1‖ ≤ U.CTr := by
        calc ‖(fderiv ℝ ψ_inv z v).1‖ ≤ ‖fderiv ℝ ψ_inv z v‖ := norm_fst_le _
          _ ≤ ‖fderiv ℝ ψ_inv z‖ * ‖v‖ := (fderiv ℝ ψ_inv z).le_opNorm v
          _ ≤ U.CTr * 1 := mul_le_mul hDψ_inv hv_norm (norm_nonneg v) U.CTr_pos.le
          _ = U.CTr := mul_one _
      have hre : |(fderiv ℝ ψ_inv z v).1.re| ≤ U.CTr := (Complex.abs_re_le_norm _).trans hfv
      have him : |(fderiv ℝ ψ_inv z v).1.im| ≤ U.CTr := (Complex.abs_im_le_norm _).trans hfv
      calc ‖(fderiv ℝ ψ_inv z v).1.re • dX1 U f y + (fderiv ℝ ψ_inv z v).1.im • dX2 U f y‖
          ≤ ‖(fderiv ℝ ψ_inv z v).1.re • dX1 U f y‖ + ‖(fderiv ℝ ψ_inv z v).1.im • dX2 U f y‖ :=
            norm_add_le _ _
        _ = |(fderiv ℝ ψ_inv z v).1.re| * ‖dX1 U f y‖ +
            |(fderiv ℝ ψ_inv z v).1.im| * ‖dX2 U f y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ U.CTr * (M₁ * Real.sqrt k) + U.CTr * (M₁ * Real.sqrt k) :=
            add_le_add (mul_le_mul hre hf1 (norm_nonneg _) U.CTr_pos.le)
              (mul_le_mul him hf2 (norm_nonneg _) U.CTr_pos.le)
        _ = 2 * U.CTr * M₁ * Real.sqrt k := by ring
    have hsymX_norm : ‖symX z‖ ≤ 1 := by
      rw [Prod.norm_def]
      simp only [symX_def, norm_one, Real.norm_eq_abs, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have him : |z.1.im| ≤ 1 := by
        dsimp only [z, scaleCube]
        rw [abs_div, abs_of_pos hsqk_pos]
        exact (div_le_one hsqk_pos).mpr ((hx 1).trans hsqk_ge1)
      exact max_le le_rfl (by linarith)
    have hsymY_norm : ‖symY z‖ ≤ 1 := by
      rw [Prod.norm_def]
      simp only [symY_def, Complex.norm_I, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hre : |z.1.re| ≤ 1 := by
        dsimp only [z, scaleCube]
        rw [abs_div, abs_of_pos hsqk_pos]
        exact (div_le_one hsqk_pos).mpr ((hx 0).trans hsqk_ge1)
      exact max_le le_rfl (by linarith)
    exact ⟨hvec_bound (symX z) (symDarbouxForm_symX z) hsymX_norm,
      hvec_bound (symY z) (symDarbouxForm_symY z) hsymY_norm⟩
  have hdelF : ‖symDel F z‖ ≤ 2 * U.CTr * M₁ * Real.sqrt k := by
    dsimp only [symDel_def]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
    have htri : ‖symHor1 F z - Complex.I * symHor2 F z‖ ≤ ‖symHor1 F z‖ + ‖symHor2 F z‖ := by
      calc ‖symHor1 F z - Complex.I * symHor2 F z‖
          ≤ ‖symHor1 F z‖ + ‖Complex.I * symHor2 F z‖ := norm_sub_le _ _
        _ = ‖symHor1 F z‖ + ‖symHor2 F z‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    linarith [hsym12.1, hsym12.2]
  have hreebF : ‖symReebErr k F z‖ ≤ M_R * Real.sqrt k := by
    have heq : symReebErr k F z = reebErr U k f y := by
      dsimp only [symReebErr_def, reebErr_def]
      rw [dReeb_eq_symRDeriv U hf hy_q, hri]
    rw [heq]; exact hfR
  have hexp1 : Real.exp 1 ≤ 3 := exp_one_le_three
  have hgauss_inv : ‖(gauss k z)⁻¹‖ ≤ 3 := by
    rw [norm_inv]
    have hge := norm_gauss_scaleCube_ge hk hx
    have hpos : 0 < Real.exp (-1) := Real.exp_pos _
    calc ‖gauss k z‖⁻¹ ≤ (Real.exp (-1))⁻¹ := inv_anti₀ hpos hge
      _ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
      _ ≤ 3 := hexp1
  have hh_norm : ‖scaledQuot U k q f x‖ ≤ 3 * M₀ := by
    dsimp only [scaledQuot]
    rw [div_eq_mul_inv, norm_mul]
    calc ‖f y‖ * ‖(gauss k z)⁻¹‖ ≤ M₀ * 3 := mul_le_mul hf0 hgauss_inv (norm_nonneg _) hM₀
      _ = 3 * M₀ := mul_comm _ _
  have hdelU_norm : ‖delU (scaledQuot U k q f) x‖ ≤
      (6 * U.CTr * M₁ + 2 * M_R + 3 * M₀) := by
    rw [delU_scaledQuot_eq U hk hz_r₀ q hf hx]
    have hterm1 : ‖((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
        (symDel F z - (Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z)‖ ≤
        6 * U.CTr * M₁ + 2 * M_R := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsqk_pos, mul_inv]
      have hz1 : ‖starRingEnd ℂ z.1‖ ≤ 2 / Real.sqrt k := by
        rw [Complex.norm_conj]
        exact (norm_fst_le z).trans (norm_scaleCube_le hk hx)
      have hsub : ‖symDel F z - (Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z‖ ≤
          2 * U.CTr * M₁ * Real.sqrt k + (1 / 2) * M_R := by
        have hI4 : ‖(Complex.I / 4 : ℂ)‖ = 1 / 4 := by simp
        have h2 : ‖(Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z‖ ≤
            (1 / 2) * M_R := by
          rw [norm_mul, norm_mul, hI4]
          calc (1 / 4) * ‖starRingEnd ℂ z.1‖ * ‖symReebErr k F z‖
              ≤ (1 / 4) * (2 / Real.sqrt k) * (M_R * Real.sqrt k) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hz1 (by norm_num)) hreebF (norm_nonneg _)
                  (by positivity)
            _ = (1 / 2) * M_R := by field_simp [hsqk_pos.ne']; ring
        calc _ ≤ ‖symDel F z‖ + ‖(Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z‖ :=
              norm_sub_le _ _
          _ ≤ 2 * U.CTr * M₁ * Real.sqrt k + (1 / 2) * M_R := add_le_add hdelF h2
      have h1 : (Real.sqrt k)⁻¹ * (2 * U.CTr * M₁ * Real.sqrt k + (1 / 2) * M_R) ≤
          2 * U.CTr * M₁ + (1 / 2) * M_R := by
        rw [mul_add]
        have ha : (Real.sqrt k)⁻¹ * (2 * U.CTr * M₁ * Real.sqrt k) = 2 * U.CTr * M₁ := by
          field_simp [hsqk_pos.ne']
        have hb : (Real.sqrt k)⁻¹ * ((1 / 2) * M_R) ≤ 1 * ((1 / 2) * M_R) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hsqk_ge1) (by positivity)
        linarith
      have hgi : ‖gauss k z‖⁻¹ ≤ 3 := by simpa [norm_inv] using hgauss_inv
      calc (Real.sqrt k)⁻¹ * ‖gauss k z‖⁻¹ *
            ‖symDel F z - (Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z‖
          = ‖gauss k z‖⁻¹ * ((Real.sqrt k)⁻¹ *
            ‖symDel F z - (Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z‖) := by ring
        _ ≤ 3 * (2 * U.CTr * M₁ + (1 / 2) * M_R) :=
            mul_le_mul hgi ((mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hsqk_pos.le)).trans h1)
              (by positivity) (by norm_num)
        _ ≤ 6 * U.CTr * M₁ + 2 * M_R := by linarith
    have hterm2 : ‖((1 / 2 : ℂ) * starRingEnd ℂ (uCoord x)) * scaledQuot U k q f x‖ ≤ 3 * M₀ := by
      rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, Complex.norm_conj]
      calc (1 / 2) * ‖uCoord x‖ * ‖scaledQuot U k q f x‖
          ≤ (1 / 2) * 2 * (3 * M₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (norm_uCoord_le hx) (by norm_num))
              hh_norm (norm_nonneg _) (by norm_num)
        _ = 3 * M₀ := by ring
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hC_pos : 0 < U.CTr := U.CTr_pos
  have h2_le : ‖(jetMap (scaledQuot U k q f) x).2‖ ≤ C_jet * (M₀ + M₁ + M_R) := by
    dsimp only [jetMap, C_jet]
    have h1 : 6 * U.CTr * M₁ + 2 * M_R + 3 * M₀ ≤ 12 * (1 + U.CTr) * (M₀ + M₁ + M_R) := by
      nlinarith
    exact hdelU_norm.trans h1
  have h1_le : ‖(jetMap (scaledQuot U k q f) x).1‖ ≤ C_jet * (M₀ + M₁ + M_R) := by
    dsimp only [jetMap, C_jet]
    have hprod : ‖uCoord x * delU (scaledQuot U k q f) x‖ ≤
        2 * (6 * U.CTr * M₁ + 2 * M_R + 3 * M₀) := by
      rw [norm_mul]
      exact mul_le_mul (norm_uCoord_le hx) hdelU_norm (norm_nonneg _) (by norm_num)
    have hsum : 3 * M₀ + 2 * (6 * U.CTr * M₁ + 2 * M_R + 3 * M₀) ≤
        12 * (1 + U.CTr) * (M₀ + M₁ + M_R) := by
      nlinarith
    exact ((norm_sub_le _ _).trans (add_le_add hh_norm hprod)).trans hsum
  exact ⟨h1_le, h2_le⟩

/-- Lower bound on `‖delHor U f y‖` from a lower bound `η` on `jetMap (scaledQuot U k q f) x`
when `‖f y‖ < η / 36`. -/
theorem delHor_ge_of_jetMap_ge {k : ℝ} (hk : 1 ≤ k)
    (hk_small : 2 / Real.sqrt k < min U.rTr (U.δTr / U.CLip))
    (q : Y) {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {x : Fin 3 → ℝ} (hx : x ∈ unitCube)
    {η M_dbar M_R : ℝ} (hη : 0 < η) (hMR : 0 ≤ M_R)
    (hjet : η ≤ max ‖(jetMap (scaledQuot U k q f) x).1‖ ‖(jetMap (scaledQuot U k q f) x).2‖)
    (hf_small : ‖f ((U.chart q).symm (scaleCube k x))‖ < η / 36)
    (hdbar : ‖dbarHor U f ((U.chart q).symm (scaleCube k x))‖ ≤ M_dbar)
    (hreeb : ‖reebErr U k f ((U.chart q).symm (scaleCube k x))‖ ≤ M_R * Real.sqrt k) :
    (1 + (U.CAnti * U.δTr) ^ 2) * ‖delHor U f ((U.chart q).symm (scaleCube k x))‖ ≥
      (η / 12) * Real.sqrt k - M_R - (U.CAnti * U.δTr) * M_dbar := by
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  set z := scaleCube k x
  set y := (U.chart q).symm z
  have hz_rtr : ‖z‖ < U.rTr :=
    (norm_scaleCube_le hk hx).trans_lt (lt_of_lt_of_le hk_small (min_le_left _ _))
  have hz_r₀ : 2 / Real.sqrt k < U.r₀ :=
    (lt_of_lt_of_le hk_small (min_le_left _ _)).trans_le (by linarith [U.rTr_le, U.r₀_pos])
  have hzt : z ∈ (U.chart q).target :=
    U.closedBall_subset_target q (mem_closedBall_zero_iff.mpr (by linarith [U.rTr_le, U.r₀_pos]))
  have hy_q : y ∈ (U.chart q).source := (U.chart q).map_target hzt
  have hri : U.chart q y = z := (U.chart q).toPartialEquiv.right_inv hzt
  have hdist_yq : U.distY y q < U.δTr := by
    have hq0 : (U.chart q).symm 0 = q := by
      have h := (U.chart q).toPartialEquiv.left_inv (U.mem_source q)
      rwa [U.chart_self q] at h
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
      mem_closedBall_zero_iff.mpr (by linarith [U.rTr_le, U.r₀_pos])
    have h0_cl : (0 : ℂ × ℝ) ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
      mem_closedBall_self U.r₀_pos.le
    have hdl := U.dist_le_of_mem_closedBall q z hz_cl 0 h0_cl
    rw [hq0, sub_zero] at hdl
    have hlt : 2 / Real.sqrt k < U.δTr / U.CLip := lt_of_lt_of_le hk_small (min_le_right _ _)
    have hmul : U.CLip * (2 / Real.sqrt k) < U.δTr := (lt_div_iff₀' U.CLip_pos).mp hlt
    exact hdl.trans_lt
      ((mul_le_mul_of_nonneg_left (norm_scaleCube_le hk hx) U.CLip_pos.le).trans_lt hmul)
  have hexp1 : Real.exp 1 ≤ 3 := exp_one_le_three
  have hgauss_inv : ‖(gauss k z)⁻¹‖ ≤ 3 := by
    rw [norm_inv]
    calc ‖gauss k z‖⁻¹ ≤ (Real.exp (-1))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) (norm_gauss_scaleCube_ge hk hx)
      _ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
      _ ≤ 3 := hexp1
  have hgauss_ge : (1 / 3 : ℝ) ≤ ‖gauss k z‖ := by
    have hpos : 0 < ‖gauss k z‖ := norm_pos_iff.mpr (gauss_ne_zero k z)
    have hle : ‖gauss k z‖⁻¹ ≤ 3 := by simpa [norm_inv] using hgauss_inv
    rw [one_div]
    exact (inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 3)).mp hle
  have hh_lt : ‖scaledQuot U k q f x‖ < η / 12 := by
    dsimp only [scaledQuot]
    rw [div_eq_mul_inv, norm_mul]
    calc ‖f y‖ * ‖(gauss k z)⁻¹‖ ≤ ‖f y‖ * 3 := mul_le_mul_of_nonneg_left hgauss_inv (norm_nonneg _)
      _ < (η / 36) * 3 := by linarith
      _ = η / 12 := by ring
  -- Step 1: `η / 3 ≤ ‖delU (scaledQuot U k q f) x‖`
  have hdelU_ge : η / 3 ≤ ‖delU (scaledQuot U k q f) x‖ := by
    by_contra hlt
    push Not at hlt
    have h1 : ‖(jetMap (scaledQuot U k q f) x).1‖ < η := by
      dsimp only [jetMap]
      have hp : ‖uCoord x * delU (scaledQuot U k q f) x‖ ≤ 2 * ‖delU (scaledQuot U k q f) x‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_uCoord_le hx) (norm_nonneg _)
      have htri := norm_sub_le (scaledQuot U k q f x) (uCoord x * delU (scaledQuot U k q f) x)
      linarith
    have h2 : ‖(jetMap (scaledQuot U k q f) x).2‖ < η := by
      dsimp only [jetMap]; linarith
    exact (max_lt h1 h2).not_ge hjet
  -- Step 2: lower bound `‖symDel F z‖` from `delU_scaledQuot_eq`
  set F := fun u ↦ f ((U.chart q).symm u)
  have hdelF_ge : (η / 12) * Real.sqrt k - M_R ≤ ‖symDel F z‖ := by
    have heq := delU_scaledQuot_eq U hk hz_r₀ q hf hx
    have hterm2 : ‖((1 / 2 : ℂ) * starRingEnd ℂ (uCoord x)) * scaledQuot U k q f x‖ < η / 12 := by
      rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, Complex.norm_conj]
      calc (1 / 2) * ‖uCoord x‖ * ‖scaledQuot U k q f x‖
          ≤ (1 / 2) * 2 * ‖scaledQuot U k q f x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_uCoord_le hx) (by norm_num))
              (norm_nonneg _)
        _ = ‖scaledQuot U k q f x‖ := by ring
        _ < η / 12 := hh_lt
    have hterm1_ge : η / 4 ≤ ‖((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
        (symDel F z - (Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z)‖ := by
      have htri := norm_add_le
        (((Real.sqrt k : ℂ) * gauss k z)⁻¹ *
          (symDel F z - (Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z))
        (((1 / 2 : ℂ) * starRingEnd ℂ (uCoord x)) * scaledQuot U k q f x)
      rw [← heq] at htri
      linarith
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsqk_pos] at hterm1_ge
    have hprod_pos : 0 < Real.sqrt k * ‖gauss k z‖ :=
      mul_pos hsqk_pos (norm_pos_iff.mpr (gauss_ne_zero k z))
    have hsub_ge : (η / 4) * (Real.sqrt k * ‖gauss k z‖) ≤
        ‖symDel F z - (Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z‖ := by
      have h := mul_le_mul_of_nonneg_left hterm1_ge hprod_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul, mul_comm] at h
    have hreebF : ‖symReebErr k F z‖ ≤ M_R * Real.sqrt k := by
      have hre : symReebErr k F z = reebErr U k f y := by
        dsimp only [symReebErr_def, reebErr_def]
        rw [dReeb_eq_symRDeriv U hf hy_q, hri]
      rw [hre]; exact hreeb
    have hI4_term : ‖(Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z‖ ≤ M_R := by
      have hz1 : ‖starRingEnd ℂ z.1‖ ≤ 2 / Real.sqrt k := by
        rw [Complex.norm_conj]; exact (norm_fst_le z).trans (norm_scaleCube_le hk hx)
      rw [norm_mul, norm_mul, show ‖(Complex.I / 4 : ℂ)‖ = 1 / 4 by simp]
      calc (1 / 4) * ‖starRingEnd ℂ z.1‖ * ‖symReebErr k F z‖
          ≤ (1 / 4) * (2 / Real.sqrt k) * (M_R * Real.sqrt k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz1 (by norm_num)) hreebF (norm_nonneg _)
              (by positivity)
        _ = (1 / 2) * M_R := by field_simp [hsqk_pos.ne']; ring
        _ ≤ M_R := by linarith
    have htri := norm_sub_le (symDel F z)
      ((Complex.I / 4 : ℂ) * starRingEnd ℂ z.1 * symReebErr k F z)
    have hleft : (η / 12) * Real.sqrt k ≤ (η / 4) * (Real.sqrt k * ‖gauss k z‖) := by
      have := mul_le_mul_of_nonneg_left hgauss_ge
        (mul_nonneg (by positivity : 0 ≤ η / 4) hsqk_pos.le)
      linarith
    linarith
  -- Step 3: Invert `(αA, βA)` via `‖αA‖² - ‖βA‖² = 1`
  obtain ⟨hdel_eq, hdbar_eq⟩ := delHor_dbarHor_eq_chart U hf hy_q
  rw [hri] at hdel_eq hdbar_eq
  set A : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      ((fderiv ℝ (fun u ↦ U.chart q ((U.chart y).symm u)) 0).comp
        (ContinuousLinearMap.inl ℝ ℂ ℝ))
  set αA : ℂ := (A 1 - Complex.I * A Complex.I) / 2
  set βA : ℂ := (A 1 + Complex.I * A Complex.I) / 2
  have hA_symp : ∀ u v : ℂ, cpxOmega (A u) (A v) = cpxOmega u v := fun u v ↦ by
    have h := transition_horiz_preserves_cpxOmega (U.chart_pullback y) (U.chart_pullback q)
      (U.mem_source y) hy_q (u, 0) (v, 0)
    rw [U.chart_self y] at h
    exact h
  obtain ⟨hg1, hg2, hg12⟩ := U.trans_gram_bound y q hdist_yq
  have hε_nn : 0 ≤ U.CAnti * U.distY y q := mul_nonneg U.CAnti_nonneg (norm_nonneg _)
  obtain ⟨_, hdet, hβ_le, hα_sub⟩ := sl2_antiholomorphic_bound A hA_symp hε_nn hg1 hg2 hg12
  have hinv : symDel F z = starRingEnd ℂ αA * delHor U f y - starRingEnd ℂ βA * dbarHor U f y := by
    rw [hdel_eq, hdbar_eq]
    have hnorm_c : starRingEnd ℂ αA * αA - starRingEnd ℂ βA * βA = 1 := by
      have ha : starRingEnd ℂ αA * αA = ((‖αA‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hb : starRingEnd ℂ βA * βA = ((‖βA‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [ha, hb, ← Complex.ofReal_sub, hdet, Complex.ofReal_one]
    linear_combination -symDel F z * hnorm_c
  have hβ_bound : ‖βA‖ ≤ U.CAnti * U.δTr :=
    hβ_le.trans (mul_le_mul_of_nonneg_left hdist_yq.le U.CAnti_nonneg)
  have hα_bound : ‖αA‖ ≤ 1 + (U.CAnti * U.δTr) ^ 2 := by
    have h1 : ‖αA‖ - 1 ≤ (U.CAnti * U.distY y q) ^ 2 := (abs_le.mp hα_sub).2
    have h2 : U.CAnti * U.distY y q ≤ U.CAnti * U.δTr :=
      mul_le_mul_of_nonneg_left hdist_yq.le U.CAnti_nonneg
    have h3 : (U.CAnti * U.distY y q) ^ 2 ≤ (U.CAnti * U.δTr) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg U.CAnti_nonneg U.δTr_pos.le]) h2
    linarith
  have hsym_le : ‖symDel F z‖ ≤
      (1 + (U.CAnti * U.δTr) ^ 2) * ‖delHor U f y‖ + (U.CAnti * U.δTr) * M_dbar := by
    rw [hinv]
    have ht1 : ‖starRingEnd ℂ αA * delHor U f y‖ ≤
        (1 + (U.CAnti * U.δTr) ^ 2) * ‖delHor U f y‖ := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right hα_bound (norm_nonneg _)
    have ht2 : ‖starRingEnd ℂ βA * dbarHor U f y‖ ≤ (U.CAnti * U.δTr) * M_dbar := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hβ_bound hdbar (norm_nonneg _) (mul_nonneg U.CAnti_nonneg U.δTr_pos.le)
    exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
  linarith

end ScaledQuotient

end PaperLib.Contact
