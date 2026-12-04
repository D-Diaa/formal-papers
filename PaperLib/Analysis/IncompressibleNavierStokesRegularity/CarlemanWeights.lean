module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.CarlemanIdentity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Explicit Carleman Weight Specializations

This module specializes the vector-valued smooth Carleman inequality
`carleman_master_smooth_vec3` to the three explicit space-time exponential weights used in the
Escauriaza–Seregin–Šverák exterior backward uniqueness proof:

1. **Gaussian decay weight** (`carleman_gaussian_vec3`):
   $$\Phi_1(x, t) = -\frac{\|x - x_0\|^2}{8(a - t)} + \frac{\gamma}{(a - t)^2}, \qquad
   \mu_1(x, t) = \frac{1}{a - t}$$
   on $\mathbb{R}^3 \times (-\infty, a)$.
2. **Half-space backward-uniqueness weight** (`carleman_halfspace_vec3`):
   $$\Phi_2(x, t) = \frac{1}{2}\beta_1 \|x\|^2 + \gamma (t + a)(x_0 - x_{\mathrm{ref}}), \qquad
   \mu_2 = 0$$
   on $\mathbb{R}^3 \times \mathbb{R}$.
3. **Spherical unique-continuation weight** (`carleman_sphere_vec3`):
   $$\Phi_3(x, t) = \lambda \exp\bigl(-\kappa(\|x - x_1\|^2 + \delta(t - t_0)^2)\bigr), \qquad
   \mu_3 = 6\lambda\kappa \exp\bigl(-\kappa(\|x - x_1\|^2 + \delta(t - t_0)^2)\bigr)$$
   on $\mathbb{R}^3 \times \mathbb{R}$.

## Main declarations

* `IncompressibleNavierStokes.carlemanGaussianWeight`
* `IncompressibleNavierStokes.carleman_gaussian_vec3`
* `IncompressibleNavierStokes.carlemanHalfspaceWeight`
* `IncompressibleNavierStokes.carleman_halfspace_vec3`
* `IncompressibleNavierStokes.carlemanSphereE`
* `IncompressibleNavierStokes.carlemanSphereWeight`
* `IncompressibleNavierStokes.carlemanSpherePot`
* `IncompressibleNavierStokes.carleman_sphere_vec3`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### Elementary `stPd` calculus lemmas -/

lemma stPd_const (v : Spacetime3) (c : ℝ) (z : Spacetime3) :
    stPd v (fun _ ↦ c) z = 0 := by
  simp [stPd_def]

lemma stPd_congr_open {U : Set Spacetime3} (hU : IsOpen U) {f g : Spacetime3 → ℝ}
    {z : Spacetime3} (hz : z ∈ U) (v : Spacetime3) (h : ∀ w ∈ U, f w = g w) :
    stPd v f z = stPd v g z :=
  stPd_congr_nhds v (Filter.eventually_of_mem (hU.mem_nhds hz) h)

lemma stLap_congr_open {U : Set Spacetime3} (hU : IsOpen U) {f g : Spacetime3 → ℝ}
    {z : Spacetime3} (hz : z ∈ U) (h : ∀ w ∈ U, f w = g w) :
    stLap f z = stLap g z :=
  (stLap_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hz) h)).eq_of_nhds

lemma stPd_comp_real {F : ℝ → ℝ} {f : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3)
    {d : ℝ} (hF : HasDerivAt F d (f z)) (hf : DifferentiableAt ℝ f z) :
    stPd v (fun w ↦ F (f w)) z = d * stPd v f z := by
  have h := (hF.comp_hasFDerivAt z hf.hasFDerivAt).fderiv
  change fderiv ℝ (F ∘ f) z v = _
  rw [h]
  simp only [stPd_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

lemma stPd_inv {f : Spacetime3 → ℝ} {z : Spacetime3} (v : Spacetime3)
    (hf : DifferentiableAt ℝ f z) (h0 : f z ≠ 0) :
    stPd v (fun w ↦ (f w)⁻¹) z = -(f z ^ 2)⁻¹ * stPd v f z :=
  stPd_comp_real v (hasDerivAt_inv h0) hf

lemma stPd_xCoord (v : Spacetime3) (k : Fin 3) (z : Spacetime3) :
    stPd v (fun w ↦ w.1 k) z = v.1 k := by
  let L : Spacetime3 →L[ℝ] ℝ :=
    (EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)
  change fderiv ℝ L z v = L v
  rw [L.fderiv]

lemma stPd_eX_xCoord (j k : Fin 3) (z : Spacetime3) :
    stPd (stBasisX j) (fun w ↦ w.1 k) z = if k = j then 1 else 0 := by
  rw [stPd_xCoord]
  simp [EuclideanSpace.single, PiLp.single_apply]

lemma stPd_eT_xCoord (k : Fin 3) (z : Spacetime3) :
    stPd stBasisT (fun w ↦ w.1 k) z = 0 := by
  rw [stPd_xCoord]; simp

lemma stPd_tCoord (v : Spacetime3) (z : Spacetime3) :
    stPd v (fun w ↦ w.2) z = v.2 := by
  let L : Spacetime3 →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Vec3 ℝ
  change fderiv ℝ L z v = L v
  rw [L.fderiv]

lemma stPd_eX_tCoord (j : Fin 3) (z : Spacetime3) :
    stPd (stBasisX j) (fun w ↦ w.2) z = 0 := by
  rw [stPd_tCoord]; rfl

lemma stPd_eT_tCoord (z : Spacetime3) :
    stPd stBasisT (fun w ↦ w.2) z = 1 := by
  rw [stPd_tCoord]; rfl

lemma contDiff_xCoord (k : Fin 3) : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ w.1 k) :=
  ((EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)).contDiff

lemma contDiff_norm_sub_sq (x₀ : Vec3) :
    ContDiff ℝ ∞ (fun w : Spacetime3 ↦ ‖w.1 - x₀‖ ^ 2) := by
  have heq : (fun w : Spacetime3 ↦ ‖w.1 - x₀‖ ^ 2) =
      fun w ↦ ∑ k : Fin 3, (w.1 k - x₀ k) ^ 2 := funext fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [PiLp.sub_apply, Real.norm_eq_abs]
  rw [heq]
  exact ContDiff.sum fun k _ ↦ ((contDiff_xCoord k).sub contDiff_const).pow 2

lemma stPd_eX_norm_sub_sq (x₀ : Vec3) (j : Fin 3) (z : Spacetime3) :
    stPd (stBasisX j) (fun w ↦ ‖w.1 - x₀‖ ^ 2) z = 2 * (z.1 j - x₀ j) := by
  have heq : (fun w : Spacetime3 ↦ ‖w.1 - x₀‖ ^ 2) =
      fun w ↦ ((w.1 0 - x₀ 0) ^ 2 + (w.1 1 - x₀ 1) ^ 2) + (w.1 2 - x₀ 2) ^ 2 :=
    funext fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [PiLp.sub_apply, Real.norm_eq_abs]
  have hd : ∀ k : Fin 3, DifferentiableAt ℝ (fun w : Spacetime3 ↦ (w.1 k - x₀ k) ^ 2) z :=
    fun k ↦ (((contDiff_xCoord k).sub contDiff_const).pow 2).differentiable (by simp) z
  have h1 : ∀ k : Fin 3, stPd (stBasisX j) (fun w ↦ (w.1 k - x₀ k) ^ 2) z =
      2 * (z.1 k - x₀ k) * (if k = j then 1 else 0) := fun k ↦ by
    rw [stPd_sq (stBasisX j) (((contDiff_xCoord k).sub contDiff_const).differentiable (by simp) z),
      stPd_sub (stBasisX j) ((contDiff_xCoord k).differentiable (by simp) z)
        (differentiableAt_const _),
      stPd_eX_xCoord, stPd_const, sub_zero]
  rw [heq, stPd_add (stBasisX j) ((hd 0).fun_add (hd 1)) (hd 2),
    stPd_add (stBasisX j) (hd 0) (hd 1), h1 0, h1 1, h1 2]
  fin_cases j <;> simp

lemma stPd_eT_norm_sub_sq (x₀ : Vec3) (z : Spacetime3) :
    stPd stBasisT (fun w ↦ ‖w.1 - x₀‖ ^ 2) z = 0 := by
  have heq : (fun w : Spacetime3 ↦ ‖w.1 - x₀‖ ^ 2) =
      fun w ↦ ((w.1 0 - x₀ 0) ^ 2 + (w.1 1 - x₀ 1) ^ 2) + (w.1 2 - x₀ 2) ^ 2 :=
    funext fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [PiLp.sub_apply, Real.norm_eq_abs]
  have hd : ∀ k : Fin 3, DifferentiableAt ℝ (fun w : Spacetime3 ↦ (w.1 k - x₀ k) ^ 2) z :=
    fun k ↦ (((contDiff_xCoord k).sub contDiff_const).pow 2).differentiable (by simp) z
  have h1 : ∀ k : Fin 3, stPd stBasisT (fun w ↦ (w.1 k - x₀ k) ^ 2) z = 0 := fun k ↦ by
    rw [stPd_sq stBasisT (((contDiff_xCoord k).sub contDiff_const).differentiable (by simp) z),
      stPd_sub stBasisT ((contDiff_xCoord k).differentiable (by simp) z) (differentiableAt_const _),
      stPd_eT_xCoord, stPd_const]
    ring
  rw [heq, stPd_add stBasisT ((hd 0).fun_add (hd 1)) (hd 2),
    stPd_add stBasisT (hd 0) (hd 1), h1 0, h1 1, h1 2]
  ring

private lemma stPd_eX_of_time_only {f : ℝ → ℝ} {z : Spacetime3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f z.2) :
    stPd (stBasisX j) (fun w ↦ f w.2) z = 0 := by
  rw [stPd_comp_real (stBasisX j) hf.hasDerivAt
    (ContinuousLinearMap.snd ℝ Vec3 ℝ).differentiableAt, stPd_eX_tCoord, mul_zero]

private lemma stPd_eT_of_time_only {f : ℝ → ℝ} {z : Spacetime3} {d : ℝ}
    (hf : HasDerivAt f d z.2) :
    stPd stBasisT (fun w ↦ f w.2) z = d := by
  rw [stPd_comp_real stBasisT hf (ContinuousLinearMap.snd ℝ Vec3 ℝ).differentiableAt,
    stPd_eT_tCoord, mul_one]

/-! ### Weight 1: Gaussian decay Carleman inequality -/

/-- Gaussian decay Carleman weight
$\Phi_1(x, t) = -\frac{\|x - x_0\|^2}{8(a - t)} + \frac{\gamma}{(a - t)^2}$ on $\{t < a\}$. -/
def carlemanGaussianWeight (x₀ : Vec3) (a γ : ℝ) (z : Spacetime3) : ℝ :=
  -(‖z.1 - x₀‖ ^ 2 / (8 * (a - z.2))) + γ / (a - z.2) ^ 2

lemma carlemanGaussianWeight_def (x₀ : Vec3) (a γ : ℝ) (z : Spacetime3) :
    carlemanGaussianWeight x₀ a γ z =
      -(‖z.1 - x₀‖ ^ 2 / (8 * (a - z.2))) + γ / (a - z.2) ^ 2 := rfl

/-- **Gaussian decay Carleman inequality** on $\mathbb{R}^3 \times (-\infty, a)$ for smooth
compactly supported vector fields. -/
theorem carleman_gaussian_vec3 {x₀ : Vec3} {a γ : ℝ}
    {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hsupp : tsupport u ⊆ {z : Spacetime3 | z.2 < a}) :
    let Φ := carlemanGaussianWeight x₀ a γ
    ∫ z, Real.exp (2 * Φ z) *
        ((1 / (4 * (a - z.2))) * velGradNormSq (spatialVelGrad u z) +
          (‖z.1 - x₀‖ ^ 2 / (32 * (a - z.2) ^ 3) + 2 * γ / (a - z.2) ^ 4 -
            1 / (a - z.2) ^ 2) * ‖u z‖ ^ 2) ≤
      ∫ z, Real.exp (2 * Φ z) *
        ‖timeDerivSpacetime u z - Δ (fun y ↦ u (y, z.2)) z.1‖ ^ 2 := by
  intro Φ
  let U : Set Spacetime3 := {z : Spacetime3 | z.2 < a}
  have hU : IsOpen U := isOpen_lt continuous_snd continuous_const
  let μ : Spacetime3 → ℝ := fun z ↦ 1 / (a - z.2)
  let cGrad : Spacetime3 → ℝ := fun z ↦ 1 / (a - z.2)
  let θ : Spacetime3 → ℝ := fun z ↦ 1 / (2 * (a - z.2))
  let cPot : Spacetime3 → ℝ := fun z ↦
    ‖z.1 - x₀‖ ^ 2 / (16 * (a - z.2) ^ 3) + 2 * γ / (a - z.2) ^ 4 - 1 / (a - z.2) ^ 2
  have hτ_pos : ∀ z ∈ U, 0 < a - z.2 := fun z hz ↦ sub_pos.2 hz
  have hτ_ne : ∀ z ∈ U, a - z.2 ≠ 0 := fun z hz ↦ (hτ_pos z hz).ne'
  have hτ_cd : ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ a - z.2) U :=
    (contDiff_const.sub contDiff_snd).contDiffOn
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U := by
    refine ((contDiff_norm_sub_sq x₀).contDiffOn.div (contDiffOn_const.mul hτ_cd)
      fun z hz ↦ mul_ne_zero (by norm_num) (hτ_ne z hz)).neg.add ?_
    exact contDiffOn_const.div (hτ_cd.pow 2) fun z hz ↦ pow_ne_zero 2 (hτ_ne z hz)
  have hμ_cd : ContDiffOn ℝ ∞ μ U :=
    contDiffOn_const.div hτ_cd fun z hz ↦ hτ_ne z hz
  have hcPot_cont : ContinuousOn cPot U := by
    have hτc : ContinuousOn (fun z : Spacetime3 ↦ a - z.2) U := hτ_cd.continuousOn
    refine (((contDiff_norm_sub_sq x₀).continuous.continuousOn.div
      (continuousOn_const.mul (hτc.pow 3))
      fun z hz ↦ mul_ne_zero (by norm_num) (pow_ne_zero 3 (hτ_ne z hz))).add
      (continuousOn_const.div (hτc.pow 4)
        fun z hz ↦ pow_ne_zero 4 (hτ_ne z hz))).sub
      (continuousOn_const.div (hτc.pow 2) fun z hz ↦ pow_ne_zero 2 (hτ_ne z hz))
  have hθ_cont : ContinuousOn θ U :=
    continuousOn_const.div (continuousOn_const.mul hτ_cd.continuousOn)
      fun z hz ↦ mul_ne_zero (by norm_num) (hτ_ne z hz)
  have hdτ : ∀ z ∈ U, ∀ n : ℕ,
      HasDerivAt (fun t : ℝ ↦ ((a - t) ^ n)⁻¹) ((n : ℝ) / (a - z.2) ^ (n + 1)) z.2 := by
    intro z hz n
    have hne : a - z.2 ≠ 0 := hτ_ne z hz
    have h1 : HasDerivAt (fun t : ℝ ↦ (a - t) ^ n) (-(n : ℝ) * (a - z.2) ^ (n - 1)) z.2 := by
      have ha : HasDerivAt (fun t : ℝ ↦ a - t) (-1 : ℝ) z.2 := by
        simpa using (hasDerivAt_const z.2 a).fun_sub (hasDerivAt_id z.2)
      convert ha.pow n using 1
      ring
    convert h1.inv (pow_ne_zero n hne) using 1
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      field_simp [hne]; ring
  have hd_sub_snd : ∀ z : Spacetime3,
      DifferentiableAt ℝ (fun w : Spacetime3 ↦ a - w.2) z := fun z ↦
    (differentiableAt_const a).fun_sub differentiableAt_snd
  have hdX_Φ : ∀ j : Fin 3, ∀ z ∈ U,
      stPd (stBasisX j) Φ z = -(z.1 j - x₀ j) / (4 * (a - z.2)) := by
    intro j z hz
    have hne : a - z.2 ≠ 0 := hτ_ne z hz
    have hd_inv8 : DifferentiableAt ℝ (fun w : Spacetime3 ↦ (8 * (a - w.2))⁻¹) z :=
      ((differentiableAt_const (8 : ℝ)).fun_mul (hd_sub_snd z)).inv
        (mul_ne_zero (by norm_num) hne)
    have hd_inv2 : DifferentiableAt ℝ (fun w : Spacetime3 ↦ ((a - w.2) ^ 2)⁻¹) z :=
      ((hd_sub_snd z).pow 2).inv (pow_ne_zero 2 hne)
    have h1 : DifferentiableAt ℝ
        (fun w : Spacetime3 ↦ -(‖w.1 - x₀‖ ^ 2 * (8 * (a - w.2))⁻¹)) z :=
      (((contDiff_norm_sub_sq x₀).differentiable (by simp) z).fun_mul hd_inv8).neg
    have h2 : DifferentiableAt ℝ (fun w : Spacetime3 ↦ γ * ((a - w.2) ^ 2)⁻¹) z :=
      (differentiableAt_const γ).fun_mul hd_inv2
    have hrew : Φ = fun w ↦
        -(‖w.1 - x₀‖ ^ 2 * (8 * (a - w.2))⁻¹) + γ * ((a - w.2) ^ 2)⁻¹ := by
      ext w; simp [Φ, carlemanGaussianWeight, div_eq_mul_inv]
    have hinv1 : stPd (stBasisX j) (fun w : Spacetime3 ↦ (8 * (a - w.2))⁻¹) z = 0 :=
      stPd_eX_of_time_only (f := fun t ↦ (8 * (a - t))⁻¹) j
        (((differentiableAt_const (8 : ℝ)).fun_mul
          ((differentiableAt_const a).fun_sub differentiableAt_id)).inv
          (mul_ne_zero (by norm_num) hne))
    have hinv2 : stPd (stBasisX j) (fun w : Spacetime3 ↦ ((a - w.2) ^ 2)⁻¹) z = 0 :=
      stPd_eX_of_time_only (f := fun t ↦ ((a - t) ^ 2)⁻¹) j (hdτ z hz 2).differentiableAt
    rw [hrew, stPd_add (stBasisX j) h1 h2, stPd_neg,
      stPd_mul (stBasisX j) ((contDiff_norm_sub_sq x₀).differentiable (by simp) z) hd_inv8,
      stPd_eX_norm_sub_sq, hinv1, stPd_const_mul (stBasisX j) γ hd_inv2, hinv2]
    field_simp [hne]; ring
  have hdXX_Φ : ∀ i j : Fin 3, ∀ z ∈ U,
      stPd (stBasisX i) (stPd (stBasisX j) Φ) z =
        if j = i then -1 / (4 * (a - z.2)) else 0 := by
    intro i j z hz
    have hne : a - z.2 ≠ 0 := hτ_ne z hz
    rw [stPd_congr_open hU hz (stBasisX i) (hdX_Φ j)]
    have hrew : (fun w : Spacetime3 ↦ -(w.1 j - x₀ j) / (4 * (a - w.2))) =
        fun w ↦ -(w.1 j - x₀ j) * (4 * (a - w.2))⁻¹ := funext fun w ↦ div_eq_mul_inv _ _
    have hd_inv4 : DifferentiableAt ℝ (fun w : Spacetime3 ↦ (4 * (a - w.2))⁻¹) z :=
      ((differentiableAt_const (4 : ℝ)).fun_mul (hd_sub_snd z)).inv
        (mul_ne_zero (by norm_num) hne)
    have hinv : stPd (stBasisX i) (fun w : Spacetime3 ↦ (4 * (a - w.2))⁻¹) z = 0 :=
      stPd_eX_of_time_only (f := fun t ↦ (4 * (a - t))⁻¹) i
        (((differentiableAt_const (4 : ℝ)).fun_mul
          ((differentiableAt_const a).fun_sub differentiableAt_id)).inv
          (mul_ne_zero (by norm_num) hne))
    rw [hrew, stPd_mul (stBasisX i)
      (((contDiff_xCoord j).sub contDiff_const).neg.differentiable (by simp) z) hd_inv4,
      stPd_neg, stPd_sub (stBasisX i) ((contDiff_xCoord j).differentiable (by simp) z)
        (differentiableAt_const _), stPd_eX_xCoord, stPd_const, hinv]
    split_ifs <;> field_simp [hne] <;> ring
  have hlap_Φ : ∀ z ∈ U, stLap Φ z = -3 / (4 * (a - z.2)) := fun z hz ↦ by
    have hne : a - z.2 ≠ 0 := hτ_ne z hz
    simp only [stLap_def, Fin.sum_univ_three, hdXX_Φ _ _ z hz, ↓reduceIte]
    field_simp [hne]; ring
  have hlap2_Φ : ∀ z ∈ U, stLap (stLap Φ) z = 0 := fun z hz ↦ by
    rw [stLap_congr_open hU hz hlap_Φ]
    have h0 : ∀ j : Fin 3, ∀ w ∈ U,
        stPd (stBasisX j) (fun y : Spacetime3 ↦ -3 / (4 * (a - y.2))) w = 0 := fun j w hw ↦
      stPd_eX_of_time_only (f := fun t ↦ -3 / (4 * (a - t))) j
        ((differentiableAt_const (-3 : ℝ)).fun_div
          ((differentiableAt_const (4 : ℝ)).fun_mul
            ((differentiableAt_const a).fun_sub differentiableAt_id))
          (mul_ne_zero (by norm_num) (hτ_ne w hw)))
    simp only [stLap_def, Fin.sum_univ_three]
    rw [stPd_congr_open hU hz _ (h0 0), stPd_congr_open hU hz _ (h0 1),
      stPd_congr_open hU hz _ (h0 2)]
    simp only [stPd_zero]; ring
  have hlap_μ : ∀ z ∈ U, stLap μ z = 0 := fun z hz ↦ by
    have h0 : ∀ j : Fin 3, ∀ w ∈ U, stPd (stBasisX j) μ w = 0 := fun j w hw ↦
      stPd_eX_of_time_only (f := fun t ↦ 1 / (a - t)) j
        ((differentiableAt_const (1 : ℝ)).fun_div
          ((differentiableAt_const a).fun_sub differentiableAt_id) (hτ_ne w hw))
    simp only [stLap_def, Fin.sum_univ_three]
    rw [stPd_congr_open hU hz _ (h0 0), stPd_congr_open hU hz _ (h0 1),
      stPd_congr_open hU hz _ (h0 2)]
    simp only [stPd_zero]; ring
  have hgradSq_Φ : ∀ z ∈ U,
      stGradSq Φ z = ‖z.1 - x₀‖ ^ 2 / (16 * (a - z.2) ^ 2) := fun z hz ↦ by
    have hne : a - z.2 ≠ 0 := hτ_ne z hz
    simp only [stGradSq_def, hdX_Φ _ z hz, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    field_simp [hne]; ring
  have hdT_Φ : ∀ z ∈ U,
      stPd stBasisT Φ z =
        -(‖z.1 - x₀‖ ^ 2 / (8 * (a - z.2) ^ 2)) + 2 * γ / (a - z.2) ^ 3 := by
    intro z hz
    have hne : a - z.2 ≠ 0 := hτ_ne z hz
    have hrew : Φ = fun w ↦ -(‖w.1 - x₀‖ ^ 2 * ((1 / 8 : ℝ) * ((a - w.2) ^ 1)⁻¹)) +
        γ * ((a - w.2) ^ 2)⁻¹ := by
      ext w; simp only [Φ, carlemanGaussianWeight, div_eq_mul_inv, mul_inv, pow_one]; ring
    have hd1 : DifferentiableAt ℝ
        (fun w : Spacetime3 ↦ (1 / 8 : ℝ) * ((a - w.2) ^ 1)⁻¹) z :=
      (differentiableAt_const _).fun_mul (((hd_sub_snd z).pow 1).inv (pow_ne_zero 1 hne))
    have hd2 : DifferentiableAt ℝ (fun w : Spacetime3 ↦ ((a - w.2) ^ 2)⁻¹) z :=
      ((hd_sub_snd z).pow 2).inv (pow_ne_zero 2 hne)
    have h1t : stPd stBasisT (fun w : Spacetime3 ↦ (1 / 8 : ℝ) * ((a - w.2) ^ 1)⁻¹) z =
        1 / (8 * (a - z.2) ^ 2) := by
      rw [stPd_eT_of_time_only (f := fun t ↦ (1 / 8 : ℝ) * ((a - t) ^ 1)⁻¹)
        ((hdτ z hz 1).const_mul (1 / 8 : ℝ))]
      field_simp [hne]; ring
    have h2t : stPd stBasisT (fun w : Spacetime3 ↦ ((a - w.2) ^ 2)⁻¹) z =
        2 / (a - z.2) ^ 3 := by
      rw [stPd_eT_of_time_only (f := fun t ↦ ((a - t) ^ 2)⁻¹) (hdτ z hz 2)]
      norm_num
    rw [hrew, stPd_add stBasisT
        (((contDiff_norm_sub_sq x₀).differentiable (by simp) z).fun_mul hd1).fun_neg
        ((differentiableAt_const γ).fun_mul hd2),
      stPd_neg, stPd_mul stBasisT ((contDiff_norm_sub_sq x₀).differentiable (by simp) z) hd1,
      stPd_eT_norm_sub_sq, h1t, stPd_const_mul stBasisT γ hd2, h2t]
    field_simp [hne]; ring
  have hq_eq : ∀ z ∈ U, stGradSq Φ z + stPd stBasisT Φ z =
      -(‖z.1 - x₀‖ ^ 2 / (16 * (a - z.2) ^ 2)) + 2 * γ / (a - z.2) ^ 3 := fun z hz ↦ by
    have hne : a - z.2 ≠ 0 := hτ_ne z hz
    rw [hgradSq_Φ z hz, hdT_Φ z hz]
    field_simp [hne]; ring
  have hdT_q : ∀ z ∈ U,
      stPd stBasisT (fun w ↦ stGradSq Φ w + stPd stBasisT Φ w) z =
        -(‖z.1 - x₀‖ ^ 2 / (8 * (a - z.2) ^ 3)) + 6 * γ / (a - z.2) ^ 4 := fun z hz ↦ by
    have hne : a - z.2 ≠ 0 := hτ_ne z hz
    rw [stPd_congr_open hU hz stBasisT hq_eq]
    have hrew : (fun w : Spacetime3 ↦ -(‖w.1 - x₀‖ ^ 2 / (16 * (a - w.2) ^ 2)) +
          2 * γ / (a - w.2) ^ 3) =
        fun w ↦ -(‖w.1 - x₀‖ ^ 2 * ((1 / 16 : ℝ) * ((a - w.2) ^ 2)⁻¹)) +
          (2 * γ) * ((a - w.2) ^ 3)⁻¹ := by
      ext w; simp only [div_eq_mul_inv, mul_inv]; ring
    have hd1 : DifferentiableAt ℝ
        (fun w : Spacetime3 ↦ (1 / 16 : ℝ) * ((a - w.2) ^ 2)⁻¹) z :=
      (differentiableAt_const _).fun_mul (((hd_sub_snd z).pow 2).inv (pow_ne_zero 2 hne))
    have hd2 : DifferentiableAt ℝ (fun w : Spacetime3 ↦ ((a - w.2) ^ 3)⁻¹) z :=
      ((hd_sub_snd z).pow 3).inv (pow_ne_zero 3 hne)
    have h1t : stPd stBasisT (fun w : Spacetime3 ↦ (1 / 16 : ℝ) * ((a - w.2) ^ 2)⁻¹) z =
        1 / (8 * (a - z.2) ^ 3) := by
      rw [stPd_eT_of_time_only (f := fun t ↦ (1 / 16 : ℝ) * ((a - t) ^ 2)⁻¹)
        ((hdτ z hz 2).const_mul (1 / 16 : ℝ))]
      field_simp [hne]; ring
    have h2t : stPd stBasisT (fun w : Spacetime3 ↦ ((a - w.2) ^ 3)⁻¹) z =
        3 / (a - z.2) ^ 4 := by
      rw [stPd_eT_of_time_only (f := fun t ↦ ((a - t) ^ 3)⁻¹) (hdτ z hz 3)]
      norm_num
    rw [hrew, stPd_add stBasisT
        (((contDiff_norm_sub_sq x₀).differentiable (by simp) z).fun_mul hd1).fun_neg
        ((differentiableAt_const (2 * γ)).fun_mul hd2),
      stPd_neg, stPd_mul stBasisT ((contDiff_norm_sub_sq x₀).differentiable (by simp) z) hd1,
      stPd_eT_norm_sub_sq, h1t, stPd_const_mul stBasisT (2 * γ) hd2, h2t]
    field_simp [hne]; ring
  have hdX_q : ∀ j : Fin 3, ∀ z ∈ U,
      stPd (stBasisX j) (fun w ↦ stGradSq Φ w + stPd stBasisT Φ w) z =
        -(z.1 j - x₀ j) / (8 * (a - z.2) ^ 2) := fun j z hz ↦ by
    have hne : a - z.2 ≠ 0 := hτ_ne z hz
    rw [stPd_congr_open hU hz (stBasisX j) hq_eq]
    have hrew : (fun w : Spacetime3 ↦ -(‖w.1 - x₀‖ ^ 2 / (16 * (a - w.2) ^ 2)) +
          2 * γ / (a - w.2) ^ 3) =
        fun w ↦ -(‖w.1 - x₀‖ ^ 2 * ((1 / 16 : ℝ) * ((a - w.2) ^ 2)⁻¹)) +
          (2 * γ) * ((a - w.2) ^ 3)⁻¹ := by
      ext w; simp only [div_eq_mul_inv, mul_inv]; ring
    have hd1 : DifferentiableAt ℝ
        (fun w : Spacetime3 ↦ (1 / 16 : ℝ) * ((a - w.2) ^ 2)⁻¹) z :=
      (differentiableAt_const _).fun_mul (((hd_sub_snd z).pow 2).inv (pow_ne_zero 2 hne))
    have hd2 : DifferentiableAt ℝ (fun w : Spacetime3 ↦ ((a - w.2) ^ 3)⁻¹) z :=
      ((hd_sub_snd z).pow 3).inv (pow_ne_zero 3 hne)
    have h1x : stPd (stBasisX j)
        (fun w : Spacetime3 ↦ (1 / 16 : ℝ) * ((a - w.2) ^ 2)⁻¹) z = 0 :=
      stPd_eX_of_time_only (f := fun t ↦ (1 / 16 : ℝ) * ((a - t) ^ 2)⁻¹) j
        ((hdτ z hz 2).const_mul (1 / 16 : ℝ)).differentiableAt
    have h2x : stPd (stBasisX j) (fun w : Spacetime3 ↦ ((a - w.2) ^ 3)⁻¹) z = 0 :=
      stPd_eX_of_time_only (f := fun t ↦ ((a - t) ^ 3)⁻¹) j (hdτ z hz 3).differentiableAt
    rw [hrew, stPd_add (stBasisX j)
        (((contDiff_norm_sub_sq x₀).differentiable (by simp) z).fun_mul hd1).fun_neg
        ((differentiableAt_const (2 * γ)).fun_mul hd2),
      stPd_neg, stPd_mul (stBasisX j) ((contDiff_norm_sub_sq x₀).differentiable (by simp) z) hd1,
      stPd_eX_norm_sub_sq, h1x, stPd_const_mul (stBasisX j) (2 * γ) hd2, h2x]
    field_simp [hne]; ring
  have hmain := carleman_master_smooth_vec3 hU hu huc hsupp hΦ_cd hμ_cd hcPot_cont hθ_cont
    (cGrad := cGrad)
    (fun z hz v ↦ by
      have hne : a - z.2 ≠ 0 := hτ_ne z hz
      simp only [cGrad, μ, hdXX_Φ _ _ z hz, Fin.sum_univ_three, ↓reduceIte,
        Fin.reduceEq, zero_mul]
      field_simp [hne]; ring_nf; exact le_rfl)
    (fun z hz ↦ by
      have hne : a - z.2 ≠ 0 := hτ_ne z hz
      simp only [carlemanPot_def, cPot, μ, hdT_q z hz, hlap2_Φ z hz, hlap_μ z hz, hq_eq z hz,
        Fin.sum_univ_three, hdX_q _ z hz, hdX_Φ _ z hz]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      field_simp [hne]; ring_nf; exact le_rfl)
    (fun z hz ↦ by dsimp only [θ]; positivity [hτ_pos z hz])
    (fun z hz ↦ by
      dsimp only [θ, cGrad]
      have hpos : 0 < a - z.2 := hτ_pos z hz
      rw [div_le_div_iff₀ (by positivity) hpos]
      linarith)
  refine le_trans (le_of_eq ?_) hmain
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [θ, cPot]
  by_cases hz : z ∈ tsupport u
  · have hzU : z ∈ U := hsupp hz
    have hne : a - z.2 ≠ 0 := hτ_ne z hzU
    rw [hgradSq_Φ z hzU]
    congr 1; congr 1
    · congr 1; field_simp [hne]; ring
    · congr 1; field_simp [hne]; ring
  · have hu0 : u =ᶠ[𝓝 z] fun _ ↦ (0 : Vec3) := notMem_tsupport_iff_eventuallyEq.1 hz
    have huz : u z = 0 := hu0.eq_of_nhds
    have hgrad0 : velGradNormSq (spatialVelGrad u z) = 0 := by
      have hvg : spatialVelGrad u z = 0 := by
        ext k j
        have huk0 : (fun w ↦ u w k) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
          hu0.mono fun w hw ↦ by simp [hw]
        have hcd : ContDiff ℝ ∞ (fun w ↦ u w k) := by
          change ContDiff ℝ ∞ ((EuclideanSpace.proj k) ∘ u)
          exact (EuclideanSpace.proj k).contDiff.comp hu
        rw [spatialVelGrad_apply, ← stPd_eX_eq_gradient (hcd.differentiable (by simp) z) j,
          stPd_congr_nhds (stBasisX j) huk0, stPd_zero]
        rfl
      rw [hvg, velGradNormSq_zero]
    simp only [huz, hgrad0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]

/-! ### Weight 2: Half-space backward-uniqueness Carleman inequality -/

/-- Half-space Carleman weight
$\Phi_2(x, t) = \frac{1}{2}\beta_1 \|x\|^2 + \gamma (t + a) (x_0 - x_{\mathrm{ref}})$. -/
def carlemanHalfspaceWeight (β₁ γ a xRef : ℝ) (z : Spacetime3) : ℝ :=
  (1 / 2 : ℝ) * β₁ * ‖z.1‖ ^ 2 + γ * (z.2 + a) * (z.1 0 - xRef)

lemma carlemanHalfspaceWeight_def (β₁ γ a xRef : ℝ) (z : Spacetime3) :
    carlemanHalfspaceWeight β₁ γ a xRef z =
      (1 / 2 : ℝ) * β₁ * ‖z.1‖ ^ 2 + γ * (z.2 + a) * (z.1 0 - xRef) := rfl

/-- **Half-space backward-uniqueness Carleman inequality** on $\mathbb{R}^3 \times \mathbb{R}$ for
smooth compactly supported vector fields. -/
theorem carleman_halfspace_vec3 {β₁ γ a xRef : ℝ} (hβ₁ : 0 ≤ β₁)
    {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    let Φ := carlemanHalfspaceWeight β₁ γ a xRef
    ∫ z, Real.exp (2 * Φ z) *
        (β₁ * velGradNormSq (spatialVelGrad u z) +
          (4 * β₁ * γ * z.1 0 + 4 * γ ^ 2 * (z.2 + a)) * ‖u z‖ ^ 2) ≤
      ∫ z, Real.exp (2 * Φ z) *
        ‖timeDerivSpacetime u z - Δ (fun y ↦ u (y, z.2)) z.1‖ ^ 2 := by
  intro Φ
  have hnorm0 : (fun w : Spacetime3 ↦ ‖w.1‖ ^ 2) = fun w ↦ ‖w.1 - 0‖ ^ 2 := by
    ext w; simp
  have hsnd : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ w.2) := contDiff_snd
  have hΦ_cd : ContDiff ℝ ∞ Φ := by
    change ContDiff ℝ ∞ fun z : Spacetime3 ↦
      (1 / 2 : ℝ) * β₁ * ‖z.1‖ ^ 2 + γ * (z.2 + a) * (z.1 0 - xRef)
    rw [show (fun z : Spacetime3 ↦ (1 / 2 : ℝ) * β₁ * ‖z.1‖ ^ 2 +
          γ * (z.2 + a) * (z.1 0 - xRef)) =
        fun z ↦ (1 / 2 : ℝ) * β₁ * ‖z.1 - 0‖ ^ 2 + γ * (z.2 + a) * (z.1 0 - xRef) by
      ext z; simp]
    exact (contDiff_const.mul (contDiff_norm_sub_sq 0)).add
      ((contDiff_const.mul (hsnd.add contDiff_const)).mul
        ((contDiff_xCoord 0).sub contDiff_const))
  have hdX_Φ : ∀ j : Fin 3, ∀ z : Spacetime3,
      stPd (stBasisX j) Φ z =
        β₁ * z.1 j + γ * (z.2 + a) * (if (0 : Fin 3) = j then 1 else 0) := by
    intro j z
    have hrew : Φ = fun w ↦ ((1 / 2 : ℝ) * β₁) * ‖w.1 - 0‖ ^ 2 +
        (γ * (w.2 + a)) * (w.1 0 - xRef) := by
      ext w; simp [Φ, carlemanHalfspaceWeight]
    have hd1 : DifferentiableAt ℝ
        (fun w : Spacetime3 ↦ ((1 / 2 : ℝ) * β₁) * ‖w.1 - 0‖ ^ 2) z :=
      (contDiff_const.mul (contDiff_norm_sub_sq 0)).differentiable (by simp) z
    have hd2a : DifferentiableAt ℝ (fun w : Spacetime3 ↦ γ * (w.2 + a)) z :=
      (contDiff_const.mul (hsnd.add contDiff_const)).differentiable (by simp) z
    have hd2b : DifferentiableAt ℝ (fun w : Spacetime3 ↦ w.1 0 - xRef) z :=
      ((contDiff_xCoord 0).sub contDiff_const).differentiable (by simp) z
    have h2ax : stPd (stBasisX j) (fun w : Spacetime3 ↦ γ * (w.2 + a)) z = 0 :=
      stPd_eX_of_time_only (f := fun t ↦ γ * (t + a)) j
        ((differentiableAt_const γ).fun_mul
          (differentiableAt_id.fun_add (differentiableAt_const a)))
    rw [hrew, stPd_add (stBasisX j) hd1 (hd2a.fun_mul hd2b),
      stPd_const_mul (stBasisX j) ((1 / 2 : ℝ) * β₁)
        ((contDiff_norm_sub_sq 0).differentiable (by simp) z),
      stPd_eX_norm_sub_sq, stPd_mul (stBasisX j) hd2a hd2b, h2ax,
      stPd_sub (stBasisX j) ((contDiff_xCoord 0).differentiable (by simp) z)
        (differentiableAt_const _), stPd_eX_xCoord, stPd_const]
    simp; ring
  have hdXX_Φ : ∀ i j : Fin 3, ∀ z : Spacetime3,
      stPd (stBasisX i) (stPd (stBasisX j) Φ) z = if j = i then β₁ else 0 := fun i j z ↦ by
    have hfun : stPd (stBasisX j) Φ =
        fun w ↦ β₁ * w.1 j + (γ * (if (0 : Fin 3) = j then 1 else 0)) * (w.2 + a) :=
      funext fun w ↦ by rw [hdX_Φ j w]; ring
    have h2 : stPd (stBasisX i)
        (fun w : Spacetime3 ↦ (γ * (if (0 : Fin 3) = j then 1 else 0)) * (w.2 + a)) z = 0 :=
      stPd_eX_of_time_only (f := fun t ↦ (γ * (if (0 : Fin 3) = j then 1 else 0)) * (t + a)) i
        ((differentiableAt_const _).fun_mul
          (differentiableAt_id.fun_add (differentiableAt_const a)))
    rw [hfun, stPd_add (stBasisX i)
        ((contDiff_const.mul (contDiff_xCoord j)).differentiable (by simp) z)
        ((contDiff_const.mul (hsnd.add contDiff_const)).differentiable (by simp) z),
      stPd_const_mul (stBasisX i) β₁ ((contDiff_xCoord j).differentiable (by simp) z),
      stPd_eX_xCoord, h2]
    split_ifs <;> ring
  have hlap2_Φ : ∀ z : Spacetime3, stLap (stLap Φ) z = 0 := fun z ↦ by
    have hlap : stLap Φ = fun _ ↦ 3 * β₁ := funext fun w ↦ by
      simp only [stLap_def, Fin.sum_univ_three, hdXX_Φ, ↓reduceIte]; ring
    rw [hlap, stLap_def]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have h0 : stPd (stBasisX j) (fun _ : Spacetime3 ↦ 3 * β₁) = fun _ ↦ 0 :=
        funext fun _ ↦ stPd_const _ _ _
      rw [h0, stPd_zero]
  have hdT_Φ : ∀ z : Spacetime3, stPd stBasisT Φ z = γ * (z.1 0 - xRef) := fun z ↦ by
    have hrew : Φ = fun w ↦ ((1 / 2 : ℝ) * β₁) * ‖w.1 - 0‖ ^ 2 +
        (γ * (w.2 + a)) * (w.1 0 - xRef) := by
      ext w; simp [Φ, carlemanHalfspaceWeight]
    have hd1 : DifferentiableAt ℝ
        (fun w : Spacetime3 ↦ ((1 / 2 : ℝ) * β₁) * ‖w.1 - 0‖ ^ 2) z :=
      (contDiff_const.mul (contDiff_norm_sub_sq 0)).differentiable (by simp) z
    have hd2a : DifferentiableAt ℝ (fun w : Spacetime3 ↦ γ * (w.2 + a)) z :=
      (contDiff_const.mul (hsnd.add contDiff_const)).differentiable (by simp) z
    have hd2b : DifferentiableAt ℝ (fun w : Spacetime3 ↦ w.1 0 - xRef) z :=
      ((contDiff_xCoord 0).sub contDiff_const).differentiable (by simp) z
    have h2at : stPd stBasisT (fun w : Spacetime3 ↦ γ * (w.2 + a)) z = γ := by
      have hd : HasDerivAt (fun t : ℝ ↦ γ * (t + a)) γ z.2 := by
        simpa using ((hasDerivAt_id z.2).add_const a).const_mul γ
      exact stPd_eT_of_time_only hd
    rw [hrew, stPd_add stBasisT hd1 (hd2a.fun_mul hd2b),
      stPd_const_mul stBasisT ((1 / 2 : ℝ) * β₁)
        ((contDiff_norm_sub_sq 0).differentiable (by simp) z),
      stPd_eT_norm_sub_sq, stPd_mul stBasisT hd2a hd2b, h2at,
      stPd_sub stBasisT ((contDiff_xCoord 0).differentiable (by simp) z)
        (differentiableAt_const _), stPd_eT_xCoord, stPd_const]
    ring
  have hq_fun : (fun w : Spacetime3 ↦ stGradSq Φ w + stPd stBasisT Φ w) =
      fun w ↦ (β₁ * w.1 0 + γ * (w.2 + a)) ^ 2 + (β₁ * w.1 1) ^ 2 + (β₁ * w.1 2) ^ 2 +
        γ * (w.1 0 - xRef) := funext fun w ↦ by
    simp only [stGradSq_def, Fin.sum_univ_three, hdX_Φ, hdT_Φ, ↓reduceIte, Fin.reduceEq]
    ring
  have hdT_q : ∀ z : Spacetime3,
      stPd stBasisT (fun w ↦ stGradSq Φ w + stPd stBasisT Φ w) z =
        2 * γ * (β₁ * z.1 0 + γ * (z.2 + a)) := fun z ↦ by
    rw [hq_fun]
    have h0 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ β₁ * w.1 0 + γ * (w.2 + a)) :=
      (contDiff_const.mul (contDiff_xCoord 0)).add
        (contDiff_const.mul (hsnd.add contDiff_const))
    have h1 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ β₁ * w.1 1) :=
      contDiff_const.mul (contDiff_xCoord 1)
    have h2 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ β₁ * w.1 2) :=
      contDiff_const.mul (contDiff_xCoord 2)
    have h3 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ γ * (w.1 0 - xRef)) :=
      contDiff_const.mul ((contDiff_xCoord 0).sub contDiff_const)
    rw [stPd_add stBasisT (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2) |>.differentiable (by simp) z)
        (h3.differentiable (by simp) z),
      stPd_add stBasisT (((h0.pow 2).add (h1.pow 2)).differentiable (by simp) z)
        ((h2.pow 2).differentiable (by simp) z),
      stPd_add stBasisT ((h0.pow 2).differentiable (by simp) z)
        ((h1.pow 2).differentiable (by simp) z),
      stPd_sq stBasisT (h0.differentiable (by simp) z),
      stPd_sq stBasisT (h1.differentiable (by simp) z),
      stPd_sq stBasisT (h2.differentiable (by simp) z),
      stPd_add stBasisT ((contDiff_const.mul (contDiff_xCoord 0)).differentiable (by simp) z)
        ((contDiff_const.mul (hsnd.add contDiff_const)).differentiable (by simp) z),
      stPd_const_mul stBasisT β₁ ((contDiff_xCoord 0).differentiable (by simp) z),
      stPd_const_mul stBasisT β₁ ((contDiff_xCoord 1).differentiable (by simp) z),
      stPd_const_mul stBasisT β₁ ((contDiff_xCoord 2).differentiable (by simp) z),
      stPd_const_mul stBasisT γ
        (((contDiff_xCoord 0).sub contDiff_const).differentiable (by simp) z),
      stPd_sub stBasisT ((contDiff_xCoord 0).differentiable (by simp) z)
        (differentiableAt_const _),
      stPd_const_mul stBasisT γ ((hsnd.add contDiff_const).differentiable (by simp) z),
      stPd_add stBasisT differentiableAt_snd (differentiableAt_const a),
      stPd_eT_xCoord, stPd_eT_xCoord, stPd_eT_xCoord, stPd_eT_tCoord, stPd_const, stPd_const]
    ring
  have hdX_q : ∀ j : Fin 3, ∀ z : Spacetime3,
      stPd (stBasisX j) (fun w ↦ stGradSq Φ w + stPd stBasisT Φ w) z =
        2 * β₁ * stPd (stBasisX j) Φ z +
          γ * (if (0 : Fin 3) = j then 1 else 0) := fun j z ↦ by
    rw [hq_fun]
    have h0 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ β₁ * w.1 0 + γ * (w.2 + a)) :=
      (contDiff_const.mul (contDiff_xCoord 0)).add
        (contDiff_const.mul (hsnd.add contDiff_const))
    have h1 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ β₁ * w.1 1) :=
      contDiff_const.mul (contDiff_xCoord 1)
    have h2 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ β₁ * w.1 2) :=
      contDiff_const.mul (contDiff_xCoord 2)
    have h3 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ γ * (w.1 0 - xRef)) :=
      contDiff_const.mul ((contDiff_xCoord 0).sub contDiff_const)
    rw [stPd_add (stBasisX j)
        (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2) |>.differentiable (by simp) z)
        (h3.differentiable (by simp) z),
      stPd_add (stBasisX j) (((h0.pow 2).add (h1.pow 2)).differentiable (by simp) z)
        ((h2.pow 2).differentiable (by simp) z),
      stPd_add (stBasisX j) ((h0.pow 2).differentiable (by simp) z)
        ((h1.pow 2).differentiable (by simp) z),
      stPd_sq (stBasisX j) (h0.differentiable (by simp) z),
      stPd_sq (stBasisX j) (h1.differentiable (by simp) z),
      stPd_sq (stBasisX j) (h2.differentiable (by simp) z),
      stPd_add (stBasisX j) ((contDiff_const.mul (contDiff_xCoord 0)).differentiable (by simp) z)
        ((contDiff_const.mul (hsnd.add contDiff_const)).differentiable (by simp) z),
      stPd_const_mul (stBasisX j) β₁ ((contDiff_xCoord 0).differentiable (by simp) z),
      stPd_const_mul (stBasisX j) β₁ ((contDiff_xCoord 1).differentiable (by simp) z),
      stPd_const_mul (stBasisX j) β₁ ((contDiff_xCoord 2).differentiable (by simp) z),
      stPd_const_mul (stBasisX j) γ
        (((contDiff_xCoord 0).sub contDiff_const).differentiable (by simp) z),
      stPd_sub (stBasisX j) ((contDiff_xCoord 0).differentiable (by simp) z)
        (differentiableAt_const _),
      stPd_const_mul (stBasisX j) γ ((hsnd.add contDiff_const).differentiable (by simp) z),
      stPd_add (stBasisX j) differentiableAt_snd (differentiableAt_const a),
      stPd_eX_xCoord, stPd_eX_xCoord, stPd_eX_xCoord, stPd_eX_tCoord, stPd_const, stPd_const,
      hdX_Φ j z]
    fin_cases j <;> simp <;> ring
  let cPot : Spacetime3 → ℝ := fun z ↦
    2 * β₁ * stGradSq Φ z + (4 * β₁ * γ * z.1 0 + 4 * γ ^ 2 * (z.2 + a))
  have hcPot_cont : ContinuousOn cPot univ :=
    (continuousOn_const.mul
        (continuousOn_stGradSq_of_contDiffOn isOpen_univ hΦ_cd.contDiffOn)).add
      ((continuousOn_const.mul (contDiff_xCoord 0).continuous.continuousOn).add
        (continuousOn_const.mul (continuous_snd.add continuous_const).continuousOn))
  have hmain := carleman_master_smooth_vec3 isOpen_univ hu huc (subset_univ _)
    hΦ_cd.contDiffOn (contDiff_const (c := (0 : ℝ))).contDiffOn hcPot_cont continuousOn_const
    (cGrad := fun _ ↦ 4 * β₁) (θ := fun _ ↦ 2 * β₁)
    (fun z _ v ↦ by
      simp only [hdXX_Φ, Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq, zero_mul]
      linarith)
    (fun z _ ↦ by
      have hgrad_nn : 0 ≤ stGradSq Φ z := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hpot_eq : carlemanPot Φ (fun _ ↦ 0) z =
          4 * β₁ * stGradSq Φ z + 4 * β₁ * γ * z.1 0 + 4 * γ ^ 2 * (z.2 + a) := by
        rw [carlemanPot_def]; dsimp only; rw [hdT_q, hlap2_Φ, stLap_zero]
        simp only [Fin.sum_univ_three, hdX_q]
        simp only [stGradSq_def, Fin.sum_univ_three, hdX_Φ]
        simp; ring
      dsimp only [cPot]
      rw [hpot_eq]
      nlinarith)
    (fun _ _ ↦ by linarith) (fun _ _ ↦ by linarith)
  refine le_trans (le_of_eq ?_) hmain
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [cPot]
  ring

/-! ### Weight 3: Spherical unique-continuation Carleman inequality -/

/-- The Gaussian-in-space-time auxiliary exponential
$E(x, t) = \exp(-\kappa(\|x - x_1\|^2 + \delta(t - t_0)^2))$. -/
def carlemanSphereE (x₁ : Vec3) (t₀ κ δ : ℝ) (z : Spacetime3) : ℝ :=
  Real.exp (-κ * (‖z.1 - x₁‖ ^ 2 + δ * (z.2 - t₀) ^ 2))

lemma carlemanSphereE_def (x₁ : Vec3) (t₀ κ δ : ℝ) (z : Spacetime3) :
    carlemanSphereE x₁ t₀ κ δ z =
      Real.exp (-κ * (‖z.1 - x₁‖ ^ 2 + δ * (z.2 - t₀) ^ 2)) := rfl

/-- Spherical unique-continuation Carleman weight $\Phi_3(x, t) = \lambda E(x, t)$. -/
def carlemanSphereWeight (x₁ : Vec3) (t₀ lam κ δ : ℝ) (z : Spacetime3) : ℝ :=
  lam * carlemanSphereE x₁ t₀ κ δ z

lemma carlemanSphereWeight_def (x₁ : Vec3) (t₀ lam κ δ : ℝ) (z : Spacetime3) :
    carlemanSphereWeight x₁ t₀ lam κ δ z = lam * carlemanSphereE x₁ t₀ κ δ z := rfl

@[simp] lemma carlemanSphereWeight_zero_lam (x₁ : Vec3) (t₀ κ δ : ℝ) (z : Spacetime3) :
    carlemanSphereWeight x₁ t₀ 0 κ δ z = 0 := by
  simp [carlemanSphereWeight]

/-- Exact lowered potential $P(\Phi_3, \mu_3) - 4\lambda\kappa E \|\nabla_x \Phi_3\|^2$ for the
spherical unique-continuation Carleman weight. -/
def carlemanSpherePot (x₁ : Vec3) (t₀ lam κ δ : ℝ) (z : Spacetime3) : ℝ :=
  let r2 := ‖z.1 - x₁‖ ^ 2
  let s := z.2 - t₀
  let E := carlemanSphereE x₁ t₀ κ δ z
  32 * lam ^ 3 * κ ^ 3 * r2 * (2 * κ * r2 - 3) * E ^ 3 +
    (-32 * κ ^ 3 * δ * r2 * s + 24 * κ ^ 2 * δ * s - 36 * κ ^ 2) * lam ^ 2 * E ^ 2 +
    (4 * κ ^ 2 * δ ^ 2 * s ^ 2 - 2 * κ * δ - 16 * κ ^ 4 * r2 ^ 2 +
      56 * κ ^ 3 * r2 - 24 * κ ^ 2) * lam * E

lemma carlemanSpherePot_def (x₁ : Vec3) (t₀ lam κ δ : ℝ) (z : Spacetime3) :
    carlemanSpherePot x₁ t₀ lam κ δ z =
      let r2 := ‖z.1 - x₁‖ ^ 2
      let s := z.2 - t₀
      let E := carlemanSphereE x₁ t₀ κ δ z
      32 * lam ^ 3 * κ ^ 3 * r2 * (2 * κ * r2 - 3) * E ^ 3 +
        (-32 * κ ^ 3 * δ * r2 * s + 24 * κ ^ 2 * δ * s - 36 * κ ^ 2) * lam ^ 2 * E ^ 2 +
        (4 * κ ^ 2 * δ ^ 2 * s ^ 2 - 2 * κ * δ - 16 * κ ^ 4 * r2 ^ 2 +
          56 * κ ^ 3 * r2 - 24 * κ ^ 2) * lam * E := rfl

private lemma contDiff_carlemanSphereE (x₁ : Vec3) (t₀ κ δ : ℝ) :
    ContDiff ℝ ∞ (carlemanSphereE x₁ t₀ κ δ) :=
  Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_norm_sub_sq x₁).add
      (contDiff_const.mul ((contDiff_snd.sub contDiff_const).pow 2))))

private lemma stPd_eX_carlemanSphereE (x₁ : Vec3) (t₀ κ δ : ℝ) (j : Fin 3)
    (z : Spacetime3) :
    stPd (stBasisX j) (carlemanSphereE x₁ t₀ κ δ) z =
      -2 * κ * (z.1 j - x₁ j) * carlemanSphereE x₁ t₀ κ δ z := by
  have hsnd : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ w.2) := contDiff_snd
  have htsq : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ δ * (w.2 - t₀) ^ 2) :=
    contDiff_const.mul ((hsnd.sub contDiff_const).pow 2)
  have harg : ContDiff ℝ ∞ (fun w : Spacetime3 ↦
      -κ * (‖w.1 - x₁‖ ^ 2 + δ * (w.2 - t₀) ^ 2)) :=
    contDiff_const.mul ((contDiff_norm_sub_sq x₁).add htsq)
  have ht0 : stPd (stBasisX j) (fun w : Spacetime3 ↦ δ * (w.2 - t₀) ^ 2) z = 0 :=
    stPd_eX_of_time_only (f := fun t ↦ δ * (t - t₀) ^ 2) j
      ((differentiableAt_const δ).fun_mul
        ((differentiableAt_id.fun_sub (differentiableAt_const t₀)).pow 2))
  change stPd (stBasisX j)
    (fun w ↦ Real.exp (-κ * (‖w.1 - x₁‖ ^ 2 + δ * (w.2 - t₀) ^ 2))) z = _
  rw [stPd_exp (stBasisX j) (harg.differentiable (by simp) z),
    stPd_const_mul (stBasisX j) (-κ)
      (((contDiff_norm_sub_sq x₁).add htsq).differentiable (by simp) z),
    stPd_add (stBasisX j) ((contDiff_norm_sub_sq x₁).differentiable (by simp) z)
      (htsq.differentiable (by simp) z),
    stPd_eX_norm_sub_sq, ht0]
  dsimp only [carlemanSphereE]; ring

private lemma stPd_eT_carlemanSphereE (x₁ : Vec3) (t₀ κ δ : ℝ) (z : Spacetime3) :
    stPd stBasisT (carlemanSphereE x₁ t₀ κ δ) z =
      -2 * κ * δ * (z.2 - t₀) * carlemanSphereE x₁ t₀ κ δ z := by
  have hsnd : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ w.2) := contDiff_snd
  have htsq : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ δ * (w.2 - t₀) ^ 2) :=
    contDiff_const.mul ((hsnd.sub contDiff_const).pow 2)
  have harg : ContDiff ℝ ∞ (fun w : Spacetime3 ↦
      -κ * (‖w.1 - x₁‖ ^ 2 + δ * (w.2 - t₀) ^ 2)) :=
    contDiff_const.mul ((contDiff_norm_sub_sq x₁).add htsq)
  have htd : stPd stBasisT (fun w : Spacetime3 ↦ δ * (w.2 - t₀) ^ 2) z =
      2 * δ * (z.2 - t₀) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ δ * (t - t₀) ^ 2) (2 * δ * (z.2 - t₀)) z.2 := by
      have ha : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 z.2 := (hasDerivAt_id z.2).sub_const t₀
      convert (ha.pow 2).const_mul δ using 1
      norm_num; ring
    exact stPd_eT_of_time_only h1
  change stPd stBasisT
    (fun w ↦ Real.exp (-κ * (‖w.1 - x₁‖ ^ 2 + δ * (w.2 - t₀) ^ 2))) z = _
  rw [stPd_exp stBasisT (harg.differentiable (by simp) z),
    stPd_const_mul stBasisT (-κ)
      (((contDiff_norm_sub_sq x₁).add htsq).differentiable (by simp) z),
    stPd_add stBasisT ((contDiff_norm_sub_sq x₁).differentiable (by simp) z)
      (htsq.differentiable (by simp) z),
    stPd_eT_norm_sub_sq, htd]
  dsimp only [carlemanSphereE]; ring

private lemma stPd_eXX_carlemanSphereE (x₁ : Vec3) (t₀ κ δ : ℝ) (i j : Fin 3)
    (z : Spacetime3) :
    stPd (stBasisX i) (stPd (stBasisX j) (carlemanSphereE x₁ t₀ κ δ)) z =
      (4 * κ ^ 2 * (z.1 i - x₁ i) * (z.1 j - x₁ j) -
        2 * κ * (if j = i then 1 else 0)) * carlemanSphereE x₁ t₀ κ δ z := by
  have hfun : stPd (stBasisX j) (carlemanSphereE x₁ t₀ κ δ) =
      fun w ↦ (-2 * κ * (w.1 j - x₁ j)) * carlemanSphereE x₁ t₀ κ δ w :=
    funext fun w ↦ stPd_eX_carlemanSphereE x₁ t₀ κ δ j w
  have hE := contDiff_carlemanSphereE x₁ t₀ κ δ
  rw [hfun, stPd_mul (stBasisX i)
      ((contDiff_const.mul ((contDiff_xCoord j).sub contDiff_const)).differentiable (by simp) z)
      (hE.differentiable (by simp) z),
    stPd_const_mul (stBasisX i) (-2 * κ)
      (((contDiff_xCoord j).sub contDiff_const).differentiable (by simp) z),
    stPd_sub (stBasisX i) ((contDiff_xCoord j).differentiable (by simp) z)
      (differentiableAt_const _),
    stPd_eX_xCoord, stPd_const, stPd_eX_carlemanSphereE]
  ring

private lemma stLap_carlemanSphereE (x₁ : Vec3) (t₀ κ δ : ℝ) (z : Spacetime3) :
    stLap (carlemanSphereE x₁ t₀ κ δ) z =
      (4 * κ ^ 2 * ‖z.1 - x₁‖ ^ 2 - 6 * κ) * carlemanSphereE x₁ t₀ κ δ z := by
  simp only [stLap_def, Fin.sum_univ_three, stPd_eXX_carlemanSphereE, ↓reduceIte]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  ring

private lemma stLap_stLap_carlemanSphereE (x₁ : Vec3) (t₀ κ δ : ℝ) (z : Spacetime3) :
    stLap (stLap (carlemanSphereE x₁ t₀ κ δ)) z =
      (16 * κ ^ 4 * (‖z.1 - x₁‖ ^ 2) ^ 2 - 80 * κ ^ 3 * ‖z.1 - x₁‖ ^ 2 +
        60 * κ ^ 2) * carlemanSphereE x₁ t₀ κ δ z := by
  have hE := contDiff_carlemanSphereE x₁ t₀ κ δ
  have hlap_eq : stLap (carlemanSphereE x₁ t₀ κ δ) =
      fun w ↦ (4 * κ ^ 2 * ‖w.1 - x₁‖ ^ 2 - 6 * κ) * carlemanSphereE x₁ t₀ κ δ w :=
    funext fun w ↦ stLap_carlemanSphereE x₁ t₀ κ δ w
  have hf_cd : ContDiff ℝ ∞
      (fun w : Spacetime3 ↦ 4 * κ ^ 2 * ‖w.1 - x₁‖ ^ 2 - 6 * κ) :=
    (contDiff_const.mul (contDiff_norm_sub_sq x₁)).sub contDiff_const
  have hd1 : ∀ j : Fin 3, stPd (stBasisX j) (stLap (carlemanSphereE x₁ t₀ κ δ)) =
      fun w ↦ ((-8 * κ ^ 3 * ‖w.1 - x₁‖ ^ 2 + 20 * κ ^ 2) * (w.1 j - x₁ j)) *
        carlemanSphereE x₁ t₀ κ δ w := fun j ↦ funext fun w ↦ by
    rw [hlap_eq, stPd_mul (stBasisX j) (hf_cd.differentiable (by simp) w)
        (hE.differentiable (by simp) w),
      stPd_sub (stBasisX j)
        ((contDiff_const.mul (contDiff_norm_sub_sq x₁)).differentiable (by simp) w)
        (differentiableAt_const _),
      stPd_const_mul (stBasisX j) (4 * κ ^ 2)
        ((contDiff_norm_sub_sq x₁).differentiable (by simp) w),
      stPd_eX_norm_sub_sq, stPd_const, stPd_eX_carlemanSphereE]
    ring
  have hd2 : ∀ j : Fin 3,
      stPd (stBasisX j) (stPd (stBasisX j) (stLap (carlemanSphereE x₁ t₀ κ δ))) z =
        ((-16 * κ ^ 3 * (z.1 j - x₁ j) ^ 2 +
          (-8 * κ ^ 3 * ‖z.1 - x₁‖ ^ 2 + 20 * κ ^ 2)) -
          2 * κ * (-8 * κ ^ 3 * ‖z.1 - x₁‖ ^ 2 + 20 * κ ^ 2) * (z.1 j - x₁ j) ^ 2) *
          carlemanSphereE x₁ t₀ κ δ z := fun j ↦ by
    have hg1 : ContDiff ℝ ∞
        (fun w : Spacetime3 ↦ -8 * κ ^ 3 * ‖w.1 - x₁‖ ^ 2 + 20 * κ ^ 2) :=
      (contDiff_const.mul (contDiff_norm_sub_sq x₁)).add contDiff_const
    have hg2 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ w.1 j - x₁ j) :=
      (contDiff_xCoord j).sub contDiff_const
    rw [hd1 j, stPd_mul (stBasisX j) ((hg1.mul hg2).differentiable (by simp) z)
        (hE.differentiable (by simp) z),
      stPd_mul (stBasisX j) (hg1.differentiable (by simp) z) (hg2.differentiable (by simp) z),
      stPd_add (stBasisX j)
        ((contDiff_const.mul (contDiff_norm_sub_sq x₁)).differentiable (by simp) z)
        (differentiableAt_const _),
      stPd_const_mul (stBasisX j) (-8 * κ ^ 3)
        ((contDiff_norm_sub_sq x₁).differentiable (by simp) z),
      stPd_eX_norm_sub_sq, stPd_const,
      stPd_sub (stBasisX j) ((contDiff_xCoord j).differentiable (by simp) z)
        (differentiableAt_const _),
      stPd_eX_xCoord, stPd_const, stPd_eX_carlemanSphereE]
    simp; ring
  simp only [stLap_def, Fin.sum_univ_three, hd2]
  have hr2 : (z.1 0 - x₁ 0) ^ 2 + (z.1 1 - x₁ 1) ^ 2 + (z.1 2 - x₁ 2) ^ 2 =
      ‖z.1 - x₁‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  linear_combination (16 * κ ^ 4 * ‖z.1 - x₁‖ ^ 2 - 56 * κ ^ 3) *
    carlemanSphereE x₁ t₀ κ δ z * hr2

/-- **Spherical unique-continuation Carleman inequality** on $\mathbb{R}^3 \times \mathbb{R}$ for
smooth compactly supported vector fields. -/
theorem carleman_sphere_vec3 {x₁ : Vec3} {t₀ lam κ δ : ℝ}
    (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    let Φ := carlemanSphereWeight x₁ t₀ lam κ δ
    let E := carlemanSphereE x₁ t₀ κ δ
    ∫ z, Real.exp (2 * Φ z) *
        (2 * lam * κ * E z * velGradNormSq (spatialVelGrad u z) +
          carlemanSpherePot x₁ t₀ lam κ δ z * ‖u z‖ ^ 2) ≤
      ∫ z, Real.exp (2 * Φ z) *
        ‖timeDerivSpacetime u z - Δ (fun y ↦ u (y, z.2)) z.1‖ ^ 2 := by
  intro Φ E
  have hE : ContDiff ℝ ∞ E := contDiff_carlemanSphereE x₁ t₀ κ δ
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_const.mul hE
  let μ : Spacetime3 → ℝ := fun z ↦ 6 * lam * κ * E z
  have hμ_cd : ContDiff ℝ ∞ μ := contDiff_const.mul hE
  have hdX_Φ : ∀ j : Fin 3, ∀ z : Spacetime3,
      stPd (stBasisX j) Φ z = -2 * lam * κ * (z.1 j - x₁ j) * E z := fun j z ↦ by
    change stPd (stBasisX j) (fun w ↦ lam * E w) z = _
    rw [stPd_const_mul (stBasisX j) lam (hE.differentiable (by simp) z),
      stPd_eX_carlemanSphereE]
    ring
  have hdT_Φ : ∀ z : Spacetime3,
      stPd stBasisT Φ z = -2 * lam * κ * δ * (z.2 - t₀) * E z := fun z ↦ by
    change stPd stBasisT (fun w ↦ lam * E w) z = _
    rw [stPd_const_mul stBasisT lam (hE.differentiable (by simp) z),
      stPd_eT_carlemanSphereE]
    ring
  have hdXX_Φ : ∀ i j : Fin 3, ∀ z : Spacetime3,
      stPd (stBasisX i) (stPd (stBasisX j) Φ) z =
        lam * (4 * κ ^ 2 * (z.1 i - x₁ i) * (z.1 j - x₁ j) -
          2 * κ * (if j = i then 1 else 0)) * E z := fun i j z ↦ by
    have hfun : stPd (stBasisX j) Φ = fun w ↦ lam * stPd (stBasisX j) E w := funext fun w ↦ by
      change stPd (stBasisX j) (fun y ↦ lam * E y) w = _
      exact stPd_const_mul (stBasisX j) lam (hE.differentiable (by simp) w)
    rw [hfun, stPd_const_mul (stBasisX i) lam
        ((stPd_contDiff_top hE (stBasisX j)).differentiable (by simp) z),
      stPd_eXX_carlemanSphereE]
    ring
  have hlap_const_E : ∀ c : ℝ, ∀ z : Spacetime3,
      stLap (fun w ↦ c * E w) z = c * stLap E z := fun c z ↦ by
    have h1 : ∀ j : Fin 3, stPd (stBasisX j) (fun w ↦ c * E w) =
        fun w ↦ c * stPd (stBasisX j) E w := fun j ↦ funext fun w ↦
      stPd_const_mul (stBasisX j) c (hE.differentiable (by simp) w)
    simp only [stLap_def, Fin.sum_univ_three, h1]
    rw [stPd_const_mul (stBasisX 0) c
        ((stPd_contDiff_top hE (stBasisX 0)).differentiable (by simp) z),
      stPd_const_mul (stBasisX 1) c
        ((stPd_contDiff_top hE (stBasisX 1)).differentiable (by simp) z),
      stPd_const_mul (stBasisX 2) c
        ((stPd_contDiff_top hE (stBasisX 2)).differentiable (by simp) z)]
    ring
  have hlap2_Φ : ∀ z : Spacetime3,
      stLap (stLap Φ) z = lam * stLap (stLap E) z := fun z ↦ by
    have h1 : stLap Φ = fun w ↦ lam * stLap E w := funext fun w ↦ hlap_const_E lam w
    rw [h1]
    have h2 : ∀ j : Fin 3, stPd (stBasisX j) (fun w ↦ lam * stLap E w) =
        fun w ↦ lam * stPd (stBasisX j) (stLap E) w := fun j ↦ funext fun w ↦
      stPd_const_mul (stBasisX j) lam ((stLap_contDiff_top hE).differentiable (by simp) w)
    rw [stLap_def, stLap_def, Fin.sum_univ_three, Fin.sum_univ_three, h2 0, h2 1, h2 2]
    rw [stPd_const_mul (stBasisX 0) lam
        ((stPd_contDiff_top (stLap_contDiff_top hE) (stBasisX 0)).differentiable (by simp) z),
      stPd_const_mul (stBasisX 1) lam
        ((stPd_contDiff_top (stLap_contDiff_top hE) (stBasisX 1)).differentiable (by simp) z),
      stPd_const_mul (stBasisX 2) lam
        ((stPd_contDiff_top (stLap_contDiff_top hE) (stBasisX 2)).differentiable (by simp) z)]
    ring
  have hgradSq_Φ : ∀ z : Spacetime3,
      stGradSq Φ z = 4 * lam ^ 2 * κ ^ 2 * ‖z.1 - x₁‖ ^ 2 * E z ^ 2 := fun z ↦ by
    simp only [stGradSq_def, Fin.sum_univ_three, hdX_Φ]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    ring
  have hq_fun : (fun w : Spacetime3 ↦ stGradSq Φ w + stPd stBasisT Φ w) =
      fun w ↦ (4 * lam ^ 2 * κ ^ 2 * ‖w.1 - x₁‖ ^ 2) * E w ^ 2 -
        (2 * lam * κ * δ * (w.2 - t₀)) * E w := funext fun w ↦ by
    rw [hgradSq_Φ w, hdT_Φ w]; ring
  have hsnd : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ w.2) := contDiff_snd
  have hdT_q : ∀ z : Spacetime3,
      stPd stBasisT (fun w ↦ stGradSq Φ w + stPd stBasisT Φ w) z =
        -16 * lam ^ 2 * κ ^ 3 * δ * ‖z.1 - x₁‖ ^ 2 * (z.2 - t₀) * E z ^ 2 +
          (4 * κ ^ 2 * δ ^ 2 * (z.2 - t₀) ^ 2 - 2 * κ * δ) * lam * E z := fun z ↦ by
    rw [hq_fun]
    have hA1 : ContDiff ℝ ∞
        (fun w : Spacetime3 ↦ 4 * lam ^ 2 * κ ^ 2 * ‖w.1 - x₁‖ ^ 2) :=
      contDiff_const.mul (contDiff_norm_sub_sq x₁)
    have hA2 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ E w ^ 2) := hE.pow 2
    have hB1 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ 2 * lam * κ * δ * (w.2 - t₀)) :=
      contDiff_const.mul (hsnd.sub contDiff_const)
    rw [stPd_sub stBasisT ((hA1.mul hA2).differentiable (by simp) z)
        ((hB1.mul hE).differentiable (by simp) z),
      stPd_mul stBasisT (hA1.differentiable (by simp) z) (hA2.differentiable (by simp) z),
      stPd_const_mul stBasisT (4 * lam ^ 2 * κ ^ 2)
        ((contDiff_norm_sub_sq x₁).differentiable (by simp) z),
      stPd_eT_norm_sub_sq, stPd_sq stBasisT (hE.differentiable (by simp) z),
      stPd_mul stBasisT (hB1.differentiable (by simp) z) (hE.differentiable (by simp) z),
      stPd_const_mul stBasisT (2 * lam * κ * δ)
        ((hsnd.sub contDiff_const).differentiable (by simp) z),
      stPd_sub stBasisT differentiableAt_snd (differentiableAt_const t₀),
      stPd_eT_tCoord, stPd_const, stPd_eT_carlemanSphereE]
    ring
  have hdX_q : ∀ j : Fin 3, ∀ z : Spacetime3,
      stPd (stBasisX j) (fun w ↦ stGradSq Φ w + stPd stBasisT Φ w) z =
        8 * lam ^ 2 * κ ^ 2 * (1 - 2 * κ * ‖z.1 - x₁‖ ^ 2) * (z.1 j - x₁ j) * E z ^ 2 +
          4 * lam * κ ^ 2 * δ * (z.2 - t₀) * (z.1 j - x₁ j) * E z := fun j z ↦ by
    rw [hq_fun]
    have hA1 : ContDiff ℝ ∞
        (fun w : Spacetime3 ↦ 4 * lam ^ 2 * κ ^ 2 * ‖w.1 - x₁‖ ^ 2) :=
      contDiff_const.mul (contDiff_norm_sub_sq x₁)
    have hA2 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ E w ^ 2) := hE.pow 2
    have hB1 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ 2 * lam * κ * δ * (w.2 - t₀)) :=
      contDiff_const.mul (hsnd.sub contDiff_const)
    rw [stPd_sub (stBasisX j) ((hA1.mul hA2).differentiable (by simp) z)
        ((hB1.mul hE).differentiable (by simp) z),
      stPd_mul (stBasisX j) (hA1.differentiable (by simp) z) (hA2.differentiable (by simp) z),
      stPd_const_mul (stBasisX j) (4 * lam ^ 2 * κ ^ 2)
        ((contDiff_norm_sub_sq x₁).differentiable (by simp) z),
      stPd_eX_norm_sub_sq, stPd_sq (stBasisX j) (hE.differentiable (by simp) z),
      stPd_mul (stBasisX j) (hB1.differentiable (by simp) z) (hE.differentiable (by simp) z),
      stPd_const_mul (stBasisX j) (2 * lam * κ * δ)
        ((hsnd.sub contDiff_const).differentiable (by simp) z),
      stPd_sub (stBasisX j) differentiableAt_snd (differentiableAt_const t₀),
      stPd_eX_tCoord, stPd_const, stPd_eX_carlemanSphereE]
    ring
  let θ : Spacetime3 → ℝ := fun z ↦ 4 * lam * κ * E z
  let cPot : Spacetime3 → ℝ := fun z ↦
    carlemanSpherePot x₁ t₀ lam κ δ z + θ z * stGradSq Φ z
  have hθ_cont : ContinuousOn θ univ := (contDiff_const.mul hE).continuous.continuousOn
  have hcPot_cont : ContinuousOn cPot univ := by
    have hsp : Continuous (carlemanSpherePot x₁ t₀ lam κ δ) := by
      have hr2 : Continuous (fun z : Spacetime3 ↦ ‖z.1 - x₁‖ ^ 2) :=
        (contDiff_norm_sub_sq x₁).continuous
      have hs : Continuous (fun z : Spacetime3 ↦ z.2 - t₀) :=
        continuous_snd.sub continuous_const
      have hEc : Continuous (carlemanSphereE x₁ t₀ κ δ) := hE.continuous
      have ht1 : Continuous (fun z : Spacetime3 ↦
          32 * lam ^ 3 * κ ^ 3 * ‖z.1 - x₁‖ ^ 2 * (2 * κ * ‖z.1 - x₁‖ ^ 2 - 3) *
            carlemanSphereE x₁ t₀ κ δ z ^ 3) :=
        ((continuous_const.mul hr2).mul
          ((continuous_const.mul hr2).sub continuous_const)).mul (hEc.pow 3)
      have ht2 : Continuous (fun z : Spacetime3 ↦
          (-32 * κ ^ 3 * δ * ‖z.1 - x₁‖ ^ 2 * (z.2 - t₀) +
            24 * κ ^ 2 * δ * (z.2 - t₀) - 36 * κ ^ 2) * lam ^ 2 *
            carlemanSphereE x₁ t₀ κ δ z ^ 2) :=
        (((((continuous_const.mul hr2).mul hs).add (continuous_const.mul hs)).sub
          continuous_const).mul continuous_const).mul (hEc.pow 2)
      have ht3 : Continuous (fun z : Spacetime3 ↦
          (4 * κ ^ 2 * δ ^ 2 * (z.2 - t₀) ^ 2 - 2 * κ * δ -
            16 * κ ^ 4 * (‖z.1 - x₁‖ ^ 2) ^ 2 +
            56 * κ ^ 3 * ‖z.1 - x₁‖ ^ 2 - 24 * κ ^ 2) * lam *
            carlemanSphereE x₁ t₀ κ δ z) :=
        ((((((continuous_const.mul (hs.pow 2)).sub continuous_const).sub
          (continuous_const.mul (hr2.pow 2))).add (continuous_const.mul hr2)).sub
          continuous_const).mul continuous_const).mul hEc
      exact (ht1.add ht2).add ht3
    exact hsp.continuousOn.add
      (hθ_cont.mul (continuousOn_stGradSq_of_contDiffOn isOpen_univ hΦ_cd.contDiffOn))
  have hmain := carleman_master_smooth_vec3 isOpen_univ hu huc (subset_univ _)
    hΦ_cd.contDiffOn hμ_cd.contDiffOn hcPot_cont hθ_cont (cGrad := θ)
    (fun z _ v ↦ by
      have hEpos : 0 ≤ E z := le_of_lt (Real.exp_pos _)
      have hsq : 0 ≤ ((z.1 0 - x₁ 0) * v 0 + (z.1 1 - x₁ 1) * v 1 +
          (z.1 2 - x₁ 2) * v 2) ^ 2 := sq_nonneg _
      have hnonneg : 0 ≤ 16 * lam * κ ^ 2 * E z *
          ((z.1 0 - x₁ 0) * v 0 + (z.1 1 - x₁ 1) * v 1 + (z.1 2 - x₁ 2) * v 2) ^ 2 :=
        mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam) (sq_nonneg κ)) hEpos) hsq
      simp only [θ, μ, hdXX_Φ, Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq]
      linarith)
    (fun z _ ↦ by
      have hlap_μ_z : stLap μ z = (6 * lam * κ) * stLap E z := hlap_const_E (6 * lam * κ) z
      have hr2 : (z.1 0 - x₁ 0) ^ 2 + (z.1 1 - x₁ 1) ^ 2 + (z.1 2 - x₁ 2) ^ 2 =
          ‖z.1 - x₁‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [carlemanPot_def]
      dsimp only [cPot, carlemanSpherePot, θ]
      rw [hdT_q z, hgradSq_Φ z, hdT_Φ z, hlap2_Φ z, hlap_μ_z, stLap_stLap_carlemanSphereE,
        stLap_carlemanSphereE]
      simp only [Fin.sum_univ_three, hdX_q, hdX_Φ, μ]
      have hdot : (8 * lam ^ 2 * κ ^ 2 * (1 - 2 * κ * ‖z.1 - x₁‖ ^ 2) *
              (z.1 0 - x₁ 0) * E z ^ 2 +
            4 * lam * κ ^ 2 * δ * (z.2 - t₀) * (z.1 0 - x₁ 0) * E z) *
            (-2 * lam * κ * (z.1 0 - x₁ 0) * E z) +
          (8 * lam ^ 2 * κ ^ 2 * (1 - 2 * κ * ‖z.1 - x₁‖ ^ 2) * (z.1 1 - x₁ 1) * E z ^ 2 +
            4 * lam * κ ^ 2 * δ * (z.2 - t₀) * (z.1 1 - x₁ 1) * E z) *
            (-2 * lam * κ * (z.1 1 - x₁ 1) * E z) +
          (8 * lam ^ 2 * κ ^ 2 * (1 - 2 * κ * ‖z.1 - x₁‖ ^ 2) * (z.1 2 - x₁ 2) * E z ^ 2 +
            4 * lam * κ ^ 2 * δ * (z.2 - t₀) * (z.1 2 - x₁ 2) * E z) *
            (-2 * lam * κ * (z.1 2 - x₁ 2) * E z) =
          (-16 * lam ^ 3 * κ ^ 3 * (1 - 2 * κ * ‖z.1 - x₁‖ ^ 2) * E z ^ 3 -
            8 * lam ^ 2 * κ ^ 3 * δ * (z.2 - t₀) * E z ^ 2) * ‖z.1 - x₁‖ ^ 2 := by
        rw [← hr2]; ring
      rw [hdot]
      exact le_of_eq (by ring))
    (fun z _ ↦ by
      dsimp only [θ]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam) hκ) (le_of_lt (Real.exp_pos _)))
    (fun _ _ ↦ le_rfl)
  refine le_trans (le_of_eq ?_) hmain
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [cPot, θ]
  ring

end IncompressibleNavierStokes

end
