module

public import PaperLib.Analysis.PDE.HelmholtzDecomposition.Basic
public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
public import TauCeti.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient

/-!
# Planar Winding Gauge, Gauge Condition, and Curl Recovery

Reusable three-dimensional magnetic helicity infrastructure in the planar winding gauge
$\mathbf{A}^W$, connecting the Biot–Savart-type horizontal winding potential to the two-dimensional
planar Newtonian kernel `TauCeti.planarNewtonianKernel` on slices $\mathbb{C} \times \{z\}$,
establishing the horizontal divergence-free gauge condition $\nabla^\perp \cdot \mathbf{A}^W = 0$,
and recovering $\nabla \times \mathbf{A}^W = \mathbf{B}$ for compactly supported $C^2$
divergence-free fields.

## Main declarations

* Horizontal plane coordinates and angular winding rate: `Electromagnetism.horizProj`,
  `Electromagnetism.slabVec`, `Electromagnetism.horizVec`, `Electromagnetism.slabVecCLE`,
  `Electromagnetism.planarAngle`, `Electromagnetism.planarAngle_eq_arctan`,
  `Electromagnetism.planarAngleRate`, `Electromagnetism.planarAngleRate_symm`,
  `Electromagnetism.hasDerivAt_planarAngle`, `Electromagnetism.hasDerivAt_liftedPlanarAngle`,
  `Electromagnetism.integral_planarAngleRate_eq_sub_of_lift`.
* Winding kernel and winding vector potential: `Electromagnetism.windingKernel`,
  `Electromagnetism.inner_windingKernel_swap`, `Electromagnetism.windingPotentialOn`,
  `Electromagnetism.windingPotential`, `Electromagnetism.planarDiv`,
  `Electromagnetism.sliceNewtonianPotential`, `Electromagnetism.windingPotential_eq_newtonianDeriv`,
  `Electromagnetism.planarDiv_windingPotential_eq_zero`,
  `Electromagnetism.vecCurl_windingPotential_eq_self`.
-/

@[expose] public section

noncomputable section

namespace Electromagnetism

open ContinuousLinearMap EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace
  MeasureTheory Metric PaperLib.PDE Set TauCeti TauCeti.PDE
open scoped ContDiff Convolution Laplacian RealInnerProductSpace Topology

/-! ### 1. Horizontal Plane Coordinates, Polar Angle, and Winding Rate -/

section HorizontalCoordinates

/-- Orthogonal projection $(x_0, x_1, x_2) \mapsto x_0 + i x_1$ from $\mathbb{R}^3$ to $\mathbb{C}$.
-/
def horizProj (x : Vec3) : ℂ := ⟨x 0, x 1⟩

lemma horizProj_def (x : Vec3) : horizProj x = ⟨x 0, x 1⟩ := rfl

@[simp, grind =] lemma horizProj_re (x : Vec3) : (horizProj x).re = x 0 := rfl

@[simp, grind =] lemma horizProj_im (x : Vec3) : (horizProj x).im = x 1 := rfl

@[simp, grind =] lemma horizProj_zero : horizProj 0 = 0 := Complex.ext rfl rfl

@[simp, grind =] lemma horizProj_add (x y : Vec3) :
    horizProj (x + y) = horizProj x + horizProj y := Complex.ext rfl rfl

@[simp, grind =] lemma horizProj_sub (x y : Vec3) :
    horizProj (x - y) = horizProj x - horizProj y := Complex.ext rfl rfl

@[simp, grind =] lemma horizProj_neg (x : Vec3) : horizProj (-x) = -horizProj x :=
  Complex.ext rfl rfl

@[simp, grind =] lemma horizProj_smul (c : ℝ) (x : Vec3) :
    horizProj (c • x) = c • horizProj x := by apply Complex.ext <;> simp

/-- Embedding $(w, z) \mapsto (\mathrm{Re}\,w, \mathrm{Im}\,w, z)$ into $\mathbb{R}^3$. -/
def slabVec (w : ℂ) (z : ℝ) : Vec3 := WithLp.toLp 2 ![w.re, w.im, z]

lemma slabVec_def (w : ℂ) (z : ℝ) : slabVec w z = WithLp.toLp 2 ![w.re, w.im, z] := rfl

@[simp, grind =] lemma slabVec_zero (w : ℂ) (z : ℝ) : slabVec w z 0 = w.re := rfl

@[simp, grind =] lemma slabVec_one (w : ℂ) (z : ℝ) : slabVec w z 1 = w.im := rfl

@[simp, grind =] lemma slabVec_two (w : ℂ) (z : ℝ) : slabVec w z 2 = z := rfl

@[simp, grind =] lemma horizProj_slabVec (w : ℂ) (z : ℝ) : horizProj (slabVec w z) = w :=
  Complex.ext rfl rfl

@[simp, grind =] lemma slabVec_horizProj_two (x : Vec3) : slabVec (horizProj x) (x 2) = x := by
  ext i; fin_cases i <;> rfl

lemma slabVec_add (w₁ w₂ : ℂ) (z₁ z₂ : ℝ) :
    slabVec (w₁ + w₂) (z₁ + z₂) = slabVec w₁ z₁ + slabVec w₂ z₂ := by
  ext i; fin_cases i <;> simp

lemma slabVec_smul (c : ℝ) (w : ℂ) (z : ℝ) :
    slabVec (c • w) (c * z) = c • slabVec w z := by ext i; fin_cases i <;> simp

/-- Horizontal embedding $w \mapsto (\mathrm{Re}\,w, \mathrm{Im}\,w, 0)$ into $\mathbb{R}^3$. -/
def horizVec (w : ℂ) : Vec3 := slabVec w 0

lemma horizVec_def (w : ℂ) : horizVec w = slabVec w 0 := rfl

@[simp, grind =] lemma horizVec_zero_coord (w : ℂ) : horizVec w 0 = w.re := rfl

@[simp, grind =] lemma horizVec_one_coord (w : ℂ) : horizVec w 1 = w.im := rfl

@[simp, grind =] lemma horizVec_two_coord (w : ℂ) : horizVec w 2 = 0 := rfl

@[simp, grind =] lemma horizProj_horizVec (w : ℂ) : horizProj (horizVec w) = w :=
  horizProj_slabVec w 0

@[simp] lemma horizVec_one : horizVec 1 = single 0 1 := by ext i; fin_cases i <;> simp

@[simp] lemma horizVec_I : horizVec Complex.I = single 1 1 := by ext i; fin_cases i <;> simp

/-- Continuous linear equivalence $(\mathbb{C} \times \mathbb{R}) \simeq_L \mathbb{R}^3$ via
`slabVec`. -/
def slabVecCLE : (ℂ × ℝ) ≃L[ℝ] Vec3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ slabVec p.1 p.2, invFun := fun x ↦ (horizProj x, x 2),
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Complex.ext rfl rfl) rfl,
      right_inv := slabVec_horizProj_two,
      map_add' := fun ⟨w₁, z₁⟩ ⟨w₂, z₂⟩ ↦ slabVec_add w₁ w₂ z₁ z₂,
      map_smul' := fun c ⟨w, z⟩ ↦ slabVec_smul c w z }

lemma slabVecCLE_apply (p : ℂ × ℝ) : slabVecCLE p = slabVec p.1 p.2 := rfl

lemma slabVecCLE_symm_apply (x : Vec3) : slabVecCLE.symm x = (horizProj x, x 2) := rfl

lemma slabVecCLE_one_zero : slabVecCLE (1, 0) = single 0 1 := horizVec_one

lemma slabVecCLE_I_zero : slabVecCLE (Complex.I, 0) = single 1 1 := horizVec_I

lemma slabVecCLE_zero_one : slabVecCLE (0, 1) = single 2 1 := by
  ext i; fin_cases i <;> simp [slabVecCLE_apply]

/-- Principal planar polar angle $\theta(w_1, w_2) = \arg(w_1 - w_2) \in (-\pi, \pi]$. -/
def planarAngle (w₁ w₂ : ℂ) : ℝ := Complex.arg (w₁ - w₂)

lemma planarAngle_def (w₁ w₂ : ℂ) : planarAngle w₁ w₂ = Complex.arg (w₁ - w₂) := rfl

/-- On the open right half-plane $\mathrm{Re}\,w_2 < \mathrm{Re}\,w_1$, the planar polar angle
agrees with $\arctan\!\bigl(\frac{\mathrm{Im}(w_1 - w_2)}{\mathrm{Re}(w_1 - w_2)}\bigr)$. -/
theorem planarAngle_eq_arctan {w₁ w₂ : ℂ} (hre : w₂.re < w₁.re) :
    planarAngle w₁ w₂ = Real.arctan ((w₁.im - w₂.im) / (w₁.re - w₂.re)) := by
  have hpos : 0 < (w₁ - w₂).re := sub_pos.mpr hre
  have hne : w₁ - w₂ ≠ 0 := fun h ↦ hpos.ne' (by rw [h, Complex.zero_re])
  have habs : |(w₁ - w₂).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
  have htan : Real.tan (w₁ - w₂).arg = (w₁.im - w₂.im) / (w₁.re - w₂.re) := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hne,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hne)]; rfl
  rw [planarAngle_def, ← htan, Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2]

/-- Instantaneous planar angular rate
$\frac{(x_1 - x_2)(v_{1,y} - v_{2,y}) - (y_1 - y_2)(v_{1,x} - v_{2,x})}{\|w_1 - w_2\|^2}$. -/
def planarAngleRate (w₁ w₂ v₁ v₂ : ℂ) : ℝ :=
  ((w₁.re - w₂.re) * (v₁.im - v₂.im) - (w₁.im - w₂.im) * (v₁.re - v₂.re)) / ‖w₁ - w₂‖ ^ 2

lemma planarAngleRate_def (w₁ w₂ v₁ v₂ : ℂ) :
    planarAngleRate w₁ w₂ v₁ v₂ =
      ((w₁.re - w₂.re) * (v₁.im - v₂.im) - (w₁.im - w₂.im) * (v₁.re - v₂.re)) /
        ‖w₁ - w₂‖ ^ 2 := rfl

/-- Mutual angular winding rate is symmetric under exchanging the two trajectories. -/
theorem planarAngleRate_symm (w₁ w₂ v₁ v₂ : ℂ) :
    planarAngleRate w₁ w₂ v₁ v₂ = planarAngleRate w₂ w₁ v₂ v₁ := by
  rw [planarAngleRate_def, planarAngleRate_def, norm_sub_rev]; ring

private lemma im_div_eq_planarAngleRate (w₁ w₂ v₁ v₂ : ℂ) :
    ((v₁ - v₂) / (w₁ - w₂)).im = planarAngleRate w₁ w₂ v₁ v₂ := by
  rw [Complex.div_im, Complex.normSq_eq_norm_sq, planarAngleRate_def]
  simp only [Complex.sub_re, Complex.sub_im]; ring

private lemma hasFDerivAt_complex_arg {w₀ : ℂ} (hw₀ : w₀ ∈ Complex.slitPlane) :
    HasFDerivAt Complex.arg
      (Complex.imCLM ∘L ((toSpanSingleton ℂ (1 / w₀)).restrictScalars ℝ)) w₀ :=
  (hasDerivAt_id w₀).hasFDerivAt_arg hw₀

/-- Derivative of the principal polar angle $\theta(\gamma_1(s), \gamma_2(s))$ along differentiable
planar curves away from the branch cut $\gamma_1(z) - \gamma_2(z) \in \mathbb{C} \setminus
(-\infty, 0]$. -/
theorem hasDerivAt_planarAngle {γ₁ γ₂ : ℝ → ℂ} {v₁ v₂ : ℂ} {z : ℝ}
    (h₁ : HasDerivAt γ₁ v₁ z) (h₂ : HasDerivAt γ₂ v₂ z)
    (hslit : γ₁ z - γ₂ z ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ planarAngle (γ₁ s) (γ₂ s)) (planarAngleRate (γ₁ z) (γ₂ z) v₁ v₂) z := by
  refine ((hasFDerivAt_complex_arg hslit).comp_hasDerivAt z (h₁.sub h₂)).congr_deriv ?_
  change ((v₁ - v₂) * (1 / (γ₁ z - γ₂ z))).im = planarAngleRate (γ₁ z) (γ₂ z) v₁ v₂
  rw [mul_one_div, im_div_eq_planarAngleRate]

/-- Rotating by $u = \overline{\gamma_1(z) - \gamma_2(z)}$ places the relative displacement at $z$
on the positive real axis, yielding the smooth angular rate $\mathrm{planarAngleRate}$ for any
non-intersecting pair $\gamma_1(z) \ne \gamma_2(z)$, including across the negative real axis. -/
theorem hasDerivAt_liftedPlanarAngle {γ₁ γ₂ : ℝ → ℂ} {v₁ v₂ : ℂ} {z : ℝ}
    (h₁ : HasDerivAt γ₁ v₁ z) (h₂ : HasDerivAt γ₂ v₂ z) (hne : γ₁ z ≠ γ₂ z) :
    HasDerivAt (fun s ↦ Complex.arg (star (γ₁ z - γ₂ z) * (γ₁ s - γ₂ s)))
      (planarAngleRate (γ₁ z) (γ₂ z) v₁ v₂) z := by
  set w := γ₁ z - γ₂ z; set u := star w; have hw₀ : w ≠ 0 := sub_ne_zero.mpr hne
  have hre : 0 < (u * w).re := by
    have hmul : u * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
    rw [hmul, Complex.ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr hw₀)
  refine ((hasFDerivAt_complex_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).comp_hasDerivAt z
    ((h₁.sub h₂).const_mul u)).congr_deriv ?_
  change ((u * (v₁ - v₂)) * (1 / (u * w))).im = planarAngleRate (γ₁ z) (γ₂ z) v₁ v₂
  rw [mul_one_div, mul_div_mul_left _ _ (star_ne_zero.mpr hw₀), im_div_eq_planarAngleRate]

/-- Fundamental theorem of calculus for any continuous angular lift $\theta : [a, b] \to \mathbb{R}$
whose derivative equals $\mathrm{planarAngleRate}(\gamma_1(t), \gamma_2(t), v_1(t), v_2(t))$ along
non-intersecting curves $\gamma_1, \gamma_2$. -/
theorem integral_planarAngleRate_eq_sub_of_lift {γ₁ γ₂ : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, ∃ v₁ v₂, HasDerivAt γ₁ v₁ t ∧ HasDerivAt γ₂ v₂ t ∧
      γ₁ t ≠ γ₂ t ∧ HasDerivAt θ (planarAngleRate (γ₁ t) (γ₂ t) v₁ v₂) t)
    (hcont : ContinuousOn (fun t ↦ planarAngleRate (γ₁ t) (γ₂ t) (deriv γ₁ t) (deriv γ₂ t))
      (Set.Icc a b)) :
    ∫ t in a..b, planarAngleRate (γ₁ t) (γ₂ t) (deriv γ₁ t) (deriv γ₂ t) = θ b - θ a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hcont.intervalIntegrable_of_Icc hab)
  intro t ht; rw [Set.uIcc_of_le hab] at ht
  obtain ⟨v₁, v₂, h₁, h₂, -, hθ⟩ := hderiv t ht; rwa [h₁.deriv, h₂.deriv]

end HorizontalCoordinates

/-! ### 2. Winding Kernel, Planar Divergence, and Winding Vector Potential -/

section WindingPotential

/-- Planar Biot–Savart / winding kernel
$\mathbf{K}(B_y; w_1, w_2) = B_y \times \frac{\mathbf{w}_1 - \mathbf{w}_2}{\|w_1 - w_2\|^2}$. -/
def windingKernel (B_y : Vec3) (w₁ w₂ : ℂ) : Vec3 :=
  crossProduct3D B_y ((‖w₁ - w₂‖ ^ 2)⁻¹ • horizVec (w₁ - w₂))

lemma windingKernel_def (B_y : Vec3) (w₁ w₂ : ℂ) :
    windingKernel B_y w₁ w₂ =
      crossProduct3D B_y ((‖w₁ - w₂‖ ^ 2)⁻¹ • horizVec (w₁ - w₂)) := rfl

@[simp, grind =] lemma windingKernel_zero_coord (B_y : Vec3) (w₁ w₂ : ℂ) :
    windingKernel B_y w₁ w₂ 0 = -B_y 2 * ((‖w₁ - w₂‖ ^ 2)⁻¹ * (w₁.im - w₂.im)) := by
  simp [windingKernel]

@[simp, grind =] lemma windingKernel_one_coord (B_y : Vec3) (w₁ w₂ : ℂ) :
    windingKernel B_y w₁ w₂ 1 = B_y 2 * ((‖w₁ - w₂‖ ^ 2)⁻¹ * (w₁.re - w₂.re)) := by
  simp [windingKernel]

@[simp, grind =] lemma windingKernel_two_coord (B_y : Vec3) (w₁ w₂ : ℂ) :
    windingKernel B_y w₁ w₂ 2 =
      B_y 0 * ((‖w₁ - w₂‖ ^ 2)⁻¹ * (w₁.im - w₂.im)) -
        B_y 1 * ((‖w₁ - w₂‖ ^ 2)⁻¹ * (w₁.re - w₂.re)) := by simp [windingKernel]

@[simp] lemma windingKernel_zero_left (w₁ w₂ : ℂ) : windingKernel 0 w₁ w₂ = 0 := by
  ext i; fin_cases i <;> simp

lemma windingKernel_add_left (B₁ B₂ : Vec3) (w₁ w₂ : ℂ) :
    windingKernel (B₁ + B₂) w₁ w₂ = windingKernel B₁ w₁ w₂ + windingKernel B₂ w₁ w₂ := by
  ext i; fin_cases i <;> simp <;> ring

lemma windingKernel_smul_left (c : ℝ) (B_y : Vec3) (w₁ w₂ : ℂ) :
    windingKernel (c • B_y) w₁ w₂ = c • windingKernel B_y w₁ w₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Pointwise reciprocity of the winding kernel pairing:
$\langle \mathbf{B}_1, \mathbf{K}(\mathbf{B}_2; w_1, w_2)\rangle =
\langle \mathbf{B}_2, \mathbf{K}(\mathbf{B}_1; w_2, w_1)\rangle$. -/
theorem inner_windingKernel_swap (B₁ B₂ : Vec3) (w₁ w₂ : ℂ) :
    ⟪B₁, windingKernel B₂ w₁ w₂⟫_ℝ = ⟪B₂, windingKernel B₁ w₂ w₁⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, windingKernel_zero_coord,
    windingKernel_one_coord, windingKernel_two_coord, norm_sub_rev]; ring

/-- Horizontal slice winding vector potential
$\mathbf{A}^W_S(\mathbf{x}) = \frac{1}{2\pi} \int_S \mathbf{K}(\mathbf{B}(y, x_2); x_\perp, y)\,dy$
over a cross-section $S \subseteq \mathbb{C}$. -/
def windingPotentialOn (S : Set ℂ) (B : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  (2 * Real.pi)⁻¹ • ∫ y in S, windingKernel (B (slabVec y (x 2))) (horizProj x) y

lemma windingPotentialOn_def (S : Set ℂ) (B : Vec3 → Vec3) (x : Vec3) :
    windingPotentialOn S B x =
      (2 * Real.pi)⁻¹ • ∫ y in S, windingKernel (B (slabVec y (x 2))) (horizProj x) y := rfl

@[simp, grind =] lemma windingPotentialOn_apply (S : Set ℂ) (B : Vec3 → Vec3) (x : Vec3) :
    windingPotentialOn S B x =
      (2 * Real.pi)⁻¹ • ∫ y in S, windingKernel (B (slabVec y (x 2))) (horizProj x) y := rfl

/-- Full-plane winding gauge vector potential $\mathbf{A}^W(\mathbf{x})$. -/
def windingPotential (B : Vec3 → Vec3) : Vec3 → Vec3 := windingPotentialOn Set.univ B

lemma windingPotential_def (B : Vec3 → Vec3) :
    windingPotential B = windingPotentialOn Set.univ B := rfl

@[simp, grind =] lemma windingPotential_apply (B : Vec3 → Vec3) (x : Vec3) :
    windingPotential B x =
      (2 * Real.pi)⁻¹ • ∫ y : ℂ, windingKernel (B (slabVec y (x 2))) (horizProj x) y := by
  simp [windingPotential, windingPotentialOn]

/-- Horizontal divergence $\nabla^\perp \cdot \mathbf{A} = \partial_{x_0} A_0 + \partial_{x_1} A_1$.
-/
def planarDiv (A : Vec3 → Vec3) (x : Vec3) : ℝ :=
  fderiv ℝ (fun y ↦ A y 0) x (single 0 1) + fderiv ℝ (fun y ↦ A y 1) x (single 1 1)

lemma planarDiv_def (A : Vec3 → Vec3) (x : Vec3) :
    planarDiv A x =
      fderiv ℝ (fun y ↦ A y 0) x (single 0 1) + fderiv ℝ (fun y ↦ A y 1) x (single 1 1) := rfl

@[simp, grind =] lemma planarDiv_apply (A : Vec3 → Vec3) (x : Vec3) :
    planarDiv A x =
      fderiv ℝ (fun y ↦ A y 0) x (single 0 1) + fderiv ℝ (fun y ↦ A y 1) x (single 1 1) := rfl

lemma spatialDiv_eq_planarDiv_add (A : Vec3 → Vec3) (x : Vec3) :
    spatialDiv A x = planarDiv A x + fderiv ℝ (fun y ↦ A y 2) x (single 2 1) := by
  rw [spatialDiv_apply, Fin.sum_univ_three, planarDiv_apply, add_assoc]

/-- Horizontal slice planar Newtonian potential $u_i(w, z) = (G \star B_i(\cdot, z))(w)$. -/
def sliceNewtonianPotential (B : Vec3 → Vec3) (i : Fin 3) (w : ℂ) (z : ℝ) : ℝ :=
  (planarNewtonianKernel ⋆ (fun ζ : ℂ ↦ B (slabVec ζ z) i)) w

lemma sliceNewtonianPotential_def (B : Vec3 → Vec3) (i : Fin 3) (w : ℂ) (z : ℝ) :
    sliceNewtonianPotential B i w z =
      (planarNewtonianKernel ⋆ (fun ζ : ℂ ↦ B (slabVec ζ z) i)) w := rfl

@[simp, grind =] lemma sliceNewtonianPotential_apply (B : Vec3 → Vec3) (i : Fin 3) (w : ℂ) (z : ℝ) :
    sliceNewtonianPotential B i w z =
      (planarNewtonianKernel ⋆ (fun ζ : ℂ ↦ B (slabVec ζ z) i)) w := rfl

end WindingPotential

/-! ### 3. Planar Newtonian Potential Representation, Gauge Condition, and Curl Recovery -/

section GaugeAndCurl

private lemma fderiv_planarNewtonianKernel_mul_eq_inv_norm_sq (w ζ : ℂ) :
    -(2 * Real.pi) * fderiv ℝ planarNewtonianKernel (w - ζ) 1 =
      (‖w - ζ‖ ^ 2)⁻¹ * (w.re - ζ.re) ∧
    -(2 * Real.pi) * fderiv ℝ planarNewtonianKernel (w - ζ) Complex.I =
      (‖w - ζ‖ ^ 2)⁻¹ * (w.im - ζ.im) := by
  rw [fderiv_planarNewtonianKernel_apply, fderiv_planarNewtonianKernel_apply]
  have hre : ⟪w - ζ, (1 : ℂ)⟫_ℝ = w.re - ζ.re := by simp [Complex.inner]
  have him : ⟪w - ζ, Complex.I⟫_ℝ = w.im - ζ.im := by simp [Complex.inner]; ring
  rw [hre, him]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  constructor <;> field_simp

private lemma integrable_fderiv_planarNewtonianKernel_sub_mul {g : ℂ → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) (w v : ℂ) :
    Integrable (fun ζ : ℂ ↦ fderiv ℝ planarNewtonianKernel (w - ζ) v * g ζ) := by
  have hKv : LocallyIntegrable (fun u : ℂ ↦ fderiv ℝ planarNewtonianKernel u v) volume := by
    rw [← locallyIntegrableOn_univ]
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp
      (locallyIntegrable_fderiv_planarNewtonianKernel.locallyIntegrableOn univ)
  have h1 : Integrable (fun u : ℂ ↦ fderiv ℝ planarNewtonianKernel u v * g (w - u)) := by
    simpa [smul_eq_mul] using hKv.integrable_smul_right_of_hasCompactSupport
      (hg.comp (continuous_const.sub continuous_id)) (hc.comp_homeomorph (Homeomorph.subLeft w))
  simpa only [sub_sub_cancel] using h1.comp_sub_left w

lemma integrable_windingKernel_slice {B : Vec3 → Vec3} {z : ℝ}
    (hB : Continuous (fun ζ : ℂ ↦ B (slabVec ζ z)))
    (hc : HasCompactSupport (fun ζ : ℂ ↦ B (slabVec ζ z))) (w : ℂ) :
    Integrable (fun ζ : ℂ ↦ windingKernel (B (slabVec ζ z)) w ζ) := by
  have hint : ∀ (i : Fin 3) (v : ℂ),
      Integrable (fun ζ : ℂ ↦ fderiv ℝ planarNewtonianKernel (w - ζ) v * B (slabVec ζ z) i) :=
    fun i v ↦ integrable_fderiv_planarNewtonianKernel_sub_mul
      ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp hB)
      (hc.comp_left (map_zero (proj i : Vec3 →L[ℝ] ℝ))) w v
  refine integrable_piLp_iff.mpr fun i ↦ ?_; fin_cases i <;> dsimp
  · refine ((hint 2 Complex.I).const_mul (2 * Real.pi)).congr (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only; rw [windingKernel_zero_coord]
    linear_combination -B (slabVec ζ z) 2 * (fderiv_planarNewtonianKernel_mul_eq_inv_norm_sq w ζ).2
  · refine ((hint 2 1).const_mul (-(2 * Real.pi))).congr (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only; rw [windingKernel_one_coord]
    linear_combination B (slabVec ζ z) 2 * (fderiv_planarNewtonianKernel_mul_eq_inv_norm_sq w ζ).1
  · refine (((hint 0 Complex.I).const_mul (-(2 * Real.pi))).sub
      ((hint 1 1).const_mul (-(2 * Real.pi)))).congr (Eventually.of_forall fun ζ ↦ ?_)
    simp only [Pi.sub_apply, windingKernel_two_coord]
    linear_combination B (slabVec ζ z) 0 * (fderiv_planarNewtonianKernel_mul_eq_inv_norm_sq w ζ).2 -
      B (slabVec ζ z) 1 * (fderiv_planarNewtonianKernel_mul_eq_inv_norm_sq w ζ).1

private lemma fderiv_sliceNewtonianPotential_eq {f : ℂ → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (w v : ℂ) :
    fderiv ℝ (planarNewtonianKernel ⋆ f) w v =
      ∫ ζ : ℂ, fderiv ℝ planarNewtonianKernel (w - ζ) v * f ζ := by
  rw [hc.fderiv_planarNewtonianKernel_convolution_apply hf w v,
    ← integral_sub_left_eq_self (fun u ↦ fderiv ℝ planarNewtonianKernel u v * f (w - u)) volume w]
  simp only [sub_sub_cancel]

/-- **Planar Newtonian potential representation of the winding gauge.** When
$\zeta \mapsto \mathbf{B}(\mathrm{slabVec}(\zeta, z))$ is $C^1$ with compact support on
$\mathbb{C}$, the horizontal components of $\mathbf{A}^W$ form the skew-gradient of
$G \star B_2(\cdot, z)$ and the vertical component is
$-\partial_y(G \star B_0(\cdot, z)) + \partial_x(G \star B_1(\cdot, z))$. -/
theorem windingPotential_eq_newtonianDeriv {B : Vec3 → Vec3} {z : ℝ}
    (hB : ContDiff ℝ 1 (fun ζ : ℂ ↦ B (slabVec ζ z)))
    (hc : HasCompactSupport (fun ζ : ℂ ↦ B (slabVec ζ z))) (w : ℂ) :
    windingPotential B (slabVec w z) 0 =
        fderiv ℝ (fun u ↦ sliceNewtonianPotential B 2 u z) w Complex.I ∧
      windingPotential B (slabVec w z) 1 =
        -fderiv ℝ (fun u ↦ sliceNewtonianPotential B 2 u z) w 1 ∧
      windingPotential B (slabVec w z) 2 =
        -fderiv ℝ (fun u ↦ sliceNewtonianPotential B 0 u z) w Complex.I +
          fderiv ℝ (fun u ↦ sliceNewtonianPotential B 1 u z) w 1 := by
  have hBi : ∀ i : Fin 3, ContDiff ℝ 1 (fun ζ : ℂ ↦ B (slabVec ζ z) i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hB
  have hci : ∀ i : Fin 3, HasCompactSupport (fun ζ : ℂ ↦ B (slabVec ζ z) i) :=
    fun i ↦ hc.comp_left (map_zero (proj i : Vec3 →L[ℝ] ℝ))
  have hint_wk := integrable_windingKernel_slice hB.continuous hc w
  have hint : ∀ (i : Fin 3) (v : ℂ),
      Integrable (fun ζ : ℂ ↦ fderiv ℝ planarNewtonianKernel (w - ζ) v * B (slabVec ζ z) i) :=
    fun i v ↦ integrable_fderiv_planarNewtonianKernel_sub_mul (hBi i).continuous (hci i) w v
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hcoord : ∀ i : Fin 3, windingPotential B (slabVec w z) i =
      (2 * Real.pi)⁻¹ * ∫ ζ : ℂ, windingKernel (B (slabVec ζ z)) w ζ i := fun i ↦ by
    rw [windingPotential_apply, slabVec_two, horizProj_slabVec, PiLp.smul_apply, smul_eq_mul]
    exact congrArg ((2 * Real.pi)⁻¹ * ·) ((proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm hint_wk).symm
  simp_rw [sliceNewtonianPotential_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoord 0, fderiv_sliceNewtonianPotential_eq (hBi 2) (hci 2),
      show (fun ζ : ℂ ↦ windingKernel (B (slabVec ζ z)) w ζ 0) =
        fun ζ ↦ (2 * Real.pi) * (fderiv ℝ planarNewtonianKernel (w - ζ) Complex.I *
          B (slabVec ζ z) 2) from funext fun ζ ↦ by
        rw [windingKernel_zero_coord]
        linear_combination
          B (slabVec ζ z) 2 * (fderiv_planarNewtonianKernel_mul_eq_inv_norm_sq w ζ).2,
      integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  · rw [hcoord 1, fderiv_sliceNewtonianPotential_eq (hBi 2) (hci 2),
      show (fun ζ : ℂ ↦ windingKernel (B (slabVec ζ z)) w ζ 1) =
        fun ζ ↦ -(2 * Real.pi) * (fderiv ℝ planarNewtonianKernel (w - ζ) 1 *
          B (slabVec ζ z) 2) from funext fun ζ ↦ by
        rw [windingKernel_one_coord]
        linear_combination
          -B (slabVec ζ z) 2 * (fderiv_planarNewtonianKernel_mul_eq_inv_norm_sq w ζ).1,
      integral_const_mul]; field_simp
  · rw [hcoord 2, fderiv_sliceNewtonianPotential_eq (hBi 0) (hci 0),
      fderiv_sliceNewtonianPotential_eq (hBi 1) (hci 1),
      show (fun ζ : ℂ ↦ windingKernel (B (slabVec ζ z)) w ζ 2) =
        (fun ζ ↦ -(2 * Real.pi) * (fderiv ℝ planarNewtonianKernel (w - ζ) Complex.I *
          B (slabVec ζ z) 0)) -
        (fun ζ ↦ -(2 * Real.pi) * (fderiv ℝ planarNewtonianKernel (w - ζ) 1 *
          B (slabVec ζ z) 1)) from funext fun ζ ↦ by
        simp only [Pi.sub_apply, windingKernel_two_coord]
        linear_combination -B (slabVec ζ z) 0 *
          (fderiv_planarNewtonianKernel_mul_eq_inv_norm_sq w ζ).2 +
          B (slabVec ζ z) 1 * (fderiv_planarNewtonianKernel_mul_eq_inv_norm_sq w ζ).1,
      Pi.sub_def, integral_sub ((hint 0 Complex.I).const_mul _) ((hint 1 1).const_mul _),
      integral_const_mul, integral_const_mul]; field_simp; ring

private def paramPlanarPotential (H : ℂ × ℝ → ℝ) (p : ℂ × ℝ) : ℝ :=
  ∫ ζ : ℂ, planarNewtonianKernel ζ * H (p - (ζ, 0))

private lemma paramPlanarPotential_eq {H : ℂ × ℝ → ℝ} (w : ℂ) (z : ℝ) :
    paramPlanarPotential H (w, z) = (planarNewtonianKernel ⋆ (fun ζ : ℂ ↦ H (ζ, z))) w := by
  simp only [paramPlanarPotential, convolution_def, lsmul_apply, smul_eq_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only; rw [show (w, z) - (ζ, 0) = (w - ζ, z) from Prod.ext rfl (sub_zero z)]

private lemma lt_norm_sub_zero {R : ℝ} {p : ℂ × ℝ} {ζ : ℂ} (h : R + ‖p‖ < ‖ζ‖) :
    R < ‖p - (ζ, 0)‖ := by
  have htri : ‖(ζ, (0 : ℝ))‖ ≤ ‖p - (ζ, 0)‖ + ‖p‖ := by
    calc ‖(ζ, (0 : ℝ))‖ = ‖p - (p - (ζ, 0))‖ := by ring_nf
      _ ≤ ‖p‖ + ‖p - (ζ, 0)‖ := norm_sub_le _ _
      _ = ‖p - (ζ, 0)‖ + ‖p‖ := add_comm _ _
  have hζ0 : ‖(ζ, (0 : ℝ))‖ = ‖ζ‖ := by simp
  linarith

lemma hasCompactSupport_slice {E : Type*} [Zero E] {H : ℂ × ℝ → E}
    (hc : HasCompactSupport H) (z : ℝ) : HasCompactSupport (fun ζ : ℂ ↦ H (ζ, z)) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R)
    fun ζ hζ ↦ ?_
  by_contra hnot
  have hltp : R < ‖(ζ, z)‖ :=
    (by simpa [mem_closedBall_zero_iff, not_le] using hnot : R < ‖ζ‖).trans_le (le_max_left _ _)
  exact hζ (image_eq_zero_of_notMem_tsupport
    fun hm ↦ hltp.not_ge (mem_closedBall_zero_iff.mp (hR hm)))

private lemma hasCompactSupport_sub_slice {E : Type*} [Zero E] {G : ℂ × ℝ → E}
    (hc : HasCompactSupport G) (p : ℂ × ℝ) :
    HasCompactSupport (fun ζ : ℂ ↦ G (p - (ζ, 0))) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R + ‖p‖))
    fun ζ hζ ↦ ?_
  by_contra hnot
  have hsub := lt_norm_sub_zero (by simpa [mem_closedBall_zero_iff, not_le] using hnot :
    R + ‖p‖ < ‖ζ‖)
  exact hζ (image_eq_zero_of_notMem_tsupport
    fun hm ↦ hsub.not_ge (mem_closedBall_zero_iff.mp (hR hm)))

lemma contDiff_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℂ × ℝ → E} {n : WithTop ℕ∞} (hH : ContDiff ℝ n H) (z : ℝ) :
    ContDiff ℝ n (fun ζ : ℂ ↦ H (ζ, z)) := hH.comp (contDiff_id.prodMk contDiff_const)

lemma fderiv_slice_eq {H : ℂ × ℝ → ℝ} (hH : Differentiable ℝ H) (ζ v : ℂ) (z : ℝ) :
    fderiv ℝ (fun ξ : ℂ ↦ H (ξ, z)) ζ v = fderiv ℝ H (ζ, z) (v, 0) := by
  have hcomp : HasFDerivAt (fun ξ : ℂ ↦ H (ξ, z))
      ((fderiv ℝ H (ζ, z)).comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)) ζ :=
    (hH (ζ, z)).hasFDerivAt.comp ζ ((hasFDerivAt_id ζ).prodMk (hasFDerivAt_const z ζ))
  simpa using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hcomp.fderiv

private lemma exists_norm_bound_of_hasCompactSupport {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] {g : α → E} (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, ‖g q‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hc.isCompact.bddAbove_image hg.norm.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun q ↦ ?_⟩
  by_cases hq : q ∈ tsupport g
  · exact (hM₀ (mem_image_of_mem _ hq)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hq, norm_zero]; exact le_max_right _ _

private lemma hasFDerivAt_paramPlanarPotential {H : ℂ × ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) (hcH : HasCompactSupport H) (p₀ : ℂ × ℝ) :
    HasFDerivAt (paramPlanarPotential H)
      (∫ ζ : ℂ, planarNewtonianKernel ζ • fderiv ℝ H (p₀ - (ζ, 0))) p₀ := by
  obtain ⟨R, hR⟩ := hcH.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, -, hM⟩ :=
    exists_norm_bound_of_hasCompactSupport (hH.continuous_fderiv one_ne_zero) (hcH.fderiv ℝ)
  set R₁ : ℝ := ‖p₀‖ + 1 + R
  let bound : ℂ → ℝ :=
    (closedBall (0 : ℂ) R₁).indicator (fun ζ ↦ M * ‖planarNewtonianKernel ζ‖)
  have hbound_int : Integrable bound volume :=
    IntegrableOn.integrable_indicator
      ((locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) R₁)).norm.const_mul M)
      measurableSet_closedBall
  have hp0_int : Integrable (fun ζ : ℂ ↦ planarNewtonianKernel ζ * H (p₀ - (ζ, 0))) volume :=
    (locallyIntegrable_planarNewtonianKernel.integrable_smul_right_of_hasCompactSupport
      (hH.continuous.comp (continuous_const.sub (continuous_id.prodMk continuous_const)))
      (hasCompactSupport_sub_slice hcH p₀)).congr (Eventually.of_forall fun ζ ↦ smul_eq_mul _ _)
  have haesm_f' : AEStronglyMeasurable
      (fun ζ : ℂ ↦ planarNewtonianKernel ζ • fderiv ℝ H (p₀ - (ζ, 0))) volume :=
    locallyIntegrable_planarNewtonianKernel.aestronglyMeasurable.smul
      ((hH.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun p ζ ↦ planarNewtonianKernel ζ • fderiv ℝ H (p - (ζ, 0))) (ball_mem_nhds p₀ one_pos)
    (Eventually.of_forall fun p ↦ locallyIntegrable_planarNewtonianKernel.aestronglyMeasurable.mul
      (hH.continuous.comp (continuous_const.sub
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    hp0_int haesm_f' ?_ hbound_int ?_
  · refine Eventually.of_forall fun ζ p hp ↦ ?_
    rw [norm_smul]; dsimp only [bound]
    by_cases hζ : ζ ∈ closedBall (0 : ℂ) R₁
    · rw [indicator_of_mem hζ, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM (p - (ζ, 0))) (norm_nonneg _)
    · rw [indicator_of_notMem hζ]
      have hltζ : R₁ < ‖ζ‖ := by simpa [mem_closedBall_zero_iff, not_le] using hζ
      have hp_norm : ‖p‖ < 1 + ‖p₀‖ := by
        have h1 : ‖p - p₀‖ < 1 := mem_ball_iff_norm.mp hp
        calc ‖p‖ = ‖(p - p₀) + p₀‖ := by ring_nf
          _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
          _ < 1 + ‖p₀‖ := by linarith
      have hsub_norm := lt_norm_sub_zero (by linarith : R + ‖p‖ < ‖ζ‖)
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦
        hsub_norm.not_ge (mem_closedBall_zero_iff.mp (hR (tsupport_fderiv_subset ℝ hm))),
        norm_zero, mul_zero]
  · refine Eventually.of_forall fun ζ p _ ↦ ?_
    refine (((hH.differentiable one_ne_zero (p - (ζ, 0))).hasFDerivAt.comp p
      ((hasFDerivAt_id p).sub_const (ζ, 0))).const_mul (planarNewtonianKernel ζ)).congr_fderiv ?_
    ext ⟨v₁, v₂⟩ <;> simp [smul_eq_mul]

private lemma differentiableAt_paramPlanarPotential {H : ℂ × ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) (hcH : HasCompactSupport H) (p : ℂ × ℝ) :
    DifferentiableAt ℝ (paramPlanarPotential H) p :=
  (hasFDerivAt_paramPlanarPotential hH hcH p).differentiableAt

private lemma fderiv_paramPlanarPotential_apply {H : ℂ × ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) (hcH : HasCompactSupport H) (p v : ℂ × ℝ) :
    fderiv ℝ (paramPlanarPotential H) p v =
      ∫ ζ : ℂ, planarNewtonianKernel ζ * fderiv ℝ H (p - (ζ, 0)) v := by
  have hint : Integrable (fun ζ : ℂ ↦ planarNewtonianKernel ζ • fderiv ℝ H (p - (ζ, 0))) :=
    locallyIntegrable_planarNewtonianKernel.integrable_smul_right_of_hasCompactSupport
      ((hH.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub (continuous_id.prodMk continuous_const)))
      (hasCompactSupport_sub_slice (hcH.fderiv ℝ) p)
  rw [(hasFDerivAt_paramPlanarPotential hH hcH p).fderiv, ContinuousLinearMap.integral_apply hint]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_); simp [smul_eq_mul]

lemma fderiv_comp_slabVecCLE {g : Vec3 → ℝ} {w : ℂ} {z : ℝ}
    (hg : DifferentiableAt ℝ g (slabVec w z)) (v : ℂ × ℝ) :
    fderiv ℝ g (slabVec w z) (slabVecCLE v) =
      fderiv ℝ (fun p : ℂ × ℝ ↦ g (slabVec p.1 p.2)) (w, z) v :=
  (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ ↦ L v)
    (hg.hasFDerivAt.comp (w, z) slabVecCLE.hasFDerivAt).fderiv).symm

private lemma snd_fderiv_symm_prod {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (q u v : ℂ × ℝ) :
    fderiv ℝ (fun p ↦ fderiv ℝ F p u) q v = fderiv ℝ (fun p ↦ fderiv ℝ F p v) q u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) q :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, comp_zero, zero_add, flip_apply]
  exact (hF.contDiffAt (x := q)).isSymmSndFDerivAt (by simp) v u

private lemma integral_planarNewtonianKernel_mul_laplacian_slice {F : ℂ × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hcF : HasCompactSupport F) (w : ℂ) (z : ℝ) :
    ∫ ζ : ℂ, planarNewtonianKernel ζ *
      (fderiv ℝ (fun p ↦ fderiv ℝ F p (1, 0)) (w - ζ, z) (1, 0) +
       fderiv ℝ (fun p ↦ fderiv ℝ F p (Complex.I, 0)) (w - ζ, z) (Complex.I, 0)) =
      -F (w, z) := by
  let f : ℂ → ℝ := fun u ↦ F (u, z); have hf2 : ContDiff ℝ 2 f := contDiff_slice hF z
  have hlap : ∀ u : ℂ, Δ f u =
      fderiv ℝ (fun p ↦ fderiv ℝ F p (1, 0)) (u, z) (1, 0) +
      fderiv ℝ (fun p ↦ fderiv ℝ F p (Complex.I, 0)) (u, z) (Complex.I, 0) := fun u ↦ by
    rw [laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hf2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero u)]
    have hdir : ∀ v : ℂ, fderiv ℝ (fun ξ ↦ fderiv ℝ f ξ v) u v =
        fderiv ℝ (fun p ↦ fderiv ℝ F p (v, 0)) (u, z) (v, 0) := fun v ↦ by
      rw [show (fun ξ ↦ fderiv ℝ f ξ v) = fun ξ ↦ fderiv ℝ F (ξ, z) (v, 0) from
        funext fun ξ ↦ fderiv_slice_eq (hF.differentiable (by norm_num)) ξ v z]
      exact fderiv_slice_eq (((hF.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).differentiable one_ne_zero) u v z
    rw [hdir 1, hdir Complex.I]
  have h_eq : ∫ ζ : ℂ, planarNewtonianKernel ζ * Δ f (w - ζ) =
      ∫ u : ℂ, Δ f u * planarNewtonianKernel (u - w) := by
    rw [← integral_sub_left_eq_self (fun ζ ↦ planarNewtonianKernel ζ * Δ f (w - ζ)) volume w]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [sub_sub_cancel, planarNewtonianKernel_sub_comm w u, mul_comm]
  simp_rw [← hlap]; rw [h_eq]
  exact integral_laplacian_mul_planarNewtonianKernel_sub hf2 (hasCompactSupport_slice hcF z) w

private lemma windingPotential_coord_eq_paramPlanarPotential {B : Vec3 → Vec3}
    (hB : ContDiff ℝ 2 B) (hc : HasCompactSupport B) :
    let F : Fin 3 → ℂ × ℝ → ℝ := fun i p ↦ B (slabVec p.1 p.2) i
    let H : Fin 3 → ℂ × ℝ → ℂ × ℝ → ℝ := fun i v p ↦ fderiv ℝ (F i) p v
    (∀ i, ContDiff ℝ 2 (F i)) ∧ (∀ i, HasCompactSupport (F i)) ∧
    (∀ i v, ContDiff ℝ 1 (H i v)) ∧ (∀ i v, HasCompactSupport (H i v)) ∧
    (∀ p : ℂ × ℝ,
      windingPotential B (slabVec p.1 p.2) 0 = paramPlanarPotential (H 2 (Complex.I, 0)) p ∧
      windingPotential B (slabVec p.1 p.2) 1 = -paramPlanarPotential (H 2 (1, 0)) p ∧
      windingPotential B (slabVec p.1 p.2) 2 =
        -paramPlanarPotential (H 0 (Complex.I, 0)) p +
          paramPlanarPotential (H 1 (1, 0)) p) := by
  intro F H
  have hB_comp : ContDiff ℝ 2 (fun p : ℂ × ℝ ↦ B (slabVec p.1 p.2)) :=
    hB.comp (slabVecCLE.contDiff (n := 2))
  have hc_comp : HasCompactSupport (fun p : ℂ × ℝ ↦ B (slabVec p.1 p.2)) :=
    hc.comp_homeomorph slabVecCLE.toHomeomorph
  have hF : ∀ i, ContDiff ℝ 2 (F i) := fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hB_comp
  have hcF : ∀ i, HasCompactSupport (F i) :=
    fun i ↦ hc_comp.comp_left (map_zero (proj i : Vec3 →L[ℝ] ℝ))
  have hH : ∀ i v, ContDiff ℝ 1 (H i v) :=
    fun i v ↦ ((hF i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcH : ∀ i v, HasCompactSupport (H i v) :=
    fun i v ↦ HasCompactSupport.comp_left (g := fun L : ℂ × ℝ →L[ℝ] ℝ ↦ L v) ((hcF i).fderiv ℝ) rfl
  refine ⟨hF, hcF, hH, hcH, fun ⟨w, z⟩ ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := windingPotential_eq_newtonianDeriv
    ((contDiff_slice hB_comp z).of_le (by norm_num)) (hasCompactSupport_slice hc_comp z) w
  have hfderiv_eq : ∀ (i : Fin 3) (v : ℂ),
      fderiv ℝ (fun u ↦ sliceNewtonianPotential B i u z) w v =
        paramPlanarPotential (H i (v, 0)) (w, z) := fun i v ↦ by
    simp_rw [sliceNewtonianPotential_def]
    rw [(hasCompactSupport_slice (hcF i) z).fderiv_convolution_right_apply (lsmul ℝ ℝ)
      locallyIntegrable_planarNewtonianKernel ((contDiff_slice (hF i) z).of_le (by norm_num)) w v,
      paramPlanarPotential_eq]
    congr 1; funext ζ; exact fderiv_slice_eq ((hF i).differentiable (by norm_num)) ζ v z
  rw [hfderiv_eq 2 Complex.I] at h0; rw [hfderiv_eq 2 (1 : ℂ)] at h1
  rw [hfderiv_eq 0 Complex.I, hfderiv_eq 1 (1 : ℂ)] at h2; exact ⟨h0, h1, h2⟩

private lemma differentiableAt_windingPotential_coords {B : Vec3 → Vec3}
    (hB : ContDiff ℝ 2 B) (hc : HasCompactSupport B) (x : Vec3) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ windingPotential B y i) x := by
  obtain ⟨-, -, hH, hcH, heq⟩ := windingPotential_coord_eq_paramPlanarPotential hB hc
  rw [show (fun y : Vec3 ↦ windingPotential B y i) =
    (fun p : ℂ × ℝ ↦ windingPotential B (slabVec p.1 p.2) i) ∘ slabVecCLE.symm from
    funext fun y ↦ by simp [slabVecCLE_symm_apply]]
  refine DifferentiableAt.comp x ?_ slabVecCLE.symm.differentiableAt
  fin_cases i <;> dsimp
  · rw [show (fun p : ℂ × ℝ ↦ windingPotential B (slabVec p.1 p.2) 0) = paramPlanarPotential _
      from funext fun p ↦ (heq p).1]
    exact differentiableAt_paramPlanarPotential (hH 2 (Complex.I, 0)) (hcH 2 (Complex.I, 0)) _
  · rw [show (fun p : ℂ × ℝ ↦ windingPotential B (slabVec p.1 p.2) 1) =
      fun p ↦ -paramPlanarPotential _ p from funext fun p ↦ (heq p).2.1]
    exact (differentiableAt_paramPlanarPotential (hH 2 (1, 0)) (hcH 2 (1, 0)) _).neg
  · rw [show (fun p : ℂ × ℝ ↦ windingPotential B (slabVec p.1 p.2) 2) =
      fun p ↦ -paramPlanarPotential _ p + paramPlanarPotential _ p from funext fun p ↦ (heq p).2.2]
    exact (differentiableAt_paramPlanarPotential (hH 0 (Complex.I, 0))
      (hcH 0 (Complex.I, 0)) _).neg.add
      (differentiableAt_paramPlanarPotential (hH 1 (1, 0)) (hcH 1 (1, 0)) _)

/-- **Horizontal divergence-free gauge condition.** For every compactly supported $C^2$ vector
field $\mathbf{B} : \mathbb{R}^3 \to \mathbb{R}^3$, the winding vector potential $\mathbf{A}^W$
satisfies $\nabla^\perp \cdot \mathbf{A}^W = \partial_x A^W_x + \partial_y A^W_y = 0$ everywhere. -/
theorem planarDiv_windingPotential_eq_zero {B : Vec3 → Vec3}
    (hB : ContDiff ℝ 2 B) (hc : HasCompactSupport B) (x : Vec3) :
    planarDiv (windingPotential B) x = 0 := by
  obtain ⟨hF, -, hH, hcH, heq⟩ := windingPotential_coord_eq_paramPlanarPotential hB hc
  set w := horizProj x; set z := x 2
  rw [← slabVec_horizProj_two x, planarDiv_apply, ← slabVecCLE_one_zero, ← slabVecCLE_I_zero,
    fderiv_comp_slabVecCLE (differentiableAt_windingPotential_coords hB hc (slabVec w z) 0),
    fderiv_comp_slabVecCLE (differentiableAt_windingPotential_coords hB hc (slabVec w z) 1),
    show (fun p : ℂ × ℝ ↦ windingPotential B (slabVec p.1 p.2) 0) = paramPlanarPotential _
      from funext fun p ↦ (heq p).1,
    show (fun p : ℂ × ℝ ↦ windingPotential B (slabVec p.1 p.2) 1) =
      fun p ↦ -paramPlanarPotential _ p from funext fun p ↦ (heq p).2.1,
    fderiv_fun_neg, neg_apply,
    fderiv_paramPlanarPotential_apply (hH 2 (Complex.I, 0)) (hcH 2 (Complex.I, 0)),
    fderiv_paramPlanarPotential_apply (hH 2 (1, 0)) (hcH 2 (1, 0))]
  simp_rw [fun ζ : ℂ ↦ snd_fderiv_symm_prod (hF 2) ((w, z) - (ζ, 0)) (Complex.I, 0) (1, 0)]; ring

/-- **Curl recovery in the winding gauge.** For every compactly supported $C^2$ divergence-free
vector field $\mathbf{B} : \mathbb{R}^3 \to \mathbb{R}^3$, $\nabla \times \mathbf{A}^W = \mathbf{B}$
identically on $\mathbb{R}^3$. -/
theorem vecCurl_windingPotential_eq_self {B : Vec3 → Vec3}
    (hB : ContDiff ℝ 2 B) (hc : HasCompactSupport B) (hdiv : ∀ x, spatialDiv B x = 0)
    (x : Vec3) :
    vecCurl (windingPotential B) x = B x := by
  obtain ⟨hF, hcF, hH, hcH, heq⟩ := windingPotential_coord_eq_paramPlanarPotential hB hc
  set w := horizProj x; set z := x 2
  have hdB : ∀ (i : Fin 3) (p : ℂ × ℝ), DifferentiableAt ℝ (fun y ↦ B y i) (slabVec p.1 p.2) :=
    fun i p ↦ ((proj i : Vec3 →L[ℝ] ℝ).differentiableAt).comp _
      (hB.differentiable (by norm_num) (slabVec p.1 p.2))
  have hdiv_prod : (fun p : ℂ × ℝ ↦
      fderiv ℝ (fun q : ℂ × ℝ ↦ B (slabVec q.1 q.2) 0) p (1, 0) +
      fderiv ℝ (fun q : ℂ × ℝ ↦ B (slabVec q.1 q.2) 1) p (Complex.I, 0) +
      fderiv ℝ (fun q : ℂ × ℝ ↦ B (slabVec q.1 q.2) 2) p (0, 1)) = 0 := by
    funext p
    rw [← fderiv_comp_slabVecCLE (hdB 0 p) (1, 0),
      ← fderiv_comp_slabVecCLE (hdB 1 p) (Complex.I, 0),
      ← fderiv_comp_slabVecCLE (hdB 2 p) (0, 1),
      slabVecCLE_one_zero, slabVecCLE_I_zero, slabVecCLE_zero_one]
    have hs := hdiv (slabVec p.1 p.2); rwa [spatialDiv_apply, Fin.sum_univ_three] at hs
  have hdiv_deriv : ∀ (q v : ℂ × ℝ),
      fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 0) p (1, 0)) q v +
      fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 1) p (Complex.I, 0)) q v +
      fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 2) p (0, 1)) q v = 0 :=
    fun q v ↦ by
      have hfd := (((hH 0 (1, 0)).differentiable one_ne_zero q).hasFDerivAt.add
        ((hH 1 (Complex.I, 0)).differentiable one_ne_zero q).hasFDerivAt |>.add
        ((hH 2 (0, 1)).differentiable one_ne_zero q).hasFDerivAt).fderiv
      change fderiv ℝ (fun p : ℂ × ℝ ↦
          fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 0) p (1, 0) +
          fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 1) p (Complex.I, 0) +
          fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 2) p (0, 1)) q = _ at hfd
      rw [hdiv_prod, fderiv_zero] at hfd
      simpa [add_apply] using congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ ↦ L v) hfd.symm
  let H : Fin 3 → (ℂ × ℝ) → ℂ × ℝ → ℝ :=
    fun i v p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) i) p v
  have hfn0 : (fun p : ℂ × ℝ ↦ windingPotential B (slabVec p.1 p.2) 0) =
      paramPlanarPotential (H 2 (Complex.I, 0)) := funext fun p ↦ (heq p).1
  have hfn1 : (fun p : ℂ × ℝ ↦ windingPotential B (slabVec p.1 p.2) 1) =
      fun p ↦ -paramPlanarPotential (H 2 (1, 0)) p := funext fun p ↦ (heq p).2.1
  have hfn2 : (fun p : ℂ × ℝ ↦ windingPotential B (slabVec p.1 p.2) 2) =
      fun p ↦ -paramPlanarPotential (H 0 (Complex.I, 0)) p +
        paramPlanarPotential (H 1 (1, 0)) p := funext fun p ↦ (heq p).2.2
  have hf1_neg : fderiv ℝ (fun p ↦ -paramPlanarPotential (H 2 (1, 0)) p) (w, z) =
      -fderiv ℝ (paramPlanarPotential (H 2 (1, 0))) (w, z) :=
    (differentiableAt_paramPlanarPotential (hH 2 (1, 0))
      (hcH 2 (1, 0)) (w, z)).hasFDerivAt.neg.fderiv
  have hf2_add : fderiv ℝ (fun p ↦
      -paramPlanarPotential (H 0 (Complex.I, 0)) p +
        paramPlanarPotential (H 1 (1, 0)) p) (w, z) =
      -fderiv ℝ (paramPlanarPotential (H 0 (Complex.I, 0))) (w, z) +
        fderiv ℝ (paramPlanarPotential (H 1 (1, 0))) (w, z) :=
    ((differentiableAt_paramPlanarPotential (hH 0 (Complex.I, 0))
      (hcH 0 (Complex.I, 0)) (w, z)).hasFDerivAt.neg.add
      (differentiableAt_paramPlanarPotential (hH 1 (1, 0))
        (hcH 1 (1, 0)) (w, z)).hasFDerivAt).fderiv
  have hdA : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ windingPotential B y i) (slabVec w z) :=
    fun i ↦ differentiableAt_windingPotential_coords hB hc (slabVec w z) i
  have hint_term : ∀ (i : Fin 3) (u v : ℂ × ℝ),
      Integrable (fun ζ : ℂ ↦ planarNewtonianKernel ζ *
        fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) i) p u)
          ((w, z) - (ζ, 0)) v) := fun i u v ↦
    locallyIntegrable_planarNewtonianKernel.integrable_smul_right_of_hasCompactSupport
      ((((hH i u).continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
        (continuous_const.sub (continuous_id.prodMk continuous_const)))
      (HasCompactSupport.comp_left (g := fun L : ℂ × ℝ →L[ℝ] ℝ ↦ L v)
        (hasCompactSupport_sub_slice ((hcH i u).fderiv ℝ) (w, z)) rfl)
  have hint_add : ∀ (i₁ : Fin 3) (u₁ v₁ : ℂ × ℝ) (i₂ : Fin 3) (u₂ v₂ : ℂ × ℝ),
      Integrable (fun ζ : ℂ ↦
        planarNewtonianKernel ζ *
          fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) i₁) p u₁)
            ((w, z) - (ζ, 0)) v₁ +
        planarNewtonianKernel ζ *
          fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) i₂) p u₂)
            ((w, z) - (ζ, 0)) v₂) :=
    fun i₁ u₁ v₁ i₂ u₂ v₂ ↦ (hint_term i₁ u₁ v₁).add (hint_term i₂ u₂ v₂)
  have hsub_pt : ∀ ζ : ℂ, (w, z) - (ζ, 0) = (w - ζ, z) := fun ζ ↦ Prod.ext rfl (sub_zero z)
  ext m; rw [← slabVec_horizProj_two x, vecCurl_apply]; fin_cases m
  · erw [curlIndexPair_zero]
    rw [← slabVecCLE_I_zero, ← slabVecCLE_zero_one,
      fderiv_comp_slabVecCLE (hdA 2), fderiv_comp_slabVecCLE (hdA 1), hfn2, hfn1, hf2_add, hf1_neg,
      add_apply, neg_apply, neg_apply,
      fderiv_paramPlanarPotential_apply (hH 0 (Complex.I, 0)) (hcH 0 (Complex.I, 0)),
      fderiv_paramPlanarPotential_apply (hH 1 (1, 0)) (hcH 1 (1, 0)),
      fderiv_paramPlanarPotential_apply (hH 2 (1, 0)) (hcH 2 (1, 0))]
    dsimp only
    rw [show ∀ a b c : ℝ, (-a + b) - -c = (b + c) - a from fun _ _ _ ↦ by ring,
      ← integral_add (hint_term 1 _ _) (hint_term 2 _ _),
      ← integral_sub (hint_add 1 _ _ 2 _ _) (hint_term 0 _ _),
      show (∫ ζ : ℂ, _) = -∫ ζ : ℂ, planarNewtonianKernel ζ *
        (fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 0) p (1, 0))
          (w - ζ, z) (1, 0) +
         fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 0) p (Complex.I, 0))
          (w - ζ, z) (Complex.I, 0)) from by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
        have hs1 := snd_fderiv_symm_prod (hF 1) ((w, z) - (ζ, 0)) (1, 0) (Complex.I, 0)
        have hs2 := snd_fderiv_symm_prod (hF 2) ((w, z) - (ζ, 0)) (1, 0) (0, 1)
        have hd := hdiv_deriv ((w, z) - (ζ, 0)) (1, 0)
        dsimp only; rw [hsub_pt] at hs1 hs2 hd ⊢
        linear_combination planarNewtonianKernel ζ * (hs1 + hs2 + hd),
      integral_planarNewtonianKernel_mul_laplacian_slice (hF 0) (hcF 0) w z, neg_neg]; rfl
  · erw [curlIndexPair_one]
    rw [← slabVecCLE_zero_one, ← slabVecCLE_one_zero,
      fderiv_comp_slabVecCLE (hdA 0), fderiv_comp_slabVecCLE (hdA 2), hfn0, hfn2, hf2_add,
      add_apply, neg_apply,
      fderiv_paramPlanarPotential_apply (hH 2 (Complex.I, 0)) (hcH 2 (Complex.I, 0)),
      fderiv_paramPlanarPotential_apply (hH 0 (Complex.I, 0)) (hcH 0 (Complex.I, 0)),
      fderiv_paramPlanarPotential_apply (hH 1 (1, 0)) (hcH 1 (1, 0))]
    dsimp only
    rw [show ∀ a b c : ℝ, a - (-b + c) = (a + b) - c from fun _ _ _ ↦ by ring,
      ← integral_add (hint_term 2 _ _) (hint_term 0 _ _),
      ← integral_sub (hint_add 2 _ _ 0 _ _) (hint_term 1 _ _),
      show (∫ ζ : ℂ, _) = -∫ ζ : ℂ, planarNewtonianKernel ζ *
        (fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 1) p (1, 0))
          (w - ζ, z) (1, 0) +
         fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 1) p (Complex.I, 0))
          (w - ζ, z) (Complex.I, 0)) from by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
        have hs0 := snd_fderiv_symm_prod (hF 0) ((w, z) - (ζ, 0)) (Complex.I, 0) (1, 0)
        have hs2 := snd_fderiv_symm_prod (hF 2) ((w, z) - (ζ, 0)) (Complex.I, 0) (0, 1)
        have hd := hdiv_deriv ((w, z) - (ζ, 0)) (Complex.I, 0)
        dsimp only; rw [hsub_pt] at hs0 hs2 hd ⊢
        linear_combination planarNewtonianKernel ζ * (hs0 + hs2 + hd),
      integral_planarNewtonianKernel_mul_laplacian_slice (hF 1) (hcF 1) w z, neg_neg]; rfl
  · erw [curlIndexPair_two]
    rw [← slabVecCLE_one_zero, ← slabVecCLE_I_zero,
      fderiv_comp_slabVecCLE (hdA 1), fderiv_comp_slabVecCLE (hdA 0), hfn1, hfn0, hf1_neg,
      neg_apply,
      fderiv_paramPlanarPotential_apply (hH 2 (1, 0)) (hcH 2 (1, 0)),
      fderiv_paramPlanarPotential_apply (hH 2 (Complex.I, 0)) (hcH 2 (Complex.I, 0))]
    dsimp only
    rw [show ∀ a b : ℝ, -a - b = -(a + b) from fun _ _ ↦ by ring,
      ← integral_add (hint_term 2 _ _) (hint_term 2 _ _),
      show (∫ ζ : ℂ, _) = ∫ ζ : ℂ, planarNewtonianKernel ζ *
        (fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 2) p (1, 0))
          (w - ζ, z) (1, 0) +
         fderiv ℝ (fun p ↦ fderiv ℝ (fun r : ℂ × ℝ ↦ B (slabVec r.1 r.2) 2) p (Complex.I, 0))
          (w - ζ, z) (Complex.I, 0)) from
      integral_congr_ae (Eventually.of_forall fun ζ ↦ by dsimp only; rw [hsub_pt]; ring),
      integral_planarNewtonianKernel_mul_laplacian_slice (hF 2) (hcF 2) w z, neg_neg]; rfl

end GaugeAndCurl

end Electromagnetism

end
