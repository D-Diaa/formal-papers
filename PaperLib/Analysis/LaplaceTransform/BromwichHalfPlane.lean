module

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Right-Half-Plane Bromwich Laplace Inversion and Time Regularity

This module develops classical Bromwich inversion on vertical contours $\mathrm{Re}(z) = \sigma$
for holomorphic functions on $\{z \in \mathbb{C} : \sigma_0 < \mathrm{Re}(z)\}$ with uniform
polynomial decay on every closed sub-half-plane $\{\sigma_1 \le \mathrm{Re}(z)\}$
($\sigma_0 < \sigma_1$):

1. **Polynomial half-plane decay (`HasHalfPlaneDecay`)**: holomorphy on
   $\{\sigma_0 < \mathrm{Re}(z)\}$ with uniform $O((1 + \|z\|)^{-(m+2)})$ bounds on every closed
   sub-half-plane $\{\sigma_1 \le \mathrm{Re}(z)\}$ ($\sigma_0 < \sigma_1$), algebraic closure and
   $z^k$ shifts, and $L^1$ vertical integrability along $\{\mathrm{Re}(z) = \sigma\}$.
2. **Bromwich inversion (`bromwichHalfPlane`, `bromwichHalfPlaneReal`)**: contour integral
   $\frac{1}{2\pi i} \int_{(\sigma)} e^{z t} F(z)\,dz$, Cauchy line-shift invariance for
   $\sigma > \sigma_0$, causal vanishing on $(-\infty, 0]$, exponential growth bounds
   $\|f(t)\| \le \frac{C}{2} e^{\sigma_1 t}$, continuity on $\mathbb{R}$, right-hand vanishing at
   $0$, $C^m$ / $C^\infty$ time regularity, Fourier-inversion Laplace recovery
   $\int_0^\infty e^{-z t} f(t)\,dt = F(z)$, and reality under Schwarz conjugate symmetry.

## Main declarations

- `HasHalfPlaneDecay`, `HasHalfPlaneDecay.mul_id`, `HasHalfPlaneDecay.pow_mul`,
  `HasHalfPlaneDecay.verticalIntegrable`
- `bromwichHalfPlane`, `bromwichHalfPlaneReal`
- `bromwichHalfPlane_abscissa_eq`, `bromwichHalfPlane_eq_zero_of_nonpos`,
  `norm_bromwichHalfPlane_le`, `continuous_bromwichHalfPlane`,
  `tendsto_bromwichHalfPlane_nhdsWithin_zero`, `contDiff_bromwichHalfPlane`,
  `contDiff_top_bromwichHalfPlane`, `iteratedDeriv_bromwichHalfPlane`
- `laplace_bromwichHalfPlane_eq`, `integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq`,
  `im_bromwichHalfPlane_eq_zero_of_conj`, `integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq`
-/

@[expose] public section

section BromwichHalfPlane

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff FourierTransform

/-- A function $F : \mathbb{C} \to \mathbb{C}$ satisfies `HasHalfPlaneDecay σ₀ m F` if it is
complex differentiable on $\{\sigma_0 < \mathrm{Re}(z)\}$ and obeys uniform decay
$\|F(z)\| \le C (1 + \|z\|)^{-(m + 2)}$ on every $\{\sigma_1 \le \mathrm{Re}(z)\}$ with
$\sigma_0 < \sigma_1$. -/
def HasHalfPlaneDecay (σ₀ : ℝ) (m : ℕ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F {z : ℂ | σ₀ < z.re} ∧
    ∀ σ₁ : ℝ, σ₀ < σ₁ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, σ₁ ≤ z.re → ‖F z‖ ≤ C / (1 + ‖z‖) ^ (m + 2)

/-- Unfolding characterization of `HasHalfPlaneDecay`. -/
@[simp, grind =]
theorem hasHalfPlaneDecay_iff {σ₀ : ℝ} {m : ℕ} {F : ℂ → ℂ} :
    HasHalfPlaneDecay σ₀ m F ↔
      DifferentiableOn ℂ F {z : ℂ | σ₀ < z.re} ∧
        ∀ σ₁ : ℝ, σ₀ < σ₁ → ∃ C : ℝ, 0 ≤ C ∧
          ∀ z : ℂ, σ₁ ≤ z.re → ‖F z‖ ≤ C / (1 + ‖z‖) ^ (m + 2) :=
  Iff.rfl

/-- Holomorphy extracted from `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.differentiableOn {σ₀ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) : DifferentiableOn ℂ F {z : ℂ | σ₀ < z.re} := hF.1

/-- Closed sub-half-plane decay bound extracted from `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.bound {σ₀ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) {σ₁ : ℝ} (hσ₁ : σ₀ < σ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, σ₁ ≤ z.re → ‖F z‖ ≤ C / (1 + ‖z‖) ^ (m + 2) := hF.2 σ₁ hσ₁

/-- Enlarging the abscissa $\sigma_0$ preserves `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.mono_abscissa {σ₀ σ₀' : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hσ : σ₀ ≤ σ₀') : HasHalfPlaneDecay σ₀' m F :=
  ⟨hF.1.mono fun _ hz ↦ hσ.trans_lt hz, fun σ₁ hσ₁ ↦ hF.2 σ₁ (hσ.trans_lt hσ₁)⟩

/-- Lowering the polynomial decay order preserves `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.mono_order {σ₀ : ℝ} {m n : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hnm : n ≤ m) : HasHalfPlaneDecay σ₀ n F := by
  refine ⟨hF.1, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 σ₁ hσ₁
  exact ⟨C, hC, fun z hz ↦ (hb z hz).trans (div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.add_le_add_right hnm 2)))⟩

/-- Multiplying by $z$ lowers the decay order by one in `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.mul_id {σ₀ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ (m + 1) F) : HasHalfPlaneDecay σ₀ m (fun z : ℂ ↦ z * F z) := by
  refine ⟨differentiable_id.differentiableOn.mul hF.1, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 σ₁ hσ₁
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have h1z : 0 < 1 + ‖z‖ := by positivity
  rw [norm_mul]
  calc ‖z‖ * ‖F z‖ ≤ ‖z‖ * (C / (1 + ‖z‖) ^ (m + 1 + 2)) :=
        mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg z)
    _ ≤ (1 + ‖z‖) * (C / (1 + ‖z‖) ^ (m + 1 + 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hC (by positivity))
    _ = C / (1 + ‖z‖) ^ (m + 2) := by
        rw [show (1 + ‖z‖) ^ (m + 1 + 2) = (1 + ‖z‖) * (1 + ‖z‖) ^ (m + 2) by ring]
        field_simp [h1z.ne']

/-- Multiplying by $z^k$ lowers the decay order by $k$ in `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.pow_mul {σ₀ : ℝ} {m k : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ (m + k) F) :
    HasHalfPlaneDecay σ₀ m (fun z : ℂ ↦ z ^ k * F z) := by
  induction k generalizing m with
  | zero => simpa using hF
  | succ k ih =>
    have h2 := ih (m := m + 1) (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hF)
    have h3 : (fun z : ℂ ↦ z ^ (k + 1) * F z) = fun z : ℂ ↦ z * (z ^ k * F z) := by ext z; ring
    exact h3 ▸ h2.mul_id

/-- The zero function satisfies `HasHalfPlaneDecay σ₀ m`. -/
lemma hasHalfPlaneDecay_zero (σ₀ : ℝ) (m : ℕ) : HasHalfPlaneDecay σ₀ m (fun _ ↦ 0) :=
  ⟨differentiableOn_const 0, fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩⟩

/-- Negation preserves `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.neg {σ₀ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) : HasHalfPlaneDecay σ₀ m (fun z ↦ -F z) :=
  ⟨hF.1.neg, fun σ₁ hσ₁ ↦
    let ⟨C, hC, hb⟩ := hF.2 σ₁ hσ₁; ⟨C, hC, fun z hz ↦ by simpa only [norm_neg] using hb z hz⟩⟩

/-- Left scalar multiplication preserves `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.const_mul {σ₀ : ℝ} {m : ℕ} (c : ℂ) {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) : HasHalfPlaneDecay σ₀ m (fun z ↦ c * F z) := by
  refine ⟨hF.1.const_mul c, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 σ₁ hσ₁
  exact ⟨‖c‖ * C, by positivity, fun z hz ↦ by
    rw [norm_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg c)⟩

/-- Right scalar multiplication preserves `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.mul_const {σ₀ : ℝ} {m : ℕ} {F : ℂ → ℂ} (c : ℂ)
    (hF : HasHalfPlaneDecay σ₀ m F) : HasHalfPlaneDecay σ₀ m (fun z ↦ F z * c) := by
  simpa only [mul_comm] using hF.const_mul c

/-- Addition preserves `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.add {σ₀ : ℝ} {m : ℕ} {F G : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hG : HasHalfPlaneDecay σ₀ m G) :
    HasHalfPlaneDecay σ₀ m (fun z ↦ F z + G z) := by
  refine ⟨hF.1.add hG.1, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨CF, hCF, hbF⟩ := hF.2 σ₁ hσ₁; obtain ⟨CG, hCG, hbG⟩ := hG.2 σ₁ hσ₁
  refine ⟨CF + CG, add_nonneg hCF hCG, fun z hz ↦ ?_⟩
  calc ‖F z + G z‖ ≤ ‖F z‖ + ‖G z‖ := norm_add_le _ _
    _ ≤ CF / (1 + ‖z‖) ^ (m + 2) + CG / (1 + ‖z‖) ^ (m + 2) := add_le_add (hbF z hz) (hbG z hz)
    _ = (CF + CG) / (1 + ‖z‖) ^ (m + 2) := (add_div _ _ _).symm

/-- Subtraction preserves `HasHalfPlaneDecay`. -/
lemma HasHalfPlaneDecay.sub {σ₀ : ℝ} {m : ℕ} {F G : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hG : HasHalfPlaneDecay σ₀ m G) :
    HasHalfPlaneDecay σ₀ m (fun z ↦ F z - G z) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

private lemma norm_cexp_vertical (σ y t : ℝ) :
    ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)‖ = Real.exp (σ * t) := by
  rw [Complex.norm_exp]; simp

private lemma cexp_neg_ofReal_mul (r t : ℝ) :
    Complex.exp (-(r : ℂ) * (t : ℂ)) = ((Real.exp (-r * t) : ℝ) : ℂ) := by
  rw [show (-(r : ℂ) * (t : ℂ)) = ((-r * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]

private lemma one_add_im_sq_le_one_add_norm_sq (z : ℂ) : 1 + z.im ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
  have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  calc 1 + z.im ^ 2 = 1 + |z.im| ^ 2 := by rw [sq_abs]
    _ ≤ 1 + 2 * |z.im| + |z.im| ^ 2 := by linarith [abs_nonneg z.im]
    _ = (1 + |z.im|) ^ 2 := by ring
    _ ≤ (1 + ‖z‖) ^ 2 := by gcongr

private lemma re_sq_add_im_sq_le_one_add_norm_sq (z : ℂ) :
    z.re ^ 2 + z.im ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    simpa [sq, Complex.normSq_apply] using Complex.normSq_eq_norm_sq z
  exact hsq ▸ pow_le_pow_left₀ (norm_nonneg z) (by linarith) 2

private lemma vertical_bound_le_div_one_add_sq {F : ℂ → ℂ} {σ C : ℝ} {m : ℕ}
    (hC : 0 ≤ C) (hb : ∀ z : ℂ, σ ≤ z.re → ‖F z‖ ≤ C / (1 + ‖z‖) ^ (m + 2)) (y : ℝ) :
    ‖F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y ^ 2)⁻¹ := by
  set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have h1 : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ 2 := by simpa [z] using one_add_im_sq_le_one_add_norm_sq z
  have hsq : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ (m + 2) :=
    h1.trans (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega))
  exact (hb z (by simp [z])).trans
    ((div_le_div_of_nonneg_left hC (by positivity) hsq).trans_eq (div_eq_mul_inv _ _))

private lemma continuous_vertical_line {σ₀ σ : ℝ} (hσ : σ₀ < σ) {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F {z : ℂ | σ₀ < z.re}) :
    Continuous (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
  hdiff.continuousOn.comp_continuous (by fun_prop) fun _ ↦ by simpa using hσ

/-- Under `HasHalfPlaneDecay σ₀ m F`, $F$ is vertically integrable along $\mathrm{Re}(z) = \sigma$
for every $\sigma > \sigma_0$. -/
lemma HasHalfPlaneDecay.verticalIntegrable {σ₀ σ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hσ : σ₀ < σ) : Complex.VerticalIntegrable F σ :=
  let ⟨C, hC, hb⟩ := hF.2 σ hσ
  (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_vertical_line hσ hF.1).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ vertical_bound_le_div_one_add_sq hC hb y)

/-- Under `HasHalfPlaneDecay σ₀ m F`, $z \mapsto e^{z t} F(z)$ is vertically integrable along
$\mathrm{Re}(z) = \sigma$ for every $\sigma > \sigma_0$ and $t \in \mathbb{R}$. -/
lemma HasHalfPlaneDecay.verticalIntegrable_cexp_mul {σ₀ σ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hσ : σ₀ < σ) (t : ℝ) :
    Complex.VerticalIntegrable (fun z : ℂ ↦ Complex.exp (z * t) * F z) σ := by
  obtain ⟨C, hC, hb⟩ := hF.2 σ hσ
  have hcont : Continuous fun y : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) * F ((σ : ℂ) + (y : ℂ) * Complex.I) :=
    (by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)).mul (continuous_vertical_line hσ hF.1)
  refine (integrable_inv_one_add_sq.const_mul (Real.exp (σ * t) * C)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_cexp_vertical, mul_assoc]
  exact mul_le_mul_of_nonneg_left (vertical_bound_le_div_one_add_sq hC hb y) (Real.exp_pos _).le

/-- The Bromwich contour integral along $\mathrm{Re}(z) = \sigma$:
$$\mathcal{B}_\sigma(F)(t) = \frac{1}{2\pi i} \int_{\sigma - i\infty}^{\sigma + i\infty}
  e^{z t} F(z)\,dz.$$ -/
noncomputable def bromwichHalfPlane (σ : ℝ) (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  verticalLineIntegral σ (fun z : ℂ ↦ Complex.exp (z * t) * F z)

/-- The real-part Bromwich contour integral along $\mathrm{Re}(z) = \sigma$. -/
noncomputable def bromwichHalfPlaneReal (σ : ℝ) (F : ℂ → ℂ) (t : ℝ) : ℝ :=
  (bromwichHalfPlane σ F t).re

/-- Definitional unfolding lemma for `bromwichHalfPlane`. -/
lemma bromwichHalfPlane_def (σ : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    bromwichHalfPlane σ F t = verticalLineIntegral σ (fun z : ℂ ↦ Complex.exp (z * t) * F z) :=
  rfl

/-- Definitional unfolding lemma for `bromwichHalfPlaneReal`. -/
lemma bromwichHalfPlaneReal_def (σ : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    bromwichHalfPlaneReal σ F t = (bromwichHalfPlane σ F t).re :=
  rfl

/-- `bromwichHalfPlane` of the zero function is zero. -/
@[simp, grind =]
lemma bromwichHalfPlane_zero (σ t : ℝ) :
    bromwichHalfPlane σ (fun _ ↦ 0) t = 0 := by
  simp [bromwichHalfPlane_def]

/-- `bromwichHalfPlane` commutes with negation. -/
@[simp]
lemma bromwichHalfPlane_neg (σ : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    bromwichHalfPlane σ (fun z ↦ -F z) t = -bromwichHalfPlane σ F t := by
  simp only [bromwichHalfPlane_def, mul_neg, verticalLineIntegral_neg]

/-- Left scalar multiplication factors out of `bromwichHalfPlane`. -/
@[simp]
lemma bromwichHalfPlane_const_mul (σ : ℝ) (c : ℂ) (F : ℂ → ℂ) (t : ℝ) :
    bromwichHalfPlane σ (fun z ↦ c * F z) t = c * bromwichHalfPlane σ F t := by
  have h : (fun z : ℂ ↦ Complex.exp (z * t) * (c * F z)) =
      fun z : ℂ ↦ c * (Complex.exp (z * t) * F z) := by
    ext z; ring
  rw [bromwichHalfPlane_def, h, verticalLineIntegral_const_mul, ← bromwichHalfPlane_def]

/-- Right scalar multiplication factors out of `bromwichHalfPlane`. -/
@[simp]
lemma bromwichHalfPlane_mul_const (σ : ℝ) (F : ℂ → ℂ) (c : ℂ) (t : ℝ) :
    bromwichHalfPlane σ (fun z ↦ F z * c) t = bromwichHalfPlane σ F t * c := by
  simpa only [mul_comm] using bromwichHalfPlane_const_mul σ c F t

/-- Division by a constant factors out of `bromwichHalfPlane`. -/
@[simp]
lemma bromwichHalfPlane_div_const (σ : ℝ) (F : ℂ → ℂ) (c : ℂ) (t : ℝ) :
    bromwichHalfPlane σ (fun z ↦ F z / c) t = bromwichHalfPlane σ F t / c := by
  simpa only [div_eq_mul_inv] using bromwichHalfPlane_mul_const σ F c⁻¹ t

/-- `bromwichHalfPlane` is additive under vertical integrability. -/
lemma bromwichHalfPlane_add {σ₀ σ : ℝ} {m : ℕ} {F G : ℂ → ℂ} (t : ℝ)
    (hF : HasHalfPlaneDecay σ₀ m F) (hG : HasHalfPlaneDecay σ₀ m G) (hσ : σ₀ < σ) :
    bromwichHalfPlane σ (fun z ↦ F z + G z) t =
      bromwichHalfPlane σ F t + bromwichHalfPlane σ G t := by
  have h : (fun z : ℂ ↦ Complex.exp (z * t) * (F z + G z)) =
      fun z : ℂ ↦ Complex.exp (z * t) * F z + Complex.exp (z * t) * G z := by
    ext z; ring
  rw [bromwichHalfPlane_def, h,
    verticalLineIntegral_add (hF.verticalIntegrable_cexp_mul hσ t)
      (hG.verticalIntegrable_cexp_mul hσ t),
    ← bromwichHalfPlane_def, ← bromwichHalfPlane_def]

/-- `bromwichHalfPlane` respects subtraction under vertical integrability. -/
lemma bromwichHalfPlane_sub {σ₀ σ : ℝ} {m : ℕ} {F G : ℂ → ℂ} (t : ℝ)
    (hF : HasHalfPlaneDecay σ₀ m F) (hG : HasHalfPlaneDecay σ₀ m G) (hσ : σ₀ < σ) :
    bromwichHalfPlane σ (fun z ↦ F z - G z) t =
      bromwichHalfPlane σ F t - bromwichHalfPlane σ G t := by
  simpa only [sub_eq_add_neg, bromwichHalfPlane_neg] using
    bromwichHalfPlane_add t hF hG.neg hσ

/-- Congruence along the vertical line $\mathrm{Re}(z) = \sigma$. -/
lemma bromwichHalfPlane_congr {σ : ℝ} {F G : ℂ → ℂ} (t : ℝ)
    (h : ∀ y : ℝ, F ((σ : ℂ) + (y : ℂ) * Complex.I) = G ((σ : ℂ) + (y : ℂ) * Complex.I)) :
    bromwichHalfPlane σ F t = bromwichHalfPlane σ G t := by
  refine verticalLineIntegral_congr fun y ↦ ?_
  rw [h y]

/-- `bromwichHalfPlaneReal` of the zero function is zero. -/
@[simp, grind =]
lemma bromwichHalfPlaneReal_zero (σ t : ℝ) :
    bromwichHalfPlaneReal σ (fun _ ↦ 0) t = 0 := by
  simp [bromwichHalfPlaneReal_def]

/-- `bromwichHalfPlaneReal` commutes with negation. -/
@[simp]
lemma bromwichHalfPlaneReal_neg (σ : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    bromwichHalfPlaneReal σ (fun z ↦ -F z) t = -bromwichHalfPlaneReal σ F t := by
  simp [bromwichHalfPlaneReal_def]

/-- Real scalar multiplication factors out of `bromwichHalfPlaneReal`. -/
@[simp]
lemma bromwichHalfPlaneReal_ofReal_mul (σ : ℝ) (c : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    bromwichHalfPlaneReal σ (fun z ↦ (c : ℂ) * F z) t = c * bromwichHalfPlaneReal σ F t := by
  simp [bromwichHalfPlaneReal_def]

/-- `bromwichHalfPlaneReal` is additive under vertical integrability. -/
lemma bromwichHalfPlaneReal_add {σ₀ σ : ℝ} {m : ℕ} {F G : ℂ → ℂ} (t : ℝ)
    (hF : HasHalfPlaneDecay σ₀ m F) (hG : HasHalfPlaneDecay σ₀ m G) (hσ : σ₀ < σ) :
    bromwichHalfPlaneReal σ (fun z ↦ F z + G z) t =
      bromwichHalfPlaneReal σ F t + bromwichHalfPlaneReal σ G t := by
  simp [bromwichHalfPlaneReal_def, bromwichHalfPlane_add t hF hG hσ]

/-- `bromwichHalfPlaneReal` respects subtraction under vertical integrability. -/
lemma bromwichHalfPlaneReal_sub {σ₀ σ : ℝ} {m : ℕ} {F G : ℂ → ℂ} (t : ℝ)
    (hF : HasHalfPlaneDecay σ₀ m F) (hG : HasHalfPlaneDecay σ₀ m G) (hσ : σ₀ < σ) :
    bromwichHalfPlaneReal σ (fun z ↦ F z - G z) t =
      bromwichHalfPlaneReal σ F t - bromwichHalfPlaneReal σ G t := by
  simp [bromwichHalfPlaneReal_def, bromwichHalfPlane_sub t hF hG hσ]

/-- **Cauchy contour line-shift invariance (`σ₁ ≤ σ₂`)**: if `HasHalfPlaneDecay σ₀ 0 F` and
$\sigma_0 < \sigma_1 \le \sigma_2$, then the Bromwich integral along $\mathrm{Re}(z) = \sigma_1$
equals that along $\mathrm{Re}(z) = \sigma_2$. -/
theorem bromwichHalfPlane_eq_of_le {σ₀ σ₁ σ₂ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ₁ : σ₀ < σ₁) (hle : σ₁ ≤ σ₂) (t : ℝ) :
    bromwichHalfPlane σ₁ F t = bromwichHalfPlane σ₂ F t := by
  rcases hle.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨C, hC, hb⟩ := hF.2 σ₁ hσ₁
  let g : ℂ → ℂ := fun z ↦ Complex.exp (z * t) * F z
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | σ₀ < z.re} :=
    ((differentiable_id.mul_const (t : ℂ)).cexp.differentiableOn).mul hF.1
  have hint1 : Integrable (fun y : ℝ ↦ g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) volume :=
    hF.verticalIntegrable_cexp_mul hσ₁ t
  have hint2 : Integrable (fun y : ℝ ↦ g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) volume :=
    hF.verticalIntegrable_cexp_mul (hσ₁.trans hlt) t
  have ht1 : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id
  have ht2 : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have hdiff_tend : Tendsto (fun R : ℝ ↦
      (∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
        ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    let M : ℝ := max (Real.exp (σ₁ * t)) (Real.exp (σ₂ * t))
    have hM : 0 ≤ M := le_trans (Real.exp_pos _).le (le_max_left _ _)
    have htend0 :
        Tendsto (fun R : ℝ ↦ 2 * (M * C * (σ₂ - σ₁)) * ((1 + R) ^ 2)⁻¹) atTop (𝓝 0) := by
      have hpow : Tendsto (fun R : ℝ ↦ ((1 + R) ^ 2)⁻¹) atTop (𝓝 0) :=
        Tendsto.inv_tendsto_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_atTop_add_const_left atTop 1 tendsto_id))
      simpa using hpow.const_mul (2 * (M * C * (σ₂ - σ₁)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [sub_zero]
    let z : ℂ := (σ₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    let w : ℂ := (σ₂ : ℂ) + (R : ℂ) * Complex.I
    have hz_re : z.re = σ₁ := by simp [z]
    have hz_im : z.im = -R := by simp [z]
    have hw_re : w.re = σ₂ := by simp [w]
    have hw_im : w.im = R := by simp [w]
    have hrect_sub : uIcc z.re w.re ×ℂ uIcc z.im w.im ⊆ {ζ : ℂ | σ₀ < ζ.re} := by
      intro ζ hζ
      have hmem : ζ.re ∈ uIcc σ₁ σ₂ := by simpa [hz_re, hw_re] using hζ.1
      rw [uIcc_of_le hle] at hmem
      exact hσ₁.trans_le hmem.1
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w
      (hg_diff.mono hrect_sub)
    rw [hz_re, hz_im, hw_re, hw_im] at hrect
    have hid_eq : Complex.I *
        ((∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * Complex.I)) -
          ∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) := by
      simp only [smul_eq_mul] at hrect
      linear_combination hrect
    have hnorm_eq : ‖(∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
        ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ =
        ‖(∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * Complex.I)) -
          ∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ := by
      calc _ = ‖Complex.I‖ * ‖(∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
              ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ := by simp
        _ = ‖Complex.I * ((∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
              ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I))‖ := (norm_mul _ _).symm
        _ = _ := by rw [hid_eq]
    have hhoriz : ∀ s : ℝ, |s| = R →
        ‖∫ x in σ₁..σ₂, g ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤
          (M * C * (σ₂ - σ₁)) * ((1 + R) ^ 2)⁻¹ := by
      intro s hs
      have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := σ₂)
        (f := fun x : ℝ ↦ g ((x : ℂ) + (s : ℂ) * Complex.I))
        (C := (M * C) * ((1 + R) ^ 2)⁻¹) fun x hx ↦ by
        rw [uIoc_of_le hle] at hx
        set ζ : ℂ := (x : ℂ) + (s : ℂ) * Complex.I
        have hζ_re : ζ.re = x := by simp [ζ]
        have hζ_im : ζ.im = s := by simp [ζ]
        have hexp_le : ‖Complex.exp (ζ * t)‖ ≤ M := by
          rw [Complex.norm_exp, Complex.re_mul_ofReal, hζ_re]
          rcases le_or_gt 0 t with ht | ht
          · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.2 ht)).trans
              (le_max_right _ _)
          · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hx.1.le ht.le)).trans
              (le_max_left _ _)
        have hR_le : 1 + R ≤ 1 + ‖ζ‖ := by
          have : R ≤ ‖ζ‖ := by rw [← hs, ← hζ_im]; exact Complex.abs_im_le_norm ζ
          linarith
        have hF_le : ‖F ζ‖ ≤ C * ((1 + R) ^ 2)⁻¹ := by
          refine (hb ζ (hζ_re ▸ hx.1.le)).trans ?_
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hR_le 2)
        change ‖Complex.exp (ζ * t) * F ζ‖ ≤ _
        rw [norm_mul, mul_assoc]
        exact mul_le_mul hexp_le hF_le (norm_nonneg _) hM
      refine hconst.trans_eq ?_
      rw [abs_of_pos (sub_pos.mpr hlt)]
      ring
    rw [hnorm_eq]
    calc _ ≤ ‖∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * Complex.I)‖ +
            ‖∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ (M * C * (σ₂ - σ₁)) * ((1 + R) ^ 2)⁻¹ +
            (M * C * (σ₂ - σ₁)) * ((1 + R) ^ 2)⁻¹ :=
          add_le_add (hhoriz R (abs_of_pos hR)) (hhoriz (-R) (by rw [abs_neg, abs_of_pos hR]))
      _ = 2 * (M * C * (σ₂ - σ₁)) * ((1 + R) ^ 2)⁻¹ := by ring
  have heq_int : ∫ y : ℝ, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I) :=
    sub_eq_zero.mp (tendsto_nhds_unique (ht2.sub ht1) hdiff_tend)
  simp only [bromwichHalfPlane_def, verticalLineIntegral_def]
  rw [heq_int]

/-- Abscissa invariance of `bromwichHalfPlane`: for `HasHalfPlaneDecay σ₀ 0 F`, the Bromwich
integral is independent of the line $\mathrm{Re}(z) = \sigma > \sigma_0$. -/
theorem bromwichHalfPlane_abscissa_eq {σ₀ σ₁ σ₂ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ₁ : σ₀ < σ₁) (hσ₂ : σ₀ < σ₂) (t : ℝ) :
    bromwichHalfPlane σ₁ F t = bromwichHalfPlane σ₂ F t := by
  rcases le_total σ₁ σ₂ with hle | hle
  · exact bromwichHalfPlane_eq_of_le hF hσ₁ hle t
  · exact (bromwichHalfPlane_eq_of_le hF hσ₂ hle t).symm

/-- Quantitative exponential bound on `bromwichHalfPlane`: if `HasHalfPlaneDecay σ₀ 0 F` and
$\|F(z)\| \le C (1 + \|z\|)^{-2}$ on $\mathrm{Re}(z) \ge \sigma_1 > \sigma_0$, then for every
$\sigma > \sigma_0$ and $t \in \mathbb{R}$,
$$\|\mathcal{B}_\sigma(F)(t)\| \le \frac{C}{2} e^{\sigma_1 t}.$$ -/
theorem norm_bromwichHalfPlane_le {σ₀ σ σ₁ C : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) (hσ₁ : σ₀ < σ₁)
    (hC : 0 ≤ C) (hb : ∀ z : ℂ, σ₁ ≤ z.re → ‖F z‖ ≤ C / (1 + ‖z‖) ^ 2) (t : ℝ) :
    ‖bromwichHalfPlane σ F t‖ ≤ (C / 2) * Real.exp (σ₁ * t) := by
  rw [bromwichHalfPlane_abscissa_eq hF hσ hσ₁ t, bromwichHalfPlane_def, verticalLineIntegral_def,
    norm_mul]
  have hpi : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hint_norm : ‖∫ y : ℝ, Complex.exp (((σ₁ : ℂ) + (y : ℂ) * Complex.I) * t) *
        F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp (σ₁ * t) * C * Real.pi := by
    have hdom : Integrable (fun y : ℝ ↦ (Real.exp (σ₁ * t) * C) * (1 + y ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    calc ‖∫ y : ℝ, Complex.exp (((σ₁ : ℂ) + (y : ℂ) * Complex.I) * t) *
            F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ∫ y : ℝ, (Real.exp (σ₁ * t) * C) * (1 + y ^ 2)⁻¹ := by
          refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun y ↦ ?_)
          rw [norm_mul, norm_cexp_vertical, mul_assoc]
          exact mul_le_mul_of_nonneg_left (vertical_bound_le_div_one_add_sq hC hb y)
            (Real.exp_pos _).le
      _ = Real.exp (σ₁ * t) * C * Real.pi := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
  rw [hpi]
  calc (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, Complex.exp (((σ₁ : ℂ) + (y : ℂ) * Complex.I) * t) *
          F ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (σ₁ * t) * C * Real.pi) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = (C / 2) * Real.exp (σ₁ * t) := by field_simp [Real.pi_ne_zero]

/-- Exponential growth bound `‖bromwichHalfPlane σ F t‖ ≤ C * Real.exp (σ * t)` for fixed
$\sigma > \sigma_0$. -/
lemma exists_norm_bromwichHalfPlane_le_mul_exp {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖bromwichHalfPlane σ F t‖ ≤ C * Real.exp (σ * t) :=
  let ⟨C, hC, hb⟩ := hF.2 σ hσ
  ⟨C / 2, by positivity, fun t ↦ norm_bromwichHalfPlane_le hF hσ hσ hC hb t⟩

/-- **Causal vanishing**: under `HasHalfPlaneDecay σ₀ 0 F` and $\sigma > \sigma_0$,
`bromwichHalfPlane σ F t = 0` for all $t \le 0$. -/
theorem bromwichHalfPlane_eq_zero_of_nonpos {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) {t : ℝ} (ht : t ≤ 0) :
    bromwichHalfPlane σ F t = 0 := by
  let σ₁ : ℝ := max (σ₀ + 1) 1
  have hσ₁ : σ₀ < σ₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨C, hC, hb⟩ := hF.2 σ₁ hσ₁
  suffices hzero : ‖bromwichHalfPlane σ F t‖ ≤ 0 from norm_le_zero_iff.mp hzero
  have htend : Tendsto (fun S : ℝ ↦ C / (2 * S)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
      (tendsto_inv_atTop_zero.const_mul (C / 2))
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop σ₁] with S hS
  have hS_pos : 0 < S := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hS
  rw [bromwichHalfPlane_abscissa_eq hF hσ (hσ₁.trans_le hS) t, bromwichHalfPlane_def,
    verticalLineIntegral_def, norm_mul]
  have hpi : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hdom : Integrable (fun y : ℝ ↦ (C / S ^ 2) * (1 + (S⁻¹ * y) ^ 2)⁻¹) volume :=
    (integrable_inv_one_add_mul_sq (inv_ne_zero hS_pos.ne')).const_mul _
  have hint_le : ‖∫ y : ℝ, Complex.exp (((S : ℂ) + (y : ℂ) * Complex.I) * t) *
        F ((S : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.pi / S := by
    calc ‖∫ y : ℝ, Complex.exp (((S : ℂ) + (y : ℂ) * Complex.I) * t) *
            F ((S : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ∫ y : ℝ, (C / S ^ 2) * (1 + (S⁻¹ * y) ^ 2)⁻¹ := by
          refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun y ↦ ?_)
          set z : ℂ := (S : ℂ) + (y : ℂ) * Complex.I
          have hexp_le : ‖Complex.exp (z * t)‖ ≤ 1 := by
            rw [norm_cexp_vertical]
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hS_pos.le ht)
          have hF_le : ‖F z‖ ≤ (C / S ^ 2) * (1 + (S⁻¹ * y) ^ 2)⁻¹ := by
            have h1 : S ^ 2 + y ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
              simpa [z] using re_sq_add_im_sq_le_one_add_norm_sq z
            have h2 : 0 < S ^ 2 + y ^ 2 := by positivity
            rw [show (C / S ^ 2) * (1 + (S⁻¹ * y) ^ 2)⁻¹ = C / (S ^ 2 + y ^ 2) by
              have hne : S ^ 2 + y ^ 2 ≠ 0 := h2.ne'; field_simp [hS_pos.ne', hne]]
            exact (hb z (by simpa [z] using hS)).trans (div_le_div_of_nonneg_left hC h2 h1)
          rw [norm_mul]
          exact (mul_le_mul hexp_le hF_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = C * Real.pi / S := by
          rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hS_pos)]
          field_simp [hS_pos.ne']
  rw [hpi]
  calc (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, Complex.exp (((S : ℂ) + (y : ℂ) * Complex.I) * t) *
          F ((S : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * (C * Real.pi / S) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C / (2 * S) := by field_simp [Real.pi_ne_zero]

/-- Continuity of `bromwichHalfPlane σ F` on $\mathbb{R}$ when `HasHalfPlaneDecay σ₀ 0 F`
and $\sigma > \sigma_0$. -/
theorem continuous_bromwichHalfPlane {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) :
    Continuous (bromwichHalfPlane σ F) := by
  obtain ⟨C, hC, hb⟩ := hF.2 σ hσ
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have hcont_at : ContinuousAt (fun t : ℝ ↦ ∫ y : ℝ,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
        F ((σ : ℂ) + (y : ℂ) * Complex.I)) t₀ := by
    refine continuousAt_of_dominated (bound := fun y : ℝ ↦
        (Real.exp (|σ| * (|t₀| + 1)) * C) * (1 + y ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall fun y ↦ by fun_prop)
    · filter_upwards with t
      exact (hF.verticalIntegrable_cexp_mul hσ t).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
      refine Eventually.of_forall fun y ↦ ?_
      have htb : |t| ≤ |t₀| + 1 := by
        have hd : |t - t₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t t₀]
      have hexp : ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)‖ ≤
          Real.exp (|σ| * (|t₀| + 1)) := by
        rw [norm_cexp_vertical]
        exact Real.exp_le_exp.mpr ((le_abs_self (σ * t)).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left htb (abs_nonneg σ)))
      rw [norm_mul, mul_assoc]
      exact mul_le_mul hexp (vertical_bound_le_div_one_add_sq hC hb y) (norm_nonneg _)
        (Real.exp_pos _).le
  have heq : bromwichHalfPlane σ F = fun t : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
        F ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    ext t; simp [bromwichHalfPlane_def, verticalLineIntegral_def]
  exact heq ▸ hcont_at.const_mul (1 / (2 * (Real.pi : ℂ)))

/-- Right-hand vanishing at $0$: `bromwichHalfPlane σ F t → 0` as $t \to 0^+$. -/
theorem tendsto_bromwichHalfPlane_nhdsWithin_zero {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) :
    Tendsto (bromwichHalfPlane σ F) (𝓝[>] 0) (𝓝 0) :=
  bromwichHalfPlane_eq_zero_of_nonpos hF hσ le_rfl ▸
    (continuous_bromwichHalfPlane hF hσ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Time derivative under the Bromwich integral: if `HasHalfPlaneDecay σ₀ 1 F` and
$\sigma > \sigma_0$, then `bromwichHalfPlane σ F` is differentiable at every $t \in \mathbb{R}$
with derivative `bromwichHalfPlane σ (fun z ↦ z * F z) t`. -/
theorem hasDerivAt_bromwichHalfPlane {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 1 F) (hσ : σ₀ < σ) (t : ℝ) :
    HasDerivAt (bromwichHalfPlane σ F) (bromwichHalfPlane σ (fun z : ℂ ↦ z * F z) t) t := by
  have hF0 : HasHalfPlaneDecay σ₀ 0 F := hF.mono_order (Nat.zero_le 1)
  have hzF : HasHalfPlaneDecay σ₀ 0 (fun z : ℂ ↦ z * F z) := hF.mul_id
  obtain ⟨C, hC, hb⟩ := hzF.2 σ hσ
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (F := fun (s y : ℝ) ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * s) * F ((σ : ℂ) + (y : ℂ) * Complex.I))
    (F' := fun (s y : ℝ) ↦
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * s) *
        (((σ : ℂ) + (y : ℂ) * Complex.I) * F ((σ : ℂ) + (y : ℂ) * Complex.I)))
    (bound := fun y : ℝ ↦ (Real.exp (|σ| * (|t| + 1)) * C) * (1 + y ^ 2)⁻¹)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s ↦ (hF0.verticalIntegrable_cexp_mul hσ s).aestronglyMeasurable)
    (hF0.verticalIntegrable_cexp_mul hσ t)
    (hzF.verticalIntegrable_cexp_mul hσ t).aestronglyMeasurable
    (Eventually.of_forall fun y s hs ↦ ?_)
    (integrable_inv_one_add_sq.const_mul _)
    (Eventually.of_forall fun y s _ ↦ ?_)
  · have heq : bromwichHalfPlane σ F = fun s : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * s) *
          F ((σ : ℂ) + (y : ℂ) * Complex.I) := by
      ext s; simp [bromwichHalfPlane_def, verticalLineIntegral_def]
    have heq' : bromwichHalfPlane σ (fun z : ℂ ↦ z * F z) t =
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) *
            (((σ : ℂ) + (y : ℂ) * Complex.I) * F ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
      simp [bromwichHalfPlane_def, verticalLineIntegral_def]
    rw [heq, heq']
    convert hdiff.2.const_mul (1 / (2 * (Real.pi : ℂ)))
  · have hsb : |s| ≤ |t| + 1 := by
      have hd : |s - t| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
      linarith [abs_sub_abs_le_abs_sub s t]
    have hexp : ‖Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * s)‖ ≤
        Real.exp (|σ| * (|t| + 1)) := by
      rw [norm_cexp_vertical]
      exact Real.exp_le_exp.mpr ((le_abs_self (σ * s)).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsb (abs_nonneg σ)))
    rw [norm_mul, mul_assoc]
    exact mul_le_mul hexp (vertical_bound_le_div_one_add_sq hC hb y) (norm_nonneg _)
      (Real.exp_pos _).le
  · have hlin : HasDerivAt (fun u : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))
        ((σ : ℂ) + (y : ℂ) * Complex.I) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
        ((σ : ℂ) + (y : ℂ) * Complex.I)
    exact (hlin.cexp.mul_const (F ((σ : ℂ) + (y : ℂ) * Complex.I))).congr_deriv (by ring)

/-- **Smoothness in $t$**: if `HasHalfPlaneDecay σ₀ m F` and $\sigma > \sigma_0$, then
`bromwichHalfPlane σ F` is $C^m$ on $\mathbb{R}$, and for every $k \le m$ and $t \in \mathbb{R}$,
`iteratedDeriv k (bromwichHalfPlane σ F) t = bromwichHalfPlane σ (fun z ↦ z ^ k * F z) t`. -/
theorem contDiff_and_iteratedDeriv_bromwichHalfPlane {σ₀ σ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hσ : σ₀ < σ) :
    ContDiff ℝ m (bromwichHalfPlane σ F) ∧
      ∀ k ≤ m, ∀ t : ℝ,
        iteratedDeriv k (bromwichHalfPlane σ F) t =
          bromwichHalfPlane σ (fun z : ℂ ↦ z ^ k * F z) t := by
  induction m generalizing F with
  | zero =>
    refine ⟨contDiff_zero.mpr (continuous_bromwichHalfPlane hF hσ), fun k hk t ↦ ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
  | succ m ih =>
    have hd : ∀ t : ℝ, HasDerivAt (bromwichHalfPlane σ F)
        (bromwichHalfPlane σ (fun z : ℂ ↦ z * F z) t) t :=
      hasDerivAt_bromwichHalfPlane (hF.mono_order (by omega)) hσ
    have hderiv_eq : deriv (bromwichHalfPlane σ F) =
        bromwichHalfPlane σ (fun z : ℂ ↦ z * F z) := funext fun t ↦ (hd t).deriv
    obtain ⟨ih_cd, ih_it⟩ := ih hF.mul_id
    refine ⟨?_, fun k hk t ↦ ?_⟩
    · rw [Nat.cast_succ]
      exact contDiff_succ_iff_deriv.mpr
        ⟨fun t ↦ (hd t).differentiableAt, by simp, by simpa [hderiv_eq] using ih_cd⟩
    · rcases k with _ | k
      · simp
      · rw [iteratedDeriv_succ', hderiv_eq, ih_it k (Nat.le_of_succ_le_succ hk) t]
        exact bromwichHalfPlane_congr t fun y ↦ by ring

/-- `bromwichHalfPlane σ F` is `ContDiff ℝ m` when `HasHalfPlaneDecay σ₀ m F` and
$\sigma > \sigma_0$. -/
theorem contDiff_bromwichHalfPlane {σ₀ σ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hσ : σ₀ < σ) : ContDiff ℝ m (bromwichHalfPlane σ F) :=
  (contDiff_and_iteratedDeriv_bromwichHalfPlane hF hσ).1

/-- `bromwichHalfPlane σ F` is $C^\infty$ on $\mathbb{R}$ when `HasHalfPlaneDecay σ₀ m F` holds for
every $m \in \mathbb{N}$ and $\sigma > \sigma_0$. -/
theorem contDiff_top_bromwichHalfPlane {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : ∀ m : ℕ, HasHalfPlaneDecay σ₀ m F) (hσ : σ₀ < σ) :
    ContDiff ℝ (⊤ : ℕ∞) (bromwichHalfPlane σ F) :=
  contDiff_infty.mpr fun m ↦ contDiff_bromwichHalfPlane (hF m) hσ

/-- $k$-th time derivative of `bromwichHalfPlane σ F`. -/
theorem iteratedDeriv_bromwichHalfPlane {σ₀ σ : ℝ} {m k : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hσ : σ₀ < σ) (hk : k ≤ m) (t : ℝ) :
    iteratedDeriv k (bromwichHalfPlane σ F) t = bromwichHalfPlane σ (fun z : ℂ ↦ z ^ k * F z) t :=
  (contDiff_and_iteratedDeriv_bromwichHalfPlane hF hσ).2 k hk t

/-- Under `HasHalfPlaneDecay σ₀ 0 F` and $\sigma > \sigma_0$, the Laplace integrand
$t \mapsto e^{-z t} \mathcal{B}_\sigma(F)(t)$ is integrable on $[0, \infty)$ for every
$\mathrm{Re}(z) > \sigma_0$. -/
lemma integrableOn_cexp_neg_mul_bromwichHalfPlane {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) {z : ℂ} (hz : σ₀ < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * bromwichHalfPlane σ F t) (Ici 0) := by
  let r' : ℝ := (σ₀ + z.re) / 2
  have hr'0 : σ₀ < r' := by dsimp [r']; linarith
  have hr'z : 0 < z.re - r' := by dsimp [r']; linarith
  obtain ⟨C, hC, hb⟩ := hF.2 r' hr'0
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-z * t) * bromwichHalfPlane σ F t) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z * t)).mul
      (continuous_bromwichHalfPlane hF hσ)
  refine ((integrableOn_Ici_iff_integrableOn_Ioi (hb := by simp)).mpr
    ((exp_neg_integrableOn_Ioi 0 hr'z).const_mul (C / 2))).mono'
    hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ici fun t _ ↦ ?_)
  have hnorm_exp : ‖Complex.exp (-z * t)‖ = Real.exp (-z.re * t) := by
    rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  rw [norm_mul, hnorm_exp]
  calc Real.exp (-z.re * t) * ‖bromwichHalfPlane σ F t‖
      ≤ Real.exp (-z.re * t) * ((C / 2) * Real.exp (r' * t)) :=
        mul_le_mul_of_nonneg_left (norm_bromwichHalfPlane_le hF hσ hr'0 hC hb t) (Real.exp_pos _).le
    _ = (C / 2) * Real.exp (-(z.re - r') * t) := by
        rw [← mul_assoc, mul_comm (Real.exp (-z.re * t)) (C / 2), mul_assoc, ← Real.exp_add]
        congr 2; ring

/-- **Bromwich Laplace Inversion Theorem**: if `HasHalfPlaneDecay σ₀ 0 F` and $\sigma > \sigma_0$,
then for every $z \in \mathbb{C}$ with $\mathrm{Re}(z) > \sigma_0$,
$$\int_0^\infty e^{-z t} \mathcal{B}_\sigma(F)(t)\,dt = F(z).$$ -/
theorem laplace_bromwichHalfPlane_eq {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) {z : ℂ} (hz : σ₀ < z.re) :
    (∫ t in Ici (0 : ℝ), Complex.exp (-z * t) * bromwichHalfPlane σ F t) = F z := by
  let r : ℝ := z.re
  let y₀ : ℝ := z.im
  let r'' : ℝ := (σ₀ + r) / 2
  have hr_gt : σ₀ < r := hz
  have hr''_gt : σ₀ < r'' := by dsimp [r'']; linarith
  have hr''_lt : r'' < r := by dsimp [r'']; linarith
  obtain ⟨C'', hC'', hb''⟩ := hF.2 r'' hr''_gt
  obtain ⟨C, hC, hb⟩ := hF.2 r hr_gt
  let Ψ : ℝ → ℂ := fun ξ ↦ F ((r : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)
  have hΨ_cont : Continuous Ψ :=
    (continuous_vertical_line hr_gt hF.1).comp (continuous_const_mul (2 * Real.pi))
  have hΨ_int : Integrable Ψ volume :=
    ((integrable_inv_one_add_mul_sq Real.two_pi_pos.ne').const_mul C).mono'
      hΨ_cont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦
        vertical_bound_le_div_one_add_sq hC hb (2 * Real.pi * ξ))
  have hinv_eq : ∀ t : ℝ, (𝓕⁻ Ψ) t = Real.exp (-r * t) * bromwichHalfPlane σ F t := by
    intro t
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    have hcomp : (fun ξ : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * ξ * (-t)) * Complex.I) • Ψ ξ) =
        fun ξ : ℝ ↦
          (fun w : ℝ ↦ Complex.exp (↑(w * t) * Complex.I) * F ((r : ℂ) + (w : ℂ) * Complex.I))
            (2 * Real.pi * ξ) := by
      ext ξ; simp only [smul_eq_mul, Ψ]; congr 2; push_cast; ring
    rw [hcomp, Measure.integral_comp_mul_left
        (fun w : ℝ ↦ Complex.exp (↑(w * t) * Complex.I) * F ((r : ℂ) + (w : ℂ) * Complex.I))
        (2 * Real.pi),
      abs_of_pos (inv_pos.mpr Real.two_pi_pos), Complex.real_smul,
      bromwichHalfPlane_abscissa_eq hF hσ hr_gt t, bromwichHalfPlane_def, verticalLineIntegral_def]
    have hcongr : (fun y : ℝ ↦
          Complex.exp (↑(y * t) * Complex.I) * F ((r : ℂ) + (y : ℂ) * Complex.I)) =
        fun y : ℝ ↦ ((Real.exp (-r * t) : ℝ) : ℂ) *
          (Complex.exp (((r : ℂ) + (y : ℂ) * Complex.I) * t) *
            F ((r : ℂ) + (y : ℂ) * Complex.I)) := by
      ext y
      rw [← cexp_neg_ofReal_mul r t, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hcongr, integral_const_mul]
    push_cast; ring
  have hinv_int : Integrable (𝓕⁻ Ψ) volume := by
    let bound : ℝ → ℝ := fun t ↦ if 0 < t then (C'' / 2) * Real.exp (-(r - r'') * t) else 0
    have hbound_int : Integrable bound volume := by
      have h1 : IntegrableOn (fun t : ℝ ↦ (C'' / 2) * Real.exp (-(r - r'') * t)) (Ioi 0) volume :=
        (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hr''_lt)).const_mul (C'' / 2)
      rw [← integrable_indicator_iff measurableSet_Ioi] at h1
      exact h1.congr (Eventually.of_forall fun t ↦ by simp [bound, Set.indicator_apply])
    have hmeas : AEStronglyMeasurable (𝓕⁻ Ψ) volume := by
      rw [show (𝓕⁻ Ψ) = fun t ↦ (Real.exp (-r * t) : ℂ) * bromwichHalfPlane σ F t from
        funext hinv_eq]
      exact ((Complex.continuous_ofReal.comp
          (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-r * t))).mul
        (continuous_bromwichHalfPlane hF hσ)).aestronglyMeasurable
    refine hbound_int.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    rw [hinv_eq t, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [bound]
    split_ifs with ht
    · calc Real.exp (-r * t) * ‖bromwichHalfPlane σ F t‖
          ≤ Real.exp (-r * t) * ((C'' / 2) * Real.exp (r'' * t)) :=
            mul_le_mul_of_nonneg_left (norm_bromwichHalfPlane_le hF hσ hr''_gt hC'' hb'' t)
              (Real.exp_pos _).le
        _ = (C'' / 2) * Real.exp (-(r - r'') * t) := by
            rw [← mul_assoc, mul_comm (Real.exp (-r * t)) (C'' / 2), mul_assoc, ← Real.exp_add]
            congr 2; ring
    · simp only [bromwichHalfPlane_eq_zero_of_nonpos hF hσ (not_lt.mp ht), norm_zero, mul_zero,
        le_rfl]
  have hf_int : Integrable (𝓕 Ψ) volume := by
    rw [show (𝓕 Ψ) = fun t ↦ (𝓕⁻ Ψ) (-t) from
      funext fun t ↦ by rw [Real.fourierInv_eq_fourier_neg, neg_neg]]
    exact hinv_int.comp_neg
  have hrec := congrFun (hΨ_cont.fourier_fourierInv_eq hΨ_int hf_int) (y₀ / (2 * Real.pi))
  have hrhs : Ψ (y₀ / (2 * Real.pi)) = F z := by
    dsimp [Ψ]; congr 1; rw [mul_div_cancel₀ y₀ Real.two_pi_pos.ne']; exact Complex.re_add_im z
  have hlhs : 𝓕 (𝓕⁻ Ψ) (y₀ / (2 * Real.pi)) =
      ∫ t in Ici (0 : ℝ), Complex.exp (-z * t) * bromwichHalfPlane σ F t := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hcongr_full : (fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * t * (y₀ / (2 * Real.pi))) * Complex.I) • (𝓕⁻ Ψ) t) =
        fun t : ℝ ↦ Complex.exp (-z * t) * bromwichHalfPlane σ F t := by
      ext t
      rw [hinv_eq t, smul_eq_mul]
      have hphase : -2 * Real.pi * t * (y₀ / (2 * Real.pi)) = -(y₀ * t) := by
        field_simp [Real.pi_ne_zero]
      rw [hphase, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
      congr 2
      conv_rhs => rw [(Complex.re_add_im z).symm]
      push_cast; ring
    rw [hcongr_full, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    simp [bromwichHalfPlane_eq_zero_of_nonpos hF hσ (not_le.mp ht).le]
  exact hlhs.symm.trans (hrec.trans hrhs)

/-- `laplace_bromwichHalfPlane_eq` over `(0, ∞)`. -/
theorem integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) {z : ℂ} (hz : σ₀ < z.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * bromwichHalfPlane σ F t) = F z := by
  rw [← integral_Ici_eq_integral_Ioi]
  exact laplace_bromwichHalfPlane_eq hF hσ hz

/-- Reality under Schwarz conjugate symmetry: if $F(\overline{z}) = \overline{F(z)}$ on
$\mathrm{Re}(z) > \sigma_0$, then `bromwichHalfPlane σ F t` is purely real for every
$\sigma > \sigma_0$ and $t \in \mathbb{R}$. -/
theorem im_bromwichHalfPlane_eq_zero_of_conj {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hσ : σ₀ < σ) (hconj : ∀ z : ℂ, σ₀ < z.re → F (star z) = star (F z)) (t : ℝ) :
    (bromwichHalfPlane σ F t).im = 0 := by
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) * F ((σ : ℂ) + (y : ℂ) * Complex.I)
  have hneg : ∀ y : ℝ, g (-y) = star (g y) := by
    intro y
    have hre : σ₀ < ((σ : ℂ) + (y : ℂ) * Complex.I).re := by simpa using hσ
    have hstar_z : (σ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
        star ((σ : ℂ) + (y : ℂ) * Complex.I) := by apply Complex.ext <;> simp
    have hstar_exp : Complex.exp (star ((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) =
        star (Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ))) := by
      change Complex.exp (starRingEnd ℂ ((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) =
        starRingEnd ℂ (Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)))
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    simp only [g]
    rw [hstar_z, hconj _ hre, hstar_exp, ← star_mul, mul_comm]
  have hint_eq : ∫ y : ℝ, g y = star (∫ y : ℝ, g y) := by
    calc ∫ y : ℝ, g y = ∫ y : ℝ, g (-y) := (integral_neg_eq_self g volume).symm
      _ = ∫ y : ℝ, star (g y) := by simp_rw [hneg]
      _ = star (∫ y : ℝ, g y) := by
          change ∫ y : ℝ, starRingEnd ℂ (g y) = starRingEnd ℂ (∫ y : ℝ, g y); exact integral_conj
  have hconj_b : star (bromwichHalfPlane σ F t) = bromwichHalfPlane σ F t := by
    rw [bromwichHalfPlane_def, verticalLineIntegral_def]
    change starRingEnd ℂ ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, g y) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, g y
    rw [map_mul, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
    rw [show starRingEnd ℂ (∫ y : ℝ, g y) = ∫ y : ℝ, g y from hint_eq.symm]
  have h := congrArg Complex.im hconj_b
  change (starRingEnd ℂ (bromwichHalfPlane σ F t)).im = (bromwichHalfPlane σ F t).im at h
  simp only [Complex.conj_im] at h
  linarith

/-- Complex embedding of `bromwichHalfPlaneReal` under Schwarz conjugate symmetry. -/
lemma ofReal_bromwichHalfPlaneReal_eq {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hσ : σ₀ < σ) (hconj : ∀ z : ℂ, σ₀ < z.re → F (star z) = star (F z)) (t : ℝ) :
    ((bromwichHalfPlaneReal σ F t : ℝ) : ℂ) = bromwichHalfPlane σ F t := by
  apply Complex.ext
  · simp [bromwichHalfPlaneReal_def]
  · simp [im_bromwichHalfPlane_eq_zero_of_conj hσ hconj t]

/-- Causal vanishing of `bromwichHalfPlaneReal`: zero for $t \le 0$. -/
theorem bromwichHalfPlaneReal_eq_zero_of_nonpos {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) {t : ℝ} (ht : t ≤ 0) :
    bromwichHalfPlaneReal σ F t = 0 := by
  rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_eq_zero_of_nonpos hF hσ ht, Complex.zero_re]

/-- Continuity of `bromwichHalfPlaneReal σ F` on $\mathbb{R}$. -/
theorem continuous_bromwichHalfPlaneReal {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) : Continuous (bromwichHalfPlaneReal σ F) :=
  Complex.continuous_re.comp (continuous_bromwichHalfPlane hF hσ)

/-- Right-hand vanishing of `bromwichHalfPlaneReal` at $0$. -/
theorem tendsto_bromwichHalfPlaneReal_nhdsWithin_zero {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) :
    Tendsto (bromwichHalfPlaneReal σ F) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (bromwichHalfPlaneReal σ F) (𝓝[>] 0) (𝓝 (bromwichHalfPlaneReal σ F 0)) :=
    (continuous_bromwichHalfPlaneReal hF hσ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rwa [bromwichHalfPlaneReal_eq_zero_of_nonpos hF hσ le_rfl] at hlim

/-- $C^m$ regularity of `bromwichHalfPlaneReal σ F` on $\mathbb{R}$. -/
theorem contDiff_bromwichHalfPlaneReal {σ₀ σ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hσ : σ₀ < σ) : ContDiff ℝ m (bromwichHalfPlaneReal σ F) :=
  Complex.reCLM.contDiff.comp (contDiff_bromwichHalfPlane hF hσ)

/-- $C^\infty$ regularity of `bromwichHalfPlaneReal σ F` on $\mathbb{R}$. -/
theorem contDiff_top_bromwichHalfPlaneReal {σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : ∀ m : ℕ, HasHalfPlaneDecay σ₀ m F) (hσ : σ₀ < σ) :
    ContDiff ℝ (⊤ : ℕ∞) (bromwichHalfPlaneReal σ F) :=
  Complex.reCLM.contDiff.comp (contDiff_top_bromwichHalfPlane hF hσ)

/-- Iterated derivative of `bromwichHalfPlaneReal σ F`. -/
theorem iteratedDeriv_bromwichHalfPlaneReal {σ₀ σ : ℝ} {m k : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) (hσ : σ₀ < σ) (hk : k ≤ m) (t : ℝ) :
    iteratedDeriv k (bromwichHalfPlaneReal σ F) t =
      bromwichHalfPlaneReal σ (fun z : ℂ ↦ z ^ k * F z) t := by
  have hcd : ContDiffAt ℝ m (bromwichHalfPlane σ F) t :=
    (contDiff_bromwichHalfPlane hF hσ).contDiffAt
  have hcomp : bromwichHalfPlaneReal σ F = Complex.reCLM ∘ bromwichHalfPlane σ F := rfl
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv,
    Complex.reCLM.iteratedFDeriv_comp_left hcd (by exact_mod_cast hk),
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ← iteratedDeriv_eq_iteratedFDeriv]
  simpa only [Complex.reCLM_apply, bromwichHalfPlaneReal_def] using
    congrArg Complex.re (iteratedDeriv_bromwichHalfPlane hF hσ hk t)

/-- Real Laplace integrability of `bromwichHalfPlaneReal σ F` against $e^{-r t}$ for
$r > \sigma_0$. -/
lemma integrableOn_exp_neg_mul_bromwichHalfPlaneReal {σ₀ σ r : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) (hr : σ₀ < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * bromwichHalfPlaneReal σ F t) (Ioi 0) := by
  have hc := (integrableOn_cexp_neg_mul_bromwichHalfPlane hF hσ (z := (r : ℂ))
    (by simpa using hr)).mono_set Ioi_subset_Ici_self
  refine (Complex.reCLM.integrableOn_comp hc).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [cexp_neg_ofReal_mul r t, Complex.re_ofReal_mul, bromwichHalfPlaneReal_def]

/-- **Real Bromwich Laplace Inversion**: under `HasHalfPlaneDecay σ₀ 0 F`, for every
$\sigma > \sigma_0$ and $r > \sigma_0$,
$$\int_0^\infty e^{-r t} \mathcal{B}_\sigma^{\mathbb{R}}(F)(t)\,dt = \mathrm{Re}(F(r)).$$ -/
theorem integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq {σ₀ σ r : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) (hr : σ₀ < r) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * bromwichHalfPlaneReal σ F t) = (F r).re := by
  have hc := integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hF hσ (z := (r : ℂ)) (by simpa using hr)
  have hre := congrArg Complex.re hc
  have hint := (integrableOn_cexp_neg_mul_bromwichHalfPlane hF hσ (z := (r : ℂ))
    (by simpa using hr)).mono_set Ioi_subset_Ici_self
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm] at hre
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hre
  rw [cexp_neg_ofReal_mul r t, Complex.re_ofReal_mul, bromwichHalfPlaneReal_def]

end BromwichHalfPlane
