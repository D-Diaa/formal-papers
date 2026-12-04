module
public import PaperLib.NumberTheory.ModularForms.QuasiModular
public import PaperLib.NumberTheory.ModularForms.EisensteinBasis
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Basic
/-!
# Classical Jacobi Thetanullwerte, Fourth-Power Slash Laws, and Fourier Bounds

Classical Jacobi Thetanullwerte $\Theta_{00}, \Theta_{01}, \Theta_{10}$ on $\mathbb{H}$, slash laws,
$\Theta_{01}^4 + \Theta_{10}^4 = \Theta_{00}^4$, $(\Theta_{00}^4 \Theta_{01}^4 \Theta_{10}^4)^2 =
256\,\Delta$, and Fourier polynomial growth bounds.

## Main declarations
- `thetaNull00`, `thetaNull01`, `thetaNull10`, `thetaNull01_pow_four_add_thetaNull10_pow_four`,
  `thetaNull_pow_four_prod_sq_eq_discriminant`, `abs_coeff_mul_le_of_poly_bound`.
-/
public noncomputable section
open Complex Real Filter Asymptotics UpperHalfPlane Matrix.SpecialLinearGroup ModularGroup
open Function.Periodic EisensteinSeries SlashAction
open scoped MatrixGroups ModularForm Topology Manifold ArithmeticFunction.sigma
namespace ModularForm
/-! ### 1. Classical Jacobi Thetanullwerte and Holomorphicity -/
/-- The classical Jacobi Thetanullwert $\Theta_{00}(z) = \theta(0, z)$. -/
def thetaNull00 (z : ℍ) : ℂ := jacobiTheta₂ 0 (z : ℂ)
/-- Explicit defining formula for `ModularForm.thetaNull00`. -/
theorem thetaNull00_def (z : ℍ) : thetaNull00 z = jacobiTheta₂ 0 (z : ℂ) := by rw [thetaNull00]
/-- The classical Jacobi Thetanullwert $\Theta_{01}(z) = \theta(1/2, z)$. -/
def thetaNull01 (z : ℍ) : ℂ := jacobiTheta₂ (1 / 2 : ℂ) (z : ℂ)
/-- Explicit defining formula for `ModularForm.thetaNull01`. -/
theorem thetaNull01_def (z : ℍ) : thetaNull01 z = jacobiTheta₂ (1 / 2 : ℂ) (z : ℂ) := by
  rw [thetaNull01]
/-- The classical Jacobi Thetanullwert $\Theta_{10}(z) = e^{\pi i z / 4} \theta(z / 2, z)$. -/
def thetaNull10 (z : ℍ) : ℂ :=
  cexp (π * Complex.I * (z : ℂ) / 4) * jacobiTheta₂ ((z : ℂ) / 2) (z : ℂ)
/-- Explicit defining formula for `ModularForm.thetaNull10`. -/
theorem thetaNull10_def (z : ℍ) :
    thetaNull10 z = cexp (π * Complex.I * (z : ℂ) / 4) * jacobiTheta₂ ((z : ℂ) / 2) (z : ℂ) := by
  rw [thetaNull10]
/-- Lattice series representation $\Theta_{00}(z) = \sum_{n \in \mathbb{Z}} e^{\pi i n^2 z}$. -/
theorem hasSum_thetaNull00 (z : ℍ) :
    HasSum (fun n : ℤ ↦ cexp (π * Complex.I * (n : ℂ) ^ 2 * (z : ℂ))) (thetaNull00 z) := by
  simpa [thetaNull00, jacobiTheta₂_term] using hasSum_jacobiTheta₂_term 0 z.2
private lemma thetaNull00_eq_tsum (z : ℍ) :
    thetaNull00 z = ∑' n : ℤ, cexp (π * Complex.I * (n : ℂ) ^ 2 * (z : ℂ)) :=
  (hasSum_thetaNull00 z).tsum_eq.symm
private lemma cexp_pi_mul_I_mul_int (n : ℤ) :
    cexp (2 * π * Complex.I * (n : ℂ) * (1 / 2 : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show (2 : ℂ) * π * Complex.I * (n : ℂ) * (1 / 2 : ℂ) = (n : ℂ) * (π * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
/-- Lattice series $\Theta_{01}(z) = \sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i n^2 z}$. -/
theorem hasSum_thetaNull01 (z : ℍ) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * cexp (π * Complex.I * (n : ℂ) ^ 2 * (z : ℂ)))
      (thetaNull01 z) := by
  refine (hasSum_jacobiTheta₂_term (1 / 2 : ℂ) z.2).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term, Complex.exp_add, cexp_pi_mul_I_mul_int]
private lemma thetaNull01_eq_tsum (z : ℍ) :
    thetaNull01 z = ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * Complex.I * (n : ℂ) ^ 2 * (z : ℂ)) :=
  (hasSum_thetaNull01 z).tsum_eq.symm
/-- Lattice series $\Theta_{10}(z) = \sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 z}$. -/
theorem hasSum_thetaNull10 (z : ℍ) :
    HasSum (fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ)))
      (thetaNull10 z) := by
  refine ((hasSum_jacobiTheta₂_term ((z : ℂ) / 2) z.2).mul_left
    (cexp (π * Complex.I * (z : ℂ) / 4))).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]; congr 1; ring
private lemma thetaNull10_eq_tsum (z : ℍ) :
    thetaNull10 z = ∑' n : ℤ, cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ)) :=
  (hasSum_thetaNull10 z).tsum_eq.symm
private lemma differentiableAt_thetaNull10_complex {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (fun s ↦ cexp (π * Complex.I * s / 4) * jacobiTheta₂ (s / 2) s) w := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ cexp (π * Complex.I * s / 4)) w := by fun_prop
  have hpair : DifferentiableAt ℂ (fun s : ℂ ↦ (s / 2, s)) w :=
    (differentiableAt_id.div_const (2 : ℂ)).prodMk differentiableAt_id
  have h2 : DifferentiableAt ℂ ((fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2) ∘
      fun s : ℂ ↦ (s / 2, s)) w :=
    DifferentiableAt.comp w (hasFDerivAt_jacobiTheta₂ (w / 2) hw).differentiableAt hpair
  exact h1.mul h2
/-- The complex-plane lift `thetaNull00 ∘ ofComplex` is holomorphic on `{w : ℂ | 0 < w.im}`. -/
theorem differentiableOn_thetaNull00_comp_ofComplex :
    DifferentiableOn ℂ (thetaNull00 ∘ ofComplex) {w : ℂ | 0 < w.im} := by
  refine DifferentiableOn.congr (f := fun s ↦ jacobiTheta₂ 0 s)
    (fun w hw ↦ (differentiableAt_jacobiTheta₂_snd 0 hw).differentiableWithinAt) fun w hw ↦ ?_
  simp [Function.comp_apply, ofComplex_apply_of_im_pos hw, thetaNull00]
/-- The complex-plane lift `thetaNull01 ∘ ofComplex` is holomorphic on `{w : ℂ | 0 < w.im}`. -/
theorem differentiableOn_thetaNull01_comp_ofComplex :
    DifferentiableOn ℂ (thetaNull01 ∘ ofComplex) {w : ℂ | 0 < w.im} := by
  refine DifferentiableOn.congr (f := fun s ↦ jacobiTheta₂ (1 / 2 : ℂ) s)
    (fun w hw ↦ (differentiableAt_jacobiTheta₂_snd (1 / 2) hw).differentiableWithinAt)
    fun w hw ↦ ?_
  simp [Function.comp_apply, ofComplex_apply_of_im_pos hw, thetaNull01]
/-- The complex-plane lift `thetaNull10 ∘ ofComplex` is holomorphic on `{w : ℂ | 0 < w.im}`. -/
theorem differentiableOn_thetaNull10_comp_ofComplex :
    DifferentiableOn ℂ (thetaNull10 ∘ ofComplex) {w : ℂ | 0 < w.im} := by
  refine DifferentiableOn.congr (f := fun s ↦ cexp (π * Complex.I * s / 4) * jacobiTheta₂ (s / 2) s)
    (fun w hw ↦ (differentiableAt_thetaNull10_complex hw).differentiableWithinAt) fun w hw ↦ ?_
  simp [Function.comp_apply, ofComplex_apply_of_im_pos hw, thetaNull10]
/-- `thetaNull00` is holomorphic on `ℍ`. -/
theorem mdifferentiable_thetaNull00 : MDiff thetaNull00 :=
  UpperHalfPlane.mdifferentiable_iff.mpr differentiableOn_thetaNull00_comp_ofComplex
/-- `thetaNull01` is holomorphic on `ℍ`. -/
theorem mdifferentiable_thetaNull01 : MDiff thetaNull01 :=
  UpperHalfPlane.mdifferentiable_iff.mpr differentiableOn_thetaNull01_comp_ofComplex
/-- `thetaNull10` is holomorphic on `ℍ`. -/
theorem mdifferentiable_thetaNull10 : MDiff thetaNull10 :=
  UpperHalfPlane.mdifferentiable_iff.mpr differentiableOn_thetaNull10_comp_ofComplex
/-! ### 2. Fourth-Power Weight-2 Transformation Laws under `S` and `T` -/
private lemma neg_I_mul_cpow_half_pow_four (z : ℍ) :
    ((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 4 = -((z : ℂ) ^ 2) := by
  have hw : -Complex.I * (z : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) z.ne_zero
  rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul,
    show (4 : ℕ) * (Complex.log (-Complex.I * (z : ℂ)) * (1 / 2 : ℂ)) =
      (2 : ℕ) * Complex.log (-Complex.I * (z : ℂ)) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_log hw]
  ring_nf; rw [Complex.I_sq]; ring
private lemma cexp_pi_mul_I_mul_sq_eq_neg_one_zpow (n : ℤ) :
    cexp (π * Complex.I * (n : ℂ) ^ 2) = (-1 : ℂ) ^ n := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · rw [show (π * Complex.I * (n : ℂ) ^ 2 : ℂ) =
      ((2 * k ^ 2 : ℤ) : ℂ) * (2 * π * Complex.I) by rw [hk]; push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, hk, zpow_mul]; norm_num
  · rw [show (π * Complex.I * (n : ℂ) ^ 2 : ℂ) =
      ((2 * k ^ 2 + 2 * k : ℤ) : ℂ) * (2 * π * Complex.I) + π * Complex.I by
        rw [hk]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I,
      hk, zpow_add₀ (by norm_num), zpow_one, zpow_mul]; norm_num
/-- Under $T : z \mapsto z + 1$, $\Theta_{00}(T \cdot z) = \Theta_{01}(z)$. -/
theorem thetaNull00_T_smul (z : ℍ) : thetaNull00 (T • z) = thetaNull01 z := by
  rw [thetaNull00_eq_tsum, thetaNull01_eq_tsum]; refine tsum_congr fun n ↦ ?_
  rw [modular_T_smul, coe_vadd, show π * Complex.I * (n : ℂ) ^ 2 * ((1 : ℝ) + (z : ℂ)) =
      π * Complex.I * (n : ℂ) ^ 2 + π * Complex.I * (n : ℂ) ^ 2 * (z : ℂ) by push_cast; ring,
    Complex.exp_add, cexp_pi_mul_I_mul_sq_eq_neg_one_zpow]
/-- Under $T : z \mapsto z + 1$, $\Theta_{01}(T \cdot z) = \Theta_{00}(z)$. -/
theorem thetaNull01_T_smul (z : ℍ) : thetaNull01 (T • z) = thetaNull00 z := by
  rw [thetaNull01_eq_tsum, thetaNull00_eq_tsum]; refine tsum_congr fun n ↦ ?_
  rw [modular_T_smul, coe_vadd, show π * Complex.I * (n : ℂ) ^ 2 * ((1 : ℝ) + (z : ℂ)) =
      π * Complex.I * (n : ℂ) ^ 2 + π * Complex.I * (n : ℂ) ^ 2 * (z : ℂ) by push_cast; ring,
    Complex.exp_add, cexp_pi_mul_I_mul_sq_eq_neg_one_zpow, ← mul_assoc,
    ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
private lemma thetaNull10_T_smul_aux (z : ℍ) :
    thetaNull10 (T • z) = cexp (π * Complex.I / 4) * thetaNull10 z := by
  rw [thetaNull10_eq_tsum, thetaNull10_eq_tsum, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
  rw [modular_T_smul, coe_vadd]; obtain ⟨k, hk⟩ : Even (n * (n + 1)) := Int.even_mul_succ_self n
  have hnk : (n : ℂ) ^ 2 + (n : ℂ) = 2 * (k : ℂ) := by
    exact_mod_cast (by linarith [hk] : n ^ 2 + n = 2 * k)
  rw [show π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * ((1 : ℝ) + (z : ℂ)) =
      π * Complex.I / 4 + π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ) +
        (k : ℂ) * (2 * π * Complex.I) by push_cast; linear_combination (π * Complex.I) * hnk,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
/-- Pointwise $S$-transformation $z^{-2} \Theta_{00}(S \cdot z)^4 = -\Theta_{00}(z)^4$. -/
theorem thetaNull00_pow_four_S_smul (z : ℍ) :
    (z : ℂ) ^ (-2 : ℤ) * thetaNull00 (S • z) ^ 4 = -thetaNull00 z ^ 4 := by
  have hfe := jacobiTheta₂_functional_equation 0 (z : ℂ)
  have hS : ((S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by rw [modular_S_smul]; simp [neg_div]
  rw [← hS] at hfe; have h4 := congrArg (· ^ 4) (by simpa [thetaNull00] using hfe :
    thetaNull00 z = 1 / (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * thetaNull00 (S • z))
  rw [mul_pow, div_pow, one_pow, neg_I_mul_cpow_half_pow_four z] at h4
  have hz2 : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 z.ne_zero
  rw [h4, zpow_neg, zpow_two]; field_simp [hz2]
/-- Relation $\Theta_{01}(z) = (-i z)^{-1/2} \Theta_{10}(S \cdot z)$ on $\mathbb{H}$. -/
theorem thetaNull01_eq_mul_thetaNull10_S_smul (z : ℍ) : thetaNull01 z =
      1 / (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * thetaNull10 (S • z) := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2 : ℂ) (z : ℂ)
  have hS : ((S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by rw [modular_S_smul]; simp [neg_div]
  rw [thetaNull01, hfe, ← hS,
    show (1 / 2 : ℂ) / (z : ℂ) = -(((S • z : ℍ) : ℂ) / 2) by rw [hS]; ring,
    jacobiTheta₂_neg_left, show -π * Complex.I * (1 / 2 : ℂ) ^ 2 / (z : ℂ) =
      π * Complex.I * ((S • z : ℍ) : ℂ) / 4 by rw [hS]; ring, mul_assoc]
  rfl
/-- Pointwise $S$-transformation $z^{-2} \Theta_{10}(S \cdot z)^4 = -\Theta_{01}(z)^4$. -/
theorem thetaNull10_pow_four_S_smul (z : ℍ) :
    (z : ℂ) ^ (-2 : ℤ) * thetaNull10 (S • z) ^ 4 = -thetaNull01 z ^ 4 := by
  have h4 := congrArg (· ^ 4) (thetaNull01_eq_mul_thetaNull10_S_smul z)
  rw [mul_pow, div_pow, one_pow, neg_I_mul_cpow_half_pow_four z] at h4
  have hz2 : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 z.ne_zero
  rw [h4, zpow_neg, zpow_two]; field_simp [hz2]
private lemma slash_two_neg_one (f : ℍ → ℂ) : f ∣[(2 : ℤ)] (-1 : SL(2, ℤ)) = f := by
  ext z; rw [SL_slash_apply, show (-1 : SL(2, ℤ)) • z = z by ext; simp,
    show denom (-1 : SL(2, ℤ)) z = -1 by simp [denom]]; norm_num
private lemma S_mul_S_eq_neg_one : S * S = -1 := S_mul_S_eq
/-- Weight-$2$ slash transformation $\Theta_{10}^4 |_2 S = -\Theta_{01}^4$. -/
theorem thetaNull10_pow_four_slash_S :
    (fun z ↦ thetaNull10 z ^ 4) ∣[(2 : ℤ)] S = -(fun z ↦ thetaNull01 z ^ 4) := by
  ext z; rw [SL_slash_apply, denom_S, mul_comm, thetaNull10_pow_four_S_smul, Pi.neg_apply]
/-- Weight-$2$ slash transformation $\Theta_{01}^4 |_2 S = -\Theta_{10}^4$. -/
theorem thetaNull01_pow_four_slash_S :
    (fun z ↦ thetaNull01 z ^ 4) ∣[(2 : ℤ)] S = -(fun z ↦ thetaNull10 z ^ 4) := by
  have h := congrArg (· ∣[(2 : ℤ)] S) thetaNull10_pow_four_slash_S
  rw [← slash_mul, S_mul_S_eq_neg_one, slash_two_neg_one, neg_slash] at h
  ext z; have hz := congrFun h z; simp only [Pi.neg_apply] at hz ⊢; linear_combination hz
/-- Pointwise $S$-transformation $z^{-2} \Theta_{01}(S \cdot z)^4 = -\Theta_{10}(z)^4$. -/
theorem thetaNull01_pow_four_S_smul (z : ℍ) :
    (z : ℂ) ^ (-2 : ℤ) * thetaNull01 (S • z) ^ 4 = -thetaNull10 z ^ 4 := by
  have h := congrFun thetaNull01_pow_four_slash_S z
  rwa [SL_slash_apply, denom_S, mul_comm, Pi.neg_apply] at h
/-- Weight-$2$ slash transformation $\Theta_{00}^4 |_2 S = -\Theta_{00}^4$. -/
theorem thetaNull00_pow_four_slash_S :
    (fun z ↦ thetaNull00 z ^ 4) ∣[(2 : ℤ)] S = -(fun z ↦ thetaNull00 z ^ 4) := by
  ext z; rw [SL_slash_apply, denom_S, mul_comm, thetaNull00_pow_four_S_smul, Pi.neg_apply]
private lemma denom_T_eq_one (z : ℍ) : denom T z = 1 := by
  simp [denom, coe_T, Matrix.SpecialLinearGroup.toGL]
/-- Pointwise $T$-transformation $\Theta_{10}(T \cdot z)^4 = -\Theta_{10}(z)^4$. -/
theorem thetaNull10_pow_four_T_smul (z : ℍ) : thetaNull10 (T • z) ^ 4 = -thetaNull10 z ^ 4 := by
  rw [thetaNull10_T_smul_aux, mul_pow, ← Complex.exp_nat_mul,
    show (4 : ℕ) * (π * Complex.I / 4) = π * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I, neg_one_mul]
/-- Weight-$2$ slash transformation $\Theta_{00}^4 |_2 T = \Theta_{01}^4$. -/
theorem thetaNull00_pow_four_slash_T :
    (fun z ↦ thetaNull00 z ^ 4) ∣[(2 : ℤ)] T = fun z ↦ thetaNull01 z ^ 4 := by
  ext z; rw [SL_slash_apply, denom_T_eq_one, one_zpow, mul_one, thetaNull00_T_smul]
/-- Weight-$2$ slash transformation $\Theta_{01}^4 |_2 T = \Theta_{00}^4$. -/
theorem thetaNull01_pow_four_slash_T :
    (fun z ↦ thetaNull01 z ^ 4) ∣[(2 : ℤ)] T = fun z ↦ thetaNull00 z ^ 4 := by
  ext z; rw [SL_slash_apply, denom_T_eq_one, one_zpow, mul_one, thetaNull01_T_smul]
/-- Weight-$2$ slash transformation $\Theta_{10}^4 |_2 T = -\Theta_{10}^4$. -/
theorem thetaNull10_pow_four_slash_T :
    (fun z ↦ thetaNull10 z ^ 4) ∣[(2 : ℤ)] T = -(fun z ↦ thetaNull10 z ^ 4) := by
  ext z; rw [SL_slash_apply, denom_T_eq_one, one_zpow, mul_one, thetaNull10_pow_four_T_smul,
    Pi.neg_apply]
/-! ### 3. Asymptotics at $i\infty$ and Jacobi's Fourth-Power Identity -/
/-- $\Theta_{00}(z) \to 1$ as $\mathrm{im} z \to \infty$. -/
theorem tendsto_thetaNull00_atImInfty : Tendsto thetaNull00 atImInfty (𝓝 1) := by
  have hcomp : Tendsto (fun z : ℍ ↦ (z : ℂ)) atImInfty (comap Complex.im atTop) := by
    rw [atImInfty, tendsto_comap_iff]; exact tendsto_comap
  exact (TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp hcomp).congr
    fun z ↦ jacobiTheta_eq_jacobiTheta₂ (z : ℂ)
/-- $\Theta_{01}(z) \to 1$ as $\mathrm{im} z \to \infty$. -/
theorem tendsto_thetaNull01_atImInfty : Tendsto thetaNull01 atImInfty (𝓝 1) := by
  have hT : Tendsto (fun z : ℍ ↦ T • z) atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    have him : (UpperHalfPlane.im ∘ fun z : ℍ ↦ T • z) = UpperHalfPlane.im := by
      ext z; rw [Function.comp_apply, modular_T_smul, vadd_im]
    rw [him]; exact tendsto_comap
  exact (tendsto_thetaNull00_atImInfty.comp hT).congr fun z ↦ thetaNull00_T_smul z
private lemma tendsto_jacobiTheta2_half_self_atImInfty :
    Tendsto (fun z : ℍ ↦ jacobiTheta₂ ((z : ℂ) / 2) (z : ℂ)) atImInfty (𝓝 2) := by
  let term : ℍ → ℤ → ℂ := fun z n ↦ cexp (π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ)) * (z : ℂ))
  have heq : ∀ z : ℍ, jacobiTheta₂ ((z : ℂ) / 2) (z : ℂ) = ∑' n : ℤ, term z n := fun z ↦ by
    rw [jacobiTheta₂]; refine tsum_congr fun n ↦ ?_
    rw [jacobiTheta₂_term]; dsimp [term]; congr 1; ring
  simp_rw [heq]; let bound : ℤ → ℝ := fun n ↦ ‖jacobiTheta₂_term n (Complex.I / 2) Complex.I‖
  have hsum_bound : Summable bound :=
    (hasSum_jacobiTheta₂_term (Complex.I / 2) (by norm_num : 0 < Complex.I.im)).summable.norm
  let limf : ℤ → ℂ := fun n ↦ if n = 0 ∨ n = -1 then 1 else 0
  have htsum_limf : ∑' n : ℤ, limf n = 2 := by
    rw [tsum_eq_sum (s := ({0, -1} : Finset ℤ)) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [limf, hn.1, hn.2],
      Finset.sum_pair (by omega)]
    simp [limf]; norm_num
  rw [← htsum_limf]; refine tendsto_tsum_of_dominated_convergence hsum_bound (fun n ↦ ?_) ?_
  · by_cases hn : n = 0 ∨ n = -1
    · have h0 : (n : ℂ) ^ 2 + (n : ℂ) = 0 := by rcases hn with rfl | rfl <;> norm_num
      simp [term, limf, hn, h0]
    · simp only [limf, hn, ↓reduceIte]; push Not at hn
      have hn_ge : (2 : ℝ) ≤ (n : ℝ) ^ 2 + (n : ℝ) := by
        have h_int : 2 ≤ n ^ 2 + n := by
          rcases lt_or_gt_of_ne hn.1 with hlt | hgt
          · have : n ≤ -2 := by omega
            nlinarith
          · have : 1 ≤ n := by omega
            nlinarith
        exact_mod_cast h_int
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ z : ℍ, ‖term z n‖ = rexp (-π * ((n : ℝ) ^ 2 + (n : ℝ)) * z.im) := fun z ↦ by
        dsimp [term]; rw [Complex.norm_exp, show π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ)) * (z : ℂ) =
          ((π * ((n : ℝ) ^ 2 + (n : ℝ)) : ℝ) : ℂ) * ((z : ℂ) * Complex.I) by push_cast; ring,
          Complex.re_ofReal_mul, Complex.mul_I_re, coe_im]; ring
      simp_rw [hnorm]; rw [atImInfty]; exact Real.tendsto_exp_atBot.comp
        (tendsto_comap.const_mul_atTop_of_neg (by nlinarith [pi_pos]))
  · filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop (1 : ℝ))] with z hz n
    dsimp [term, bound]; rw [Complex.norm_exp, show jacobiTheta₂_term n (Complex.I / 2) Complex.I =
      cexp (π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ)) * Complex.I) by
        rw [jacobiTheta₂_term]; congr 1; ring,
      Complex.norm_exp, show π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ)) * (z : ℂ) =
        ((π * ((n : ℝ) ^ 2 + (n : ℝ)) : ℝ) : ℂ) * ((z : ℂ) * Complex.I) by push_cast; ring,
      show π * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ)) * Complex.I =
        ((-π * ((n : ℝ) ^ 2 + (n : ℝ)) : ℝ) : ℂ) by
          push_cast; ring_nf; rw [Complex.I_sq]; ring,
      Complex.re_ofReal_mul, Complex.mul_I_re, coe_im, Complex.ofReal_re,
      Real.exp_le_exp]
    have hn_nn : 0 ≤ (n : ℝ) ^ 2 + (n : ℝ) := by
      have : 0 ≤ n * (n + 1) := by
        rcases le_or_gt 0 n with h | h
        · positivity
        · have : n + 1 ≤ 0 := by omega
          nlinarith
      exact_mod_cast (by linarith : 0 ≤ n ^ 2 + n)
    have hzim : 1 ≤ z.im := hz
    have hprod_nn : 0 ≤ π * ((n : ℝ) ^ 2 + (n : ℝ)) := mul_nonneg pi_pos.le hn_nn; nlinarith
/-- $\Theta_{10}(z) \to 0$ as $\mathrm{im} z \to \infty$. -/
theorem tendsto_thetaNull10_atImInfty : Tendsto thetaNull10 atImInfty (𝓝 0) := by
  have hexp : Tendsto (fun z : ℍ ↦ cexp (π * Complex.I * (z : ℂ) / 4)) atImInfty (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ z : ℍ, ‖cexp (π * Complex.I * (z : ℂ) / 4)‖ = rexp (-π / 4 * z.im) := fun z ↦ by
      rw [Complex.norm_exp, show π * Complex.I * (z : ℂ) / 4 =
        ((π / 4 : ℝ) : ℂ) * ((z : ℂ) * Complex.I) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.mul_I_re, coe_im]; ring
    simp_rw [hnorm]; rw [atImInfty]; exact Real.tendsto_exp_atBot.comp
      (tendsto_comap.const_mul_atTop_of_neg (by linarith [pi_pos]))
  have hmul := hexp.mul tendsto_jacobiTheta2_half_self_atImInfty
  rw [zero_mul] at hmul; exact hmul.congr fun z ↦ (thetaNull10_def z).symm
private def mkCuspFormSL2Z {k : ℤ} (f : ℍ → ℂ)
    (hS : f ∣[k] S = f) (hT : f ∣[k] T = f)
    (hholo : MDiff f) (hzero : IsZeroAtImInfty f) : CuspForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := fun _ ⟨g, hg⟩ ↦ hg ▸ SlashInvariantForm.slash_action_generators_SL2Z hS hT g
  holo' := hholo; zero_at_cusps' := fun hc ↦ (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun g _ ↦ by
    rw [SlashInvariantForm.slash_action_generators_SL2Z hS hT g]; exact hzero
private lemma cuspForm_levelOne_eq_zero_of_lt_twelve {k : ℕ} (hk : k < 12)
    (F : CuspForm 𝒮ℒ k) (z : ℍ) : F z = 0 := by
  have hempty : CuspForm.cuspExponentFinset k = ∅ := CuspForm.cuspExponentFinset_eq_empty_of_lt hk
  have hzero : F = 0 := ((CuspForm.eisensteinBasis k).sum_repr F).symm.trans <|
    Finset.sum_eq_zero fun ab _ ↦ False.elim (by simpa [hempty] using ab.2)
  simp [hzero]
private lemma mul_slash_eq {k1 k2 : ℤ} (f g : ℍ → ℂ) (m : SL(2, ℤ)) :
    (f * g) ∣[k1 + k2] m = (f ∣[k1] m) * (g ∣[k2] m) := by
  ext z; rw [SL_slash_apply, Pi.mul_apply, Pi.mul_apply, SL_slash_apply, SL_slash_apply,
    neg_add, zpow_add₀ (denom_ne_zero m z)]; ring
private lemma sq_slash_eq {k : ℤ} (f : ℍ → ℂ) (m : SL(2, ℤ)) :
    (f ^ 2) ∣[2 * k] m = (f ∣[k] m) ^ 2 := by
  simpa [sq, two_mul] using mul_slash_eq (k1 := k) (k2 := k) f f m
/-- **Jacobi's identity**: $\Theta_{01}(z)^4 + \Theta_{10}(z)^4 = \Theta_{00}(z)^4$. -/
theorem thetaNull01_pow_four_add_thetaNull10_pow_four (z : ℍ) :
    thetaNull01 z ^ 4 + thetaNull10 z ^ 4 = thetaNull00 z ^ 4 := by
  let g : ℍ → ℂ := fun w ↦ thetaNull00 w ^ 4 - thetaNull01 w ^ 4 - thetaNull10 w ^ 4
  have hg_split : g = (fun w ↦ thetaNull00 w ^ 4) - (fun w ↦ thetaNull01 w ^ 4) -
      (fun w ↦ thetaNull10 w ^ 4) := rfl
  have hgS : g ∣[(2 : ℤ)] S = -g := by
    rw [hg_split, sub_slash, sub_slash, thetaNull00_pow_four_slash_S,
      thetaNull01_pow_four_slash_S, thetaNull10_pow_four_slash_S]
    ext w; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  have hgT : g ∣[(2 : ℤ)] T = -g := by
    rw [hg_split, sub_slash, sub_slash, thetaNull00_pow_four_slash_T,
      thetaNull01_pow_four_slash_T, thetaNull10_pow_four_slash_T]
    ext w; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  have hg2S : (g ^ 2) ∣[(4 : ℤ)] S = g ^ 2 := by simpa [hgS] using sq_slash_eq (k := 2) g S
  have hg2T : (g ^ 2) ∣[(4 : ℤ)] T = g ^ 2 := by simpa [hgT] using sq_slash_eq (k := 2) g T
  have hgholo : MDiff (g ^ 2) :=
    (((mdifferentiable_thetaNull00.pow 4).sub (mdifferentiable_thetaNull01.pow 4)).sub
      (mdifferentiable_thetaNull10.pow 4)).pow 2
  have hgzero : IsZeroAtImInfty (g ^ 2) := by
    have hg_lim : Tendsto g atImInfty (𝓝 0) := by
      simpa using ((tendsto_thetaNull00_atImInfty.pow 4).sub
        (tendsto_thetaNull01_atImInfty.pow 4)).sub (tendsto_thetaNull10_atImInfty.pow 4)
    have hsq : Tendsto (fun w ↦ g w ^ 2) atImInfty (𝓝 0) := by simpa using hg_lim.pow 2
    exact hsq.congr fun _ ↦ rfl
  have hFz : (g ^ 2) z = 0 := cuspForm_levelOne_eq_zero_of_lt_twelve (by norm_num)
      (mkCuspFormSL2Z (g ^ 2) hg2S hg2T hgholo hgzero) z
  have hgz : g z = 0 := sq_eq_zero_iff.mp hFz; dsimp [g] at hgz; linear_combination -hgz
/-! ### 4. Weight-2 Slash Invariance under $\Gamma(2)$ -/
private lemma sl2_mul_apply (A B : SL(2, ℤ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [_root_.Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
private lemma S_inv_eq_neg_S : S⁻¹ = (-1 : SL(2, ℤ)) * S :=
  inv_eq_of_mul_eq_one_right (by rw [neg_one_mul, mul_neg, S_mul_S_eq_neg_one, neg_neg])
private lemma slash_two_S_inv (f : ℍ → ℂ) : f ∣[(2 : ℤ)] S⁻¹ = f ∣[(2 : ℤ)] S := by
  rw [S_inv_eq_neg_S, slash_mul, slash_two_neg_one]
private def lowerTransvectionTwo : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, 0], ![2, 1]], by norm_num [Matrix.det_fin_two]⟩
private def lowerTransvectionTwoInv : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, 0], ![-2, 1]], by norm_num [Matrix.det_fin_two]⟩
private lemma lowerTransvectionTwo_inv_eq : lowerTransvectionTwo⁻¹ = lowerTransvectionTwoInv :=
  inv_eq_of_mul_eq_one_right <| Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
    rw [sl2_mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [lowerTransvectionTwo, lowerTransvectionTwoInv]
private lemma lowerTransvectionTwo_eq_conj : lowerTransvectionTwo = S * T ^ (-2 : ℤ) * S⁻¹ := by
  have hT2 : T ^ (-2 : ℤ) = T⁻¹ * T⁻¹ := by
    rw [show (-2 : ℤ) = -1 + -1 by norm_num, zpow_add, zpow_neg_one]
  rw [S_inv_eq_neg_S, hT2]; refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
  rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
  have hTi : ∀ a b, T⁻¹ a b = (!![1, (-1 : ℤ); 0, 1]) a b := fun a b ↦ by
    rw [← coe_T_inv]
  fin_cases i <;> fin_cases j <;> simp [lowerTransvectionTwo, hTi,
    show ∀ a b, S a b = (!![0, (-1 : ℤ); 1, 0]) a b from fun _ _ ↦ rfl]
private lemma lowerTransvectionTwo_mem_gamma_two :
    lowerTransvectionTwo ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  exact ⟨rfl, rfl, (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).mpr (dvd_refl 2), rfl⟩
private lemma T_sq_mem_gamma_two : T ^ (2 : ℤ) ∈ CongruenceSubgroup.Gamma 2 := by
  simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 2 2 (dvd_refl 2)
private lemma det_fin_two_SL2Z (m : SL(2, ℤ)) : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by
  have h := m.prop; rwa [Matrix.det_fin_two] at h
private lemma even_and_odd_of_mem_gamma_two {m : SL(2, ℤ)} (hm : m ∈ CongruenceSubgroup.Gamma 2) :
    (2 : ℤ) ∣ m 0 1 ∧ (2 : ℤ) ∣ m 1 0 ∧ ¬ ((2 : ℤ) ∣ m 1 1) := by
  rw [CongruenceSubgroup.Gamma_mem] at hm
  have hb : (2 : ℤ) ∣ m 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m 0 1) 2).mp hm.2.1
  have hc : (2 : ℤ) ∣ m 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m 1 0) 2).mp hm.2.2.1
  have hdet := det_fin_two_SL2Z m; refine ⟨hb, hc, fun ⟨k, hk⟩ ↦ ?_⟩
  obtain ⟨q, hq⟩ := hc
  have h1 : 2 * (m 0 0 * k - m 0 1 * q) = 1 := by linear_combination hdet - m 0 0 * hk + m 0 1 * hq
  omega
private lemma slash_inv_of_slash_eq {f : ℍ → ℂ} {g : SL(2, ℤ)} (h : f ∣[(2 : ℤ)] g = f) :
    f ∣[(2 : ℤ)] g⁻¹ = f := by
  have h1 : f = (f ∣[(2 : ℤ)] g) ∣[(2 : ℤ)] g⁻¹ := by rw [← slash_mul, mul_inv_cancel, slash_one]
  rwa [h, eq_comm] at h1
private lemma T_zpow_apply (n : ℤ) (i j : Fin 2) : (T ^ n) i j = (!![1, n; 0, 1]) i j := by
  exact congrFun (congrFun (coe_T_zpow n) i) j
private lemma slash_gamma_two_of_generators {f : ℍ → ℂ}
    (hT2 : f ∣[(2 : ℤ)] (T ^ (2 : ℤ)) = f)
    (hU : f ∣[(2 : ℤ)] lowerTransvectionTwo = f) :
    ∀ {m : SL(2, ℤ)}, m ∈ CongruenceSubgroup.Gamma 2 → f ∣[(2 : ℤ)] m = f := by
  have hT2_inv := slash_inv_of_slash_eq hT2; have hU_inv := slash_inv_of_slash_eq hU
  have hT2_zpow : ∀ k : ℤ, f ∣[(2 : ℤ)] ((T ^ (2 : ℤ)) ^ k) = f := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add, zpow_one, slash_mul, ih, hT2]
    | pred n ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, slash_mul, ih, hT2_inv]
  suffices ∀ n : ℕ, ∀ m : SL(2, ℤ), (m 1 0).natAbs + (m 1 1).natAbs = n →
      m ∈ CongruenceSubgroup.Gamma 2 → f ∣[(2 : ℤ)] m = f from fun {m} hm ↦ this _ m rfl hm
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hn hm; obtain ⟨hb, hc, hd_odd⟩ := even_and_odd_of_mem_gamma_two hm
    by_cases hc0 : m 1 0 = 0
    · have hdet : m 0 0 * m 1 1 = 1 := by
        have := det_fin_two_SL2Z m; linarith [mul_eq_zero_of_right (m 0 1) hc0]
      obtain ⟨k, hk⟩ := hb
      rcases (Int.eq_one_or_neg_one_of_mul_eq_one' hdet).imp (·.2) (·.2) with hd1 | hd1
      · have ha1 : m 0 0 = 1 := by nlinarith
        have hm_eq : m = (T ^ (2 : ℤ)) ^ k := by
          rw [← zpow_mul]; refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
          rw [T_zpow_apply]; fin_cases i <;> fin_cases j <;> simp [ha1, hk, hc0, hd1, mul_comm]
        rw [hm_eq, hT2_zpow]
      · have ha1 : m 0 0 = -1 := by nlinarith
        have hm_eq : m = (-1 : SL(2, ℤ)) * (T ^ (2 : ℤ)) ^ (-k) := by
          rw [← zpow_mul]; refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
          rw [sl2_mul_apply, T_zpow_apply, T_zpow_apply]
          fin_cases i <;> fin_cases j <;> simp [ha1, hk, hc0, hd1, mul_comm]
        rw [hm_eq, slash_mul, slash_two_neg_one, hT2_zpow]
    · have hne_abs : (m 1 0).natAbs ≠ (m 1 1).natAbs := fun heq ↦ by
        rcases Int.natAbs_eq_natAbs_iff.mp heq.symm with h | h
        · exact hd_odd (h ▸ hc)
        · exact hd_odd (h ▸ hc.neg_right)
      have hd0 : m 1 1 ≠ 0 := fun h0 ↦ hd_odd (h0 ▸ dvd_zero 2)
      rcases lt_or_gt_of_ne hne_abs with hlt | hgt
      · let d : SL(2, ℤ) := if 0 < m 1 0 * m 1 1 then T ^ (-2 : ℤ) else T ^ (2 : ℤ)
        have hd_mem : d ∈ CongruenceSubgroup.Gamma 2 := by
          dsimp [d]; split_ifs
          exacts [zpow_neg (T) 2 ▸ inv_mem T_sq_mem_gamma_two, T_sq_mem_gamma_two]
        have hd_fix : f ∣[(2 : ℤ)] d⁻¹ = f := by
          dsimp [d]; split_ifs; exacts [by rw [zpow_neg, inv_inv]; exact hT2, hT2_inv]
        let m' := m * d; have hm'_10 : m' 1 0 = m 1 0 := by
          rw [show m' = m * d from rfl, sl2_mul_apply]; by_cases hs : 0 < m 1 0 * m 1 1 <;>
            (simp only [d, hs, ↓reduceIte, T_zpow_apply]; simp)
        have hm'_11 : m' 1 1 =
            if 0 < m 1 0 * m 1 1 then m 1 1 - 2 * m 1 0 else m 1 1 + 2 * m 1 0 := by
          rw [show m' = m * d from rfl, sl2_mul_apply]; by_cases hs : 0 < m 1 0 * m 1 1 <;>
            (simp only [d, hs, ↓reduceIte, T_zpow_apply]; simp; ring)
        have hlt' : (m' 1 1).natAbs < (m 1 1).natAbs := by
          rw [hm'_11]; split_ifs with hsign
          · have := mul_pos_iff.mp hsign; omega
          · have := mul_neg_iff.mp (lt_of_le_of_ne (not_lt.mp hsign) (mul_ne_zero hc0 hd0)); omega
        have hrec := ih _ (by rw [← hn, hm'_10]; omega) m' rfl (mul_mem hm hd_mem)
        rw [show m = m' * d⁻¹ by simp [m'], slash_mul, hrec, hd_fix]
      · let d : SL(2, ℤ) :=
          if 0 < m 1 0 * m 1 1 then lowerTransvectionTwo⁻¹ else lowerTransvectionTwo
        have hd_mem : d ∈ CongruenceSubgroup.Gamma 2 := by
          dsimp [d]; split_ifs
          exacts [inv_mem lowerTransvectionTwo_mem_gamma_two, lowerTransvectionTwo_mem_gamma_two]
        have hd_fix : f ∣[(2 : ℤ)] d⁻¹ = f := by
          dsimp [d]; split_ifs; exacts [by simpa using hU, hU_inv]
        let m' := m * d; have hm'_11 : m' 1 1 = m 1 1 := by
          rw [show m' = m * d from rfl, sl2_mul_apply]; by_cases hs : 0 < m 1 0 * m 1 1
          · simp [d, hs, lowerTransvectionTwo_inv_eq, lowerTransvectionTwoInv]
          · simp [d, hs, lowerTransvectionTwo]
        have hm'_10 : m' 1 0 =
            if 0 < m 1 0 * m 1 1 then m 1 0 - 2 * m 1 1 else m 1 0 + 2 * m 1 1 := by
          rw [show m' = m * d from rfl, sl2_mul_apply]; by_cases hs : 0 < m 1 0 * m 1 1
          · simp [d, hs, lowerTransvectionTwo_inv_eq, lowerTransvectionTwoInv]; ring
          · simp [d, hs, lowerTransvectionTwo]; ring
        have hlt' : (m' 1 0).natAbs < (m 1 0).natAbs := by
          rw [hm'_10]; split_ifs with hsign
          · have := mul_pos_iff.mp hsign; omega
          · have := mul_neg_iff.mp (lt_of_le_of_ne (not_lt.mp hsign) (mul_ne_zero hc0 hd0)); omega
        have hrec := ih _ (by rw [← hn, hm'_11]; omega) m' rfl (mul_mem hm hd_mem)
        rw [show m = m' * d⁻¹ by simp [m'], slash_mul, hrec, hd_fix]
/-- Weight-$2$ slash invariance of $\Theta_{00}^4$ under $\Gamma(2)$. -/
theorem thetaNull00_pow_four_slash_gamma_two {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 2) :
    (fun z ↦ thetaNull00 z ^ 4) ∣[(2 : ℤ)] γ = fun z ↦ thetaNull00 z ^ 4 := by
  have hT2 : (fun z ↦ thetaNull00 z ^ 4) ∣[(2 : ℤ)] (T ^ (2 : ℤ)) = fun z ↦ thetaNull00 z ^ 4 := by
    rw [zpow_two, slash_mul, thetaNull00_pow_four_slash_T, thetaNull01_pow_four_slash_T]
  have hT2_inv : (fun z ↦ thetaNull00 z ^ 4) ∣[(2 : ℤ)] (T ^ (-2 : ℤ)) =
      fun z ↦ thetaNull00 z ^ 4 := by rw [zpow_neg]; exact slash_inv_of_slash_eq hT2
  have hU : (fun z ↦ thetaNull00 z ^ 4) ∣[(2 : ℤ)] lowerTransvectionTwo =
      fun z ↦ thetaNull00 z ^ 4 := by
    rw [lowerTransvectionTwo_eq_conj, slash_mul, slash_mul,
      thetaNull00_pow_four_slash_S, neg_slash, hT2_inv, slash_two_S_inv,
      neg_slash, thetaNull00_pow_four_slash_S, neg_neg]
  exact slash_gamma_two_of_generators hT2 hU hγ
/-- Weight-$2$ slash invariance of $\Theta_{01}^4$ under $\Gamma(2)$. -/
theorem thetaNull01_pow_four_slash_gamma_two {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 2) :
    (fun z ↦ thetaNull01 z ^ 4) ∣[(2 : ℤ)] γ = fun z ↦ thetaNull01 z ^ 4 := by
  have hT2 : (fun z ↦ thetaNull01 z ^ 4) ∣[(2 : ℤ)] (T ^ (2 : ℤ)) = fun z ↦ thetaNull01 z ^ 4 := by
    rw [zpow_two, slash_mul, thetaNull01_pow_four_slash_T, thetaNull00_pow_four_slash_T]
  have hT2_10 : (fun z ↦ thetaNull10 z ^ 4) ∣[(2 : ℤ)] (T ^ (2 : ℤ)) =
      fun z ↦ thetaNull10 z ^ 4 := by
    rw [zpow_two, slash_mul, thetaNull10_pow_four_slash_T, neg_slash,
      thetaNull10_pow_four_slash_T, neg_neg]
  have hT2_10_inv : (fun z ↦ thetaNull10 z ^ 4) ∣[(2 : ℤ)] (T ^ (-2 : ℤ)) =
      fun z ↦ thetaNull10 z ^ 4 := by rw [zpow_neg]; exact slash_inv_of_slash_eq hT2_10
  have hU : (fun z ↦ thetaNull01 z ^ 4) ∣[(2 : ℤ)] lowerTransvectionTwo =
      fun z ↦ thetaNull01 z ^ 4 := by
    rw [lowerTransvectionTwo_eq_conj, slash_mul, slash_mul,
      thetaNull01_pow_four_slash_S, neg_slash, hT2_10_inv, slash_two_S_inv,
      neg_slash, thetaNull10_pow_four_slash_S, neg_neg]
  exact slash_gamma_two_of_generators hT2 hU hγ
/-- Weight-$2$ slash invariance of $\Theta_{10}^4$ under $\Gamma(2)$. -/
theorem thetaNull10_pow_four_slash_gamma_two {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 2) :
    (fun z ↦ thetaNull10 z ^ 4) ∣[(2 : ℤ)] γ = fun z ↦ thetaNull10 z ^ 4 := by
  have heq : (fun z ↦ thetaNull10 z ^ 4) =
      (fun z ↦ thetaNull00 z ^ 4) - (fun z ↦ thetaNull01 z ^ 4) := by
    ext z; simp only [Pi.sub_apply]
    linear_combination thetaNull01_pow_four_add_thetaNull10_pow_four z
  rw [heq, sub_slash, thetaNull00_pow_four_slash_gamma_two hγ,
    thetaNull01_pow_four_slash_gamma_two hγ]
/-! ### 5. Discriminant Product Identity and Imaginary-Axis Reality & Positivity -/
/-- **Jacobi--Dedekind product identity**: $(\Theta_{00}(z)^4 \Theta_{01}(z)^4 \Theta_{10}(z)^4)^2 =
  256\,\Delta(z)$ on $\mathbb{H}$. -/
theorem thetaNull_pow_four_prod_sq_eq_discriminant (z : ℍ) :
    (thetaNull00 z ^ 4 * thetaNull01 z ^ 4 * thetaNull10 z ^ 4) ^ 2 = 256 * discriminant z := by
  let F6 : ℍ → ℂ := fun w ↦ thetaNull00 w ^ 4 * thetaNull01 w ^ 4 * thetaNull10 w ^ 4
  have hF6_split : F6 = ((fun w ↦ thetaNull00 w ^ 4) * (fun w ↦ thetaNull01 w ^ 4)) *
      (fun w ↦ thetaNull10 w ^ 4) := rfl
  let P : ℍ → ℂ := (256⁻¹ : ℂ) • F6 ^ 2; have hF6S : F6 ∣[(6 : ℤ)] S = -F6 := by
    rw [hF6_split, show (6 : ℤ) = 4 + 2 by norm_num, mul_slash_eq,
      show (4 : ℤ) = 2 + 2 by norm_num, mul_slash_eq, thetaNull00_pow_four_slash_S,
      thetaNull01_pow_four_slash_S, thetaNull10_pow_four_slash_S]
    ext w; simp only [Pi.mul_apply, Pi.neg_apply]; ring
  have hF6T : F6 ∣[(6 : ℤ)] T = -F6 := by
    rw [hF6_split, show (6 : ℤ) = 4 + 2 by norm_num, mul_slash_eq,
      show (4 : ℤ) = 2 + 2 by norm_num, mul_slash_eq, thetaNull00_pow_four_slash_T,
      thetaNull01_pow_four_slash_T, thetaNull10_pow_four_slash_T]
    ext w; simp only [Pi.mul_apply, Pi.neg_apply]; ring
  have hPS : P ∣[(12 : ℤ)] S = P := by
    dsimp [P]; rw [SL_smul_slash, show (12 : ℤ) = 2 * 6 by norm_num, sq_slash_eq, hF6S, neg_sq]
  have hPT : P ∣[(12 : ℤ)] T = P := by
    dsimp [P]; rw [SL_smul_slash, show (12 : ℤ) = 2 * 6 by norm_num, sq_slash_eq, hF6T, neg_sq]
  have hPholo : MDiff P :=
    ((((mdifferentiable_thetaNull00.pow 4).mul (mdifferentiable_thetaNull01.pow 4)).mul
      (mdifferentiable_thetaNull10.pow 4)).pow 2).const_smul (256⁻¹ : ℂ)
  have hPzero : IsZeroAtImInfty P := by
    have hF6_lim : Tendsto F6 atImInfty (𝓝 0) := by
      simpa using ((tendsto_thetaNull00_atImInfty.pow 4).mul
        (tendsto_thetaNull01_atImInfty.pow 4)).mul (tendsto_thetaNull10_atImInfty.pow 4)
    have hP_lim : Tendsto (fun w ↦ (256⁻¹ : ℂ) * F6 w ^ 2) atImInfty (𝓝 0) := by
      simpa using (hF6_lim.pow 2).const_mul (256⁻¹ : ℂ)
    exact hP_lim.congr fun _ ↦ rfl
  let CF : CuspForm 𝒮ℒ (12 : ℕ) := mkCuspFormSL2Z P hPS hPT hPholo hPzero
  have hdiv_lim : Tendsto (fun w : ℍ ↦ CF w / qParam 1 (w : ℂ))
      atImInfty (𝓝 1) := by
    have heq : ∀ w : ℍ, CF w / qParam 1 (w : ℂ) = thetaNull00 w ^ 8 * thetaNull01 w ^ 8 *
          jacobiTheta₂ ((w : ℂ) / 2) (w : ℂ) ^ 8 / 256 := fun w ↦ by
      have hq : cexp (π * Complex.I * (w : ℂ) / 4) ^ 8 = qParam 1 (w : ℂ) := by
        rw [← Complex.exp_nat_mul, qParam]; congr 1; push_cast; ring
      have hnum : CF w = qParam 1 (w : ℂ) * (thetaNull00 w ^ 8 * thetaNull01 w ^ 8 *
            jacobiTheta₂ ((w : ℂ) / 2) (w : ℂ) ^ 8 / 256) := by
        change 256⁻¹ * (thetaNull00 w ^ 4 * thetaNull01 w ^ 4 * thetaNull10 w ^ 4) ^ 2 = _
        rw [thetaNull10_def, mul_pow, ← pow_mul, ← hq]; ring
      have hq_ne : qParam 1 (w : ℂ) ≠ 0 := by simp [qParam, Complex.exp_ne_zero]
      rw [hnum, mul_div_cancel_left₀ _ hq_ne]
    simp_rw [heq]; have h := (((tendsto_thetaNull00_atImInfty.pow 8).mul
      (tendsto_thetaNull01_atImInfty.pow 8)).mul
        (tendsto_jacobiTheta2_half_self_atImInfty.pow 8)).div_const (256 : ℂ)
    rwa [show ((1 : ℂ) ^ 8 * 1 ^ 8 * 2 ^ 8 / 256 : ℂ) = 1 by norm_num] at h
  have hdiv_coeff : Tendsto (fun w : ℍ ↦ CF w / qParam 1 (w : ℂ))
      atImInfty (𝓝 ((qExpansion 1 CF).coeff 1)) :=
    TauCeti.UpperHalfPlane.tendsto_div_qParam_atImInfty one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex CF one_mem_strictPeriods_SL)
      (ModularFormClass.analyticAt_cuspFunction_zero CF one_pos
        one_mem_strictPeriods_SL).differentiableAt
      (CuspFormClass.qExpansion_coeff_zero CF one_pos one_mem_strictPeriods_SL)
  have hCF_eq : CF = CuspForm.discriminant :=
    (CuspForm.eq_discriminant_iff_qExpansion_coeff_one_eq_one CF).mpr
      (tendsto_nhds_unique hdiv_coeff hdiv_lim)
  have hval : CF z = discriminant z := by rw [hCF_eq]; rfl
  change 256⁻¹ * (thetaNull00 z ^ 4 * thetaNull01 z ^ 4 * thetaNull10 z ^ 4) ^ 2 =
    discriminant z at hval
  linear_combination 256 * hval
/-- $\Theta_{00}(z)$ vanishes nowhere on $\mathbb{H}$. -/
theorem thetaNull00_ne_zero (z : ℍ) : thetaNull00 z ≠ 0 := fun h ↦ discriminant_ne_zero z <| by
  have hp := thetaNull_pow_four_prod_sq_eq_discriminant z; rw [h] at hp
  linear_combination -hp / 256
/-- $\Theta_{01}(z)$ vanishes nowhere on $\mathbb{H}$. -/
theorem thetaNull01_ne_zero (z : ℍ) : thetaNull01 z ≠ 0 := fun h ↦ discriminant_ne_zero z <| by
  have hp := thetaNull_pow_four_prod_sq_eq_discriminant z; rw [h] at hp
  linear_combination -hp / 256
/-- $\Theta_{10}(z)$ vanishes nowhere on $\mathbb{H}$. -/
theorem thetaNull10_ne_zero (z : ℍ) : thetaNull10 z ≠ 0 := fun h ↦ discriminant_ne_zero z <| by
  have hp := thetaNull_pow_four_prod_sq_eq_discriminant z; rw [h] at hp
  linear_combination -hp / 256
private lemma cexp_imagAxis_sq (u t : ℝ) :
    cexp (π * Complex.I * (u : ℂ) ^ 2 * (Complex.I * (t : ℂ))) =
        ((rexp (-π * u ^ 2 * t) : ℝ) : ℂ) := by
  let x : ℝ := -π * u ^ 2 * t
  have hx : π * Complex.I * (u : ℂ) ^ 2 * (Complex.I * (t : ℂ)) = (x : ℂ) := by
    dsimp [x]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hx, Complex.ofReal_exp]
private lemma thetaNull00_imagAxis_eq_ofReal {t : ℝ} (ht : 0 < t) :
    thetaNull00 ⟨Complex.I * t, by simpa using ht⟩ =
        ((∑' n : ℤ, rexp (-π * (n : ℝ) ^ 2 * t)) : ℝ) := by
  rw [thetaNull00_eq_tsum, Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
  simpa using cexp_imagAxis_sq n t
private lemma thetaNull01_imagAxis_eq_ofReal {t : ℝ} (ht : 0 < t) :
    thetaNull01 ⟨Complex.I * t, by simpa using ht⟩ =
      ((∑' n : ℤ, (-1 : ℝ) ^ n * rexp (-π * (n : ℝ) ^ 2 * t)) : ℝ) := by
  rw [thetaNull01_eq_tsum, Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
  change (-1 : ℂ) ^ n * cexp (π * Complex.I * ((n : ℝ) : ℂ) ^ 2 * (Complex.I * (t : ℂ))) = _
  rw [cexp_imagAxis_sq n t, Complex.ofReal_mul]; push_cast; rfl
private lemma thetaNull10_imagAxis_eq_ofReal {t : ℝ} (ht : 0 < t) :
    thetaNull10 ⟨Complex.I * t, by simpa using ht⟩ =
      ((∑' n : ℤ, rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t)) : ℝ) := by
  rw [thetaNull10_eq_tsum, Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
  have h := cexp_imagAxis_sq ((n : ℝ) + 1 / 2) t
  simpa using h
/-- Real-series formula for $\mathrm{Re} \Theta_{01}(it)$ ($t > 0$). -/
theorem re_thetaNull01_imagAxis_eq_tsum {t : ℝ} (ht : 0 < t) :
    (thetaNull01 ⟨Complex.I * t, by simpa using ht⟩).re =
      ∑' n : ℤ, (-1 : ℝ) ^ n * rexp (-π * (n : ℝ) ^ 2 * t) := by
  rw [thetaNull01_imagAxis_eq_ofReal ht, Complex.ofReal_re]
/-- Real-series formula for $\mathrm{Re} \Theta_{10}(it)$ ($t > 0$). -/
theorem re_thetaNull10_imagAxis_eq_tsum {t : ℝ} (ht : 0 < t) :
    (thetaNull10 ⟨Complex.I * t, by simpa using ht⟩).re =
      ∑' n : ℤ, rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) := by
  rw [thetaNull10_imagAxis_eq_ofReal ht, Complex.ofReal_re]
private lemma thetaNull01_imagAxis_eq_inv_sqrt_mul {t : ℝ} (ht : 0 < t) :
    thetaNull01 ⟨Complex.I * t, by simpa using ht⟩ =
      ((1 / √t : ℝ) : ℂ) * thetaNull10 ⟨Complex.I * t⁻¹, by simpa using inv_pos.mpr ht⟩ := by
  have hrel := thetaNull01_eq_mul_thetaNull10_S_smul ⟨Complex.I * t, by simpa using ht⟩
  have h1 : -Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ) = (t : ℂ) := by
    change -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ)
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have h2 : (t : ℂ) ^ (1 / 2 : ℂ) = ((√t : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]; norm_num
  have hS : S • (⟨Complex.I * t, by simpa using ht⟩ : ℍ) =
      ⟨Complex.I * t⁻¹, by simpa using inv_pos.mpr ht⟩ := by
    ext; rw [modular_S_smul]; have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    change (-(Complex.I * (t : ℂ)))⁻¹ = Complex.I * ((t⁻¹ : ℝ) : ℂ)
    rw [Complex.ofReal_inv]; field_simp [ht0, Complex.I_ne_zero]; rw [Complex.I_sq]
  rw [hrel, h1, h2, hS]; push_cast; rfl
/-- Imaginary part of $\Theta_{00}(it)$ vanishes for $t > 0$. -/
theorem im_thetaNull00_imagAxis {t : ℝ} (ht : 0 < t) :
    (thetaNull00 ⟨Complex.I * t, by simpa using ht⟩).im = 0 := by
  rw [thetaNull00_imagAxis_eq_ofReal ht, Complex.ofReal_im]
/-- Real part of $\Theta_{00}(it)$ is strictly positive for $t > 0$. -/
theorem re_thetaNull00_imagAxis_pos {t : ℝ} (ht : 0 < t) :
    0 < (thetaNull00 ⟨Complex.I * t, by simpa using ht⟩).re := by
  have hs := hasSum_thetaNull00 ⟨Complex.I * t, by simpa using ht⟩
  have hsum : Summable fun n : ℤ ↦ rexp (-π * (n : ℝ) ^ 2 * t) :=
    Complex.summable_ofReal.mp (hs.summable.congr fun n ↦ by simpa using cexp_imagAxis_sq n t)
  rw [thetaNull00_imagAxis_eq_ofReal ht, Complex.ofReal_re]
  exact Summable.tsum_pos hsum (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
/-- Imaginary part of $\Theta_{10}(it)$ vanishes for $t > 0$. -/
theorem im_thetaNull10_imagAxis {t : ℝ} (ht : 0 < t) :
    (thetaNull10 ⟨Complex.I * t, by simpa using ht⟩).im = 0 := by
  rw [thetaNull10_imagAxis_eq_ofReal ht, Complex.ofReal_im]
/-- Real part of $\Theta_{10}(it)$ is strictly positive for $t > 0$. -/
theorem re_thetaNull10_imagAxis_pos {t : ℝ} (ht : 0 < t) :
    0 < (thetaNull10 ⟨Complex.I * t, by simpa using ht⟩).re := by
  have hs := hasSum_thetaNull10 ⟨Complex.I * t, by simpa using ht⟩
  have hsum : Summable fun n : ℤ ↦ rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) :=
    Complex.summable_ofReal.mp (hs.summable.congr fun n ↦ by
      simpa using cexp_imagAxis_sq ((n : ℝ) + 1 / 2) t)
  rw [re_thetaNull10_imagAxis_eq_tsum ht]
  exact Summable.tsum_pos hsum (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
/-- Imaginary part of $\Theta_{01}(it)$ vanishes for $t > 0$. -/
theorem im_thetaNull01_imagAxis {t : ℝ} (ht : 0 < t) :
    (thetaNull01 ⟨Complex.I * t, by simpa using ht⟩).im = 0 := by
  rw [thetaNull01_imagAxis_eq_ofReal ht, Complex.ofReal_im]
/-- Real part of $\Theta_{01}(it)$ is strictly positive for $t > 0$. -/
theorem re_thetaNull01_imagAxis_pos {t : ℝ} (ht : 0 < t) :
    0 < (thetaNull01 ⟨Complex.I * t, by simpa using ht⟩).re := by
  rw [thetaNull01_imagAxis_eq_inv_sqrt_mul ht, Complex.re_ofReal_mul]
  exact mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr ht)) (re_thetaNull10_imagAxis_pos (inv_pos.mpr
    ht))
private lemma qParam_imagAxis_eq_ofReal (h : ℝ) {t : ℝ} (ht : 0 < t) :
    qParam h ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ) = ((rexp (-2 * π * t / h)) : ℂ) := by
  rw [qParam]; change cexp (2 * π * Complex.I * (Complex.I * (t : ℂ)) / (h : ℂ)) = _
  rw [show 2 * π * Complex.I * (Complex.I * (t : ℂ)) / (h : ℂ) =
    ((-2 * π * t / h : ℝ) : ℂ) by push_cast; ring_nf; rw [Complex.I_sq]; ring, Complex.ofReal_exp]
private lemma im_eq_zero_of_hasSum_real {c : ℕ → ℝ} {w : ℝ} {val : ℂ}
    (hs : HasSum (fun n : ℕ ↦ (c n : ℂ) * (w : ℂ) ^ n) val) : val.im = 0 := by
  have hs' : HasSum (fun n : ℕ ↦ ((c n * w ^ n : ℝ) : ℂ)) val :=
    hs.congr_fun fun _ ↦ by push_cast; rfl
  have hsum : Summable fun n : ℕ ↦ c n * w ^ n := Complex.summable_ofReal.mp hs'.summable
  rw [hs'.unique (Complex.hasSum_ofReal.mpr hsum.hasSum), Complex.ofReal_im]
/-! ### 6. Explicit $q$- and $q^{1/2}$-Series Expansions and Polynomial Coefficient Bounds -/
/-- Integer $n$-th $q$-coefficient of $E_2(z) = 1 - 24 \sum_{n=1}^\infty \sigma_1(n) q^n$. -/
def eisensteinE2Coeff (n : ℕ) : ℤ := if n = 0 then 1 else -24 * (σ 1 n : ℤ)
/-- Explicit defining formula for `ModularForm.eisensteinE2Coeff`. -/
theorem eisensteinE2Coeff_def (n : ℕ) :
    eisensteinE2Coeff n = if n = 0 then 1 else -24 * (σ 1 n : ℤ) := by rw [eisensteinE2Coeff]
/-- Integer $n$-th $q$-coefficient of $E_4(z) = 1 + 240 \sum_{n=1}^\infty \sigma_3(n) q^n$. -/
def eisensteinE4Coeff (n : ℕ) : ℤ := if n = 0 then 1 else 240 * (σ 3 n : ℤ)
/-- Explicit defining formula for `ModularForm.eisensteinE4Coeff`. -/
theorem eisensteinE4Coeff_def (n : ℕ) :
    eisensteinE4Coeff n = if n = 0 then 1 else 240 * (σ 3 n : ℤ) := by rw [eisensteinE4Coeff]
/-- Integer $n$-th $q$-coefficient of $E_6(z) = 1 - 504 \sum_{n=1}^\infty \sigma_5(n) q^n$. -/
def eisensteinE6Coeff (n : ℕ) : ℤ := if n = 0 then 1 else -504 * (σ 5 n : ℤ)
/-- Explicit defining formula for `ModularForm.eisensteinE6Coeff`. -/
theorem eisensteinE6Coeff_def (n : ℕ) :
    eisensteinE6Coeff n = if n = 0 then 1 else -504 * (σ 5 n : ℤ) := by rw [eisensteinE6Coeff]
/-- Integer $n$-th $q^{1/2}$-coefficient of $\Theta_{00}(z)^4$ ($q^{1/2} = e^{\pi i z}$). -/
def thetaNull00PowFourCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else 8 * (σ 1 n : ℤ) - if 4 ∣ n then 32 * (σ 1 (n / 4) : ℤ) else 0
/-- Explicit defining formula for `ModularForm.thetaNull00PowFourCoeff`. -/
theorem thetaNull00PowFourCoeff_def (n : ℕ) : thetaNull00PowFourCoeff n =
      if n = 0 then 1 else 8 * (σ 1 n : ℤ) - if 4 ∣ n then 32 * (σ 1 (n / 4) : ℤ) else 0 := by
  rw [thetaNull00PowFourCoeff]
/-- Integer $n$-th $q^{1/2}$-coefficient of $\Theta_{10}(z)^4$ ($q^{1/2} = e^{\pi i z}$). -/
def thetaNull10PowFourCoeff (n : ℕ) : ℤ := if n = 0 ∨ 2 ∣ n then 0 else 16 * (σ 1 n : ℤ)
/-- Explicit defining formula for `ModularForm.thetaNull10PowFourCoeff`. -/
theorem thetaNull10PowFourCoeff_def (n : ℕ) :
    thetaNull10PowFourCoeff n = if n = 0 ∨ 2 ∣ n then 0 else 16 * (σ 1 n : ℤ) := by
  rw [thetaNull10PowFourCoeff]
/-- Integer $n$-th $q^{1/2}$-coefficient of $\Theta_{01}(z)^4$ ($q^{1/2} = e^{\pi i z}$). -/
def thetaNull01PowFourCoeff (n : ℕ) : ℤ := thetaNull00PowFourCoeff n - thetaNull10PowFourCoeff n
/-- Explicit defining formula for `ModularForm.thetaNull01PowFourCoeff`. -/
theorem thetaNull01PowFourCoeff_def (n : ℕ) :
    thetaNull01PowFourCoeff n = thetaNull00PowFourCoeff n - thetaNull10PowFourCoeff n := by
  rw [thetaNull01PowFourCoeff]
private lemma coe_eisensteinE2Coeff (n : ℕ) :
    (eisensteinE2Coeff n : ℂ) = if n = 0 then 1 else -24 * (σ 1 n : ℂ) := by
  rw [eisensteinE2Coeff]; split_ifs <;> push_cast <;> rfl
/-- Pointwise $q$-series expansion of $E_2(z)$ on $\mathbb{H}$. -/
theorem hasSum_eisensteinE2Coeff (z : ℍ) :
    HasSum (fun n : ℕ ↦ (eisensteinE2Coeff n : ℂ) * qParam 1 (z : ℂ) ^ n)
      (E2 z) := by
  refine (hasSum_qExpansion_E2 (z := z)).congr_fun fun n ↦ ?_
  rw [coe_eisensteinE2Coeff, smul_eq_mul,
    show qParam 1 (z : ℂ) = cexp (2 * π * Complex.I * (z : ℂ)) by
      simp [qParam]]
/-- Pointwise $q$-series expansion of $E_4(z)$ on $\mathbb{H}$. -/
theorem hasSum_eisensteinE4Coeff (z : ℍ) :
    HasSum (fun n : ℕ ↦ (eisensteinE4Coeff n : ℂ) * qParam 1 (z : ℂ) ^ n)
      (E₄ z) := by
  refine (ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL z).congr_fun fun n ↦ ?_
  rw [eisensteinE4Coeff, TauCeti.ModularForm.qExpansion_E₄_eq]; congr 1
  simp only [map_add, map_mul, map_one, map_ofNat, PowerSeries.coeff_map, PowerSeries.coeff_one,
    PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]
  by_cases hn : n = 0 <;> simp [hn]
/-- Pointwise $q$-series expansion of $E_6(z)$ on $\mathbb{H}$. -/
theorem hasSum_eisensteinE6Coeff (z : ℍ) :
    HasSum (fun n : ℕ ↦ (eisensteinE6Coeff n : ℂ) * qParam 1 (z : ℂ) ^ n)
      (E₆ z) := by
  refine (ModularForm.hasSum_qExpansion E₆ one_pos one_mem_strictPeriods_SL z).congr_fun fun n ↦ ?_
  rw [eisensteinE6Coeff, TauCeti.ModularForm.qExpansion_E₆_eq]; congr 1
  simp only [map_sub, map_mul, map_one, map_ofNat, PowerSeries.coeff_map, PowerSeries.coeff_one,
    PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]
  by_cases hn : n = 0 <;> simp [hn]
/-- Imaginary part of $E_2(it)$ vanishes for $t > 0$. -/
theorem im_E2_imagAxis {t : ℝ} (ht : 0 < t) : (E2 ⟨Complex.I * t, by simpa using ht⟩).im = 0 :=
  im_eq_zero_of_hasSum_real (c := fun m ↦ (eisensteinE2Coeff m : ℝ)) (w := rexp (-2 * π * t))
    ((hasSum_eisensteinE2Coeff ⟨Complex.I * t, by simpa using ht⟩).congr_fun
      fun m ↦ by simp [qParam_imagAxis_eq_ofReal 1 ht])
/-- Imaginary part of $E_4(it)$ vanishes for $t > 0$. -/
theorem im_E₄_imagAxis {t : ℝ} (ht : 0 < t) : (E₄ ⟨Complex.I * t, by simpa using ht⟩).im = 0 :=
  im_eq_zero_of_hasSum_real (c := fun m ↦ (eisensteinE4Coeff m : ℝ)) (w := rexp (-2 * π * t))
    ((hasSum_eisensteinE4Coeff ⟨Complex.I * t, by simpa using ht⟩).congr_fun
      fun m ↦ by simp [qParam_imagAxis_eq_ofReal 1 ht])
/-- Imaginary part of $E_6(it)$ vanishes for $t > 0$. -/
theorem im_E₆_imagAxis {t : ℝ} (ht : 0 < t) : (E₆ ⟨Complex.I * t, by simpa using ht⟩).im = 0 :=
  im_eq_zero_of_hasSum_real (c := fun m ↦ (eisensteinE6Coeff m : ℝ)) (w := rexp (-2 * π * t))
    ((hasSum_eisensteinE6Coeff ⟨Complex.I * t, by simpa using ht⟩).congr_fun
      fun m ↦ by simp [qParam_imagAxis_eq_ofReal 1 ht])
/-- Imaginary part of $\Delta(it)$ vanishes for $t > 0$. -/
theorem im_discriminant_imagAxis {t : ℝ} (ht : 0 < t) :
    (discriminant ⟨Complex.I * t, by simpa using ht⟩).im = 0 :=
  im_eq_zero_of_hasSum_real (c := fun m ↦ (ramanujanTau m : ℝ)) (w := rexp (-2 * π * t))
    ((hasSum_ramanujanTau_qParam ⟨Complex.I * t, by simpa using ht⟩).congr_fun
      fun m ↦ by simp [qParam_imagAxis_eq_ofReal 1 ht])
/-- Real part of $\Delta(it)$ is strictly positive for $t > 0$. -/
theorem re_discriminant_imagAxis_pos {t : ℝ} (ht : 0 < t) :
    0 < (discriminant ⟨Complex.I * t, by simpa using ht⟩).re := by
  let z : ℍ := ⟨Complex.I * t, by simpa using ht⟩
  have h00_eq : thetaNull00 z = ((thetaNull00 z).re : ℂ) :=
    Complex.ext rfl (im_thetaNull00_imagAxis ht)
  have h01_eq : thetaNull01 z = ((thetaNull01 z).re : ℂ) :=
    Complex.ext rfl (im_thetaNull01_imagAxis ht)
  have h10_eq : thetaNull10 z = ((thetaNull10 z).re : ℂ) :=
    Complex.ext rfl (im_thetaNull10_imagAxis ht)
  have hp_real : (((((thetaNull00 z).re ^ 4 * (thetaNull01 z).re ^ 4 *
      (thetaNull10 z).re ^ 4) ^ 2 : ℝ) : ℂ)) = 256 * discriminant z := by
    push_cast; rw [← h00_eq, ← h01_eq, ← h10_eq]; exact thetaNull_pow_four_prod_sq_eq_discriminant z
  have hp' := congrArg Complex.re hp_real
  rw [Complex.ofReal_re, show (256 * discriminant z).re = 256 * (discriminant z).re by simp] at hp'
  have hpos : 0 < ((thetaNull00 z).re ^ 4 * (thetaNull01 z).re ^ 4 *
      (thetaNull10 z).re ^ 4) ^ 2 := by
    have := re_thetaNull00_imagAxis_pos ht; have := re_thetaNull01_imagAxis_pos ht
    have := re_thetaNull10_imagAxis_pos ht; positivity
  linarith
private lemma finset_prod_le_one {s : Finset ℕ} {f : ℕ → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.prod_insert hat]; have ha0 := h0 a (Finset.mem_insert_self a t)
      have ha1 := h1 a (Finset.mem_insert_self a t)
      have hprod := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
      exact (mul_le_of_le_one_right ha0 hprod).trans ha1
/-- Strict product bound $\Delta(it) < e^{-2\pi t}$ for all $t > 0$. -/
theorem re_discriminant_imagAxis_lt_exp {t : ℝ} (ht : 0 < t) :
    (discriminant ⟨Complex.I * t, by simpa using ht⟩).re < rexp (-2 * π * t) := by
  let z : ℍ := ⟨Complex.I * t, by simpa using ht⟩; let q : ℝ := rexp (-2 * π * t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [pi_pos])
  have hq_c : qParam 1 (z : ℂ) = (q : ℂ) := by simpa [q] using qParam_imagAxis_eq_ofReal 1 ht
  have heta_q : ∀ n : ℕ, eta_q n (z : ℂ) = ((q ^ (n + 1) : ℝ) : ℂ) := fun n ↦ by
    rw [eta_q, hq_c, Complex.ofReal_pow]
  have hsum_r : Summable fun n : ℕ ↦ -(q ^ (n + 1)) := by
    simp_rw [pow_succ']; exact ((summable_geometric_of_lt_one hq0.le hq1).mul_left q).neg
  have hmult_r24 : Multipliable fun n : ℕ ↦ (1 - q ^ (n + 1)) ^ 24 :=
    ((Real.multipliable_one_add_of_summable hsum_r).congr fun n ↦ by ring).pow 24
  have hmult_c : Multipliable fun n : ℕ ↦ (1 - eta_q n (z : ℂ)) ^ 24 :=
    (multipliableLocallyUniformlyOn_eta.multipliable z.2).pow 24
  have hprod_eq : (∏' n : ℕ, (1 - eta_q n (z : ℂ)) ^ 24) =
      ((∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24 : ℝ) : ℂ) := by
    have hr : HasProd (fun n : ℕ ↦ (((1 - q ^ (n + 1)) ^ 24 : ℝ) : ℂ))
        ((∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24 : ℝ) : ℂ) :=
      (hmult_r24.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun fun _ ↦ rfl
    have hc : HasProd (fun n : ℕ ↦ (((1 - q ^ (n + 1)) ^ 24 : ℝ) : ℂ))
        (∏' n : ℕ, (1 - eta_q n (z : ℂ)) ^ 24) :=
      hmult_c.hasProd.congr_fun fun n ↦ by rw [heta_q]; push_cast; rfl
    exact hc.unique hr
  have hfac_lt_one : ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24 < 1 := by
    have hle : ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24 ≤ (1 - q) ^ 24 := by
      refine le_of_tendsto hmult_r24.hasProd ?_
      filter_upwards [Filter.eventually_ge_atTop ({0} : Finset ℕ)] with s hs
      rw [← Finset.mul_prod_erase s (fun n : ℕ ↦ (1 - q ^ (n + 1)) ^ 24)
        (hs (Finset.mem_singleton_self 0))]
      have herase_le : ∏ i ∈ s.erase 0, (1 - q ^ (i + 1)) ^ 24 ≤ 1 := finset_prod_le_one
          (fun i _ ↦ by
            have hqi1 : q ^ (i + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
            exact pow_nonneg (by linarith) 24)
          (fun i _ ↦ by
            have hqi0 : 0 < q ^ (i + 1) := pow_pos hq0 _
            have hqi1 : q ^ (i + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
            exact pow_le_one₀ (by linarith) (by linarith))
      simpa [pow_one] using mul_le_of_le_one_right (pow_nonneg (by linarith) 24) herase_le
    exact hle.trans_lt (pow_lt_one₀ (by linarith) (by linarith) (by omega))
  have hdisc := discriminant_eq_q_prod z
  rw [hq_c, hprod_eq, ← Complex.ofReal_mul] at hdisc; rw [hdisc, Complex.ofReal_re]; nlinarith
private lemma sigma_one_two_pow : ∀ a : ℕ, σ 1 (2 ^ a) = 2 ^ (a + 1) - 1
  | 0 => by simp
  | a + 1 => by
      have ih := sigma_one_two_pow a
      rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow Nat.prime_two] at ih ⊢
      simp only [pow_one, Finset.sum_map, Function.Embedding.coeFn_mk] at ih ⊢
      rw [Finset.sum_range_succ, ih]; have hge : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow; omega
private lemma sigma_one_two_mul (m : ℕ) (hm : m ≠ 0) :
    (σ 1 (2 * m) : ℤ) = 3 * (σ 1 m : ℤ) - if 2 ∣ m then 2 * (σ 1 (m / 2) : ℤ) else 0 := by
  obtain ⟨a, u, hu_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have hmul : ∀ k : ℕ, σ 1 (2 ^ k * u) = σ 1 (2 ^ k) * σ 1 u := fun k ↦
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (hu_odd.coprime_two_left.pow_left k)
  rw [show 2 * (2 ^ a * u) = 2 ^ (a + 1) * u by ring, hmul (a + 1), hmul a,
    sigma_one_two_pow (a + 1), sigma_one_two_pow a]
  rcases a with _ | a
  · have hndvd : ¬ (2 ∣ u) := by obtain ⟨k, rfl⟩ := hu_odd; omega
    simp only [pow_zero, one_mul, hndvd, ↓reduceIte, sub_zero]; push_cast; ring
  · have hdvd : 2 ∣ 2 ^ (a + 1) * u := ⟨2 ^ a * u, by ring⟩
    have hdiv : 2 ^ (a + 1) * u / 2 = 2 ^ a * u := by
      rw [show 2 ^ (a + 1) * u = 2 * (2 ^ a * u) by ring]; exact Nat.mul_div_right _ two_pos
    simp only [hdvd, ↓reduceIte, hdiv, hmul a, sigma_one_two_pow a, Nat.cast_mul]
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
private lemma e2_even_part_coeff (n : ℕ) :
    eisensteinE2Coeff n + (-1 : ℤ) ^ n * eisensteinE2Coeff n =
      6 * (if 2 ∣ n then eisensteinE2Coeff (n / 2) else 0) -
        4 * (if 4 ∣ n then eisensteinE2Coeff (n / 4) else 0) := by
  by_cases hn : n = 0
  · subst hn; simp [eisensteinE2Coeff]
  · by_cases hd2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hd2; have hm : m ≠ 0 := by omega
      have hd2' : 2 ∣ 2 * m := ⟨m, rfl⟩; have hdiv2 : 2 * m / 2 = m := by omega
      have hneg : (-1 : ℤ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      have hsig := sigma_one_two_mul m hm; rw [hneg, one_mul]; by_cases hd4 : 4 ∣ 2 * m
      · have hdm : 2 ∣ m := by obtain ⟨k, hk⟩ := hd4; exact ⟨k, by omega⟩
        have hmdiv : m / 2 ≠ 0 := by obtain ⟨k, hk⟩ := hd4; omega
        have hdiv4 : 2 * m / 4 = m / 2 := by omega
        simp only [hd2', hd4, ↓reduceIte, hdiv2, hdiv4, eisensteinE2Coeff, hn, hm, hmdiv]
        simp only [hdm, ↓reduceIte] at hsig; linarith
      · have hdm : ¬ (2 ∣ m) := fun ⟨k, hk⟩ ↦ hd4 ⟨k, by omega⟩
        simp only [hd2', hd4, ↓reduceIte, hdiv2, eisensteinE2Coeff, hn, hm]
        simp only [hdm, ↓reduceIte, sub_zero] at hsig; linarith
    · have hd4 : ¬ (4 ∣ n) := fun ⟨k, hk⟩ ↦ hd2 ⟨2 * k, by omega⟩
      have hodd : Odd n := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
      simp [hd2, hd4, hodd.neg_one_pow]
private def scalePoint (c : ℝ) (hc : 0 < c) (z : ℍ) : ℍ :=
  ⟨(c : ℂ) * (z : ℂ), by simpa using mul_pos hc z.2⟩
private lemma coe_scalePoint (c : ℝ) (hc : 0 < c) (z : ℍ) :
    ((scalePoint c hc z : ℍ) : ℂ) = (c : ℂ) * (z : ℂ) := rfl
private abbrev halfPoint (z : ℍ) : ℍ := scalePoint (1 / 2) (by norm_num) z
private abbrev doublePoint (z : ℍ) : ℍ := scalePoint 2 two_pos z
private lemma E2_S_pointwise (w : ℍ) : E2 (S • w) =
      (w : ℂ) ^ 2 * E2 w - 6 * Complex.I * (w : ℂ) / π := by
  have h := congrFun (E2_slash_action S) w
  simp only [SL_slash_apply, denom_S, zpow_neg, zpow_two, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, D2_S, riemannZeta_two] at h
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have h' : E2 (S • w) = (w : ℂ) ^ 2 * (E2 w -
        1 / (2 * ((π : ℂ) ^ 2 / 6)) * (2 * π * Complex.I / (w : ℂ))) := by
    rw [← h]; field_simp [hw]
  rw [h']; field_simp [hw, hpi]
private lemma hasSum_e2_dilate (d : ℕ) (hd : 0 < d) (z : ℍ) :
    HasSum (fun n : ℕ ↦ (if d ∣ n then (eisensteinE2Coeff (n / d) : ℂ) else 0) *
        qParam 2 (z : ℂ) ^ n)
      (E2 (scalePoint ((d : ℝ) / 2) (by positivity) z)) := by
  let r : ℂ := qParam 2 (z : ℂ); have hq : qParam 1
      ((scalePoint ((d : ℝ) / 2) (by positivity) z : ℍ) : ℂ) = r ^ d := by
    simp only [qParam, r, ← Complex.exp_nat_mul]
    change cexp (2 * π * Complex.I * (((d : ℝ) / 2 : ℝ) * (z : ℂ)) / (1 : ℝ)) = _
    congr 1; push_cast; ring
  have hinj : Function.Injective (fun k : ℕ ↦ d * k) := fun a b h ↦ Nat.eq_of_mul_eq_mul_left hd h
  have hpre : HasSum (fun k : ℕ ↦
      (if d ∣ d * k then (eisensteinE2Coeff (d * k / d) : ℂ) else 0) * r ^ (d * k))
      (E2 (scalePoint ((d : ℝ) / 2) (by positivity) z)) :=
    (hasSum_eisensteinE2Coeff _).congr_fun fun k ↦ by
      have hdvd : d ∣ d * k := ⟨k, rfl⟩
      simp only [hdvd, ↓reduceIte, Nat.mul_div_right k hd, hq, ← pow_mul]
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp hpre
  have hnd : ¬ (d ∣ n) := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩; simp [hnd]
private lemma hasSum_E2_scaled_qParam_two (z : ℍ) :
    HasSum (fun n : ℕ ↦ (eisensteinE2Coeff n : ℂ) * qParam 2 (z : ℂ) ^ n)
      (E2 (halfPoint z)) ∧
    HasSum (fun n : ℕ ↦ (if 2 ∣ n then (eisensteinE2Coeff (n / 2) : ℂ) else 0) *
        qParam 2 (z : ℂ) ^ n)
      (E2 z) ∧
    HasSum (fun n : ℕ ↦ (if 4 ∣ n then (eisensteinE2Coeff (n / 4) : ℂ) else 0) *
        qParam 2 (z : ℂ) ^ n)
      (E2 (doublePoint z)) := by
  have h1 := hasSum_e2_dilate 1 one_pos z; have h2 := hasSum_e2_dilate 2 two_pos z
  have h4 := hasSum_e2_dilate 4 (by norm_num) z
  have hp1 : scalePoint (((1 : ℕ) : ℝ) / 2) (by positivity) z = halfPoint z := by
    ext; push_cast; rfl
  have hp2 : scalePoint (((2 : ℕ) : ℝ) / 2) (by positivity) z = z := by
    ext; dsimp [scalePoint]; push_cast; ring
  have hp4 : scalePoint (((4 : ℕ) : ℝ) / 2) (by positivity) z = doublePoint z := by
    ext; dsimp [doublePoint, scalePoint]; push_cast; ring
  rw [hp1] at h1; rw [hp2] at h2; rw [hp4] at h4; exact ⟨h1.congr_fun fun n ↦ by simp, h2, h4⟩
private lemma E2_half_add_shift_eq (z : ℍ) : E2 (halfPoint z) + E2 (halfPoint (T • z)) =
      6 * E2 z - 4 * E2 (doublePoint z) := by
  let r : ℂ := qParam 2 (z : ℂ); obtain ⟨hsA, hsB, hsC⟩ := hasSum_E2_scaled_qParam_two z
  have hq_shift : qParam 1 ((halfPoint (T • z) : ℍ) : ℂ) = -r := by
    simp only [qParam, r]
    change cexp (2 * π * Complex.I * (((1 / 2 : ℝ) : ℂ) * ((T • z : ℍ) : ℂ)) / (1 : ℝ)) = _
    rw [modular_T_smul, coe_vadd,
      show 2 * π * Complex.I * (((1 / 2 : ℝ) : ℂ) * ((1 : ℝ) + (z : ℂ))) / (1 : ℝ) =
        π * Complex.I + 2 * π * Complex.I * (z : ℂ) / (2 : ℝ) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have hs_shift : HasSum (fun n : ℕ ↦ (eisensteinE2Coeff n : ℂ) * (-r) ^ n)
      (E2 (halfPoint (T • z))) :=
    (hasSum_eisensteinE2Coeff (halfPoint (T • z))).congr_fun fun n ↦ by rw [hq_shift]
  refine (hsA.add hs_shift).unique (((hsB.mul_left 6).sub (hsC.mul_left 4)).congr_fun fun n ↦ ?_)
  have hc : ((eisensteinE2Coeff n + (-1 : ℤ) ^ n * eisensteinE2Coeff n : ℤ) : ℂ) =
      ((6 * (if 2 ∣ n then eisensteinE2Coeff (n / 2) else 0) -
        4 * (if 4 ∣ n then eisensteinE2Coeff (n / 4) else 0) : ℤ) : ℂ) :=
    congrArg Int.cast (e2_even_part_coeff n)
  have hneg : (-r) ^ n = ((-1 : ℂ) ^ n) * r ^ n := neg_pow r n
  dsimp only [r] at hneg ⊢; rw [hneg]; push_cast at hc; linear_combination hc * qParam 2 (z : ℂ) ^ n
private def e2Model00 (z : ℍ) : ℂ := (4 * E2 (doublePoint z) - E2 (halfPoint z)) / 3
private def e2Model01 (z : ℍ) : ℂ := (E2 (halfPoint z) - 6 * E2 z + 8 * E2 (doublePoint z)) / 3
private def e2Model10 (z : ℍ) : ℂ := (-2 * E2 (halfPoint z) + 6 * E2 z - 4 * E2 (doublePoint z)) / 3
private lemma e2Model_slash_S : e2Model00 ∣[(2 : ℤ)] S = -e2Model00 ∧
      e2Model01 ∣[(2 : ℤ)] S = -e2Model10 ∧ e2Model10 ∣[(2 : ℤ)] S = -e2Model01 := by
  have hS_half : ∀ z : ℍ, halfPoint (S • z) = S • doublePoint z := by
    intro z; ext; simp only [halfPoint, doublePoint, coe_scalePoint, modular_S_smul]
    push_cast; field_simp [z.ne_zero]
  have hS_dbl : ∀ z : ℍ, doublePoint (S • z) = S • halfPoint z := by
    intro z; ext; simp only [halfPoint, doublePoint, coe_scalePoint, modular_S_smul]
    push_cast; field_simp [z.ne_zero]
  have hA : ∀ z : ℍ, E2 (halfPoint (S • z)) * (z : ℂ) ^ (-2 : ℤ) =
      4 * E2 (doublePoint z) - 12 * Complex.I / (π * (z : ℂ)) := fun z ↦ by
    rw [hS_half z, E2_S_pointwise (doublePoint z), zpow_neg, zpow_two]
    have hd : ((doublePoint z : ℍ) : ℂ) = 2 * (z : ℂ) := by
      change ((2 : ℝ) : ℂ) * _ = _; push_cast; rfl
    rw [hd]; field_simp [z.ne_zero, Complex.ofReal_ne_zero.mpr pi_ne_zero]; ring
  have hB : ∀ z : ℍ, E2 (S • z) * (z : ℂ) ^ (-2 : ℤ) =
      E2 z - 6 * Complex.I / (π * (z : ℂ)) := fun z ↦ by
    rw [E2_S_pointwise z, zpow_neg, zpow_two]
    field_simp [z.ne_zero, Complex.ofReal_ne_zero.mpr pi_ne_zero]
  have hC : ∀ z : ℍ, E2 (doublePoint (S • z)) * (z : ℂ) ^ (-2 : ℤ) =
      (1 / 4 : ℂ) * E2 (halfPoint z) - 3 * Complex.I / (π * (z : ℂ)) := fun z ↦ by
    rw [hS_dbl z, E2_S_pointwise (halfPoint z), zpow_neg, zpow_two]
    have hh : ((halfPoint z : ℍ) : ℂ) = (z : ℂ) / 2 := by
      change ((1 / 2 : ℝ) : ℂ) * _ = _; push_cast; ring
    rw [hh]; field_simp [z.ne_zero, Complex.ofReal_ne_zero.mpr pi_ne_zero]; ring
  refine ⟨?_, ?_, ?_⟩
  · ext z; rw [SL_slash_apply, denom_S]; simp only [e2Model00, Pi.neg_apply]
    linear_combination -(1 / 3 : ℂ) * hA z + (4 / 3 : ℂ) * hC z
  · ext z; rw [SL_slash_apply, denom_S]; simp only [e2Model01, e2Model10, Pi.neg_apply]
    linear_combination (1 / 3 : ℂ) * hA z - 2 * hB z + (8 / 3 : ℂ) * hC z
  · ext z; rw [SL_slash_apply, denom_S]; simp only [e2Model10, e2Model01, Pi.neg_apply]
    linear_combination -(2 / 3 : ℂ) * hA z + 2 * hB z - (4 / 3 : ℂ) * hC z
private lemma e2Model_slash_T : e2Model00 ∣[(2 : ℤ)] T = e2Model01 ∧
      e2Model01 ∣[(2 : ℤ)] T = e2Model00 ∧ e2Model10 ∣[(2 : ℤ)] T = -e2Model10 := by
  have hB := E2_T_smul
  have hC : ∀ z : ℍ, E2 (doublePoint (T • z)) = E2 (doublePoint z) := fun z ↦ by
    have hdbl : doublePoint (T • z) = T • (T • doublePoint z) := by
      ext; simp only [doublePoint, coe_scalePoint, modular_T_smul, coe_vadd]; push_cast; ring
    rw [hdbl, E2_T_smul, E2_T_smul]
  refine ⟨?_, ?_, ?_⟩
  · ext z; rw [SL_slash_apply, denom_T_eq_one, one_zpow, mul_one]; simp only [e2Model00, e2Model01]
    rw [hC z]; linear_combination -(1 / 3 : ℂ) * E2_half_add_shift_eq z
  · ext z; rw [SL_slash_apply, denom_T_eq_one, one_zpow, mul_one]; simp only [e2Model01, e2Model00]
    rw [hB z, hC z]; linear_combination (1 / 3 : ℂ) * E2_half_add_shift_eq z
  · ext z; rw [SL_slash_apply, denom_T_eq_one, one_zpow, mul_one]
    simp only [e2Model10, Pi.neg_apply]
    rw [hB z, hC z]; linear_combination -(2 / 3 : ℂ) * E2_half_add_shift_eq z
private lemma mdiff_E2_scale (c : ℝ) (hc : 0 < c) : MDiff fun z : ℍ ↦ E2 (scalePoint c hc z) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hE2 := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  refine (hE2.comp (differentiableOn_id.const_mul (c : ℂ)) fun w hw ↦ ?_).congr fun w hw ↦ ?_
  · have hw' : 0 < w.im := hw; change 0 < ((c : ℂ) * w).im; simp [mul_pos hc hw']
  · have hw' : 0 < w.im := hw; have hwc : 0 < ((c : ℂ) * w).im := by simp [mul_pos hc hw']
    simp only [Function.comp_apply, id_eq, ofComplex_apply_of_im_pos hw',
      ofComplex_apply_of_im_pos hwc, scalePoint]
private lemma mdiff_e2Model : MDiff e2Model00 ∧ MDiff e2Model01 ∧ MDiff e2Model10 := by
  have hh := mdiff_E2_scale (1 / 2) (by norm_num); have hd := mdiff_E2_scale 2 two_pos
  have h00 : e2Model00 = (3⁻¹ : ℂ) • ((4 : ℂ) • (fun z ↦ E2 (doublePoint z)) -
      fun z ↦ E2 (halfPoint z)) := by ext z; simp [e2Model00, div_eq_inv_mul]
  have h01 : e2Model01 = (3⁻¹ : ℂ) • ((fun z ↦ E2 (halfPoint z)) -
      (6 : ℂ) • E2 + (8 : ℂ) • fun z ↦ E2 (doublePoint z)) := by
    ext z; simp [e2Model01, div_eq_inv_mul]
  have h10 : e2Model10 = (3⁻¹ : ℂ) • ((-2 : ℂ) • (fun z ↦ E2 (halfPoint z)) +
      (6 : ℂ) • E2 - (4 : ℂ) • fun z ↦ E2 (doublePoint z)) := by
    ext z; simp [e2Model10, div_eq_inv_mul]
  exact ⟨h00 ▸ ((hd.const_smul (4 : ℂ)).sub hh).const_smul _,
    h01 ▸ ((hh.sub (E2_mdifferentiable.const_smul (6 : ℂ))).add
      (hd.const_smul (8 : ℂ))).const_smul _,
    h10 ▸ (((hh.const_smul (-2 : ℂ)).add (E2_mdifferentiable.const_smul (6 : ℂ))).sub
      (hd.const_smul (4 : ℂ))).const_smul _⟩
private lemma tendsto_E2_scale_atImInfty (c : ℝ) (hc : 0 < c) :
    Tendsto (fun z : ℍ ↦ E2 (scalePoint c hc z)) atImInfty (𝓝 1) := by
  refine tendsto_E2_atImInfty.comp ?_
  rw [atImInfty, tendsto_comap_iff]
  have him : (UpperHalfPlane.im ∘ scalePoint c hc) = fun z : ℍ ↦ c * z.im := by
    ext z; change ((c : ℂ) * (z : ℂ)).im = _; simp [coe_im]
  rw [him]; exact tendsto_comap.const_mul_atTop hc
private lemma tendsto_e2Model_atImInfty : Tendsto e2Model00 atImInfty (𝓝 1) ∧
      Tendsto e2Model01 atImInfty (𝓝 1) ∧ Tendsto e2Model10 atImInfty (𝓝 0) := by
  have hhalf := tendsto_E2_scale_atImInfty (1 / 2) (by norm_num)
  have hdbl := tendsto_E2_scale_atImInfty 2 two_pos; refine ⟨?_, ?_, ?_⟩
  · have h := ((hdbl.const_mul 4).sub hhalf).div_const 3
    rwa [show ((4 : ℂ) * 1 - 1) / 3 = 1 by norm_num] at h
  · have h := ((hhalf.sub (tendsto_E2_atImInfty.const_mul 6)).add
      (hdbl.const_mul 8)).div_const 3
    rwa [show (1 - (6 : ℂ) * 1 + 8 * 1) / 3 = 1 by norm_num] at h
  · have h := (((hhalf.const_mul (-2)).add
      (tendsto_E2_atImInfty.const_mul 6)).sub (hdbl.const_mul 4)).div_const 3
    rwa [show ((-2 : ℂ) * 1 + 6 * 1 - 4 * 1) / 3 = 0 by norm_num] at h
private lemma eq_zero_of_quad_and_cubic {x y : ℂ}
    (hq : x ^ 2 + x * y + y ^ 2 = 0)
    (hc : (2 * x + y) * (x - y) * (x + 2 * y) = 0) : x = 0 ∧ y = 0 := by
  rcases mul_eq_zero.mp hc with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hx : x = 0 := sq_eq_zero_iff.mp (by linear_combination (hq - (y - x) * h1) / 3)
      exact ⟨hx, by linear_combination h1 - 2 * hx⟩
    · have hx : x = 0 := sq_eq_zero_iff.mp (by linear_combination (hq + (2 * x + y) * h2) / 3)
      exact ⟨hx, by linear_combination hx - h2⟩
  · have hy : y = 0 := sq_eq_zero_iff.mp (by linear_combination (hq - (x - y) * h3) / 3)
    exact ⟨by linear_combination h3 - 2 * hy, hy⟩
private lemma sub_slash_two_neg {a b c d : ℍ → ℂ} {g : SL(2, ℤ)}
    (ha : a ∣[(2 : ℤ)] g = -c) (hb : b ∣[(2 : ℤ)] g = -d) : (a - b) ∣[(2 : ℤ)] g = -(c - d) := by
  rw [sub_slash, ha, hb]; ext w; simp only [Pi.sub_apply, Pi.neg_apply]; ring
private lemma tendsto_pow_four_sub_nhds_zero {f g : ℍ → ℂ} {c d : ℂ} (hcd : c ^ 4 - d = 0)
    (hf : Tendsto f atImInfty (𝓝 c)) (hg : Tendsto g atImInfty (𝓝 d)) :
    Tendsto ((fun w ↦ f w ^ 4) - g) atImInfty (𝓝 0) := by
  have h : Tendsto (fun w ↦ f w ^ 4 - g w) atImInfty (𝓝 (c ^ 4 - d)) := (hf.pow 4).sub hg
  rw [hcd] at h; exact h.congr fun _ ↦ rfl
private lemma thetaNull_pow_four_eq_e2Model (z : ℍ) : thetaNull00 z ^ 4 = e2Model00 z ∧
      thetaNull01 z ^ 4 = e2Model01 z ∧ thetaNull10 z ^ 4 = e2Model10 z := by
  let d00 : ℍ → ℂ := (fun w ↦ thetaNull00 w ^ 4) - e2Model00
  let d01 : ℍ → ℂ := (fun w ↦ thetaNull01 w ^ 4) - e2Model01
  let d10 : ℍ → ℂ := (fun w ↦ thetaNull10 w ^ 4) - e2Model10
  obtain ⟨hmS00, hmS01, hmS10⟩ := e2Model_slash_S; obtain ⟨hmT00, hmT01, hmT10⟩ := e2Model_slash_T
  obtain ⟨hm00_holo, hm01_holo, hm10_holo⟩ := mdiff_e2Model
  obtain ⟨hm00_lim, hm01_lim, hm10_lim⟩ := tendsto_e2Model_atImInfty
  have hdS00 : d00 ∣[(2 : ℤ)] S = -d00 := sub_slash_two_neg thetaNull00_pow_four_slash_S hmS00
  have hdS01 : d01 ∣[(2 : ℤ)] S = -d10 := sub_slash_two_neg thetaNull01_pow_four_slash_S hmS01
  have hdS10 : d10 ∣[(2 : ℤ)] S = -d01 := sub_slash_two_neg thetaNull10_pow_four_slash_S hmS10
  have hdT00 : d00 ∣[(2 : ℤ)] T = d01 := by
    dsimp [d00, d01]; rw [sub_slash, thetaNull00_pow_four_slash_T, hmT00]
  have hdT01 : d01 ∣[(2 : ℤ)] T = d00 := by
    dsimp [d01, d00]; rw [sub_slash, thetaNull01_pow_four_slash_T, hmT01]
  have hdT10 : d10 ∣[(2 : ℤ)] T = -d10 := sub_slash_two_neg thetaNull10_pow_four_slash_T hmT10
  have hd_sum : ∀ w : ℍ, d00 w = d01 w + d10 w := fun w ↦ by
    simp only [d00, d01, d10, Pi.sub_apply, e2Model00, e2Model01, e2Model10]
    linear_combination -(thetaNull01_pow_four_add_thetaNull10_pow_four w)
  have hd00_holo : MDiff d00 := (mdifferentiable_thetaNull00.pow 4).sub hm00_holo
  have hd01_holo : MDiff d01 := (mdifferentiable_thetaNull01.pow 4).sub hm01_holo
  have hd10_holo : MDiff d10 := (mdifferentiable_thetaNull10.pow 4).sub hm10_holo
  have hd00_lim : Tendsto d00 atImInfty (𝓝 0) :=
    tendsto_pow_four_sub_nhds_zero (by norm_num) tendsto_thetaNull00_atImInfty hm00_lim
  have hd01_lim : Tendsto d01 atImInfty (𝓝 0) :=
    tendsto_pow_four_sub_nhds_zero (by norm_num) tendsto_thetaNull01_atImInfty hm01_lim
  have hd10_lim : Tendsto d10 atImInfty (𝓝 0) :=
    tendsto_pow_four_sub_nhds_zero (by norm_num) tendsto_thetaNull10_atImInfty hm10_lim
  let R : ℍ → ℂ := d00 ^ 2 + d01 ^ 2 + d10 ^ 2; have hRS : R ∣[(4 : ℤ)] S = R := by
    dsimp [R]; rw [add_slash, add_slash, show (4 : ℤ) = 2 * 2 by norm_num,
      sq_slash_eq, sq_slash_eq, sq_slash_eq, hdS00, hdS01, hdS10]
    ext w; simp only [Pi.add_apply, Pi.pow_apply, Pi.neg_apply]; ring
  have hRT : R ∣[(4 : ℤ)] T = R := by
    dsimp [R]; rw [add_slash, add_slash, show (4 : ℤ) = 2 * 2 by norm_num,
      sq_slash_eq, sq_slash_eq, sq_slash_eq, hdT00, hdT01, hdT10]
    ext w; simp only [Pi.add_apply, Pi.pow_apply, Pi.neg_apply]; ring
  have hR_zero : IsZeroAtImInfty R := by
    have h : Tendsto (fun w ↦ d00 w ^ 2 + d01 w ^ 2 + d10 w ^ 2) atImInfty (𝓝 0) := by
      simpa using ((hd00_lim.pow 2).add (hd01_lim.pow 2)).add (hd10_lim.pow 2)
    exact h.congr fun _ ↦ rfl
  have hRz : R z = 0 := cuspForm_levelOne_eq_zero_of_lt_twelve (by norm_num)
    (mkCuspFormSL2Z R hRS hRT
      (((hd00_holo.pow 2).add (hd01_holo.pow 2)).add (hd10_holo.pow 2)) hR_zero) z
  let C : ℍ → ℂ := (d00 + d01) * (d01 - d10) * (d10 + d00); have hCS : C ∣[(6 : ℤ)] S = C := by
    dsimp [C]; rw [show (6 : ℤ) = 4 + 2 by norm_num, mul_slash_eq, show (4 : ℤ) = 2 + 2 by norm_num,
      mul_slash_eq]; simp only [add_slash, sub_slash, hdS00, hdS01, hdS10]
    ext w; simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have hCT : C ∣[(6 : ℤ)] T = C := by
    dsimp [C]; rw [show (6 : ℤ) = 4 + 2 by norm_num, mul_slash_eq, show (4 : ℤ) = 2 + 2 by norm_num,
      mul_slash_eq]; simp only [add_slash, sub_slash, hdT00, hdT01, hdT10]
    ext w; simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have hC_zero : IsZeroAtImInfty C := by
    have h : Tendsto (fun w ↦ (d00 w + d01 w) * (d01 w - d10 w) * (d10 w + d00 w))
        atImInfty (𝓝 0) := by
      simpa using ((hd00_lim.add hd01_lim).mul (hd01_lim.sub hd10_lim)).mul (hd10_lim.add hd00_lim)
    exact h.congr fun _ ↦ rfl
  have hCz : C z = 0 := cuspForm_levelOne_eq_zero_of_lt_twelve (by norm_num)
    (mkCuspFormSL2Z C hCS hCT (((hd00_holo.add hd01_holo).mul (hd01_holo.sub hd10_holo)).mul
      (hd10_holo.add hd00_holo)) hC_zero) z
  change d00 z ^ 2 + d01 z ^ 2 + d10 z ^ 2 = 0 at hRz
  change (d00 z + d01 z) * (d01 z - d10 z) * (d10 z + d00 z) = 0 at hCz; rw [hd_sum z] at hRz hCz
  obtain ⟨h01_0, h10_0⟩ := eq_zero_of_quad_and_cubic (x := d01 z) (y := d10 z)
    (by linear_combination hRz / 2) (by linear_combination hCz)
  have h00_0 : d00 z = 0 := by rw [hd_sum z, h01_0, h10_0, add_zero]
  exact ⟨sub_eq_zero.mp h00_0, sub_eq_zero.mp h01_0, sub_eq_zero.mp h10_0⟩
/-- Pointwise $q^{1/2}$-series expansion of $\Theta_{00}(z)^4$ on $\mathbb{H}$. -/
theorem hasSum_thetaNull00PowFourCoeff (z : ℍ) : HasSum (fun n : ℕ ↦
      (thetaNull00PowFourCoeff n : ℂ) * qParam 2 (z : ℂ) ^ n)
      (thetaNull00 z ^ 4) := by
  obtain ⟨hsA, _, hsC⟩ := hasSum_E2_scaled_qParam_two z; rw [(thetaNull_pow_four_eq_e2Model z).1]
  refine (((hsC.mul_left 4).sub hsA).div_const 3).congr_fun fun n ↦ ?_
  rw [thetaNull00PowFourCoeff]; by_cases hn : n = 0
  · subst hn; simp [coe_eisensteinE2Coeff]; ring
  · simp only [hn, ↓reduceIte]; by_cases hd4 : 4 ∣ n
    · have hndiv : n / 4 ≠ 0 := by obtain ⟨k, rfl⟩ := hd4; omega
      simp only [hd4, ↓reduceIte, coe_eisensteinE2Coeff, hn, hndiv]; push_cast; ring
    · simp only [hd4, ↓reduceIte, coe_eisensteinE2Coeff, hn]; push_cast; ring
/-- Pointwise $q^{1/2}$-series expansion of $\Theta_{10}(z)^4$ on $\mathbb{H}$. -/
theorem hasSum_thetaNull10PowFourCoeff (z : ℍ) : HasSum (fun n : ℕ ↦
      (thetaNull10PowFourCoeff n : ℂ) * qParam 2 (z : ℂ) ^ n)
      (thetaNull10 z ^ 4) := by
  obtain ⟨hsA, hsB, hsC⟩ := hasSum_E2_scaled_qParam_two z
  rw [(thetaNull_pow_four_eq_e2Model z).2.2]
  refine ((((hsA.mul_left (-2)).add (hsB.mul_left 6)).sub
    (hsC.mul_left 4)).div_const 3).congr_fun fun n ↦ ?_
  have hc : ((eisensteinE2Coeff n + (-1 : ℤ) ^ n * eisensteinE2Coeff n : ℤ) : ℂ) =
      ((6 * (if 2 ∣ n then eisensteinE2Coeff (n / 2) else 0) -
        4 * (if 4 ∣ n then eisensteinE2Coeff (n / 4) else 0) : ℤ) : ℂ) :=
    congrArg Int.cast (e2_even_part_coeff n)
  push_cast at hc; rw [thetaNull10PowFourCoeff]; by_cases hn : n = 0
  · subst hn; simp [coe_eisensteinE2Coeff]; ring
  · by_cases hd2 : 2 ∣ n
    · have ⟨m, hm⟩ := hd2; have h1 : (-1 : ℂ) ^ n = 1 := by rw [hm, pow_mul]; norm_num
      rw [h1] at hc; simp only [hd2, ↓reduceIte] at hc ⊢
      simp only [hn, or_true, ↓reduceIte, Int.cast_zero, zero_mul]
      linear_combination hc * qParam 2 (z : ℂ) ^ n / 3
    · have hd4 : ¬ (4 ∣ n) := fun ⟨k, hk⟩ ↦ hd2 ⟨2 * k, by omega⟩
      have hodd : Odd n := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
      rw [hodd.neg_one_pow] at hc; simp only [hd2, hd4, ↓reduceIte] at hc ⊢
      simp only [hn, or_self, ↓reduceIte]
      rw [coe_eisensteinE2Coeff n, ite_eq_right_iff.mpr fun h ↦ absurd h hn] at hc ⊢
      push_cast; linear_combination hc * qParam 2 (z : ℂ) ^ n / 3
/-- Pointwise $q^{1/2}$-series expansion of $\Theta_{01}(z)^4$ on $\mathbb{H}$. -/
theorem hasSum_thetaNull01PowFourCoeff (z : ℍ) : HasSum (fun n : ℕ ↦
      (thetaNull01PowFourCoeff n : ℂ) * qParam 2 (z : ℂ) ^ n)
      (thetaNull01 z ^ 4) := by
  rw [show thetaNull01 z ^ 4 = thetaNull00 z ^ 4 - thetaNull10 z ^ 4 by
    linear_combination thetaNull01_pow_four_add_thetaNull10_pow_four z]
  refine ((hasSum_thetaNull00PowFourCoeff z).sub
    (hasSum_thetaNull10PowFourCoeff z)).congr_fun fun n ↦ ?_
  rw [thetaNull01PowFourCoeff]; push_cast; ring
private lemma sigma_le_pow_succ (k n : ℕ) : σ k n ≤ n ^ (k + 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.sigma_apply]
    have hcard : n.divisors.card ≤ n := by
      simpa using Finset.card_le_card (s := n.divisors) (t := Finset.Icc 1 n) fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    calc
      ∑ d ∈ n.divisors, d ^ k ≤ ∑ _ ∈ n.divisors, n ^ k :=
        Finset.sum_le_sum fun d hd ↦ Nat.pow_le_pow_left (Nat.divisor_le hd) k
      _ = n.divisors.card * n ^ k := by simp
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ hcard
      _ = n ^ (k + 1) := by rw [pow_succ']
/-- Polynomial growth bound $|a_n(E_2)| \le 24(n + 1)^2$. -/
theorem abs_eisensteinE2Coeff_le (n : ℕ) :
    |eisensteinE2Coeff n| ≤ 24 * ((n : ℤ) + 1) ^ 2 := by
  rw [eisensteinE2Coeff]; by_cases hn : n = 0
  · subst hn; norm_num
  · simp only [hn, ↓reduceIte, abs_mul, abs_neg, Int.abs_natCast, show |(24 : ℤ)| = 24 by norm_num]
    have h1 : (σ 1 n : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast sigma_le_pow_succ 1 n
    have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n; nlinarith
/-- Polynomial growth bound $|a_n(E_4)| \le 240(n + 1)^4$. -/
theorem abs_eisensteinE4Coeff_le (n : ℕ) :
    |eisensteinE4Coeff n| ≤ 240 * ((n : ℤ) + 1) ^ 4 := by
  rw [eisensteinE4Coeff]; by_cases hn : n = 0
  · subst hn; norm_num
  · simp only [hn, ↓reduceIte, abs_mul, Int.abs_natCast, show |(240 : ℤ)| = 240 by norm_num]
    have h1 : (σ 3 n : ℤ) ≤ (n : ℤ) ^ 4 := by exact_mod_cast sigma_le_pow_succ 3 n
    have h2 : (n : ℤ) ^ 4 ≤ ((n : ℤ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by omega) 4
    linarith
/-- Polynomial growth bound $|a_n(E_6)| \le 504(n + 1)^6$. -/
theorem abs_eisensteinE6Coeff_le (n : ℕ) :
    |eisensteinE6Coeff n| ≤ 504 * ((n : ℤ) + 1) ^ 6 := by
  rw [eisensteinE6Coeff]; by_cases hn : n = 0
  · subst hn; norm_num
  · simp only [hn, ↓reduceIte, abs_mul, abs_neg, Int.abs_natCast,
      show |(504 : ℤ)| = 504 by norm_num]
    have h1 : (σ 5 n : ℤ) ≤ (n : ℤ) ^ 6 := by exact_mod_cast sigma_le_pow_succ 5 n
    have h2 : (n : ℤ) ^ 6 ≤ ((n : ℤ) + 1) ^ 6 := pow_le_pow_left₀ (by positivity) (by omega) 6
    linarith
private lemma four_mul_sigma_div_four_le (n : ℕ) (hd : 4 ∣ n) : 4 * σ 1 (n / 4) ≤ σ 1 n := by
  obtain ⟨m, rfl⟩ := hd; rw [Nat.mul_div_right m (by omega : 0 < 4), ArithmeticFunction.sigma_apply,
    ArithmeticFunction.sigma_apply, Finset.mul_sum]; simp only [pow_one]
  let emb : ℕ ↪ ℕ := ⟨fun d ↦ 4 * d, fun a b h ↦ by have : 4 * a = 4 * b := h; omega⟩
  have hsub : m.divisors.map emb ⊆ (4 * m).divisors := fun x hx ↦ by
    obtain ⟨d, hd_mem, rfl⟩ := Finset.mem_map.mp hx
    rw [Nat.mem_divisors] at hd_mem ⊢; exact ⟨mul_dvd_mul_left 4 hd_mem.1, by omega⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ Nat.zero_le i
  simp only [Finset.sum_map, emb] at hle; exact hle
private lemma thetaNull00PowFourCoeff_nonneg_and_le (n : ℕ) :
    0 ≤ thetaNull00PowFourCoeff n ∧ thetaNull00PowFourCoeff n ≤ 8 * ((n : ℤ) + 1) ^ 2 := by
  rw [thetaNull00PowFourCoeff]; by_cases hn : n = 0
  · subst hn; norm_num
  · simp only [hn, ↓reduceIte]
    have hsig : (σ 1 n : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by
      have h1 : (σ 1 n : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast sigma_le_pow_succ 1 n
      have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n; nlinarith
    by_cases hd : 4 ∣ n
    · simp only [hd, ↓reduceIte]
      have h4 : 4 * (σ 1 (n / 4) : ℤ) ≤ (σ 1 n : ℤ) := by
        exact_mod_cast four_mul_sigma_div_four_le n hd
      constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (σ 1 (n / 4))]
    · simp only [hd, ↓reduceIte, sub_zero]; exact ⟨by positivity, by linarith⟩
/-- Polynomial growth bound $|c_n(\Theta_{00}^4)| \le 24(n + 1)^2$ in $q^{1/2}$. -/
theorem abs_thetaNull00PowFourCoeff_le (n : ℕ) :
    |thetaNull00PowFourCoeff n| ≤ 24 * ((n : ℤ) + 1) ^ 2 := by
  obtain ⟨h0, h8⟩ := thetaNull00PowFourCoeff_nonneg_and_le n; rw [abs_of_nonneg h0]; nlinarith
/-- Polynomial growth bound $|c_n(\Theta_{10}^4)| \le 24(n + 1)^2$ in $q^{1/2}$. -/
theorem abs_thetaNull10PowFourCoeff_le (n : ℕ) :
    |thetaNull10PowFourCoeff n| ≤ 24 * ((n : ℤ) + 1) ^ 2 := by
  rw [thetaNull10PowFourCoeff]; by_cases h : n = 0 ∨ 2 ∣ n
  · simp only [h, ↓reduceIte, abs_zero]; positivity
  · push Not at h; have hnn : (0 : ℤ) ≤ 16 * (σ 1 n : ℤ) := by positivity
    simp only [h.1, h.2, or_self, ↓reduceIte, abs_of_nonneg hnn]
    have h1 : (σ 1 n : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast sigma_le_pow_succ 1 n
    have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n; nlinarith
/-- Polynomial growth bound $|c_n(\Theta_{01}^4)| \le 24(n + 1)^2$ in $q^{1/2}$. -/
theorem abs_thetaNull01PowFourCoeff_le (n : ℕ) :
    |thetaNull01PowFourCoeff n| ≤ 24 * ((n : ℤ) + 1) ^ 2 := by
  rw [thetaNull01PowFourCoeff]; by_cases hn : n = 0
  · subst hn; simp [thetaNull00PowFourCoeff, thetaNull10PowFourCoeff]
  · by_cases hd2 : 2 ∣ n
    · have h10 : thetaNull10PowFourCoeff n = 0 := by simp [thetaNull10PowFourCoeff, hd2]
      rw [h10, sub_zero]; exact abs_thetaNull00PowFourCoeff_le n
    · have hd4 : ¬ (4 ∣ n) := fun ⟨k, hk⟩ ↦ hd2 ⟨2 * k, by omega⟩
      simp only [thetaNull00PowFourCoeff, thetaNull10PowFourCoeff, hn, hd2, hd4, or_self,
        ↓reduceIte, sub_zero]
      have hnn : (0 : ℤ) ≤ 8 * (σ 1 n : ℤ) := by positivity
      rw [show 8 * (σ 1 n : ℤ) - 16 * (σ 1 n : ℤ) = -(8 * (σ 1 n : ℤ)) by ring, abs_neg,
        abs_of_nonneg hnn]
      have h1 : (σ 1 n : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast sigma_le_pow_succ 1 n
      have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n; nlinarith
/-- **Cauchy convolution polynomial growth bound**: if $|a_n| \le A (n + 1)^\ell$ and $|b_n| \le B
  (n + 1)^m$, then $|(ab)_n| \le A B (n + 1)^{\ell + m + 1}$. -/
theorem abs_coeff_mul_le_of_poly_bound {a b : PowerSeries ℤ} {A B : ℤ} {ℓ m : ℕ}
    (ha : ∀ n : ℕ, |a.coeff n| ≤ A * ((n : ℤ) + 1) ^ ℓ)
    (hb : ∀ n : ℕ, |b.coeff n| ≤ B * ((n : ℤ) + 1) ^ m) (n : ℕ) :
    |(a * b).coeff n| ≤ A * B * ((n : ℤ) + 1) ^ (ℓ + m + 1) := by
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg (a.coeff 0)).trans (ha 0)
  have hB0 : 0 ≤ B := by simpa using (abs_nonneg (b.coeff 0)).trans (hb 0)
  rw [PowerSeries.coeff_mul]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ij ∈ Finset.antidiagonal n,
      |a.coeff ij.1 * b.coeff ij.2| ≤ A * B * ((n : ℤ) + 1) ^ (ℓ + m) := fun ij hij ↦ by
    rw [Finset.mem_antidiagonal] at hij; have hpow_i : ((ij.1 : ℤ) + 1) ^ ℓ ≤ ((n : ℤ) + 1) ^ ℓ :=
      pow_le_pow_left₀ (by positivity) (by omega) ℓ
    have hpow_j : ((ij.2 : ℤ) + 1) ^ m ≤ ((n : ℤ) + 1) ^ m :=
      pow_le_pow_left₀ (by positivity) (by omega) m
    rw [abs_mul]
    calc
      |a.coeff ij.1| * |b.coeff ij.2|
        ≤ (A * ((ij.1 : ℤ) + 1) ^ ℓ) * (B * ((ij.2 : ℤ) + 1) ^ m) :=
          mul_le_mul (ha ij.1) (hb ij.2) (abs_nonneg _) (by positivity)
      _ ≤ (A * ((n : ℤ) + 1) ^ ℓ) * (B * ((n : ℤ) + 1) ^ m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_i hA0)
            (mul_le_mul_of_nonneg_left hpow_j hB0) (by positivity) (by positivity)
      _ = A * B * ((n : ℤ) + 1) ^ (ℓ + m) := by rw [pow_add]; ring
  calc
    ∑ ij ∈ Finset.antidiagonal n, |a.coeff ij.1 * b.coeff ij.2|
      ≤ ∑ _ ∈ Finset.antidiagonal n, (A * B * ((n : ℤ) + 1) ^ (ℓ + m)) := Finset.sum_le_sum hterm
    _ = ((Finset.antidiagonal n).card : ℤ) * (A * B * ((n : ℤ) + 1) ^ (ℓ + m)) := by simp
    _ = A * B * ((n : ℤ) + 1) ^ (ℓ + m + 1) := by
        rw [Finset.Nat.card_antidiagonal]; push_cast; rw [pow_succ]; ring
/-- Non-vacuity witness: the space of holomorphic functions on $\mathbb{H}$ that are weight-$2$
  slash-invariant under $\Gamma(2)$ has at least two distinct elements ($\Theta_{00}^4$ and
  $\Theta_{10}^4$). -/
instance instNontrivialGammaTwoWeightTwo :
    Nontrivial {f : ℍ → ℂ // MDiff f ∧ ∀ γ ∈ CongruenceSubgroup.Gamma 2, f ∣[(2 : ℤ)] γ = f} := by
  refine ⟨⟨thetaNull00 ^ 4, mdifferentiable_thetaNull00.pow 4,
      fun _ hγ ↦ thetaNull00_pow_four_slash_gamma_two hγ⟩,
    ⟨thetaNull10 ^ 4, mdifferentiable_thetaNull10.pow 4,
      fun _ hγ ↦ thetaNull10_pow_four_slash_gamma_two hγ⟩, ?_⟩
  intro heq; have hval : thetaNull00 UpperHalfPlane.I ^ 4 = thetaNull10 UpperHalfPlane.I ^ 4 :=
    congrFun (congrArg Subtype.val heq) UpperHalfPlane.I
  have hjac := thetaNull01_pow_four_add_thetaNull10_pow_four UpperHalfPlane.I
  exact pow_ne_zero 4 (thetaNull01_ne_zero UpperHalfPlane.I) (by linear_combination hjac + hval)
/-- Constant term `eisensteinE2Coeff 0 = 1`. -/
@[simp] theorem eisensteinE2Coeff_zero : eisensteinE2Coeff 0 = 1 := by
  rw [eisensteinE2Coeff_def]; simp
/-- Constant term `eisensteinE4Coeff 0 = 1`. -/
@[simp] theorem eisensteinE4Coeff_zero : eisensteinE4Coeff 0 = 1 := by
  rw [eisensteinE4Coeff_def]; simp
/-- Constant term `eisensteinE6Coeff 0 = 1`. -/
@[simp] theorem eisensteinE6Coeff_zero : eisensteinE6Coeff 0 = 1 := by
  rw [eisensteinE6Coeff_def]; simp
/-- Constant term `thetaNull00PowFourCoeff 0 = 1`. -/
@[simp] theorem thetaNull00PowFourCoeff_zero : thetaNull00PowFourCoeff 0 = 1 := by
  rw [thetaNull00PowFourCoeff_def]; simp
/-- Constant term `thetaNull10PowFourCoeff 0 = 0`. -/
@[simp] theorem thetaNull10PowFourCoeff_zero : thetaNull10PowFourCoeff 0 = 0 := by
  rw [thetaNull10PowFourCoeff_def]; simp
/-- Constant term `thetaNull01PowFourCoeff 0 = 1`. -/
@[simp] theorem thetaNull01PowFourCoeff_zero : thetaNull01PowFourCoeff 0 = 1 := by
  rw [thetaNull01PowFourCoeff_def]; simp
end ModularForm
end
